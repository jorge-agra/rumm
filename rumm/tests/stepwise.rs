//! Tests of the stepwise request (`apply`, see PROTOCOL.md): a tactic applied to one goal of
//! a proof state, over `tests/fixtures/step.mm` and `dv.mm`.
//!
//! None needs set.mm, except `worked_sequences_on_setmm`, which runs only when the environment
//! variable `RUMM_SETMM` holds the path to a set.mm. It also checks its results with MMXcli's
//! `verify-mmp` when `RUMM_MMXCLI` holds the path to the directory of the MMXcli `bin/` (the
//! repo's `MMXcli`) and `node` is available.

use rumm::serve::handle_line;
use rumm::Engine;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::process::Command;

fn fixture(name: &str) -> String {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join("fixtures").join(name).to_string_lossy().into_owned()
}

/// A process answering `apply` requests, which keeps nothing between them.
struct Session {
    engine: Engine,
    next: u64,
}

impl Session {
    fn on(db: &str) -> Session {
        Session { engine: Engine::load(db).unwrap(), next: 0 }
    }

    fn call(&mut self, mut request: Value) -> Value {
        self.next += 1;
        request["id"] = json!(self.next);
        let line = handle_line(&mut self.engine, &request.to_string(), None);
        let response: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(response["id"], json!(self.next));
        response
    }

    fn apply(&mut self, state: &Value, goal: &str, tactic: &str) -> Value {
        self.apply_with(state, goal, tactic, "")
    }

    fn apply_with(&mut self, state: &Value, goal: &str, tactic: &str, library: &str) -> Value {
        self.call(json!({ "method": "apply", "library_text": library, "state": state, "goal": goal, "tactic": tactic }))
    }
}

fn step(label: &str, expr: &str, reference: Option<&str>, hyps: &[&str]) -> Value {
    json!({ "label": label, "expr": expr, "ref": reference, "hyps": hyps })
}

/// The goal `( ph -> ch )` of `sylex`, with its two hypotheses.
fn sylex() -> Value {
    json!({ "theorem": "sylex", "dv": [], "steps": [
        step("h1", "|- ( ph -> ps )", Some("sylex.1"), &[]),
        step("h2", "|- ( ps -> ch )", Some("sylex.2"), &[]),
        step("qed", "|- ( ph -> ch )", None, &[]),
    ] })
}

fn exprs(open: &Value) -> Vec<String> {
    open.as_array().unwrap().iter().map(|g| g["expr"].as_str().unwrap().to_string()).collect()
}

fn labels(list: &Value) -> Vec<String> {
    list.as_array().unwrap().iter().map(|l| l.as_str().unwrap().to_string()).collect()
}

fn ok(response: &Value) -> &Value {
    assert_eq!(response["ok"], json!(true), "{}", response);
    assert_eq!(response["error"], Value::Null);
    response
}

fn step_of<'a>(state: &'a Value, label: &str) -> &'a Value {
    state["steps"].as_array().unwrap().iter().find(|s| s["label"] == json!(label)).unwrap_or_else(|| panic!("no step {} in {}", label, state))
}

#[test]
fn an_apply_request_returns_what_it_produced_the_new_state_and_the_open_goals() {
    let mut session = Session::on(&fixture("step.mm"));
    let r = session.apply(&sylex(), "qed", "{ apply ~syl ? ? }");
    ok(&r);
    assert_eq!(labels(&r["produced"]), ["s1", "s2"]);
    assert_eq!(exprs(&r["open"]), ["|- ( ph -> &W1 )", "|- ( &W1 -> ch )"]);
    assert_eq!(r["open"][0], json!({ "label": "s1", "expr": "|- ( ph -> &W1 )", "deciders": null }));
    assert_eq!(r["proved"], json!(false));
    assert_eq!(r["warnings"], json!([]));
    // The goal now cites `syl` on the two new goals, which come before it.
    assert_eq!(
        r["state"],
        json!({ "theorem": "sylex", "dv": [], "steps": [
            step("h1", "|- ( ph -> ps )", Some("sylex.1"), &[]),
            step("h2", "|- ( ps -> ch )", Some("sylex.2"), &[]),
            step("s1", "|- ( ph -> &W1 )", None, &[]),
            step("s2", "|- ( &W1 -> ch )", None, &[]),
            step("qed", "|- ( ph -> ch )", Some("syl"), &["s1", "s2"]),
        ] })
    );
    assert_eq!(labels(&r["updated"]), ["qed"]);
}

#[test]
fn a_composite_tactic_keeps_its_progress_up_to_its_leaves() {
    let mut session = Session::on(&fixture("step.mm"));
    let library = "tactics half () { apply ~syl ? ? }\ntactics deeper () { apply ~syl { apply ~id } ? }";
    // `half` reaches `syl` and leaves two goals open.
    let r = session.apply_with(&sylex(), "qed", "{ use half }", library);
    ok(&r);
    assert_eq!(labels(&r["produced"]), ["s1", "s2"]);
    assert_eq!(r["open"].as_array().unwrap().len(), 2);
    assert_eq!(step_of(&r["state"], "qed")["ref"], json!("syl"));
    // `deeper` goes one level further: `id` closes the first goal (binding `&W1` to `ph`), and
    // the second is left open with that binding applied.
    let r = session.apply_with(&sylex(), "qed", "{ use deeper }", library);
    ok(&r);
    assert_eq!(exprs(&r["open"]), ["|- ( ph -> ch )"]);
    let state = &r["state"];
    assert_eq!(step_of(state, "s1")["ref"], json!("id"));
    assert_eq!(step_of(state, "s1")["expr"], json!("|- ( ph -> ph )"));
    assert_eq!(step_of(state, "qed")["hyps"], json!(["s1", "s2"]));
}

#[test]
fn a_tactic_which_does_not_fit_returns_an_error_and_leaves_the_state_unchanged() {
    let mut session = Session::on(&fixture("step.mm"));
    let state = ok(&session.apply(&sylex(), "qed", "{ apply ~syl ? ? }"))["state"].clone();
    // `ax-1` is not the shape of `( &W1 -> ch )`.
    let r = session.apply(&state, "s2", "{ apply ~ax-1 }");
    assert_eq!(r["ok"], json!(false), "{}", r);
    assert_eq!(r["error"]["kind"], json!("unification-failed"));
    assert_eq!(r["state"], state);
    assert_eq!(r["produced"], json!([]));
    assert_eq!(r["updated"], json!([]));
    // The other goals are listed as they were.
    assert_eq!(exprs(&r["open"]), ["|- ( ph -> &W1 )", "|- ( &W1 -> ch )"]);
    // A goal which is not open, one which doesn't exist, a cited statement which is not there.
    assert_eq!(session.apply(&state, "qed", "!")["error"]["kind"], json!("goal-not-open"));
    assert_eq!(session.apply(&state, "nope", "!")["error"]["kind"], json!("unknown-goal"));
    assert_eq!(session.apply(&state, "h1", "!")["error"]["kind"], json!("goal-not-open"));
    let r = session.apply(&state, "s1", "{ apply ~nosuch }");
    assert_eq!(r["error"]["kind"], json!("tactic-parse"));
    assert_eq!(r["state"], state);
}

#[test]
fn a_failed_branch_inside_try_leaves_nothing_behind() {
    let mut session = Session::on(&fixture("step.mm"));
    let plain = session.apply(&sylex(), "qed", "{ apply ~syl ? ? }");
    // The first branch cites `syl`, then fails on its second goal: nothing of it remains, not
    // even the number of the work variable it used.
    let tried = session.apply(&sylex(), "qed", "{ try { apply ~syl ? { apply ~ax-1 } } { apply ~syl ? ? } }");
    ok(&tried);
    assert_eq!(tried["state"], plain["state"]);
    assert_eq!(tried["open"], plain["open"]);
    assert_eq!(exprs(&tried["open"]), ["|- ( ph -> &W1 )", "|- ( &W1 -> ch )"]);
    // When every branch fails, the request fails and the state is the one sent.
    let failed = session.apply(&sylex(), "qed", "{ try { apply ~syl ? { apply ~ax-1 } } { apply ~ax-1 } }");
    assert_eq!(failed["ok"], json!(false));
    assert_eq!(failed["state"], sylex());
}

#[test]
fn a_work_variable_shared_by_two_goals_is_updated_in_the_other() {
    let mut session = Session::on(&fixture("step.mm"));
    let state = ok(&session.apply(&sylex(), "qed", "{ apply ~syl ? ? }"))["state"].clone();
    // A hypothesis binds `&W1` in the first goal; the second is updated, and the first is
    // gone: the steps which cited it cite the hypothesis (by number).
    let r = session.apply(&state, "s1", "!");
    ok(&r);
    assert_eq!(exprs(&r["open"]), ["|- ( ps -> ch )"]);
    assert_eq!(labels(&r["removed"]), ["s1"]);
    assert_eq!(labels(&r["updated"]), ["s2", "qed"]);
    assert_eq!(step_of(&r["state"], "s2")["expr"], json!("|- ( ps -> ch )"));
    assert_eq!(step_of(&r["state"], "qed")["hyps"], json!(["1", "s2"]));
    assert!(r["state"]["steps"].as_array().unwrap().iter().all(|s| s["label"] != json!("s1")));
    // An application binds it too: `id` makes `&W1` be `ph`.
    let r = session.apply(&state, "s2", "{ apply ~id }");
    ok(&r);
    assert_eq!(step_of(&r["state"], "s1")["expr"], json!("|- ( ph -> ch )"));
    assert_eq!(step_of(&r["state"], "s2")["expr"], json!("|- ( ch -> ch )"));
    assert_eq!(step_of(&r["state"], "s2")["ref"], json!("id"));
    assert_eq!(labels(&r["updated"]), ["s2", "s1"]);
    assert_eq!(exprs(&r["open"]), ["|- ( ph -> ch )"]);
    // Then the last goal is a hypothesis-free `syl` of the two: finish with them.
    let r = ok(&session.apply(&r["state"], "s1", "{ apply ~syl ! ! }"))["state"].clone();
    assert!(r["steps"].as_array().unwrap().iter().all(|s| s["ref"] != Value::Null));
}

#[test]
fn a_state_can_run_to_a_complete_proof_over_separate_requests() {
    let mut session = Session::on(&fixture("step.mm"));
    let a = ok(&session.apply(&sylex(), "qed", "{ apply ~syl ? ? }"))["state"].clone();
    let b = ok(&session.apply(&a, "s1", "!"))["state"].clone();
    // A fresh process answers the same: rumm keeps no state.
    let mut other = Session::on(&fixture("step.mm"));
    let c = other.apply(&b, "s2", "!");
    ok(&c);
    assert_eq!(c["proved"], json!(true));
    assert_eq!(c["open"], json!([]));
    assert_eq!(step_of(&c["state"], "qed")["hyps"], json!(["1", "2"]));
}

#[test]
fn decide_returns_its_leaf_open_and_tagged() {
    let mut session = Session::on(&fixture("step.mm"));
    let r = session.apply(&sylex(), "qed", "{ apply ~syl { decide ring-eval } { decide simp lia } }");
    ok(&r);
    assert_eq!(r["open"][0], json!({ "label": "s1", "expr": "|- ( ph -> &W1 )", "deciders": ["ring-eval"] }));
    assert_eq!(r["open"][1], json!({ "label": "s2", "expr": "|- ( &W1 -> ch )", "deciders": ["simp", "lia"] }));
    assert_eq!(step_of(&r["state"], "s1")["deciders"], json!(["ring-eval"]));
    // The tags stay with the state: after another request, they are still reported, and bound
    // work variables are updated.
    let r = session.apply(&r["state"], "s1", "{ decide other }");
    assert_eq!(r["open"][0]["deciders"], json!(["other"]));
    assert_eq!(r["open"][1]["deciders"], json!(["simp", "lia"]));
    // As a named tactic, and with no name at all.
    let r = session.apply_with(&sylex(), "qed", "{ use gate }", "tactics gate () { decide }");
    assert_eq!(r["open"], json!([{ "label": "qed", "expr": "|- ( ph -> ch )", "deciders": [] }]));
}

#[test]
fn a_goal_of_a_new_theorem_may_cite_every_statement_and_exports_the_dv_it_needs() {
    let mut session = Session::on(&fixture("dv.mm"));
    let new = json!({ "theorem": null, "dv": [], "steps": [step("qed", "|- ( ph -> A. x ph )", None, &[])] });
    // `later` is last in the database: only a goal with no position may cite it.
    let r = session.apply(&new, "qed", "{ apply ~later }");
    assert_eq!(r["ok"], json!(false), "{}", r);
    assert_eq!(r["error"]["kind"], json!("unification-failed"));
    let stated = json!({ "theorem": null, "dv": [], "steps": [step("qed", "|- ( ph -> ph )", None, &[])] });
    let r = session.apply(&stated, "qed", "{ apply ~later }");
    ok(&r);
    assert_eq!(r["proved"], json!(true));
    let earlier = json!({ "theorem": "earlier", "dv": [], "steps": [step("qed", "|- ( ph -> ph )", None, &[])] });
    assert_eq!(session.apply(&earlier, "qed", "{ apply ~later }")["error"]["kind"], json!("cited-after-goal"));
    // `ax-5` needs `ph` and `x` disjoint: they are the `$d` of the new theorem.
    let r = session.apply(&new, "qed", "{ apply ~ax-5 }");
    ok(&r);
    assert_eq!(r["proved"], json!(true));
    assert_eq!(r["state"]["dv"], json!([["ph", "x"]]));
    // A theorem of the database must declare it itself.
    let declared = json!({ "theorem": "dvok", "dv": [], "steps": [step("qed", "|- ( ph -> A. x ph )", None, &[])] });
    assert_eq!(ok(&session.apply(&declared, "qed", "{ apply ~ax-5 }"))["state"]["dv"], json!([["ph", "x"]]));
    let undeclared = json!({ "theorem": "dvbad", "dv": [], "steps": [step("qed", "|- ( ph -> A. x ph )", None, &[])] });
    let r = session.apply(&undeclared, "qed", "{ apply ~ax-5 }");
    assert_eq!(r["error"]["kind"], json!("distinct-variable"));
    assert_eq!(r["state"], undeclared);
    // A new theorem has hypotheses of its own: the steps `h<n>`, whatever they cite.
    let with_hyp = json!({ "theorem": null, "dv": [], "steps": [
        step("h1", "|- ph", Some("my.1"), &[]),
        step("h2", "|- ( ph -> ps )", Some("my.2"), &[]),
        step("qed", "|- ps", None, &[]),
    ] });
    let r = ok(&session.apply(&with_hyp, "qed", "{ apply ~ax-mp ! ! }")).clone();
    assert_eq!(r["proved"], json!(true));
    assert_eq!(step_of(&r["state"], "qed")["hyps"], json!(["1", "2"]));
    assert_eq!(step_of(&r["state"], "h1")["ref"], json!("my.1"));
}

#[test]
fn a_state_citing_a_statement_which_is_not_in_the_database_is_refused() {
    let mut session = Session::on(&fixture("step.mm"));
    let state = json!({ "theorem": null, "dv": [], "steps": [
        step("s1", "|- ( ph -> ph )", Some("my-local-theorem"), &[]),
        step("qed", "|- ( ph -> ph )", None, &[]),
    ] });
    let r = session.apply(&state, "qed", "{ apply ~id }");
    assert_eq!(r["ok"], json!(false));
    assert_eq!(r["error"]["kind"], json!("unknown-ref"));
    assert!(r["error"]["message"].as_str().unwrap().contains("my-local-theorem"), "{}", r);
    assert_eq!(r["state"], state);
    // So is a step which does not follow from what it cites.
    let wrong = json!({ "theorem": null, "dv": [], "steps": [
        step("s1", "|- ( ph -> ps )", Some("id"), &[]),
        step("qed", "|- ( ph -> ph )", None, &[]),
    ] });
    assert_eq!(session.apply(&wrong, "qed", "{ apply ~id }")["error"]["kind"], json!("invalid-state"));
}

#[test]
fn new_steps_never_take_a_label_of_the_state_and_work_variables_are_fresh() {
    let mut session = Session::on(&fixture("step.mm"));
    // `s1` and `s2` exist, and `&W7` is in use: the new steps are `s3`, `s4` and the new
    // work variable is `&W8`. A theorem with no database position (`null`) is used.
    let state = json!({ "theorem": null, "dv": [], "steps": [
        step("h1", "|- ( ph -> &W7 )", Some("x.1"), &[]),
        step("s1", "|- ( ph -> ph )", Some("id"), &[]),
        step("s2", "|- ( ph -> ph )", None, &[]),
        step("qed", "|- ( ph -> ch )", None, &[]),
    ] });
    let r = session.apply(&state, "qed", "{ apply ~syl ? ? }");
    ok(&r);
    assert_eq!(labels(&r["produced"]), ["s3", "s4"]);
    assert_eq!(exprs(&r["open"]), ["|- ( ph -> ph )", "|- ( ph -> &W8 )", "|- ( &W8 -> ch )"]);
    // Many work variables at once: the numbering goes on, and the database grows as needed.
    let big = json!({ "theorem": null, "dv": [], "steps": [step("qed", "|- ( &W40 -> ch )", None, &[])] });
    let r = session.apply(&big, "qed", "{ apply ~syl ? ? }");
    assert_eq!(exprs(&r["open"]), ["|- ( &W40 -> &W41 )", "|- ( &W41 -> ch )"]);
    let r = session.apply(&r["state"], "s2", "{ apply ~syl ? ? }");
    assert_eq!(exprs(&r["open"]), ["|- ( &W40 -> &W41 )", "|- ( &W41 -> &W42 )", "|- ( &W42 -> ch )"]);
}

#[test]
fn a_goal_closed_by_a_hypothesis_alone_cannot_be_the_conclusion() {
    let mut session = Session::on(&fixture("step.mm"));
    let state = json!({ "theorem": null, "dv": [], "steps": [
        step("h1", "|- ( ph -> ps )", Some("x.1"), &[]),
        step("qed", "|- ( ph -> ps )", None, &[]),
    ] });
    let r = session.apply(&state, "qed", "!");
    assert_eq!(r["error"]["kind"], json!("goal-is-a-hypothesis"));
    assert_eq!(r["state"], state);
}

/// `proved` is a claim about the whole state: a work variable left in a state with no open
/// goal can't be proved. The request succeeds, and says which work variables are left.
#[test]
fn a_state_with_no_open_goal_and_a_work_variable_left_is_not_complete() {
    let mut session = Session::on(&fixture("step.mm"));
    let state = json!({ "theorem": null, "dv": [], "steps": [step("qed", "|- ( ph -> ( &W1 -> ph ) )", None, &[])] });
    let r = session.apply(&state, "qed", "{ apply ~ax-1 }");
    ok(&r);
    assert_eq!(r["proved"], json!(false), "{}", r);
    assert_eq!(r["open"], json!([]), "{}", r);
    assert_eq!(r["unbound"], json!(["&W1"]), "{}", r);
    assert_eq!(step_of(&r["state"], "qed")["ref"], json!("ax-1"), "{}", r);
    // With an open goal left, a work variable is fine.
    let r = session.apply(&state, "qed", "{ apply ~syl ? ? }");
    ok(&r);
    assert_eq!(r["proved"], json!(false));
}

#[test]
fn a_hypothesis_of_a_theorem_must_be_one_of_its_own() {
    let mut session = Session::on(&fixture("step.mm"));
    let state = json!({ "theorem": "sylex", "dv": [], "steps": [
        step("h1", "|- ( ph -> ps )", Some("syl.1"), &[]),
        step("qed", "|- ( ph -> ch )", None, &[]),
    ] });
    assert_eq!(session.apply(&state, "qed", "{ apply ~syl ? ? }")["error"]["kind"], json!("invalid-state"));
}

/// What must be refused as `invalid-state`, whose message holds `message`.
fn refused(session: &mut Session, state: &Value, goal: &str, tactic: &str, message: &str) {
    let r = session.apply(state, goal, tactic);
    assert_eq!(r["error"]["kind"], json!("invalid-state"), "{}", r);
    assert!(r["error"]["message"].as_str().unwrap().contains(message), "{}", r);
    assert_eq!(r["proved"], json!(false), "{}", r);
}

#[test]
fn a_step_which_depends_on_itself_is_refused() {
    let mut session = Session::on(&fixture("dv.mm"));
    let goal = step("s9", "|- ( ph -> ph )", None, &[]);
    let itself = json!({ "theorem": null, "steps": [step("s1", "|- ph", Some("ax-mp"), &["s1", "s9"]), goal] });
    refused(&mut session, &itself, "s9", "{ apply ~later }", "step s1 depends on itself");
    // Through another step; `s3`, which only cites them, is not the one named.
    let pair = json!({ "theorem": null, "steps": [
        step("s3", "|- ph", Some("ax-mp"), &["s1", "s9"]),
        step("s1", "|- ph", Some("ax-mp"), &["s2", "s9"]),
        step("s2", "|- ph", Some("ax-mp"), &["s1", "s9"]),
        goal,
    ] });
    refused(&mut session, &pair, "s9", "{ apply ~later }", "depends on itself");
    assert!(!message(&session.apply(&pair, "s9", "{ apply ~later }")).contains("s3"));
    // A step may come before those it cites, and be cited twice.
    let forward = json!({ "theorem": null, "steps": [
        step("s1", "|- ( ph -> ph )", Some("ax-mp"), &["s9", "s2"]),
        step("s2", "|- ( ( ph -> ph ) -> ( ph -> ph ) )", Some("later"), &[]),
        goal,
    ] });
    assert_eq!(ok(&session.apply(&forward, "s9", "{ apply ~later }"))["proved"], json!(true));
}

#[test]
fn a_hypothesis_without_a_label_must_still_be_one_of_the_theorem() {
    let mut session = Session::on(&fixture("step.mm"));
    let state = |h2: Value| json!({ "theorem": "sylex", "steps": [
        step("h1", "|- ( ph -> ps )", None, &[]), h2, step("qed", "|- ( ph -> ch )", None, &[]),
    ] });
    let own = state(step("h2", "|- ( ps -> ch )", None, &[]));
    assert_eq!(ok(&session.apply(&own, "qed", "{ apply ~syl ! ! }"))["proved"], json!(true));
    for expr in ["|- ( ps -> ph )", "wff ( ps -> ch )"] {
        refused(&mut session, &state(step("h2", expr, None, &[])), "qed", "{ apply ~syl ? ? }", "step h2 is not a hypothesis");
    }
}

#[test]
fn the_conclusion_must_be_what_the_theorem_states() {
    let mut session = Session::on(&fixture("dv.mm"));
    let state = |label: &str, expr: &str| json!({ "theorem": "later", "steps": [step(label, expr, None, &[])] });
    refused(&mut session, &state("qed", "|- ( ps -> ( ph -> ps ) )"), "qed", "{ apply ~ax-1 }", "not what the theorem states");
    refused(&mut session, &state("qed", "wff ( ph -> ph )"), "qed", "{ apply ~wi }", "not what the theorem states");
    // Without a `qed`, nothing says the theorem is proved.
    let r = session.apply(&state("s1", "|- ( ps -> ( ph -> ps ) )"), "s1", "{ apply ~ax-1 }");
    assert_eq!(ok(&r)["proved"], json!(false), "{}", r);
}

/// `wi` states `wff ( ph -> ps )`: it is no proof of `|- ( ph -> ps )`.
#[test]
fn a_syntax_axiom_proves_no_statement() {
    let mut session = Session::on(&fixture("dv.mm"));
    let state = json!({ "theorem": null, "steps": [
        step("s1", "|- ( ph -> ps )", Some("wi"), &[]), step("qed", "|- ( ph -> ph )", None, &[]),
    ] });
    refused(&mut session, &state, "qed", "{ apply ~later }", "step s1 does not follow from wi");
    let goal = json!({ "theorem": null, "steps": [step("qed", "|- ( ph -> ps )", None, &[])] });
    assert_eq!(session.apply(&goal, "qed", "{ apply ~wi }")["error"]["kind"], json!("step-mismatch"));
}

#[test]
fn cite_later_lifts_the_database_order_in_apply_too() {
    let mut session = Session::on(&fixture("dv.mm"));
    let state = json!({ "theorem": "earlier", "steps": [step("qed", "|- ( ph -> ph )", None, &[])] });
    let request = json!({ "method": "apply", "cite_later": true, "state": state, "goal": "qed", "tactic": "{ apply ~later }" });
    assert_eq!(ok(&session.call(request))["proved"], json!(true));
    // The `$d` of the theorem are still required.
    let state = json!({ "theorem": "dvbad", "steps": [step("qed", "|- ( ph -> A. x ph )", None, &[])] });
    let request = json!({ "method": "apply", "cite_later": true, "state": state, "goal": "qed", "tactic": "{ apply ~ax-5 }" });
    assert_eq!(session.call(request)["error"]["kind"], json!("distinct-variable"));
}

/// `fill_setvars` takes the setvar whose `$d` the theorem declares, also when it is another step
/// of the state which needs it.
#[test]
fn fill_setvars_takes_a_setvar_whose_dv_is_declared_in_a_state() {
    let mut session = Session::on(&fixture("fill_dv.mm"));
    let hyp = step("h1", "|- ph", Some("one.1"), &[]);
    let qed = |reference, hyps: &[&str]| step("qed", "|- ph", reference, hyps);
    let mut fill = |state: Value, goal: &str, tactic: &str| {
        let r = session.call(json!({ "method": "apply", "fill_setvars": true, "state": state, "goal": goal, "tactic": tactic }));
        assert_eq!(ok(&r)["proved"], json!(true), "{}", r);
        assert_eq!(r["state"]["dv"], json!([["ph", "z"]]), "{}", r);
    };
    fill(json!({ "theorem": "one", "steps": [hyp, qed(None, &[])] }), "qed", "{ apply ~dum { apply ~gen ! } }");
    let open = step("s1", "|- A. &S1 ph", None, &[]);
    fill(json!({ "theorem": "one", "steps": [hyp, open, qed(Some("dum"), &["s1"])] }), "s1", "{ apply ~gen ! }");
}

fn batch(script: &str) -> String {
    let dir = std::env::temp_dir().join(format!("rumm-stepwise-{}-{}", std::process::id(), script.len()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("script.rmm"), script.replace("MINI", &fixture("step.mm"))).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_rumm")).arg("script.rmm").current_dir(&dir).output().unwrap();
    String::from_utf8_lossy(&output.stdout).into_owned()
}

/// In batch use `?` still fails a proof, and so does the open goal of a `decide`: nothing
/// returns a state there.
#[test]
fn in_a_batch_run_an_open_goal_fails_the_proof() {
    let out = batch("load \"MINI\"\nproof ~sylex { apply ~syl ! ? with ~wps $ ps $ }\nproof ~sylex { apply ~syl ! { decide ring } with ~wps $ ps $ }\nproof ~sylex { apply ~syl ! ! with ~wps $ ps $ }\n");
    let outcomes: Vec<&str> = out.lines().filter(|l| *l == "Success" || l.starts_with("Failure")).collect();
    assert_eq!(outcomes.len(), 3, "{}", out);
    assert_eq!(outcomes[0], "Failure: Skipped");
    assert!(outcomes[1].starts_with("Failure: OpenGoals(") && outcomes[1].contains("ring"), "{}", outcomes[1]);
    assert_eq!(outcomes[2], "Success");
}

// ---------------------------------------------------------------------------------------------
// The worked sequences on set.mm, checked by an independent verifier.

fn setmm() -> Option<String> {
    match std::env::var("RUMM_SETMM") {
        Ok(path) => Some(path),
        Err(_) => {
            println!("skipped: RUMM_SETMM not set");
            None
        }
    }
}

/// A state as an `.mmp` worksheet, with the header and the `$d` lines `verify-mmp` wants.
fn worksheet(state: &Value) -> String {
    let mut out = format!("$( <MM> <PROOF_ASST> THEOREM={}  LOC_AFTER=? \n\n", state["theorem"].as_str().unwrap());
    for pair in state["dv"].as_array().unwrap() {
        out.push_str(&format!("$d {} {}\n", pair[0].as_str().unwrap(), pair[1].as_str().unwrap()));
    }
    for s in state["steps"].as_array().unwrap() {
        let hyps: Vec<&str> = s["hyps"].as_array().unwrap().iter().map(|h| h.as_str().unwrap()).collect();
        out.push_str(&format!(
            "{}:{}:{} {}\n",
            s["label"].as_str().unwrap(),
            hyps.join(","),
            s["ref"].as_str().expect("a complete state: no open goal"),
            s["expr"].as_str().unwrap()
        ));
    }
    out.push_str("\n$)\n");
    out
}

/// Runs MMXcli's `verify-mmp` on a worksheet, if `RUMM_MMXCLI` says where MMXcli is.
fn verify_independently(setmm: &str, name: &str, state: &Value) {
    let Ok(cli) = std::env::var("RUMM_MMXCLI") else {
        println!("skipped independent verification of {}: RUMM_MMXCLI not set", name);
        return;
    };
    let file: PathBuf = std::env::temp_dir().join(format!("rumm-stepwise-{}-{}.mmp", std::process::id(), name));
    std::fs::write(&file, worksheet(state)).unwrap();
    let output = Command::new("node")
        .arg(Path::new(&cli).join("bin").join("MMXcli.mjs"))
        .args(["verify-mmp", file.to_str().unwrap(), "--db", setmm])
        .output()
        .expect("cannot run node");
    let text = format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    assert!(output.status.success() && text.contains("proved"), "verify-mmp rejected {}:\n{}\n{}", name, worksheet(state), text);
    println!("verify-mmp {}: {}", name, text.trim());
}

/// `rehalfcl` in four requests, binding work variables on the way, and `nfv` which needs a
/// `$d`; each result is a complete proof of a theorem of set.mm.
#[test]
fn worked_sequences_on_setmm() {
    let Some(setmm) = setmm() else { return };
    let mut session = Session::on(&setmm);

    let rehalfcl = json!({ "theorem": "rehalfcl", "dv": [], "steps": [step("qed", "|- ( A e. RR -> ( A / 2 ) e. RR )", None, &[])] });
    let a = ok(&session.apply(&rehalfcl, "qed", "{ apply ~mp3an23 ? ? ? }")).clone();
    assert_eq!(exprs(&a["open"]).len(), 3, "{}", a);
    // The third goal fixes both work variables of the other two.
    let goal = a["open"][2]["label"].as_str().unwrap().to_string();
    let b = ok(&session.apply(&a["state"], &goal, "{ apply ~redivcl }")).clone();
    assert_eq!(exprs(&b["open"]), ["|- 2 e. RR", "|- 2 =/= 0"], "{}", b);
    let first = b["open"][0]["label"].as_str().unwrap().to_string();
    let c = ok(&session.apply(&b["state"], &first, "{ apply ~2re }")).clone();
    let second = c["open"][0]["label"].as_str().unwrap().to_string();
    let d = ok(&session.apply(&c["state"], &second, "{ apply ~2ne0 }")).clone();
    assert_eq!(d["proved"], json!(true), "{}", d);
    assert_eq!(d["open"], json!([]));
    verify_independently(&setmm, "rehalfcl", &d["state"]);

    let nfv = json!({ "theorem": "nfv", "dv": [], "steps": [step("qed", "|- F/ x ph", None, &[])] });
    let a = ok(&session.apply(&nfv, "qed", "{ apply ~nfi ? }")).clone();
    let goal = a["open"][0]["label"].as_str().unwrap().to_string();
    let b = ok(&session.apply(&a["state"], &goal, "{ apply ~ax5ea }")).clone();
    assert_eq!(b["proved"], json!(true), "{}", b);
    assert_eq!(b["state"]["dv"], json!([["ph", "x"]]));
    verify_independently(&setmm, "nfv", &b["state"]);
}

// ---------------------------------------------------------------------------------------------
// A tactic argument left out.

/// `two` declares three tactic parameters and reaches only the first two; `nested` reaches its
/// first through `try`, after a branch which fails on it.
const ARGS_LIBRARY: &str = "tactics two ( @T1 @T2 @T3 ) { apply ~syl @T1 @T2 with ~wps $ ps $ }\n\
    tactics nested ( @T1 @T2 ) { try { apply ~syl @T1 { apply ~ax-1 } } { use two @T1 } }";

/// In a stepwise request a tactic argument left out behaves as `?`; one never reached leaves
/// nothing behind.
#[test]
fn in_a_stepwise_request_a_tactic_argument_left_out_is_an_open_goal() {
    let mut session = Session::on(&fixture("step.mm"));
    for (short, full) in [
        ("{ use two }", "{ use two ? ? ? }"),
        ("{ use two ! }", "{ use two ! ? ? }"),
        ("{ use nested }", "{ use nested ? ? }"),
    ] {
        let a = ok(&session.apply_with(&sylex(), "qed", short, ARGS_LIBRARY)).clone();
        let b = ok(&session.apply_with(&sylex(), "qed", full, ARGS_LIBRARY)).clone();
        assert_eq!(a["state"], b["state"], "{} / {}", short, full);
        assert_eq!(a["produced"], b["produced"], "{} / {}", short, full);
        assert_eq!(a["updated"], b["updated"], "{} / {}", short, full);
        assert_eq!(a["open"], b["open"], "{} / {}", short, full);
    }
    // `@T3` is never reached: two goals, one per argument used, and no third step.
    let r = session.apply_with(&sylex(), "qed", "{ use two }", ARGS_LIBRARY);
    assert_eq!(exprs(&r["open"]), ["|- ( ph -> ps )", "|- ( ps -> ch )"]);
    assert_eq!(labels(&r["produced"]), ["s1", "s2"]);
    assert_eq!(r["state"]["steps"].as_array().unwrap().len(), 5, "{}", r);
    // `!` given for `@T1` closes the first goal by a hypothesis; the left-out `@T2` stays open.
    let r = session.apply_with(&sylex(), "qed", "{ use two ! }", ARGS_LIBRARY);
    assert_eq!(exprs(&r["open"]), ["|- ( ps -> ch )"]);
}

#[test]
fn too_many_tactic_arguments_is_an_error() {
    let mut session = Session::on(&fixture("step.mm"));
    let r = session.apply_with(&sylex(), "qed", "{ use two ? ? ? ? }", ARGS_LIBRARY);
    assert_eq!(r["ok"], json!(false), "{}", r);
    assert!(r["error"]["message"].as_str().unwrap().contains("WrongParameterCount"), "{}", r);
    assert_eq!(r["state"], sylex());
    let r = session.call(json!({ "method": "prove", "library_text": ARGS_LIBRARY, "theorem": "sylex", "tactic": "{ use two ! ! ! ! }" }));
    assert_eq!(r["ok"], json!(false), "{}", r);
    let out = batch(&format!("load \"MINI\"\n{}\nproof ~sylex {{ use two ! ! ! ! }}\n", ARGS_LIBRARY));
    let outcomes: Vec<&str> = out.lines().filter(|l| *l == "Success" || l.starts_with("Failure")).collect();
    assert_eq!(outcomes.len(), 1, "{}", out);
    assert!(outcomes[0].starts_with("Failure: WrongParameterCount"), "{}", out);
}

/// In batch and in the `prove` request a tactic argument left out still fails where it is used.
#[test]
fn outside_a_stepwise_request_a_tactic_argument_left_out_still_fails() {
    let mut session = Session::on(&fixture("step.mm"));
    let prove = |tactic: &str| json!({ "method": "prove", "library_text": ARGS_LIBRARY, "theorem": "sylex", "tactic": tactic });
    assert_eq!(session.call(prove("{ use two ! ! }"))["ok"], json!(true));
    let r = session.call(prove("{ use two ! }"));
    assert_eq!(r["ok"], json!(false), "{}", r);
    let out = batch(&format!("load \"MINI\"\n{}\nproof ~sylex {{ use two ! }}\nproof ~sylex {{ use two ! ! }}\n", ARGS_LIBRARY));
    let outcomes: Vec<&str> = out.lines().filter(|l| *l == "Success" || l.starts_with("Failure")).collect();
    assert_eq!(outcomes.len(), 2, "{}", out);
    assert!(outcomes[0].starts_with("Failure: UnknownTacticsVariable"), "{}", out);
    assert_eq!(outcomes[1], "Success");
}

/// `absval` by set.rmm's `definition ( @T1 @T2 @T3 )` with no argument, gated on `RUMM_SETMM`:
/// the same as with three `?`, `fvmptd` with two open goals, one for `@T1` and one for `@T2`.
#[test]
fn absval_by_definition_with_its_arguments_left_out_on_setmm() {
    let Some(setmm) = setmm() else { return };
    let mut session = Session::on(&setmm);
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let rmm = std::fs::read_to_string(root.join("set.rmm")).unwrap();
    // The library of set.rmm, without its `load` and its first proof (as in `tests/serve.rs`).
    let library: String = rmm
        .lines()
        .filter(|l| !l.starts_with("load ") && !l.starts_with("proof ~rummex1") && !l.starts_with("{ use reals_closure }"))
        .collect::<Vec<_>>()
        .join("\n");
    let absval = json!({ "theorem": "absval", "dv": [], "steps": [
        step("qed", "|- ( A e. CC -> ( abs ` A ) = ( sqrt ` ( A x. ( * ` A ) ) ) )", None, &[]),
    ] });
    let short = ok(&session.apply_with(&absval, "qed", "{ use definition }", &library)).clone();
    let full = ok(&session.apply_with(&absval, "qed", "{ use definition ? ? ? }", &library)).clone();
    assert_eq!(short["state"], full["state"]);
    assert_eq!(short["produced"], full["produced"]);
    assert_eq!(short["open"], full["open"]);
    assert_eq!(step_of(&short["state"], "qed")["ref"], json!("fvmptd"), "{}", short);
    let open = exprs(&short["open"]);
    assert_eq!(open.len(), 2, "{}", short);
    assert_eq!(open[0], "|- ( A e. CC -> A e. CC )");
    assert!(open[1].starts_with("|- ( A e. CC -> ( sqrt ` ") && open[1].ends_with(" e. _V )"), "{}", open[1]);
}

/// A binding made in the first subgoal holds a fresh work variable which the second binds:
/// the third goal has both resolved. `thr` gives `&W1` (its `ps`) to its three goals; `ax-1`
/// closes the first, `( ph -> &W1 )`, binding `&W1` to `( &W2 -> ph )`; the hypothesis closes
/// the second, `( ( &W2 -> ph ) -> ch )`, binding `&W2` to `ps`; the third, `( &W1 -> th )`,
/// is left open as `( ( ps -> ph ) -> th )`.
#[test]
fn a_binding_chain_across_three_subgoals_is_resolved_in_the_last() {
    let mut session = Session::on(&fixture("chain.mm"));
    let state = json!({ "theorem": null, "dv": [], "steps": [
        step("h1", "|- ( ( ps -> ph ) -> ch )", Some("x.1"), &[]),
        step("qed", "|- ( ph -> ( ch -> th ) )", None, &[]),
    ] });
    let r = session.apply(&state, "qed", "{ apply ~thr { apply ~ax-1 } ! ? }");
    ok(&r);
    assert_eq!(exprs(&r["open"]), ["|- ( ( ps -> ph ) -> th )"]);
    let state = &r["state"];
    assert_eq!(step_of(state, "s1")["ref"], json!("ax-1"));
    assert_eq!(step_of(state, "s1")["expr"], json!("|- ( ph -> ( ps -> ph ) )"));
    assert_eq!(step_of(state, "qed")["hyps"], json!(["s1", "1", "s2"]));
    assert!(!r.to_string().contains('&'), "{}", r);
}

fn message(response: &Value) -> &str {
    response["error"]["message"].as_str().unwrap_or_else(|| panic!("no error in {}", response))
}

/// An `apply` which doesn't fit its goal shows its conclusion, the goal, and where they differ.
#[test]
fn a_mismatch_shows_the_conclusion_the_goal_and_the_first_difference() {
    let mut session = Session::on(&fixture("step.mm"));
    let r = session.apply(&sylex(), "qed", "{ apply ~ax-1 }");
    assert_eq!(r["error"]["kind"], json!("unification-failed"));
    assert_eq!(
        message(&r),
        "UnificationFailed: ax-1 concludes ( &W1 -> ( &W2 -> &W1 ) ), which does not match the goal ( ph -> ch ); \
         first difference: ( &W2 -> ph ) against ch"
    );
    // What `with` gave is shown, and the difference is told from what the parts before it bound.
    let r = session.apply(&sylex(), "qed", "{ apply ~id with ~wph $ ps $ }");
    assert_eq!(message(&r), "UnificationFailed: id concludes ( ps -> ps ), which does not match the goal ( ph -> ch ); first difference: ps against ph");
    let r = session.apply(&sylex(), "qed", "{ apply ~id }");
    assert!(message(&r).ends_with("first difference: ph against ch"), "{}", r);
    // The work variables of the state keep their names, and fresh ones come after them.
    let state = ok(&session.apply(&sylex(), "qed", "{ apply ~syl ? ? }"))["state"].clone();
    let r = session.apply(&state, "s2", "{ apply ~ax-1 }");
    assert!(message(&r).contains("ax-1 concludes ( &W2 -> ( &W3 -> &W2 ) ), which does not match the goal ( &W1 -> ch )"), "{}", r);
}

/// The path names each `apply` from the outermost, and the hypothesis it was proving; the goal
/// is shown under what the hypotheses before it bound.
#[test]
fn a_nested_mismatch_gives_its_path() {
    let mut session = Session::on(&fixture("step.mm"));
    let tactic = "{ apply ~syl { apply ~id } { apply ~mp2 ? ? { apply ~syl { apply ~id } { apply ~ax-1 } } with ~wph $ ph $ ~wps $ ps $ } }";
    let r = session.apply(&sylex(), "qed", tactic);
    assert_eq!(r["error"]["kind"], json!("unification-failed"), "{}", r);
    assert!(message(&r).ends_with("; path: syl hypothesis 2 > mp2 hypothesis 3 > syl hypothesis 2 > ax-1"), "{}", r);
    assert!(message(&r).contains("does not match the goal ( ph -> ( ps -> ( ph -> ch ) ) )"), "{}", r);
    // Through a library's tactics as well.
    let library = "tactics inner ( @T ) { apply ~syl ! @T }";
    let r = session.apply_with(&sylex(), "qed", "{ use inner { apply ~ax-1 } }", library);
    assert!(message(&r).ends_with("path: syl hypothesis 2 > ax-1"), "{}", r);
}

/// A mismatch `try` recovers from is not reported.
#[test]
fn a_recovered_mismatch_is_not_reported() {
    let mut session = Session::on(&fixture("step.mm"));
    ok(&session.apply(&sylex(), "qed", "{ try { apply ~ax-1 } { apply ~syl ! ! } }"));
    let r = session.apply(&sylex(), "qed", "{ try { apply ~ax-1 } { apply ~id } }");
    assert_eq!((r["error"]["kind"].as_str(), message(&r)), (Some("no-match-found"), "NoMatchFound"));
}

#[test]
fn path_includes_advance_goals_and_contribute_all_fresh_name_maxima() {
    use std::fs;
    let dir = std::env::temp_dir().join(format!("rumm-includes-apply-{}", std::process::id()));
    fs::create_dir_all(dir.join("sub")).unwrap();
    let root = dir.join("root.rmm");
    let child = dir.join("sub/child.rmm");
    fs::write(&root, "tactics low () { match goal $ &W1 $ ? }\ninclude \"sub/middle.rmm\"\n").unwrap();
    fs::write(dir.join("sub/middle.rmm"), "include \"child.rmm\"\n").unwrap();
    fs::write(&child, "load \"never-open-this.mm\"\nproof ~absent {\n apply ~unknown\n}\nproof ~sylex ?\ntactics bad () { apply ~missing }\ntactics reserve () { match goal $ &W3 $ ? }\ntactics advance () { apply ~syl ? ? }\n").unwrap();
    let mut session = Session::on(&fixture("step.mm"));
    let request = json!({"method":"apply", "library":root, "state":sylex(), "goal":"qed", "tactic":"{ match goal $ ( &W2 -> ch ) $ { use advance } }"});
    let r = session.call(request.clone());
    ok(&r);
    assert_eq!(exprs(&r["open"]), ["|- ( ph -> &W4 )", "|- ( &W4 -> ch )"]);
    let warnings = r["warnings"].as_array().unwrap();
    for directive in ["load", "proof"] {
        let matching: Vec<_> = warnings.iter().filter(|w| w.as_str().unwrap().contains(directive) && w.as_str().unwrap().contains("ignored")).collect();
        assert_eq!(matching.len(), if directive == "proof" { 2 } else { 1 }, "{}", r);
        assert!(matching.iter().all(|w| w.as_str().unwrap().contains("child.rmm")), "{}", r);
    }
    assert!(warnings.iter().any(|w| w.as_str().unwrap().contains("tactics bad skipped: the database has no ~missing")), "{}", r);
    let mut larger = request.clone();
    // Keep a valid state and put the larger work variable in its open goal.
    larger["state"] = json!({"theorem":null,"dv":[],"steps":[step("qed", "|- ( &W8 -> ch )", None, &[])]});
    let r = session.call(larger);
    ok(&r);
    assert_eq!(exprs(&r["open"]), ["|- ( &W8 -> &W9 )", "|- ( &W9 -> ch )"]);
    let mut larger = request;
    larger["tactic"] = json!("{ match goal $ ( &W12 -> ch ) $ { use advance } }");
    let r = session.call(larger);
    ok(&r);
    assert_eq!(exprs(&r["open"]), ["|- ( ph -> &W13 )", "|- ( &W13 -> ch )"]);
    assert!(Path::new("tests/fixtures/id.rmm").is_file());
    for operand in ["tests/fixtures/id.rmm".to_string(), "tests/fixtures/no-such.rmm".to_string(), child.display().to_string(), dir.join("missing.rmm").display().to_string()] {
        let r = session.apply_with(&sylex(), "qed", "{ apply ~syl ? ? }", &format!("include \"{operand}\""));
        assert_eq!(r["error"]["kind"], "library-parse", "{}", r);
        let message = r["error"]["message"].as_str().unwrap();
        assert!(message.contains("include requires a file library") && message.contains("use library"), "{}", r);
        assert!(!message.contains("cannot include"), "{}", r);
    }
    fs::remove_dir_all(dir).unwrap();
}
