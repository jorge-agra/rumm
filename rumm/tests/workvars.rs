//! Work variables (epic 0601): search tactics which drop what a failed branch bound, `$d` over
//! work variables, leftover work variables as a result, pattern variables per activation.
//! Stepwise requests over the small fixtures of `tests/fixtures`.

use rumm::serve::handle_line;
use rumm::Engine;
use serde_json::{json, Value};
use std::path::Path;

fn fixture(name: &str) -> String {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join("fixtures").join(name).to_string_lossy().into_owned()
}

struct Session {
    engine: Engine,
}

impl Session {
    fn on(db: &str) -> Session {
        Session { engine: Engine::load(&fixture(db)).unwrap() }
    }

    fn apply_with(&mut self, state: &Value, goal: &str, tactic: &str, library: &str) -> Value {
        let request = json!({ "id": 1, "method": "apply", "library_text": library, "state": state, "goal": goal, "tactic": tactic });
        serde_json::from_str(&handle_line(&mut self.engine, &request.to_string(), None)).unwrap()
    }

    fn apply(&mut self, state: &Value, goal: &str, tactic: &str) -> Value {
        self.apply_with(state, goal, tactic, "")
    }
}

fn step(label: &str, expr: &str, reference: Option<&str>, hyps: &[&str]) -> Value {
    json!({ "label": label, "expr": expr, "ref": reference, "hyps": hyps })
}

fn ok(response: &Value) -> &Value {
    assert_eq!(response["ok"], json!(true), "{}", response);
    response
}

fn step_of<'a>(state: &'a Value, label: &str) -> &'a Value {
    state["steps"].as_array().unwrap().iter().find(|s| s["label"] == json!(label)).unwrap_or_else(|| panic!("no step {} in {}", label, state))
}

fn exprs(open: &Value) -> Vec<String> {
    open.as_array().unwrap().iter().map(|g| g["expr"].as_str().unwrap().to_string()).collect()
}

/// A `try` whose first branch binds a work variable it made, then fails, leaves nothing to the
/// second: the second branch's fresh work variable is unbound, and named as the first fresh one
/// of the run (`&W1`).
#[test]
fn a_failed_try_branch_leaves_no_binding_and_no_fresh_number() {
    let mut session = Session::on("step.mm");
    let state = json!({ "theorem": null, "dv": [], "steps": [step("qed", "|- ( ph -> ch )", None, &[])] });
    // `syl`'s `ps` is fresh; `id` binds it to `ph` in the first branch, which then fails on `!`.
    let r = session.apply(&state, "qed", "{ try { apply ~syl { apply ~id } ! } { apply ~syl ? ? } }");
    ok(&r);
    assert_eq!(exprs(&r["open"]), ["|- ( ph -> &W1 )", "|- ( &W1 -> ch )"], "{}", r);
}

/// `find` drops what a candidate bound when the candidate fails. The first candidate, `c1`, binds
/// the goal's `&W1` to `( ps -> ps )` while proving its second hypothesis, and fails on its first;
/// the second, `k2`, then proves the goal with `id`, which needs `&W1` unbound.
#[test]
fn a_failed_find_candidate_leaves_no_binding_to_the_next() {
    let mut session = Session::on("findleak.mm");
    let state = json!({ "theorem": null, "dv": [], "steps": [step("qed", "|- ( &W1 -> ps )", None, &[])] });
    let r = session.apply(&state, "qed", "{ find { apply ~k2 } goal { apply ~id } }");
    ok(&r);
    assert_eq!(step_of(&r["state"], "qed")["ref"], json!("id"), "{}", r);
    assert_eq!(step_of(&r["state"], "qed")["expr"], json!("|- ( ps -> ps )"), "{}", r);
    assert_eq!(r["proved"], json!(true), "{}", r);
}

/// A `$d` pair of a citation which holds a work variable is decided once the variable is bound:
/// `ax-5` (`$d x ph`) is cited with its `ph` a work variable, which `ax-1` then binds to
/// `x = y`. The binding is rejected there, so `try` moves on to `ax-5alt` (no `$d`).
#[test]
fn a_distinct_variable_pair_is_checked_when_its_work_variable_is_bound() {
    let mut session = Session::on("dv.mm");
    let state = json!({ "theorem": null, "dv": [], "steps": [step("qed", "|- ( ps -> ( x = y -> A. x x = y ) )", None, &[])] });
    let alone = session.apply(&state, "qed", "{ apply ~ax-mp { apply ~ax-5 } { apply ~ax-1 } }");
    assert_eq!(alone["ok"], json!(false), "{}", alone);
    assert_eq!(alone["error"]["kind"], json!("distinct-variable"), "{}", alone);
    let r = session.apply(
        &state,
        "qed",
        "{ try { apply ~ax-mp { apply ~ax-5 } { apply ~ax-1 } } { apply ~ax-mp { apply ~ax-5alt } { apply ~ax-1 } } }",
    );
    ok(&r);
    let cited: Vec<&Value> = r["state"]["steps"].as_array().unwrap().iter().map(|s| &s["ref"]).collect();
    assert!(cited.contains(&&json!("ax-5alt")) && !cited.contains(&&json!("ax-5")), "{}", r);
}

/// Pattern variables (regression gates from 0601aa): a frame variable of a `match` pattern which
/// nothing has bound is bound to the part of the goal it faces, and is in scope for the arm.
#[test]
fn a_match_pattern_binds_its_frame_variables() {
    let mut session = Session::on("step.mm");
    let state = json!({ "theorem": null, "dv": [], "steps": [step("qed", "|- ( ( ch -> ch ) -> ( ch -> ch ) )", None, &[])] });
    // `ps` is `( ch -> ch )` in the arm: `id` with its `ph` given as `ps` proves the goal.
    let r = session.apply(&state, "qed", "{ match goal $ ( ph -> ps ) $ { apply ~id with ~wph $ ps $ } }");
    ok(&r);
    assert_eq!(step_of(&r["state"], "qed")["ref"], json!("id"), "{}", r);
    assert_eq!(r["proved"], json!(true), "{}", r);
}

/// A library tactic's pattern names are its own: the same tactic written with `&W1`/`&W2` or with
/// `&W8`/`&W9` gives the same state on a goal which holds the state's own `&W1`.
#[test]
fn a_library_pattern_name_is_not_the_states_work_variable() {
    let mut session = Session::on("step.mm");
    let state = json!({ "theorem": "sylex", "dv": [], "steps": [
        step("h1", "|- ( ph -> ps )", Some("sylex.1"), &[]),
        step("h2", "|- ( ps -> ch )", Some("sylex.2"), &[]),
        step("s1", "|- ( ph -> &W1 )", None, &[]),
        step("s2", "|- ( &W1 -> ch )", None, &[]),
        step("qed", "|- ( ph -> ch )", Some("syl"), &["s1", "s2"]),
    ] });
    for goal in ["s1", "s2"] {
        let low = session.apply_with(&state, goal, "{ use t }", "tactics t ( ) { match goal $ ( &W2 -> &W1 ) $ { apply ~a1i ! with ~wph $ &W1 $ } $ ( &W1 -> &W2 ) $ { apply ~id } }");
        let high = session.apply_with(&state, goal, "{ use t }", "tactics t ( ) { match goal $ ( &W9 -> &W8 ) $ { apply ~a1i ! with ~wph $ &W8 $ } $ ( &W8 -> &W9 ) $ { apply ~id } }");
        assert_eq!(low["ok"], high["ok"], "{}\n{}", low, high);
        assert_eq!(low["state"], high["state"], "{}\n{}", low, high);
        assert_eq!(low["open"], high["open"], "{}\n{}", low, high);
    }
}

/// A tactic which calls itself through `use` gets its pattern variables afresh at each depth: the
/// inner `match` is not bound by the outer one's `&W1`.
#[test]
fn a_recursive_use_has_its_own_pattern_variables_at_each_depth() {
    let mut session = Session::on("step.mm");
    let state = json!({ "theorem": "syl3", "dv": [], "steps": [
        step("h1", "|- ( ph -> ps )", Some("syl3.1"), &[]),
        step("h2", "|- ( ps -> ch )", Some("syl3.2"), &[]),
        step("h3", "|- ( ch -> th )", Some("syl3.3"), &[]),
        step("qed", "|- ( ph -> th )", None, &[]),
    ] });
    let library = "tactics chain ( ) { try ! { match goal $ ( &W1 -> &W2 ) $ { apply ~syl ! { use chain } } } }";
    let r = session.apply_with(&state, "qed", "{ use chain }", library);
    ok(&r);
    assert_eq!(r["proved"], json!(true), "{}", r);
}
