//! Tactic tags and `usetag`, the definitions skipped for a missing label, and the closure library
//! `closure-setmm.rmm`. None needs set.mm, except the tests which say so: they run only
//! when `RUMM_SETMM` holds the path to a set.mm.

use rumm::serve::handle_line;
use rumm::Engine;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::process::Command;

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join("fixtures")
}

fn engine() -> Engine {
    Engine::load(&fixtures().join("step.mm").to_string_lossy()).unwrap()
}

fn call(engine: &mut Engine, request: Value) -> Value {
    serde_json::from_str(&handle_line(engine, &request.to_string(), None)).unwrap()
}

/// Applies `tactic` to `goal`, a new theorem with the given hypotheses.
fn apply(engine: &mut Engine, library: &str, goal: &str, hypotheses: &[&str], tactic: &str) -> Value {
    let mut steps: Vec<Value> = hypotheses
        .iter()
        .enumerate()
        .map(|(i, h)| json!({ "label": format!("h{}", i + 1), "expr": format!("|- {}", h), "ref": format!("x.{}", i + 1), "hyps": [] }))
        .collect();
    steps.push(json!({ "label": "qed", "expr": format!("|- {}", goal), "ref": null, "hyps": [] }));
    let state = json!({ "theorem": null, "dv": [], "steps": steps });
    call(engine, json!({ "id": 1, "method": "apply", "library_text": library, "state": state, "goal": "qed", "tactic": tactic }))
}

fn proved(r: &Value) {
    assert_eq!(r["proved"], json!(true), "{}", r);
}

/// The statement the goal cites once proved.
fn cited(r: &Value) -> &str {
    let steps = r["state"]["steps"].as_array().unwrap();
    steps.iter().find(|s| s["label"] == json!("qed")).unwrap()["ref"].as_str().unwrap()
}

fn kind(r: &Value) -> &str {
    r["error"]["kind"].as_str().unwrap_or_else(|| panic!("no error in {}", r))
}

#[test]
fn a_tactics_may_have_one_or_several_tags() {
    let mut engine = engine();
    let library = "tactics one () tags [a] { apply ~id }\ntactics two () tags [b, c.d, b] /* twice */ { apply ~ax-1 }";
    proved(&apply(&mut engine, library, "( ph -> ph )", &[], "{ usetag a }"));
    for tag in ["b", "c.d"] {
        proved(&apply(&mut engine, library, "( ph -> ( ps -> ph ) )", &[], &format!("{{ usetag {} }}", tag)));
    }
    // `tags` is a word like another elsewhere, and a tagged tactics can still be used by name.
    proved(&apply(&mut engine, "tactics tags () tags [tags] { apply ~id }", "( ph -> ph )", &[], "{ use tags }"));
}

#[test]
fn malformed_tags_are_refused() {
    let mut engine = engine();
    for (library, message) in [
        ("tactics t ( @T ) tags [a] { apply ~a1i @T }", "Tactics t has parameters"),
        ("tactics t () tags [] { apply ~id }", "A tag name"),
        ("tactics t () tags [a,] { apply ~id }", "A tag name"),
        ("tactics t () tags [a b] { apply ~id }", "',' or ']'"),
        ("tactics t () tags a { apply ~id }", "SquareBracketOpen"),
        ("tactics t () tags [a { apply ~id }", "',' or ']'"),
    ] {
        let r = apply(&mut engine, library, "( ph -> ph )", &[], "{ use t }");
        assert_eq!(kind(&r), "library-parse", "{}: {}", library, r);
        assert!(r["error"]["message"].as_str().unwrap().contains(message), "{}: {}", library, r);
    }
    for tactic in ["{ usetag }", "{ usetag a b }", "{ usetag ~id }"] {
        assert_eq!(kind(&apply(&mut engine, "", "( ph -> ph )", &[], tactic)), "tactic-parse");
    }
}

/// `( ph -> ( ps -> ph ) )` is proved by both tactics: the first defined wins, whatever its name.
#[test]
fn candidates_are_tried_in_definition_order_up_to_the_first_success() {
    let mut engine = engine();
    let goal = "( ph -> ( ps -> ph ) )";
    let direct = "tactics DIRECT () tags [t] { apply ~ax-1 }\n";
    let detour = "tactics DETOUR () tags [t] { apply ~syl { apply ~id } { apply ~ax-1 } }\n";
    let failing = "tactics FAILING () tags [t] { apply ~syl { apply ~id } { apply ~id } }\n";
    for (a, b) in [("z", "a"), ("a", "z")] {
        let library = |first: &str, second: &str| format!("{}{}{}", failing, first, second).replace("DIRECT", a).replace("DETOUR", b);
        assert_eq!(cited(&apply(&mut engine, &library(direct, detour), goal, &[], "{ usetag t }")), "ax-1");
        assert_eq!(cited(&apply(&mut engine, &library(detour, direct), goal, &[], "{ usetag t }")), "syl");
    }
    // A name defined twice: the last definition, in the place of the first.
    let library = format!("{}{}tactics DIRECT () tags [t] {{ apply ~a1i ! }}\n", direct, detour);
    assert_eq!(cited(&apply(&mut engine, &library, "( ph -> ( ps -> ph ) )", &["( ps -> ph )"], "{ usetag t }")), "a1i");
    // The tactics after the first success don't start.
    let trace = std::sync::Arc::new(std::sync::Mutex::new(String::new()));
    let sink = trace.clone();
    let request = json!({ "method": "prove", "library_text": format!("{}{}", direct, detour), "theorem": "ax-1", "tactic": "{ usetag t }", "cite_later": true });
    let r = handle_line(&mut engine, &request.to_string(), Some(std::sync::Arc::new(move |l: &str| sink.lock().unwrap().push_str(&format!("{}\n", l)))));
    assert!(r.contains("\"ok\":true"), "{}", r);
    let trace = trace.lock().unwrap();
    assert!(trace.contains("Trying DIRECT") && !trace.contains("Trying DETOUR"), "{}", trace);
}

#[test]
fn a_usetag_which_finds_nothing_fails_as_any_tactics() {
    let mut engine = engine();
    let library = "tactics no1 () tags [no] { apply ~ax-1 }\ntactics no2 () tags [no] !";
    let r = apply(&mut engine, library, "( ph -> ph )", &[], "{ usetag nobody }");
    assert_eq!(kind(&r), "unknown-tag");
    assert!(r["error"]["message"].as_str().unwrap().contains("nobody"), "{}", r);
    assert_eq!(kind(&apply(&mut engine, library, "( ph -> ph )", &[], "{ usetag no }")), "no-match-found");
    for tag in ["nobody", "no"] {
        proved(&apply(&mut engine, library, "( ph -> ph )", &[], &format!("{{ try {{ usetag {} }} {{ apply ~id }} }}", tag)));
    }
}

/// `wrap` strips an antecedent and leaves the rest to its tag, where `leaf` ends.
#[test]
fn a_tagged_tactics_may_use_its_tag_for_its_subgoals() {
    let mut engine = engine();
    let library = "tactics leaf () tags [t] !\ntactics wrap () tags [t] { apply ~a1i { usetag t } }";
    let r = apply(&mut engine, library, "( ph -> ( ps -> ch ) )", &["ch"], "{ usetag t }");
    proved(&r);
    assert_eq!(cited(&r), "a1i");
    // In a `prove` request too.
    let r = call(&mut engine, json!({ "method": "prove", "library_text": library, "theorem": "a1i", "tactic": "{ usetag t }", "cite_later": true }));
    assert_eq!(r["ok"], json!(true), "{}", r);
}

/// Tactics which come back to the goal of their own tag fail at once, even when there are several
/// (each would start all of them again at each level); ones whose goal grows stop at the limit.
#[test]
fn a_tactics_which_calls_its_own_tag_stops() {
    let mut engine = engine();
    let same = "tactics x () tags [t] { usetag t }\ntactics y () tags [t] { usetag t }\ntactics z () tags [t] { apply ~ax-mp { usetag t } { usetag t } }";
    assert_eq!(kind(&apply(&mut engine, same, "( ph -> ps )", &[], "{ usetag t }")), "no-match-found");
    let growing = "tactics grow () tags [t] { apply ~ax-mp ? { usetag t } }";
    assert!(["no-match-found", "depth-limit-exceeded"].contains(&kind(&apply(&mut engine, growing, "ph", &[], "{ usetag t }"))));
    // The depth limit counts each `usetag`.
    let deep = "tactics leaf () tags [t] !\ntactics wrap () tags [t] { apply ~a1i { usetag t } }";
    let goal = "( ph -> ( ph -> ( ph -> ( ph -> ( ph -> ch ) ) ) ) )";
    proved(&apply(&mut engine, deep, goal, &["ch"], "{ usetag t }"));
    let r = call(&mut engine, json!({ "method": "apply", "library_text": deep, "goal": "qed", "tactic": "{ usetag t }", "max_depth": 5,
        "state": { "theorem": null, "steps": [{ "label": "h1", "expr": "|- ch", "ref": "x.1" }, { "label": "qed", "expr": format!("|- {}", goal) }] } }));
    assert_eq!(kind(&r), "no-match-found", "{}", r);
}

#[test]
fn a_definition_citing_a_missing_label_is_skipped_with_a_warning() {
    let mut engine = engine();
    let library = "tactics bad () tags [t] { try { apply ~nosuch } { apply ~id } { apply ~other with ~wnone $ ph $ } { apply ~nosuch } }\ntactics good () tags [t] { apply ~id }";
    for tactic in ["{ usetag t }", "{ use good }"] {
        let r = apply(&mut engine, library, "( ph -> ph )", &[], tactic);
        proved(&r);
        assert_eq!(r["warnings"], json!(["<library_text>: tactics bad skipped: the database has no ~nosuch, ~other, ~wnone"]));
    }
    assert_eq!(kind(&apply(&mut engine, library, "( ph -> ph )", &[], "{ use bad }")), "unknown-tactics");
    // A missing label in the request's tactic is an error, and so is any other fault of a library.
    assert_eq!(kind(&apply(&mut engine, library, "( ph -> ph )", &[], "{ apply ~nosuch }")), "tactic-parse");
    for library in ["tactics t () { apply ~nosuch", "tactics t () { apply ~nosuch ] }", "tactics t () { nosuch ~id }", "proof ~nosuch { apply ~id }"] {
        assert_eq!(kind(&apply(&mut engine, library, "( ph -> ph )", &[], "{ apply ~id }")), "library-parse", "{}", library);
    }
}

/// On the command line the warning goes to stderr, and the proofs run.
#[test]
fn a_script_including_a_skipped_definition_still_runs() {
    let dir = std::env::temp_dir().join(format!("rumm-tags-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let script = dir.join("skip.rmm");
    let db = fixtures().join("step.mm");
    std::fs::write(dir.join("library.rmm"), "tactics bad () { apply ~nosuch }\ntactics good () tags [t] { apply ~a1i ! }\n").unwrap();
    std::fs::write(&script, format!("load \"{}\"\ninclude \"library.rmm\"\nproof ~a1i {{ usetag t }}\n", db.display())).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_rumm")).args(["--quiet", "--cite-later"]).arg(&script).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let (out, err) = (String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    assert!(output.status.success() && out.contains("Success"), "{}{}", out, err);
    assert!(err.contains("library.rmm: tactics bad skipped: the database has no ~nosuch"), "{}", err);
}

// ── The closure library ─────────────────────────────────────────────────────

fn closure_library() -> String {
    std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../closure-setmm.rmm")).unwrap()
}

fn setmm() -> Option<String> {
    let path = std::env::var("RUMM_SETMM").ok();
    if path.is_none() {
        println!("skipped: RUMM_SETMM not set");
    }
    path
}

/// Each constant and projection is a tactics of its own: one which lacks its label costs nothing
/// else (here everything but `id`, `simpl`... is missing).
#[test]
fn the_closure_library_loads_on_a_database_which_lacks_its_labels() {
    let mut engine = engine();
    let r = apply(&mut engine, &closure_library(), "( ph -> ph )", &[], "{ usetag closure }");
    proved(&r);
    assert_eq!(cited(&r), "id");
    assert!(r["warnings"].as_array().unwrap().iter().any(|w| w == "<library_text>: tactics closure_fact_0re skipped: the database has no ~0re"), "{}", r);
}

/// Gated on `RUMM_SETMM`.
#[test]
fn the_closure_library_proves_membership_on_setmm() {
    let Some(setmm) = setmm() else { return };
    let mut engine = Engine::load(&setmm).unwrap();
    let library = closure_library();
    let goals: [(&str, &[&str]); 6] = [
        ("( ( A e. CC /\\ B e. CC ) -> ( ( A x. B ) - ( A + 3 ) ) e. CC )", &[]),
        ("( ph -> ( ( A ^ 2 ) + -u 1 ) e. CC )", &["( ph -> A e. CC )"]),
        ("( ph -> ( A / B ) e. CC )", &["( ph -> A e. CC )", "( ph -> B e. CC )", "( ph -> B =/= 0 )"]),
        ("( ph -> ( A + 2 ) e. CC )", &["( ph -> A e. RR )"]),
        ("( ph -> ( abs ` ( A x. _i ) ) e. RR )", &["( ph -> A e. CC )"]),
        ("A e. CC", &["A e. NN0"]),
    ];
    for (goal, hypotheses) in goals {
        let r = apply(&mut engine, &library, goal, hypotheses, "{ usetag closure }");
        proved(&r);
        assert_eq!(r["warnings"], json!([]), "{}", r);
    }
    // Goals it can't prove fail, soon, and open ones don't run away.
    let r = apply(&mut engine, &library, "( ph -> ( ( A + F ) x. ( A + F ) ) e. CC )", &["( ph -> A e. CC )"], "{ usetag closure }");
    assert_eq!(kind(&r), "no-match-found");
    apply(&mut engine, &library, "( ph -> ( &C1 + F ) e. CC )", &["( ph -> A e. CC )"], "{ usetag closure }");
}

/// A set.mm without `5cn` and `5re` only loses that constant. Gated on `RUMM_SETMM`.
#[test]
fn a_missing_constant_costs_only_itself_on_setmm() {
    let Some(setmm) = setmm() else { return };
    let mut text = std::fs::read_to_string(&setmm).unwrap();
    for label in ["5cn", "5re"] {
        for end in [" ", "\n"] {
            text = text.replace(&format!(" {}{}", label, end), &format!(" {}x{}", label, end));
        }
    }
    let path = std::env::temp_dir().join(format!("rumm-no5-{}.mm", std::process::id()));
    std::fs::write(&path, text).unwrap();
    let loaded = Engine::load(&path.to_string_lossy());
    let _ = std::fs::remove_file(&path);
    let mut engine = loaded.unwrap();
    let r = apply(&mut engine, &closure_library(), "( ph -> ( 4 + ( A x. 6 ) ) e. CC )", &["( ph -> A e. CC )"], "{ usetag closure }");
    proved(&r);
    let skipped = ["<library_text>: tactics closure_fact_5re skipped: the database has no ~5re", "<library_text>: tactics closure_fact_5cn skipped: the database has no ~5cn"];
    assert_eq!(r["warnings"], json!(skipped), "{}", r);
    assert_eq!(kind(&apply(&mut engine, &closure_library(), "( ph -> 5 e. CC )", &[], "{ usetag closure }")), "no-match-found");
}
