use crate::lang::TacticsExpression;
use crate::context::{Context, TraceSink};
use crate::error::Result;
use crate::lang::TacticsDict;
use crate::lang::{instantiate, Db, Display, Subst, Term};
use crate::parser::{Parse, Parser};
use crate::tactics::TacticsError;
use core::fmt::Formatter;
use std::collections::BTreeSet;
use metamath_rs::formula::Substitutions;
use metamath_rs::proof::ProofTreeArray;
use metamath_rs::Label;

#[derive(Clone)]
/// One step in a proof. The work variables its results hold are bound by the `Subst` the
/// tactics returned along with it (see `ProofStep::instantiate`).
pub enum ProofStep {
    Apply {
        apply: Label,
        apply_on: Box<[ProofStep]>,
        result: Term,
        substitutions: Box<Substitutions>,
    },
    Hyp {
        label: Label,
        result: Term,
    },
    /// A goal left open (stepwise mode, or `decide`): nothing proves it yet. `deciders`
    /// are the names a `{ decide ... }` tagged it with.
    Open {
        result: Term,
        deciders: Option<Vec<String>>,
    },
}

impl ProofStep {
    pub fn apply(
        apply: Label,
        apply_on: Box<[ProofStep]>,
        result: Term,
        substitutions: Box<Substitutions>,
    ) -> Self {
        ProofStep::Apply { apply, apply_on, result, substitutions }
    }

    pub fn hyp(label: Label, result: Term) -> Self {
        ProofStep::Hyp { label, result }
    }

    /// A goal left open.
    pub fn open(result: Term, deciders: Option<Vec<String>>) -> Self {
        ProofStep::Open { result, deciders }
    }

    pub fn result(&self) -> &Term {
        match self {
            ProofStep::Apply { result: r, .. } => r,
            ProofStep::Hyp { result: r, .. } => r,
            ProofStep::Open { result: r, .. } => r,
        }
    }

    /// Whether some leaf of the proof is an open goal.
    pub fn has_open_goals(&self) -> bool {
        match self {
            ProofStep::Open { .. } => true,
            ProofStep::Apply { apply_on, .. } => apply_on.iter().any(|s| s.has_open_goals()),
            ProofStep::Hyp { .. } => false,
        }
    }

    /// The open goals of the proof, in order, with their deciders.
    pub fn open_goals(&self) -> Vec<(&Term, &Option<Vec<String>>)> {
        match self {
            ProofStep::Open { result, deciders } => vec![(result, deciders)],
            ProofStep::Apply { apply_on, .. } => apply_on.iter().flat_map(|s| s.open_goals()).collect(),
            ProofStep::Hyp { .. } => vec![],
        }
    }

    /// The same proof with the bindings of `subst` resolved in every result. The statement
    /// instances (`substitutions`) are formulas, written with the metavariables of the work
    /// variables: `bindings` (from `Context::bindings`) resolves them.
    pub fn instantiate(&self, subst: &Subst, bindings: &Substitutions) -> ProofStep {
        match self {
            ProofStep::Apply { apply, apply_on, result, substitutions } => {
                let mut substituted = Substitutions::new();
                for (label, formula) in substitutions.iter() {
                    substituted.insert(*label, formula.substitute(bindings));
                }
                ProofStep::Apply {
                    apply: *apply,
                    apply_on: apply_on.iter().map(|s| s.instantiate(subst, bindings)).collect(),
                    result: instantiate(result, subst),
                    substitutions: Box::new(substituted),
                }
            }
            ProofStep::Hyp { label, result } => ProofStep::Hyp { label: *label, result: instantiate(result, subst) },
            ProofStep::Open { result, deciders } => {
                ProofStep::Open { result: instantiate(result, subst), deciders: deciders.clone() }
            }
        }
    }

    fn add_to_proof_tree_array(
        &self,
        stack_buffer: &mut Vec<u8>,
        arr: &mut ProofTreeArray,
        context: &Context,
    ) -> Option<usize> {
        let db = &context.db;
    	match self {
    		ProofStep::Apply { apply, apply_on, result, substitutions, .. } => {
		        let hyps = apply_on
		            .iter()
		            .map(|step| step.add_to_proof_tree_array(stack_buffer, arr, context))
		            .flatten()
		            .collect();
                let typecode = db.get_theorem_formulas(*apply)?.0.get_typecode();
		        db.build_proof_step(
		            *apply,
		            db.retype(&context.formula_of(result).ok()?, typecode),
		            hyps,
		            &substitutions,
		            stack_buffer,
		            arr,
		        )
    		},
    		ProofStep::Hyp { label, result, .. } => {
                let typecode = db.statement_typecode(*label);
                db.build_proof_hyp(
                    *label,
                    db.retype(&context.formula_of(result).ok()?, typecode),
                    stack_buffer,
                    arr,
                )
    		},
    		// A proof with open goals is not exported (see `Script::run_proof`).
    		ProofStep::Open { .. } => None,
    	}
    }

    /// The metavariables left in the finished proof, in its conclusions and in the
    /// substitutions of its citations. A proof which has some is not complete.
    pub fn unresolved_metavariables(&self, context: &Context) -> BTreeSet<String> {
        let mut found = BTreeSet::new();
        self.collect_metavariables(context, &mut found);
        found
    }

    fn collect_metavariables(&self, context: &Context, found: &mut BTreeSet<String>) {
        let db = &context.db;
        if let Ok(formula) = context.formula_of(self.result()) {
            db.metavariables_in(&formula, found);
        }
        if let ProofStep::Apply { apply_on, substitutions, .. } = self {
            for (_, formula) in substitutions.iter() {
                db.metavariables_in(formula, found);
            }
            for step in apply_on.iter() {
                step.collect_metavariables(context, found);
            }
        }
    }

    /// Checks the `$d` constraints of every citation of the proof against the frame of
    /// `theorem`, which the substitutions of the finished proof allow to settle, and returns
    /// the `$d` the proof needs, as pairs of variable names.
    pub fn distinct_variables(&self, db: &Db, theorem: Option<Label>) -> std::result::Result<BTreeSet<(String, String)>, TacticsError> {
        let mut needed = BTreeSet::new();
        self.collect_distinct_variables(db, theorem, &Substitutions::new(), &mut needed)?;
        Ok(needed)
    }

    fn collect_distinct_variables(
        &self,
        db: &Db,
        theorem: Option<Label>,
        bindings: &Substitutions,
        needed: &mut BTreeSet<(String, String)>,
    ) -> std::result::Result<(), TacticsError> {
        if let ProofStep::Apply { apply, apply_on, substitutions, .. } = self {
            db.check_distinct(theorem, *apply, substitutions, bindings, needed)?;
            for step in apply_on.iter() {
                step.collect_distinct_variables(db, theorem, bindings, needed)?;
            }
        }
        Ok(())
    }

    pub fn as_proof_tree_array(&self, context: &Context) -> ProofTreeArray {
        let mut arr = ProofTreeArray::default();
        let mut stack_buffer = vec![];
        arr.qed = self
            .add_to_proof_tree_array(&mut stack_buffer, &mut arr, context)
            .unwrap();
        arr
    }
}

pub struct ProofDefinition {
    theorem: Label,
    tactics: TacticsExpression,
}

impl Display for ProofDefinition {
    fn format(&self, fmt: &mut Formatter, db: &Db) -> std::result::Result<(), std::fmt::Error> {
        fmt.write_str("proof ")?;
        self.theorem.format(fmt, db)?;
        self.tactics.format(fmt, db)
    }
}

impl Parse for ProofDefinition {
    fn parse(parser: &mut Parser) -> Result<Self> {
        let theorem = parser.parse_theorem_label()?;
        let tactics = parser.parse_tactics()?;
        Ok(ProofDefinition { theorem, tactics })
    }
}

impl ProofDefinition {
    pub fn prove(&self, db: Db, tactics_definitions: TacticsDict, max_depth: usize, trace: Option<TraceSink>) -> std::result::Result<(ProofStep, Context), TacticsError> {
        prove_theorem(self.theorem, &self.tactics, db, tactics_definitions, max_depth, false, trace)
    }

    pub fn theorem(&self) -> Label {
        self.theorem
    }

    pub fn tactics(&self) -> &TacticsExpression {
        &self.tactics
    }
}

/// Runs `tactics` on the statement of `theorem`, with its essential hypotheses. Gives the proof
/// with the bindings of its work variables resolved, and the context it was proved in (which
/// turns its terms into formulas).
pub fn prove_theorem(
    theorem: Label,
    tactics: &TacticsExpression,
    db: Db,
    tactics_definitions: TacticsDict,
    max_depth: usize,
    cite_later: bool,
    trace: Option<TraceSink>,
) -> std::result::Result<(ProofStep, Context), TacticsError> {
    let say = |text: String| {
        if let Some(trace) = &trace {
            trace(&text);
        }
    };
    if let Some((theorem_formula, essential_hypotheses)) = db.get_theorem_formulas(theorem) {
        say("====================================================\n\n".to_string());
        say(format!("Proof for {:?}:", theorem.to_string(&db)));
        let mut context =
            Context::new(db.clone(), theorem_formula, Some(theorem), essential_hypotheses, tactics_definitions, max_depth, trace.clone());
        context.set_cite_later(cite_later);
        let (step, subst) = tactics.execute(&mut context)?;
        let context = context.with_subst(subst);
        let bindings = context.bindings()?;
        Ok((step.instantiate(context.subst(), &bindings), context))
    } else {
        say(format!("Unknown theorem {:?}!", theorem));
        Err(TacticsError::UnknownLabel(theorem))
    }
}
