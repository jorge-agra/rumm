use crate::lang::{instantiate, unify, DisplayPair, Instance, Subst, Term, Var, VarMap};
use crate::tactics::Proved;
use metamath_rs::Label;
use std::collections::HashMap;
use crate::lang::SubstitutionListExpression;
use crate::lang::TacticsExpression;
use crate::context::{Context, Outcome};
use crate::error::Result;
use crate::lang::ProofStep;
use crate::lang::{Db, Display};
use crate::lang::StatementExpression;
use crate::parser::{Parse, Parser, OptionalTactics};
use crate::tactics::{Mismatch, Tactics};
use crate::tactics::TacticsError;
use crate::tactics::TacticsResult;
use core::fmt::Formatter;
use std::collections::BTreeSet;


/// A tactics which applies a given theorem to prove the goal.
///
pub struct Apply {
    theorem: StatementExpression,
    subtactics: Vec<TacticsExpression>,
    substitutions: SubstitutionListExpression,
}

impl Display for Apply {
    fn format(&self, fmt: &mut Formatter, db: &Db) -> std::result::Result<(), std::fmt::Error> {
        fmt.write_str("{ Apply \n")?;
        self.theorem.format(fmt, db)?;
        for t in &self.subtactics {
            t.format(fmt, db)?;
        }
        fmt.write_str("}\n")
    }
}

impl Parse for Apply {
    fn parse(parser: &mut Parser) -> Result<Self> {
        let theorem = StatementExpression::parse(parser)?;
        let mut subtactics = Vec::new();
        let mut substitutions = SubstitutionListExpression::default();
        loop {
            match parser.parse_optional_tactics()? {
                OptionalTactics::Some(t) => subtactics.push(t),
                OptionalTactics::None => break,
                OptionalTactics::With => {
                    substitutions = SubstitutionListExpression::parse(parser)?;
                    break;
                }
            }
        }
        
        Ok(Apply {
            theorem,
            subtactics,
            substitutions,
        })
    }
}

impl Tactics for Apply {
    fn get_name(&self) -> String {
        "apply".to_string()
    }

    fn get_desc(&self) -> String {
        "A tactics which applies a given theorem to prove the goal.".to_string()
    }

    fn execute(&self, context: &mut Context) -> TacticsResult<Proved> {
        context.enter(format_args!("Apply {}", DisplayPair(&self.theorem, &context.db)));
        let mut my_subst = VarMap::new();
        for (var, term) in self.substitutions.evaluate(context)?.iter() {
            let term = term.substitute(context.variables());
            if context.tracing() {
                if let Var::Label(l) = var {
                    context.message(format_args!("Subst: {} {}", DisplayPair(l, &context.db), context.show(&term)));
                }
            }
            my_subst.insert(*var, term);
        }

        let theorem = self.theorem.evaluate(context)?;
        context.message(format_args!(" Attempting apply {}", DisplayPair(&theorem, &context.db)));
        if !context.db.precedes(theorem, context.order_bound()) {
            context.exit("Apply statement is not before the theorem");
            return Err(TacticsError::CitedAfterGoal(context.db.label_name(theorem)));
        }
        self.execute_two_sided(context, theorem, my_subst)
    }
}

impl Apply {
    /// The `$d` of the citations of `step` are checked again once its subproofs bound work
    /// variables: a `$d` pair which held a work variable can be decided now, and is rejected
    /// when that binding violates it (so that `try` and the search tactics move on).
    fn recheck_distinct(context: &Context, step: &ProofStep, known: &Subst) -> TacticsResult<()> {
        if known.work_bindings_since(context.subst()).is_empty() {
            return Ok(());
        }
        if let Err(e) = step.instantiate(known).distinct_variables(&context.db, context.dv_theorem()) {
            context.exit(format_args!("Apply violates $d once bound: {:?}", e));
            return Err(e);
        }
        Ok(())
    }

    /// The application, in a batch run as in a stepwise request (0601ac). The goal may hold
    /// work variables, which the statement can bind: each variable of the statement is a fresh work variable (or the
    /// formula given to it by `with`), unified with the goal; those the goal doesn't determine
    /// stay work variables of the subgoals. The subgoals are then proved by `prove_hypotheses`.
    /// A branch which fails returns no `Subst`, so it leaves no binding.
    fn execute_two_sided(&self, context: &mut Context, theorem: Label, my_subst: VarMap) -> TacticsResult<Proved> {
        let Some((conclusion, hyps)) = context.statement_terms(theorem) else {
            context.exit("Unknown theorem label");
            return Err(TacticsError::UnknownLabel(theorem));
        };
        if hyps.len() != self.subtactics.len() {
            context.exit("Apply Hyps don't match");
            return Err(TacticsError::WrongHypCount(self.subtactics.len(), hyps.len()));
        }
        let db = context.db.clone();
        let mut known = context.subst().clone();
        let variables = db.floating_labels(theorem);
        let mut instance: HashMap<Label, Term> = HashMap::new();
        for variable in &variables {
            let term = match my_subst.get(&Var::Label(*variable)) {
                Some(given) => given.clone(),
                None => {
                    let (work, next) = known.fresh(db.statement_typecode(*variable));
                    known = next;
                    work
                }
            };
            instance.insert(*variable, term);
        }
        let of_statement = |term: &Term| {
            term.replace_model(&mut |variable| instance.get(&variable).cloned().ok_or(TacticsError::UnificationFailed))
        };
        let conclusion = of_statement(&conclusion)?;
        let hypotheses = hyps.iter().map(|(_, term)| of_statement(term)).collect::<TacticsResult<Vec<_>>>()?;
        // The statement is the model: a fresh variable it shares with a work variable of the
        // goal is bound to the goal's.
        known = match unify(&conclusion, context.goal(), &known, context.conversions()) {
            Ok(known) => known,
            Err(_) => {
                context.exit("Apply statement doesn't match");
                return Err(TacticsError::ApplyMismatch(Box::new(Mismatch {
                    theorem,
                    conclusion,
                    goal: context.goal().clone(),
                    known,
                    conversions: context.shared_conversions(),
                    path: vec![],
                })));
            }
        };
        let checked: Instance = variables.iter().map(|v| (*v, instantiate(&instance[v], &known))).collect();
        if let Err(e) = db.check_distinct_terms(context.dv_theorem(), theorem, &checked, &mut BTreeSet::new()) {
            context.exit(format_args!("Apply violates $d: {:?}", e));
            return Err(e);
        }
        // What neither `with` nor the goal determined is left for the rest of the proof to bind.
        let inferred: Box<[Label]> =
            variables.iter().copied().filter(|v| !my_subst.contains_key(&Var::Label(*v)) && checked[v].has_work()).collect();
        let instance = Box::new(instance);
        let proved = self.prove_hypotheses(context, theorem, &hypotheses, known, |substeps, known| {
            let step = ProofStep::apply(theorem, substeps, context.goal().clone(), instance.clone())
                .inferring(inferred.clone());
            Self::recheck_distinct(context, &step, known)?;
            if context.is_rejected(known) {
                return Err(TacticsError::Rejected);
            }
            Ok(step)
        })?;
        context.exit("Apply Unification success");
        Ok(proved)
    }

    /// Proves each hypothesis with its tactics, left to right, from the bindings `start`, then
    /// makes the step with `finish`. Each subgoal is the hypothesis under the bindings returned
    /// by the tactics of the subgoals before it, so a binding made proving one is in force in
    /// the next.
    ///
    /// When a hypothesis can't be proved, or `finish` refuses the step, an earlier hypothesis
    /// may be to blame: its tactics proved it by binding a work variable to a value which is no
    /// use here. The last such hypothesis is proved again, without that outcome (see
    /// `Context::rejecting`), and so on back to the first. A hypothesis whose proof bound no
    /// work variable the failure depends on is not tried again. The retries of a run are
    /// limited (`Context::take_retry`). The error is the one of the first failure.
    fn prove_hypotheses(
        &self,
        context: &Context,
        theorem: Label,
        hypotheses: &[Term],
        start: Subst,
        finish: impl Fn(Box<[ProofStep]>, &Subst) -> TacticsResult<ProofStep>,
    ) -> TacticsResult<Proved> {
        struct Solved {
            step: ProofStep,
            before: Subst,
            after: Subst,
        }
        let end = hypotheses.len();
        let mut solved: Vec<Solved> = vec![];
        // For each hypothesis, the outcomes which led to a failure under the bindings its
        // tactics starts from, and which hypotheses failed (`end` for `finish`).
        let mut rejected: Vec<Vec<Outcome>> = vec![vec![]; end];
        let mut blamed: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); end];
        let mut first_error = None;
        loop {
            let index = solved.len();
            let known = solved.last().map_or(&start, |s| &s.after).clone();
            let (error, mut failed) = if index == end {
                match finish(solved.iter().map(|s| s.step.clone()).collect(), &known) {
                    Ok(step) => return Ok((step, known)),
                    Err(e) => (e, BTreeSet::from([end])),
                }
            } else {
                let sub_goal = instantiate(&hypotheses[index], &known);
                let mut sub_context = context.with_goal_in(sub_goal, known.clone()).rejecting(&rejected[index]);
                match self.subtactics[index].execute(&mut sub_context) {
                    Ok((step, after)) => {
                        solved.push(Solved { step, before: known, after });
                        if index + 1 < end {
                            rejected[index + 1].clear();
                            blamed[index + 1].clear();
                        }
                        continue;
                    }
                    Err(mut e) => {
                        if let TacticsError::ApplyMismatch(mismatch) = &mut e {
                            mismatch.path.push((theorem, index));
                        }
                        let mut failed = std::mem::take(&mut blamed[index]);
                        failed.insert(index);
                        (e, failed)
                    }
                }
            };
            let error = first_error.get_or_insert(error);
            // Back to the last hypothesis whose bindings the failure depends on.
            loop {
                let Some(last) = solved.pop() else {
                    return Err(first_error.expect("there was a failure"));
                };
                let index = solved.len();
                let outcome = last.after.outcome_since(&last.before);
                let needed = |id: u32| {
                    failed.contains(&end)
                        || failed.iter().any(|f| holds(&instantiate(&hypotheses[*f], &last.before), id))
                        || context.may_cite_work(id, &last.before)
                };
                if outcome.iter().any(|(id, _)| needed(*id)) && context.take_retry() {
                    context.message(format_args!("Going back to hypothesis {} after {:?}", index + 1, error));
                    rejected[index].push(outcome);
                    blamed[index].append(&mut failed);
                    break;
                }
            }
        }
    }
}

/// Whether `term` holds the work variable `id`.
fn holds(term: &Term, id: u32) -> bool {
    let mut works = vec![];
    term.work_variables(&mut works);
    works.iter().any(|(work, _)| *work == id)
}
