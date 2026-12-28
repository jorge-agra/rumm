//! Tactics for the Rumm proof assistant

mod apply;
mod hypothesis;
mod r#match;
mod skipped;
mod decide;
mod subgoal;
mod r#try;
mod find_hyp;
mod find;
mod use_script_tactics;
mod use_tag;
mod mismatch;
mod scoped;

use std::sync::Arc;
pub use apply::Apply;
pub use hypothesis::Hypothesis;
use metamath_rs::Label;
use metamath_rs::formula::TypeCode;
use metamath_rs::formula::UnificationError;
pub use r#match::Match;
pub use r#try::Try;
pub use skipped::Skipped;
pub use decide::Decide;
pub use subgoal::Subgoal;
pub use find_hyp::FindHyp;
pub use find::Find;
pub use find::FindDf;
pub use use_script_tactics::UseScriptTactics;
pub use use_tag::UseTag;
pub use mismatch::Mismatch;
pub use scoped::Scoped;

use crate::context::Context;
use crate::lang::Display;
use crate::lang::{ProofStep, Subst};
use crate::parser::Parse;

pub type TacticsResult<T = ProofStep> = std::result::Result<T, TacticsError>;

/// What a tactics returns: the proof step, and the bindings of the work variables extended
/// by it. A failed tactics returns none, so what it bound is dropped with its error.
pub type Proved = (ProofStep, Subst);

#[derive(Debug)]
pub enum TacticsError {
    Skipped,
    UnknownTactics(String),
    /// No tactics of the library has the tag of a `usetag`.
    UnknownTag(String),
    UnificationFailed,
    /// The conclusion of the statement cited by an `apply` doesn't unify with the goal. Reported
    /// as an `UnificationFailed`, with the details (see `Failure::of_run`).
    ApplyMismatch(Box<Mismatch>),
    /// The nesting of tactics exceeded the depth limit (see `Context::max_depth`).
    DepthLimitExceeded(usize),
    NoMatchFound,
    /// The proof found has bindings the rest of the proof already failed with (see
    /// `Context::rejecting`): `try` moves on, but `find` does not look for another candidate.
    Rejected,
    /// The citation would violate a `$d` constraint of the cited statement.
    DistinctVariable(String),
    /// The cited statement is the theorem being proved, or comes after it in the database.
    CitedAfterGoal(String),
    /// The finished proof still contains metavariables (their names, separated by spaces):
    /// they are neither bound nor part of the theorem, so the proof is not complete.
    UnresolvedMetavariables(String),
    /// The proof still has open goals (a `{ decide ... }`), which a batch proof can't leave.
    OpenGoals(String),
    /// A fresh work variable could not be provided.
    MetavariableUnavailable(String),
    WrongParameterCount(usize, usize),
    WrongHypCount(usize, usize),
    WrongTypecode(TypeCode, TypeCode, Label),
    UnknownLabel(Label),
    UnknownFormulaVariable(String),
    UnknownTacticsVariable(String),
    UnknownLabelVariable(String),
    UnknownSubstitutionVariable(String),
}

impl From<UnificationError> for TacticsError {
    fn from(_: UnificationError) -> Self {
        Self::UnificationFailed
    }
}

/// The trait implemented by all tactics.
///
pub trait Tactics: Parse + Display {
    fn get_name(&self) -> String;
    //fn arg_types(&self) ->
    fn get_desc(&self) -> String;
    /// Proves the goal of `context`, under its bindings (`Context::subst`).
    fn execute(&self, context: &mut Context) -> TacticsResult<Proved>;

    /// Return a Arc to the tactics.
    fn into_arc(self) -> Arc<dyn Tactics>
    where
        Self: 'static + Sized,
    {
        Arc::new(self)
    }
}
