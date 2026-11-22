//! A Metamath Proof Assistant
mod database;
mod display;
mod expression;
mod parameter_definition;
mod proof_definition;
mod tactics_definition;
mod terms;
mod subst;

pub use database::Db;
pub use terms::{compose_bindings, Term, Unified};
pub use subst::{instantiate, parse_term, unify, Conversions, Subst, TermBuilder, TermToken, UnifyError};
pub use database::scan_metavariables;
pub use database::Hypotheses;
pub use display::Display;
pub use display::DisplayPair;
pub use expression::Expression;
pub use expression::FormulaExpression;
pub use expression::StatementExpression;
pub use expression::TacticsExpression;
pub use expression::SubstitutionExpression;
pub use expression::SubstitutionListExpression;
pub use parameter_definition::ParameterDefinition;
pub use proof_definition::ProofDefinition;
pub use proof_definition::ProofStep;
pub use proof_definition::prove_theorem;
pub use tactics_definition::TacticsDefinition;
pub use tactics_definition::TacticsDict;
