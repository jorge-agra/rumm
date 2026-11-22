//! Formulas as plain terms, for the proof state of the tactics (see `lang::subst`).
//!
//! `Formula::unify` binds the variables of one side only (the model); the variables of the
//! other side are constants. A proof state has open goals holding *work variables*
//! (metavariables, `&W1`) which an applied tactic must be able to bind, while the variables
//! of the theorem being proved stay constants, and the variables of the cited statement are
//! bound as usual. So the goal's formula and the statement's are turned into terms here,
//! unified with both kinds of variable bindable, and the result is turned back into formulas
//! (through the symbols and the grammar, as `Formula` exposes no constructor).

use super::Db;
use crate::tactics::{TacticsError, TacticsResult};
use metamath_rs::grammar::FormulaToken;
use metamath_rs::statement::SymbolType;
use metamath_rs::{as_str, Database, Formula, Label, Span};

/// A formula as a tree. `Const` stands for itself, `Work` is a work variable (independent of
/// the database: a declared metavariable is converted to one at the edge, see `Context`) and
/// `Model` is a cited statement variable.
#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    Const(Label),
    /// A work variable independent of database declarations.
    Work { id: u32, typecode: metamath_rs::formula::TypeCode },
    Model(Label),
    Node(Label, Vec<Term>),
}

impl Term {
    fn contains_work(&self) -> bool {
        match self {
            Term::Work { .. } => true,
            Term::Node(_, children) => children.iter().any(Term::contains_work),
            _ => false,
        }
    }

    /// Replaces the `Model` variables left in the term, by `f(variable)`.
    pub fn replace_model(&self, f: &mut dyn FnMut(Label) -> TacticsResult<Term>) -> TacticsResult<Term> {
        Ok(match self {
            Term::Model(label) => f(*label)?,
            Term::Node(label, children) => {
                Term::Node(*label, children.iter().map(|c| c.replace_model(f)).collect::<TacticsResult<Vec<_>>>()?)
            }
            other => other.clone(),
        })
    }

    /// Replaces the work variables of the term, by `f(id, typecode)`, left to right.
    pub fn replace_work(
        &self,
        f: &mut dyn FnMut(u32, metamath_rs::formula::TypeCode) -> TacticsResult<Term>,
    ) -> TacticsResult<Term> {
        Ok(match self {
            Term::Work { id, typecode } => f(*id, *typecode)?,
            Term::Node(label, children) => {
                Term::Node(*label, children.iter().map(|c| c.replace_work(f)).collect::<TacticsResult<Vec<_>>>()?)
            }
            other => other.clone(),
        })
    }

    /// Whether some work variable is left in the term.
    pub fn has_work(&self) -> bool {
        self.contains_work()
    }
}

impl Db {
    /// Whether `label` is the `$f` of a metavariable.
    pub fn is_metavariable(&self, label: Label) -> bool {
        let database = self.database();
        Self::label_is_metavariable(&database, label)
    }

    fn label_is_metavariable(database: &Database, label: Label) -> bool {
        database.name_result().atom_name(label).starts_with(super::database::METAVARIABLE_LABEL_PREFIX.as_bytes())
    }

    /// How many subterms a node of this syntax axiom has: its variables.
    fn arity(database: &Database, label: Label) -> usize {
        let Some(sref) = database.statement_by_label(label) else { return 0 };
        let nset = database.name_result();
        sref.math_iter()
            .skip(1)
            .filter(|token| nset.lookup_symbol(token.slice).map(|s| s.stype == SymbolType::Variable).unwrap_or(false))
            .count()
    }

    /// The term of a formula. With `model`, the variables which are not work variables are
    /// those of a cited statement (bindable); else they are constants. `work` gives the work
    /// variable a declared metavariable stands for (`None` for any other variable).
    pub fn term_of(&self, formula: &Formula, model: bool, work: &dyn Fn(Label) -> Option<Term>) -> Term {
        let database = self.database();
        let mut labels = formula.labels_iter().peekable();
        fn build(
            database: &Database,
            labels: &mut dyn Iterator<Item = (Label, bool)>,
            model: bool,
            work: &dyn Fn(Label) -> Option<Term>,
        ) -> Term {
            let (label, is_variable) = labels.next().expect("a formula is a complete tree");
            if is_variable {
                if let Some(term) = work(label) {
                    term
                } else if model {
                    Term::Model(label)
                } else {
                    Term::Const(label)
                }
            } else {
                let arity = Db::arity(database, label);
                Term::Node(label, (0..arity).map(|_| build(database, labels, model, work)).collect())
            }
        }
        build(&database, &mut labels, model, work)
    }

    /// The tokens of a term, as a formula would write them.
    fn flatten(database: &Database, term: &Term, out: &mut Vec<String>) -> TacticsResult<()> {
        match term {
            Term::Work { .. } => return Err(TacticsError::UnificationFailed),
            Term::Const(l) | Term::Model(l) => {
                if let Some(sref) = database.statement_by_label(*l) {
                    out.push(as_str(sref.math_at(1).slice).to_string());
                }
            }
            Term::Node(label, children) => {
                let Some(sref) = database.statement_by_label(*label) else { return Err(TacticsError::UnificationFailed) };
                let nset = database.name_result();
                let mut children = children.iter();
                for token in sref.math_iter().skip(1) {
                    let is_variable =
                        nset.lookup_symbol(token.slice).map(|s| s.stype == SymbolType::Variable).unwrap_or(false);
                    if !is_variable {
                        out.push(as_str(token.slice).to_string());
                    } else if let Some(child) = children.next() {
                        Self::flatten(database, child, out)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn root_label(term: &Term) -> Option<Label> {
        match term {
            Term::Const(l) | Term::Model(l) | Term::Node(l, _) => Some(*l),
            Term::Work { .. } => None,
        }
    }

    /// The formula of a term, whose typecode is the one of its root.
    pub fn formula_of(&self, term: &Term) -> TacticsResult<Formula> {
        if term.contains_work() {
            return Err(TacticsError::UnificationFailed);
        }
        let database = self.database();
        let root = Self::root_label(term).ok_or(TacticsError::UnificationFailed)?;
        let typecode = database.label_typecode(root);
        if let Term::Const(l) | Term::Model(l) = term {
            return Ok(Formula::from_float(*l, typecode));
        }
        let mut tokens = Vec::new();
        Self::flatten(&database, term, &mut tokens)?;
        let nset = database.name_result();
        let symbols: Vec<std::result::Result<FormulaToken, _>> = tokens
            .iter()
            .map(|name| {
                nset.lookup_symbol(name.as_bytes())
                    .map(|s| Ok(FormulaToken { symbol: s.atom, span: Span::new(0, 0) }))
                    .unwrap_or(Err(metamath_rs::diag::StmtParseError::ParsedStatementNoTypeCode))
            })
            .collect();
        database
            .grammar_result()
            .parse_formula(&mut symbols.into_iter(), &[typecode], false, nset)
            .map_err(|_| TacticsError::UnificationFailed)
    }
}
