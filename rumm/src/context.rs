use std::sync::Arc;
use crate::tactics::Tactics;
use crate::tactics::TacticsError;
use crate::tactics::TacticsResult;
use crate::lang::ProofStep;
use crate::lang::Db;
use crate::lang::DisplayPair;
use crate::lang::Hypotheses;
use crate::lang::TacticsDefinition;
use crate::lang::TacticsDict;
use core::fmt::{Debug, Formatter};
use metamath_rs::formula::Substitutions;
use metamath_rs::Formula;
use metamath_rs::Label;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

/// Where the trace of a proof search goes: called with each line, indented by depth.
/// The batch command line prints them on stdout; a library user decides.
pub type TraceSink = Arc<dyn Fn(&str)>;

/// The default limit on the nesting depth of tactics, see `Context::max_depth`.
pub const DEFAULT_MAX_DEPTH: usize = 100;

#[derive(Clone)]
pub struct Context {
    pub(crate) db: Db,
    goal: Formula,
    /// The theorem being proved, which gives the database position and the `$d` of the goal.
    /// `None` for a goal which is not a database theorem.
    theorem: Option<Label>,
    hypotheses: Hypotheses,
    subgoals: Vec<(Formula, ProofStep)>,
    tactics_definitions: TacticsDict,
    variables: Substitutions,
    label_variables: HashMap<String, Label>,
    tactics_variables: HashMap<String, Arc<dyn Tactics>>,
    formula_variables: HashMap<String, Formula>,
    subst_variables: HashMap<String, Substitutions>,
    depth: usize,
    max_depth: usize,
    trace: Option<TraceSink>,
    /// Whether the tactics run for a proof state (`apply` request): `?` leaves an open goal
    /// and applications bind work variables. See `Context::stepwise`.
    stepwise: bool,
    /// Whether statements after the goal's theorem may be cited (`--cite-later`): the goal is
    /// then treated as if it were appended at the end of the database.
    cite_later: bool,
    /// The highest index of each work variable letter handed out as fresh, shared by every
    /// context of the run.
    fresh: Rc<RefCell<BTreeMap<char, usize>>>,
}

impl Debug for Context {
    fn fmt(&self, _formatter: &mut Formatter) -> std::result::Result<(), std::fmt::Error> {
        Ok(())
    }
}

impl<'a> Context {
    pub fn new(
        db: Db,
        goal: Formula,
        theorem: Option<Label>,
        hypotheses: Hypotheses,
        tactics_definitions: TacticsDict,
        max_depth: usize,
        trace: Option<TraceSink>,
    ) -> Self {
        let subgoals = vec![];
        Context {
            db,
            goal,
            theorem,
            hypotheses,
            subgoals,
            tactics_definitions,
            variables: Substitutions::default(),
            label_variables: HashMap::default(),
            tactics_variables: HashMap::default(),
            formula_variables: HashMap::default(),
            subst_variables: HashMap::default(),
            depth: 0,
            max_depth,
            trace,
            stepwise: false,
            cite_later: false,
            fresh: Rc::new(RefCell::new(BTreeMap::new())),
        }
    }

    /// Fails with `DepthLimitExceeded` once tactics are nested deeper than the limit.
    /// A tactics which keeps calling itself (directly or through others) ends up here,
    /// as a failure which `try` can recover from, rather than overflowing the stack.
    pub fn check_depth(&self) -> TacticsResult<()> {
        if self.depth > self.max_depth {
            Err(TacticsError::DepthLimitExceeded(self.max_depth))
        } else {
            Ok(())
        }
    }

    /// Whether the trace goes somewhere: its lines are only built then.
    pub fn tracing(&self) -> bool {
        self.trace.is_some()
    }

    /// Adds `message` to the trace, at the depth of this context. `message` is only formatted when
    /// the trace goes somewhere (pass `format_args!(...)`, not `&format!(...)`).
    pub fn message(&self, message: impl std::fmt::Display) {
        if let Some(trace) = &self.trace {
            trace(&format!("{:indent$}{message}", "", indent = self.depth));
        }
    }

    pub fn enter(&self, message: impl std::fmt::Display) {
        if self.tracing() {
            self.message(format_args!("Proving {}", DisplayPair(&self.goal, &self.db)));
            self.message(format_args!(">> {message}"));
        }
    }

    pub fn exit(&self, message: impl std::fmt::Display) {
        self.message(format_args!("<< {message}"));
    }

    pub fn get_tactics_definition(&self, name: String) -> Option<&TacticsDefinition> {
        self.tactics_definitions.get(name)
    }

    pub fn with_goal(&self, goal: Formula) -> Self {
        Self {
            db: self.db.clone(),
            goal,
            theorem: self.theorem,
            hypotheses: self.hypotheses.clone(),
            subgoals: self.subgoals.clone(),
            tactics_definitions: self.tactics_definitions.clone(),
            variables: self.variables.clone(),
            label_variables: self.label_variables.clone(),
            tactics_variables: self.tactics_variables.clone(),
            formula_variables: self.formula_variables.clone(),
            subst_variables: self.subst_variables.clone(),
            depth: self.depth + 1,
            max_depth: self.max_depth,
            trace: self.trace.clone(),
            stepwise: self.stepwise,
            cite_later: self.cite_later,
            fresh: self.fresh.clone(),
        }
    }

    pub fn with_variables(&self, v: &Substitutions) -> Self {
        let mut variables = self.variables.clone();
        variables.extend(v);
        Self {
            db: self.db.clone(),
            goal: self.goal.clone(),
            theorem: self.theorem,
            hypotheses: self.hypotheses.clone(),
            subgoals: self.subgoals.clone(),
            tactics_definitions: self.tactics_definitions.clone(),
            variables,
            label_variables: self.label_variables.clone(),
            tactics_variables: self.tactics_variables.clone(),
            formula_variables: self.formula_variables.clone(),
            subst_variables: self.subst_variables.clone(),
            depth: self.depth + 1,
            max_depth: self.max_depth,
            trace: self.trace.clone(),
            stepwise: self.stepwise,
            cite_later: self.cite_later,
            fresh: self.fresh.clone(),
        }
    }

    pub fn without_variables(&self) -> Self {
        Self {
            db: self.db.clone(),
            goal: self.goal.clone(),
            theorem: self.theorem,
            hypotheses: self.hypotheses.clone(),
            subgoals: self.subgoals.clone(),
            tactics_definitions: self.tactics_definitions.clone(),
            variables: Substitutions::default(),
            label_variables: self.label_variables.clone(),
            tactics_variables: self.tactics_variables.clone(),
            formula_variables: self.formula_variables.clone(),
            subst_variables: self.subst_variables.clone(),
            depth: self.depth + 1,
            max_depth: self.max_depth,
            trace: self.trace.clone(),
            stepwise: self.stepwise,
            cite_later: self.cite_later,
            fresh: self.fresh.clone(),
        }
    }

    pub fn add_subgoal(&mut self, formula: Formula, step: ProofStep) {
        self.subgoals.push((formula, step));
    }
    pub fn add_label_variable(&mut self, id: String, label: Label) {
        self.label_variables.insert(id, label);
    }
    pub fn add_tactics_variable(&mut self, id: String, tactics: Arc<dyn Tactics>) {
        self.tactics_variables.insert(id, tactics);
    }
    pub fn add_formula_variable(&mut self, id: String, formula: Formula) {
        self.formula_variables.insert(id, formula);
    }
    pub fn add_substitution_variable(&mut self, id: String, subst: Substitutions) {
        self.subst_variables.insert(id, subst);
    }

    pub fn get_label_variable(&self, id: String) -> Option<Label> {
        self.label_variables.get(&id).map(|l| *l)
    }
    pub fn get_tactics_variable(&self, id: String) -> Option<Arc<dyn Tactics>> {
        self.tactics_variables.get(&id).map(|t| t.clone())
    }
    pub fn get_formula_variable(&self, id: String) -> Option<Formula> {
        self.formula_variables.get(&id).map(|f| f.clone())
    }
    pub fn get_substitution_variable(&self, id: String) -> Option<&Substitutions> {
        self.subst_variables.get(&id)
    }

    pub fn get_variable_label(&self, f: Formula) -> Option<Label> {
        f.get_by_path(&[])
    }

    /// Makes this the context of a stepwise run: `?` leaves an open goal, applications bind
    /// the work variables of the goal, and fresh work variables are numbered after `highest`
    /// (the highest index in use, by letter).
    pub fn set_stepwise(&mut self, highest: BTreeMap<char, usize>) {
        self.stepwise = true;
        self.fresh = Rc::new(RefCell::new(highest));
    }

    pub fn stepwise(&self) -> bool {
        self.stepwise
    }

    /// A work variable no goal of the state uses: the next index of its letter, declared if
    /// needed. `typecode` is the name of the typecode the variable has.
    pub fn fresh_metavariable(&self, typecode: &str) -> TacticsResult<Formula> {
        let letter = self.db.metavariable_letter(typecode).ok_or_else(|| {
            TacticsError::MetavariableUnavailable(format!("no work variable letter for typecode {}", typecode))
        })?;
        let index = {
            let mut fresh = self.fresh.borrow_mut();
            let next = fresh.entry(letter).or_insert(0);
            *next += 1;
            *next
        };
        let mut db = self.db.clone();
        db.ensure_metavariables(&BTreeMap::from([(letter, index)]))
            .map_err(|e| TacticsError::MetavariableUnavailable(format!("{}", e)))?;
        self.db.metavariable(letter, index).ok_or_else(|| {
            TacticsError::MetavariableUnavailable(format!("&{}{} is not declared", letter, index))
        })
    }

    /// The numbering of fresh work variables, to restore when a branch which used some fails.
    pub fn fresh_mark(&self) -> BTreeMap<char, usize> {
        self.fresh.borrow().clone()
    }

    pub fn fresh_reset(&self, mark: BTreeMap<char, usize>) {
        *self.fresh.borrow_mut() = mark;
    }

    pub fn theorem(&self) -> Option<Label> {
        self.theorem
    }

    pub fn goal(&self) -> &Formula {
        &self.goal
    }
    pub fn subgoals(&self) -> &Vec<(Formula, ProofStep)> {
        &self.subgoals
    }
    pub fn variables(&self) -> &Substitutions {
        &self.variables
    }
    pub fn hypotheses(&self) -> &Hypotheses {
        &self.hypotheses
    }
    pub fn get_theorem_formulas(&self, label: Label) -> Option<(Formula, Hypotheses)> {
        self.db.get_theorem_formulas(label)
    }
    /// The statements which may be cited in the proof being built (those before the theorem).
    /// Lets this context (and those made from it) cite statements after the goal's theorem.
    pub fn set_cite_later(&mut self, cite_later: bool) {
        self.cite_later = cite_later;
    }

    /// The theorem whose position bounds what may be cited: `None` (no bound) with `cite_later`.
    pub fn order_bound(&self) -> Option<Label> {
        if self.cite_later { None } else { self.theorem }
    }

    pub fn statements(&self, filter: impl Fn(bool, &[u8]) -> bool) -> impl Iterator<Item = (Label, Formula, Hypotheses)> + '_ {
        self.db.statements(self.order_bound(), filter)
    }
//    pub fn debug_formula(&self, f: &Formula) -> String {
//        self.db.debug_formula(f)
//    }
}
