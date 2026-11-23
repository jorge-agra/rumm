use std::sync::Arc;
use crate::tactics::Tactics;
use crate::tactics::TacticsError;
use crate::tactics::TacticsResult;
use crate::lang::ProofStep;
use crate::lang::{instantiate, Conversions, Db, Subst, Term};
use crate::lang::DisplayPair;
use crate::lang::Hypotheses;
use crate::lang::TacticsDefinition;
use crate::lang::TacticsDict;
use core::fmt::{Debug, Formatter};
use metamath_rs::formula::Substitutions;
use metamath_rs::Formula;
use metamath_rs::formula::TypeCode;
use metamath_rs::Label;
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

/// Where the trace of a proof search goes: called with each line, indented by depth.
/// The batch command line prints them on stdout; a library user decides.
pub type TraceSink = Arc<dyn Fn(&str)>;

/// The default limit on the nesting depth of tactics, see `Context::max_depth`.
pub const DEFAULT_MAX_DEPTH: usize = 100;

/// Which declared metavariable (`&W7`) each work variable of the run stands for, and the
/// highest index of each letter handed out. Built at the edge (`Context::new`,
/// `Context::set_stepwise`) for the metavariables of the input; a work variable with no name
/// gets the next index of its letter (declared as needed) when it is turned into a formula.
#[derive(Clone, Debug, Default)]
pub struct WorkNames {
    by_id: HashMap<u32, (TypeCode, Label)>,
    by_label: HashMap<Label, u32>,
    highest: BTreeMap<char, usize>,
}

#[derive(Clone)]
pub struct Context {
    pub(crate) db: Db,
    /// The goal, a term holding work variables.
    goal: Term,
    /// The goal as a formula, built when asked for (or given by the caller).
    goal_formula: OnceCell<Formula>,
    /// The bindings of the work variables, threaded through the tactics: a tactic returns
    /// the one it extended along with its proof step.
    subst: Subst,
    conversions: Rc<Conversions>,
    /// The theorem being proved, which gives the database position and the `$d` of the goal.
    /// `None` for a goal which is not a database theorem.
    theorem: Option<Label>,
    hypotheses: Hypotheses,
    subgoals: Vec<(Term, ProofStep)>,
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
    /// The names of the work variables, shared by every context of the run.
    fresh: Rc<RefCell<WorkNames>>,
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
        let conversions = Rc::new(Conversions::new(&db.database()));
        let (names, subst) = Self::declared_work_variables(&db, None);
        let mut context = Context {
            goal: Term::Const(Label::default()),
            goal_formula: OnceCell::new(),
            subst,
            conversions,
            db,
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
            fresh: Rc::new(RefCell::new(names)),
        };
        context.set_goal_formula(goal);
        context
    }

    /// The work variables of the declared metavariables (those up to `highest` per letter, or
    /// all of them), numbered from the first id of an empty `Subst`, and that `Subst`.
    fn declared_work_variables(db: &Db, highest: Option<&BTreeMap<char, usize>>) -> (WorkNames, Subst) {
        let mut names = WorkNames::default();
        let mut subst = Subst::default();
        for (letter, _) in db.metavariable_letters() {
            let limit = highest.map(|h| h.get(&letter).copied().unwrap_or(0));
            let mut index = 0;
            loop {
                if limit.map_or(false, |l| index >= l) {
                    break;
                }
                let Some(formula) = db.metavariable(letter, index + 1) else { break };
                index += 1;
                let Some(label) = formula.get_by_path(&[]) else { break };
                let (work, next) = subst.fresh(formula.get_typecode());
                subst = next;
                if let Term::Work { id, typecode } = work {
                    names.by_id.insert(id, (typecode, label));
                    names.by_label.insert(label, id);
                }
            }
            names.highest.insert(letter, highest.and_then(|h| h.get(&letter).copied()).unwrap_or(index));
        }
        (names, subst)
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
            match self.goal_formula() {
                Ok(goal) => self.message(format_args!("Proving {}", DisplayPair(&goal, &self.db))),
                Err(_) => self.message(format_args!("Proving {:?}", self.goal)),
            }
            self.message(format_args!(">> {message}"));
        }
    }

    pub fn exit(&self, message: impl std::fmt::Display) {
        self.message(format_args!("<< {message}"));
    }

    pub fn get_tactics_definition(&self, name: String) -> Option<&TacticsDefinition> {
        self.tactics_definitions.get(name)
    }

    /// A context one level deeper, with the same state.
    fn deeper(&self) -> Self {
        let mut context = self.clone();
        context.depth += 1;
        context
    }

    /// A context for proving `goal`, with the same bindings.
    pub fn with_goal(&self, goal: Term) -> Self {
        let mut context = self.deeper();
        context.goal = goal;
        context.goal_formula = OnceCell::new();
        context
    }

    /// A context for proving `goal`, under the bindings `subst`.
    pub fn with_goal_in(&self, goal: Term, subst: Subst) -> Self {
        let mut context = self.with_goal(goal);
        context.subst = subst;
        context
    }

    /// A context for proving `goal` given as a formula (with no work variable bound since).
    pub fn with_goal_formula(&self, goal: Formula) -> Self {
        let mut context = self.deeper();
        context.set_goal_formula(goal);
        context
    }

    fn set_goal_formula(&mut self, goal: Formula) {
        self.goal = self.term_of(&goal);
        self.goal_formula = OnceCell::from(goal);
    }

    /// The same context under the bindings `subst`.
    pub fn with_subst(&self, subst: Subst) -> Self {
        let mut context = self.clone();
        context.subst = subst;
        context.goal_formula = OnceCell::new();
        context
    }

    pub fn with_variables(&self, v: &Substitutions) -> Self {
        let mut context = self.deeper();
        context.variables.extend(v);
        context
    }

    pub fn without_variables(&self) -> Self {
        let mut context = self.deeper();
        context.variables = Substitutions::default();
        context
    }

    pub fn add_subgoal(&mut self, goal: Term, step: ProofStep) {
        self.subgoals.push((goal, step));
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
    /// the work variables of the goal, and fresh work variables are named after `highest`
    /// (the highest index in use, by letter): the work variables are those of the metavariables
    /// up to there.
    pub fn set_stepwise(&mut self, highest: BTreeMap<char, usize>) {
        self.stepwise = true;
        let goal = self.goal_formula();
        let (names, subst) = Self::declared_work_variables(&self.db, Some(&highest));
        self.fresh = Rc::new(RefCell::new(names));
        self.subst = subst;
        if let Ok(goal) = goal {
            self.set_goal_formula(goal);
        }
    }

    pub fn stepwise(&self) -> bool {
        self.stepwise
    }

    /// The bindings of the work variables in force for this context.
    pub fn subst(&self) -> &Subst {
        &self.subst
    }

    pub fn conversions(&self) -> &Conversions {
        &self.conversions
    }

    /// The term of a formula, with the variables of the theorem as constants.
    pub fn term_of(&self, formula: &Formula) -> Term {
        self.db.term_of(formula, false, &|label| self.work_of(label))
    }

    /// The term of a cited statement's formula: its variables are `Term::Model`s.
    pub fn model_term_of(&self, formula: &Formula) -> Term {
        self.db.term_of(formula, true, &|label| self.work_of(label))
    }

    /// The work variable a declared metavariable stands for.
    fn work_of(&self, label: Label) -> Option<Term> {
        let names = self.fresh.borrow();
        let id = *names.by_label.get(&label)?;
        let (typecode, _) = names.by_id.get(&id)?;
        Some(Term::Work { id, typecode: *typecode })
    }

    /// The metavariable of a work variable: the one it was read from or named before, else the
    /// next index of its letter, declared if needed.
    fn name_of(&self, id: u32, typecode: TypeCode) -> TacticsResult<Label> {
        if let Some((known, label)) = self.fresh.borrow().by_id.get(&id) {
            if *known == typecode {
                return Ok(*label);
            }
        }
        let typecode_name = {
            let database = self.db.database();
            metamath_rs::as_str(database.name_result().atom_name(typecode)).to_string()
        };
        let letter = self.db.metavariable_letter(&typecode_name).ok_or_else(|| {
            TacticsError::MetavariableUnavailable(format!("no work variable letter for typecode {}", typecode_name))
        })?;
        let index = {
            let mut names = self.fresh.borrow_mut();
            let next = names.highest.entry(letter).or_insert(0);
            *next += 1;
            *next
        };
        let mut db = self.db.clone();
        db.ensure_metavariables(&BTreeMap::from([(letter, index)]))
            .map_err(|e| TacticsError::MetavariableUnavailable(format!("{}", e)))?;
        let label = self
            .db
            .metavariable(letter, index)
            .and_then(|f| f.get_by_path(&[]))
            .ok_or_else(|| TacticsError::MetavariableUnavailable(format!("&{}{} is not declared", letter, index)))?;
        let mut names = self.fresh.borrow_mut();
        if let Some((_, old)) = names.by_id.insert(id, (typecode, label)) {
            names.by_label.remove(&old);
        }
        names.by_label.insert(label, id);
        Ok(label)
    }

    /// The formula of a term (as it is: see `instantiate`), its work variables written as
    /// their metavariables (named here, left to right, when they have no name yet).
    pub fn formula_of(&self, term: &Term) -> TacticsResult<Formula> {
        let named = term.replace_work(&mut |id, typecode| Ok(Term::Const(self.name_of(id, typecode)?)))?;
        self.db.formula_of(&named)
    }

    /// What each named work variable bound in this context stands for, as formulas keyed by
    /// its metavariable: the bindings of `subst` in the terms of the edge.
    pub fn bindings(&self) -> TacticsResult<Substitutions> {
        let mut named: Vec<(u32, TypeCode, Label)> =
            self.fresh.borrow().by_id.iter().map(|(id, (typecode, label))| (*id, *typecode, *label)).collect();
        named.sort_by_key(|(id, _, _)| *id);
        let mut bindings = Substitutions::new();
        for (id, typecode, label) in named {
            if self.subst.lookup(id).is_some() {
                let value = self.instantiate(&Term::Work { id, typecode });
                bindings.insert(label, self.formula_of(&value)?);
            }
        }
        Ok(bindings)
    }

    /// `term` with the bindings of this context resolved.
    pub fn instantiate(&self, term: &Term) -> Term {
        instantiate(term, &self.subst)
    }

    /// The goal, with the bindings of this context resolved, as a formula.
    pub fn goal_formula(&self) -> TacticsResult<Formula> {
        if let Some(formula) = self.goal_formula.get() {
            return Ok(formula.clone());
        }
        let formula = self.formula_of(&self.instantiate(&self.goal))?;
        let _ = self.goal_formula.set(formula.clone());
        Ok(formula)
    }

    /// The numbering of fresh work variables, to restore when a branch which used some fails.
    pub fn fresh_mark(&self) -> WorkNames {
        self.fresh.borrow().clone()
    }

    pub fn fresh_reset(&self, mark: WorkNames) {
        *self.fresh.borrow_mut() = mark;
    }

    pub fn theorem(&self) -> Option<Label> {
        self.theorem
    }

    pub fn goal(&self) -> &Term {
        &self.goal
    }
    pub fn subgoals(&self) -> &Vec<(Term, ProofStep)> {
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
