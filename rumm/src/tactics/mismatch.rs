use crate::context::Naming;
use crate::lang::{first_difference, instantiate, shown_work_name, Conversions, Db, Subst, Term};
use metamath_rs::Label;
use std::fmt::{Debug, Formatter};
use std::rc::Rc;

/// Why an `apply` did not fit its goal: what it cited, and where in the tactics it was. Kept as
/// terms, since most of these failures are recovered from (by `try`...) and never shown.
#[derive(Clone)]
pub struct Mismatch {
    pub theorem: Label,
    /// The conclusion of the theorem, its variables replaced by what `with` gave, or by fresh
    /// work variables.
    pub conclusion: Term,
    pub goal: Term,
    /// The bindings in force before the failed match.
    pub known: Subst,
    pub conversions: Rc<Conversions>,
    /// The `apply` this one is nested in, innermost first: the theorem each cites, and the index
    /// of the hypothesis which was being proved.
    pub path: Vec<(Label, usize)>,
}

/// Not the terms, which only a database can write out (see `Mismatch::describe`).
impl Debug for Mismatch {
    fn fmt(&self, fmt: &mut Formatter<'_>) -> std::fmt::Result {
        fmt.write_str("..")
    }
}

impl Mismatch {
    /// The message for the user. Fresh work variables are named by `naming`, as in a result.
    pub fn describe(&self, db: &Db, naming: &mut Naming) -> String {
        let mut text = |term: &Term| {
            db.term_text(term, &mut |id, typecode| naming.text(db, id, typecode).unwrap_or_else(|_| shown_work_name(id)))
        };
        let (conclusion, goal) = (instantiate(&self.conclusion, &self.known), instantiate(&self.goal, &self.known));
        let theorem = db.label_name(self.theorem);
        let mut message = format!("{} concludes {}, which does not match the goal {}", theorem, text(&conclusion), text(&goal));
        if let Some((ours, theirs)) = first_difference(&conclusion, &goal, &self.known, &self.conversions) {
            // The whole of both is no news.
            if ours != conclusion {
                message.push_str(&format!("; first difference: {} against {}", text(&ours), text(&theirs)));
            }
        }
        if !self.path.is_empty() {
            message.push_str("; path: ");
            for (label, index) in self.path.iter().rev() {
                message.push_str(&format!("{} hypothesis {} > ", db.label_name(*label), index + 1));
            }
            message.push_str(&theorem);
        }
        message
    }
}
