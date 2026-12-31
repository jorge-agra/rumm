use crate::context::Context;
use crate::error::Result;
use crate::lang::{Db, Display};
use crate::parser::{Parse, Parser};
use crate::tactics::Tactics;
use crate::tactics::TacticsError;
use crate::tactics::{Proved, TacticsResult};
use core::fmt::Formatter;

/// A tactics which tries every script tactics with a given tag, in definition order, until one
/// of them proves the goal: `{ usetag closure }`.
///
pub struct UseTag {
    tag: String,
}

impl Parse for UseTag {
    fn parse(parser: &mut Parser) -> Result<Self> {
        let tag = parser.parse_tag()?;
        parser.parse_curly_bracket_close()?;
        Ok(UseTag { tag })
    }
}

impl Display for UseTag {
    fn format(&self, fmt: &mut Formatter, _db: &Db) -> std::result::Result<(), std::fmt::Error> {
        write!(fmt, "{{ usetag {} }}", self.tag)
    }
}

impl Tactics for UseTag {
    fn get_name(&self) -> String {
        format!("usetag {}", self.tag)
    }

    fn get_desc(&self) -> String {
        "A tactics which tries the script tactics with a given tag, until one of them produces a proof.".to_string()
    }

    fn execute(&self, context: &mut Context) -> TacticsResult<Proved> {
        context.enter(format_args!("Use tag {}", self.tag));
        let definitions = context.tactics_definitions().clone();
        let mut candidates = definitions.tagged(&self.tag).peekable();
        if candidates.peek().is_none() {
            context.exit(format_args!("No tactics is tagged {}", self.tag));
            return Err(TacticsError::UnknownTag(self.tag.clone()));
        }
        // A tag whose tactics came back to the same goal would do so again: each candidate at
        // each level, up to the depth limit.
        let Some(inner) = context.with_tag_goal(&self.tag) else {
            context.exit(format_args!("Already trying {} on this goal", self.tag));
            return Err(TacticsError::NoMatchFound);
        };
        for definition in candidates {
            // As a `use` without arguments. A failed candidate returns no `Subst`, so it leaves
            // nothing behind.
            context.message(format_args!("Trying {}", definition.name));
            match definition.execute(&mut inner.without_variables()) {
                Ok(proved) => {
                    context.exit(format_args!("{} complete", definition.name));
                    return Ok(proved);
                }
                Err(e) => context.message(format_args!("{:?}", e)),
            }
        }
        context.exit(format_args!("-- No tactics tagged {} succeeded --", self.tag));
        Err(TacticsError::NoMatchFound)
    }
}
