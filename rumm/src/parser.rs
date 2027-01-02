use crate::lang::TacticsExpression;
use crate::error::{Error, Result, Location};
use crate::lang::*;
use crate::script::Script;
use crate::tactics::*;
use logos::{Lexer, Logos};
use metamath_rs::Label;
use std::fmt::Display;
use std::fmt::Formatter;

// TODO in order to provide line number errors, I think we would need to implement Logos::Source...
// OR we add a token for newlines, which we use to count the line, and the position of the last line start :)

//	#[regex(r"/\\*(?:[^\\*]|\\*[^/])*\\*/", logos::skip)] // Skip multi-line comments
//	#[regex(r"/\\*([^*]|\\*+[^\\*/])*\\*+/", logos::skip)] // Skip multi-line comments

#[derive(Logos, Clone, Debug, PartialEq)]
pub enum Token {
    #[token("tactics")]
    TacticsKeyword,

    #[token("proof")]
    ProofKeyword,

    #[token("import")]
    ImportKeyword,

    #[token("include")]
    IncludeKeyword,

    #[token("load")]
    LoadKeyword,

    #[token("goal")]
    GoalKeyword,

    #[token("statement")]
    StatementKeyword,

    #[token("s/")]
    BeginSubstitutionKeyword,

    #[token("/")]
    SubstitutionKeyword,

    #[token("with")]
    WithKeyword,

    #[token("?")]
    TodoKeyword,

    #[token("!")]
    HypoKeyword,

    #[regex("\"[^\"]*\"", |lexer| {
	    let mut chars = lexer.slice().chars();
		chars.next(); // remove first char (apostrophe)
		chars.next_back(); // remove last char (apostrophe)
		String::from(chars.as_str())
		})]
    StringConstant(String),

    #[token("{")]
    CurlyBracketOpen,

    #[token("}")]
    CurlyBracketClose,

    #[token("(")]
    ParensOpen,

    #[token(")")]
    ParensClose,

    #[token("[")]
    SquareBracketOpen,

    #[token("]")]
    SquareBracketClose,

    #[token(",")]
    Comma,

    #[token("$")]
    FormulaStart,

    #[regex("~[a-zA-Z0-9.\\-_]+", |lexer| String::from(lexer.slice()))]
    TheoremLabel(String),

    #[regex("≈[a-zA-Z0-9.\\-_]+", |lexer| String::from(lexer.slice()))]
    TheoremIdentifier(String),

    #[regex("@[a-zA-Z0-9.\\-_]+", |lexer| String::from(lexer.slice()))]
    TacticsIdentifier(String),

    #[regex("\\+[a-zA-Z0-9.\\-_]+", |lexer| String::from(lexer.slice()))]
    FormulaIdentifier(String),

    #[regex("\\*[a-zA-Z0-9.\\-_]+", |lexer| String::from(lexer.slice()))]
    SubstitutionListIdentifier(String),

    #[regex("[a-zA-Z0-9.\\-_]+", |lexer| String::from(lexer.slice()))]
    Identifier(String),

    #[regex(r"/\*\*([^\*]|\*[^/])+\*/", |lexer| String::from(lexer.slice()))]
    // Descriptive comments
    DescriptiveComment(String),

    #[error]
    #[regex(r"[ \t\r\n]+", logos::skip)] // Skip spaces and line breaks
    #[regex(r"//[^\r\n]*(\r\n|\n)?", logos::skip)] // Skip line comments
    #[regex(r"/\*([^\*]|\*[^/])+\*/", logos::skip)] // Skip multi-line comments
    LexerError,
}

#[derive(Logos, Clone, Debug, PartialEq)]
enum MMToken {
    #[regex(r"[!-~]+", |lexer| String::from(lexer.slice()))]
    Token(String),

    #[regex(r"&[!-~]+", |lexer| String::from(lexer.slice()))]
    Variable(String),

    #[token("$")]
    End,

    #[error]
    #[regex(r"[ \t\r\n]+", logos::skip)] // Skip spaces and line breaks
    LexerError,
}

pub enum OptionalTactics {
    Some(TacticsExpression),
    With,
    None
}

pub enum FormulaOrSubstitutionListId {
    Formula(Term),
    SubstitutionListIdentifier(String),
}

impl Display for Token {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

pub struct Parser<'a> {
    filename: String,
    pub lexer: Lexer<'a, Token>,
    last_description: Option<String>,
    db: Db,
    debug: bool,
    /// `load` directives are skipped (with a warning) instead of reloading the database.
    ignore_load: bool,
    loaded: bool,
    pub file_library: bool,
    child: bool,
    visited: std::rc::Rc<std::cell::RefCell<std::collections::HashSet<std::path::PathBuf>>>,
    /// Whether a tactics definition citing a label the database lacks is skipped, as in a library
    /// shared by several databases, or an error, as in the script `rumm` runs.
    skip_missing_labels: bool,
    /// While a tactics definition which may be skipped is read: the labels it cites which the
    /// database lacks. `None` elsewhere, where such a label is an error.
    missing_labels: Option<Vec<String>>,
    /// What the parser noticed without failing, e.g. a skipped `load`.
    pub warnings: Vec<String>,
    /// The highest index of each work variable letter the text uses (`&W3`).
    pub highest: std::collections::BTreeMap<char, usize>,
}

impl<'a> Parser<'a> {
    pub fn from_str(filename: String, str: &'a str) -> Self {
        let db = Db::default();
        // The metavariables the script uses are declared when it loads its database.
        let highest = scan_metavariables(str);
        Parser {
            filename,
            lexer: Token::lexer(str),
            last_description: None,
            db,
            debug: true,
            ignore_load: false,
            loaded: false,
            file_library: true,
            child: false,
            visited: Default::default(),
            skip_missing_labels: false,
            missing_labels: None,
            warnings: Vec::new(),
            highest,
        }
    }

    /// A parser over a database which is already loaded (and stays so): the metavariables
    /// the text uses are declared in it, and a `load` directive is skipped with a warning
    /// when `ignore_load` is set.
    pub fn with_db(filename: String, str: &'a str, db: Db, ignore_load: bool) -> Result<Self> {
        let highest = scan_metavariables(str);
        Ok(Parser {
            filename,
            lexer: Token::lexer(str),
            last_description: None,
            db,
            debug: true,
            ignore_load,
            loaded: true,
            file_library: false,
            child: false,
            visited: Default::default(),
            skip_missing_labels: true,
            missing_labels: None,
            warnings: Vec::new(),
            highest,
        })
    }

    /// The database the parser works on.
    pub fn db(&self) -> &Db {
        &self.db
    }

    pub fn next_token(&mut self) -> Option<Token> {
        let mut token = self.lexer.next();
        while let Some(Token::DescriptiveComment(description)) = token {
            self.last_description = Some(description);
            token = self.lexer.next();
        }
        if self.debug && false {
            println!("\tToken: {:?} ({:?})", token, self.lexer.slice());
        }
        token
    }

    /// The next token, which stays the next one.
    fn peek_token(&self) -> Option<Token> {
        self.lexer.clone().find(|token| !matches!(token, Token::DescriptiveComment(_)))
    }

    pub fn parse_mandatory_token(&mut self, expected: &str) -> Result<Token> {
        self.next_token().ok_or_else(|| self.unexpected_end_of_file(expected))        
    }

    pub fn last_description(&mut self) -> Option<String> {
        let last_desscription = self.last_description.clone();
        self.last_description = None;
        last_desscription
    }

    /// The label a `~name` of the script stands for. One the database lacks is an error, except
    /// in a tactics definition of a library: it is noted there, and any label stands for it until the whole
    /// definition is read and dropped (see `parse_tactics_definition`).
    pub fn get_theorem_label(&mut self, name: String) -> Result<Label> {
        if let Some(label) = self.db.get_theorem_label(name[1..].to_string()) {
            return Ok(label);
        }
        if let (Some(missing), Some(any)) = (&mut self.missing_labels, self.db.placeholder_labels(1).first()) {
            if !missing.contains(&name) {
                missing.push(name);
            }
            return Ok(*any);
        }
        Err(Error::UnknownLabel { location: self.location(), label: name })
    }

    /// Reads a tactics definition (after its keyword). In a library, one which cites a label the
    /// database lacks is skipped with a warning (`None`): the other definitions stay usable.
    fn parse_tactics_definition(&mut self) -> Result<Option<TacticsDefinition>> {
        self.missing_labels = self.skip_missing_labels.then(Vec::new);
        let definition = TacticsDefinition::parse(self);
        let missing = self.missing_labels.take().unwrap_or_default();
        let definition = definition?;
        if missing.is_empty() {
            return Ok(Some(definition));
        }
        self.warnings.push(format!("{}: tactics {} skipped: the database has no {}", self.filename, definition.name, missing.join(", ")));
        Ok(None)
    }

    /// The tags of a tactics definition, if any: `tags [a, b]`. `parameters` says whether the
    /// tactics has some: it can't be tagged then, as `usetag` has no argument to give it.
    pub fn parse_tags(&mut self, name: &str, parameters: bool) -> Result<Vec<String>> {
        let mut tags = Vec::new();
        if self.peek_token() != Some(Token::Identifier("tags".to_string())) {
            return Ok(tags);
        }
        self.next_token();
        if parameters {
            return Err(Error::TaggedParameters { location: self.location(), name: name.to_string() });
        }
        self.parse_token(Token::SquareBracketOpen)?;
        loop {
            let tag = self.parse_tag()?;
            if !tags.contains(&tag) {
                tags.push(tag);
            }
            match self.next_token() {
                Some(Token::Comma) => {}
                Some(Token::SquareBracketClose) => return Ok(tags),
                Some(token) => return Err(self.parse_error("',' or ']'", token)),
                None => return Err(self.unexpected_end_of_file("',' or ']'")),
            }
        }
    }

    pub fn parse_tag(&mut self) -> Result<String> {
        match self.next_token() {
            Some(Token::Identifier(name)) => Ok(name),
            Some(token) => Err(self.parse_error("A tag name", token)),
            None => Err(self.unexpected_end_of_file("A tag name")),
        }
    }

    pub fn parse_token(&mut self, expected: Token) -> Result {
        match self.next_token() {
            Some(found) => {
                if found == expected {
                    Ok(())
                } else {
                    Err(self.parse_error(&expected.to_string(), found))
                }
            }
            None => Err(self.unexpected_end_of_file("Identifier")),
        }
    }

    pub fn parse_curly_bracket_close(&mut self) -> Result {
        self.parse_token(Token::CurlyBracketClose)
    }

    pub fn parse_string_constant(&mut self) -> Result<String> {
        match self.next_token() {
            Some(Token::StringConstant(string)) => Ok(string),
            Some(token) => Err(self.parse_error("String constant", token)),
            None => Err(self.unexpected_end_of_file("String constant")),
        }
    }

    pub fn parse_identifier(&mut self) -> Result<String> {
        match self.next_token() {
            Some(Token::Identifier(name)) => Ok(name),
            Some(token) => Err(self.parse_error("Identifier", token)),
            None => Err(self.unexpected_end_of_file("Identifier")),
        }
    }

    /// An identifier, or `None` at the closing curly bracket (which it consumes).
    pub fn parse_optional_identifier(&mut self) -> Result<Option<String>> {
        match self.next_token() {
            Some(Token::Identifier(name)) => Ok(Some(name)),
            Some(Token::CurlyBracketClose) => Ok(None),
            Some(token) => Err(self.parse_error("An identifier or '}'", token)),
            None => Err(self.unexpected_end_of_file("An identifier or '}'")),
        }
    }

    pub fn parse_optional_statement(&mut self) -> Result<Option<Label>> {
        match self.next_token() {
            Some(Token::CurlyBracketClose) => Ok(None),
            Some(Token::TheoremLabel(name)) => Ok(Some(self.get_theorem_label(name)?)),
            Some(token) => Err(self.parse_error("A Theorem Label", token)),
            None => Err(self.unexpected_end_of_file("A Theorem Label")),
        }
    }

    pub fn parse_theorem_label(&mut self) -> Result<Label> {
        match self.next_token() {
            Some(Token::TheoremLabel(name)) => self.get_theorem_label(name),
            Some(token) => Err(self.parse_error("A Theorem Label", token)),
            None => Err(self.unexpected_end_of_file("A Theorem Label")),
        }
    }

    pub fn parse_parameter_definition(&mut self) -> Result<Option<ParameterDefinition>> {
        let definition_result = ParameterDefinition::parse(self);
        match definition_result {
            Ok(parameter_definition) => Ok(Some(parameter_definition)),
            Err(Error::ParseError { found: Token::ParensClose, .. }) => Ok(None),
            Err(error) => Err(error),
        }
    }

    pub fn parse_substitution_expression(&mut self) -> Result<Option<SubstitutionExpression>> {
        match self.next_token() {
            Some(Token::CurlyBracketClose) => Ok(None),
            Some(Token::TheoremLabel(name)) => Ok(Some(SubstitutionExpression::Constant((self.get_theorem_label(name)?, FormulaExpression::parse(self)?)))),
            Some(Token::SubstitutionListIdentifier(id)) => Ok(Some(SubstitutionExpression::Variable(id))),
            Some(token) => Err(self.parse_error("A Theorem Label", token)),
            None => Err(self.unexpected_end_of_file("A Theorem Label")),
        }
    }

    pub fn parse_tactics(&mut self) -> Result<TacticsExpression> {
        match self.parse_optional_tactics() {
            Ok(OptionalTactics::Some(tactics)) => Ok(tactics),
            Ok(OptionalTactics::None) | Ok(OptionalTactics::With) => Err(self.parse_error(
                "A tactics, within braces '{ ... }', or the '?' unfinished tactics.",
                Token::CurlyBracketClose,
            )),
            Err(error) => Err(error),
        }
    }

    pub fn parse_optional_tactics(&mut self) -> Result<OptionalTactics> {
        match self.next_token() {
            Some(Token::CurlyBracketClose) => Ok(OptionalTactics::None),
            Some(Token::TacticsIdentifier(id)) => Ok(OptionalTactics::Some(TacticsExpression::Variable(id))),
            Some(Token::TodoKeyword) => TacticsExpression::cst(Skipped {}.into_arc()),
            Some(Token::HypoKeyword) => TacticsExpression::cst(Hypothesis {}.into_arc()),
            Some(Token::CurlyBracketOpen) => match self.next_token() {
                Some(Token::Identifier(name)) => match name.as_ref() {
                    "use" => TacticsExpression::cst(UseScriptTactics::parse(self)?.into_arc()),
                    "usetag" => TacticsExpression::cst(UseTag::parse(self)?.into_arc()),
                    "subgoal" => TacticsExpression::cst(Subgoal::parse(self)?.into_arc()),
                    "apply" => TacticsExpression::cst(Apply::parse(self)?.into_arc()),
                    "try" => TacticsExpression::cst(Try::parse(self)?.into_arc()),
                    "match" => TacticsExpression::cst(Match::parse(self)?.into_arc()),
                    "find" => TacticsExpression::cst(Find::parse(self)?.into_arc()),
                    "finddf" => TacticsExpression::cst(FindDf::parse(self)?.into_arc()),
                    "findhyp" => TacticsExpression::cst(FindHyp::parse(self)?.into_arc()),
                    "decide" => TacticsExpression::cst(Decide::parse(self)?.into_arc()),
                    _ => Err(Error::UnknownTacticsName(self.location(), name)),
                },
                Some(token) => Err(self.parse_error("A tactics name", token)),
                None => Err(self.unexpected_end_of_file("A tactics name")),
            },
            Some(Token::WithKeyword) => Ok(OptionalTactics::With),
            Some(token) => Err(self.parse_error(
                "A tactics, within braces '{ ... }', or the '?' unfinished tactics.",
                token,
            )),
            None => Err(self.unexpected_end_of_file(
                "A tactics, within braces '{ ... }', or the '?' unfinished tactics.",
            )),
        }
    }

    /// A formula of the script (after its opening `$`), as a term: its variables are
    /// constants, its `&W1`... work variables (by the letter table of the database). A name
    /// whose letter has no typecode is an unknown symbol.
    pub fn parse_mm_term(&mut self) -> Result<Term> {
        let letters = self.db.letters();
        let mut mmlex = self.lexer.to_owned().morph();
        let mut names: Vec<String> = Vec::new();
        for t in &mut mmlex {
            match t {
                MMToken::Token(name) | MMToken::Variable(name) => {
                    if work_of_name(&letters, &name).is_none() {
                        if self.db.get_symbol(name.clone()).is_none() {
                            self.lexer = mmlex.morph();
                            return Err(Error::UnknownSymbol { location: self.location(), symbol: name }.into());
                        }
                    }
                    names.push(name);
                }
                MMToken::End => break,
                MMToken::LexerError => {
                    self.lexer = mmlex.morph();
                    return Err(Error::MMLexerError { location: self.location() }.into());
                }
            }
        }
        self.lexer = mmlex.morph();
        let database = self.db.database();
        parse_term(&database, &names.join(" "), &|name| work_of_name(&letters, name), false)
            .map_err(|diag| Error::DBParseError { error: diag, location: self.location() }.into())
    }

    pub fn parse_formula(&mut self) -> Result<Term> {
        match self.parse_optional_formula() {
            Ok(Some(formula)) => Ok(formula),
            Ok(None) => Err(self.parse_error(
                "A formula, within dollar signs '$ ... $'.",
                Token::CurlyBracketClose,
            )),
            Err(error) => Err(error),
        }
    }

    pub fn parse_optional_formula(&mut self) -> Result<Option<Term>> {
        match self.next_token() {
            Some(Token::CurlyBracketClose) => Ok(None),
            Some(Token::FormulaStart) => {
                Ok(Some(self.parse_mm_term()?))
            }
            Some(token) => Err(self.parse_error(
                "A formula, within dollar signs '$ ... $'.",
                token,
            )),
            None => Err(self.unexpected_end_of_file(
                "A formula, within dollar signs '$ ... $'.",
            )),
        }
    }

    pub fn parse_formula_or_substvar(&mut self) -> Result<FormulaOrSubstitutionListId> {
        match self.next_token() {
            Some(Token::FormulaStart) => Ok(FormulaOrSubstitutionListId::Formula(self.parse_mm_term()?)),
            Some(Token::SubstitutionListIdentifier(id)) => Ok(FormulaOrSubstitutionListId::SubstitutionListIdentifier(id)),
            Some(token) => Err(self.parse_error(
                "A formula, within dollar signs '$ ... $', or a substitution list identifier, starting with a star '*'",
                token,
            )),
            None => Err(self.unexpected_end_of_file(
                "A formula, within dollar signs '$ ... $', or a substitution list identifier, starting with a star '*'",
            )),
        }
    }

    pub fn parse_formula_expression(&mut self) -> Result<FormulaExpression> {
        FormulaExpression::parse(self)
    }

    pub fn parse_parameters(&mut self) -> Result<Vec<Expression>> {
        let mut parameters = Vec::new();
        loop {
            if let Some(p) = self.parse_optional_parameter()? {
                if let Expression::SubstitutionList(_) = &p {
                    parameters.push(p);
                    return Ok(parameters);
                } else {
                    parameters.push(p);
                }
            } else {
                return Ok(parameters);
            }
        }
    }

    pub fn parse_optional_parameter(&mut self) -> Result<Option<Expression>> {
        match self.next_token() {
            Some(Token::TheoremIdentifier(id)) => Ok(Some(Expression::Statement(StatementExpression::Variable(id)))),
            Some(Token::TacticsIdentifier(id)) => Ok(Some(Expression::Tactics(TacticsExpression::Variable(id)))),
            Some(Token::FormulaIdentifier(id)) => Ok(Some(Expression::Formula(FormulaExpression::Variable(id)))),
            Some(Token::TheoremLabel(name)) => Ok(Some(Expression::Statement(StatementExpression::Constant(self.get_theorem_label(name)?)))),
            Some(Token::TodoKeyword) => Expression::tactics(Skipped {}.into_arc()),
            Some(Token::HypoKeyword) => Expression::tactics(Hypothesis {}.into_arc()),
            Some(Token::CurlyBracketOpen) => match self.next_token() {
                Some(Token::Identifier(name)) => match name.as_ref() {
                    "use" => Expression::tactics(UseScriptTactics::parse(self)?.into_arc()),
                    "usetag" => Expression::tactics(UseTag::parse(self)?.into_arc()),
                    "subgoal" => Expression::tactics(Subgoal::parse(self)?.into_arc()),
                    "apply" => Expression::tactics(Apply::parse(self)?.into_arc()),
                    "try" => Expression::tactics(Try::parse(self)?.into_arc()),
                    "match" => Expression::tactics(Match::parse(self)?.into_arc()),
                    "find" => Expression::tactics(Find::parse(self)?.into_arc()),
                    "finddf" => Expression::tactics(FindDf::parse(self)?.into_arc()),
                    "findhyp" => Expression::tactics(FindHyp::parse(self)?.into_arc()),
                    "decide" => Expression::tactics(Decide::parse(self)?.into_arc()),
                    _ => Err(Error::UnknownTacticsName(self.location(), name)),
                },
                Some(token) => Err(self.parse_error("A tactics name", token)),
                None => Err(self.unexpected_end_of_file("A tactics name")),
            },
            Some(Token::FormulaStart) => Ok(Some(Expression::Formula(FormulaExpression::Formula(self.parse_mm_term()?)))),
            Some(Token::WithKeyword) => Ok(Some(Expression::SubstitutionList(SubstitutionListExpression::parse(self)?))),
            Some(Token::CurlyBracketClose) => Ok(None),
            Some(token) => Err(self.parse_error(
                "The tactics or the proof keywords",
                token,
            ))?,
            None => Err(self.unexpected_end_of_file(
                "The tactics or the proof keywords",
            ))?,
        }
    }

    fn parse_commands(&mut self, tactics_definitions: &mut Vec<TacticsDefinition>, proof_definitions: &mut Vec<ProofDefinition>) -> Result {
        loop {
            match self.next_token() {
                Some(Token::LoadKeyword) => {
                    let filename = self.parse_string_constant()?;
                    if self.ignore_load {
                        self.warnings.push(format!("load \"{}\" ignored: the database of this process is in force", filename));
                        if let Some(warning) = self.warnings.last_mut() { *warning = format!("{}: {}", self.filename, warning); }
                    } else {
                        self.db.parse(&filename)?; // Root load resolution remains process-relative.
                        self.loaded = true;
                    }
                }
                Some(Token::IncludeKeyword) => {
                    let location = self.location();
                    // Text libraries are refused before even resolving the operand.
                    if !self.file_library {
                        return Err(Error::Include { location, message: "include requires a file library; use library instead of library_text".into() });
                    }
                    if !self.loaded {
                        return Err(Error::Include { location, message: "put load before include".into() });
                    }
                    let operand = self.parse_string_constant()?;
                    let path = std::path::Path::new(&self.filename).parent().unwrap_or(std::path::Path::new(".")).join(&operand);
                    let canonical = std::fs::canonicalize(&path).map_err(|e| Error::Include {
                        location: location.clone(), message: format!("cannot include {}: {}", path.display(), e),
                    })?;
                    if !self.visited.borrow_mut().insert(canonical.clone()) {
                        self.warnings.push(format!("{}:{}: {} already included", location.filename, location.line_number, canonical.display()));
                        continue;
                    }
                    let text = std::fs::read_to_string(&canonical).map_err(|e| Error::Include {
                        location, message: format!("cannot include {}: {}", path.display(), e),
                    })?;
                    let mut child = Parser::with_db(canonical.to_string_lossy().into_owned(), &text, self.db.clone(), true)?;
                    child.file_library = true;
                    child.child = true;
                    child.visited = self.visited.clone();
                    let result = child.parse_commands(tactics_definitions, proof_definitions);
                    self.warnings.extend(child.warnings);
                    for (letter, index) in child.highest {
                        let slot = self.highest.entry(letter).or_insert(0);
                        *slot = (*slot).max(index);
                    }
                    result?;
                }
                Some(Token::TacticsKeyword) => {
                    tactics_definitions.extend(self.parse_tactics_definition()?);
                }
                Some(Token::ProofKeyword) => {
                    if self.child {
                        self.warnings.push(format!("{}:{}: proof ignored: included files contribute only tactics", self.filename, self.location().line_number));
                        self.skip_child_proof()?;
                    } else {
                        proof_definitions.push(ProofDefinition::parse(self)?);
                    }
                }
                Some(token) => {
                    return Err(self.parse_error(
                        "The tactics or the proof keywords",
                        token,
                    ));
                }
                None => {
                    return Ok(());
                }
            }
        }
    }

    /// Skips a proof of an included file without resolving its labels or symbols. Braces may span
    /// lines; formulas are read with their own lexer, as one may hold any token (`"`, `{`, `//`).
    /// A proof the end of the file cuts short is an error: it would hide the tactics after it.
    fn skip_child_proof(&mut self) -> Result {
        let mut depth = 0usize;
        while let Some(token) = self.peek_token() {
            if depth == 0 && matches!(token, Token::LoadKeyword | Token::IncludeKeyword | Token::TacticsKeyword | Token::ProofKeyword | Token::ImportKeyword) {
                return Ok(());
            }
            match self.next_token() {
                Some(Token::CurlyBracketOpen) => depth += 1,
                Some(Token::CurlyBracketClose) => depth = depth.saturating_sub(1),
                Some(Token::FormulaStart) => self.skip_formula()?,
                _ => {}
            }
        }
        if depth > 0 {
            return Err(self.unexpected_end_of_file("'}'"));
        }
        Ok(())
    }

    /// Skips a formula, after its opening `$`, to its closing one.
    fn skip_formula(&mut self) -> Result {
        let mut mmlex = self.lexer.to_owned().morph::<MMToken>();
        let closed = mmlex.any(|token| token == MMToken::End);
        self.lexer = mmlex.morph();
        if closed { Ok(()) } else { Err(self.unexpected_end_of_file("'$'")) }
    }

    pub fn parse_script(&mut self) -> Result<Script> {
        let mut tactics_definitions = Vec::new();
        let mut proof_definitions = Vec::new();
        if self.file_library {
            if let Ok(path) = std::fs::canonicalize(&self.filename) {
                self.visited.borrow_mut().insert(path);
            }
        }
        self.parse_commands(&mut tactics_definitions, &mut proof_definitions)?;
        let mut script = Script::new(
            self.db.clone(),
            tactics_definitions,
            proof_definitions,
        );
        script.warnings = self.warnings.clone();
        script.highest = self.highest.clone();
        Ok(script)
    }

    pub fn location(&self) -> Location {
        let filename = self.filename.clone();
        let span = self.lexer.span();
        let source = self.lexer.source();
        let mut line_number = 1;
        let mut line_start = 0;
        // Keep terminators while counting bytes: lines() strips both bytes of CRLF.
        for line in source.split_inclusive('\n') {
            if span.start < line_start + line.len() || !line.ends_with('\n') {
                let line = line.strip_suffix("\r\n")
                    .or_else(|| line.strip_suffix('\n')).unwrap_or(line);
                return Location {
                    filename,
                    line_number,
                    line: line.to_string(),
                    start: span.start - line_start,
                    end: span.end - line_start,
                };
            }
            line_start += line.len();
            line_number += 1;
        }
        // EOF after a terminator belongs to the next (empty) line.
        Location {
            filename,
            line: String::new(),
            line_number,
            start: span.start - line_start,
            end: span.end - line_start,
        }
    }

    pub fn parse_error(&self, expected: &str, found: Token) -> Error {
        Error::ParseError {
            location: self.location(),
            expected: expected.to_string(),
            found,
        }
    }

    pub fn unexpected_end_of_file(&self, expected: &str) -> Error {
        Error::UnexpectedEndOfFile {
            location: self.location(),
            expected: expected.to_string(),
        }
    }
}

pub trait Parse {
    fn parse(parser: &mut Parser) -> Result<Self>
    where
        Self: Sized;
}
