//! Abstract syntax of DLQ programs.

use crate::diag::Span;

/// Column types of a predicate scheme.
#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    /// System type: each derived fact gets the next number.
    Counter,
    Int,
    Real,
    /// Stored as a string for now.
    Date,
    /// `string` or `string[n]`; the length is kept for the database mapping.
    Str(Option<u32>),
}

impl Type {
    pub fn name(&self) -> String {
        match self {
            Type::Counter => "counter".into(),
            Type::Int => "int".into(),
            Type::Real => "real".into(),
            Type::Date => "date".into(),
            Type::Str(None) => "string".into(),
            Type::Str(Some(n)) => format!("string[{n}]"),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Field {
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

/// `name(field type, ...) [ext];`
#[derive(Clone, Debug)]
pub struct PredDecl {
    pub name: String,
    pub fields: Vec<Field>,
    /// Extensional: facts come from outside (a facts section or a database).
    pub ext: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Atom {
    pub name: String,
    pub args: Vec<Expr>,
    pub span: Span,
}

/// A quantifier expression: `[..]` full, `{..}` partial, `~` negated.
///
/// Full: "exists" / "does not exist" in the complete model of lower strata.
/// Partial: "already exists" / "does not exist yet" in the partial model,
/// i.e. among the facts derived before the current step.
#[derive(Clone, Debug)]
pub struct Attr {
    pub negated: bool,
    pub partial: bool,
    pub body: Vec<Literal>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Literal {
    Atom(Atom),
    Attr(Attr),
}

impl Literal {
    pub fn span(&self) -> Span {
        match self {
            Literal::Atom(a) => a.span,
            Literal::Attr(a) => a.span,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Rule {
    pub head: Atom,
    pub body: Vec<Literal>,
    pub span: Span,
}

/// `incorr_db(message) :- body;` or `:- body;`
#[derive(Clone, Debug)]
pub struct Restriction {
    pub message: Option<Expr>,
    pub body: Vec<Literal>,
    pub span: Span,
}

/// A weak constraint: `penalty(weight) :- body;` or `penalty(weight, level) :- body;`.
/// Each distinct way the body holds adds the weight to the model's cost at
/// the level (1 when omitted); model search keeps the cheapest models.
#[derive(Clone, Debug)]
pub struct Weak {
    pub weight: Expr,
    pub level: Option<Expr>,
    pub body: Vec<Literal>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Pow,
}

impl BinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Pow => "^",
        }
    }
}

#[derive(Clone, Debug)]
pub enum Expr {
    /// `anon` marks `_`; the parser gives each one a unique name.
    Var { name: String, anon: bool, span: Span },
    Int(i64, Span),
    Real(f64, Span),
    Str(String, Span),
    Neg(Box<Expr>, Span),
    Bin(BinOp, Box<Expr>, Box<Expr>, Span),
    Call(String, Vec<Expr>, Span),
}

impl Expr {
    pub fn span(&self) -> Span {
        match self {
            Expr::Var { span, .. } => *span,
            Expr::Int(_, s) | Expr::Real(_, s) | Expr::Str(_, s) => *s,
            Expr::Neg(_, s) | Expr::Bin(_, _, _, s) | Expr::Call(_, _, s) => *s,
        }
    }

    /// Appends the names of the variables in the expression.
    pub fn vars(&self, out: &mut Vec<String>) {
        match self {
            Expr::Var { name, .. } => out.push(name.clone()),
            Expr::Int(..) | Expr::Real(..) | Expr::Str(..) => {}
            Expr::Neg(e, _) => e.vars(out),
            Expr::Bin(_, a, b, _) => {
                a.vars(out);
                b.vars(out);
            }
            Expr::Call(_, args, _) => args.iter().for_each(|a| a.vars(out)),
        }
    }
}

/// The user-facing name of a variable (`_` for anonymous ones).
pub fn var_display(name: &str) -> &str {
    if name.starts_with("_#") { "_" } else { name }
}

#[derive(Debug, Default)]
pub struct Program {
    pub decls: Vec<PredDecl>,
    pub facts: Vec<Atom>,
    pub rules: Vec<Rule>,
    pub restrictions: Vec<Restriction>,
    /// The `weak` section: weak constraints.
    pub weaks: Vec<Weak>,
    /// `goal ?- p(..);` — only what the goals depend on is computed.
    pub goals: Vec<Atom>,
    /// Per fact: its whole item, the trailing `;` included (for editors).
    pub fact_spans: Vec<Span>,
    /// The sections in order of appearance (for editors).
    pub sections: Vec<SectionSpan>,
}

/// A section of the program: its keyword and where its last item ends.
#[derive(Clone, Debug)]
pub struct SectionSpan {
    pub name: String,
    pub keyword: Span,
    pub end: usize,
}
