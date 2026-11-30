//! Recursive-descent parser for DLQ programs (grammar: dissertation, Appendix A).
//!
//! Sections: `declare`, `rules`, `restrictions`, and two extensions:
//! `facts` (ground atoms for `ext` predicates) and bodiless rules `p(..);`.
//! The parser recovers at the next `;` so one run reports several errors.

use crate::ast::*;
use crate::diag::{Diagnostic, Span};
use crate::lexer::{Tok, Token, describe};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Section {
    None,
    Declare,
    Facts,
    Rules,
    Restrictions,
    Goal,
}

type PResult<T> = Result<T, ()>;

pub fn parse(tokens: &[Token], diags: &mut Vec<Diagnostic>) -> Program {
    let mut p = Parser { toks: tokens, pos: 0, diags, anon: 0 };
    let mut prog = Program::default();
    let mut section = Section::None;
    while !p.at_eof() {
        if let Some(s) = p.section_keyword() {
            let keyword = p.span();
            let Tok::Ident(name) = p.peek().clone() else { unreachable!() };
            p.pos += 1;
            prog.sections.push(SectionSpan { name: name.to_ascii_lowercase(), keyword, end: keyword.end });
            section = s;
            continue;
        }
        let start = p.pos;
        let res = match section {
            Section::Declare => p.decl().map(|d| prog.decls.push(d)),
            Section::Facts => p.fact().map(|(a, span)| {
                prog.facts.push(a);
                prog.fact_spans.push(span);
            }),
            Section::Rules => p.rule_or_fact(&mut prog),
            Section::Restrictions => p.restriction().map(|r| prog.restrictions.push(r)),
            Section::Goal => p.goal().map(|a| prog.goals.push(a)),
            Section::None => p.err("expected a section: declare, facts, rules or restrictions"),
        };
        if res.is_err() {
            p.recover(start);
        } else if let Some(s) = prog.sections.last_mut() {
            s.end = p.prev_span().end;
        }
    }
    prog
}

struct Parser<'a> {
    toks: &'a [Token],
    pos: usize,
    diags: &'a mut Vec<Diagnostic>,
    anon: usize,
}

impl Parser<'_> {
    fn peek(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn peek_at(&self, k: usize) -> &Tok {
        &self.toks[(self.pos + k).min(self.toks.len() - 1)].tok
    }

    fn span(&self) -> Span {
        self.toks[self.pos].span
    }

    fn prev_span(&self) -> Span {
        self.toks[self.pos.saturating_sub(1)].span
    }

    fn at_eof(&self) -> bool {
        matches!(self.peek(), Tok::Eof)
    }

    fn eat(&mut self, t: &Tok) -> bool {
        if self.peek() == t {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn err<T>(&mut self, msg: impl Into<String>) -> PResult<T> {
        let span = self.span();
        self.diags.push(Diagnostic::error(span, msg));
        Err(())
    }

    fn expect(&mut self, t: &Tok, what: &str) -> PResult<Span> {
        if self.peek() == t {
            self.pos += 1;
            Ok(self.prev_span())
        } else {
            let msg = format!("expected {what}, found {}", describe(self.peek()));
            self.err(msg)
        }
    }

    fn ident(&mut self, what: &str) -> PResult<String> {
        if let Tok::Ident(s) = self.peek() {
            let s = s.clone();
            self.pos += 1;
            return Ok(s);
        }
        let msg = match self.peek() {
            Tok::Var(v) => format!("expected {what}, found variable '{v}' (names of predicates start with a lower-case letter)"),
            other => format!("expected {what}, found {}", describe(other)),
        };
        self.err(msg)
    }

    /// A section keyword at the start of an item (not a predicate of that name).
    fn section_keyword(&self) -> Option<Section> {
        let Tok::Ident(s) = self.peek() else { return None };
        if matches!(self.peek_at(1), Tok::LParen) {
            return None;
        }
        match s.to_ascii_lowercase().as_str() {
            "declare" => Some(Section::Declare),
            "facts" => Some(Section::Facts),
            "rules" => Some(Section::Rules),
            "restrictions" => Some(Section::Restrictions),
            "goal" => Some(Section::Goal),
            _ => None,
        }
    }

    /// Skips to just after the next `;`, or to a section keyword.
    fn recover(&mut self, start: usize) {
        if self.pos == start && !self.at_eof() {
            self.pos += 1;
        }
        self.skip_item();
    }

    fn skip_item(&mut self) {
        while !self.at_eof() {
            if self.section_keyword().is_some() {
                return;
            }
            let semi = matches!(self.peek(), Tok::Semi);
            self.pos += 1;
            if semi {
                return;
            }
        }
    }

    // ---- declarations ----

    fn decl(&mut self) -> PResult<PredDecl> {
        let start = self.span();
        let name = self.ident("a predicate name")?;
        self.expect(&Tok::LParen, "'('")?;
        let mut fields = Vec::new();
        if !self.eat(&Tok::RParen) {
            loop {
                fields.push(self.field()?);
                if self.eat(&Tok::Comma) {
                    continue;
                }
                self.expect(&Tok::RParen, "',' or ')'")?;
                break;
            }
        }
        let mut ext = false;
        if let Tok::Ident(s) = self.peek() {
            if s.eq_ignore_ascii_case("ext") {
                ext = true;
                self.pos += 1;
            }
        }
        let end = self.expect(&Tok::Semi, "';'")?;
        Ok(PredDecl { name, fields, ext, span: start.join(end) })
    }

    fn field(&mut self) -> PResult<Field> {
        let start = self.span();
        let name = match self.peek().clone() {
            Tok::Ident(s) | Tok::Var(s) => {
                self.pos += 1;
                s
            }
            _ => return self.err("expected a field name"),
        };
        let type_span = self.span();
        let Tok::Ident(tname) = self.peek().clone() else {
            return self.err("expected a type: counter, int, real, date or string");
        };
        self.pos += 1;
        let ty = match tname.to_ascii_lowercase().as_str() {
            "counter" => Type::Counter,
            "int" | "integer" => Type::Int,
            "real" => Type::Real,
            "date" => Type::Date,
            "string" => {
                if self.eat(&Tok::LBrack) {
                    let Tok::Int(n) = self.peek().clone() else {
                        return self.err("expected a string length");
                    };
                    if n <= 0 || n > i64::from(u32::MAX) {
                        return self.err("the string length must be positive");
                    }
                    self.pos += 1;
                    self.expect(&Tok::RBrack, "']'")?;
                    Type::Str(Some(n as u32))
                } else {
                    Type::Str(None)
                }
            }
            other => {
                let msg = format!("unknown type '{other}'; expected counter, int, real, date or string");
                self.diags.push(Diagnostic::error(type_span, msg));
                return Err(());
            }
        };
        Ok(Field { name, ty, span: start.join(self.prev_span()) })
    }

    // ---- facts, rules, restrictions ----

    /// A fact and its whole item (the `;` included).
    fn fact(&mut self) -> PResult<(Atom, Span)> {
        let a = self.atom()?;
        let end = self.expect(&Tok::Semi, "';'")?;
        let span = a.span.join(end);
        Ok((a, span))
    }

    /// `?- p(..);` (the `?-` is optional).
    fn goal(&mut self) -> PResult<Atom> {
        if self.eat(&Tok::Question) {
            self.expect(&Tok::Minus, "'-' of '?-'")?;
        }
        let a = self.atom()?;
        self.expect(&Tok::Semi, "';'")?;
        Ok(a)
    }

    fn rule_or_fact(&mut self, prog: &mut Program) -> PResult<()> {
        let head = self.atom()?;
        if self.eat(&Tok::Semi) {
            prog.fact_spans.push(head.span.join(self.prev_span()));
            prog.facts.push(head);
            return Ok(());
        }
        self.expect(&Tok::ColonDash, "':-' or ';'")?;
        let body = self.body()?;
        let end = self.expect(&Tok::Semi, "';'")?;
        prog.rules.push(Rule { span: head.span.join(end), head, body });
        Ok(())
    }

    fn restriction(&mut self) -> PResult<Restriction> {
        let start = self.span();
        let message = if self.eat(&Tok::ColonDash) {
            None
        } else {
            let a = self.atom()?;
            if !a.name.eq_ignore_ascii_case("incorr_db") || a.args.len() != 1 {
                let msg = "a restriction is ':- body;' or 'incorr_db(message) :- body;'";
                self.diags.push(Diagnostic::error(a.span, msg));
                return Err(());
            }
            self.expect(&Tok::ColonDash, "':-'")?;
            a.args.into_iter().next()
        };
        let body = self.body()?;
        let end = self.expect(&Tok::Semi, "';'")?;
        Ok(Restriction { message, body, span: start.join(end) })
    }

    fn atom(&mut self) -> PResult<Atom> {
        let start = self.span();
        let name = self.ident("a predicate name")?;
        self.expect(&Tok::LParen, "'('")?;
        let args = self.args_until_rparen()?;
        Ok(Atom { name, args, span: start.join(self.prev_span()) })
    }

    fn args_until_rparen(&mut self) -> PResult<Vec<Expr>> {
        let mut args = Vec::new();
        if self.eat(&Tok::RParen) {
            return Ok(args);
        }
        loop {
            args.push(self.expr()?);
            if self.eat(&Tok::Comma) {
                continue;
            }
            self.expect(&Tok::RParen, "',' or ')'")?;
            return Ok(args);
        }
    }

    fn body(&mut self) -> PResult<Vec<Literal>> {
        let mut lits = vec![self.literal()?];
        while self.eat(&Tok::Comma) {
            lits.push(self.literal()?);
        }
        Ok(lits)
    }

    /// `p(..)`, `[..]`, `{..}`, `~[..]`, `~{..}`; `~p(..)` is sugar for `~[p(..)]`.
    fn literal(&mut self) -> PResult<Literal> {
        let start = self.span();
        let negated = self.eat(&Tok::Tilde);
        let (partial, close) = match self.peek() {
            Tok::LBrack => (false, Tok::RBrack),
            Tok::LBrace => (true, Tok::RBrace),
            Tok::Ident(_) => {
                let a = self.atom()?;
                if !negated {
                    return Ok(Literal::Atom(a));
                }
                let span = start.join(a.span);
                return Ok(Literal::Attr(Attr { negated, partial: false, body: vec![Literal::Atom(a)], span }));
            }
            other => {
                let msg = format!("expected a predicate, '[', '{{' or '~', found {}", describe(other));
                return self.err(msg);
            }
        };
        self.pos += 1;
        let body = self.body()?;
        let what = if partial { "'}'" } else { "']'" };
        let end = self.expect(&close, what)?;
        Ok(Literal::Attr(Attr { negated, partial, body, span: start.join(end) }))
    }

    // ---- expressions: + - (left), * / (left), ^ (right), unary - ----

    fn expr(&mut self) -> PResult<Expr> {
        let mut left = self.term()?;
        loop {
            let op = match self.peek() {
                Tok::Plus => BinOp::Add,
                Tok::Minus => BinOp::Sub,
                _ => return Ok(left),
            };
            self.pos += 1;
            let right = self.term()?;
            let span = left.span().join(right.span());
            left = Expr::Bin(op, Box::new(left), Box::new(right), span);
        }
    }

    fn term(&mut self) -> PResult<Expr> {
        let mut left = self.power()?;
        loop {
            let op = match self.peek() {
                Tok::Star => BinOp::Mul,
                Tok::Slash => BinOp::Div,
                _ => return Ok(left),
            };
            self.pos += 1;
            let right = self.power()?;
            let span = left.span().join(right.span());
            left = Expr::Bin(op, Box::new(left), Box::new(right), span);
        }
    }

    fn power(&mut self) -> PResult<Expr> {
        let base = self.unary()?;
        if self.eat(&Tok::Caret) {
            let exp = self.power()?;
            let span = base.span().join(exp.span());
            return Ok(Expr::Bin(BinOp::Pow, Box::new(base), Box::new(exp), span));
        }
        Ok(base)
    }

    fn unary(&mut self) -> PResult<Expr> {
        let start = self.span();
        if self.eat(&Tok::Minus) {
            let e = self.unary()?;
            let span = start.join(e.span());
            return Ok(Expr::Neg(Box::new(e), span));
        }
        self.primary()
    }

    fn primary(&mut self) -> PResult<Expr> {
        let span = self.span();
        let tok = self.peek().clone();
        match tok {
            Tok::Var(name) => {
                self.pos += 1;
                if name == "_" {
                    self.anon += 1;
                    Ok(Expr::Var { name: format!("_#{}", self.anon), anon: true, span })
                } else {
                    Ok(Expr::Var { name, anon: false, span })
                }
            }
            Tok::Int(i) => {
                self.pos += 1;
                Ok(Expr::Int(i, span))
            }
            Tok::Real(f) => {
                self.pos += 1;
                Ok(Expr::Real(f, span))
            }
            Tok::Str(s) => {
                self.pos += 1;
                Ok(Expr::Str(s, span))
            }
            Tok::LParen => {
                self.pos += 1;
                let e = self.expr()?;
                self.expect(&Tok::RParen, "')'")?;
                Ok(e)
            }
            Tok::Ident(name) => {
                self.pos += 1;
                if self.eat(&Tok::LParen) {
                    let args = self.args_until_rparen()?;
                    Ok(Expr::Call(name, args, span.join(self.prev_span())))
                } else {
                    // A bare lower-case name is a string constant, as in Prolog.
                    Ok(Expr::Str(name, span))
                }
            }
            other => self.err(format!("expected a term, found {}", describe(&other))),
        }
    }
}
