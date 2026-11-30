//! Tokenizer. Variables start with an upper-case letter or `_`; identifiers
//! (predicates, functions, keywords) with any other letter.

use crate::diag::{Diagnostic, Span};

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Ident(String),
    Var(String),
    Int(i64),
    Real(f64),
    Str(String),
    LParen,
    RParen,
    LBrack,
    RBrack,
    LBrace,
    RBrace,
    Comma,
    Semi,
    ColonDash,
    Tilde,
    Plus,
    Minus,
    Star,
    Slash,
    Caret,
    Question,
    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
    /// The first token on its line (for error recovery and messages).
    pub line_start: bool,
}

pub fn describe(tok: &Tok) -> String {
    match tok {
        Tok::Ident(s) | Tok::Var(s) => format!("'{s}'"),
        Tok::Int(i) => format!("'{i}'"),
        Tok::Real(f) => format!("'{f}'"),
        Tok::Str(s) => format!("string '{s}'"),
        Tok::LParen => "'('".into(),
        Tok::RParen => "')'".into(),
        Tok::LBrack => "'['".into(),
        Tok::RBrack => "']'".into(),
        Tok::LBrace => "'{'".into(),
        Tok::RBrace => "'}'".into(),
        Tok::Comma => "','".into(),
        Tok::Semi => "';'".into(),
        Tok::ColonDash => "':-'".into(),
        Tok::Tilde => "'~'".into(),
        Tok::Plus => "'+'".into(),
        Tok::Minus => "'-'".into(),
        Tok::Star => "'*'".into(),
        Tok::Slash => "'/'".into(),
        Tok::Caret => "'^'".into(),
        Tok::Question => "'?'".into(),
        Tok::Eof => "the end of the text".into(),
    }
}

pub fn lex(src: &str, diags: &mut Vec<Diagnostic>) -> Vec<Token> {
    let chars: Vec<(usize, char)> = src.char_indices().collect();
    let n = chars.len();
    let at = |i: usize| if i < n { chars[i].0 } else { src.len() };
    let ch = |i: usize| chars.get(i).map(|p| p.1);
    let mut out = Vec::new();
    let mut i = 0;
    let mut new_line = true;
    while i < n {
        let (pos, c) = chars[i];
        if c.is_whitespace() || c == '\u{feff}' {
            new_line |= c == '\n';
            i += 1;
            continue;
        }
        if c == '/' && ch(i + 1) == Some('/') {
            while i < n && chars[i].1 != '\n' {
                i += 1;
            }
            continue;
        }
        if c == '/' && ch(i + 1) == Some('*') {
            i += 2;
            loop {
                if i >= n {
                    diags.push(Diagnostic::error(Span::new(pos, pos + 2), "unterminated comment"));
                    break;
                }
                if chars[i].1 == '*' && ch(i + 1) == Some('/') {
                    i += 2;
                    break;
                }
                new_line |= chars[i].1 == '\n';
                i += 1;
            }
            continue;
        }
        let tok = if c.is_alphabetic() || c == '_' {
            while i < n && (chars[i].1.is_alphanumeric() || chars[i].1 == '_') {
                i += 1;
            }
            let text = src[pos..at(i)].to_string();
            if c.is_uppercase() || c == '_' { Tok::Var(text) } else { Tok::Ident(text) }
        } else if c.is_ascii_digit() {
            while i < n && chars[i].1.is_ascii_digit() {
                i += 1;
            }
            let mut real = false;
            if ch(i) == Some('.') && ch(i + 1).is_some_and(|d| d.is_ascii_digit()) {
                real = true;
                i += 1;
                while i < n && chars[i].1.is_ascii_digit() {
                    i += 1;
                }
            }
            if matches!(ch(i), Some('e' | 'E')) {
                let mut j = i + 1;
                if matches!(ch(j), Some('+' | '-')) {
                    j += 1;
                }
                if ch(j).is_some_and(|d| d.is_ascii_digit()) {
                    real = true;
                    i = j;
                    while i < n && chars[i].1.is_ascii_digit() {
                        i += 1;
                    }
                }
            }
            let text = &src[pos..at(i)];
            if real {
                Tok::Real(text.parse().unwrap_or(0.0))
            } else {
                match text.parse::<i64>() {
                    Ok(v) => Tok::Int(v),
                    Err(_) => {
                        diags.push(Diagnostic::error(Span::new(pos, at(i)), "integer literal is too large"));
                        Tok::Int(0)
                    }
                }
            }
        } else if c == '\'' || c == '"' {
            i += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < n {
                let d = chars[i].1;
                if d == c {
                    if ch(i + 1) == Some(c) {
                        s.push(c);
                        i += 2;
                        continue;
                    }
                    i += 1;
                    closed = true;
                    break;
                }
                if d == '\n' {
                    break;
                }
                s.push(d);
                i += 1;
            }
            if !closed {
                diags.push(Diagnostic::error(Span::new(pos, at(i)), "unterminated string"));
            }
            Tok::Str(s)
        } else {
            i += 1;
            match c {
                '(' => Tok::LParen,
                ')' => Tok::RParen,
                '[' => Tok::LBrack,
                ']' => Tok::RBrack,
                '{' => Tok::LBrace,
                '}' => Tok::RBrace,
                ',' => Tok::Comma,
                ';' => Tok::Semi,
                '~' => Tok::Tilde,
                '+' => Tok::Plus,
                '-' => Tok::Minus,
                '*' => Tok::Star,
                '/' => Tok::Slash,
                '^' => Tok::Caret,
                '?' => Tok::Question,
                ':' if ch(i) == Some('-') => {
                    i += 1;
                    Tok::ColonDash
                }
                _ => {
                    let msg = if c == ':' { "expected ':-'".to_string() } else { format!("unexpected character '{c}'") };
                    diags.push(Diagnostic::error(Span::new(pos, at(i)), msg));
                    continue;
                }
            }
        };
        out.push(Token { tok, span: Span::new(pos, at(i)), line_start: new_line });
        new_line = false;
    }
    out.push(Token { tok: Tok::Eof, span: Span::new(src.len(), src.len()), line_start: true });
    out
}
