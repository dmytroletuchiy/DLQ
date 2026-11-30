//! Runtime values and their comparison and conversion rules.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::ast::Type;

#[derive(Clone, Debug)]
pub enum Value {
    Int(i64),
    Real(f64),
    Str(Rc<str>),
}

impl Value {
    pub fn str(s: &str) -> Value {
        Value::Str(Rc::from(s))
    }

    /// A real with negative zero folded into zero, so equal numbers hash equally.
    pub fn real(f: f64) -> Value {
        Value::Real(if f == 0.0 { 0.0 } else { f })
    }

    pub fn type_name(&self) -> &'static str {
        match self {
            Value::Int(_) => "int",
            Value::Real(_) => "real",
            Value::Str(_) => "string",
        }
    }

    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Value::Int(i) => Some(*i as f64),
            Value::Real(f) => Some(*f),
            Value::Str(_) => None,
        }
    }
}

/// Structural equality (used by the fact store): `Int(2) != Real(2.0)`.
/// Columns are coerced to their declared type, so stored values never mix.
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Real(a), Value::Real(b)) => a.to_bits() == b.to_bits(),
            (Value::Str(a), Value::Str(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Value {}

impl Hash for Value {
    fn hash<H: Hasher>(&self, h: &mut H) {
        match self {
            Value::Int(i) => {
                0u8.hash(h);
                i.hash(h);
            }
            Value::Real(f) => {
                1u8.hash(h);
                f.to_bits().hash(h);
            }
            Value::Str(s) => {
                2u8.hash(h);
                s.hash(h);
            }
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Int(i) => write!(f, "{i}"),
            Value::Real(x) => write!(f, "{x:?}"),
            Value::Str(s) => f.write_str(s),
        }
    }
}

/// Orders numbers with numbers and strings with strings; anything else is incomparable.
pub fn compare(a: &Value, b: &Value) -> Option<Ordering> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => Some(x.cmp(y)),
        (Value::Str(x), Value::Str(y)) => Some(x.cmp(y)),
        _ => a.as_f64()?.partial_cmp(&b.as_f64()?),
    }
}

/// Logical equality: `2` and `2.0` are the same number.
pub fn same(a: &Value, b: &Value) -> bool {
    compare(a, b) == Some(Ordering::Equal)
}

/// Converts a value to the representation a column of type `ty` stores.
pub fn coerce(v: Value, ty: &Type) -> Result<Value, String> {
    match ty {
        Type::Counter | Type::Int => match v {
            Value::Int(_) => Ok(v),
            Value::Real(f) if f.fract() == 0.0 && f.abs() < 9.0e15 => Ok(Value::Int(f as i64)),
            other => Err(format!("expected an int, got {} {other}", other.type_name())),
        },
        Type::Real => match v {
            Value::Int(i) => Ok(Value::real(i as f64)),
            Value::Real(_) => Ok(v),
            other => Err(format!("expected a real, got {} '{other}'", other.type_name())),
        },
        Type::Str(_) | Type::Date => match v {
            Value::Str(_) => Ok(v),
            other => Err(format!("expected a string, got {} {other}", other.type_name())),
        },
    }
}
