//! Static Bytes materialization (muse #47989: expand the subset
//! to non-UTF-8 binaries). `bytes_from_static` is the single
//! entry point every context uses to turn a static string or
//! binary into a Bytes value: record fields, map keys/values,
//! comparisons, call arguments, @test expectations.
//!
//! A printable string keeps the long-standing emission
//! (format + bytes_from_str), so existing generated code is
//! unchanged. A binary holding non-printable or non-UTF-8 bytes
//! cannot ride a string literal, so it materializes byte-exactly:
//! bytes_new + one bytes_push per byte, the idiom forms.rs uses
//! for binary construction segments. Both emissions need the
//! sla_std/bytes.sla import, which every call site already
//! triggers (records / maps / Bin+comparison / Bytes params; see
//! print.rs uses_bytes and bytes_scan.rs).
//!
//! A char list is an Erlang string, not a binary: a non-printable
//! char list stays refused 4012 loudly instead of silently
//! picking a byte encoding for it. Refusal messages name the
//! value shape, not a call-site context.

use esa_ast::{Refusal, Value};

use crate::{Translator, Writer};

/// Escape a string for an SLA string literal.
fn sla_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

/// A char list as a Rust string (byte-valued chars only).
fn char_list_to_string(v: &Value) -> Option<String> {
    match v {
        Value::List(items) => {
            let mut s = String::new();
            for x in items {
                match x {
                    Value::Int(n) if (0..=255).contains(n) => {
                        s.push((*n as u8) as char)
                    }
                    _ => return None,
                }
            }
            Some(s)
        }
        _ => None,
    }
}

impl Translator {
    /// Emit a Bytes value holding exactly `bs` (any bytes,
    /// including non-UTF-8) and return its code.
    pub(crate) fn bytes_exact(&mut self, bs: &[u8], w: &mut Writer) -> String {
        let mut cur = self.tmp();
        w.w(&format!("let {} = bytes_new();", cur));
        for b in bs {
            let nb = self.tmp();
            w.w(&format!("let {} = bytes_push(&{}, ({} as u8));", nb, cur, b));
            cur = nb;
        }
        cur
    }

    /// Emit a Bytes value for a static string (a char list) or a
    /// static binary and return the Bytes code. Printable values
    /// go through format + bytes_from_str; a binary with
    /// non-printable or non-UTF-8 bytes materializes byte-exactly.
    /// A non-printable char list is refused 4012 (see module doc).
    pub(crate) fn bytes_from_static(
        &mut self,
        v: &Value,
        w: &mut Writer,
    ) -> Result<String, Refusal> {
        match v {
            Value::Bytes(bs) => {
                if bs.iter().all(|b| (32..=126).contains(b)) {
                    // Printable ASCII is valid UTF-8; keep the
                    // format + bytes_from_str emission.
                    let s = std::str::from_utf8(bs).unwrap();
                    Ok(self.bytes_from_printable(s, w))
                } else {
                    Ok(self.bytes_exact(bs, w))
                }
            }
            _ => match char_list_to_string(v) {
                Some(s) if s.chars().all(|c| (32..=126).contains(&(c as u32))) => {
                    Ok(self.bytes_from_printable(&s, w))
                }
                Some(_) => Err(Refusal::new(
                    "4012",
                    "char list with non-printable characters cannot materialize as bytes"
                        .to_string(),
                )),
                None => Err(Refusal::new(
                    "4012",
                    "non-string value cannot materialize as bytes".to_string(),
                )),
            },
        }
    }

    /// Emit format + bytes_from_str for a printable string.
    fn bytes_from_printable(&mut self, s: &str, w: &mut Writer) -> String {
        let src = self.tmp();
        w.w(&format!("let {} = format(\"{}\");", src, sla_escape(s)));
        let nb = self.tmp();
        w.w(&format!("let {} = bytes_from_str(&{});", nb, src));
        nb
    }
}
