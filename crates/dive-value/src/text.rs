//! Parts of strings, cut as Java cuts them.

/// Why a part of a string that ends inside a character is refused. TLC keeps
/// half of it, a UTF-16 surrogate, which no Rust string holds.
pub const SPLIT_CHARACTER: &str = "a part of a string that begins or ends inside a character outside the Basic Multilingual Plane, which TLC stores as two units";

/// The UTF-16 units `begin..end` of `text`, or `None` when an end lies inside
/// a character ([`SPLIT_CHARACTER`]). An end past the text is its end.
///
/// ```
/// use dive_value::utf16_substring;
/// assert_eq!(utf16_substring("a\u{e9}b", 1, 2), Some("\u{e9}"));
/// assert_eq!(utf16_substring("ab", 1, 9), Some("b"));
/// assert_eq!(utf16_substring("a\u{1f600}b", 1, 3), Some("\u{1f600}"));
/// assert_eq!(utf16_substring("a\u{1f600}b", 2, 4), None);
/// ```
#[must_use]
pub fn utf16_substring(text: &str, begin: usize, end: usize) -> Option<&str> {
    let start = byte_offset(text, begin)?;
    let stop = byte_offset(text, end.max(begin))?;
    text.get(start..stop)
}

/// The byte offset of the UTF-16 unit `units`, or `None` inside a character.
fn byte_offset(text: &str, units: usize) -> Option<usize> {
    let mut seen = 0;
    for (at, c) in text.char_indices() {
        if seen >= units {
            return (seen == units).then_some(at);
        }
        seen += c.len_utf16();
    }
    // One character may still have passed the offset.
    (seen <= units).then_some(text.len())
}
