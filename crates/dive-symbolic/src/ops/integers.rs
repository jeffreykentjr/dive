//! The integers a profile admits.

use crate::error::Error;
use crate::input::Profile;
use crate::pyrepr::Key;
use num_bigint::BigInt;
use num_traits::ToPrimitive;

/// The key of an integer in the range of `profile`: TLC's 32-bit integers,
/// or, in the default profile, every integer whose magnitude is below
/// 2^[`ENGINE_BITS`].
///
/// ```
/// use dive_symbolic::input::Profile;
/// use dive_symbolic::ops;
/// use dive_symbolic::pyrepr::Key;
/// use num_bigint::BigInt;
///
/// assert_eq!(ops::integer(&BigInt::from(-7), Profile::Tlc)?, Key::Int(-7));
/// assert!(ops::integer(&BigInt::from(1_u64 << 31), Profile::Tlc).is_err());
/// assert_eq!(
///     ops::integer(&BigInt::from(1_u64 << 31), Profile::Default)?,
///     Key::Int(1 << 31)
/// );
/// let wide = BigInt::from(1_u8) << 64_u32;
/// assert_eq!(ops::integer(&wide, Profile::Default)?, Key::BigInt(wide.clone()));
/// let past = BigInt::from(1_u8) << ops::ENGINE_BITS;
/// assert!(ops::integer(&past, Profile::Default).is_err());
/// assert!(ops::integer(&(past - 1_u8), Profile::Default).is_ok());
/// # Ok::<(), dive_symbolic::Error>(())
/// ```
///
/// # Errors
///
/// A refusal of an integer outside `-2^31 .. 2^31 - 1` in the TLC profile,
/// "integer outside the nominal TLC range", and of one whose magnitude is
/// 2^[`ENGINE_BITS`] or more in the default one, "integer outside the
/// symbolic engine's range".
pub fn integer(value: &BigInt, profile: Profile) -> Result<Key, Error> {
    match profile {
        Profile::Tlc => match value.to_i32() {
            Some(small) => Ok(Key::Int(i64::from(small))),
            None => Err(Error::refusal(OUTSIDE_TLC)),
        },
        Profile::Default if value.bits() <= ENGINE_BITS => Ok(Key::integer(value.clone())),
        Profile::Default => Err(Error::refusal(OUTSIDE_ENGINE)),
    }
}

/// The bits of the largest magnitude the default profile holds: every
/// integer strictly between -2^4096 and 2^4096. The bound keeps every
/// integer's decimal text (at most 1234 digits) inside `CPython`'s
/// 4300-digit conversion limit, which the Python engine's `repr` needs.
// Revisit when #1588 removes the Python engine (#1687).
pub const ENGINE_BITS: u64 = 4096;

/// The refusal of an integer outside TLC's 32-bit range in the TLC profile.
pub const OUTSIDE_TLC: &str = "integer outside the nominal TLC range";

/// The refusal of an integer outside [`ENGINE_BITS`] in the default profile.
pub const OUTSIDE_ENGINE: &str = "integer outside the symbolic engine's range";
