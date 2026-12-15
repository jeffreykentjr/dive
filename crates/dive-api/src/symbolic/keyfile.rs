//! The local proof key.
//!
//! A request names its key as bytes, as nothing, or as the file
//! `DIVE_SYMBOLIC_PROOF_KEY` names. The file qualifies only when it is a
//! regular file that is not reached through a symbolic link, is owned by the
//! user, has mode 0400 or 0600, and holds exactly 32 bytes. It is opened
//! once; every rule is checked on that open handle and the key is read from
//! it, so nothing that happens to the path afterwards matters.
//!
//! A file that does not qualify is ignored, as the Python engine ignores it:
//! the check runs without a key, makes and trusts no seal, and its result is
//! the same. [`key_file`] says why, for a caller that wants to tell the user.
//! No message contains a byte of a key.
//!
//! Ported from `scripts/symbolic/obligation_receipt.py` (`local_key`).

#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the strategy files call this from K7 on (ADR 0168)"
    )
)]

use std::ffi::OsStr;
use std::fmt;
use std::path::Path;

use dive_symbolic::Error;
use dive_symbolic::seal::KEY_BYTES;

use super::request::ProofKey;

/// The environment variable that names the key file.
pub(super) const VARIABLE: &str = "DIVE_SYMBOLIC_PROOF_KEY";

/// Why a key file does not qualify.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Rejection {
    /// There is no file at the path.
    Missing,
    /// The path names a symbolic link.
    Symlink,
    /// The file could not be opened.
    Open(std::io::ErrorKind),
    /// The path names a directory, a device, a pipe or a socket.
    NotRegular,
    /// The file belongs to another user, who may know the key.
    Owner {
        /// The file's owner.
        owner: u32,
        /// The user running the check.
        user: u32,
    },
    /// Someone besides the owner may read or write the file, or it has a
    /// mode bit a key file has no use for.
    Mode(u32),
    /// The file is not exactly 32 bytes long.
    Length,
    /// The file could not be read.
    Read(std::io::ErrorKind),
    /// This platform has no file ownership or modes to check.
    #[cfg(not(unix))]
    Platform,
}

impl fmt::Display for Rejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("proof key file: ")?;
        match self {
            Self::Missing => f.write_str("no such file"),
            Self::Symlink => f.write_str("is a symbolic link"),
            Self::Open(kind) => write!(f, "cannot be opened ({kind})"),
            Self::NotRegular => f.write_str("is not a regular file"),
            Self::Owner { owner, user } => {
                write!(f, "is owned by user {owner}, not by user {user}")
            }
            Self::Mode(mode) => write!(f, "has mode {mode:04o}, not 0400 or 0600"),
            Self::Length => write!(f, "is not {KEY_BYTES} bytes long"),
            Self::Read(kind) => write!(f, "cannot be read ({kind})"),
            #[cfg(not(unix))]
            Self::Platform => f.write_str("not supported on this platform"),
        }
    }
}

/// The key `source` names, bound to this build's implementation identity, or
/// `None` when there is none or its file does not qualify.
///
/// # Errors
///
/// A refusal naming the key file where a key file cannot be checked: off
/// Unix, when `DIVE_SYMBOLIC_PROOF_KEY` names one.
pub(super) fn proof_key(source: &ProofKey) -> Result<Option<Vec<u8>>, Error> {
    let key = match source {
        ProofKey::None => None,
        ProofKey::Bytes(key) => Some(key.to_vec()),
        ProofKey::FromEnv => from_file(std::env::var_os(VARIABLE).as_deref())?,
    };
    key.map(|key| bound(&key)).transpose()
}

/// `key` bound to this build's [`IMPLEMENTATION`](super::IMPLEMENTATION):
/// the key every artifact is signed and checked with (ADR 0175).
fn bound(key: &[u8]) -> Result<Vec<u8>, Error> {
    dive_symbolic::seal::bound_key(key, &super::IMPLEMENTATION)
}

/// The key in the file at `path`; an unset or empty variable names none.
#[cfg_attr(
    unix,
    expect(clippy::unnecessary_wraps, reason = "off Unix a key file is a refusal")
)]
fn from_file(path: Option<&OsStr>) -> Result<Option<Vec<u8>>, Error> {
    match path {
        Some(path) if !path.is_empty() => match key_file(Path::new(path)) {
            Ok(key) => Ok(Some(key.to_vec())),
            #[cfg(not(unix))]
            Err(rejection @ Rejection::Platform) => Err(Error::refusal(rejection.to_string())),
            // An unusable key is ignored. The ordinary proof remains
            // available.
            Err(_) => Ok(None),
        },
        _ => Ok(None),
    }
}

/// The key in the file at `path`, when the file qualifies.
///
/// # Errors
///
/// The first rule the file breaks.
pub(super) fn key_file(path: &Path) -> Result<[u8; KEY_BYTES], Rejection> {
    #[cfg(unix)]
    {
        unix::read(path, rustix::process::getuid().as_raw())
    }
    #[cfg(not(unix))]
    {
        let _ = path;
        Err(Rejection::Platform)
    }
}

#[cfg(unix)]
mod unix {
    use std::fs::File;
    use std::io::Read as _;
    use std::os::unix::fs::MetadataExt as _;
    use std::path::Path;

    use dive_symbolic::seal::KEY_BYTES;
    use rustix::fs::{Mode, OFlags};
    use rustix::io::Errno;

    use super::Rejection;

    /// The modes a key file may have, of all twelve permission bits.
    const MODES: [u32; 2] = [0o400, 0o600];

    /// The key in the file at `path`, which must belong to `user`.
    ///
    /// The file is opened once, without following a link in the last
    /// component and without waiting on a pipe. The rules are then checked
    /// on the handle, not on the path, and at most one byte more than a key
    /// is read from the same handle.
    pub(super) fn read(path: &Path, user: u32) -> Result<[u8; KEY_BYTES], Rejection> {
        let flags = OFlags::RDONLY | OFlags::NONBLOCK | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let mut file = match rustix::fs::open(path, flags, Mode::empty()) {
            Ok(handle) => File::from(handle),
            Err(Errno::NOENT) => return Err(Rejection::Missing),
            // What a no-follow open of a link gives: ELOOP on Linux and
            // macOS, EMLINK on FreeBSD.
            Err(Errno::LOOP | Errno::MLINK) => return Err(Rejection::Symlink),
            Err(errno) => return Err(Rejection::Open(std::io::Error::from(errno).kind())),
        };
        let meta = file
            .metadata()
            .map_err(|error| Rejection::Open(error.kind()))?;
        if !meta.file_type().is_file() {
            return Err(Rejection::NotRegular);
        }
        if meta.uid() != user {
            return Err(Rejection::Owner {
                owner: meta.uid(),
                user,
            });
        }
        let mode = meta.mode() & 0o7777;
        if !MODES.contains(&mode) {
            return Err(Rejection::Mode(mode));
        }
        let expected = u64::try_from(KEY_BYTES).unwrap_or(u64::MAX);
        if meta.len() != expected {
            return Err(Rejection::Length);
        }
        // The length can change after the check; what is read decides.
        let mut bytes = Vec::with_capacity(KEY_BYTES + 1);
        (&mut file)
            .take(expected + 1)
            .read_to_end(&mut bytes)
            .map_err(|error| Rejection::Read(error.kind()))?;
        <[u8; KEY_BYTES]>::try_from(bytes).map_err(|_| Rejection::Length)
    }
}

#[cfg(test)]
mod tests {
    use std::ffi::OsStr;

    use dive_symbolic::Error;

    use super::super::request::{CheckRequest, ObligationRequest, ProofKey, Revision, Strategy};
    use super::{bound, from_file, proof_key};

    #[test]
    fn a_request_does_not_print_its_key() {
        let key = [0xa7; 32];
        let mut request =
            CheckRequest::new("Spec.tla".into(), "Spec.cfg".into(), Strategy::Symbolic);
        request.proof_key = ProofKey::Bytes(key);
        let mut obligations = ObligationRequest::new(Revision::new("Spec.tla", "Spec.cfg"));
        obligations.proof_key = ProofKey::Bytes(key);
        for shown in [
            format!("{request:?}"),
            format!("{request:#?}"),
            format!("{obligations:?}"),
            format!("{:?}", ProofKey::Bytes(key)),
        ] {
            assert!(shown.contains("Bytes(..)"), "{shown}");
            assert!(
                !shown.contains("167") && !shown.to_lowercase().contains("a7"),
                "{shown}"
            );
        }
        assert_eq!(format!("{:?}", ProofKey::FromEnv), "FromEnv");
        assert_eq!(format!("{:?}", ProofKey::None), "None");
    }

    #[test]
    fn the_key_is_bound_to_this_build() -> Result<(), Error> {
        let key = [7; 32];
        let ours = bound(&key)?;
        assert_ne!(ours, key.to_vec());
        assert_eq!(
            ours,
            dive_symbolic::seal::bound_key(&key, &super::super::IMPLEMENTATION)?
        );
        // A build with any other covered source has another identity, so
        // nothing this one signed authenticates there, and the reverse.
        let other = super::super::IMPLEMENTATION.replace("sources ", "sources 0");
        assert_ne!(ours, dive_symbolic::seal::bound_key(&key, &other)?);
        let context = dive_symbolic::Json::from("a closure receipt");
        let signed = dive_symbolic::seal::sign(&ours, &context)?;
        assert!(!dive_symbolic::seal::verify(
            &dive_symbolic::seal::bound_key(&key, &other)?,
            &context,
            &signed
        )?);
        Ok(())
    }

    #[test]
    fn no_key_and_a_given_key_need_no_file() -> Result<(), Error> {
        assert_eq!(proof_key(&ProofKey::None)?, None);
        assert_eq!(
            proof_key(&ProofKey::Bytes([7; 32]))?,
            Some(bound(&[7; 32])?)
        );
        assert_eq!(from_file(None)?, None);
        assert_eq!(from_file(Some(OsStr::new("")))?, None);
        Ok(())
    }

    #[cfg(unix)]
    mod unix {
        use std::fs;
        use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _, symlink};
        use std::path::{Path, PathBuf};
        use std::process::Command;

        use dive_symbolic::Error;

        use super::super::unix::read;
        use super::super::{Rejection, from_file, key_file};

        const KEY: [u8; 32] = *b"0123456789abcdef0123456789ABCDEF";

        /// A directory of this test's own, removed when the test ends.
        struct Scratch(PathBuf);

        impl Scratch {
            fn new(name: &str) -> std::io::Result<Self> {
                let path = std::env::temp_dir()
                    .join(format!("dive-keyfile-{}-{name}", std::process::id()));
                let _ = fs::remove_dir_all(&path);
                fs::create_dir_all(&path)?;
                Ok(Self(path))
            }

            /// A file `name` holding `bytes` with exactly `mode`.
            fn file(&self, name: &str, bytes: &[u8], mode: u32) -> std::io::Result<PathBuf> {
                let path = self.0.join(name);
                fs::write(&path, bytes)?;
                fs::set_permissions(&path, fs::Permissions::from_mode(mode))?;
                Ok(path)
            }
        }

        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }

        #[test]
        fn modes_0400_and_0600_qualify() -> std::io::Result<()> {
            let scratch = Scratch::new("modes")?;
            for mode in [0o400, 0o600] {
                let path = scratch.file(&format!("key-{mode:o}"), &KEY, mode)?;
                assert_eq!(key_file(&path), Ok(KEY), "{mode:o}");
                assert_eq!(
                    from_file(Some(path.as_os_str())),
                    Ok(Some(KEY.to_vec())),
                    "{mode:o}"
                );
            }
            Ok(())
        }

        #[test]
        fn any_other_mode_is_rejected() -> std::io::Result<()> {
            let scratch = Scratch::new("other-modes")?;
            for mode in [
                0o700, 0o500, 0o640, 0o604, 0o620, 0o602, 0o644, 0o666, 0o4600, 0o1600,
            ] {
                let path = scratch.file(&format!("key-{mode:o}"), &KEY, mode)?;
                assert_eq!(key_file(&path), Err(Rejection::Mode(mode)), "{mode:o}");
                assert_eq!(from_file(Some(path.as_os_str())), Ok(None), "{mode:o}");
            }
            Ok(())
        }

        #[test]
        fn another_users_file_is_rejected() -> std::io::Result<()> {
            let scratch = Scratch::new("owner")?;
            let path = scratch.file("key", &KEY, 0o600)?;
            let owner = fs::metadata(&path)?.uid();
            assert_eq!(read(&path, owner), Ok(KEY));
            let other = owner.wrapping_add(1);
            assert_eq!(
                read(&path, other),
                Err(Rejection::Owner { owner, user: other })
            );
            Ok(())
        }

        #[test]
        fn a_symbolic_link_is_rejected() -> std::io::Result<()> {
            let scratch = Scratch::new("symlink")?;
            let path = scratch.file("key", &KEY, 0o600)?;
            let link = scratch.0.join("link");
            symlink(&path, &link)?;
            assert_eq!(key_file(&link), Err(Rejection::Symlink));
            assert_eq!(from_file(Some(link.as_os_str())), Ok(None));
            let dangling = scratch.0.join("dangling");
            symlink(scratch.0.join("nothing"), &dangling)?;
            assert_eq!(key_file(&dangling), Err(Rejection::Symlink));
            // Only the name itself is held to the rule: a linked directory
            // on the way is the user's own layout.
            let directory = scratch.0.join("through");
            symlink(&scratch.0, &directory)?;
            assert_eq!(key_file(&directory.join("key")), Ok(KEY));
            Ok(())
        }

        #[test]
        fn any_other_length_is_rejected() -> std::io::Result<()> {
            let scratch = Scratch::new("length")?;
            for length in [0, 1, 31, 33, 64, 4096] {
                let path = scratch.file(&format!("key-{length}"), &vec![b'k'; length], 0o600)?;
                assert_eq!(key_file(&path), Err(Rejection::Length), "{length}");
                assert_eq!(from_file(Some(path.as_os_str())), Ok(None), "{length}");
            }
            Ok(())
        }

        #[test]
        fn what_is_not_a_regular_file_is_rejected_without_waiting() -> std::io::Result<()> {
            let scratch = Scratch::new("kinds")?;
            assert_eq!(key_file(&scratch.0), Err(Rejection::NotRegular));
            assert_eq!(key_file(Path::new("/dev/null")), Err(Rejection::NotRegular));
            assert_eq!(key_file(&scratch.0.join("absent")), Err(Rejection::Missing));
            // A pipe nobody writes to: an ordinary open would wait for ever.
            let pipe = scratch.0.join("pipe");
            assert!(Command::new("mkfifo").arg(&pipe).status()?.success());
            fs::set_permissions(&pipe, fs::Permissions::from_mode(0o600))?;
            assert_eq!(key_file(&pipe), Err(Rejection::NotRegular));
            Ok(())
        }

        #[test]
        fn a_rejection_names_the_rule_and_nothing_else() -> Result<(), Error> {
            let texts: Vec<String> = [
                Rejection::Missing,
                Rejection::Symlink,
                Rejection::Open(std::io::ErrorKind::PermissionDenied),
                Rejection::NotRegular,
                Rejection::Owner {
                    owner: 0,
                    user: 1000,
                },
                Rejection::Mode(0o700),
                Rejection::Length,
                Rejection::Read(std::io::ErrorKind::Interrupted),
            ]
            .iter()
            .map(ToString::to_string)
            .collect();
            assert_eq!(
                texts,
                [
                    "proof key file: no such file",
                    "proof key file: is a symbolic link",
                    "proof key file: cannot be opened (permission denied)",
                    "proof key file: is not a regular file",
                    "proof key file: is owned by user 0, not by user 1000",
                    "proof key file: has mode 0700, not 0400 or 0600",
                    "proof key file: is not 32 bytes long",
                    "proof key file: cannot be read (operation interrupted)",
                ]
            );
            assert_eq!(from_file(Some("/nonexistent/dive.key".as_ref()))?, None);
            Ok(())
        }
    }
}
