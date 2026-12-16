//! Images whose parts rename against the variable order or quantify what an
//! earlier part writes: the cases where the fused relabeling of an image and
//! the clustering of parts must fall back.

use dive_bdd::{BddError, BddManager, Config, ImageAction, ImagePart, NativeManager, Var};

/// A next bit above the current bit it renames to, with another bit between
/// them. Relabeling the product in place would put the current bit above
/// that bit, out of order, so the image must substitute instead.
#[test]
fn image_renames_a_next_bit_above_its_current_bit() -> Result<(), BddError> {
    let mut m = NativeManager::from_order(["x_next", "y", "x"], Config::default())?;
    let (xn, y, x) = (Var::new(0), Var::new(1), Var::new(2));
    let (fxn, fy, fx) = (m.var(xn)?, m.var(y)?, m.var(x)?);
    let flip = ImageAction {
        guard: m.constant(true),
        parts: vec![ImagePart {
            relation: m.xor(&fx, &fxn)?,
            quantify: vec![x],
            rename: vec![(xn, x)],
        }],
    };
    let states = m.and(&fx, &fy)?;
    let image = m.image(&states, std::slice::from_ref(&flip), 1)?;
    let not_x = m.not(&fx)?;
    let expected = m.and(&not_x, &fy)?;
    assert_eq!(image, expected);
    // The same after the product is in the computed cache.
    assert_eq!(m.image(&states, &[flip], 1)?, expected);
    Ok(())
}

/// A part that quantifies a bit an earlier part renames into is not
/// independent of it, so clustering keeps the two parts apart.
#[test]
fn cluster_keeps_a_part_that_quantifies_a_written_bit() -> Result<(), BddError> {
    let mut m = NativeManager::from_order(["x", "x_next", "y", "y_next"], Config::default())?;
    let (x, xn, y, yn) = (Var::new(0), Var::new(1), Var::new(2), Var::new(3));
    let (fx, fxn, fy, fyn) = (m.var(x)?, m.var(xn)?, m.var(y)?, m.var(yn)?);
    // Flip x, then flip y and forget x.
    let action = ImageAction {
        guard: m.constant(true),
        parts: vec![
            ImagePart {
                relation: m.xor(&fx, &fxn)?,
                quantify: vec![x],
                rename: vec![(xn, x)],
            },
            ImagePart {
                relation: m.xor(&fy, &fyn)?,
                quantify: vec![y, x],
                rename: vec![(yn, y)],
            },
        ],
    };
    let not_x = m.not(&fx)?;
    let not_y = m.not(&fy)?;
    let states = m.and(&not_x, &not_y)?;
    let clustered = m.cluster(std::slice::from_ref(&action), 1 << 10)?;
    assert_eq!(clustered[0].parts.len(), 2);
    assert_eq!(m.image(&states, &clustered, 1)?, fy);
    assert_eq!(m.image(&states, &[action], 1)?, fy);
    Ok(())
}
