#![expect(
  clippy::missing_panics_doc,
  reason = "Assertion panics describe test failures"
)]

use super::*;

#[test]
fn fnv1a_matches_standard_vectors_and_python_buckets() {
  assert_eq!(fnv1a_64(b""), 0xcbf2_9ce4_8422_2325);
  assert_eq!(fnv1a_64(b"foobar"), 0x8594_4171_f739_67e8);
  let idx = substrate_index("01H00000000000000000000000");
  assert!(idx.get() < ATLAS_SIZE);
  assert_eq!(substrate("01H00000000000000000000000"), idx.info());
  assert!(idx.to_string().contains(idx.info().name));
}

#[test]
fn all_32_substrates_have_non_empty_metadata() {
  assert_eq!(SUBSTRATES.len(), usize::from(ATLAS_SIZE));
  for entry in SUBSTRATES {
    assert_ne!(entry.name, "");
    assert_ne!(entry.group, "");
  }
}

#[test]
fn compatibility_bitmasks_match_certified_matrix_counts_and_symmetry() {
  for (cond, expected_count) in [
    (Condition::Heat, 32_usize),
    (Condition::Acid, 54),
    (Condition::Base, 72),
    (Condition::Palladium, 8),
    (Condition::Auto, 166),
  ] {
    let mut count = 0_usize;
    for a in 0..ATLAS_SIZE {
      for b in 0..ATLAS_SIZE {
        let ia = AtlasIndex(a);
        let ib = AtlasIndex(b);
        assert_eq!(can_react(ia, ib, cond), can_react(ib, ia, cond));
        if can_react(ia, ib, cond) {
          count += 1;
        }
      }
    }
    assert_eq!(count, expected_count, "{cond:?}");
  }

  assert!(can_react(AtlasIndex(0), AtlasIndex(4), Condition::Heat));
  assert!(!can_react(AtlasIndex(0), AtlasIndex(4), Condition::Acid));
  assert!(can_react(AtlasIndex(0), AtlasIndex(4), Condition::Auto));
  assert!(!can_react(AtlasIndex(0), AtlasIndex(26), Condition::Auto));
  assert!(!can_react(AtlasIndex(8), AtlasIndex(18), Condition::Base));
  assert!(!can_react(AtlasIndex(22), AtlasIndex(20), Condition::Base));

  assert!(can_react_any(AtlasIndex(0), Condition::Heat));
  assert!(can_react_any(AtlasIndex(0), Condition::Auto));
  assert!(!can_react_any(AtlasIndex(0), Condition::Acid));
  assert!(!can_react_any(AtlasIndex(0), Condition::Base));
  assert!(!can_react_any(AtlasIndex(0), Condition::Palladium));
  assert!(can_react_any(AtlasIndex(26), Condition::Palladium));
  assert!(can_react_any(AtlasIndex(26), Condition::Auto));
  assert!(!can_react_any(AtlasIndex(26), Condition::Heat));
  assert!(!can_react_any(AtlasIndex(26), Condition::Acid));
  assert!(!can_react_any(AtlasIndex(26), Condition::Base));
}

#[test]
fn atlas_index_active_mask_and_huckel_params_are_bounded_and_symmetric() {
  assert_eq!(AtlasIndex::from_index(0).map(AtlasIndex::get), Some(0));
  assert_eq!(AtlasIndex::from_index(31).map(AtlasIndex::get), Some(31));
  assert_eq!(AtlasIndex::from_index(32), None);

  assert_eq!(active_mask(Condition::Auto), u32::MAX);
  assert_eq!(active_mask(Condition::Heat), 0x0000_00ff);
  assert_eq!(active_mask(Condition::Palladium), 0x3c00_0000);
  for i in 0..ATLAS_SIZE {
    let idx = AtlasIndex(i);
    let mask = compat_mask(idx, Condition::Auto);
    assert!((1..=12).contains(&mask.count_ones()));
    assert_ne!(active_mask(Condition::Auto) & (1_u32 << i), 0);
  }

  let (alphas_bd, betas_bd) = huckel_params(AtlasIndex(0), AtlasIndex(0));
  assert_eq!(alphas_bd, [0.0; 4]);
  assert_eq!(betas_bd, [1.0; 3]);

  for a in 0..ATLAS_SIZE {
    for b in 0..ATLAS_SIZE {
      let ia = AtlasIndex(a);
      let ib = AtlasIndex(b);
      let (alphas, betas) = huckel_params(ia, ib);
      assert_eq!((alphas, betas), huckel_params(ib, ia));
      assert!(alphas.iter().all(|v| (-2.0..=2.0).contains(v)));
      assert!(betas.iter().all(|v| (0.7..=1.1).contains(v)));
    }
  }
}

#[test]
fn huckel_spectrum_matches_butadiene_and_obeys_symmetry_and_gershgorin() {
  let bd = huckel_spectrum(AtlasIndex(0), AtlasIndex(0));
  let phi = f64::midpoint(1.0, 5.0_f64.sqrt());
  let expected = [phi, phi - 1.0, 1.0 - phi, -phi];
  for (got, want) in bd.eigenvalues.iter().zip(expected) {
    assert!((got - want).abs() < 1e-12, "{got} vs {want}");
  }
  assert!((bd.homo_lumo_gap - (5.0_f64.sqrt() - 1.0)).abs() < 1e-12);
  assert!((bd.deloc_energy - 2.0_f64.mul_add(5.0_f64.sqrt(), -4.0)).abs() < 1e-12);

  for a in 0..ATLAS_SIZE {
    for b in 0..ATLAS_SIZE {
      let ia = AtlasIndex(a);
      let ib = AtlasIndex(b);
      let spec = huckel_spectrum(ia, ib);
      let rev = huckel_spectrum(ib, ia);
      for (lhs, rhs) in spec.eigenvalues.iter().zip(rev.eigenvalues) {
        assert!((lhs - rhs).abs() < 1e-12, "{lhs} vs {rhs}");
      }
      assert!((spec.homo_lumo_gap - rev.homo_lumo_gap).abs() < 1e-12);
      assert!((spec.deloc_energy - rev.deloc_energy).abs() < 1e-12);
      assert!(spec.homo_lumo_gap > 0.0);
      assert!(spec.deloc_energy > 0.0);
      let (alphas, betas) = huckel_params(ia, ib);
      let max_a = alphas.iter().copied().map(f64::abs).fold(0.0, f64::max);
      let max_b = betas.iter().copied().map(f64::abs).fold(0.0, f64::max);
      let bound = 2.0_f64.mul_add(max_b, max_a) + 1e-12;
      assert!(spec.eigenvalues.iter().all(|ev| ev.abs() <= bound));
      assert!(
        spec
          .eigenvalues
          .windows(2)
          .all(|w| matches!(w, [lhs, rhs] if lhs >= rhs))
      );
    }
  }
}
