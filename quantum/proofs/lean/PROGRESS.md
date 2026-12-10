# Lean progress

## Proved

- `prop:compile` emitted layering has logical depth exactly `4 n + 1`
  (`depth_eq_logical`, `narrow_depth`).
- Each spine controlled phase fails to commute with the Hadamard on either of its
  qubits (`phase_not_commute_control`, `phase_not_commute_target`, `spine_not_commute`).
  A product-preserving schedule therefore puts those `2 n - 1` gates in strictly
  increasing layers (`spine_depth_lower`).
- `M^{\min}(n) = 2^{n-1}+1` is `mmin` in `Acceptance.lean`, already used by the
  acceptance proofs.

## Left

- The paper's full "no shorter schedule" also uses the diagonal phase on qubit 0
  between the two spines. `FilterStep.phase` has no angle, so that noncommutation
  is not a theorem. The paper wording is unchanged.
- Entropy rows, partner counts, and the `3/16` comparison at `N = 128`.
- `cor:sampling` and `cor:entanglement`.
- Docstrings quoting the paper, tex numerals checked from Lean, and the paper
  sentence that the claims are Lean-proved.
- JSON export and drift test.
- Rust certificate crate decision and the redundant symbolic-checker list.
- PR into `dev` and green CI.

## Next

Remaining table cells: entropy rows, partner counts, and the `3/16` comparison at
`N = 128`.
