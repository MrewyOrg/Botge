# Lean progress

## Proved

- `prop:compile` emitted layering has logical depth exactly `4 n + 1`
  (`depth_eq_logical`, `narrow_depth`).
- Each spine controlled phase fails to commute with the Hadamard on either of its
  qubits (`phase_not_commute_control`, `phase_not_commute_target`, `spine_not_commute`).
- `FilterStep.phase q s` carries the shift. On qubit `0` the factor is `exp (I π s)`.
  For every scheduled `s_L = (L + 9) / 40` that factor is not `1`
  (`schedule_phase_ne_one`), so the phase does not commute with the Hadamard on
  qubit `0` (`diag_not_commute_hadamard`). The adjoint spine is the conjugate
  transpose of the forward spine, and consecutive chain matrices do not commute
  (`chain_not_commute`). A product-order layering of that chain has narrow depth
  at least `4 n - 1`; with the two leading layers the depth is at least `4 n + 1`
  (`no_shorter_schedule`).
- `M^{\min}(n) = 2^{n-1}+1` is `mmin` in `Acceptance.lean`, already used by the
  acceptance proofs.
- `(1, 1, 3)` information and entropy round to `0.2660` and `0.7340`
  (`profile_one_three`). The smaller Born weight rounds to `1.031 × 10⁻¹`
  (`point_one_three`).
- `(10, 2, 6)` information and conditional entropy are `profile_ten_two_six`.
  `(2, 2, 3)` was already enclosed.
- `(5, 4, 3)` kernel entropy rounds to `1.4870`, so the information rounds to
  `2.5130` and the ratio to `0.6282` (`kernelEntropy43`,
  `profile_five_four_three`).
- `(10, 6, 3)` low half: residues `0` through `31` at shift `3/10`.
  Fejér bounds for residues `4` through `31` are `fejer_64_3_4` through
  `fejer_64_3_31` in `Kernel63Lo.lean` (residues `0` through `3` were already
  proved). Their entropy lies in `(1.09493558, 1.09493562)`
  (`kernelEntropy63Low`, `entropy_ten_six_three_low`).
- `(10, 6, 3)` high half: residues `32` through `63`. Fejér bounds for
  residues `32` through `60` are `fejer_64_3_32` through `fejer_64_3_60`
  (`Kernel63Hi.lean`; residues `61` through `63` were already proved).
  Added to the low half, the kernel entropy rounds to `1.5744`, the
  information to `4.4256`, and the ratio to `0.7376` (`kernelEntropy63`,
  `profile_ten_six_three`). Usage after this checkpoint: 73.1 percent.
- `(9, 7, 3)` first slice: residues `0` through `31` at shift `3/10` and
  `N = 128`. Grouping the far residues fails the four-digit bin. The true
  entropy is about `1.589137`, only `1.3e-5` under `1.58915`, and skipping one
  residue already exceeds that. Fejér bounds for residues `3` through `31`
  are `fejer_128_3_3` through `fejer_128_3_31`. With residues `0` through `2`,
  the partial entropy lies in `(1.07986327, 1.07986331)`
  (`kernelEntropy73Low`, `entropy_nine_seven_three_low`).
- `(9, 7, 3)` second slice: residues `32` through `63`. Fejér bounds are
  `fejer_128_3_32` through `fejer_128_3_63`. Their entropy lies in
  `(0.02357885, 0.02357890)` (`kernelEntropy73B`,
  `entropy_nine_seven_three_b`).
- `(9, 7, 3)` third slice: residues `64` through `95`. Residue `64` is still
  below half a turn; residues `65` through `95` fold through `1`. Their
  entropy lies in `(0.02277236, 0.02277241)` (`kernelEntropy73C`,
  `entropy_nine_seven_three_c`).
- `(9, 7, 3)` is complete. Residues `96` through `125` are
  `fejer_128_3_96` through `fejer_128_3_125` (residues `126` and `127` were
  already proved). Added to the three earlier slices, the kernel entropy
  rounds to `1.5891`, the information to `5.4109`, and the ratio to `0.7730`
  (`kernelEntropy73`, `profile_nine_seven_three`).
- `(9, 7, 6)` first slice: residues `0` through `31` at shift `3/8` and
  `N = 128`. Fejér bounds for residues `4` through `31` are `fejer_128_6_4`
  through `fejer_128_6_31` (residues `0` through `3` were already proved).
  Their entropy lies in `(1.38084408, 1.38084412)` (`kernelEntropy76Low`,
  `entropy_nine_seven_six_low`).
- `(9, 7, 6)` second slice: residues `32` through `63` at shift `3/8`.
  Fejér bounds are `fejer_128_6_32` through `fejer_128_6_63`. Their entropy
  lies in `(0.02997155, 0.02997160)` (`kernelEntropy76B`,
  `entropy_nine_seven_six_b`).
- `(9, 7, 6)` third slice: residues `64` through `95` at shift `3/8`.
  Residue `64` is still below half a turn; residues `65` through `95` fold
  through `1`. Their entropy lies in `(0.02885598, 0.02885603)`
  (`kernelEntropy76C`, `entropy_nine_seven_six_c`).
- `(9, 7, 6)` is complete. Residues `96` through `124` fold through `1`
  (`fejer_128_6_96` through `fejer_128_6_124`; residues `125` through `127`
  were already proved). Their entropy lies in `(0.54134434, 0.54134438)`
  (`kernelEntropy76D`). The four slices sum to a kernel entropy in
  `(1.98095, 1.98105)`, so `I = 7 - H` rounds to `5.0190` and `I/n` rounds
  to `0.7170` (`profile_nine_seven_six`). The same sum is in
  `(1.98101595, 1.98101613)` before the four-decimal widening. Usage after
  this checkpoint: 78.5 percent.
- `audit_axioms` caches each constant's axiom set once. `botge-dev proofs`
  rechecks one module per process, in parallel.

## Left

- Entropy rows still open: the width-one level-one entropy as a minimum
  over widths, and the maximum kernel entropy at `(7, 6)`. The `(9, 7, 6)`
  sum already lies in `(1.98101595, 1.98101613)`, inside the six-decimal bin
  of the printed maximum `1.981016`. `(1, 1, 3)` still needs `p_A = 1`.
  `(5, 4, 3)` still needs `p_A` and `min P`.
- Partner counts, then the `3/16` comparison at `N = 128`.
- `cor:sampling` and `cor:entanglement`.
- Docstrings quoting the paper, tex numerals checked from Lean, and the paper
  sentence that the claims are Lean-proved.
- JSON export and drift test.
- Rust certificate crate decision and the redundant symbolic-checker list.
- PR into `dev` and green CI.

## Next

The printed maximum kernel entropy `1.981016` at `(7, 6)`, which is the
`(9, 7, 6)` sum already enclosed in `(1.98101595, 1.98101613)`. One short
comparison. The width-one level-one minimum is the next entropy row. Partner
counts and the `3/16` comparison follow.
