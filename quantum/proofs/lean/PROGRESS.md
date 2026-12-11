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
  `(1.98101595, 1.98101613)` before the four-decimal widening.
- The six-decimal rows at `(7, 6)` close from those four slices:
  `kernelEntropy76` rounds to `1.981016` (`kernel_max_seven_six`) and
  `7 - kernelEntropy76` rounds to `5.018984`
  (`information_nine_seven_six_long`). Both width-one registers are the
  whole group, so `p_A = 1` at `(1, 1, 3)` (`acceptance_one_three`).
  Already proved, and cited rather than repeated: `pq_one_six` is the
  width-one level-six quadrant `0.345671`; `information_one_six` is
  `0.108381`; `conditional_one_seven_six` is `6.891619` at `(1, 7, 6)`;
  `accept_10_2_6_rectangle` puts `p_A` at `(10, 2, 6)` in
  `(0.4690309921, 0.4690309924)`; `exp_tau_window` is the mean `2.132055`;
  `tail_window` is the `4.147 × 10⁻⁷¹` tail. The printed shift-`3/16`
  entropy `0.847121` is the width-7 kernel (`N = 128`), not a two-point
  kernel. Its six-decimal bin has less than `10⁻⁶` of room, so the
  residues cannot be grouped.
- `(2, 2, 3)` acceptance rounds to `0.6877` and its least point mass to
  `1.082 × 10⁻²` (`acceptance_two_three`, `point_two_three`). `(5, 4, 3)`
  acceptance rounds to `0.5076` and its least point mass to
  `8.017 × 10⁻⁵` (`acceptance_five_four_three`, `point_five_four_three`).
  The rectangles are `rectangle_2_2` and `rectangle_5_4`. Usage after this
  checkpoint: 80.3 percent.
- `(9, 7, 3)` acceptance rounds to `0.4972` and its least point mass to
  `7.803 × 10⁻⁸`, strictly below the other 127 residues
  (`rectangle_9_7`, `acceptance_nine_seven_three`,
  `point_nine_seven_three`). The copy counts are `coeffClosed`. The Fejér
  bounds are `lo97` and `hi97`. Usage after this checkpoint: 82.0 percent.
- `audit_axioms` caches each constant's axiom set once. `botge-dev proofs`
  rechecks one module per process, in parallel.

## Left

Ordered by how many printed claims one checkpoint can close. The stop line
is 90 percent, and this note is at 82.0 percent.

1. One module each, heavier. `p_A` and `min P` on the finished `N = 128`
   profiles `(10, 6, 3)`, then `(9, 7, 6)`. Each is a sum of existing Fejér
   weights over the retained rectangle. `(10, 2, 6)` and `(9, 7, 3)` are
   already done.
2. Four slices, same size as `(9, 7, 6)`. Shift `3/16` at `N = 128`:
   `H ≈ 0.847121` and about `1.79891` partners. The value matches width 7.
   The six-decimal bin has less than `10⁻⁶` of room, so residues cannot be
   grouped. The partner count is one exponential comparison after the sum.
3. One reflected weight, then a comparison. Least point mass
   `≈ 5.96×10⁻⁸` at `(9, 7, 1)`, shift `1/4`.
4. The level-one value `0.600876` is `entropy_one_one`. Calling it the
   minimum over widths `2` through `7` needs those kernels. Width 7 is
   another four slices; the smaller widths are shorter.
5. The displayed `min I/n ≈ 0.292098` at width 2, level 6 is one four-point
   kernel. Certifying it against every wider triple is the large scan, as
   is every other extremum that the proof separates by `10⁻⁴`.
6. `cor:sampling` and `cor:entanglement` still have only nonnegativity of
   the kernel and `S = n`. The Born identification and the prepared state
   are one or two identity modules.
7. Docstrings quoting the paper, tex numerals checked from Lean, and the
   sentence that the claims are Lean-proved. One writing pass.
8. JSON export and the drift test. One writing pass.
9. The unused Rust certificate crate and the redundant symbolic-checker
    list. A short note.
10. PR into `dev`. Run the full `leanchecker` over every module first; the
    recent checkpoints checked only the modules they changed.

## Next

`p_A` and `min P` at `(10, 6, 3)`. The weights exist; the proof is the
retained-rectangle sum, the same shape as `rectangle_9_7` at `N = 64`.
The shift-`3/16` row remains four slices after `(9, 7, 6)`.
