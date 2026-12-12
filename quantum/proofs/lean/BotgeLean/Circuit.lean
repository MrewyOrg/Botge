/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Fourier
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rotation-form Fourier circuit

The gate list is one Hadamard and the controlled phases of `prop:compile`, with no SWAP layer.
Its matrix is `qftEntry` at the bit-reversed output wire.
-/

namespace BotgeLean

@[expose] public section

open Complex

/-- A gate in the rotation-form Fourier circuit. -/
inductive QGate
  /-- Hadamard on qubit `q`. -/
  | H (q : ℕ)
  /-- Controlled phase `exp (I π / 2 ^ power)` on `control` and `target`. -/
  | CR (control target power : ℕ)

/-- The gate mentions only qubits below `n`. -/
def QGate.below (n : ℕ) : QGate → Prop
  | QGate.H q => q < n
  | QGate.CR c t _ => c < n ∧ t < n

/-- Rotation-form QFT on `n` qubits: high Hadamard, its controlled phases, then the low QFT. -/
def qftGates : ℕ → List QGate
  | 0 => []
  | n + 1 =>
    QGate.H n :: (List.range n).map (fun j => QGate.CR n (n - 1 - j) (j + 1)) ++ qftGates n

/-- Controlled phases that follow the Hadamard on qubit `n`, the first `m` of them. -/
def phasePrefix (n m : ℕ) : List QGate :=
  (List.range m).map fun j => QGate.CR n (n - 1 - j) (j + 1)

/-- Every gate in `qftGates` is `H` or `CR`, so the list contains no SWAP. -/
theorem qftGates_no_swap (n : ℕ) (g : QGate) (hg : g ∈ qftGates n) :
    (∃ q, g = QGate.H q) ∨ ∃ c t k, g = QGate.CR c t k := by
  induction n generalizing g with
  | zero =>
    simp [qftGates] at hg
  | succ n ih =>
    simp only [qftGates, List.mem_append, List.mem_cons, List.mem_map] at hg
    rcases hg with hg | hg
    · rcases hg with h | ⟨j, _, h⟩
      · rw [h]
        exact Or.inl ⟨n, rfl⟩
      · rw [← h]
        exact Or.inr ⟨n, n - 1 - j, j + 1, rfl⟩
    · exact ih g hg

/-- Gates of `qftGates n` act on qubits below `n`. -/
theorem qftGates_below (n : ℕ) (g : QGate) (hg : g ∈ qftGates n) : QGate.below n g := by
  induction n generalizing g with
  | zero =>
    simp [qftGates] at hg
  | succ n ih =>
    simp only [qftGates, List.mem_append, List.mem_cons, List.mem_map] at hg
    rcases hg with hg | hg
    · rcases hg with h | ⟨_, _, h⟩
      · rw [h]
        exact Nat.lt_succ_self n
      · rw [← h]
        simp only [QGate.below]
        omega
    · cases g with
      | H q =>
        exact Nat.lt_succ_of_lt (ih (QGate.H q) hg)
      | CR c t k =>
        exact ⟨Nat.lt_succ_of_lt (ih (QGate.CR c t k) hg).1,
          Nat.lt_succ_of_lt (ih (QGate.CR c t k) hg).2⟩

/-- `phasePrefix` is the controlled-phase segment of `qftGates`. -/
theorem qftGates_succ_append (n : ℕ) :
    qftGates (n + 1) = ([QGate.H n] ++ phasePrefix n n) ++ qftGates n := rfl

/-- Each gate of `phasePrefix` is a controlled phase. -/
theorem phasePrefix_cr (n m : ℕ) (g : QGate) (hg : g ∈ phasePrefix n m) :
    ∃ c t p, g = QGate.CR c t p := by
  simp only [phasePrefix, List.mem_map] at hg
  rcases hg with ⟨j, _, h⟩
  rw [← h]
  exact ⟨n, n - 1 - j, j + 1, rfl⟩

/-- Triangle identity used for the Fourier gate count. -/
theorem half_triangle (n : ℕ) : (n + 1) + n * (n + 1) / 2 = (n + 1) * (n + 2) / 2 := by
  obtain ⟨c, hc⟩ := Nat.two_dvd_mul_add_one n
  have hc' : n * (n + 1) / 2 = c := by
    rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)]
  have h2 : (n + 1) * (n + 2) = 2 * ((n + 1) + c) := by
    calc
      (n + 1) * (n + 2) = (n + 1) * n + (n + 1) * 2 := by ring
      _ = n * (n + 1) + 2 * (n + 1) := by ring
      _ = 2 * c + 2 * (n + 1) := by rw [hc]
      _ = 2 * ((n + 1) + c) := by ring
  rw [hc', h2, Nat.mul_div_cancel_left ((n + 1) + c) (by decide : 0 < 2)]

/-- `qftGates n` has `n (n + 1) / 2` gates. -/
theorem qftGates_length (n : ℕ) : (qftGates n).length = n * (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qftGates, List.length_append, List.length_cons, List.length_map, List.length_range, ih,
      half_triangle]

/-- A forward Fourier gate, one diagonal phase, or the adjoint of a forward Fourier gate. -/
inductive FilterStep
  /-- A gate from the forward Fourier list. -/
  | forward (g : QGate)
  /-- Diagonal phase `exp (I * π * s / 2 ^ q)` on qubit `q` when that bit is `1`. -/
  | phase (q : ℕ) (s : ℚ)
  /-- The adjoint of a forward Fourier gate. -/
  | adjoint (g : QGate)

/-- Narrow filter: forward block, diagonal phases at shift `s`, then the reversed adjoint. -/
def narrowFilter (n : ℕ) (s : ℚ) : List FilterStep :=
  (qftGates n).map FilterStep.forward ++ (List.range n).map (fun q => FilterStep.phase q s) ++
    ((qftGates n).reverse.map FilterStep.adjoint)

/-- The narrow filter has two Fourier blocks and `n` diagonal phases. -/
theorem narrowFilter_length (n : ℕ) (s : ℚ) : (narrowFilter n s).length = n ^ 2 + 2 * n := by
  simp only [narrowFilter, List.length_append, List.length_map, List.length_reverse,
    List.length_range, qftGates_length]
  have htwo : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    obtain ⟨c, hc⟩ := Nat.two_dvd_mul_add_one n
    rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)]
  calc
    n * (n + 1) / 2 + n + n * (n + 1) / 2 =
        n * (n + 1) / 2 + n * (n + 1) / 2 + n := by ring
    _ = 2 * (n * (n + 1) / 2) + n := by ring
    _ = n * (n + 1) + n := by rw [htwo]
    _ = n ^ 2 + 2 * n := by ring

/-- One Hadamard layer, both controlled-phase blocks, and the diagonal phases. -/
theorem gate_count_sum (n : ℕ) : n + n * (n - 1) + n = n ^ 2 + n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_sub_cancel]
    ring

/-- Bit `q` of `x`, the coefficient of `2 ^ q`. -/
def bit (q x : ℕ) : ℕ := x / 2 ^ q % 2

/-- `bit` is `0` or `1`. -/
theorem bit_eq_zero_or_one (q x : ℕ) : bit q x = 0 ∨ bit q x = 1 := by
  have h : bit q x < 2 := Nat.mod_lt _ (by decide)
  omega

/-- Dropping bits at or above `n` does not change bit `q` when `q < n`. -/
theorem bit_add_high (q n xlo zx : ℕ) (hq : q < n) :
    bit q (xlo + zx * 2 ^ n) = bit q xlo := by
  unfold bit
  have hpow : 2 ^ n = 2 ^ q * 2 ^ (n - q) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hmul : zx * 2 ^ n = 2 ^ q * (zx * 2 ^ (n - q)) := by
    rw [hpow, Nat.mul_left_comm]
  rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos q)]
  have hd : 2 ∣ zx * 2 ^ (n - q) := by
    have hpos : 1 ≤ n - q := by omega
    have hpow2 : 2 ^ 1 ∣ 2 ^ (n - q) := Nat.pow_dvd_pow 2 hpos
    rw [Nat.pow_one] at hpow2
    exact dvd_mul_of_dvd_right hpow2 zx
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]

/-- Low `q` bits ignore a multiple of `2 ^ n` when `q < n`. -/
theorem mod_two_pow_add (q n xlo zx : ℕ) (hq : q < n) :
    (xlo + zx * 2 ^ n) % 2 ^ q = xlo % 2 ^ q := by
  have hpow : 2 ^ n = 2 ^ q * 2 ^ (n - q) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hmul : zx * 2 ^ n = 2 ^ q * (zx * 2 ^ (n - q)) := by
    rw [hpow, Nat.mul_left_comm]
  rw [hmul, Nat.add_mul_mod_self_left]

/-- Quotient by `2 ^ (q + 1)` splits off the high multiple of `2 ^ n`. -/
theorem div_two_pow_add (q n xlo zx : ℕ) (hq : q < n) :
    (xlo + zx * 2 ^ n) / 2 ^ (q + 1) =
      xlo / 2 ^ (q + 1) + zx * 2 ^ (n - (q + 1)) := by
  have hpow : 2 ^ n = 2 ^ (q + 1) * 2 ^ (n - (q + 1)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hmul : zx * 2 ^ n = 2 ^ (q + 1) * (zx * 2 ^ (n - (q + 1))) := by
    rw [hpow, Nat.mul_left_comm]
  rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (q + 1))]

/-- Two base-`M` digits are unique. The high digits are bits, recorded for the callers. -/
theorem nat_add_mul_inj (M r1 r2 h1 h2 : ℕ) (hr1 : r1 < M) (hr2 : r2 < M) (_hh1 : h1 < 2)
    (_hh2 : h2 < 2) (h : r1 + h1 * M = r2 + h2 * M) : r1 = r2 ∧ h1 = h2 := by
  have hM : 0 < M := by omega
  have hdiv (r h0 : ℕ) (hr : r < M) : (r + h0 * M) / M = h0 := by
    rw [Nat.mul_comm, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod (r h0 : ℕ) (hr : r < M) : (r + h0 * M) % M = r := by
    rw [Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  exact ⟨by rw [← hmod r1 h1 hr1, ← hmod r2 h2 hr2, h],
    by rw [← hdiv r1 h1 hr1, ← hdiv r2 h2 hr2, h]⟩

/-- Outside-bit match splits into the high bit and the low-register match. -/
theorem split_bits_iff (n q xlo ylo zx zy : ℕ) (hq : q < n) (hx : xlo < 2 ^ n)
    (hy : ylo < 2 ^ n) (hzx : zx < 2) (hzy : zy < 2) :
    (xlo + zx * 2 ^ n) % 2 ^ q = (ylo + zy * 2 ^ n) % 2 ^ q ∧
        (xlo + zx * 2 ^ n) / 2 ^ (q + 1) = (ylo + zy * 2 ^ n) / 2 ^ (q + 1) ↔
      zx = zy ∧ xlo % 2 ^ q = ylo % 2 ^ q ∧
        xlo / 2 ^ (q + 1) = ylo / 2 ^ (q + 1) := by
  rw [mod_two_pow_add q n xlo zx hq, mod_two_pow_add q n ylo zy hq, div_two_pow_add q n xlo zx hq,
    div_two_pow_add q n ylo zy hq]
  constructor
  · rintro ⟨hm, hd⟩
    have hquot (w : ℕ) (hw : w < 2 ^ n) : w / 2 ^ (q + 1) < 2 ^ (n - (q + 1)) := by
      apply Nat.div_lt_of_lt_mul
      have hmul : 2 ^ (q + 1) * 2 ^ (n - (q + 1)) = 2 ^ n := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rwa [hmul]
    have hinj := nat_add_mul_inj (2 ^ (n - (q + 1))) (xlo / 2 ^ (q + 1)) (ylo / 2 ^ (q + 1)) zx zy
      (hquot xlo hx) (hquot ylo hy) hzx hzy hd
    exact ⟨hinj.2, hm, hinj.1⟩
  · rintro ⟨hz, hm, hd⟩
    exact ⟨hm, by simp [hz, hd]⟩

/-- Phase `exp (2 π i t / 2 ^ (n + 1))`. -/
noncomputable def weightExp (n t : ℕ) : ℂ :=
  exp (2 * ↑Real.pi * I * (t : ℂ) / ((2 ^ (n + 1) : ℕ) : ℂ))

/-- `weightExp` of `0` is `1`. -/
theorem weightExp_zero (n : ℕ) : weightExp n 0 = 1 := by
  simp [weightExp, exp_zero]

/-- Adding a multiple of the modulus does not change `weightExp`. -/
theorem weightExp_period (n a t : ℕ) : weightExp n (a + t * 2 ^ (n + 1)) = weightExp n a := by
  unfold weightExp
  have hN : ((2 ^ (n + 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos (n + 1)).ne'
  have hcast : ((a + t * 2 ^ (n + 1) : ℕ) : ℂ) =
      (a : ℂ) + (t : ℂ) * ((2 ^ (n + 1) : ℕ) : ℂ) := by
    push_cast
    rfl
  have harg : 2 * ↑Real.pi * I * ((a + t * 2 ^ (n + 1) : ℕ) : ℂ) /
        ((2 ^ (n + 1) : ℕ) : ℂ) =
      2 * ↑Real.pi * I * (a : ℂ) / ((2 ^ (n + 1) : ℕ) : ℂ) +
        2 * ↑Real.pi * I * (t : ℂ) := by
    rw [hcast]
    field_simp [hN]
  rw [harg, exp_add]
  have hsecond : exp (2 * ↑Real.pi * I * (t : ℂ)) = 1 := by
    rw [show (2 * ↑Real.pi * I * (t : ℂ) : ℂ) = (t : ℂ) * (2 * ↑Real.pi * I) by ring]
    exact exp_nat_mul_two_pi_mul_I t
  rw [hsecond, mul_one]

/-- Doubling the numerator matches the step from modulus `2 ^ n` to `2 ^ (n + 1)`. -/
theorem small_to_weight (n a : ℕ) :
    exp (2 * ↑Real.pi * I * (a : ℂ) / ((2 ^ n : ℕ) : ℂ)) = weightExp n (2 * a) := by
  unfold weightExp
  have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : ((2 ^ (n + 1) : ℕ) : ℂ) = 2 * ((2 ^ n : ℕ) : ℂ) := by
    rw [h2n, Nat.cast_mul]
    norm_cast
  have hn : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos n).ne'
  congr 1
  field_simp [h2, hn]
  push_cast
  ring

/-- `weightExp` is exponential in the numerator. -/
theorem weightExp_add (n a b : ℕ) : weightExp n a * weightExp n b = weightExp n (a + b) := by
  unfold weightExp
  rw [← exp_add]
  have hN : ((2 ^ (n + 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos (n + 1)).ne'
  congr 1
  field_simp [hN]
  push_cast
  ring

/-- `ZMod.stdAddChar` on a natural is the corresponding root of unity. -/
theorem stdAddChar_nat {N : ℕ} [NeZero N] (a : ℕ) :
    ZMod.stdAddChar (a : ZMod N) = exp (2 * ↑Real.pi * I * (a : ℂ) / (N : ℂ)) := by
  rw [← Int.cast_natCast (R := ZMod N) a, ZMod.stdAddChar_coe]
  push_cast
  rfl

/-- Normalizing factors multiply across one added qubit. -/
theorem amplitudeScale_succ (n : ℕ) :
    amplitudeScale (2 ^ n) * amplitudeScale 2 = amplitudeScale (2 ^ (n + 1)) := by
  unfold amplitudeScale
  have ha : (0 : ℝ) ≤ (((2 ^ n : ℕ) : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg (2 ^ n))
  have hb : (0 : ℝ) ≤ (((2 : ℕ) : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg 2)
  have hmul := mul_cpow_ofReal_nonneg ha hb (1 / 2 : ℂ)
  simp only [ofReal_inv, ofReal_natCast] at hmul
  rw [← hmul]
  have hprod : (((2 ^ n : ℕ) : ℂ)⁻¹) * (((2 : ℕ) : ℂ)⁻¹) =
      (((2 ^ (n + 1) : ℕ) : ℂ)⁻¹) := by
    rw [← mul_inv, Nat.pow_succ, Nat.cast_mul, mul_comm]
  rw [hprod]

/-- Hadamard phase `(-1) ^ (z b)` times the low controlled phase is one root of unity. -/
theorem hadamard_controlled_phase (n z b xlo : ℕ) (hz : z ≤ 1) (hb : b ≤ 1) :
    (-1 : ℂ) ^ (z * b) * weightExp n (z * xlo) = weightExp n (z * (xlo + b * 2 ^ n)) := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hz' with rfl | rfl <;> rcases hb' with rfl | rfl
  · simp [weightExp_zero, pow_zero]
  · simp [weightExp_zero, pow_zero]
  · simp only [Nat.zero_mul, Nat.add_zero, pow_zero, one_mul]
  · have hN : ((2 ^ (n + 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos (n + 1)).ne'
    have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : ((2 ^ (n + 1) : ℕ) : ℂ) = 2 * ((2 ^ n : ℕ) : ℂ) := by
      rw [h2n, Nat.cast_mul]
      norm_cast
    unfold weightExp
    simp only [one_mul, pow_one]
    rw [show (-1 : ℂ) = exp (↑Real.pi * I) by rw [exp_pi_mul_I], ← exp_add]
    congr 1
    have hsum : ((xlo + 2 ^ n : ℕ) : ℂ) = (xlo : ℂ) + ((2 ^ n : ℕ) : ℂ) := by
      push_cast
      rfl
    rw [hsum]
    field_simp [hN, h2]
    push_cast
    ring

/-- Low controlled-phase weight: the high bit times the selected low place values. -/
def phaseWeight (n m s : ℕ) : ℕ :=
  bit n s * ((s / 2 ^ (n - m)) % 2 ^ m) * 2 ^ (n - m)

/-- One more controlled phase appends the next lower bit. -/
theorem phaseWeight_succ (n m s : ℕ) (hm : m < n) :
    phaseWeight n (m + 1) s =
      phaseWeight n m s + bit n s * bit (n - 1 - m) s * 2 ^ (n - 1 - m) := by
  unfold phaseWeight
  have hp' : n - m = (n - (m + 1)) + 1 := by omega
  have ht' : n - 1 - m = n - (m + 1) := by omega
  simp only [hp', ht']
  set p := n - (m + 1)
  have hdiv : s / 2 ^ (p + 1) = (s / 2 ^ p) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
  set q := s / 2 ^ p
  rw [hdiv]
  have hbit : bit p s = q % 2 := by simp [bit, q]
  rw [hbit]
  set r := (q / 2) % 2 ^ m
  set u := (q / 2) / 2 ^ m
  have hq : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
  have hsplit : q / 2 = 2 ^ m * u + r := (Nat.div_add_mod (q / 2) (2 ^ m)).symm
  have hr : r < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  have hq2 : q % 2 < 2 := Nat.mod_lt _ (by decide)
  have hsmall : 2 * r + q % 2 < 2 ^ (m + 1) := by
    calc
      2 * r + q % 2 < 2 * r + 2 := Nat.add_lt_add_left hq2 _
      _ = 2 * (r + 1) := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hr)
      _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hq' : q = (2 * r + q % 2) + 2 ^ (m + 1) * u := by
    calc
      q = 2 * (q / 2) + q % 2 := hq
      _ = 2 * (2 ^ m * u + r) + q % 2 := by rw [hsplit]
      _ = (2 * r + q % 2) + 2 ^ (m + 1) * u := by
        rw [Nat.pow_succ, Nat.mul_comm (2 : ℕ)]
        ring
  have hmod : q % 2 ^ (m + 1) = 2 * r + q % 2 := by
    have hmod' := Nat.add_mul_mod_self_left (2 * r + q % 2) (2 ^ (m + 1)) u
    rw [← hq'] at hmod'
    rw [hmod', Nat.mod_eq_of_lt hsmall]
  set z := bit n s
  have hpow : 2 ^ (p + 1) = 2 ^ p * 2 := by rw [Nat.pow_succ]
  calc
    z * (q % 2 ^ (m + 1)) * 2 ^ p = z * (2 * r + q % 2) * 2 ^ p := by rw [hmod]
    _ = z * (r * 2 ^ (p + 1)) + z * ((q % 2) * 2 ^ p) := by rw [hpow]; ring
    _ = z * r * 2 ^ (p + 1) + z * (q % 2) * 2 ^ p := by ring

/-- Full low-register weight is the high bit times `s mod 2 ^ n`. -/
theorem phaseWeight_all (n s : ℕ) : phaseWeight n n s = bit n s * (s % 2 ^ n) := by
  simp [phaseWeight, Nat.div_one]

/-- Controlled phase `exp (I π / 2 ^ k)` when bits `c` and `t` are both `1`, otherwise `1`. -/
noncomputable def crPhase (c t k x : ℕ) : ℂ :=
  if bit c x = 1 ∧ bit t x = 1 then exp (I * ↑Real.pi / ((2 ^ k : ℕ) : ℂ)) else 1

/-- The `m`-th high-qubit phase equals the corresponding root of unity. -/
theorem crPhase_bit (n m s : ℕ) (hm : m < n) :
    crPhase n (n - 1 - m) (m + 1) s =
      weightExp n (bit n s * bit (n - 1 - m) s * 2 ^ (n - 1 - m)) := by
  rcases bit_eq_zero_or_one n s with hn0 | hn1
  · simp [crPhase, hn0, weightExp_zero]
  · rcases bit_eq_zero_or_one (n - 1 - m) s with ht0 | ht1
    · simp [crPhase, hn1, ht0, weightExp_zero]
    · have hN : ((2 ^ (n + 1) : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.two_pow_pos (n + 1)).ne'
      have hexp : n + 1 = (n - 1 - m) + (m + 2) := by omega
      have htpow : ((2 ^ (n + 1) : ℕ) : ℂ) =
          ((2 ^ (n - 1 - m) : ℕ) : ℂ) * ((2 ^ (m + 2) : ℕ) : ℂ) := by
        rw [← Nat.cast_mul, ← Nat.pow_add, hexp]
      unfold crPhase weightExp
      rw [hn1, ht1]
      simp only [true_and, ite_true, one_mul]
      congr 1
      field_simp [hN, htpow]
      norm_cast
      have hexp3 : n + 1 = (m + 1) + 1 + (n - 1 - m) := by omega
      calc
        2 ^ (n + 1) = 2 ^ ((m + 1) + 1 + (n - 1 - m)) := by rw [hexp3]
        _ = 2 ^ (m + 1) * 2 ^ 1 * 2 ^ (n - 1 - m) := by rw [Nat.pow_add, Nat.pow_add]
        _ = 2 ^ (m + 1) * 2 * 2 ^ (n - 1 - m) := by rw [Nat.pow_one]

/-- Prefix product of high-qubit controlled phases. -/
theorem phasePrefix_prod (m : ℕ) :
    ∀ n ≥ m, ∀ s,
      ((phasePrefix n m).map (fun g =>
        match g with
        | QGate.H _ => (1 : ℂ)
        | QGate.CR c t k => crPhase c t k s)).prod = weightExp n (phaseWeight n m s) := by
  induction m with
  | zero =>
    intro n _ s
    simp only [phasePrefix, List.range_zero, List.map_nil, List.prod_nil]
    have hw : phaseWeight n 0 s = 0 := by simp [phaseWeight, Nat.mod_one]
    simp [hw, weightExp_zero]
  | succ m ih =>
    intro n hn s
    have hlt : m < n := by omega
    have hstep : phasePrefix n (m + 1) =
        phasePrefix n m ++ [QGate.CR n (n - 1 - m) (m + 1)] := by
      simp [phasePrefix, List.range_succ]
    rw [hstep, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    rw [ih n (Nat.le_of_lt hlt) s]
    rw [show (match QGate.CR n (n - 1 - m) (m + 1) with
        | QGate.H _ => (1 : ℂ)
        | QGate.CR c t k => crPhase c t k s) = crPhase n (n - 1 - m) (m + 1) s from rfl]
    rw [crPhase_bit n m s hlt, weightExp_add, phaseWeight_succ n m s hlt]

/-- Hadamard amplitude: `2 ^ (-1 / 2) (-1) ^ (bit q y * bit q x)` when the other bits agree. -/
noncomputable def hAmp (q x y : ℕ) : ℂ :=
  if x % 2 ^ q = y % 2 ^ q ∧ x / 2 ^ (q + 1) = y / 2 ^ (q + 1) then
    amplitudeScale 2 * (-1 : ℂ) ^ (bit q y * bit q x)
  else 0

/-- A Hadamard below the top qubit is block diagonal in the high bit. -/
theorem hAmp_split (n q xlo ylo zx zy : ℕ) (hq : q < n) (hx : xlo < 2 ^ n) (hy : ylo < 2 ^ n)
    (hzx : zx < 2) (hzy : zy < 2) :
    hAmp q (xlo + zx * 2 ^ n) (ylo + zy * 2 ^ n) = if zx = zy then hAmp q xlo ylo else 0 := by
  have hbitx := bit_add_high q n xlo zx hq
  have hbity := bit_add_high q n ylo zy hq
  have hiff := split_bits_iff n q xlo ylo zx zy hq hx hy hzx hzy
  unfold hAmp
  by_cases hz : zx = zy
  · subst hz
    by_cases hf : (xlo + zx * 2 ^ n) % 2 ^ q = (ylo + zx * 2 ^ n) % 2 ^ q ∧
        (xlo + zx * 2 ^ n) / 2 ^ (q + 1) = (ylo + zx * 2 ^ n) / 2 ^ (q + 1)
    · have hl := (hiff.mp hf).2
      rw [hbitx, hbity]
      simp [hf, hl]
    · have hl : ¬ (xlo % 2 ^ q = ylo % 2 ^ q ∧ xlo / 2 ^ (q + 1) = ylo / 2 ^ (q + 1)) :=
        fun h => hf (hiff.mpr ⟨rfl, h⟩)
      simp [hf, hl]
  · have hf : ¬ ((xlo + zx * 2 ^ n) % 2 ^ q = (ylo + zy * 2 ^ n) % 2 ^ q ∧
        (xlo + zx * 2 ^ n) / 2 ^ (q + 1) = (ylo + zy * 2 ^ n) / 2 ^ (q + 1)) :=
      fun h => hz (hiff.mp h).1
    simp [hz, hf]

/-- Controlled phases below `n` ignore the high bit. -/
theorem crPhase_low (n c t k xlo zx : ℕ) (hc : c < n) (ht : t < n) :
    crPhase c t k (xlo + zx * 2 ^ n) = crPhase c t k xlo := by
  simp only [crPhase, bit_add_high c n xlo zx hc, bit_add_high t n xlo zx ht]

/-- Matrix entry of one gate. Rows are outputs and columns are inputs. -/
noncomputable def gateEntry (g : QGate) (y x : ℕ) : ℂ :=
  match g with
  | QGate.H q => hAmp q x y
  | QGate.CR c t k => if y = x then crPhase c t k x else 0

/-- Complex matrix on the computational basis of `n` qubits. -/
abbrev Amp (n : ℕ) := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

/-- Elementary matrix of one gate on `n` qubits. -/
noncomputable def gateMatrix (n : ℕ) (g : QGate) : Amp n := fun y x => gateEntry g y.1 x.1

/-- Matrix of a gate list. The first gate stands on the right, so it is applied first. -/
noncomputable def circuitMatrix (n : ℕ) (gs : List QGate) : Amp n :=
  gs.foldl (fun acc g => gateMatrix n g * acc) 1

/-- Folding gate matrices on the left is the circuit matrix times the seed. -/
theorem foldl_gate (n : ℕ) (gs : List QGate) (A : Amp n) :
    gs.foldl (fun acc g => gateMatrix n g * acc) A = circuitMatrix n gs * A := by
  induction gs generalizing A with
  | nil => simp [circuitMatrix]
  | cons g gs ih =>
    rw [List.foldl, ih]
    have hsing : circuitMatrix n (g :: gs) = circuitMatrix n gs * gateMatrix n g := by
      simp only [circuitMatrix, List.foldl, Matrix.mul_one]
      exact ih (gateMatrix n g)
    rw [hsing, ← Matrix.mul_assoc]

/-- A cons cell multiplies its matrix on the right of the tail. -/
theorem circuitMatrix_cons (n : ℕ) (g : QGate) (gs : List QGate) :
    circuitMatrix n (g :: gs) = circuitMatrix n gs * gateMatrix n g := by
  simp only [circuitMatrix, List.foldl, Matrix.mul_one]
  exact foldl_gate n gs (gateMatrix n g)

/-- The first block of a concatenation is applied first. -/
theorem circuitMatrix_append (n : ℕ) (gs hs : List QGate) :
    circuitMatrix n (gs ++ hs) = circuitMatrix n hs * circuitMatrix n gs := by
  simp only [circuitMatrix, List.foldl_append]
  exact foldl_gate n hs (gs.foldl (fun acc g => gateMatrix n g * acc) 1)

/-- A single gate is its elementary matrix. -/
theorem circuitMatrix_singleton (n : ℕ) (g : QGate) : circuitMatrix n [g] = gateMatrix n g := by
  simp [circuitMatrix]

/-- A list of controlled phases is diagonal, with the product of the phase factors. -/
theorem circuitMatrix_cr (n : ℕ) (gs : List QGate)
    (hgs : ∀ g ∈ gs, ∃ c t p, g = QGate.CR c t p) (y x : Fin (2 ^ n)) :
    circuitMatrix n gs y x =
      if y = x then
        (gs.map (fun g =>
          match g with
          | QGate.H _ => (1 : ℂ)
          | QGate.CR c t k => crPhase c t k x.1)).prod
      else 0 := by
  induction gs generalizing y x with
  | nil =>
    simp only [circuitMatrix, List.foldl, Matrix.one_apply, List.map_nil, List.prod_nil]
  | cons g gs ih =>
    have hg := hgs g (by simp)
    have hgs' : ∀ g' ∈ gs, ∃ c t p, g' = QGate.CR c t p :=
      fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    rcases hg with ⟨c, t, p, rfl⟩
    rw [circuitMatrix_cons, Matrix.mul_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_single y]
      · have htail := ih hgs' y y
        rw [ite_eq_left rfl] at htail
        simp only [gateMatrix, gateEntry, ite_true, htail, List.map_cons, List.prod_cons]
        exact mul_comm _ _
      · intro k _ hky
        have hval : ¬ k.1 = y.1 := fun h => hky (Fin.ext h)
        simp only [gateMatrix, gateEntry, hval, ite_false, mul_zero]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    · rw [ite_eq_right hyx]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = x
      · have htail := ih hgs' y k
        have hne : y ≠ k := by rwa [hk]
        rw [ite_eq_right hne] at htail
        simp only [htail, zero_mul]
      · have hval : ¬ k.1 = x.1 := fun h => hk (Fin.ext h)
        simp only [gateMatrix, gateEntry, hval, ite_false, mul_zero]

/-- Low word of an index below `2 ^ (n + 1)`. -/
def loOf (n : ℕ) (x : Fin (2 ^ (n + 1))) : Fin (2 ^ n) :=
  ⟨x.1 % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- High bit of an index below `2 ^ (n + 1)`. -/
def hiOf (n : ℕ) (x : Fin (2 ^ (n + 1))) : Fin 2 :=
  ⟨x.1 / 2 ^ n, by
    apply Nat.div_lt_of_lt_mul
    simpa [Nat.pow_succ] using x.isLt⟩

/-- Interleave a low word and a high bit. -/
def joinOf (n : ℕ) (lo : Fin (2 ^ n)) (hi : Fin 2) : Fin (2 ^ (n + 1)) :=
  ⟨lo.1 + hi.1 * 2 ^ n, by
    refine lt_of_lt_of_le (Nat.add_lt_add_right lo.isLt _) ?_
    calc
      2 ^ n + hi.1 * 2 ^ n = (1 + hi.1) * 2 ^ n := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_right _ (by
        have hhi : hi.1 ≤ 1 := Nat.lt_succ_iff.mp hi.isLt
        omega)
      _ = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩

/-- `joinOf` reads back as its low word. -/
theorem lo_join (n : ℕ) (lo : Fin (2 ^ n)) (hi : Fin 2) : loOf n (joinOf n lo hi) = lo := by
  apply Fin.ext
  simp only [loOf, joinOf]
  rw [Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo.isLt]

/-- `joinOf` reads back as its high bit. -/
theorem hi_join (n : ℕ) (lo : Fin (2 ^ n)) (hi : Fin 2) : hiOf n (joinOf n lo hi) = hi := by
  apply Fin.ext
  simp only [hiOf, joinOf]
  rw [Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt lo.isLt,
    Nat.zero_add]

/-- Every index is the join of its low word and high bit. -/
theorem join_lo_hi (n : ℕ) (x : Fin (2 ^ (n + 1))) : joinOf n (loOf n x) (hiOf n x) = x := by
  apply Fin.ext
  simp only [joinOf, loOf, hiOf]
  rw [Nat.mul_comm, Nat.add_comm]
  exact Nat.div_add_mod x.1 (2 ^ n)

/-- `(high, low)` as the index `low + high * 2 ^ n`. -/
def bitEquiv (n : ℕ) : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) where
  toFun p := joinOf n p.2 p.1
  invFun k := (hiOf n k, loOf n k)
  left_inv p := by
    apply Prod.ext
    · exact hi_join n p.2 p.1
    · exact lo_join n p.2 p.1
  right_inv k := join_lo_hi n k

/-- `bitEquiv` agrees with `joinOf`. -/
theorem bitEquiv_join (n : ℕ) (hi : Fin 2) (lo : Fin (2 ^ n)) :
    bitEquiv n (hi, lo) = joinOf n lo hi := rfl

/-- Sum over computational-basis indices by high bit and low word. -/
theorem sum_bitEquiv (n : ℕ) (f : Fin (2 ^ (n + 1)) → ℂ) :
    ∑ k, f k = ∑ hi : Fin 2, ∑ lo : Fin (2 ^ n), f (joinOf n lo hi) := by
  have hjoin : ∀ p : Fin 2 × Fin (2 ^ n), bitEquiv n p = joinOf n p.2 p.1 := by
    intro p
    exact bitEquiv_join n p.1 p.2
  rw [← Equiv.sum_comp (bitEquiv n) f]
  simp_rw [hjoin]
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- A gate below qubit `n` is block diagonal on a width-`n + 1` register. -/
theorem gateMatrix_below (n : ℕ) (g : QGate) (hg : QGate.below n g) (y x : Fin (2 ^ (n + 1))) :
    gateMatrix (n + 1) g y x =
      if hiOf n y = hiOf n x then gateMatrix n g (loOf n y) (loOf n x) else 0 := by
  have hy : y.1 = (loOf n y).1 + (hiOf n y).1 * 2 ^ n := by
    simpa [joinOf] using congrArg (fun i : Fin _ => i.1) (join_lo_hi n y).symm
  have hx : x.1 = (loOf n x).1 + (hiOf n x).1 * 2 ^ n := by
    simpa [joinOf] using congrArg (fun i : Fin _ => i.1) (join_lo_hi n x).symm
  cases g with
  | H q =>
    have hq : q < n := by simpa [QGate.below] using hg
    simp only [gateMatrix, gateEntry]
    rw [hy, hx, hAmp_split n q (loOf n x).1 (loOf n y).1 (hiOf n x).1 (hiOf n y).1 hq
      (loOf n x).isLt (loOf n y).isLt (hiOf n x).isLt (hiOf n y).isLt]
    by_cases hhi : hiOf n y = hiOf n x
    · have hnat : (hiOf n x).1 = (hiOf n y).1 := congrArg Fin.val hhi.symm
      rw [ite_eq_left hnat, ite_eq_left hhi]
    · have hne : (hiOf n x).1 ≠ (hiOf n y).1 := fun h => hhi (Fin.ext h.symm)
      rw [ite_eq_right hne, ite_eq_right hhi]
  | CR c t k =>
    have hc : c < n := by simpa [QGate.below] using hg.1
    have ht : t < n := by simpa [QGate.below] using hg.2
    simp only [gateMatrix, gateEntry]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl, hy, crPhase_low n c t k (loOf n y).1 (hiOf n y).1 hc ht,
        ite_eq_left rfl, ite_eq_left rfl]
    · have hval : ¬ y.1 = x.1 := fun h => hyx (Fin.ext h)
      rw [ite_eq_right hval]
      by_cases hhi : hiOf n y = hiOf n x
      · have hlo : loOf n y ≠ loOf n x := fun hlo =>
          hyx (by rw [← join_lo_hi n y, ← join_lo_hi n x, hhi, hlo])
        have hlov : ¬ (loOf n y).1 = (loOf n x).1 := fun h => hlo (Fin.ext h)
        rw [ite_eq_left hhi, ite_eq_right hlov]
      · rw [ite_eq_right hhi]

/-- A circuit on qubits below `n` is block diagonal on a width-`n + 1` register. -/
theorem circuitMatrix_below (n : ℕ) (gs : List QGate) (hgs : ∀ g ∈ gs, QGate.below n g)
    (y x : Fin (2 ^ (n + 1))) :
    circuitMatrix (n + 1) gs y x =
      if hiOf n y = hiOf n x then circuitMatrix n gs (loOf n y) (loOf n x) else 0 := by
  induction gs generalizing y x with
  | nil =>
    simp only [circuitMatrix, List.foldl, Matrix.one_apply]
    by_cases hyx : y = x
    · have hhi : hiOf n y = hiOf n x := by rw [hyx]
      have hlo : loOf n y = loOf n x := by rw [hyx]
      rw [ite_eq_left hyx, ite_eq_left hhi, ite_eq_left hlo]
    · by_cases hhi : hiOf n y = hiOf n x
      · have hlo : loOf n y ≠ loOf n x := fun hlo =>
          hyx (by rw [← join_lo_hi n y, ← join_lo_hi n x, hlo, hhi])
        rw [ite_eq_right hyx, ite_eq_left hhi, ite_eq_right hlo]
      · rw [ite_eq_right hyx, ite_eq_right hhi]
  | cons g gs ih =>
    have hg := hgs g (by simp)
    have hgs' : ∀ g' ∈ gs, QGate.below n g' := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    rw [circuitMatrix_cons, Matrix.mul_apply]
    by_cases hhi : hiOf n y = hiOf n x
    · rw [sum_bitEquiv]
      have hterm : ∀ hi lo,
          circuitMatrix (n + 1) gs y (joinOf n lo hi) *
              gateMatrix (n + 1) g (joinOf n lo hi) x =
            if hiOf n y = hi then
              circuitMatrix n gs (loOf n y) lo * gateMatrix n g lo (loOf n x) else 0 := by
        intro hi lo
        rw [ih hgs' y (joinOf n lo hi), gateMatrix_below n g hg (joinOf n lo hi) x, lo_join,
          hi_join]
        by_cases hh : hiOf n y = hi
        · have hxhi : hi = hiOf n x := hh.symm.trans hhi
          rw [ite_eq_left hh, ite_eq_left hxhi, ite_eq_left hh]
        · have hxhi : ¬ hi = hiOf n x := fun h => hh (hhi.trans h.symm)
          rw [ite_eq_right hh, ite_eq_right hxhi, zero_mul, ite_eq_right hh]
      simp_rw [hterm]
      rw [Finset.sum_eq_single (hiOf n y)]
      · simp only [ite_true, hhi]
        rw [← Matrix.mul_apply, ← circuitMatrix_cons]
      · intro hi _ hne
        apply Finset.sum_eq_zero
        intro lo _
        rw [ite_eq_right (fun h => hne h.symm)]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hhi]
      apply Finset.sum_eq_zero
      intro k _
      rw [ih hgs' y k, gateMatrix_below n g hg k x]
      by_cases hk : hiOf n k = hiOf n y
      · have hkg : hiOf n k ≠ hiOf n x := fun h => hhi (hk.symm.trans h)
        simp only [hk.symm, ite_true, hkg, ite_false, mul_zero]
      · have hne : ¬ hiOf n y = hiOf n k := fun h => hk h.symm
        simp only [ite_eq_right hne, zero_mul]

/-- High bit of an index, as `bit`. -/
theorem bit_hiOf (n : ℕ) (x : Fin (2 ^ (n + 1))) : bit n x.1 = (hiOf n x).1 := by
  unfold bit hiOf
  exact Nat.mod_eq_of_lt (by
    apply Nat.div_lt_of_lt_mul
    simpa [Nat.pow_succ, Nat.mul_comm] using x.isLt)

/-- On the top qubit, equal low words are exactly the Hadamard support. -/
theorem outside_top (n : ℕ) (k x : Fin (2 ^ (n + 1))) :
    (k.1 % 2 ^ n = x.1 % 2 ^ n ∧ k.1 / 2 ^ (n + 1) = x.1 / 2 ^ (n + 1)) ↔
      loOf n k = loOf n x := by
  constructor
  · intro h
    apply Fin.ext
    simpa [loOf] using h.1
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [loOf] using congrArg Fin.val h
    · simp [Nat.div_eq_of_lt k.isLt, Nat.div_eq_of_lt x.isLt]

/-- Hadamard on the high qubit, followed by its controlled phases. -/
theorem highPass_entry (n : ℕ) (k x : Fin (2 ^ (n + 1))) :
    (circuitMatrix (n + 1) (phasePrefix n n) * circuitMatrix (n + 1) [QGate.H n]) k x =
      if loOf n k = loOf n x then amplitudeScale 2 * weightExp n ((hiOf n k).1 * x.1) else 0 := by
  rw [circuitMatrix_singleton, Matrix.mul_apply, Finset.sum_eq_single k]
  · have hP := circuitMatrix_cr (n + 1) (phasePrefix n n) (phasePrefix_cr n n) k k
    rw [ite_eq_left rfl] at hP
    have hprod := phasePrefix_prod n n (Nat.le_refl n) k.1
    rw [hP, hprod, phaseWeight_all, gateMatrix, gateEntry, hAmp, bit_hiOf]
    by_cases hlo : loOf n k = loOf n x
    · have hout0 := (outside_top n k x).mpr hlo
      have hout : x.1 % 2 ^ n = k.1 % 2 ^ n ∧ x.1 / 2 ^ (n + 1) = k.1 / 2 ^ (n + 1) :=
        ⟨hout0.1.symm, hout0.2.symm⟩
      rw [ite_eq_left hout, ite_eq_left hlo, bit_hiOf]
      have hxlo : k.1 % 2 ^ n = x.1 % 2 ^ n := by
        simpa [loOf] using congrArg Fin.val hlo
      rw [hxlo]
      have hsplit : x.1 = x.1 % 2 ^ n + (hiOf n x).1 * 2 ^ n := by
        simpa [joinOf, loOf, hiOf, Nat.mul_comm] using
          congrArg Fin.val (join_lo_hi n x).symm
      have hz : (hiOf n k).1 ≤ 1 := Nat.lt_succ_iff.mp (hiOf n k).isLt
      have hb : (hiOf n x).1 ≤ 1 := Nat.lt_succ_iff.mp (hiOf n x).isLt
      calc
        weightExp n ((hiOf n k).1 * (x.1 % 2 ^ n)) *
            (amplitudeScale 2 * (-1 : ℂ) ^ ((hiOf n k).1 * (hiOf n x).1)) =
          amplitudeScale 2 * ((-1 : ℂ) ^ ((hiOf n k).1 * (hiOf n x).1) *
            weightExp n ((hiOf n k).1 * (x.1 % 2 ^ n))) := by ring
        _ = amplitudeScale 2 * weightExp n ((hiOf n k).1 *
            (x.1 % 2 ^ n + (hiOf n x).1 * 2 ^ n)) := by
          rw [hadamard_controlled_phase n (hiOf n k).1 (hiOf n x).1 (x.1 % 2 ^ n) hz hb]
        _ = amplitudeScale 2 * weightExp n ((hiOf n k).1 * x.1) := by
          congr 2
          rw [← hsplit]
    · have hout : ¬ (k.1 % 2 ^ n = x.1 % 2 ^ n ∧
          k.1 / 2 ^ (n + 1) = x.1 / 2 ^ (n + 1)) :=
        fun h => hlo ((outside_top n k x).mp h)
      have hout' : ¬ (x.1 % 2 ^ n = k.1 % 2 ^ n ∧
          x.1 / 2 ^ (n + 1) = k.1 / 2 ^ (n + 1)) :=
        fun h => hout ⟨h.1.symm, h.2.symm⟩
      rw [ite_eq_right hout', ite_eq_right hlo, mul_zero]
  · intro j _ hjk
    have hP := circuitMatrix_cr (n + 1) (phasePrefix n n) (phasePrefix_cr n n) k j
    rw [ite_eq_right (fun h => hjk h.symm)] at hP
    rw [hP, zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Scalar form of the inductive step: low character, Hadamard scale, and high phase. -/
theorem entry_scale (n x ylo z : ℕ) (_hx : x < 2 ^ (n + 1)) (hy : ylo < 2 ^ n) (hz : z < 2) :
    qftEntry (N := 2 ^ n) (↑(bitrev n ylo)) (↑(x % 2 ^ n)) * amplitudeScale 2 *
        weightExp n (z * x) =
      qftEntry (N := 2 ^ (n + 1)) (↑(bitrev (n + 1) (ylo + z * 2 ^ n))) (↑x) := by
  have hrev := bitrev_high n ylo z hy hz
  set xlo := x % 2 ^ n
  set b := x / 2 ^ n
  set r := bitrev n ylo
  have hxeq : x = xlo + b * 2 ^ n := by
    calc
      x = 2 ^ n * (x / 2 ^ n) + x % 2 ^ n := (Nat.div_add_mod x (2 ^ n)).symm
      _ = xlo + b * 2 ^ n := by simp only [xlo, b]; ring
  have hnat : x * (2 * r + z) = 2 * (xlo * r) + z * x + b * r * 2 ^ (n + 1) := by
    have hN : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hxeq, hN]
    ring
  have hlow : ZMod.stdAddChar (((xlo : ℕ) : ZMod (2 ^ n)) * ((r : ℕ) : ZMod (2 ^ n))) =
      weightExp n (2 * (xlo * r)) := by
    rw [← Nat.cast_mul, stdAddChar_nat, small_to_weight]
  have hbig : ZMod.stdAddChar ((x * (2 * r + z) : ℕ) : ZMod (2 ^ (n + 1))) =
      weightExp n (x * (2 * r + z)) := by
    rw [stdAddChar_nat]
    rfl
  have hperiod : weightExp n (x * (2 * r + z)) = weightExp n (2 * (xlo * r) + z * x) := by
    rw [hnat, weightExp_period]
  have hchar : ZMod.stdAddChar (((xlo : ℕ) : ZMod (2 ^ n)) * ((r : ℕ) : ZMod (2 ^ n))) *
      weightExp n (z * x) =
      ZMod.stdAddChar ((x * (2 * r + z) : ℕ) : ZMod (2 ^ (n + 1))) := by
    rw [hlow, hbig, hperiod, weightExp_add]
  rw [qftEntry, qftEntry, hrev]
  calc
    (amplitudeScale (2 ^ n) *
          ZMod.stdAddChar (((xlo : ℕ) : ZMod (2 ^ n)) * ((r : ℕ) : ZMod (2 ^ n)))) *
        amplitudeScale 2 * weightExp n (z * x) =
      amplitudeScale (2 ^ n) * amplitudeScale 2 *
        (ZMod.stdAddChar (((xlo : ℕ) : ZMod (2 ^ n)) * ((r : ℕ) : ZMod (2 ^ n))) *
          weightExp n (z * x)) := by ring
    _ = amplitudeScale (2 ^ (n + 1)) *
          ZMod.stdAddChar ((x * (2 * r + z) : ℕ) : ZMod (2 ^ (n + 1))) := by
      rw [amplitudeScale_succ, hchar]
    _ = amplitudeScale (2 ^ (n + 1)) *
          ZMod.stdAddChar ((↑x : ZMod (2 ^ (n + 1))) * (↑(2 * r + z))) := by
      rw [Nat.cast_mul]

/-- Inductive step: the high Hadamard and its phases, then the low Fourier block. -/
theorem qft_matrix_succ (n : ℕ)
    (ih : ∀ a b : Fin (2 ^ n),
      circuitMatrix n (qftGates n) a b = qftEntry (N := 2 ^ n) (↑(bitrev n a.1)) (↑b.1))
    (y x : Fin (2 ^ (n + 1))) :
    circuitMatrix (n + 1) (qftGates (n + 1)) y x =
      qftEntry (N := 2 ^ (n + 1)) (↑(bitrev (n + 1) y.1)) (↑x.1) := by
  rw [qftGates_succ_append, circuitMatrix_append, circuitMatrix_append, Matrix.mul_apply]
  let k0 := joinOf n (loOf n x) (hiOf n y)
  rw [Finset.sum_eq_single k0]
  · have hbelow : ∀ g ∈ qftGates n, QGate.below n g := fun g hg => qftGates_below n g hg
    rw [circuitMatrix_below n (qftGates n) hbelow, highPass_entry]
    have hklo : loOf n k0 = loOf n x := lo_join n (loOf n x) (hiOf n y)
    have hkhi : hiOf n k0 = hiOf n y := hi_join n (loOf n x) (hiOf n y)
    simp only [hkhi.symm, hklo, ite_true]
    rw [ih (loOf n y) (loOf n x), ← mul_assoc, hkhi]
    have hyv : y.1 = (loOf n y).1 + (hiOf n y).1 * 2 ^ n := by
      simpa [joinOf, loOf, hiOf] using congrArg Fin.val (join_lo_hi n y).symm
    rw [hyv]
    exact entry_scale n x.1 (loOf n y).1 (hiOf n y).1 x.isLt (loOf n y).isLt
      (hiOf n y).isLt
  · intro k _ hk
    have hbelow : ∀ g ∈ qftGates n, QGate.below n g := fun g hg => qftGates_below n g hg
    rw [circuitMatrix_below n (qftGates n) hbelow, highPass_entry]
    by_cases hhi : hiOf n k = hiOf n y
    · have hlo : loOf n k ≠ loOf n x := by
        intro hlo
        apply hk
        rw [← join_lo_hi n k, hlo, hhi]
      simp only [hhi.symm, hlo, ite_false, mul_zero]
    · have hne : ¬ hiOf n y = hiOf n k := fun h => hhi h.symm
      simp only [ite_eq_right hne, zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ k0) hk

/-- The empty circuit on one basis vector is `qftEntry`. -/
theorem qft_matrix_zero (y x : Fin (2 ^ 0)) :
    circuitMatrix 0 (qftGates 0) y x =
      qftEntry (N := 2 ^ 0) (↑(bitrev 0 y.1)) (↑x.1) := by
  have hy : y.1 = 0 := by have h := y.isLt; omega
  have hx : x.1 = 0 := by have h := x.isLt; omega
  have hyx : y = x := Fin.ext (hy.trans hx.symm)
  simp [circuitMatrix, qftGates, bitrev, qftEntry, amplitudeScale, hyx, one_cpow, inv_one,
    AddChar.map_zero_eq_one]

/-- Matrix entry of `qftGates`, for every width including the empty register. -/
theorem qft_matrix_all (n : ℕ) (y x : Fin (2 ^ n)) :
    circuitMatrix n (qftGates n) y x =
      qftEntry (N := 2 ^ n) (↑(bitrev n y.1)) (↑x.1) := by
  induction n with
  | zero => exact qft_matrix_zero y x
  | succ n ih => exact qft_matrix_succ n ih y x

/-- For `n ≥ 1`, the rotation-form gate list has matrix `qftEntry` at `bitrev`. -/
theorem qft_matrix (n : ℕ) (_hn : 1 ≤ n) (y x : Fin (2 ^ n)) :
    circuitMatrix n (qftGates n) y x =
      qftEntry (N := 2 ^ n) (↑(bitrev n y.1)) (↑x.1) :=
  qft_matrix_all n y x

/-- `thm:qft-dft` (matrix factorization `Q = B F`): permuting output wires by `bitrev` turns the
rotation-form circuit into the unitary Fourier matrix `fourierMatrix n`. -/
theorem qft_matrix_eq_bitrev_mul_fourier (n : ℕ) :
    circuitMatrix n (qftGates n) = bitrevPerm n * fourierMatrix n := by
  ext y x
  rw [Matrix.mul_apply, qft_matrix_all]
  let k0 : Fin (2 ^ n) := ⟨bitrev n y.1, bitrev_lt n y.1 y.isLt⟩
  rw [Finset.sum_eq_single k0]
  · simp [bitrevPerm, fourierMatrix, k0]
  · intro m _ hm
    have hne : ¬ bitrev n y.1 = m.1 := fun h => hm (Fin.ext h.symm)
    simp [bitrevPerm, hne]
  · intro hk
    exact absurd (Finset.mem_univ k0) hk

/-- Unified `thm:qft-dft` statement combining `qftGates_no_swap`, entry form `Q_{yx}`,
matrix factorization `Q = B F`, unitarity of `F`, and Mathlib's `ZMod.dft` identity. -/
theorem thm_qft_dft_circuit (n : ℕ) (hn : 1 ≤ n) :
    (∀ g ∈ qftGates n, (∃ q, g = QGate.H q) ∨ (∃ c t k, g = QGate.CR c t k)) ∧
      circuitMatrix n (qftGates n) = bitrevPerm n * fourierMatrix n ∧
      (Matrix.conjTranspose (fourierMatrix n) * fourierMatrix n = 1 ∧
        fourierMatrix n * Matrix.conjTranspose (fourierMatrix n) = 1) ∧
      (∀ y x : Fin (2 ^ n),
        circuitMatrix n (qftGates n) y x = qftEntry (N := 2 ^ n) (↑(bitrev n y.1)) (↑x.1) ∧
          circuitMatrix n (qftGates n) y x =
            amplitudeScale (2 ^ n) *
              (ZMod.dft (Pi.single (↑x.1 : ZMod (2 ^ n)) (1 : ℂ)))
                (-(bitrev n y.1 : ZMod (2 ^ n)))) := by
  refine ⟨qftGates_no_swap n, qft_matrix_eq_bitrev_mul_fourier n, fourierMatrix_unitary n, ?_⟩
  intro y x
  refine ⟨qft_matrix n hn y x, ?_⟩
  rw [qft_matrix n hn y x]
  exact thm_qft_dft (↑x.1 : ZMod (2 ^ n)) y.1

/-- Controlled phases are diagonal and therefore commute pairwise. -/
theorem cr_comm_cr (n c₁ t₁ k₁ c₂ t₂ k₂ : ℕ) :
    gateMatrix n (QGate.CR c₁ t₁ k₁) * gateMatrix n (QGate.CR c₂ t₂ k₂) =
      gateMatrix n (QGate.CR c₂ t₂ k₂) * gateMatrix n (QGate.CR c₁ t₁ k₁) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ z : Fin (2 ^ n), gateMatrix n (QGate.CR c₁ t₁ k₁) y z *
      gateMatrix n (QGate.CR c₂ t₂ k₂) z x =
      if y = x then crPhase c₁ t₁ k₁ x.1 * crPhase c₂ t₂ k₂ x.1 else 0 := by
    rw [Finset.sum_eq_single x]
    · simp [gateMatrix, gateEntry, Fin.ext_iff]
    · intro z _ hzx
      have hval : z.1 ≠ x.1 := fun h => hzx (Fin.ext h)
      simp [gateMatrix, gateEntry, hval]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have h2 : ∑ z : Fin (2 ^ n), gateMatrix n (QGate.CR c₂ t₂ k₂) y z *
      gateMatrix n (QGate.CR c₁ t₁ k₁) z x =
      if y = x then crPhase c₂ t₂ k₂ x.1 * crPhase c₁ t₁ k₁ x.1 else 0 := by
    rw [Finset.sum_eq_single x]
    · simp [gateMatrix, gateEntry, Fin.ext_iff]
    · intro z _ hzx
      have hval : z.1 ≠ x.1 := fun h => hzx (Fin.ext h)
      simp [gateMatrix, gateEntry, hval]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [h1, h2]
  split_ifs <;> ring

private theorem bit_eq_of_outside_eq (q r x y : ℕ) (hneq : r ≠ q)
    (hmod : x % 2 ^ q = y % 2 ^ q) (hdiv : x / 2 ^ (q + 1) = y / 2 ^ (q + 1)) :
    bit r x = bit r y := by
  unfold bit
  rcases lt_or_gt_of_ne hneq with hr | hr
  · have hpow : 2 ^ q = 2 ^ r * 2 ^ (q - r) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hmod_div (w : ℕ) : (w % 2 ^ q) / 2 ^ r % 2 = w / 2 ^ r % 2 := by
      have hm : w % 2 ^ q + 2 ^ q * (w / 2 ^ q) = w := Nat.mod_add_div w (2 ^ q)
      have hmul : 2 ^ q * (w / 2 ^ q) = 2 ^ r * (2 ^ (q - r) * (w / 2 ^ q)) := by
        rw [← Nat.mul_assoc, ← hpow]
      conv_rhs => rw [← hm, hmul]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos r)]
      have hd : 2 ∣ 2 ^ (q - r) * (w / 2 ^ q) :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
    rw [← hmod_div x, ← hmod_div y, hmod]
  · have hpow : 2 ^ r = 2 ^ (q + 1) * 2 ^ (r - (q + 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]

/-- A Hadamard commutes with any controlled phase on disjoint qubits. -/
theorem hadamard_comm_cr_of_ne (n q c t k : ℕ) (hc : q ≠ c) (ht : q ≠ t) :
    gateMatrix n (QGate.H q) * gateMatrix n (QGate.CR c t k) =
      gateMatrix n (QGate.CR c t k) * gateMatrix n (QGate.H q) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : (∑ z : Fin (2 ^ n), gateMatrix n (QGate.H q) y z *
      gateMatrix n (QGate.CR c t k) z x) = hAmp q x.1 y.1 * crPhase c t k x.1 := by
    rw [Finset.sum_eq_single x]
    · simp [gateMatrix, gateEntry]
    · intro z _ hzx
      have hval : z.1 ≠ x.1 := fun h => hzx (Fin.ext h)
      simp [gateMatrix, gateEntry, hval]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hR : (∑ z : Fin (2 ^ n), gateMatrix n (QGate.CR c t k) y z *
      gateMatrix n (QGate.H q) z x) = crPhase c t k y.1 * hAmp q x.1 y.1 := by
    rw [Finset.sum_eq_single y]
    · simp [gateMatrix, gateEntry]
    · intro z _ hzy
      have hval : y.1 ≠ z.1 := fun h => hzy (Fin.ext h.symm)
      simp [gateMatrix, gateEntry, hval]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  rw [hL, hR]
  unfold hAmp
  split_ifs with h
  · have hbc : bit c x.1 = bit c y.1 := bit_eq_of_outside_eq q c x.1 y.1 hc.symm h.1 h.2
    have hbt : bit t x.1 = bit t y.1 := bit_eq_of_outside_eq q t x.1 y.1 ht.symm h.1 h.2
    have hcr : crPhase c t k x.1 = crPhase c t k y.1 := by simp [crPhase, hbc, hbt]
    rw [hcr, mul_comm]
  · simp

private theorem bit_eq_ite_testBit (r w : ℕ) : bit r w = if w.testBit r then 1 else 0 := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hm : w / 2 ^ r % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases (w / 2 ^ r % 2) <;> simp

private theorem outside_eq_iff_testBit (q x y : ℕ) :
    x % 2 ^ q = y % 2 ^ q ∧ x / 2 ^ (q + 1) = y / 2 ^ (q + 1) ↔
      ∀ r, r ≠ q → x.testBit r = y.testBit r := by
  constructor
  · rintro ⟨hm, hd⟩ r hrq
    have hbe := bit_eq_of_outside_eq q r x y hrq hm hd
    rw [bit_eq_ite_testBit, bit_eq_ite_testBit] at hbe
    cases hx : x.testBit r <;> cases hy : y.testBit r <;> simp_all
  · intro hall
    constructor
    · refine Nat.eq_of_testBit_eq fun r => ?_
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hr : r < q
      · simp [hr, hall r (by omega)]
      · simp [hr]
    · refine Nat.eq_of_testBit_eq fun r => ?_
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      exact hall (r + (q + 1)) (by omega)

private def flipBit (q x : ℕ) : ℕ :=
  (x / 2 ^ (q + 1)) * 2 ^ (q + 1) + (1 - bit q x) * 2 ^ q + x % 2 ^ q

private theorem outside_eq_iff_flip (q x y : ℕ) :
    x % 2 ^ q = y % 2 ^ q ∧ x / 2 ^ (q + 1) = y / 2 ^ (q + 1) ↔
      y = flipBit q x ∨ y = x := by
  have hdecomp (w : ℕ) :
      w = (w / 2 ^ (q + 1)) * 2 ^ (q + 1) + bit q w * 2 ^ q + w % 2 ^ q := by
    have h1 : w / 2 ^ q = (w / 2 ^ (q + 1)) * 2 + bit q w := by
      unfold bit
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_comm _ 2, Nat.div_add_mod]
    have h2 : w = (w / 2 ^ q) * 2 ^ q + w % 2 ^ q := (Nat.div_add_mod' w _).symm
    rw [h1, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ'] at h2
    exact h2
  constructor
  · rintro ⟨hm, hd⟩
    rcases bit_eq_zero_or_one q x with hx | hx <;> rcases bit_eq_zero_or_one q y with hy | hy
    · exact Or.inr (by rw [hdecomp x, hdecomp y, hx, hy, hm, hd])
    · exact Or.inl (by unfold flipBit; rw [hdecomp y, hy, hx, hm, hd])
    · exact Or.inl (by unfold flipBit; rw [hdecomp y, hy, hx, hm, hd])
    · exact Or.inr (by rw [hdecomp x, hdecomp y, hx, hy, hm, hd])
  · rintro (rfl | rfl)
    · have hp : 0 < 2 ^ q := Nat.two_pow_pos q
      have hmodlt : x % 2 ^ q < 2 ^ q := Nat.mod_lt _ hp
      have hre : flipBit q x =
          x % 2 ^ q + ((x / 2 ^ (q + 1)) * 2 + (1 - bit q x)) * 2 ^ q := by
        unfold flipBit; rw [Nat.pow_succ]; ring
      constructor
      · rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmodlt]
      · have hre2 : flipBit q x =
            ((1 - bit q x) * 2 ^ q + x % 2 ^ q) + (x / 2 ^ (q + 1)) * 2 ^ (q + 1) := by
          unfold flipBit; ring
        have hlt2 : (1 - bit q x) * 2 ^ q + x % 2 ^ q < 2 ^ (q + 1) := by
          rw [Nat.pow_succ]
          rcases bit_eq_zero_or_one q x with hb | hb <;> simp [hb] <;> omega
        rw [hre2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (q + 1)),
          Nat.div_eq_of_lt hlt2, Nat.zero_add]
    · exact ⟨rfl, rfl⟩

private theorem flipBit_lt {n q x : ℕ} (hq : q < n) (hx : x < 2 ^ n) : flipBit q x < 2 ^ n := by
  have hp := Nat.two_pow_pos q
  have hpow : 2 ^ n = 2 ^ (q + 1) * 2 ^ (n - (q + 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdivlt : x / 2 ^ (q + 1) < 2 ^ (n - (q + 1)) := Nat.div_lt_of_lt_mul (hpow ▸ hx)
  have h1 : (x / 2 ^ (q + 1) + 1) * 2 ^ (q + 1) ≤ 2 ^ n := by
    rw [hpow, Nat.mul_comm (x / 2 ^ (q + 1) + 1)]
    exact Nat.mul_le_mul_left _ hdivlt
  rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ] at h1
  have hmod := Nat.mod_lt x hp
  unfold flipBit
  rw [Nat.pow_succ]
  rcases bit_eq_zero_or_one q x with hb | hb <;> simp [hb] <;> omega

private theorem bit_flipBit (q x : ℕ) : bit q (flipBit q x) = 1 - bit q x := by
  have hp := Nat.two_pow_pos q
  have hre : flipBit q x =
      x % 2 ^ q + ((x / 2 ^ (q + 1)) * 2 + (1 - bit q x)) * 2 ^ q := by
    unfold flipBit; rw [Nat.pow_succ]; ring
  unfold bit
  rw [hre, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add,
    Nat.mul_comm _ 2, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by have := bit_eq_zero_or_one q x; omega)

private theorem testBit_flipBit (q r x : ℕ) :
    (flipBit q x).testBit r = if r = q then !(x.testBit q) else x.testBit r := by
  have hout : (flipBit q x) % 2 ^ q = x % 2 ^ q ∧
      (flipBit q x) / 2 ^ (q + 1) = x / 2 ^ (q + 1) := by
    have h := (outside_eq_iff_flip q x (flipBit q x)).mpr (Or.inl rfl)
    exact ⟨h.1.symm, h.2.symm⟩
  by_cases hr : r = q
  · subst hr
    have hbf := bit_flipBit r x
    simp only [bit, Nat.testBit_eq_decide_div_mod_eq] at hbf ⊢
    cases hx : decide (x / 2 ^ r % 2 = 1) <;> cases hy : decide (flipBit r x / 2 ^ r % 2 = 1) <;>
      simp_all
  · simp only [hr, ↓reduceIte]
    exact (outside_eq_iff_testBit q (flipBit q x) x).mp hout r hr

private theorem hAmp_eq_flip_sum {n q : ℕ} (hq : q < n) (f : Fin (2 ^ n) → ℂ) (x : Fin (2 ^ n)) :
    (∑ z : Fin (2 ^ n), f z * hAmp q x.1 z.1) =
      amplitudeScale 2 *
        ((-1 : ℂ) ^ bit q x.1 * f x + f ⟨flipBit q x.1, flipBit_lt hq x.isLt⟩) := by
  let xf : Fin (2 ^ n) := ⟨flipBit q x.1, flipBit_lt hq x.isLt⟩
  have hne : xf ≠ x := by
    intro h
    have hbit := congrArg (fun u : Fin (2 ^ n) => bit q u.1) h
    have hbf := bit_flipBit q x.1
    dsimp [xf] at hbit
    rw [hbf] at hbit
    have := bit_eq_zero_or_one q x.1
    omega
  have hsum : (∑ z ∈ ({x, xf} : Finset (Fin (2 ^ n))), f z * hAmp q x.1 z.1) =
      ∑ z : Fin (2 ^ n), f z * hAmp q x.1 z.1 := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro z _ hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hout : ¬ (x.1 % 2 ^ q = z.1 % 2 ^ q ∧ x.1 / 2 ^ (q + 1) = z.1 / 2 ^ (q + 1)) := by
      rw [outside_eq_iff_flip]
      rintro (h1 | h2)
      · exact hz.2 (Fin.ext h1)
      · exact hz.1 (Fin.ext h2)
    simp [hAmp, hout]
  rw [← hsum, Finset.sum_pair hne.symm]
  have hx0 : hAmp q x.1 x.1 = amplitudeScale 2 * (-1 : ℂ) ^ bit q x.1 := by
    have hxsq : bit q x.1 * bit q x.1 = bit q x.1 := by
      rcases bit_eq_zero_or_one q x.1 with hx | hx <;> simp [hx]
    simp [hAmp, hxsq]
  have hxf : hAmp q x.1 xf.1 = amplitudeScale 2 := by
    have hout := (outside_eq_iff_flip q x.1 xf.1).mpr (Or.inl rfl)
    have hbf : bit q xf.1 = 1 - bit q x.1 := bit_flipBit q x.1
    have hpwr : bit q xf.1 * bit q x.1 = 0 := by
      rw [hbf]
      rcases bit_eq_zero_or_one q x.1 with hx | hx <;> simp [hx]
    simp [hAmp, hout, hpwr]
  rw [hx0, hxf]
  ring

/-- On qubits below `n`, any two Hadamards commute. -/
theorem hadamard_comm_hadamard (n q₁ q₂ : ℕ) (hq₁ : q₁ < n) (hq₂ : q₂ < n) :
    gateMatrix n (QGate.H q₁) * gateMatrix n (QGate.H q₂) =
      gateMatrix n (QGate.H q₂) * gateMatrix n (QGate.H q₁) := by
  by_cases heq : q₁ = q₂
  · subst heq; rfl
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : (∑ z : Fin (2 ^ n), gateMatrix n (QGate.H q₁) y z *
      gateMatrix n (QGate.H q₂) z x) =
      ∑ z : Fin (2 ^ n), hAmp q₁ z.1 y.1 * hAmp q₂ x.1 z.1 := rfl
  have hR : (∑ z : Fin (2 ^ n), gateMatrix n (QGate.H q₂) y z *
      gateMatrix n (QGate.H q₁) z x) =
      ∑ z : Fin (2 ^ n), hAmp q₂ z.1 y.1 * hAmp q₁ x.1 z.1 := rfl
  rw [hL, hR, hAmp_eq_flip_sum hq₂ (fun z => hAmp q₁ z.1 y.1) x,
    hAmp_eq_flip_sum hq₁ (fun z => hAmp q₂ z.1 y.1) x]
  have hbit_flip (qa qb w : ℕ) (hneq : qb ≠ qa) : bit qb (flipBit qa w) = bit qb w := by
    have hout := (outside_eq_iff_flip qa w (flipBit qa w)).mpr (Or.inl rfl)
    exact (bit_eq_of_outside_eq qa qb w (flipBit qa w) hneq hout.1 hout.2).symm
  have hAmp_iff (qa u v : ℕ) :
      (u % 2 ^ qa = v % 2 ^ qa ∧ u / 2 ^ (qa + 1) = v / 2 ^ (qa + 1)) ↔
        (∀ r, r ≠ qa → u.testBit r = v.testBit r) :=
    outside_eq_iff_testBit qa u v
  have hout12 : (∀ r, r ≠ q₁ → (flipBit q₂ x.1).testBit r = y.1.testBit r) ↔
      (∀ r, r ≠ q₁ ∧ r ≠ q₂ → x.1.testBit r = y.1.testBit r) ∧
        ((!(x.1.testBit q₂)) = y.1.testBit q₂) := by
    constructor
    · intro hall
      refine ⟨fun r ⟨hr1, hr2⟩ => ?_, ?_⟩
      · have h := hall r hr1
        simp only [testBit_flipBit, hr2, ↓reduceIte] at h
        exact h
      · have h := hall q₂ (Ne.symm heq)
        simp only [testBit_flipBit, ↓reduceIte] at h
        exact h
    · rintro ⟨hall, hq2⟩ r hr1
      rw [testBit_flipBit]
      split_ifs with hr2
      · subst hr2; exact hq2
      · exact hall r ⟨hr1, hr2⟩
  have hout21 : (∀ r, r ≠ q₂ → (flipBit q₁ x.1).testBit r = y.1.testBit r) ↔
      (∀ r, r ≠ q₁ ∧ r ≠ q₂ → x.1.testBit r = y.1.testBit r) ∧
        ((!(x.1.testBit q₁)) = y.1.testBit q₁) := by
    constructor
    · intro hall
      refine ⟨fun r ⟨hr1, hr2⟩ => ?_, ?_⟩
      · have h := hall r hr2
        simp only [testBit_flipBit, hr1, ↓reduceIte] at h
        exact h
      · have h := hall q₁ heq
        simp only [testBit_flipBit, ↓reduceIte] at h
        exact h
    · rintro ⟨hall, hq1⟩ r hr2
      rw [testBit_flipBit]
      split_ifs with hr1
      · subst hr1; exact hq1
      · exact hall r ⟨hr1, hr2⟩
  by_cases hxy : ∀ r, r ≠ q₁ ∧ r ≠ q₂ → x.1.testBit r = y.1.testBit r
  · have hq1 : (x.1 % 2 ^ q₁ = y.1 % 2 ^ q₁ ∧ x.1 / 2 ^ (q₁ + 1) = y.1 / 2 ^ (q₁ + 1)) ↔
        x.1.testBit q₂ = y.1.testBit q₂ := by
      rw [hAmp_iff]
      exact ⟨fun h => h q₂ (Ne.symm heq),
        fun h r hr => if hr2 : r = q₂ then hr2 ▸ h else hxy r ⟨hr, hr2⟩⟩
    have hq2 : (x.1 % 2 ^ q₂ = y.1 % 2 ^ q₂ ∧ x.1 / 2 ^ (q₂ + 1) = y.1 / 2 ^ (q₂ + 1)) ↔
        x.1.testBit q₁ = y.1.testBit q₁ := by
      rw [hAmp_iff]
      exact ⟨fun h => h q₁ heq,
        fun h r hr => if hr1 : r = q₁ then hr1 ▸ h else hxy r ⟨hr1, hr⟩⟩
    have hfq1 : (flipBit q₂ x.1 % 2 ^ q₁ = y.1 % 2 ^ q₁ ∧
        flipBit q₂ x.1 / 2 ^ (q₁ + 1) = y.1 / 2 ^ (q₁ + 1)) ↔
        ((!(x.1.testBit q₂)) = y.1.testBit q₂) := by
      rw [hAmp_iff, hout12]
      exact ⟨fun h => h.2, fun h => ⟨hxy, h⟩⟩
    have hfq2 : (flipBit q₁ x.1 % 2 ^ q₂ = y.1 % 2 ^ q₂ ∧
        flipBit q₁ x.1 / 2 ^ (q₂ + 1) = y.1 / 2 ^ (q₂ + 1)) ↔
        ((!(x.1.testBit q₁)) = y.1.testBit q₁) := by
      rw [hAmp_iff, hout21]
      exact ⟨fun h => h.2, fun h => ⟨hxy, h⟩⟩
    have hbf1 := hbit_flip q₂ q₁ x.1 heq
    have hbf2 := hbit_flip q₁ q₂ x.1 (Ne.symm heq)
    cases hx1 : x.1.testBit q₁ <;> cases hy1 : y.1.testBit q₁ <;>
      cases hx2 : x.1.testBit q₂ <;> cases hy2 : y.1.testBit q₂ <;>
      simp only [hAmp, hq1, hq2, hfq1, hfq2, hbf1, hbf2, bit_eq_ite_testBit, hx1, hy1, hx2, hy2,
        Bool.false_eq_true, ↓reduceIte] <;> norm_num
  · have hn1 : ¬ (x.1 % 2 ^ q₁ = y.1 % 2 ^ q₁ ∧ x.1 / 2 ^ (q₁ + 1) = y.1 / 2 ^ (q₁ + 1)) := by
      rw [hAmp_iff]; intro h; exact hxy fun r ⟨hr1, _⟩ => h r hr1
    have hn2 : ¬ (x.1 % 2 ^ q₂ = y.1 % 2 ^ q₂ ∧ x.1 / 2 ^ (q₂ + 1) = y.1 / 2 ^ (q₂ + 1)) := by
      rw [hAmp_iff]; intro h; exact hxy fun r ⟨_, hr2⟩ => h r hr2
    have hfn1 : ¬ (flipBit q₂ x.1 % 2 ^ q₁ = y.1 % 2 ^ q₁ ∧
        flipBit q₂ x.1 / 2 ^ (q₁ + 1) = y.1 / 2 ^ (q₁ + 1)) := by
      rw [hAmp_iff, hout12]; exact fun h => hxy h.1
    have hfn2 : ¬ (flipBit q₁ x.1 % 2 ^ q₂ = y.1 % 2 ^ q₂ ∧
        flipBit q₁ x.1 / 2 ^ (q₂ + 1) = y.1 / 2 ^ (q₂ + 1)) := by
      rw [hAmp_iff, hout21]; exact fun h => hxy h.1
    simp [hAmp, hn1, hn2, hfn1, hfn2]

/-- Ordered occurrence `a` before `b` inside a gate list. -/
def listPrecedes {α : Type*} (l : List α) (a b : α) : Prop :=
  ∃ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j ∧ l[i] = a ∧ l[j] = b

theorem listPrecedes_map {α β : Type*} (f : α → β) {l : List α} {a b : α}
    (h : listPrecedes l a b) : listPrecedes (l.map f) (f a) (f b) := by
  rcases h with ⟨i, j, hi, hj, hij, ha, hb⟩
  refine ⟨i, j, by simpa using hi, by simpa using hj, hij, ?_, ?_⟩ <;>
    simp [ha, hb]

theorem listPrecedes_map_iff {α β : Type*} (f : α → β) (hf : Function.Injective f)
    {l : List α} {a b : α} : listPrecedes (l.map f) (f a) (f b) ↔ listPrecedes l a b := by
  constructor
  · rintro ⟨i, j, hi, hj, hij, ha, hb⟩
    rw [List.length_map] at hi hj
    refine ⟨i, j, hi, hj, hij, ?_, ?_⟩
    · rw [List.getElem_map] at ha; exact hf ha
    · rw [List.getElem_map] at hb; exact hf hb
  · exact listPrecedes_map f

theorem listPrecedes_reverse {α : Type*} {l : List α} {a b : α}
    (h : listPrecedes l a b) : listPrecedes l.reverse b a := by
  rcases h with ⟨i, j, hi, hj, hij, ha, hb⟩
  refine ⟨l.length - 1 - j, l.length - 1 - i, ?_, ?_, by omega, ?_, ?_⟩
  · rw [List.length_reverse]; omega
  · rw [List.length_reverse]; omega
  · rw [List.getElem_reverse]; convert hb using 2; omega
  · rw [List.getElem_reverse]; convert ha using 2; omega

theorem listPrecedes_reverse_iff {α : Type*} {l : List α} {a b : α} :
    listPrecedes l.reverse b a ↔ listPrecedes l a b :=
  ⟨fun h => by simpa [List.reverse_reverse] using listPrecedes_reverse h, listPrecedes_reverse⟩

theorem listPrecedes_append_split {α : Type*} (p q : List α) (a b : α)
    (ha : a ∈ p) (hb : b ∈ q) : listPrecedes (p ++ q) a b := by
  rcases List.getElem_of_mem ha with ⟨i, hi, hai⟩
  rcases List.getElem_of_mem hb with ⟨j, hj, hbj⟩
  refine ⟨i, p.length + j, by rw [List.length_append]; omega,
    by rw [List.length_append]; omega, by omega, ?_, ?_⟩
  · rw [List.getElem_append_left hi, hai]
  · simp only [List.getElem_append_right (Nat.le_add_right p.length j),
      Nat.add_sub_cancel_left]; exact hbj

theorem listPrecedes_append_left {α : Type*} (p q : List α) (a b : α)
    (h : listPrecedes p a b) : listPrecedes (p ++ q) a b := by
  rcases h with ⟨i, j, hi, hj, hij, ha, hb⟩
  refine ⟨i, j, by rw [List.length_append]; omega,
    by rw [List.length_append]; omega, hij, ?_, ?_⟩
  · rw [List.getElem_append_left hi, ha]
  · rw [List.getElem_append_left hj, hb]

theorem listPrecedes_append_right {α : Type*} (p q : List α) (a b : α)
    (h : listPrecedes q a b) : listPrecedes (p ++ q) a b := by
  rcases h with ⟨i, j, hi, hj, hij, ha, hb⟩
  refine ⟨p.length + i, p.length + j, by rw [List.length_append]; omega,
    by rw [List.length_append]; omega, by omega, ?_, ?_⟩
  · simp only [List.getElem_append_right (Nat.le_add_right p.length i),
      Nat.add_sub_cancel_left]; exact ha
  · simp only [List.getElem_append_right (Nat.le_add_right p.length j),
      Nat.add_sub_cancel_left]; exact hb

theorem listPrecedes_append_left_of_not_right {α : Type*} {p q : List α} {a b : α}
    (hb : b ∉ q) (h : listPrecedes (p ++ q) a b) : listPrecedes p a b := by
  rcases h with ⟨i, j, hi, hj, hij, ha, hbj⟩
  by_cases hjp : j < p.length
  · refine ⟨i, j, by omega, hjp, hij, ?_, ?_⟩
    · rwa [List.getElem_append_left (by omega)] at ha
    · rwa [List.getElem_append_left hjp] at hbj
  · have hjlt : j - p.length < q.length := by rw [List.length_append] at hj; omega
    have hq : b ∈ q := by
      have : q[j - p.length] = b := by rwa [List.getElem_append_right (by omega)] at hbj
      exact this ▸ List.getElem_mem hjlt
    exact absurd hq hb

theorem listPrecedes_append_right_of_not_left {α : Type*} {p q : List α} {a b : α}
    (ha : a ∉ p) (h : listPrecedes (p ++ q) a b) : listPrecedes q a b := by
  rcases h with ⟨i, j, hi, hj, hij, hai, hbj⟩
  by_cases hip : i < p.length
  · have hm : p[i] = a := by rwa [List.getElem_append_left hip] at hai
    exact absurd (hm ▸ List.getElem_mem hip) ha
  · refine ⟨i - p.length, j - p.length, ?_, ?_, by omega, ?_, ?_⟩
    · rw [List.length_append] at hi; omega
    · rw [List.length_append] at hj; omega
    · rwa [List.getElem_append_right (by omega)] at hai
    · rwa [List.getElem_append_right (by omega)] at hbj

theorem listPrecedes_mem {α : Type*} {l : List α} {a b : α}
    (h : listPrecedes l a b) : a ∈ l ∧ b ∈ l := by
  rcases h with ⟨i, j, hi, hj, _, ha, hb⟩
  exact ⟨ha ▸ List.getElem_mem hi, hb ▸ List.getElem_mem hj⟩

theorem qftGates_no_cr_before_h (n c t k : ℕ) :
    ¬ listPrecedes (qftGates n) (QGate.CR c t k) (QGate.H c) := by
  induction n with
  | zero =>
    rintro ⟨i, _, hi, _⟩
    simp [qftGates] at hi
  | succ m ih =>
    intro hprec
    have hsplit : qftGates (m + 1) = ([QGate.H m] ++ phasePrefix m m) ++ qftGates m := rfl
    rw [hsplit] at hprec
    rcases Nat.lt_trichotomy c m with hlt | rfl | hgt
    · have hnot : QGate.CR c t k ∉ [QGate.H m] ++ phasePrefix m m := by
        intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · simp at h1
        · rcases phasePrefix_cr m m _ h2 with ⟨_, _, _, _⟩
          simp only [phasePrefix, List.mem_map] at h2
          rcases h2 with ⟨_, _, hj⟩
          have : c = m := by cases hj; rfl
          omega
      exact ih (listPrecedes_append_right_of_not_left hnot hprec)
    · have hb : QGate.H c ∉ qftGates c := by
        intro hm
        have hbel := qftGates_below c _ hm
        rw [QGate.below] at hbel
        omega
      have hl := listPrecedes_append_left_of_not_right hb hprec
      rcases hl with ⟨i, j, _, hj, hij, hcr, hh⟩
      have hj0 : 0 < j := by omega
      have hjlt : j - 1 < (phasePrefix c c).length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      have hp : (phasePrefix c c)[j - 1] = QGate.H c := by
        have := hh
        rw [List.getElem_append_right (by simp; omega)] at this
        simpa using this
      rcases phasePrefix_cr c c _ (hp ▸ List.getElem_mem hjlt) with ⟨_, _, _, hEq⟩
      cases hEq
    · have hb := (listPrecedes_mem hprec).2
      rw [← hsplit] at hb
      have hbel := qftGates_below (m + 1) _ hb
      rw [QGate.below] at hbel
      omega

theorem qftGates_no_h_target_before_cr (n c t k : ℕ) (htc : t < c) :
    ¬ listPrecedes (qftGates n) (QGate.H t) (QGate.CR c t k) := by
  induction n with
  | zero =>
    rintro ⟨i, _, hi, _⟩
    simp [qftGates] at hi
  | succ m ih =>
    intro hprec
    have hsplit : qftGates (m + 1) = ([QGate.H m] ++ phasePrefix m m) ++ qftGates m := rfl
    rw [hsplit] at hprec
    rcases Nat.lt_trichotomy c m with hlt | rfl | hgt
    · have hnot : QGate.H t ∉ [QGate.H m] ++ phasePrefix m m := by
        intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · simp only [List.mem_singleton] at h1
          have : t = m := by cases h1; rfl
          omega
        · rcases phasePrefix_cr m m _ h2 with ⟨_, _, _, hEq⟩
          cases hEq
      exact ih (listPrecedes_append_right_of_not_left hnot hprec)
    · have hb : QGate.CR c t k ∉ qftGates c := by
        intro hm
        have hbel := qftGates_below c _ hm
        rw [QGate.below] at hbel
        omega
      have hl := listPrecedes_append_left_of_not_right hb hprec
      have ha := (listPrecedes_mem hl).1
      rcases List.mem_append.mp ha with h1 | h2
      · simp only [List.mem_singleton] at h1
        have : t = c := by cases h1; rfl
        omega
      · rcases phasePrefix_cr c c _ h2 with ⟨_, _, _, hEq⟩
        cases hEq
    · have hb := (listPrecedes_mem hprec).2
      rw [← hsplit] at hb
      have hbel := qftGates_below (m + 1) _ hb
      rw [QGate.below] at hbel
      omega

theorem mem_narrowFilter_forward {n : ℕ} {s : ℚ} {g : QGate}
    (hm : FilterStep.forward g ∈ narrowFilter n s) : g ∈ qftGates n := by
  simp only [narrowFilter, List.mem_append, List.mem_map] at hm
  rcases hm with (⟨_, ha, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h; exact ha

theorem mem_narrowFilter_phase {n q : ℕ} {s s' : ℚ}
    (hm : FilterStep.phase q s' ∈ narrowFilter n s) : q < n ∧ s' = s := by
  simp only [narrowFilter, List.mem_append, List.mem_map, List.mem_range] at hm
  rcases hm with (⟨_, _, h⟩ | ⟨j, hj, h⟩) | ⟨_, _, h⟩
  · cases h
  · cases h; exact ⟨hj, rfl⟩
  · cases h

theorem mem_narrowFilter_adjoint {n : ℕ} {s : ℚ} {g : QGate}
    (hm : FilterStep.adjoint g ∈ narrowFilter n s) : g ∈ qftGates n := by
  simp only [narrowFilter, List.mem_append, List.mem_map] at hm
  rcases hm with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, ha, h⟩ <;> cases h
  exact List.mem_reverse.mp ha

end

end BotgeLean
