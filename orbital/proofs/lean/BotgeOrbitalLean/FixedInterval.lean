/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Verified fixed-point interval arithmetic

Scaled integer intervals at resolution `2⁻⁸⁰` for kernel-checked (`decide +kernel`)
enclosures of square roots, cube roots, reciprocals, and scenario energy bounds.
-/

namespace BotgeOrbitalLean

@[expose] public section

/-- Bit precision of the fixed-point scale `2 ^ scaleExp`. -/
def scaleExp : ℕ := 80

/-- Fixed-point scale denominator `2 ^ 80`. -/
def scaleNat : ℕ := 2 ^ scaleExp

/-- Fixed-point scale as an integer. -/
def scaleInt : ℤ := (scaleNat : ℤ)

/-- Fixed-point scale as a real number. -/
noncomputable def scaleR : ℝ := (scaleNat : ℝ)

theorem scaleNat_pos : 0 < scaleNat := Nat.two_pow_pos scaleExp

theorem scaleInt_pos : 0 < scaleInt := Int.natCast_pos.mpr scaleNat_pos

theorem scaleR_pos : 0 < scaleR := Nat.cast_pos.mpr scaleNat_pos

theorem scaleInt_cast_real : (scaleInt : ℝ) = scaleR := rfl

/-- Closed fixed-point interval `[lo / 2^80, hi / 2^80]`. -/
structure Fiv where
  /-- Scaled lower endpoint. -/
  lo : ℤ
  /-- Scaled upper endpoint. -/
  hi : ℤ
  deriving DecidableEq, Inhabited

/-- Interval membership semantics: `lo / 2^80 ≤ x ≤ hi / 2^80`. -/
def Fiv.contains (iv : Fiv) (x : ℝ) : Prop :=
  (iv.lo : ℝ) / scaleR ≤ x ∧ x ≤ (iv.hi : ℝ) / scaleR

theorem Fiv.contains_iff_mul (iv : Fiv) (x : ℝ) :
    iv.contains x ↔ (iv.lo : ℝ) ≤ x * scaleR ∧ x * scaleR ≤ (iv.hi : ℝ) := by
  unfold Fiv.contains
  rw [div_le_iff₀ scaleR_pos, le_div_iff₀ scaleR_pos]

/-- Floor integer division `⌊a / b⌋`. -/
@[inline] def fdiv (a b : ℤ) : ℤ := a / b

/-- Ceiling integer division `⌈a / b⌉`. -/
@[inline] def cdiv (a b : ℤ) : ℤ := -((-a) / b)

theorem fdiv_mul_le_real (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (fdiv a b : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  have h : fdiv a b * b ≤ a := Int.ediv_mul_le a (ne_of_gt hb)
  exact_mod_cast h

theorem real_le_cdiv_mul (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) ≤ (cdiv a b : ℝ) * (b : ℝ) := by
  have h : (-a) / b * b ≤ -a := Int.ediv_mul_le (-a) (ne_of_gt hb)
  have h' : a ≤ (-((-a) / b)) * b := by linarith
  exact_mod_cast h'

theorem fdiv_le_div_real (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (fdiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbr]
  exact fdiv_mul_le_real a hb

theorem div_le_cdiv_real (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbr]
  exact real_le_cdiv_mul a hb

/-- Zero interval `[0, 0]`. -/
def Fiv.zero : Fiv := ⟨0, 0⟩

theorem Fiv.zero_contains : Fiv.zero.contains 0 := by
  simp [Fiv.contains, Fiv.zero]

/-- Exact point interval `[m / 2^80, m / 2^80]`. -/
def Fiv.point (m : ℤ) : Fiv := ⟨m, m⟩

theorem Fiv.point_contains (m : ℤ) : (Fiv.point m).contains ((m : ℝ) / scaleR) := by
  simp [Fiv.contains, Fiv.point]

/-- Outward-rounded enclosure of the rational `p / q` (`q > 0`). -/
def Fiv.ofRat (p : ℤ) (q : ℕ) : Fiv :=
  let num := p * scaleInt
  let qi : ℤ := (q : ℤ)
  ⟨fdiv num qi, cdiv num qi⟩

theorem Fiv.ofRat_sound (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (Fiv.ofRat p q).contains ((p : ℝ) / (q : ℝ)) := by
  rw [Fiv.contains_iff_mul]
  have hqi : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hmul : ((p : ℝ) / (q : ℝ)) * scaleR = ((p * scaleInt : ℤ) : ℝ) / ((q : ℤ) : ℝ) := by
    push_cast [scaleInt_cast_real]
    ring
  rw [hmul]
  exact ⟨fdiv_le_div_real (p * scaleInt) hqi, div_le_cdiv_real (p * scaleInt) hqi⟩

/-- Integer square-root enclosure predicate for `lo / 2^80 ≤ √(p / q) ≤ hi / 2^80`. -/
def sqrtRatOk (lo hi : ℤ) (p q : ℕ) : Prop :=
  0 ≤ lo ∧ lo ≤ hi ∧ 0 < q ∧
    lo * lo * (q : ℤ) ≤ (p : ℤ) * scaleInt * scaleInt ∧
    (p : ℤ) * scaleInt * scaleInt ≤ hi * hi * (q : ℤ)

/-- Soundness of integer square-root enclosure checks over `ℝ`. -/
theorem sqrtRatOk_sound {lo hi : ℤ} {p q : ℕ} (h : sqrtRatOk lo hi p q) :
    (lo : ℝ) / scaleR ≤ Real.sqrt ((p : ℝ) / (q : ℝ)) ∧
      Real.sqrt ((p : ℝ) / (q : ℝ)) ≤ (hi : ℝ) / scaleR := by
  rcases h with ⟨hlo0, hlohi, hq, hlo, hhi⟩
  have hS : 0 < scaleR := scaleR_pos
  have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) := le_trans hloR (by exact_mod_cast hlohi)
  have hloCast : (lo : ℝ) ^ 2 * (q : ℝ) ≤ (p : ℝ) * scaleR ^ 2 := by
    have : ((lo * lo * (q : ℤ) : ℤ) : ℝ) ≤ (((p : ℤ) * scaleInt * scaleInt : ℤ) : ℝ) := by
      exact_mod_cast hlo
    push_cast [scaleInt_cast_real] at this
    linarith
  have hhiCast : (p : ℝ) * scaleR ^ 2 ≤ (hi : ℝ) ^ 2 * (q : ℝ) := by
    have : (((p : ℤ) * scaleInt * scaleInt : ℤ) : ℝ) ≤ ((hi * hi * (q : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hhi
    push_cast [scaleInt_cast_real] at this
    linarith
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (by positivity) hqr]
    linarith
  · apply Real.sqrt_le_iff.mpr
    refine ⟨div_nonneg hhiR (le_of_lt hS), ?_⟩
    rw [div_pow, div_le_div_iff₀ hqr (by positivity)]
    linarith

/-- Integer cube-root enclosure predicate for `lo / 2^80 ≤ 2^(1/3) ≤ hi / 2^80`. -/
def cbrtTwoOk (lo hi : ℤ) : Prop :=
  0 ≤ lo ∧ lo ≤ hi ∧
    lo ^ 3 ≤ 2 * scaleInt ^ 3 ∧
    2 * scaleInt ^ 3 ≤ hi ^ 3

/-- Soundness of integer cube-root enclosure for any real `c ≥ 0` with `c ^ 3 = 2`. -/
theorem cbrtTwoOk_sound {lo hi : ℤ} {c : ℝ} (hc0 : 0 ≤ c) (hc3 : c ^ 3 = 2)
    (h : cbrtTwoOk lo hi) :
    (lo : ℝ) / scaleR ≤ c ∧ c ≤ (hi : ℝ) / scaleR := by
  rcases h with ⟨hlo0, hlohi, hlo, hhi⟩
  have hS : 0 < scaleR := scaleR_pos
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) := le_trans hloR (by exact_mod_cast hlohi)
  have hloDiv : ((lo : ℝ) / scaleR) ^ 3 ≤ c ^ 3 := by
    rw [hc3, div_pow, div_le_iff₀ (by positivity)]
    have : ((lo ^ 3 : ℤ) : ℝ) ≤ ((2 * scaleInt ^ 3 : ℤ) : ℝ) := by exact_mod_cast hlo
    push_cast [scaleInt_cast_real] at this
    linarith
  have hhiDiv : c ^ 3 ≤ ((hi : ℝ) / scaleR) ^ 3 := by
    rw [hc3, div_pow, le_div_iff₀ (by positivity)]
    have : ((2 * scaleInt ^ 3 : ℤ) : ℝ) ≤ ((hi ^ 3 : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [scaleInt_cast_real] at this
    linarith
  have hmono : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 3 ≤ b ^ 3 → a ≤ b := by
    intro a b ha hb hab
    by_contra hlt
    push Not at hlt
    have h1 : b ^ 2 < a ^ 2 := by nlinarith
    have h2 : b ^ 3 < a ^ 3 := by nlinarith
    linarith
  exact ⟨hmono _ _ (div_nonneg hloR (le_of_lt hS)) hc0 hloDiv,
    hmono _ _ hc0 (div_nonneg hhiR (le_of_lt hS)) hhiDiv⟩

/-- Reciprocal square-root enclosure: from `lo ≤ √r2 ≤ hi` with `lo > 0`, deduce
`1 / hi ≤ 1 / √r2 ≤ 1 / lo`. -/
theorem inv_sqrt_bounds {lo hi r2 : ℝ} (hlo : 0 < lo) (hle : lo ≤ Real.sqrt r2)
    (hge : Real.sqrt r2 ≤ hi) :
    1 / hi ≤ 1 / Real.sqrt r2 ∧ 1 / Real.sqrt r2 ≤ 1 / lo := by
  have hs : 0 < Real.sqrt r2 := lt_of_lt_of_le hlo hle
  have hhi : 0 < hi := lt_of_lt_of_le hs hge
  exact ⟨one_div_le_one_div_of_le hs hge, one_div_le_one_div_of_le hlo hle⟩

/-- Interval addition soundness. -/
def Fiv.add (a b : Fiv) : Fiv := ⟨a.lo + b.lo, a.hi + b.hi⟩

theorem Fiv.add_sound {a b : Fiv} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    (a.add b).contains (x + y) := by
  unfold Fiv.contains Fiv.add at *
  push_cast
  have h1 : (a.lo : ℝ) / scaleR + (b.lo : ℝ) / scaleR =
      ((a.lo : ℝ) + (b.lo : ℝ)) / scaleR := by ring
  have h2 : (a.hi : ℝ) / scaleR + (b.hi : ℝ) / scaleR =
      ((a.hi : ℝ) + (b.hi : ℝ)) / scaleR := by ring
  exact ⟨by linarith, by linarith⟩

/-- Interval negation soundness. -/
def Fiv.neg (a : Fiv) : Fiv := ⟨-a.hi, -a.lo⟩

theorem Fiv.neg_sound {a : Fiv} {x : ℝ} (hx : a.contains x) :
    a.neg.contains (-x) := by
  unfold Fiv.contains Fiv.neg at *
  push_cast
  have h1 : (-(a.hi : ℝ)) / scaleR = -((a.hi : ℝ) / scaleR) := by ring
  have h2 : (-(a.lo : ℝ)) / scaleR = -((a.lo : ℝ) / scaleR) := by ring
  exact ⟨by linarith, by linarith⟩

end

end BotgeOrbitalLean
