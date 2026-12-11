/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

/-!
# Verified fixed-point interval arithmetic

Scaled integer intervals at resolution `2⁻⁸⁰` for kernel-checked (`decide +kernel`)
enclosures of `π`, `log`, `exp`, `sinh`, and `sqrt`. Arithmetic runs directly on
`Int`/`Nat` GMP primitives without rational `gcd` reduction.
-/

namespace BotgeAnalysisLean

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
  have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hmul : ((p : ℝ) / (q : ℝ)) * scaleR = ((p * scaleInt : ℤ) : ℝ) / ((q : ℤ) : ℝ) := by
    push_cast [scaleInt_cast_real]
    ring
  rw [hmul]
  exact ⟨fdiv_le_div_real (p * scaleInt) hqi, div_le_cdiv_real (p * scaleInt) hqi⟩

/-- Exact enclosure of a natural number. -/
def Fiv.ofNat (n : ℕ) : Fiv := ⟨(n : ℤ) * scaleInt, (n : ℤ) * scaleInt⟩

theorem Fiv.ofNat_sound (n : ℕ) : (Fiv.ofNat n).contains (n : ℝ) := by
  rw [Fiv.contains_iff_mul, Fiv.ofNat]
  push_cast [scaleInt_cast_real]
  exact ⟨le_rfl, le_rfl⟩

/-- Exact enclosure of an integer. -/
def Fiv.ofInt (k : ℤ) : Fiv := ⟨k * scaleInt, k * scaleInt⟩

theorem Fiv.ofInt_sound (k : ℤ) : (Fiv.ofInt k).contains (k : ℝ) := by
  rw [Fiv.contains_iff_mul, Fiv.ofInt]
  push_cast [scaleInt_cast_real]
  exact ⟨le_rfl, le_rfl⟩

/-- Interval addition. -/
def Fiv.add (a b : Fiv) : Fiv := ⟨a.lo + b.lo, a.hi + b.hi⟩

theorem Fiv.add_sound {a b : Fiv} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    (a.add b).contains (x + y) := by
  rw [Fiv.contains_iff_mul] at hx hy ⊢
  simp only [Fiv.add, Int.cast_add, add_mul]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- Interval subtraction. -/
def Fiv.sub (a b : Fiv) : Fiv := ⟨a.lo - b.hi, a.hi - b.lo⟩

theorem Fiv.sub_sound {a b : Fiv} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    (a.sub b).contains (x - y) := by
  rw [Fiv.contains_iff_mul] at hx hy ⊢
  simp only [Fiv.sub, Int.cast_sub, sub_mul]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

/-- Interval negation. -/
def Fiv.neg (a : Fiv) : Fiv := ⟨-a.hi, -a.lo⟩

theorem Fiv.neg_sound {a : Fiv} {x : ℝ} (hx : a.contains x) :
    a.neg.contains (-x) := by
  rw [Fiv.contains_iff_mul] at hx ⊢
  simp only [Fiv.neg, Int.cast_neg, neg_mul]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private theorem mul_mem_corners {x y al ah bl bh : ℝ}
    (hx : al ≤ x ∧ x ≤ ah) (hy : bl ≤ y ∧ y ≤ bh) :
    min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) ≤ x * y ∧
      x * y ≤ max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) := by
  have hx_bound : min (al * y) (ah * y) ≤ x * y ∧ x * y ≤ max (al * y) (ah * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hy0),
        le_trans (mul_le_mul_of_nonneg_right hx.2 hy0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hy0),
        le_trans (mul_le_mul_of_nonpos_right hx.1 hy0) (le_max_left _ _)⟩
  have h_al : min (al * bl) (al * bh) ≤ al * y ∧ al * y ≤ max (al * bl) (al * bh) := by
    rcases le_total 0 al with ha0 | ha0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 ha0),
        le_trans (mul_le_mul_of_nonneg_left hy.2 ha0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 ha0),
        le_trans (mul_le_mul_of_nonpos_left hy.1 ha0) (le_max_left _ _)⟩
  have h_ah : min (ah * bl) (ah * bh) ≤ ah * y ∧ ah * y ≤ max (ah * bl) (ah * bh) := by
    rcases le_total 0 ah with ha0 | ha0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 ha0),
        le_trans (mul_le_mul_of_nonneg_left hy.2 ha0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 ha0),
        le_trans (mul_le_mul_of_nonpos_left hy.1 ha0) (le_max_left _ _)⟩
  constructor
  · exact le_trans (le_min (le_trans (min_le_left _ _) h_al.1)
      (le_trans (min_le_right _ _) h_ah.1)) hx_bound.1
  · exact le_trans hx_bound.2 (max_le (le_trans h_al.2 (le_max_left _ _))
      (le_trans h_ah.2 (le_max_right _ _)))

/-- Interval multiplication. -/
def Fiv.mul (a b : Fiv) : Fiv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let pmin := min (min p1 p2) (min p3 p4)
  let pmax := max (max p1 p2) (max p3 p4)
  ⟨fdiv pmin scaleInt, cdiv pmax scaleInt⟩

theorem Fiv.mul_sound {a b : Fiv} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    (a.mul b).contains (x * y) := by
  rw [Fiv.contains_iff_mul] at hx hy ⊢
  have hbox := mul_mem_corners hx hy
  have hlo : ((min (min (a.lo * b.lo) (a.lo * b.hi))
        (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) ≤ x * scaleR * (y * scaleR) := by
    push_cast
    exact hbox.1
  have hhi : x * scaleR * (y * scaleR) ≤
      ((max (max (a.lo * b.lo) (a.lo * b.hi))
        (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) := by
    push_cast
    exact hbox.2
  have hprod : x * y * scaleR = (x * scaleR * (y * scaleR)) / scaleR := by
    field_simp [scaleR_pos.ne']
  rw [hprod]
  refine ⟨le_trans (fdiv_le_div_real _ scaleInt_pos) ?_,
    le_trans ?_ (div_le_cdiv_real _ scaleInt_pos)⟩
  · exact div_le_div_of_nonneg_right hlo scaleR_pos.le
  · exact div_le_div_of_nonneg_right hhi scaleR_pos.le

/-- Interval squaring. -/
def Fiv.sq (a : Fiv) : Fiv :=
  if 0 ≤ a.lo then
    ⟨fdiv (a.lo * a.lo) scaleInt, cdiv (a.hi * a.hi) scaleInt⟩
  else if a.hi ≤ 0 then
    ⟨fdiv (a.hi * a.hi) scaleInt, cdiv (a.lo * a.lo) scaleInt⟩
  else
    let m := max (-a.lo) a.hi
    ⟨0, cdiv (m * m) scaleInt⟩

theorem Fiv.sq_sound {a : Fiv} {x : ℝ} (hx : a.contains x) :
    a.sq.contains (x ^ 2) := by
  rw [Fiv.contains_iff_mul] at hx ⊢
  have hprod : x ^ 2 * scaleR = ((x * scaleR) * (x * scaleR)) / scaleR := by
    field_simp [scaleR_pos.ne']
  rw [hprod]
  unfold Fiv.sq
  split_ifs with h1 h2
  · have hal : (0 : ℝ) ≤ a.lo := by exact_mod_cast h1
    have hx0 : 0 ≤ x * scaleR := le_trans hal hx.1
    have hsq1 : ((a.lo * a.lo : ℤ) : ℝ) ≤ (x * scaleR) * (x * scaleR) := by
      push_cast
      exact mul_le_mul hx.1 hx.1 hal hx0
    have hsq2 : (x * scaleR) * (x * scaleR) ≤ ((a.hi * a.hi : ℤ) : ℝ) := by
      push_cast
      exact mul_le_mul hx.2 hx.2 hx0 (le_trans hx0 hx.2)
    refine ⟨le_trans (fdiv_le_div_real _ scaleInt_pos) ?_,
      le_trans ?_ (div_le_cdiv_real _ scaleInt_pos)⟩
    · exact div_le_div_of_nonneg_right hsq1 scaleR_pos.le
    · exact div_le_div_of_nonneg_right hsq2 scaleR_pos.le
  · have hah : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    have hx0 : x * scaleR ≤ 0 := le_trans hx.2 hah
    have hsq1 : ((a.hi * a.hi : ℤ) : ℝ) ≤ (x * scaleR) * (x * scaleR) := by
      push_cast
      have : -(a.hi : ℝ) ≤ -(x * scaleR) := neg_le_neg hx.2
      have hmul := mul_le_mul this this (neg_nonneg.mpr hah) (neg_nonneg.mpr hx0)
      linarith
    have hsq2 : (x * scaleR) * (x * scaleR) ≤ ((a.lo * a.lo : ℤ) : ℝ) := by
      push_cast
      have : -(x * scaleR) ≤ -(a.lo : ℝ) := neg_le_neg hx.1
      have hmul := mul_le_mul this this (neg_nonneg.mpr hx0) (neg_nonneg.mpr (le_trans hx.1 hx0))
      linarith
    refine ⟨le_trans (fdiv_le_div_real _ scaleInt_pos) ?_,
      le_trans ?_ (div_le_cdiv_real _ scaleInt_pos)⟩
    · exact div_le_div_of_nonneg_right hsq1 scaleR_pos.le
    · exact div_le_div_of_nonneg_right hsq2 scaleR_pos.le
  · set m := max (-a.lo) a.hi
    have hm : |x * scaleR| ≤ (m : ℝ) := by
      rw [abs_le]
      have hml : -(m : ℝ) ≤ (a.lo : ℝ) := by
        have hle : -a.lo ≤ m := le_max_left _ _
        have : -(a.lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
        linarith
      have hmh : (a.hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right (-a.lo) a.hi)
      exact ⟨le_trans hml hx.1, le_trans hx.2 hmh⟩
    have hsq2 : (x * scaleR) * (x * scaleR) ≤ ((m * m : ℤ) : ℝ) := by
      push_cast
      have hpow : (x * scaleR) * (x * scaleR) = |x * scaleR| * |x * scaleR| := by
        rw [← pow_two, ← pow_two, sq_abs]
      rw [hpow]
      exact mul_le_mul hm hm (abs_nonneg _) (le_trans (abs_nonneg _) hm)
    refine ⟨?_, le_trans ?_ (div_le_cdiv_real _ scaleInt_pos)⟩
    · simp only [Int.cast_zero]
      exact div_nonneg (mul_self_nonneg _) scaleR_pos.le
    · exact div_le_div_of_nonneg_right hsq2 scaleR_pos.le

/-- Interval division by a strictly positive divisor interval. -/
def Fiv.div (a b : Fiv) : Fiv :=
  if 0 < b.lo then
    let n1 := a.lo * scaleInt
    let n2 := a.hi * scaleInt
    ⟨min (fdiv n1 b.lo) (fdiv n1 b.hi), max (cdiv n2 b.lo) (cdiv n2 b.hi)⟩
  else Fiv.zero

theorem Fiv.div_sound {a b : Fiv} {x y : ℝ} (hx : a.contains x) (hy : b.contains y)
    (hb : 0 < b.lo) : (a.div b).contains (x / y) := by
  rw [Fiv.contains_iff_mul] at hx hy ⊢
  have hblo : (0 : ℝ) < (b.lo : ℝ) := Int.cast_pos.mpr hb
  have hyS : (0 : ℝ) < y * scaleR := lt_of_lt_of_le hblo hy.1
  have hbhi : (0 : ℤ) < b.hi := lt_of_lt_of_le hb (by
    have h : (b.lo : ℝ) ≤ b.hi := le_trans hy.1 hy.2
    exact_mod_cast h)
  have hquot : (x / y) * scaleR = (x * scaleR * scaleR) / (y * scaleR) := by
    field_simp [scaleR_pos.ne', (show y ≠ 0 from by
      intro hy0; rw [hy0, zero_mul] at hyS; exact lt_irrefl _ hyS)]
  have hdiv_lo : min (((a.lo * scaleInt : ℤ) : ℝ) / (b.lo : ℝ))
      (((a.lo * scaleInt : ℤ) : ℝ) / (b.hi : ℝ)) ≤ (x * scaleR * scaleR) / (y * scaleR) := by
    have hnum : ((a.lo * scaleInt : ℤ) : ℝ) / (y * scaleR) ≤
        (x * scaleR * scaleR) / (y * scaleR) := by
      apply div_le_div_of_nonneg_right _ hyS.le
      push_cast [scaleInt_cast_real]
      exact mul_le_mul_of_nonneg_right hx.1 scaleR_pos.le
    refine le_trans ?_ hnum
    rcases le_total 0 a.lo with ha0 | ha0
    · refine le_trans (min_le_right _ _) ?_
      have har : (0 : ℝ) ≤ ((a.lo * scaleInt : ℤ) : ℝ) := by
        push_cast [scaleInt_cast_real]
        have haR : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha0
        exact mul_nonneg haR scaleR_pos.le
      exact div_le_div_of_nonneg_left har hyS hy.2
    · refine le_trans (min_le_left _ _) ?_
      have har : ((a.lo * scaleInt : ℤ) : ℝ) ≤ 0 := by
        push_cast [scaleInt_cast_real]
        have haR : (a.lo : ℝ) ≤ 0 := by exact_mod_cast ha0
        exact mul_nonpos_of_nonpos_of_nonneg haR scaleR_pos.le
      have hinv : (y * scaleR)⁻¹ ≤ (b.lo : ℝ)⁻¹ :=
        inv_anti₀ hblo hy.1
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left hinv har
  have hdiv_hi : (x * scaleR * scaleR) / (y * scaleR) ≤
      max (((a.hi * scaleInt : ℤ) : ℝ) / (b.lo : ℝ))
        (((a.hi * scaleInt : ℤ) : ℝ) / (b.hi : ℝ)) := by
    have hnum : (x * scaleR * scaleR) / (y * scaleR) ≤
        ((a.hi * scaleInt : ℤ) : ℝ) / (y * scaleR) := by
      apply div_le_div_of_nonneg_right _ hyS.le
      push_cast [scaleInt_cast_real]
      exact mul_le_mul_of_nonneg_right hx.2 scaleR_pos.le
    refine le_trans hnum ?_
    rcases le_total 0 a.hi with ha0 | ha0
    · refine le_trans ?_ (le_max_left _ _)
      have har : (0 : ℝ) ≤ ((a.hi * scaleInt : ℤ) : ℝ) := by
        push_cast [scaleInt_cast_real]
        have haR : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast ha0
        exact mul_nonneg haR scaleR_pos.le
      exact div_le_div_of_nonneg_left har hblo hy.1
    · refine le_trans ?_ (le_max_right _ _)
      have har : ((a.hi * scaleInt : ℤ) : ℝ) ≤ 0 := by
        push_cast [scaleInt_cast_real]
        have haR : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha0
        exact mul_nonpos_of_nonpos_of_nonneg haR scaleR_pos.le
      have hinv : (b.hi : ℝ)⁻¹ ≤ (y * scaleR)⁻¹ :=
        inv_anti₀ hyS hy.2
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left hinv har
  rw [hquot, Fiv.div]
  split_ifs
  constructor
  · have hf1 : (fdiv (a.lo * scaleInt) b.lo : ℝ) ≤ (a.lo : ℝ) * (scaleInt : ℝ) / (b.lo : ℝ) := by
      have h := fdiv_le_div_real (a.lo * scaleInt) hb
      push_cast at h
      exact h
    have hf2 : (fdiv (a.lo * scaleInt) b.hi : ℝ) ≤ (a.lo : ℝ) * (scaleInt : ℝ) / (b.hi : ℝ) := by
      have h := fdiv_le_div_real (a.lo * scaleInt) hbhi
      push_cast at h
      exact h
    have hmin : ((min (fdiv (a.lo * scaleInt) b.lo) (fdiv (a.lo * scaleInt) b.hi) : ℤ) : ℝ) ≤
        min (((a.lo * scaleInt : ℤ) : ℝ) / (b.lo : ℝ))
          (((a.lo * scaleInt : ℤ) : ℝ) / (b.hi : ℝ)) := by
      push_cast
      exact min_le_min hf1 hf2
    exact le_trans hmin hdiv_lo
  · have hc1 : (a.hi : ℝ) * (scaleInt : ℝ) / (b.lo : ℝ) ≤ (cdiv (a.hi * scaleInt) b.lo : ℝ) := by
      have h := div_le_cdiv_real (a.hi * scaleInt) hb
      push_cast at h
      exact h
    have hc2 : (a.hi : ℝ) * (scaleInt : ℝ) / (b.hi : ℝ) ≤ (cdiv (a.hi * scaleInt) b.hi : ℝ) := by
      have h := div_le_cdiv_real (a.hi * scaleInt) hbhi
      push_cast at h
      exact h
    have hmax : max (((a.hi * scaleInt : ℤ) : ℝ) / (b.lo : ℝ))
          (((a.hi * scaleInt : ℤ) : ℝ) / (b.hi : ℝ)) ≤
        ((max (cdiv (a.hi * scaleInt) b.lo) (cdiv (a.hi * scaleInt) b.hi) : ℤ) : ℝ) := by
      push_cast
      exact max_le_max hc1 hc2
    exact le_trans hdiv_hi hmax

/-- Multiply an interval by a natural number `n`. -/
def Fiv.mulNat (a : Fiv) (n : ℕ) : Fiv := ⟨a.lo * (n : ℤ), a.hi * (n : ℤ)⟩

theorem Fiv.mulNat_sound {a : Fiv} {x : ℝ} (hx : a.contains x) (n : ℕ) :
    (a.mulNat n).contains ((n : ℝ) * x) := by
  rw [Fiv.contains_iff_mul] at hx ⊢
  simp only [Fiv.mulNat, Int.cast_mul, Int.cast_natCast]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  constructor <;> nlinarith

/-- Divide an interval by a positive natural number `n`. -/
def Fiv.divNat (a : Fiv) (n : ℕ) : Fiv := ⟨fdiv a.lo (n : ℤ), cdiv a.hi (n : ℤ)⟩

theorem Fiv.divNat_sound {a : Fiv} {x : ℝ} (hx : a.contains x) {n : ℕ} (hn : 0 < n) :
    (a.divNat n).contains (x / (n : ℝ)) := by
  rw [Fiv.contains_iff_mul] at hx ⊢
  have hni : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : (x / (n : ℝ)) * scaleR = (x * scaleR) / (n : ℝ) := by ring
  rw [hdiv, Fiv.divNat]
  refine ⟨le_trans (fdiv_le_div_real a.lo hni) ?_,
    le_trans ?_ (div_le_cdiv_real a.hi hni)⟩
  · exact div_le_div_of_nonneg_right hx.1 hnr.le
  · exact div_le_div_of_nonneg_right hx.2 hnr.le

/-- Strict rational window check: `lo / den < x < hi / den` for `den > 0`. -/
def Fiv.inStrictWindow (iv : Fiv) (lo hi : ℤ) (den : ℕ) : Bool :=
  decide (lo * scaleInt < iv.lo * (den : ℤ)) && decide (iv.hi * (den : ℤ) < hi * scaleInt)

theorem Fiv.inStrictWindow_sound {iv : Fiv} {x : ℝ} {lo hi : ℤ} {den : ℕ}
    (hx : iv.contains x) (hden : 0 < den)
    (hok : iv.inStrictWindow lo hi den = true) :
    (lo : ℝ) / (den : ℝ) < x ∧ x < (hi : ℝ) / (den : ℝ) := by
  rw [Fiv.contains_iff_mul] at hx
  simp only [Fiv.inStrictWindow, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have h1 : (lo : ℝ) * scaleR < (iv.lo : ℝ) * (den : ℝ) := by
    have : ((lo * scaleInt : ℤ) : ℝ) < ((iv.lo * (den : ℤ) : ℤ) : ℝ) := Int.cast_lt.mpr hok.1
    push_cast [scaleInt_cast_real] at this
    exact this
  have h2 : (iv.hi : ℝ) * (den : ℝ) < (hi : ℝ) * scaleR := by
    have : ((iv.hi * (den : ℤ) : ℤ) : ℝ) < ((hi * scaleInt : ℤ) : ℝ) := Int.cast_lt.mpr hok.2
    push_cast [scaleInt_cast_real] at this
    exact this
  constructor
  · rw [div_lt_iff₀ hdenR]
    have hmul : (iv.lo : ℝ) * (den : ℝ) ≤ x * scaleR * (den : ℝ) :=
      mul_le_mul_of_nonneg_right hx.1 hdenR.le
    have hlt : (lo : ℝ) * scaleR < (x * (den : ℝ)) * scaleR := by linarith
    exact lt_of_mul_lt_mul_right hlt scaleR_pos.le
  · rw [lt_div_iff₀ hdenR]
    have hmul : x * scaleR * (den : ℝ) ≤ (iv.hi : ℝ) * (den : ℝ) :=
      mul_le_mul_of_nonneg_right hx.2 hdenR.le
    have hlt : (x * (den : ℝ)) * scaleR < (hi : ℝ) * scaleR := by linarith
    exact lt_of_mul_lt_mul_right hlt scaleR_pos.le

/-- Strict lower rational comparison: `lo / den < x`. -/
def Fiv.gtRat (iv : Fiv) (lo : ℤ) (den : ℕ) : Bool :=
  decide (lo * scaleInt < iv.lo * (den : ℤ))

theorem Fiv.gtRat_sound {iv : Fiv} {x : ℝ} {lo : ℤ} {den : ℕ}
    (hx : iv.contains x) (hden : 0 < den) (hok : iv.gtRat lo den = true) :
    (lo : ℝ) / (den : ℝ) < x := by
  rw [Fiv.contains_iff_mul] at hx
  simp only [Fiv.gtRat, decide_eq_true_eq] at hok
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have h1 : (lo : ℝ) * scaleR < (iv.lo : ℝ) * (den : ℝ) := by
    have : ((lo * scaleInt : ℤ) : ℝ) < ((iv.lo * (den : ℤ) : ℤ) : ℝ) := Int.cast_lt.mpr hok
    push_cast [scaleInt_cast_real] at this
    exact this
  rw [div_lt_iff₀ hdenR]
  have hmul : (iv.lo : ℝ) * (den : ℝ) ≤ x * scaleR * (den : ℝ) :=
    mul_le_mul_of_nonneg_right hx.1 hdenR.le
  exact lt_of_mul_lt_mul_right (by linarith) scaleR_pos.le

/-- Strict upper rational comparison: `x < hi / den`. -/
def Fiv.ltRat (iv : Fiv) (hi : ℤ) (den : ℕ) : Bool :=
  decide (iv.hi * (den : ℤ) < hi * scaleInt)

theorem Fiv.ltRat_sound {iv : Fiv} {x : ℝ} {hi : ℤ} {den : ℕ}
    (hx : iv.contains x) (hden : 0 < den) (hok : iv.ltRat hi den = true) :
    x < (hi : ℝ) / (den : ℝ) := by
  rw [Fiv.contains_iff_mul] at hx
  simp only [Fiv.ltRat, decide_eq_true_eq] at hok
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have h2 : (iv.hi : ℝ) * (den : ℝ) < (hi : ℝ) * scaleR := by
    have : ((iv.hi * (den : ℤ) : ℤ) : ℝ) < ((hi * scaleInt : ℤ) : ℝ) := Int.cast_lt.mpr hok
    push_cast [scaleInt_cast_real] at this
    exact this
  rw [lt_div_iff₀ hdenR]
  have hmul : x * scaleR * (den : ℝ) ≤ (iv.hi : ℝ) * (den : ℝ) :=
    mul_le_mul_of_nonneg_right hx.2 hdenR.le
  exact lt_of_mul_lt_mul_right (by linarith) scaleR_pos.le

/-- Strict interval comparison `a < b`. -/
def Fiv.lt (a b : Fiv) : Bool := decide (a.hi < b.lo)

theorem Fiv.lt_sound {a b : Fiv} {x y : ℝ} (hx : a.contains x) (hy : b.contains y)
    (hok : a.lt b = true) : x < y := by
  rw [Fiv.contains_iff_mul] at hx hy
  simp only [Fiv.lt, decide_eq_true_eq] at hok
  have hlt : (a.hi : ℝ) < (b.lo : ℝ) := Int.cast_lt.mpr hok
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hx.2 (lt_of_lt_of_le hlt hy.1)) scaleR_pos.le

/-- Tight 20-decimal enclosure of `π`. -/
def piIv : Fiv :=
  ⟨fdiv (314159265358979323846 * scaleInt) (10 ^ 20),
   cdiv (314159265358979323847 * scaleInt) (10 ^ 20)⟩

theorem piIv_sound : piIv.contains Real.pi := by
  have hpi : (314159265358979323846 / 100000000000000000000 : ℝ) < Real.pi ∧
      Real.pi < 314159265358979323847 / 100000000000000000000 := by
    constructor
    · exact lt_of_eq_of_lt (by norm_num) Real.pi_gt_d20
    · exact lt_of_lt_of_eq Real.pi_lt_d20 (by norm_num)
  have hlo : (Fiv.ofRat 314159265358979323846 (10 ^ 20)).contains
      (314159265358979323846 / 100000000000000000000 : ℝ) := by
    have h := Fiv.ofRat_sound 314159265358979323846 (by positivity : 0 < 10 ^ 20)
    norm_num at h ⊢
    exact h
  have hhi : (Fiv.ofRat 314159265358979323847 (10 ^ 20)).contains
      (314159265358979323847 / 100000000000000000000 : ℝ) := by
    have h := Fiv.ofRat_sound 314159265358979323847 (by positivity : 0 < 10 ^ 20)
    norm_num at h ⊢
    exact h
  rw [Fiv.contains_iff_mul] at hlo hhi ⊢
  exact ⟨le_trans hlo.1 (mul_le_mul_of_nonneg_right hpi.1.le scaleR_pos.le),
    le_trans (mul_le_mul_of_nonneg_right hpi.2.le scaleR_pos.le) hhi.2⟩

/-- Denominator of the degree-16 Taylor remainder. -/
def unitRemDen : ℕ := Nat.factorial 16 * 16

/-- Scaled remainder `⌈(17 / (16! * 16)) * 2^80⌉`. -/
def unitRemScaled : Fiv :=
  let r := cdiv (17 * scaleInt) (unitRemDen : ℤ)
  ⟨-r, r⟩

theorem unitRemScaled_sound {e : ℝ} (he : |e| ≤ (Nat.succ 16 : ℝ) *
    ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) : unitRemScaled.contains e := by
  have hden : (0 : ℤ) < (unitRemDen : ℤ) := by decide
  have hle := div_le_cdiv_real (17 * scaleInt) hden
  have hcast : ((17 * scaleInt : ℤ) : ℝ) / ((unitRemDen : ℤ) : ℝ) =
      ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) * scaleR := by
    unfold unitRemDen
    push_cast [scaleInt_cast_real]
    ring
  rw [hcast] at hle
  rw [Fiv.contains_iff_mul]
  rw [abs_le] at he
  have hbound : ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) * scaleR ≤
      (cdiv (17 * scaleInt) (unitRemDen : ℤ) : ℝ) := le_trans hle le_rfl
  have hes : -(e * scaleR) ≤ ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) * scaleR ∧
      e * scaleR ≤ ((Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹) * scaleR := by
    constructor
    · have := mul_le_mul_of_nonneg_right he.1 scaleR_pos.le
      linarith
    · exact mul_le_mul_of_nonneg_right he.2 scaleR_pos.le
  simp only [unitRemScaled, Int.cast_neg]
  exact ⟨by linarith, by linarith⟩


/-- Sixteenth power of an interval by four squarings. -/
def Fiv.pow16 (x : Fiv) : Fiv :=
  let x2 := x.sq
  let x4 := x2.sq
  let x8 := x4.sq
  x8.sq

theorem Fiv.pow16_sound {x : Fiv} {r : ℝ} (hx : x.contains r) :
    x.pow16.contains (r ^ 16) := by
  have hx2 := Fiv.sq_sound hx
  have hx4 := Fiv.sq_sound hx2
  have hx8 := Fiv.sq_sound hx4
  have hx16 := Fiv.sq_sound hx8
  have hp : (((r ^ 2) ^ 2) ^ 2) ^ 2 = r ^ 16 := by ring
  simpa [Fiv.pow16, hp] using hx16

private theorem remainder_factor {e r c : ℝ}
    (he : |e| ≤ |r| ^ 16 * c) (hc : 0 ≤ c) :
    ∃ u : ℝ, |u| ≤ c ∧ e = r ^ 16 * u := by
  by_cases hr0 : r = 0
  · refine ⟨0, by simpa using hc, ?_⟩
    simp only [hr0, abs_zero, zero_pow (by decide : 16 ≠ 0), zero_mul] at he ⊢
    exact abs_nonpos_iff.mp he
  · have hp_pos : 0 < r ^ 16 := by
      rw [show r ^ 16 = (r ^ 8) ^ 2 by ring]
      exact sq_pos_of_ne_zero (pow_ne_zero 8 hr0)
    have hpow : |r| ^ 16 = r ^ 16 := by
      rw [← abs_pow, show r ^ 16 = (r ^ 8) ^ 2 by ring, abs_of_nonneg (sq_nonneg _)]
    refine ⟨e / r ^ 16, ?_, by field_simp [hp_pos.ne']⟩
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos, mul_comm]
    simpa [hpow] using he


/-- Tail of `∑_{j=0}^{m-1} u^(2j) / (2*(start+j)+1)` via Horner's rule. -/
def atanhHorner (u2 : Fiv) (start : ℕ) : ℕ → Fiv
  | 0 => Fiv.zero
  | m + 1 => (Fiv.ofRat 1 (2 * start + 1)).add (u2.mul (atanhHorner u2 (start + 1) m))

theorem atanhHorner_sound {u2 : Fiv} {r : ℝ} (hu2 : u2.contains (r ^ 2)) (start m : ℕ) :
    (atanhHorner u2 start m).contains
      (∑ j ∈ Finset.range m, (r ^ 2) ^ j / ((2 * (start + j) + 1 : ℕ) : ℝ)) := by
  induction m generalizing start with
  | zero =>
    simp only [atanhHorner, Finset.range_zero, Finset.sum_empty]
    exact Fiv.zero_contains
  | succ m ih =>
    rw [atanhHorner, Finset.sum_range_succ']
    have hhead : (Fiv.ofRat 1 (2 * start + 1)).contains
        (1 / ((2 * start + 1 : ℕ) : ℝ)) := by
      simpa using Fiv.ofRat_sound 1 (by omega : 0 < 2 * start + 1)
    have htail : (u2.mul (atanhHorner u2 (start + 1) m)).contains
        (r ^ 2 * ∑ j ∈ Finset.range m, (r ^ 2) ^ j / ((2 * (start + 1 + j) + 1 : ℕ) : ℝ)) :=
      Fiv.mul_sound hu2 (ih (start + 1))
    have hsum :
        (∑ k ∈ Finset.range m, (r ^ 2) ^ (k + 1) / ((2 * (start + (k + 1)) + 1 : ℕ) : ℝ)) +
            (r ^ 2) ^ 0 / ((2 * (start + 0) + 1 : ℕ) : ℝ) =
          1 / ((2 * start + 1 : ℕ) : ℝ) +
            r ^ 2 * ∑ j ∈ Finset.range m, (r ^ 2) ^ j / ((2 * (start + 1 + j) + 1 : ℕ) : ℝ) := by
      rw [add_comm, pow_zero, Nat.add_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      have hidx : start + (j + 1) = start + 1 + j := by omega
      rw [hidx]
      ring
    rw [hsum]
    exact Fiv.add_sound hhead htail

theorem sum_range_even_odd_diff (u : ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), u ^ (i + 1) / ((i : ℝ) + 1)) -
        (∑ i ∈ Finset.range (2 * m), (-u) ^ (i + 1) / ((i : ℝ) + 1)) =
      2 * ∑ j ∈ Finset.range m, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hodd : (-u) ^ (2 * m + 1) = -(u ^ (2 * m + 1)) := by
      rw [neg_pow, show (-1 : ℝ) ^ (2 * m + 1) = -1 from Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
    have heven : (-u) ^ (2 * m + 1 + 1) = u ^ (2 * m + 1 + 1) := by
      rw [neg_pow, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
        Even.neg_one_pow ⟨m + 1, by ring⟩, one_mul]
    rw [hodd, heven]
    have hcast1 : ((2 * m : ℕ) : ℝ) + 1 = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast1]
    have hcanc :
        (∑ x ∈ Finset.range (2 * m), u ^ (x + 1) / ((x : ℝ) + 1) +
            u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) +
            u ^ (2 * m + 1 + 1) / (((2 * m + 1 : ℕ) : ℝ) + 1)) -
          (∑ x ∈ Finset.range (2 * m), (-u) ^ (x + 1) / ((x : ℝ) + 1) +
            -u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) +
            u ^ (2 * m + 1 + 1) / (((2 * m + 1 : ℕ) : ℝ) + 1)) =
          (∑ x ∈ Finset.range (2 * m), u ^ (x + 1) / ((x : ℝ) + 1) -
            ∑ x ∈ Finset.range (2 * m), (-u) ^ (x + 1) / ((x : ℝ) + 1)) +
            2 * (u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) := by
      ring
    rw [hcanc, ih]
    ring

theorem atanh_log_bound {u : ℝ} (hu : |u| ≤ 1 / 3) :
    |Real.log ((1 + u) / (1 - u)) -
        2 * ∑ j ∈ Finset.range 20, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)| ≤
      (3 : ℝ)⁻¹ ^ 40 := by
  have hu1 : |u| < 1 := lt_of_le_of_lt hu (by norm_num)
  have hnu1 : |-u| < 1 := by simpa [abs_neg] using hu1
  have hp := Real.abs_log_sub_add_sum_range_le hu1 40
  have hn := Real.abs_log_sub_add_sum_range_le hnu1 40
  have h1u : 0 < 1 - u := by linarith [(abs_le.mp hu).2]
  have h1pu : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 - (-u)) - Real.log (1 - u) := by
    rw [Real.log_div h1pu.ne' h1u.ne']
    ring_nf
  have hdiff := sum_range_even_odd_diff u 20
  have h40 : 2 * 20 = 40 := by norm_num
  rw [h40] at hdiff
  have hid : Real.log ((1 + u) / (1 - u)) -
        2 * ∑ j ∈ Finset.range 20, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) =
      ((∑ i ∈ Finset.range 40, (-u) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - (-u))) -
        ((∑ i ∈ Finset.range 40, u ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - u)) := by
    rw [hlog, ← hdiff]
    ring
  rw [hid]
  have htri := abs_sub ((∑ i ∈ Finset.range 40, (-u) ^ (i + 1) / ((i : ℝ) + 1)) +
    Real.log (1 - (-u))) ((∑ i ∈ Finset.range 40, u ^ (i + 1) / ((i : ℝ) + 1)) +
    Real.log (1 - u))
  have hden : (2 : ℝ) / 3 ≤ 1 - |u| := by linarith
  have hpow : |u| ^ 41 ≤ (1 / 3 : ℝ) ^ 41 := pow_le_pow_left₀ (abs_nonneg _) hu 41
  have hdiv : |u| ^ 41 / (1 - |u|) ≤ ((1 / 3 : ℝ) ^ 41) / (2 / 3) :=
    div_le_div₀ (by positivity) hpow (by norm_num) hden
  have htwo : 2 * (((1 / 3 : ℝ) ^ 41) / (2 / 3)) = (3 : ℝ)⁻¹ ^ 40 := by norm_num
  simp only [abs_neg] at hn
  linarith

/-- Denominator `3⁴⁰` for the `atanh` remainder. -/
def atanhRemDen : ℕ := 3 ^ 40

/-- Scaled remainder `⌈3⁻⁴⁰ * 2⁸⁰⌉`. -/
def atanhRemScaled : Fiv :=
  let r := cdiv scaleInt (atanhRemDen : ℤ)
  ⟨-r, r⟩

theorem atanhRemScaled_sound {e : ℝ} (he : |e| ≤ (3 : ℝ)⁻¹ ^ 40) :
    atanhRemScaled.contains e := by
  have hden : (0 : ℤ) < (atanhRemDen : ℤ) := by decide
  have hle := div_le_cdiv_real scaleInt hden
  have hcast : (scaleInt : ℝ) / ((atanhRemDen : ℤ) : ℝ) = (3 : ℝ)⁻¹ ^ 40 * scaleR := by
    have hden3 : ((atanhRemDen : ℤ) : ℝ) = (3 : ℝ) ^ 40 := by
      rw [Int.cast_natCast, atanhRemDen, Nat.cast_pow, Nat.cast_ofNat]
    rw [hden3, scaleInt_cast_real, div_eq_mul_inv, inv_pow, mul_comm]
  rw [hcast] at hle
  have hbound : (3 : ℝ)⁻¹ ^ 40 * scaleR ≤ (cdiv scaleInt (atanhRemDen : ℤ) : ℝ) :=
    le_trans hle le_rfl
  rw [Fiv.contains_iff_mul]
  rw [abs_le] at he
  have hes : -(e * scaleR) ≤ (3 : ℝ)⁻¹ ^ 40 * scaleR ∧ e * scaleR ≤ (3 : ℝ)⁻¹ ^ 40 * scaleR := by
    constructor
    · have := mul_le_mul_of_nonneg_right he.1 scaleR_pos.le
      linarith
    · exact mul_le_mul_of_nonneg_right he.2 scaleR_pos.le
  simp only [atanhRemScaled, Int.cast_neg]
  exact ⟨by linarith, by linarith⟩

/-- Enclose `Real.log ((1 + u) / (1 - u))` for `|u| ≤ 1/3`. -/
def twoAtanhIv (u : Fiv) : Fiv :=
  let s := u.mul (atanhHorner u.sq 0 20)
  (s.mulNat 2).add atanhRemScaled

theorem twoAtanhIv_sound {u : Fiv} {r : ℝ} (hu : u.contains r) (hr : |r| ≤ 1 / 3) :
    (twoAtanhIv u).contains (Real.log ((1 + r) / (1 - r))) := by
  have hsum : (u.mul (atanhHorner u.sq 0 20)).contains
      (∑ j ∈ Finset.range 20, r ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
    have hs := atanhHorner_sound (Fiv.sq_sound hu) 0 20
    have hmul := Fiv.mul_sound hu hs
    have heq : r * ∑ j ∈ Finset.range 20, (r ^ 2) ^ j / ((2 * (0 + j) + 1 : ℕ) : ℝ) =
        ∑ j ∈ Finset.range 20, r ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.zero_add, ← pow_mul, pow_succ']
      ring
    rwa [heq] at hmul
  have hb := atanh_log_bound hr
  have hrem := atanhRemScaled_sound hb
  have hadd := Fiv.add_sound (Fiv.mulNat_sound hsum 2) hrem
  have hid : ((2 : ℕ) : ℝ) * ∑ j ∈ Finset.range 20, r ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) +
      (Real.log ((1 + r) / (1 - r)) -
        2 * ∑ j ∈ Finset.range 20, r ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) =
      Real.log ((1 + r) / (1 - r)) := by
    push_cast
    ring
  rwa [hid] at hadd

/-- 20-decimal enclosure of `Real.log 2` from `2 atanh(1/3)`. -/
def logTwoIv : Fiv := twoAtanhIv (Fiv.ofRat 1 3)

theorem logTwoIv_sound : logTwoIv.contains (Real.log 2) := by
  have hu : (Fiv.ofRat 1 3).contains ((1 : ℝ) / 3) := by
    simpa using Fiv.ofRat_sound 1 (by decide : 0 < 3)
  have h := twoAtanhIv_sound hu (by norm_num)
  have h2 : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [h2] at h
  exact h

theorem logTwoIv_pos : 0 < logTwoIv.lo := by decide +kernel

private theorem log_zpow_two (e : ℤ) : Real.log ((2 : ℝ) ^ e) = (e : ℝ) * Real.log 2 := by
  rw [Real.log_zpow]

/-- Enclose `Real.log (m / 2^80)` for positive natural `m`. -/
def logAtNat (m : ℕ) : Fiv :=
  if m == 0 then Fiv.zero
  else
    let k : ℕ := Nat.log 2 m
    let den : ℕ := 2 ^ (k + 1)
    let u := Fiv.ofRat ((den : ℤ) - (m : ℤ)) (den + m)
    let logR := (twoAtanhIv u).neg
    let expDiff : ℤ := (k + 1 : ℤ) - (scaleExp : ℤ)
    logR.add (logTwoIv.mul (Fiv.ofInt expDiff))

theorem logAtNat_sound {m : ℕ} (hm : 0 < m) :
    (logAtNat m).contains (Real.log ((m : ℝ) / scaleR)) := by
  unfold logAtNat
  split_ifs with hz
  · exfalso
    exact absurd (beq_iff_eq.mp hz) hm.ne'
  set k := Nat.log 2 m
  set den := 2 ^ (k + 1)
  have hlo : 2 ^ k ≤ m := Nat.pow_log_le_self 2 hm.ne'
  have hhi : m < den := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hden_pos : 0 < den := Nat.two_pow_pos (k + 1)
  have hsum_pos : 0 < den + m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
  set r : ℝ := (m : ℝ) / (den : ℝ)
  have hr_pos : 0 < r := div_pos hmR hdenR
  have hr_half : 1 / 2 ≤ r := by
    unfold r
    rw [div_le_div_iff₀ (by norm_num) hdenR]
    have hpow : den = 2 * 2 ^ k := by
      unfold den
      rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : (den : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast (by omega : den ≤ 2 * m)
    linarith
  have hr_lt1 : r < 1 := (div_lt_one hdenR).mpr (Nat.cast_lt.mpr hhi)
  set uR : ℝ := ((den : ℝ) - (m : ℝ)) / ((den : ℝ) + (m : ℝ))
  have hu_eq : uR = (1 - r) / (1 + r) := by
    unfold uR r
    field_simp [hdenR.ne']
  have hu_nonneg : 0 ≤ uR := by
    rw [hu_eq]
    exact div_nonneg (by linarith) (by linarith)
  have hu_le : uR ≤ 1 / 3 := by
    rw [hu_eq, div_le_iff₀ (by linarith)]
    linarith
  have hu_abs : |uR| ≤ 1 / 3 := by
    rw [abs_of_nonneg hu_nonneg]
    exact hu_le
  have hu_iv : (Fiv.ofRat ((den : ℤ) - (m : ℤ)) (den + m)).contains uR := by
    have h := Fiv.ofRat_sound ((den : ℤ) - (m : ℤ)) hsum_pos
    have hcast : (((den : ℤ) - (m : ℤ) : ℤ) : ℝ) / ((den + m : ℕ) : ℝ) = uR := by
      push_cast
      rfl
    rwa [hcast] at h
  have h2at := twoAtanhIv_sound hu_iv hu_abs
  have h1u : (1 + uR) / (1 - uR) = r⁻¹ := by
    rw [hu_eq]
    field_simp [hr_pos.ne', (show (1 : ℝ) + r ≠ 0 by linarith)]
    ring
  have hlogR : ((twoAtanhIv (Fiv.ofRat ((den : ℤ) - (m : ℤ)) (den + m))).neg).contains
      (Real.log r) := by
    have hn := Fiv.neg_sound h2at
    rw [h1u, Real.log_inv, neg_neg] at hn
    exact hn
  set expDiff : ℤ := (k + 1 : ℤ) - (scaleExp : ℤ)
  have hscale : (m : ℝ) / scaleR = r * (2 : ℝ) ^ expDiff := by
    have hpow_den : (den : ℝ) = (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ) := by
      rw [zpow_natCast]
      unfold den
      push_cast
      rfl
    have hpow_scale : scaleR = (2 : ℝ) ^ ((scaleExp : ℕ) : ℤ) := by
      rw [zpow_natCast]
      unfold scaleR scaleNat
      push_cast
      rfl
    have hsub : (2 : ℝ) ^ expDiff = (den : ℝ) / scaleR := by
      unfold expDiff
      rw [hpow_den, hpow_scale, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast
      rfl
    rw [hsub]
    unfold r
    field_simp [hdenR.ne', scaleR_pos.ne']
  have hlog_split : Real.log ((m : ℝ) / scaleR) =
      Real.log r + (Real.log 2 * (expDiff : ℝ)) := by
    rw [hscale, Real.log_mul hr_pos.ne' (zpow_ne_zero _ (by norm_num)), log_zpow_two, mul_comm]
  rw [hlog_split]
  exact Fiv.add_sound hlogR (Fiv.mul_sound logTwoIv_sound (Fiv.ofInt_sound expDiff))

/-- Enclose `Real.log x` for an interval `q` with `0 < q.lo`. -/
def Fiv.log (q : Fiv) : Fiv :=
  if 0 < q.lo then
    let a := logAtNat q.lo.toNat
    let b := logAtNat q.hi.toNat
    ⟨a.lo, b.hi⟩
  else Fiv.zero

theorem Fiv.log_sound {q : Fiv} {x : ℝ} (hx : q.contains x) (hq : 0 < q.lo) :
    q.log.contains (Real.log x) := by
  have hlo_pos : 0 < q.lo.toNat := by omega
  have hle : q.lo ≤ q.hi := by
    rw [Fiv.contains_iff_mul] at hx
    exact_mod_cast le_trans hx.1 hx.2
  have hhi_pos : 0 < q.hi.toNat := by omega
  have ha := logAtNat_sound hlo_pos
  have hb := logAtNat_sound hhi_pos
  have hlo_cast : ((q.lo.toNat : ℕ) : ℝ) = (q.lo : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hq.le
  have hhi_cast : ((q.hi.toNat : ℕ) : ℝ) = (q.hi : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_trans hq.le hle)
  rw [hlo_cast] at ha
  rw [hhi_cast] at hb
  have hqloR : (0 : ℝ) < (q.lo : ℝ) / scaleR :=
    div_pos (Int.cast_pos.mpr hq) scaleR_pos
  have hxpos : 0 < x := lt_of_lt_of_le hqloR hx.1
  have hlog_lo : Real.log ((q.lo : ℝ) / scaleR) ≤ Real.log x :=
    Real.log_le_log hqloR hx.1
  have hlog_hi : Real.log x ≤ Real.log ((q.hi : ℝ) / scaleR) :=
    Real.log_le_log hxpos hx.2
  rw [Fiv.log]
  split_ifs
  exact ⟨le_trans ha.1 hlog_lo, le_trans hlog_hi hb.2⟩

/-- Enclose `Real.log x / Real.log 2` for `0 < q.lo`. -/
def Fiv.log2 (q : Fiv) : Fiv := q.log.div logTwoIv

theorem Fiv.log2_sound {q : Fiv} {x : ℝ} (hx : q.contains x) (hq : 0 < q.lo) :
    q.log2.contains (Real.log x / Real.log 2) :=
  Fiv.div_sound (Fiv.log_sound hx hq) logTwoIv_sound logTwoIv_pos

/-- Tail of `∑_{m=0}^{n-1} x^m / (start + m)!` via Horner's rule. -/
def expHorner (x : Fiv) (start : ℕ) : ℕ → Fiv
  | 0 => Fiv.zero
  | n + 1 => (Fiv.ofNat 1).add ((x.mul (expHorner x (start + 1) n)).divNat (start + 1))

theorem expHorner_sound {x : Fiv} {r : ℝ} (hx : x.contains r) (start n : ℕ) :
    (expHorner x start n).contains
      (∑ m ∈ Finset.range n,
        r ^ m / (((Nat.factorial (start + m) / Nat.factorial start : ℕ)) : ℝ)) := by
  induction n generalizing start with
  | zero =>
    simp only [expHorner, Finset.range_zero, Finset.sum_empty]
    exact Fiv.zero_contains
  | succ n ih =>
    rw [expHorner, Finset.sum_range_succ']
    have hhead : (Fiv.ofNat 1).contains (1 : ℝ) := by simpa using Fiv.ofNat_sound 1
    have htail := Fiv.divNat_sound (Fiv.mul_sound hx (ih (start + 1))) (Nat.succ_pos start)
    have hadd := Fiv.add_sound hhead htail
    have hsum :
        (∑ k ∈ Finset.range n,
            r ^ (k + 1) / ((Nat.factorial (start + (k + 1)) / Nat.factorial start : ℕ) : ℝ)) +
          r ^ 0 / ((Nat.factorial (start + 0) / Nat.factorial start : ℕ) : ℝ) =
        1 + r * (∑ m ∈ Finset.range n,
            r ^ m / ((Nat.factorial (start + 1 + m) / Nat.factorial (start + 1) : ℕ) : ℝ)) /
          ((start + 1 : ℕ) : ℝ) := by
      rw [add_comm, pow_zero, Nat.add_zero, Nat.div_self (Nat.factorial_pos start), Nat.cast_one,
        div_one, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have hdvd1 : Nat.factorial start ∣ Nat.factorial (start + (m + 1)) :=
        Nat.factorial_dvd_factorial (by omega)
      have hdvd2 : Nat.factorial (start + 1) ∣ Nat.factorial (start + 1 + m) :=
        Nat.factorial_dvd_factorial (by omega)
      have hfac1 : ((Nat.factorial (start + (m + 1)) / Nat.factorial start : ℕ) : ℝ) =
          (Nat.factorial (start + (m + 1)) : ℝ) / (Nat.factorial start : ℝ) := by
        rw [Nat.cast_div hdvd1 (Nat.cast_ne_zero.mpr (Nat.factorial_pos start).ne')]
      have hfac2 : ((Nat.factorial (start + 1 + m) / Nat.factorial (start + 1) : ℕ) : ℝ) =
          (Nat.factorial (start + 1 + m) : ℝ) / (Nat.factorial (start + 1) : ℝ) := by
        rw [Nat.cast_div hdvd2
          (Nat.cast_ne_zero.mpr (Nat.factorial_pos (start + 1)).ne')]
      rw [hfac1, hfac2, show start + (m + 1) = start + 1 + m by omega, Nat.factorial_succ start]
      push_cast
      have hfs : (Nat.factorial start : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_pos start).ne'
      have hs1 : ((start : ℝ) + 1) ≠ 0 := by positivity
      rw [pow_succ']
      field_simp [hfs, hs1]
    rw [hsum]
    exact hadd

/-- Enclose `Real.exp r` for `|r| ≤ 1`. -/
def expUnitIv (x : Fiv) : Fiv :=
  (expHorner x 0 16).add (x.pow16.mul unitRemScaled)

theorem expUnitIv_sound {x : Fiv} {r : ℝ} (hx : x.contains r) (hr : |r| ≤ 1) :
    (expUnitIv x).contains (Real.exp r) := by
  have hrem_nn : (0 : ℝ) ≤ (Nat.succ 16 : ℝ) * ((Nat.factorial 16 * 16 : ℕ) : ℝ)⁻¹ := by
    positivity
  have hb := Real.exp_bound hr (by decide : 0 < 16)
  rw [div_eq_mul_inv] at hb
  rcases remainder_factor (by simpa using hb) hrem_nn with ⟨c, hc, heq⟩
  have hpoly : (expHorner x 0 16).contains (∑ m ∈ Finset.range 16, r ^ m / (m.factorial : ℝ)) := by
    simpa [Nat.factorial_zero, Nat.div_one] using expHorner_sound hx 0 16
  have hsplit : Real.exp r = (∑ m ∈ Finset.range 16, r ^ m / (m.factorial : ℝ)) + r ^ 16 * c := by
    rw [← heq]
    ring
  rw [hsplit]
  exact Fiv.add_sound hpoly (Fiv.mul_sound (Fiv.pow16_sound hx) (unitRemScaled_sound hc))


/-- Natural-number power of an interval by repeated multiplication. -/
def Fiv.pow (iv : Fiv) : ℕ → Fiv
  | 0 => Fiv.ofNat 1
  | n + 1 => iv.mul (Fiv.pow iv n)

theorem Fiv.pow_sound {iv : Fiv} {x : ℝ} (hx : iv.contains x) (n : ℕ) :
    (iv.pow n).contains (x ^ n) := by
  induction n with
  | zero => simpa [Fiv.pow] using Fiv.ofNat_sound 1
  | succ n ih =>
    rw [Fiv.pow, pow_succ']
    exact Fiv.mul_sound hx ih

/-- Sound lower/upper fixed-point square root for `0 ≤ iv.lo`. -/
def Fiv.sqrt (iv : Fiv) : Fiv :=
  if 0 ≤ iv.lo then
    ⟨(Nat.sqrt (iv.lo.toNat * scaleNat) : ℤ),
     (Nat.sqrt (iv.hi.toNat * scaleNat) + 1 : ℤ)⟩
  else Fiv.zero

theorem Fiv.sqrt_sound {iv : Fiv} {x : ℝ} (hx : iv.contains x) (h0 : 0 ≤ iv.lo) :
    iv.sqrt.contains (Real.sqrt x) := by
  have hle : iv.lo ≤ iv.hi := by
    rw [Fiv.contains_iff_mul] at hx
    exact_mod_cast le_trans hx.1 hx.2
  have hhi0 : 0 ≤ iv.hi := le_trans h0 hle
  have hlo_cast : ((iv.lo.toNat * scaleNat : ℕ) : ℝ) = (iv.lo : ℝ) * scaleR := by
    rw [Nat.cast_mul]
    have hto : ((iv.lo.toNat : ℕ) : ℝ) = (iv.lo : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    rw [hto]
    rfl
  have hhi_cast : ((iv.hi.toNat * scaleNat : ℕ) : ℝ) = (iv.hi : ℝ) * scaleR := by
    rw [Nat.cast_mul]
    have hto : ((iv.hi.toNat : ℕ) : ℝ) = (iv.hi : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hhi0
    rw [hto]
    rfl
  have hx_nonneg : 0 ≤ x := by
    have hloR : (0 : ℝ) ≤ (iv.lo : ℝ) / scaleR :=
      div_nonneg (by exact_mod_cast h0) scaleR_pos.le
    exact le_trans hloR hx.1
  set kLo := Nat.sqrt (iv.lo.toNat * scaleNat)
  set kHi := Nat.sqrt (iv.hi.toNat * scaleNat) + 1
  have hkLo_nat : kLo ^ 2 ≤ iv.lo.toNat * scaleNat := by
    rw [Nat.pow_two]
    exact Nat.sqrt_le (iv.lo.toNat * scaleNat)
  have hkLo_real : (kLo : ℝ) ^ 2 ≤ (iv.lo : ℝ) * scaleR := by
    rw [← hlo_cast]
    exact_mod_cast hkLo_nat
  have hkLo_sq : ((kLo : ℝ) / scaleR) ^ 2 ≤ x := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos scaleR_pos)]
    have hmul : (iv.lo : ℝ) * scaleR ≤ x * scaleR ^ 2 := by
      rw [Fiv.contains_iff_mul] at hx
      nlinarith [hx.1, scaleR_pos]
    exact le_trans hkLo_real hmul
  have hkHi_nat : iv.hi.toNat * scaleNat < kHi ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.lt_succ_sqrt (iv.hi.toNat * scaleNat)
  have hkHi_real : (iv.hi : ℝ) * scaleR ≤ (kHi : ℝ) ^ 2 := by
    rw [← hhi_cast]
    exact_mod_cast hkHi_nat.le
  have hkHi_sq : x ≤ ((kHi : ℝ) / scaleR) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos scaleR_pos)]
    have hmul : x * scaleR ^ 2 ≤ (iv.hi : ℝ) * scaleR := by
      rw [Fiv.contains_iff_mul] at hx
      nlinarith [hx.2, scaleR_pos]
    exact le_trans hmul hkHi_real
  have hsqrt_lo : (kLo : ℝ) / scaleR ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hkLo_sq
  have hsqrt_hi : Real.sqrt x ≤ (kHi : ℝ) / scaleR :=
    Real.sqrt_le_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) scaleR_pos.le, hkHi_sq⟩
  simp only [Fiv.sqrt, h0, ↓reduceIte]
  exact ⟨by exact_mod_cast hsqrt_lo, by exact_mod_cast hsqrt_hi⟩

/-- Enclose `Real.exp r` for `|r| ≤ 8` via `(exp(r / 8)) ^ 8`. -/
def Fiv.expPow8 (x : Fiv) : Fiv :=
  let y := expUnitIv (x.div (Fiv.ofNat 8))
  let y2 := y.sq
  let y4 := y2.sq
  y4.sq

theorem Fiv.expPow8_sound {x : Fiv} {r : ℝ} (hx : x.contains r) (hr : |r| ≤ 8) :
    x.expPow8.contains (Real.exp r) := by
  have h8 : (Fiv.ofNat 8).contains (8 : ℝ) := by simpa using Fiv.ofNat_sound 8
  have h8pos : 0 < (Fiv.ofNat 8).lo := by decide
  have hx8 : (x.div (Fiv.ofNat 8)).contains (r / 8) := Fiv.div_sound hx h8 h8pos
  have hr8 : |r / 8| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_one (by norm_num)]
    exact hr
  have hy := expUnitIv_sound hx8 hr8
  have hy2 := Fiv.sq_sound hy
  have hy4 := Fiv.sq_sound hy2
  have hy8 := Fiv.sq_sound hy4
  have hexp : Real.exp r = (((Real.exp (r / 8)) ^ 2) ^ 2) ^ 2 := by
    have hmul : r = ((8 : ℕ) : ℝ) * (r / 8) := by push_cast; ring
    conv_lhs => rw [hmul, Real.exp_nat_mul]
    ring
  simpa [Fiv.expPow8, hexp] using hy8

/-- Enclose `Real.sinh r` for `|r| ≤ 8` via `(exp r - (exp r)⁻¹) / 2`. -/
def Fiv.sinhPow8 (x : Fiv) : Fiv :=
  let e := x.expPow8
  (e.sub ((Fiv.ofNat 1).div e)).div (Fiv.ofNat 2)

theorem Fiv.sinhPow8_sound {x : Fiv} {r : ℝ} (hx : x.contains r) (hr : |r| ≤ 8)
    (he : 0 < x.expPow8.lo) : x.sinhPow8.contains (Real.sinh r) := by
  have hexp := Fiv.expPow8_sound hx hr
  have h1 : (Fiv.ofNat 1).contains (1 : ℝ) := by simpa using Fiv.ofNat_sound 1
  have hinv := Fiv.div_sound h1 hexp he
  have hsub := Fiv.sub_sound hexp hinv
  have h2 : (Fiv.ofNat 2).contains (2 : ℝ) := by simpa using Fiv.ofNat_sound 2
  have h2pos : 0 < (Fiv.ofNat 2).lo := by decide
  have hdiv := Fiv.div_sound hsub h2 h2pos
  have hsinh : Real.sinh r = (Real.exp r - 1 / Real.exp r) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg, one_div]
  rwa [← hsinh] at hdiv

end

end BotgeAnalysisLean
