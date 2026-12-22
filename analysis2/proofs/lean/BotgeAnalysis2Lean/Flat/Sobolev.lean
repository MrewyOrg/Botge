/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Real periodic Fourier–Sobolev spaces `H^s(𝕋ⁿ)` and Rellich–Kondrachov compactness

Defines the real periodic Sobolev Hilbert spaces `SobolevScalar n s` on the unit torus
`𝕋ⁿ = (ℝ/ℤ)ⁿ` (`UnitAddTorus (Fin n)` with unit Haar volume) as the closed real Hilbert space
of Hermitian-symmetric Fourier sequences `c(-m) = conj (c m)` weighted by
`sobolevWeight s m = (1 + (2π)² |m|²)^{s/2}`:

* `HermSeq n`: closed real Hilbert subspace of Hermitian-symmetric sequences in `ℓ²(ℤⁿ, ℂ)`.
* `SobolevScalar n s`: real Hilbert space isometric to `HermSeq n` via multiplication by
  `sobolevWeight s m`.
* `sobolevEmbed`: continuous dense inclusion `H^t ↪ H^s` for `s ≤ t` (`‖·‖ ≤ 1`).
* `fourierTrunc N`: finite-rank Fourier truncation onto `[-N, N]^n`.
* `sobolevEmbed_isCompact`: Rellich–Kondrachov compactness for every `s < t`.
* `torusL2Equiv`: isometric isomorphism `L²(𝕋ⁿ; ℝ) ≃ₗᵢ[ℝ] H⁰(𝕋ⁿ)` bridged to
  `UnitAddTorus.mFourierBasis`.
* `partialDeriv`, `scalarLaplacianFlat`, `scalarGreenFlat`: spectral operators on `H^s`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace BigOperators ENNReal ComplexConjugate
open Filter Topology MeasureTheory

namespace BotgeAnalysis2Lean.Flat

/-! ### Frequency lattice and Sobolev weights -/

/-- Integer frequency lattice `ℤⁿ` dual to `𝕋ⁿ = (ℝ/ℤ)ⁿ`. -/
abbrev Freq (n : ℕ) : Type := Fin n → ℤ

/-- Squared Euclidean frequency norm `|m|² = ∑ j, m_j²`. -/
def freqNormSq {n : ℕ} (m : Freq n) : ℝ :=
  ∑ j : Fin n, (m j : ℝ) ^ 2

/-- Japanese bracket squared `⟨2πm⟩² = 1 + (2π)² |m|² ≥ 1`. -/
def freqBracketSq {n : ℕ} (m : Freq n) : ℝ :=
  1 + (2 * Real.pi) ^ 2 * freqNormSq m

/-- Sobolev weight `w_s(m) = (1 + (2π)² |m|²)^{s/2}`. -/
def sobolevWeight {n : ℕ} (s : ℝ) (m : Freq n) : ℝ :=
  (freqBracketSq m) ^ (s / 2)

theorem freqNormSq_nonneg {n : ℕ} (m : Freq n) : 0 ≤ freqNormSq m :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem freqNormSq_neg {n : ℕ} (m : Freq n) : freqNormSq (-m) = freqNormSq m := by
  simp [freqNormSq]

theorem freqNormSq_zero {n : ℕ} : freqNormSq (0 : Freq n) = 0 := by
  simp [freqNormSq]

theorem freqNormSq_eq_zero_iff {n : ℕ} (m : Freq n) : freqNormSq m = 0 ↔ m = 0 := by
  constructor
  · intro h0
    funext j
    have hj : (m j : ℝ) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 j (Finset.mem_univ j)
    have hmr : (m j : ℝ) = 0 := eq_zero_of_pow_eq_zero hj
    exact_mod_cast hmr
  · rintro rfl; exact freqNormSq_zero

theorem freqNormSq_ge_one_of_ne_zero {n : ℕ} {m : Freq n} (hm : m ≠ 0) :
    1 ≤ freqNormSq m := by
  have hex : ∃ j : Fin n, m j ≠ 0 := by
    by_contra hall; push Not at hall; exact hm (funext hall)
  rcases hex with ⟨j, hj⟩
  have h1 : (1 : ℝ) ≤ (m j : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ (m j) ^ 2 := by
      have habs : (1 : ℤ) ≤ |m j| := Int.one_le_abs hj
      nlinarith [sq_abs (m j)]
    exact_mod_cast this
  have hle : (m j : ℝ) ^ 2 ≤ freqNormSq m :=
    Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact h1.trans hle

theorem freqBracketSq_ge_one {n : ℕ} (m : Freq n) : 1 ≤ freqBracketSq m := by
  unfold freqBracketSq
  have := freqNormSq_nonneg m
  nlinarith [sq_nonneg (2 * Real.pi)]

theorem freqBracketSq_pos {n : ℕ} (m : Freq n) : 0 < freqBracketSq m :=
  lt_of_lt_of_le zero_lt_one (freqBracketSq_ge_one m)

theorem freqBracketSq_neg {n : ℕ} (m : Freq n) : freqBracketSq (-m) = freqBracketSq m := by
  simp [freqBracketSq, freqNormSq_neg]

theorem sobolevWeight_pos {n : ℕ} (s : ℝ) (m : Freq n) : 0 < sobolevWeight s m :=
  Real.rpow_pos_of_pos (freqBracketSq_pos m) _

theorem sobolevWeight_zero {n : ℕ} (m : Freq n) : sobolevWeight 0 m = 1 := by
  simp [sobolevWeight]

theorem sobolevWeight_neg_freq {n : ℕ} (s : ℝ) (m : Freq n) :
    sobolevWeight s (-m) = sobolevWeight s m := by
  simp [sobolevWeight, freqBracketSq_neg]

theorem sobolevWeight_add {n : ℕ} (s t : ℝ) (m : Freq n) :
    sobolevWeight (s + t) m = sobolevWeight s m * sobolevWeight t m := by
  unfold sobolevWeight
  rw [add_div, Real.rpow_add (freqBracketSq_pos m)]

theorem sobolevWeight_neg {n : ℕ} (s : ℝ) (m : Freq n) :
    sobolevWeight (-s) m = (sobolevWeight s m)⁻¹ := by
  unfold sobolevWeight
  rw [neg_div, Real.rpow_neg (freqBracketSq_pos m).le]

theorem sobolevWeight_sq {n : ℕ} (s : ℝ) (m : Freq n) :
    (sobolevWeight s m) ^ 2 = (freqBracketSq m) ^ s := by
  unfold sobolevWeight
  rw [← Real.rpow_natCast, ← Real.rpow_mul (freqBracketSq_pos m).le]
  congr 1; push_cast; ring

theorem sobolevWeight_one_sq {n : ℕ} (m : Freq n) :
    (sobolevWeight 1 m) ^ 2 = freqBracketSq m := by
  rw [sobolevWeight_sq, Real.rpow_one]

theorem sobolevWeight_mono {n : ℕ} {s t : ℝ} (hst : s ≤ t) (m : Freq n) :
    sobolevWeight s m ≤ sobolevWeight t m :=
  Real.rpow_le_rpow_of_exponent_le (freqBracketSq_ge_one m) (by linarith)

theorem sobolevWeight_ratio_le_one {n : ℕ} {s t : ℝ} (hst : s ≤ t) (m : Freq n) :
    sobolevWeight (s - t) m ≤ 1 := by
  rw [← sobolevWeight_zero m]
  exact sobolevWeight_mono (by linarith) m

theorem two_pi_mul_coord_le_sobolevWeight_one {n : ℕ} (j : Fin n) (m : Freq n) :
    2 * Real.pi * |(m j : ℝ)| ≤ sobolevWeight 1 m := by
  have h1 : (2 * Real.pi * |(m j : ℝ)|) ^ 2 ≤ (sobolevWeight 1 m) ^ 2 := by
    rw [sobolevWeight_one_sq, freqBracketSq, mul_pow, sq_abs]
    have hle : (m j : ℝ) ^ 2 ≤ freqNormSq m :=
      Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_nonneg (2 * Real.pi)]
  nlinarith [sobolevWeight_pos 1 m, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (abs_nonneg (m j : ℝ))]

/-- Peetre's inequality: `(1 + |a + b|²)^{s/2} ≤ 2^{|s|/2} (1 + |a|²)^{s/2} (1 + |b|²)^{|s|/2}`. -/
theorem freqBracketSq_add_le {n : ℕ} (m k : Freq n) :
    freqBracketSq (m + k) ≤ 2 * freqBracketSq m * freqBracketSq k := by
  have hnorm : freqNormSq (m + k) ≤ 2 * freqNormSq m + 2 * freqNormSq k := by
    unfold freqNormSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Pi.add_apply, Int.cast_add]
    nlinarith [sq_nonneg ((m j : ℝ) - (k j : ℝ))]
  unfold freqBracketSq
  have h1 := freqNormSq_nonneg m
  have h2 := freqNormSq_nonneg k
  have hc : 0 ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ ((2 * Real.pi) ^ 2 * freqNormSq m) * ((2 * Real.pi) ^ 2 * freqNormSq k) := by
    positivity
  have hlin : (2 * Real.pi) ^ 2 * freqNormSq (m + k) ≤
      2 * ((2 * Real.pi) ^ 2 * freqNormSq m) + 2 * ((2 * Real.pi) ^ 2 * freqNormSq k) := by
    nlinarith [hnorm, hc]
  nlinarith [hmul, hlin]

/-! ### Hermitian-symmetric `ℓ²(ℤⁿ, ℂ)` real Hilbert space -/

/-- The closed real subspace of Hermitian-symmetric sequences `c(-m) = conj (c m)` in
`ℓ²(ℤⁿ, ℂ)`. -/
def hermSeqSub (n : ℕ) : Submodule ℝ (lp (fun _ : Freq n => ℂ) 2) where
  carrier := {c | ∀ m : Freq n, c (-m) = conj (c m)}
  zero_mem' m := by simp
  add_mem' ha hb m := by simp [ha m, hb m]
  smul_mem' r c hc m := by
    change (r : ℂ) * c (-m) = conj ((r : ℂ) * c m)
    simp [hc m, Complex.conj_ofReal]

theorem isClosed_hermSeqSub (n : ℕ) :
    IsClosed (hermSeqSub n : Set (lp (fun _ : Freq n => ℂ) 2)) := by
  have heq : (hermSeqSub n : Set (lp (fun _ : Freq n => ℂ) 2)) =
      ⋂ m : Freq n, {c | c (-m) = conj (c m)} := by
    ext c; simp [hermSeqSub]
  rw [heq]
  refine isClosed_iInter fun m => isClosed_eq ?_ ?_
  · exact (lp.evalCLM ℂ (fun _ : Freq n => ℂ) 2 (-m)).continuous
  · exact Complex.continuous_conj.comp (lp.evalCLM ℂ (fun _ : Freq n => ℂ) 2 m).continuous

/-- Real Hilbert space of Hermitian-symmetric `ℓ²(ℤⁿ, ℂ)` sequences. -/
abbrev HermSeq (n : ℕ) : Type := ↥(hermSeqSub n)

instance (n : ℕ) : CompleteSpace (HermSeq n) :=
  (isClosed_hermSeqSub n).completeSpace_coe

/-- Inner product of two Hermitian-symmetric `ℓ²` sequences is real. -/
theorem hermSeq_inner_eq_tsum {n : ℕ} (a b : HermSeq n) :
    ⟪a, b⟫ = ∑' m : Freq n, (conj (a.1 m) * b.1 m).re := by
  rw [Submodule.coe_inner, lp.inner_eq_tsum]
  congr 1; ext m
  rw [Complex.inner]
  exact congrArg Complex.re (mul_comm _ _)

/-! ### Real scalar Sobolev space `SobolevScalar n s` -/

/-- Real periodic Sobolev space `H^s(𝕋ⁿ)` represented as Hermitian-symmetric Fourier sequences
with finite `s`-weighted `ℓ²` norm. -/
@[ext]
structure SobolevScalar (n : ℕ) (s : ℝ) where
  /-- Fourier coefficients indexed by `ℤⁿ`. -/
  coeff : Freq n → ℂ
  /-- Reality condition `c(-m) = conj (c m)`. -/
  herm : ∀ m : Freq n, coeff (-m) = conj (coeff m)
  /-- Weighted `ℓ²` membership. -/
  memℓp : Memℓp (fun m => (sobolevWeight s m : ℂ) * coeff m) 2

namespace SobolevScalar

variable {n : ℕ} {s : ℝ}

/-- Isometric equivalence target map `H^s(𝕋ⁿ) ≃ HermSeq n`. -/
def toHermSeq (u : SobolevScalar n s) : HermSeq n :=
  ⟨⟨fun m => (sobolevWeight s m : ℂ) * u.coeff m, u.memℓp⟩, fun m => by
    change (sobolevWeight s (-m) : ℂ) * u.coeff (-m) =
      conj ((sobolevWeight s m : ℂ) * u.coeff m)
    rw [sobolevWeight_neg_freq, u.herm m, map_mul, Complex.conj_ofReal]⟩

/-- Inverse map `HermSeq n → H^s(𝕋ⁿ)`. -/
def ofHermSeq (c : HermSeq n) : SobolevScalar n s where
  coeff m := ((sobolevWeight s m)⁻¹ : ℂ) * c.1 m
  herm m := by
    rw [sobolevWeight_neg_freq, c.2 m, map_mul]
    simp [Complex.conj_ofReal]
  memℓp := by
    have heq : (fun m => (sobolevWeight s m : ℂ) * (((sobolevWeight s m)⁻¹ : ℂ) * c.1 m)) =
        fun m => c.1 m := by
      ext m
      have hne : (sobolevWeight s m : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s m).ne'
      field_simp [hne]
    rw [heq]; exact lp.memℓp c.1

/-- Canonical bijection `SobolevScalar n s ≃ HermSeq n`. -/
def toHermSeqEquivFun (n : ℕ) (s : ℝ) : SobolevScalar n s ≃ HermSeq n where
  toFun := toHermSeq
  invFun := ofHermSeq
  left_inv u := by
    ext m
    change ((sobolevWeight s m)⁻¹ : ℂ) * ((sobolevWeight s m : ℂ) * u.coeff m) = u.coeff m
    have hne : (sobolevWeight s m : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s m).ne'
    field_simp [hne]
  right_inv c := by
    apply Subtype.ext; apply lp.ext; ext m
    change (sobolevWeight s m : ℂ) * (((sobolevWeight s m)⁻¹ : ℂ) * c.1 m) = c.1 m
    have hne : (sobolevWeight s m : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sobolevWeight_pos s m).ne'
    field_simp [hne]

instance : Zero (SobolevScalar n s) where
  zero :=
    { coeff := fun _ => 0
      herm := fun _ => by simp
      memℓp := by
        rw [show (fun m : Freq n => (sobolevWeight s m : ℂ) * 0) = (0 : Freq n → ℂ) by
          funext; simp]
        exact zero_memℓp }

instance : Add (SobolevScalar n s) where
  add u v :=
    { coeff := fun m => u.coeff m + v.coeff m
      herm := fun m => by simp [u.herm m, v.herm m]
      memℓp := by
        have h : (fun m => (sobolevWeight s m : ℂ) * (u.coeff m + v.coeff m)) =
            fun m => (sobolevWeight s m : ℂ) * u.coeff m +
              (sobolevWeight s m : ℂ) * v.coeff m := by ext m; ring
        rw [h]; exact u.memℓp.add v.memℓp }

instance : Neg (SobolevScalar n s) where
  neg u :=
    { coeff := fun m => -u.coeff m
      herm := fun m => by simp [u.herm m]
      memℓp := by
        have h : (fun m => (sobolevWeight s m : ℂ) * (-u.coeff m)) =
            fun m => -((sobolevWeight s m : ℂ) * u.coeff m) := by ext m; ring
        rw [h]; exact u.memℓp.neg }

instance : Sub (SobolevScalar n s) where
  sub u v :=
    { coeff := fun m => u.coeff m - v.coeff m
      herm := fun m => by simp [u.herm m, v.herm m]
      memℓp := by
        have h : (fun m => (sobolevWeight s m : ℂ) * (u.coeff m - v.coeff m)) =
            fun m => (sobolevWeight s m : ℂ) * u.coeff m -
              (sobolevWeight s m : ℂ) * v.coeff m := by ext m; ring
        rw [h]; exact u.memℓp.sub v.memℓp }

instance : SMul ℝ (SobolevScalar n s) where
  smul r u :=
    { coeff := fun m => (r : ℂ) * u.coeff m
      herm := fun m => by simp [u.herm m, Complex.conj_ofReal]
      memℓp := by
        have h : (fun m => (sobolevWeight s m : ℂ) * ((r : ℂ) * u.coeff m)) =
            fun m => (r : ℂ) • ((sobolevWeight s m : ℂ) * u.coeff m) := by
          ext m; simp [smul_eq_mul]; ring
        rw [h]; exact u.memℓp.const_smul (r : ℂ) }

@[simp] theorem zero_coeff (m : Freq n) : (0 : SobolevScalar n s).coeff m = 0 := rfl
@[simp] theorem add_coeff (u v : SobolevScalar n s) (m : Freq n) :
    (u + v).coeff m = u.coeff m + v.coeff m := rfl
@[simp] theorem neg_coeff (u : SobolevScalar n s) (m : Freq n) :
    (-u).coeff m = -u.coeff m := rfl
@[simp] theorem sub_coeff (u v : SobolevScalar n s) (m : Freq n) :
    (u - v).coeff m = u.coeff m - v.coeff m := rfl
@[simp] theorem smul_coeff (r : ℝ) (u : SobolevScalar n s) (m : Freq n) :
    (r • u).coeff m = (r : ℂ) * u.coeff m := rfl

instance : AddCommGroup (SobolevScalar n s) where
  add_assoc a b c := by ext m; simp [add_assoc]
  zero_add a := by ext m; simp
  add_zero a := by ext m; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel a := by ext m; simp
  add_comm a b := by ext m; simp [add_comm]
  sub_eq_add_neg a b := by ext m; simp [sub_eq_add_neg]

instance : Module ℝ (SobolevScalar n s) where
  one_smul a := by ext m; simp
  mul_smul r t a := by ext m; simp [mul_assoc]
  smul_zero r := by ext m; simp
  smul_add r a b := by ext m; simp [mul_add]
  add_smul r t a := by ext m; simp [add_mul]
  zero_smul a := by ext m; simp

/-- `toHermSeq` as a real linear equivalence. -/
def toHermSeqLinearEquiv (n : ℕ) (s : ℝ) : SobolevScalar n s ≃ₗ[ℝ] HermSeq n where
  toEquiv := toHermSeqEquivFun n s
  map_add' u v := by
    apply Subtype.ext; apply lp.ext; ext m
    change (sobolevWeight s m : ℂ) * (u.coeff m + v.coeff m) =
      (sobolevWeight s m : ℂ) * u.coeff m + (sobolevWeight s m : ℂ) * v.coeff m
    ring
  map_smul' r u := by
    apply Subtype.ext; apply lp.ext; ext m
    change (sobolevWeight s m : ℂ) * ((r : ℂ) * u.coeff m) =
      (r : ℂ) * ((sobolevWeight s m : ℂ) * u.coeff m)
    ring

instance : NormedAddCommGroup (SobolevScalar n s) :=
  NormedAddCommGroup.induced (SobolevScalar n s) (HermSeq n)
    (toHermSeqLinearEquiv n s).toLinearMap (toHermSeqLinearEquiv n s).injective

instance : Inner ℝ (SobolevScalar n s) where
  inner u v := ⟪toHermSeq u, toHermSeq v⟫

instance : InnerProductSpace ℝ (SobolevScalar n s) where
  norm_smul_le r u := by
    change ‖toHermSeq (r • u)‖ ≤ ‖r‖ * ‖toHermSeq u‖
    have h : toHermSeq (r • u) = r • toHermSeq u := (toHermSeqLinearEquiv n s).map_smul r u
    rw [h, norm_smul]
  norm_sq_eq_re_inner u := by
    change ‖toHermSeq u‖ ^ 2 = (⟪toHermSeq u, toHermSeq u⟫ : ℝ)
    exact (real_inner_self_eq_norm_sq (toHermSeq u)).symm
  conj_inner_symm u v := by
    change ⟪toHermSeq v, toHermSeq u⟫ = ⟪toHermSeq u, toHermSeq v⟫
    exact real_inner_comm _ _
  add_left u v w := by
    change ⟪toHermSeq (u + v), toHermSeq w⟫ =
      ⟪toHermSeq u, toHermSeq w⟫ + ⟪toHermSeq v, toHermSeq w⟫
    have h : toHermSeq (u + v) = toHermSeq u + toHermSeq v :=
      (toHermSeqLinearEquiv n s).map_add u v
    rw [h, inner_add_left]
  smul_left u v r := by
    change ⟪toHermSeq (r • u), toHermSeq v⟫ = r * ⟪toHermSeq u, toHermSeq v⟫
    have h : toHermSeq (r • u) = r • toHermSeq u :=
      (toHermSeqLinearEquiv n s).map_smul r u
    rw [h, real_inner_smul_left]

/-- Isometric isomorphism `SobolevScalar n s ≃ₗᵢ[ℝ] HermSeq n`. -/
def toHermSeqEquiv (n : ℕ) (s : ℝ) : SobolevScalar n s ≃ₗᵢ[ℝ] HermSeq n where
  toLinearEquiv := toHermSeqLinearEquiv n s
  norm_map' _ := rfl

instance : CompleteSpace (SobolevScalar n s) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hcu : CauchySeq (fun k => toHermSeqEquiv n s (u k)) :=
      (toHermSeqEquiv n s).isometry.uniformContinuous.comp_cauchySeq hu
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcu
    refine ⟨(toHermSeqEquiv n s).symm y, ?_⟩
    have h1 := (toHermSeqEquiv n s).symm.continuous.continuousAt.tendsto.comp hy
    simpa [Function.comp_def] using h1

theorem norm_def (u : SobolevScalar n s) : ‖u‖ = ‖toHermSeq u‖ := rfl

theorem norm_sq_eq_tsum (u : SobolevScalar n s) :
    ‖u‖ ^ 2 = ∑' m : Freq n, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 := by
  change ‖(toHermSeq u).1‖ ^ 2 = _
  have hp : ‖(toHermSeq u).1‖ ^ 2 = ∑' m : Freq n, ‖(toHermSeq u).1 m‖ ^ 2 := by
    simpa [Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (toHermSeq u).1
  rw [hp]; congr 1; ext m
  change ‖(sobolevWeight s m : ℂ) * u.coeff m‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos s m).le]

theorem summable_weighted_norm_sq (u : SobolevScalar n s) :
    Summable (fun m : Freq n => (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2) := by
  have h := (lp.memℓp (toHermSeq u).1).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine h.congr fun m => ?_
  change ‖(sobolevWeight s m : ℂ) * u.coeff m‖ ^ (2 : ℝ≥0∞).toReal = _
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos s m).le]

theorem inner_eq_tsum (u v : SobolevScalar n s) :
    ⟪u, v⟫ = ∑' m : Freq n, (sobolevWeight s m) ^ 2 * (conj (u.coeff m) * v.coeff m).re := by
  change ⟪toHermSeq u, toHermSeq v⟫ = _
  rw [hermSeq_inner_eq_tsum]
  congr 1; ext m
  change (conj ((sobolevWeight s m : ℂ) * u.coeff m) * ((sobolevWeight s m : ℂ) * v.coeff m)).re = _
  rw [map_mul, Complex.conj_ofReal]
  have hmul : (sobolevWeight s m : ℂ) * conj (u.coeff m) *
      ((sobolevWeight s m : ℂ) * v.coeff m) =
      (((sobolevWeight s m) ^ 2 : ℝ) : ℂ) * (conj (u.coeff m) * v.coeff m) := by
    push_cast; ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Pointwise bound `sobolevWeight s m * ‖u.coeff m‖ ≤ ‖u‖`. -/
theorem weighted_coeff_norm_le (u : SobolevScalar n s) (m : Freq n) :
    sobolevWeight s m * ‖u.coeff m‖ ≤ ‖u‖ := by
  have hsq : (sobolevWeight s m * ‖u.coeff m‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [mul_pow, norm_sq_eq_tsum]
    exact (summable_weighted_norm_sq u).le_tsum m fun k _ => by positivity
  nlinarith [norm_nonneg u, sobolevWeight_pos s m, norm_nonneg (u.coeff m)]

/-- Mean-zero extraction / zeroth Fourier coefficient `u ↦ (u.coeff 0).re`. -/
def meanCLM (n : ℕ) (s : ℝ) : SobolevScalar n s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => (u.coeff 0).re
      map_add' := fun _ _ => by simp
      map_smul' := fun r u => by simp [Complex.mul_re] }
    1
    (fun u => by
      rw [one_mul, Real.norm_eq_abs]
      calc |(u.coeff 0).re| ≤ ‖u.coeff 0‖ := Complex.abs_re_le_norm _
        _ = sobolevWeight s (0 : Freq n) * ‖u.coeff 0‖ := by
          have : sobolevWeight s (0 : Freq n) = 1 := by
            simp [sobolevWeight, freqBracketSq, freqNormSq]
          rw [this, one_mul]
        _ ≤ ‖u‖ := weighted_coeff_norm_le u 0)

/-- Constant function `c ↦ c` inside `SobolevScalar n s`. -/
def constCLM (n : ℕ) (s : ℝ) : ℝ →L[ℝ] SobolevScalar n s :=
  let f : ℝ →ₗ[ℝ] SobolevScalar n s :=
    { toFun := fun c =>
        { coeff := fun m => if m = 0 then (c : ℂ) else 0
          herm := fun m => by
            by_cases hm : m = 0
            · subst hm; simp
            · have : -m ≠ 0 := by simpa using hm
              simp [hm, this]
          memℓp := by
            refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
            refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
            have hne : m ≠ 0 := by simpa using hm
            simp [hne] }
      map_add' := fun a b => by ext m; by_cases hm : m = 0 <;> simp [hm]
      map_smul' := fun r a => by ext m; by_cases hm : m = 0 <;> simp [hm] }
  LinearMap.mkContinuous f 1 fun c => by
    have hsq : ‖f c‖ ^ 2 ≤ (1 * ‖c‖) ^ 2 := by
      rw [norm_sq_eq_tsum, tsum_eq_single (0 : Freq n)]
      · have : sobolevWeight s (0 : Freq n) = 1 := by
          simp [sobolevWeight, freqBracketSq, freqNormSq]
        simp [f, this, Real.norm_eq_abs, sq_abs]
      · intro m hm; simp [f, hm]
    nlinarith [norm_nonneg (f c), norm_nonneg c]

/-- Fourier basis constructor for a complex multiplier `σ : Freq n → ℂ` with `σ(-m) = conj (σ m)`
and `‖σ(m)‖ ≤ C * sobolevWeight (t - s) m`. -/
def multiplierCLM {n : ℕ} {s t : ℝ} (σ : Freq n → ℂ)
    (hσ_herm : ∀ m : Freq n, σ (-m) = conj (σ m))
    (C : ℝ) (hC : 0 ≤ C)
    (hσ_bdd : ∀ m : Freq n, ‖σ m‖ ≤ C * sobolevWeight (t - s) m) :
    SobolevScalar n t →L[ℝ] SobolevScalar n s :=
  let f : SobolevScalar n t →ₗ[ℝ] SobolevScalar n s :=
    { toFun := fun u =>
        { coeff := fun m => σ m * u.coeff m
          herm := fun m => by rw [hσ_herm m, u.herm m, map_mul]
          memℓp := by
            have hle : ∀ m : Freq n,
                ‖(sobolevWeight s m : ℂ) * (σ m * u.coeff m)‖ ≤
                  C * ‖(sobolevWeight t m : ℂ) * u.coeff m‖ := fun m => by
              rw [norm_mul, norm_mul, norm_mul,
                Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (sobolevWeight_pos s m).le,
                Real.norm_of_nonneg (sobolevWeight_pos t m).le]
              have h1 := hσ_bdd m
              have hws : 0 ≤ sobolevWeight s m := (sobolevWeight_pos s m).le
              have hwt : sobolevWeight s m * sobolevWeight (t - s) m = sobolevWeight t m := by
                rw [← sobolevWeight_add]; congr 1; ring
              calc sobolevWeight s m * (‖σ m‖ * ‖u.coeff m‖)
                  ≤ sobolevWeight s m * (C * sobolevWeight (t - s) m * ‖u.coeff m‖) := by
                    gcongr
                _ = C * (sobolevWeight s m * sobolevWeight (t - s) m * ‖u.coeff m‖) := by ring
                _ = C * (sobolevWeight t m * ‖u.coeff m‖) := by rw [hwt]
            refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
            have hbase : Summable (fun m : Freq n =>
                C ^ 2 * ‖(sobolevWeight t m : ℂ) * u.coeff m‖ ^ 2) := by
              have h := (u.memℓp).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
              rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
              exact (h.congr fun m => by simp).mul_left (C ^ 2)
            rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
            refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hbase
            rw [Real.rpow_two]
            have hm := hle m
            nlinarith [norm_nonneg ((sobolevWeight s m : ℂ) * (σ m * u.coeff m)),
              mul_nonneg hC (norm_nonneg ((sobolevWeight t m : ℂ) * u.coeff m))] }
      map_add' := fun u v => by ext m; simp [mul_add]
      map_smul' := fun r u => by ext m; simp; ring }
  LinearMap.mkContinuous f C fun u => by
    have hsq : ‖f u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
      rw [norm_sq_eq_tsum, mul_pow, norm_sq_eq_tsum, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun m => ?_) (summable_weighted_norm_sq _)
        ((summable_weighted_norm_sq u).mul_left (C ^ 2))
      change (sobolevWeight s m) ^ 2 * ‖σ m * u.coeff m‖ ^ 2 ≤
        C ^ 2 * ((sobolevWeight t m) ^ 2 * ‖u.coeff m‖ ^ 2)
      rw [norm_mul, mul_pow]
      have h1 : ‖σ m‖ ^ 2 ≤ C ^ 2 * (sobolevWeight (t - s) m) ^ 2 := by
        nlinarith [hσ_bdd m, norm_nonneg (σ m), mul_nonneg hC (sobolevWeight_pos (t - s) m).le]
      have hwt : (sobolevWeight s m) ^ 2 * (sobolevWeight (t - s) m) ^ 2 =
          (sobolevWeight t m) ^ 2 := by
        rw [← mul_pow, ← sobolevWeight_add]; congr 2; ring
      calc (sobolevWeight s m) ^ 2 * (‖σ m‖ ^ 2 * ‖u.coeff m‖ ^ 2)
          ≤ (sobolevWeight s m) ^ 2 *
              (C ^ 2 * (sobolevWeight (t - s) m) ^ 2 * ‖u.coeff m‖ ^ 2) := by
            gcongr
        _ = C ^ 2 * ((sobolevWeight s m) ^ 2 * (sobolevWeight (t - s) m) ^ 2 *
              ‖u.coeff m‖ ^ 2) := by ring
        _ = C ^ 2 * ((sobolevWeight t m) ^ 2 * ‖u.coeff m‖ ^ 2) := by rw [hwt]
    nlinarith [norm_nonneg (f u), mul_nonneg hC (norm_nonneg u)]

@[simp]
theorem multiplierCLM_coeff {n : ℕ} {s t : ℝ} (σ : Freq n → ℂ)
    (hσ_herm : ∀ m, σ (-m) = conj (σ m)) (C : ℝ) (hC : 0 ≤ C)
    (hσ_bdd : ∀ m, ‖σ m‖ ≤ C * sobolevWeight (t - s) m)
    (u : SobolevScalar n t) (m : Freq n) :
    (multiplierCLM σ hσ_herm C hC hσ_bdd u).coeff m = σ m * u.coeff m := rfl

end SobolevScalar

/-! ### Continuous embedding, Fourier truncation, and Rellich–Kondrachov compactness -/

/-- Continuous inclusion `H^t(𝕋ⁿ) ↪ H^s(𝕋ⁿ)` for `s ≤ t`, with operator norm `≤ 1`. -/
def sobolevEmbed {n : ℕ} {s t : ℝ} (hst : s ≤ t) :
    SobolevScalar n t →L[ℝ] SobolevScalar n s :=
  SobolevScalar.multiplierCLM (fun _ => 1) (fun _ => by simp) 1 zero_le_one fun m => by
    rw [norm_one, one_mul, ← sobolevWeight_zero m]
    exact sobolevWeight_mono (by linarith) m

@[simp]
theorem sobolevEmbed_coeff {n : ℕ} {s t : ℝ} (hst : s ≤ t) (u : SobolevScalar n t) (m : Freq n) :
    (sobolevEmbed hst u).coeff m = u.coeff m := by
  simp [sobolevEmbed]

theorem sobolevEmbed_norm_le_one {n : ℕ} {s t : ℝ} (hst : s ≤ t) :
    ‖sobolevEmbed (n := n) hst‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    have hsq : ‖sobolevEmbed hst u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun m => ?_)
        (SobolevScalar.summable_weighted_norm_sq _) (SobolevScalar.summable_weighted_norm_sq _)
      rw [sobolevEmbed_coeff]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sobolevWeight_pos s m).le (sobolevWeight_mono hst m) 2) (sq_nonneg _)
    rw [one_mul]
    nlinarith [norm_nonneg (sobolevEmbed hst u), norm_nonneg u]

theorem sobolevEmbed_injective {n : ℕ} {s t : ℝ} (hst : s ≤ t) :
    Function.Injective (sobolevEmbed (n := n) hst) := by
  intro u v h
  ext m
  have := congrArg (fun w => w.coeff m) h
  simpa using this

/-- Finite frequency box `[-N, N]^n ⊂ ℤⁿ`. -/
def freqBox (n N : ℕ) : Finset (Freq n) :=
  Fintype.piFinset fun _ : Fin n => Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem mem_freqBox_iff {n N : ℕ} {m : Freq n} :
    m ∈ freqBox n N ↔ ∀ j : Fin n, |m j| ≤ (N : ℤ) := by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem neg_mem_freqBox_iff {n N : ℕ} {m : Freq n} :
    -m ∈ freqBox n N ↔ m ∈ freqBox n N := by
  simp [mem_freqBox_iff]

/-- Finite-rank Fourier truncation `π_N : H^t(𝕋ⁿ) →L[ℝ] H^s(𝕋ⁿ)` onto `[-N, N]^n`. -/
def fourierTrunc {n : ℕ} (s t : ℝ) (N : ℕ) : SobolevScalar n t →L[ℝ] SobolevScalar n s :=
  SobolevScalar.multiplierCLM
    (fun m => if m ∈ freqBox n N then 1 else 0)
    (fun m => by
      by_cases hm : m ∈ freqBox n N
      · rw [ite_eq_left (neg_mem_freqBox_iff.mpr hm), ite_eq_left hm, map_one]
      · rw [ite_eq_right (mt neg_mem_freqBox_iff.mp hm), ite_eq_right hm, map_zero])
    ((freqBracketSq (fun _ : Fin n => (N : ℤ))) ^ (max (s - t) 0 / 2))
    (Real.rpow_nonneg (freqBracketSq_pos _).le _)
    (fun m => by
      by_cases hm : m ∈ freqBox n N
      · rw [ite_eq_left hm, norm_one]
        have hfn : freqNormSq m ≤ freqNormSq (fun _ : Fin n => (N : ℤ)) :=
          Finset.sum_le_sum fun j _ => by
            have hj := mem_freqBox_iff.mp hm j
            have h1 : (m j : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
              have hN : |(m j : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hj
              nlinarith [sq_abs (m j : ℝ), abs_nonneg (m j : ℝ), Nat.cast_nonneg (α := ℝ) N]
            exact h1
        have hfb : freqBracketSq m ≤ freqBracketSq (fun _ : Fin n => (N : ℤ)) := by
          unfold freqBracketSq; nlinarith [sq_nonneg (2 * Real.pi)]
        have h1 : 1 ≤ (freqBracketSq (fun _ : Fin n => (N : ℤ))) ^ (max (s - t) 0 / 2) *
            sobolevWeight (t - s) m := by
          have hsub : (freqBracketSq m) ^ ((s - t) / 2) ≤
              (freqBracketSq (fun _ : Fin n => (N : ℤ))) ^ (max (s - t) 0 / 2) := by
            calc (freqBracketSq m) ^ ((s - t) / 2)
                ≤ (freqBracketSq m) ^ (max (s - t) 0 / 2) :=
                  Real.rpow_le_rpow_of_exponent_le (freqBracketSq_ge_one m)
                    (by linarith [le_max_left (s - t) 0])
              _ ≤ (freqBracketSq (fun _ : Fin n => (N : ℤ))) ^ (max (s - t) 0 / 2) :=
                  Real.rpow_le_rpow (freqBracketSq_pos m).le hfb
                    (by linarith [le_max_right (s - t) 0])
          calc (1 : ℝ) = (freqBracketSq m) ^ ((s - t) / 2) * sobolevWeight (t - s) m := by
                rw [sobolevWeight, ← Real.rpow_add (freqBracketSq_pos m),
                  show (s - t) / 2 + (t - s) / 2 = 0 by ring, Real.rpow_zero]
            _ ≤ _ := mul_le_mul_of_nonneg_right hsub (sobolevWeight_pos (t - s) m).le
        exact h1
      · rw [ite_eq_right hm, norm_zero]
        exact mul_nonneg (Real.rpow_nonneg (freqBracketSq_pos _).le _)
          (sobolevWeight_pos (t - s) m).le)

@[simp]
theorem fourierTrunc_coeff {n : ℕ} (s t : ℝ) (N : ℕ) (u : SobolevScalar n t) (m : Freq n) :
    (fourierTrunc s t N u).coeff m = if m ∈ freqBox n N then u.coeff m else 0 := by
  simp only [fourierTrunc, SobolevScalar.multiplierCLM_coeff]
  by_cases hm : m ∈ freqBox n N <;> simp [hm]

theorem fourierTrunc_isCompact {n : ℕ} (s t : ℝ) (N : ℕ) :
    IsCompactOperator (fourierTrunc (n := n) s t N) := by
  let S : Submodule ℝ (SobolevScalar n s) :=
    { carrier := {w | ∀ m : Freq n, m ∉ freqBox n N → w.coeff m = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb m hm => by simp [ha m hm, hb m hm]
      smul_mem' := fun r _ ha m hm => by simp [ha m hm] }
  let φ : ↥S →ₗ[ℝ] (freqBox n N → ℂ) :=
    { toFun := fun w m => w.1.coeff m.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ_inj : Function.Injective φ := fun u v h => by
    apply Subtype.ext; ext m
    by_cases hm : m ∈ freqBox n N
    · exact congrFun h ⟨m, hm⟩
    · rw [u.2 m hm, v.2 m hm]
  have : FiniteDimensional ℝ ↥S := by
    let _ : Module.Finite ℝ (freqBox n N → ℂ) := inferInstance
    exact FiniteDimensional.of_injective φ hφ_inj
  have hrange : LinearMap.range (fourierTrunc (n := n) s t N).toLinearMap ≤ S := by
    rintro _ ⟨u, rfl⟩ m hm
    simp [hm]
  have : FiniteDimensional ℝ (LinearMap.range (fourierTrunc (n := n) s t N).toLinearMap) :=
    Submodule.finiteDimensional_of_le hrange
  let T : SobolevScalar n t →L[ℝ] ↥S :=
    (fourierTrunc s t N).codRestrict S fun u m hm => by simp [hm]
  have hT_id : IsCompactOperator (id : ↥S → ↥S) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := ↥S)).mpr inferInstance
  have hT : IsCompactOperator (T : SobolevScalar n t → ↥S) := hT_id.comp_clm T
  have hcomp : IsCompactOperator (S.subtypeL.comp T : SobolevScalar n t → SobolevScalar n s) :=
    hT.clm_comp S.subtypeL
  exact hcomp

/-- Exact operator-norm tail bound for Fourier truncation on `H^t ↪ H^s` (`s ≤ t`). -/
theorem norm_sobolevEmbed_sub_fourierTrunc_le {n : ℕ} {s t : ℝ} (hst : s ≤ t) (N : ℕ) :
    ‖sobolevEmbed (n := n) hst - fourierTrunc s t N‖ ≤
      (1 + (2 * Real.pi) ^ 2 * (N + 1 : ℝ) ^ 2) ^ (-(t - s) / 2) := by
  set B : ℝ := (1 + (2 * Real.pi) ^ 2 * (N + 1 : ℝ) ^ 2) ^ (-(t - s) / 2)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  let D : SobolevScalar n t →L[ℝ] SobolevScalar n s :=
    sobolevEmbed (n := n) hst - fourierTrunc (n := n) s t N
  have hsub_apply : ∀ u : SobolevScalar n t,
      D u = sobolevEmbed (n := n) hst u - fourierTrunc (n := n) s t N u :=
    fun _ => rfl
  refine ContinuousLinearMap.opNorm_le_bound D hB_pos.le fun u => ?_
  have hsq : ‖D u‖ ^ 2 ≤ (B * ‖u‖) ^ 2 := by
    rw [SobolevScalar.norm_sq_eq_tsum, mul_pow, SobolevScalar.norm_sq_eq_tsum, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun m => ?_)
      (SobolevScalar.summable_weighted_norm_sq _)
      ((SobolevScalar.summable_weighted_norm_sq u).mul_left (B ^ 2))
    rw [hsub_apply, SobolevScalar.sub_coeff, sobolevEmbed_coeff,
      fourierTrunc_coeff]
    by_cases hm : m ∈ freqBox n N
    · rw [ite_eq_left hm, sub_self, norm_zero]
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      exact mul_nonneg (sq_nonneg B) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · rw [ite_eq_right hm, sub_zero]
      rw [mem_freqBox_iff] at hm; push Not at hm
      rcases hm with ⟨j, hj⟩
      have hcoord : (N + 1 : ℝ) ^ 2 ≤ freqNormSq m := by
        have h1 : (N + 1 : ℝ) ≤ |(m j : ℝ)| := by exact_mod_cast (Int.add_one_le_of_lt hj)
        have h2 : (N + 1 : ℝ) ^ 2 ≤ (m j : ℝ) ^ 2 := by nlinarith [sq_abs (m j : ℝ)]
        exact h2.trans
          (Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      have hfb : 1 + (2 * Real.pi) ^ 2 * (N + 1 : ℝ) ^ 2 ≤ freqBracketSq m := by
        unfold freqBracketSq; nlinarith [sq_nonneg (2 * Real.pi)]
      have hw_le : (sobolevWeight s m) ^ 2 ≤ B ^ 2 * (sobolevWeight t m) ^ 2 := by
        rw [sobolevWeight_sq, sobolevWeight_sq]
        have hBsq : B ^ 2 = (1 + (2 * Real.pi) ^ 2 * (N + 1 : ℝ) ^ 2) ^ (-(t - s)) := by
          dsimp [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        rw [hBsq]
        have hmono : (freqBracketSq m) ^ (-(t - s)) ≤
            (1 + (2 * Real.pi) ^ 2 * (N + 1 : ℝ) ^ 2) ^ (-(t - s)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hfb (by linarith)
        calc (freqBracketSq m) ^ s
            = (freqBracketSq m) ^ (-(t - s)) * (freqBracketSq m) ^ t := by
              rw [← Real.rpow_add (freqBracketSq_pos m)]; congr 1; ring
          _ ≤ (1 + (2 * Real.pi) ^ 2 * (N + 1 : ℝ) ^ 2) ^ (-(t - s)) *
                (freqBracketSq m) ^ t :=
              mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (freqBracketSq_pos m).le _)
      nlinarith [sq_nonneg ‖u.coeff m‖]
  nlinarith [norm_nonneg (D u),
    mul_nonneg hB_pos.le (norm_nonneg u)]

/-- **Rellich–Kondrachov compactness** on `𝕋ⁿ`: `H^t(𝕋ⁿ) ↪ H^s(𝕋ⁿ)` is compact for all `s < t`. -/
theorem sobolevEmbed_isCompact {n : ℕ} {s t : ℝ} (hst : s < t) :
    IsCompactOperator (sobolevEmbed (n := n) hst.le) := by
  have htend_base : Tendsto (fun N : ℕ => (1 : ℝ) + (2 * Real.pi) ^ 2 * (N + 1 : ℝ) ^ 2)
      atTop atTop := by
    refine tendsto_atTop_add_const_left atTop (1 : ℝ) ?_
    refine Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2) ?_
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  have htend_zero : Tendsto
      (fun N : ℕ => (1 + (2 * Real.pi) ^ 2 * (N + 1 : ℝ) ^ 2) ^ (-(t - s) / 2))
      atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < (t - s) / 2)).comp htend_base).congr fun N => by
      dsimp only [Function.comp_apply]
      congr 1; ring
  have hnorm_tend : Tendsto
      (fun N : ℕ => ‖fourierTrunc (n := n) s t N - sobolevEmbed hst.le‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (fun N => by rw [norm_sub_rev]; exact norm_sobolevEmbed_sub_fourierTrunc_le hst.le N)
      htend_zero
  exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend)
    (Filter.Eventually.of_forall fun N => fourierTrunc_isCompact s t N)

/-- Density of finite Fourier truncations in `H^s(𝕋ⁿ)`. -/
theorem fourierTrunc_tendsto_self {n : ℕ} (s : ℝ) (u : SobolevScalar n s) :
    Tendsto (fun N : ℕ => fourierTrunc s s N u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htail : ∀ N : ℕ, ‖fourierTrunc s s N u - u‖ ^ 2 =
      ∑' m : Freq n,
        if m ∈ freqBox n N then 0 else (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 := fun N => by
    rw [SobolevScalar.norm_sq_eq_tsum]
    congr 1; ext m
    rw [SobolevScalar.sub_coeff, fourierTrunc_coeff]
    by_cases hm : m ∈ freqBox n N <;> simp [hm]
  have hsum : Summable (fun m : Freq n => (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2) :=
    SobolevScalar.summable_weighted_norm_sq u
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin : ∃ F : Finset (Freq n),
      (∑' m : Freq n, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2) -
      ∑ m ∈ F, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 < ε ^ 2 := by
    have h := hsum.hasSum
    change Tendsto (fun F : Finset (Freq n) =>
      ∑ m ∈ F, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2) atTop
      (𝓝 (∑' m : Freq n, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2)) at h
    rw [Metric.tendsto_atTop] at h
    obtain ⟨F, hF⟩ := h (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨F, ?_⟩
    have hle : ∑ m ∈ F, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 ≤
        ∑' m : Freq n, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 :=
      hsum.sum_le_tsum F fun _ _ => by positivity
    have hd := hF F le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)] at hd
    linarith
  rcases hfin with ⟨F, hF⟩
  let N : ℕ := F.sup fun m => (Finset.univ : Finset (Fin n)).sup fun j => (m j).natAbs
  refine ⟨N, fun M hM => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hsub : F ⊆ freqBox n M := fun m hm =>
    mem_freqBox_iff.mpr fun j => by
      have h1 : (m j).natAbs ≤ (Finset.univ : Finset (Fin n)).sup fun j' => (m j').natAbs :=
        Finset.le_sup (f := fun j' : Fin n => (m j').natAbs) (Finset.mem_univ j)
      have h2 : ((Finset.univ : Finset (Fin n)).sup fun j' => (m j').natAbs) ≤ N :=
        Finset.le_sup (f := fun m' => (Finset.univ : Finset (Fin n)).sup fun j' => (m' j').natAbs)
          hm
      have h3 : (m j).natAbs ≤ M := (h1.trans h2).trans hM
      have h4 : |m j| = ((m j).natAbs : ℤ) := Int.abs_eq_natAbs (m j)
      omega
  have hsq : ‖fourierTrunc s s M u - u‖ ^ 2 ≤
      (∑' m : Freq n, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2) -
      ∑ m ∈ F, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 := by
    rw [htail M]
    have hsplit : ∑' m : Freq n, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 =
        (∑ m ∈ freqBox n M, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2) +
        (∑' m : Freq n,
          if m ∈ freqBox n M then 0 else (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2) := by
      have hs1 : Summable (fun m : Freq n =>
          if m ∈ freqBox n M then (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 else 0) :=
        hsum.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
          (fun m => by split_ifs <;> [exact le_rfl; positivity])
      have hs2 : Summable (fun m : Freq n =>
          if m ∈ freqBox n M then 0 else (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2) :=
        hsum.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
          (fun m => by split_ifs <;> [positivity; exact le_rfl])
      have hfsum : (∑' m : Freq n,
          if m ∈ freqBox n M then (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 else 0) =
          ∑ m ∈ freqBox n M, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 := by
        rw [tsum_eq_sum (s := freqBox n M)]
        · exact Finset.sum_congr rfl fun m hm => ite_eq_left hm
        · intro m hm; exact ite_eq_right hm
      rw [← hfsum, ← hs1.tsum_add hs2]
      congr 1; ext m; by_cases hm : m ∈ freqBox n M <;> simp [hm]
    have hF_le : ∑ m ∈ F, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 ≤
        ∑ m ∈ freqBox n M, (sobolevWeight s m) ^ 2 * ‖u.coeff m‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    linarith
  nlinarith [norm_nonneg (fourierTrunc s s M u - u)]

/-- `sobolevEmbed hst` has dense range (since finite Fourier truncations lie in `H^t`). -/
theorem sobolevEmbed_denseRange {n : ℕ} {s t : ℝ} (hst : s ≤ t) :
    DenseRange (sobolevEmbed (n := n) hst) := by
  intro u
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (fourierTrunc_tendsto_self s u)) ε hε
  refine ⟨fourierTrunc t s N (sobolevEmbed (by linarith : s ≤ s) u), ?_⟩
  have hval : sobolevEmbed hst (fourierTrunc t s N (sobolevEmbed le_rfl u)) =
      fourierTrunc s s N u := by
    ext m; simp
  rw [hval, dist_comm]
  exact hN N le_rfl

/-! ### Bridge to `L²(UnitAddTorus (Fin n); ℝ)` -/

/-- On `UnitAddCircle = ℝ/ℤ`, `AddCircle.haarAddCircle` equals the global `volume`. -/
theorem unitAddCircle_haar_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  rw [ENNReal.ofReal_one, one_smul] at h
  exact h.symm

instance instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [← unitAddCircle_haar_eq_volume]
  infer_instance

/-- Canonical unit Haar probability measure on `𝕋ⁿ = UnitAddTorus (Fin n)` using Mathlib's
standard global `MeasureSpace` (no private local instance diamond). -/
abbrev torusMeasure (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  (volume : Measure (UnitAddTorus (Fin n)))

/-- Fourier monomial `mFourier m` viewed in `Lp ℂ 2 (torusMeasure n)`. -/
def torusFourierLp (n : ℕ) (m : Freq n) : Lp ℂ 2 (torusMeasure n) :=
  ContinuousMap.toLp (E := ℂ) 2 (torusMeasure n) ℂ (UnitAddTorus.mFourier m)

theorem coeFn_torusFourierLp (n : ℕ) (m : Freq n) :
    torusFourierLp n m =ᵐ[torusMeasure n] UnitAddTorus.mFourier m :=
  ContinuousMap.coeFn_toLp (torusMeasure n) (UnitAddTorus.mFourier m)

theorem orthonormal_torusFourierLp (n : ℕ) : Orthonormal ℂ (torusFourierLp n) := by
  rw [orthonormal_iff_ite]
  intro m k
  change inner ℂ (ContinuousMap.toLp (E := ℂ) 2 (torusMeasure n) ℂ (UnitAddTorus.mFourier m))
    (ContinuousMap.toLp (E := ℂ) 2 (torusMeasure n) ℂ (UnitAddTorus.mFourier k)) = _
  rw [ContinuousMap.inner_toLp]
  simp_rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add]
  split_ifs with h
  · rw [h, add_neg_cancel, UnitAddTorus.mFourier_zero]
    simp [integral_const]
  · simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h1 := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))) (m i) (k i)
    rw [ite_eq_right hi, ContinuousMap.inner_toLp] at h1
    rw [unitAddCircle_haar_eq_volume] at h1
    change ∫ x : AddCircle (1 : ℝ), fourier (k i + -m i) x ∂volume = 0
    simpa only [← fourier_neg, ← fourier_add] using h1

theorem span_torusFourierLp_closure_eq_top (n : ℕ) :
    (Submodule.span ℂ (Set.range (torusFourierLp n))).topologicalClosure = ⊤ := by
  have h := (ContinuousMap.toLp_denseRange ℂ (torusMeasure n) ℂ
      (by simp : (2 : ℝ≥0∞) ≠ ∞)).topologicalClosure_map_submodule
      (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin n))
  rw [Submodule.map_span] at h
  have hrange : (⇑(ContinuousMap.toLp (E := ℂ) 2 (torusMeasure n) ℂ).toLinearMap) ''
      Set.range (UnitAddTorus.mFourier (d := Fin n)) = Set.range (torusFourierLp n) := by
    rw [← Set.range_comp]; rfl
  rw [hrange] at h
  exact h

/-- Global-`volume` Hilbert basis `{mFourier m}` of `L²(𝕋ⁿ; ℂ)`. -/
def torusFourierBasis (n : ℕ) : HilbertBasis (Freq n) ℂ (Lp ℂ 2 (torusMeasure n)) :=
  HilbertBasis.mk (orthonormal_torusFourierLp n) (span_torusFourierLp_closure_eq_top n).ge

@[simp]
theorem coe_torusFourierBasis (n : ℕ) : ⇑(torusFourierBasis n) = torusFourierLp n :=
  HilbertBasis.coe_mk _ _

/-- Helper rewriting `torusFourierBasis.repr` as an explicit integral over `torusMeasure n`. -/
private theorem torusFourierBasis_repr_integral (n : ℕ) (f : Lp ℂ 2 (torusMeasure n))
    (m : Freq n) :
    (torusFourierBasis n).repr f m =
      ∫ t, UnitAddTorus.mFourier (-m) t • f t ∂(torusMeasure n) := by
  rw [(torusFourierBasis n).repr_apply_apply f m, MeasureTheory.L2.inner_def,
    coe_torusFourierBasis]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_torusFourierLp n m] with _ ht
  rw [RCLike.inner_apply, ht, ← UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]

/-- `m`-th Fourier coefficient on `𝕋ⁿ` with respect to the canonical global Haar measure
`torusMeasure n`. -/
def torusFourierCoeff (n : ℕ) (f : UnitAddTorus (Fin n) → ℂ) (m : Freq n) : ℂ :=
  ∫ t, UnitAddTorus.mFourier (-m) t • f t ∂(torusMeasure n)

theorem torusFourierBasis_repr (n : ℕ) (f : Lp ℂ 2 (torusMeasure n)) (m : Freq n) :
    (torusFourierBasis n).repr f m =
      torusFourierCoeff n (f : UnitAddTorus (Fin n) → ℂ) m :=
  torusFourierBasis_repr_integral n f m

/-- Embed `L²(𝕋ⁿ; ℝ)` isometrically into `L²(𝕋ⁿ; ℂ)`. -/
def torusRealToComplex (n : ℕ) : Lp ℝ 2 (torusMeasure n) →ₗᵢ[ℝ] Lp ℂ 2 (torusMeasure n) where
  toFun f := Complex.ofRealCLM.compLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (f + g),
      Lp.coeFn_add f g,
      Lp.coeFn_add (Complex.ofRealCLM.compLp f) (Complex.ofRealCLM.compLp g),
      Complex.ofRealCLM.coeFn_compLp f,
      Complex.ofRealCLM.coeFn_compLp g] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3]
    simp only [Pi.add_apply, h4, h5, map_add]
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (r • f),
      Lp.coeFn_smul r f,
      Lp.coeFn_smul r (Complex.ofRealCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp f] with x h1 h2 h3 h4
    rw [h1, h2]
    simp only [RingHom.id_apply, h3, Pi.smul_apply, h4, map_smul]
  norm_map' f := by
    change ‖Complex.ofRealCLM.compLp f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    have hnorm : ∀ᵐ x ∂(torusMeasure n),
        ‖(Complex.ofRealCLM.compLp f : UnitAddTorus (Fin n) → ℂ) x‖ =
          ‖(f : UnitAddTorus (Fin n) → ℝ) x‖ := by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
      rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hnorm)

@[simp]
theorem torusRealToComplex_apply (n : ℕ) (f : Lp ℝ 2 (torusMeasure n)) :
    torusRealToComplex n f = Complex.ofRealCLM.compLp f := rfl

/-- Map `L²(𝕋ⁿ; ℝ)` isometrically into `HermSeq n`. -/
def torusToHermSeq (n : ℕ) : Lp ℝ 2 (torusMeasure n) →ₗᵢ[ℝ] HermSeq n where
  toFun f :=
    ⟨(torusFourierBasis n).repr (torusRealToComplex n f), fun m => by
      have hlhs := torusFourierBasis_repr_integral n (torusRealToComplex n f) (-m)
      have hrhs := torusFourierBasis_repr_integral n (torusRealToComplex n f) m
      change (torusFourierBasis n).repr (torusRealToComplex n f) (-m) =
        conj ((torusFourierBasis n).repr (torusRealToComplex n f) m)
      rw [hlhs, hrhs, neg_neg, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with t ht
      have htc : torusRealToComplex n f t = (f t : ℂ) := by
        rw [torusRealToComplex_apply]; exact ht
      rw [htc, smul_eq_mul, smul_eq_mul, map_mul,
        ← UnitAddTorus.mFourier_neg, neg_neg, Complex.conj_ofReal]⟩
  map_add' f g := by
    apply Subtype.ext
    change (torusFourierBasis n).repr (torusRealToComplex n (f + g)) = _
    rw [map_add, map_add]; rfl
  map_smul' r f := by
    apply Subtype.ext
    change (torusFourierBasis n).repr (torusRealToComplex n (r • f)) = _
    rw [map_smul, ← algebraMap_smul ℂ r, map_smul, algebraMap_smul]
    rfl
  norm_map' f := by
    change ‖(torusFourierBasis n).repr (torusRealToComplex n f)‖ = ‖f‖
    rw [LinearIsometryEquiv.norm_map, (torusRealToComplex n).norm_map]

theorem torusToHermSeq_surjective (n : ℕ) : Function.Surjective (torusToHermSeq n) := fun c => by
  let gC : Lp ℂ 2 (torusMeasure n) := (torusFourierBasis n).repr.symm c.1
  let gR : Lp ℝ 2 (torusMeasure n) := Complex.reCLM.compLp gC
  have hconj_eq : Complex.conjCLE.toContinuousLinearMap.compLp gC = gC := by
    apply (torusFourierBasis n).repr.injective
    apply lp.ext; ext m
    have h1 : (torusFourierBasis n).repr
        (Complex.conjCLE.toContinuousLinearMap.compLp gC) m =
        conj ((torusFourierBasis n).repr gC (-m)) := by
      rw [torusFourierBasis_repr_integral, torusFourierBasis_repr_integral, neg_neg,
        ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp gC] with t ht
      rw [ht, smul_eq_mul, smul_eq_mul, map_mul, ← UnitAddTorus.mFourier_neg]
      simp
    rw [h1]
    have hrepr : ∀ k, (torusFourierBasis n).repr gC k = c.1 k := fun k => by
      change ((torusFourierBasis n).repr ((torusFourierBasis n).repr.symm c.1)) k = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    rw [hrepr (-m), hrepr m, c.2 m, Complex.conj_conj]
  have htoC : torusRealToComplex n gR = gC := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp gR,
      Complex.reCLM.coeFn_compLp gC,
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLp gC,
      Lp.ext_iff.mp hconj_eq] with t ht1 ht2 ht3 ht4
    have htc : torusRealToComplex n gR t = (gR t : ℂ) := by
      rw [torusRealToComplex_apply]; exact ht1
    rw [htc, ht2, Complex.reCLM_apply]
    have hreal : conj (gC t) = gC t := by
      exact ht3.symm.trans ht4
    exact Complex.conj_eq_iff_re.mp hreal
  refine ⟨gR, ?_⟩
  apply Subtype.ext
  change (torusFourierBasis n).repr (torusRealToComplex n gR) = c.1
  rw [htoC, LinearIsometryEquiv.apply_symm_apply]

/-- Isometric isomorphism `L²(𝕋ⁿ; ℝ) ≃ₗᵢ[ℝ] SobolevScalar n 0` via `torusFourierBasis n`. -/
def torusL2Equiv (n : ℕ) : Lp ℝ 2 (torusMeasure n) ≃ₗᵢ[ℝ] SobolevScalar n 0 :=
  (LinearIsometryEquiv.ofSurjective (torusToHermSeq n) (torusToHermSeq_surjective n)).trans
    (SobolevScalar.toHermSeqEquiv n 0).symm

theorem torusL2Equiv_coeff (n : ℕ) (f : Lp ℝ 2 (torusMeasure n)) (m : Freq n) :
    (torusL2Equiv n f).coeff m =
      torusFourierCoeff n (Complex.ofRealCLM.compLp f) m := by
  change ((sobolevWeight 0 m)⁻¹ : ℂ) *
      ((torusFourierBasis n).repr (torusRealToComplex n f)) m = _
  rw [sobolevWeight_zero, Complex.ofReal_one, inv_one, one_mul, torusFourierBasis_repr,
    torusRealToComplex_apply]

/-! ### Spectral partial derivatives, scalar Laplacian, and scalar Green's operator -/

/-- Spectral partial derivative `∂_j : H^t(𝕋ⁿ) →L[ℝ] H^s(𝕋ⁿ)` for `s + 1 ≤ t`, multiplying the
`m`-th Fourier coefficient by `2π i m_j`. -/
def partialDeriv (n : ℕ) (j : Fin n) (s t : ℝ) (hst : s + 1 ≤ t := by linarith) :
    SobolevScalar n t →L[ℝ] SobolevScalar n s :=
  SobolevScalar.multiplierCLM
    (fun m => ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I)
    (fun m => by
      simp only [Pi.neg_apply, Int.cast_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring)
    1 zero_le_one
    (fun m => by
      rw [one_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact (two_pi_mul_coord_le_sobolevWeight_one j m).trans
        (sobolevWeight_mono (by linarith) m))

@[simp]
theorem partialDeriv_coeff (n : ℕ) (j : Fin n) (s t : ℝ) (hst : s + 1 ≤ t)
    (u : SobolevScalar n t) (m : Freq n) :
    (partialDeriv n j s t hst u).coeff m =
      ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * u.coeff m := rfl

/-- Partial derivatives commute: `∂_i (∂_j u) = ∂_j (∂_i u)`. -/
theorem partialDeriv_comm (n : ℕ) (i j : Fin n) (s : ℝ) (u : SobolevScalar n (s + 2)) :
    partialDeriv n i s (s + 1) (by linarith)
      (partialDeriv n j (s + 1) (s + 2) (by linarith) u) =
    partialDeriv n j s (s + 1) (by linarith)
      (partialDeriv n i (s + 1) (s + 2) (by linarith) u) := by
  ext m
  simp only [partialDeriv_coeff]
  ring

/-- Exact `H¹` norm decomposition: `‖u‖_{H¹}² = ‖u‖_{L²}² + ∑ j, ‖∂_j u‖_{L²}²`. -/
theorem norm_H1_sq_eq (n : ℕ) (u : SobolevScalar n 1) :
    ‖u‖ ^ 2 =
      ‖sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 +
      ∑ j : Fin n, ‖partialDeriv n j 0 1 (by norm_num) u‖ ^ 2 := by
  rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
  have hsum_j : ∑ j : Fin n, ‖partialDeriv n j 0 1 (by norm_num) u‖ ^ 2 =
      ∑' m : Freq n, (2 * Real.pi) ^ 2 * freqNormSq m * ‖u.coeff m‖ ^ 2 := by
    simp_rw [SobolevScalar.norm_sq_eq_tsum]
    rw [← Summable.tsum_finsetSum (fun j _ => SobolevScalar.summable_weighted_norm_sq _)]
    congr 1; ext m
    rw [freqNormSq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sobolevWeight_zero, one_pow, one_mul, partialDeriv_coeff, norm_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hsum_j, ← Summable.tsum_add (SobolevScalar.summable_weighted_norm_sq _)
    (by
      have h : Summable (fun m : Freq n =>
          ∑ j : Fin n, (sobolevWeight 0 m) ^ 2 *
            ‖(partialDeriv n j 0 1 (by norm_num) u).coeff m‖ ^ 2) :=
        summable_sum fun j _ => SobolevScalar.summable_weighted_norm_sq _
      refine h.congr fun m => ?_
      rw [freqNormSq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sobolevWeight_zero, one_pow, one_mul, partialDeriv_coeff, norm_mul, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring)]
  congr 1; ext m
  rw [sobolevWeight_one_sq, sobolevWeight_zero, one_pow, one_mul, sobolevEmbed_coeff,
    freqBracketSq]
  ring

/-- Skew-symmetry of `∂_j` in `L²(𝕋ⁿ)`: `⟪∂_j u, v⟫_{L²} = -⟪u, ∂_j v⟫_{L²}`. -/
theorem partialDeriv_skew (n : ℕ) (j : Fin n) (u v : SobolevScalar n 1) :
    ⟪partialDeriv n j 0 1 (by norm_num) u, sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) v⟫ =
      -⟪sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) u, partialDeriv n j 0 1 (by norm_num) v⟫ := by
  rw [SobolevScalar.inner_eq_tsum, SobolevScalar.inner_eq_tsum, ← tsum_neg]
  congr 1; ext m
  simp only [sobolevWeight_zero, one_pow, one_mul, partialDeriv_coeff, sobolevEmbed_coeff,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h1 : (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * (-Complex.I) * conj (u.coeff m) * v.coeff m) =
      -(((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (conj (u.coeff m) * v.coeff m)) := by
    ring
  have h2 : conj (u.coeff m) * (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * v.coeff m) =
      ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (conj (u.coeff m) * v.coeff m) := by
    ring
  rw [h1, h2, Complex.neg_re]

/-- Flat scalar Laplacian `Δ_0 = -∑ j, ∂_j² : H^{s+2}(𝕋ⁿ) →L[ℝ] H^s(𝕋ⁿ)` with Fourier symbol
`(2π)² |m|²`. -/
def scalarLaplacianFlat (n : ℕ) (s : ℝ) :
    SobolevScalar n (s + 2) →L[ℝ] SobolevScalar n s :=
  SobolevScalar.multiplierCLM
    (fun m => (((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ))
    (fun m => by rw [freqNormSq_neg, Complex.conj_ofReal])
    1 zero_le_one
    (fun m => by
      rw [one_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (freqNormSq_nonneg m)),
        show s + 2 - s = 2 by ring, sobolevWeight, show (2 : ℝ) / 2 = 1 by norm_num,
        Real.rpow_one, freqBracketSq]
      linarith)

@[simp]
theorem scalarLaplacianFlat_coeff (n : ℕ) (s : ℝ) (u : SobolevScalar n (s + 2)) (m : Freq n) :
    (scalarLaplacianFlat n s u).coeff m =
      (((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) * u.coeff m := rfl

theorem scalarLaplacianFlat_eq_neg_sum_deriv (n : ℕ) (s : ℝ) (u : SobolevScalar n (s + 2)) :
    scalarLaplacianFlat n s u =
      -∑ j : Fin n,
        partialDeriv n j s (s + 1) (by linarith)
          (partialDeriv n j (s + 1) (s + 2) (by linarith) u) := by
  ext m
  have hsum : (∑ j : Fin n,
        partialDeriv n j s (s + 1) (by linarith)
          (partialDeriv n j (s + 1) (s + 2) (by linarith) u)).coeff m =
      ∑ j : Fin n,
        (partialDeriv n j s (s + 1) (by linarith)
          (partialDeriv n j (s + 1) (s + 2) (by linarith) u)).coeff m := by
    have haux : ∀ (F : Finset (Fin n)) (g : Fin n → SobolevScalar n s),
        (∑ j ∈ F, g j).coeff m = ∑ j ∈ F, (g j).coeff m := fun F g => by
      induction F using Finset.induction with
      | empty => simp
      | @insert a F' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SobolevScalar.add_coeff, ih]
    exact haux Finset.univ _
  rw [scalarLaplacianFlat_coeff, SobolevScalar.neg_coeff, hsum, freqNormSq]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialDeriv_coeff, partialDeriv_coeff]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  calc (2 * (Real.pi : ℂ)) ^ 2 * (m j : ℂ) ^ 2 * u.coeff m
      = -((2 * (Real.pi : ℂ) * (m j : ℂ)) * (2 * (Real.pi : ℂ) * (m j : ℂ)) * (-1) * u.coeff m) :=
        by ring
    _ = -(2 * (Real.pi : ℂ) * (m j : ℂ) * Complex.I *
          (2 * (Real.pi : ℂ) * (m j : ℂ) * Complex.I * u.coeff m)) := by
        rw [← hI]; ring

/-- Flat scalar Green's operator `G : H^s(𝕋ⁿ) →L[ℝ] H^{s+2}(𝕋ⁿ)` with Fourier symbol
`((2π)² |m|²)⁻¹` for `m ≠ 0` and `0` for `m = 0`. -/
def scalarGreenFlat (n : ℕ) (s : ℝ) :
    SobolevScalar n s →L[ℝ] SobolevScalar n (s + 2) :=
  SobolevScalar.multiplierCLM
    (fun m => if m = 0 then 0 else ((((2 * Real.pi) ^ 2 * freqNormSq m)⁻¹ : ℝ) : ℂ))
    (fun m => by
      by_cases hm : m = 0
      · subst hm; simp
      · have hneg : -m ≠ 0 := by simpa using hm
        rw [ite_eq_right hneg, ite_eq_right hm, freqNormSq_neg, Complex.conj_ofReal])
    (1 + (2 * Real.pi)⁻¹ ^ 2)
    (by positivity)
    (fun m => by
      by_cases hm : m = 0
      · subst hm
        rw [ite_eq_left rfl, norm_zero]
        exact mul_nonneg (by positivity) (sobolevWeight_pos _ _).le
      · rw [ite_eq_right hm, Complex.norm_real]
        have hpos : 0 < (2 * Real.pi) ^ 2 * freqNormSq m :=
          mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (freqNormSq_ge_one_of_ne_zero hm))
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        have hge : 1 ≤ freqNormSq m := freqNormSq_ge_one_of_ne_zero hm
        have hwt : sobolevWeight (s - (s + 2)) m = (freqBracketSq m)⁻¹ := by
          rw [show s - (s + 2) = -2 by ring, sobolevWeight, show (-2 : ℝ) / 2 = -1 by norm_num,
            Real.rpow_neg_one]
        rw [hwt, inv_le_iff_one_le_mul₀ hpos]
        have hfb_pos : 0 < freqBracketSq m := freqBracketSq_pos m
        have hgoal : freqBracketSq m ≤
            (1 + (2 * Real.pi)⁻¹ ^ 2) * ((2 * Real.pi) ^ 2 * freqNormSq m) := by
          rw [freqBracketSq]
          have hpi : (2 * Real.pi)⁻¹ ^ 2 * (2 * Real.pi) ^ 2 = 1 := by
            field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)]
          nlinarith [hge, hpi]
        calc (1 : ℝ) = (freqBracketSq m)⁻¹ * freqBracketSq m := (inv_mul_cancel₀ hfb_pos.ne').symm
          _ ≤ (freqBracketSq m)⁻¹ *
                ((1 + (2 * Real.pi)⁻¹ ^ 2) * ((2 * Real.pi) ^ 2 * freqNormSq m)) :=
              mul_le_mul_of_nonneg_left hgoal (inv_nonneg.mpr hfb_pos.le)
          _ = (1 + (2 * Real.pi)⁻¹ ^ 2) * (freqBracketSq m)⁻¹ *
                ((2 * Real.pi) ^ 2 * freqNormSq m) := by ring)

@[simp]
theorem scalarGreenFlat_coeff (n : ℕ) (s : ℝ) (u : SobolevScalar n s) (m : Freq n) :
    (scalarGreenFlat n s u).coeff m =
      if m = 0 then 0 else ((((2 * Real.pi) ^ 2 * freqNormSq m)⁻¹ : ℝ) : ℂ) * u.coeff m := by
  simp only [scalarGreenFlat, SobolevScalar.multiplierCLM_coeff]
  by_cases hm : m = 0 <;> simp [hm]

/-- `Δ_0 (G u) = u - mean(u)` on `H^s(𝕋ⁿ)`. -/
theorem scalarLaplacianFlat_comp_green (n : ℕ) (s : ℝ) (u : SobolevScalar n s) :
    scalarLaplacianFlat n s (scalarGreenFlat n s u) =
      u - SobolevScalar.constCLM n s (SobolevScalar.meanCLM n s u) := by
  ext m
  rw [scalarLaplacianFlat_coeff, scalarGreenFlat_coeff, SobolevScalar.sub_coeff]
  by_cases hm : m = 0
  · subst hm
    simp only [ite_true, mul_zero]
    have hreal : (u.coeff 0).im = 0 := by
      have hh := u.herm 0
      simp only [neg_zero] at hh
      exact Complex.conj_eq_iff_im.mp hh.symm
    have hconst : (SobolevScalar.constCLM n s (SobolevScalar.meanCLM n s u)).coeff 0 =
        ((u.coeff 0).re : ℂ) := by
      simp [SobolevScalar.constCLM, SobolevScalar.meanCLM]
    rw [hconst]
    apply Complex.ext <;> simp [hreal]
  · rw [ite_eq_right hm]
    have hconst : (SobolevScalar.constCLM n s (SobolevScalar.meanCLM n s u)).coeff m = 0 := by
      change (if m = 0 then ((u.coeff 0).re : ℂ) else 0) = 0
      exact ite_eq_right hm
    rw [hconst, sub_zero, ← mul_assoc]
    have hne : (2 * Real.pi) ^ 2 * freqNormSq m ≠ 0 :=
      (mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (freqNormSq_ge_one_of_ne_zero hm))).ne'
    have h1 : (((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ 2 * freqNormSq m)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one]
    rw [h1, one_mul]

end BotgeAnalysis2Lean.Flat
