/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Besov.BesovEmbeddings
public import BotgeAnalysis3Lean.Core.TorusGeometry
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hölder–Zygmund kernel machinery on `𝕋ⁿ`

Shared infrastructure for Theorem 2.3 (`thm:book-holder-zygmund`) of Analysis Book Three on
`𝕋ⁿ = UnitAddTorus (Fin n)`:

1. **Torus lifts and dyadic splitting**: `torusNorm_torusMk_le`, `exists_lift_torusNorm`, and
   `tsum_dyadic_split_le`.
2. **Finite differences and norms**: `fwdDiff`, `secondDiff`, `holderZeroNorm`,
   `distHolderZeroNorm`, `holderNorm` (`C^{k, α}`), `zygmundNorm`, `distZygmundNorm` (`Λ_*`),
   `C1Periodic`, `c1Norm` (`C^1`), `w1InfNorm` (`W^{1, ∞}`), and `ZygmundBesov` (`C_*^s`).
3. **Kernel identities**: `torusConv_multiplierKernel_eq_integral_euc`, zero mean and evenness of
   `𝓕⁻ φ`, first/second difference formulas for `Δ_j f`, and `norm_integral_scaled_phi_le`.
4. **Smooth FTC bounds**: `norm_sub_smoothPeriodic_le` and `norm_secondDiff_smoothPeriodic_le`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology FourierTransform SchwartzMap
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley

namespace BotgeAnalysis3Lean.Besov

/-! ### Torus quotient-norm lifts and dyadic splitting helpers -/

/-- The quotient Euclidean norm on `𝕋ⁿ` is bounded by the Euclidean norm of any lift in `ℝⁿ`. -/
theorem torusNorm_torusMk_le {n : ℕ} (y : Fin n → ℝ) :
    torusNorm (torusMk y) ≤ ‖WithLp.toLp 2 y‖ := by
  have h0 : torusMk (0 : Fin n → ℝ) = 0 := by ext i; rfl
  rw [← torusDist_zero_right, ← h0]
  change torusDist (torusProj y) (torusProj 0) ≤ ‖WithLp.toLp 2 y‖
  rw [torusDist_eq_iInf]
  have hbdd : BddBelow (Set.range fun k : Fin n → ℤ =>
      Real.sqrt (∑ i : Fin n, (y i - (0 : Fin n → ℝ) i + (k i : ℝ)) ^ 2)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine (ciInf_le hbdd 0).trans_eq ?_
  rw [EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Every `h : Torus n` has a lift `v : Fin n → ℝ` with `torusMk v = h` and
`‖WithLp.toLp 2 v‖ = torusNorm h`. -/
theorem exists_lift_torusNorm {n : ℕ} (h : Torus n) :
    ∃ v : Fin n → ℝ, torusMk v = h ∧ ‖WithLp.toLp 2 v‖ = torusNorm h := by
  obtain ⟨y, rfl⟩ := torusMk_surjective n h
  refine ⟨fun i => y i - (round (y i) : ℝ), ?_, ?_⟩
  · ext i
    change ((y i - (round (y i) : ℝ) : ℝ) : UnitAddCircle) = (y i : UnitAddCircle)
    rw [QuotientAddGroup.eq_iff_sub_mem, sub_sub_cancel_left]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-round (y i), by simp⟩
  · rw [EuclideanSpace.norm_eq, torusNorm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖y i - (round (y i) : ℝ)‖ ^ 2 = ‖(y i : UnitAddCircle)‖ ^ 2
    rw [UnitAddCircle.norm_eq, Real.norm_eq_abs]

/-- General dyadic low/high frequency splitting bound: if `g k ≤ A * 2^{(k - 1) a}` and
`g k ≤ B * 2^{-(k - 1) b}` for `a, b, r > 0` and `A, B ≥ 0`, then
`∑' k, g k ≤ A / (1 - 2^{-a}) * r^{-a} + B / (1 - 2^{-b}) * r^b`. -/
theorem tsum_dyadic_split_le {a b r A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k) (hsum : Summable g)
    (hlo : ∀ k : ℕ, g k ≤ A * (2 : ℝ) ^ ((((k : ℤ) - 1 : ℤ) : ℝ) * a))
    (hhi : ∀ k : ℕ, g k ≤ B * (2 : ℝ) ^ (-(((k : ℤ) - 1 : ℤ) : ℝ) * b)) :
    (∑' k : ℕ, g k) ≤
      A / (1 - (2 : ℝ) ^ (-a)) * r ^ (-a) + B / (1 - (2 : ℝ) ^ (-b)) * r ^ b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_a : 0 < 1 - (2 : ℝ) ^ (-a) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr ha))
  have hden_b : 0 < 1 - (2 : ℝ) ^ (-b) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hb))
  let J : ℤ := Int.floor (-Real.log r / Real.log 2)
  have h2J_le : (2 : ℝ) ^ (J : ℝ) ≤ r⁻¹ := by
    have hJ : (J : ℝ) * Real.log 2 ≤ -Real.log r := (le_div_iff₀ hlog2).mp (Int.floor_le _)
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (inv_pos.mpr hr), Real.log_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2J1_ge : r⁻¹ ≤ (2 : ℝ) ^ (((J + 1 : ℤ) : ℝ)) := by
    have hJ1 : -Real.log r < ((J : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _)
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (inv_pos.mpr hr), Real.log_inv]
    refine Real.exp_le_exp.mpr ?_
    push_cast; linarith
  have htsum_sub : ∀ f : ℤ → ℝ≥0∞, (∑' k : ℕ, f ((k : ℤ) - 1)) ≤ ∑' j : ℤ, f j := fun f => by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let e : ℕ → ℤ := fun k => (k : ℤ) - 1
    have hsum_img : (∑ k ∈ s, f (e k)) = ∑ j ∈ s.image e, f j :=
      (Finset.sum_image (f := f) fun x _ y _ h => by dsimp only [e] at h; omega).symm
    exact hsum_img.le.trans (sum_le_tsum (s.image e))
  have henn : ENNReal.ofReal (∑' k : ℕ, g k) ≤
      ENNReal.ofReal (A / (1 - (2 : ℝ) ^ (-a)) * r ^ (-a) +
        B / (1 - (2 : ℝ) ^ (-b)) * r ^ b) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hg0 hsum]
    have hpt : ∀ k : ℕ, ENNReal.ofReal (g k) ≤
        (if ((k : ℤ) - 1) ≤ J then
          ENNReal.ofReal ((2 : ℝ) ^ ((((k : ℤ) - 1 : ℤ) : ℝ) * a)) else 0) * ENNReal.ofReal A +
        (if J + 1 ≤ ((k : ℤ) - 1) then
          ENNReal.ofReal ((2 : ℝ) ^ (-(((k : ℤ) - 1 : ℤ) : ℝ) * b)) else 0) *
          ENNReal.ofReal B := fun k => by
      by_cases hJ : ((k : ℤ) - 1) ≤ J
      · have hnot : ¬J + 1 ≤ ((k : ℤ) - 1) := by omega
        simp only [hJ, hnot, ↓reduceIte, zero_mul, add_zero]
        rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, mul_comm]
        exact ENNReal.ofReal_le_ofReal (hlo k)
      · have hge : J + 1 ≤ ((k : ℤ) - 1) := by omega
        simp only [hJ, hge, ↓reduceIte, zero_mul, zero_add]
        rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, mul_comm]
        exact ENNReal.ofReal_le_ofReal (hhi k)
    calc (∑' k : ℕ, ENNReal.ofReal (g k))
        ≤ ∑' k : ℕ, ((if ((k : ℤ) - 1) ≤ J then
            ENNReal.ofReal ((2 : ℝ) ^ ((((k : ℤ) - 1 : ℤ) : ℝ) * a)) else 0) * ENNReal.ofReal A +
          (if J + 1 ≤ ((k : ℤ) - 1) then
            ENNReal.ofReal ((2 : ℝ) ^ (-(((k : ℤ) - 1 : ℤ) : ℝ) * b)) else 0) *
            ENNReal.ofReal B) := tsum_le_tsum hpt
      _ = (∑' k : ℕ, if ((k : ℤ) - 1) ≤ J then
            ENNReal.ofReal ((2 : ℝ) ^ ((((k : ℤ) - 1 : ℤ) : ℝ) * a)) else 0) * ENNReal.ofReal A +
          (∑' k : ℕ, if J + 1 ≤ ((k : ℤ) - 1) then
            ENNReal.ofReal ((2 : ℝ) ^ (-(((k : ℤ) - 1 : ℤ) : ℝ) * b)) else 0) *
            ENNReal.ofReal B := by
          rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
      _ ≤ (∑' j : ℤ, if j ≤ J then ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * a)) else 0) *
            ENNReal.ofReal A +
          (∑' j : ℤ, if J + 1 ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * b)) else 0) *
            ENNReal.ofReal B :=
          add_le_add (mul_le_mul' (htsum_sub fun j : ℤ =>
              if j ≤ J then ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * a)) else 0) le_rfl)
            (mul_le_mul' (htsum_sub fun j : ℤ =>
              if J + 1 ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * b)) else 0) le_rfl)
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((J : ℝ) * a) / (1 - (2 : ℝ) ^ (-a)) * A +
            (2 : ℝ) ^ (-((J + 1 : ℤ) : ℝ) * b) / (1 - (2 : ℝ) ^ (-b)) * B) := by
          rw [tsum_two_rpow_le ha J, tsum_two_rpow_ge hb (J + 1),
            ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_pos_of_pos two_pos _).le hden_a.le),
            ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_pos_of_pos two_pos _).le hden_b.le),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow1 : (2 : ℝ) ^ ((J : ℝ) * a) ≤ r ^ (-a) := by
            rw [Real.rpow_mul two_pos.le, Real.rpow_neg hr.le, ← Real.inv_rpow hr.le]
            exact Real.rpow_le_rpow (Real.rpow_pos_of_pos two_pos _).le h2J_le ha.le
          have hpow2 : (2 : ℝ) ^ (-((J + 1 : ℤ) : ℝ) * b) ≤ r ^ b := by
            have hinv : ((2 : ℝ) ^ (((J + 1 : ℤ) : ℝ)))⁻¹ ≤ r := by
              have h := inv_anti₀ (inv_pos.mpr hr) h2J1_ge; rwa [inv_inv] at h
            have h2 := Real.rpow_le_rpow (inv_nonneg.mpr (Real.rpow_pos_of_pos two_pos _).le)
              hinv hb.le
            rwa [Real.inv_rpow (Real.rpow_pos_of_pos two_pos _).le,
              ← Real.rpow_neg (Real.rpow_pos_of_pos two_pos _).le,
              ← Real.rpow_mul two_pos.le, mul_neg, ← neg_mul] at h2
          have ht1 : (2 : ℝ) ^ ((J : ℝ) * a) / (1 - (2 : ℝ) ^ (-a)) * A ≤
              A / (1 - (2 : ℝ) ^ (-a)) * r ^ (-a) := by
            rw [show (2 : ℝ) ^ ((J : ℝ) * a) / (1 - (2 : ℝ) ^ (-a)) * A =
              A / (1 - (2 : ℝ) ^ (-a)) * (2 : ℝ) ^ ((J : ℝ) * a) by ring]
            exact mul_le_mul_of_nonneg_left hpow1 (div_nonneg hA hden_a.le)
          have ht2 : (2 : ℝ) ^ (-((J + 1 : ℤ) : ℝ) * b) / (1 - (2 : ℝ) ^ (-b)) * B ≤
              B / (1 - (2 : ℝ) ^ (-b)) * r ^ b := by
            rw [show (2 : ℝ) ^ (-((J + 1 : ℤ) : ℝ) * b) / (1 - (2 : ℝ) ^ (-b)) * B =
              B / (1 - (2 : ℝ) ^ (-b)) * (2 : ℝ) ^ (-((J + 1 : ℤ) : ℝ) * b) by ring]
            exact mul_le_mul_of_nonneg_left hpow2 (div_nonneg hB hden_b.le)
          linarith
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hg0), ENNReal.toReal_ofReal (by positivity)] at htr

/-! ### Finite differences, Hölder, Zygmund, `C^1`, and `W^{1, ∞}` norms -/

/-- Forward finite difference `(δ_h f)(x) = f(x + h) - f(x)` on `𝕋ⁿ`. -/
def fwdDiff {n : ℕ} (h : Torus n) (f : Torus n → ℂ) (x : Torus n) : ℂ :=
  f (x + h) - f x

/-- Symmetric second finite difference `(δ_h^2 f)(x) = f(x + h) - 2 f(x) + f(x - h)` on `𝕋ⁿ`. -/
def secondDiff {n : ℕ} (h : Torus n) (f : Torus n → ℂ) (x : Torus n) : ℂ :=
  f (x + h) - 2 * f x + f (x - h)

/-- Hölder `C^{0, α}(𝕋ⁿ)` norm `‖f‖_∞ + sup_{h ≠ 0} |h|^{-α} ‖δ_h f‖_∞` in `ℝ≥0∞`. -/
def holderZeroNorm {n : ℕ} (α : ℝ) (f : Torus n → ℂ) : ℝ≥0∞ :=
  (⨆ x : Torus n, ‖f x‖ₑ) +
    ⨆ h : Torus n, ⨆ (_ : h ≠ 0),
      (⨆ x : Torus n, ‖fwdDiff h f x‖ₑ) / ENNReal.ofReal (torusNorm h ^ α)

/-- Distribution-level `C^{0, α}(𝕋ⁿ)` norm. -/
def distHolderZeroNorm {n : ℕ} (α : ℝ) (u : PeriodicDist n) : ℝ≥0∞ :=
  ⨅ f : C(Torus n, ℂ), ⨅ (_ : continuousToDist n f = u), holderZeroNorm α f

theorem distHolderZeroNorm_continuousToDist {n : ℕ} (α : ℝ) (f : C(Torus n, ℂ)) :
    distHolderZeroNorm α (continuousToDist n f) = holderZeroNorm α f :=
  le_antisymm (iInf_le_of_le f (iInf_le_of_le rfl le_rfl))
    (le_iInf fun g => le_iInf fun hg => by rw [continuousToDist_injective n hg])

/-- Higher-order Hölder norm `‖u‖_{C^{k, α}(𝕋ⁿ)} = ∑_{|β| ≤ k} ‖∂^β u‖_{C^{0, α}(𝕋ⁿ)}`. -/
def holderNorm {n : ℕ} (k : ℕ) (α : ℝ) (u : PeriodicDist n) : ℝ≥0∞ :=
  ∑ β ∈ SmoothPeriodic.multiIndexBall n k, distHolderZeroNorm α (PeriodicDist.distDeriv β u)

/-- Zygmund `Λ_*(𝕋ⁿ)` norm `‖f‖_∞ + sup_{h ≠ 0} |h|^{-1} ‖δ_h^2 f‖_∞` in `ℝ≥0∞`. -/
def zygmundNorm {n : ℕ} (f : Torus n → ℂ) : ℝ≥0∞ :=
  (⨆ x : Torus n, ‖f x‖ₑ) +
    ⨆ h : Torus n, ⨆ (_ : h ≠ 0),
      (⨆ x : Torus n, ‖secondDiff h f x‖ₑ) / ENNReal.ofReal (torusNorm h)

/-- Distribution-level Zygmund `Λ_*(𝕋ⁿ)` norm. -/
def distZygmundNorm {n : ℕ} (u : PeriodicDist n) : ℝ≥0∞ :=
  ⨅ f : C(Torus n, ℂ), ⨅ (_ : continuousToDist n f = u), zygmundNorm f

theorem distZygmundNorm_continuousToDist {n : ℕ} (f : C(Torus n, ℂ)) :
    distZygmundNorm (continuousToDist n f) = zygmundNorm f :=
  le_antisymm (iInf_le_of_le f (iInf_le_of_le rfl le_rfl))
    (le_iInf fun g => le_iInf fun hg => by rw [continuousToDist_injective n hg])

/-- Lipschitz / `W^{1, ∞}(𝕋ⁿ)` norm `‖f‖_∞ + sup_{h ≠ 0} |h|^{-1} ‖δ_h f‖_∞` in `ℝ≥0∞`. -/
def w1InfNorm {n : ℕ} (f : Torus n → ℂ) : ℝ≥0∞ :=
  (⨆ x : Torus n, ‖f x‖ₑ) +
    ⨆ h : Torus n, ⨆ (_ : h ≠ 0),
      (⨆ x : Torus n, ‖fwdDiff h f x‖ₑ) / ENNReal.ofReal (torusNorm h)

/-- Continuously differentiable periodic function `f ∈ C^1(𝕋ⁿ)` with explicit continuous
partial derivatives `∂_i f ∈ C(𝕋ⁿ)`. -/
structure C1Periodic (n : ℕ) where
  /-- Underlying continuous function on `𝕋ⁿ`. -/
  toFun : C(Torus n, ℂ)
  /-- Continuous coordinate partial derivatives `∂_i f` on `𝕋ⁿ`. -/
  derivFun : Fin n → C(Torus n, ℂ)
  /-- Fréchet differentiability of the lifted periodic function on `ℝⁿ`. -/
  hasFDerivAt : ∀ x : Fin n → ℝ,
    HasFDerivAt (fun y : Fin n → ℝ => toFun (torusMk y))
      (∑ i : Fin n,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
          (derivFun i (torusMk x))) x

/-- `C^1(𝕋ⁿ)` norm `‖f‖_∞ + ∑_{i < n} ‖∂_i f‖_∞` in `ℝ≥0∞`. -/
def c1Norm {n : ℕ} (f : C1Periodic n) : ℝ≥0∞ :=
  (⨆ x : Torus n, ‖f.toFun x‖ₑ) + ∑ i : Fin n, ⨆ x : Torus n, ‖f.derivFun i x‖ₑ

/-- Hölder–Zygmund Besov space `C_*^s(𝕋ⁿ) := B^s_{∞, ∞}(𝕋ⁿ)`. -/
abbrev ZygmundBesov (n : ℕ) (s : ℝ) : Type :=
  BesovSpace n s (∞ : ℝ≥0∞) (∞ : ℝ≥0∞)

/-! ### Periodized multiplier kernel unfolding, zero-mean, and evenness -/

/-- Euclidean integral unfolding of convolution with a periodized dilated Schwartz kernel:
`(K_{σ, λ} * f)(torusMk x) = ∫_{ℝⁿ} λ^n (𝓕⁻ σ)(λ y) f(torusMk (x - y)) dy`. -/
theorem torusConv_multiplierKernel_eq_integral_euc {n : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (lam : ℝ) (hlam : 0 < lam)
    (f : C(Torus n, ℂ)) (x : Fin n → ℝ) :
    torusConv (multiplierKernel σ lam hlam).onTorus (f : Torus n → ℂ) (torusMk x) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y) * f (torusMk (x - y.ofLp)) := by
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ (dilateSchwartz σ lam hlam)
  have hmp_to : MeasurePreserving (WithLp.toLp (p := 2) (V := Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  have hcomm : torusConv (multiplierKernel σ lam hlam).onTorus (f : Torus n → ℂ) (torusMk x) =
      ∫ t : Torus n, (multiplierKernel σ lam hlam).onTorus t * f (torusMk x - t)
        ∂(torusMeasure n) := by
    unfold torusConv groupConv
    rw [← integral_sub_left_eq_self (μ := torusMeasure n) _ (torusMk x)]
    simp only [sub_sub_cancel]
  rw [hcomm, torus_integral_eq_shiftedCube _ 0]
  have hsub_mk : ∀ y : Fin n → ℝ, torusMk x - torusMk y = torusMk (x - y) := fun y => by
    ext i; exact (QuotientAddGroup.mk_sub _ (x i) (y i)).symm
  have hval : ∀ y : Fin n → ℝ,
      (multiplierKernel σ lam hlam).onTorus (torusMk y) * f (torusMk x - torusMk y) =
        ∑' k : Freq n, ψ (WithLp.toLp 2 (y + freqToReal k)) * f (torusMk (x - y)) := fun y => by
    rw [SmoothPeriodic.onTorus_torusMk, multiplierKernel, periodize_apply, hsub_mk y,
      ← tsum_mul_right]
  simp_rw [hval]
  have hmeas : ∀ k : Freq n, AEStronglyMeasurable
      (fun y : Fin n → ℝ => ψ (WithLp.toLp 2 (y + freqToReal k)) * f (torusMk (x - y)))
      (volume.restrict (shiftedCube (0 : Fin n → ℝ))) := fun k =>
    ((ψ.continuous.comp ((piToEucCLE n).continuous.comp
        (continuous_id.add continuous_const))).mul
      (f.continuous.comp ((torusMk_continuous n).comp
        (continuous_const.sub continuous_id)))).aestronglyMeasurable
  have hlint_fin :
      (∑' k : Freq n, ∫⁻ y in shiftedCube (0 : Fin n → ℝ),
          ‖ψ (WithLp.toLp 2 (y + freqToReal k)) * f (torusMk (x - y))‖ₑ) ≠ ∞ := by
    have hle : ∀ k : Freq n,
        (∫⁻ y in shiftedCube (0 : Fin n → ℝ),
            ‖ψ (WithLp.toLp 2 (y + freqToReal k)) * f (torusMk (x - y))‖ₑ) ≤
          ENNReal.ofReal ‖f‖ *
            ∫⁻ y in shiftedCube (0 : Fin n → ℝ), ‖ψ (WithLp.toLp 2 (y + freqToReal k))‖ₑ :=
      fun k => by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y => ?_
        rw [eNorm_mul, mul_comm, ← ofReal_norm]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (ContinuousMap.norm_coe_le_norm f _)) le_rfl
    have htot : (∑' k : Freq n,
          ∫⁻ y in shiftedCube (0 : Fin n → ℝ), ‖ψ (WithLp.toLp 2 (y + freqToReal k))‖ₑ) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n), ‖ψ y‖ₑ := by
      rw [tsum_setLIntegral_shiftedCube (fun y => ‖ψ (WithLp.toLp 2 y)‖ₑ),
        hmp_to.lintegral_comp_emb (piToEucCLE n).toHomeomorph.measurableEmbedding
          (fun y => ‖ψ y‖ₑ)]
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ‖f‖)) (ψ.integrable (μ := volume)).2.ne) ?_
    calc _ ≤ ∑' k : Freq n, ENNReal.ofReal ‖f‖ *
            ∫⁻ y in shiftedCube (0 : Fin n → ℝ), ‖ψ (WithLp.toLp 2 (y + freqToReal k))‖ₑ :=
          tsum_le_tsum hle
      _ = ENNReal.ofReal ‖f‖ * ∫⁻ y : EuclideanSpace ℝ (Fin n), ‖ψ y‖ₑ := by
          rw [ENNReal.tsum_mul_left, htot]
  rw [integral_tsum hmeas hlint_fin]
  have hshift : ∀ k : Freq n,
      (∫ y in shiftedCube (0 : Fin n → ℝ),
          ψ (WithLp.toLp 2 (y + freqToReal k)) * f (torusMk (x - y))) =
        ∫ y in shiftedCube (freqToReal k),
          ψ (WithLp.toLp 2 y) * f (torusMk (x - y)) := fun k => by
    rw [← setIntegral_shiftedCube_translate _ k]
    refine setIntegral_congr_fun (shiftedCube_measurableSet 0) fun y _ => ?_
    have heq : x - (y + freqToReal k) = (x - y) + freqToReal (-k) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, freqToReal, Pi.neg_apply, Int.cast_neg]; ring
    simp only [heq, torusMk_add_freq]
  simp_rw [hshift]
  have hint_full : Integrable (fun y : Fin n → ℝ => ψ (WithLp.toLp 2 y) * f (torusMk (x - y)))
      volume := by
    have hψ_pi : Integrable (fun y : Fin n → ℝ => ψ (WithLp.toLp 2 y)) volume :=
      (hmp_to.integrable_comp_emb (piToEucCLE n).toHomeomorph.measurableEmbedding).mpr ψ.integrable
    exact (hψ_pi.bdd_mul (c := ‖f‖)
      (f.continuous.comp ((torusMk_continuous n).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm f _)).congr
      (Eventually.of_forall fun y => mul_comm _ _)
  rw [← integral_iUnion (fun k => shiftedCube_measurableSet (freqToReal k))
      (pairwise_disjoint_shiftedCube n) hint_full.integrableOn,
    iUnion_shiftedCube_eq_univ, Measure.restrict_univ]
  have hchg := hmp_to.integral_comp (piToEucCLE n).toHomeomorph.measurableEmbedding
    (fun y : EuclideanSpace ℝ (Fin n) => ψ y * f (torusMk (x - y.ofLp)))
  have hrhs : (∫ y : EuclideanSpace ℝ (Fin n),
        ((lam ^ n : ℝ) : ℂ) * (𝓕⁻ σ) (lam • y) * f (torusMk (x - y.ofLp))) =
      ∫ y : EuclideanSpace ℝ (Fin n), ψ y * f (torusMk (x - y.ofLp)) :=
    integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only [ψ]; rw [fourierInv_dilateSchwartz σ lam hlam y, Complex.real_smul])
  rw [hrhs, ← hchg]

/-- Zero-mean identity for `𝓕⁻ φ`: `∫_{ℝⁿ} (𝓕⁻ (phiSchwartz n)) y dy = 0`. -/
theorem integral_fourierInv_phiSchwartz (n : ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin n), (𝓕⁻ (phiSchwartz n)) y = 0 := by
  have h0 : (𝓕 (𝓕⁻ (phiSchwartz n)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) 0 = 0 := by
    rw [FourierInvPair.fourier_fourierInv_eq]
    change (phi (0 : EuclideanSpace ℝ (Fin n)) : ℂ) = 0
    have hphi0 : phi (0 : EuclideanSpace ℝ (Fin n)) = 0 := by unfold phi; rw [smul_zero, sub_self]
    rw [hphi0, Complex.ofReal_zero]
  rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at h0
  simpa using h0

/-- Evenness of `𝓕⁻ φ`: `(𝓕⁻ (phiSchwartz n)) (-y) = (𝓕⁻ (phiSchwartz n)) y`. -/
theorem fourierInv_phiSchwartz_neg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    (𝓕⁻ (phiSchwartz n)) (-y) = (𝓕⁻ (phiSchwartz n)) y := by
  have hphi_neg : ∀ ξ : EuclideanSpace ℝ (Fin n), (phiSchwartz n) (-ξ) = (phiSchwartz n) ξ :=
    fun ξ => by change (phi (-ξ) : ℂ) = (phi ξ : ℂ); simp only [phi, chi, smul_neg, norm_neg]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    Real.fourierInv_eq', ← integral_neg_eq_self]
  simp only [inner_neg_left, inner_neg_right, neg_neg, hphi_neg]

/-- Zero-mean difference formula for `Δ_j f` (`j ≥ 0`, `f ∈ C(𝕋ⁿ)`). -/
theorem lpBlockFun_continuousToDist_eq_diff_integral {n : ℕ} {j : ℤ} (hj : 0 ≤ j)
    (f : C(Torus n, ℂ)) (x : Fin n → ℝ) :
    lpBlockFun j (continuousToDist n f) (torusMk x) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (((2 : ℝ) ^ j) ^ n : ℂ) * (𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y) *
          (f (torusMk (x - y.ofLp)) - f (torusMk x)) := by
  have hlam : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  let K := multiplierKernel (phiSchwartz n) ((2 : ℝ) ^ j) hlam
  have hf1 : Integrable (f : Torus n → ℂ) (torusMeasure n) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : (lpBlockFun j (continuousToDist n f) : Torus n → ℂ) =ᵐ[torusMeasure n]
      torusConv K.onTorus (f : Torus n → ℂ) := by
    refine ae_eq_torusConv_of_fourierCoeff (lpBlockSmooth j (continuousToDist n f)) K hf1
      fun m => by
        rw [fourierCoeff_lpBlockSmooth, fourierCoeff_continuousToDist,
          fourierCoeff_multiplierKernel]
        change ((dyadicBump j (freqToEuc m) : ℝ) : ℂ) * torusFourierCoeff n f m =
          (phi (((2 : ℝ) ^ j)⁻¹ • freqToEuc m) : ℂ) * torusFourierCoeff n f m
        simp [dyadicBump, show ¬j < -1 by omega, show j ≠ -1 by omega, zpow_neg]
  have hcont_conv : Continuous (torusConv K.onTorus (f : Torus n → ℂ)) :=
    continuous_of_dominated (bound := fun _ => ‖K.onTorus‖ * ‖f‖)
      (fun t => ((K.onTorus.continuous.comp (continuous_const.sub continuous_id)).mul
        f.continuous).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun y => (norm_mul _ _).le.trans
        (mul_le_mul (ContinuousMap.norm_coe_le_norm K.onTorus _)
          (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _) (norm_nonneg _)))
      (integrable_const _)
      (Eventually.of_forall fun y =>
        (K.onTorus.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const)
  rw [congrFun ((Continuous.ae_eq_iff_eq (torusMeasure n)
      (lpBlockFun_continuous j (continuousToDist n f)) hcont_conv).mp hae) (torusMk x),
    torusConv_multiplierKernel_eq_integral_euc]
  have hzero_int :
      (∫ y : EuclideanSpace ℝ (Fin n),
          ((((2 : ℝ) ^ j) ^ n : ℝ) : ℂ) * (𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y) *
            f (torusMk x)) = 0 := by
    have hchg := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun w : EuclideanSpace ℝ (Fin n) => (𝓕⁻ (phiSchwartz n)) w) ((2 : ℝ) ^ j) (hR := hlam.le)
    rw [finrank_euclideanSpace_fin, integral_fourierInv_phiSchwartz, smul_zero] at hchg
    rw [integral_mul_const, integral_const_mul, hchg, mul_zero, zero_mul]
  have hsch : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      ((((2 : ℝ) ^ j) ^ n : ℝ) : ℂ) * (𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y)) volume :=
    ((𝓕⁻ (phiSchwartz n)).integrable.comp_smul hlam.ne').const_mul _
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      ((((2 : ℝ) ^ j) ^ n : ℝ) : ℂ) * (𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y) *
        f (torusMk (x - y.ofLp))) volume :=
    (hsch.bdd_mul (c := ‖f‖)
      (f.continuous.comp ((torusMk_continuous n).comp
        (continuous_const.sub (piToEucCLE n).symm.continuous))).aestronglyMeasurable
      (Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm f _)).congr
      (Eventually.of_forall fun y => mul_comm _ _)
  rw [← sub_zero (∫ y, _), ← hzero_int, ← integral_sub hint1 (hsch.mul_const _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_); push_cast; ring

/-- Symmetric second-difference formula for `Δ_j f` (`j ≥ 0`, `f ∈ C(𝕋ⁿ)`). -/
theorem lpBlockFun_continuousToDist_eq_secondDiff_integral {n : ℕ} {j : ℤ} (hj : 0 ≤ j)
    (f : C(Torus n, ℂ)) (x : Fin n → ℝ) :
    lpBlockFun j (continuousToDist n f) (torusMk x) =
      (1 / 2 : ℂ) * ∫ y : EuclideanSpace ℝ (Fin n),
        (((2 : ℝ) ^ j) ^ n : ℂ) * (𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y) *
          secondDiff (torusMk y.ofLp) f (torusMk x) := by
  have h1 := lpBlockFun_continuousToDist_eq_diff_integral hj f x
  have hlam : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  have h2 : lpBlockFun j (continuousToDist n f) (torusMk x) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (((2 : ℝ) ^ j) ^ n : ℂ) * (𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y) *
          (f (torusMk (x + y.ofLp)) - f (torusMk x)) := by
    rw [h1, ← integral_neg_eq_self _ volume]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hsub : x - (-y).ofLp = x + y.ofLp := by ext i; simp [sub_neg_eq_add]
    simp only [smul_neg, fourierInv_phiSchwartz_neg, hsub]
  have hfb : ∀ a b : Torus n, ‖f a - f b‖ ≤ 2 * ‖f‖ := fun a b =>
    (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm a, f.norm_coe_le_norm b])
  have hcont_sgn : ∀ sgn : ℝ, Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
      f (torusMk (x + sgn • y.ofLp)) - f (torusMk x)) := fun sgn =>
    (continuous_sub_right (f (torusMk x))).comp
      ((f.continuous.comp (torusMk_continuous n)).comp
        ((continuous_const_add x).comp
          ((continuous_const_smul sgn).comp (PiLp.continuous_ofLp 2 _))))
  have hint_fn : ∀ sgn : ℝ, Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (((2 : ℝ) ^ j) ^ n : ℂ) * (𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y) *
        (f (torusMk (x + sgn • y.ofLp)) - f (torusMk x))) volume := fun sgn =>
    ((((𝓕⁻ (phiSchwartz n)).integrable.comp_smul hlam.ne').const_mul
      (((2 : ℝ) ^ j) ^ n : ℂ)).bdd_mul (c := 2 * ‖f‖) (hcont_sgn sgn).aestronglyMeasurable
      (Eventually.of_forall fun y => hfb _ _)).congr
      (Eventually.of_forall fun y => mul_comm _ _)
  have hint_sub : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (((2 : ℝ) ^ j) ^ n : ℂ) * (𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y) *
        (f (torusMk (x - y.ofLp)) - f (torusMk x))) volume :=
    (hint_fn (-1)).congr (Eventually.of_forall fun y => by
      dsimp only
      have heq : x + (-1 : ℝ) • y.ofLp = x - y.ofLp := by ext i; simp [sub_eq_add_neg]
      rw [heq])
  have hint_add : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (((2 : ℝ) ^ j) ^ n : ℂ) * (𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y) *
        (f (torusMk (x + y.ofLp)) - f (torusMk x))) volume :=
    (hint_fn 1).congr (Eventually.of_forall fun y => by simp)
  have hsum : (2 : ℂ) * lpBlockFun j (continuousToDist n f) (torusMk x) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (((2 : ℝ) ^ j) ^ n : ℂ) * (𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y) *
          secondDiff (torusMk y.ofLp) f (torusMk x) := by
    rw [two_mul]
    conv_lhs => arg 1; rw [h2]
    conv_lhs => arg 2; rw [h1]
    rw [← integral_add hint_add hint_sub]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hadd_mk : torusMk (x + y.ofLp) = torusMk x + torusMk y.ofLp := by
      ext i; exact QuotientAddGroup.mk_add _ (x i) (y.ofLp i)
    have hsub_mk : torusMk (x - y.ofLp) = torusMk x - torusMk y.ofLp := by
      ext i; exact QuotientAddGroup.mk_sub _ (x i) (y.ofLp i)
    dsimp only [secondDiff]
    rw [hadd_mk, hsub_mk]; ring
  rw [← hsum]; ring

/-- Scaled weighted integral bound for `𝓕⁻ φ`: if `‖F y‖ ≤ H * ‖y‖ ^ α`, then
`‖∫ y, (2^j)^n (𝓕⁻ φ)(2^j y) F(y) dy‖ ≤ 2^{-j α} (∫ w, ‖(𝓕⁻ φ) w‖ ‖w‖^α dw) H`. -/
theorem norm_integral_scaled_phi_le {n : ℕ} {j : ℤ} {α H : ℝ}
    (hint : Integrable (fun w : EuclideanSpace ℝ (Fin n) =>
      ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α) volume)
    (F : EuclideanSpace ℝ (Fin n) → ℂ) (hF : ∀ y, ‖F y‖ ≤ H * ‖y‖ ^ α) :
    ‖∫ y : EuclideanSpace ℝ (Fin n),
        (((2 : ℝ) ^ j) ^ n : ℂ) * (𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y) * F y‖ ≤
      (2 : ℝ) ^ (-(j : ℝ) * α) *
        (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α) * H := by
  have hlam : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  have hrew : (fun y : EuclideanSpace ℝ (Fin n) =>
        ((2 : ℝ) ^ j) ^ n * ‖(𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y)‖ * (H * ‖y‖ ^ α)) =
      fun y => ((((2 : ℝ) ^ j) ^ n * H * (2 : ℝ) ^ (-(j : ℝ) * α)) *
        (‖(𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y)‖ * ‖(2 : ℝ) ^ j • y‖ ^ α)) := by
    ext y
    have hcancel : (2 : ℝ) ^ (-(j : ℝ) * α) * ‖(2 : ℝ) ^ j • y‖ ^ α = ‖y‖ ^ α := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le, Real.mul_rpow hlam.le (norm_nonneg y),
        ← Real.rpow_intCast 2 j, ← Real.rpow_mul two_pos.le, ← mul_assoc,
        ← Real.rpow_add two_pos, neg_mul, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [← hcancel]; ring
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      ((2 : ℝ) ^ j) ^ n * ‖(𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y)‖ * (H * ‖y‖ ^ α)) volume := by
    rw [hrew]; exact (hint.comp_smul hlam.ne').const_mul _
  have hchg : (∫ y : EuclideanSpace ℝ (Fin n),
        ((2 : ℝ) ^ j) ^ n * ‖(𝓕⁻ (phiSchwartz n)) ((2 : ℝ) ^ j • y)‖ * (H * ‖y‖ ^ α)) =
      (2 : ℝ) ^ (-(j : ℝ) * α) *
        (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α) * H := by
    rw [hrew, integral_const_mul]
    have hsmul := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun w : EuclideanSpace ℝ (Fin n) => ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α)
      ((2 : ℝ) ^ j) (hR := hlam.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
    rw [hsmul]
    have hpow_ne : (((2 : ℝ) ^ j) ^ n) ≠ 0 := (pow_pos hlam n).ne'
    field_simp [hpow_ne]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) hdom
    (Eventually.of_forall fun y => ?_)).trans_eq hchg)
  have h2 : ‖((2 : ℝ) : ℂ)‖ = 2 := by rw [Complex.norm_real, Real.norm_of_nonneg zero_le_two]
  dsimp only
  rw [norm_mul, norm_mul, norm_pow, norm_zpow, h2]
  exact mul_le_mul_of_nonneg_left (hF y) (by positivity)

/-! ### Smooth directional FTC bounds (1st and 2nd order) -/

/-- First-order directional difference bound for `g ∈ C^∞(𝕋ⁿ)` via FTC along `t ↦ x + t v`. -/
theorem norm_sub_smoothPeriodic_le {n : ℕ} (g : SmoothPeriodic n) (x v : Fin n → ℝ) :
    ‖g (x + v) - g x‖ ≤
      ‖WithLp.toLp 2 v‖ * ∑ i : Fin n, ‖(SmoothPeriodic.multiDeriv (Pi.single i 1) g).onTorus‖ := by
  let γ : ℝ → ℂ := fun t => g (x + t • v)
  let γ' : ℝ → ℂ := fun t =>
    ∑ i : Fin n, (v i : ℂ) * SmoothPeriodic.coordDeriv i g (x + t • v)
  have hderiv : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t => by
    have hline : HasDerivAt (fun r : ℝ => x + r • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hcomp := ((g.smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hline
    have hv_sum : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hval : fderiv ℝ g (x + t • v) v = γ' t := by
      set L := fderiv ℝ (g : (Fin n → ℝ) → ℂ) (x + t • v)
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, Complex.real_smul]; rfl
    rwa [hval] at hcomp
  have hcont : Continuous γ' :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((SmoothPeriodic.coordDeriv i g).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hderiv t) (hcont.intervalIntegrable 0 1)
  have h10 : γ 1 - γ 0 = g (x + v) - g x := by simp [γ]
  rw [← h10, ← hftc]
  have hpt : ∀ t : ℝ, ‖γ' t‖ ≤
      ‖WithLp.toLp 2 v‖ * ∑ i : Fin n, ‖(SmoothPeriodic.multiDeriv (Pi.single i 1) g).onTorus‖ := by
    intro t
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_real]
    have hv_le : ‖v i‖ ≤ ‖WithLp.toLp 2 v‖ := by
      rw [EuclideanSpace.norm_eq]
      calc ‖v i‖ = Real.sqrt (‖v i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2) :=
            Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have hder_le : ‖SmoothPeriodic.coordDeriv i g (x + t • v)‖ ≤
        ‖(SmoothPeriodic.multiDeriv (Pi.single i 1) g).onTorus‖ := by
      rw [SmoothPeriodic.multiDeriv_single i 1 g, ← SmoothPeriodic.onTorus_torusMk]
      exact ContinuousMap.norm_coe_le_norm _ _
    exact mul_le_mul hv_le hder_le (norm_nonneg _) (norm_nonneg _)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (fun t _ => hpt t)

/-- Second-order symmetric directional difference bound for `g ∈ C^∞(𝕋ⁿ)` via double 1D FTC. -/
theorem norm_secondDiff_smoothPeriodic_le {n : ℕ} (g : SmoothPeriodic n) (x v : Fin n → ℝ) :
    ‖g (x + v) - 2 * g x + g (x - v)‖ ≤
      ‖WithLp.toLp 2 v‖ ^ 2 *
        ∑ i : Fin n, ∑ l : Fin n,
          ‖(SmoothPeriodic.multiDeriv (Pi.single i 1 + Pi.single l 1) g).onTorus‖ := by
  let γ : ℝ → ℂ := fun t => g (x + t • v)
  let γ' : ℝ → ℂ := fun t =>
    ∑ i : Fin n, (v i : ℂ) * SmoothPeriodic.coordDeriv i g (x + t • v)
  let γ'' : ℝ → ℂ := fun t =>
    ∑ i : Fin n, ∑ l : Fin n,
      (v i : ℂ) * (v l : ℂ) *
        SmoothPeriodic.coordDeriv l (SmoothPeriodic.coordDeriv i g) (x + t • v)
  have hline : ∀ t : ℝ, HasDerivAt (fun r : ℝ => x + r • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hv_sum : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hderiv1 : ∀ (φ : SmoothPeriodic n) (t : ℝ),
      HasDerivAt (fun r => φ (x + r • v))
        (∑ i : Fin n, (v i : ℂ) * SmoothPeriodic.coordDeriv i φ (x + t • v)) t := fun φ t => by
    have hcomp := ((φ.smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hline t)
    have hval : fderiv ℝ φ (x + t • v) v =
        ∑ i : Fin n, (v i : ℂ) * SmoothPeriodic.coordDeriv i φ (x + t • v) := by
      set L := fderiv ℝ (φ : (Fin n → ℝ) → ℂ) (x + t • v)
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, Complex.real_smul]; rfl
    rwa [hval] at hcomp
  have hderiv2 : ∀ t : ℝ, HasDerivAt γ' (γ'' t) t := fun t =>
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
      have h := (hderiv1 (SmoothPeriodic.coordDeriv i g) t).const_mul (v i : ℂ)
      rw [Finset.mul_sum] at h
      exact h.congr_deriv (Finset.sum_congr rfl fun l _ => by ring)
  have hcont1 : Continuous γ' :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((SmoothPeriodic.coordDeriv i g).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
  have hcont2 : Continuous γ'' :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
      continuous_const.mul
        ((SmoothPeriodic.coordDeriv l (SmoothPeriodic.coordDeriv i g)).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const)))
  have hftc1 : (∫ t in (0 : ℝ)..1, γ' t) = γ 1 - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv1 g t)
      (hcont1.intervalIntegrable 0 1)
  have hftc2 : (∫ t in (-1 : ℝ)..0, γ' t) = γ 0 - γ (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv1 g t)
      (hcont1.intervalIntegrable (-1) 0)
  have hshift_int : (∫ t in (-1 : ℝ)..0, γ' t) = ∫ t in (0 : ℝ)..1, γ' (t - 1) := by
    simp
  have hii : IntervalIntegrable (fun t => γ' (t - 1)) volume 0 1 :=
    (hcont1.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 1
  have hdiff_eq : g (x + v) - 2 * g x + g (x - v) =
      ∫ t in (0 : ℝ)..1, (γ' t - γ' (t - 1)) := by
    have h1 : γ 1 - γ 0 - (γ 0 - γ (-1)) = g (x + v) - 2 * g x + g (x - v) := by
      simp only [γ, one_smul, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]; ring
    rw [← h1, ← hftc1, ← hftc2, hshift_int]
    exact (intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1) hii).symm
  rw [hdiff_eq]
  set M : ℝ := ‖WithLp.toLp 2 v‖ ^ 2 *
    ∑ i : Fin n, ∑ l : Fin n,
      ‖(SmoothPeriodic.multiDeriv (Pi.single i 1 + Pi.single l 1) g).onTorus‖
  have hM_pt : ∀ r : ℝ, ‖γ'' r‖ ≤ M := fun r => by
    refine (norm_sum_le _ _).trans ?_
    dsimp only [M]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    have hv_le : ∀ j : Fin n, ‖v j‖ ≤ ‖WithLp.toLp 2 v‖ := fun j => by
      rw [EuclideanSpace.norm_eq]
      calc ‖v j‖ = Real.sqrt (‖v j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (∑ k : Fin n, ‖v k‖ ^ 2) :=
            Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    have hder_eq : SmoothPeriodic.coordDeriv l (SmoothPeriodic.coordDeriv i g) =
        SmoothPeriodic.multiDeriv (Pi.single i 1 + Pi.single l 1) g := by
      apply (smoothFourierEquiv n).injective; ext m
      change (SmoothPeriodic.coordDeriv l (SmoothPeriodic.coordDeriv i g)).fourierCoeff m =
        (SmoothPeriodic.multiDeriv (Pi.single i 1 + Pi.single l 1) g).fourierCoeff m
      rw [SmoothPeriodic.fourierCoeff_coordDeriv, SmoothPeriodic.fourierCoeff_coordDeriv,
        SmoothPeriodic.fourierCoeff_multiDeriv, fourierDerivSymbol]
      have hprod : ∏ j : Fin n, (2 * Real.pi * Complex.I * (m j : ℂ)) ^
            ((Pi.single i 1 + Pi.single l 1 : MultiIndex n) j) =
          (2 * Real.pi * Complex.I * (m l : ℂ)) * (2 * Real.pi * Complex.I * (m i : ℂ)) := by
        simp_rw [Pi.add_apply, pow_add]
        rw [Finset.prod_mul_distrib,
          Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
            (fun h => absurd (Finset.mem_univ i) h),
          Finset.prod_eq_single l (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
            (fun h => absurd (Finset.mem_univ l) h)]
        simp [mul_comm]
      rw [hprod]; ring
    have hder_le : ‖SmoothPeriodic.coordDeriv l (SmoothPeriodic.coordDeriv i g) (x + r • v)‖ ≤
        ‖(SmoothPeriodic.multiDeriv (Pi.single i 1 + Pi.single l 1) g).onTorus‖ := by
      rw [hder_eq, ← SmoothPeriodic.onTorus_torusMk]; exact ContinuousMap.norm_coe_le_norm _ _
    have hvv : ‖v i‖ * ‖v l‖ ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [sq]; exact mul_le_mul (hv_le i) (hv_le l) (norm_nonneg _) (norm_nonneg _)
    exact mul_le_mul hvv hder_le (norm_nonneg _) (sq_nonneg _)
  have hinner : ∀ t : ℝ, ‖γ' t - γ' (t - 1)‖ ≤ M := fun t => by
    have hftc : (∫ r in (t - 1)..t, γ'' r) = γ' t - γ' (t - 1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv2 r)
        (hcont2.intervalIntegrable (t - 1) t)
    rw [← hftc]
    simpa [sub_sub_cancel] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t - 1) (b := t) (fun r _ => hM_pt r)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (fun t _ => hinner t)

end BotgeAnalysis3Lean.Besov
