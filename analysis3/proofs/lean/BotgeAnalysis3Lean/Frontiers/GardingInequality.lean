/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.GardingCoercivityCore

/-!
# Sharp Gårding Inequality and Skew-Hermitian Energy Estimate

First half of **Theorem 5.2** (`thm:book-garding-coercivity`) of Analysis Book Three (valid for
all spatial regularities `r > 0`):

* `young_sobolev_interp`: Young interpolation `‖u‖_{H^{s₁}}² ≤ ε ‖u‖_{H^{s₂}}² + C ‖u‖_{H^t}²`.
* `paradiff_garding_ineq` and `paradiff_garding_pairing`: sharp Gårding inequality for coercive
  Hermitian matrix symbols `A ∈ Γ^m_r(𝕋ⁿ; ℂ^{N × N})` (both the `H^s` inner-product form and the
  `H^{m/2}`–`H^{-m/2}` duality-pairing form).
* `paradiff_skew_adjoint_energy_le`: zero-loss skew-Hermitian energy bound for `m = 1, r ≥ 1`
  (reused in **Theorem 5.4**).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Young's Sobolev interpolation inequality -/

/-- **Young's Sobolev interpolation**: for `s₁ < s₂`, `t ≤ s₂`, and `ε > 0`, there exists `C ≥ 0`
such that `‖u‖_{H^{s₁}}² ≤ ε ‖u‖_{H^{s₂}}² + C ‖u‖_{H^t}²` for every `u ∈ (H^{s₂})^N`. -/
theorem young_sobolev_interp {n N : ℕ} {s₁ s₂ t ε : ℝ}
    (hs : s₁ < s₂) (ht : t ≤ s₂) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VecSobolevHL2 n N s₂,
      ‖vecSobolevHL2Embed hs.le u‖ ^ 2 ≤
        ε * ‖u‖ ^ 2 + C * ‖vecSobolevHL2Embed ht u‖ ^ 2 := by
  have hd : 0 < s₂ - s₁ := sub_pos.mpr hs
  set M : ℝ := max 1 (ε⁻¹ ^ (1 / (s₂ - s₁)))
  have hM1 : 1 ≤ M := le_max_left 1 _
  set C : ℝ := M ^ (|s₁| + |t|)
  have hC0 : 0 ≤ C := Real.rpow_nonneg (by linarith) _
  have hw : ∀ k : Freq n,
      sobolevWeight s₁ k ≤ ε * sobolevWeight s₂ k + C * sobolevWeight t k := fun k => by
    set x : ℝ := 1 + (2 * Real.pi) ^ 2 * freqNormSq k
    have hx1 : 1 ≤ x := by have := freqNormSq_nonneg k; nlinarith [sq_nonneg (2 * Real.pi)]
    have hxpos : 0 < x := by linarith
    change x ^ s₁ ≤ ε * x ^ s₂ + C * x ^ t
    by_cases hbig : M ≤ x
    · have hpow : ε⁻¹ ≤ x ^ (s₂ - s₁) := by
        calc ε⁻¹ = (ε⁻¹ ^ (1 / (s₂ - s₁))) ^ (s₂ - s₁) := by
              rw [← Real.rpow_mul (inv_nonneg.mpr hε.le), one_div_mul_cancel hd.ne',
                Real.rpow_one]
          _ ≤ M ^ (s₂ - s₁) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _)
                (le_max_right 1 _) hd.le
          _ ≤ x ^ (s₂ - s₁) := Real.rpow_le_rpow (by linarith) hbig hd.le
      have h1 : x ^ s₁ ≤ ε * x ^ s₂ := by
        rw [show s₂ = s₁ + (s₂ - s₁) by ring, Real.rpow_add hxpos,
          show ε * (x ^ s₁ * x ^ (s₂ - s₁)) = x ^ s₁ * (ε * x ^ (s₂ - s₁)) by ring]
        exact le_mul_of_one_le_right (Real.rpow_nonneg hxpos.le _)
          (by rwa [← mul_inv_cancel₀ hε.ne', mul_le_mul_iff_right₀ hε])
      exact h1.trans (le_add_of_nonneg_right (mul_nonneg hC0 (Real.rpow_nonneg hxpos.le _)))
    · push Not at hbig
      have hs1_le : x ^ s₁ ≤ M ^ |s₁| :=
        (Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self s₁)).trans
          (Real.rpow_le_rpow hxpos.le hbig.le (abs_nonneg s₁))
      have ht_ge : M ^ (-|t|) ≤ x ^ t := by
        calc M ^ (-|t|) ≤ x ^ (-|t|) :=
              Real.rpow_le_rpow_of_nonpos hxpos hbig.le (neg_nonpos.mpr (abs_nonneg t))
          _ ≤ x ^ t := Real.rpow_le_rpow_of_exponent_le hx1 (neg_abs_le t)
      have h2 : x ^ s₁ ≤ C * x ^ t := by
        calc x ^ s₁ ≤ M ^ |s₁| := hs1_le
          _ = M ^ (|s₁| + |t|) * M ^ (-|t|) := by
              rw [← Real.rpow_add (by linarith), add_neg_cancel_right]
          _ ≤ C * x ^ t := mul_le_mul_of_nonneg_left ht_ge hC0
      exact h2.trans (le_add_of_nonneg_left (mul_nonneg hε.le (Real.rpow_nonneg hxpos.le _)))
  refine ⟨C, hC0, fun u => ?_⟩
  simp only [norm_vecSobolevHL2_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← tsum_sobolevH_term_eq_norm_sq, ← tsum_sobolevH_term_eq_norm_sq,
    ← tsum_sobolevH_term_eq_norm_sq]
  simp only [vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    sobolevHEmbed_toDist]
  have hs_s2 : Summable fun m : Freq n =>
      ε * (sobolevWeight s₂ m * ‖PeriodicDist.fourierCoeff n (u i).toDist m‖ ^ 2) :=
    (summable_sobolevH_term (u i)).mul_left ε
  have hs_t : Summable fun m : Freq n =>
      C * (sobolevWeight t m * ‖PeriodicDist.fourierCoeff n (u i).toDist m‖ ^ 2) := by
    simpa only [sobolevHEmbed_toDist] using
      (summable_sobolevH_term (sobolevHEmbed ht (u i))).mul_left C
  rw [← tsum_mul_left, ← tsum_mul_left, ← hs_s2.tsum_add hs_t]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_sobolevH_term (sobolevHEmbed hs.le (u i)))
    (hs_s2.add hs_t)
  have := mul_le_mul_of_nonneg_right (hw k) (sq_nonneg ‖PeriodicDist.fourierCoeff n (u i).toDist k‖)
  linarith

/-! ### 2. Shifted symbol coercivity and sharp Gårding inequality -/

private theorem eucBracket_rpow_le_const_mul_norm_rpow {n : ℕ} {m : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : 1 ≤ ‖ξ‖) :
    (eucBracket ξ) ^ m ≤ max 1 ((2 : ℝ) ^ (m / 2)) * ‖ξ‖ ^ m := by
  have hξ_pos : 0 < ‖ξ‖ := by linarith
  have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
  rcases le_or_gt 0 m with hm | hm
  · have hle : eucBracket ξ ≤ Real.sqrt 2 * ‖ξ‖ := by
      calc eucBracket ξ = Real.sqrt (1 + ‖ξ‖ ^ 2) := rfl
        _ ≤ Real.sqrt (2 * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt 2 * ‖ξ‖ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hξ_pos.le]
    calc (eucBracket ξ) ^ m ≤ (Real.sqrt 2 * ‖ξ‖) ^ m := Real.rpow_le_rpow hbr_pos.le hle hm
      _ = (Real.sqrt 2) ^ m * ‖ξ‖ ^ m := Real.mul_rpow (Real.sqrt_nonneg _) hξ_pos.le
      _ = (2 : ℝ) ^ (m / 2) * ‖ξ‖ ^ m := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]; congr 2; ring
      _ ≤ max 1 ((2 : ℝ) ^ (m / 2)) * ‖ξ‖ ^ m :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hξ_pos.le _)
  · have hge : ‖ξ‖ ≤ eucBracket ξ := by
      calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq hξ_pos.le).symm
        _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    calc (eucBracket ξ) ^ m ≤ ‖ξ‖ ^ m := Real.rpow_le_rpow_of_nonpos hξ_pos hge hm.le
      _ = 1 * ‖ξ‖ ^ m := (one_mul _).symm
      _ ≤ max 1 ((2 : ℝ) ^ (m / 2)) * ‖ξ‖ ^ m :=
          mul_le_mul_of_nonneg_right (le_max_left 1 _) (Real.rpow_nonneg hξ_pos.le _)

private theorem matSymSub_eval {n N : ℕ} {m r : ℝ} (hr : 0 < r)
    (A B : MatrixSymbol n N m r) (ξ : EuclideanSpace ℝ (Fin n)) (x : Torus n) :
    matEvalAt hr (matSymVal (matSymSub A B) ξ) x =
      matEvalAt hr (matSymVal A ξ) x - matEvalAt hr (matSymVal B ξ) x := by
  ext i j
  simp only [matEvalAt, matSymVal, matSymSub, matSymAdd, matSymNeg, matSymSmul,
    symAdd, symSmul, Matrix.sub_apply, map_add, map_smul, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg]

private theorem matSymSmul_eval {n N : ℕ} {m r : ℝ} (hr : 0 < r)
    (a : ℂ) (A : MatrixSymbol n N m r) (ξ : EuclideanSpace ℝ (Fin n)) (x : Torus n) :
    matEvalAt hr (matSymVal (matSymSmul a A) ξ) x =
      a • matEvalAt hr (matSymVal A ξ) x := by
  ext i j
  simp only [matEvalAt, matSymVal, matSymSmul, symSmul, Matrix.smul_apply, map_smul,
    ContinuousMap.smul_apply, smul_eq_mul]

private theorem matSymMul_eval {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (A : MatrixSymbol n N m₁ r) (B : MatrixSymbol n N m₂ r)
    (ξ : EuclideanSpace ℝ (Fin n)) (x : Torus n) :
    matEvalAt hr (matSymVal (matSymMul hr A B) ξ) x =
      matEvalAt hr (matSymVal A ξ) x * matEvalAt hr (matSymVal B ξ) x := by
  ext i j
  simp only [matEvalAt, matSymVal, matSymMul, Matrix.mul_apply]
  have hdist := symFinSum_val_toDist (fun k => symMul hr (A i k) (B k j)) ξ
  have hsum_c : metivierToContinuous n hr ((symFinSum fun k => symMul hr (A i k) (B k j)).val ξ) =
      ∑ k : Fin N, metivierToContinuous n hr ((symMul hr (A i k) (B k j)).val ξ) := by
    apply continuousToDist_injective n
    rw [continuousToDist_metivierToContinuous, hdist]
    have hsum : ∀ (S : Finset (Fin N)) (f : Fin N → C(Torus n, ℂ)),
        continuousToDist n (∑ k ∈ S, f k) = ∑ k ∈ S, continuousToDist n (f k) := fun S f => by
      classical
      induction S using Finset.induction with
      | empty =>
        apply (PeriodicDist.distFourierEquiv n).injective; ext q
        change PeriodicDist.fourierCoeff n (continuousToDist n 0) q = 0
        rw [fourierCoeff_continuousToDist]; unfold torusFourierCoeff; simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]
    rw [hsum]; refine Finset.sum_congr rfl fun k _ => ?_
    exact (continuousToDist_metivierToContinuous hr _).symm
  rw [hsum_c, ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change metivierToContinuous n hr (metivierMul n hr ((A i k).val ξ) ((B k j).val ξ)) x = _
  rw [metivierToContinuous_metivierMul hr]; rfl

private theorem matSymCastOrder_eval {n N : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (h : m₁ = m₂)
    (A : MatrixSymbol n N m₁ r) (ξ : EuclideanSpace ℝ (Fin n)) (x : Torus n) :
    matEvalAt hr (matSymVal (matSymCastOrder h A) ξ) x =
      matEvalAt hr (matSymVal A ξ) x := by subst h; rfl

private theorem inner_besselPotential_eq_norm_sq {n N : ℕ} (m : ℝ)
    (w : Fin N → SmoothPeriodic n) :
    ∑ i : Fin N, ∑' k : Freq n,
      star ((w i).fourierCoeff k) *
        PeriodicDist.fourierCoeff n (besselPotential m (smoothToDist n (w i))) k =
      ((‖vecSobolevHOfSmooth (m / 2) w‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_vecSobolevHL2_sq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_sobolevH_term_eq_norm_sq (vecSobolevHOfSmooth (m / 2) w i), Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  rw [fourierCoeff_besselPotential, fourierCoeff_smoothToDist]
  have hw : besselWeight m k = sobolevWeight (m / 2) k := by
    unfold besselWeight sobolevWeight; rfl
  have hfc_eq : PeriodicDist.fourierCoeff n (vecSobolevHOfSmooth (m / 2) w i).toDist k =
      (w i).fourierCoeff k := fourierCoeff_smoothToDist n (w i) k
  rw [hfc_eq]
  change star ((w i).fourierCoeff k) * ((besselWeight m k : ℂ) * (w i).fourierCoeff k) =
    ((sobolevWeight (m / 2) k * ‖(w i).fourierCoeff k‖ ^ 2 : ℝ) : ℂ)
  rw [hw, show star ((w i).fourierCoeff k) * ((sobolevWeight (m / 2) k : ℂ) *
      (w i).fourierCoeff k) = (sobolevWeight (m / 2) k : ℂ) *
      (star ((w i).fourierCoeff k) * (w i).fourierCoeff k) by ring,
    Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj',
    Complex.ofReal_mul, Complex.ofReal_pow]

/-- Apply `J^s` to a smooth periodic vector function, yielding a smooth periodic vector function. -/
private def besselLiftSmooth {n N : ℕ} (s : ℝ) (u : Fin N → SmoothPeriodic n) :
    Fin N → SmoothPeriodic n := fun i =>
  (smoothFourierEquiv n).symm
    ⟨fun k => (besselWeight s k : ℂ) * (u i).fourierCoeff k, fun q => by
      set K0 : ℕ := Nat.ceil (max 0 s)
      obtain ⟨C0, _, hC0⟩ := (smoothToSchw n (u i)).decay (q + K0)
      refine ⟨(2 * Real.pi) ^ |s| * C0, fun k => ?_⟩
      have hbw := besselWeight_le_poly s k
      have hfr : 0 ≤ freqBracket k ^ q := pow_nonneg (freqBracket_pos k).le _
      calc freqBracket k ^ q * ‖(besselWeight s k : ℂ) * (u i).fourierCoeff k‖
          = freqBracket k ^ q * (besselWeight s k * ‖(u i).fourierCoeff k‖) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (besselWeight_pos s k).le]
        _ ≤ freqBracket k ^ q *
              (((2 * Real.pi) ^ |s| * freqBracket k ^ K0) * ‖(u i).fourierCoeff k‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbw (norm_nonneg _)) hfr
        _ = (2 * Real.pi) ^ |s| * (freqBracket k ^ (q + K0) * ‖(smoothToSchw n (u i)) k‖) := by
            rw [pow_add]; change _ = (2 * Real.pi) ^ |s| *
              (freqBracket k ^ q * freqBracket k ^ K0 * ‖(u i).fourierCoeff k‖); ring
        _ ≤ (2 * Real.pi) ^ |s| * C0 := mul_le_mul_of_nonneg_left (hC0 k) (by positivity)⟩

private theorem besselLiftSmooth_fourierCoeff {n N : ℕ} (s : ℝ)
    (u : Fin N → SmoothPeriodic n) (i : Fin N) (k : Freq n) :
    (besselLiftSmooth s u i).fourierCoeff k = (besselWeight s k : ℂ) * (u i).fourierCoeff k := by
  change ((smoothFourierEquiv n) ((smoothFourierEquiv n).symm _)).toFun k = _
  rw [LinearEquiv.apply_symm_apply]

private theorem smoothToDist_besselLiftSmooth {n N : ℕ} (s : ℝ)
    (u : Fin N → SmoothPeriodic n) (i : Fin N) :
    smoothToDist n (besselLiftSmooth s u i) = besselPotential s (smoothToDist n (u i)) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext k
  change PeriodicDist.fourierCoeff n (smoothToDist n (besselLiftSmooth s u i)) k =
    PeriodicDist.fourierCoeff n (besselPotential s (smoothToDist n (u i))) k
  rw [fourierCoeff_smoothToDist, fourierCoeff_besselPotential, fourierCoeff_smoothToDist,
    besselLiftSmooth_fourierCoeff]

private theorem norm_vecSobolevHOfSmooth_besselLiftSmooth {n N : ℕ} (s a : ℝ)
    (u : Fin N → SmoothPeriodic n) :
    ‖vecSobolevHOfSmooth a (besselLiftSmooth s u)‖ = ‖vecSobolevHOfSmooth (s + a) u‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_sobolevH_term_eq_norm_sq, ← tsum_sobolevH_term_eq_norm_sq]
  refine tsum_congr fun k => ?_
  simp only [vecSobolevHOfSmooth, sobolevHOfSmooth, fourierCoeff_smoothToDist,
    besselLiftSmooth_fourierCoeff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (besselWeight_pos s k).le, mul_pow]
  rw [← mul_assoc, ← sobolevWeight_eq_besselWeight_sq s k, ← sobolevWeight_add, add_comm a s]

private theorem paraOp_symComp_eq_mul_add_higher {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (u0 : PeriodicDist n) :
    paraOp (symResidReg_pos hr) (symComp hr a b) u0 =
      paraOp hr (symMul hr a b) u0 +
        paraOp (symResidReg_pos hr) (symCompHigher hr a b) u0 := by
  have hval : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ((symComp hr a b).val ξ).toDist =
        ((symMul hr a b).val ξ).toDist + ((symCompHigher hr a b).val ξ).toDist := fun ξ => by
    rw [symComp_val_toDist hr a b ξ, symCompHigher_val_toDist hr a b ξ]
    have h0_abs : Paradifferential.multiIndexAbs (0 : MultiIndex n) = 0 := by
      change ∑ _ : Fin n, (0 : ℕ) = 0; simp
    have h0_mem : (0 : MultiIndex n) ∈ multiIndexBall n (Nat.ceil r) :=
      mem_multiIndexBall_iff.mpr (by rw [h0_abs]; exact Nat.ceil_pos.mpr hr)
    have h0_lt : (Paradifferential.multiIndexAbs (0 : MultiIndex n) : ℝ) < r := by
      rw [h0_abs]; simpa using hr
    rw [← Finset.add_sum_erase _ _ h0_mem]; congr 1
    rw [dite_eq_left h0_lt]
    simp only [h0_abs, pow_zero, one_mul,
      show multiIndexFact (0 : MultiIndex n) = 1 by unfold multiIndexFact; simp,
      Nat.cast_one, inv_one, one_smul]
    have hpa : partialDerivMulti 0 a.val ξ = a.val ξ := by
      unfold partialDerivMulti
      have hgen : ∀ (k : ℕ) (_ : k = 0) (v : Fin k → EuclideanSpace ℝ (Fin n)),
          iteratedFDeriv ℝ k a.val ξ v = a.val ξ := by
        rintro _ rfl v; exact iteratedFDeriv_zero_apply v
      exact hgen _ h0_abs _
    have h0_le : (LittlewoodPaley.multiIndexAbs (0 : MultiIndex n) : ℝ) ≤ r := by
      change ((∑ _ : Fin n, (0 : ℕ) : ℕ) : ℝ) ≤ r; simpa using hr.le
    have hdb : metivierToContinuous n (sub_pos.mpr h0_lt)
        (metivierDerivCLM n 0 h0_le (b.val ξ)) =
        metivierToContinuous n hr (b.val ξ) := by
      apply continuousToDist_injective n
      refine (continuousToDist_metivierToContinuous (sub_pos.mpr h0_lt) _).trans ?_
      refine Eq.trans ?_ (continuousToDist_metivierToContinuous hr _).symm
      change PeriodicDist.distDeriv (0 : MultiIndex n) (b.val ξ).toDist = (b.val ξ).toDist
      apply (PeriodicDist.distFourierEquiv n).injective; ext q
      change PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv 0 (b.val ξ).toDist) q =
        PeriodicDist.fourierCoeff n (b.val ξ).toDist q
      rw [PeriodicDist.fourierCoeff_distDeriv]; simp [fourierDerivSymbol]
    change continuousToDist n _ = continuousToDist n _
    congr 1; rw [hpa, hdb]
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  change PeriodicDist.fourierCoeff n (paraOp (symResidReg_pos hr) (symComp hr a b) u0) ξm =
    PeriodicDist.fourierCoeff n (paraOp hr (symMul hr a b) u0 +
      paraOp (symResidReg_pos hr) (symCompHigher hr a b) u0) ξm
  rw [map_add, TempSeq.add_apply, fourierCoeff_paraOp, fourierCoeff_paraOp, fourierCoeff_paraOp]
  unfold paraOpCoeff; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [fourierCoeff_paraBlockSmooth _ hj2, fourierCoeff_paraBlockSmooth _ hj2,
    fourierCoeff_paraBlockSmooth _ hj2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hval, map_add, TempSeq.add_apply, mul_add, mul_add]

/-- Shifting a coercive Hermitian matrix symbol down by `ε₀ ⟨ξ⟩^m I` preserves coercivity. -/
private theorem isCoerciveHermitianSymbol_shift {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsCoerciveHermitianSymbol hr A c R₀) :
    let ε₀ : ℝ := c / (2 * max 1 ((2 : ℝ) ^ (m / 2)))
    IsCoerciveHermitianSymbol hr
      (matSymSub A (matSymSmul (ε₀ : ℂ) (matBesselSymbol n N m r))) (c / 2) R₀ := by
  set ε₀ : ℝ := c / (2 * max 1 ((2 : ℝ) ^ (m / 2)))
  have hε₀ : 0 < ε₀ := div_pos hA.1 (by positivity)
  refine ⟨by linarith [hA.1], hA.2.1, fun ξ hξ x => ?_⟩
  have hev : matEvalAt hr
      (matSymVal (matSymSub A (matSymSmul (ε₀ : ℂ) (matBesselSymbol n N m r))) ξ) x =
      matEvalAt hr (matSymVal A ξ) x -
        ((ε₀ * (eucBracket ξ) ^ m : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [matSymSub_eval, matSymSmul_eval, matBesselSymbol_eval, smul_smul, ← Complex.ofReal_mul]
  rw [hev]
  refine ⟨?_, fun v => ?_⟩
  · have hH := (hA.2.2 ξ hξ x).1
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) hH.eq
    simp only [Matrix.conjTranspose_apply, star_sub, star_mul, Complex.star_def,
      Complex.conj_ofReal] at hij ⊢
    rw [hij]; by_cases hji : i = j <;> simp [hji, eq_comm]
  · rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hv_re : (star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v).re = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, show star (WithLp.ofLp v i) * WithLp.ofLp v i =
        ((‖v i‖ ^ 2 : ℝ) : ℂ) by
          rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow],
        Complex.ofReal_re]
    rw [hv_re]
    have hbr_le := eucBracket_rpow_le_const_mul_norm_rpow (m := m) (hA.2.1.trans hξ)
    have hε_le : ε₀ * (eucBracket ξ) ^ m ≤ (c / 2) * ‖ξ‖ ^ m := by
      have hpos_m : 0 < max 1 ((2 : ℝ) ^ (m / 2)) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      calc ε₀ * (eucBracket ξ) ^ m
          ≤ ε₀ * (max 1 ((2 : ℝ) ^ (m / 2)) * ‖ξ‖ ^ m) :=
            mul_le_mul_of_nonneg_left hbr_le hε₀.le
        _ = (c / 2) * ‖ξ‖ ^ m := by dsimp only [ε₀]; field_simp [hpos_m.ne']
    have hco := (hA.2.2 ξ hξ x).2 v
    nlinarith [sq_nonneg ‖v‖]

/-- Pure distributional decomposition
`T_A w = ε₀ J^m w + ε₀(T_{⟨ξ⟩^m I} - J^m)w + T_B^* T_B w - E w`
for `B² ≈ A' = A - ε₀ ⟨ξ⟩^m I`. -/
private theorem garding_pt_dist {n N : ℕ} {m r : ℝ} (hr : 0 < r)
    (A : MatrixSymbol n N m r) (B : MatrixSymbol n N (m / 2) r) (ε₀ : ℝ)
    (wd : VecPeriodicDist n N) (i : Fin N) :
    let A' := matSymSub A (matSymSmul (ε₀ : ℂ) (matBesselSymbol n N m r))
    let D_sym := matSymSub (matSymCastOrder (by ring : m / 2 + m / 2 = m) (matSymMul hr B B)) A'
    let H_sym := matSymSub (matSymConjTranspose B) B
    let hiSym : MatrixSymbol n N (m - 1) (symResidReg r) := fun a b =>
      symCastOrder (by ring : m / 2 + m / 2 - 1 = m - 1)
        (symFinSum fun k => symCompHigher hr (B a k) (B k b))
    matParaOp hr A wd i =
      (ε₀ : ℂ) • besselPotential m (wd i) +
      (ε₀ : ℂ) • (paraOp hr (besselSymbol n m r) (wd i) - besselPotential m (wd i)) +
      matParaAdjoint hr B (matParaOp hr B wd) i -
      ((matParaOp hr B (matParaOp hr B wd) i -
          matParaOp (symResidReg_pos hr) (matSymComp hr B B) wd i) +
       matParaOp (symResidReg_pos hr) hiSym wd i +
       matParaOp hr D_sym wd i +
       (matParaAdjoint hr B (matParaOp hr B wd) i -
          matParaOp hr (matSymConjTranspose B) (matParaOp hr B wd) i) +
       matParaOp hr H_sym (matParaOp hr B wd) i) := by
  intro A' D_sym H_sym hiSym
  have hA_split : matParaOp hr A wd i = matParaOp hr A' wd i +
      (ε₀ : ℂ) • paraOp hr (besselSymbol n m r) (wd i) := by
    have h1 := congrFun (matParaOp_sub hr A
      (matSymSmul (ε₀ : ℂ) (matBesselSymbol n N m r)) wd) i
    have h2 : matParaOp hr (matBesselSymbol n N m r) wd i = paraOp hr (besselSymbol n m r) (wd i) :=
      by
        rw [matParaOp_apply]
        refine (Finset.sum_eq_single i (fun j _ hne => ?_)
          (fun h => (h (Finset.mem_univ i)).elim)).trans (by simp [matBesselSymbol])
        simp [matBesselSymbol, hne.symm, paraOp_zero_eq hr]
    have hsm : matParaOp hr (matSymSmul (ε₀ : ℂ) (matBesselSymbol n N m r)) wd i =
        (ε₀ : ℂ) • paraOp hr (besselSymbol n m r) (wd i) := by
      have := congrFun (matParaOp_smul hr (ε₀ : ℂ) (matBesselSymbol n N m r) wd) i
      rw [this, Pi.smul_apply, h2]
    change matParaOp hr A wd i =
      matParaOp hr (matSymSub A (matSymSmul (ε₀ : ℂ) (matBesselSymbol n N m r))) wd i + _
    rw [h1, Pi.sub_apply, hsm]; abel
  have hH_eq : matParaOp hr H_sym (matParaOp hr B wd) i =
      matParaOp hr (matSymConjTranspose B) (matParaOp hr B wd) i -
        matParaOp hr B (matParaOp hr B wd) i := by
    have := congrFun (matParaOp_sub hr (matSymConjTranspose B) B (matParaOp hr B wd)) i
    simpa [H_sym, Pi.sub_apply] using this
  have hD_eq : matParaOp hr D_sym wd i =
      matParaOp hr (matSymCastOrder (by ring : m / 2 + m / 2 = m) (matSymMul hr B B)) wd i -
        matParaOp hr A' wd i := by
    have := congrFun (matParaOp_sub hr
      (matSymCastOrder (by ring : m / 2 + m / 2 = m) (matSymMul hr B B)) A' wd) i
    simpa [D_sym, Pi.sub_apply] using this
  have hcomp : matParaOp (symResidReg_pos hr) (matSymComp hr B B) wd i =
      matParaOp hr (matSymMul hr B B) wd i + matParaOp (symResidReg_pos hr) hiSym wd i := by
    simp only [matParaOp_apply, matSymComp, matSymMul, hiSym, paraOp_symFinSum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcast : paraOp (symResidReg_pos hr)
        (symCastOrder (by ring : m / 2 + m / 2 - 1 = m - 1)
          (symFinSum fun k => symCompHigher hr (B i k) (B k j))) (wd j) =
        ∑ k : Fin N, paraOp (symResidReg_pos hr) (symCompHigher hr (B i k) (B k j)) (wd j) := by
      rw [paraOp_eq_of_val_toDist_eq (symResidReg_pos hr) (symResidReg_pos hr) _
        (symFinSum fun k => symCompHigher hr (B i k) (B k j))
        (fun ξ => symCastOrder_val_toDist _ _ ξ), paraOp_symFinSum]
    rw [hcast, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => paraOp_symComp_eq_mul_add_higher hr (B i k) (B k j) (wd j)
  have hcast_eq := congrFun (matParaOp_eq_of_val_toDist_eq hr hr
    (matSymCastOrder (by ring : m / 2 + m / 2 = m) (matSymMul hr B B))
    (matSymMul hr B B) (fun a b ξ => symCastOrder_val_toDist _ _ ξ) wd) i
  rw [hA_split, hH_eq, hD_eq, hcomp, hcast_eq]; simp only [smul_sub]; abel

/-- Core `L²`-level Gårding inequality on smooth vector functions `(C^∞(𝕋ⁿ))^N`, used to prove
both `paradiff_garding_ineq` (`H^s` inner product) and `paradiff_garding_pairing` (`H^{m/2}`–
`H^{-m/2}` duality pairing). -/
private theorem paradiff_garding_smooth {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsCoerciveHermitianSymbol hr A c R₀) (s t : ℝ) :
    let ε₀ : ℝ := c / (2 * max 1 ((2 : ℝ) ^ (m / 2)))
    0 < ε₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fin N → SmoothPeriodic n,
      (ε₀ / 2) * ‖vecSobolevHOfSmooth (s + m / 2) u‖ ^ 2 -
        C * ‖vecSobolevHOfSmooth t u‖ ^ 2 ≤
      (inner ℂ (vecSobolevHOfSmooth s u)
        (vecSobolevHL2Embed (by linarith : s ≤ s + m - m)
          (matParaOpSobolevCLM hr (s + m) A (vecSobolevHOfSmooth (s + m) u)))).re := by
  set ε₀ : ℝ := c / (2 * max 1 ((2 : ℝ) ^ (m / 2)))
  have hε₀ : 0 < ε₀ := div_pos hA.1 (by positivity)
  set δ : ℝ := min 1 r
  have hδ : 0 < δ := lt_min zero_lt_one hr
  let A' : MatrixSymbol n N m r :=
    matSymSub A (matSymSmul (ε₀ : ℂ) (matBesselSymbol n N m r))
  have hA' : IsCoerciveHermitianSymbol hr A' (c / 2) R₀ := isCoerciveHermitianSymbol_shift hr hA
  obtain ⟨B, hB_pt⟩ := exists_matSymSqrt hr hA'
  let D_sym : MatrixSymbol n N m r :=
    matSymSub (matSymCastOrder (by ring : m / 2 + m / 2 = m) (matSymMul hr B B)) A'
  have hD_supp : ∀ i j : Fin N, ∀ ξ : EuclideanSpace ℝ (Fin n), 2 * R₀ ≤ ‖ξ‖ →
      ((D_sym i j).val ξ).toDist = 0 := fun i j ξ hξ => by
    have hc0 : metivierToContinuous n hr ((D_sym i j).val ξ) = 0 := by
      ext x
      have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j)
        (show matEvalAt hr (matSymVal D_sym ξ) x = 0 by
          dsimp only [D_sym]
          rw [matSymSub_eval, matSymCastOrder_eval, matSymMul_eval, (hB_pt ξ hξ x).2, sub_self])
      exact h
    rw [← continuousToDist_metivierToContinuous hr ((D_sym i j).val ξ), hc0]
    apply (PeriodicDist.distFourierEquiv n).injective; ext q
    change PeriodicDist.fourierCoeff n (continuousToDist n 0) q = 0
    rw [fourierCoeff_continuousToDist]; unfold torusFourierCoeff; simp
  let H_sym : MatrixSymbol n N (m / 2) r := matSymSub (matSymConjTranspose B) B
  have hH_supp : ∀ i j : Fin N, ∀ ξ : EuclideanSpace ℝ (Fin n), 2 * R₀ ≤ ‖ξ‖ →
      ((H_sym i j).val ξ).toDist = 0 := fun i j ξ hξ => by
    have hc0 : metivierToContinuous n hr ((H_sym i j).val ξ) = 0 := by
      ext x
      have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j)
        (show matEvalAt hr (matSymVal H_sym ξ) x = 0 by
          dsimp only [H_sym]
          rw [matSymSub_eval, matSymConjTranspose_eval, (hB_pt ξ hξ x).1.eq, sub_self])
      exact h
    rw [← continuousToDist_metivierToContinuous hr ((H_sym i j).val ξ), hc0]
    apply (PeriodicDist.distFourierEquiv n).injective; ext q
    change PeriodicDist.fourierCoeff n (continuousToDist n 0) q = 0
    rw [fourierCoeff_continuousToDist]; unfold torusFourierCoeff; simp
  -- Assemble error CLMs mapping `(H^{(m-δ)/2})^N →L[ℂ] (H^{-(m-δ)/2})^N`.
  set σ : ℝ := (m - δ) / 2
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let commCLM : VecSobolevHL2 n N (s + σ) →L[ℂ] VecSobolevHL2 n N (-σ) := by
    have hord : -σ ≤ (s + σ) - s - m + δ := by dsimp only [σ]; linarith
    exact (vecSobolevHL2Embed hord).comp (besselLiftCommMatParaOpCLM hr s (s + σ) A)
  let remCompCLM : VecSobolevHL2 n N σ →L[ℂ] VecSobolevHL2 n N (-σ) := by
    have hord : -σ ≤ σ - m / 2 - m / 2 + r := by dsimp only [σ, δ]; linarith [min_le_right 1 r]
    let toB : VecSobolevHL2 n N σ →L[ℂ] VecBesovSpace n N σ 2 2 :=
      ContinuousLinearMap.pi fun i =>
        (besovTwoTwoEquivSobolevH n σ).symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.proj (R := ℂ) i).comp
            (vecSobolevHL2Equiv n N σ).toContinuousLinearMap)
    let fromB : VecBesovSpace n N (σ - m / 2 - m / 2 + r) 2 2 →L[ℂ]
        VecSobolevHL2 n N (σ - m / 2 - m / 2 + r) :=
      (vecSobolevHL2Equiv n N _).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i =>
          (besovTwoTwoEquivSobolevH n _).toContinuousLinearMap.comp
            (ContinuousLinearMap.proj (R := ℂ) i))
    exact (vecSobolevHL2Embed hord).comp
      (fromB.comp ((matParaCompRemainderCLM hr σ (p := 2) (q := 2) B B).comp toB))
  let hiSym : MatrixSymbol n N (m - 1) (symResidReg r) := fun i j =>
    symCastOrder (by ring : m / 2 + m / 2 - 1 = m - 1)
      (symFinSum fun k => symCompHigher hr (B i k) (B k j))
  let hiCLM : VecSobolevHL2 n N σ →L[ℂ] VecSobolevHL2 n N (-σ) := by
    have hord : -σ ≤ σ - (m - 1) := by dsimp only [σ, δ]; linarith [min_le_left 1 r]
    exact (vecSobolevHL2Embed hord).comp (matParaOpSobolevCLM (symResidReg_pos hr) σ hiSym)
  let dCLM : VecSobolevHL2 n N σ →L[ℂ] VecSobolevHL2 n N (-σ) :=
    matParaOpCompactSupportCLM hr σ (-σ) D_sym hD_supp
  let adjErrCLM : VecSobolevHL2 n N σ →L[ℂ] VecSobolevHL2 n N (-σ) := by
    have hord : -σ ≤ (σ - m / 2) - m / 2 + δ := by dsimp only [σ]; linarith
    exact (vecSobolevHL2Embed hord).comp
      ((matParaAdjointSubConjCLM hr (σ - m / 2) B).comp (matParaOpSobolevCLM hr σ B))
  let hCLM : VecSobolevHL2 n N σ →L[ℂ] VecSobolevHL2 n N (-σ) :=
    (matParaOpCompactSupportCLM hr (σ - m / 2) (-σ) H_sym hH_supp).comp
      (matParaOpSobolevCLM hr σ B)
  let errCLM : VecSobolevHL2 n N σ →L[ℂ] VecSobolevHL2 n N (-σ) :=
    remCompCLM + hiCLM + dCLM + adjErrCLM + hCLM
  let smJt : VecSobolevHL2 n N (t - s) →L[ℂ] VecSobolevHL2 n N (-(t - s)) :=
    (vecSobolevHL2Equiv n N (-(t - s))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i =>
        (besselSymbolSubPotentialCLM (s := m) hr (t - s) (-(t - s))).comp
          ((ContinuousLinearMap.proj (R := ℂ) i).comp
            (vecSobolevHL2Equiv n N (t - s)).toContinuousLinearMap))
  set C_err : ℝ := ‖commCLM‖ + ‖errCLM‖
  have hCerr0 : 0 ≤ C_err := by positivity
  have hst : s + σ < s + m / 2 := by dsimp only [σ]; linarith
  have hεy : 0 < ε₀ / (2 * (C_err + 1)) := by positivity
  obtain ⟨Cy, hCy0, hCy⟩ := young_sobolev_interp (n := n) (N := N) hst
    (min_le_right t (s + m / 2)) hεy
  refine ⟨hε₀, ε₀ * ‖smJt‖ + (C_err + 1) * Cy, by positivity, fun u => ?_⟩
  let v_s : VecSobolevHL2 n N s := vecSobolevHOfSmooth s u
  let v_sm : VecSobolevHL2 n N (s + m) := vecSobolevHOfSmooth (s + m) u
  let v_sm2 : VecSobolevHL2 n N (s + m / 2) := vecSobolevHOfSmooth (s + m / 2) u
  let v_sσ : VecSobolevHL2 n N (s + σ) := vecSobolevHOfSmooth (s + σ) u
  let v_t : VecSobolevHL2 n N t := vecSobolevHOfSmooth t u
  let w : Fin N → SmoothPeriodic n := besselLiftSmooth s u
  have hw_fc : ∀ i k, (w i).fourierCoeff k = (besselWeight s k : ℂ) * (u i).fourierCoeff k :=
    besselLiftSmooth_fourierCoeff s u
  have hw_dist : ∀ i, smoothToDist n (w i) = besselPotential s (smoothToDist n (u i)) :=
    smoothToDist_besselLiftSmooth s u
  have hw_norm : ∀ a : ℝ, ‖vecSobolevHOfSmooth a w‖ = ‖vecSobolevHOfSmooth (s + a) u‖ :=
    fun a => norm_vecSobolevHOfSmooth_besselLiftSmooth s a u
  -- Step 1: lift `inner ℂ v_s (T_A v_sm)` to `L²` via `J^s`.
  let TA_sm : VecSobolevHL2 n N s :=
    vecSobolevHL2Embed (by linarith : s ≤ s + m - m) (matParaOpSobolevCLM hr (s + m) A v_sm)
  let TA_w : VecSobolevHL2 n N 0 :=
    vecSobolevHL2Embed (by linarith : (0 : ℝ) ≤ m - m)
      (matParaOpSobolevCLM hr m A (vecSobolevHOfSmooth m w))
  have hlift : inner ℂ v_s TA_sm =
      inner ℂ (vecSobolevHOfSmooth 0 w) TA_w +
      vecSobolevPairing σ (vecSobolevHOfSmooth σ w) (commCLM v_sσ) := by
    have hlhs : inner ℂ v_s TA_sm =
        ∑ i : Fin N, ∑' k : Freq n,
          star ((w i).fourierCoeff k) *
            PeriodicDist.fourierCoeff n
              (besselPotential s (matParaOp hr A (fun j => smoothToDist n (u j)) i)) k := by
      rw [inner_vecSobolevHL2_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sobolevH_eq_zero_lift, inner_sobolevH_eq]
      refine tsum_congr fun k => ?_
      simp only [sobolevWeight_zero, Complex.ofReal_one, one_mul, sobolevHLiftZero_toDist,
        TA_sm, vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        sobolevHEmbed_toDist, matParaOpSobolevCLM_toDist, v_s, v_sm, vecSobolevHOfSmooth,
        sobolevHOfSmooth, fourierCoeff_besselPotential, fourierCoeff_smoothToDist, hw_fc]
    have hsplit_i : ∀ i : Fin N,
        besselPotential s (matParaOp hr A (fun j => smoothToDist n (u j)) i) =
          matParaOp hr A (fun j => smoothToDist n (w j)) i +
          (commCLM v_sσ i).toDist := fun i => by
      change _ = _ + (besselLiftCommMatParaOpCLM hr s (s + σ) A v_sσ i).toDist
      rw [besselLiftCommMatParaOpCLM_toDist]
      have hwu : (fun j => besselPotential s (v_sσ j).toDist) =
          fun j => smoothToDist n (w j) := funext fun j => (hw_dist j).symm
      change _ = _ + (besselPotential s (matParaOp hr A (fun j => smoothToDist n (u j)) i) -
        matParaOp hr A (fun j => besselPotential s (v_sσ j).toDist) i)
      rw [hwu]; abel
    rw [hlhs, inner_vecSobolevHL2_eq]; unfold vecSobolevPairing
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sobolevH_eq]
    have hs1 : Summable fun k : Freq n =>
        star ((w i).fourierCoeff k) *
          PeriodicDist.fourierCoeff n (matParaOp hr A (fun j => smoothToDist n (w j)) i) k := by
      have := (norm_tsum_fourier_pairing_le 0 (vecSobolevHOfSmooth 0 w i)
        (sobolevHEmbed (by norm_num : (-0 : ℝ) ≤ 0) (TA_w i))).1
      exact this.congr fun k => by
        simp [TA_w, vecSobolevHL2Embed, sobolevHEmbed_toDist, vecSobolevHOfSmooth,
          sobolevHOfSmooth, fourierCoeff_smoothToDist, matParaOpSobolevCLM_toDist]
    have hs2 : Summable fun k : Freq n =>
        star ((w i).fourierCoeff k) *
          PeriodicDist.fourierCoeff n ((commCLM v_sσ i).toDist) k := by
      have := (norm_tsum_fourier_pairing_le σ (vecSobolevHOfSmooth σ w i) (commCLM v_sσ i)).1
      exact this.congr fun k => by simp [vecSobolevHOfSmooth, sobolevHOfSmooth,
        fourierCoeff_smoothToDist]
    simp only [sobolevWeight_zero, Complex.ofReal_one, one_mul, TA_w, vecSobolevHL2Embed,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, sobolevHEmbed_toDist,
      vecSobolevHOfSmooth, sobolevHOfSmooth, fourierCoeff_smoothToDist, matParaOpSobolevCLM_toDist]
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun k => ?_
    rw [hsplit_i i, map_add, TempSeq.add_apply, mul_add]
  -- Step 2: decompose `T_A w = ε₀ J^m w + ε₀ (T_{⟨ξ⟩^m I} - J^m) w + (T_B)^* T_B w - E w`.
  have hdecomp_w : inner ℂ (vecSobolevHOfSmooth 0 w) TA_w =
      ((ε₀ * ‖vecSobolevHOfSmooth (m / 2) w‖ ^ 2 : ℝ) : ℂ) +
      (ε₀ : ℂ) * vecSobolevPairing (t - s) (vecSobolevHOfSmooth (t - s) w)
        (smJt (vecSobolevHOfSmooth (t - s) w)) +
      ((‖matParaOpSobolevCLM hr (m / 2) B (vecSobolevHOfSmooth (m / 2) w)‖ ^ 2 : ℝ) : ℂ) -
      vecSobolevPairing σ (vecSobolevHOfSmooth σ w) (errCLM (vecSobolevHOfSmooth σ w)) := by
    let w_σ := vecSobolevHOfSmooth σ w
    let w_m2 := vecSobolevHOfSmooth (m / 2) w
    let w_t := vecSobolevHOfSmooth (t - s) w
    have hpt_dist : ∀ i : Fin N,
        matParaOp hr A (fun j => smoothToDist n (w j)) i =
          (ε₀ : ℂ) • besselPotential m (smoothToDist n (w i)) +
          (ε₀ : ℂ) • (smJt w_t i).toDist +
          matParaAdjoint hr B (matParaOp hr B (fun j => smoothToDist n (w j))) i -
          (errCLM w_σ i).toDist := fun i => by
      have h1 : (adjErrCLM w_σ i).toDist =
          matParaAdjoint hr B (matParaOp hr B (fun j => smoothToDist n (w j))) i -
          matParaOp hr (matSymConjTranspose B)
            (matParaOp hr B (fun j => smoothToDist n (w j))) i := by
        simp only [adjErrCLM, ContinuousLinearMap.comp_apply, vecSobolevHL2Embed,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, sobolevHEmbed_toDist,
          matParaAdjointSubConjCLM_toDist, matParaOpSobolevCLM_toDist, w_σ,
          vecSobolevHOfSmooth, sobolevHOfSmooth]
      have h2 : (hCLM w_σ i).toDist =
          matParaOp hr H_sym (matParaOp hr B (fun j => smoothToDist n (w j))) i := by
        simp only [hCLM, ContinuousLinearMap.comp_apply, matParaOpCompactSupportCLM_toDist,
          matParaOpSobolevCLM_toDist, w_σ, vecSobolevHOfSmooth, sobolevHOfSmooth]
      have h3 : (remCompCLM w_σ i).toDist =
          matParaOp hr B (matParaOp hr B (fun j => smoothToDist n (w j))) i -
          matParaOp (symResidReg_pos hr) (matSymComp hr B B)
            (fun j => smoothToDist n (w j)) i := by
        simp only [remCompCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          sobolevHEmbed_toDist, vecSobolevHL2Equiv_symm_apply, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.proj_apply]
        change (matParaCompRemainderCLM hr σ (p := 2) (q := 2) B B
          (fun j => (besovTwoTwoEquivSobolevH n σ).symm (w_σ j)) i).toDist = _
        rw [matParaCompRemainderCLM_toDist]; rfl
      have h4 : (hiCLM w_σ i).toDist =
          matParaOp (symResidReg_pos hr) hiSym (fun j => smoothToDist n (w j)) i := by
        simp only [hiCLM, ContinuousLinearMap.comp_apply, vecSobolevHL2Embed,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, sobolevHEmbed_toDist,
          matParaOpSobolevCLM_toDist, w_σ, vecSobolevHOfSmooth, sobolevHOfSmooth]
      have h5 : (dCLM w_σ i).toDist =
          matParaOp hr D_sym (fun j => smoothToDist n (w j)) i := by
        simp only [dCLM, matParaOpCompactSupportCLM_toDist, w_σ, vecSobolevHOfSmooth,
          sobolevHOfSmooth]
      have herr_sum : (errCLM w_σ i).toDist =
          (remCompCLM w_σ i).toDist + (hiCLM w_σ i).toDist + (dCLM w_σ i).toDist +
          (adjErrCLM w_σ i).toDist + (hCLM w_σ i).toDist := rfl
      have hsm_eq : (smJt w_t i).toDist =
          paraOp hr (besselSymbol n m r) (smoothToDist n (w i)) -
          besselPotential m (smoothToDist n (w i)) := rfl
      rw [herr_sum, h1, h2, h3, h4, h5, hsm_eq]
      exact garding_pt_dist hr A B ε₀ (fun j => smoothToDist n (w j)) i
    have hTB_inner : ∑ i : Fin N, ∑' k : Freq n,
        star ((w i).fourierCoeff k) *
          PeriodicDist.fourierCoeff n
            (matParaAdjoint hr B (matParaOp hr B (fun j => smoothToDist n (w j))) i) k =
        ((‖matParaOpSobolevCLM hr (m / 2) B w_m2‖ ^ 2 : ℝ) : ℂ) := by
      let u_p : VecSobolevHL2 n N (max (m / 2) (m / 2)) := vecSobolevHOfSmooth _ w
      let v_p : VecSobolevHL2 n N (max 0 (m / 2 - m / 2)) :=
        vecSobolevHL2Embed (by simp : max 0 (m / 2 - m / 2) ≤ (m / 2) - (m / 2))
          (matParaOpSobolevCLM hr (m / 2) B w_m2)
      have hp := vecSobolevPairing_matParaOp_eq hr (m / 2) B u_p v_p
      have hL : inner ℂ
          (vecSobolevHL2Embed (by linarith [le_max_right (m / 2) (m / 2)] :
              (0 : ℝ) ≤ max (m / 2) (m / 2) - m / 2)
            (matParaOpSobolevCLM hr (max (m / 2) (m / 2)) B u_p))
          (vecSobolevHL2Embed (le_max_left 0 (m / 2 - m / 2)) v_p) =
          ((‖matParaOpSobolevCLM hr (m / 2) B w_m2‖ ^ 2 : ℝ) : ℂ) := by
        have heq1 : vecSobolevHL2Embed (by linarith [le_max_right (m / 2) (m / 2)] :
              (0 : ℝ) ≤ max (m / 2) (m / 2) - m / 2)
            (matParaOpSobolevCLM hr (max (m / 2) (m / 2)) B u_p) =
          vecSobolevHL2Embed (by linarith : (0 : ℝ) ≤ m / 2 - m / 2)
            (matParaOpSobolevCLM hr (m / 2) B w_m2) :=
          PiLp.ext fun i => SobolevH.ext (by
            simp only [vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
              AddHom.coe_mk, sobolevHEmbed_toDist, matParaOpSobolevCLM_toDist, u_p, w_m2,
              vecSobolevHOfSmooth, sobolevHOfSmooth])
        have heq2 : vecSobolevHL2Embed (le_max_left 0 (m / 2 - m / 2)) v_p =
          vecSobolevHL2Embed (by linarith : (0 : ℝ) ≤ m / 2 - m / 2)
            (matParaOpSobolevCLM hr (m / 2) B w_m2) :=
          PiLp.ext fun i => SobolevH.ext rfl
        rw [heq1, heq2, inner_self_eq_norm_sq_to_K]
        rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
        change ((‖vecSobolevHL2Embed (by linarith : (0 : ℝ) ≤ m / 2 - m / 2)
          (matParaOpSobolevCLM hr (m / 2) B w_m2)‖ ^ 2 : ℝ) : ℂ) = _
        congr 1
        rw [norm_vecSobolevHL2_sq, norm_vecSobolevHL2_sq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← tsum_sobolevH_term_eq_norm_sq, ← tsum_sobolevH_term_eq_norm_sq]
        refine tsum_congr fun k => ?_
        simp only [vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, sobolevHEmbed_toDist, show (0 : ℝ) = m / 2 - m / 2 by ring]
      rw [hL] at hp
      refine Eq.trans ?_ hp.symm
      unfold vecSobolevPairing
      refine Finset.sum_congr rfl fun i _ => tsum_congr fun k => ?_
      simp only [u_p, v_p, w_m2, vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, sobolevHEmbed_toDist, vecSobolevHOfSmooth,
        sobolevHOfSmooth, fourierCoeff_smoothToDist, matParaAdjointSobolevCLM_toDist,
        matParaOpSobolevCLM_toDist]
    -- Combine the 4 terms cleanly using `tsum_add` / `tsum_sub`.
    rw [inner_vecSobolevHL2_eq, Complex.ofReal_mul, ← inner_besselPotential_eq_norm_sq m w,
      ← hTB_inner]
    rw [Finset.mul_sum]; unfold vecSobolevPairing; rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sobolevH_eq]
    have hS1 : Summable fun k : Freq n =>
        (ε₀ : ℂ) * (star ((w i).fourierCoeff k) *
          PeriodicDist.fourierCoeff n (besselPotential m (smoothToDist n (w i))) k) := by
      have := (norm_tsum_fourier_pairing_le (m / 2) (vecSobolevHOfSmooth (m / 2) w i)
        (sobolevHEmbed (by linarith : -(m / 2) ≤ m / 2 - m)
          (sobolevHLift n (m / 2) m (vecSobolevHOfSmooth (m / 2) w i)))).1.mul_left (ε₀ : ℂ)
      exact this.congr fun k => by
        simp [sobolevHEmbed_toDist, sobolevHLift_toDist, vecSobolevHOfSmooth, sobolevHOfSmooth,
          fourierCoeff_smoothToDist]
    have hS2 : Summable fun k : Freq n =>
        (ε₀ : ℂ) * (star (PeriodicDist.fourierCoeff n (w_t i).toDist k) *
          PeriodicDist.fourierCoeff n (smJt w_t i).toDist k) :=
      (norm_tsum_fourier_pairing_le (t - s) (w_t i) (smJt w_t i)).1.mul_left (ε₀ : ℂ)
    have hS3 : Summable fun k : Freq n =>
        star ((w i).fourierCoeff k) *
          PeriodicDist.fourierCoeff n
            (matParaAdjoint hr B (matParaOp hr B (fun j => smoothToDist n (w j))) i) k := by
      have := (norm_tsum_fourier_pairing_le (m / 2) (vecSobolevHOfSmooth (m / 2) w i)
        (vecSobolevHL2Embed (by linarith : -(m / 2) ≤ 0 - m / 2)
          (matParaAdjointSobolevCLM hr 0 B
            (vecSobolevHL2Embed (by linarith : (0 : ℝ) ≤ m / 2 - m / 2)
              (matParaOpSobolevCLM hr (m / 2) B w_m2))) i)).1
      exact this.congr fun k => by
        simp only [w_m2, vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp, sobolevHEmbed_toDist, vecSobolevHOfSmooth,
          sobolevHOfSmooth, fourierCoeff_smoothToDist, matParaAdjointSobolevCLM_toDist,
          matParaOpSobolevCLM_toDist]
    have hS4 : Summable fun k : Freq n =>
        star (PeriodicDist.fourierCoeff n (w_σ i).toDist k) *
          PeriodicDist.fourierCoeff n (errCLM w_σ i).toDist k :=
      (norm_tsum_fourier_pairing_le σ (w_σ i) (errCLM w_σ i)).1
    rw [← tsum_mul_left, ← tsum_mul_left, ← hS1.tsum_add hS2,
      ← (hS1.add hS2).tsum_add hS3, ← ((hS1.add hS2).add hS3).tsum_sub hS4]
    refine tsum_congr fun k => ?_
    simp only [sobolevWeight_zero, Complex.ofReal_one, one_mul, TA_w, vecSobolevHL2Embed,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, sobolevHEmbed_toDist,
      matParaOpSobolevCLM_toDist, vecSobolevHOfSmooth, sobolevHOfSmooth,
      fourierCoeff_smoothToDist]
    rw [hpt_dist i, map_sub, map_add, map_add, map_smul, map_smul]
    simp only [vecSobolevHOfSmooth, sobolevHOfSmooth, fourierCoeff_smoothToDist, w_σ, w_t]
    change star ((w i).fourierCoeff k) *
        ((ε₀ : ℂ) * _ + (ε₀ : ℂ) * _ + _ - _) = _
    ring
  -- Step 3: combine bounds and apply Young's interpolation!
  have hre : ε₀ * ‖vecSobolevHOfSmooth (s + m / 2) u‖ ^ 2 -
      ε₀ * ‖smJt‖ * ‖v_t‖ ^ 2 -
      C_err * ‖v_sσ‖ ^ 2 ≤
      (inner ℂ v_s TA_sm).re := by
    rw [hlift, hdecomp_w]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    have hcomm_bd : -‖commCLM‖ * ‖v_sσ‖ ^ 2 ≤
        (vecSobolevPairing σ (vecSobolevHOfSmooth σ w) (commCLM v_sσ)).re := by
      have h1 := (Complex.abs_re_le_norm _).trans
        (vecSobolevPairing_norm_le σ (vecSobolevHOfSmooth σ w) (commCLM v_sσ))
      have h2 := commCLM.le_opNorm v_sσ
      rw [hw_norm σ] at h1
      have := (abs_le.mp h1).1
      nlinarith [norm_nonneg v_sσ, norm_nonneg commCLM]
    have herr_bd : -‖errCLM‖ * ‖v_sσ‖ ^ 2 ≤
        -(vecSobolevPairing σ (vecSobolevHOfSmooth σ w) (errCLM (vecSobolevHOfSmooth σ w))).re := by
      have h1 := (Complex.abs_re_le_norm _).trans
        (vecSobolevPairing_norm_le σ (vecSobolevHOfSmooth σ w)
          (errCLM (vecSobolevHOfSmooth σ w)))
      have h2 := errCLM.le_opNorm (vecSobolevHOfSmooth σ w)
      rw [hw_norm σ] at h1 h2
      have := (abs_le.mp h1).2
      nlinarith [norm_nonneg v_sσ, norm_nonneg errCLM]
    have hsm_bd : -ε₀ * ‖smJt‖ * ‖v_t‖ ^ 2 ≤
        ((ε₀ : ℂ) * vecSobolevPairing (t - s) (vecSobolevHOfSmooth (t - s) w)
          (smJt (vecSobolevHOfSmooth (t - s) w))).re := by
      rw [Complex.re_ofReal_mul]
      have h1 := (Complex.abs_re_le_norm _).trans
        (vecSobolevPairing_norm_le (t - s) (vecSobolevHOfSmooth (t - s) w)
          (smJt (vecSobolevHOfSmooth (t - s) w)))
      have h2 := smJt.le_opNorm (vecSobolevHOfSmooth (t - s) w)
      have hwn : ‖vecSobolevHOfSmooth (t - s) w‖ = ‖v_t‖ :=
        (hw_norm (t - s)).trans (by
          simp only [v_t, PiLp.norm_eq_of_L2]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; exact congrArg (fun x : ℝ => (sobolevHNorm x (smoothToDist n (u i))).toReal)
            (by ring))
      rw [hwn] at h1 h2
      have h3 : -(‖smJt‖ * ‖v_t‖ ^ 2) ≤
          (vecSobolevPairing (t - s) (vecSobolevHOfSmooth (t - s) w)
            (smJt (vecSobolevHOfSmooth (t - s) w))).re := by
        nlinarith [(abs_le.mp h1).1, norm_nonneg v_t, norm_nonneg smJt]
      nlinarith [hε₀, h3]
    rw [hw_norm (m / 2)]
    linarith [sq_nonneg ‖matParaOpSobolevCLM hr (m / 2) B (vecSobolevHOfSmooth (m / 2) w)‖]
  have hy := hCy v_sm2
  have h2 : ‖vecSobolevHL2Embed (min_le_right t (s + m / 2)) v_sm2‖ ^ 2 ≤ ‖v_t‖ ^ 2 := by
    simp only [norm_vecSobolevHL2_sq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmono : sobolevHNormSq (min t (s + m / 2)) (smoothToDist n (u i)) ≤
        sobolevHNormSq t (smoothToDist n (u i)) := by
      unfold sobolevHNormSq
      refine tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
      have hge1 : (1 : ℝ) ≤ 1 + (2 * Real.pi) ^ 2 * freqNormSq k := by
        have := freqNormSq_nonneg k; nlinarith [sq_nonneg (2 * Real.pi)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hge1 (min_le_left t (s + m / 2))) (sq_nonneg _)
    have hle_n : ‖sobolevHEmbed (min_le_right t (s + m / 2)) (v_sm2 i)‖ ≤ ‖v_t i‖ :=
      ENNReal.toReal_mono (v_t i).mem.ne (ENNReal.rpow_le_rpow hmono (by norm_num))
    exact pow_le_pow_left₀ (norm_nonneg _) hle_n 2
  have hε_mul : C_err * (ε₀ / (2 * (C_err + 1))) ≤ ε₀ / 2 := by
    have hpos : 0 < C_err + 1 := by linarith
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hv_eq : ‖vecSobolevHL2Embed (by dsimp only [σ]; linarith : s + σ ≤ s + m / 2) v_sm2‖ =
      ‖v_sσ‖ := congrArg norm (PiLp.ext fun i => SobolevH.ext rfl)
  rw [hv_eq] at hy
  have h1 : C_err * ‖v_sσ‖ ^ 2 ≤ (ε₀ / 2) * ‖v_sm2‖ ^ 2 + C_err * Cy * ‖v_t‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hy.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h2 hCy0))) hCerr0
    nlinarith [sq_nonneg ‖v_sm2‖, sq_nonneg ‖v_t‖]
  change (ε₀ / 2) * ‖v_sm2‖ ^ 2 - (ε₀ * ‖smJt‖ + (C_err + 1) * Cy) * ‖v_t‖ ^ 2 ≤
    (inner ℂ v_s TA_sm).re
  nlinarith [hre, h1, hCy0, sq_nonneg ‖v_t‖]

/-! ### 3. Sharp Gårding inequality, skew-Hermitian energy bound, and Lax–Milgram -/

/-- **Sharp Gårding inequality (`H^s` inner-product form)** for any coercive Hermitian matrix
symbol `A ∈ Γ^m_r(𝕋ⁿ; ℂ^{N × N})` (`r > 0`) and any `s, t ∈ ℝ`. -/
theorem paradiff_garding_ineq {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsCoerciveHermitianSymbol hr A c R₀) (s t : ℝ) :
    let σ₀ : ℝ := max (max s (s + m)) (max (s + m / 2) t)
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ u : VecSobolevHL2 n N σ₀,
      ε * ‖vecSobolevHL2Embed
          (le_trans (le_max_left _ _) (le_max_right _ _) : s + m / 2 ≤ σ₀) u‖ ^ 2 -
        C * ‖vecSobolevHL2Embed
          (le_trans (le_max_right _ _) (le_max_right _ _) : t ≤ σ₀) u‖ ^ 2 ≤
      (inner ℂ
        (vecSobolevHL2Embed (le_trans (le_max_left _ _) (le_max_left _ _) : s ≤ σ₀) u)
        (vecSobolevHL2Embed
          (by
            have hle : s + m ≤ max (max s (s + m)) (max (s + m / 2) t) :=
              le_trans (le_max_right s (s + m)) (le_max_left _ _)
            linarith : s ≤ σ₀ - m)
          (matParaOpSobolevCLM hr σ₀ A u))).re := by
  set σ₀ : ℝ := max (max s (s + m)) (max (s + m / 2) t)
  set ε₀ : ℝ := c / (2 * max 1 ((2 : ℝ) ^ (m / 2)))
  obtain ⟨hε₀, C, hC0, hsm⟩ := paradiff_garding_smooth hr hA s t
  refine ⟨ε₀ / 2, C, by linarith, hC0, fun u => ?_⟩
  let L : VecSobolevHL2 n N σ₀ → ℝ := fun v =>
    (ε₀ / 2) * ‖vecSobolevHL2Embed
        (le_trans (le_max_left _ _) (le_max_right _ _) : s + m / 2 ≤ σ₀) v‖ ^ 2 -
      C * ‖vecSobolevHL2Embed
        (le_trans (le_max_right _ _) (le_max_right _ _) : t ≤ σ₀) v‖ ^ 2
  let R : VecSobolevHL2 n N σ₀ → ℝ := fun v =>
    (inner ℂ
      (vecSobolevHL2Embed (le_trans (le_max_left _ _) (le_max_left _ _) : s ≤ σ₀) v)
      (vecSobolevHL2Embed
        (by
          have hle : s + m ≤ max (max s (s + m)) (max (s + m / 2) t) :=
            le_trans (le_max_right s (s + m)) (le_max_left _ _)
          linarith : s ≤ σ₀ - m)
        (matParaOpSobolevCLM hr σ₀ A v))).re
  have hL_cont : Continuous L :=
    (continuous_const.mul ((vecSobolevHL2Embed _).continuous.norm.pow 2)).sub
      (continuous_const.mul ((vecSobolevHL2Embed _).continuous.norm.pow 2))
  have hR_cont : Continuous R :=
    Complex.continuous_re.comp (continuous_inner.comp
      ((vecSobolevHL2Embed _).continuous.prodMk
        (((vecSobolevHL2Embed _).comp (matParaOpSobolevCLM hr σ₀ A)).continuous)))
  have hcl : IsClosed {v : VecSobolevHL2 n N σ₀ | L v ≤ R v} := isClosed_le hL_cont hR_cont
  have hsub : Set.range (vecSobolevHOfSmooth (n := n) (N := N) σ₀) ⊆
      {v | L v ≤ R v} := by
    rintro _ ⟨w, rfl⟩
    have h := hsm w
    change L (vecSobolevHOfSmooth σ₀ w) ≤ R (vecSobolevHOfSmooth σ₀ w)
    have hR_eq : R (vecSobolevHOfSmooth σ₀ w) =
        (inner ℂ (vecSobolevHOfSmooth s w)
          (vecSobolevHL2Embed (by linarith : s ≤ s + m - m)
            (matParaOpSobolevCLM hr (s + m) A (vecSobolevHOfSmooth (s + m) w)))).re := by
      dsimp only [R]; congr 2
      exact PiLp.ext fun i => SobolevH.ext (by
        simp only [vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, sobolevHEmbed_toDist, matParaOpSobolevCLM_toDist,
          vecSobolevHOfSmooth, sobolevHOfSmooth])
    rw [hR_eq]; exact h
  exact closure_minimal hsub hcl (dense_vecSobolevHOfSmooth n N σ₀ u)

/-- **Sharp Gårding inequality (`H^{m/2}`–`H^{-m/2}` duality-pairing form)** for coercive
Hermitian matrix symbols `A ∈ Γ^m_r` (`m ≥ 0`, `r > 0`) and any `t ≤ m / 2`. -/
theorem paradiff_garding_pairing {n N : ℕ} {m r c R₀ t : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsCoerciveHermitianSymbol hr A c R₀) (ht : t ≤ m / 2) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ u : VecSobolevHL2 n N (m / 2),
      ε * ‖u‖ ^ 2 - C * ‖vecSobolevHL2Embed ht u‖ ^ 2 ≤
      (vecSobolevPairing (m / 2) u
        (vecSobolevHL2Embed (by linarith : -(m / 2) ≤ m / 2 - m)
          (matParaOpSobolevCLM hr (m / 2) A u))).re := by
  set ε₀ : ℝ := c / (2 * max 1 ((2 : ℝ) ^ (m / 2)))
  obtain ⟨hε₀, C, hC0, hsm⟩ := paradiff_garding_smooth hr hA 0 t
  refine ⟨ε₀ / 2, C, by linarith, hC0, fun u => ?_⟩
  let L : VecSobolevHL2 n N (m / 2) → ℝ := fun v =>
    (ε₀ / 2) * ‖v‖ ^ 2 - C * ‖vecSobolevHL2Embed ht v‖ ^ 2
  let R : VecSobolevHL2 n N (m / 2) → ℝ := fun v =>
    (vecSobolevPairing (m / 2) v
      (vecSobolevHL2Embed (by linarith : -(m / 2) ≤ m / 2 - m)
        (matParaOpSobolevCLM hr (m / 2) A v))).re
  have hL_cont : Continuous L :=
    (continuous_const.mul (continuous_norm.pow 2)).sub
      (continuous_const.mul ((vecSobolevHL2Embed ht).continuous.norm.pow 2))
  have hR_cont : Continuous R :=
    Complex.continuous_re.comp
      (continuous_vecSobolevPairing_comp (m / 2) continuous_id
        ((vecSobolevHL2Embed (by linarith : -(m / 2) ≤ m / 2 - m)).continuous.comp
          (matParaOpSobolevCLM hr (m / 2) A).continuous))
  have hcl : IsClosed {v : VecSobolevHL2 n N (m / 2) | L v ≤ R v} := isClosed_le hL_cont hR_cont
  have hsub : Set.range (vecSobolevHOfSmooth (n := n) (N := N) (m / 2)) ⊆ {v | L v ≤ R v} := by
    rintro _ ⟨w, rfl⟩
    have h := hsm w
    have hR_eq : R (vecSobolevHOfSmooth (m / 2) w) =
        (inner ℂ (vecSobolevHOfSmooth 0 w)
          (vecSobolevHL2Embed (by linarith : (0 : ℝ) ≤ 0 + m - m)
            (matParaOpSobolevCLM hr (0 + m) A (vecSobolevHOfSmooth (0 + m) w)))).re := by
      dsimp only [R]; congr 1; unfold vecSobolevPairing; rw [inner_vecSobolevHL2_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sobolevH_eq]; refine tsum_congr fun k => ?_
      simp [sobolevWeight_zero, vecSobolevHOfSmooth, sobolevHOfSmooth,
        vecSobolevHL2Embed, sobolevHEmbed_toDist,
        fourierCoeff_smoothToDist, matParaOpSobolevCLM_toDist]
    rw [show 0 + m / 2 = m / 2 by ring] at h
    change L (vecSobolevHOfSmooth (m / 2) w) ≤ R (vecSobolevHOfSmooth (m / 2) w)
    rw [hR_eq]; exact h
  exact closure_minimal hsub hcl (dense_vecSobolevHOfSmooth n N (m / 2) u)

/-- **Zero-loss skew-Hermitian paradifferential energy estimate** (reused in **Theorem 5.4**):
for `r ≥ 1` and `A ∈ Γ^1_r(𝕋ⁿ; ℂ^{N × N})` with skew-Hermitian principal symbol
`A(x, ξ)^H = -A(x, ξ)` on `{‖ξ‖ ≥ R₀}`,
`|Re ⟨u, T_A u⟩_{H^s}| ≤ C ‖u‖_{H^s}²` for every `s ∈ ℝ`. -/
theorem paradiff_skew_adjoint_energy_le {n N : ℕ} {r R₀ : ℝ} (hr : 1 ≤ r)
    {A : MatrixSymbol n N 1 r}
    (hskew : ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ → ∀ x : Torus n,
      (matEvalAt (by linarith : 0 < r) (matSymVal A ξ) x).conjTranspose =
        -matEvalAt (by linarith : 0 < r) (matSymVal A ξ) x) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VecSobolevHL2 n N (max s (s + 1)),
      |(inner ℂ (vecSobolevHL2Embed (le_max_left s (s + 1)) u)
        (vecSobolevHL2Embed (by linarith [le_max_right s (s + 1)] :
            s ≤ max s (s + 1) - 1)
          (matParaOpSobolevCLM (by linarith : 0 < r) (max s (s + 1)) A u))).re| ≤
        C * ‖vecSobolevHL2Embed (le_max_left s (s + 1)) u‖ ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hmin1 : min 1 r = 1 := min_eq_left hr
  let K_sym : MatrixSymbol n N 1 r := matSymAdd (matSymConjTranspose A) A
  have hK_supp : ∀ i j : Fin N, ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ →
      ((K_sym i j).val ξ).toDist = 0 := fun i j ξ hξ => by
    have hc0 : metivierToContinuous n hr0 ((K_sym i j).val ξ) = 0 := by
      ext x
      have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j)
        (show matEvalAt hr0 (matSymVal K_sym ξ) x = 0 by
          ext a b
          simp only [matEvalAt, matSymVal, K_sym, matSymAdd, symAdd, map_add,
            ContinuousMap.add_apply, Matrix.zero_apply]
          have hc := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M a b) (hskew ξ hξ x)
          have hct := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M a b)
            (matSymConjTranspose_eval hr0 A ξ x)
          simp only [matEvalAt, matSymVal, Matrix.neg_apply] at hct hc
          rw [hct, hc]; ring)
      exact h
    rw [← continuousToDist_metivierToContinuous hr0 ((K_sym i j).val ξ), hc0]
    apply (PeriodicDist.distFourierEquiv n).injective; ext q
    change PeriodicDist.fourierCoeff n (continuousToDist n 0) q = 0
    rw [fourierCoeff_continuousToDist]; unfold torusFourierCoeff; simp
  let adjCLM : VecSobolevHL2 n N 0 →L[ℂ] VecSobolevHL2 n N 0 :=
    (vecSobolevHL2Embed (by linarith [hmin1] : (0 : ℝ) ≤ 0 - 1 + min 1 r)).comp
      (matParaAdjointSubConjCLM hr0 0 A)
  let kCLM : VecSobolevHL2 n N 0 →L[ℂ] VecSobolevHL2 n N 0 :=
    matParaOpCompactSupportCLM hr0 0 0 K_sym hK_supp
  let commCLM : VecSobolevHL2 n N s →L[ℂ] VecSobolevHL2 n N 0 :=
    (vecSobolevHL2Embed (by linarith [hmin1] : (0 : ℝ) ≤ s - s - 1 + min 1 r)).comp
      (besselLiftCommMatParaOpCLM hr0 s s A)
  set C : ℝ := (‖adjCLM‖ + ‖kCLM‖) / 2 + ‖commCLM‖
  refine ⟨C, by positivity, fun u => ?_⟩
  let σ₀ : ℝ := max s (s + 1)
  let L : VecSobolevHL2 n N σ₀ → ℝ := fun v =>
    |(inner ℂ (vecSobolevHL2Embed (le_max_left s (s + 1)) v)
      (vecSobolevHL2Embed (by linarith [le_max_right s (s + 1)] : s ≤ σ₀ - 1)
        (matParaOpSobolevCLM hr0 σ₀ A v))).re|
  let R : VecSobolevHL2 n N σ₀ → ℝ := fun v =>
    C * ‖vecSobolevHL2Embed (le_max_left s (s + 1)) v‖ ^ 2
  have hL_cont : Continuous L :=
    continuous_abs.comp (Complex.continuous_re.comp (continuous_inner.comp
      ((vecSobolevHL2Embed _).continuous.prodMk
        (((vecSobolevHL2Embed _).comp (matParaOpSobolevCLM hr0 σ₀ A)).continuous))))
  have hR_cont : Continuous R :=
    continuous_const.mul ((vecSobolevHL2Embed _).continuous.norm.pow 2)
  have hsub : Set.range (vecSobolevHOfSmooth (n := n) (N := N) σ₀) ⊆ {v | L v ≤ R v} := by
    rintro _ ⟨w, rfl⟩
    let z : Fin N → SmoothPeriodic n := besselLiftSmooth s w
    have hz_fc : ∀ i k, (z i).fourierCoeff k = (besselWeight s k : ℂ) * (w i).fourierCoeff k :=
      besselLiftSmooth_fourierCoeff s w
    have hz_dist : ∀ i, smoothToDist n (z i) = besselPotential s (smoothToDist n (w i)) :=
      smoothToDist_besselLiftSmooth s w
    let z0 : VecSobolevHL2 n N 0 := vecSobolevHOfSmooth 0 z
    let z1 : VecSobolevHL2 n N 1 := vecSobolevHOfSmooth 1 z
    let ws : VecSobolevHL2 n N s := vecSobolevHOfSmooth s w
    let Tz0 : VecSobolevHL2 n N 0 :=
      vecSobolevHL2Embed (by norm_num : (0 : ℝ) ≤ 1 - 1) (matParaOpSobolevCLM hr0 1 A z1)
    let Tsz0 : VecSobolevHL2 n N 0 :=
      vecSobolevHL2Embed (by norm_num : (0 : ℝ) ≤ 1 - 1) (matParaAdjointSobolevCLM hr0 1 A z1)
    have hz0_norm : ‖z0‖ = ‖ws‖ := by
      have : z0 = WithLp.toLp 2 (fun i => sobolevHLiftZero n s (ws i)) :=
        PiLp.ext fun i => SobolevH.ext (hz_dist i)
      rw [this, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      change ‖sobolevHLiftZero n s (ws i)‖ ^ 2 = ‖ws i‖ ^ 2
      rw [(sobolevHLiftZero n s).norm_map]
    -- Lift `⟨w, T_A w⟩_{H^s} = ⟨z, T_A z⟩_{L²} + ⟨z, [J^s, T_A] w⟩_{L²}`
    have hlift_re : L (vecSobolevHOfSmooth σ₀ w) ≤
        |(inner ℂ z0 Tz0).re| + ‖commCLM‖ * ‖ws‖ ^ 2 := by
      have heq : inner ℂ (vecSobolevHL2Embed (le_max_left s (s + 1)) (vecSobolevHOfSmooth σ₀ w))
          (vecSobolevHL2Embed (by linarith [le_max_right s (s + 1)] : s ≤ σ₀ - 1)
            (matParaOpSobolevCLM hr0 σ₀ A (vecSobolevHOfSmooth σ₀ w))) =
        inner ℂ z0 Tz0 + inner ℂ z0 (commCLM ws) := by
        rw [inner_vecSobolevHL2_eq, inner_vecSobolevHL2_eq, inner_vecSobolevHL2_eq,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sobolevH_eq_zero_lift, inner_sobolevH_eq, inner_sobolevH_eq, inner_sobolevH_eq]
        have hs1 := summable_sobolevH_inner (z0 i) (Tz0 i)
        have hs2 := summable_sobolevH_inner (z0 i) (commCLM ws i)
        rw [← hs1.tsum_add hs2]
        refine tsum_congr fun k => ?_
        have hsp : besselPotential s (matParaOp hr0 A (fun j => smoothToDist n (w j)) i) =
            matParaOp hr0 A (fun j => smoothToDist n (z j)) i + (commCLM ws i).toDist := by
          change _ = _ + (besselLiftCommMatParaOpCLM hr0 s s A ws i).toDist
          rw [besselLiftCommMatParaOpCLM_toDist]
          have : (fun j => besselPotential s (ws j).toDist) =
              fun j => smoothToDist n (z j) := funext fun j => (hz_dist j).symm
          change _ = _ + (besselPotential s (matParaOp hr0 A (fun j => smoothToDist n (w j)) i) -
            matParaOp hr0 A (fun j => besselPotential s (ws j).toDist) i)
          rw [this]; abel
        simp only [sobolevWeight_zero, Complex.ofReal_one, one_mul, sobolevHLiftZero_toDist,
          vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          sobolevHEmbed_toDist, matParaOpSobolevCLM_toDist, vecSobolevHOfSmooth, sobolevHOfSmooth,
          fourierCoeff_besselPotential, fourierCoeff_smoothToDist, z0, z1, Tz0, hz_fc, hsp,
          map_add, TempSeq.add_apply, mul_add]
      have hcomm_bd : |(inner ℂ z0 (commCLM ws)).re| ≤ ‖commCLM‖ * ‖ws‖ ^ 2 := by
        calc |(inner ℂ z0 (commCLM ws)).re| ≤ ‖inner ℂ z0 (commCLM ws)‖ :=
              Complex.abs_re_le_norm _
          _ ≤ ‖z0‖ * ‖commCLM ws‖ := norm_inner_le_norm z0 _
          _ ≤ ‖ws‖ * (‖commCLM‖ * ‖ws‖) := by
              rw [hz0_norm]; gcongr; exact commCLM.le_opNorm ws
          _ = ‖commCLM‖ * ‖ws‖ ^ 2 := by ring
      change |(inner ℂ _ _).re| ≤ _
      rw [heq, Complex.add_re]
      exact (abs_add_le _ _).trans (add_le_add le_rfl hcomm_bd)
    -- `2 Re ⟨z, T_A z⟩_{L²} = ⟨z, (T_A + (T_A)^*) z⟩_{L²} = ⟨z, (adjCLM + kCLM) z⟩_{L²}`.
    have hsym_bd : |(inner ℂ z0 Tz0).re| ≤
        ((‖adjCLM‖ + ‖kCLM‖) / 2) * ‖ws‖ ^ 2 := by
      have hp := vecSobolevPairing_matParaOp_eq hr0 0 A
        (vecSobolevHOfSmooth (max 0 1) z) (vecSobolevHOfSmooth (max 0 (1 - 0)) z)
      have hconj : inner ℂ Tz0 z0 = inner ℂ z0 Tsz0 := by
        rw [vecSobolevPairing_zero_eq_inner] at hp
        convert hp using 1
        · congr 1
          exact PiLp.ext fun i => SobolevH.ext (by
            simp only [Tz0, vecSobolevHL2Embed, LinearMap.mkContinuous_apply,
              LinearMap.coe_mk, AddHom.coe_mk, sobolevHEmbed_toDist,
              matParaOpSobolevCLM_toDist, vecSobolevHOfSmooth, sobolevHOfSmooth, z1])
        · congr 1; exact PiLp.ext fun i => SobolevH.ext (by
            simp only [Tsz0, vecSobolevHL2Embed, LinearMap.mkContinuous_apply,
              LinearMap.coe_mk, AddHom.coe_mk, sobolevHEmbed_toDist,
              matParaAdjointSobolevCLM_toDist, vecSobolevHOfSmooth, sobolevHOfSmooth, z1])
      have h2re : 2 * (inner ℂ z0 Tz0).re =
          (inner ℂ z0 (adjCLM z0 + kCLM z0)).re := by
        have hsum_id : inner ℂ z0 Tz0 + inner ℂ Tz0 z0 =
            inner ℂ z0 (adjCLM z0 + kCLM z0) := by
          rw [hconj, ← inner_add_right]
          congr 1; refine PiLp.ext fun i => SobolevH.ext ?_
          change (Tz0 i).toDist + (Tsz0 i).toDist = (adjCLM z0 i).toDist + (kCLM z0 i).toDist
          simp only [Tz0, Tsz0, adjCLM, kCLM, ContinuousLinearMap.comp_apply,
            vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
            sobolevHEmbed_toDist, matParaOpSobolevCLM_toDist, matParaAdjointSobolevCLM_toDist,
            matParaAdjointSubConjCLM_toDist, matParaOpCompactSupportCLM_toDist,
            vecSobolevHOfSmooth, sobolevHOfSmooth, z0, z1]
          have := congrFun (matParaOp_add hr0 (matSymConjTranspose A) A
            (fun j => smoothToDist n (z j))) i
          simp only [K_sym, this, Pi.add_apply]; abel
        have hre_conj : (inner ℂ Tz0 z0).re = (inner ℂ z0 Tz0).re := by
          rw [← inner_conj_symm Tz0 z0]; exact (Complex.conj_re _).symm
        have := congrArg Complex.re hsum_id
        rw [Complex.add_re, hre_conj] at this; linarith
      have habs : |(inner ℂ z0 (adjCLM z0 + kCLM z0)).re| ≤ (‖adjCLM‖ + ‖kCLM‖) * ‖z0‖ ^ 2 := by
        calc |(inner ℂ z0 (adjCLM z0 + kCLM z0)).re|
            ≤ ‖inner ℂ z0 (adjCLM z0 + kCLM z0)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖z0‖ * ‖adjCLM z0 + kCLM z0‖ := norm_inner_le_norm z0 _
          _ ≤ ‖z0‖ * (‖adjCLM‖ * ‖z0‖ + ‖kCLM‖ * ‖z0‖) := by
              gcongr; exact (norm_add_le _ _).trans (add_le_add (adjCLM.le_opNorm _)
                (kCLM.le_opNorm _))
          _ = (‖adjCLM‖ + ‖kCLM‖) * ‖z0‖ ^ 2 := by ring
      rw [hz0_norm] at habs
      have h2 := congrArg abs h2re
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith
    have hws_eq : ‖vecSobolevHL2Embed (le_max_left s (s + 1)) (vecSobolevHOfSmooth σ₀ w)‖ =
        ‖ws‖ := congrArg norm (PiLp.ext fun i => SobolevH.ext rfl)
    change L (vecSobolevHOfSmooth σ₀ w) ≤
      C * ‖vecSobolevHL2Embed (le_max_left s (s + 1)) (vecSobolevHOfSmooth σ₀ w)‖ ^ 2
    rw [hws_eq]; dsimp only [C]; linarith
  exact closure_minimal hsub (isClosed_le hL_cont hR_cont) (dense_vecSobolevHOfSmooth n N σ₀ u)

end BotgeAnalysis3Lean.Frontiers
