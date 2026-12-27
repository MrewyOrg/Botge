/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.MoserCalculus

/-!
# Meyer Telescopic Expansion and Moser Composition (Theorem 4.2 (2))

Formalization of **Theorem 4.2 (2)** (`thm:book-paralinearization`, Moser composition) via
Meyer's telescopic identity:

* `partialCoord ℓ F` (`∂_ℓ F`), `ftc_vec_sub`, `meyerCoeff` (`m_{j,ℓ}`), `meyerCoeffZero`
  (`m_{-1,ℓ}`), `meyerTerm` (`a_j = F(S_{j+1} u) - F(S_j u)`).
* Monotone uniform-scale Faà di Bruno bounds `moserDerivConst`,
  `norm_iteratedFDeriv_comp_combo_le`, `norm_iteratedFDeriv_meyerCoeff_le`, and
  `norm_iteratedFDeriv_meyerCoeffZero_le`.
* **Moser composition (`moser_composition_le`)**: for `F ∈ C^∞(ℝ^d, ℝ)` with `F 0 = 0`, `s > 0`,
  and `1 ≤ p, q ≤ ∞`, `‖F(u)‖_{B^s_{p,q}} ≤ C(‖u‖_{L^∞}) ∑_ℓ ‖u_ℓ‖_{B^s_{p,q}}` with nondecreasing
  `C : ℝ → ℝ`, plus the `C_*^r = B^r_{∞,∞}` specialization `moser_composition_zygmund_le`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 1. Coordinate partial derivatives, vector FTC, and Meyer coefficients -/

/-- `ℓ`-th partial derivative `∂_ℓ F : ℝ^d → ℝ` of `F : ℝ^d → ℝ`. -/
def partialCoord {d : ℕ} (ℓ : Fin d) (F : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun y => fderiv ℝ F y (Pi.single ℓ 1)

theorem contDiff_partialCoord {d : ℕ} (ℓ : Fin d) {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : ContDiff ℝ (⊤ : ℕ∞) (partialCoord ℓ F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem continuous_finset_sum_real {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous fun θ => ∑ i ∈ S, f i θ := by
  classical
  induction S using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_Ioc {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ S, IntegrableOn (f i) (Set.Ioc (0 : ℝ) 1) volume) :
    (∫ θ in Set.Ioc (0 : ℝ) 1, ∑ i ∈ S, f i θ) =
      ∑ i ∈ S, ∫ θ in Set.Ioc (0 : ℝ) 1, f i θ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hsi : IntegrableOn (fun θ => ∑ i ∈ s, f i θ) (Set.Ioc (0 : ℝ) 1) volume := by
      clear ih
      induction s using Finset.induction with
      | empty => simp
      | @insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hf b (Finset.mem_insert_of_mem (Finset.mem_insert_self b t))).add
          (iht (fun h => ha (Finset.mem_insert_of_mem h))
            fun i hi => hf i (by
              rcases Finset.mem_insert.mp hi with rfl | hi'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi')))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsi,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- FTC along a straight line in `ℝ^d`: `F(a + b) - F(a) = ∑_ℓ (∫_0^1 ∂_ℓ F(a + θ b) dθ) * b_ℓ`. -/
theorem ftc_vec_sub {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (a b : Fin d → ℝ) :
    F (a + b) - F a =
      ∑ ℓ : Fin d, (∫ θ in Set.Ioc (0 : ℝ) 1, partialCoord ℓ F (a + θ • b)) * b ℓ := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => F (a + t • b))
        (∑ ℓ : Fin d, partialCoord ℓ F (a + θ • b) * b ℓ) θ := fun θ _ => by
    have hline : HasDerivAt (fun t : ℝ => a + t • b) b θ := by
      have h1 : HasDerivAt (fun _ : ℝ => a) (0 : Fin d → ℝ) θ := hasDerivAt_const θ a
      have h2 : HasDerivAt (fun t : ℝ => t • b) ((1 : ℝ) • b) θ := (hasDerivAt_id θ).smul_const b
      have h3 : HasDerivAt (fun t : ℝ => a + t • b) (0 + (1 : ℝ) • b) θ := h1.add h2
      rwa [zero_add, one_smul] at h3
    have hcomp := ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt θ hline
    have hsum : fderiv ℝ F (a + θ • b) b = ∑ ℓ : Fin d, partialCoord ℓ F (a + θ • b) * b ℓ := by
      have hb : b = ∑ ℓ : Fin d, b ℓ • Pi.single ℓ (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => arg 2; rw [hb]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rwa [hsum] at hcomp
  have hcont_ℓ : ∀ ℓ : Fin d, Continuous fun θ : ℝ => partialCoord ℓ F (a + θ • b) * b ℓ :=
    fun ℓ => ((contDiff_partialCoord ℓ hF).continuous.comp
      (continuous_const.add (continuous_id'.smul continuous_const))).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_finset_sum_real Finset.univ fun ℓ _ => hcont_ℓ ℓ).intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero] at hftc
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
    integral_finset_sum_Ioc Finset.univ fun ℓ _ =>
      ((hcont_ℓ ℓ).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self]
  refine Finset.sum_congr rfl fun ℓ _ => integral_mul_const _ _

/-- Smooth periodic Meyer coefficient `m_{j,ℓ}(x) = ∫_0^1 ∂_ℓ F(S_j u(x) + θ Δ_j u(x)) dθ`. -/
def meyerCoeff {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (j : ℕ) (ℓ : Fin d) : SmoothPeriodic n where
  toFun x := ∫ θ in Set.Ioc (0 : ℝ) 1,
    (partialCoord ℓ F (fun i =>
      lpLowReal (j : ℤ) (u i) x + θ * lpBlockReal (j : ℤ) (u i) x) : ℂ)
  smooth' := by
    have hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun (x : Fin n → ℝ) (θ : ℝ) =>
        (partialCoord ℓ F (fun i =>
          lpLowReal (j : ℤ) (u i) x + θ * lpBlockReal (j : ℤ) (u i) x) : ℂ)) := by
      refine Complex.ofRealCLM.contDiff.comp ((contDiff_partialCoord ℓ hF).comp
        (contDiff_pi.mpr fun i => ?_))
      have hfst : ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : (Fin n → ℝ) × ℝ → Fin n → ℝ) := contDiff_fst
      have hsnd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : (Fin n → ℝ) × ℝ → ℝ) := contDiff_snd
      have h1 := (Complex.reCLM.contDiff.comp
        (lpLowSmooth (j : ℤ) (realLpToDist (u i))).smooth).comp hfst
      have h2 := (Complex.reCLM.contDiff.comp
        (lpBlockSmooth (j : ℤ) (realLpToDist (u i))).smooth).comp hfst
      exact h1.add (hsnd.mul h2)
    exact contDiff_infty_integral_Ioc hH
  periodic' x k := by
    have hcongr : ∀ θ, partialCoord ℓ F (fun i =>
          lpLowReal (j : ℤ) (u i) (x + freqToReal k) +
            θ * lpBlockReal (j : ℤ) (u i) (x + freqToReal k)) =
        partialCoord ℓ F (fun i =>
          lpLowReal (j : ℤ) (u i) x + θ * lpBlockReal (j : ℤ) (u i) x) := fun θ => by
      congr 1; ext i
      have h1 := congrArg Complex.re ((lpLowSmooth (j : ℤ) (realLpToDist (u i))).periodic x k)
      have h2 := congrArg Complex.re ((lpBlockSmooth (j : ℤ) (realLpToDist (u i))).periodic x k)
      simp only [lpLowReal, lpBlockReal]; rw [h1, h2]
    exact setIntegral_congr_fun measurableSet_Ioc fun θ _ => congrArg Complex.ofReal (hcongr θ)

/-- Smooth periodic zero-level Meyer coefficient `m_{-1,ℓ}(x) = ∫_0^1 ∂_ℓ F(θ S_0 u(x)) dθ`. -/
def meyerCoeffZero {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (ℓ : Fin d) : SmoothPeriodic n where
  toFun x := ∫ θ in Set.Ioc (0 : ℝ) 1,
    (partialCoord ℓ F (fun i => θ * lpLowReal 0 (u i) x) : ℂ)
  smooth' := by
    have hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun (x : Fin n → ℝ) (θ : ℝ) =>
        (partialCoord ℓ F (fun i => θ * lpLowReal 0 (u i) x) : ℂ)) := by
      refine Complex.ofRealCLM.contDiff.comp ((contDiff_partialCoord ℓ hF).comp
        (contDiff_pi.mpr fun i => ?_))
      have hfst : ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : (Fin n → ℝ) × ℝ → Fin n → ℝ) := contDiff_fst
      have hsnd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : (Fin n → ℝ) × ℝ → ℝ) := contDiff_snd
      exact hsnd.mul ((Complex.reCLM.contDiff.comp
        (lpLowSmooth 0 (realLpToDist (u i))).smooth).comp hfst)
    exact contDiff_infty_integral_Ioc hH
  periodic' x k := by
    have hcongr : ∀ θ, partialCoord ℓ F (fun i => θ * lpLowReal 0 (u i) (x + freqToReal k)) =
        partialCoord ℓ F (fun i => θ * lpLowReal 0 (u i) x) := fun θ => by
      congr 1; ext i
      have h1 := congrArg Complex.re ((lpLowSmooth 0 (realLpToDist (u i))).periodic x k)
      simp only [lpLowReal]; rw [h1]
    exact setIntegral_congr_fun measurableSet_Ioc fun θ _ => congrArg Complex.ofReal (hcongr θ)

/-- Meyer telescopic increment `a_j = F(S_{j+1} u) - F(S_j u) ∈ C^∞(𝕋ⁿ)`. -/
def meyerTerm {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (j : ℕ) : SmoothPeriodic n :=
  smoothCompLow F hF u (j + 1) - smoothCompLow F hF u j

theorem meyerTerm_eq_sum {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (j : ℕ) :
    meyerTerm F hF u j =
      ∑ ℓ : Fin d, meyerCoeff F hF u j ℓ * lpBlockSmooth (j : ℤ) (realLpToDist (u ℓ)) := by
  ext x
  change (meyerTerm F hF u j) x =
    (∑ ℓ : Fin d, meyerCoeff F hF u j ℓ * lpBlockSmooth (j : ℤ) (realLpToDist (u ℓ))) x
  rw [finset_sum_apply_smooth]
  change (F (fun ℓ => lpLowReal ((j + 1 : ℕ) : ℤ) (u ℓ) x) : ℂ) -
      (F (fun ℓ => lpLowReal (j : ℤ) (u ℓ) x) : ℂ) = _
  have ha : (fun ℓ => lpLowReal ((j + 1 : ℕ) : ℤ) (u ℓ) x) =
      (fun ℓ => lpLowReal (j : ℤ) (u ℓ) x) + (fun ℓ => lpBlockReal (j : ℤ) (u ℓ) x) := by
    ext ℓ; simp only [Pi.add_apply]; linarith [lpLowReal_succ_sub j (u ℓ) x]
  rw [ha, ← Complex.ofReal_sub, ftc_vec_sub hF, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  change _ = meyerCoeff F hF u j ℓ x * lpBlockSmooth (j : ℤ) (realLpToDist (u ℓ)) x
  rw [← ofReal_lpBlockReal, Complex.ofReal_mul]
  congr 1
  have hint : IntegrableOn (fun θ : ℝ => partialCoord ℓ F (fun i =>
      lpLowReal (j : ℤ) (u i) x + θ * lpBlockReal (j : ℤ) (u i) x)) (Set.Ioc 0 1) volume :=
    (((contDiff_partialCoord ℓ hF).continuous.comp (continuous_pi fun i =>
      continuous_const.add
        (continuous_id'.smul continuous_const))).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  change _ = ∫ θ in Set.Ioc (0 : ℝ) 1,
    (partialCoord ℓ F (fun i =>
      lpLowReal (j : ℤ) (u i) x + θ * lpBlockReal (j : ℤ) (u i) x) : ℂ)
  have hfun : (fun θ : ℝ => partialCoord ℓ F ((fun ℓ => lpLowReal (j : ℤ) (u ℓ) x) +
      θ • fun ℓ => lpBlockReal (j : ℤ) (u ℓ) x)) =
      fun θ : ℝ => partialCoord ℓ F (fun i =>
        lpLowReal (j : ℤ) (u i) x + θ * lpBlockReal (j : ℤ) (u i) x) :=
    funext fun θ => congrArg (partialCoord ℓ F) (funext fun i => rfl)
  rw [hfun]
  exact (Complex.ofRealCLM.integral_comp_comm hint).symm

theorem smoothCompLow_zero_eq_sum {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF0 : F 0 = 0) (u : Fin d → Lp ℝ ∞ (torusMeasure n)) :
    smoothCompLow F hF u 0 =
      ∑ ℓ : Fin d, meyerCoeffZero F hF u ℓ * lpBlockSmooth (-1) (realLpToDist (u ℓ)) := by
  ext x
  change (smoothCompLow F hF u 0) x =
    (∑ ℓ : Fin d, meyerCoeffZero F hF u ℓ * lpBlockSmooth (-1) (realLpToDist (u ℓ))) x
  rw [finset_sum_apply_smooth]
  change (F (fun ℓ => lpLowReal 0 (u ℓ) x) : ℂ) = _
  have hsub : F (fun ℓ => lpLowReal 0 (u ℓ) x) =
      F (0 + fun ℓ => lpLowReal 0 (u ℓ) x) - F 0 := by rw [zero_add, hF0, sub_zero]
  rw [hsub, ftc_vec_sub hF, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  change _ = meyerCoeffZero F hF u ℓ x * lpBlockSmooth (-1) (realLpToDist (u ℓ)) x
  rw [← ofReal_lpBlockReal, ← lpLowReal_zero_eq, Complex.ofReal_mul]
  congr 1
  have hint : IntegrableOn (fun θ : ℝ =>
      partialCoord ℓ F (fun i => θ * lpLowReal 0 (u i) x)) (Set.Ioc 0 1) volume :=
    (((contDiff_partialCoord ℓ hF).continuous.comp (continuous_pi fun i =>
      continuous_id'.smul continuous_const)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  change _ = ∫ θ in Set.Ioc (0 : ℝ) 1,
    (partialCoord ℓ F (fun i => θ * lpLowReal 0 (u i) x) : ℂ)
  have hfun : (fun θ : ℝ => partialCoord ℓ F (0 + θ • fun ℓ => lpLowReal 0 (u ℓ) x)) =
      fun θ : ℝ => partialCoord ℓ F (fun i => θ * lpLowReal 0 (u i) x) :=
    funext fun θ => congrArg (partialCoord ℓ F) (funext fun i => by simp)
  rw [hfun]
  exact (Complex.ofRealCLM.integral_comp_comm hint).symm

theorem smoothCompLow_eq_telescope {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (J : ℕ) :
    smoothCompLow F hF u J =
      smoothCompLow F hF u 0 + ∑ j ∈ Finset.range J, meyerTerm F hF u j := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih, meyerTerm, add_sub_cancel]

/-! ### 2. Uniform-scale Faà di Bruno bounds on Meyer coefficients -/

/-- Monotone uniform derivative bound `M_{F,n,k}(R)` on `closedBall 0 (2 C_n R)`. -/
def moserDerivConst {d : ℕ} (n k : ℕ) (F : (Fin d → ℝ) → ℝ) (R : ℝ) : ℝ :=
  let R' := max 0 R
  let R0 := 2 * lpUniformConst n * R'
  let D := ∑ i ∈ Finset.range (k + 1), dyadicBernsteinConst n i
  let B := 2 * D * lpUniformConst n * R'
  let MF := ∑ ℓ : Fin d, closedBallDerivBound (partialCoord ℓ F) k R0
  (Nat.factorial k : ℝ) * MF * (max 1 B) ^ k

theorem closedBallDerivBound_mono {d : ℕ} {G : (Fin d → ℝ) → ℝ} {k : ℕ} (hG : ContDiff ℝ k G)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (h12 : R₁ ≤ R₂) :
    closedBallDerivBound G k R₁ ≤ closedBallDerivBound G k R₂ := by
  unfold closedBallDerivBound
  refine Finset.sum_le_sum fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcont : Continuous fun y : Fin d → ℝ => ‖iteratedFDeriv ℝ i G y‖ :=
    (hG.continuous_iteratedFDeriv (by exact_mod_cast hik)).norm
  exact csSup_le_csSup (((isCompact_closedBall (0 : Fin d → ℝ) R₂).image hcont).bddAbove)
    ⟨_, ⟨0, by simp [hR₁], rfl⟩⟩ (Set.image_mono (Metric.closedBall_subset_closedBall h12))

theorem closedBallDerivBound_le_of_le {d : ℕ} {G : (Fin d → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {m k : ℕ} (hm : m ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    closedBallDerivBound G m R ≤ closedBallDerivBound G k R := by
  unfold closedBallDerivBound
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
    fun q _ _ => ?_
  have hcont : Continuous fun y : Fin d → ℝ => ‖iteratedFDeriv ℝ q G y‖ :=
    (hG.continuous_iteratedFDeriv (by simp)).norm
  exact (norm_nonneg _).trans
    (le_csSup ((isCompact_closedBall (0 : Fin d → ℝ) R).image hcont).bddAbove
      ⟨0, by simp [hR], rfl⟩)

theorem moserDerivConst_nonneg {d : ℕ} (n k : ℕ) {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (R : ℝ) : 0 ≤ moserDerivConst n k F R := by
  unfold moserDerivConst
  have hR0 : 0 ≤ 2 * lpUniformConst n * max 0 R :=
    mul_nonneg (mul_nonneg zero_le_two (lpUniformConst_nonneg n)) (le_max_left 0 R)
  have hMF : 0 ≤ ∑ ℓ : Fin d, closedBallDerivBound (partialCoord ℓ F) k
      (2 * lpUniformConst n * max 0 R) :=
    Finset.sum_nonneg fun ℓ _ =>
      closedBallDerivBound_nonneg hR0 ((contDiff_partialCoord ℓ hF).of_le (by simp))
  have hmax : ∀ x : ℝ, (0 : ℝ) ≤ max 1 x := fun x => le_trans zero_le_one (le_max_left 1 x)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMF) (pow_nonneg (hmax _) k)

theorem moserDerivConst_mono {d : ℕ} (n k : ℕ) {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : Monotone (moserDerivConst n k F) := by
  intro R₁ R₂ h12
  unfold moserDerivConst
  have hR : max 0 R₁ ≤ max 0 R₂ := max_le_max_left 0 h12
  have hR0 : 0 ≤ 2 * lpUniformConst n * max 0 R₁ :=
    mul_nonneg (mul_nonneg zero_le_two (lpUniformConst_nonneg n)) (le_max_left 0 R₁)
  have hR0_le : 2 * lpUniformConst n * max 0 R₁ ≤ 2 * lpUniformConst n * max 0 R₂ :=
    mul_le_mul_of_nonneg_left hR (mul_nonneg zero_le_two (lpUniformConst_nonneg n))
  have hD0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), dyadicBernsteinConst n i :=
    Finset.sum_nonneg fun i _ => dyadicBernsteinConst_nonneg n i
  have hB_le : 2 * (∑ i ∈ Finset.range (k + 1), dyadicBernsteinConst n i) *
      lpUniformConst n * max 0 R₁ ≤
      2 * (∑ i ∈ Finset.range (k + 1), dyadicBernsteinConst n i) *
      lpUniformConst n * max 0 R₂ :=
    mul_le_mul_of_nonneg_left hR (mul_nonneg (mul_nonneg zero_le_two hD0) (lpUniformConst_nonneg n))
  have hMF0 : 0 ≤ ∑ ℓ : Fin d, closedBallDerivBound (partialCoord ℓ F) k
      (2 * lpUniformConst n * max 0 R₁) :=
    Finset.sum_nonneg fun ℓ _ =>
      closedBallDerivBound_nonneg hR0 ((contDiff_partialCoord ℓ hF).of_le (by simp))
  have hMF_le : ∑ ℓ : Fin d, closedBallDerivBound (partialCoord ℓ F) k
      (2 * lpUniformConst n * max 0 R₁) ≤
      ∑ ℓ : Fin d, closedBallDerivBound (partialCoord ℓ F) k
        (2 * lpUniformConst n * max 0 R₂) :=
    Finset.sum_le_sum fun ℓ _ =>
      closedBallDerivBound_mono ((contDiff_partialCoord ℓ hF).of_le (by simp)) hR0 hR0_le
  have hmax : ∀ x : ℝ, (0 : ℝ) ≤ max 1 x := fun x => le_trans zero_le_one (le_max_left 1 x)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hMF_le (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (hmax _) (max_le_max_left 1 hB_le) k) (pow_nonneg (hmax _) k)
    (mul_nonneg (Nat.cast_nonneg _) (hMF0.trans hMF_le))

theorem norm_iteratedFDeriv_ofReal_comp_le {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ m f) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ m (Complex.ofRealCLM ∘ f) x‖ ≤ ‖iteratedFDeriv ℝ m f x‖ := by
  have heq := Complex.ofRealCLM.iteratedFDeriv_comp_left (i := m) (x := x) hf.contDiffAt le_rfl
  rw [heq]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun w => ?_
  change ‖((iteratedFDeriv ℝ m f x w : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact (iteratedFDeriv ℝ m f x).le_opNorm w

theorem norm_iteratedFDeriv_real_vec_le {n d : ℕ} (m : ℕ) (v : Fin d → SmoothPeriodic n)
    (x : EuclideanSpace ℝ (Fin n)) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ ℓ : Fin d, ‖iteratedFDeriv ℝ m (smoothToEuc (v ℓ)) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin n) =>
        fun ℓ : Fin d => (smoothToEuc (v ℓ) y).re) x‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun w => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
  intro ℓ
  have hproj : (iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin n) =>
      fun i : Fin d => (smoothToEuc (v i) y).re) x w) ℓ =
      (iteratedFDeriv ℝ m (smoothToEuc (v ℓ)) x w).re := by
    let pℓ : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ℓ
    have hcd_vec : ContDiff ℝ m (fun y : EuclideanSpace ℝ (Fin n) =>
        fun i : Fin d => (smoothToEuc (v i) y).re) :=
      (contDiff_pi.mpr fun i => Complex.reCLM.contDiff.comp (contDiff_smoothToEuc (v i))).of_le
        (by simp)
    have h1 := pℓ.iteratedFDeriv_comp_left (i := m) (x := x) hcd_vec.contDiffAt le_rfl
    have h2 := Complex.reCLM.iteratedFDeriv_comp_left (i := m) (x := x)
      ((contDiff_smoothToEuc (v ℓ)).of_le (by simp : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt le_rfl
    have heq : pℓ ∘ (fun y : EuclideanSpace ℝ (Fin n) =>
        fun i : Fin d => (smoothToEuc (v i) y).re) = Complex.reCLM ∘ smoothToEuc (v ℓ) := rfl
    exact congrArg (fun M => M w) (h1.symm.trans ((congrArg (fun g =>
      iteratedFDeriv ℝ m g x) heq).trans h2))
  rw [hproj]
  calc ‖(iteratedFDeriv ℝ m (smoothToEuc (v ℓ)) x w).re‖
      ≤ ‖iteratedFDeriv ℝ m (smoothToEuc (v ℓ)) x w‖ := Complex.abs_re_le_norm _
    _ ≤ ‖iteratedFDeriv ℝ m (smoothToEuc (v ℓ)) x‖ * ∏ i, ‖w i‖ :=
        (iteratedFDeriv ℝ m (smoothToEuc (v ℓ)) x).le_opNorm w
    _ ≤ B * ∏ i, ‖w i‖ :=
        mul_le_mul_of_nonneg_right (hv ℓ) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem norm_iteratedFDeriv_smul_real_le {n q : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiff ℝ q f) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ q ((c : ℂ) • f) x‖ ≤ |c| * ‖iteratedFDeriv ℝ q f x‖ := by
  have hfun : (c : ℂ) • f = (c • ContinuousLinearMap.id ℝ ℂ) ∘ f := by
    ext y; simp [Complex.real_smul]
  rw [hfun, (c • ContinuousLinearMap.id ℝ ℂ).iteratedFDeriv_comp_left (i := q) (x := x)
    hf.contDiffAt le_rfl]
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (abs_nonneg c) (norm_nonneg _))
    fun w => ?_
  change ‖c • iteratedFDeriv ℝ q f x w‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ q f x).le_opNorm w) (abs_nonneg c)

/-- Uniform-scale `C^k` derivative bound for `∂_ℓ F(S_j u + t Δ_j u)` (`t ∈ [0, 1]`, `j : ℕ`). -/
theorem norm_iteratedFDeriv_comp_combo_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (u : Fin d → Lp ℝ ∞ (torusMeasure n))
    (j : ℕ) (ℓ : Fin d) {k m : ℕ} (hm : m ≤ k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin n) =>
        (partialCoord ℓ F (fun i =>
          lpLowReal (j : ℤ) (u i) (eucToPi n y) +
            t * lpBlockReal (j : ℤ) (u i) (eucToPi n y)) : ℂ)) x‖ ≤
      moserDerivConst n k F ‖u‖ * ((2 : ℝ) ^ (j : ℤ)) ^ m := by
  let v : Fin d → SmoothPeriodic n := fun i =>
    lpLowSmooth (j : ℤ) (realLpToDist (u i)) +
      (t : ℂ) • lpBlockSmooth (j : ℤ) (realLpToDist (u i))
  let w : EuclideanSpace ℝ (Fin n) → (Fin d → ℝ) := fun y i => (smoothToEuc (v i) y).re
  have hw_eq : (fun y => (partialCoord ℓ F (fun i =>
      lpLowReal (j : ℤ) (u i) (eucToPi n y) + t * lpBlockReal (j : ℤ) (u i) (eucToPi n y)) : ℂ)) =
      Complex.ofRealCLM ∘ ((partialCoord ℓ F) ∘ w) := by
    ext y
    change (partialCoord ℓ F _ : ℂ) = (partialCoord ℓ F (w y) : ℂ)
    congr 2; ext i
    change lpLowReal (j : ℤ) (u i) (eucToPi n y) + t * lpBlockReal (j : ℤ) (u i) (eucToPi n y) =
      ((lpLowSmooth (j : ℤ) (realLpToDist (u i))) (eucToPi n y) +
        (t : ℂ) * (lpBlockSmooth (j : ℤ) (realLpToDist (u i))) (eucToPi n y)).re
    rw [Complex.add_re, Complex.re_ofReal_mul]; rfl
  rw [hw_eq]
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w :=
    contDiff_pi.mpr fun i => Complex.reCLM.contDiff.comp (contDiff_smoothToEuc (v i))
  have hcomp_m : ContDiff ℝ m ((partialCoord ℓ F) ∘ w) :=
    ((contDiff_partialCoord ℓ hF).comp hw_cd).of_le (by simp : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  refine (norm_iteratedFDeriv_ofReal_comp_le hcomp_m x).trans ?_
  set R0 : ℝ := 2 * lpUniformConst n * max 0 ‖u‖
  have hR0 : 0 ≤ R0 :=
    mul_nonneg (mul_nonneg zero_le_two (lpUniformConst_nonneg n)) (le_max_left _ _)
  have hR0_eq : max 0 ‖u‖ = ‖u‖ := max_eq_right (norm_nonneg u)
  have hw_R0 : ‖w x‖ ≤ R0 := by
    rw [pi_norm_le_iff_of_nonneg hR0]
    intro i
    have hwi : w x i = lpLowReal (j : ℤ) (u i) (eucToPi n x) +
        t * lpBlockReal (j : ℤ) (u i) (eucToPi n x) := by
      change ((lpLowSmooth (j : ℤ) (realLpToDist (u i))) (eucToPi n x) +
        (t : ℂ) * (lpBlockSmooth (j : ℤ) (realLpToDist (u i))) (eucToPi n x)).re = _
      rw [Complex.add_re, Complex.re_ofReal_mul]; rfl
    rw [hwi]
    have h1 : ‖lpLowReal (j : ℤ) (u i) (eucToPi n x)‖ ≤ lpUniformConst n * ‖u‖ := by
      rw [← Complex.norm_real, ofReal_lpLowReal]
      exact (norm_lpLowSmooth_le _ (u i) _).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (lpUniformConst_nonneg n))
    have h2 : ‖lpBlockReal (j : ℤ) (u i) (eucToPi n x)‖ ≤ lpUniformConst n * ‖u‖ := by
      rw [← Complex.norm_real, ofReal_lpBlockReal]
      exact (norm_lpBlockSmooth_le _ (u i) _).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (lpUniformConst_nonneg n))
    calc _ ≤ ‖lpLowReal (j : ℤ) (u i) (eucToPi n x)‖ +
            |t| * ‖lpBlockReal (j : ℤ) (u i) (eucToPi n x)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (by rw [norm_mul, Real.norm_eq_abs]))
      _ ≤ lpUniformConst n * ‖u‖ + 1 * (lpUniformConst n * ‖u‖) :=
          add_le_add h1 (mul_le_mul (by rw [abs_of_nonneg ht.1]; exact ht.2) h2
            (norm_nonneg _) zero_le_one)
      _ = R0 := by dsimp only [R0]; rw [hR0_eq]; ring
  set D := ∑ i ∈ Finset.range (k + 1), dyadicBernsteinConst n i
  set B := 2 * D * lpUniformConst n * max 0 ‖u‖
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => dyadicBernsteinConst_nonneg n i
  have hB0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hD0) (lpUniformConst_nonneg n)) (le_max_left _ _)
  have hΛ : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℤ) := by rw [zpow_natCast]; exact one_le_pow₀ one_le_two
  have hw_bd : ∀ q, 1 ≤ q → q ≤ m →
      ‖iteratedFDeriv ℝ q w x‖ ≤ B * ((2 : ℝ) ^ (j : ℤ)) ^ q := fun q _ hqm => by
    have hqk : q ≤ k := hqm.trans hm
    refine norm_iteratedFDeriv_real_vec_le q v x (mul_nonneg hB0 (by positivity)) fun i => ?_
    have hv_eq : smoothToEuc (v i) = smoothToEuc (lpLowSmooth (j : ℤ) (realLpToDist (u i))) +
        fun y => (t : ℂ) • smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i))) y := rfl
    have hcd1 : ContDiff ℝ q (smoothToEuc (lpLowSmooth (j : ℤ) (realLpToDist (u i)))) :=
      (contDiff_smoothToEuc _).of_le (by simp : (q : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    have hcd2 : ContDiff ℝ q (smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i)))) :=
      (contDiff_smoothToEuc _).of_le (by simp : (q : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    rw [hv_eq, iteratedFDeriv_add hcd1 (hcd2.const_smul (t : ℂ))]
    refine (norm_add_le _ _).trans ?_
    have hsm : ‖iteratedFDeriv ℝ q
          (fun y => (t : ℂ) • smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i))) y) x‖ ≤
        t * ‖iteratedFDeriv ℝ q (smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i)))) x‖ := by
      have h := norm_iteratedFDeriv_smul_real_le t hcd2 x
      rw [abs_of_nonneg ht.1] at h
      exact h
    have h1 := norm_iteratedFDeriv_lpLow_le q (Int.natCast_nonneg j) (realLpToDist (u i)) x
    have h2 := norm_iteratedFDeriv_lpBlock_le q (by omega : (-1 : ℤ) ≤ j) (realLpToDist (u i)) x
    have hn1 := (norm_lpLowSmooth_onTorus_le (j : ℤ) (u i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (lpUniformConst_nonneg n))
    have hn2 := (norm_lpBlockSmooth_onTorus_le (j : ℤ) (u i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (lpUniformConst_nonneg n))
    have hDq : dyadicBernsteinConst n q ≤ D :=
      Finset.single_le_sum (fun r _ => dyadicBernsteinConst_nonneg n r)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hqk))
    have h1' : ‖iteratedFDeriv ℝ q (smoothToEuc (lpLowSmooth (j : ℤ) (realLpToDist (u i)))) x‖ ≤
        D * lpUniformConst n * ‖u‖ * ((2 : ℝ) ^ (j : ℤ)) ^ q :=
      h1.trans (by
        calc dyadicBernsteinConst n q * ((2 : ℝ) ^ (j : ℤ)) ^ q *
              ‖(lpLowSmooth (j : ℤ) (realLpToDist (u i))).onTorus‖
            ≤ D * ((2 : ℝ) ^ (j : ℤ)) ^ q * (lpUniformConst n * ‖u‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hDq (by positivity)) hn1
                (norm_nonneg _) (by positivity)
          _ = _ := by ring)
    have h2' : ‖iteratedFDeriv ℝ q
          (fun y => (t : ℂ) • smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i))) y) x‖ ≤
        D * lpUniformConst n * ‖u‖ * ((2 : ℝ) ^ (j : ℤ)) ^ q :=
      hsm.trans ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h2.trans (by
        calc dyadicBernsteinConst n q * ((2 : ℝ) ^ (j : ℤ)) ^ q *
              ‖(lpBlockSmooth (j : ℤ) (realLpToDist (u i))).onTorus‖
            ≤ D * ((2 : ℝ) ^ (j : ℤ)) ^ q * (lpUniformConst n * ‖u‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hDq (by positivity)) hn2
                (norm_nonneg _) (by positivity)
          _ = _ := by ring)))
    calc _ ≤ D * lpUniformConst n * ‖u‖ * ((2 : ℝ) ^ (j : ℤ)) ^ q +
            D * lpUniformConst n * ‖u‖ * ((2 : ℝ) ^ (j : ℤ)) ^ q := add_le_add h1' h2'
      _ = B * ((2 : ℝ) ^ (j : ℤ)) ^ q := by dsimp only [B]; rw [hR0_eq]; ring
  have hfaa := faaDiBruno_uniform_scale_le ((contDiff_partialCoord ℓ hF).of_le (by simp))
    (hw_cd.of_le (by simp)) hR0 hΛ hw_R0 hw_bd
  refine hfaa.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hcb : closedBallDerivBound (partialCoord ℓ F) m R0 ≤
      ∑ i : Fin d, closedBallDerivBound (partialCoord i F) k R0 :=
    (closedBallDerivBound_le_of_le (contDiff_partialCoord ℓ hF) hm hR0).trans
      (Finset.single_le_sum (fun i _ =>
        closedBallDerivBound_nonneg hR0 ((contDiff_partialCoord i hF).of_le (by simp)))
        (Finset.mem_univ ℓ))
  have hfact : (Nat.factorial m : ℝ) ≤ (Nat.factorial k : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le hm)
  have hmax1 : (0 : ℝ) ≤ max 1 B := le_trans zero_le_one (le_max_left _ _)
  unfold moserDerivConst
  exact mul_le_mul (mul_le_mul hfact hcb
      (closedBallDerivBound_nonneg hR0 ((contDiff_partialCoord ℓ hF).of_le (by simp)))
      (Nat.cast_nonneg _))
    (pow_le_pow_right₀ (le_max_left 1 B) hm) (pow_nonneg hmax1 m)
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ =>
      closedBallDerivBound_nonneg hR0 ((contDiff_partialCoord i hF).of_le (by simp))))

/-- Uniform-scale `C^k` derivative bound on `meyerCoeff F hF u j ℓ` (`j : ℕ`). -/
theorem norm_iteratedFDeriv_meyerCoeff_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (j : ℕ) (ℓ : Fin d)
    {k m : ℕ} (hm : m ≤ k) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ m (smoothToEuc (meyerCoeff F hF u j ℓ)) x‖ ≤
      moserDerivConst n k F ‖u‖ * ((2 : ℝ) ^ (j : ℤ)) ^ m := by
  let H : EuclideanSpace ℝ (Fin n) → ℝ → ℂ := fun y θ =>
    (partialCoord ℓ F (fun i =>
      lpLowReal (j : ℤ) (u i) (eucToPi n y) + θ * lpBlockReal (j : ℤ) (u i) (eucToPi n y)) : ℂ)
  have hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H) := by
    refine Complex.ofRealCLM.contDiff.comp ((contDiff_partialCoord ℓ hF).comp
      (contDiff_pi.mpr fun i => ?_))
    have hfst : ContDiff ℝ (⊤ : ℕ∞)
        (Prod.fst : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) := contDiff_fst
    have hsnd : ContDiff ℝ (⊤ : ℕ∞)
        (Prod.snd : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) := contDiff_snd
    have h1 := (Complex.reCLM.contDiff.comp
      (contDiff_smoothToEuc (lpLowSmooth (j : ℤ) (realLpToDist (u i))))).comp hfst
    have h2 := (Complex.reCLM.contDiff.comp
      (contDiff_smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i))))).comp hfst
    exact h1.add (hsnd.mul h2)
  have heq : smoothToEuc (meyerCoeff F hF u j ℓ) =
      fun y => ∫ θ in Set.Ioc (0 : ℝ) 1, H y θ := rfl
  rw [heq]
  exact norm_iteratedFDeriv_integral_Ioc_le_const hH m x fun θ hθ =>
    norm_iteratedFDeriv_comp_combo_le hF u j ℓ hm hθ x

/-- Uniform-scale `C^k` derivative bound on `meyerCoeffZero F hF u ℓ` (with scale `Λ = 1`). -/
theorem norm_iteratedFDeriv_meyerCoeffZero_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (ℓ : Fin d) {k m : ℕ}
    (hm : m ≤ k) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ m (smoothToEuc (meyerCoeffZero F hF u ℓ)) x‖ ≤
      moserDerivConst n k F ‖u‖ := by
  let H : EuclideanSpace ℝ (Fin n) → ℝ → ℂ := fun y θ =>
    (partialCoord ℓ F (fun i => θ * lpLowReal 0 (u i) (eucToPi n y)) : ℂ)
  have hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H) := by
    refine Complex.ofRealCLM.contDiff.comp ((contDiff_partialCoord ℓ hF).comp
      (contDiff_pi.mpr fun i => ?_))
    have hfst : ContDiff ℝ (⊤ : ℕ∞)
        (Prod.fst : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) := contDiff_fst
    have hsnd : ContDiff ℝ (⊤ : ℕ∞)
        (Prod.snd : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) := contDiff_snd
    exact hsnd.mul ((Complex.reCLM.contDiff.comp
      (contDiff_smoothToEuc (lpLowSmooth 0 (realLpToDist (u i))))).comp hfst)
  have heq : smoothToEuc (meyerCoeffZero F hF u ℓ) =
      fun y => ∫ θ in Set.Ioc (0 : ℝ) 1, H y θ := rfl
  rw [heq]
  refine norm_iteratedFDeriv_integral_Ioc_le_const hH m x fun θ hθ => ?_
  let vθ : Fin d → SmoothPeriodic n := fun i => (θ : ℂ) • lpLowSmooth 0 (realLpToDist (u i))
  let wθ : EuclideanSpace ℝ (Fin n) → (Fin d → ℝ) := fun y i => (smoothToEuc (vθ i) y).re
  have hwθ_eq : (fun y => H y θ) = Complex.ofRealCLM ∘ ((partialCoord ℓ F) ∘ wθ) := by
    ext y
    change (partialCoord ℓ F _ : ℂ) = (partialCoord ℓ F (wθ y) : ℂ)
    congr 2; ext i
    change θ * lpLowReal 0 (u i) (eucToPi n y) =
      ((θ : ℂ) * (lpLowSmooth 0 (realLpToDist (u i))) (eucToPi n y)).re
    rw [Complex.re_ofReal_mul]; rfl
  have hwθ_cd : ContDiff ℝ (⊤ : ℕ∞) wθ :=
    contDiff_pi.mpr fun i => Complex.reCLM.contDiff.comp (contDiff_smoothToEuc (vθ i))
  have hcomp_m : ContDiff ℝ m ((partialCoord ℓ F) ∘ wθ) :=
    ((contDiff_partialCoord ℓ hF).comp hwθ_cd).of_le (by simp : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  rw [hwθ_eq]
  refine (norm_iteratedFDeriv_ofReal_comp_le hcomp_m x).trans ?_
  set R0 : ℝ := 2 * lpUniformConst n * max 0 ‖u‖
  have hR0 : 0 ≤ R0 :=
    mul_nonneg (mul_nonneg zero_le_two (lpUniformConst_nonneg n)) (le_max_left _ _)
  have hR0_eq : max 0 ‖u‖ = ‖u‖ := max_eq_right (norm_nonneg u)
  have hw_R0 : ‖wθ x‖ ≤ R0 := by
    rw [pi_norm_le_iff_of_nonneg hR0]
    intro i
    have hwi : wθ x i = θ * lpLowReal 0 (u i) (eucToPi n x) := by
      change ((θ : ℂ) * (lpLowSmooth 0 (realLpToDist (u i))) (eucToPi n x)).re = _
      rw [Complex.re_ofReal_mul]; rfl
    rw [hwi, norm_mul, Real.norm_of_nonneg hθ.1]
    have h1 : ‖lpLowReal 0 (u i) (eucToPi n x)‖ ≤ lpUniformConst n * ‖u‖ := by
      rw [← Complex.norm_real, ofReal_lpLowReal]
      exact (norm_lpLowSmooth_le _ (u i) _).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (lpUniformConst_nonneg n))
    calc θ * ‖lpLowReal 0 (u i) (eucToPi n x)‖
        ≤ 1 * (lpUniformConst n * ‖u‖) := mul_le_mul hθ.2 h1 (norm_nonneg _) zero_le_one
      _ ≤ R0 := by
          dsimp only [R0]; rw [one_mul, hR0_eq]
          linarith [mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg u)]
  set D := ∑ i ∈ Finset.range (k + 1), dyadicBernsteinConst n i
  set B := 2 * D * lpUniformConst n * max 0 ‖u‖
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => dyadicBernsteinConst_nonneg n i
  have hB0 : 0 ≤ B :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hD0) (lpUniformConst_nonneg n)) (le_max_left _ _)
  have hw_bd : ∀ q, 1 ≤ q → q ≤ m → ‖iteratedFDeriv ℝ q wθ x‖ ≤ B * (1 : ℝ) ^ q := fun q _ hqm => by
    rw [one_pow, mul_one]
    have hqk : q ≤ k := hqm.trans hm
    refine norm_iteratedFDeriv_real_vec_le q vθ x hB0 fun i => ?_
    have hv_eq : smoothToEuc (vθ i) =
        (θ : ℂ) • smoothToEuc (lpLowSmooth 0 (realLpToDist (u i))) := rfl
    rw [hv_eq]
    have hcdq : ContDiff ℝ q (smoothToEuc (lpLowSmooth 0 (realLpToDist (u i)))) :=
      (contDiff_smoothToEuc _).of_le (by simp : (q : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    have hsm := norm_iteratedFDeriv_smul_real_le θ hcdq x
    rw [abs_of_nonneg hθ.1] at hsm
    have h1 := norm_iteratedFDeriv_lpLow_le q le_rfl (realLpToDist (u i)) x
    rw [zpow_zero, one_pow, mul_one] at h1
    have hn1 := (norm_lpLowSmooth_onTorus_le 0 (u i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (lpUniformConst_nonneg n))
    have hDq : dyadicBernsteinConst n q ≤ D :=
      Finset.single_le_sum (fun r _ => dyadicBernsteinConst_nonneg n r)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hqk))
    calc ‖iteratedFDeriv ℝ q ((θ : ℂ) • smoothToEuc (lpLowSmooth 0 (realLpToDist (u i)))) x‖
        ≤ θ * ‖iteratedFDeriv ℝ q (smoothToEuc (lpLowSmooth 0 (realLpToDist (u i)))) x‖ := hsm
      _ ≤ 1 * (D * (lpUniformConst n * ‖u‖)) :=
          mul_le_mul hθ.2 (h1.trans (mul_le_mul hDq hn1 (norm_nonneg _) hD0))
            (norm_nonneg _) zero_le_one
      _ ≤ B := by
          dsimp only [B]; rw [one_mul, hR0_eq]
          linarith [mul_nonneg (mul_nonneg hD0 (lpUniformConst_nonneg n)) (norm_nonneg u)]
  have hfaa := faaDiBruno_uniform_scale_le ((contDiff_partialCoord ℓ hF).of_le (by simp))
    (hwθ_cd.of_le (by simp)) hR0 le_rfl hw_R0 hw_bd
  rw [one_pow, mul_one] at hfaa
  refine hfaa.trans ?_
  have hcb : closedBallDerivBound (partialCoord ℓ F) m R0 ≤
      ∑ i : Fin d, closedBallDerivBound (partialCoord i F) k R0 :=
    (closedBallDerivBound_le_of_le (contDiff_partialCoord ℓ hF) hm hR0).trans
      (Finset.single_le_sum (fun i _ =>
        closedBallDerivBound_nonneg hR0 ((contDiff_partialCoord i hF).of_le (by simp)))
        (Finset.mem_univ ℓ))
  have hfact : (Nat.factorial m : ℝ) ≤ (Nat.factorial k : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le hm)
  have hmax1 : (0 : ℝ) ≤ max 1 B := le_trans zero_le_one (le_max_left _ _)
  unfold moserDerivConst
  exact mul_le_mul (mul_le_mul hfact hcb
      (closedBallDerivBound_nonneg hR0 ((contDiff_partialCoord ℓ hF).of_le (by simp)))
      (Nat.cast_nonneg _))
    (pow_le_pow_right₀ (le_max_left 1 B) hm) (pow_nonneg hmax1 m)
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ =>
      closedBallDerivBound_nonneg hR0 ((contDiff_partialCoord i hF).of_le (by simp))))

/-! ### 3. Moser Composition (Theorem 4.2 (2)) -/

private theorem eLpNorm_lpBlockFun_smoothCompLow_zero_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0) (k : ℕ) {Crev : ℝ} (hCrev_pos : 0 < Crev)
    (hCrev : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {ℓ' : ℤ}, 0 ≤ ℓ' → ∀ φ : SmoothPeriodic n,
      eLpNorm (lpBlockFun ℓ' (smoothToDist n φ)) p (torusMeasure n) ≤
        ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) *
          ((multiIndexSphere n k).sup fun α =>
            eLpNorm (SmoothPeriodic.multiDeriv α φ).onTorus p (torusMeasure n)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (ℓ' : ℤ) :
    let K_leib := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * dyadicBernsteinConst n (k - i)
    let A_const := max (lpUniformConst n) (Crev * K_leib * (2 : ℝ) ^ k)
    let a0 := ∑ ℓ : Fin d, eLpNorm (lpBlockFun (-1) (realLpToDist (u ℓ))) p (torusMeasure n)
    eLpNorm (lpBlockFun ℓ' (smoothToDist n (smoothCompLow F hF u 0))) p (torusMeasure n) ≤
      ENNReal.ofReal (A_const * moserDerivConst n k F ‖u‖) *
        ((if ℓ' ≤ (-1 : ℤ) then a0 else 0) +
          (if (-1 : ℤ) < ℓ' then
            ENNReal.ofReal ((2 : ℝ) ^ (((-1 - ℓ' : ℤ) : ℝ) * k)) * a0 else 0)) := by
  intro K_leib A_const a0
  have hp : 1 ≤ p := Fact.out
  have hM0 : 0 ≤ moserDerivConst n k F ‖u‖ := moserDerivConst_nonneg n k hF ‖u‖
  have hK0 : 0 ≤ K_leib := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (dyadicBernsteinConst_nonneg n _)
  have hA0 : 0 ≤ A_const := le_trans (lpUniformConst_nonneg n) (le_max_left _ _)
  by_cases hℓ' : ℓ' ≤ -1
  · have hnot : ¬((-1 : ℤ) < ℓ') := by omega
    simp only [hℓ', hnot, ↓reduceIte, add_zero]
    refine (eLpNorm_lpBlockFun_smoothToDist_le ℓ' (smoothCompLow F hF u 0)).trans ?_
    rw [smoothCompLow_zero_eq_sum F hF hF0 u, onTorus_finset_sum]
    refine (mul_le_mul_right (eLpNorm_sum_le hp) _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hm0 : ∀ t : Torus n, ‖(meyerCoeffZero F hF u ℓ).onTorus t‖ ≤
        moserDerivConst n k F ‖u‖ := fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      rw [SmoothPeriodic.onTorus_torusMk]
      have h := norm_iteratedFDeriv_meyerCoeffZero_le hF u ℓ (Nat.zero_le k) (WithLp.toLp 2 x)
      rw [norm_iteratedFDeriv_zero] at h; exact h
    calc ENNReal.ofReal (lpUniformConst n) *
          eLpNorm ((meyerCoeffZero F hF u ℓ *
            lpBlockSmooth (-1) (realLpToDist (u ℓ))).onTorus) p (torusMeasure n)
        ≤ ENNReal.ofReal (lpUniformConst n) *
            (ENNReal.ofReal (moserDerivConst n k F ‖u‖) *
              eLpNorm (lpBlockFun (-1) (realLpToDist (u ℓ))) p (torusMeasure n)) :=
          mul_le_mul_right (eLpNorm_mul_lpBlock_le _ _ hM0 hm0) _
      _ ≤ ENNReal.ofReal (A_const * moserDerivConst n k F ‖u‖) *
            eLpNorm (lpBlockFun (-1) (realLpToDist (u ℓ))) p (torusMeasure n) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (lpUniformConst_nonneg n)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0)) _
  · have hpos : 0 ≤ ℓ' := by omega
    have hlt : (-1 : ℤ) < ℓ' := by omega
    simp only [hℓ', hlt, ↓reduceIte, zero_add]
    refine (hCrev hpos (smoothCompLow F hF u 0)).trans ?_
    have hsup : ((multiIndexSphere n k).sup fun α =>
        eLpNorm (SmoothPeriodic.multiDeriv α (smoothCompLow F hF u 0)).onTorus p
          (torusMeasure n)) ≤
        ENNReal.ofReal (K_leib * (moserDerivConst n k F ‖u‖ * (2 : ℝ) ^ k) *
          ((2 : ℝ) ^ (-1 : ℤ)) ^ k) * a0 := by
      refine Finset.sup_le fun α hα => ?_
      have hαk : LittlewoodPaley.multiIndexAbs α = k := mem_multiIndexSphere_iff.mp hα
      rw [smoothCompLow_zero_eq_sum F hF hF0 u, map_sum, onTorus_finset_sum]
      refine (eLpNorm_sum_le hp).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ =>
        eLpNorm_multiDeriv_mul_lpBlock_le hp le_rfl (meyerCoeffZero F hF u ℓ)
          (realLpToDist (u ℓ)) hαk (M := moserDerivConst n k F ‖u‖ * (2 : ℝ) ^ k)
          (by positivity) fun i hik x => ?_
      have h := norm_iteratedFDeriv_meyerCoeffZero_le hF u ℓ hik x
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (-1 : ℤ)) ^ i := by
        rw [zpow_neg_one, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ one_le_two hik
      calc _ ≤ moserDerivConst n k F ‖u‖ * ((2 : ℝ) ^ k * ((2 : ℝ) ^ (-1 : ℤ)) ^ i) :=
            h.trans (by simpa using mul_le_mul_of_nonneg_left hpow hM0)
        _ = _ := by ring
    calc ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) * _
        ≤ ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) *
            (ENNReal.ofReal (K_leib * (moserDerivConst n k F ‖u‖ * (2 : ℝ) ^ k) *
              ((2 : ℝ) ^ (-1 : ℤ)) ^ k) * a0) := mul_le_mul_right hsup _
      _ ≤ ENNReal.ofReal (A_const * moserDerivConst n k F ‖u‖) *
            (ENNReal.ofReal ((2 : ℝ) ^ (((-1 - ℓ' : ℤ) : ℝ) * k)) * a0) := by
          rw [← mul_assoc (ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k)),
            ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc (ENNReal.ofReal (A_const * moserDerivConst n k F ‖u‖)),
            ← ENNReal.ofReal_mul (mul_nonneg hA0 hM0)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hpow : ((2 : ℝ) ^ (-ℓ')) ^ k * ((2 : ℝ) ^ (-1 : ℤ)) ^ k =
              (2 : ℝ) ^ (((-1 - ℓ' : ℤ) : ℝ) * k) := by
            rw [← mul_pow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_intCast,
              ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            congr 1; push_cast; ring
          calc Crev * ((2 : ℝ) ^ (-ℓ')) ^ k *
                (K_leib * (moserDerivConst n k F ‖u‖ * (2 : ℝ) ^ k) * ((2 : ℝ) ^ (-1 : ℤ)) ^ k)
              = (Crev * K_leib * (2 : ℝ) ^ k) * moserDerivConst n k F ‖u‖ *
                  (((2 : ℝ) ^ (-ℓ')) ^ k * ((2 : ℝ) ^ (-1 : ℤ)) ^ k) := by ring
            _ ≤ A_const * moserDerivConst n k F ‖u‖ *
                  (2 : ℝ) ^ (((-1 - ℓ' : ℤ) : ℝ) * k) := by
                rw [hpow]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) hM0) (by positivity)

private theorem eLpNorm_lpBlockFun_meyerTerm_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (k : ℕ) {Crev : ℝ} (hCrev_pos : 0 < Crev)
    (hCrev : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {ℓ' : ℤ}, 0 ≤ ℓ' → ∀ φ : SmoothPeriodic n,
      eLpNorm (lpBlockFun ℓ' (smoothToDist n φ)) p (torusMeasure n) ≤
        ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) *
          ((multiIndexSphere n k).sup fun α =>
            eLpNorm (SmoothPeriodic.multiDeriv α φ).onTorus p (torusMeasure n)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (ℓ' : ℤ) (j : ℕ) :
    let K_leib := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * dyadicBernsteinConst n (k - i)
    let A_const := max (lpUniformConst n) (Crev * K_leib * (2 : ℝ) ^ k)
    let aj := ∑ ℓ : Fin d, eLpNorm (lpBlockFun (j : ℤ) (realLpToDist (u ℓ))) p (torusMeasure n)
    eLpNorm (lpBlockFun ℓ' (smoothToDist n (meyerTerm F hF u j))) p (torusMeasure n) ≤
      ENNReal.ofReal (A_const * moserDerivConst n k F ‖u‖) *
        ((if ℓ' ≤ (j : ℤ) then aj else 0) +
          (if (j : ℤ) < ℓ' then
            ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k)) * aj else 0)) := by
  intro K_leib A_const aj
  have hp : 1 ≤ p := Fact.out
  have hM0 : 0 ≤ moserDerivConst n k F ‖u‖ := moserDerivConst_nonneg n k hF ‖u‖
  have hK0 : 0 ≤ K_leib := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (dyadicBernsteinConst_nonneg n _)
  have hA0 : 0 ≤ A_const := le_trans (lpUniformConst_nonneg n) (le_max_left _ _)
  by_cases hℓ'j : ℓ' ≤ (j : ℤ)
  · have hnot : ¬((j : ℤ) < ℓ') := by omega
    simp only [hℓ'j, hnot, ↓reduceIte, add_zero]
    refine (eLpNorm_lpBlockFun_smoothToDist_le ℓ' (meyerTerm F hF u j)).trans ?_
    rw [meyerTerm_eq_sum F hF u j, onTorus_finset_sum]
    refine (mul_le_mul_right (eLpNorm_sum_le hp) _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hm0 : ∀ t : Torus n, ‖(meyerCoeff F hF u j ℓ).onTorus t‖ ≤
        moserDerivConst n k F ‖u‖ := fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      rw [SmoothPeriodic.onTorus_torusMk]
      have h := norm_iteratedFDeriv_meyerCoeff_le hF u j ℓ (Nat.zero_le k) (WithLp.toLp 2 x)
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h; exact h
    calc ENNReal.ofReal (lpUniformConst n) *
          eLpNorm ((meyerCoeff F hF u j ℓ *
            lpBlockSmooth (j : ℤ) (realLpToDist (u ℓ))).onTorus) p (torusMeasure n)
        ≤ ENNReal.ofReal (lpUniformConst n) *
            (ENNReal.ofReal (moserDerivConst n k F ‖u‖) *
              eLpNorm (lpBlockFun (j : ℤ) (realLpToDist (u ℓ))) p (torusMeasure n)) :=
          mul_le_mul_right (eLpNorm_mul_lpBlock_le _ _ hM0 hm0) _
      _ ≤ ENNReal.ofReal (A_const * moserDerivConst n k F ‖u‖) *
            eLpNorm (lpBlockFun (j : ℤ) (realLpToDist (u ℓ))) p (torusMeasure n) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (lpUniformConst_nonneg n)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0)) _
  · have hpos : 0 ≤ ℓ' := by omega
    have hlt : (j : ℤ) < ℓ' := by omega
    simp only [hℓ'j, hlt, ↓reduceIte, zero_add]
    refine (hCrev hpos (meyerTerm F hF u j)).trans ?_
    have hsup : ((multiIndexSphere n k).sup fun α =>
        eLpNorm (SmoothPeriodic.multiDeriv α (meyerTerm F hF u j)).onTorus p
          (torusMeasure n)) ≤
        ENNReal.ofReal (K_leib * moserDerivConst n k F ‖u‖ * ((2 : ℝ) ^ (j : ℤ)) ^ k) * aj := by
      refine Finset.sup_le fun α hα => ?_
      have hαk : LittlewoodPaley.multiIndexAbs α = k := mem_multiIndexSphere_iff.mp hα
      rw [meyerTerm_eq_sum F hF u j, map_sum, onTorus_finset_sum]
      refine (eLpNorm_sum_le hp).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ℓ _ =>
        eLpNorm_multiDeriv_mul_lpBlock_le hp (by omega) (meyerCoeff F hF u j ℓ)
          (realLpToDist (u ℓ)) hαk hM0 fun i hik x =>
            norm_iteratedFDeriv_meyerCoeff_le hF u j ℓ hik x
    calc ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) * _
        ≤ ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) *
            (ENNReal.ofReal (K_leib * moserDerivConst n k F ‖u‖ * ((2 : ℝ) ^ (j : ℤ)) ^ k) *
              aj) := mul_le_mul_right hsup _
      _ ≤ ENNReal.ofReal (A_const * moserDerivConst n k F ‖u‖) *
            (ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k)) * aj) := by
          rw [← mul_assoc (ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k)),
            ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc (ENNReal.ofReal (A_const * moserDerivConst n k F ‖u‖)),
            ← ENNReal.ofReal_mul (mul_nonneg hA0 hM0)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hpow : ((2 : ℝ) ^ (-ℓ')) ^ k * ((2 : ℝ) ^ (j : ℤ)) ^ k =
              (2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k) := by
            rw [← mul_pow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_intCast,
              ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            congr 1; push_cast; ring
          have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
          calc Crev * ((2 : ℝ) ^ (-ℓ')) ^ k *
                (K_leib * moserDerivConst n k F ‖u‖ * ((2 : ℝ) ^ (j : ℤ)) ^ k)
              = (Crev * K_leib * 1) * moserDerivConst n k F ‖u‖ *
                  (((2 : ℝ) ^ (-ℓ')) ^ k * ((2 : ℝ) ^ (j : ℤ)) ^ k) := by ring
            _ ≤ (Crev * K_leib * (2 : ℝ) ^ k) * moserDerivConst n k F ‖u‖ *
                  (2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k) := by
                rw [hpow]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2k (mul_nonneg hCrev_pos.le hK0)) hM0)
                  (by positivity)
            _ ≤ A_const * moserDerivConst n k F ‖u‖ * (2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) hM0) (by positivity)

/-- Combine blockwise Meyer-type `L^p` bounds into a `B^s_{p,q}` norm bound via
`discrete_meyer_seq_le`. -/
theorem besovNorm_le_of_meyer_block_bound {n : ℕ} {s : ℝ} (hs : 0 < s) {k : ℕ}
    (hsk : s < (k : ℝ)) {p q : ℝ≥0∞} (hq : 1 ≤ q) {w : PeriodicDist n}
    {B_u : ℝ≥0∞} {a : ℤ → ℝ≥0∞} (ha_supp : ∀ j : ℤ, j < -1 → a j = 0)
    (hblock : ∀ ℓ' : ℤ, -1 ≤ ℓ' →
      eLpNorm (lpBlockFun ℓ' w) p (torusMeasure n) ≤
        B_u * ((∑' j : ℤ, if ℓ' ≤ j then a j else 0) +
          (∑' j : ℤ, if j < ℓ' then
            ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k)) * a j else 0))) :
    besovNorm s p q w ≤ B_u * meyerSeqConst s k * besovSeqNorm s q a := by
  let T : ℤ → ℝ≥0∞ := fun ℓ' =>
    (∑' j : ℤ, if ℓ' ≤ j then a j else 0) +
      (∑' j : ℤ, if j < ℓ' then
        ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k)) * a j else 0)
  have hmono : besovSeqNorm s q (fun ℓ' => eLpNorm (lpBlockFun ℓ' w) p (torusMeasure n)) ≤
      besovSeqNorm s q (fun ℓ' => B_u * T ℓ') :=
    besovSeqNorm_mono fun ℓ' hℓ' => hblock ℓ' hℓ'
  have hcmul : besovSeqNorm s q (fun ℓ' => B_u * T ℓ') = B_u * besovSeqNorm s q T :=
    besovSeqNorm_smul s hq B_u T
  have hseq : besovSeqNorm s q T ≤ meyerSeqConst s k * besovSeqNorm s q a :=
    discrete_meyer_seq_le hs hsk hq ha_supp
  unfold besovNorm
  calc besovSeqNorm s q (fun ℓ' => eLpNorm (lpBlockFun ℓ' w) p (torusMeasure n))
      ≤ B_u * besovSeqNorm s q T := hmono.trans_eq hcmul
    _ ≤ B_u * (meyerSeqConst s k * besovSeqNorm s q a) := mul_le_mul_right hseq B_u
    _ = B_u * meyerSeqConst s k * besovSeqNorm s q a := (mul_assoc _ _ _).symm

/-- **Moser composition theorem (Theorem 4.2 (2))**: for `F ∈ C^∞(ℝ^d, ℝ)` with `F 0 = 0` and
`s > 0`, there exists a nondecreasing `C : ℝ → ℝ` (depending only on `F, n, d, s`) such that
for all `1 ≤ p, q ≤ ∞` and `u ∈ (L^∞(𝕋ⁿ, ℝ))^d`,
`‖F(u)‖_{B^s_{p,q}} ≤ C(‖u‖_{L^∞}) · ∑_ℓ ‖u_ℓ‖_{B^s_{p,q}}`. -/
theorem moser_composition_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF0 : F 0 = 0) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ → ℝ, Monotone C ∧ (∀ R, 0 ≤ C R) ∧
      ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : Fin d → Lp ℝ ∞ (torusMeasure n)),
        besovNorm s p q (compDist F hF.continuous u) ≤
          ENNReal.ofReal (C ‖u‖) * ∑ ℓ : Fin d, besovNorm s p q (realLpToDist (u ℓ)) := by
  let k : ℕ := Nat.floor s + 1
  have hsk : s < (k : ℝ) := by
    have := Nat.lt_floor_add_one s; simpa [k, Nat.cast_add, Nat.cast_one] using this
  obtain ⟨Crev, hCrev_pos, hCrev⟩ := exists_bernstein_lpBlock_reverse n k
  let K_leib : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * dyadicBernsteinConst n (k - i)
  let A_const : ℝ := max (lpUniformConst n) (Crev * K_leib * (2 : ℝ) ^ k)
  have hA0 : 0 ≤ A_const := le_trans (lpUniformConst_nonneg n) (le_max_left _ _)
  let C_fun : ℝ → ℝ := fun R =>
    (meyerSeqConst s k).toReal * A_const * moserDerivConst n k F R
  have hMfin : meyerSeqConst s k ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨C_fun, fun R₁ R₂ h12 => mul_le_mul_of_nonneg_left (moserDerivConst_mono n k hF h12)
      (mul_nonneg ENNReal.toReal_nonneg hA0),
    fun R => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hA0) (moserDerivConst_nonneg n k hF R),
    ?_⟩
  intro p q _ _ u
  have hp : 1 ≤ p := Fact.out
  have hq : 1 ≤ q := Fact.out
  let a : ℤ → ℝ≥0∞ := fun j =>
    ∑ ℓ : Fin d, eLpNorm (lpBlockFun j (realLpToDist (u ℓ))) p (torusMeasure n)
  have ha_supp : ∀ j : ℤ, j < -1 → a j = 0 := fun j hj => by
    simp [a, lpBlockFun_eq_zero_of_lt hj]
  let B_u : ℝ≥0∞ := ENNReal.ofReal (A_const * moserDerivConst n k F ‖u‖)
  have hblock_le : ∀ ℓ' : ℤ, -1 ≤ ℓ' →
      eLpNorm (lpBlockFun ℓ' (compDist F hF.continuous u)) p (torusMeasure n) ≤
        B_u * ((∑' j : ℤ, if ℓ' ≤ j then a j else 0) +
          (∑' j : ℤ, if j < ℓ' then
            ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k)) * a j else 0)) := by
    intro ℓ' _
    refine eLpNorm_lpBlockFun_le_of_tendsto_fourierCoeff hp ℓ'
      (wseq := fun J => smoothToDist n (smoothCompLow F hF u J))
      (fun m => by
        simpa only [fourierCoeff_smoothToDist] using tendsto_fourierCoeff_smoothCompLow hF u m)
      (Eventually.of_forall fun J => ?_)
    rw [smoothCompLow_eq_telescope F hF u J, map_add, map_sum, lpBlockFun_add,
      lpBlockFun_finset_sum]
    have h0 := eLpNorm_lpBlockFun_smoothCompLow_zero_le (p := p) hF hF0 k hCrev_pos hCrev u ℓ'
    have hj := fun j : ℕ => eLpNorm_lpBlockFun_meyerTerm_le (p := p) hF k hCrev_pos hCrev u ℓ' j
    refine (eLpNorm_add_le hp).trans ((add_le_add h0
      ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun j _ => hj j))).trans ?_)
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_right ?_ _
    let f1 : ℤ → ℝ≥0∞ := fun j => if ℓ' ≤ j then a j else 0
    let f2 : ℤ → ℝ≥0∞ := fun j =>
      if j < ℓ' then ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k)) * a j else 0
    change (f1 (-1) + f2 (-1)) + ∑ j ∈ Finset.range J, (f1 (j : ℤ) + f2 (j : ℤ)) ≤
      (∑' j : ℤ, f1 j) + (∑' j : ℤ, f2 j)
    rw [Finset.sum_add_distrib]
    have hre : (f1 (-1) + f2 (-1)) + ((∑ j ∈ Finset.range J, f1 j) +
        (∑ j ∈ Finset.range J, f2 j)) =
        (f1 (-1) + ∑ j ∈ Finset.range J, f1 j) + (f2 (-1) + ∑ j ∈ Finset.range J, f2 j) := by ring
    rw [hre]
    have hfin_le : ∀ g : ℤ → ℝ≥0∞,
        g (-1) + ∑ j ∈ Finset.range J, g (j : ℤ) ≤ ∑' j : ℤ, g j := fun g => by
      have hsum_eq : g (-1) + ∑ j ∈ Finset.range J, g (j : ℤ) =
          ∑ z ∈ insert (-1 : ℤ) ((Finset.range J).image (Nat.cast : ℕ → ℤ)), g z := by
        rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
      rw [hsum_eq]; exact sum_le_tsum _
    exact add_le_add (hfin_le f1) (hfin_le f2)
  have hmain := besovNorm_le_of_meyer_block_bound hs hsk hq ha_supp hblock_le
  have hbes_a : besovSeqNorm s q a ≤ ∑ ℓ : Fin d, besovNorm s p q (realLpToDist (u ℓ)) :=
    besovSeqNorm_finset_sum_le s hq Finset.univ fun ℓ j =>
      eLpNorm (lpBlockFun j (realLpToDist (u ℓ))) p (torusMeasure n)
  refine (hmain.trans (mul_le_mul_right hbes_a _)).trans_eq ?_
  congr 1
  dsimp only [B_u, C_fun]
  rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hA0),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hMfin,
    ENNReal.ofReal_mul hA0]
  ring

/-- `C_*^r = B^r_{∞,∞}` specialization of Moser composition (`r > 0`). -/
theorem moser_composition_zygmund_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF0 : F 0 = 0) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ → ℝ, Monotone C ∧ (∀ R, 0 ≤ C R) ∧
      ∀ u : Fin d → Lp ℝ ∞ (torusMeasure n),
        besovNorm r ∞ ∞ (compDist F hF.continuous u) ≤
          ENNReal.ofReal (C ‖u‖) * ∑ ℓ : Fin d, besovNorm r ∞ ∞ (realLpToDist (u ℓ)) := by
  obtain ⟨C, hC_mono, hC_nn, hC⟩ := moser_composition_le hF hF0 hr
  exact ⟨C, hC_mono, hC_nn, fun u => hC (p := ∞) (q := ∞) u⟩

/-! ### 4. Hölder–Zygmund `C_*^r = B^r_{∞,∞}` estimates and sharp regularity-gain Faà di Bruno -/

/-- For any smooth `ψ : SmoothPeriodic n`, `‖(ψ - S_J ψ).onTorus‖ ≤ ∑' k, ‖(Δ_{J+k} ψ).onTorus‖`.
-/
theorem norm_sub_lpLowSmooth_onTorus_le {n : ℕ} (ψ : SmoothPeriodic n) (J : ℕ) :
    ‖(ψ - lpLowSmooth (J : ℤ) (smoothToDist n ψ)).onTorus‖ ≤
      ∑' k : ℕ, ‖(lpBlockSmooth ((J + k : ℕ) : ℤ) (smoothToDist n ψ)).onTorus‖ := by
  obtain ⟨C1, hC1_pos, hC1⟩ := exists_bernstein_lpBlock_reverse n 1
  set M1 : ℝ := ((multiIndexSphere n 1).sup fun α =>
    eLpNorm (SmoothPeriodic.multiDeriv α ψ).onTorus ∞ (torusMeasure n)).toReal
  have hM1_fin : ((multiIndexSphere n 1).sup fun α =>
      eLpNorm (SmoothPeriodic.multiDeriv α ψ).onTorus ∞ (torusMeasure n)) ≠ ∞ := by
    rw [ne_eq, Finset.sup_eq_top_iff]
    push Not
    intro α _
    exact ((SmoothPeriodic.multiDeriv α ψ).onTorus.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
  have hs : Summable fun k : ℕ =>
      ‖(lpBlockSmooth ((k : ℤ) - 1) (smoothToDist n ψ)).onTorus‖ := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable fun k : ℕ => (C1 * M1) * ((2 : ℝ) ^ (-1 : ℝ)) ^ k :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
    have hk0 : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) - 1 := by omega
    have hrev := hC1 (p := ∞) hk0 ψ
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM1_fin) hrev
    change (eLpNorm (lpBlockSmooth (((k + 1 : ℕ) : ℤ) - 1) (smoothToDist n ψ)).onTorus ∞
      (torusMeasure n)).toReal ≤ _ at htr
    rw [← norm_onTorus_eq_eLpNorm_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at htr
    refine htr.trans_eq ?_
    have hk_eq : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hk_eq, pow_one, zpow_neg, zpow_natCast, Real.rpow_neg_one, inv_pow]; ring
  obtain ⟨g, _, hfc, htail⟩ := tendsto_lpLowSmooth_onTorus_of_summable hs
  have hg_eq : g = ψ.onTorus := by
    apply continuousToLp_injective n ∞
    apply lpToDist_injective n ∞
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (lpToDist n ∞ (continuousToLp n ∞ g)) m =
      PeriodicDist.fourierCoeff n (lpToDist n ∞ (continuousToLp n ∞ ψ.onTorus)) m
    rw [fourierCoeff_lpToDist, fourierCoeff_lpToDist]
    have h1 : torusFourierCoeff n (continuousToLp n ∞ g : Torus n → ℂ) m =
        torusFourierCoeff n g m :=
      integral_congr_ae ((continuousToLp_coeFn (p := ∞) g).mono fun t ht => by
        dsimp only; rw [ht])
    have h2 : torusFourierCoeff n (continuousToLp n ∞ ψ.onTorus : Torus n → ℂ) m =
        torusFourierCoeff n ψ.onTorus m :=
      integral_congr_ae ((continuousToLp_coeFn (p := ∞) ψ.onTorus).mono fun t ht => by
        dsimp only; rw [ht])
    rw [h1, h2, hfc m, fourierCoeff_smoothToDist]; rfl
  have hon : (ψ - lpLowSmooth (J : ℤ) (smoothToDist n ψ)).onTorus =
      g - (lpLowSmooth (J : ℤ) (smoothToDist n ψ)).onTorus := by
    ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t
    rw [hg_eq, ContinuousMap.sub_apply, SmoothPeriodic.onTorus_torusMk,
      SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.onTorus_torusMk]; rfl
  rw [hon]
  exact htail J

/-- Vector Hölder–Zygmund norm `‖u‖_{C_*^r} := (∑_ℓ ‖u_ℓ‖_{B^r_{∞,∞}}).toReal`. -/
def vecZygmundNorm {n d : ℕ} (r : ℝ) (u : Fin d → Lp ℝ ∞ (torusMeasure n)) : ℝ :=
  (∑ ℓ : Fin d, besovNorm r ∞ ∞ (realLpToDist (u ℓ))).toReal

theorem vecZygmundNorm_nonneg {n d : ℕ} (r : ℝ) (u : Fin d → Lp ℝ ∞ (torusMeasure n)) :
    0 ≤ vecZygmundNorm r u :=
  ENNReal.toReal_nonneg

theorem ofReal_vecZygmundNorm {n d : ℕ} {r : ℝ} {u : Fin d → Lp ℝ ∞ (torusMeasure n)}
    (hu : ∀ ℓ : Fin d, MemBesov r ∞ ∞ (realLpToDist (u ℓ))) :
    ENNReal.ofReal (vecZygmundNorm r u) = ∑ ℓ : Fin d, besovNorm r ∞ ∞ (realLpToDist (u ℓ)) :=
  ENNReal.ofReal_toReal (ENNReal.sum_lt_top.mpr fun ℓ _ => hu ℓ).ne

/-- Per-block `C(𝕋ⁿ)` bound from `C_*^r = B^r_{∞,∞}`:
`‖(Δ_j u_ℓ).onTorus‖ ≤ 2^{-j r} * ‖u‖_{C_*^r}` for all `j ≥ -1`. -/
theorem norm_lpBlockSmooth_onTorus_le_of_zygmund {n d : ℕ} {r : ℝ}
    {u : Fin d → Lp ℝ ∞ (torusMeasure n)}
    (hu : ∀ ℓ : Fin d, MemBesov r ∞ ∞ (realLpToDist (u ℓ)))
    (ℓ : Fin d) {j : ℤ} (hj : -1 ≤ j) :
    ‖(lpBlockSmooth j (realLpToDist (u ℓ))).onTorus‖ ≤
      (2 : ℝ) ^ (-(j : ℝ) * r) * vecZygmundNorm r u := by
  have hle : dyadicWeight r j * eLpNorm (lpBlockFun j (realLpToDist (u ℓ))) ∞ (torusMeasure n) ≤
      ENNReal.ofReal (vecZygmundNorm r u) := by
    rw [ofReal_vecZygmundNorm hu]
    exact (dyadicWeight_mul_le_besovSeqNorm (s := r) (q := ∞) le_top _ j).trans
      (Finset.single_le_sum (f := fun ℓ' : Fin d => besovNorm r ∞ ∞ (realLpToDist (u ℓ')))
        (fun _ _ => zero_le) (Finset.mem_univ ℓ))
  rw [dyadicWeight_of_ge hj] at hle
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (vecZygmundNorm_nonneg r u)] at htr
  change (2 : ℝ) ^ ((j : ℝ) * r) *
    (eLpNorm (lpBlockSmooth j (realLpToDist (u ℓ))).onTorus ∞ (torusMeasure n)).toReal ≤ _ at htr
  rw [← norm_onTorus_eq_eLpNorm_top] at htr
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * r) := Real.rpow_pos_of_pos two_pos _
  have hneg : (2 : ℝ) ^ (-(j : ℝ) * r) = ((2 : ℝ) ^ ((j : ℝ) * r))⁻¹ := by
    rw [← Real.rpow_neg zero_le_two]; congr 1; ring
  rw [hneg, inv_mul_eq_div, le_div_iff₀ h2pos, mul_comm]; exact htr

/-- Continuous representative and uniform dyadic tail estimate for `u_ℓ ∈ C_*^r` (`r > 0`). -/
theorem exists_cont_rep_of_zygmund {n d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : Fin d → Lp ℝ ∞ (torusMeasure n)}
    (hu : ∀ ℓ : Fin d, MemBesov r ∞ ∞ (realLpToDist (u ℓ))) (ℓ : Fin d) :
    ∃ g : C(Torus n, ℂ),
      (g : Torus n → ℂ) =ᵐ[torusMeasure n] (realLpToComplexLp (u ℓ) : Torus n → ℂ) ∧
      ‖g‖ ≤ (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹ * vecZygmundNorm r u ∧
      ∀ J : ℕ, ‖g - (lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus‖ ≤
        (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ (-(J : ℝ) * r) * vecZygmundNorm r u := by
  have hmaj := (hasSum_two_rpow_neg_shift hr (-1)).mul_right (vecZygmundNorm r u)
  have hs : Summable fun k : ℕ =>
      ‖(lpBlockSmooth ((k : ℤ) - 1) (realLpToDist (u ℓ))).onTorus‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hmaj.summable
    have h := norm_lpBlockSmooth_onTorus_le_of_zygmund hu ℓ (by omega : (-1 : ℤ) ≤ (k : ℤ) - 1)
    refine h.trans_eq ?_; congr 2; push_cast; ring
  obtain ⟨g, _, hfc, htail⟩ := tendsto_lpLowSmooth_onTorus_of_summable hs
  have hae : (g : Torus n → ℂ) =ᵐ[torusMeasure n] (realLpToComplexLp (u ℓ) : Torus n → ℂ) := by
    have hlp : continuousToLp n ∞ g = realLpToComplexLp (u ℓ) := by
      apply lpToDist_injective n ∞
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (lpToDist n ∞ (continuousToLp n ∞ g)) m =
        PeriodicDist.fourierCoeff n (realLpToDist (u ℓ)) m
      rw [fourierCoeff_lpToDist]
      have h1 : torusFourierCoeff n (continuousToLp n ∞ g : Torus n → ℂ) m =
          torusFourierCoeff n g m :=
        integral_congr_ae ((continuousToLp_coeFn (p := ∞) g).mono fun t ht => by
          dsimp only; rw [ht])
      rw [h1, hfc m]
    filter_upwards [continuousToLp_coeFn (p := ∞) g,
      (Lp.ext_iff.mp hlp : (continuousToLp n ∞ g : Torus n → ℂ) =ᵐ[torusMeasure n] _)]
      with t h1 h2
    exact h1.symm.trans h2
  have hg_bd : ‖g‖ ≤ (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹ * vecZygmundNorm r u := by
    have htri : ‖g‖ ≤ ‖(lpBlockSmooth (-1) (realLpToDist (u ℓ))).onTorus‖ +
        ‖g - (lpLowSmooth 0 (realLpToDist (u ℓ))).onTorus‖ := by
      rw [lpLowSmooth_zero_eq]
      calc ‖g‖ = ‖(lpBlockSmooth (-1) (realLpToDist (u ℓ))).onTorus +
            (g - (lpBlockSmooth (-1) (realLpToDist (u ℓ))).onTorus)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have htail0 : ∑' k : ℕ, ‖(lpBlockSmooth ((0 + k : ℕ) : ℤ) (realLpToDist (u ℓ))).onTorus‖ ≤
        (1 - (2 : ℝ) ^ (-r))⁻¹ * vecZygmundNorm r u := by
      have hmaj0 := (hasSum_two_rpow_neg_shift hr 0).mul_right (vecZygmundNorm r u)
      have hs0 : Summable fun k : ℕ =>
          ‖(lpBlockSmooth ((0 + k : ℕ) : ℤ) (realLpToDist (u ℓ))).onTorus‖ :=
        ((summable_nat_add_iff 1).mpr hs).congr fun k =>
          congrArg (fun z => ‖(lpBlockSmooth z (realLpToDist (u ℓ))).onTorus‖) (by omega)
      refine (hs0.tsum_le_tsum (fun k => by
        simpa using norm_lpBlockSmooth_onTorus_le_of_zygmund hu ℓ (by omega : (-1 : ℤ) ≤ (k : ℤ)))
        hmaj0.summable).trans_eq ?_
      rw [hmaj0.tsum_eq]; simp
    have hm1 : ‖(lpBlockSmooth (-1) (realLpToDist (u ℓ))).onTorus‖ ≤
        (2 : ℝ) ^ r * vecZygmundNorm r u := by
      simpa using norm_lpBlockSmooth_onTorus_le_of_zygmund hu ℓ le_rfl
    have hden : 0 < 1 - (2 : ℝ) ^ (-r) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))
    have hcomb : (2 : ℝ) ^ r + (1 - (2 : ℝ) ^ (-r))⁻¹ =
        (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹ := by
      have h2r : (2 : ℝ) ^ r * (2 : ℝ) ^ (-r) = 1 := by
        rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
      field_simp [hden.ne']; linarith
    calc ‖g‖ ≤ (2 : ℝ) ^ r * vecZygmundNorm r u + (1 - (2 : ℝ) ^ (-r))⁻¹ * vecZygmundNorm r u :=
          htri.trans (add_le_add hm1 ((htail 0).trans htail0))
      _ = ((2 : ℝ) ^ r + (1 - (2 : ℝ) ^ (-r))⁻¹) * vecZygmundNorm r u := by ring
      _ = (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹ * vecZygmundNorm r u := by rw [hcomb]
  have htail_bd : ∀ J : ℕ, ‖g - (lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus‖ ≤
      (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ (-(J : ℝ) * r) * vecZygmundNorm r u := fun J => by
    have hmajJ := (hasSum_two_rpow_neg_shift hr (J : ℤ)).mul_right (vecZygmundNorm r u)
    have hsJ : Summable fun k : ℕ =>
        ‖(lpBlockSmooth ((J + k : ℕ) : ℤ) (realLpToDist (u ℓ))).onTorus‖ :=
      ((summable_nat_add_iff (J + 1)).mpr hs).congr fun k =>
        congrArg (fun z => ‖(lpBlockSmooth z (realLpToDist (u ℓ))).onTorus‖) (by omega)
    refine (htail J).trans ((hsJ.tsum_le_tsum (fun k => ?_) hmajJ.summable).trans_eq ?_)
    · have hk : (-1 : ℤ) ≤ ((J + k : ℕ) : ℤ) := by omega
      have h := norm_lpBlockSmooth_onTorus_le_of_zygmund hu ℓ hk
      refine h.trans_eq ?_; congr 2; push_cast; ring
    · rw [hmajJ.tsum_eq, Int.cast_natCast]; ring
  exact ⟨g, hae, hg_bd, htail_bd⟩

/-- `L^∞` embedding bound `‖u‖ ≤ 2^r (1 - 2^{-r})^{-1} ‖u‖_{C_*^r}` for `r > 0`. -/
theorem norm_lp_le_of_zygmund {n d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : Fin d → Lp ℝ ∞ (torusMeasure n)}
    (hu : ∀ ℓ : Fin d, MemBesov r ∞ ∞ (realLpToDist (u ℓ))) :
    ‖u‖ ≤ (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹ * vecZygmundNorm r u := by
  have hden : 0 < 1 - (2 : ℝ) ^ (-r) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hden.le))
    (vecZygmundNorm_nonneg r u))]
  intro ℓ
  obtain ⟨g, hae, hg_bd, _⟩ := exists_cont_rep_of_zygmund hr hu ℓ
  have heq : eLpNorm (u ℓ : Torus n → ℝ) ∞ (torusMeasure n) =
      eLpNorm (g : Torus n → ℂ) ∞ (torusMeasure n) := by
    have h1 : eLpNorm (u ℓ : Torus n → ℝ) ∞ (torusMeasure n) =
        eLpNorm (realLpToComplexLp (u ℓ) : Torus n → ℂ) ∞ (torusMeasure n) := by
      rw [eLpNorm_exponent_top, eLpNorm_exponent_top]
      · refine essSup_congr_ae ?_
        filter_upwards [realLpToComplexLp_coeFn (u ℓ)] with t ht
        rw [ht, eNorm_eq_nnNorm, eNorm_eq_nnNorm]; simp
      · exact Lp.aestronglyMeasurable _
      · exact Lp.aestronglyMeasurable _
    rw [h1]; exact eLpNorm_congr_ae hae.symm
  rw [Lp.norm_def, heq, ← norm_continuousMap_eq_eLpNorm_top]
  exact hg_bd

/-- Almost-everywhere dyadic approximation bound
`‖S_J u_ℓ(t) - u_ℓ(t)‖ ≤ (1 - 2^{-r})⁻¹ 2^{-J r} ‖u‖_{C_*^r}`. -/
theorem ae_norm_sub_lpLow_le_of_zygmund {n d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : Fin d → Lp ℝ ∞ (torusMeasure n)}
    (hu : ∀ ℓ : Fin d, MemBesov r ∞ ∞ (realLpToDist (u ℓ))) (J : ℕ) :
    ∀ᵐ t ∂(torusMeasure n), ∀ ℓ : Fin d,
      ‖((lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t).re - (u ℓ : Torus n → ℝ) t‖ ≤
        (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ (-(J : ℝ) * r) * vecZygmundNorm r u := by
  refine ae_all_iff.mpr fun ℓ => ?_
  obtain ⟨g, hae, _, htail⟩ := exists_cont_rep_of_zygmund hr hu ℓ
  filter_upwards [hae, realLpToComplexLp_coeFn (u ℓ)] with t h1 h2
  have hre : (g t - (lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t).re =
      (u ℓ : Torus n → ℝ) t - ((lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t).re := by
    rw [Complex.sub_re, h1, h2, Complex.ofReal_re]
  calc ‖((lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t).re - (u ℓ : Torus n → ℝ) t‖
      = ‖(g t - (lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t).re‖ := by
        rw [hre, norm_sub_rev]
    _ ≤ ‖g t - (lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t‖ := Complex.abs_re_le_norm _
    _ ≤ ‖g - (lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus‖ :=
        ContinuousMap.norm_coe_le_norm (g - (lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus) t
    _ ≤ (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ (-(J : ℝ) * r) * vecZygmundNorm r u := htail J

/-- General Zygmund derivative bound on `S_j u` (`r > 0`, including integer `r`):
`‖D^q (S_j u_i)(x)‖ ≤ dyadicBernsteinConst n q * 2^r * ‖u‖_{C_*^r} * (j+2) * 2^{j max(0, q-r)}`.
-/
theorem norm_iteratedFDeriv_lpLow_zygmund_le {n d : ℕ} {r : ℝ} (hr : 0 < r)
    {u : Fin d → Lp ℝ ∞ (torusMeasure n)}
    (hu : ∀ ℓ : Fin d, MemBesov r ∞ ∞ (realLpToDist (u ℓ)))
    (i : Fin d) (j q : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ q (smoothToEuc (lpLowSmooth (j : ℤ) (realLpToDist (u i)))) x‖ ≤
      dyadicBernsteinConst n q * (2 : ℝ) ^ r * vecZygmundNorm r u *
        ((j : ℝ) + 2) * (2 : ℝ) ^ ((j : ℝ) * max 0 ((q : ℝ) - r)) := by
  have hsum : smoothToEuc (lpLowSmooth (j : ℤ) (realLpToDist (u i))) =
      ∑ p ∈ Finset.Ico (-1 : ℤ) (j : ℤ),
        smoothToEuc (lpBlockSmooth p (realLpToDist (u i))) := by
    ext y; change (lpLowSmooth (j : ℤ) (realLpToDist (u i))) (eucToPi n y) = _
    rw [lpLowSmooth_eq_sum j, finset_sum_apply_smooth, Finset.sum_apply]; rfl
  rw [hsum, iteratedFDeriv_finset_sum _ q _ (fun p _ => contDiff_smoothToEuc _) x]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ Finset.Ico (-1 : ℤ) (j : ℤ),
      ‖iteratedFDeriv ℝ q (smoothToEuc (lpBlockSmooth p (realLpToDist (u i)))) x‖ ≤
        dyadicBernsteinConst n q * (2 : ℝ) ^ r * vecZygmundNorm r u *
          (2 : ℝ) ^ ((j : ℝ) * max 0 ((q : ℝ) - r)) := fun p hp => by
    simp only [Finset.mem_Ico] at hp
    have h1 := norm_iteratedFDeriv_lpBlock_le q hp.1 (realLpToDist (u i)) x
    have h2 := norm_lpBlockSmooth_onTorus_le_of_zygmund hu i hp.1
    have hpow : ((2 : ℝ) ^ p) ^ q * (2 : ℝ) ^ (-(p : ℝ) * r) =
        (2 : ℝ) ^ ((p : ℝ) * ((q : ℝ) - r)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add two_pos]
      congr 1; ring
    have hexp : (p : ℝ) * ((q : ℝ) - r) ≤ r + (j : ℝ) * max 0 ((q : ℝ) - r) := by
      rcases le_or_gt 0 ((q : ℝ) - r) with hqr | hqr
      · rw [max_eq_right hqr]
        have hpj : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast hp.2.le
        nlinarith
      · rw [max_eq_left hqr.le, mul_zero, add_zero]
        have hp1 : (-1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith
    have h2le : (2 : ℝ) ^ ((p : ℝ) * ((q : ℝ) - r)) ≤
        (2 : ℝ) ^ r * (2 : ℝ) ^ ((j : ℝ) * max 0 ((q : ℝ) - r)) := by
      rw [← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    calc ‖iteratedFDeriv ℝ q (smoothToEuc (lpBlockSmooth p (realLpToDist (u i)))) x‖
        ≤ dyadicBernsteinConst n q * ((2 : ℝ) ^ p) ^ q *
            ((2 : ℝ) ^ (-(p : ℝ) * r) * vecZygmundNorm r u) :=
          h1.trans (mul_le_mul_of_nonneg_left h2
            (mul_nonneg (dyadicBernsteinConst_nonneg n q) (by positivity)))
      _ = dyadicBernsteinConst n q * (((2 : ℝ) ^ p) ^ q * (2 : ℝ) ^ (-(p : ℝ) * r)) *
            vecZygmundNorm r u := by ring
      _ ≤ dyadicBernsteinConst n q *
            ((2 : ℝ) ^ r * (2 : ℝ) ^ ((j : ℝ) * max 0 ((q : ℝ) - r))) *
            vecZygmundNorm r u := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2le (dyadicBernsteinConst_nonneg n q))
            (vecZygmundNorm_nonneg r u)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Ico (-1 : ℤ) (j : ℤ)).card : ℝ) ≤ (j : ℝ) + 2 := by
    rw [Int.card_Ico]; exact_mod_cast (by omega : ((j : ℤ) - (-1)).toNat ≤ j + 2)
  calc ((Finset.Ico (-1 : ℤ) (j : ℤ)).card : ℝ) *
        (dyadicBernsteinConst n q * (2 : ℝ) ^ r * vecZygmundNorm r u *
          (2 : ℝ) ^ ((j : ℝ) * max 0 ((q : ℝ) - r)))
      ≤ ((j : ℝ) + 2) * (dyadicBernsteinConst n q * (2 : ℝ) ^ r * vecZygmundNorm r u *
          (2 : ℝ) ^ ((j : ℝ) * max 0 ((q : ℝ) - r))) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg (mul_nonneg (dyadicBernsteinConst_nonneg n q) (by positivity))
            (vecZygmundNorm_nonneg r u)) (by positivity))
    _ = _ := by ring

/-- Strict-order (`M > r`) Zygmund derivative bound on `S_j u` (NO `(j + 2)` logarithmic factor!):
`‖D^M (S_j u_i)(x)‖ ≤ dyadicBernsteinConst n M * (1 - 2^{-(M-r)})⁻¹ * ‖u‖_{C_*^r} * 2^{j(M-r)}`. -/
theorem norm_iteratedFDeriv_lpLow_zygmund_strict_le {n d : ℕ} {r : ℝ}
    {u : Fin d → Lp ℝ ∞ (torusMeasure n)}
    (hu : ∀ ℓ : Fin d, MemBesov r ∞ ∞ (realLpToDist (u ℓ)))
    (i : Fin d) (j : ℕ) {M : ℕ} (hMr : r < (M : ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ M (smoothToEuc (lpLowSmooth (j : ℤ) (realLpToDist (u i)))) x‖ ≤
      dyadicBernsteinConst n M * (1 - (2 : ℝ) ^ (-((M : ℝ) - r)))⁻¹ * vecZygmundNorm r u *
        (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) := by
  have hsum : smoothToEuc (lpLowSmooth (j : ℤ) (realLpToDist (u i))) =
      ∑ p ∈ Finset.Ico (-1 : ℤ) (j : ℤ),
        smoothToEuc (lpBlockSmooth p (realLpToDist (u i))) := by
    ext y; change (lpLowSmooth (j : ℤ) (realLpToDist (u i))) (eucToPi n y) = _
    rw [lpLowSmooth_eq_sum j, finset_sum_apply_smooth, Finset.sum_apply]; rfl
  rw [hsum, iteratedFDeriv_finset_sum _ M _ (fun p _ => contDiff_smoothToEuc _) x]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ Finset.Ico (-1 : ℤ) (j : ℤ),
        ‖iteratedFDeriv ℝ M (smoothToEuc (lpBlockSmooth p (realLpToDist (u i)))) x‖
      ≤ ∑ p ∈ Finset.Ico (-1 : ℤ) (j : ℤ),
          dyadicBernsteinConst n M * vecZygmundNorm r u *
            (2 : ℝ) ^ ((p : ℝ) * ((M : ℝ) - r)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [Finset.mem_Ico] at hp
        have h1 := norm_iteratedFDeriv_lpBlock_le M hp.1 (realLpToDist (u i)) x
        have h2 := norm_lpBlockSmooth_onTorus_le_of_zygmund hu i hp.1
        have hpow : ((2 : ℝ) ^ p) ^ M * (2 : ℝ) ^ (-(p : ℝ) * r) =
            (2 : ℝ) ^ ((p : ℝ) * ((M : ℝ) - r)) := by
          rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add two_pos]
          congr 1; ring
        calc ‖iteratedFDeriv ℝ M (smoothToEuc (lpBlockSmooth p (realLpToDist (u i)))) x‖
            ≤ dyadicBernsteinConst n M * ((2 : ℝ) ^ p) ^ M *
                ((2 : ℝ) ^ (-(p : ℝ) * r) * vecZygmundNorm r u) :=
              h1.trans (mul_le_mul_of_nonneg_left h2
                (mul_nonneg (dyadicBernsteinConst_nonneg n M) (by positivity)))
          _ = dyadicBernsteinConst n M * vecZygmundNorm r u *
                (((2 : ℝ) ^ p) ^ M * (2 : ℝ) ^ (-(p : ℝ) * r)) := by ring
          _ = _ := by rw [hpow]
    _ = dyadicBernsteinConst n M * vecZygmundNorm r u *
          ∑ p ∈ Finset.Ico (-1 : ℤ) (j : ℤ), (2 : ℝ) ^ ((p : ℝ) * ((M : ℝ) - r)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ dyadicBernsteinConst n M * vecZygmundNorm r u *
          ((1 - (2 : ℝ) ^ (-((M : ℝ) - r)))⁻¹ * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r))) :=
        mul_le_mul_of_nonneg_left (sum_Ico_two_rpow_pos_le (sub_pos.mpr hMr) j)
          (mul_nonneg (dyadicBernsteinConst_nonneg n M) (vecZygmundNorm_nonneg r u))
    _ = _ := by ring

/-- Sharp 3-case regularity-gain Faà di Bruno estimate for `M > r > 0`:
if `‖D^M w(x)‖ ≤ B_strict * 2^{j (M - r)}` and `‖D^q w(x)‖ ≤ B_gen * (j + 2) * 2^{j max(0, q - r)}`
for `1 ≤ q ≤ M`, then `‖D^M (G ∘ w)(x)‖ ≤ C * 2^{j (M - r)}` with NO `(j + 2)` logarithmic loss. -/
theorem faaDiBruno_strict_regularity_gain_le {n d M : ℕ} (hM : 1 ≤ M)
    {G : (Fin d → ℝ) → ℝ} {w : EuclideanSpace ℝ (Fin n) → (Fin d → ℝ)}
    (hG : ContDiff ℝ M G) (hw : ContDiff ℝ M w)
    {x : EuclideanSpace ℝ (Fin n)} {R B_gen B_strict r : ℝ} (hr : 0 < r) (hMr : r < (M : ℝ))
    (hR : 0 ≤ R) (hw_R : ‖w x‖ ≤ R) (j : ℕ)
    (hw_gen : ∀ q, 1 ≤ q → q ≤ M →
      ‖iteratedFDeriv ℝ q w x‖ ≤ B_gen * ((j : ℝ) + 2) * (2 : ℝ) ^ ((j : ℝ) * max 0 ((q : ℝ) - r)))
    (hw_strict : ‖iteratedFDeriv ℝ M w x‖ ≤ B_strict * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r))) :
    let σ := min (1 : ℝ) (min r ((M : ℝ) - r))
    let K_poly := (2 / min 1 ((2 : ℝ) ^ (σ / (M : ℝ)) - 1)) ^ M
    ‖iteratedFDeriv ℝ M (G ∘ w) x‖ ≤
      ((Fintype.card (OrderedFinpartition M) : ℝ) * closedBallDerivBound G M R *
        (max (max 1 B_strict) ((max 1 B_gen) ^ M * K_poly))) *
        (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) := by
  intro σ K_poly
  have hσ_pos : 0 < σ := lt_min zero_lt_one (lt_min hr (sub_pos.mpr hMr))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσr : σ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hσMr : σ ≤ (M : ℝ) - r := (min_le_right _ _).trans (min_le_right _ _)
  have hK_poly_bd : ((j : ℝ) + 2) ^ M * (2 : ℝ) ^ (-(j : ℝ) * σ) ≤ K_poly :=
    poly_mul_two_rpow_neg_le hM hσ_pos j
  set A : ℝ := max (max 1 B_strict) ((max 1 B_gen) ^ M * K_poly)
  have hMF_nn : 0 ≤ closedBallDerivBound G M R := closedBallDerivBound_nonneg hR hG
  refine (norm_iteratedFDeriv_comp_faaDiBruno_le hG hw x).trans ?_
  calc ∑ c : OrderedFinpartition M,
        ‖iteratedFDeriv ℝ c.length G (w x)‖ *
          ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) w x‖
      ≤ ∑ _c : OrderedFinpartition M,
          closedBallDerivBound G M R * (A * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r))) := by
        refine Finset.sum_le_sum fun c _ => ?_
        have hG_c : ‖iteratedFDeriv ℝ c.length G (w x)‖ ≤ closedBallDerivBound G M R :=
          norm_iteratedFDeriv_le_closedBallDerivBound hR hG c.length_le hw_R
        have hprod_c : ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) w x‖ ≤
            A * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) := by
          rcases Nat.lt_trichotomy c.length 1 with h0 | h1 | h2
          · have hemp : (Finset.univ : Finset (Fin c.length)) = ∅ := by
              ext i; exact absurd i.isLt (by omega)
            rw [hemp, Finset.prod_empty]
            have h1A : 1 ≤ A := (le_max_left 1 B_strict).trans (le_max_left _ _)
            have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) :=
              Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hMr.le))
            nlinarith
          · set i₀ : Fin c.length := ⟨0, by omega⟩
            have huniv : (Finset.univ : Finset (Fin c.length)) = {i₀} := by
              ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
            rw [huniv, Finset.prod_singleton]
            by_cases hqM : c.partSize i₀ = M
            · rw [hqM]
              exact hw_strict.trans (mul_le_mul_of_nonneg_right
                ((le_max_right 1 B_strict).trans (le_max_left _ _)) (by positivity))
            · have hq1 : 1 ≤ c.partSize i₀ := Nat.pos_of_ne_zero (c.neZero_partSize i₀).ne
              have hqle : c.partSize i₀ ≤ M := c.partSize_le i₀
              have hexp : max 0 ((c.partSize i₀ : ℝ) - r) ≤ ((M : ℝ) - r) - σ := by
                apply max_le (by linarith)
                have hq_real : (c.partSize i₀ : ℝ) + 1 ≤ (M : ℝ) := by
                  exact_mod_cast (by omega : c.partSize i₀ + 1 ≤ M)
                linarith
              have hj2 : ((j : ℝ) + 2) ≤ ((j : ℝ) + 2) ^ M := by
                have hge1 : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
                calc (j : ℝ) + 2 = ((j : ℝ) + 2) ^ 1 := (pow_one _).symm
                  _ ≤ ((j : ℝ) + 2) ^ M := pow_le_pow_right₀ hge1 hM
              have hB1 : B_gen ≤ (max 1 B_gen) ^ M := by
                calc B_gen ≤ max 1 B_gen := le_max_right 1 B_gen
                  _ = (max 1 B_gen) ^ 1 := (pow_one _).symm
                  _ ≤ (max 1 B_gen) ^ M := pow_le_pow_right₀ (le_max_left 1 B_gen) hM
              have hpow_split : (2 : ℝ) ^ ((j : ℝ) * (((M : ℝ) - r) - σ)) =
                  (2 : ℝ) ^ (-(j : ℝ) * σ) * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) := by
                rw [← Real.rpow_add two_pos]; congr 1; ring
              calc ‖iteratedFDeriv ℝ (c.partSize i₀) w x‖
                  ≤ B_gen * ((j : ℝ) + 2) *
                      (2 : ℝ) ^ ((j : ℝ) * max 0 ((c.partSize i₀ : ℝ) - r)) := hw_gen _ hq1 hqle
                _ ≤ (max 1 B_gen) ^ M * ((j : ℝ) + 2) ^ M *
                      (2 : ℝ) ^ ((j : ℝ) * (((M : ℝ) - r) - σ)) :=
                    mul_le_mul (mul_le_mul hB1 hj2 (by positivity) (by positivity))
                      (Real.rpow_le_rpow_of_exponent_le one_le_two
                        (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg j)))
                      (by positivity) (by positivity)
                _ = (max 1 B_gen) ^ M * (((j : ℝ) + 2) ^ M * (2 : ℝ) ^ (-(j : ℝ) * σ)) *
                      (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) := by rw [hpow_split]; ring
                _ ≤ ((max 1 B_gen) ^ M * K_poly) * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hK_poly_bd (by positivity)) (by positivity)
                _ ≤ A * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) :=
                    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          · have hsum_nat : ∑ i : Fin c.length, c.partSize i ≤ M := by
              have hcard := Fintype.card_le_of_injective _ c.emb_injective
              simpa [Fintype.card_sigma, Fintype.card_fin] using hcard
            have hsum_real : ∑ i : Fin c.length, (c.partSize i : ℝ) ≤ (M : ℝ) := by
              exact_mod_cast hsum_nat
            let posSet := (Finset.univ : Finset (Fin c.length)).filter
              fun i => r < (c.partSize i : ℝ)
            have hrew : ∑ i : Fin c.length, max 0 ((c.partSize i : ℝ) - r) =
                ∑ i ∈ posSet, ((c.partSize i : ℝ) - r) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : r < (c.partSize i : ℝ)
              · simp only [h, ↓reduceIte, max_eq_right (sub_nonneg.mpr h.le)]
              · simp only [h, ↓reduceIte, max_eq_left (sub_nonpos.mpr (not_lt.mp h))]
            have hexp : ∑ i : Fin c.length, max 0 ((c.partSize i : ℝ) - r) ≤
                ((M : ℝ) - r) - σ := by
              rw [hrew]
              rcases Nat.lt_trichotomy posSet.card 1 with hc0 | hc1 | hc2
              · have hemp : posSet = ∅ := Finset.card_eq_zero.mp (by omega)
                rw [hemp, Finset.sum_empty]; linarith
              · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc1
                rw [hi₀, Finset.sum_singleton]
                have hex_other : ∃ i₁ : Fin c.length, i₁ ≠ i₀ := by
                  by_cases h0 : (⟨0, by omega⟩ : Fin c.length) = i₀
                  · exact ⟨⟨1, by omega⟩, fun h => by
                      have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
                  · exact ⟨⟨0, by omega⟩, h0⟩
                obtain ⟨i₁, hi₁⟩ := hex_other
                have hpair : c.partSize i₀ + c.partSize i₁ ≤ M := by
                  have hsub := Finset.sum_le_sum_of_subset
                    (f := fun i : Fin c.length => c.partSize i)
                    (Finset.subset_univ ({i₀, i₁} : Finset (Fin c.length)))
                  rw [Finset.sum_pair hi₁.symm] at hsub
                  exact hsub.trans hsum_nat
                have hpos1 : 1 ≤ c.partSize i₁ := Nat.pos_of_ne_zero (c.neZero_partSize i₁).ne
                have hi0_le : (c.partSize i₀ : ℝ) ≤ (M : ℝ) - 1 := by
                  have hreal : (c.partSize i₀ : ℝ) + 1 ≤ (M : ℝ) := by
                    exact_mod_cast (by omega : c.partSize i₀ + 1 ≤ M)
                  linarith
                linarith
              · have hcard2 : (2 : ℝ) ≤ (posSet.card : ℝ) := by
                  exact_mod_cast (by omega : 2 ≤ posSet.card)
                have hsub : ∑ i ∈ posSet, (c.partSize i : ℝ) ≤ (M : ℝ) :=
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => Nat.cast_nonneg _).trans hsum_real
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
                nlinarith
            have hpow_split : (2 : ℝ) ^ ((j : ℝ) * (((M : ℝ) - r) - σ)) =
                (2 : ℝ) ^ (-(j : ℝ) * σ) * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
            calc ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) w x‖
                ≤ ∏ i : Fin c.length,
                    ((max 1 B_gen) * ((j : ℝ) + 2) *
                      (2 : ℝ) ^ ((j : ℝ) * max 0 ((c.partSize i : ℝ) - r))) := by
                  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
                  have hpos : 1 ≤ c.partSize i := Nat.pos_of_ne_zero (c.neZero_partSize i).ne
                  exact (hw_gen _ hpos (c.partSize_le i)).trans
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (le_max_right 1 B_gen) (by positivity))
                      (by positivity))
              _ = ((max 1 B_gen) * ((j : ℝ) + 2)) ^ c.length *
                    ∏ i : Fin c.length, (2 : ℝ) ^ ((j : ℝ) * max 0 ((c.partSize i : ℝ) - r)) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                    Fintype.card_fin]
              _ = (max 1 B_gen) ^ c.length * ((j : ℝ) + 2) ^ c.length *
                    (2 : ℝ) ^ ((j : ℝ) * ∑ i : Fin c.length, max 0 ((c.partSize i : ℝ) - r)) := by
                  rw [mul_pow, ← Real.rpow_sum_of_pos two_pos, ← Finset.mul_sum]
              _ ≤ (max 1 B_gen) ^ M * ((j : ℝ) + 2) ^ M *
                    (2 : ℝ) ^ ((j : ℝ) * (((M : ℝ) - r) - σ)) :=
                  mul_le_mul (mul_le_mul (pow_le_pow_right₀ (le_max_left 1 B_gen) c.length_le)
                    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) c.length_le)
                    (by positivity) (by positivity))
                    (Real.rpow_le_rpow_of_exponent_le one_le_two
                      (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg j)))
                    (by positivity) (by positivity)
              _ = (max 1 B_gen) ^ M * (((j : ℝ) + 2) ^ M * (2 : ℝ) ^ (-(j : ℝ) * σ)) *
                    (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) := by rw [hpow_split]; ring
              _ ≤ ((max 1 B_gen) ^ M * K_poly) * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hK_poly_bd (by positivity)) (by positivity)
              _ ≤ A * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        exact mul_le_mul hG_c hprod_c (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMF_nn
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end BotgeAnalysis3Lean.Paradifferential
