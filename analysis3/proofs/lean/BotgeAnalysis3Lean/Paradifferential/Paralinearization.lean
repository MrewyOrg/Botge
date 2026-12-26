/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.MoserComposition
public import BotgeAnalysis3Lean.Paradifferential.BonyParaproduct

/-!
# Bony's Paralinearization and Moser Composition (Theorem 4.2)

Formalization of **Theorem 4.2** (`thm:book-paralinearization`) of Analysis Book Three on the
unit `n`-torus `𝕋ⁿ = UnitAddTorus (Fin n)`:

* Three-way paralinearization coefficient splitting `g_{j,ℓ} = g^{(1)}_{j,ℓ} + g^{(2)}_{j,ℓ} +
  g^{(3)}_{j,ℓ}` with `C^k` derivative bounds (`exists_paraG1_deriv_le`, `exists_paraG2_deriv_le`,
  `exists_paraG3_deriv_le`, `exists_paraCoeff_deriv_le`).
* Fourier-coefficient convergence (`tendsto_fourierCoeff_paraApprox`) connecting the Meyer
  telescopic expansion to `BonyParaproduct.paraproduct`.
* **Bony paralinearization (`paralinearization_error_le`)**: for `F ∈ C^∞(ℝ^d, ℝ)` with `F 0 = 0`,
  `s > 0`, `r > 0`, and `1 ≤ p, q ≤ ∞`,
  `‖F(u) - ∑_ℓ T_{∂_ℓ F(u)} u_ℓ‖_{B^{s+r}_{p,q}} ≤ C(‖u‖_{C_*^r}) ∑_ℓ ‖u_ℓ‖_{B^s_{p,q}}`.
* **Combined Theorem 4.2 (`thm_bony_paralinearization`)**: packages both (1) Bony paralinearization
  and (2) Moser composition (`moser_composition_le`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 1. Three-way splitting of the paralinearization coefficient `g_{j,ℓ}` -/

/-- Paralinearization difference coefficient `g_{j,ℓ} = m_{j,ℓ} - S_{j-2}(∂_ℓ F(u))`. -/
def paraCoeff {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (j : ℕ) (ℓ : Fin d) : SmoothPeriodic n :=
  meyerCoeff F hF u j ℓ -
    lpLowSmooth ((j : ℤ) - 2)
      (compDist (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u)

/-- First piece `g^{(1)}_{j,ℓ} = m_{j,ℓ} - ∂_ℓ F(S_j u)`. -/
def paraG1 {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (j : ℕ) (ℓ : Fin d) : SmoothPeriodic n :=
  meyerCoeff F hF u j ℓ - smoothCompLow (partialCoord ℓ F) (contDiff_partialCoord ℓ hF) u j

/-- Second piece `g^{(2)}_{j,ℓ} = (I - S_{j-2})(∂_ℓ F(S_j u))`. -/
def paraG2 {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (j : ℕ) (ℓ : Fin d) : SmoothPeriodic n :=
  smoothCompLow (partialCoord ℓ F) (contDiff_partialCoord ℓ hF) u j -
    lpLowSmooth ((j : ℤ) - 2)
      (smoothToDist n (smoothCompLow (partialCoord ℓ F) (contDiff_partialCoord ℓ hF) u j))

/-- Third piece `g^{(3)}_{j,ℓ} = S_{j-2}(∂_ℓ F(S_j u) - ∂_ℓ F(u))`. -/
def paraG3 {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (j : ℕ) (ℓ : Fin d) : SmoothPeriodic n :=
  lpLowSmooth ((j : ℤ) - 2)
    (smoothToDist n (smoothCompLow (partialCoord ℓ F) (contDiff_partialCoord ℓ hF) u j) -
      compDist (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u)

theorem paraCoeff_eq_split {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (j : ℕ) (ℓ : Fin d) :
    paraCoeff F hF u j ℓ =
      paraG1 F hF u j ℓ + paraG2 F hF u j ℓ + paraG3 F hF u j ℓ := by
  unfold paraCoeff paraG1 paraG2 paraG3
  rw [map_sub]; abel

/-- Uniform `C^k` derivative bound on `g^{(1)}_{j,ℓ}` with decay `2^{-j r}` (`r > 0`). -/
theorem exists_paraG1_deriv_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ → ℝ, Monotone C ∧ (∀ R, 0 ≤ C R) ∧
      ∀ (u : Fin d → Lp ℝ ∞ (torusMeasure n)),
        (∀ i : Fin d, MemBesov r ∞ ∞ (realLpToDist (u i))) →
        ∀ (j : ℕ) (ℓ : Fin d) {m : ℕ}, m ≤ k → ∀ x : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ m (smoothToEuc (paraG1 F hF u j ℓ)) x‖ ≤
            C (vecZygmundNorm r u) * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m := by
  have hden : 0 < 1 - (2 : ℝ) ^ (-r) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))
  set Cr : ℝ := (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹
  have hCr0 : 0 ≤ Cr := by positivity
  set D_max : ℝ := ∑ q ∈ Finset.range (k + 1), dyadicBernsteinConst n q
  have hD0 : 0 ≤ D_max := Finset.sum_nonneg fun q _ => dyadicBernsteinConst_nonneg n q
  let C_fun : ℝ → ℝ := fun R =>
    let R' := max 0 R
    (d : ℝ) * ((2 : ℝ) ^ k * D_max) *
      (∑ ℓ : Fin d, moserDerivConst n k (partialCoord ℓ F) (Cr * R')) * R'
  refine ⟨C_fun, ?_, ?_, ?_⟩
  · intro R₁ R₂ h12
    have hR12 : max 0 R₁ ≤ max 0 R₂ := max_le_max le_rfl h12
    have hsum : ∑ ℓ : Fin d, moserDerivConst n k (partialCoord ℓ F) (Cr * max 0 R₁) ≤
        ∑ ℓ : Fin d, moserDerivConst n k (partialCoord ℓ F) (Cr * max 0 R₂) :=
      Finset.sum_le_sum fun ℓ _ => moserDerivConst_mono n k (contDiff_partialCoord ℓ hF)
        (mul_le_mul_of_nonneg_left hR12 hCr0)
    have hsum_nn : 0 ≤ ∑ ℓ : Fin d, moserDerivConst n k (partialCoord ℓ F) (Cr * max 0 R₁) :=
      Finset.sum_nonneg fun ℓ _ => moserDerivConst_nonneg n k (contDiff_partialCoord ℓ hF) _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hR12 (le_max_left _ _)
      (mul_nonneg (by positivity) (hsum_nn.trans hsum))
  · intro R
    have hsum_nn : 0 ≤ ∑ ℓ : Fin d, moserDerivConst n k (partialCoord ℓ F) (Cr * max 0 R) :=
      Finset.sum_nonneg fun ℓ _ => moserDerivConst_nonneg n k (contDiff_partialCoord ℓ hF) _
    exact mul_nonneg (mul_nonneg (by positivity) hsum_nn) (le_max_left _ _)
  · intro u hu j ℓ m hm x
    have hu_le : ‖u‖ ≤ Cr * vecZygmundNorm r u := norm_lp_le_of_zygmund hr hu
    let H : EuclideanSpace ℝ (Fin n) → ℝ → ℂ := fun y θ =>
      (partialCoord ℓ F (fun i =>
        lpLowReal (j : ℤ) (u i) (eucToPi n y) + θ * lpBlockReal (j : ℤ) (u i) (eucToPi n y)) : ℂ) -
        (partialCoord ℓ F (fun i => lpLowReal (j : ℤ) (u i) (eucToPi n y)) : ℂ)
    have hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H) := by
      have hfst : ContDiff ℝ (⊤ : ℕ∞)
          (Prod.fst : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) := contDiff_fst
      have hsnd : ContDiff ℝ (⊤ : ℕ∞)
          (Prod.snd : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) := contDiff_snd
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          partialCoord ℓ F (fun i =>
            lpLowReal (j : ℤ) (u i) (eucToPi n p.1) +
              p.2 * lpBlockReal (j : ℤ) (u i) (eucToPi n p.1))) :=
        (contDiff_partialCoord ℓ hF).comp (contDiff_pi.mpr fun i =>
          ((Complex.reCLM.contDiff.comp
            (contDiff_smoothToEuc (lpLowSmooth (j : ℤ) (realLpToDist (u i))))).comp hfst).add
          (hsnd.mul ((Complex.reCLM.contDiff.comp
            (contDiff_smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i))))).comp hfst)))
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          partialCoord ℓ F (fun i => lpLowReal (j : ℤ) (u i) (eucToPi n p.1))) :=
        (contDiff_partialCoord ℓ hF).comp (contDiff_pi.mpr fun i =>
          (Complex.reCLM.contDiff.comp
            (contDiff_smoothToEuc (lpLowSmooth (j : ℤ) (realLpToDist (u i))))).comp hfst)
      exact (Complex.ofRealCLM.contDiff.comp h1).sub (Complex.ofRealCLM.contDiff.comp h2)
    have heq : smoothToEuc (paraG1 F hF u j ℓ) =
        fun y => ∫ θ in Set.Ioc (0 : ℝ) 1, H y θ := by
      ext y
      change (∫ θ in Set.Ioc (0 : ℝ) 1,
        (partialCoord ℓ F (fun i =>
          lpLowReal (j : ℤ) (u i) (eucToPi n y) +
            θ * lpBlockReal (j : ℤ) (u i) (eucToPi n y)) : ℂ)) -
        (partialCoord ℓ F (fun i => lpLowReal (j : ℤ) (u i) (eucToPi n y)) : ℂ) =
        ∫ θ in Set.Ioc (0 : ℝ) 1, H y θ
      have hint1 : IntegrableOn (fun θ : ℝ => (partialCoord ℓ F (fun i =>
          lpLowReal (j : ℤ) (u i) (eucToPi n y) +
            θ * lpBlockReal (j : ℤ) (u i) (eucToPi n y)) : ℂ)) (Set.Ioc 0 1) volume :=
        ((Complex.continuous_ofReal.comp ((contDiff_partialCoord ℓ hF).continuous.comp
          (continuous_pi fun i => continuous_const.add
            (continuous_id'.smul continuous_const)))).continuousOn.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have hint2 : IntegrableOn (fun _ : ℝ =>
          (partialCoord ℓ F (fun i => lpLowReal (j : ℤ) (u i) (eucToPi n y)) : ℂ))
          (Set.Ioc 0 1) volume :=
        integrableOn_const (by simp)
      have hconst : (partialCoord ℓ F (fun i => lpLowReal (j : ℤ) (u i) (eucToPi n y)) : ℂ) =
          ∫ _ in Set.Ioc (0 : ℝ) 1,
            (partialCoord ℓ F (fun i => lpLowReal (j : ℤ) (u i) (eucToPi n y)) : ℂ) := by
        simp
      conv_lhs => rhs; rw [hconst]
      rw [← integral_sub hint1 hint2]
    rw [heq]
    refine norm_iteratedFDeriv_integral_Ioc_le_const hH m x fun θ hθ => ?_
    let G_inner : Fin d → EuclideanSpace ℝ (Fin n) → ℂ := fun i y =>
      ∫ τ in Set.Ioc (0 : ℝ) 1,
        (partialCoord i (partialCoord ℓ F) (fun r' =>
          lpLowReal (j : ℤ) (u r') (eucToPi n y) +
            (τ * θ) * lpBlockReal (j : ℤ) (u r') (eucToPi n y)) : ℂ)
    have hHθ_eq : (fun y => H y θ) =
        ∑ i : Fin d, fun y => G_inner i y *
          ((θ : ℂ) * smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i))) y) := by
      ext y
      rw [Finset.sum_apply]
      have ha : (fun i => lpLowReal (j : ℤ) (u i) (eucToPi n y) +
          θ * lpBlockReal (j : ℤ) (u i) (eucToPi n y)) =
          (fun i => lpLowReal (j : ℤ) (u i) (eucToPi n y)) +
            fun i => θ * lpBlockReal (j : ℤ) (u i) (eucToPi n y) := rfl
      dsimp only [H]
      rw [ha, ← Complex.ofReal_sub, ftc_vec_sub (contDiff_partialCoord ℓ hF), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_mul, ofReal_lpBlockReal]
      congr 1
      have hcont_τ : Continuous fun τ : ℝ => partialCoord i (partialCoord ℓ F) (fun r' =>
          lpLowReal (j : ℤ) (u r') (eucToPi n y) +
            (τ * θ) * lpBlockReal (j : ℤ) (u r') (eucToPi n y)) :=
        (contDiff_partialCoord i (contDiff_partialCoord ℓ hF)).continuous.comp
          (continuous_pi fun r' => continuous_const.add
            ((continuous_id'.mul continuous_const).smul continuous_const))
      have hint : IntegrableOn (fun τ : ℝ => partialCoord i (partialCoord ℓ F) (fun r' =>
          lpLowReal (j : ℤ) (u r') (eucToPi n y) +
            (τ * θ) * lpBlockReal (j : ℤ) (u r') (eucToPi n y))) (Set.Ioc 0 1) volume :=
        (hcont_τ.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hfun : (fun τ : ℝ => partialCoord i (partialCoord ℓ F)
          ((fun r' => lpLowReal (j : ℤ) (u r') (eucToPi n y)) +
            τ • fun r' => θ * lpBlockReal (j : ℤ) (u r') (eucToPi n y))) =
          fun τ : ℝ => partialCoord i (partialCoord ℓ F) (fun r' =>
            lpLowReal (j : ℤ) (u r') (eucToPi n y) +
              (τ * θ) * lpBlockReal (j : ℤ) (u r') (eucToPi n y)) :=
        funext fun τ => congrArg (partialCoord i (partialCoord ℓ F)) (funext fun r' => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      rw [hfun]
      exact (Complex.ofRealCLM.integral_comp_comm hint).symm
    have hK_cd : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun
        (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ) =>
        (partialCoord i (partialCoord ℓ F) (fun r' =>
          lpLowReal (j : ℤ) (u r') (eucToPi n y) +
            (τ * θ) * lpBlockReal (j : ℤ) (u r') (eucToPi n y)) : ℂ)) := fun i => by
      have hfst : ContDiff ℝ (⊤ : ℕ∞)
          (Prod.fst : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) := contDiff_fst
      have hsnd : ContDiff ℝ (⊤ : ℕ∞)
          (Prod.snd : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) := contDiff_snd
      exact Complex.ofRealCLM.contDiff.comp
        ((contDiff_partialCoord i (contDiff_partialCoord ℓ hF)).comp (contDiff_pi.mpr fun r' =>
          ((Complex.reCLM.contDiff.comp
            (contDiff_smoothToEuc (lpLowSmooth (j : ℤ) (realLpToDist (u r'))))).comp hfst).add
          ((hsnd.mul contDiff_const).mul ((Complex.reCLM.contDiff.comp
            (contDiff_smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u r'))))).comp hfst))))
    have hG_cd : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (G_inner i) := fun i =>
      contDiff_infty_integral_Ioc (hK_cd i)
    have hterm_cd : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun y => G_inner i y *
        ((θ : ℂ) * smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i))) y)) := fun i =>
      (hG_cd i).mul (contDiff_const.mul (contDiff_smoothToEuc _))
    rw [hHθ_eq, iteratedFDeriv_finset_sum _ m _ (fun i _ => hterm_cd i) x]
    refine (norm_sum_le _ _).trans ?_
    set R := vecZygmundNorm r u
    have hR_nn : 0 ≤ R := vecZygmundNorm_nonneg r u
    have hM_mono : moserDerivConst n k (partialCoord ℓ F) ‖u‖ ≤
        ∑ ℓ' : Fin d, moserDerivConst n k (partialCoord ℓ' F) (Cr * max 0 R) := by
      rw [max_eq_right hR_nn]
      exact (moserDerivConst_mono n k (contDiff_partialCoord ℓ hF) hu_le).trans
        (Finset.single_le_sum (fun ℓ' _ =>
          moserDerivConst_nonneg n k (contDiff_partialCoord ℓ' hF) _) (Finset.mem_univ ℓ))
    have hterm_bd : ∀ i : Fin d,
        ‖iteratedFDeriv ℝ m (fun y => G_inner i y *
            ((θ : ℂ) * smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i))) y)) x‖ ≤
          ((2 : ℝ) ^ k * D_max) *
            (∑ ℓ' : Fin d, moserDerivConst n k (partialCoord ℓ' F) (Cr * max 0 R)) *
            max 0 R * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m := by
      intro i
      have hleib := norm_iteratedFDeriv_mul_le_leibniz (hG_cd i)
        ((contDiff_const (c := (θ : ℂ))).mul
          (contDiff_smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i)))))
        x (k := m) (by simp)
      refine hleib.trans ?_
      have hq_bd : ∀ q ∈ Finset.range (m + 1),
          (m.choose q : ℝ) * ‖iteratedFDeriv ℝ q (G_inner i) x‖ *
            ‖iteratedFDeriv ℝ (m - q)
              (fun y => (θ : ℂ) * smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i))) y) x‖ ≤
            (m.choose q : ℝ) *
              (D_max * moserDerivConst n k (partialCoord ℓ F) ‖u‖ * R *
                (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m) := fun q hq => by
        have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hG_q : ‖iteratedFDeriv ℝ q (G_inner i) x‖ ≤
            moserDerivConst n k (partialCoord ℓ F) ‖u‖ * ((2 : ℝ) ^ (j : ℤ)) ^ q :=
          norm_iteratedFDeriv_integral_Ioc_le_const (hK_cd i) q x fun τ hτ =>
            norm_iteratedFDeriv_comp_combo_le (contDiff_partialCoord ℓ hF) u j i (hqm.trans hm)
              ⟨mul_nonneg hτ.1 hθ.1,
                (mul_le_mul hτ.2 hθ.2 hθ.1 zero_le_one).trans_eq (mul_one 1)⟩ x
        have hsm_q : ‖iteratedFDeriv ℝ (m - q)
              (fun y => (θ : ℂ) * smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i))) y) x‖ ≤
            D_max * ((2 : ℝ) ^ (j : ℤ)) ^ (m - q) * ((2 : ℝ) ^ (-(j : ℝ) * r) * R) := by
          have hcd_q : ContDiff ℝ (m - q)
              (smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i)))) :=
            (contDiff_smoothToEuc _).of_le (by simp : ((m - q : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
          have hsm := norm_iteratedFDeriv_smul_real_le θ hcd_q x
          rw [abs_of_nonneg hθ.1] at hsm
          have hsm' : ‖iteratedFDeriv ℝ (m - q)
              (fun y => (θ : ℂ) * smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i))) y) x‖ ≤
              ‖iteratedFDeriv ℝ (m - q)
                (smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i)))) x‖ :=
            (show ‖iteratedFDeriv ℝ (m - q)
              ((θ : ℂ) • smoothToEuc (lpBlockSmooth (j : ℤ) (realLpToDist (u i)))) x‖ ≤ _ from
                hsm.trans (mul_le_of_le_one_left (norm_nonneg _) hθ.2))
          have hbern := norm_iteratedFDeriv_lpBlock_le (m - q) (by omega : (-1 : ℤ) ≤ j)
            (realLpToDist (u i)) x
          have hzyg := norm_lpBlockSmooth_onTorus_le_of_zygmund hu i (by omega : (-1 : ℤ) ≤ j)
          have hDle : dyadicBernsteinConst n (m - q) ≤ D_max :=
            Finset.single_le_sum (fun p _ => dyadicBernsteinConst_nonneg n p)
              (Finset.mem_range.mpr (by omega))
          exact hsm'.trans (hbern.trans (mul_le_mul (mul_le_mul_of_nonneg_right hDle
            (by positivity)) hzyg (norm_nonneg _) (by positivity)))
        have hpow : ((2 : ℝ) ^ (j : ℤ)) ^ q * ((2 : ℝ) ^ (j : ℤ)) ^ (m - q) =
            ((2 : ℝ) ^ (j : ℤ)) ^ m := by rw [← pow_add, Nat.add_sub_of_le hqm]
        calc (m.choose q : ℝ) * ‖iteratedFDeriv ℝ q (G_inner i) x‖ *
              ‖iteratedFDeriv ℝ (m - q) _ x‖
            ≤ (m.choose q : ℝ) *
                (moserDerivConst n k (partialCoord ℓ F) ‖u‖ * ((2 : ℝ) ^ (j : ℤ)) ^ q) *
                (D_max * ((2 : ℝ) ^ (j : ℤ)) ^ (m - q) * ((2 : ℝ) ^ (-(j : ℝ) * r) * R)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hG_q (Nat.cast_nonneg _)) hsm_q
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (moserDerivConst_nonneg n k (contDiff_partialCoord ℓ hF) _)
                    (by positivity)))
          _ = (m.choose q : ℝ) * (D_max * moserDerivConst n k (partialCoord ℓ F) ‖u‖ * R *
                (2 : ℝ) ^ (-(j : ℝ) * r) *
                (((2 : ℝ) ^ (j : ℤ)) ^ q * ((2 : ℝ) ^ (j : ℤ)) ^ (m - q))) := by ring
          _ = _ := by rw [hpow]
      refine (Finset.sum_le_sum hq_bd).trans ?_
      rw [← Finset.sum_mul]
      have hsum_ch : (∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ)) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [hsum_ch, max_eq_right hR_nn]
      have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hm
      have hM' : moserDerivConst n k (partialCoord ℓ F) ‖u‖ ≤
          ∑ ℓ' : Fin d, moserDerivConst n k (partialCoord ℓ' F) (Cr * R) := by
        rwa [max_eq_right hR_nn] at hM_mono
      calc (2 : ℝ) ^ m * (D_max * moserDerivConst n k (partialCoord ℓ F) ‖u‖ * R *
              (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m)
          ≤ (2 : ℝ) ^ k * (D_max *
              (∑ ℓ' : Fin d, moserDerivConst n k (partialCoord ℓ' F) (Cr * R)) * R *
              (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m) :=
            mul_le_mul h2m (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM' hD0) hR_nn)
              (by positivity)) (by positivity))
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD0
                (moserDerivConst_nonneg n k (contDiff_partialCoord ℓ hF) _)) hR_nn)
                (by positivity)) (by positivity)) (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun i _ => hterm_bd i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [C_fun]; ring

/-- Uniform `C^k` derivative bound on `g^{(2)}_{j,ℓ}` (`j ≥ 2`, all `r > 0`, no log loss). -/
theorem exists_paraG2_deriv_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ → ℝ, Monotone C ∧ (∀ R, 0 ≤ C R) ∧
      ∀ (u : Fin d → Lp ℝ ∞ (torusMeasure n)),
        (∀ i : Fin d, MemBesov r ∞ ∞ (realLpToDist (u i))) →
        ∀ {j : ℕ}, 2 ≤ j → ∀ (ℓ : Fin d) {m : ℕ}, m ≤ k → ∀ x : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ m (smoothToEuc (paraG2 F hF u j ℓ)) x‖ ≤
            C (vecZygmundNorm r u) * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m := by
  let M : ℕ := max k (Nat.floor r + 1) + 1
  have hM1 : 1 ≤ M := by omega
  have hkM : k < M := by omega
  have hMr : r < (M : ℝ) := by
    have hfl := Nat.lt_floor_add_one r
    have hle : (Nat.floor r + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : Nat.floor r + 1 ≤ M)
    linarith
  obtain ⟨Crev, hCrev_pos, hCrev⟩ := exists_bernstein_lpBlock_reverse n M
  have hden_r : 0 < 1 - (2 : ℝ) ^ (-r) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))
  set Cr : ℝ := (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹
  have hCr0 : 0 ≤ Cr := by positivity
  set D_M : ℝ := ∑ q ∈ Finset.range (M + 1), dyadicBernsteinConst n q
  have hDM0 : 0 ≤ D_M := Finset.sum_nonneg fun q _ => dyadicBernsteinConst_nonneg n q
  set B_gen_c : ℝ := D_M * (2 : ℝ) ^ r
  have hB_gen_c0 : 0 ≤ B_gen_c := by positivity
  have hden_Mr : 0 < 1 - (2 : ℝ) ^ (-((M : ℝ) - r)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (sub_pos.mpr hMr)))
  set B_str_c : ℝ := dyadicBernsteinConst n M * (1 - (2 : ℝ) ^ (-((M : ℝ) - r)))⁻¹
  have hB_str_c0 : 0 ≤ B_str_c :=
    mul_nonneg (dyadicBernsteinConst_nonneg n M) (inv_nonneg.mpr hden_Mr.le)
  set σ : ℝ := min (1 : ℝ) (min r ((M : ℝ) - r))
  have hσ_pos : 0 < σ := lt_min zero_lt_one (lt_min hr (sub_pos.mpr hMr))
  set K_poly : ℝ := (2 / min 1 ((2 : ℝ) ^ (σ / (M : ℝ)) - 1)) ^ M
  have hK_poly0 : 0 ≤ K_poly := le_trans (by positivity) (poly_mul_two_rpow_neg_le hM1 hσ_pos 0)
  set D_k : ℝ := ∑ q ∈ Finset.range (k + 1), dyadicBernsteinConst n q
  have hDk0 : 0 ≤ D_k := Finset.sum_nonneg fun q _ => dyadicBernsteinConst_nonneg n q
  set K_geom : ℝ := (2 : ℝ) ^ (2 * M) * 2
  set K_tot : ℝ := D_k * Crev * K_geom * (Fintype.card (OrderedFinpartition M) : ℝ)
  have hKtot0 : 0 ≤ K_tot := by positivity
  let C_fun : ℝ → ℝ := fun R =>
    let R' := max 0 R
    let R0 := lpUniformConst n * Cr * R'
    let MF := ∑ ℓ : Fin d, closedBallDerivBound (partialCoord ℓ F) M R0
    let A := max (max 1 (B_str_c * R')) ((max 1 (B_gen_c * R')) ^ M * K_poly)
    K_tot * MF * A
  refine ⟨C_fun, ?_, ?_, ?_⟩
  · intro R₁ R₂ h12
    have hR12 : max 0 R₁ ≤ max 0 R₂ := max_le_max le_rfl h12
    have hR0_12 : lpUniformConst n * Cr * max 0 R₁ ≤ lpUniformConst n * Cr * max 0 R₂ :=
      mul_le_mul_of_nonneg_left hR12 (mul_nonneg (lpUniformConst_nonneg n) hCr0)
    have hR0_nn : 0 ≤ lpUniformConst n * Cr * max 0 R₁ :=
      mul_nonneg (mul_nonneg (lpUniformConst_nonneg n) hCr0) (le_max_left _ _)
    have hMF12 : ∑ ℓ : Fin d, closedBallDerivBound (partialCoord ℓ F) M
          (lpUniformConst n * Cr * max 0 R₁) ≤
        ∑ ℓ : Fin d, closedBallDerivBound (partialCoord ℓ F) M
          (lpUniformConst n * Cr * max 0 R₂) :=
      Finset.sum_le_sum fun ℓ _ => closedBallDerivBound_mono
        ((contDiff_partialCoord ℓ hF).of_le (by simp)) hR0_nn hR0_12
    have hMF_nn : 0 ≤ ∑ ℓ : Fin d, closedBallDerivBound (partialCoord ℓ F) M
        (lpUniformConst n * Cr * max 0 R₁) :=
      Finset.sum_nonneg fun ℓ _ =>
        closedBallDerivBound_nonneg hR0_nn ((contDiff_partialCoord ℓ hF).of_le (by simp))
    have hA12 : max (max 1 (B_str_c * max 0 R₁)) ((max 1 (B_gen_c * max 0 R₁)) ^ M * K_poly) ≤
        max (max 1 (B_str_c * max 0 R₂)) ((max 1 (B_gen_c * max 0 R₂)) ^ M * K_poly) :=
      max_le_max (max_le_max le_rfl (mul_le_mul_of_nonneg_left hR12 hB_str_c0))
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
            (max_le_max le_rfl (mul_le_mul_of_nonneg_left hR12 hB_gen_c0)) M) hK_poly0)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hMF12 hKtot0) hA12
      (le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _)))
      (mul_nonneg hKtot0 (hMF_nn.trans hMF12))
  · intro R
    have hR0_nn : 0 ≤ lpUniformConst n * Cr * max 0 R :=
      mul_nonneg (mul_nonneg (lpUniformConst_nonneg n) hCr0) (le_max_left _ _)
    have hMF_nn : 0 ≤ ∑ ℓ : Fin d, closedBallDerivBound (partialCoord ℓ F) M
        (lpUniformConst n * Cr * max 0 R) :=
      Finset.sum_nonneg fun ℓ _ =>
        closedBallDerivBound_nonneg hR0_nn ((contDiff_partialCoord ℓ hF).of_le (by simp))
    exact mul_nonneg (mul_nonneg hKtot0 hMF_nn)
      (le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _)))
  · intro u hu j hj2 ℓ m hm x
    set R := vecZygmundNorm r u
    have hR_nn : 0 ≤ R := vecZygmundNorm_nonneg r u
    have hR_max : max 0 R = R := max_eq_right hR_nn
    set R0 : ℝ := lpUniformConst n * Cr * R
    have hR0_nn : 0 ≤ R0 := mul_nonneg (mul_nonneg (lpUniformConst_nonneg n) hCr0) hR_nn
    set φ : SmoothPeriodic n := smoothCompLow (partialCoord ℓ F) (contDiff_partialCoord ℓ hF) u j
    set MF : ℝ := ∑ ℓ' : Fin d, closedBallDerivBound (partialCoord ℓ' F) M R0
    set A : ℝ := max (max 1 (B_str_c * R)) ((max 1 (B_gen_c * R)) ^ M * K_poly)
    set C_M : ℝ := (Fintype.card (OrderedFinpartition M) : ℝ) * MF * A
    have hMF_nn : 0 ≤ MF := Finset.sum_nonneg fun ℓ' _ =>
      closedBallDerivBound_nonneg hR0_nn ((contDiff_partialCoord ℓ' hF).of_le (by simp))
    have hA_nn : 0 ≤ A := le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))
    have hCM_nn : 0 ≤ C_M := by positivity
    -- Step A: `‖D^M φ‖_{L^∞} ≤ C_M * 2^{j (M - r)}` via sharp 3-case Faà di Bruno.
    have hphi_M : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ M (smoothToEuc φ) y‖ ≤ C_M * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) := by
      intro y
      let v : Fin d → SmoothPeriodic n := fun i => lpLowSmooth (j : ℤ) (realLpToDist (u i))
      let w : EuclideanSpace ℝ (Fin n) → (Fin d → ℝ) := fun z i => (smoothToEuc (v i) z).re
      have hphi_eq : smoothToEuc φ = Complex.ofRealCLM ∘ ((partialCoord ℓ F) ∘ w) := rfl
      have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w :=
        contDiff_pi.mpr fun i => Complex.reCLM.contDiff.comp (contDiff_smoothToEuc (v i))
      have hcomp_M : ContDiff ℝ M ((partialCoord ℓ F) ∘ w) :=
        ((contDiff_partialCoord ℓ hF).comp hw_cd).of_le (by simp : (M : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
      rw [hphi_eq]
      refine (norm_iteratedFDeriv_ofReal_comp_le hcomp_M y).trans ?_
      have hw_R0 : ‖w y‖ ≤ R0 := by
        rw [pi_norm_le_iff_of_nonneg hR0_nn]
        intro i
        have h1 : ‖w y i‖ ≤ lpUniformConst n * ‖u‖ := by
          change ‖lpLowReal (j : ℤ) (u i) (eucToPi n y)‖ ≤ _
          rw [← Complex.norm_real, ofReal_lpLowReal]
          exact (norm_lpLowSmooth_le (j : ℤ) (u i) _).trans
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (lpUniformConst_nonneg n))
        exact h1.trans (by
          calc lpUniformConst n * ‖u‖ ≤ lpUniformConst n * (Cr * R) :=
                mul_le_mul_of_nonneg_left (norm_lp_le_of_zygmund hr hu) (lpUniformConst_nonneg n)
            _ = R0 := by ring)
      have hw_gen : ∀ q, 1 ≤ q → q ≤ M →
          ‖iteratedFDeriv ℝ q w y‖ ≤
            (B_gen_c * R) * ((j : ℝ) + 2) * (2 : ℝ) ^ ((j : ℝ) * max 0 ((q : ℝ) - r)) :=
        fun q _ hqM => by
          refine norm_iteratedFDeriv_real_vec_le q v y (by positivity) fun i => ?_
          have hDq : dyadicBernsteinConst n q ≤ D_M :=
            Finset.single_le_sum (fun p _ => dyadicBernsteinConst_nonneg n p)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hqM))
          exact (norm_iteratedFDeriv_lpLow_zygmund_le hr hu i j q y).trans (by
            calc dyadicBernsteinConst n q * (2 : ℝ) ^ r * R * ((j : ℝ) + 2) *
                  (2 : ℝ) ^ ((j : ℝ) * max 0 ((q : ℝ) - r))
                ≤ D_M * (2 : ℝ) ^ r * R * ((j : ℝ) + 2) *
                  (2 : ℝ) ^ ((j : ℝ) * max 0 ((q : ℝ) - r)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDq (by positivity))
                      hR_nn) (by positivity)) (by positivity)
              _ = _ := by dsimp only [B_gen_c])
      have hw_str : ‖iteratedFDeriv ℝ M w y‖ ≤
          (B_str_c * R) * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) :=
        norm_iteratedFDeriv_real_vec_le M v y (by positivity) fun i =>
          norm_iteratedFDeriv_lpLow_zygmund_strict_le hu i j hMr y
      have hfaa := faaDiBruno_strict_regularity_gain_le hM1
        ((contDiff_partialCoord ℓ hF).of_le (by simp)) (hw_cd.of_le (by simp))
        hr hMr hR0_nn hw_R0 j hw_gen hw_str
      refine hfaa.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hcb_le : closedBallDerivBound (partialCoord ℓ F) M R0 ≤ MF :=
        Finset.single_le_sum (fun ℓ' _ =>
          closedBallDerivBound_nonneg hR0_nn ((contDiff_partialCoord ℓ' hF).of_le (by simp)))
          (Finset.mem_univ ℓ)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcb_le (Nat.cast_nonneg _)) hA_nn
    -- Step B: Order-`M` reverse Bernstein on `Δ_q φ` for all `q ≥ 0`.
    have hblock_q : ∀ q : ℕ,
        ‖(lpBlockSmooth (q : ℤ) (smoothToDist n φ)).onTorus‖ ≤
          Crev * C_M * ((2 : ℝ) ^ (-(q : ℤ))) ^ M * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) := by
      intro q
      have hrev := hCrev (p := ∞) (Int.natCast_nonneg q) φ
      have hsup : ((multiIndexSphere n M).sup fun α =>
            eLpNorm (SmoothPeriodic.multiDeriv α φ).onTorus ∞ (torusMeasure n)) ≤
          ENNReal.ofReal (C_M * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r))) := by
        refine Finset.sup_le fun α hα => ?_
        have hαM : LittlewoodPaley.multiIndexAbs α = M := mem_multiIndexSphere_iff.mp hα
        have hne : eLpNorm (SmoothPeriodic.multiDeriv α φ).onTorus ∞ (torusMeasure n) ≠ ∞ :=
          ((SmoothPeriodic.multiDeriv α φ).onTorus.continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
        rw [← ENNReal.ofReal_toReal hne, ← norm_onTorus_eq_eLpNorm_top]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro t
        obtain ⟨z, rfl⟩ := torusMk_surjective n t
        rw [SmoothPeriodic.onTorus_torusMk]
        have hmd := norm_multiDeriv_le_iteratedFDeriv α φ z
        rw [hαM] at hmd
        exact hmd.trans (hphi_M (WithLp.toLp 2 z))
      have hcomb := hrev.trans (mul_le_mul_right hsup _)
      rw [← ENNReal.ofReal_mul (by positivity)] at hcomb
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
      change (eLpNorm (lpBlockSmooth (q : ℤ) (smoothToDist n φ)).onTorus ∞
        (torusMeasure n)).toReal ≤ _ at htr
      rw [← norm_onTorus_eq_eLpNorm_top, ENNReal.toReal_ofReal (by positivity)] at htr
      exact htr.trans_eq (by ring)
    -- Step C: Bound `‖D^m (φ - S_{j-2} φ) x‖` via `norm_iteratedFDeriv_smoothToEuc_le` + tail sum.
    refine (norm_iteratedFDeriv_smoothToEuc_le m (paraG2 F hF u j ℓ) x).trans ?_
    have hlow_comm : ∀ α : MultiIndex n,
        SmoothPeriodic.multiDeriv α (paraG2 F hF u j ℓ) =
          SmoothPeriodic.multiDeriv α φ -
            lpLowSmooth (((j - 2 : ℕ) : ℤ)) (smoothToDist n (SmoothPeriodic.multiDeriv α φ)) := by
      intro α
      unfold paraG2
      rw [map_sub, show ((j : ℤ) - 2) = ((j - 2 : ℕ) : ℤ) by omega]
      congr 1
      apply (smoothFourierEquiv n).injective; ext ξ
      change (SmoothPeriodic.multiDeriv α _).fourierCoeff ξ = (lpLowSmooth _ _).fourierCoeff ξ
      rw [SmoothPeriodic.fourierCoeff_multiDeriv, fourierCoeff_lpLowSmooth,
        fourierCoeff_lpLowSmooth, fourierCoeff_smoothToDist, fourierCoeff_smoothToDist,
        SmoothPeriodic.fourierCoeff_multiDeriv]
      ring
    have hα_bd : ∀ σ' : Fin m → Fin n,
        ‖SmoothPeriodic.multiDeriv (multiIndexOfFun σ') (paraG2 F hF u j ℓ) (eucToPi n x)‖ ≤
          bernsteinDerivConst n (multiIndexOfFun σ') * (8 / 3 : ℝ) ^ m *
            Crev * K_geom * C_M * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m := by
      intro σ'
      set α := multiIndexOfFun σ'
      have hαm : LittlewoodPaley.multiIndexAbs α = m := multiIndexAbs_ofFun σ'
      have hpt : ‖SmoothPeriodic.multiDeriv α (paraG2 F hF u j ℓ) (eucToPi n x)‖ ≤
          ‖(SmoothPeriodic.multiDeriv α φ -
            lpLowSmooth (((j - 2 : ℕ) : ℤ))
              (smoothToDist n (SmoothPeriodic.multiDeriv α φ))).onTorus‖ := by
        rw [← SmoothPeriodic.onTorus_torusMk, ← hlow_comm α]
        exact ContinuousMap.norm_coe_le_norm _ _
      have htail := norm_sub_lpLowSmooth_onTorus_le (SmoothPeriodic.multiDeriv α φ) (j - 2)
      refine (hpt.trans htail).trans ?_
      have hMm_pos : (0 : ℝ) < (M : ℝ) - (m : ℝ) :=
        sub_pos.mpr (Nat.cast_lt.mpr (lt_of_le_of_lt hm hkM))
      have hmaj := (hasSum_two_rpow_neg_shift hMm_pos ((j - 2 : ℕ) : ℤ)).mul_left
        (bernsteinDerivConst n α * (8 / 3 : ℝ) ^ m * Crev * C_M *
          (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)))
      have hterm_k : ∀ q' : ℕ,
          ‖(lpBlockSmooth (((j - 2) + q' : ℕ) : ℤ)
              (smoothToDist n (SmoothPeriodic.multiDeriv α φ))).onTorus‖ ≤
            (bernsteinDerivConst n α * (8 / 3 : ℝ) ^ m * Crev * C_M *
              (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r))) *
              (2 : ℝ) ^ (-(((((j - 2 : ℕ) : ℤ) + (q' : ℤ) : ℤ) : ℝ) * ((M : ℝ) - (m : ℝ)))) := by
        intro q'
        set q : ℕ := (j - 2) + q'
        rw [← multiDeriv_lpBlockSmooth_smoothToDist α (q : ℤ) φ]
        have hbd_deriv := bernstein_lpBlock_deriv_le α (p := ∞) le_top
          (by omega : (-1 : ℤ) ≤ (q : ℤ)) (smoothToDist n φ)
        rw [hαm] at hbd_deriv
        have hfin : eLpNorm (lpBlockFun (q : ℤ) (smoothToDist n φ)) ∞ (torusMeasure n) ≠ ∞ :=
          ((lpBlockSmooth (q : ℤ) (smoothToDist n φ)).onTorus.continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
        have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hbd_deriv
        rw [← norm_onTorus_eq_eLpNorm_top, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (bernsteinDerivConst_nonneg n α)
            (by positivity)) (by positivity))] at htr
        change _ ≤ bernsteinDerivConst n α * (8 / 3 : ℝ) ^ m * ((2 : ℝ) ^ (q : ℤ)) ^ m *
          (eLpNorm (lpBlockSmooth (q : ℤ) (smoothToDist n φ)).onTorus ∞
            (torusMeasure n)).toReal at htr
        rw [← norm_onTorus_eq_eLpNorm_top] at htr
        have hnn_b : 0 ≤ bernsteinDerivConst n α * (8 / 3 : ℝ) ^ m * ((2 : ℝ) ^ (q : ℤ)) ^ m :=
          mul_nonneg (mul_nonneg (bernsteinDerivConst_nonneg n α) (by positivity)) (by positivity)
        refine (htr.trans (mul_le_mul_of_nonneg_left (hblock_q q) hnn_b)).trans_eq ?_
        have hpow : ((2 : ℝ) ^ (q : ℤ)) ^ m * ((2 : ℝ) ^ (-(q : ℤ))) ^ M =
            (2 : ℝ) ^ (-(((((j - 2 : ℕ) : ℤ) + (q' : ℤ) : ℤ) : ℝ) * ((M : ℝ) - (m : ℝ)))) := by
          rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
          congr 1; simp only [q]; push_cast; ring
        calc bernsteinDerivConst n α * (8 / 3 : ℝ) ^ m * ((2 : ℝ) ^ (q : ℤ)) ^ m *
              (Crev * C_M * ((2 : ℝ) ^ (-(q : ℤ))) ^ M * (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)))
            = (bernsteinDerivConst n α * (8 / 3 : ℝ) ^ m * Crev * C_M *
                (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r))) *
                (((2 : ℝ) ^ (q : ℤ)) ^ m * ((2 : ℝ) ^ (-(q : ℤ))) ^ M) := by ring
          _ = _ := by rw [hpow]
      have hs_lhs : Summable fun q' : ℕ =>
          ‖(lpBlockSmooth (((j - 2) + q' : ℕ) : ℤ)
            (smoothToDist n (SmoothPeriodic.multiDeriv α φ))).onTorus‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_k hmaj.summable
      refine (hs_lhs.tsum_le_tsum hterm_k hmaj.summable).trans ?_
      rw [hmaj.tsum_eq]
      have hden_Mm : (1 - (2 : ℝ) ^ (-((M : ℝ) - (m : ℝ))))⁻¹ ≤ 2 := by
        have h1 : (1 : ℝ) ≤ (M : ℝ) - (m : ℝ) := by
          have : m + 1 ≤ M := lt_of_le_of_lt hm hkM
          have hreal : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (2 : ℝ) ^ (-((M : ℝ) - (m : ℝ))) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        have hhalf : (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ) := by norm_num
        rw [hhalf] at h2
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      have hpow_comb : (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) *
          (2 : ℝ) ^ (-(((j - 2 : ℕ) : ℤ) : ℝ) * ((M : ℝ) - (m : ℝ))) ≤
          (2 : ℝ) ^ (2 * M) * ((2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m) := by
        have hj2_cast : (((j - 2 : ℕ) : ℤ) : ℝ) = (j : ℝ) - 2 := by
          exact_mod_cast (by omega : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2)
        rw [hj2_cast, ← Real.rpow_add two_pos, ← Real.rpow_intCast, ← Real.rpow_natCast,
          ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
          ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hbase_nn : 0 ≤ bernsteinDerivConst n α * (8 / 3 : ℝ) ^ m * Crev * C_M :=
        mul_nonneg (mul_nonneg (mul_nonneg (bernsteinDerivConst_nonneg n α) (by positivity))
          hCrev_pos.le) hCM_nn
      calc bernsteinDerivConst n α * (8 / 3 : ℝ) ^ m * Crev * C_M *
            (2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) *
            ((2 : ℝ) ^ (-(((j - 2 : ℕ) : ℤ) : ℝ) * ((M : ℝ) - (m : ℝ))) *
              (1 - (2 : ℝ) ^ (-((M : ℝ) - (m : ℝ))))⁻¹)
          = (bernsteinDerivConst n α * (8 / 3 : ℝ) ^ m * Crev * C_M) *
              ((2 : ℝ) ^ ((j : ℝ) * ((M : ℝ) - r)) *
                (2 : ℝ) ^ (-(((j - 2 : ℕ) : ℤ) : ℝ) * ((M : ℝ) - (m : ℝ)))) *
              (1 - (2 : ℝ) ^ (-((M : ℝ) - (m : ℝ))))⁻¹ := by ring
        _ ≤ (bernsteinDerivConst n α * (8 / 3 : ℝ) ^ m * Crev * C_M) *
              ((2 : ℝ) ^ (2 * M) * ((2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m)) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_comb hbase_nn) hden_Mm
              (inv_nonneg.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
                (neg_lt_zero.mpr hMm_pos))).le) (by positivity)
        _ = _ := by dsimp only [K_geom]; ring
    refine (Finset.sum_le_sum fun σ' _ => hα_bd σ').trans ?_
    rw [show (∑ σ' : Fin m → Fin n, bernsteinDerivConst n (multiIndexOfFun σ') * (8 / 3 : ℝ) ^ m *
        Crev * K_geom * C_M * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m) =
      dyadicBernsteinConst n m * Crev * K_geom * C_M * (2 : ℝ) ^ (-(j : ℝ) * r) *
        ((2 : ℝ) ^ (j : ℤ)) ^ m by
      unfold dyadicBernsteinConst; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul, Finset.sum_mul]]
    have hDm : dyadicBernsteinConst n m ≤ D_k :=
      Finset.single_le_sum (fun p _ => dyadicBernsteinConst_nonneg n p)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    dsimp only [C_fun]; rw [hR_max]
    calc dyadicBernsteinConst n m * Crev * K_geom * C_M * (2 : ℝ) ^ (-(j : ℝ) * r) *
            ((2 : ℝ) ^ (j : ℤ)) ^ m
        ≤ D_k * Crev * K_geom * C_M * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDm hCrev_pos.le)
              (by positivity)) hCM_nn) (by positivity)) (by positivity)
      _ = _ := by dsimp only [K_tot, C_M, MF, A, R0]; ring

/-- Uniform `C^k` derivative bound on `g^{(3)}_{j,ℓ}` (`j ≥ 2`, `r > 0`). -/
theorem exists_paraG3_deriv_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ → ℝ, Monotone C ∧ (∀ R, 0 ≤ C R) ∧
      ∀ (u : Fin d → Lp ℝ ∞ (torusMeasure n)),
        (∀ i : Fin d, MemBesov r ∞ ∞ (realLpToDist (u i))) →
        ∀ {j : ℕ}, 2 ≤ j → ∀ (ℓ : Fin d) {m : ℕ}, m ≤ k → ∀ x : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ m (smoothToEuc (paraG3 F hF u j ℓ)) x‖ ≤
            C (vecZygmundNorm r u) * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m := by
  have hden : 0 < 1 - (2 : ℝ) ^ (-r) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))
  set Cr : ℝ := (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹
  have hCr0 : 0 ≤ Cr := by positivity
  set D_k : ℝ := ∑ q ∈ Finset.range (k + 1), dyadicBernsteinConst n q
  have hDk0 : 0 ≤ D_k := Finset.sum_nonneg fun q _ => dyadicBernsteinConst_nonneg n q
  set K3 : ℝ := D_k * lpUniformConst n * (1 - (2 : ℝ) ^ (-r))⁻¹
  have hK3_nn : 0 ≤ K3 := mul_nonneg (mul_nonneg hDk0 (lpUniformConst_nonneg n))
    (inv_nonneg.mpr hden.le)
  let C_fun : ℝ → ℝ := fun R =>
    let R' := max 0 R
    let R1 := (1 + lpUniformConst n) * Cr * R'
    K3 * (∑ ℓ : Fin d, ∑ i : Fin d, closedBallDerivBound (partialCoord i (partialCoord ℓ F)) 0 R1) *
      R'
  refine ⟨C_fun, ?_, ?_, ?_⟩
  · intro R₁ R₂ h12
    have hR12 : max 0 R₁ ≤ max 0 R₂ := max_le_max le_rfl h12
    have hR1_nn : 0 ≤ (1 + lpUniformConst n) * Cr * max 0 R₁ :=
      mul_nonneg (mul_nonneg (by linarith [lpUniformConst_nonneg n]) hCr0) (le_max_left _ _)
    have hR1_le : (1 + lpUniformConst n) * Cr * max 0 R₁ ≤
        (1 + lpUniformConst n) * Cr * max 0 R₂ :=
      mul_le_mul_of_nonneg_left hR12 (mul_nonneg (by linarith [lpUniformConst_nonneg n]) hCr0)
    have hsum : (∑ ℓ : Fin d, ∑ i : Fin d, closedBallDerivBound (partialCoord i (partialCoord ℓ F))
          0 ((1 + lpUniformConst n) * Cr * max 0 R₁)) ≤
        ∑ ℓ : Fin d, ∑ i : Fin d, closedBallDerivBound (partialCoord i (partialCoord ℓ F))
          0 ((1 + lpUniformConst n) * Cr * max 0 R₂) :=
      Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun i _ =>
        closedBallDerivBound_mono ((contDiff_partialCoord i (contDiff_partialCoord ℓ hF)).of_le
          (by simp)) hR1_nn hR1_le
    have hsum_nn : 0 ≤ ∑ ℓ : Fin d, ∑ i : Fin d,
        closedBallDerivBound (partialCoord i (partialCoord ℓ F)) 0
          ((1 + lpUniformConst n) * Cr * max 0 R₁) :=
      Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i _ =>
        closedBallDerivBound_nonneg hR1_nn
          ((contDiff_partialCoord i (contDiff_partialCoord ℓ hF)).of_le (by simp))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsum hK3_nn) hR12 (le_max_left _ _)
      (mul_nonneg hK3_nn (hsum_nn.trans hsum))
  · intro R
    have hR1_nn : 0 ≤ (1 + lpUniformConst n) * Cr * max 0 R :=
      mul_nonneg (mul_nonneg (by linarith [lpUniformConst_nonneg n]) hCr0) (le_max_left _ _)
    have hsum_nn : 0 ≤ ∑ ℓ : Fin d, ∑ i : Fin d,
        closedBallDerivBound (partialCoord i (partialCoord ℓ F)) 0
          ((1 + lpUniformConst n) * Cr * max 0 R) :=
      Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i _ =>
        closedBallDerivBound_nonneg hR1_nn
          ((contDiff_partialCoord i (contDiff_partialCoord ℓ hF)).of_le (by simp))
    exact mul_nonneg (mul_nonneg hK3_nn hsum_nn) (le_max_left _ _)
  · intro u hu j hj2 ℓ m hm x
    set R := vecZygmundNorm r u
    have hR_nn : 0 ≤ R := vecZygmundNorm_nonneg r u
    have hR_max : max 0 R = R := max_eq_right hR_nn
    set R1 : ℝ := (1 + lpUniformConst n) * Cr * R
    have hR1_nn : 0 ≤ R1 :=
      mul_nonneg (mul_nonneg (by linarith [lpUniformConst_nonneg n]) hCr0) hR_nn
    set φ : SmoothPeriodic n := smoothCompLow (partialCoord ℓ F) (contDiff_partialCoord ℓ hF) u j
    set diffLp : Lp ℂ ∞ (torusMeasure n) :=
      continuousToLp n ∞ φ.onTorus -
        compLp (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u
    have hdist_eq : smoothToDist n φ -
        compDist (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u =
        lpToDist n ∞ diffLp := by
      unfold diffLp compDist
      rw [map_sub, ← lpToDist_comp_smoothToLp n ∞ φ]; rfl
    have hbern := norm_iteratedFDeriv_lpLow_le m (by omega : (0 : ℤ) ≤ (j : ℤ) - 2)
      (smoothToDist n φ - compDist (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u) x
    have hpow_le : ((2 : ℝ) ^ ((j : ℤ) - 2)) ^ m ≤ ((2 : ℝ) ^ (j : ℤ)) ^ m :=
      pow_le_pow_left₀ (by positivity) (zpow_le_zpow_right₀ one_le_two (by omega)) m
    have hon_le : ‖(paraG3 F hF u j ℓ).onTorus‖ ≤ lpUniformConst n * ‖diffLp‖ := by
      unfold paraG3
      rw [hdist_eq]
      have h := eLpNorm_lpLow_le (p := ∞) ((j : ℤ) - 2) diffLp
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top diffLp).ne) h
      rw [← norm_onTorus_eq_eLpNorm_top, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (lpUniformConst_nonneg n), ← Lp.norm_def] at htr
      exact htr
    -- Bound `‖diffLp‖` via FTC on `∂_ℓ F` and `ae_norm_sub_lpLow_le_of_zygmund`.
    set M2 : ℝ := ∑ i : Fin d, closedBallDerivBound (partialCoord i (partialCoord ℓ F)) 0 R1
    have hM2_nn : 0 ≤ M2 := Finset.sum_nonneg fun i _ =>
      closedBallDerivBound_nonneg hR1_nn
        ((contDiff_partialCoord i (contDiff_partialCoord ℓ hF)).of_le (by simp))
    have hdiff_le : ‖diffLp‖ ≤ M2 * (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * r) * R := by
      rw [Lp.norm_def]
      have htop : eLpNorm (diffLp : Torus n → ℂ) ∞ (torusMeasure n) ≤
          ENNReal.ofReal (M2 * (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * r) * R) := by
        rw [eLpNorm_exponent_top]
        · refine essSup_le_of_ae_le _ ?_
          filter_upwards [Lp.coeFn_sub (continuousToLp n ∞ φ.onTorus)
              (compLp (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u),
            continuousToLp_coeFn (p := ∞) φ.onTorus,
            MemLp.coeFn_toLp (memLp_compFun (contDiff_partialCoord ℓ hF).continuous u),
            ae_norm_vec_le u, ae_norm_sub_lpLow_le_of_zygmund hr hu j]
            with t hsub hcont hcomp hu_bd happrox
          rw [hsub, Pi.sub_apply, hcont,
            show (compLp (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u :
              Torus n → ℂ) t = compFun (partialCoord ℓ F) u t from hcomp, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          change ‖φ.onTorus t - (partialCoord ℓ F (fun i => (u i : Torus n → ℝ) t) : ℂ)‖ ≤ _
          obtain ⟨y, rfl⟩ := torusMk_surjective n t
          rw [SmoothPeriodic.onTorus_torusMk]
          change ‖(partialCoord ℓ F (fun i => lpLowReal (j : ℤ) (u i) y) : ℂ) -
            (partialCoord ℓ F (fun i => (u i : Torus n → ℝ) (torusMk y)) : ℂ)‖ ≤ _
          rw [← Complex.ofReal_sub, Complex.norm_real]
          set a_v : Fin d → ℝ := fun i => (u i : Torus n → ℝ) (torusMk y)
          set b_v : Fin d → ℝ := fun i =>
            lpLowReal (j : ℤ) (u i) y - (u i : Torus n → ℝ) (torusMk y)
          have hab : (fun i => lpLowReal (j : ℤ) (u i) y) = a_v + b_v := by
            ext i; simp [a_v, b_v]
          rw [hab, ftc_vec_sub (contDiff_partialCoord ℓ hF)]
          refine (norm_sum_le _ _).trans ?_
          have hseg : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ‖a_v + θ • b_v‖ ≤ R1 := fun θ hθ => by
            rw [pi_norm_le_iff_of_nonneg hR1_nn]
            intro i
            have hconv : (a_v + θ • b_v) i =
                (1 - θ) * a_v i + θ * lpLowReal (j : ℤ) (u i) y := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a_v, b_v]; ring
            rw [hconv]
            have ha_le : ‖a_v i‖ ≤ Cr * R :=
              ((norm_le_pi_norm a_v i).trans hu_bd).trans (norm_lp_le_of_zygmund hr hu)
            have hS_le : ‖lpLowReal (j : ℤ) (u i) y‖ ≤ lpUniformConst n * (Cr * R) := by
              rw [← Complex.norm_real, ofReal_lpLowReal]
              exact ((norm_lpLowSmooth_le (j : ℤ) (u i) y).trans
                (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (lpUniformConst_nonneg n))).trans
                (mul_le_mul_of_nonneg_left (norm_lp_le_of_zygmund hr hu) (lpUniformConst_nonneg n))
            calc ‖(1 - θ) * a_v i + θ * lpLowReal (j : ℤ) (u i) y‖
                ≤ ‖(1 - θ) * a_v i‖ + ‖θ * lpLowReal (j : ℤ) (u i) y‖ := norm_add_le _ _
              _ = (1 - θ) * ‖a_v i‖ + θ * ‖lpLowReal (j : ℤ) (u i) y‖ := by
                  rw [norm_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2),
                    Real.norm_of_nonneg hθ.1.le]
              _ ≤ 1 * (Cr * R) + 1 * (lpUniformConst n * (Cr * R)) :=
                  add_le_add (mul_le_mul (by linarith [hθ.1]) ha_le (norm_nonneg _) zero_le_one)
                    (mul_le_mul hθ.2 hS_le (norm_nonneg _) zero_le_one)
              _ = R1 := by dsimp only [R1]; ring
          have hterm_i : ∀ i : Fin d,
              ‖(∫ θ in Set.Ioc (0 : ℝ) 1, partialCoord i (partialCoord ℓ F) (a_v + θ • b_v)) *
                b_v i‖ ≤
                closedBallDerivBound (partialCoord i (partialCoord ℓ F)) 0 R1 *
                  ((1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * r) * R) := fun i => by
            rw [norm_mul]
            have hint_bd : ‖∫ θ in Set.Ioc (0 : ℝ) 1,
                partialCoord i (partialCoord ℓ F) (a_v + θ • b_v)‖ ≤
                closedBallDerivBound (partialCoord i (partialCoord ℓ F)) 0 R1 := by
              have hle := norm_integral_le_integral_norm
                (f := fun θ : ℝ => partialCoord i (partialCoord ℓ F) (a_v + θ • b_v))
                (μ := volume.restrict (Set.Ioc 0 1))
              have hcont_i : Continuous fun θ : ℝ =>
                  ‖partialCoord i (partialCoord ℓ F) (a_v + θ • b_v)‖ :=
                ((contDiff_partialCoord i (contDiff_partialCoord ℓ hF)).continuous.comp
                  (continuous_const.add (continuous_id'.smul continuous_const))).norm
              have hint_i : IntegrableOn (fun θ : ℝ =>
                  ‖partialCoord i (partialCoord ℓ F) (a_v + θ • b_v)‖) (Set.Ioc 0 1) volume :=
                (hcont_i.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
              have hdom : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
                  ‖partialCoord i (partialCoord ℓ F) (a_v + θ • b_v)‖ ≤
                    closedBallDerivBound (partialCoord i (partialCoord ℓ F)) 0 R1 := by
                rw [ae_restrict_iff' measurableSet_Ioc]
                refine Eventually.of_forall fun θ hθ => ?_
                have h0 := norm_iteratedFDeriv_le_closedBallDerivBound (k := 0) (i := 0) hR1_nn
                  ((contDiff_partialCoord i (contDiff_partialCoord ℓ hF)).of_le (by simp)) le_rfl
                  (hseg θ hθ)
                rwa [norm_iteratedFDeriv_zero] at h0
              have hmono := integral_mono_ae hint_i (integrableOn_const (by simp)) hdom
              exact hle.trans (hmono.trans_eq (by simp))
            have hbi : ‖b_v i‖ ≤ (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * r) * R := by
              have h := happrox i; rwa [SmoothPeriodic.onTorus_torusMk] at h
            exact mul_le_mul hint_bd hbi (norm_nonneg _)
              (closedBallDerivBound_nonneg hR1_nn
                ((contDiff_partialCoord i (contDiff_partialCoord ℓ hF)).of_le (by simp)))
          refine (Finset.sum_le_sum fun i _ => hterm_i i).trans_eq ?_
          rw [← Finset.sum_mul]; dsimp only [M2]; ring
        · exact Lp.aestronglyMeasurable _
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top htop
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    have hDm : dyadicBernsteinConst n m ≤ D_k :=
      Finset.single_le_sum (fun q _ => dyadicBernsteinConst_nonneg n q)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    have hM2_le : M2 ≤ ∑ ℓ' : Fin d, ∑ i : Fin d,
        closedBallDerivBound (partialCoord i (partialCoord ℓ' F)) 0 R1 :=
      Finset.single_le_sum (fun ℓ' _ => Finset.sum_nonneg fun i _ =>
        closedBallDerivBound_nonneg hR1_nn
          ((contDiff_partialCoord i (contDiff_partialCoord ℓ' hF)).of_le (by simp)))
        (Finset.mem_univ ℓ)
    have hrhs_nn : 0 ≤ lpUniformConst n *
        (M2 * (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * r) * R) :=
      mul_nonneg (lpUniformConst_nonneg n) (mul_nonneg (mul_nonneg
        (mul_nonneg hM2_nn (inv_nonneg.mpr hden.le)) (by positivity)) hR_nn)
    calc ‖iteratedFDeriv ℝ m (smoothToEuc (paraG3 F hF u j ℓ)) x‖
        ≤ dyadicBernsteinConst n m * ((2 : ℝ) ^ ((j : ℤ) - 2)) ^ m *
            (lpUniformConst n * (M2 * (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * r) * R)) :=
          hbern.trans (mul_le_mul_of_nonneg_left
            (hon_le.trans (mul_le_mul_of_nonneg_left hdiff_le (lpUniformConst_nonneg n)))
            (mul_nonneg (dyadicBernsteinConst_nonneg n m) (by positivity)))
      _ ≤ D_k * ((2 : ℝ) ^ (j : ℤ)) ^ m * (lpUniformConst n *
            ((∑ ℓ' : Fin d, ∑ i : Fin d,
              closedBallDerivBound (partialCoord i (partialCoord ℓ' F)) 0 R1) *
              (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ (-(j : ℝ) * r) * R)) :=
          mul_le_mul (mul_le_mul hDm hpow_le (by positivity) hDk0)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2_le
                (inv_nonneg.mpr hden.le)) (by positivity)) hR_nn) (lpUniformConst_nonneg n))
            hrhs_nn (mul_nonneg hDk0 (by positivity))
      _ = C_fun R * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m := by
          dsimp only [C_fun]; rw [hR_max]; dsimp only [K3, R1]; ring

/-- Combined uniform `C^k` derivative bound on `paraCoeff F hF u j ℓ` (`j ≥ 2`, `r > 0`). -/
theorem exists_paraCoeff_deriv_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ → ℝ, Monotone C ∧ (∀ R, 0 ≤ C R) ∧
      ∀ (u : Fin d → Lp ℝ ∞ (torusMeasure n)),
        (∀ i : Fin d, MemBesov r ∞ ∞ (realLpToDist (u i))) →
        ∀ {j : ℕ}, 2 ≤ j → ∀ (ℓ : Fin d) {m : ℕ}, m ≤ k → ∀ x : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ m (smoothToEuc (paraCoeff F hF u j ℓ)) x‖ ≤
            C (vecZygmundNorm r u) * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m := by
  obtain ⟨C1, hC1m, hC1n, hC1⟩ := exists_paraG1_deriv_le (n := n) hF k hr
  obtain ⟨C2, hC2m, hC2n, hC2⟩ := exists_paraG2_deriv_le (n := n) hF k hr
  obtain ⟨C3, hC3m, hC3n, hC3⟩ := exists_paraG3_deriv_le (n := n) hF k hr
  refine ⟨fun R => C1 R + C2 R + C3 R,
    fun _ _ h => add_le_add (add_le_add (hC1m h) (hC2m h)) (hC3m h),
    fun R => add_nonneg (add_nonneg (hC1n R) (hC2n R)) (hC3n R),
    fun u hu j hj2 ℓ m hm x => ?_⟩
  have hsp : smoothToEuc (paraCoeff F hF u j ℓ) =
      (fun y => smoothToEuc (paraG1 F hF u j ℓ) y + smoothToEuc (paraG2 F hF u j ℓ) y) +
        smoothToEuc (paraG3 F hF u j ℓ) := by
    ext y; change (paraCoeff F hF u j ℓ) (eucToPi n y) = _
    rw [paraCoeff_eq_split]; rfl
  have h12 : smoothToEuc (paraG1 F hF u j ℓ) + smoothToEuc (paraG2 F hF u j ℓ) =
      fun y => smoothToEuc (paraG1 F hF u j ℓ) y + smoothToEuc (paraG2 F hF u j ℓ) y := rfl
  rw [hsp, iteratedFDeriv_add
      (((contDiff_smoothToEuc _).add (contDiff_smoothToEuc _)).of_le (by simp))
      ((contDiff_smoothToEuc _).of_le (by simp)), Pi.add_apply, ← h12,
    iteratedFDeriv_add ((contDiff_smoothToEuc _).of_le (by simp))
      ((contDiff_smoothToEuc _).of_le (by simp)), Pi.add_apply]
  calc ‖iteratedFDeriv ℝ m (smoothToEuc (paraG1 F hF u j ℓ)) x +
          iteratedFDeriv ℝ m (smoothToEuc (paraG2 F hF u j ℓ)) x +
          iteratedFDeriv ℝ m (smoothToEuc (paraG3 F hF u j ℓ)) x‖
      ≤ ‖iteratedFDeriv ℝ m (smoothToEuc (paraG1 F hF u j ℓ)) x‖ +
          ‖iteratedFDeriv ℝ m (smoothToEuc (paraG2 F hF u j ℓ)) x‖ +
          ‖iteratedFDeriv ℝ m (smoothToEuc (paraG3 F hF u j ℓ)) x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C1 (vecZygmundNorm r u) * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m +
          C2 (vecZygmundNorm r u) * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m +
          C3 (vecZygmundNorm r u) * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ m :=
        add_le_add (add_le_add (hC1 u hu j ℓ hm x) (hC2 u hu hj2 ℓ hm x)) (hC3 u hu hj2 ℓ hm x)
    _ = _ := by ring

/-! ### 2. Bony paralinearization remainder and Theorem 4.2 -/

/-- Bony paralinearization error `F(u) - ∑_ℓ T_{∂_ℓ F(u)} u_ℓ ∈ 𝒟'(𝕋ⁿ)`. -/
def paralinearizationError {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) : PeriodicDist n :=
  compDist F hF.continuous u -
    ∑ ℓ : Fin d, paraproduct
      (compDist (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u)
      (realLpToDist (u ℓ))

/-- Smooth `J`-th finite-frequency approximation to `paralinearizationError F hF u` (`J ≥ 2`). -/
def paraApprox {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (J : ℕ) : SmoothPeriodic n :=
  smoothCompLow F hF u 0 + meyerTerm F hF u 0 + meyerTerm F hF u 1 +
    ∑ j ∈ Finset.Ico 2 J, ∑ ℓ : Fin d,
      paraCoeff F hF u j ℓ * lpBlockSmooth (j : ℤ) (realLpToDist (u ℓ))

theorem tendsto_fourierCoeff_paraApprox {n d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (m : Freq n) :
    Tendsto (fun J : ℕ => PeriodicDist.fourierCoeff n (smoothToDist n (paraApprox F hF u J)) m)
      atTop (𝓝 (PeriodicDist.fourierCoeff n (paralinearizationError F hF u) m)) := by
  have hev : ∀ᶠ J : ℕ in atTop,
      PeriodicDist.fourierCoeff n (smoothToDist n (paraApprox F hF u J)) m =
        (smoothCompLow F hF u J).fourierCoeff m -
          ∑ ℓ : Fin d, PeriodicDist.fourierCoeff n
            (paraproduct (compDist (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u)
              (realLpToDist (u ℓ))) m := by
    filter_upwards [eventually_ge_atTop (max 2 (paraproductMaxJ m + 1))] with J hJ
    have hJ2 : 2 ≤ J := (le_max_left _ _).trans hJ
    have hJmax : paraproductMaxJ m < J := Nat.lt_of_succ_le ((le_max_right _ _).trans hJ)
    rw [fourierCoeff_smoothToDist]
    have hpara_eq : paraApprox F hF u J =
        smoothCompLow F hF u J -
          ∑ ℓ : Fin d, ∑ j ∈ Finset.Ico 2 J,
            paraproductTerm (j : ℤ)
              (compDist (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u)
              (realLpToDist (u ℓ)) := by
      unfold paraApprox
      have htel : smoothCompLow F hF u J =
          smoothCompLow F hF u 0 + meyerTerm F hF u 0 + meyerTerm F hF u 1 +
            ∑ j ∈ Finset.Ico 2 J, meyerTerm F hF u j := by
        rw [smoothCompLow_eq_telescope]
        have hsplit : ∑ j ∈ Finset.range J, meyerTerm F hF u j =
            (∑ j ∈ Finset.range 2, meyerTerm F hF u j) +
              ∑ j ∈ Finset.Ico 2 J, meyerTerm F hF u j := by
          rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
            Finset.sum_Ico_consecutive _ (Nat.zero_le 2) hJ2]
        rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one]; abel
      rw [htel, add_sub_assoc]
      congr 1
      conv_rhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [meyerTerm_eq_sum F hF u j, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      unfold paraCoeff paraproductTerm; ext z; exact sub_mul _ _ _
    rw [hpara_eq]
    have hsub_fc : ∀ φ ψ : SmoothPeriodic n, (φ - ψ).fourierCoeff m =
        φ.fourierCoeff m - ψ.fourierCoeff m := fun φ ψ => by
      change (smoothToSchw n (φ - ψ)) m = (smoothToSchw n φ) m - (smoothToSchw n ψ) m
      rw [map_sub]; rfl
    rw [hsub_fc, finset_sum_fourierCoeff]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [finset_sum_fourierCoeff, fourierCoeff_paraproduct, ← paraproductCoeff_eq_tsum,
      paraproductCoeff_eq_sum_Ico _ _ _ hJmax]
    refine Finset.sum_nbij (fun j : ℕ => (j : ℤ))
      (fun j hj => Finset.mem_Ico.mpr (by simp only [Finset.mem_Ico] at hj; omega))
      (fun a _ b _ h => Nat.cast_injective h)
      (fun z hz => ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hz; omega)),
        by simp only [Finset.mem_coe, Finset.mem_Ico] at hz; dsimp; omega⟩)
      (fun _ _ => rfl)
  have hlim : Tendsto (fun J : ℕ => (smoothCompLow F hF u J).fourierCoeff m -
        ∑ ℓ : Fin d, PeriodicDist.fourierCoeff n
          (paraproduct (compDist (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u)
            (realLpToDist (u ℓ))) m)
      atTop (𝓝 (PeriodicDist.fourierCoeff n (paralinearizationError F hF u) m)) := by
    have htarget : PeriodicDist.fourierCoeff n (paralinearizationError F hF u) m =
        PeriodicDist.fourierCoeff n (compDist F hF.continuous u) m -
          ∑ ℓ : Fin d, PeriodicDist.fourierCoeff n
            (paraproduct (compDist (partialCoord ℓ F) (contDiff_partialCoord ℓ hF).continuous u)
              (realLpToDist (u ℓ))) m := by
      unfold paralinearizationError
      have hsum_fc : ∀ (S : Finset (Fin d)) (g : Fin d → PeriodicDist n),
          PeriodicDist.fourierCoeff n (∑ ℓ ∈ S, g ℓ) m =
            ∑ ℓ ∈ S, PeriodicDist.fourierCoeff n (g ℓ) m := by
        intro S g; classical
        induction S using Finset.induction with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          change (PeriodicDist.fourierCoeff n 0) m = 0; rw [map_zero]; rfl
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change (PeriodicDist.fourierCoeff n (g a + ∑ ℓ ∈ s, g ℓ)) m = _
          rw [map_add]; exact congrArg (PeriodicDist.fourierCoeff n (g a) m + ·) ih
      change (PeriodicDist.fourierCoeff n (_ - _)) m = _
      rw [map_sub]
      exact congrArg (PeriodicDist.fourierCoeff n (compDist F hF.continuous u) m - ·)
        (hsum_fc Finset.univ _)
    rw [htarget]
    exact (tendsto_fourierCoeff_smoothCompLow hF u m).sub tendsto_const_nhds
  exact hlim.congr' (hev.mono fun _ h => h.symm)

private theorem eLpNorm_lpBlockFun_paraStep_le {n d : ℕ} {k : ℕ} {r : ℝ} {Crev : ℝ}
    (hCrev_pos : 0 < Crev)
    (hCrev : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {ℓ' : ℤ}, 0 ≤ ℓ' → ∀ φ : SmoothPeriodic n,
      eLpNorm (lpBlockFun ℓ' (smoothToDist n φ)) p (torusMeasure n) ≤
        ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) *
          ((multiIndexSphere n k).sup fun α =>
            eLpNorm (SmoothPeriodic.multiDeriv α φ).onTorus p (torusMeasure n)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Fin d → Lp ℝ ∞ (torusMeasure n))
    (g : Fin d → SmoothPeriodic n) {M : ℝ} (hM : 0 ≤ M) (ℓ' : ℤ) (j : ℕ)
    (hg : ∀ ℓ : Fin d, ∀ i ≤ k, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ i (smoothToEuc (g ℓ)) x‖ ≤
        M * (2 : ℝ) ^ (-(j : ℝ) * r) * ((2 : ℝ) ^ (j : ℤ)) ^ i) :
    let K_leib := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * dyadicBernsteinConst n (k - i)
    let A_const := max (lpUniformConst n) (Crev * K_leib * (2 : ℝ) ^ k)
    let ajr := ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * r)) *
      ∑ ℓ : Fin d, eLpNorm (lpBlockFun (j : ℤ) (realLpToDist (u ℓ))) p (torusMeasure n)
    eLpNorm (lpBlockFun ℓ' (smoothToDist n
        (∑ ℓ : Fin d, g ℓ * lpBlockSmooth (j : ℤ) (realLpToDist (u ℓ))))) p (torusMeasure n) ≤
      ENNReal.ofReal (A_const * M) *
        ((if ℓ' ≤ (j : ℤ) then ajr else 0) +
          (if (j : ℤ) < ℓ' then
            ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k)) * ajr else 0)) := by
  intro K_leib A_const ajr
  have hp : 1 ≤ p := Fact.out
  have hK0 : 0 ≤ K_leib := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (dyadicBernsteinConst_nonneg n _)
  have hA0 : 0 ≤ A_const := le_trans (lpUniformConst_nonneg n) (le_max_left _ _)
  by_cases hℓ'j : ℓ' ≤ (j : ℤ)
  · have hnot : ¬((j : ℤ) < ℓ') := by omega
    simp only [hℓ'j, hnot, ↓reduceIte, add_zero]
    refine (eLpNorm_lpBlockFun_smoothToDist_le ℓ' _).trans ?_
    rw [onTorus_finset_sum]
    refine (mul_le_mul_right (eLpNorm_sum_le hp) _).trans ?_
    rw [Finset.mul_sum]
    dsimp only [ajr]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hm0 : ∀ t : Torus n, ‖(g ℓ).onTorus t‖ ≤ M * (2 : ℝ) ^ (-(j : ℝ) * r) := fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      rw [SmoothPeriodic.onTorus_torusMk]
      have h := hg ℓ 0 (Nat.zero_le k) (WithLp.toLp 2 x)
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h; exact h
    calc ENNReal.ofReal (lpUniformConst n) *
          eLpNorm ((g ℓ * lpBlockSmooth (j : ℤ) (realLpToDist (u ℓ))).onTorus) p (torusMeasure n)
        ≤ ENNReal.ofReal (lpUniformConst n) *
            (ENNReal.ofReal (M * (2 : ℝ) ^ (-(j : ℝ) * r)) *
              eLpNorm (lpBlockFun (j : ℤ) (realLpToDist (u ℓ))) p (torusMeasure n)) :=
          mul_le_mul_right (eLpNorm_mul_lpBlock_le _ _ (by positivity) hm0) _
      _ ≤ (ENNReal.ofReal (A_const * M) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * r))) *
            eLpNorm (lpBlockFun (j : ℤ) (realLpToDist (u ℓ))) p (torusMeasure n) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (lpUniformConst_nonneg n),
            ← ENNReal.ofReal_mul (mul_nonneg hA0 hM)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          calc lpUniformConst n * (M * (2 : ℝ) ^ (-(j : ℝ) * r))
              = (lpUniformConst n * M) * (2 : ℝ) ^ (-(j : ℝ) * r) := by ring
            _ ≤ (A_const * M) * (2 : ℝ) ^ (-(j : ℝ) * r) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
                  (by positivity)
  · have hpos : 0 ≤ ℓ' := by omega
    have hlt : (j : ℤ) < ℓ' := by omega
    simp only [hℓ'j, hlt, ↓reduceIte, zero_add]
    refine (hCrev hpos _).trans ?_
    have hsup : ((multiIndexSphere n k).sup fun α =>
        eLpNorm (SmoothPeriodic.multiDeriv α
          (∑ ℓ : Fin d, g ℓ * lpBlockSmooth (j : ℤ) (realLpToDist (u ℓ)))).onTorus p
          (torusMeasure n)) ≤
        ENNReal.ofReal (K_leib * M * ((2 : ℝ) ^ (j : ℤ)) ^ k) * ajr := by
      refine Finset.sup_le fun α hα => ?_
      have hαk : LittlewoodPaley.multiIndexAbs α = k := mem_multiIndexSphere_iff.mp hα
      rw [map_sum, onTorus_finset_sum]
      refine (eLpNorm_sum_le hp).trans ?_
      dsimp only [ajr]
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      refine (eLpNorm_multiDeriv_mul_lpBlock_le hp (by omega) (g ℓ) (realLpToDist (u ℓ)) hαk
        (M := M * (2 : ℝ) ^ (-(j : ℝ) * r)) (by positivity) fun i hik x => hg ℓ i hik x).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    calc ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) * _
        ≤ ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) *
            (ENNReal.ofReal (K_leib * M * ((2 : ℝ) ^ (j : ℤ)) ^ k) * ajr) :=
          mul_le_mul_right hsup _
      _ ≤ ENNReal.ofReal (A_const * M) *
            (ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k)) * ajr) := by
          rw [← mul_assoc (ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k)),
            ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc (ENNReal.ofReal (A_const * M)),
            ← ENNReal.ofReal_mul (mul_nonneg hA0 hM)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hpow : ((2 : ℝ) ^ (-ℓ')) ^ k * ((2 : ℝ) ^ (j : ℤ)) ^ k =
              (2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k) := by
            rw [← mul_pow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_intCast,
              ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            congr 1; push_cast; ring
          have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
          calc Crev * ((2 : ℝ) ^ (-ℓ')) ^ k * (K_leib * M * ((2 : ℝ) ^ (j : ℤ)) ^ k)
              = (Crev * K_leib * 1) * M * (((2 : ℝ) ^ (-ℓ')) ^ k * ((2 : ℝ) ^ (j : ℤ)) ^ k) := by
                ring
            _ ≤ (Crev * K_leib * (2 : ℝ) ^ k) * M * (2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k) := by
                rw [hpow]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2k (mul_nonneg hCrev_pos.le hK0)) hM) (by positivity)
            _ ≤ A_const * M * (2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)
                  (by positivity)

private theorem eLpNorm_lpBlockFun_paraLow0_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0) {k : ℕ} {r : ℝ} (hr : 0 < r) {Crev : ℝ}
    (hCrev_pos : 0 < Crev)
    (hCrev : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {ℓ' : ℤ}, 0 ≤ ℓ' → ∀ φ : SmoothPeriodic n,
      eLpNorm (lpBlockFun ℓ' (smoothToDist n φ)) p (torusMeasure n) ≤
        ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) *
          ((multiIndexSphere n k).sup fun α =>
            eLpNorm (SmoothPeriodic.multiDeriv α φ).onTorus p (torusMeasure n)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Fin d → Lp ℝ ∞ (torusMeasure n))
    {M : ℝ} (hM : moserDerivConst n k F ‖u‖ ≤ M) (ℓ' : ℤ) :
    let K_leib := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * dyadicBernsteinConst n (k - i)
    let A_const := max (lpUniformConst n) (Crev * K_leib * (2 : ℝ) ^ k)
    let a_m1 := ENNReal.ofReal ((2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * r)) *
      ∑ ℓ : Fin d, eLpNorm (lpBlockFun (-1) (realLpToDist (u ℓ))) p (torusMeasure n)
    eLpNorm (lpBlockFun ℓ' (smoothToDist n (smoothCompLow F hF u 0))) p (torusMeasure n) ≤
      ENNReal.ofReal (A_const * M) *
        ((if ℓ' ≤ (-1 : ℤ) then a_m1 else 0) +
          (if (-1 : ℤ) < ℓ' then
            ENNReal.ofReal ((2 : ℝ) ^ ((((-1 : ℤ) - ℓ' : ℤ) : ℝ) * k)) * a_m1 else 0)) := by
  intro K_leib A_const a_m1
  have hM_nn : 0 ≤ M := (moserDerivConst_nonneg n k hF ‖u‖).trans hM
  have hp : 1 ≤ p := Fact.out
  have hK0 : 0 ≤ K_leib := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (dyadicBernsteinConst_nonneg n _)
  have hA0 : 0 ≤ A_const := le_trans (lpUniformConst_nonneg n) (le_max_left _ _)
  have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * r) := by
    simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul]
    exact Real.one_le_rpow one_le_two hr.le
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * r)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h2r
  by_cases hℓ' : ℓ' ≤ (-1 : ℤ)
  · have hnot : ¬((-1 : ℤ) < ℓ') := by omega
    simp only [hℓ', hnot, ↓reduceIte, add_zero]
    refine (eLpNorm_lpBlockFun_smoothToDist_le ℓ' (smoothCompLow F hF u 0)).trans ?_
    rw [smoothCompLow_zero_eq_sum F hF hF0 u, onTorus_finset_sum]
    refine (mul_le_mul_right (eLpNorm_sum_le hp) _).trans ?_
    rw [Finset.mul_sum]
    dsimp only [a_m1]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hm0 : ∀ t : Torus n, ‖(meyerCoeffZero F hF u ℓ).onTorus t‖ ≤ M := fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      rw [SmoothPeriodic.onTorus_torusMk]
      have h := norm_iteratedFDeriv_meyerCoeffZero_le hF u ℓ (Nat.zero_le k) (WithLp.toLp 2 x)
      rw [norm_iteratedFDeriv_zero] at h; exact h.trans hM
    calc ENNReal.ofReal (lpUniformConst n) *
          eLpNorm ((meyerCoeffZero F hF u ℓ *
            lpBlockSmooth (-1) (realLpToDist (u ℓ))).onTorus) p (torusMeasure n)
        ≤ ENNReal.ofReal (lpUniformConst n) *
            (ENNReal.ofReal M *
              eLpNorm (lpBlockFun (-1) (realLpToDist (u ℓ))) p (torusMeasure n)) :=
          mul_le_mul_right (eLpNorm_mul_lpBlock_le _ _ hM_nn hm0) _
      _ ≤ ENNReal.ofReal (A_const * M) * ENNReal.ofReal ((2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * r)) *
            eLpNorm (lpBlockFun (-1) (realLpToDist (u ℓ))) p (torusMeasure n) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (lpUniformConst_nonneg n)]
          refine mul_le_mul_left ?_ _
          calc ENNReal.ofReal (lpUniformConst n * M)
              ≤ ENNReal.ofReal (A_const * M) * 1 := by
                rw [mul_one]
                exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn)
            _ ≤ ENNReal.ofReal (A_const * M) * ENNReal.ofReal ((2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * r)) :=
                mul_le_mul_right h1le _
  · have hpos : 0 ≤ ℓ' := by omega
    have hlt : (-1 : ℤ) < ℓ' := by omega
    simp only [hℓ', hlt, ↓reduceIte, zero_add]
    refine (hCrev hpos (smoothCompLow F hF u 0)).trans ?_
    have hsup : ((multiIndexSphere n k).sup fun α =>
        eLpNorm (SmoothPeriodic.multiDeriv α (smoothCompLow F hF u 0)).onTorus p (torusMeasure n)) ≤
        ENNReal.ofReal (K_leib * (M * (2 : ℝ) ^ k) * ((2 : ℝ) ^ (-1 : ℤ)) ^ k) * a_m1 := by
      refine Finset.sup_le fun α hα => ?_
      have hαk : LittlewoodPaley.multiIndexAbs α = k := mem_multiIndexSphere_iff.mp hα
      rw [smoothCompLow_zero_eq_sum F hF hF0 u, map_sum, onTorus_finset_sum]
      refine (eLpNorm_sum_le hp).trans ?_
      dsimp only [a_m1]
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      refine (eLpNorm_multiDeriv_mul_lpBlock_le hp le_rfl (meyerCoeffZero F hF u ℓ)
        (realLpToDist (u ℓ)) hαk (M := M * (2 : ℝ) ^ k) (by positivity) fun i hik x => ?_).trans ?_
      · have h := (norm_iteratedFDeriv_meyerCoeffZero_le hF u ℓ hik x).trans hM
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (-1 : ℤ)) ^ i := by
          rw [zpow_neg_one, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact pow_le_pow_right₀ one_le_two hik
        calc _ ≤ M * ((2 : ℝ) ^ k * ((2 : ℝ) ^ (-1 : ℤ)) ^ i) :=
              h.trans (by simpa using mul_le_mul_of_nonneg_left hpow hM_nn)
          _ = _ := by ring
      · exact mul_le_mul_left (le_mul_of_one_le_right zero_le h1le) _
    calc ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) * _
        ≤ ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k) *
            (ENNReal.ofReal (K_leib * (M * (2 : ℝ) ^ k) * ((2 : ℝ) ^ (-1 : ℤ)) ^ k) * a_m1) :=
          mul_le_mul_right hsup _
      _ ≤ ENNReal.ofReal (A_const * M) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((((-1 : ℤ) - ℓ' : ℤ) : ℝ) * k)) * a_m1) := by
          rw [← mul_assoc (ENNReal.ofReal (Crev * ((2 : ℝ) ^ (-ℓ')) ^ k)),
            ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc (ENNReal.ofReal (A_const * M)),
            ← ENNReal.ofReal_mul (mul_nonneg hA0 hM_nn)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hpow : ((2 : ℝ) ^ (-ℓ')) ^ k * ((2 : ℝ) ^ (-1 : ℤ)) ^ k =
              (2 : ℝ) ^ ((((-1 : ℤ) - ℓ' : ℤ) : ℝ) * k) := by
            rw [← mul_pow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_intCast,
              ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            congr 1; push_cast; ring
          calc Crev * ((2 : ℝ) ^ (-ℓ')) ^ k *
                (K_leib * (M * (2 : ℝ) ^ k) * ((2 : ℝ) ^ (-1 : ℤ)) ^ k)
              = (Crev * K_leib * (2 : ℝ) ^ k) * M *
                  (((2 : ℝ) ^ (-ℓ')) ^ k * ((2 : ℝ) ^ (-1 : ℤ)) ^ k) := by ring
            _ ≤ A_const * M * (2 : ℝ) ^ ((((-1 : ℤ) - ℓ' : ℤ) : ℝ) * k) := by
                rw [hpow]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn) (by positivity)

/-- **Bony's paralinearization theorem (Theorem 4.2 (1))**: for `F ∈ C^∞(ℝ^d, ℝ)` with `F 0 = 0`,
`s > 0`, and `r > 0`, there exists a nondecreasing `C : ℝ → ℝ` (depending only on `F, n, d, s, r`)
such that for all `1 ≤ p, q ≤ ∞` and `u ∈ (L^∞(𝕋ⁿ, ℝ))^d` with `u_ℓ ∈ C_*^r = B^r_{∞,∞}`,
`‖F(u) - ∑_ℓ T_{∂_ℓ F(u)} u_ℓ‖_{B^{s+r}_{p,q}} ≤ C(‖u‖_{C_*^r}) · ∑_ℓ ‖u_ℓ‖_{B^s_{p,q}}`. -/
theorem paralinearization_error_le {n d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF0 : F 0 = 0) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∃ C : ℝ → ℝ, Monotone C ∧ (∀ R, 0 ≤ C R) ∧
      ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : Fin d → Lp ℝ ∞ (torusMeasure n)),
        (∀ ℓ : Fin d, MemBesov r ∞ ∞ (realLpToDist (u ℓ))) →
        besovNorm (s + r) p q (paralinearizationError F hF u) ≤
          ENNReal.ofReal (C (vecZygmundNorm r u)) *
            ∑ ℓ : Fin d, besovNorm s p q (realLpToDist (u ℓ)) := by
  let k : ℕ := Nat.floor (s + r) + 1
  have hsrk : s + r < (k : ℝ) := by
    have := Nat.lt_floor_add_one (s + r); simpa [k, Nat.cast_add, Nat.cast_one] using this
  obtain ⟨Crev, hCrev_pos, hCrev⟩ := exists_bernstein_lpBlock_reverse n k
  obtain ⟨Cpara, hCpara_mono, hCpara_nn, hCpara⟩ := exists_paraCoeff_deriv_le (n := n) hF k hr
  have hden : 0 < 1 - (2 : ℝ) ^ (-r) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))
  set Cr : ℝ := (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹
  have hCr0 : 0 ≤ Cr := by positivity
  let K_leib : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * dyadicBernsteinConst n (k - i)
  let A_const : ℝ := max (lpUniformConst n) (Crev * K_leib * (2 : ℝ) ^ k)
  have hA0 : 0 ≤ A_const := le_trans (lpUniformConst_nonneg n) (le_max_left _ _)
  let M_fun : ℝ → ℝ := fun R =>
    max ((2 : ℝ) ^ r * moserDerivConst n k F (Cr * max 0 R)) (Cpara R)
  have hM_mono : Monotone M_fun := fun R₁ R₂ h12 =>
    max_le_max (mul_le_mul_of_nonneg_left
      (moserDerivConst_mono n k hF (mul_le_mul_of_nonneg_left (max_le_max le_rfl h12) hCr0))
      (by positivity)) (hCpara_mono h12)
  have hM_nn : ∀ R, 0 ≤ M_fun R := fun R => le_trans (hCpara_nn R) (le_max_right _ _)
  have hMfin : meyerSeqConst (s + r) k ≠ ∞ := ENNReal.ofReal_ne_top
  let C_fun : ℝ → ℝ := fun R => (meyerSeqConst (s + r) k).toReal * A_const * M_fun R
  refine ⟨C_fun,
    fun R₁ R₂ h12 => mul_le_mul_of_nonneg_left (hM_mono h12) (mul_nonneg ENNReal.toReal_nonneg hA0),
    fun R => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hA0) (hM_nn R), ?_⟩
  intro p q _ _ u hu
  have hp : 1 ≤ p := Fact.out
  have hq : 1 ≤ q := Fact.out
  set R := vecZygmundNorm r u
  have hR_nn : 0 ≤ R := vecZygmundNorm_nonneg r u
  have hmoser_le : moserDerivConst n k F ‖u‖ ≤
      (2 : ℝ) ^ r * moserDerivConst n k F (Cr * max 0 R) := by
    have h1 : moserDerivConst n k F ‖u‖ ≤ moserDerivConst n k F (Cr * max 0 R) := by
      rw [max_eq_right hR_nn]
      exact moserDerivConst_mono n k hF (norm_lp_le_of_zygmund hr hu)
    exact h1.trans (le_mul_of_one_le_left (moserDerivConst_nonneg n k hF _)
      (Real.one_le_rpow one_le_two hr.le))
  let a_r : ℤ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * r)) *
      ∑ ℓ : Fin d, eLpNorm (lpBlockFun j (realLpToDist (u ℓ))) p (torusMeasure n)
  have ha_supp : ∀ j : ℤ, j < -1 → a_r j = 0 := fun j hj => by
    simp [a_r, lpBlockFun_eq_zero_of_lt hj]
  let B_u : ℝ≥0∞ := ENNReal.ofReal (A_const * M_fun R)
  have hblock_le : ∀ ℓ' : ℤ, -1 ≤ ℓ' →
      eLpNorm (lpBlockFun ℓ' (paralinearizationError F hF u)) p (torusMeasure n) ≤
        B_u * ((∑' j : ℤ, if ℓ' ≤ j then a_r j else 0) +
          (∑' j : ℤ, if j < ℓ' then
            ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k)) * a_r j else 0)) := by
    intro ℓ' _
    refine eLpNorm_lpBlockFun_le_of_tendsto_fourierCoeff hp ℓ'
      (wseq := fun J => smoothToDist n (paraApprox F hF u J))
      (fun m => tendsto_fourierCoeff_paraApprox hF u m) ?_
    filter_upwards [eventually_ge_atTop 2] with J hJ2
    unfold paraApprox
    rw [map_add, map_add, map_add, map_sum, lpBlockFun_add, lpBlockFun_add, lpBlockFun_add,
      lpBlockFun_finset_sum]
    have hm_low0 : moserDerivConst n k F ‖u‖ ≤ M_fun R := hmoser_le.trans (le_max_left _ _)
    have hlow0 := eLpNorm_lpBlockFun_paraLow0_le (p := p) hF hF0 hr hCrev_pos hCrev u hm_low0 ℓ'
    have hstep0 : eLpNorm (lpBlockFun ℓ' (smoothToDist n (meyerTerm F hF u 0))) p (torusMeasure n) ≤
        B_u * ((if ℓ' ≤ (0 : ℤ) then a_r 0 else 0) +
          (if (0 : ℤ) < ℓ' then
            ENNReal.ofReal ((2 : ℝ) ^ ((((0 : ℕ) : ℤ) - ℓ' : ℤ) * (k : ℝ))) * a_r 0 else 0)) := by
      rw [meyerTerm_eq_sum F hF u 0]
      have h := eLpNorm_lpBlockFun_paraStep_le (p := p) (r := r) hCrev_pos hCrev u
        (meyerCoeff F hF u 0) (hM_nn R) ℓ' 0 fun ℓ i hik x => by
          have h1 := norm_iteratedFDeriv_meyerCoeff_le hF u 0 ℓ hik x
          simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
          exact h1.trans (mul_le_mul_of_nonneg_right hm_low0 (by positivity))
      simpa [B_u, a_r] using h
    have hstep1 : eLpNorm (lpBlockFun ℓ' (smoothToDist n (meyerTerm F hF u 1))) p (torusMeasure n) ≤
        B_u * ((if ℓ' ≤ (1 : ℤ) then a_r 1 else 0) +
          (if (1 : ℤ) < ℓ' then
            ENNReal.ofReal ((2 : ℝ) ^ ((((1 : ℕ) : ℤ) - ℓ' : ℤ) * (k : ℝ))) * a_r 1 else 0)) := by
      rw [meyerTerm_eq_sum F hF u 1]
      have h := eLpNorm_lpBlockFun_paraStep_le (p := p) (r := r) hCrev_pos hCrev u
        (meyerCoeff F hF u 1) (hM_nn R) ℓ' 1 fun ℓ i hik x => by
          have h1 := norm_iteratedFDeriv_meyerCoeff_le hF u 1 ℓ hik x
          have hcancel : (2 : ℝ) ^ r * (2 : ℝ) ^ (-((1 : ℕ) : ℝ) * r) = 1 := by
            rw [Nat.cast_one, neg_one_mul, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
          have hm1 : moserDerivConst n k F ‖u‖ ≤ M_fun R * (2 : ℝ) ^ (-((1 : ℕ) : ℝ) * r) := by
            have hle : moserDerivConst n k F ‖u‖ ≤ moserDerivConst n k F (Cr * max 0 R) := by
              rw [max_eq_right hR_nn]
              exact moserDerivConst_mono n k hF (norm_lp_le_of_zygmund hr hu)
            calc moserDerivConst n k F ‖u‖
                = (2 : ℝ) ^ r * moserDerivConst n k F ‖u‖ * (2 : ℝ) ^ (-((1 : ℕ) : ℝ) * r) := by
                  rw [mul_comm ((2 : ℝ) ^ r), mul_assoc, hcancel, mul_one]
              _ ≤ ((2 : ℝ) ^ r * moserDerivConst n k F (Cr * max 0 R)) *
                    (2 : ℝ) ^ (-((1 : ℕ) : ℝ) * r) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
                    (by positivity)
              _ ≤ M_fun R * (2 : ℝ) ^ (-((1 : ℕ) : ℝ) * r) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          exact h1.trans (mul_le_mul_of_nonneg_right hm1 (by positivity))
      simpa [B_u, a_r] using h
    have hstepj : ∀ j ∈ Finset.Ico 2 J,
        eLpNorm (lpBlockFun ℓ' (smoothToDist n (∑ ℓ : Fin d,
          paraCoeff F hF u j ℓ * lpBlockSmooth (j : ℤ) (realLpToDist (u ℓ))))) p (torusMeasure n) ≤
        B_u * ((if ℓ' ≤ (j : ℤ) then a_r (j : ℤ) else 0) +
          (if (j : ℤ) < ℓ' then
            ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k)) * a_r (j : ℤ) else 0)) := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      exact eLpNorm_lpBlockFun_paraStep_le (p := p) (r := r) hCrev_pos hCrev u
        (paraCoeff F hF u j) (hM_nn R) ℓ' j fun ℓ i hik x =>
          (hCpara u hu hj2 ℓ hik x).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
    refine (eLpNorm_add_le hp).trans ((add_le_add ((eLpNorm_add_le hp).trans
      (add_le_add ((eLpNorm_add_le hp).trans (add_le_add hlow0 hstep0)) hstep1))
      ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum hstepj))).trans ?_)
    rw [← Finset.mul_sum, ← mul_add, ← mul_add, ← mul_add]
    refine mul_le_mul_right ?_ _
    let f1 : ℤ → ℝ≥0∞ := fun j => if ℓ' ≤ j then a_r j else 0
    let f2 : ℤ → ℝ≥0∞ := fun j =>
      if j < ℓ' then ENNReal.ofReal ((2 : ℝ) ^ (((j - ℓ' : ℤ) : ℝ) * k)) * a_r j else 0
    change (((f1 (-1) + f2 (-1)) + (f1 0 + f2 0)) + (f1 1 + f2 1)) +
        ∑ j ∈ Finset.Ico 2 J, (f1 (j : ℤ) + f2 (j : ℤ)) ≤
      (∑' j : ℤ, f1 j) + (∑' j : ℤ, f2 j)
    rw [Finset.sum_add_distrib]
    have hre : (((f1 (-1) + f2 (-1)) + (f1 0 + f2 0)) + (f1 1 + f2 1)) +
        ((∑ j ∈ Finset.Ico 2 J, f1 (j : ℤ)) + (∑ j ∈ Finset.Ico 2 J, f2 (j : ℤ))) =
        (f1 (-1) + f1 0 + f1 1 + ∑ j ∈ Finset.Ico 2 J, f1 (j : ℤ)) +
        (f2 (-1) + f2 0 + f2 1 + ∑ j ∈ Finset.Ico 2 J, f2 (j : ℤ)) := by ring
    rw [hre]
    have hfin_le : ∀ g : ℤ → ℝ≥0∞,
        g (-1) + g 0 + g 1 + ∑ j ∈ Finset.Ico 2 J, g (j : ℤ) ≤ ∑' j : ℤ, g j := fun g => by
      have hsum_range : g 0 + g 1 + ∑ j ∈ Finset.Ico 2 J, g (j : ℤ) =
          ∑ j ∈ Finset.range J, g (j : ℤ) := by
        have hsplit : ∑ j ∈ Finset.range J, g (j : ℤ) =
            (∑ j ∈ Finset.range 2, g (j : ℤ)) + ∑ j ∈ Finset.Ico 2 J, g (j : ℤ) := by
          rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
            Finset.sum_Ico_consecutive _ (Nat.zero_le 2) hJ2]
        rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one]; rfl
      have hsum_eq : g (-1) + g 0 + g 1 + ∑ j ∈ Finset.Ico 2 J, g (j : ℤ) =
          ∑ z ∈ insert (-1 : ℤ) ((Finset.range J).image (Nat.cast : ℕ → ℤ)), g z := by
        rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h),
          ← hsum_range]
        ring
      rw [hsum_eq]; exact sum_le_tsum _
    exact add_le_add (hfin_le f1) (hfin_le f2)
  have hmain := besovNorm_le_of_meyer_block_bound (add_pos hs hr) hsrk hq ha_supp hblock_le
  have hseq_eq : besovSeqNorm (s + r) q a_r =
      besovSeqNorm s q (fun j =>
        ∑ ℓ : Fin d, eLpNorm (lpBlockFun j (realLpToDist (u ℓ))) p (torusMeasure n)) := by
    unfold besovSeqNorm
    congr 1; ext j
    unfold besovWeightedSeq
    by_cases hj : -1 ≤ j
    · rw [dyadicWeight_of_ge hj, dyadicWeight_of_ge hj]
      dsimp only [a_r]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
      congr 3; ring
    · simp [dyadicWeight_of_lt (not_le.mp hj)]
  have hbes_a : besovSeqNorm s q (fun j =>
        ∑ ℓ : Fin d, eLpNorm (lpBlockFun j (realLpToDist (u ℓ))) p (torusMeasure n)) ≤
      ∑ ℓ : Fin d, besovNorm s p q (realLpToDist (u ℓ)) :=
    besovSeqNorm_finset_sum_le s hq Finset.univ fun ℓ j =>
      eLpNorm (lpBlockFun j (realLpToDist (u ℓ))) p (torusMeasure n)
  rw [hseq_eq] at hmain
  refine (hmain.trans (mul_le_mul_right hbes_a _)).trans_eq ?_
  congr 1
  dsimp only [B_u, C_fun]
  rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hA0),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hMfin,
    ENNReal.ofReal_mul hA0]
  ring

/-- **Theorem 4.2 (`thm:book-paralinearization`, Bony's Paralinearization and Moser Composition)**:
for every `F ∈ C^∞(ℝ^d, ℝ)` with `F 0 = 0`, `s > 0`, and `r > 0`, there exist nondecreasing
nonnegative functions `C_para, C_moser : ℝ → ℝ` (depending only on `F, n, d, s, r` and
`F, n, d, s`, respectively) such that for all `1 ≤ p, q ≤ ∞` and all `u ∈ (L^∞(𝕋ⁿ, ℝ))^d`:

1. **(Paralinearization)**: if `u_ℓ ∈ B^s_{p,q}(𝕋ⁿ) ∩ C_*^r(𝕋ⁿ)` for all `ℓ`, then
   `F(u) - ∑_ℓ T_{∂_ℓ F(u)} u_ℓ ∈ B^{s+r}_{p,q}(𝕋ⁿ)` with
   `‖F(u) - ∑_ℓ T_{∂_ℓ F(u)} u_ℓ‖_{B^{s+r}_{p,q}} ≤ C_para(‖u‖_{C_*^r}) ∑_ℓ ‖u_ℓ‖_{B^s_{p,q}}`.
2. **(Moser composition)**: if `u_ℓ ∈ B^s_{p,q}(𝕋ⁿ)` for all `ℓ`, then
   `F(u) ∈ B^s_{p,q}(𝕋ⁿ)` with
   `‖F(u)‖_{B^s_{p,q}} ≤ C_moser(‖u‖_{L^∞}) ∑_ℓ ‖u_ℓ‖_{B^s_{p,q}}`. -/
theorem thm_bony_paralinearization {n d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∃ C_para : ℝ → ℝ, Monotone C_para ∧ (∀ R, 0 ≤ C_para R) ∧
      ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : Fin d → Lp ℝ ∞ (torusMeasure n)),
        (∀ ℓ : Fin d, MemBesov r ∞ ∞ (realLpToDist (u ℓ))) →
        besovNorm (s + r) p q (paralinearizationError F hF u) ≤
          ENNReal.ofReal (C_para (vecZygmundNorm r u)) *
            ∑ ℓ : Fin d, besovNorm s p q (realLpToDist (u ℓ)) ∧
        ((∀ ℓ : Fin d, MemBesov s p q (realLpToDist (u ℓ))) →
          MemBesov (s + r) p q (paralinearizationError F hF u))) ∧
    (∃ C_moser : ℝ → ℝ, Monotone C_moser ∧ (∀ R, 0 ≤ C_moser R) ∧
      ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : Fin d → Lp ℝ ∞ (torusMeasure n)),
        besovNorm s p q (compDist F hF.continuous u) ≤
          ENNReal.ofReal (C_moser ‖u‖) *
            ∑ ℓ : Fin d, besovNorm s p q (realLpToDist (u ℓ)) ∧
        ((∀ ℓ : Fin d, MemBesov s p q (realLpToDist (u ℓ))) →
          MemBesov s p q (compDist F hF.continuous u))) := by
  obtain ⟨Cp, hCp_mono, hCp_nn, hCp⟩ := paralinearization_error_le (n := n) hF hF0 hs hr
  obtain ⟨Cm, hCm_mono, hCm_nn, hCm⟩ := moser_composition_le (n := n) hF hF0 hs
  refine ⟨⟨Cp, hCp_mono, hCp_nn, fun {p q} _ _ u hu_r => ?_⟩,
    ⟨Cm, hCm_mono, hCm_nn, fun {p q} _ _ u => ?_⟩⟩
  · have hle := hCp (p := p) (q := q) u hu_r
    exact ⟨hle, fun hu_s =>
      lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.sum_lt_top.mpr fun ℓ _ => hu_s ℓ))⟩
  · have hle := hCm (p := p) (q := q) u
    exact ⟨hle, fun hu_s =>
      lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.sum_lt_top.mpr fun ℓ _ => hu_s ℓ))⟩

end BotgeAnalysis3Lean.Paradifferential
