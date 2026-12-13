/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.LatticeAnimals
public import BotgeAnalysisLean.PolymerODE
public import BotgeAnalysisLean.SU3DElitzur
public import BotgeAnalysisLean.SU3WeylFormula

/-!
# D-Dimensional SU(3) Polymer Expansion, Kotecký–Preiss Convergence, and Free Energy

Constructs the convergent strong-coupling polymer gas for `D`-dimensional `SU(3)` Wilson lattice
gauge theory (`thm:su3d-polymer`):
1. Plaquette fluctuation weight `su3dPlaqFluct β U = exp((β/3) Re Tr U) / z₁(β) - 1`,
   strong-coupling parameter `su3dEta β = exp(β) / z₁(β) - 1`, zero-mean property, and
   convexity bound
   `su3PlaqZ β ≤ cosh β` giving `|su3dPlaqFluct β U| ≤ su3dEta β` for `0 ≤ β`.
2. Vanishing of Haar integrals with a dangling link (`su3d_integral_eq_zero_of_dangling`) and
   product-Haar factorization across link-disjoint polymer supports.
3. Connected closed polymer space `ClosedPolymerD D L`, link-sharing incompatibility
   `plaqPolyIncompat`, exact partition identity `su3d_partition_eq_polymerZ`, and Kotecký–Preiss
   criterion `su3d_kotecky_preiss` (`α = 1/2`, `r_max = 4/5`) under
   `5 * plaqMaxDeg D * exp(1/2) * su3dEta β ≤ 1` (`D ≥ 3`, `L ≥ 3`).
4. Volume-uniform `O(η(β)^6)` free-energy deviation bound `su3d_free_energy_deviation_bound` via
   `closed_polymer_card_ge_six` and `polymerZ_log_bound`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix MeasureTheory
open scoped BigOperators

section SU3DPolymer

/-! ### Strong-Coupling Plaquette Parameter `η(β)` and Convexity Bound -/

/-- Strong-coupling expansion parameter `η(β) = exp(β) / z₁(β) - 1`. -/
noncomputable def su3dEta (β : ℝ) : ℝ :=
  Real.exp β / su3PlaqZ β - 1

/-- Centered plaquette fluctuation weight `f_p(U) = exp((β/3) Re Tr U) / z₁(β) - 1`. -/
noncomputable def su3dPlaqFluct (β : ℝ) (U : SU3) : ℝ :=
  su3HaarPlaqWeight β U / su3PlaqZ β - 1

theorem continuous_su3dPlaqFluct (β : ℝ) : Continuous (su3dPlaqFluct β) :=
  (continuous_su3HaarPlaqWeight β).div_const _ |>.sub continuous_const

theorem su3dPlaqFluct_conj (β : ℝ) (Q U : SU3) :
    su3dPlaqFluct β (Q * U * Q⁻¹) = su3dPlaqFluct β U := by
  simp only [su3dPlaqFluct, su3HaarPlaqWeight_conj]

theorem su3dPlaqFluct_mul_comm (β : ℝ) (A B : SU3) :
    su3dPlaqFluct β (A * B) = su3dPlaqFluct β (B * A) := by
  unfold su3dPlaqFluct su3HaarPlaqWeight
  have htr : (A * B).mat.trace = (B * A).mat.trace := by
    rw [SU3.mat_mul, SU3.mat_mul, Matrix.trace_mul_comm]
  rw [htr]

theorem su3dPlaqFluct_inv (β : ℝ) (U : SU3) :
    su3dPlaqFluct β U⁻¹ = su3dPlaqFluct β U := by
  simp only [su3dPlaqFluct, su3HaarPlaqWeight_inv]

theorem integral_su3Haar_trace_re_eq_zero :
    ∫ G : SU3, G.mat.trace.re ∂su3Haar = 0 := by
  have hc := integral_su3Haar_trace_mul_left (1 : SU3)
  simp only [mul_one] at hc
  have hint : Integrable (fun G : SU3 => G.mat.trace) su3Haar :=
    SU3.continuous_trace.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (∫ G : SU3, G.mat.trace ∂su3Haar).re = ∫ G : SU3, G.mat.trace.re ∂su3Haar := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    rfl
  rw [← hre, hc, Complex.zero_re]

theorem integral_su3dPlaqFluct_eq_zero (β : ℝ) :
    ∫ U : SU3, su3dPlaqFluct β U ∂su3Haar = 0 := by
  unfold su3dPlaqFluct
  have hint : Integrable (fun U : SU3 => su3HaarPlaqWeight β U / su3PlaqZ β) su3Haar :=
    ((continuous_su3HaarPlaqWeight β).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hint (integrable_const _), integral_div, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  change su3HaarPlaqZ β / su3PlaqZ β - 1 = 0
  rw [su3HaarPlaqZ_eq_su3PlaqZ, div_self (su3PlaqZ_pos β).ne', sub_self]

theorem one_le_su3dPlaqZ (β : ℝ) : 1 ≤ su3PlaqZ β := by
  rw [← su3HaarPlaqZ_eq_su3PlaqZ]
  unfold su3HaarPlaqZ su3HaarPlaqWeight
  have hint1 : Integrable (fun U : SU3 => 1 + (β / 3) * U.mat.trace.re) su3Haar :=
    (continuous_const.add (continuous_const.mul
      (Complex.continuous_re.comp SU3.continuous_trace))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun U : SU3 => Real.exp ((β / 3) * U.mat.trace.re)) su3Haar :=
    (continuous_su3HaarPlaqWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : ∫ U : SU3, (1 + (β / 3) * U.mat.trace.re) ∂su3Haar ≤
      ∫ U : SU3, Real.exp ((β / 3) * U.mat.trace.re) ∂su3Haar :=
    integral_mono hint1 hint2 fun U => by
      rw [add_comm]
      exact Real.add_one_le_exp _
  have hlin : ∫ U : SU3, (1 + (β / 3) * U.mat.trace.re) ∂su3Haar = 1 := by
    have hi_re : Integrable (fun U : SU3 => (β / 3) * U.mat.trace.re) su3Haar :=
      (continuous_const.mul (Complex.continuous_re.comp
        SU3.continuous_trace)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add (integrable_const _) hi_re, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, mul_one, integral_const_mul,
      integral_su3Haar_trace_re_eq_zero, mul_zero, add_zero]
  linarith

theorem su3PlaqZ_le_exp_abs (β : ℝ) : su3PlaqZ β ≤ Real.exp |β| := by
  rw [← su3HaarPlaqZ_eq_su3PlaqZ]
  unfold su3HaarPlaqZ su3HaarPlaqWeight
  have hint : Integrable (fun U : SU3 => Real.exp ((β / 3) * U.mat.trace.re)) su3Haar :=
    (continuous_su3HaarPlaqWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : SU3, Real.exp ((β / 3) * U.mat.trace.re) ≤ Real.exp |β| := fun U => by
    refine Real.exp_le_exp.mpr ?_
    have htr : |U.mat.trace.re| ≤ 3 := U.abs_trace_re_le_three_d
    calc
      (β / 3) * U.mat.trace.re ≤ |(β / 3) * U.mat.trace.re| := le_abs_self _
      _ = (|β| / 3) * |U.mat.trace.re| := by
            rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ (|β| / 3) * 3 := mul_le_mul_of_nonneg_left htr (by positivity)
      _ = |β| := by ring
  have hmono := integral_mono hint (integrable_const _) hpt
  simpa [Measure.real] using hmono

theorem su3PlaqZ_le_cosh (β : ℝ) : su3PlaqZ β ≤ Real.cosh β := by
  rw [← su3HaarPlaqZ_eq_su3PlaqZ]
  unfold su3HaarPlaqZ su3HaarPlaqWeight
  have hpt : ∀ U : SU3,
      Real.exp ((β / 3) * U.mat.trace.re) ≤
        Real.cosh β + ((1 / 3 : ℝ) * U.mat.trace.re) * Real.sinh β := fun U => by
    let t : ℝ := (1 / 3 : ℝ) * U.mat.trace.re
    have ht : |t| ≤ 1 := by
      dsimp [t]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      linarith [U.abs_trace_re_le_three_d]
    have htb : -1 ≤ t ∧ t ≤ 1 := abs_le.mp ht
    have hconv := convexOn_exp.2 (Set.mem_univ (-β)) (Set.mem_univ β)
      (by linarith : (0 : ℝ) ≤ (1 - t) / 2) (by linarith : (0 : ℝ) ≤ (1 + t) / 2)
      (by ring : (1 - t) / 2 + (1 + t) / 2 = 1)
    have harg : (1 - t) / 2 * (-β) + (1 + t) / 2 * β = (β / 3) * U.mat.trace.re := by
      dsimp [t]; ring
    have hrhs : (1 - t) / 2 * Real.exp (-β) + (1 + t) / 2 * Real.exp β =
        Real.cosh β + t * Real.sinh β := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    simp only [smul_eq_mul] at hconv
    rw [harg, hrhs] at hconv
    exact hconv
  have hi1 : Integrable (fun U : SU3 => Real.exp ((β / 3) * U.mat.trace.re)) su3Haar :=
    (continuous_su3HaarPlaqWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun U : SU3 =>
      Real.cosh β + ((1 / 3 : ℝ) * U.mat.trace.re) * Real.sinh β) su3Haar :=
    (continuous_const.add ((continuous_const.mul
      (Complex.continuous_re.comp SU3.continuous_trace)).mul
      continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono hi1 hi2 hpt
  have hi_re : Integrable (fun U : SU3 =>
      ((1 / 3 : ℝ) * U.mat.trace.re) * Real.sinh β) su3Haar :=
    ((continuous_const.mul (Complex.continuous_re.comp
      SU3.continuous_trace)).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlin : ∫ U : SU3, (Real.cosh β + ((1 / 3 : ℝ) * U.mat.trace.re) * Real.sinh β) ∂su3Haar =
      Real.cosh β := by
    rw [integral_add (integrable_const _) hi_re, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul, integral_mul_const, integral_const_mul,
      integral_su3Haar_trace_re_eq_zero]
    ring
  linarith

theorem su3dEta_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ su3dEta β := by
  unfold su3dEta
  have hz := su3PlaqZ_pos β
  have hle : su3PlaqZ β ≤ Real.exp β := by
    simpa [abs_of_nonneg hβ] using su3PlaqZ_le_exp_abs β
  rw [sub_nonneg, one_le_div hz]
  exact hle

theorem abs_su3dPlaqFluct_le {β : ℝ} (hβ : 0 ≤ β) (U : SU3) :
    |su3dPlaqFluct β U| ≤ su3dEta β := by
  unfold su3dPlaqFluct su3dEta
  have hz : 0 < su3PlaqZ β := su3PlaqZ_pos β
  have htr : |U.mat.trace.re| ≤ 3 := U.abs_trace_re_le_three_d
  have harg : -β ≤ (β / 3) * U.mat.trace.re ∧ (β / 3) * U.mat.trace.re ≤ β := by
    rcases abs_le.mp htr with ⟨hlo, hhi⟩
    constructor <;> nlinarith
  have hw_lo : Real.exp (-β) ≤ su3HaarPlaqWeight β U := Real.exp_le_exp.mpr harg.1
  have hw_hi : su3HaarPlaqWeight β U ≤ Real.exp β := Real.exp_le_exp.mpr harg.2
  have hcosh : 2 * su3PlaqZ β ≤ Real.exp β + Real.exp (-β) := by
    have h := su3PlaqZ_le_cosh β
    rw [Real.cosh_eq] at h
    linarith
  rw [abs_le]
  constructor
  · have hdiv1 : -(Real.exp β / su3PlaqZ β - 1) ≤ Real.exp (-β) / su3PlaqZ β - 1 := by
      have h1 : (2 : ℝ) ≤ Real.exp β / su3PlaqZ β + Real.exp (-β) / su3PlaqZ β := by
        calc
          (2 : ℝ) = (2 * su3PlaqZ β) / su3PlaqZ β := by field_simp [hz.ne']
          _ ≤ (Real.exp β + Real.exp (-β)) / su3PlaqZ β :=
                div_le_div_of_nonneg_right hcosh hz.le
          _ = Real.exp β / su3PlaqZ β + Real.exp (-β) / su3PlaqZ β := add_div _ _ _
      linarith
    exact hdiv1.trans (sub_le_sub_right (div_le_div_of_nonneg_right hw_lo hz.le) 1)
  · exact sub_le_sub_right (div_le_div_of_nonneg_right hw_hi hz.le) 1

/-! ### Link-Haar Factorization and Vanishing on Dangling Links -/

private noncomputable def singleLinkLeftMul {D : ℕ} {L : Fin D → ℕ} (e₀ : LinkD D L)
    (G : SU3) (U : LinkConfigD D L) : LinkConfigD D L :=
  fun e => if e = e₀ then G * U e else U e

private theorem continuous_singleLinkLeftMul {D : ℕ} {L : Fin D → ℕ} (e₀ : LinkD D L) :
    Continuous (fun p : SU3 × LinkConfigD D L => singleLinkLeftMul e₀ p.1 p.2) := by
  refine continuous_pi fun e => ?_
  unfold singleLinkLeftMul
  by_cases he : e = e₀
  · subst he
    simp only [↓reduceIte]
    exact continuous_fst.mul ((continuous_apply e).comp continuous_snd)
  · simp only [he, ↓reduceIte]
    exact (continuous_apply e).comp continuous_snd

private theorem measurePreserving_singleLinkLeftMul {D : ℕ} {L : Fin D → ℕ}
    (e₀ : LinkD D L) (G : SU3) :
    MeasurePreserving (singleLinkLeftMul e₀ G) (linkHaarD D L) (linkHaarD D L) := by
  let φ : LinkD D L → SU3 → SU3 := fun e x => if e = e₀ then G * x else x
  have hφ : ∀ e, MeasurePreserving (φ e) su3Haar su3Haar := fun e => by
    by_cases he : e = e₀
    · simpa [φ, he] using measurePreserving_su3Haar_mul_left G
    · simp only [φ, he, ↓reduceIte]
      change MeasurePreserving id su3Haar su3Haar
      exact MeasurePreserving.id su3Haar
  have hm : Measurable (singleLinkLeftMul e₀ G) :=
    measurable_pi_iff.mpr fun e => (hφ e).measurable.comp (measurable_pi_apply e)
  refine ⟨hm, (Measure.pi_eq fun E hE => ?_).symm⟩
  unfold linkHaarD
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hE)]
  have hpre : singleLinkLeftMul e₀ G ⁻¹' Set.univ.pi E =
      Set.univ.pi fun e => φ e ⁻¹' E e := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    rfl
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun e _ => (hφ e).measure_preimage (hE e).nullMeasurableSet

theorem plaquetteD_eq_of_links_eq {D : ℕ} {L : Fin D → ℕ} {p : PlaqD D L}
    {U V : LinkConfigD D L} (h : ∀ e ∈ plaqLinks p, U e = V e) :
    plaquetteD U p = plaquetteD V p := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  unfold plaquetteD
  dsimp only
  have h1 : U (x, μ) = V (x, μ) := h _ (by simp [plaqLinks])
  have h2 : U (stepSucc x μ, ν) = V (stepSucc x μ, ν) := h _ (by simp [plaqLinks])
  have h3 : U (stepSucc x ν, μ) = V (stepSucc x ν, μ) := h _ (by simp [plaqLinks])
  have h4 : U (x, ν) = V (x, ν) := h _ (by simp [plaqLinks])
  rw [h1, h2, h3, h4]

private theorem plaquetteD_singleLinkLeftMul_out {D : ℕ} {L : Fin D → ℕ} (e₀ : LinkD D L)
    (G : SU3) (U : LinkConfigD D L) {p : PlaqD D L} (he : e₀ ∉ plaqLinks p) :
    plaquetteD (singleLinkLeftMul e₀ G U) p = plaquetteD U p := by
  refine plaquetteD_eq_of_links_eq fun e hep => ?_
  have hne : e ≠ e₀ := fun h => he (h ▸ hep)
  simp [singleLinkLeftMul, hne]

private theorem integral_su3dPlaqFluct_singleLink_zero {D : ℕ} {L : Fin D → ℕ}
    (hL : ∀ α, 2 ≤ L α) (β : ℝ) (p₀ : PlaqD D L) (e₀ : LinkD D L) (he₀ : e₀ ∈ plaqLinks p₀)
    (U : LinkConfigD D L) :
    ∫ G : SU3, su3dPlaqFluct β (plaquetteD (singleLinkLeftMul e₀ G U) p₀) ∂su3Haar = 0 := by
  rcases p₀ with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  have hne : μ ≠ ν := Fin.ne_of_lt hμν
  have hsμ : stepSucc x μ ≠ x := stepSucc_ne_self x μ (hL μ)
  have hsν : stepSucc x ν ≠ x := stepSucc_ne_self x ν (hL ν)
  have h_mul : ∀ V : SU3, ∫ G : SU3, su3dPlaqFluct β (G * V) ∂su3Haar = 0 := fun V => by
    have hmp := measurePreserving_su3Haar_mul_right V
    have hm : AEMeasurable (fun G : SU3 => G * V) su3Haar :=
      (continuous_id.mul continuous_const).measurable.aemeasurable
    have hf : AEStronglyMeasurable (su3dPlaqFluct β)
        (Measure.map (fun G : SU3 => G * V) su3Haar) :=
      (continuous_su3dPlaqFluct β).measurable.aestronglyMeasurable
    have heq : (∫ G : SU3, su3dPlaqFluct β (G * V) ∂su3Haar) =
        ∫ x : SU3, su3dPlaqFluct β x ∂su3Haar := by
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hm hf).symm
    rw [heq, integral_su3dPlaqFluct_eq_zero β]
  have h_inv_mul : ∀ V : SU3, ∫ G : SU3, su3dPlaqFluct β (G⁻¹ * V) ∂su3Haar = 0 := fun V => by
    have hmp := measurePreserving_su3Haar_inv
    have hm : AEMeasurable (fun G : SU3 => G⁻¹) su3Haar :=
      continuous_inv.measurable.aemeasurable
    have hf : AEStronglyMeasurable (fun G : SU3 => su3dPlaqFluct β (G * V))
        (Measure.map (fun G : SU3 => G⁻¹) su3Haar) :=
      ((continuous_su3dPlaqFluct β).comp
        (continuous_id.mul continuous_const)).measurable.aestronglyMeasurable
    have heq : (∫ G : SU3, su3dPlaqFluct β (G⁻¹ * V) ∂su3Haar) =
        ∫ G : SU3, su3dPlaqFluct β (G * V) ∂su3Haar := by
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hm hf).symm
    rw [heq, h_mul V]
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at he₀
  rcases he₀ with rfl | rfl | rfl | rfl
  · have hpt : ∀ G : SU3,
        su3dPlaqFluct β (plaquetteD (singleLinkLeftMul (x, μ) G U) (x, ⟨(μ, ν), hμν⟩)) =
          su3dPlaqFluct β (G * plaquetteD U (x, ⟨(μ, ν), hμν⟩)) := fun G => by
      have hn1 : (stepSucc x μ, ν) ≠ (x, μ) := fun h => hne (congrArg Prod.snd h).symm
      have hn2 : (stepSucc x ν, μ) ≠ (x, μ) := fun h => hsν (congrArg Prod.fst h)
      have hn3 : (x, ν) ≠ (x, μ) := fun h => hne (congrArg Prod.snd h).symm
      unfold plaquetteD singleLinkLeftMul
      dsimp only
      simp only [↓reduceIte, hn1, hn2, hn3, mul_assoc]
    simp_rw [hpt]
    exact h_mul _
  · have hpt : ∀ G : SU3,
        su3dPlaqFluct β
            (plaquetteD (singleLinkLeftMul (stepSucc x μ, ν) G U) (x, ⟨(μ, ν), hμν⟩)) =
          su3dPlaqFluct β (G * (U (stepSucc x μ, ν) * (U (stepSucc x ν, μ))⁻¹ * (U (x, ν))⁻¹ *
            U (x, μ))) := fun G => by
      have hn1 : (x, μ) ≠ (stepSucc x μ, ν) := fun h => hne (congrArg Prod.snd h)
      have hn2 : (stepSucc x ν, μ) ≠ (stepSucc x μ, ν) := fun h => hne (congrArg Prod.snd h)
      have hn3 : (x, ν) ≠ (stepSucc x μ, ν) := fun h => hsμ (congrArg Prod.fst h).symm
      unfold plaquetteD singleLinkLeftMul
      dsimp only
      simp only [↓reduceIte, hn1, hn2, hn3]
      have hassoc :
          U (x, μ) * (G * U (stepSucc x μ, ν)) * (U (stepSucc x ν, μ))⁻¹ * (U (x, ν))⁻¹ =
            U (x, μ) * (G * (U (stepSucc x μ, ν) * (U (stepSucc x ν, μ))⁻¹ * (U (x, ν))⁻¹)) := by
        simp only [mul_assoc]
      rw [hassoc, su3dPlaqFluct_mul_comm]
      congr 1; simp only [mul_assoc]
    simp_rw [hpt]
    exact h_mul _
  · have hpt : ∀ G : SU3,
        su3dPlaqFluct β
            (plaquetteD (singleLinkLeftMul (stepSucc x ν, μ) G U) (x, ⟨(μ, ν), hμν⟩)) =
          su3dPlaqFluct β (G⁻¹ * ((U (x, ν))⁻¹ * U (x, μ) * U (stepSucc x μ, ν) *
            (U (stepSucc x ν, μ))⁻¹)) := fun G => by
      have hn1 : (x, μ) ≠ (stepSucc x ν, μ) := fun h => hsν (congrArg Prod.fst h).symm
      have hn2 : (stepSucc x μ, ν) ≠ (stepSucc x ν, μ) := fun h => hne (congrArg Prod.snd h).symm
      have hn3 : (x, ν) ≠ (stepSucc x ν, μ) := fun h => hne (congrArg Prod.snd h).symm
      unfold plaquetteD singleLinkLeftMul
      dsimp only
      simp only [↓reduceIte, hn1, hn2, hn3, _root_.mul_inv_rev]
      have hassoc :
          U (x, μ) * U (stepSucc x μ, ν) * ((U (stepSucc x ν, μ))⁻¹ * G⁻¹) * (U (x, ν))⁻¹ =
            (U (x, μ) * U (stepSucc x μ, ν) * (U (stepSucc x ν, μ))⁻¹) * (G⁻¹ * (U (x, ν))⁻¹) := by
        simp only [mul_assoc]
      rw [hassoc, su3dPlaqFluct_mul_comm]
      have hassoc2 :
          G⁻¹ * (U (x, ν))⁻¹ * (U (x, μ) * U (stepSucc x μ, ν) * (U (stepSucc x ν, μ))⁻¹) =
            G⁻¹ * ((U (x, ν))⁻¹ * U (x, μ) * U (stepSucc x μ, ν) * (U (stepSucc x ν, μ))⁻¹) := by
        simp only [mul_assoc]
      rw [hassoc2]
    simp_rw [hpt]
    exact h_inv_mul _
  · have hpt : ∀ G : SU3,
        su3dPlaqFluct β (plaquetteD (singleLinkLeftMul (x, ν) G U) (x, ⟨(μ, ν), hμν⟩)) =
          su3dPlaqFluct β (G⁻¹ * (U (x, μ) * U (stepSucc x μ, ν) * (U (stepSucc x ν, μ))⁻¹ *
            (U (x, ν))⁻¹)) := fun G => by
      have hn1 : (x, μ) ≠ (x, ν) := fun h => hne (congrArg Prod.snd h)
      have hn2 : (stepSucc x μ, ν) ≠ (x, ν) := fun h => hsμ (congrArg Prod.fst h)
      have hn3 : (stepSucc x ν, μ) ≠ (x, ν) := fun h => hne (congrArg Prod.snd h)
      unfold plaquetteD singleLinkLeftMul
      dsimp only
      simp only [↓reduceIte, hn1, hn2, hn3, _root_.mul_inv_rev]
      have hassoc :
          U (x, μ) * U (stepSucc x μ, ν) * (U (stepSucc x ν, μ))⁻¹ * ((U (x, ν))⁻¹ * G⁻¹) =
            (U (x, μ) * U (stepSucc x μ, ν) * (U (stepSucc x ν, μ))⁻¹ * (U (x, ν))⁻¹) * G⁻¹ := by
        simp only [mul_assoc]
      rw [hassoc, su3dPlaqFluct_mul_comm]
    simp_rw [hpt]
    exact h_inv_mul _

/-- If `P` has a link belonging to strictly fewer than `2` plaquettes of `P` (a dangling link),
the Haar integral of `∏_{p ∈ P} su3dPlaqFluct β (plaquetteD U p)` vanishes on `2 ≤ L α`. -/
theorem su3d_integral_eq_zero_of_dangling {D : ℕ} {L : Fin D → ℕ} (hL : ∀ α, 2 ≤ L α)
    (β : ℝ) {P : Finset (PlaqD D L)} (hdang : ¬ NoDanglingLinks P) :
    ∫ U : LinkConfigD D L, (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L = 0 := by
  unfold NoDanglingLinks at hdang
  push Not at hdang
  rcases hdang with ⟨e₀, ⟨p₀, hp₀, he₀⟩, hlt⟩
  have huniq : ∀ q ∈ P, e₀ ∈ plaqLinks q → q = p₀ := fun q hq heq => by
    by_contra hne
    have hsub : ({p₀, q} : Finset (PlaqD D L)) ⊆ P.filter fun p => e₀ ∈ plaqLinks p := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact Finset.mem_filter.mpr ⟨hp₀, he₀⟩
      · rw [Finset.mem_singleton] at hr; subst hr; exact Finset.mem_filter.mpr ⟨hq, heq⟩
    have h2 : ({p₀, q} : Finset (PlaqD D L)).card = 2 := by
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr (Ne.symm hne)),
        Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    omega
  have hcont : Continuous (fun U : LinkConfigD D L =>
      ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) :=
    continuous_finsetProd P fun p _ => (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD p)
  have hshift : ∀ G : SU3,
      (∫ U : LinkConfigD D L, (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L) =
        ∫ U : LinkConfigD D L,
          (∏ p ∈ P, su3dPlaqFluct β (plaquetteD (singleLinkLeftMul e₀ G U) p)) ∂linkHaarD D L :=
    fun G => by
      have hmp := measurePreserving_singleLinkLeftMul (D := D) (L := L) e₀ G
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable hcont.measurable.aestronglyMeasurable
  have havg :
      (∫ U : LinkConfigD D L, (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L) =
        ∫ G : SU3, ∫ U : LinkConfigD D L,
          (∏ p ∈ P, su3dPlaqFluct β (plaquetteD (singleLinkLeftMul e₀ G U) p))
          ∂linkHaarD D L ∂su3Haar := by
    have hc : (∫ _G : SU3, ∫ U : LinkConfigD D L,
        (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L ∂su3Haar) =
        ∫ U : LinkConfigD D L, (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L := by
      simp [Measure.real]
    rw [← hc]
    exact integral_congr_ae (ae_of_all _ hshift)
  have hcont_prod : Continuous (fun q : SU3 × LinkConfigD D L =>
      ∏ p ∈ P, su3dPlaqFluct β (plaquetteD (singleLinkLeftMul e₀ q.1 q.2) p)) :=
    continuous_finsetProd P fun p _ =>
      (continuous_su3dPlaqFluct β).comp ((continuous_plaquetteD p).comp
        (continuous_singleLinkLeftMul e₀))
  have hint_prod : Integrable (fun q : SU3 × LinkConfigD D L =>
      ∏ p ∈ P, su3dPlaqFluct β (plaquetteD (singleLinkLeftMul e₀ q.1 q.2) p))
      (su3Haar.prod (linkHaarD D L)) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [havg, integral_integral_swap hint_prod]
  refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
  rw [Pi.zero_apply]
  have hpt_eq : ∀ G : SU3,
      (∏ p ∈ P, su3dPlaqFluct β (plaquetteD (singleLinkLeftMul e₀ G U) p)) =
        (∏ p ∈ P.erase p₀, su3dPlaqFluct β (plaquetteD U p)) *
          su3dPlaqFluct β (plaquetteD (singleLinkLeftMul e₀ G U) p₀) := fun G => by
    rw [← Finset.prod_erase_mul P _ hp₀]
    have hrest : (∏ p ∈ P.erase p₀,
        su3dPlaqFluct β (plaquetteD (singleLinkLeftMul e₀ G U) p)) =
        ∏ p ∈ P.erase p₀, su3dPlaqFluct β (plaquetteD U p) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      rcases Finset.mem_erase.mp hq with ⟨hq_ne, hqP⟩
      have hnot : e₀ ∉ plaqLinks q := fun he => hq_ne (huniq q hqP he)
      rw [plaquetteD_singleLinkLeftMul_out e₀ G U hnot]
    rw [hrest]
  simp_rw [hpt_eq]
  rw [integral_const_mul, integral_su3dPlaqFluct_singleLink_zero hL β p₀ e₀ he₀ U, mul_zero]

/-! ### Link-Disjoint Product Haar Factorization -/

theorem integral_linkHaarD_mul_of_disjoint_support {D : ℕ} {L : Fin D → ℕ}
    (E : Finset (LinkD D L)) (f g : LinkConfigD D L → ℝ)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_supp : ∀ U V : LinkConfigD D L, (∀ e ∈ E, U e = V e) → f U = f V)
    (hg_supp : ∀ U V : LinkConfigD D L, (∀ e ∉ E, U e = V e) → g U = g V) :
    ∫ U : LinkConfigD D L, f U * g U ∂linkHaarD D L =
      (∫ U : LinkConfigD D L, f U ∂linkHaarD D L) *
        (∫ U : LinkConfigD D L, g U ∂linkHaarD D L) := by
  let p : LinkD D L → Prop := fun e => e ∈ E
  let π := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : LinkD D L => SU3) p
  let μE : Measure ({e // p e} → SU3) := Measure.pi fun _ => su3Haar
  let μEc : Measure ({e // ¬ p e} → SU3) := Measure.pi fun _ => su3Haar
  have : IsProbabilityMeasure μE := inferInstance
  have : IsProbabilityMeasure μEc := inferInstance
  have : CompactSpace ({e // p e} → SU3) := inferInstance
  have : CompactSpace ({e // ¬ p e} → SU3) := inferInstance
  have hmp : MeasurePreserving π (linkHaarD D L) (μE.prod μEc) := by
    dsimp only [μE, μEc]
    unfold linkHaarD
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : LinkD D L => su3Haar) p
  let extL : ({e // p e} → SU3) → LinkConfigD D L :=
    fun u e => if he : p e then u ⟨e, he⟩ else 1
  let extR : ({e // ¬ p e} → SU3) → LinkConfigD D L :=
    fun v e => if he : p e then 1 else v ⟨e, he⟩
  have hm1_cont : Continuous (fun u : {e // p e} → SU3 => f (extL u)) := by
    refine hf_cont.comp (continuous_pi fun e => ?_)
    by_cases he : p e
    · simp only [extL, he, ↓reduceDIte]; exact continuous_apply _
    · simp only [extL, he, ↓reduceDIte]; exact continuous_const
  have hm2_cont : Continuous (fun v : {e // ¬ p e} → SU3 => g (extR v)) := by
    refine hg_cont.comp (continuous_pi fun e => ?_)
    by_cases he : p e
    · simp only [extR, he, ↓reduceDIte]; exact continuous_const
    · simp only [extR, he, ↓reduceDIte]; exact continuous_apply _
  have hf_ext : ∀ U : LinkConfigD D L, f U = f (extL (π U).1) := fun U =>
    hf_supp U _ fun e he => by simp [extL, p, he, π]
  have hg_ext : ∀ U : LinkConfigD D L, g U = g (extR (π U).2) := fun U =>
    hg_supp U _ fun e he => by simp [extR, p, he, π]
  have hf_comp : ∫ U : LinkConfigD D L, f U ∂linkHaarD D L =
      ∫ u : {e // p e} → SU3, f (extL u) ∂μE := by
    let F : ({e // p e} → SU3) × ({e // ¬ p e} → SU3) → ℝ := fun q => f (extL q.1)
    have hF_meas : Measurable F := by
      have hm : Measurable extL := measurable_pi_iff.mpr fun e => by
        by_cases he : p e
        · simp only [extL, he, ↓reduceDIte]
          exact measurable_pi_apply (⟨e, he⟩ : {x // p x})
        · simp only [extL, he, ↓reduceDIte]; exact measurable_const
      exact hf_cont.measurable.comp (hm.comp measurable_fst)
    calc
      ∫ U : LinkConfigD D L, f U ∂linkHaarD D L
          = ∫ U : LinkConfigD D L, F (π U) ∂linkHaarD D L :=
            integral_congr_ae (ae_of_all _ fun U => hf_ext U)
      _ = ∫ q, F q ∂(μE.prod μEc) := by
            conv_rhs => rw [← hmp.map_eq]
            exact (integral_map π.measurable.aemeasurable hF_meas.aestronglyMeasurable).symm
      _ = ∫ u, f (extL u) ∂μE := by
            have hintF : Integrable F (μE.prod μEc) :=
              (hm1_cont.comp continuous_fst).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            rw [integral_prod _ hintF]
            refine integral_congr_ae (ae_of_all _ fun u => ?_)
            simp [F, Measure.real]
  have hg_comp : ∫ U : LinkConfigD D L, g U ∂linkHaarD D L =
      ∫ v : {e // ¬ p e} → SU3, g (extR v) ∂μEc := by
    let G : ({e // p e} → SU3) × ({e // ¬ p e} → SU3) → ℝ := fun q => g (extR q.2)
    have hG_meas : Measurable G := by
      have hm : Measurable extR := measurable_pi_iff.mpr fun e => by
        by_cases he : p e
        · simp only [extR, he, ↓reduceDIte]; exact measurable_const
        · simp only [extR, he, ↓reduceDIte]
          exact measurable_pi_apply (⟨e, he⟩ : {x // ¬ p x})
      exact hg_cont.measurable.comp (hm.comp measurable_snd)
    calc
      ∫ U : LinkConfigD D L, g U ∂linkHaarD D L
          = ∫ U : LinkConfigD D L, G (π U) ∂linkHaarD D L :=
            integral_congr_ae (ae_of_all _ fun U => hg_ext U)
      _ = ∫ q, G q ∂(μE.prod μEc) := by
            conv_rhs => rw [← hmp.map_eq]
            exact (integral_map π.measurable.aemeasurable hG_meas.aestronglyMeasurable).symm
      _ = ∫ v, g (extR v) ∂μEc := by
            have hintG : Integrable G (μE.prod μEc) :=
              (hm2_cont.comp continuous_snd).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            rw [integral_prod_symm _ hintG]
            refine integral_congr_ae (ae_of_all _ fun v => ?_)
            simp [G, Measure.real]
  let H : ({e // p e} → SU3) × ({e // ¬ p e} → SU3) → ℝ := fun q => f (extL q.1) * g (extR q.2)
  have hH_meas : Measurable H := by
    have hm1 : Measurable extL := measurable_pi_iff.mpr fun e => by
      by_cases he : p e
      · simp only [extL, he, ↓reduceDIte]
        exact measurable_pi_apply (⟨e, he⟩ : {x // p x})
      · simp only [extL, he, ↓reduceDIte]; exact measurable_const
    have hm2 : Measurable extR := measurable_pi_iff.mpr fun e => by
      by_cases he : p e
      · simp only [extR, he, ↓reduceDIte]; exact measurable_const
      · simp only [extR, he, ↓reduceDIte]
        exact measurable_pi_apply (⟨e, he⟩ : {x // ¬ p x})
    exact (hf_cont.measurable.comp (hm1.comp measurable_fst)).mul
      (hg_cont.measurable.comp (hm2.comp measurable_snd))
  have hi_mul := integral_prod_mul (μ := μE) (ν := μEc)
    (fun u => f (extL u)) (fun v => g (extR v))
  rw [hf_comp, hg_comp, ← hi_mul]
  calc
    ∫ U : LinkConfigD D L, f U * g U ∂linkHaarD D L
        = ∫ U : LinkConfigD D L, H (π U) ∂linkHaarD D L :=
          integral_congr_ae (ae_of_all _ fun U => by simp [H, hf_ext U, hg_ext U])
    _ = ∫ q, H q ∂(μE.prod μEc) := by
          conv_rhs => rw [← hmp.map_eq]
          exact (integral_map π.measurable.aemeasurable hH_meas.aestronglyMeasurable).symm

theorem integral_linkHaarD_finset_prod_of_disjoint_support {D : ℕ} {L : Fin D → ℕ}
    {ι : Type*} (S : Finset ι)
    (E : ι → Finset (LinkD D L)) (f : ι → LinkConfigD D L → ℝ)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (E a) (E b))
    (hcont : ∀ a ∈ S, Continuous (f a))
    (hsupp : ∀ a ∈ S, ∀ U V : LinkConfigD D L, (∀ e ∈ E a, U e = V e) → f a U = f a V) :
    ∫ U : LinkConfigD D L, (∏ a ∈ S, f a U) ∂linkHaarD D L =
      ∏ a ∈ S, ∫ U : LinkConfigD D L, f a U ∂linkHaarD D L := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, mul_one]
  | @insert a S ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hdisj' : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (E x) (E y) := fun x hx y hy hxy =>
      hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    have hcont' : ∀ x ∈ S, Continuous (f x) := fun x hx => hcont x (Finset.mem_insert_of_mem hx)
    have hsupp' : ∀ x ∈ S, ∀ U V, (∀ e ∈ E x, U e = V e) → f x U = f x V := fun x hx =>
      hsupp x (Finset.mem_insert_of_mem hx)
    have hprod_cont : Continuous (fun U : LinkConfigD D L => ∏ x ∈ S, f x U) :=
      continuous_finsetProd S fun x hx => hcont' x hx
    have hprod_supp : ∀ U V : LinkConfigD D L, (∀ e ∉ E a, U e = V e) →
        (∏ x ∈ S, f x U) = ∏ x ∈ S, f x V := fun U V hUV => by
      refine Finset.prod_congr rfl fun x hx => hsupp' x hx U V fun e he => hUV e ?_
      have hx_ne : a ≠ x := fun h => ha (h ▸ hx)
      have hd := hdisj a (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx) hx_ne
      exact Finset.disjoint_right.mp hd he
    rw [integral_linkHaarD_mul_of_disjoint_support (E a) (f a) (fun U => ∏ x ∈ S, f x U)
      (hcont a (Finset.mem_insert_self _ _)) hprod_cont (hsupp a (Finset.mem_insert_self _ _))
      hprod_supp, ih hdisj' hcont' hsupp']

/-! ### Closed Polymer Space and Component Decomposition -/

/-- Closed, connected polymer on the `D`-dimensional lattice plaquette graph. -/
abbrev ClosedPolymerD (D : ℕ) (L : Fin D → ℕ) : Type :=
  {P : Finset (PlaqD D L) //
    P.Nonempty ∧ IsConnectedOn (plaqSharesLink (D := D) (L := L)) P ∧ NoDanglingLinks P}

/-- Link-sharing polymer incompatibility: two polymers are incompatible iff they share a link. -/
def plaqPolyIncompat {D : ℕ} {L : Fin D → ℕ} (P Q : ClosedPolymerD D L) : Prop :=
  ∃ p ∈ P.1, ∃ q ∈ Q.1, plaqSharesLink p q

instance {D : ℕ} {L : Fin D → ℕ} : DecidableRel (plaqPolyIncompat (D := D) (L := L)) :=
  fun P Q => inferInstanceAs (Decidable (∃ p ∈ P.1, ∃ q ∈ Q.1, plaqSharesLink p q))

theorem plaqPolyIncompat_symm {D : ℕ} {L : Fin D → ℕ} (P Q : ClosedPolymerD D L)
    (h : plaqPolyIncompat P Q) : plaqPolyIncompat Q P := by
  rcases h with ⟨p, hp, q, hq, hpq⟩
  exact ⟨q, hq, p, hp, plaqSharesLink_symm hpq⟩

theorem plaqPolyIncompat_refl {D : ℕ} {L : Fin D → ℕ} (P : ClosedPolymerD D L) :
    plaqPolyIncompat P P := by
  rcases P.2.1 with ⟨p, hp⟩
  exact ⟨p, hp, p, hp, plaqSharesLink_refl p⟩

open scoped Classical in
/-- Finite set of all closed connected polymers on the `D`-dimensional lattice. -/
noncomputable def closedPolymers (D : ℕ) (L : Fin D → ℕ) : Finset (ClosedPolymerD D L) :=
  (((Finset.univ : Finset (PlaqD D L)).powerset.filter
    (fun S : Finset (PlaqD D L) =>
      S.Nonempty ∧ IsConnectedOn (plaqSharesLink (D := D) (L := L)) S ∧
        NoDanglingLinks S)).attach).image
    fun ⟨S, hS⟩ => ⟨S, (Finset.mem_filter.mp hS).2⟩

open scoped Classical in
theorem mem_closedPolymers {D : ℕ} {L : Fin D → ℕ} (C : ClosedPolymerD D L) :
    C ∈ closedPolymers D L := by
  refine Finset.mem_image.mpr ⟨⟨C.1, ?_⟩, Finset.mem_attach _ _, Subtype.eta C C.2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), C.2⟩

/-- Polymer activity `z(P) = ∫ ∏_{p ∈ P} su3dPlaqFluct β (plaquetteD U p) dU`. -/
noncomputable def su3dPolymerActivity {D : ℕ} {L : Fin D → ℕ} (β : ℝ)
    (P : ClosedPolymerD D L) : ℝ :=
  ∫ U : LinkConfigD D L, (∏ p ∈ P.1, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L

theorem abs_su3dPolymerActivity_le {D : ℕ} {L : Fin D → ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (P : ClosedPolymerD D L) :
    |su3dPolymerActivity β P| ≤ su3dEta β ^ P.1.card := by
  unfold su3dPolymerActivity
  have hint : Integrable (fun U : LinkConfigD D L =>
      ∏ p ∈ P.1, su3dPlaqFluct β (plaquetteD U p)) (linkHaarD D L) :=
    (continuous_finsetProd P.1 fun p _ =>
      (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : |∫ U : LinkConfigD D L,
        (∏ p ∈ P.1, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L| ≤
      ∫ U : LinkConfigD D L, |∏ p ∈ P.1, su3dPlaqFluct β (plaquetteD U p)| ∂linkHaarD D L := by
    calc
      |∫ U : LinkConfigD D L, (∏ p ∈ P.1, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L|
          = ‖∫ U : LinkConfigD D L,
              (∏ p ∈ P.1, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∫ U : LinkConfigD D L,
            ‖∏ p ∈ P.1, su3dPlaqFluct β (plaquetteD U p)‖ ∂linkHaarD D L :=
          norm_integral_le_integral_norm _
      _ = ∫ U : LinkConfigD D L,
            |∏ p ∈ P.1, su3dPlaqFluct β (plaquetteD U p)| ∂linkHaarD D L := by
          simp_rw [Real.norm_eq_abs]
  have h2 : ∫ U : LinkConfigD D L, |∏ p ∈ P.1, su3dPlaqFluct β (plaquetteD U p)| ∂linkHaarD D L ≤
      su3dEta β ^ P.1.card := by
    have hpt : ∀ U : LinkConfigD D L,
        |∏ p ∈ P.1, su3dPlaqFluct β (plaquetteD U p)| ≤ su3dEta β ^ P.1.card := fun U => by
      rw [Finset.abs_prod]
      calc
        ∏ p ∈ P.1, |su3dPlaqFluct β (plaquetteD U p)|
            ≤ ∏ _p ∈ P.1, su3dEta β :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                (fun p _ => abs_su3dPlaqFluct_le hβ _)
        _ = su3dEta β ^ P.1.card := by simp
    have hmono := integral_mono hint.abs (integrable_const _) hpt
    simpa [Measure.real, measure_univ, ENNReal.toReal_one] using hmono
  exact h1.trans h2

/-- Link-sharing adjacency restricted to plaquette subset `P`. -/
def restrictPlaqRel {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L)) :
    PlaqD D L → PlaqD D L → Prop :=
  fun a b => a ∈ P ∧ b ∈ P ∧ plaqSharesLink a b

theorem relP_symm {D : ℕ} {L : Fin D → ℕ} {P : Finset (PlaqD D L)} {a b : PlaqD D L}
    (h : Relation.ReflTransGen (restrictPlaqRel P) a b) :
    Relation.ReflTransGen (restrictPlaqRel P) b a := by
  induction h with
  | refl => exact .refl
  | @tail c d _ hcd ih =>
    exact Relation.ReflTransGen.head ⟨hcd.2.1, hcd.1, plaqSharesLink_symm hcd.2.2⟩ ih

open scoped Classical in
/-- Connected component of plaquette `p` inside `P`. -/
noncomputable def compIn {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L))
    (p : PlaqD D L) : Finset (PlaqD D L) :=
  P.filter fun q => Relation.ReflTransGen (restrictPlaqRel P) p q

open scoped Classical in
theorem mem_compIn_iff {D : ℕ} {L : Fin D → ℕ} {P : Finset (PlaqD D L)}
    {p q : PlaqD D L} :
    q ∈ compIn P p ↔ q ∈ P ∧ Relation.ReflTransGen (restrictPlaqRel P) p q := by
  simp [compIn]

theorem mem_compIn_self {D : ℕ} {L : Fin D → ℕ} {P : Finset (PlaqD D L)}
    {p : PlaqD D L} (hp : p ∈ P) : p ∈ compIn P p :=
  mem_compIn_iff.mpr ⟨hp, .refl⟩

theorem compIn_connected {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L))
    (p : PlaqD D L) :
    IsConnectedOn (plaqSharesLink (D := D) (L := L)) (compIn P p) := by
  intro u hu v hv
  rcases mem_compIn_iff.mp hu with ⟨_, hpu⟩
  rcases mem_compIn_iff.mp hv with ⟨_, hpv⟩
  have lift : ∀ {x y : PlaqD D L},
      Relation.ReflTransGen (restrictPlaqRel P) x y →
      Relation.ReflTransGen (restrictPlaqRel P) p x →
      Relation.ReflTransGen (restrictPlaqRel (compIn P p)) x y := by
    intro x y hxy hpx
    induction hxy with
    | refl => exact .refl
    | @tail a b hxa hab ih =>
      have hpa : Relation.ReflTransGen (restrictPlaqRel P) p a := hpx.trans hxa
      have hpb : Relation.ReflTransGen (restrictPlaqRel P) p b := hpa.tail hab
      exact ih.tail ⟨mem_compIn_iff.mpr ⟨hab.1, hpa⟩,
        mem_compIn_iff.mpr ⟨hab.2.1, hpb⟩, hab.2.2⟩
  have h1 : Relation.ReflTransGen (restrictPlaqRel (compIn P p)) u p :=
    lift (relP_symm hpu) hpu
  have h2 : Relation.ReflTransGen (restrictPlaqRel (compIn P p)) p v :=
    lift hpv .refl
  exact h1.trans h2

theorem compIn_closed {D : ℕ} {L : Fin D → ℕ} {P : Finset (PlaqD D L)}
    (hclosed : NoDanglingLinks P) (p : PlaqD D L) :
    NoDanglingLinks (compIn P p) := by
  intro e ⟨q, hq, heq⟩
  rcases mem_compIn_iff.mp hq with ⟨hqP, hpq⟩
  have hsub : P.filter (fun r => e ∈ plaqLinks r) ⊆
      (compIn P p).filter (fun r => e ∈ plaqLinks r) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrP, her⟩
    have hqr : plaqSharesLink q r := ⟨e, Finset.mem_inter.mpr ⟨heq, her⟩⟩
    have hpr : Relation.ReflTransGen (restrictPlaqRel P) p r := hpq.tail ⟨hqP, hrP, hqr⟩
    exact Finset.mem_filter.mpr ⟨mem_compIn_iff.mpr ⟨hrP, hpr⟩, her⟩
  exact (hclosed e ⟨q, hqP, heq⟩).trans (Finset.card_le_card hsub)

open scoped Classical in
/-- Connected closed-polymer components of a non-dangling plaquette set `P`. -/
noncomputable def closedCompsOf {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L))
    (hclosed : NoDanglingLinks P) : Finset (ClosedPolymerD D L) :=
  P.attach.image fun ⟨p, hp⟩ =>
    ⟨compIn P p, ⟨p, mem_compIn_self hp⟩, compIn_connected P p, compIn_closed hclosed p⟩

open scoped Classical in
theorem closedCompsOf_biUnion {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L))
    (hclosed : NoDanglingLinks P) :
    (closedCompsOf P hclosed).biUnion Subtype.val = P := by
  ext q
  simp only [Finset.mem_biUnion, closedCompsOf, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists]
  constructor
  · rintro ⟨_, _, ⟨p, hp, hC⟩, hq⟩
    have hCv : _ = compIn P p := congrArg Subtype.val hC.symm
    dsimp only at hCv
    rw [hCv] at hq
    exact (mem_compIn_iff.mp hq).1
  · intro hq
    refine ⟨compIn P q,
      ⟨⟨q, mem_compIn_self hq⟩, compIn_connected P q, compIn_closed hclosed q⟩,
      ⟨q, hq, rfl⟩, mem_compIn_self hq⟩

open scoped Classical in
theorem closedCompsOf_compat {D : ℕ} {L : Fin D → ℕ} (P : Finset (PlaqD D L))
    (hclosed : NoDanglingLinks P) :
    IsCompatSet (plaqPolyIncompat (D := D) (L := L)) (closedCompsOf P hclosed) := by
  intro C₁ hC₁ C₂ hC₂ hne hin
  simp only [closedCompsOf, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists] at hC₁ hC₂
  rcases hC₁ with ⟨p₁, hp₁, hC₁⟩
  rcases hC₂ with ⟨p₂, hp₂, hC₂⟩
  rcases hin with ⟨q₁, hq₁, q₂, hq₂, hsh⟩
  have hC1v : C₁.1 = compIn P p₁ := congrArg Subtype.val hC₁.symm
  have hC2v : C₂.1 = compIn P p₂ := congrArg Subtype.val hC₂.symm
  rw [hC1v] at hq₁
  rw [hC2v] at hq₂
  rcases mem_compIn_iff.mp hq₁ with ⟨hq₁P, hp₁q₁⟩
  rcases mem_compIn_iff.mp hq₂ with ⟨hq₂P, hp₂q₂⟩
  have hp₁₂ : Relation.ReflTransGen (restrictPlaqRel P) p₁ p₂ :=
    (hp₁q₁.tail ⟨hq₁P, hq₂P, hsh⟩).trans (relP_symm hp₂q₂)
  have heq_set : compIn P p₁ = compIn P p₂ := by
    ext r
    simp only [mem_compIn_iff]
    exact ⟨fun ⟨hr, h⟩ => ⟨hr, (relP_symm hp₁₂).trans h⟩, fun ⟨hr, h⟩ => ⟨hr, hp₁₂.trans h⟩⟩
  apply hne
  apply Subtype.ext
  change C₁.1 = C₂.1
  rw [hC1v, hC2v, heq_set]

open scoped Classical in
theorem biUnion_closed_and_comps {D : ℕ} {L : Fin D → ℕ}
    {S : Finset (ClosedPolymerD D L)}
    (hcompat : IsCompatSet (plaqPolyIncompat (D := D) (L := L)) S) :
    ∃ hcl : NoDanglingLinks (S.biUnion Subtype.val),
      closedCompsOf (S.biUnion Subtype.val) hcl = S := by
  let P := S.biUnion Subtype.val
  have hcl : NoDanglingLinks P := by
    intro e ⟨q, hqP, heq⟩
    rcases Finset.mem_biUnion.mp hqP with ⟨C, hCS, hqC⟩
    have hsub : C.1.filter (fun p => e ∈ plaqLinks p) ⊆ P.filter (fun p => e ∈ plaqLinks p) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrC, her⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨C, hCS, hrC⟩, her⟩
    exact (C.2.2.2 e ⟨q, hqC, heq⟩).trans (Finset.card_le_card hsub)
  refine ⟨hcl, ?_⟩
  have hcomp_eq : ∀ {C : ClosedPolymerD D L}, C ∈ S → ∀ q ∈ C.1, compIn P q = C.1 := by
    intro C hCS q hqC
    ext r
    simp only [mem_compIn_iff]
    constructor
    · rintro ⟨hrP, hqr⟩
      clear hrP
      induction hqr with
      | refl => exact hqC
      | @tail a b _ hab haC =>
        rcases Finset.mem_biUnion.mp hab.2.1 with ⟨C', hC'S, hbC'⟩
        by_cases heq : C = C'
        · subst heq; exact hbC'
        · exfalso
          exact hcompat C hCS C' hC'S heq ⟨a, haC, b, hbC', hab.2.2⟩
    · intro hrC
      refine ⟨Finset.mem_biUnion.mpr ⟨C, hCS, hrC⟩, ?_⟩
      have hconn := C.2.2.1 q hqC r hrC
      clear hrC
      induction hconn with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        exact ih.tail ⟨Finset.mem_biUnion.mpr ⟨C, hCS, hab.1⟩,
          Finset.mem_biUnion.mpr ⟨C, hCS, hab.2.1⟩, hab.2.2⟩
  ext C
  simp only [closedCompsOf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨q, hqP, hCeq⟩
    rcases Finset.mem_biUnion.mp hqP with ⟨C', hC'S, hqC'⟩
    have hCeqv : C.1 = compIn P q := congrArg Subtype.val hCeq.symm
    have hEq : C = C' := Subtype.ext (by change C.1 = C'.1; rw [hCeqv, hcomp_eq hC'S q hqC'])
    rwa [hEq]
  · intro hCS
    rcases C.2.1 with ⟨q, hqC⟩
    exact ⟨q, Finset.mem_biUnion.mpr ⟨C, hCS, hqC⟩, Subtype.ext (hcomp_eq hCS q hqC)⟩

/-! ### Exact Partition Identity and Strong-Coupling Kotecký–Preiss Convergence -/

open scoped Classical in
private noncomputable def closedPlaqSubsets (D : ℕ) (L : Fin D → ℕ) :
    Finset (Finset (PlaqD D L)) :=
  (Finset.univ : Finset (PlaqD D L)).powerset.filter NoDanglingLinks

open scoped Classical in
private theorem mem_closedPlaqSubsets {D : ℕ} {L : Fin D → ℕ} {P : Finset (PlaqD D L)} :
    P ∈ closedPlaqSubsets D L ↔ NoDanglingLinks P := by
  simp [closedPlaqSubsets]

/-- Exact `D`-dimensional lattice partition function normalized by `(su3PlaqZ β)^|PlaqD|` equals
the polymer partition function over `closedPolymers D L`. -/
theorem su3d_partition_eq_polymerZ {D : ℕ} {L : Fin D → ℕ} (hL : ∀ α, 2 ≤ L α) (β : ℝ) :
    (∫ U : LinkConfigD D L,
        Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) ∂linkHaarD D L) /
      su3PlaqZ β ^ Fintype.card (PlaqD D L) =
      polymerZ (plaqPolyIncompat (D := D) (L := L)) (su3dPolymerActivity β)
        (closedPolymers D L) := by
  have hz_pos : 0 < su3PlaqZ β := su3PlaqZ_pos β
  have hden_pos : 0 < su3PlaqZ β ^ Fintype.card (PlaqD D L) := pow_pos hz_pos _
  have hexp_prod : ∀ U : LinkConfigD D L,
      Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) /
        su3PlaqZ β ^ Fintype.card (PlaqD D L) =
      ∑ P ∈ (Finset.univ : Finset (PlaqD D L)).powerset,
        ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p) := by
    intro U
    have hact : -wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ) =
        ∑ p : PlaqD D L, (β / 3) * (plaquetteD U p).mat.trace.re := by
      unfold wilsonActionD
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [hact, Real.exp_sum, ← Finset.card_univ (α := PlaqD D L),
      ← Finset.prod_const (b := su3PlaqZ β) (s := Finset.univ), ← Finset.prod_div_distrib]
    have h1add : ∀ p : PlaqD D L,
        Real.exp ((β / 3) * (plaquetteD U p).mat.trace.re) / su3PlaqZ β =
          1 + su3dPlaqFluct β (plaquetteD U p) := fun p => by
      unfold su3dPlaqFluct su3HaarPlaqWeight; ring
    simp_rw [h1add, Finset.prod_one_add]
  have hint_P : ∀ P : Finset (PlaqD D L),
      Integrable (fun U : LinkConfigD D L => ∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p))
        (linkHaarD D L) := fun P =>
    (continuous_finsetProd P fun p _ =>
      (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlhs :
      (∫ U : LinkConfigD D L,
          Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) ∂linkHaarD D L) /
        su3PlaqZ β ^ Fintype.card (PlaqD D L) =
      ∑ P ∈ (Finset.univ : Finset (PlaqD D L)).powerset,
        ∫ U : LinkConfigD D L, (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L := by
    rw [← integral_div,
      integral_congr_ae (ae_of_all _ fun U => hexp_prod U),
      integral_finsetSum _ fun P _ => hint_P P]
  rw [hlhs]
  let closedPow := closedPlaqSubsets D L
  have hmem_closedPow : ∀ P : Finset (PlaqD D L), P ∈ closedPow ↔ NoDanglingLinks P :=
    fun _ => mem_closedPlaqSubsets
  have hsplit_dang :
      (∑ P ∈ (Finset.univ : Finset (PlaqD D L)).powerset,
        ∫ U : LinkConfigD D L, (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L) =
      ∑ P ∈ closedPow,
        ∫ U : LinkConfigD D L, (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L := by
    classical
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun P _ hPn => ?_
    have hnd : ¬ NoDanglingLinks P := fun hc => hPn ((hmem_closedPow P).mpr hc)
    exact su3d_integral_eq_zero_of_dangling hL β hnd
  rw [hsplit_dang]
  unfold polymerZ
  let : DecidablePred (IsCompatSet (plaqPolyIncompat (D := D) (L := L))) :=
    fun S => inferInstance
  refine Finset.sum_bij (fun P hP => closedCompsOf P ((hmem_closedPow P).mp hP)) ?_ ?_ ?_ ?_
  · intro P hP
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr fun C _ => mem_closedPolymers C,
        closedCompsOf_compat P ((hmem_closedPow P).mp hP)⟩
  · intro P₁ h₁ P₂ h₂ heq
    have hc₁ := (hmem_closedPow P₁).mp h₁
    have hc₂ := (hmem_closedPow P₂).mp h₂
    calc
      P₁ = (closedCompsOf P₁ hc₁).biUnion Subtype.val := (closedCompsOf_biUnion P₁ hc₁).symm
      _ = (closedCompsOf P₂ hc₂).biUnion Subtype.val := by rw [heq]
      _ = P₂ := closedCompsOf_biUnion P₂ hc₂
  · intro S hS
    have hcomp := (Finset.mem_filter.mp hS).2
    rcases biUnion_closed_and_comps hcomp with ⟨hcl, heq⟩
    exact ⟨S.biUnion Subtype.val, (hmem_closedPow _).mpr hcl, heq⟩
  · intro P hP
    have hc := (hmem_closedPow P).mp hP
    have hcomp := closedCompsOf_compat P hc
    let S := closedCompsOf P hc
    have hdisj_plaq : ∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁.1 C₂.1 := by
      intro C₁ h₁ C₂ h₂ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hcomp C₁ h₁ C₂ h₂ hne ⟨p, hp₁, p, hp₂, plaqSharesLink_refl p⟩
    have hprod_eq : ∀ U : LinkConfigD D L,
        (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) =
          ∏ C ∈ S, ∏ p ∈ C.1, su3dPlaqFluct β (plaquetteD U p) := fun U => by
      conv_lhs => rw [← closedCompsOf_biUnion P hc]
      exact Finset.prod_biUnion hdisj_plaq
    simp_rw [hprod_eq]
    have hdisj_links : ∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ →
        Disjoint (C₁.1.biUnion plaqLinks) (C₂.1.biUnion plaqLinks) := by
      intro C₁ h₁ C₂ h₂ hne
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_biUnion.mp he₁ with ⟨p, hp, hep⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨q, hq, heq⟩
      exact hcomp C₁ h₁ C₂ h₂ hne ⟨p, hp, q, hq, ⟨e, Finset.mem_inter.mpr ⟨hep, heq⟩⟩⟩
    have hcont_C : ∀ C ∈ S, Continuous (fun U : LinkConfigD D L =>
        ∏ p ∈ C.1, su3dPlaqFluct β (plaquetteD U p)) := fun C _ =>
      continuous_finsetProd C.1 fun p _ =>
        (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD p)
    have hsupp_C : ∀ C ∈ S, ∀ U V : LinkConfigD D L,
        (∀ e ∈ C.1.biUnion plaqLinks, U e = V e) →
        (∏ p ∈ C.1, su3dPlaqFluct β (plaquetteD U p)) =
          ∏ p ∈ C.1, su3dPlaqFluct β (plaquetteD V p) := fun C _ U V hUV => by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [plaquetteD_eq_of_links_eq fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)]
    exact integral_linkHaarD_finset_prod_of_disjoint_support S
      (fun C => C.1.biUnion plaqLinks)
      (fun C U => ∏ p ∈ C.1, su3dPlaqFluct β (plaquetteD U p))
      hdisj_links hcont_C hsupp_C

open scoped Classical in
/-- Restricted polymer-sum identity: for any allowed plaquette subset `Allow : Finset (PlaqD D L)`,
summing fluctuation integrals over closed plaquette subsets `P ⊆ Allow` (`NoDanglingLinks P`)
equals `polymerZ` over `closedPolymers` supported inside `Allow`. -/
theorem su3d_allow_sum_eq_polymerZ {D : ℕ} {L : Fin D → ℕ} (Allow : Finset (PlaqD D L))
    (β : ℝ) :
    ∑ P ∈ Allow.powerset.filter NoDanglingLinks,
        ∫ U : LinkConfigD D L, (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) ∂linkHaarD D L =
      polymerZ (plaqPolyIncompat (D := D) (L := L)) (su3dPolymerActivity β)
        ((closedPolymers D L).filter fun C => C.1 ⊆ Allow) := by
  let famP := Allow.powerset.filter NoDanglingLinks
  let ΛA := (closedPolymers D L).filter fun C => C.1 ⊆ Allow
  have hmem_famP : ∀ P : Finset (PlaqD D L), P ∈ famP ↔ P ⊆ Allow ∧ NoDanglingLinks P :=
    fun P => by simp [famP]
  unfold polymerZ
  let : DecidablePred (IsCompatSet (plaqPolyIncompat (D := D) (L := L))) :=
    fun S => inferInstance
  refine Finset.sum_bij (fun P hP => closedCompsOf P ((hmem_famP P).mp hP).2) ?_ ?_ ?_ ?_
  · intro P hP
    rcases (hmem_famP P).mp hP with ⟨hPA, hc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun C hC => ?_,
      closedCompsOf_compat P hc⟩
    refine Finset.mem_filter.mpr ⟨mem_closedPolymers C, ?_⟩
    have hsub : C.1 ⊆ (closedCompsOf P hc).biUnion Subtype.val := Finset.subset_biUnion_of_mem _ hC
    rw [closedCompsOf_biUnion P hc] at hsub
    exact hsub.trans hPA
  · intro P₁ h₁ P₂ h₂ heq
    have hc₁ := ((hmem_famP P₁).mp h₁).2
    have hc₂ := ((hmem_famP P₂).mp h₂).2
    calc
      P₁ = (closedCompsOf P₁ hc₁).biUnion Subtype.val := (closedCompsOf_biUnion P₁ hc₁).symm
      _ = (closedCompsOf P₂ hc₂).biUnion Subtype.val := by rw [heq]
      _ = P₂ := closedCompsOf_biUnion P₂ hc₂
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSsub, hcomp⟩
    rcases biUnion_closed_and_comps hcomp with ⟨hcl, heq⟩
    have hbi_sub : S.biUnion Subtype.val ⊆ Allow := Finset.biUnion_subset.mpr fun C hCS =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hSsub hCS)).2
    exact ⟨S.biUnion Subtype.val, (hmem_famP _).mpr ⟨hbi_sub, hcl⟩, heq⟩
  · intro P hP
    have hc := ((hmem_famP P).mp hP).2
    have hcomp := closedCompsOf_compat P hc
    let S := closedCompsOf P hc
    have hdisj_plaq : ∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → Disjoint C₁.1 C₂.1 := by
      intro C₁ h₁ C₂ h₂ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hcomp C₁ h₁ C₂ h₂ hne ⟨p, hp₁, p, hp₂, plaqSharesLink_refl p⟩
    have hprod_eq : ∀ U : LinkConfigD D L,
        (∏ p ∈ P, su3dPlaqFluct β (plaquetteD U p)) =
          ∏ C ∈ S, ∏ p ∈ C.1, su3dPlaqFluct β (plaquetteD U p) := fun U => by
      conv_lhs => rw [← closedCompsOf_biUnion P hc]
      exact Finset.prod_biUnion hdisj_plaq
    simp_rw [hprod_eq]
    have hdisj_links : ∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ →
        Disjoint (C₁.1.biUnion plaqLinks) (C₂.1.biUnion plaqLinks) := by
      intro C₁ h₁ C₂ h₂ hne
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_biUnion.mp he₁ with ⟨p, hp, hep⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨q, hq, heq⟩
      exact hcomp C₁ h₁ C₂ h₂ hne ⟨p, hp, q, hq, ⟨e, Finset.mem_inter.mpr ⟨hep, heq⟩⟩⟩
    have hcont_C : ∀ C ∈ S, Continuous (fun U : LinkConfigD D L =>
        ∏ p ∈ C.1, su3dPlaqFluct β (plaquetteD U p)) := fun C _ =>
      continuous_finsetProd C.1 fun p _ =>
        (continuous_su3dPlaqFluct β).comp (continuous_plaquetteD p)
    have hsupp_C : ∀ C ∈ S, ∀ U V : LinkConfigD D L,
        (∀ e ∈ C.1.biUnion plaqLinks, U e = V e) →
        (∏ p ∈ C.1, su3dPlaqFluct β (plaquetteD U p)) =
          ∏ p ∈ C.1, su3dPlaqFluct β (plaquetteD V p) := fun C _ U V hUV => by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [plaquetteD_eq_of_links_eq fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)]
    exact integral_linkHaarD_finset_prod_of_disjoint_support S
      (fun C => C.1.biUnion plaqLinks)
      (fun C U => ∏ p ∈ C.1, su3dPlaqFluct β (plaquetteD U p))
      hdisj_links hcont_C hsupp_C

open scoped Classical in
/-- Anchored geometric-series bound for connected plaquette subsets of size `≥ m + 1`. -/
theorem boundary_anchored_plaq_sum_ge_le {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D)
    [∀ μ, NeZero (L μ)] (B : Finset (PlaqD D L)) (q : ℝ) (m : ℕ)
    (hq0 : 0 ≤ q) (hq1 : 4 * (plaqMaxDeg D : ℝ) * q < 1) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (PlaqD D L) =>
        m + 1 ≤ S.card ∧ (S ∩ B).Nonempty ∧ IsConnectedOn plaqSharesLink S), q ^ S.card ≤
      (B.card : ℝ) * (q * (4 * (plaqMaxDeg D : ℝ) * q) ^ m /
        (1 - 4 * (plaqMaxDeg D : ℝ) * q)) := by
  have : ∀ μ, Nonempty (Fin (L μ)) := fun μ => Fin.pos_iff_nonempty.mp (NeZero.pos (L μ))
  let Δ := plaqMaxDeg D
  have hΔpos : 0 < Δ := by unfold Δ plaqMaxDeg; omega
  have hdeg : ∀ p : PlaqD D L,
      (Finset.univ.filter fun q' : PlaqD D L => q' ≠ p ∧ plaqSharesLink p q').card ≤ Δ :=
    fun p => plaq_neighbors_card_le hD p
  let anchorFam := Finset.univ.filter fun S : Finset (PlaqD D L) =>
    m + 1 ≤ S.card ∧ (S ∩ B).Nonempty ∧ IsConnectedOn plaqSharesLink S
  let slice (r : PlaqD D L) (n : ℕ) : Finset (Finset (PlaqD D L)) :=
    Finset.univ.filter fun S => r ∈ S ∧ S.card = n + 1 ∧ IsConnectedOn plaqSharesLink S
  let N := Fintype.card (PlaqD D L)
  have hcov : anchorFam ⊆ B.biUnion fun r => (Finset.Ico m (N + m)).biUnion (slice r) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, hge, hinter, hconn⟩
    rcases hinter with ⟨r, hr⟩
    rw [Finset.mem_inter] at hr
    have hcard_le : S.card ≤ N := Finset.card_le_univ S
    refine Finset.mem_biUnion.mpr ⟨r, hr.2, Finset.mem_biUnion.mpr
      ⟨S.card - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1, by omega, hconn⟩⟩⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun S : Finset (PlaqD D L) => q ^ S.card) hcov fun _ _ _ => pow_nonneg hq0 _
  have hdisj_slice : ∀ r : PlaqD D L,
      ∀ n ∈ Finset.Ico m (N + m), ∀ m' ∈ Finset.Ico m (N + m), n ≠ m' →
        Disjoint (slice r n) (slice r m') := by
    intro r n _ m' _ hnm
    rw [Finset.disjoint_left]
    intro S hSn hSm
    have hs1 := (Finset.mem_filter.mp hSn).2.2.1
    have hs2 := (Finset.mem_filter.mp hSm).2.2.1
    omega
  have hle_biUnion : ∀ (s : Finset (PlaqD D L))
      (f : PlaqD D L → Finset (Finset (PlaqD D L))),
      ∑ S ∈ s.biUnion f, q ^ S.card ≤ ∑ r ∈ s, ∑ S ∈ f r, q ^ S.card := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hsplit : (f a ∪ s.biUnion f) = (f a \ s.biUnion f) ∪ s.biUnion f :=
        Finset.sdiff_union_self_eq_union.symm
      rw [hsplit, Finset.sum_union disjoint_sdiff_self_left]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun S : Finset (PlaqD D L) => q ^ S.card)
        (Finset.sdiff_subset : f a \ s.biUnion f ⊆ f a) fun _ _ _ => pow_nonneg hq0 _
      linarith
  have hgeom : ∀ r : PlaqD D L,
      ∑ n ∈ Finset.Ico m (N + m), ∑ S ∈ slice r n, q ^ S.card ≤
        q * (4 * (Δ : ℝ) * q) ^ m / (1 - 4 * (Δ : ℝ) * q) := by
    intro r
    have hstep : ∀ n ∈ Finset.Ico m (N + m),
        ∑ S ∈ slice r n, q ^ S.card ≤ q * (4 * (Δ : ℝ) * q) ^ n := by
      intro n _
      have heq : ∑ S ∈ slice r n, q ^ S.card = ((slice r n).card : ℝ) * q ^ (n + 1) := by
        rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2.2.1],
          Finset.sum_const, nsmul_eq_mul]
      rw [heq]
      have hcard : ((slice r n).card : ℝ) ≤ (4 * (Δ : ℝ)) ^ n := by
        exact_mod_cast connected_card_le_four_mul_deg_pow plaqSharesLink Δ hΔpos hdeg r n
      calc
        ((slice r n).card : ℝ) * q ^ (n + 1) ≤ (4 * (Δ : ℝ)) ^ n * q ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hcard (pow_nonneg hq0 _)
        _ = q * (4 * (Δ : ℝ) * q) ^ n := by rw [pow_succ, mul_pow]; ring
    have hr_nn : 0 ≤ 4 * (Δ : ℝ) * q := by positivity
    have h1r : 0 < 1 - 4 * (Δ : ℝ) * q := sub_pos.mpr hq1
    have hsum_ico : ∑ n ∈ Finset.Ico m (N + m), (4 * (Δ : ℝ) * q) ^ n ≤
        (4 * (Δ : ℝ) * q) ^ m / (1 - 4 * (Δ : ℝ) * q) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      have hpow_rw : ∑ j ∈ Finset.range N, (4 * (Δ : ℝ) * q) ^ (m + j) =
          (4 * (Δ : ℝ) * q) ^ m * ∑ j ∈ Finset.range N, (4 * (Δ : ℝ) * q) ^ j := by
        simp_rw [pow_add, ← Finset.mul_sum]
      rw [hpow_rw]
      have hsum_g : ∑ j ∈ Finset.range N, (4 * (Δ : ℝ) * q) ^ j ≤
          1 / (1 - 4 * (Δ : ℝ) * q) := by
        rw [geom_sum_eq (ne_of_lt hq1)]
        have heq : ((4 * (Δ : ℝ) * q) ^ N - 1) / (4 * (Δ : ℝ) * q - 1) =
            (1 - (4 * (Δ : ℝ) * q) ^ N) / (1 - 4 * (Δ : ℝ) * q) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn N]) h1r.le
      calc
        (4 * (Δ : ℝ) * q) ^ m * ∑ j ∈ Finset.range N, (4 * (Δ : ℝ) * q) ^ j
            ≤ (4 * (Δ : ℝ) * q) ^ m * (1 / (1 - 4 * (Δ : ℝ) * q)) :=
              mul_le_mul_of_nonneg_left hsum_g (pow_nonneg hr_nn m)
        _ = (4 * (Δ : ℝ) * q) ^ m / (1 - 4 * (Δ : ℝ) * q) := by ring
    calc
      ∑ n ∈ Finset.Ico m (N + m), ∑ S ∈ slice r n, q ^ S.card
          ≤ ∑ n ∈ Finset.Ico m (N + m), q * (4 * (Δ : ℝ) * q) ^ n :=
            Finset.sum_le_sum hstep
      _ = q * ∑ n ∈ Finset.Ico m (N + m), (4 * (Δ : ℝ) * q) ^ n := by rw [← Finset.mul_sum]
      _ ≤ q * ((4 * (Δ : ℝ) * q) ^ m / (1 - 4 * (Δ : ℝ) * q)) :=
            mul_le_mul_of_nonneg_left hsum_ico hq0
      _ = q * (4 * (Δ : ℝ) * q) ^ m / (1 - 4 * (Δ : ℝ) * q) := by ring
  calc
    ∑ S ∈ anchorFam, q ^ S.card
        ≤ ∑ S ∈ B.biUnion (fun r => (Finset.Ico m (N + m)).biUnion (slice r)),
            q ^ S.card := h1
    _ ≤ ∑ r ∈ B, ∑ S ∈ (Finset.Ico m (N + m)).biUnion (slice r), q ^ S.card := hle_biUnion B _
    _ = ∑ r ∈ B, ∑ n ∈ Finset.Ico m (N + m), ∑ S ∈ slice r n, q ^ S.card := by
          refine Finset.sum_congr rfl fun r _ => ?_
          exact Finset.sum_biUnion fun n hn m' hm' hnm => hdisj_slice r n hn m' hm' hnm
    _ ≤ ∑ _r ∈ B, (q * (4 * (Δ : ℝ) * q) ^ m / (1 - 4 * (Δ : ℝ) * q)) :=
          Finset.sum_le_sum fun r _ => hgeom r
    _ = (B.card : ℝ) * (q * (4 * (Δ : ℝ) * q) ^ m / (1 - 4 * (Δ : ℝ) * q)) := by simp

open scoped Classical in
/-- Pinned closed-polymer decay bound for any boundary plaquette set `B : Finset (PlaqD D L)` under
the Kotecký–Preiss strong-coupling condition `5 * plaqMaxDeg D * q ≤ 1`. -/
theorem boundary_closed_polymers_sum_le {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D)
    (hL : ∀ α, 3 ≤ L α) (B : Finset (PlaqD D L)) (q : ℝ)
    (hq0 : 0 ≤ q) (hq : 5 * (plaqMaxDeg D : ℝ) * q ≤ 1) :
    ∑ C ∈ (closedPolymers D L).filter
        (fun C => ∃ p ∈ C.1, p ∈ B), q ^ C.1.card ≤
      (B.card : ℝ) * ((1024 / 625 : ℝ) * q) := by
  have : ∀ μ, NeZero (L μ) := fun μ => ⟨by have := hL μ; omega⟩
  have hD2 : 2 ≤ D := by omega
  have hq1 : 4 * (plaqMaxDeg D : ℝ) * q ≤ 4 / 5 := by linarith
  have hq_lt : 4 * (plaqMaxDeg D : ℝ) * q < 1 := by linarith
  let imgFam := Finset.univ.filter (fun S : Finset (PlaqD D L) =>
    6 ≤ S.card ∧ (S ∩ B).Nonempty ∧ IsConnectedOn plaqSharesLink S)
  have hsum_bij :
      (∑ C ∈ (closedPolymers D L).filter
          (fun C => ∃ p ∈ C.1, p ∈ B), q ^ C.1.card) ≤
        ∑ S ∈ imgFam, q ^ S.card := by
    let src := (closedPolymers D L).filter (fun C => ∃ p ∈ C.1, p ∈ B)
    have hmap : ∀ C ∈ src, C.1 ∈ imgFam := fun C hC => by
      rcases Finset.mem_filter.mp hC with ⟨_, p, hpC, hpB⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        closed_polymer_card_ge_six hL C.2.1 C.2.2.2, ⟨p, Finset.mem_inter.mpr ⟨hpC, hpB⟩⟩, C.2.2.1⟩
    rw [← Finset.sum_image (g := Subtype.val) (f := fun S : Finset (PlaqD D L) => q ^ S.card)
      (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hq0 _)
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨C, hC, rfl⟩
    exact hmap C hC
  have hge := boundary_anchored_plaq_sum_ge_le hD2 B q 5 hq0 hq_lt
  have hrhs : q * (4 * (plaqMaxDeg D : ℝ) * q) ^ 5 / (1 - 4 * (plaqMaxDeg D : ℝ) * q) ≤
      (1024 / 625 : ℝ) * q := by
    have hpow : (4 * (plaqMaxDeg D : ℝ) * q) ^ 5 ≤ (4 / 5 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hq1 5
    have hden : (1 / 5 : ℝ) ≤ 1 - 4 * (plaqMaxDeg D : ℝ) * q := by linarith
    have hnum : q * (4 * (plaqMaxDeg D : ℝ) * q) ^ 5 ≤ q * (4 / 5 : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left hpow hq0
    calc
      q * (4 * (plaqMaxDeg D : ℝ) * q) ^ 5 / (1 - 4 * (plaqMaxDeg D : ℝ) * q)
          ≤ (q * (4 / 5 : ℝ) ^ 5) / (1 / 5 : ℝ) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = (1024 / 625 : ℝ) * q := by norm_num; ring
  exact hsum_bij.trans (hge.trans (mul_le_mul_of_nonneg_left hrhs (Nat.cast_nonneg _)))

open scoped Classical in
/-- Link-neighborhood Kotecký–Preiss tilted estimate: for `5 * plaqMaxDeg D * q ≤ 1` (`D ≥ 3`,
`L ≥ 3`) and any plaquette set `A`, the sum of `q^|Q|` over closed polymers sharing a link with `A`
is at most `(1 / 2) * |A|` (in fact `≤ (13312 / 37500) * |A|`). -/
theorem link_neighborhood_polymers_sum_le {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D)
    (hL : ∀ α, 3 ≤ L α) (A : Finset (PlaqD D L)) (q : ℝ)
    (hq0 : 0 ≤ q) (hq : 5 * (plaqMaxDeg D : ℝ) * q ≤ 1) :
    ∑ C ∈ (closedPolymers D L).filter
        (fun C => ∃ p ∈ A, ∃ r ∈ C.1, plaqSharesLink p r), q ^ C.1.card ≤
      (1 / 2 : ℝ) * (A.card : ℝ) := by
  let B : Finset (PlaqD D L) := A.biUnion fun p =>
    Finset.univ.filter fun r : PlaqD D L => plaqSharesLink p r
  have hsub : (closedPolymers D L).filter
      (fun C => ∃ p ∈ A, ∃ r ∈ C.1, plaqSharesLink p r) ⊆
      (closedPolymers D L).filter (fun C => ∃ r ∈ C.1, r ∈ B) := by
    intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCm, p, hpA, r, hrC, hsh⟩
    exact Finset.mem_filter.mpr ⟨hCm, r, hrC,
      Finset.mem_biUnion.mpr ⟨p, hpA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsh⟩⟩⟩
  have hsum_le :
      (∑ C ∈ (closedPolymers D L).filter
          (fun C => ∃ p ∈ A, ∃ r ∈ C.1, plaqSharesLink p r), q ^ C.1.card) ≤
        ∑ C ∈ (closedPolymers D L).filter
          (fun C => ∃ r ∈ C.1, r ∈ B), q ^ C.1.card :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0 _
  have hD2 : 2 ≤ D := by omega
  have hB_card : B.card ≤ (1 + plaqMaxDeg D) * A.card := by
    have hc1 : B.card ≤ ∑ p ∈ A,
        (Finset.univ.filter fun r : PlaqD D L => plaqSharesLink p r).card := Finset.card_biUnion_le
    have hc2 : ∀ p ∈ A,
        (Finset.univ.filter fun r : PlaqD D L => plaqSharesLink p r).card ≤ 1 + plaqMaxDeg D :=
      fun p _ => by
        have hsplit : (Finset.univ.filter fun r : PlaqD D L => plaqSharesLink p r) ⊆
            insert p (Finset.univ.filter fun r : PlaqD D L => r ≠ p ∧ plaqSharesLink p r) := by
          intro r hr
          rcases eq_or_ne r p with rfl | hne
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, (Finset.mem_filter.mp hr).2⟩)
        exact (Finset.card_le_card hsplit).trans ((Finset.card_insert_le _ _).trans (by
          have := plaq_neighbors_card_le hD2 p; omega))
    exact hc1.trans ((Finset.sum_le_sum hc2).trans (by simp [Nat.mul_comm]))
  have hΔge : 12 ≤ plaqMaxDeg D := by unfold plaqMaxDeg; omega
  have hB_le : (B.card : ℝ) ≤ (13 / 12 : ℝ) * (plaqMaxDeg D : ℝ) * (A.card : ℝ) := by
    have hΔr : (12 : ℝ) ≤ (plaqMaxDeg D : ℝ) := by exact_mod_cast hΔge
    have h2 : (1 : ℝ) + (plaqMaxDeg D : ℝ) ≤ (13 / 12 : ℝ) * (plaqMaxDeg D : ℝ) := by linarith
    calc
      (B.card : ℝ) ≤ (1 + (plaqMaxDeg D : ℝ)) * (A.card : ℝ) := by exact_mod_cast hB_card
      _ ≤ ((13 / 12 : ℝ) * (plaqMaxDeg D : ℝ)) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = (13 / 12 : ℝ) * (plaqMaxDeg D : ℝ) * (A.card : ℝ) := by ring
  have hbd := hsum_le.trans (boundary_closed_polymers_sum_le hD hL B q hq0 hq)
  have h5Δq : (plaqMaxDeg D : ℝ) * ((1024 / 625 : ℝ) * q) ≤ 1024 / 3125 := by
    have : 5 * (plaqMaxDeg D : ℝ) * q ≤ 1 := hq
    nlinarith
  calc
    ∑ C ∈ (closedPolymers D L).filter
        (fun C => ∃ p ∈ A, ∃ r ∈ C.1, plaqSharesLink p r), q ^ C.1.card
        ≤ (B.card : ℝ) * ((1024 / 625 : ℝ) * q) := hbd
    _ ≤ ((13 / 12 : ℝ) * (plaqMaxDeg D : ℝ) * (A.card : ℝ)) * ((1024 / 625 : ℝ) * q) :=
          mul_le_mul_of_nonneg_right hB_le (by positivity)
    _ = ((13 / 12 : ℝ) * ((plaqMaxDeg D : ℝ) * ((1024 / 625 : ℝ) * q))) * (A.card : ℝ) := by ring
    _ ≤ ((13 / 12 : ℝ) * (1024 / 3125 : ℝ)) * (A.card : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5Δq (by norm_num))
            (Nat.cast_nonneg _)
    _ ≤ (1 / 2 : ℝ) * (A.card : ℝ) := by
          exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

open scoped Classical in
/-- Strong-coupling Kotecký–Preiss convergence criterion for `D ≥ 3`, `L α ≥ 3`, `0 ≤ β`, and
`5 * plaqMaxDeg D * exp(1/2) * su3dEta β ≤ 1`, with test function `a(P) = (1 / 2) * P.1.card`. -/
theorem su3d_kotecky_preiss {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D) (hL : ∀ α, 3 ≤ L α)
    {β : ℝ} (hβ : 0 ≤ β)
    (hkp : 5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β ≤ 1) :
    ∀ P ∈ closedPolymers D L,
      ∑ Q ∈ (closedPolymers D L).filter
          (plaqPolyIncompat (D := D) (L := L) P),
        |su3dPolymerActivity β Q| * Real.exp ((1 / 2 : ℝ) * (Q.1.card : ℝ)) ≤
      (1 / 2 : ℝ) * (P.1.card : ℝ) := by
  intro P _
  let q : ℝ := su3dEta β * Real.exp (1 / 2)
  have hq0 : 0 ≤ q := mul_nonneg (su3dEta_nonneg hβ) (Real.exp_pos _).le
  have hq_cond : 5 * (plaqMaxDeg D : ℝ) * q ≤ 1 := by
    dsimp [q]; linarith
  have hterm : ∀ Q : ClosedPolymerD D L,
      |su3dPolymerActivity β Q| * Real.exp ((1 / 2 : ℝ) * (Q.1.card : ℝ)) ≤
        q ^ Q.1.card := fun Q => by
    have ha := abs_su3dPolymerActivity_le hβ Q
    have hexp : Real.exp ((1 / 2 : ℝ) * (Q.1.card : ℝ)) = Real.exp (1 / 2) ^ Q.1.card := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp, show q ^ Q.1.card = su3dEta β ^ Q.1.card * Real.exp (1 / 2) ^ Q.1.card from
      mul_pow _ _ _]
    exact mul_le_mul_of_nonneg_right ha (pow_nonneg (Real.exp_pos _).le _)
  have hsum1 :
      ∑ Q ∈ (closedPolymers D L).filter
          (plaqPolyIncompat (D := D) (L := L) P),
        |su3dPolymerActivity β Q| * Real.exp ((1 / 2 : ℝ) * (Q.1.card : ℝ)) ≤
      ∑ Q ∈ (closedPolymers D L).filter
          (fun Q => ∃ p ∈ P.1, ∃ r ∈ Q.1, plaqSharesLink p r), q ^ Q.1.card :=
    Finset.sum_le_sum fun Q _ => hterm Q
  exact hsum1.trans (link_neighborhood_polymers_sum_le hD hL P.1 q hq0 hq_cond)

/-- Volume-uniform `O(η(β)^6)` free-energy deviation bound: under `su3d_kotecky_preiss`,
`|log Z_norm| ≤ |PlaqD D L| * (5120 * (plaqMaxDeg D)^5 * exp 3 * su3dEta β ^ 6)` since every
closed polymer has at least `6` plaquettes (`closed_polymer_card_ge_six`). -/
theorem su3d_free_energy_deviation_bound {D : ℕ} {L : Fin D → ℕ} (hD : 3 ≤ D)
    (hL : ∀ α, 3 ≤ L α) {β : ℝ} (hβ : 0 ≤ β)
    (hkp : 5 * (plaqMaxDeg D : ℝ) * Real.exp (1 / 2) * su3dEta β ≤ 1) :
    let Z_norm := (∫ U : LinkConfigD D L,
      Real.exp (-wilsonActionD β U + β * (Fintype.card (PlaqD D L) : ℝ)) ∂linkHaarD D L) /
      su3PlaqZ β ^ Fintype.card (PlaqD D L)
    0 < Z_norm ∧
      |Real.log Z_norm| ≤ (Fintype.card (PlaqD D L) : ℝ) *
        (5120 * (plaqMaxDeg D : ℝ) ^ 5 * Real.exp 3 * su3dEta β ^ 6) := by
  classical
  have hL2 : ∀ α, 2 ≤ L α := fun α => by have := hL α; omega
  have hZeq := su3d_partition_eq_polymerZ hL2 β
  let Λ : Finset (ClosedPolymerD D L) := closedPolymers D L
  let w := su3dPolymerActivity (D := D) (L := L) β
  let a : ClosedPolymerD D L → ℝ := fun P => (1 / 2 : ℝ) * (P.1.card : ℝ)
  have hkp' : ∀ P ∈ Λ, ∑ Q ∈ Λ.filter (plaqPolyIncompat (D := D) (L := L) P),
      |w Q| * Real.exp (a Q) ≤ a P := su3d_kotecky_preiss hD hL hβ hkp
  have ha_nn : ∀ P ∈ Λ, 0 ≤ a P := fun P _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hpos := polymerZ_pos (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
    plaqPolyIncompat_refl w a Λ ha_nn hkp'
  have hlog := polymerZ_log_bound (plaqPolyIncompat (D := D) (L := L)) plaqPolyIncompat_symm
    plaqPolyIncompat_refl w a Λ ha_nn hkp'
  rw [hZeq]
  refine ⟨hpos, hlog.trans ?_⟩
  have hdeg6 : ∀ P : ClosedPolymerD D L,
      |w P| * Real.exp (a P) ≤ (Real.exp (1 / 2) * su3dEta β) ^ P.1.card := fun P => by
    have ha := abs_su3dPolymerActivity_le hβ P
    have hexp : Real.exp (a P) = Real.exp (1 / 2) ^ P.1.card := by
      dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp, mul_pow, mul_comm (Real.exp (1 / 2) ^ P.1.card)]
    exact mul_le_mul_of_nonneg_right ha (pow_nonneg (Real.exp_pos _).le _)
  have hsum1 : ∑ P ∈ Λ, |w P| * Real.exp (a P) ≤
      ∑ P ∈ Λ, (Real.exp (1 / 2) * su3dEta β) ^ P.1.card :=
    Finset.sum_le_sum fun P _ => hdeg6 P
  let q : ℝ := Real.exp (1 / 2) * su3dEta β
  have hq0 : 0 ≤ q := mul_nonneg (Real.exp_pos _).le (su3dEta_nonneg hβ)
  have hlt1 : 4 * (plaqMaxDeg D : ℝ) * q < 1 := by
    have hΔpos : (0 : ℝ) < (plaqMaxDeg D : ℝ) := by
      have : 0 < plaqMaxDeg D := by unfold plaqMaxDeg; omega
      exact Nat.cast_pos.mpr this
    linarith [mul_nonneg hΔpos.le hq0]
  have : ∀ μ, NeZero (L μ) := fun μ => ⟨by have := hL μ; omega⟩
  have hanc := boundary_anchored_plaq_sum_ge_le (D := D) (L := L) (by omega)
    (Finset.univ : Finset (PlaqD D L)) q 5 hq0 hlt1
  have hbij :
      (∑ P ∈ Λ, q ^ P.1.card) ≤
        ∑ S ∈ Finset.univ.filter (fun S : Finset (PlaqD D L) =>
            6 ≤ S.card ∧ (S ∩ Finset.univ).Nonempty ∧ IsConnectedOn plaqSharesLink S),
          q ^ S.card := by
    rw [← Finset.sum_image (g := Subtype.val) (f := fun S : Finset (PlaqD D L) => q ^ S.card)
      (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hq0 _)
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨C, _, rfl⟩
    have hne : (C.1 ∩ Finset.univ).Nonempty := by
      rcases C.2.1 with ⟨p, hp⟩
      exact ⟨p, Finset.mem_inter.mpr ⟨hp, Finset.mem_univ p⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      closed_polymer_card_ge_six hL C.2.1 C.2.2.2, hne, C.2.2.1⟩
  have htail :
      ((Finset.univ : Finset (PlaqD D L)).card : ℝ) * (q * (4 * (plaqMaxDeg D : ℝ) * q) ^ 5 /
          (1 - 4 * (plaqMaxDeg D : ℝ) * q)) ≤
        (Fintype.card (PlaqD D L) : ℝ) *
          (5120 * (plaqMaxDeg D : ℝ) ^ 5 * Real.exp 3 * su3dEta β ^ 6) := by
    rw [Finset.card_univ (α := PlaqD D L)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hden : (1 / 5 : ℝ) ≤ 1 - 4 * (plaqMaxDeg D : ℝ) * q := by linarith
    have hq6 : q * (4 * (plaqMaxDeg D : ℝ) * q) ^ 5 =
        4 ^ 5 * (plaqMaxDeg D : ℝ) ^ 5 * Real.exp 3 * su3dEta β ^ 6 := by
      have hexp3 : Real.exp (1 / 2) ^ 6 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      dsimp [q]
      calc
        Real.exp (1 / 2) * su3dEta β *
            (4 * (plaqMaxDeg D : ℝ) * (Real.exp (1 / 2) * su3dEta β)) ^ 5
            = 4 ^ 5 * (plaqMaxDeg D : ℝ) ^ 5 * Real.exp (1 / 2) ^ 6 * su3dEta β ^ 6 := by ring
        _ = 4 ^ 5 * (plaqMaxDeg D : ℝ) ^ 5 * Real.exp 3 * su3dEta β ^ 6 := by rw [hexp3]
    rw [hq6]
    have hnum_nn : 0 ≤ 4 ^ 5 * (plaqMaxDeg D : ℝ) ^ 5 * Real.exp 3 * su3dEta β ^ 6 := by
      positivity
    calc
      4 ^ 5 * (plaqMaxDeg D : ℝ) ^ 5 * Real.exp 3 * su3dEta β ^ 6 /
          (1 - 4 * (plaqMaxDeg D : ℝ) * q)
          ≤ (4 ^ 5 * (plaqMaxDeg D : ℝ) ^ 5 * Real.exp 3 * su3dEta β ^ 6) / (1 / 5 : ℝ) :=
            div_le_div_of_nonneg_left hnum_nn (by norm_num) hden
      _ = 5120 * (plaqMaxDeg D : ℝ) ^ 5 * Real.exp 3 * su3dEta β ^ 6 := by ring
  exact hsum1.trans (hbij.trans (hanc.trans htail))

end SU3DPolymer

end
end BotgeAnalysisLean
