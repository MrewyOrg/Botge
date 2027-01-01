/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.MatrixParametrixCore
public import BotgeAnalysis3Lean.Frontiers.SobolevHilbert
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Generic `C^∞` Matrix Inversion and Balakrishnan Scalar Integral

Core helpers supporting `MatrixSquareRoot.lean` and **Theorem 5.2**
(`thm:book-garding-coercivity`) of Analysis Book Three:

1. `metivierToContinuous_injective`, `metivierToContinuous_finset_sum`, `isHermitian_smul_real`,
   and `matBesselSymbol_eval`.
2. Generic `C^∞` matrix inversion on any open subset of a real normed space
   (`hasFDerivAt_matMetivierInv_comp`, `contDiffOn_matMetivierInv_comp`) and uniform-in-parameter
   ODE symbol seminorm bounds (`exists_norm_iteratedFDeriv_matInv_ode_uniform`).
3. Scalar Balakrishnan integral `balakrishnan_scalar_integral` and dominating integrability
   `integrableOn_balakrishnan_dom`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix ComplexConjugate
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Generic `C^∞` matrix inversion and uniform-in-parameter ODE bounds -/

/-- Injectivity of `metivierToContinuous n hr`. -/
theorem metivierToContinuous_injective {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Function.Injective (metivierToContinuous n hr) := fun a b h => by
  apply MetivierSpace.ext
  have hc := congrArg (continuousToDist n) h
  rwa [continuousToDist_metivierToContinuous hr a,
    continuousToDist_metivierToContinuous hr b] at hc

/-- Entrywise evaluation of a finite sum in `MetivierSpace n r`. -/
theorem metivierToContinuous_finset_sum {n : ℕ} {r : ℝ} (hr : 0 < r)
    {ι : Type*} (S : Finset ι) (f : ι → MetivierSpace n r) (x : Torus n) :
    metivierToContinuous n hr (∑ k ∈ S, f k) x =
      ∑ k ∈ S, metivierToContinuous n hr (f k) x := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      show metivierToContinuous n hr (f a + ∑ k ∈ s, f k) x =
        metivierToContinuous n hr (f a) x + metivierToContinuous n hr (∑ k ∈ s, f k) x from
        congrArg (fun g : C(Torus n, ℂ) => g x) (map_add _ _ _), ih]

/-- Real scalar multiplication preserves Hermiticity of complex matrices. -/
theorem isHermitian_smul_real {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hH : M.IsHermitian) (a : ℝ) : (((a : ℝ) : ℂ) • M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  have hij := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) hH.eq
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at hij
  rw [mul_comm, hij, mul_comm]

open Classical in
/-- Generic Fréchet derivative of `p ↦ (M p)⁻¹` for any differentiable family
`M : E → MatMetivier n N r` with uniformly positive determinant near `p₀`. -/
theorem hasFDerivAt_matMetivierInv_comp {n N : ℕ} {r : ℝ} (hr : 0 < r)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → MatMetivier n N r} {p₀ : E} {M' : E →L[ℝ] MatMetivier n N r}
    (hM : HasFDerivAt M M' p₀) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ᶠ p in 𝓝 p₀, ∀ x : Torus n, c ≤ ‖(matEvalAt hr (M p) x).det‖) :
    HasFDerivAt (fun p =>
      if h : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n, c' ≤ ‖(matEvalAt hr (M p) x).det‖ then
        matMetivierInv hr (M p) h
      else 0)
      (- (ContinuousLinearMap.compL ℝ E (MatMetivier n N r) (MatMetivier n N r)
        (matMetivierMulRealCLM n N hr (matMetivierInv hr (M p₀) ⟨c, hc, hdet.self_of_nhds⟩))
        (ContinuousLinearMap.compL ℝ E (MatMetivier n N r) (MatMetivier n N r)
          ((matMetivierMulRealCLM n N hr).flip
            (matMetivierInv hr (M p₀) ⟨c, hc, hdet.self_of_nhds⟩)) M'))) p₀ := by
  let invF : E → MatMetivier n N r := fun p =>
    if h : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n, c' ≤ ‖(matEvalAt hr (M p) x).det‖ then
      matMetivierInv hr (M p) h
    else 0
  set y₀ : MatMetivier n N r := invF p₀
  have hdet₀ : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n, c' ≤ ‖(matEvalAt hr (M p₀) x).det‖ :=
    ⟨c, hc, hdet.self_of_nhds⟩
  have hy₀_eq : y₀ = matMetivierInv hr (M p₀) hdet₀ := by
    dsimp only [y₀, invF]; simp only [hdet₀, ↓reduceDIte]
  obtain ⟨K₀, _, hinv_bd⟩ :=
    exists_matMetivierInv_bound n N hr hc (by positivity : 0 ≤ ‖M p₀‖ + 1)
  have hM_ev : ∀ᶠ p in 𝓝 p₀, ‖M p‖ ≤ ‖M p₀‖ + 1 :=
    ((Metric.tendsto_nhds.mp hM.continuousAt.tendsto) 1 zero_lt_one).mono fun p hp => by
      rw [dist_eq_norm] at hp; linarith [norm_sub_norm_le (M p) (M p₀)]
  have hball : ∀ᶠ p in 𝓝 p₀,
      (∀ x : Torus n, c ≤ ‖(matEvalAt hr (M p) x).det‖) ∧ ‖M p‖ ≤ ‖M p₀‖ + 1 :=
    hdet.and hM_ev
  have hy_bd : ∀ᶠ p in 𝓝 p₀, ‖invF p‖ ≤ K₀ :=
    hball.mono fun p ⟨hd, hm⟩ => by
      have hex : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n, c' ≤ ‖(matEvalAt hr (M p) x).det‖ :=
        ⟨c, hc, hd⟩
      dsimp only [invF]; simp only [hex, ↓reduceDIte]
      exact hinv_bd (M p) hex hm hd
  set Cmul : ℝ := (N : ℝ) * metivierMulConst n hr
  have hCmul_nn : 0 ≤ Cmul := by positivity [metivierMulConst_pos n hr]
  have hsub_l : ∀ X Y Z : MatMetivier n N r,
      matMetivierMul hr (X - Y) Z = matMetivierMul hr X Z - matMetivierMul hr Y Z := fun X Y Z =>
    congrArg (fun L : MatMetivier n N r →L[ℝ] MatMetivier n N r => L Z)
      (map_sub (matMetivierMulRealCLM n N hr) X Y)
  have hsub_r : ∀ X Y Z : MatMetivier n N r,
      matMetivierMul hr X (Y - Z) = matMetivierMul hr X Y - matMetivierMul hr X Z := fun X Y Z =>
    map_sub (matMetivierMulRealCLM n N hr X) Y Z
  have hsub_id : ∀ᶠ p in 𝓝 p₀, invF p - y₀ =
      -matMetivierMul hr (invF p) (matMetivierMul hr (M p - M p₀) y₀) :=
    hball.mono fun p ⟨hd, _⟩ => by
      have hex : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n, c' ≤ ‖(matEvalAt hr (M p) x).det‖ :=
        ⟨c, hc, hd⟩
      have hp_eq : invF p = matMetivierInv hr (M p) hex := by
        dsimp only [invF]; simp only [hex, ↓reduceDIte]
      have h1 : matMetivierMul hr (invF p) (M p) = matMetivierOne n N r := by
        rw [hp_eq]; exact matMetivierMul_inv_left hr _ _
      have h2 : matMetivierMul hr (M p₀) y₀ = matMetivierOne n N r := by
        rw [hy₀_eq]; exact matMetivierMul_inv_right hr _ _
      rw [hsub_l, hsub_r, ← matMetivierMul_assoc hr, h1, matMetivierMul_one_left hr,
        h2, matMetivierMul_one_right hr, neg_sub]
  have hy_cont : ContinuousAt invF p₀ := by
    rw [Metric.continuousAt_iff]; intro ε hε
    set K : ℝ := Cmul ^ 2 * K₀ * ‖y₀‖ + 1
    have hK_pos : 0 < K := by positivity
    obtain ⟨δ₁, hδ₁, hda⟩ := (Metric.continuousAt_iff.mp hM.continuousAt) (ε / K)
      (div_pos hε hK_pos)
    have hev : ∀ᶠ p in 𝓝 p₀, ‖invF p - y₀‖ < ε := by
      filter_upwards [hy_bd, hsub_id, Metric.ball_mem_nhds p₀ hδ₁] with p hpK hsid hpb
      have hMp : ‖M p - M p₀‖ < ε / K := by simpa [dist_eq_norm] using hda hpb
      rw [hsid, norm_neg]
      calc ‖matMetivierMul hr (invF p) (matMetivierMul hr (M p - M p₀) y₀)‖
          ≤ Cmul * ‖invF p‖ * (Cmul * ‖M p - M p₀‖ * ‖y₀‖) :=
            (norm_matMetivierMul_le hr _ _).trans (mul_le_mul_of_nonneg_left
              (norm_matMetivierMul_le hr _ _) (mul_nonneg hCmul_nn (norm_nonneg _)))
        _ ≤ Cmul * K₀ * (Cmul * ‖M p - M p₀‖ * ‖y₀‖) := by gcongr
        _ = (Cmul ^ 2 * K₀ * ‖y₀‖) * ‖M p - M p₀‖ := by ring
        _ ≤ K * ‖M p - M p₀‖ := by gcongr; dsimp only [K]; linarith
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hMp hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    obtain ⟨δ, hδ, hball_ε⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨δ, hδ, fun p hp => by simpa [dist_eq_norm] using hball_ε hp⟩
  change HasFDerivAt invF _ p₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set C1 : ℝ := Cmul ^ 2 * K₀ * ‖y₀‖ + 1
  set C2 : ℝ := Cmul ^ 2 * ‖M'‖ * ‖y₀‖ + 1
  have hC1 : 0 < C1 := by positivity
  have hC2 : 0 < C2 := by positivity
  have hshift : Tendsto (fun h : E => p₀ + h) (𝓝 0) (𝓝 p₀) := by
    simpa using (continuous_const_add p₀).tendsto 0
  have hev_m := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hM))
    (div_pos (half_pos hε) hC1)
  have hev_y : ∀ᶠ h in 𝓝 (0 : E), ‖invF (p₀ + h) - y₀‖ ≤ (ε / 2) / C2 :=
    ((Metric.tendsto_nhds.mp (hy_cont.tendsto.comp hshift)) ((ε / 2) / C2)
      (div_pos (half_pos hε) hC2)).mono fun h hh => by rw [dist_eq_norm] at hh; exact hh.le
  filter_upwards [hshift.eventually hy_bd, hshift.eventually hsub_id, hev_m, hev_y]
    with h hk hid hm hy
  set T₁ := matMetivierMul hr (invF (p₀ + h))
    (matMetivierMul hr (M (p₀ + h) - M p₀ - M' h) y₀)
  set T₂ := matMetivierMul hr (invF (p₀ + h) - y₀) (matMetivierMul hr (M' h) y₀)
  have hrem : invF (p₀ + h) - y₀ -
      (- (ContinuousLinearMap.compL ℝ E (MatMetivier n N r) (MatMetivier n N r)
        (matMetivierMulRealCLM n N hr (matMetivierInv hr (M p₀) hdet₀))
        (ContinuousLinearMap.compL ℝ E (MatMetivier n N r) (MatMetivier n N r)
          ((matMetivierMulRealCLM n N hr).flip (matMetivierInv hr (M p₀) hdet₀)) M'))) h =
      -T₁ - T₂ := by
    have hL1 : T₁ = matMetivierMul hr (invF (p₀ + h)) (matMetivierMul hr (M (p₀ + h) - M p₀) y₀) -
        matMetivierMul hr (invF (p₀ + h)) (matMetivierMul hr (M' h) y₀) := by
      dsimp only [T₁]; rw [hsub_l, hsub_r]
    have hL2 : T₂ = matMetivierMul hr (invF (p₀ + h)) (matMetivierMul hr (M' h) y₀) -
        matMetivierMul hr y₀ (matMetivierMul hr (M' h) y₀) := hsub_l _ _ _
    have happ : (- (ContinuousLinearMap.compL ℝ E (MatMetivier n N r) (MatMetivier n N r)
        (matMetivierMulRealCLM n N hr (matMetivierInv hr (M p₀) hdet₀))
        (ContinuousLinearMap.compL ℝ E (MatMetivier n N r) (MatMetivier n N r)
          ((matMetivierMulRealCLM n N hr).flip (matMetivierInv hr (M p₀) hdet₀)) M'))) h =
        -matMetivierMul hr y₀ (matMetivierMul hr (M' h) y₀) := by rw [← hy₀_eq]; rfl
    rw [hid, happ, sub_neg_eq_add, hL1, hL2]; abel
  rw [hrem]
  have ht1 : ‖T₁‖ ≤ (ε / 2) * ‖h‖ := by
    calc ‖T₁‖ ≤ Cmul * ‖invF (p₀ + h)‖ * (Cmul * ‖M (p₀ + h) - M p₀ - M' h‖ * ‖y₀‖) :=
          (norm_matMetivierMul_le hr _ _).trans (mul_le_mul_of_nonneg_left
            (norm_matMetivierMul_le hr _ _) (mul_nonneg hCmul_nn (norm_nonneg _)))
      _ ≤ Cmul * K₀ * (Cmul * ‖M (p₀ + h) - M p₀ - M' h‖ * ‖y₀‖) := by gcongr
      _ = (Cmul ^ 2 * K₀ * ‖y₀‖) * ‖M (p₀ + h) - M p₀ - M' h‖ := by ring
      _ ≤ C1 * ‖M (p₀ + h) - M p₀ - M' h‖ := by gcongr; dsimp only [C1]; linarith
      _ ≤ C1 * (((ε / 2) / C1) * ‖h‖) := mul_le_mul_of_nonneg_left hm hC1.le
      _ = (ε / 2) * ‖h‖ := by field_simp [hC1.ne']
  have ht2 : ‖T₂‖ ≤ (ε / 2) * ‖h‖ := by
    have hfh := M'.le_opNorm h
    calc ‖T₂‖ ≤ Cmul * ‖invF (p₀ + h) - y₀‖ * (Cmul * ‖M' h‖ * ‖y₀‖) :=
          (norm_matMetivierMul_le hr _ _).trans (mul_le_mul_of_nonneg_left
            (norm_matMetivierMul_le hr _ _) (mul_nonneg hCmul_nn (norm_nonneg _)))
      _ ≤ Cmul * ‖invF (p₀ + h) - y₀‖ * (Cmul * (‖M'‖ * ‖h‖) * ‖y₀‖) := by gcongr
      _ ≤ (C2 * ‖invF (p₀ + h) - y₀‖) * ‖h‖ := by
          have : 0 ≤ ‖invF (p₀ + h) - y₀‖ * ‖h‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          have : Cmul ^ 2 * ‖M'‖ * ‖y₀‖ ≤ C2 := by dsimp only [C2]; linarith
          nlinarith
      _ ≤ (C2 * ((ε / 2) / C2)) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hC2.le) (norm_nonneg _)
      _ = (ε / 2) * ‖h‖ := by field_simp [hC2.ne']
  exact ((norm_sub_le (-T₁) T₂).trans_eq (by rw [norm_neg])).trans (by linarith)

open Classical in
/-- `C^∞` smoothness of `p ↦ (M p)⁻¹` on any open set `Ω` with uniform determinant lower bound. -/
theorem contDiffOn_matMetivierInv_comp {n N : ℕ} {r : ℝ} (hr : 0 < r)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {M : E → MatMetivier n N r}
    (hM : ContDiffOn ℝ (⊤ : ℕ∞) M Ω) {c : ℝ} (hc : 0 < c)
    (hdet : ∀ p ∈ Ω, ∀ x : Torus n, c ≤ ‖(matEvalAt hr (M p) x).det‖) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p =>
      if h : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n, c' ≤ ‖(matEvalAt hr (M p) x).det‖ then
        matMetivierInv hr (M p) h
      else 0) Ω := by
  let invF : E → MatMetivier n N r := fun p =>
    if h : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n, c' ≤ ‖(matEvalAt hr (M p) x).det‖ then
      matMetivierInv hr (M p) h
    else 0
  let Lcomp := ContinuousLinearMap.compL ℝ E (MatMetivier n N r) (MatMetivier n N r)
  have hfd_at : ∀ p ∈ Ω, HasFDerivAt invF
      (- Lcomp (matMetivierMulRealCLM n N hr (invF p))
        (Lcomp ((matMetivierMulRealCLM n N hr).flip (invF p)) (fderiv ℝ M p))) p := fun p hp => by
    have hMp : HasFDerivAt M (fderiv ℝ M p) p :=
      ((hM.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h := hasFDerivAt_matMetivierInv_comp hr hMp hc
      (Filter.Eventually.mono (hΩ.mem_nhds hp) fun q hq => hdet q hq)
    have heq : invF p = matMetivierInv hr (M p) ⟨c, hc, hdet p hp⟩ := by
      dsimp only [invF]; simp only [show ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n,
        c' ≤ ‖(matEvalAt hr (M p) x).det‖ from ⟨c, hc, hdet p hp⟩, ↓reduceDIte]
    rwa [← heq] at h
  rw [contDiffOn_infty]; intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp => (hfd_at p hp).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun p hp => (hfd_at p hp).differentiableAt.differentiableWithinAt,
      fun htop => by simp at htop, ?_⟩
    refine ContDiffOn.congr ?_ fun p hp => (hfd_at p hp).fderiv
    have hM_fd : ContDiffOn ℝ (k : ℕ∞) (fderiv ℝ M) Ω := by
      have hs : ContDiffOn ℝ (k + 1 : ℕ) M Ω := hM.of_le (by simp)
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hΩ] at hs; exact hs.2.2
    let BL : MatMetivier n N r →L[ℝ] (E →L[ℝ] MatMetivier n N r) →L[ℝ]
        (E →L[ℝ] MatMetivier n N r) := Lcomp.comp (matMetivierMulRealCLM n N hr)
    let BR : MatMetivier n N r →L[ℝ] (E →L[ℝ] MatMetivier n N r) →L[ℝ]
        (E →L[ℝ] MatMetivier n N r) := Lcomp.comp (matMetivierMulRealCLM n N hr).flip
    exact ((BL.contDiff.contDiffOn.comp ih (mapsTo_univ _ _)).clm_apply
      ((BR.contDiff.contDiffOn.comp ih (mapsTo_univ _ _)).clm_apply hM_fd)).neg

/-- Uniform-in-parameter ODE seminorm bound for a family of solutions
`D(y_t) = - B₁ (y_t, B₂ (y_t, D(g_t)))` indexed by `t ∈ I`. -/
theorem exists_norm_iteratedFDeriv_matInv_ode_uniform {n : ℕ} {I M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (B₁ B₂ : M →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] M) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] M))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {y g : I → EuclideanSpace ℝ (Fin n) → M}
    (hy : ∀ t : I, ContDiffOn ℝ (⊤ : ℕ∞) (y t) U)
    (hg : ∀ t : I, ContDiffOn ℝ (⊤ : ℕ∞) (g t) U)
    (hode : ∀ t : I, ∀ ξ ∈ U, fderiv ℝ (y t) ξ = -B₁ (y t ξ) (B₂ (y t ξ) (fderiv ℝ (g t) ξ)))
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hy0 : ∀ t : I, ∀ ξ ∈ U, ‖y t ξ‖ ≤ K₀)
    {S_g : ℕ → ℝ} (hSg0 : ∀ k, 0 ≤ S_g k)
    (hSg : ∀ t : I, ∀ k : ℕ, ∀ ξ ∈ U,
      (eucBracket ξ) ^ (k : ℝ) * ‖iteratedFDeriv ℝ k (g t) ξ‖ ≤ S_g k) (k : ℕ) :
    ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ t : I, ∀ ξ ∈ U,
      (eucBracket ξ) ^ (k : ℝ) * ‖iteratedFDeriv ℝ k (y t) ξ‖ ≤ M_k := by
  have hleib_step : ∀ (B : M →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] M) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] M))
      {a : EuclideanSpace ℝ (Fin n) → M}
      {b : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] M)},
      ContDiffOn ℝ (⊤ : ℕ∞) a U → ContDiffOn ℝ (⊤ : ℕ∞) b U →
      ∀ {ξ : EuclideanSpace ℝ (Fin n)}, ξ ∈ U → ∀ {N j : ℕ}, j ≤ N →
      ∀ {β C₁ C₂ : ℝ}, 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ q ≤ j, ‖iteratedFDeriv ℝ q a ξ‖ ≤ C₁ * (eucBracket ξ) ^ (-(q : ℝ))) →
      (∀ q ≤ j, ‖iteratedFDeriv ℝ q b ξ‖ ≤ C₂ * (eucBracket ξ) ^ (-((q : ℝ) + β))) →
      ‖iteratedFDeriv ℝ j (fun ζ => B (a ζ) (b ζ)) ξ‖ ≤
        (‖B‖ * (2 : ℝ) ^ N * C₁ * C₂) * (eucBracket ξ) ^ (-((j : ℝ) + β)) :=
    fun B {a b} ha hb {ξ} hξ {N j} hjN {β C₁ C₂} hC₁ hC₂ ha_bd hb_bd => by
      have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
      have hleib := B.norm_iteratedFDerivWithin_le_of_bilinear
        (ha.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))
        (hb.of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))
        hU.uniqueDiffOn hξ (N := j) le_rfl
      rw [iteratedFDerivWithin_of_isOpen j hU hξ] at hleib
      refine hleib.trans ?_
      have hterm : ∀ q ∈ Finset.range (j + 1),
          (j.choose q : ℝ) * ‖iteratedFDerivWithin ℝ q a U ξ‖ *
              ‖iteratedFDerivWithin ℝ (j - q) b U ξ‖ ≤
            (j.choose q : ℝ) * (C₁ * C₂ * (eucBracket ξ) ^ (-((j : ℝ) + β))) := fun q hq => by
        rw [iteratedFDerivWithin_of_isOpen q hU hξ, iteratedFDerivWithin_of_isOpen (j - q) hU hξ]
        have hqj : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hpow : (eucBracket ξ) ^ (-(q : ℝ)) *
            (eucBracket ξ) ^ (-(((j - q : ℕ) : ℝ) + β)) =
            (eucBracket ξ) ^ (-((j : ℝ) + β)) := by
          rw [← Real.rpow_add hbr_pos]; congr 1; rw [Nat.cast_sub hqj]; ring
        calc _ ≤ (j.choose q : ℝ) * (C₁ * (eucBracket ξ) ^ (-(q : ℝ))) *
              (C₂ * (eucBracket ξ) ^ (-(((j - q : ℕ) : ℝ) + β))) := by
                gcongr
                · exact ha_bd q hqj
                · exact hb_bd (j - q) (Nat.sub_le j q)
          _ = (j.choose q : ℝ) * (C₁ * C₂ * ((eucBracket ξ) ^ (-(q : ℝ)) *
                (eucBracket ξ) ^ (-(((j - q : ℕ) : ℝ) + β)))) := by ring
          _ = _ := by rw [hpow]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg _)).trans ?_
      rw [← Finset.sum_mul, show (∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ)) = (2 : ℝ) ^ j by
        exact_mod_cast Nat.sum_range_choose j]
      have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two hjN
      calc ‖B‖ * ((2 : ℝ) ^ j * (C₁ * C₂ * (eucBracket ξ) ^ (-((j : ℝ) + β))))
          ≤ ‖B‖ * ((2 : ℝ) ^ N * (C₁ * C₂ * (eucBracket ξ) ^ (-((j : ℝ) + β)))) := by gcongr
        _ = (‖B‖ * (2 : ℝ) ^ N * C₁ * C₂) * (eucBracket ξ) ^ (-((j : ℝ) + β)) := by ring
  suffices hstrong : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : I, ∀ j ≤ N, ∀ ξ ∈ U,
      (eucBracket ξ) ^ (j : ℝ) * ‖iteratedFDeriv ℝ j (y t) ξ‖ ≤ C by
    obtain ⟨C, hC0, hC⟩ := hstrong k; exact ⟨C, hC0, fun t ξ hξ => hC t k le_rfl ξ hξ⟩
  intro N; induction N with
  | zero =>
    refine ⟨K₀, hK₀, fun t j hj ξ hξ => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [Nat.cast_zero, Real.rpow_zero, one_mul, norm_iteratedFDeriv_zero]
    exact hy0 t ξ hξ
  | succ N ih =>
    obtain ⟨M_N, hMN0, hMN⟩ := ih
    set Sa : ℝ := ∑ q ∈ Finset.range (N + 2), S_g q
    have hSa0 : 0 ≤ Sa := Finset.sum_nonneg fun q _ => hSg0 q
    set M_in : ℝ := ‖B₂‖ * (2 : ℝ) ^ N * M_N * Sa
    have hMin0 : 0 ≤ M_in := by positivity
    set M_succ : ℝ := ‖B₁‖ * (2 : ℝ) ^ N * M_N * M_in
    refine ⟨max M_N M_succ, le_trans hMN0 (le_max_left _ _), fun t j hj ξ hξ => ?_⟩
    by_cases hjN : j ≤ N
    · exact (hMN t j hjN ξ hξ).trans (le_max_left _ _)
    · obtain rfl : j = N + 1 := by omega
      refine le_trans ?_ (le_max_right M_N M_succ)
      have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
      have hg_fd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (g t)) U := by
        rw [contDiffOn_infty]; intro q
        have hs : ContDiffOn ℝ (q + 1 : ℕ) (g t) U := (hg t).of_le (by simp)
        rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU] at hs; exact hs.2.2
      have hin_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun ζ => B₂ (y t ζ) (fderiv ℝ (g t) ζ)) U :=
        ((B₂.contDiff.contDiffOn.comp (hy t) (mapsTo_univ _ _)).clm_apply hg_fd).of_le (by simp)
      have hfderiv_eq : fderiv ℝ (y t) =ᶠ[𝓝 ξ]
          - (fun ζ => B₁ (y t ζ) (B₂ (y t ζ) (fderiv ℝ (g t) ζ))) := by
        filter_upwards [hU.mem_nhds hξ] with ζ hζ; exact hode t ζ hζ
      rw [← norm_iteratedFDeriv_fderiv,
        (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hfderiv_eq N).eq_of_nhds,
        iteratedFDeriv_neg_apply, norm_neg]
      have hy_bd : ∀ q ≤ N, ‖iteratedFDeriv ℝ q (y t) ξ‖ ≤
          M_N * (eucBracket ξ) ^ (-(q : ℝ)) := fun q hqN => by
        rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos _), mul_comm]; exact hMN t q hqN ξ hξ
      have hg_qbd : ∀ q ≤ N, ‖iteratedFDeriv ℝ q (fderiv ℝ (g t)) ξ‖ ≤
          Sa * (eucBracket ξ) ^ (-((q : ℝ) + 1)) := fun q hqN => by
        rw [norm_iteratedFDeriv_fderiv]
        have h1 := (hSg t (q + 1) ξ hξ).trans (Finset.single_le_sum (f := S_g) (fun i _ => hSg0 i)
          (Finset.mem_range.mpr (by omega : q + 1 < N + 2)))
        rw [show ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 by push_cast; ring] at h1
        rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos _), mul_comm]; exact h1
      have hin_bd : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun ζ => B₂ (y t ζ) (fderiv ℝ (g t) ζ)) ξ‖ ≤
          M_in * (eucBracket ξ) ^ (-((i : ℝ) + 1)) := fun i hiN =>
        hleib_step B₂ (hy t) hg_fd hξ hiN hMN0 hSa0
          (fun q hq => hy_bd q (hq.trans hiN)) (fun q hq => hg_qbd q (hq.trans hiN))
      have hout_bd := hleib_step B₁ (hy t) hin_cd hξ le_rfl hMN0 hMin0 hy_bd hin_bd
      rw [show (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) by push_cast; ring] at hout_bd
      calc (eucBracket ξ) ^ (((N + 1 : ℕ) : ℝ)) * _
          ≤ (eucBracket ξ) ^ (((N + 1 : ℕ) : ℝ)) *
              (M_succ * (eucBracket ξ) ^ (-(((N + 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hout_bd (by positivity)
        _ = M_succ * ((eucBracket ξ) ^ (((N + 1 : ℕ) : ℝ)) *
              (eucBracket ξ) ^ (-(((N + 1 : ℕ) : ℝ)))) := by ring
        _ = M_succ := by rw [← Real.rpow_add hbr_pos, add_neg_cancel, Real.rpow_zero, mul_one]


/-- Scalar Balakrishnan integral `∫₀^∞ t^{-1/2} λ / (t + λ) dt = π √λ` for `λ > 0`. -/
theorem balakrishnan_scalar_integral {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) * (lam / (t + lam))) (Set.Ioi 0) volume ∧
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * (lam / (t + lam)) = Real.pi * Real.sqrt lam := by
  let f : ℝ → ℝ := fun t => 2 * Real.sqrt lam * Real.arctan (Real.sqrt t / Real.sqrt lam)
  let f' : ℝ → ℝ := fun t => t ^ (-1 / 2 : ℝ) * (lam / (t + lam))
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hf_cont : ContinuousWithinAt f (Set.Ici 0) 0 :=
    (continuous_const.mul (Real.continuous_arctan.comp
      (Real.continuous_sqrt.div_const (Real.sqrt lam)))).continuousWithinAt
  have hf_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t := fun t ht => by
    have ht_pos : 0 < t := ht
    have hmul := ((Real.hasDerivAt_arctan _).comp t
      ((Real.hasDerivAt_sqrt ht_pos.ne').div_const (Real.sqrt lam))).const_mul (2 * Real.sqrt lam)
    have hval_eq : 2 * Real.sqrt lam *
        (1 / (1 + (Real.sqrt t / Real.sqrt lam) ^ 2) * (1 / (2 * Real.sqrt t) / Real.sqrt lam)) =
        f' t := by
      dsimp only [f']
      have ht_rpow : t ^ (-1 / 2 : ℝ) = (Real.sqrt t)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos.le]; congr 1; ring
      rw [ht_rpow, div_pow, Real.sq_sqrt ht_pos.le, Real.sq_sqrt hlam.le,
        show 1 + t / lam = (t + lam) / lam by field_simp [hlam.ne']; ring]
      field_simp [hsq_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne',
        (add_pos ht_pos hlam).ne', hlam.ne']
    exact hval_eq ▸ hmul
  have hf_lim : Tendsto f atTop (𝓝 (Real.pi * Real.sqrt lam)) := by
    have hdiv : Tendsto (fun t : ℝ => Real.sqrt t / Real.sqrt lam) atTop atTop :=
      Tendsto.atTop_div_const hsq_pos
        (tendsto_atTop_atTop_of_monotone Real.sqrt_monotone fun b =>
          ⟨max 0 b ^ 2, by rw [Real.sqrt_sq (le_max_left 0 b)]; exact le_max_right 0 b⟩)
    have h := (tendsto_nhds_of_tendsto_nhdsWithin
      (Real.tendsto_arctan_atTop.comp hdiv)).const_mul (2 * Real.sqrt lam)
    rwa [show 2 * Real.sqrt lam * (Real.pi / 2) = Real.pi * Real.sqrt lam by ring] at h
  have hf'_int : IntegrableOn f' (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).1
    have h2 : IntegrableOn (fun t : ℝ => lam * t ^ (-3 / 2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul lam
    have hm : AEStronglyMeasurable f' (volume.restrict (Set.Ioi 0)) :=
      ((ContinuousOn.rpow continuousOn_id continuousOn_const fun t (ht : 0 < t) =>
          Or.inl ht.ne').mul (continuousOn_const.div (continuousOn_id.add continuousOn_const)
          fun t (ht : 0 < t) => (add_pos ht hlam).ne')).aestronglyMeasurable measurableSet_Ioi
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h => if h1' : t ≤ 1 then Or.inl ⟨h, h1'⟩ else Or.inr (not_le.mp h1'),
        fun h => by rcases h with ⟨h, _⟩ | h <;> linarith⟩
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · refine h1.mono' (hm.mono_set Set.Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (div_nonneg hlam.le (add_pos ht.1 hlam).le))]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
        ((div_le_one (add_pos ht.1 hlam)).mpr (by linarith [ht.1]))
    · refine h2.mono' (hm.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
        (div_nonneg hlam.le (add_pos ht_pos hlam).le))]
      have hdiv : lam / (t + lam) ≤ lam * t ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hlam.le ht_pos (by linarith)
      calc t ^ (-1 / 2 : ℝ) * (lam / (t + lam))
          ≤ t ^ (-1 / 2 : ℝ) * (lam * t ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg ht_pos.le _)
        _ = lam * (t ^ (-1 / 2 : ℝ) * t ^ (-1 : ℝ)) := by ring
        _ = lam * t ^ (-3 / 2 : ℝ) := by rw [← Real.rpow_add ht_pos]; congr 2; ring
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hf_cont hf_deriv hf'_int hf_lim
  rw [show f 0 = 0 by simp [f], sub_zero] at hval
  exact ⟨hf'_int, hval⟩

/-- Integrability of `t ↦ t^{-1/2} (1 + t)⁻¹` on `(0, ∞)`. -/
theorem integrableOn_balakrishnan_dom :
    IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) * (1 + t)⁻¹) (Set.Ioi 0) volume :=
  (balakrishnan_scalar_integral (lam := 1) zero_lt_one).1.congr_fun
    (fun t _ => by dsimp only; rw [one_div, add_comm]) measurableSet_Ioi


/-- Pointwise evaluation of the diagonal Bessel matrix symbol `matBesselSymbol`. -/
theorem matBesselSymbol_eval {n N : ℕ} {s r : ℝ} (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin n)) (x : Torus n) :
    matEvalAt hr (matSymVal (matBesselSymbol n N s r) ξ) x =
      (((eucBracket ξ) ^ s : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  simp only [matEvalAt, matSymVal, matBesselSymbol, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs
  · rw [besselSymbol_eval hr, mul_one]
  · simp [symZero]


end BotgeAnalysis3Lean.Frontiers
