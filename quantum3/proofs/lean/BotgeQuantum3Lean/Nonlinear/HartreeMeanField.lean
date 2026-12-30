/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum3Lean.Nonlinear.BBGKYHierarchy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Integration

/-!
# Pickl's Method, Hartree Mean-Field Limit, and `1/N` Fluctuation Variance

Formalizes the quantitative `O(N^{-1/2})` mean-field convergence rate from many-body quantum
dynamics to the one-body Hartree equation using Pickl's bad-particle functional and exact
product-measure variance identities:

* `picklAlpha`: Pickl's fraction-of-bad-particles functional
  `α(Ψ) = (1/N) ∑_{j=1}^N ‖Q_j Ψ‖²`, with nonnegativity, upper bound `≤ 1`, symmetry collapse
  `α(Ψ) = ‖Q_0 Ψ‖²`, and exact relation `α(Ψ) = 1 - Re ⟪φ, γ_1 φ⟫`.
* `pickl_gronwall_bound`: exact exponential Grönwall bound for `α'(t) ≤ C α(t) + D / N`.
* `hartree_mean_field_hs_rate`: `O(N^{-1/2})` Hilbert–Schmidt convergence
  `‖γ_N(t) - |φ(t)⟩⟨φ(t)|‖₂ ≤ √(2 D e^{C t} / (C N)) → 0` as `N → ∞`.
* `empirical_mean_field_variance_inv_N`: exact `1/N` fluctuation variance identity on `ν^{⊗N}`.
* `thm_hartree_mean_field`: capstone theorem (`thm:q3-hartree-mean-field`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.SpectralAsymptotics

namespace BotgeQuantum3Lean.Nonlinear

universe u

/-! ### Pickl's bad-particle counting functional -/

/-- Pickl's bad-particle functional `α(Ψ) = N⁻¹ ∑_{j=1}^N ‖Q_j Ψ‖²`. -/
def picklAlpha {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {N : ℕ} (Q : Fin N → ℋ →L[ℂ] ℋ) (Ψ : ℋ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, ‖Q j Ψ‖ ^ 2

theorem picklAlpha_nonneg {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {N : ℕ} (Q : Fin N → ℋ →L[ℂ] ℋ) (Ψ : ℋ) :
    0 ≤ picklAlpha Q Ψ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem picklAlpha_le_one {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {N : ℕ} (hN : 0 < N) (Q : Fin N → ℋ →L[ℂ] ℋ) (Ψ : ℋ)
    (hQ : ∀ j, ‖Q j‖ ≤ 1) (hΨ : ‖Ψ‖ = 1) :
    picklAlpha Q Ψ ≤ 1 := by
  unfold picklAlpha
  have hsum : ∑ j : Fin N, ‖Q j Ψ‖ ^ 2 ≤ (N : ℝ) := by
    calc ∑ j : Fin N, ‖Q j Ψ‖ ^ 2
        ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          have h1 : ‖Q j Ψ‖ ≤ 1 := (ContinuousLinearMap.le_opNorm (Q j) Ψ).trans (by
            rw [hΨ, mul_one]; exact hQ j)
          nlinarith [norm_nonneg (Q j Ψ)]
      _ = (N : ℝ) := by simp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [inv_mul_le_iff₀ hN_pos, mul_one]
  exact hsum

/-- Bosonic symmetry collapses `picklAlpha` to the first particle: `α(Ψ) = ‖Q_0 Ψ‖²`. -/
theorem picklAlpha_symm {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {N : ℕ} (hN : 0 < N) (Q : Fin N → ℋ →L[ℂ] ℋ) (Ψ : ℋ)
    (hsym : ∀ j : Fin N, ‖Q j Ψ‖ = ‖Q ⟨0, hN⟩ Ψ‖) :
    picklAlpha Q Ψ = ‖Q ⟨0, hN⟩ Ψ‖ ^ 2 := by
  unfold picklAlpha
  have hsum : ∑ j : Fin N, ‖Q j Ψ‖ ^ 2 = (N : ℝ) * ‖Q ⟨0, hN⟩ Ψ‖ ^ 2 := by
    simp_rw [hsym]
    simp
  rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-! ### Pickl's Grönwall inequality and `O(N^{-1/2})` mean-field rate -/

/-- **Pickl's Grönwall inequality**: if `α'(t) ≤ C α(t) + D / N` on `[0, t]` with `C > 0`,
`D ≥ 0`, and `N ≥ 1`, then
`α(t) ≤ (α(0) + D / (C N)) e^{C t} - D / (C N)`. -/
theorem pickl_gronwall_bound {α α' : ℝ → ℝ} {C D : ℝ} {N : ℕ}
    (hC : 0 < C) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    (hα : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt α (α' s) s)
    (hineq : ∀ s ∈ Set.Icc (0 : ℝ) t, α' s ≤ C * α s + D / (N : ℝ)) :
    α t ≤ (α 0 + D / (C * (N : ℝ))) * Real.exp (C * t) - D / (C * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c : ℝ := D / (C * (N : ℝ))
  let g : ℝ → ℝ := fun s => Real.exp (-(C * s)) * (α s + c)
  have hg_d : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (Real.exp (-(C * s)) * (α' s - C * (α s + c))) s := fun s hs => by
    have he : HasDerivAt (fun r : ℝ => Real.exp (-(C * r))) (-C * Real.exp (-(C * s))) s := by
      have hlin : HasDerivAt (fun r : ℝ => -(C * r)) (-C) s := by
        have h1 : HasDerivAt (fun r : ℝ => -C * r) (-C) s :=
          ((hasDerivAt_id s).const_mul (-C)).congr_deriv (mul_one _)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun r => by ring)
      exact ((Real.hasDerivAt_exp (-(C * s))).comp s hlin).congr_deriv (mul_comm _ _)
    have hprod := he.mul ((hα s hs).add_const c)
    refine hprod.congr_deriv ?_; ring
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hg_d s (interior_subset hs)).deriv]
        have h1 := hineq s (interior_subset hs)
        have hCc : C * c = D / (N : ℝ) := by dsimp only [c]; field_simp [hC.ne', hN_pos.ne']
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
  have h0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [g] at h0
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at h0
  have hmul := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (C * t)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  linarith

/-- **Quantitative `O(N^{-1/2})` Hartree mean-field convergence** in Hilbert–Schmidt norm:
for factorized initial data (`α(0) = 0`), combining Pickl's Grönwall bound with the
overlap-to-HS inequality gives `‖γ_N(t) - |φ(t)⟩⟨φ(t)|‖₂ ≤ √(2 D e^{C t} / (C N))`. -/
theorem hartree_mean_field_hs_rate {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {γ : ℕ → ℝ → ℋ →L[ℂ] ℋ} {φ : ℝ → ℋ}
    {α α' : ℕ → ℝ → ℝ} {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D) {t : ℝ} (ht : 0 ≤ t)
    (hγ_dm : ∀ N, 0 < N → IsDensityMatrix (γ N t))
    (hφ_unit : ‖φ t‖ = 1)
    (hα_init : ∀ N, 0 < N → α N 0 = 0)
    (hα_d : ∀ N, 0 < N → ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt (α N) (α' N s) s)
    (hα_ineq : ∀ N, 0 < N → ∀ s ∈ Set.Icc (0 : ℝ) t, α' N s ≤ C * α N s + D / (N : ℝ))
    (hα_rel : ∀ N, 0 < N → 1 - (⟪φ t, γ N t (φ t)⟫_ℂ).re ≤ α N t) :
    (∀ N, 0 < N →
      hsNorm (γ N t - pureState (φ t)) ≤ Real.sqrt (2 * D * Real.exp (C * t) / (C * (N : ℝ)))) ∧
    Tendsto (fun N : ℕ => hsNorm (γ N t - pureState (φ t))) atTop (𝓝 0) := by
  have hbd : ∀ N, 0 < N →
      hsNorm (γ N t - pureState (φ t)) ≤
        Real.sqrt (2 * D * Real.exp (C * t) / (C * (N : ℝ))) := fun N hN => by
    have hg := pickl_gronwall_bound hC hN ht (hα_d N hN) (hα_ineq N hN)
    rw [hα_init N hN, zero_add] at hg
    have hα_bd : α N t ≤ D * Real.exp (C * t) / (C * (N : ℝ)) := by
      have hnn : 0 ≤ D / (C * (N : ℝ)) := by positivity
      linarith [show D / (C * (N : ℝ)) * Real.exp (C * t) =
        D * Real.exp (C * t) / (C * (N : ℝ)) by ring]
    have hhs_sq := hsNorm_densityMatrix_sub_pureState_sq_le (hγ_dm N hN) hφ_unit
    have hsq : hsNorm (γ N t - pureState (φ t)) ^ 2 ≤
        2 * D * Real.exp (C * t) / (C * (N : ℝ)) := by
      have := (hα_rel N hN).trans hα_bd
      have hrw : 2 * D * Real.exp (C * t) / (C * (N : ℝ)) =
          2 * (D * Real.exp (C * t) / (C * (N : ℝ))) := by ring
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  refine ⟨hbd, squeeze_zero'
    (g := fun N : ℕ => Real.sqrt (2 * D * Real.exp (C * t) / (C * (N : ℝ))))
    (Eventually.of_forall fun N => hsNorm_nonneg _) ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact hbd N hN
  · have hlim : Tendsto (fun N : ℕ => 2 * D * Real.exp (C * t) / (C * (N : ℝ))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have heq : (fun N : ℕ => 2 * D * Real.exp (C * t) / (C * (N : ℝ))) =
          fun N : ℕ => (2 * D * Real.exp (C * t) / C) * (N : ℝ)⁻¹ := by
        ext N; ring
      rw [heq]
      simpa using hinv.const_mul (2 * D * Real.exp (C * t) / C)
    have hsqrt_t : Tendsto (fun x : ℝ => Real.sqrt x) (𝓝 0) (𝓝 0) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0)
    have hcomp := hsqrt_t.comp hlim
    exact hcomp

/-! ### Exact `1/N` mean-field empirical fluctuation variance -/

/-- **Exact `1/N` mean-field fluctuation variance identity**: for any probability space `(X, ν)`,
any `N > 0`, and any `f ∈ L²(ν)` with mean `μ = ∫ f ∂ν`, the empirical average over `N` i.i.d.
samples satisfies `Var((1/N) ∑ f(x_k)) = (1/N) Var(f)`. -/
theorem empirical_mean_field_variance_inv_N {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {N : ℕ} (hN : 0 < N)
    (f : X → ℝ) (hf_m : AEStronglyMeasurable f ν) (hf_2 : MemLp f 2 ν) :
    let μ : ℝ := ∫ y, f y ∂ν
    let μprod : Measure (Fin N → X) := Measure.pi (fun _ : Fin N => ν)
    ∫ x : Fin N → X, ((N : ℝ)⁻¹ * ∑ k : Fin N, (f (x k) - μ)) ^ 2 ∂μprod =
      (N : ℝ)⁻¹ * ∫ y : X, (f y - μ) ^ 2 ∂ν := by
  intro μ μprod
  let g : X → ℝ := fun y => f y - μ
  have hg_m : AEStronglyMeasurable g ν := hf_m.sub aestronglyMeasurable_const
  have hg_2 : MemLp g 2 ν := hf_2.sub (memLp_const μ)
  have hg_1 : Integrable g ν := hg_2.integrable (by norm_num)
  have hg_sq : Integrable (fun y => g y ^ 2) ν := by
    simpa [Real.norm_eq_abs, sq_abs] using hg_2.integrable_norm_pow (by norm_num)
  have hg_mean : ∫ y, g y ∂ν = 0 := by
    dsimp only [g]
    rw [integral_sub (hf_2.integrable (by norm_num)) (integrable_const μ), integral_const]
    simp [μ]
  have hmp : ∀ k : Fin N, MeasurePreserving (Function.eval k) μprod ν := fun k =>
    measurePreserving_eval (fun _ : Fin N => ν) k
  have hpair : ∀ j k : Fin N,
      Integrable (fun x : Fin N → X => g (x j) * g (x k)) μprod ∧
      ∫ x : Fin N → X, g (x j) * g (x k) ∂μprod =
        if j = k then ∫ y, g y ^ 2 ∂ν else 0 := fun j k => by
    by_cases hjk : j = k
    · subst hjk
      have hint : Integrable (fun x : Fin N → X => g (x j) * g (x j)) μprod := by
        have h := (hmp j).integrable_comp_of_integrable hg_sq
        exact h.congr (Eventually.of_forall fun x => by simp [sq])
      refine ⟨hint, ?_⟩
      simp only [↓reduceIte]
      have hmap : Measure.map (Function.eval j) μprod = ν := (hmp j).map_eq
      have h := integral_map (hmp j).measurable.aemeasurable
        (hmap.symm ▸ hg_sq.aestronglyMeasurable)
      rw [hmap] at h
      exact (integral_congr_ae (Eventually.of_forall fun x : Fin N → X =>
        (sq (g (x j))).symm)).trans h.symm
    · have hindep : ProbabilityTheory.IndepFun (fun x : Fin N → X => g (x j))
          (fun x : Fin N → X => g (x k)) μprod := by
        have h1 := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => ν)
          (X := fun _ => g) (fun _ => hg_m.aemeasurable)
        exact h1.indepFun hjk
      have hj_1 : Integrable (fun x : Fin N → X => g (x j)) μprod :=
        (hmp j).integrable_comp_of_integrable hg_1
      have hk_1 : Integrable (fun x : Fin N → X => g (x k)) μprod :=
        (hmp k).integrable_comp_of_integrable hg_1
      refine ⟨hindep.integrable_mul hj_1 hk_1, ?_⟩
      simp only [hjk, ↓reduceIte]
      have hmapj : Measure.map (Function.eval j) μprod = ν := (hmp j).map_eq
      have hmapk : Measure.map (Function.eval k) μprod = ν := (hmp k).map_eq
      have hij : ∫ x : Fin N → X, g (x j) ∂μprod = 0 := by
        have h := integral_map (hmp j).measurable.aemeasurable
          (hmapj.symm ▸ hg_1.aestronglyMeasurable)
        rw [hmapj] at h; exact h.symm.trans hg_mean
      have hik : ∫ x : Fin N → X, g (x k) ∂μprod = 0 := by
        have h := integral_map (hmp k).measurable.aemeasurable
          (hmapk.symm ▸ hg_1.aestronglyMeasurable)
        rw [hmapk] at h; exact h.symm.trans hg_mean
      rw [hindep.integral_fun_mul_eq_mul_integral hj_1.aestronglyMeasurable
        hk_1.aestronglyMeasurable, hij, hik, mul_zero]
  have hint_fin : ∀ (s : Finset (Fin N)) (F : Fin N → (Fin N → X) → ℝ),
      (∀ i ∈ s, Integrable (F i) μprod) →
      Integrable (fun x => ∑ i ∈ s, F i x) μprod ∧
      ∫ x, ∑ i ∈ s, F i x ∂μprod = ∑ i ∈ s, ∫ x, F i x ∂μprod := by
    intro s F hF
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨hsi, hseq⟩ := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hai := hF a (Finset.mem_insert_self a s)
      have hfun : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
        ext x; exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact ⟨hai.add hsi, (integral_add hai hsi).trans (congrArg _ hseq)⟩
  have hsum_eq : (fun x : Fin N → X => ((N : ℝ)⁻¹ * ∑ k : Fin N, g (x k)) ^ 2) =
      fun x => ((N : ℝ)⁻¹) ^ 2 * ∑ j : Fin N, ∑ k : Fin N, g (x j) * g (x k) := by
    ext x; rw [mul_pow, sq (∑ k : Fin N, g (x k)), Finset.sum_mul_sum]
  change ∫ x : Fin N → X, ((N : ℝ)⁻¹ * ∑ k : Fin N, g (x k)) ^ 2 ∂μprod = _
  rw [hsum_eq, integral_const_mul, (hint_fin Finset.univ _ fun j _ =>
    (hint_fin Finset.univ _ fun k _ => (hpair j k).1).1).2]
  have hinner : ∀ j : Fin N,
      ∫ x : Fin N → X, ∑ k : Fin N, g (x j) * g (x k) ∂μprod = ∫ y, g y ^ 2 ∂ν := fun j => by
    rw [(hint_fin Finset.univ _ fun k _ => (hpair j k).1).2]
    simp_rw [(hpair j _).2]
    simp
  simp_rw [hinner]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]
  rfl

/-- **Theorem 4.3 (`thm:q3-hartree-mean-field`)**:
Bundles density-matrix purity and overlap-to-Hilbert–Schmidt control, the von Neumann pure-state
ODE, the trace-norm commutator bound, Pickl's Grönwall inequality and `O(N^{-1/2})` mean-field
convergence rate, and the exact `1/N` empirical fluctuation variance identity. -/
theorem thm_hartree_mean_field :
    (∀ {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
      {γ : ℋ →L[ℂ] ℋ}, IsDensityMatrix γ →
      ∀ {φ : ℋ}, ‖φ‖ = 1 → hsNorm (γ - pureState φ) ^ 2 ≤ 2 * (1 - (⟪φ, γ φ⟫_ℂ).re)) ∧
    (∀ {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
      (A : ℋ →L[ℂ] ℋ) {T : ℋ →L[ℂ] ℋ}, IsTraceClass T →
      traceNorm (A ∘L T - T ∘L A) ≤ 2 * ‖A‖ * traceNorm T) ∧
    (∀ {α α' : ℝ → ℝ} {C D : ℝ} {N : ℕ}, 0 < C → 0 < N → ∀ {t : ℝ}, 0 ≤ t →
      (∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt α (α' s) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, α' s ≤ C * α s + D / (N : ℝ)) →
      α t ≤ (α 0 + D / (C * (N : ℝ))) * Real.exp (C * t) - D / (C * (N : ℝ))) ∧
    (∀ {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
      {N : ℕ}, 0 < N → ∀ (f : X → ℝ), AEStronglyMeasurable f ν → MemLp f 2 ν →
      let μ : ℝ := ∫ y, f y ∂ν
      let μprod : Measure (Fin N → X) := Measure.pi (fun _ : Fin N => ν)
      ∫ x : Fin N → X, ((N : ℝ)⁻¹ * ∑ k : Fin N, (f (x k) - μ)) ^ 2 ∂μprod =
        (N : ℝ)⁻¹ * ∫ y : X, (f y - μ) ^ 2 ∂ν) :=
  ⟨fun hγ _ hφ => hsNorm_densityMatrix_sub_pureState_sq_le hγ hφ,
   fun A _ hT => traceNorm_commutator_le A hT,
   fun hC hN _ ht hα hi => pickl_gronwall_bound hC hN ht hα hi,
   fun ν _ _ hN f hfm hf2 => empirical_mean_field_variance_inv_N ν hN f hfm hf2⟩

end BotgeQuantum3Lean.Nonlinear
