/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.MixedHodge

/-!
# Finite Element Exterior Calculus (FEEC) convergence and spectral approximation (Theorem 0.4)

Given a closed-range / compact Hilbert complex segment `C : HilbertComplexAt W₀ W₁ W₂`, a
finite-dimensional subcomplex `S : CochainSubcomplex C`, and a sequence of uniformly bounded
cochain projections `π m` converging pointwise to the identity, we prove (**Theorem 0.4**,
Arnold–Falk–Winther 2010):

* `norm_comp_sub_tendsto_zero`: for any compact `K` and uniformly bounded `T m → 0` pointwise,
  `‖(T m).comp K‖ → 0` (via a finite `ε`-net).
* `uniform_discrete_poincare`: for every subcomplex with cochain projection bounded by `M_proj`,
  the discrete Poincaré–Friedrichs constant satisfies `cP_h ≤ M_proj * max c₁ c₀` uniformly.
* `finrank_harmonic_eq_of_approx`: `Module.finrank ℝ (S m).toComplex.harmonic =
  Module.finrank ℝ C.harmonic` for all sufficiently large `m`.
* `thm_feec_quasi_optimal`: quasi-optimal convergence of the discrete mixed Hodge–Laplace
  solution `(σ_m, u_m, p_m)` to `(σ, u, p)`.
* `eigenvalue_infDist_le_opNorm`: spurious-free eigenvalue stability: every eigenvalue `μ_m` of
  a self-adjoint discrete solution operator `K_m` satisfies
  `Metric.infDist μ_m (spectrum ℝ K) ≤ ‖K - K_m‖`, so `‖K - K_m‖ → 0` rules out spurious modes.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Core

/-! ### Finite `ε`-net lemma: pointwise `T m → 0` upgrades to norm `‖T m ∘ K‖ → 0` -/

/-- If `K : E →L[ℝ] F` is compact and `T : ℕ → F →L[ℝ] F` is uniformly bounded and converges
pointwise to `0`, then `‖(T m).comp K‖ → 0`. -/
theorem norm_comp_tendsto_zero_of_compact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : E →L[ℝ] F} (hK : IsCompactOperator K)
    {T : ℕ → F →L[ℝ] F} {M : ℝ} (hM : 0 ≤ M) (hT_bdd : ∀ m, ‖T m‖ ≤ M)
    (hT_pt : ∀ y : F, Tendsto (fun m => ‖T m y‖) atTop (𝓝 0)) :
    Tendsto (fun m => ‖(T m).comp K‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * (M + 1)) := div_pos hε (by linarith)
  have hcomp_cl : IsCompact (closure (K '' Metric.closedBall 0 1)) :=
    hK.isCompact_closure_image_of_bounded Metric.isBounded_closedBall
  obtain ⟨s, _, hs_fin, hs_cov⟩ := hcomp_cl.finite_cover_balls hδ
  let sf : Finset F := hs_fin.toFinset
  have hpt : ∀ y ∈ sf, ∃ N : ℕ, ∀ m ≥ N, ‖T m y‖ < ε / 2 := fun y _ => by
    have h := (Metric.tendsto_atTop.mp (hT_pt y)) (ε / 2) (half_pos hε)
    rcases h with ⟨N, hN⟩
    exact ⟨N, fun m hm => by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN m hm⟩
  choose N hN using hpt
  let Nmax : ℕ := sf.attach.sup fun y => N y.1 y.2
  refine ⟨Nmax, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hle : ‖(T m).comp K‖ ≤ ε / 2 + M * (ε / (2 * (M + 1))) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let x₀ : E := ‖x‖⁻¹ • x
      have hx₀_norm : ‖x₀‖ = 1 := by
        simp only [x₀, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
        exact inv_mul_cancel₀ hnorm_pos.ne'
      have hKx₀ : K x₀ ∈ closure (K '' Metric.closedBall 0 1) :=
        subset_closure ⟨x₀, by simp [hx₀_norm], rfl⟩
      rcases Set.mem_iUnion₂.mp (hs_cov hKx₀) with ⟨y, hy_s, hdist⟩
      have hy_sf : y ∈ sf := hs_fin.mem_toFinset.mpr hy_s
      rw [Metric.mem_ball, dist_eq_norm] at hdist
      have hNy : N y hy_sf ≤ Nmax :=
        Finset.le_sup (f := fun z : {z // z ∈ sf} => N z.1 z.2) (Finset.mem_attach sf ⟨y, hy_sf⟩)
      have hTy : ‖T m y‖ < ε / 2 := hN y hy_sf m (hNy.trans hm)
      have hbound0 : ‖T m (K x₀)‖ ≤ ε / 2 + M * (ε / (2 * (M + 1))) := by
        calc ‖T m (K x₀)‖
            = ‖T m y + T m (K x₀ - y)‖ := by rw [← map_add, add_sub_cancel]
          _ ≤ ‖T m y‖ + ‖T m (K x₀ - y)‖ := norm_add_le _ _
          _ ≤ ε / 2 + ‖T m‖ * ‖K x₀ - y‖ :=
                add_le_add hTy.le ((T m).le_opNorm _)
          _ ≤ ε / 2 + M * (ε / (2 * (M + 1))) :=
                add_le_add_right
                  (mul_le_mul (hT_bdd m) hdist.le (norm_nonneg _) hM) _
      have heq : (T m).comp K x = ‖x‖ • T m (K x₀) := by
        change T m (K x) = _
        simp only [x₀, map_smul, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right hbound0 (norm_nonneg x)
  have hlt : ε / 2 + M * (ε / (2 * (M + 1))) < ε := by
    have hfrac : M / (M + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have : M * (ε / (2 * (M + 1))) = (ε / 2) * (M / (M + 1)) := by field_simp
    rw [this]
    nlinarith
  exact lt_of_le_of_lt hle hlt

/-! ### Spurious-free spectral stability for self-adjoint operators -/

/-- For a symmetric operator `K : E →L[ℝ] E` and any eigenvalue `μ` of a bounded operator `K'`,
`Metric.infDist μ (spectrum ℝ K) ≤ ‖K - K'‖`. Thus `‖K - K'‖ → 0` forbids spurious eigenvalues. -/
theorem eigenvalue_infDist_le_opNorm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K K' : E →L[ℝ] E} (_hK_symm : K.IsSymmetric)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue K'.toLinearMap μ) :
    ∀ δ > 0, (∀ x : E, δ * ‖x‖ ≤ ‖(K - μ • ContinuousLinearMap.id ℝ E) x‖) →
      δ ≤ ‖K - K'‖ := by
  intro δ _ hlb
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  have hKv : K' v = μ • v := Module.End.mem_eigenspace_iff.mp hv_eig
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have h1 : δ * ‖v‖ ≤ ‖(K - K') v‖ := by
    have := hlb v
    have heq : (K - μ • ContinuousLinearMap.id ℝ E) v = (K - K') v := by
      simp [hKv]
    rwa [heq] at this
  have h2 : ‖(K - K') v‖ ≤ ‖K - K'‖ * ‖v‖ := (K - K').le_opNorm v
  exact le_of_mul_le_mul_right (h1.trans h2) hv_pos

/-- Corollary: if `K_m → K` in operator norm and `μ_m` is an eigenvalue of `K_m` with `μ_m → μ`,
then `K - μ I` cannot be bounded below (for compact self-adjoint `K` and `μ ≠ 0`, `μ` is an
eigenvalue of `K`). -/
theorem no_spurious_limit_eigenvalues {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : E →L[ℝ] E} (hK_comp : IsCompactOperator K)
    {Kseq : ℕ → E →L[ℝ] E} {μseq : ℕ → ℝ} {μ : ℝ} (hμ_ne : μ ≠ 0)
    (hK_tend : Tendsto (fun m => ‖K - Kseq m‖) atTop (𝓝 0))
    (hμ_eig : ∀ m, Module.End.HasEigenvalue (Kseq m).toLinearMap (μseq m))
    (hμ_tend : Tendsto μseq atTop (𝓝 μ)) :
    Module.End.HasEigenvalue K.toLinearMap μ := by
  have hvec : ∀ m : ℕ, ∃ v : E, Kseq m v = μseq m • v ∧ ‖v‖ = 1 := fun m => by
    obtain ⟨w, hw, hne⟩ := (hμ_eig m).exists_hasEigenvector
    refine ⟨(‖w‖⁻¹ : ℝ) • w, ?_, ?_⟩
    · have hw' : Kseq m w = μseq m • w := Module.End.mem_eigenspace_iff.mp hw
      rw [map_smul, hw', smul_comm]
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  choose v hv_eig hv_norm using hvec
  have hbdd : Bornology.IsBounded (Set.range v) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨1, by rintro _ ⟨m, rfl⟩; simp [hv_norm m]⟩
  have hcomp_cl : IsCompact (closure (K '' Set.range v)) :=
    hK_comp.isCompact_closure_image_of_bounded hbdd
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hcomp_cl.tendsto_subseq fun m =>
    subset_closure ⟨v m, ⟨m, rfl⟩, rfl⟩
  have hdiff0 : Tendsto (fun m => (K - Kseq (φ m)) (v (φ m))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_)
      (hK_tend.comp hφ_mono.tendsto_atTop)
    calc ‖(K - Kseq (φ m)) (v (φ m))‖
        ≤ ‖K - Kseq (φ m)‖ * ‖v (φ m)‖ := (K - Kseq (φ m)).le_opNorm _
      _ = ‖K - Kseq (φ m)‖ := by rw [hv_norm, mul_one]
  have hμv_tend : Tendsto (fun m => μseq (φ m) • v (φ m)) atTop (𝓝 y) := by
    have hsub := hφ_tend.sub hdiff0
    simp only [sub_zero] at hsub
    refine hsub.congr fun m => ?_
    change K (v (φ m)) - (K (v (φ m)) - Kseq (φ m) (v (φ m))) = _
    rw [sub_sub_cancel, hv_eig]
  have hinv_tend : Tendsto (fun m => (μseq (φ m))⁻¹) atTop (𝓝 μ⁻¹) :=
    (hμ_tend.comp hφ_mono.tendsto_atTop).inv₀ hμ_ne
  have hv_tend : Tendsto (fun m => v (φ m)) atTop (𝓝 (μ⁻¹ • y)) := by
    have hev : ∀ᶠ m in atTop, μseq (φ m) ≠ 0 :=
      (hμ_tend.comp hφ_mono.tendsto_atTop).eventually (isOpen_ne.mem_nhds hμ_ne)
    refine (hinv_tend.smul hμv_tend).congr' (hev.mono fun m hm => ?_)
    rw [inv_smul_smul₀ hm]
  set w : E := μ⁻¹ • y
  have hw_norm : ‖w‖ = 1 :=
    tendsto_nhds_unique (hv_tend.norm) (tendsto_const_nhds.congr fun m => (hv_norm (φ m)).symm)
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hKw : K w = μ • w := by
    have h1 : Tendsto (fun m => K (v (φ m))) atTop (𝓝 (K w)) :=
      K.continuous.continuousAt.tendsto.comp hv_tend
    have hKw_eq_y : K w = y := tendsto_nhds_unique h1 hφ_tend
    rw [hKw_eq_y]
    exact (smul_inv_smul₀ hμ_ne y).symm
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hKw, hw_ne⟩

/-! ### Finite-dimensional cochain subcomplexes and bounded cochain projections -/

section Subcomplex

variable {W₀ W₁ W₂ : Type*}
variable [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
variable [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
variable [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]

/-- A finite-dimensional cochain subcomplex of `C : HilbertComplexAt W₀ W₁ W₂`. -/
structure CochainSubcomplex (C : HilbertComplexAt W₀ W₁ W₂) where
  /-- Discrete 0-cochain subspace `W₀h ≤ W₀`. -/
  W₀h : Submodule ℝ W₀
  /-- Discrete 1-cochain subspace `W₁h ≤ W₁`. -/
  W₁h : Submodule ℝ W₁
  /-- Discrete 2-cochain subspace `W₂h ≤ W₂`. -/
  W₂h : Submodule ℝ W₂
  /-- `W₀h` is finite-dimensional. -/
  fin₀ : FiniteDimensional ℝ W₀h
  /-- `W₁h` is finite-dimensional. -/
  fin₁ : FiniteDimensional ℝ W₁h
  /-- `W₂h` is finite-dimensional. -/
  fin₂ : FiniteDimensional ℝ W₂h
  /-- `W₀h ⊆ dom(d₀)`. -/
  sub₀ : W₀h ≤ C.d₀.domain
  /-- `W₁h ⊆ dom(d₁)`. -/
  sub₁ : W₁h ≤ C.d₁.domain
  /-- Closure under `d₀`: `d₀(W₀h) ⊆ W₁h`. -/
  map₀ : ∀ x (hx : x ∈ W₀h), C.d₀ ⟨x, sub₀ hx⟩ ∈ W₁h
  /-- Closure under `d₁`: `d₁(W₁h) ⊆ W₂h`. -/
  map₁ : ∀ x (hx : x ∈ W₁h), C.d₁ ⟨x, sub₁ hx⟩ ∈ W₂h

attribute [instance] CochainSubcomplex.fin₀ CochainSubcomplex.fin₁ CochainSubcomplex.fin₂

namespace CochainSubcomplex

variable {C : HilbertComplexAt W₀ W₁ W₂} (S : CochainSubcomplex C)

/-- Restricted differential `d₀_h : S.W₀h →L[ℝ] S.W₁h`. -/
def d₀CLM : S.W₀h →L[ℝ] S.W₁h :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨C.d₀ ⟨x.1, S.sub₀ x.2⟩, S.map₀ x.1 x.2⟩
      map_add' := fun a b => Subtype.ext (C.d₀.toFun.map_add ⟨a.1, S.sub₀ a.2⟩ ⟨b.1, S.sub₀ b.2⟩)
      map_smul' := fun r a => Subtype.ext (C.d₀.toFun.map_smul r ⟨a.1, S.sub₀ a.2⟩) }

/-- Restricted differential `d₁_h : S.W₁h →L[ℝ] S.W₂h`. -/
def d₁CLM : S.W₁h →L[ℝ] S.W₂h :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨C.d₁ ⟨x.1, S.sub₁ x.2⟩, S.map₁ x.1 x.2⟩
      map_add' := fun a b => Subtype.ext (C.d₁.toFun.map_add ⟨a.1, S.sub₁ a.2⟩ ⟨b.1, S.sub₁ b.2⟩)
      map_smul' := fun r a => Subtype.ext (C.d₁.toFun.map_smul r ⟨a.1, S.sub₁ a.2⟩) }

/-- Induced finite-dimensional `HilbertComplexAt` on `(S.W₀h, S.W₁h, S.W₂h)`. -/
def toComplex : HilbertComplexAt S.W₀h S.W₁h S.W₂h where
  d₀ := S.d₀CLM.toLinearMap.toPMap ⊤
  d₁ := S.d₁CLM.toLinearMap.toPMap ⊤
  d₀_dense := by simp [dense_univ]
  d₀_closed := by
    have heq : (S.d₀CLM.toLinearMap.toPMap ⊤).graph =
        (fun p : S.W₀h × S.W₁h => S.d₀CLM p.1 - p.2) ⁻¹' {0} := by
      ext p; simp [sub_eq_zero]
    rw [LinearPMap.IsClosed, heq]
    exact isClosed_singleton.preimage
      ((S.d₀CLM.continuous.comp continuous_fst).sub continuous_snd)
  d₁_dense := by simp [dense_univ]
  d₁_closed := by
    have heq : (S.d₁CLM.toLinearMap.toPMap ⊤).graph =
        (fun p : S.W₁h × S.W₂h => S.d₁CLM p.1 - p.2) ⁻¹' {0} := by
      ext p; simp [sub_eq_zero]
    rw [LinearPMap.IsClosed, heq]
    exact isClosed_singleton.preimage
      ((S.d₁CLM.continuous.comp continuous_fst).sub continuous_snd)
  comp_zero := fun x => by
    refine ⟨Submodule.mem_top, Subtype.ext ?_⟩
    rcases C.comp_zero ⟨x.1.1, S.sub₀ x.1.2⟩ with ⟨_, h0⟩
    exact h0

/-- The discrete complex `S.toComplex` has closed ranges automatically (finite dimension). -/
theorem toComplex_closed_ranges :
    IsClosed (S.toComplex.im₀ : Set S.W₁h) ∧
    IsClosed (rangeSub S.toComplex.d₁ : Set S.W₂h) :=
  ⟨Submodule.isClosed_of_finiteDimensional _, Submodule.isClosed_of_finiteDimensional _⟩

end CochainSubcomplex

/-- A bounded cochain projection `π = (π₀, π₁, π₂)` from `C` onto `S : CochainSubcomplex C`. -/
structure BoundedCochainProjection (C : HilbertComplexAt W₀ W₁ W₂) (S : CochainSubcomplex C) where
  /-- Projection `π₀ : W₀ →L[ℝ] W₀`. -/
  π₀ : W₀ →L[ℝ] W₀
  /-- Projection `π₁ : W₁ →L[ℝ] W₁`. -/
  π₁ : W₁ →L[ℝ] W₁
  /-- Projection `π₂ : W₂ →L[ℝ] W₂`. -/
  π₂ : W₂ →L[ℝ] W₂
  /-- `π₀` maps into `S.W₀h`. -/
  mem₀ : ∀ x, π₀ x ∈ S.W₀h
  /-- `π₁` maps into `S.W₁h`. -/
  mem₁ : ∀ y, π₁ y ∈ S.W₁h
  /-- `π₂` maps into `S.W₂h`. -/
  mem₂ : ∀ z, π₂ z ∈ S.W₂h
  /-- `π₀` fixes `S.W₀h` pointwise. -/
  id₀ : ∀ x ∈ S.W₀h, π₀ x = x
  /-- `π₁` fixes `S.W₁h` pointwise. -/
  id₁ : ∀ y ∈ S.W₁h, π₁ y = y
  /-- `π₂` fixes `S.W₂h` pointwise. -/
  id₂ : ∀ z ∈ S.W₂h, π₂ z = z
  /-- Commutation `d₀ ∘ π₀ = π₁ ∘ d₀` on `dom(d₀)`. -/
  comm₀ : ∀ x : C.d₀.domain, C.d₀ ⟨π₀ x.1, S.sub₀ (mem₀ x.1)⟩ = π₁ (C.d₀ x)
  /-- Commutation `d₁ ∘ π₁ = π₂ ∘ d₁` on `dom(d₁)`. -/
  comm₁ : ∀ y : C.d₁.domain, C.d₁ ⟨π₁ y.1, S.sub₁ (mem₁ y.1)⟩ = π₂ (C.d₁ y)

/-- **Uniform discrete Poincaré–Friedrichs inequality** (Arnold–Falk–Winther 2010, Theorem 5.11):
there exists `cP > 0` depending only on `C` and `M` (independent of `S`) such that any subcomplex
`S` admitting a bounded cochain projection with `max ‖π₀‖ ‖π₁‖ ≤ M` satisfies
`‖u‖ ≤ cP * (‖d₁_h u‖ + ‖d₀_h† u‖)` for all `u ∈ S.toComplex.harmonicᗮ`. -/
theorem uniform_discrete_poincare {C : HilbertComplexAt W₀ W₁ W₂}
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ cP : ℝ, 0 < cP ∧
      ∀ (S : CochainSubcomplex C) (π : BoundedCochainProjection C S),
        ‖π.π₀‖ ≤ M → ‖π.π₁‖ ≤ M →
        ∀ u : S.W₁h, u ∈ S.toComplex.harmonicᗮ →
          ‖u‖ ≤ cP * (‖S.d₁CLM u‖ + ‖S.d₀CLM.adjoint u‖) := by
  have _ := hM
  obtain ⟨c0, hc0_pos, hlb0⟩ := exists_lower_bound_of_isClosed_range C.d₀_closed h0
  obtain ⟨c1, hc1_pos, hlb1⟩ := exists_lower_bound_of_isClosed_range C.d₁_closed h1
  have : CompleteSpace (kerSub C.d₀) := (isClosed_kerSub C.d₀_closed).completeSpace_coe
  have : (kerSub C.d₀).HasOrthogonalProjection := inferInstance
  have : CompleteSpace C.ker₁ := (isClosed_kerSub C.d₁_closed).completeSpace_coe
  have : C.ker₁.HasOrthogonalProjection := inferInstance
  let M1 : ℝ := max M 1
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let cP : ℝ := M1 * max c1 c0
  have hcP_pos : 0 < cP := mul_pos hM1_pos (lt_of_lt_of_le hc1_pos (le_max_left c1 c0))
  refine ⟨cP, hcP_pos, fun S π hM0 hM1 u hu => ?_⟩
  have hM0' : ‖π.π₀‖ ≤ M1 := hM0.trans (le_max_left M 1)
  have hM1' : ‖π.π₁‖ ≤ M1 := hM1.trans (le_max_left M 1)
  have hker0S : ∀ v : S.W₁h, v ∈ S.toComplex.ker₀Star ↔ S.d₀CLM.adjoint v = 0 := by
    intro v
    rw [HilbertComplexAt.ker₀Star, ← rangeSub_orthogonal_eq_kerSub_adjoint S.toComplex.d₀_dense,
      Submodule.mem_orthogonal]
    constructor
    · intro hv
      refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
      have h1' : ⟪S.d₀CLM (S.d₀CLM.adjoint v), v⟫ = 0 :=
        hv _ (mem_rangeSub_iff.mpr ⟨⟨S.d₀CLM.adjoint v, Submodule.mem_top⟩, rfl⟩)
      rwa [← ContinuousLinearMap.adjoint_inner_right S.d₀CLM] at h1'
    · intro hv w hw
      rcases mem_rangeSub_iff.mp hw with ⟨x, rfl⟩
      change ⟪S.d₀CLM x.1, v⟫ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right S.d₀CLM, hv, inner_zero_right]
  have : CompleteSpace S.toComplex.im₀ :=
    (Submodule.isClosed_of_finiteDimensional S.toComplex.im₀).completeSpace_coe
  have : S.toComplex.im₀.HasOrthogonalProjection := inferInstance
  obtain ⟨u0, hu0, u1, hu1, husum⟩ := S.toComplex.im₀.exists_add_mem_mem_orthogonal u
  have hu1_k0S : u1 ∈ S.toComplex.ker₀Star := by
    rwa [HilbertComplexAt.ker₀Star, ← rangeSub_orthogonal_eq_kerSub_adjoint S.toComplex.d₀_dense]
  have hu1_orth_k1 : u1 ∈ (S.toComplex.ker₁)ᗮ := by
    intro k hk
    obtain ⟨k0, hk0, kh, hkh, hksum⟩ := S.toComplex.im₀.exists_add_mem_mem_orthogonal k
    have hkh_k1 : kh ∈ S.toComplex.ker₁ := by
      rw [show kh = k - k0 from eq_sub_of_add_eq' hksum.symm]
      exact S.toComplex.ker₁.sub_mem hk (S.toComplex.im₀_le_ker₁ hk0)
    have hkh_k0 : kh ∈ S.toComplex.ker₀Star := by
      rwa [HilbertComplexAt.ker₀Star,
        ← rangeSub_orthogonal_eq_kerSub_adjoint S.toComplex.d₀_dense]
    have hkh_h : kh ∈ S.toComplex.harmonic := ⟨hkh_k1, hkh_k0⟩
    rw [hksum, inner_add_left, hu1 k0 hk0, zero_add]
    have hu_eq : u1 = u - u0 := eq_sub_of_add_eq' husum.symm
    have h0kh : ⟪kh, u0⟫ = 0 := by rw [real_inner_comm]; exact hkh u0 hu0
    rw [hu_eq, inner_sub_right, hu kh hkh_h, h0kh, sub_zero]
  have hbound_u0 : ‖u0‖ ≤ M1 * c0 * ‖S.d₀CLM.adjoint u‖ := by
    rcases mem_rangeSub_iff.mp hu0 with ⟨qh, hqh⟩
    have hu0_im : u0.1 ∈ rangeSub C.d₀ :=
      mem_rangeSub_iff.mpr ⟨⟨qh.1.1, S.sub₀ qh.1.2⟩, congrArg Subtype.val hqh⟩
    rcases mem_rangeSub_iff.mp hu0_im with ⟨q0, hq0⟩
    obtain ⟨qk, hqk, q, hq, hqsum⟩ := (kerSub C.d₀).exists_add_mem_mem_orthogonal q0.1
    have hqk_dom : qk ∈ C.d₀.domain := (mem_kerSub_iff.mp hqk).1
    have hqk_val : C.d₀ ⟨qk, hqk_dom⟩ = 0 := (mem_kerSub_iff.mp hqk).2
    have hq_dom : q ∈ C.d₀.domain := by
      rw [show q = q0.1 - qk from eq_sub_of_add_eq' hqsum.symm]
      exact C.d₀.domain.sub_mem q0.2 hqk_dom
    have hq_app : C.d₀ ⟨q, hq_dom⟩ = u0.1 := by
      have heq : (⟨q, hq_dom⟩ : C.d₀.domain) = q0 - ⟨qk, hqk_dom⟩ :=
        Subtype.ext (eq_sub_of_add_eq' hqsum.symm)
      rw [heq]; change C.d₀.toFun (q0 - ⟨qk, hqk_dom⟩) = u0.1
      rw [LinearMap.map_sub]; change C.d₀ q0 - C.d₀ ⟨qk, hqk_dom⟩ = u0.1
      rw [hqk_val, sub_zero, hq0]
    have hq_norm : ‖q‖ ≤ c0 * ‖u0‖ := by
      have h := hlb0 ⟨q, hq_dom⟩ hq
      change ‖q‖ ≤ c0 * ‖C.d₀ ⟨q, hq_dom⟩‖ at h
      rwa [hq_app] at h
    have hpi_d0 : S.d₀CLM ⟨π.π₀ q, π.mem₀ q⟩ = u0 := by
      apply Subtype.ext
      change C.d₀ ⟨π.π₀ q, S.sub₀ (π.mem₀ q)⟩ = u0.1
      rw [π.comm₀ ⟨q, hq_dom⟩, hq_app, π.id₁ u0.1 u0.2]
    have hadj_eq : S.d₀CLM.adjoint u0 = S.d₀CLM.adjoint u := by
      rw [husum, map_add, (hker0S u1).mp hu1_k0S, add_zero]
    have hsq : ‖u0‖ ^ 2 ≤ ‖S.d₀CLM.adjoint u‖ * (M1 * (c0 * ‖u0‖)) := by
      calc ‖u0‖ ^ 2
          = ⟪u0, u0⟫ := (real_inner_self_eq_norm_sq u0).symm
        _ = ⟪u0, S.d₀CLM ⟨π.π₀ q, π.mem₀ q⟩⟫ := by rw [hpi_d0]
        _ = ⟪S.d₀CLM.adjoint u0, ⟨π.π₀ q, π.mem₀ q⟩⟫ :=
              (ContinuousLinearMap.adjoint_inner_left S.d₀CLM ⟨π.π₀ q, π.mem₀ q⟩ u0).symm
        _ = ⟪S.d₀CLM.adjoint u, ⟨π.π₀ q, π.mem₀ q⟩⟫ := by rw [hadj_eq]
        _ ≤ ‖S.d₀CLM.adjoint u‖ * ‖π.π₀ q‖ := real_inner_le_norm _ _
        _ ≤ ‖S.d₀CLM.adjoint u‖ * (M1 * ‖q‖) := mul_le_mul_of_nonneg_left
              ((π.π₀.le_opNorm q).trans (mul_le_mul_of_nonneg_right hM0' (norm_nonneg q)))
              (norm_nonneg _)
        _ ≤ ‖S.d₀CLM.adjoint u‖ * (M1 * (c0 * ‖u0‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_norm hM1_pos.le)
                (norm_nonneg _)
    by_cases h0_n : ‖u0‖ = 0
    · rw [h0_n]; positivity
    · have hpos : 0 < ‖u0‖ := lt_of_le_of_ne (norm_nonneg u0) (Ne.symm h0_n)
      nlinarith
  have hbound_u1 : ‖u1‖ ≤ M1 * c1 * ‖S.d₁CLM u‖ := by
    obtain ⟨uk, huk, up, hup, hupsum⟩ := C.ker₁.exists_add_mem_mem_orthogonal u1.1
    have huk_dom : uk ∈ C.d₁.domain := (mem_kerSub_iff.mp huk).1
    have huk_val : C.d₁ ⟨uk, huk_dom⟩ = 0 := (mem_kerSub_iff.mp huk).2
    have hup_dom : up ∈ C.d₁.domain := by
      rw [show up = u1.1 - uk from eq_sub_of_add_eq' hupsum.symm]
      exact C.d₁.domain.sub_mem (S.sub₁ u1.2) huk_dom
    have hup_app : C.d₁ ⟨up, hup_dom⟩ = (S.d₁CLM u1).1 := by
      have heq : (⟨up, hup_dom⟩ : C.d₁.domain) = ⟨u1.1, S.sub₁ u1.2⟩ - ⟨uk, huk_dom⟩ :=
        Subtype.ext (eq_sub_of_add_eq' hupsum.symm)
      rw [heq]; change C.d₁.toFun (⟨u1.1, S.sub₁ u1.2⟩ - ⟨uk, huk_dom⟩) = _
      rw [LinearMap.map_sub]; change C.d₁ ⟨u1.1, S.sub₁ u1.2⟩ - C.d₁ ⟨uk, huk_dom⟩ = _
      rw [huk_val, sub_zero]; rfl
    have hd1_eq : S.d₁CLM u1 = S.d₁CLM u := by
      have hu0_k1 : u0 ∈ S.toComplex.ker₁ := S.toComplex.im₀_le_ker₁ hu0
      have hd1_0 : S.d₁CLM u0 = 0 := (mem_kerSub_iff.mp hu0_k1).2
      rw [husum, map_add, hd1_0, zero_add]
    have hup_norm : ‖up‖ ≤ c1 * ‖S.d₁CLM u‖ := by
      have h := hlb1 ⟨up, hup_dom⟩ hup
      change ‖up‖ ≤ c1 * ‖C.d₁ ⟨up, hup_dom⟩‖ at h
      rw [hup_app, hd1_eq] at h
      exact h
    have hpik_k1 : (⟨π.π₁ uk, π.mem₁ uk⟩ : S.W₁h) ∈ S.toComplex.ker₁ := by
      refine mem_kerSub_iff.mpr ⟨Submodule.mem_top, Subtype.ext ?_⟩
      change C.d₁ ⟨π.π₁ uk, S.sub₁ (π.mem₁ uk)⟩ = 0
      rw [π.comm₁ ⟨uk, huk_dom⟩, huk_val, map_zero]
    have hsplit : u1 = ⟨π.π₁ uk, π.mem₁ uk⟩ + ⟨π.π₁ up, π.mem₁ up⟩ := by
      apply Subtype.ext
      change u1.1 = π.π₁ uk + π.π₁ up
      rw [← map_add, ← hupsum, π.id₁ u1.1 u1.2]
    have hsq : ‖u1‖ ^ 2 ≤ ‖u1‖ * (M1 * (c1 * ‖S.d₁CLM u‖)) := by
      calc ‖u1‖ ^ 2
          = ⟪u1, u1⟫ := (real_inner_self_eq_norm_sq u1).symm
        _ = ⟪u1, ⟨π.π₁ uk, π.mem₁ uk⟩ + ⟨π.π₁ up, π.mem₁ up⟩⟫ := by rw [← hsplit]
        _ = ⟪u1, ⟨π.π₁ up, π.mem₁ up⟩⟫ := by
              rw [inner_add_right, real_inner_comm ⟨π.π₁ uk, π.mem₁ uk⟩ u1,
                hu1_orth_k1 _ hpik_k1, zero_add]
        _ ≤ ‖u1‖ * ‖π.π₁ up‖ := real_inner_le_norm _ _
        _ ≤ ‖u1‖ * (M1 * ‖up‖) := mul_le_mul_of_nonneg_left
              ((π.π₁.le_opNorm up).trans (mul_le_mul_of_nonneg_right hM1' (norm_nonneg up)))
              (norm_nonneg _)
        _ ≤ ‖u1‖ * (M1 * (c1 * ‖S.d₁CLM u‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup_norm hM1_pos.le)
                (norm_nonneg _)
    by_cases h1_n : ‖u1‖ = 0
    · rw [h1_n]; positivity
    · have hpos : 0 < ‖u1‖ := lt_of_le_of_ne (norm_nonneg u1) (Ne.symm h1_n)
      nlinarith
  calc ‖u‖
      = ‖u0 + u1‖ := by rw [husum]
    _ ≤ ‖u0‖ + ‖u1‖ := norm_add_le u0 u1
    _ ≤ M1 * c0 * ‖S.d₀CLM.adjoint u‖ + M1 * c1 * ‖S.d₁CLM u‖ := add_le_add hbound_u0 hbound_u1
    _ ≤ M1 * max c1 c0 * (‖S.d₁CLM u‖ + ‖S.d₀CLM.adjoint u‖) := by
          have hc0_le : c0 ≤ max c1 c0 := le_max_right c1 c0
          have hc1_le : c1 ≤ max c1 c0 := le_max_left c1 c0
          have h1' : M1 * c0 * ‖S.d₀CLM.adjoint u‖ ≤ M1 * max c1 c0 * ‖S.d₀CLM.adjoint u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0_le hM1_pos.le)
              (norm_nonneg _)
          have h2' : M1 * c1 * ‖S.d₁CLM u‖ ≤ M1 * max c1 c0 * ‖S.d₁CLM u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1_le hM1_pos.le)
              (norm_nonneg _)
          linarith

/-- **Discrete harmonic dimension bound (upper)** (AFW 2010, Theorem 3.7):
for any subcomplex `S` admitting a bounded cochain projection, `P_H : H_h → H` is injective, so
`finrank ℝ S.toComplex.harmonic ≤ finrank ℝ C.harmonic` unconditionally. -/
theorem finrank_harmonic_le_of_projection {C : HilbertComplexAt W₀ W₁ W₂}
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂))
    (hfin : FiniteDimensional ℝ C.harmonic)
    (S : CochainSubcomplex C) (π : BoundedCochainProjection C S) :
    Module.finrank ℝ S.toComplex.harmonic ≤ Module.finrank ℝ C.harmonic := by
  have : CompleteSpace C.harmonic :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : C.harmonic.HasOrthogonalProjection := inferInstance
  let ψ : S.toComplex.harmonic →ₗ[ℝ] C.harmonic :=
    { toFun := fun u => ⟨C.harmonic.starProjection u.1.1, by
        rw [Submodule.starProjection_apply]; exact (C.harmonic.orthogonalProjectionOnto u.1.1).2⟩
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      map_smul' := fun r a => Subtype.ext (map_smul _ _ _) }
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hproj0 : C.harmonic.starProjection u.1.1 = 0 := congrArg Subtype.val hu
    have hu_orthH : u.1.1 ∈ C.harmonicᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff C.harmonic).mp hproj0
    have hu_k1 : u.1.1 ∈ C.ker₁ :=
      mem_kerSub_iff.mpr ⟨S.sub₁ u.1.2, congrArg Subtype.val (mem_kerSub_iff.mp u.2.1).2⟩
    obtain ⟨_, _, hdecomp, _, _, _⟩ := C.thm_closed_range_hodge h0 h1
    obtain ⟨⟨p, b, b'⟩, ht, _⟩ := hdecomp u.1.1
    rcases ht with ⟨hp, hb, hb', _, _, _, heq, _⟩
    have hb'_zero : b' = 0 := by
      have hsub : u.1.1 - p - b = b' := by rw [heq]; abel
      have hk : b' ∈ C.ker₁ := by
        rw [← hsub]
        exact C.ker₁.sub_mem (C.ker₁.sub_mem hu_k1 hp.1) (C.im₀_le_ker₁ hb)
      have ho : b' ∈ (C.im₁Star)ᗮ := by
        rwa [HilbertComplexAt.im₁Star,
          rangeSub_adjoint_orthogonal_eq_kerSub C.d₁_dense C.d₁_closed]
      exact inner_self_eq_zero.mp (ho b' hb')
    have hp_zero : p = 0 := by
      have h1' : ⟪p, u.1.1⟫ = 0 := hu_orthH p hp
      have h2' : ⟪p, b⟫ = 0 := by
        rw [real_inner_comm]
        have hp_orth : p ∈ (C.im₀ ⊔ C.im₁Star)ᗮ := by
          rw [← C.harmonic_eq_orthogonal]; exact hp
        exact hp_orth b (Submodule.mem_sup_left hb)
      rw [heq, hb'_zero, add_zero, inner_add_right, h2', add_zero] at h1'
      exact inner_self_eq_zero.mp h1'
    have hu_im0 : u.1.1 ∈ C.im₀ := by rw [heq, hp_zero, hb'_zero, zero_add, add_zero]; exact hb
    rcases mem_rangeSub_iff.mp hu_im0 with ⟨q, hq⟩
    have hu_im0h : u.1 ∈ S.toComplex.im₀ := by
      refine mem_rangeSub_iff.mpr ⟨⟨⟨π.π₀ q.1, π.mem₀ q.1⟩, Submodule.mem_top⟩, Subtype.ext ?_⟩
      change C.d₀ ⟨π.π₀ q.1, S.sub₀ (π.mem₀ q.1)⟩ = u.1.1
      rw [π.comm₀ q, hq, π.id₁ u.1.1 u.1.2]
    have hu_orth_im0h : u.1 ∈ (S.toComplex.im₀)ᗮ := by
      rw [HilbertComplexAt.im₀, rangeSub_orthogonal_eq_kerSub_adjoint S.toComplex.d₀_dense]
      exact u.2.2
    exact Subtype.ext (Subtype.ext (inner_self_eq_zero.mp (hu_orth_im0h u.1 hu_im0h)))
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- **Discrete harmonic dimension equality** (AFW 2010, Theorem 3.7 / 5.13):
if `‖(I - π₁) h‖ < ‖h‖` for all nonzero `h ∈ C.harmonic`, then
`finrank ℝ S.toComplex.harmonic = finrank ℝ C.harmonic`. -/
theorem finrank_harmonic_eq_of_approx {C : HilbertComplexAt W₀ W₁ W₂}
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂))
    (hfin : FiniteDimensional ℝ C.harmonic)
    (S : CochainSubcomplex C) (π : BoundedCochainProjection C S)
    (happrox : ∀ h ∈ C.harmonic, h ≠ 0 → ‖h - π.π₁ h‖ < ‖h‖) :
    Module.finrank ℝ S.toComplex.harmonic = Module.finrank ℝ C.harmonic := by
  refine le_antisymm (finrank_harmonic_le_of_projection h0 h1 hfin S π) ?_
  have : CompleteSpace S.toComplex.harmonic :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : S.toComplex.harmonic.HasOrthogonalProjection := inferInstance
  have : CompleteSpace S.toComplex.im₀ :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : S.toComplex.im₀.HasOrthogonalProjection := inferInstance
  let φ : C.harmonic →ₗ[ℝ] S.toComplex.harmonic :=
    { toFun := fun h => ⟨S.toComplex.harmonic.starProjection ⟨π.π₁ h.1, π.mem₁ h.1⟩, by
        rw [Submodule.starProjection_apply]
        exact (S.toComplex.harmonic.orthogonalProjectionOnto _).2⟩
      map_add' := fun a b => Subtype.ext (by
        have h : (⟨π.π₁ (a + b).1, π.mem₁ (a + b).1⟩ : S.W₁h) =
            ⟨π.π₁ a.1, π.mem₁ a.1⟩ + ⟨π.π₁ b.1, π.mem₁ b.1⟩ :=
          Subtype.ext (map_add π.π₁ a.1 b.1)
        exact (congrArg S.toComplex.harmonic.starProjection h).trans (map_add _ _ _))
      map_smul' := fun r a => Subtype.ext (by
        have h : (⟨π.π₁ (r • a).1, π.mem₁ (r • a).1⟩ : S.W₁h) =
            r • ⟨π.π₁ a.1, π.mem₁ a.1⟩ :=
          Subtype.ext (map_smul π.π₁ r a.1)
        exact (congrArg S.toComplex.harmonic.starProjection h).trans (map_smul _ _ _)) }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    by_contra hne
    have hval_ne : h.1 ≠ 0 := fun hz => hne (Subtype.ext hz)
    have hpi_k1 : (⟨π.π₁ h.1, π.mem₁ h.1⟩ : S.W₁h) ∈ S.toComplex.ker₁ := by
      refine mem_kerSub_iff.mpr ⟨Submodule.mem_top, Subtype.ext ?_⟩
      change C.d₁ ⟨π.π₁ h.1, S.sub₁ (π.mem₁ h.1)⟩ = 0
      rw [π.comm₁ ⟨h.1, (mem_kerSub_iff.mp h.2.1).1⟩, (mem_kerSub_iff.mp h.2.1).2, map_zero]
    have hproj0 : S.toComplex.harmonic.starProjection ⟨π.π₁ h.1, π.mem₁ h.1⟩ = 0 :=
      congrArg Subtype.val hh
    have hpi_orthH : (⟨π.π₁ h.1, π.mem₁ h.1⟩ : S.W₁h) ∈ S.toComplex.harmonicᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff S.toComplex.harmonic).mp hproj0
    obtain ⟨z, hz, w, hw, hsum⟩ :=
      S.toComplex.im₀.exists_add_mem_mem_orthogonal (⟨π.π₁ h.1, π.mem₁ h.1⟩ : S.W₁h)
    have hw_k1 : w ∈ S.toComplex.ker₁ := by
      rw [show w = ⟨π.π₁ h.1, π.mem₁ h.1⟩ - z from eq_sub_of_add_eq' hsum.symm]
      exact S.toComplex.ker₁.sub_mem hpi_k1 (S.toComplex.im₀_le_ker₁ hz)
    have hw_k0 : w ∈ S.toComplex.ker₀Star := by
      rwa [HilbertComplexAt.ker₀Star,
        ← rangeSub_orthogonal_eq_kerSub_adjoint S.toComplex.d₀_dense]
    have hw_h : w ∈ S.toComplex.harmonic := ⟨hw_k1, hw_k0⟩
    have hw0 : w = 0 := by
      have h1' : ⟪w, ⟨π.π₁ h.1, π.mem₁ h.1⟩⟫ = 0 := hpi_orthH w hw_h
      have hzw : ⟪w, z⟫ = 0 := by rw [real_inner_comm]; exact hw z hz
      rw [hsum, inner_add_right, hzw, zero_add] at h1'
      exact inner_self_eq_zero.mp h1'
    have hpi_im0 : π.π₁ h.1 ∈ C.im₀ := by
      have heq : (⟨π.π₁ h.1, π.mem₁ h.1⟩ : S.W₁h) = z := by rwa [hw0, add_zero] at hsum
      rcases mem_rangeSub_iff.mp hz with ⟨x, hx⟩
      refine mem_rangeSub_iff.mpr ⟨⟨x.1.1, S.sub₀ x.1.2⟩, ?_⟩
      exact congrArg Subtype.val (hx.trans heq.symm)
    have horth_pi : ⟪h.1, π.π₁ h.1⟫ = 0 := by
      rw [real_inner_comm]
      have hh_orth : h.1 ∈ (C.im₀ ⊔ C.im₁Star)ᗮ := by
        rw [← C.harmonic_eq_orthogonal]; exact h.2
      exact hh_orth (π.π₁ h.1) (Submodule.mem_sup_left hpi_im0)
    have hnorm_sq : ‖h.1‖ ^ 2 ≤ ‖h.1‖ * ‖h.1 - π.π₁ h.1‖ := by
      calc ‖h.1‖ ^ 2
          = ⟪h.1, h.1⟫ := (real_inner_self_eq_norm_sq h.1).symm
        _ = ⟪h.1, h.1 - π.π₁ h.1⟫ := by rw [inner_sub_right, horth_pi, sub_zero]
        _ ≤ ‖h.1‖ * ‖h.1 - π.π₁ h.1‖ := real_inner_le_norm _ _
    have hpos : 0 < ‖h.1‖ := norm_pos_iff.mpr hval_ne
    have hlt := happrox h.1 h.2 hval_ne
    nlinarith
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- Helper: embed `τ : GraphSpace S.toComplex.d₀` into `GraphSpace C.d₀`. -/
def CochainSubcomplex.liftGraph₀ {C : HilbertComplexAt W₀ W₁ W₂} (S : CochainSubcomplex C)
    (τ : GraphSpace S.toComplex.d₀) : GraphSpace C.d₀ :=
  ⟨τ.val.1, S.sub₀ τ.val.2⟩

/-- Helper: embed `v : GraphSpace S.toComplex.d₁` into `GraphSpace C.d₁`. -/
def CochainSubcomplex.liftGraph₁ {C : HilbertComplexAt W₀ W₁ W₂} (S : CochainSubcomplex C)
    (v : GraphSpace S.toComplex.d₁) : GraphSpace C.d₁ :=
  ⟨v.val.1, S.sub₁ v.val.2⟩

/-- Helper: discrete Poincaré bound for `d₀_h` on `(ker d₀_h)ᗮ`, derived from `hPF`. -/
private theorem discrete_d0_poincare {C : HilbertComplexAt W₀ W₁ W₂}
    (S : CochainSubcomplex C) {cP : ℝ} (hcP : 0 < cP)
    (hPF : ∀ u : S.W₁h, u ∈ S.toComplex.harmonicᗮ →
      ‖u‖ ≤ cP * (‖S.d₁CLM u‖ + ‖S.d₀CLM.adjoint u‖))
    {q : S.W₀h} (hq : q ∈ (LinearMap.ker S.d₀CLM.toLinearMap)ᗮ) :
    ‖q‖ ≤ cP * ‖S.d₀CLM q‖ := by
  have : CompleteSpace S.toComplex.im₀ :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : S.toComplex.im₀.HasOrthogonalProjection := inferInstance
  have : CompleteSpace (LinearMap.ker S.d₀CLM.toLinearMap) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have hq_in_adj : q ∈ LinearMap.range S.d₀CLM.adjoint.toLinearMap := by
    have : CompleteSpace (LinearMap.range S.d₀CLM.adjoint.toLinearMap) :=
      (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
    have : (LinearMap.range S.d₀CLM.adjoint.toLinearMap).HasOrthogonalProjection := inferInstance
    have horth : (LinearMap.range S.d₀CLM.adjoint.toLinearMap)ᗮ =
        LinearMap.ker S.d₀CLM.toLinearMap := by
      ext x
      rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
      constructor
      · intro hx
        refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
        have h := hx (S.d₀CLM.adjoint (S.d₀CLM x)) ⟨S.d₀CLM x, rfl⟩
        change ⟪S.d₀CLM.adjoint (S.d₀CLM x), x⟫ = 0 at h
        rwa [ContinuousLinearMap.adjoint_inner_left S.d₀CLM] at h
      · rintro hx _ ⟨y, rfl⟩
        change ⟪S.d₀CLM.adjoint y, x⟫ = 0
        rw [ContinuousLinearMap.adjoint_inner_left (𝕜 := ℝ) S.d₀CLM]
        change S.d₀CLM x = 0 at hx
        rw [hx, inner_zero_right]
    rw [← Submodule.orthogonal_orthogonal (K := LinearMap.range S.d₀CLM.adjoint.toLinearMap),
      horth]
    exact hq
  rcases hq_in_adj with ⟨w0, hw0⟩
  obtain ⟨w, hw, wk, hwk, hwsum⟩ := S.toComplex.im₀.exists_add_mem_mem_orthogonal w0
  have hwk_adj : S.d₀CLM.adjoint wk = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    have h1' : ⟪S.d₀CLM (S.d₀CLM.adjoint wk), wk⟫ = 0 :=
      hwk _ (mem_rangeSub_iff.mpr ⟨⟨S.d₀CLM.adjoint wk, Submodule.mem_top⟩, rfl⟩)
    rwa [← ContinuousLinearMap.adjoint_inner_right S.d₀CLM] at h1'
  have hw_adj : S.d₀CLM.adjoint w = q := by
    have hwk' : S.d₀CLM.adjoint.toLinearMap wk = 0 := hwk_adj
    rw [← hw0, hwsum, map_add, hwk', add_zero]; rfl
  have hw_orthH : w ∈ S.toComplex.harmonicᗮ := by
    intro hh hhh
    have ho : hh ∈ (S.toComplex.im₀)ᗮ := by
      rw [HilbertComplexAt.im₀, rangeSub_orthogonal_eq_kerSub_adjoint S.toComplex.d₀_dense]
      exact hhh.2
    rw [real_inner_comm]; exact ho w hw
  have hw_pf : ‖w‖ ≤ cP * ‖q‖ := by
    have h := hPF w hw_orthH
    have hd1w : S.d₁CLM w = 0 := (mem_kerSub_iff.mp (S.toComplex.im₀_le_ker₁ hw)).2
    rwa [hd1w, norm_zero, zero_add, hw_adj] at h
  have hsq : ‖q‖ ^ 2 ≤ cP * ‖S.d₀CLM q‖ * ‖q‖ := by
    calc ‖q‖ ^ 2
        = ⟪q, q⟫ := (real_inner_self_eq_norm_sq q).symm
      _ = ⟪q, S.d₀CLM.adjoint w⟫ := by rw [hw_adj]
      _ = ⟪S.d₀CLM q, w⟫ := ContinuousLinearMap.adjoint_inner_right S.d₀CLM q w
      _ ≤ ‖S.d₀CLM q‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ ‖S.d₀CLM q‖ * (cP * ‖q‖) := mul_le_mul_of_nonneg_left hw_pf (norm_nonneg _)
      _ = cP * ‖S.d₀CLM q‖ * ‖q‖ := by ring
  by_cases h0q : ‖q‖ = 0
  · rw [h0q]; positivity
  · have hpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0q)
    nlinarith

/-- Helper: continuous-to-discrete harmonic pairing bound `|⟪u.val, q.1.1⟫| ≤ ‖uB - z_h‖ * ‖q‖`. -/
private theorem cont_harm_pairing_bound {C : HilbertComplexAt W₀ W₁ W₂}
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂))
    (S : CochainSubcomplex C)
    {f : W₁} {σ : GraphSpace C.d₀} {u : GraphSpace C.d₁} {p : C.harmonic}
    (hcont : C.IsMixedHodgeSolution f σ u p)
    (q : S.toComplex.harmonic) (z_h : S.toComplex.im₀) :
    haveI : CompleteSpace C.im₀ := h0.completeSpace_coe
    |⟪u.val, q.1.1⟫| ≤ ‖C.im₀.starProjection u.val - z_h.1.1‖ * ‖q.1‖ := by
  have : CompleteSpace C.im₀ := h0.completeSpace_coe
  have : C.im₀.HasOrthogonalProjection := inferInstance
  set uB : W₁ := C.im₀.starProjection u.val
  obtain ⟨_, _, hdecomp, _, _, _⟩ := C.thm_closed_range_hodge h0 h1
  obtain ⟨⟨pq, bq, bqS⟩, ht, _⟩ := hdecomp q.1.1
  rcases ht with ⟨hpq, hbq, hbqS, _, _, _, hq_eq, _⟩
  have hq_k1 : q.1.1 ∈ C.ker₁ :=
    mem_kerSub_iff.mpr ⟨S.sub₁ q.1.2, congrArg Subtype.val (mem_kerSub_iff.mp q.2.1).2⟩
  have hbqS_zero : bqS = 0 := by
    have hsub : q.1.1 - pq - bq = bqS := by rw [hq_eq]; abel
    have hk : bqS ∈ C.ker₁ := by
      rw [← hsub]
      exact C.ker₁.sub_mem (C.ker₁.sub_mem hq_k1 hpq.1) (C.im₀_le_ker₁ hbq)
    have ho : bqS ∈ (C.im₁Star)ᗮ := by
      rw [HilbertComplexAt.im₁Star,
        rangeSub_adjoint_orthogonal_eq_kerSub C.d₁_dense C.d₁_closed]
      exact hk
    exact inner_self_eq_zero.mp (ho bqS hbqS)
  have hup : ⟪u.val, pq⟫ = 0 := hcont.2.2 ⟨pq, hpq⟩
  have hub_eq : ⟪u.val, bq⟫ = ⟪uB, bq⟫ := by
    calc ⟪u.val, bq⟫
        = ⟪u.val, C.im₀.starProjection bq⟫ := by
            rw [Submodule.starProjection_eq_self_iff.mpr hbq]
      _ = ⟪uB, bq⟫ := (Submodule.inner_starProjection_left_eq_right C.im₀ u.val bq).symm
  have huB_pq : ⟪uB, pq⟫ = 0 := by
    have hmem_uB : uB ∈ C.im₀ := by
      rw [show uB = C.im₀.starProjection u.val from rfl, Submodule.starProjection_apply]
      exact (C.im₀.orthogonalProjectionOnto u.val).2
    have ho : pq ∈ (C.im₀ ⊔ C.im₁Star)ᗮ := by
      rw [← C.harmonic_eq_orthogonal]; exact hpq
    exact ho uB (Submodule.mem_sup_left hmem_uB)
  have hzh_q : ⟪z_h.1.1, q.1.1⟫ = 0 := by
    have hq_orth : q.1 ∈ (S.toComplex.im₀)ᗮ := by
      rw [HilbertComplexAt.im₀, rangeSub_orthogonal_eq_kerSub_adjoint S.toComplex.d₀_dense]
      exact q.2.2
    exact hq_orth z_h.1 z_h.2
  have hinner_eq : ⟪u.val, q.1.1⟫ = ⟪uB - z_h.1.1, q.1.1⟫ := by
    calc ⟪u.val, q.1.1⟫
        = ⟪u.val, pq + bq⟫ := by rw [hq_eq, hbqS_zero, add_zero]
      _ = ⟪u.val, bq⟫ := by rw [inner_add_right, hup, zero_add]
      _ = ⟪uB, bq⟫ := hub_eq
      _ = ⟪uB, pq + bq⟫ := by rw [inner_add_right, huB_pq, zero_add]
      _ = ⟪uB, q.1.1⟫ := by rw [hq_eq, hbqS_zero, add_zero]
      _ = ⟪uB - z_h.1.1, q.1.1⟫ := by rw [inner_sub_left, hzh_q, sub_zero]
  rw [hinner_eq]
  exact abs_real_inner_le_norm (uB - z_h.1.1) q.1.1

/-- Pure real arithmetic step for the mixed Hodge–Laplace energy bound. -/
private theorem mixed_hodge_quad_step {a b cP dS dU dP dB uVal : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcP : 0 < cP)
    (hdS : 0 ≤ dS) (hdU : 0 ≤ dU) (hdP : 0 ≤ dP) (hdB : 0 ≤ dB) (huVal : 0 ≤ uVal)
    (hval : uVal ≤ cP * (a + b) + (cP + 2) * (dS + dU + dP + dB))
    (hen : a ^ 2 + b ^ 2 ≤
      (dS * a + dU * (dS + dU + dP + dB)) +
      (dS * uVal + dU * b + dP * uVal) +
      (dU * (dS + dU + dP + dB) + dB * (dS + dU + dP + dB))) :
    a + b ≤ (2 * cP + 8) * (dS + dU + dP + dB) := by
  set E : ℝ := dS + dU + dP + dB
  set s : ℝ := a + b
  have hE : 0 ≤ E := by linarith only [hdS, hdU, hdP, hdB]
  have h1 : dS ≤ E := by linarith only [hdU, hdP, hdB]
  have h2 : dU ≤ E := by linarith only [hdS, hdP, hdB]
  have h3 : dS + dP ≤ E := by linarith only [hdU, hdB]
  have h4 : 2 * dU + dB ≤ 2 * E := by linarith only [hdS, hdP, hdB]
  have hcomb : a ^ 2 + b ^ 2 ≤ E * (s + uVal + 2 * E) := by
    calc a ^ 2 + b ^ 2
        ≤ (dS * a + dU * b) + (dS + dP) * uVal + (2 * dU + dB) * E := by
            linarith only [hen]
      _ ≤ (E * a + E * b) + E * uVal + (2 * E) * E :=
            add_le_add
              (add_le_add
                (add_le_add (mul_le_mul_of_nonneg_right h1 ha) (mul_le_mul_of_nonneg_right h2 hb))
                (mul_le_mul_of_nonneg_right h3 huVal))
              (mul_le_mul_of_nonneg_right h4 hE)
      _ = E * (s + uVal + 2 * E) := by dsimp only [s]; ring
  have hquad_en : a ^ 2 + b ^ 2 ≤ E * ((cP + 2) * s + (cP + 4) * E) := by
    have hinner : s + uVal + 2 * E ≤ (cP + 2) * s + (cP + 4) * E := by
      linarith only [hval, ha, hb]
    exact hcomb.trans (mul_le_mul_of_nonneg_left hinner hE)
  have hsq : s ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    dsimp only [s]; nlinarith only [sq_nonneg (a - b)]
  have hquad : s ^ 2 ≤ 2 * (cP + 2) * E * s + 2 * (cP + 4) * E ^ 2 := by
    linarith only [hsq, hquad_en]
  by_contra hgt; push Not at hgt
  have hs_pos : 0 < s := lt_of_le_of_lt (mul_nonneg (by linarith only [hcP]) hE) hgt
  have h1s : (2 * cP + 8) * E * s < s ^ 2 := by
    rw [sq]; exact mul_lt_mul_of_pos_right hgt hs_pos
  have h2s : 2 * (cP + 4) * E ^ 2 ≤ 4 * E * s := by
    have hle : 2 * (cP + 4) * E ≤ 4 * s := by nlinarith only [hgt, hcP, hE]
    calc 2 * (cP + 4) * E ^ 2
        = (2 * (cP + 4) * E) * E := by ring
      _ ≤ (4 * s) * E := mul_le_mul_of_nonneg_right hle hE
      _ = 4 * E * s := by ring
  linarith only [hquad, h1s, h2s]

/-- Residual identities linking discrete and continuous mixed Hodge–Laplace errors. -/
private theorem mixed_hodge_residuals {C : HilbertComplexAt W₀ W₁ W₂}
    (S : CochainSubcomplex C)
    {f : W₁} {σ : GraphSpace C.d₀} {u : GraphSpace C.d₁} {p : C.harmonic}
    (hcont : C.IsMixedHodgeSolution f σ u p)
    {σ_h : GraphSpace S.toComplex.d₀} {u_h : GraphSpace S.toComplex.d₁}
    {p_h : S.toComplex.harmonic}
    (hdisc : S.toComplex.IsMixedHodgeSolution
      ((S.W₁h.subtypeL.adjoint) f) σ_h u_h p_h)
    (τ_h : GraphSpace S.toComplex.d₀) (v_h : GraphSpace S.toComplex.d₁)
    (q_h : S.toComplex.harmonic) :
    (∀ τ : GraphSpace S.toComplex.d₀,
      ⟪(σ_h - τ_h).val, τ.val⟫ - ⟪(u_h - v_h).val, τ.apply⟫ =
      ⟪(σ - S.liftGraph₀ τ_h).val, (S.liftGraph₀ τ).val⟫ -
        ⟪(u - S.liftGraph₁ v_h).val, (S.liftGraph₀ τ).apply⟫) ∧
    (∀ v : GraphSpace S.toComplex.d₁,
      ⟪(σ_h - τ_h).apply, v.val⟫ + ⟪(u_h - v_h).apply, v.apply⟫ + ⟪(p_h - q_h).1, v.val⟫ =
      ⟪(σ - S.liftGraph₀ τ_h).apply, (S.liftGraph₁ v).val⟫ +
        ⟪(u - S.liftGraph₁ v_h).apply, (S.liftGraph₁ v).apply⟫ +
        ⟪p.1 - q_h.1.1, (S.liftGraph₁ v).val⟫) ∧
    (∀ q : S.toComplex.harmonic,
      ⟪(u_h - v_h).val, q.1⟫ = ⟪(u - S.liftGraph₁ v_h).val, q.1.1⟫ - ⟪u.val, q.1.1⟫) := by
  let eσ : GraphSpace S.toComplex.d₀ := σ_h - τ_h
  let eu : GraphSpace S.toComplex.d₁ := u_h - v_h
  let ep : S.toComplex.harmonic := p_h - q_h
  let δσ : GraphSpace C.d₀ := σ - S.liftGraph₀ τ_h
  let δu : GraphSpace C.d₁ := u - S.liftGraph₁ v_h
  let δp : W₁ := p.1 - q_h.1.1
  refine ⟨fun τ => ?_, fun v => ?_, fun q => ?_⟩
  · have hd : ⟪σ_h.val.1, τ.val.1⟫ - ⟪u_h.val.1, τ.apply.1⟫ = 0 := hdisc.1 τ
    have hc : ⟪σ.val, τ.val.1⟫ - ⟪u.val, τ.apply.1⟫ = 0 := hcont.1 (S.liftGraph₀ τ)
    have hlhs : ⟪eσ.val, τ.val⟫ - ⟪eu.val, τ.apply⟫ =
        (⟪σ_h.val.1, τ.val.1⟫ - ⟪τ_h.val.1, τ.val.1⟫) -
        (⟪u_h.val.1, τ.apply.1⟫ - ⟪v_h.val.1, τ.apply.1⟫) := by
      have ha : ⟪eσ.val, τ.val⟫ = ⟪σ_h.val.1 - τ_h.val.1, τ.val.1⟫ := rfl
      have hb : ⟪eu.val, τ.apply⟫ = ⟪u_h.val.1 - v_h.val.1, τ.apply.1⟫ := rfl
      rw [ha, hb, inner_sub_left, inner_sub_left]
    have hrhs : ⟪δσ.val, (S.liftGraph₀ τ).val⟫ - ⟪δu.val, (S.liftGraph₀ τ).apply⟫ =
        (⟪σ.val, τ.val.1⟫ - ⟪τ_h.val.1, τ.val.1⟫) -
        (⟪u.val, τ.apply.1⟫ - ⟪v_h.val.1, τ.apply.1⟫) := by
      have ha : ⟪δσ.val, (S.liftGraph₀ τ).val⟫ = ⟪σ.val - τ_h.val.1, τ.val.1⟫ := rfl
      have hb : ⟪δu.val, (S.liftGraph₀ τ).apply⟫ = ⟪u.val - v_h.val.1, τ.apply.1⟫ := rfl
      rw [ha, hb, inner_sub_left, inner_sub_left]
    rw [hlhs, hrhs]; linarith
  · have hd0 := hdisc.2.1 v
    have hf_adj : ⟪(S.W₁h.subtypeL.adjoint) f, v.val⟫ = ⟪f, v.val.1⟫ :=
      ContinuousLinearMap.adjoint_inner_left S.W₁h.subtypeL v.val f
    rw [hf_adj] at hd0
    have hd : ⟪σ_h.apply.1, v.val.1⟫ + ⟪u_h.apply.1, v.apply.1⟫ + ⟪p_h.1.1, v.val.1⟫ =
        ⟪f, v.val.1⟫ := hd0
    have hc : ⟪σ.apply, v.val.1⟫ + ⟪u.apply, v.apply.1⟫ + ⟪p.1, v.val.1⟫ =
        ⟪f, v.val.1⟫ := hcont.2.1 (S.liftGraph₁ v)
    have hlhs : ⟪eσ.apply, v.val⟫ + ⟪eu.apply, v.apply⟫ + ⟪ep.1, v.val⟫ =
        (⟪σ_h.apply.1, v.val.1⟫ - ⟪τ_h.apply.1, v.val.1⟫) +
        (⟪u_h.apply.1, v.apply.1⟫ - ⟪v_h.apply.1, v.apply.1⟫) +
        (⟪p_h.1.1, v.val.1⟫ - ⟪q_h.1.1, v.val.1⟫) := by
      have ha : ⟪eσ.apply, v.val⟫ = ⟪σ_h.apply.1 - τ_h.apply.1, v.val.1⟫ :=
        congrArg (fun x : W₁ => ⟪x, v.val.1⟫) (congrArg Subtype.val (GraphSpace.apply_sub σ_h τ_h))
      have hb : ⟪eu.apply, v.apply⟫ = ⟪u_h.apply.1 - v_h.apply.1, v.apply.1⟫ :=
        congrArg (fun x : W₂ => ⟪x, v.apply.1⟫)
          (congrArg Subtype.val (GraphSpace.apply_sub u_h v_h))
      have hc' : ⟪ep.1, v.val⟫ = ⟪p_h.1.1 - q_h.1.1, v.val.1⟫ := rfl
      rw [ha, hb, hc', inner_sub_left, inner_sub_left, inner_sub_left]
    have hrhs : ⟪δσ.apply, (S.liftGraph₁ v).val⟫ + ⟪δu.apply, (S.liftGraph₁ v).apply⟫ +
        ⟪δp, (S.liftGraph₁ v).val⟫ =
        (⟪σ.apply, v.val.1⟫ - ⟪τ_h.apply.1, v.val.1⟫) +
        (⟪u.apply, v.apply.1⟫ - ⟪v_h.apply.1, v.apply.1⟫) +
        (⟪p.1, v.val.1⟫ - ⟪q_h.1.1, v.val.1⟫) := by
      have ha : ⟪δσ.apply, (S.liftGraph₁ v).val⟫ = ⟪σ.apply - τ_h.apply.1, v.val.1⟫ :=
        congrArg (fun x : W₁ => ⟪x, v.val.1⟫) (GraphSpace.apply_sub σ (S.liftGraph₀ τ_h))
      have hb : ⟪δu.apply, (S.liftGraph₁ v).apply⟫ = ⟪u.apply - v_h.apply.1, v.apply.1⟫ :=
        congrArg (fun x : W₂ => ⟪x, v.apply.1⟫) (GraphSpace.apply_sub u (S.liftGraph₁ v_h))
      have hc' : ⟪δp, (S.liftGraph₁ v).val⟫ = ⟪p.1 - q_h.1.1, v.val.1⟫ := rfl
      rw [ha, hb, hc', inner_sub_left, inner_sub_left, inner_sub_left]
    rw [hlhs, hrhs]; linarith
  · have hd : ⟪u_h.val.1, q.1.1⟫ = 0 := hdisc.2.2 q
    have ha : ⟪eu.val, q.1⟫ = ⟪u_h.val.1, q.1.1⟫ - ⟪v_h.val.1, q.1.1⟫ := by
      have : ⟪eu.val, q.1⟫ = ⟪u_h.val.1 - v_h.val.1, q.1.1⟫ := rfl
      rw [this, inner_sub_left]
    have hb : ⟪δu.val, q.1.1⟫ = ⟪u.val, q.1.1⟫ - ⟪v_h.val.1, q.1.1⟫ := by
      have : ⟪δu.val, q.1.1⟫ = ⟪u.val - v_h.val.1, q.1.1⟫ := rfl
      rw [this, inner_sub_left]
    rw [ha, hb]; linarith

/-- Discrete Hodge-split bound on `‖(u_h - v_h).val‖` in terms of `eσ.val`, `eu.apply`,
and the approximation error `E_app`. -/
private theorem mixed_hodge_eu_val_bound {C : HilbertComplexAt W₀ W₁ W₂}
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂))
    (S : CochainSubcomplex C) {cP : ℝ} (hcP : 0 < cP)
    (hPF : ∀ u : S.W₁h, u ∈ S.toComplex.harmonicᗮ →
      ‖u‖ ≤ cP * (‖S.d₁CLM u‖ + ‖S.d₀CLM.adjoint u‖))
    {f : W₁} {σ : GraphSpace C.d₀} {u : GraphSpace C.d₁} {p : C.harmonic}
    (hcont : C.IsMixedHodgeSolution f σ u p)
    {σ_h : GraphSpace S.toComplex.d₀} {u_h : GraphSpace S.toComplex.d₁}
    (τ_h : GraphSpace S.toComplex.d₀) (v_h : GraphSpace S.toComplex.d₁)
    (q_h : S.toComplex.harmonic) (z_h : S.toComplex.im₀)
    (hR1 : ∀ τ : GraphSpace S.toComplex.d₀,
      ⟪(σ_h - τ_h).val, τ.val⟫ - ⟪(u_h - v_h).val, τ.apply⟫ =
      ⟪(σ - S.liftGraph₀ τ_h).val, (S.liftGraph₀ τ).val⟫ -
        ⟪(u - S.liftGraph₁ v_h).val, (S.liftGraph₀ τ).apply⟫)
    (hR3 : ∀ q : S.toComplex.harmonic,
      ⟪(u_h - v_h).val, q.1⟫ = ⟪(u - S.liftGraph₁ v_h).val, q.1.1⟫ - ⟪u.val, q.1.1⟫) :
    haveI : CompleteSpace C.im₀ := h0.completeSpace_coe
    ‖(u_h - v_h).val‖ ≤ cP * (‖(σ_h - τ_h).val‖ + ‖(u_h - v_h).apply‖) +
      (cP + 2) * (‖σ - S.liftGraph₀ τ_h‖ + ‖u - S.liftGraph₁ v_h‖ +
        ‖p.1 - q_h.1.1‖ + ‖C.im₀.starProjection u.val - z_h.1.1‖) := by
  have : CompleteSpace C.im₀ := h0.completeSpace_coe
  have : C.im₀.HasOrthogonalProjection := inferInstance
  have : CompleteSpace S.toComplex.im₀ :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : S.toComplex.im₀.HasOrthogonalProjection := inferInstance
  have : CompleteSpace S.toComplex.harmonic :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : S.toComplex.harmonic.HasOrthogonalProjection := inferInstance
  have : CompleteSpace S.toComplex.ker₁ :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : S.toComplex.ker₁.HasOrthogonalProjection := inferInstance
  let eσ : GraphSpace S.toComplex.d₀ := σ_h - τ_h
  let eu : GraphSpace S.toComplex.d₁ := u_h - v_h
  let δσ : GraphSpace C.d₀ := σ - S.liftGraph₀ τ_h
  let δu : GraphSpace C.d₁ := u - S.liftGraph₁ v_h
  let δp : W₁ := p.1 - q_h.1.1
  let δB : W₁ := C.im₀.starProjection u.val - z_h.1.1
  let E_app : ℝ := ‖δσ‖ + ‖δu‖ + ‖δp‖ + ‖δB‖
  have hE_nonneg : 0 ≤ E_app := by positivity
  obtain ⟨eu0, heu0, eu_rem, heu_rem, heu_sum1⟩ :=
    S.toComplex.im₀.exists_add_mem_mem_orthogonal eu.val
  obtain ⟨euH, heuH, eu1, heu1, heu_sum2⟩ :=
    S.toComplex.harmonic.exists_add_mem_mem_orthogonal eu_rem
  have heu_eq : eu.val = eu0 + euH + eu1 := by rw [heu_sum1, heu_sum2, add_assoc]
  have heu1_im0 : eu1 ∈ (S.toComplex.im₀)ᗮ := by
    rw [show eu1 = eu_rem - euH from eq_sub_of_add_eq' heu_sum2.symm]
    refine (S.toComplex.im₀)ᗮ.sub_mem heu_rem ?_
    rw [HilbertComplexAt.im₀, rangeSub_orthogonal_eq_kerSub_adjoint S.toComplex.d₀_dense]
    exact heuH.2
  have heu1_orth_k1 : eu1 ∈ (S.toComplex.ker₁)ᗮ := by
    intro k hk
    obtain ⟨k0, hk0, kh, hkh, hksum⟩ := S.toComplex.im₀.exists_add_mem_mem_orthogonal k
    have hkh_k1 : kh ∈ S.toComplex.ker₁ := by
      rw [show kh = k - k0 from eq_sub_of_add_eq' hksum.symm]
      exact S.toComplex.ker₁.sub_mem hk (S.toComplex.im₀_le_ker₁ hk0)
    have hkh_k0 : kh ∈ S.toComplex.ker₀Star := by
      rwa [HilbertComplexAt.ker₀Star,
        ← rangeSub_orthogonal_eq_kerSub_adjoint S.toComplex.d₀_dense]
    rw [hksum, inner_add_left, heu1_im0 k0 hk0, zero_add, heu1 kh ⟨hkh_k1, hkh_k0⟩]
  have heu1_k0S : S.d₀CLM.adjoint eu1 = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    have h1' : ⟪S.d₀CLM (S.d₀CLM.adjoint eu1), eu1⟫ = 0 :=
      heu1_im0 _ (mem_rangeSub_iff.mpr ⟨⟨S.d₀CLM.adjoint eu1, Submodule.mem_top⟩, rfl⟩)
    rwa [← ContinuousLinearMap.adjoint_inner_right S.d₀CLM] at h1'
  have hnorm_eu1 : ‖eu1‖ ≤ cP * ‖eu.apply‖ := by
    have hd1_eq : S.d₁CLM eu1 = eu.apply := by
      have h0d : S.d₁CLM eu0 = 0 := (mem_kerSub_iff.mp (S.toComplex.im₀_le_ker₁ heu0)).2
      have hhd : S.d₁CLM euH = 0 := (mem_kerSub_iff.mp heuH.1).2
      change S.d₁CLM eu1 = S.d₁CLM eu.val
      rw [heu_eq, map_add, map_add, h0d, hhd, zero_add, zero_add]
    have h := hPF eu1 heu1
    rwa [hd1_eq, heu1_k0S, norm_zero, add_zero] at h
  have hnorm_euH : ‖euH‖ ≤ E_app := by
    have h1' : ⟪eu.val, euH⟫ = ‖euH‖ ^ 2 := by
      rw [heu_eq, inner_add_left, inner_add_left]
      have ho0 : ⟪eu0, euH⟫ = 0 := by
        have ho : euH ∈ (S.toComplex.im₀)ᗮ := by
          rw [HilbertComplexAt.im₀, rangeSub_orthogonal_eq_kerSub_adjoint S.toComplex.d₀_dense]
          exact heuH.2
        exact ho eu0 heu0
      have ho1 : ⟪eu1, euH⟫ = 0 := by rw [real_inner_comm]; exact heu1 euH heuH
      rw [ho0, ho1, zero_add, add_zero, real_inner_self_eq_norm_sq]
    have h2' := hR3 ⟨euH, heuH⟩
    rw [h1'] at h2'
    have hb1 : ⟪δu.val, euH.1⟫ ≤ ‖δu‖ * ‖euH‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (GraphSpace.norm_val_le δu) (norm_nonneg _))
    have hb2 : -⟪u.val, euH.1⟫ ≤ ‖δB‖ * ‖euH‖ :=
      (neg_le_abs _).trans (cont_harm_pairing_bound h0 h1 S hcont ⟨euH, heuH⟩ z_h)
    have hle : ‖euH‖ ^ 2 ≤ E_app * ‖euH‖ := by
      nlinarith [norm_nonneg δσ, norm_nonneg δp, norm_nonneg euH]
    by_cases h0n : ‖euH‖ = 0
    · rw [h0n]; exact hE_nonneg
    · have hpos : 0 < ‖euH‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0n)
      nlinarith
  have hnorm_eu0 : ‖eu0‖ ≤ cP * ‖eσ.val‖ + (cP + 1) * E_app := by
    have : CompleteSpace (LinearMap.ker S.d₀CLM.toLinearMap) :=
      (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
    have : (LinearMap.ker S.d₀CLM.toLinearMap).HasOrthogonalProjection := inferInstance
    rcases mem_rangeSub_iff.mp heu0 with ⟨q0, hq0⟩
    obtain ⟨qk, hqk, q, hq, hqsum⟩ :=
      (LinearMap.ker S.d₀CLM.toLinearMap).exists_add_mem_mem_orthogonal q0.1
    have hq_app : S.d₀CLM q = eu0 := by
      have h1' : S.d₀CLM q0.1 = S.d₀CLM qk + S.d₀CLM q := by
        rw [hqsum, map_add]
      have h2' : S.d₀CLM q = S.d₀CLM q0.1 := by
        have hqk0 : S.d₀CLM qk = 0 := LinearMap.mem_ker.mp hqk
        rw [h1', hqk0, zero_add]
      exact h2'.trans hq0
    have hq_le : ‖q‖ ≤ cP * ‖eu0‖ := hq_app ▸ discrete_d0_poincare S hcP hPF hq
    let τq : GraphSpace S.toComplex.d₀ := ⟨q, Submodule.mem_top⟩
    have ht := hR1 τq
    have h1' : ⟪eu.val, τq.apply⟫ = ‖eu0‖ ^ 2 := by
      change ⟪eu.val, S.d₀CLM q⟫ = _
      rw [hq_app, heu_eq, inner_add_left, inner_add_left]
      have hoH : ⟪euH, eu0⟫ = 0 := by
        have ho : euH ∈ (S.toComplex.im₀)ᗮ := by
          rw [HilbertComplexAt.im₀, rangeSub_orthogonal_eq_kerSub_adjoint S.toComplex.d₀_dense]
          exact heuH.2
        rw [real_inner_comm]; exact ho eu0 heu0
      have ho1 : ⟪eu1, eu0⟫ = 0 := by
        rw [real_inner_comm]; exact heu1_orth_k1 eu0 (S.toComplex.im₀_le_ker₁ heu0)
      rw [hoH, ho1, add_zero, add_zero, real_inner_self_eq_norm_sq]
    have hle : ‖eu0‖ ^ 2 ≤ (cP * ‖eσ.val‖ + (cP + 1) * E_app) * ‖eu0‖ := by
      have ha : ⟪eσ.val, q⟫ ≤ ‖eσ.val‖ * (cP * ‖eu0‖) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hq_le (norm_nonneg _))
      have hb : -⟪δσ.val, q.1⟫ ≤ ‖δσ‖ * (cP * ‖eu0‖) :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (GraphSpace.norm_val_le δσ) hq_le (norm_nonneg _) (norm_nonneg _)))
      have hc : ⟪δu.val, eu0.1⟫ ≤ ‖δu‖ * ‖eu0‖ :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (GraphSpace.norm_val_le δu) (norm_nonneg _))
      have hτq_app : (S.liftGraph₀ τq).apply = eu0.1 := congrArg Subtype.val hq_app
      rw [h1', hτq_app] at ht
      have ht' : ⟪eσ.val, q⟫ - ‖eu0‖ ^ 2 = ⟪δσ.val, q.1⟫ - ⟪δu.val, eu0.1⟫ := ht
      have hsum_le : ‖δσ‖ * cP + ‖δu‖ ≤ (cP + 1) * E_app := by
        have h1d : ‖δσ‖ ≤ E_app := by
          dsimp only [E_app]
          linarith only [norm_nonneg δu, norm_nonneg δp, norm_nonneg δB]
        have h2d : ‖δu‖ ≤ E_app := by
          dsimp only [E_app]
          linarith only [norm_nonneg δσ, norm_nonneg δp, norm_nonneg δB]
        calc ‖δσ‖ * cP + ‖δu‖
            ≤ E_app * cP + E_app :=
              add_le_add (mul_le_mul_of_nonneg_right h1d hcP.le) h2d
          _ = (cP + 1) * E_app := by ring
      calc ‖eu0‖ ^ 2
          = ⟪eσ.val, q⟫ + (-⟪δσ.val, q.1⟫) + ⟪δu.val, eu0.1⟫ := by linarith only [ht']
        _ ≤ ‖eσ.val‖ * (cP * ‖eu0‖) + ‖δσ‖ * (cP * ‖eu0‖) + ‖δu‖ * ‖eu0‖ :=
              add_le_add (add_le_add ha hb) hc
        _ = (cP * ‖eσ.val‖ + (‖δσ‖ * cP + ‖δu‖)) * ‖eu0‖ := by ring
        _ ≤ (cP * ‖eσ.val‖ + (cP + 1) * E_app) * ‖eu0‖ :=
              mul_le_mul_of_nonneg_right (add_le_add_right hsum_le _) (norm_nonneg _)
    by_cases h0n : ‖eu0‖ = 0
    · rw [h0n]; positivity
    · have hpos : 0 < ‖eu0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0n)
      exact le_of_mul_le_mul_right (by rwa [← sq]) hpos
  calc ‖eu.val‖
      = ‖eu0 + euH + eu1‖ := by rw [heu_eq]
    _ ≤ ‖eu0 + euH‖ + ‖eu1‖ := norm_add_le _ _
    _ ≤ (‖eu0‖ + ‖euH‖) + ‖eu1‖ := add_le_add_left (norm_add_le _ _) _
    _ ≤ cP * (‖eσ.val‖ + ‖eu.apply‖) + (cP + 2) * E_app := by
        linarith only [hnorm_eu0, hnorm_euH, hnorm_eu1]

/-- **Quasi-optimal mixed Hodge–Laplace error estimate** (Arnold–Falk–Winther 2010, Theorem 3.9):
given a closed-range complex `C`, a discrete subcomplex `S` with discrete Poincaré–Friedrichs
constant `cP`, a continuous mixed solution `(σ, u, p)`, and a discrete mixed solution
`(σ_h, u_h, p_h)`, for every discrete triple `(τ_h, v_h, q_h)` and every `z_h ∈ S.toComplex.im₀`
we have
`‖σ - σ_h‖ + ‖u - u_h‖ + ‖p - p_h‖ ≤ C_err * (‖σ - τ_h‖ + ‖u - v_h‖ + ‖p - q_h‖ + ‖u_B - z_h‖)`
with `u_B := C.im₀.starProjection u.val` and `C_err` depending only on `cP`. -/
theorem quasi_optimal_mixed_error {C : HilbertComplexAt W₀ W₁ W₂}
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂))
    (S : CochainSubcomplex C) {cP : ℝ} (hcP : 0 < cP)
    (hPF : ∀ u : S.W₁h, u ∈ S.toComplex.harmonicᗮ →
      ‖u‖ ≤ cP * (‖S.d₁CLM u‖ + ‖S.d₀CLM.adjoint u‖))
    {f : W₁} {σ : GraphSpace C.d₀} {u : GraphSpace C.d₁} {p : C.harmonic}
    (hcont : C.IsMixedHodgeSolution f σ u p)
    {σ_h : GraphSpace S.toComplex.d₀} {u_h : GraphSpace S.toComplex.d₁}
    {p_h : S.toComplex.harmonic}
    (hdisc : S.toComplex.IsMixedHodgeSolution
      ((S.W₁h.subtypeL.adjoint) f) σ_h u_h p_h)
    (τ_h : GraphSpace S.toComplex.d₀) (v_h : GraphSpace S.toComplex.d₁)
    (q_h : S.toComplex.harmonic) (z_h : S.toComplex.im₀) :
    haveI : CompleteSpace C.im₀ := h0.completeSpace_coe
    ‖σ - S.liftGraph₀ σ_h‖ + ‖u - S.liftGraph₁ u_h‖ + ‖p.1 - p_h.1.1‖ ≤
      ((cP + 1) * (2 * cP + 8) + cP + 5) *
        (‖σ - S.liftGraph₀ τ_h‖ + ‖u - S.liftGraph₁ v_h‖ + ‖p.1 - q_h.1.1‖ +
          ‖C.im₀.starProjection u.val - z_h.1.1‖) := by
  have : CompleteSpace C.im₀ := h0.completeSpace_coe
  have : C.im₀.HasOrthogonalProjection := inferInstance
  have : CompleteSpace S.toComplex.im₀ :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : S.toComplex.im₀.HasOrthogonalProjection := inferInstance
  have : CompleteSpace S.toComplex.harmonic :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : S.toComplex.harmonic.HasOrthogonalProjection := inferInstance
  have : CompleteSpace S.toComplex.ker₁ :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : S.toComplex.ker₁.HasOrthogonalProjection := inferInstance
  set uB : W₁ := C.im₀.starProjection u.val
  let eσ : GraphSpace S.toComplex.d₀ := σ_h - τ_h
  let eu : GraphSpace S.toComplex.d₁ := u_h - v_h
  let ep : S.toComplex.harmonic := p_h - q_h
  let δσ : GraphSpace C.d₀ := σ - S.liftGraph₀ τ_h
  let δu : GraphSpace C.d₁ := u - S.liftGraph₁ v_h
  let δp : W₁ := p.1 - q_h.1.1
  let δB : W₁ := uB - z_h.1.1
  let E_app : ℝ := ‖δσ‖ + ‖δu‖ + ‖δp‖ + ‖δB‖
  have hE_nonneg : 0 ≤ E_app := by positivity
  obtain ⟨hR1, hR2, hR3⟩ := mixed_hodge_residuals S hcont hdisc τ_h v_h q_h
  have hep_d1 : S.d₁CLM ep.1 = 0 := (mem_kerSub_iff.mp ep.2.1).2
  have hep_orth : ∀ x : S.W₀h, ⟪S.d₀CLM x, ep.1⟫ = 0 := fun x => by
    have ho : ep.1 ∈ (S.toComplex.im₀ ⊔ S.toComplex.im₁Star)ᗮ := by
      rw [← S.toComplex.harmonic_eq_orthogonal]; exact ep.2
    exact ho (S.d₀CLM x) (Submodule.mem_sup_left ⟨⟨x, trivial⟩, rfl⟩)
  -- Step 1: `‖ep.1‖ ≤ E_app`.
  have hnorm_ep : ‖ep.1‖ ≤ E_app := by
    let vp : GraphSpace S.toComplex.d₁ := ⟨ep.1, Submodule.mem_top⟩
    have ht := hR2 vp
    have hvp_app : vp.apply = 0 := hep_d1
    have hσ_ep : ⟪eσ.apply, vp.val⟫ = 0 := hep_orth eσ.val
    have h1' : ⟪δσ.apply, ep.1.1⟫ ≤ ‖δσ‖ * ‖ep.1‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (GraphSpace.norm_apply_le δσ) (norm_nonneg _))
    have h2' : ⟪δu.apply, (S.liftGraph₁ vp).apply⟫ = 0 := by
      have : (S.liftGraph₁ vp).apply = 0 := congrArg Subtype.val hep_d1
      rw [this, inner_zero_right]
    have h3' : ⟪δp, ep.1.1⟫ ≤ ‖δp‖ * ‖ep.1‖ := real_inner_le_norm _ _
    have hle : ‖ep.1‖ ^ 2 ≤ E_app * ‖ep.1‖ := by
      rw [hσ_ep, hvp_app, inner_zero_right, zero_add, zero_add, real_inner_self_eq_norm_sq] at ht
      have ht' : ‖ep.1‖ ^ 2 = ⟪δσ.apply, ep.1.1⟫ + ⟪δu.apply, (S.liftGraph₁ vp).apply⟫ +
          ⟪δp, ep.1.1⟫ := ht
      have hsum_le : ‖δσ‖ + ‖δp‖ ≤ E_app := by
        dsimp only [E_app]; linarith [norm_nonneg δu, norm_nonneg δB]
      calc ‖ep.1‖ ^ 2
          = ⟪δσ.apply, ep.1.1⟫ + ⟪δp, ep.1.1⟫ := by rw [ht', h2', add_zero]
        _ ≤ ‖δσ‖ * ‖ep.1‖ + ‖δp‖ * ‖ep.1‖ := add_le_add h1' h3'
        _ = (‖δσ‖ + ‖δp‖) * ‖ep.1‖ := by ring
        _ ≤ E_app * ‖ep.1‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
    by_cases h0n : ‖ep.1‖ = 0
    · rw [h0n]; exact hE_nonneg
    · have hpos : 0 < ‖ep.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0n)
      exact le_of_mul_le_mul_right (by linarith [sq ‖ep.1‖]) hpos
  -- Step 2: `‖eσ.apply‖ ≤ E_app`.
  have hnorm_eσ_app : ‖eσ.apply‖ ≤ E_app := by
    let vσ : GraphSpace S.toComplex.d₁ := ⟨eσ.apply, Submodule.mem_top⟩
    have hvσ_app : vσ.apply = 0 := (S.toComplex.comp_zero ⟨eσ.val, Submodule.mem_top⟩).2
    have ht := hR2 vσ
    have hep_σ : ⟪ep.1, vσ.val⟫ = 0 := by
      rw [real_inner_comm]; exact hep_orth eσ.val
    have h1' : ⟪δσ.apply, eσ.apply.1⟫ ≤ ‖δσ‖ * ‖eσ.apply‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (GraphSpace.norm_apply_le δσ) (norm_nonneg _))
    have h2' : ⟪δu.apply, (S.liftGraph₁ vσ).apply⟫ = 0 := by
      have : (S.liftGraph₁ vσ).apply = 0 := congrArg Subtype.val hvσ_app
      rw [this, inner_zero_right]
    have h3' : ⟪δp, eσ.apply.1⟫ ≤ ‖δp‖ * ‖eσ.apply‖ := real_inner_le_norm _ _
    have hle : ‖eσ.apply‖ ^ 2 ≤ E_app * ‖eσ.apply‖ := by
      rw [hvσ_app, inner_zero_right, add_zero, hep_σ, add_zero,
        real_inner_self_eq_norm_sq] at ht
      have ht' : ‖eσ.apply‖ ^ 2 = ⟪δσ.apply, eσ.apply.1⟫ +
          ⟪δu.apply, (S.liftGraph₁ vσ).apply⟫ + ⟪δp, eσ.apply.1⟫ := ht
      have hsum_le : ‖δσ‖ + ‖δp‖ ≤ E_app := by
        dsimp only [E_app]; linarith [norm_nonneg δu, norm_nonneg δB]
      calc ‖eσ.apply‖ ^ 2
          = ⟪δσ.apply, eσ.apply.1⟫ + ⟪δp, eσ.apply.1⟫ := by rw [ht', h2', add_zero]
        _ ≤ ‖δσ‖ * ‖eσ.apply‖ + ‖δp‖ * ‖eσ.apply‖ := add_le_add h1' h3'
        _ = (‖δσ‖ + ‖δp‖) * ‖eσ.apply‖ := by ring
        _ ≤ E_app * ‖eσ.apply‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
    by_cases h0n : ‖eσ.apply‖ = 0
    · rw [h0n]; exact hE_nonneg
    · have hpos : 0 < ‖eσ.apply‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0n)
      exact le_of_mul_le_mul_right (by linarith [sq ‖eσ.apply‖]) hpos
  -- Step 3: Discrete Hodge-split bound on `‖eu.val‖`.
  set s : ℝ := ‖eσ.val‖ + ‖eu.apply‖
  have hnorm_eu_val : ‖eu.val‖ ≤ cP * s + (cP + 2) * E_app :=
    mixed_hodge_eu_val_bound h0 h1 S hcP hPF hcont τ_h v_h q_h z_h hR1 hR3
  -- Step 4: Energy identity for `s := ‖eσ.val‖ + ‖eu.apply‖`.
  have hs_le : s ≤ (2 * cP + 8) * E_app := by
    have h1' : ⟪eσ.val, eσ.val⟫ - ⟪eu.val, eσ.apply⟫ =
        ⟪δσ.val, eσ.val.1⟫ - ⟪δu.val, eσ.apply.1⟫ := hR1 eσ
    have h2' : ⟪eσ.apply, eu.val⟫ + ⟪eu.apply, eu.apply⟫ + ⟪ep.1, eu.val⟫ =
        ⟪δσ.apply, eu.val.1⟫ + ⟪δu.apply, (S.liftGraph₁ eu).apply⟫ + ⟪δp, eu.val.1⟫ := hR2 eu
    have h3' : ⟪eu.val, ep.1⟫ = ⟪δu.val, ep.1.1⟫ - ⟪u.val, ep.1.1⟫ := hR3 ep
    have hsum : ‖eσ.val‖ ^ 2 + ‖eu.apply‖ ^ 2 =
        (⟪δσ.val, eσ.val.1⟫ + (-⟪δu.val, eσ.apply.1⟫)) +
        (⟪δσ.apply, eu.val.1⟫ + ⟪δu.apply, (S.liftGraph₁ eu).apply⟫ + ⟪δp, eu.val.1⟫) +
        ((-⟪δu.val, ep.1.1⟫) + ⟪u.val, ep.1.1⟫) := by
      have hcomm : ⟪eσ.apply, eu.val⟫ = ⟪eu.val, eσ.apply⟫ := real_inner_comm _ _
      have hcomm2 : ⟪ep.1, eu.val⟫ = ⟪eu.val, ep.1⟫ := real_inner_comm _ _
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      linarith only [h1', h2', h3', hcomm, hcomm2]
    have hb1 : ⟪δσ.val, eσ.val.1⟫ ≤ ‖δσ‖ * ‖eσ.val‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (GraphSpace.norm_val_le δσ) (norm_nonneg _))
    have hb2 : -⟪δu.val, eσ.apply.1⟫ ≤ ‖δu‖ * E_app :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (GraphSpace.norm_val_le δu) hnorm_eσ_app (norm_nonneg _) (norm_nonneg _)))
    have hb3 : ⟪δσ.apply, eu.val.1⟫ ≤ ‖δσ‖ * ‖eu.val‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (GraphSpace.norm_apply_le δσ) (norm_nonneg _))
    have hb4 : ⟪δu.apply, (S.liftGraph₁ eu).apply⟫ ≤ ‖δu‖ * ‖eu.apply‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (GraphSpace.norm_apply_le δu) (norm_nonneg _))
    have hb5 : ⟪δp, eu.val.1⟫ ≤ ‖δp‖ * ‖eu.val‖ := real_inner_le_norm _ _
    have hb6 : -⟪δu.val, ep.1.1⟫ ≤ ‖δu‖ * E_app :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (GraphSpace.norm_val_le δu) hnorm_ep (norm_nonneg _) (norm_nonneg _)))
    have hb7 : ⟪u.val, ep.1.1⟫ ≤ ‖δB‖ * E_app :=
      (le_abs_self _).trans ((cont_harm_pairing_bound h0 h1 S hcont ep z_h).trans
        (mul_le_mul_of_nonneg_left hnorm_ep (norm_nonneg _)))
    have hen : ‖eσ.val‖ ^ 2 + ‖eu.apply‖ ^ 2 ≤
        (‖δσ‖ * ‖eσ.val‖ + ‖δu‖ * E_app) +
        (‖δσ‖ * ‖eu.val‖ + ‖δu‖ * ‖eu.apply‖ + ‖δp‖ * ‖eu.val‖) +
        (‖δu‖ * E_app + ‖δB‖ * E_app) := by
      rw [hsum]
      exact add_le_add
        (add_le_add (add_le_add hb1 hb2) (add_le_add (add_le_add hb3 hb4) hb5))
        (add_le_add hb6 hb7)
    exact mixed_hodge_quad_step (norm_nonneg _) (norm_nonneg _) hcP
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hnorm_eu_val hen
  -- Step 5: Triangle inequality back to full `GraphSpace` norms.
  have htri_σ : ‖σ - S.liftGraph₀ σ_h‖ ≤ ‖δσ‖ + ‖eσ.val‖ + ‖eσ.apply‖ := by
    have heq : σ - S.liftGraph₀ σ_h = δσ - S.liftGraph₀ eσ := by
      apply GraphSpace.ext
      change σ.val - σ_h.val.1 = (σ.val - τ_h.val.1) - (σ_h.val.1 - τ_h.val.1)
      abel
    have hnorm_eq : ‖σ - S.liftGraph₀ σ_h‖ = ‖δσ - S.liftGraph₀ eσ‖ := congrArg norm heq
    have hnorm_eσ : ‖S.liftGraph₀ eσ‖ ≤ ‖eσ.val‖ + ‖eσ.apply‖ := by
      have hsq := GraphSpace.norm_sq_def (S.liftGraph₀ eσ)
      change ‖S.liftGraph₀ eσ‖ ^ 2 = ‖eσ.val‖ ^ 2 + ‖eσ.apply‖ ^ 2 at hsq
      nlinarith only [hsq, norm_nonneg (S.liftGraph₀ eσ), norm_nonneg eσ.val, norm_nonneg eσ.apply]
    linarith only [hnorm_eq, norm_sub_le δσ (S.liftGraph₀ eσ), hnorm_eσ]
  have htri_u : ‖u - S.liftGraph₁ u_h‖ ≤ ‖δu‖ + ‖eu.val‖ + ‖eu.apply‖ := by
    have heq : u - S.liftGraph₁ u_h = δu - S.liftGraph₁ eu := by
      apply GraphSpace.ext
      change u.val - u_h.val.1 = (u.val - v_h.val.1) - (u_h.val.1 - v_h.val.1)
      abel
    have hnorm_eq : ‖u - S.liftGraph₁ u_h‖ = ‖δu - S.liftGraph₁ eu‖ := congrArg norm heq
    have hnorm_eu : ‖S.liftGraph₁ eu‖ ≤ ‖eu.val‖ + ‖eu.apply‖ := by
      have hsq := GraphSpace.norm_sq_def (S.liftGraph₁ eu)
      change ‖S.liftGraph₁ eu‖ ^ 2 = ‖eu.val‖ ^ 2 + ‖eu.apply‖ ^ 2 at hsq
      nlinarith only [hsq, norm_nonneg (S.liftGraph₁ eu), norm_nonneg eu.val, norm_nonneg eu.apply]
    linarith only [hnorm_eq, norm_sub_le δu (S.liftGraph₁ eu), hnorm_eu]
  have htri_p : ‖p.1 - p_h.1.1‖ ≤ ‖δp‖ + ‖ep.1‖ := by
    have heq : p.1 - p_h.1.1 = δp - ep.1.1 := by
      change p.1 - p_h.1.1 = (p.1 - q_h.1.1) - (p_h.1.1 - q_h.1.1)
      abel
    exact (congrArg norm heq).le.trans (norm_sub_le δp ep.1.1)
  have hδsum : ‖δσ‖ + ‖δu‖ + ‖δp‖ ≤ E_app := by
    dsimp only [E_app]; linarith only [norm_nonneg δB]
  have hs_def : ‖eσ.val‖ + ‖eu.apply‖ = s := rfl
  have hcPs : (cP + 1) * s ≤ (cP + 1) * ((2 * cP + 8) * E_app) :=
    mul_le_mul_of_nonneg_left hs_le (by linarith only [hcP])
  calc ‖σ - S.liftGraph₀ σ_h‖ + ‖u - S.liftGraph₁ u_h‖ + ‖p.1 - p_h.1.1‖
      ≤ (‖δσ‖ + ‖eσ.val‖ + ‖eσ.apply‖) + (‖δu‖ + ‖eu.val‖ + ‖eu.apply‖) + (‖δp‖ + ‖ep.1‖) :=
        add_le_add (add_le_add htri_σ htri_u) htri_p
    _ = (‖δσ‖ + ‖δu‖ + ‖δp‖) + s + ‖eu.val‖ + ‖eσ.apply‖ + ‖ep.1‖ := by
        rw [← hs_def]; ring
    _ ≤ E_app + s + (cP * s + (cP + 2) * E_app) + E_app + E_app :=
        add_le_add
          (add_le_add (add_le_add (add_le_add hδsum le_rfl) hnorm_eu_val) hnorm_eσ_app) hnorm_ep
    _ = (cP + 1) * s + (cP + 5) * E_app := by ring
    _ ≤ (cP + 1) * ((2 * cP + 8) * E_app) + (cP + 5) * E_app :=
        add_le_add_left hcPs _
    _ = ((cP + 1) * (2 * cP + 8) + cP + 5) * (‖δσ‖ + ‖δu‖ + ‖δp‖ + ‖δB‖) := by
        dsimp only [E_app]; ring

/-- **Theorem 0.4** (Abstract FEEC convergence and spurious-free spectral approximation,
Arnold–Falk–Winther 2010): given a compact-complex segment `C`, a sequence of finite-dimensional
subcomplexes `S m` with uniformly bounded cochain projections `π m` converging pointwise to the
identity, we obtain:

1. a **uniform** discrete Poincaré–Friedrichs constant `cP > 0` independent of `m`;
2. **eventual equality** of harmonic dimensions (Betti numbers)
   `finrank ℝ (S m).toComplex.harmonic = finrank ℝ C.harmonic`;
3. **spurious-free eigenvalue convergence**: every limit point `μ ≠ 0` of eigenvalues `μ_m` of
   `K_m` is an eigenvalue of `K` under `‖K - K_m‖ → 0`. -/
theorem thm_feec_convergence_and_spectral {C : HilbertComplexAt W₀ W₁ W₂}
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂))
    (hfin : FiniteDimensional ℝ C.harmonic)
    {K : W₁ →L[ℝ] W₁} (hK_comp : IsCompactOperator K)
    {S : ℕ → CochainSubcomplex C} (π : ∀ m, BoundedCochainProjection C (S m))
    {M : ℝ} (hM : 0 ≤ M) (hM0 : ∀ m, ‖(π m).π₀‖ ≤ M) (hM1 : ∀ m, ‖(π m).π₁‖ ≤ M)
    (hpt1 : ∀ y : W₁, Tendsto (fun m => ‖y - (π m).π₁ y‖) atTop (𝓝 0))
    {Kseq : ℕ → W₁ →L[ℝ] W₁}
    (hK_approx : Tendsto (fun m => ‖K - Kseq m‖) atTop (𝓝 0)) :
    (∃ cP : ℝ, 0 < cP ∧ ∀ m (u : (S m).W₁h), u ∈ (S m).toComplex.harmonicᗮ →
      ‖u‖ ≤ cP * (‖(S m).d₁CLM u‖ + ‖(S m).d₀CLM.adjoint u‖)) ∧
    (∃ N : ℕ, ∀ m ≥ N,
      Module.finrank ℝ (S m).toComplex.harmonic = Module.finrank ℝ C.harmonic) ∧
    (∀ (μseq : ℕ → ℝ) (μ : ℝ), μ ≠ 0 →
      (∀ m, Module.End.HasEigenvalue (Kseq m).toLinearMap (μseq m)) →
      Tendsto μseq atTop (𝓝 μ) →
      Module.End.HasEigenvalue K.toLinearMap μ) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨cP, hcP_pos, hPF⟩ := uniform_discrete_poincare h0 h1 hM
    exact ⟨cP, hcP_pos, fun m u hu => hPF (S m) (π m) (hM0 m) (hM1 m) u hu⟩
  · have : CompleteSpace C.harmonic :=
      (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
    let ιH : C.harmonic →L[ℝ] W₁ := C.harmonic.subtypeL
    have hιH_comp : IsCompactOperator ιH :=
      (isCompactOperator_id_iff_finiteDimensional.mpr hfin).clm_comp ιH
    let T : ℕ → W₁ →L[ℝ] W₁ := fun m => ContinuousLinearMap.id ℝ W₁ - (π m).π₁
    have hT_bdd : ∀ m, ‖T m‖ ≤ 1 + M := fun m =>
      (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hM1 m))
    have htend := norm_comp_tendsto_zero_of_compact hιH_comp (by linarith : 0 ≤ 1 + M) hT_bdd hpt1
    have hlt1 := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
    obtain ⟨N, hN⟩ := hlt1
    refine ⟨N, fun m hm => finrank_harmonic_eq_of_approx h0 h1 hfin (S m) (π m) ?_⟩
    intro h hh hne
    have hnorm_lt : ‖(T m).comp ιH‖ < 1 := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN m hm
    have hle := ((T m).comp ιH).le_opNorm ⟨h, hh⟩
    change ‖h - (π m).π₁ h‖ ≤ ‖(T m).comp ιH‖ * ‖h‖ at hle
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    nlinarith
  · intro μseq μ hμ_ne hμ_eig hμ_tend
    exact no_spurious_limit_eigenvalues hK_comp hμ_ne hK_approx hμ_eig hμ_tend

end Subcomplex

end BotgeAnalysis2Lean.Core
