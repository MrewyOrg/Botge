/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.HodgeDiracSpectral
public import BotgeAnalysis2Lean.Curved.LipschitzMetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Curved Hodge Heat Semigroup and Exact Eigenspace Cancellation (Part V, Frontier 5.2a)

For every uniformly elliptic `ℤⁿ`-periodic Lipschitz Riemannian metric `g : LipschitzMetric n`
and every degree `k : Fin (n + 1)`:

* Diagonalizes the compact, symmetric, positive, injective resolvent
  `R_{g,k} := HilbertComplexAt.resolvent (curvedSegment g.toRoughMetric k) = (I + Δ_{g,k})⁻¹`
  into a countable orthonormal `HilbertBasis (HodgeEigIdx g k) ℝ (CurvedL2Form g.toRoughMetric k.1)`
  with nonnegative eigenvalues `hodgeEigVal g k j ≥ 0` and finite-multiplicity bound
  `{j | hodgeEigVal g k j ≤ Λ}.Finite` for every `Λ : ℝ`.
* Defines the **curved Hodge heat semigroup** `curvedHeatOp g k t := e^{-t Δ_{g,k}}` for `t ≥ 0`
  via `Core.funcCalc` and proves:
  1. `ComplexSpectrum.heatOp_zero`: `e^{0} = I`;
  2. `ComplexSpectrum.heatOp_add`: `e^{-(s+t) Δ_{g,k}} = e^{-s Δ_{g,k}} ∘ e^{-t Δ_{g,k}}`;
  3. `ComplexSpectrum.heatOp_isSymmetric`: self-adjointness;
  4. `ComplexSpectrum.heatOp_norm_le_one`: contraction `‖e^{-t Δ_{g,k}}‖ ≤ 1`;
  5. `ComplexSpectrum.heatOp_tendsto_self`: strong continuity `e^{-t Δ_{g,k}} u → u` as `t → 0⁺`.
* Defines the finite-dimensional `λ`-eigenspace `hodgeEigenspace g k λ` and proves **exact
  cochain cancellation** `euler_hodgeEigenspace_eq_zero`:
  `∑ k : Fin (n + 1), (-1)^k * finrank ℝ (hodgeEigenspace g k λ) = 0` for every `λ > 0`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace LinearPMap ENNReal
open Filter Topology Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Curved

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Part 1: Compact self-adjoint diagonalization of `(I + Δ_{g,k})⁻¹` -/

/-- Eigenvalues of `R = resolvent C` lie in `(0, 1]`. -/
theorem resolvent_eigenvalue_bounds {W₀ W₁ W₂ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
    (C : HilbertComplexAt W₀ W₁ W₂) {r : ℝ}
    (hr : Module.End.HasEigenvalue (HilbertComplexAt.resolvent C).toLinearMap r) :
    0 < r ∧ r ≤ 1 := by
  obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
  have hRv : HilbertComplexAt.resolvent C v = r • v :=
    Module.End.mem_eigenspace_iff.mp hv.1
  have hv_ne : v ≠ 0 := hv.2
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hnn : 0 ≤ ⟪v, HilbertComplexAt.resolvent C v⟫ := HilbertComplexAt.resolvent_nonneg C v
  rw [hRv, inner_smul_right, real_inner_self_eq_norm_sq] at hnn
  have hr_nn : 0 ≤ r := nonneg_of_mul_nonneg_left hnn hv_pos
  have hr_ne : r ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hRv
    exact hv_ne (HilbertComplexAt.resolvent_injective C
      (hRv.trans (map_zero (HilbertComplexAt.resolvent C)).symm))
  have hle : r ≤ 1 := by
    let u := HilbertComplexAt.resolventDom C v
    have hinner := HilbertComplexAt.resolventDom_inner C v u
    rw [HilbertComplexAt.DomBoth.inner_def] at hinner
    have hu_eq : u.val = r • v := hRv
    change ⟪u.val, u.val⟫ + (⟪u.d₁App, u.d₁App⟫ + ⟪u.d₀StarApp, u.d₀StarApp⟫) =
      ⟪v, HilbertComplexAt.resolvent C v⟫ at hinner
    rw [hRv, inner_smul_right, hu_eq, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
    have hsq : r ^ 2 * ‖v‖ ^ 2 ≤ r * ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg ‖u.d₁App‖, sq_nonneg ‖u.d₀StarApp‖, sq r]
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr_ne)
    have hfac : r * (r - 1) * ‖v‖ ^ 2 ≤ 0 := by nlinarith
    nlinarith [mul_pos hr_pos hv_pos]
  exact ⟨lt_of_le_of_ne hr_nn (Ne.symm hr_ne), hle⟩

/-- For any compact symmetric operator `R` on a Hilbert space and `δ > 0`, only finitely many
eigenvalues satisfy `δ ≤ r`. -/
theorem finite_eigenvalues_ge_of_compact {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E →L[ℝ] E} (hcomp : IsCompactOperator R) (hsymm : R.IsSymmetric) {δ : ℝ} (hδ : 0 < δ) :
    Set.Finite {r : ℝ | Module.End.HasEigenvalue R.toLinearMap r ∧ δ ≤ r} := by
  by_contra hinf
  let emb := Set.Infinite.natEmbedding _ hinf
  let f : ℕ → ℝ := fun m => (emb m).1
  have hf_mem : ∀ m : ℕ, Module.End.HasEigenvalue R.toLinearMap (f m) ∧ δ ≤ f m :=
    fun m => (emb m).2
  have hf_inj : Function.Injective f := fun _ _ h => emb.injective (Subtype.ext h)
  have hex : ∀ m : ℕ, ∃ v : E, ‖v‖ = 1 ∧ R v = f m • v := fun m => by
    obtain ⟨w, hw⟩ := (hf_mem m).1.exists_hasEigenvector
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw.2)]
    · have hw1 : R w = f m • w := Module.End.mem_eigenspace_iff.mp hw.1
      rw [map_smul, hw1, smul_comm]
  choose v hv_norm hv_eig using hex
  have hv_orth : ∀ i j : ℕ, i ≠ j → ⟪v i, v j⟫ = 0 := fun i j hij => by
    have hs : ⟪R (v i), v j⟫ = ⟪v i, R (v j)⟫ := hsymm (v i) (v j)
    rw [hv_eig i, hv_eig j, inner_smul_left, inner_smul_right, conj_trivial] at hs
    have hne : f i ≠ f j := fun he => hij (hf_inj he)
    exact (mul_eq_zero.mp (by linarith : (f i - f j) * ⟪v i, v j⟫ = 0)).resolve_left
      (sub_ne_zero.mpr hne)
  have hdist : ∀ i j : ℕ, i ≠ j → δ ≤ ‖R (v i) - R (v j)‖ := fun i j hij => by
    rw [hv_eig i, hv_eig j]
    have hsq : ‖f i • v i - f j • v j‖ ^ 2 = (f i) ^ 2 + (f j) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, hv_norm i, hv_norm j, mul_one, mul_one,
        inner_smul_left, inner_smul_right, conj_trivial, hv_orth i j hij, mul_zero, mul_zero,
        mul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hge : δ ^ 2 ≤ ‖f i • v i - f j • v j‖ ^ 2 := by
      rw [hsq]
      have h1 : δ ≤ f i := (hf_mem i).2
      have h2 : δ ≤ f j := (hf_mem j).2
      nlinarith
    exact le_of_sq_le_sq hge (norm_nonneg _)
  have hcomp_cl : IsCompact (closure (R '' Metric.closedBall 0 1)) :=
    hcomp.isCompact_closure_image_closedBall 1
  have hmem_cl : ∀ m : ℕ, R (v m) ∈ closure (R '' Metric.closedBall 0 1) := fun m =>
    subset_closure ⟨v m, by rw [Metric.mem_closedBall, dist_zero_right, hv_norm m], rfl⟩
  obtain ⟨_, _, φ, hφ_mono, hφ_tend⟩ := hcomp_cl.tendsto_subseq hmem_cl
  have hφ_cauchy : CauchySeq (fun m => R (v (φ m))) := hφ_tend.cauchySeq
  rw [Metric.cauchySeq_iff] at hφ_cauchy
  obtain ⟨N, hN⟩ := hφ_cauchy δ hδ
  have hlt := hN N (le_refl N) (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hlt
  have hge := hdist (φ N) (φ (N + 1)) (hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)))
  linarith

/-- Package of a compact-resolvent spectral decomposition for a `HilbertComplexAt`. -/
structure ComplexSpectrum {W₀ W₁ W₂ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
    (C : HilbertComplexAt W₀ W₁ W₂) where
  /-- Countable index type of orthonormal eigenvectors. -/
  ι : Type
  /-- Countability of `ι`. -/
  instCountable : Countable ι
  /-- Orthonormal Hilbert basis of eigenvectors of `resolvent C`. -/
  basis : HilbertBasis ι ℝ W₁
  /-- Nonnegative Hodge Laplacian eigenvalues `λ_j = r_j⁻¹ - 1 ≥ 0`. -/
  eigVal : ι → ℝ
  /-- Every eigenvalue is nonnegative. -/
  eigVal_nonneg : ∀ j, 0 ≤ eigVal j
  /-- Every basis vector lies in `dom(d₁) ∩ dom(d₀†)`. -/
  basis_mem_dom : ∀ j, basis j ∈ C.d₁.domain ∧ basis j ∈ C.d₀†.domain
  /-- Exact resolvent eigenvalue relation `R (e_j) = (1 + λ_j)⁻¹ e_j`. -/
  resolvent_apply_basis : ∀ j, HilbertComplexAt.resolvent C (basis j) =
    (1 + eigVal j)⁻¹ • basis j
  /-- Exact weak Laplacian relation `⟪Δ e_j, v⟫ = λ_j ⟪e_j, v⟫` for all `v ∈ DomBoth`. -/
  weak_laplacian_basis : ∀ (j : ι) (v : C.DomBoth),
    let ej : C.DomBoth := ⟨basis j, (basis_mem_dom j).1, (basis_mem_dom j).2⟩
    ⟪ej.d₁App, v.d₁App⟫ + ⟪ej.d₀StarApp, v.d₀StarApp⟫ = eigVal j * ⟪basis j, v.val⟫
  /-- Finite multiplicity below every energy cutoff `Λ`. -/
  finite_le : ∀ Λ : ℝ, Set.Finite {j : ι | eigVal j ≤ Λ}

/-- Construct a `ComplexSpectrum` from compactness of `DomBoth.incl C`. -/
def buildComplexSpectrum {W₀ W₁ W₂ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
    (C : HilbertComplexAt W₀ W₁ W₂) (hcomp : IsCompactOperator (HilbertComplexAt.DomBoth.incl C)) :
    ComplexSpectrum C := by
  let R := HilbertComplexAt.resolvent C
  have hR_comp : IsCompactOperator R := HilbertComplexAt.resolvent_isCompact C hcomp
  have hR_symm : R.IsSymmetric := HilbertComplexAt.resolvent_isSymmetric C
  let Eig := {r : ℝ // Module.End.HasEigenvalue R.toLinearMap r}
  have hEig_bd : ∀ r : Eig, 0 < r.1 ∧ r.1 ≤ 1 := fun r => resolvent_eigenvalue_bounds C r.2
  have hEig_count : Countable Eig := by
    have hsub : {r : ℝ | Module.End.HasEigenvalue R.toLinearMap r} ⊆
        ⋃ m : ℕ, {r : ℝ | Module.End.HasEigenvalue R.toLinearMap r ∧ ((m : ℝ) + 1)⁻¹ ≤ r} := by
      intro r hr
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (resolvent_eigenvalue_bounds C hr).1
      exact Set.mem_iUnion.mpr ⟨m, hr, by simpa [one_div] using hm.le⟩
    exact ((Set.countable_iUnion fun m : ℕ =>
      (finite_eigenvalues_ge_of_compact hR_comp hR_symm
        (inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))).countable).mono hsub).to_subtype
  have hfin_eig : ∀ r : Eig, FiniteDimensional ℝ (Module.End.eigenspace R.toLinearMap r.1) :=
    fun r => ContinuousLinearMap.finite_dimensional_eigenspace hR_comp r.1 (hEig_bd r).1.ne'
  let e_eig : ∀ r : Eig, OrthonormalBasis
      (Fin (Module.finrank ℝ (Module.End.eigenspace R.toLinearMap r.1))) ℝ
      (Module.End.eigenspace R.toLinearMap r.1) := fun r =>
    haveI : FiniteDimensional ℝ (Module.End.eigenspace R.toLinearMap r.1) := hfin_eig r
    stdOrthonormalBasis ℝ (Module.End.eigenspace R.toLinearMap r.1)
  let ι : Type := Σ r : Eig, Fin (Module.finrank ℝ (Module.End.eigenspace R.toLinearMap r.1))
  haveI : Countable Eig := hEig_count
  have hι_count : Countable ι := inferInstance
  let v : ι → W₁ := fun j => (e_eig j.1 j.2).1
  let lam : ι → ℝ := fun j => j.1.1⁻¹ - 1
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨r1, i1⟩ ⟨r2, i2⟩
    by_cases hr : r1 = r2
    · subst hr
      have h' := (orthonormal_iff_ite.mp (e_eig r1).orthonormal) i1 i2
      change ⟪(e_eig r1 i1).1, (e_eig r1 i2).1⟫ = if (⟨r1, i1⟩ : ι) = ⟨r1, i2⟩ then 1 else 0
      by_cases hi : i1 = i2
      · subst hi
        rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
        have hn : ‖(e_eig r1 i1).1‖ = 1 := (e_eig r1).orthonormal.1 i1
        rw [hn, one_pow]
      · have hne : (⟨r1, i1⟩ : ι) ≠ ⟨r1, i2⟩ := fun he => hi (eq_of_heq (Sigma.mk.inj he).2)
        rw [ite_eq_right hne]
        rw [ite_eq_right hi] at h'
        exact h'
    · have hne : r1.1 ≠ r2.1 := fun he => hr (Subtype.ext he)
      have h1 : R (e_eig r1 i1).1 = r1.1 • (e_eig r1 i1).1 :=
        Module.End.mem_eigenspace_iff.mp (e_eig r1 i1).2
      have h2 : R (e_eig r2 i2).1 = r2.1 • (e_eig r2 i2).1 :=
        Module.End.mem_eigenspace_iff.mp (e_eig r2 i2).2
      have hs : ⟪R (e_eig r1 i1).1, (e_eig r2 i2).1⟫ =
          ⟪(e_eig r1 i1).1, R (e_eig r2 i2).1⟫ :=
        hR_symm (e_eig r1 i1).1 (e_eig r2 i2).1
      rw [h1, h2, inner_smul_left, inner_smul_right, conj_trivial] at hs
      have hzero : ⟪(e_eig r1 i1).1, (e_eig r2 i2).1⟫ = 0 :=
        (mul_eq_zero.mp (by linarith :
          (r1.1 - r2.1) * ⟪(e_eig r1 i1).1, (e_eig r2 i2).1⟫ = 0)).resolve_left
          (sub_ne_zero.mpr hne)
      have hij : (⟨r1, i1⟩ : ι) ≠ ⟨r2, i2⟩ := fun h => hr (congrArg Sigma.fst h)
      simpa [v, hij] using hzero
  have hv_span : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    have hsup : ⨆ r : ℝ, Module.End.eigenspace R.toLinearMap r ≤
        Submodule.span ℝ (Set.range v) := by
      refine iSup_le fun r x hx => ?_
      by_cases hx0 : x = 0
      · subst hx0; exact Submodule.zero_mem _
      · let re : Eig := ⟨r, Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩⟩
        have : FiniteDimensional ℝ (Module.End.eigenspace R.toLinearMap re.1) := hfin_eig re
        have hval := congrArg Subtype.val ((e_eig re).sum_repr ⟨x, hx⟩)
        simp only [Submodule.coe_sum] at hval
        rw [← hval]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨⟨re, i⟩, rfl⟩))
    have hbot := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hR_comp hR_symm
    exact le_antisymm ((Submodule.orthogonal_le hsup).trans hbot.le) bot_le
  let b : HilbertBasis ι ℝ W₁ := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_span
  have hb_coe : ∀ j : ι, b j = v j := fun j =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_span) j
  have hmem_dom : ∀ j : ι, b j ∈ C.d₁.domain ∧ b j ∈ C.d₀†.domain := fun j => by
    have heig : R (b j) = j.1.1 • b j := by
      rw [hb_coe j]; exact Module.End.mem_eigenspace_iff.mp (e_eig j.1 j.2).2
    have heq : b j = j.1.1⁻¹ • (HilbertComplexAt.resolventDom C (b j)).val := by
      change b j = j.1.1⁻¹ • R (b j)
      rw [heig, smul_smul, inv_mul_cancel₀ (hEig_bd j.1).1.ne', one_smul]
    rw [heq]
    exact ⟨C.d₁.domain.smul_mem _ (HilbertComplexAt.resolventDom C (b j)).mem₁,
      C.d₀†.domain.smul_mem _ (HilbertComplexAt.resolventDom C (b j)).mem₀Star⟩
  have hres_eq : ∀ j : ι, R (b j) = (1 + lam j)⁻¹ • b j := fun j => by
    have heig : R (b j) = j.1.1 • b j := by
      rw [hb_coe j]; exact Module.End.mem_eigenspace_iff.mp (e_eig j.1 j.2).2
    have hr : (1 + lam j)⁻¹ = j.1.1 := by
      dsimp only [lam]; rw [add_sub_cancel, inv_inv]
    rw [hr, heig]
  have hweak : ∀ (j : ι) (w : C.DomBoth),
      ⟪(⟨b j, (hmem_dom j).1, (hmem_dom j).2⟩ : C.DomBoth).d₁App, w.d₁App⟫ +
      ⟪(⟨b j, (hmem_dom j).1, (hmem_dom j).2⟩ : C.DomBoth).d₀StarApp, w.d₀StarApp⟫ =
      lam j * ⟪b j, w.val⟫ := fun j w => by
    have hinner := HilbertComplexAt.resolventDom_inner C (b j) w
    have hr_pos := (hEig_bd j.1).1
    have hdom_eq : HilbertComplexAt.resolventDom C (b j) =
        j.1.1 • (⟨b j, (hmem_dom j).1, (hmem_dom j).2⟩ : C.DomBoth) := by
      apply HilbertComplexAt.DomBoth.ext
      change R (b j) = j.1.1 • b j
      rw [hb_coe j]; exact Module.End.mem_eigenspace_iff.mp (e_eig j.1 j.2).2
    rw [hdom_eq] at hinner
    let ej : C.DomBoth := ⟨b j, (hmem_dom j).1, (hmem_dom j).2⟩
    rw [HilbertComplexAt.DomBoth.inner_def] at hinner
    change ⟪(j.1.1 • ej).val, w.val⟫ + (⟪(j.1.1 • ej).d₁App, w.d₁App⟫ +
      ⟪(j.1.1 • ej).d₀StarApp, w.d₀StarApp⟫) = ⟪b j, w.val⟫ at hinner
    simp only [HilbertComplexAt.DomBoth.val_smul, HilbertComplexAt.DomBoth.d₁App_smul,
      HilbertComplexAt.DomBoth.d₀StarApp_smul, inner_smul_left, conj_trivial] at hinner
    dsimp only [lam]
    have hmul : j.1.1 * (⟪ej.d₁App, w.d₁App⟫ + ⟪ej.d₀StarApp, w.d₀StarApp⟫) =
        (1 - j.1.1) * ⟪b j, w.val⟫ := by linarith
    have := congrArg (j.1.1⁻¹ * ·) hmul
    rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul, ← mul_assoc] at this
    rw [this]; field_simp [hr_pos.ne']
  have hfin_le : ∀ Λ : ℝ, Set.Finite {j : ι | lam j ≤ Λ} := fun Λ => by
    let Λ' := max Λ 0
    let δ : ℝ := (1 + Λ')⁻¹
    have hδ : 0 < δ := by positivity
    have hR_fin : Set.Finite {r : ℝ | Module.End.HasEigenvalue R.toLinearMap r ∧ δ ≤ r} :=
      finite_eigenvalues_ge_of_compact hR_comp hR_symm hδ
    let S : Set ι := ⋃ r ∈ hR_fin.toFinset,
      {j : ι | j.1.1 = r}
    have hS_fin : S.Finite := by
      refine Set.Finite.biUnion hR_fin.toFinset.finite_toSet fun r _ => ?_
      by_cases hr : Module.End.HasEigenvalue R.toLinearMap r
      · let re : Eig := ⟨r, hr⟩
        have hsub : {j : ι | j.1.1 = r} ⊆
            Set.range (fun i : Fin (Module.finrank ℝ (Module.End.eigenspace R.toLinearMap re.1)) =>
              (⟨re, i⟩ : ι)) := fun ⟨r', i'⟩ h => by
          have heq : r' = re := Subtype.ext h
          subst heq; exact ⟨i', rfl⟩
        exact (Set.finite_range _).subset hsub
      · have hempty : {j : ι | j.1.1 = r} = ∅ :=
          Set.eq_empty_of_forall_notMem fun j hj => hr (hj ▸ j.1.2)
        rw [hempty]; exact Set.finite_empty
    refine hS_fin.subset fun j hj => ?_
    have hle' : j.1.1⁻¹ - 1 ≤ Λ' := le_trans hj (le_max_left _ _)
    have hpos : 0 < j.1.1 := (hEig_bd j.1).1
    have hge : δ ≤ j.1.1 := by
      dsimp only [δ]
      rw [inv_le_comm₀ (by positivity) hpos]
      linarith
    exact Set.mem_biUnion (hR_fin.mem_toFinset.mpr ⟨j.1.2, hge⟩) rfl
  exact
    { ι := ι
      instCountable := hι_count
      basis := b
      eigVal := lam
      eigVal_nonneg := fun j => by
        dsimp only [lam]
        have ⟨hp, hle⟩ := hEig_bd j.1
        have : (1 : ℝ) ≤ j.1.1⁻¹ := by rwa [one_le_inv₀ hp]
        linarith
      basis_mem_dom := hmem_dom
      resolvent_apply_basis := hres_eq
      weak_laplacian_basis := hweak
      finite_le := hfin_le }

/-! ### Part 2: Abstract heat semigroup `e^{-t Δ}` on `ComplexSpectrum` -/

/-- The bounded heat kernel multiplier `x ↦ exp(-t · max(x, 0))` for `t ≥ 0`. -/
def heatMult (t x : ℝ) : ℝ := Real.exp (-t * max x 0)

theorem heatMult_abs_le_one {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |heatMult t x| ≤ 1 := by
  rw [heatMult, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right x 0])

/-- Abstract Hodge heat semigroup `e^{-t Δ} : W₁ →L[ℝ] W₁` associated to `S : ComplexSpectrum C`. -/
def ComplexSpectrum.heatOp {W₀ W₁ W₂ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
    {C : HilbertComplexAt W₀ W₁ W₂} (S : ComplexSpectrum C) (t : ℝ) (ht : 0 ≤ t) :
    W₁ →L[ℝ] W₁ :=
  funcCalc S.basis S.eigVal (heatMult t) 1 zero_le_one (heatMult_abs_le_one ht)

theorem ComplexSpectrum.heatOp_repr {W₀ W₁ W₂ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
    {C : HilbertComplexAt W₀ W₁ W₂} (S : ComplexSpectrum C) (t : ℝ) (ht : 0 ≤ t)
    (u : W₁) (j : S.ι) :
    S.basis.repr (S.heatOp t ht u) j = Real.exp (-t * S.eigVal j) * S.basis.repr u j := by
  rw [ComplexSpectrum.heatOp, funcCalc_repr, heatMult, max_eq_left (S.eigVal_nonneg j)]

theorem ComplexSpectrum.heatOp_zero {W₀ W₁ W₂ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
    {C : HilbertComplexAt W₀ W₁ W₂} (S : ComplexSpectrum C) :
    S.heatOp 0 le_rfl = ContinuousLinearMap.id ℝ W₁ := by
  ext u : 1; apply S.basis.repr.injective; ext j
  simp [S.heatOp_repr]

theorem ComplexSpectrum.heatOp_add {W₀ W₁ W₂ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
    {C : HilbertComplexAt W₀ W₁ W₂} (S : ComplexSpectrum C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S.heatOp (s + t) (add_nonneg hs ht) = (S.heatOp s hs).comp (S.heatOp t ht) := by
  ext u : 1; apply S.basis.repr.injective; ext j
  rw [ContinuousLinearMap.comp_apply, S.heatOp_repr, S.heatOp_repr, S.heatOp_repr, ← mul_assoc,
    ← Real.exp_add]
  congr 2; ring

theorem ComplexSpectrum.heatOp_norm_le_one {W₀ W₁ W₂ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
    {C : HilbertComplexAt W₀ W₁ W₂} (S : ComplexSpectrum C) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.heatOp t ht‖ ≤ 1 :=
  funcCalc_norm_le S.basis S.eigVal (heatMult t) 1 zero_le_one (heatMult_abs_le_one ht)

theorem ComplexSpectrum.heatOp_isSymmetric {W₀ W₁ W₂ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
    {C : HilbertComplexAt W₀ W₁ W₂} (S : ComplexSpectrum C) {t : ℝ} (ht : 0 ≤ t) :
    (S.heatOp t ht).IsSymmetric := fun u v => by
  rw [← S.basis.repr.inner_map_map, ← S.basis.repr.inner_map_map,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  change S.basis.repr v j * S.basis.repr (S.heatOp t ht u) j =
    S.basis.repr (S.heatOp t ht v) j * S.basis.repr u j
  rw [S.heatOp_repr, S.heatOp_repr]; ring

/-- Characterization of zero eigenspace: `S.eigVal j = 0 ↔ S.basis j ∈ C.harmonic`. -/
theorem ComplexSpectrum.eigVal_eq_zero_iff_harmonic {W₀ W₁ W₂ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
    {C : HilbertComplexAt W₀ W₁ W₂} (S : ComplexSpectrum C) (j : S.ι) :
    S.eigVal j = 0 ↔ S.basis j ∈ C.harmonic := by
  let ej : C.DomBoth := ⟨S.basis j, (S.basis_mem_dom j).1, (S.basis_mem_dom j).2⟩
  have hw : ⟪ej.d₁App, ej.d₁App⟫ + ⟪ej.d₀StarApp, ej.d₀StarApp⟫ =
      S.eigVal j * ⟪S.basis j, S.basis j⟫ := S.weak_laplacian_basis j ej
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    S.basis.orthonormal.1 j, one_pow, mul_one] at hw
  constructor
  · intro h0
    rw [h0] at hw
    have hd1 : ej.d₁App = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖ej.d₁App‖, sq_nonneg ‖ej.d₀StarApp‖]))
    have hd0 : ej.d₀StarApp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖ej.d₁App‖, sq_nonneg ‖ej.d₀StarApp‖]))
    exact ⟨mem_kerSub_iff.mpr ⟨ej.mem₁, hd1⟩, mem_kerSub_iff.mpr ⟨ej.mem₀Star, hd0⟩⟩
  · intro hh
    have hd1 : ej.d₁App = 0 := (mem_kerSub_iff.mp hh.1).2
    have hd0 : ej.d₀StarApp = 0 := (mem_kerSub_iff.mp hh.2).2
    simp [hd1, hd0] at hw
    exact hw.symm

/-- Strong continuity at `t = 0⁺`: `e^{-t Δ} u → u` as `t → 0⁺`. -/
theorem ComplexSpectrum.heatOp_tendsto_self {W₀ W₁ W₂ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
    {C : HilbertComplexAt W₀ W₁ W₂} (S : ComplexSpectrum C) (u : W₁) :
    Tendsto (fun t : ℝ => S.heatOp (max t 0) (le_max_right t 0) u) (nhdsWithin 0 (Set.Ici 0))
      (nhds u) := by
  classical
  have hsum : Summable (fun j : S.ι => (S.basis.repr u j) ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (S.basis.repr u).2
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_order.mp hsum.hasSum).1
    ((∑' j : S.ι, (S.basis.repr u j) ^ 2) - ε ^ 2 / 8)
    (sub_lt_self _ (by positivity))).exists
  have htail : ∑' j : S.ι, (if j ∈ F then 0 else (S.basis.repr u j) ^ 2) < ε ^ 2 / 8 := by
    have hts : (∑' j : S.ι, (S.basis.repr u j) ^ 2) - ∑ j ∈ F, (S.basis.repr u j) ^ 2 =
        ∑' j : S.ι, (if j ∈ F then 0 else (S.basis.repr u j) ^ 2) := by
      have hsplit : ∑' j : S.ι, (S.basis.repr u j) ^ 2 =
          (∑' j : S.ι, if j ∈ F then (S.basis.repr u j) ^ 2 else 0) +
          (∑' j : S.ι, if j ∈ F then 0 else (S.basis.repr u j) ^ 2) := by
        rw [← Summable.tsum_add
          (Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
            (fun j => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hsum)
          (Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
            (fun j => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsum)]
        exact tsum_congr fun j => by split_ifs <;> simp
      have hfin : (∑' j : S.ι, if j ∈ F then (S.basis.repr u j) ^ 2 else 0) =
          ∑ j ∈ F, (S.basis.repr u j) ^ 2 := by
        rw [tsum_eq_sum (s := F) (fun j hj => by simp [hj])]
        exact Finset.sum_congr rfl fun j hj => by simp [hj]
      linarith
    linarith
  have hΛ : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ j ∈ F, S.eigVal j ≤ Λ := by
    by_cases hne : F.Nonempty
    · refine ⟨max 0 (F.sup' hne S.eigVal), le_max_left _ _, fun j hj =>
        le_trans (Finset.le_sup' S.eigVal hj) (le_max_right _ _)⟩
    · refine ⟨0, le_rfl, fun j hj => absurd ⟨j, hj⟩ hne⟩
  obtain ⟨Λ, hΛ_nn, hΛ_le⟩ := hΛ
  let δ : ℝ := if Λ = 0 then 1 else min 1 (ε / (2 * Λ * (‖u‖ + 1)))
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with h0
    · norm_num
    · have hΛp : 0 < Λ := lt_of_le_of_ne hΛ_nn (Ne.symm h0)
      exact lt_min one_pos (by positivity)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  set t' := max t 0
  have ht'_nn : 0 ≤ t' := le_max_right t 0
  have ht'_lt : t' < δ := max_lt (lt_of_le_of_lt (le_abs_self t) ht) hδ
  rw [dist_eq_norm]
  have hsq : ‖S.heatOp t' ht'_nn u - u‖ ^ 2 < ε ^ 2 := by
    have hnorm : ‖S.heatOp t' ht'_nn u - u‖ ^ 2 =
        ∑' j : S.ι, ((1 - Real.exp (-t' * S.eigVal j)) * S.basis.repr u j) ^ 2 := by
      rw [← S.basis.repr.norm_map, show S.basis.repr (S.heatOp t' ht'_nn u - u) =
        S.basis.repr (S.heatOp t' ht'_nn u) - S.basis.repr u from map_sub _ _ _]
      have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (S.basis.repr (S.heatOp t' ht'_nn u) - S.basis.repr u)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
      rw [hlp]
      refine tsum_congr fun j => ?_
      change (S.basis.repr (S.heatOp t' ht'_nn u) j - S.basis.repr u j) ^ 2 = _
      rw [S.heatOp_repr]; ring
    rw [hnorm]
    have hbd : ∀ j : S.ι, ((1 - Real.exp (-t' * S.eigVal j)) * S.basis.repr u j) ^ 2 ≤
        (if j ∈ F then (t' * Λ) ^ 2 * (S.basis.repr u j) ^ 2 else (S.basis.repr u j) ^ 2) :=
      fun j => by
        have h0 : 0 ≤ 1 - Real.exp (-t' * S.eigVal j) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (by nlinarith [S.eigVal_nonneg j, ht'_nn]))
        have h1 : 1 - Real.exp (-t' * S.eigVal j) ≤ 1 := by
          linarith [Real.exp_pos (-t' * S.eigVal j)]
        split_ifs with hj
        · have hle : 1 - Real.exp (-t' * S.eigVal j) ≤ t' * Λ := by
            have := Real.add_one_le_exp (-t' * S.eigVal j)
            nlinarith [hΛ_le j hj, ht'_nn]
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hle 2) (sq_nonneg _)
        · rw [mul_pow]
          have hsq1 : (1 - Real.exp (-t' * S.eigVal j)) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (S.basis.repr u j)]
    have hsum_rhs : Summable (fun j : S.ι =>
        if j ∈ F then (t' * Λ) ^ 2 * (S.basis.repr u j) ^ 2 else (S.basis.repr u j) ^ 2) :=
      Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
        (fun j => by
          split_ifs
          · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
          · simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (le_max_right ((t' * Λ) ^ 2) 1)
                (sq_nonneg (S.basis.repr u j)))
        (hsum.mul_left (max ((t' * Λ) ^ 2) 1))
    have hle_tsum := Summable.tsum_le_tsum hbd
      (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbd hsum_rhs) hsum_rhs
    have hsplit_rhs :
        (∑' j : S.ι, if j ∈ F then (t' * Λ) ^ 2 * (S.basis.repr u j) ^ 2
          else (S.basis.repr u j) ^ 2) =
        (t' * Λ) ^ 2 * (∑ j ∈ F, (S.basis.repr u j) ^ 2) +
        (∑' j : S.ι, if j ∈ F then 0 else (S.basis.repr u j) ^ 2) := by
      have ha : Summable (fun j : S.ι =>
          if j ∈ F then (t' * Λ) ^ 2 * (S.basis.repr u j) ^ 2 else 0) :=
        Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
          (fun j => by split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)])
          (hsum.mul_left ((t' * Λ) ^ 2))
      have hb : Summable (fun j : S.ι => if j ∈ F then 0 else (S.basis.repr u j) ^ 2) :=
        Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
          (fun j => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsum
      have hts := (ha.tsum_add hb).symm
      rw [show (fun j : S.ι => if j ∈ F then (t' * Λ) ^ 2 * (S.basis.repr u j) ^ 2
            else (S.basis.repr u j) ^ 2) =
          (fun j : S.ι => (if j ∈ F then (t' * Λ) ^ 2 * (S.basis.repr u j) ^ 2 else 0) +
            (if j ∈ F then 0 else (S.basis.repr u j) ^ 2)) from
          funext fun j => by split_ifs <;> simp]
      rw [← hts, tsum_eq_sum (s := F) (fun j hj => by simp [hj])]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj => by simp [hj]
    have hF_le : ∑ j ∈ F, (S.basis.repr u j) ^ 2 ≤ ‖u‖ ^ 2 := by
      have htot : ∑' j : S.ι, (S.basis.repr u j) ^ 2 = ‖u‖ ^ 2 := by
        rw [← S.basis.repr.norm_map]
        simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (S.basis.repr u)).symm
      rw [← htot]; exact hsum.sum_le_tsum F (fun _ _ => sq_nonneg _)
    have htΛ : t' * Λ * ‖u‖ ≤ ε / 2 := by
      by_cases h0 : Λ = 0
      · simp [h0]; linarith
      · have hΛp : 0 < Λ := lt_of_le_of_ne hΛ_nn (Ne.symm h0)
        have hlt2 : t' < ε / (2 * Λ * (‖u‖ + 1)) := by
          dsimp only [δ] at ht'_lt; rw [ite_eq_right h0] at ht'_lt
          exact lt_of_lt_of_le ht'_lt (min_le_right _ _)
        have h1 : t' * (2 * Λ * (‖u‖ + 1)) < ε := by rwa [lt_div_iff₀ (by positivity)] at hlt2
        nlinarith [norm_nonneg u, ht'_nn]
    have htΛ_sq : (t' * Λ) ^ 2 * ‖u‖ ^ 2 ≤ ε ^ 2 / 4 := by
      have h0 : 0 ≤ t' * Λ * ‖u‖ := mul_nonneg (mul_nonneg ht'_nn hΛ_nn) (norm_nonneg u)
      nlinarith
    have hF_mul : (t' * Λ) ^ 2 * (∑ j ∈ F, (S.basis.repr u j) ^ 2) ≤ (t' * Λ) ^ 2 * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hF_le (sq_nonneg _)
    linarith [hle_tsum, hsplit_rhs, hF_mul, htΛ_sq, htail, sq_pos_of_pos hε]
  nlinarith [norm_nonneg (S.heatOp t' ht'_nn u - u)]

/-! ### Part 3: Curved Hodge heat semigroup and exact eigenspace cancellation -/

/-- Canonical spectrum of the curved Hodge Laplacian `Δ_{g,k}` on `CurvedL2Form g k`. -/
def curvedHodgeSpectrum {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) :
    ComplexSpectrum (curvedSegment g.toRoughMetric k) :=
  buildComplexSpectrum (curvedSegment g.toRoughMetric k) (curvedSegment_compact g k)

/-- Curved Hodge heat semigroup `e^{-t Δ_{g,k}}` for `t ≥ 0`. -/
def curvedHeatOp {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) (t : ℝ) (ht : 0 ≤ t) :
    CurvedL2Form g.toRoughMetric k.1 →L[ℝ] CurvedL2Form g.toRoughMetric k.1 :=
  (curvedHodgeSpectrum g k).heatOp t ht

/-- Finite-dimensional `λ`-eigenspace `E_λ(Δ_{g,k}) ⊆ CurvedL2Form g k`. -/
def curvedHodgeEigenspace {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) (lam : ℝ) :
    Submodule ℝ (CurvedL2Form g.toRoughMetric k.1) :=
  Module.End.eigenspace (HilbertComplexAt.resolvent (curvedSegment g.toRoughMetric k)).toLinearMap
    (1 + lam)⁻¹

theorem curvedHodgeEigenspace_finiteDimensional {n : ℕ} (g : LipschitzMetric n)
    (k : Fin (n + 1)) {lam : ℝ} (hlam : 0 ≤ lam) :
    FiniteDimensional ℝ (curvedHodgeEigenspace g k lam) :=
  ContinuousLinearMap.finite_dimensional_eigenspace
    (HilbertComplexAt.resolvent_isCompact _ (curvedSegment_compact g k))
    (1 + lam)⁻¹ (inv_ne_zero (by linarith))

/-- Membership in `E_λ(Δ_{g,k})` is equivalent to lying in `DomBoth` and satisfying the weak
eigenvalue equation `⟪d u, d v⟫ + ⟪d* u, d* v⟫ = λ ⟪u, v⟫` for all `v ∈ DomBoth`. -/
theorem mem_curvedHodgeEigenspace_iff {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1))
    {lam : ℝ} (hlam : 0 ≤ lam) (u : CurvedL2Form g.toRoughMetric k.1) :
    u ∈ curvedHodgeEigenspace g k lam ↔
      ∃ hu : u ∈ (curvedSegment g.toRoughMetric k).d₁.domain ∧
          u ∈ (curvedSegment g.toRoughMetric k).d₀†.domain,
        ∀ v : (curvedSegment g.toRoughMetric k).DomBoth,
          ⟪(⟨u, hu.1, hu.2⟩ : (curvedSegment g.toRoughMetric k).DomBoth).d₁App, v.d₁App⟫ +
          ⟪(⟨u, hu.1, hu.2⟩ : (curvedSegment g.toRoughMetric k).DomBoth).d₀StarApp,
            v.d₀StarApp⟫ =
          lam * ⟪u, v.val⟫ := by
  have hp : 0 < 1 + lam := by linarith
  let C := curvedSegment g.toRoughMetric k
  constructor
  · intro h
    have hRu : HilbertComplexAt.resolvent C u = (1 + lam)⁻¹ • u :=
      Module.End.mem_eigenspace_iff.mp h
    have hdom : u ∈ C.d₁.domain ∧ u ∈ C.d₀†.domain := by
      have heq : u = (1 + lam) • (HilbertComplexAt.resolventDom C u).val := by
        change u = (1 + lam) • HilbertComplexAt.resolvent C u
        rw [hRu, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
      rw [heq]
      exact ⟨C.d₁.domain.smul_mem _ (HilbertComplexAt.resolventDom C u).mem₁,
        C.d₀†.domain.smul_mem _ (HilbertComplexAt.resolventDom C u).mem₀Star⟩
    refine ⟨hdom, fun v => ?_⟩
    have hi := HilbertComplexAt.resolventDom_inner C u v
    let eu : C.DomBoth := ⟨u, hdom.1, hdom.2⟩
    have hde : HilbertComplexAt.resolventDom C u = (1 + lam)⁻¹ • eu :=
      HilbertComplexAt.DomBoth.ext hRu
    rw [hde, HilbertComplexAt.DomBoth.inner_def] at hi
    simp only [HilbertComplexAt.DomBoth.val_smul, HilbertComplexAt.DomBoth.d₁App_smul,
      HilbertComplexAt.DomBoth.d₀StarApp_smul, inner_smul_left, conj_trivial] at hi
    have := congrArg ((1 + lam) * ·) hi
    simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at this
    linarith
  · rintro ⟨hu, hw⟩
    rw [curvedHodgeEigenspace, Module.End.mem_eigenspace_iff]
    change HilbertComplexAt.resolvent C u = (1 + lam)⁻¹ • u
    let eu : C.DomBoth := ⟨u, hu.1, hu.2⟩
    let w : C.DomBoth := HilbertComplexAt.resolventDom C u - (1 + lam)⁻¹ • eu
    have hw_orth : ∀ v : C.DomBoth,
        ⟪w.val, v.val⟫ + ⟪w.d₁App, v.d₁App⟫ + ⟪w.d₀StarApp, v.d₀StarApp⟫ = 0 := fun v => by
      have hi := HilbertComplexAt.resolventDom_inner C u v
      rw [HilbertComplexAt.DomBoth.inner_def] at hi
      have h1 := hw v
      simp only [w, HilbertComplexAt.DomBoth.val_sub, HilbertComplexAt.DomBoth.d₁App_sub,
        HilbertComplexAt.DomBoth.d₀StarApp_sub, HilbertComplexAt.DomBoth.val_smul,
        HilbertComplexAt.DomBoth.d₁App_smul, HilbertComplexAt.DomBoth.d₀StarApp_smul,
        inner_sub_left, inner_smul_left, conj_trivial]
      have : (1 + lam)⁻¹ * (⟪u, v.val⟫ + (⟪eu.d₁App, v.d₁App⟫ + ⟪eu.d₀StarApp, v.d₀StarApp⟫)) =
          ⟪u, v.val⟫ := by
        rw [h1, show ⟪u, v.val⟫ + lam * ⟪u, v.val⟫ = (1 + lam) * ⟪u, v.val⟫ by ring,
          ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      linarith
    have hw0 := hw_orth w
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hw0
    have hval0 : w.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖w.val‖, sq_nonneg ‖w.d₁App‖, sq_nonneg ‖w.d₀StarApp‖]))
    exact sub_eq_zero.mp hval0

/-- At `λ = 0`, `E_0(Δ_{g,k}) = harmonic`. -/
theorem curvedHodgeEigenspace_zero {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) :
    curvedHodgeEigenspace g k 0 = (curvedSegment g.toRoughMetric k).harmonic := by
  ext u
  rw [mem_curvedHodgeEigenspace_iff g k le_rfl]
  let C := curvedSegment g.toRoughMetric k
  constructor
  · rintro ⟨hu, hw⟩
    let eu : C.DomBoth := ⟨u, hu.1, hu.2⟩
    have h := hw eu
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, zero_mul] at h
    have hd1 : eu.d₁App = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖eu.d₁App‖, sq_nonneg ‖eu.d₀StarApp‖]))
    have hd0 : eu.d₀StarApp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖eu.d₁App‖, sq_nonneg ‖eu.d₀StarApp‖]))
    exact ⟨mem_kerSub_iff.mpr ⟨hu.1, hd1⟩, mem_kerSub_iff.mpr ⟨hu.2, hd0⟩⟩
  · intro hh
    have hu : u ∈ C.d₁.domain ∧ u ∈ C.d₀†.domain :=
      ⟨(mem_kerSub_iff.mp hh.1).1, (mem_kerSub_iff.mp hh.2).1⟩
    refine ⟨hu, fun v => ?_⟩
    let eu : C.DomBoth := ⟨u, hu.1, hu.2⟩
    have hd1 : eu.d₁App = 0 := (mem_kerSub_iff.mp hh.1).2
    have hd0 : eu.d₀StarApp = 0 := (mem_kerSub_iff.mp hh.2).2
    rw [hd1, hd0, inner_zero_left, inner_zero_left, add_zero, zero_mul]

/-- The residual `x - P_K x` is orthogonal to every closed subspace `K`. -/
private theorem sub_orthoProj_mem_orthogonal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [CompleteSpace K] (x : E) :
    x - (K.orthogonalProjectionOnto x).1 ∈ Kᗮ := fun w hw => by
  rw [real_inner_comm, inner_sub_left, ← Submodule.starProjection_apply,
    K.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw, sub_self]

/-- The exterior derivative `d` maps `E_λ(Δ_{g,k})` into `E_λ(Δ_{g,k+1})` for `k < n`,
with `d*_k (d_k u) = λ • P_{(ker d_k)ᗮ} u`. -/
theorem d_maps_curvedHodgeEigenspace {n : ℕ} (g : LipschitzMetric n) (k : ℕ) (hk : k < n)
    {lam : ℝ} (hlam : 0 ≤ lam) {u : CurvedL2Form g.toRoughMetric k}
    (hu : u ∈ curvedHodgeEigenspace g ⟨k, by omega⟩ lam) :
    ∃ (hdom : u ∈ (curvedDOp g.toRoughMetric k).domain),
      let du := curvedDOp g.toRoughMetric k ⟨u, hdom⟩
      ∃ (hds : du ∈ (curvedDOp g.toRoughMetric k)†.domain),
        haveI : CompleteSpace (curvedSegment g.toRoughMetric ⟨k, by omega⟩).ker₁ :=
          (isClosed_kerSub
            (curvedSegment g.toRoughMetric ⟨k, by omega⟩).d₁_closed).completeSpace_coe
        (curvedDOp g.toRoughMetric k)† ⟨du, hds⟩ =
          lam • (u - ((curvedSegment g.toRoughMetric ⟨k, by omega⟩).ker₁
            |>.orthogonalProjectionOnto u).1) ∧
        du ∈ curvedHodgeEigenspace g ⟨k + 1, by omega⟩ lam := by
  let Ck := curvedSegment g.toRoughMetric ⟨k, by omega⟩
  have : CompleteSpace Ck.ker₁ := (isClosed_kerSub Ck.d₁_closed).completeSpace_coe
  obtain ⟨hud, hwu⟩ := (mem_curvedHodgeEigenspace_iff g ⟨k, by omega⟩ hlam u).mp hu
  let du : CurvedL2Form g.toRoughMetric (k + 1) := curvedDOp g.toRoughMetric k ⟨u, hud.1⟩
  let uOrth : CurvedL2Form g.toRoughMetric k := u - (Ck.ker₁.orthogonalProjectionOnto u).1
  have huOrth_o : uOrth ∈ Ck.ker₁ᗮ := sub_orthoProj_mem_orthogonal Ck.ker₁ u
  have hcomp_k1 := (curvedSegment g.toRoughMetric ⟨k + 1, by omega⟩).comp_zero ⟨u, hud.1⟩
  have hdu_d1 : du ∈ (curvedSegment g.toRoughMetric ⟨k + 1, by omega⟩).d₁.domain := hcomp_k1.1
  have hdu_d1_zero : (curvedSegment g.toRoughMetric ⟨k + 1, by omega⟩).d₁ ⟨du, hdu_d1⟩ = 0 :=
    hcomp_k1.2
  have hdu_d0s_eq : ∃ hds : du ∈ (curvedDOp g.toRoughMetric k)†.domain,
      (curvedDOp g.toRoughMetric k)† ⟨du, hds⟩ = lam • uOrth := by
    have hfa : ∀ v : (curvedDOp g.toRoughMetric k).domain,
        ⟪lam • uOrth, v.1⟫ = ⟪du, curvedDOp g.toRoughMetric k v⟫ := fun v => by
      let vKer : CurvedL2Form g.toRoughMetric k := (Ck.ker₁.orthogonalProjectionOnto v.1).1
      let vOrth : CurvedL2Form g.toRoughMetric k := v.1 - vKer
      have hvKer_m : vKer ∈ Ck.ker₁ := (Ck.ker₁.orthogonalProjectionOnto v.1).2
      have hvOrth_o : vOrth ∈ Ck.ker₁ᗮ := sub_orthoProj_mem_orthogonal Ck.ker₁ v.1
      have hvOrth_k0 : vOrth ∈ Ck.ker₀Star := Ck.ker₁_orthogonal_le_ker₀Star hvOrth_o
      have hvOrth_d1 : vOrth ∈ Ck.d₁.domain :=
        Ck.d₁.domain.sub_mem v.2 (mem_kerSub_iff.mp hvKer_m).1
      have hvOrth_d0s : vOrth ∈ Ck.d₀†.domain := (mem_kerSub_iff.mp hvOrth_k0).1
      have hd_eq : (⟨vOrth, hvOrth_d1, hvOrth_d0s⟩ : Ck.DomBoth).d₁App =
          curvedDOp g.toRoughMetric k v := by
        have hsub_elem : (⟨vOrth, hvOrth_d1⟩ : Ck.d₁.domain) =
            ⟨v.1, v.2⟩ - ⟨vKer, (mem_kerSub_iff.mp hvKer_m).1⟩ := Subtype.ext rfl
        have hsub : Ck.d₁ ⟨vOrth, hvOrth_d1⟩ =
            Ck.d₁ ⟨v.1, v.2⟩ - Ck.d₁ ⟨vKer, (mem_kerSub_iff.mp hvKer_m).1⟩ := by
          rw [hsub_elem]; exact Ck.d₁.toFun.map_sub _ _
        rw [(mem_kerSub_iff.mp hvKer_m).2, sub_zero] at hsub
        exact hsub
      have hw := hwu ⟨vOrth, hvOrth_d1, hvOrth_d0s⟩
      have hd0_zero : (⟨vOrth, hvOrth_d1, hvOrth_d0s⟩ : Ck.DomBoth).d₀StarApp = 0 :=
        (mem_kerSub_iff.mp hvOrth_k0).2
      rw [hd0_zero, inner_zero_right, add_zero, hd_eq] at hw
      have hproj_eq : ⟪uOrth, v.1⟫ = ⟪u, vOrth⟫ := by
        have h1 : ⟪uOrth, vKer⟫ = 0 := by rw [real_inner_comm]; exact huOrth_o vKer hvKer_m
        have h2 : ⟪(Ck.ker₁.orthogonalProjectionOnto u).1, vOrth⟫ = 0 :=
          hvOrth_o _ (Ck.ker₁.orthogonalProjectionOnto u).2
        rw [show v.1 = vKer + vOrth by dsimp only [vOrth]; abel, inner_add_right, h1, zero_add]
        dsimp only [uOrth]; rw [inner_sub_left, h2, sub_zero]
      rw [inner_smul_left, conj_trivial, hproj_eq, ← hw]
      rfl
    have hmem : du ∈ (curvedDOp g.toRoughMetric k)†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists du ⟨lam • uOrth, hfa⟩
    refine ⟨hmem, ?_⟩
    exact LinearPMap.adjoint_apply_eq (curvedDOp_dense g.toRoughMetric k) ⟨du, hmem⟩ hfa
  obtain ⟨hds, hds_eq⟩ := hdu_d0s_eq
  refine ⟨hud.1, hds, hds_eq, ?_⟩
  have hds' : du ∈ (curvedSegment g.toRoughMetric ⟨k + 1, by omega⟩).d₀†.domain := hds
  refine (mem_curvedHodgeEigenspace_iff g ⟨k + 1, by omega⟩ hlam du).mpr
    ⟨⟨hdu_d1, hds'⟩, fun v => ?_⟩
  have hd1_zero :
      (⟨du, hdu_d1, hds'⟩ : (curvedSegment g.toRoughMetric ⟨k + 1, by omega⟩).DomBoth).d₁App = 0 :=
    hdu_d1_zero
  rw [hd1_zero, inner_zero_left, zero_add]
  change ⟪(curvedDOp g.toRoughMetric k)† ⟨du, hds⟩,
      (curvedDOp g.toRoughMetric k)† ⟨v.val, v.mem₀Star⟩⟫ = lam * ⟪du, v.val⟫
  rw [hds_eq, inner_smul_left, conj_trivial]
  congr 1
  let vd0 : (curvedDOp g.toRoughMetric k)†.domain := ⟨v.val, v.mem₀Star⟩
  have hdv_o : (curvedDOp g.toRoughMetric k)† vd0 ∈ Ck.ker₁ᗮ := fun z hz => by
    have hfa_z := LinearPMap.adjoint_isFormalAdjoint (curvedDOp_dense g.toRoughMetric k)
      vd0 ⟨z, (mem_kerSub_iff.mp hz).1⟩
    have hz0 : curvedDOp g.toRoughMetric k ⟨z, (mem_kerSub_iff.mp hz).1⟩ = 0 :=
      (mem_kerSub_iff.mp hz).2
    rw [hz0, inner_zero_right] at hfa_z
    rw [real_inner_comm]
    exact hfa_z
  have hdrop : ⟪uOrth, (curvedDOp g.toRoughMetric k)† vd0⟫ =
      ⟪u, (curvedDOp g.toRoughMetric k)† vd0⟫ := by
    dsimp only [uOrth]; rw [inner_sub_left,
      hdv_o _ (Ck.ker₁.orthogonalProjectionOnto u).2, sub_zero]
  rw [hdrop, real_inner_comm,
    LinearPMap.adjoint_isFormalAdjoint (curvedDOp_dense g.toRoughMetric k) vd0
      ⟨u, hud.1⟩, real_inner_comm]

/-- The codifferential `d*_k` maps `E_λ(Δ_{g,k+1})` into `E_λ(Δ_{g,k})` for `k < n`,
with `d_k (d*_k w) = λ • P_{(ker d*_k)ᗮ} w`. -/
theorem dStar_maps_curvedHodgeEigenspace {n : ℕ} (g : LipschitzMetric n) (k : ℕ) (hk : k < n)
    {lam : ℝ} (hlam : 0 ≤ lam) {w : CurvedL2Form g.toRoughMetric (k + 1)}
    (hw : w ∈ curvedHodgeEigenspace g ⟨k + 1, by omega⟩ lam) :
    ∃ (hds : w ∈ (curvedDOp g.toRoughMetric k)†.domain),
      let dsw := (curvedDOp g.toRoughMetric k)† ⟨w, hds⟩
      ∃ (hd : dsw ∈ (curvedDOp g.toRoughMetric k).domain),
        haveI : CompleteSpace (curvedSegment g.toRoughMetric ⟨k + 1, by omega⟩).ker₀Star :=
          (isClosed_kerSub (LinearPMap.adjoint_isClosed
            (curvedSegment g.toRoughMetric ⟨k + 1, by omega⟩).d₀_dense)).completeSpace_coe
        curvedDOp g.toRoughMetric k ⟨dsw, hd⟩ =
          lam • (w - ((curvedSegment g.toRoughMetric ⟨k + 1, by omega⟩).ker₀Star
            |>.orthogonalProjectionOnto w).1) ∧
        dsw ∈ curvedHodgeEigenspace g ⟨k, by omega⟩ lam := by
  let Ck1 := curvedSegment g.toRoughMetric ⟨k + 1, by omega⟩
  have : CompleteSpace Ck1.ker₀Star :=
    (isClosed_kerSub (LinearPMap.adjoint_isClosed Ck1.d₀_dense)).completeSpace_coe
  obtain ⟨hwd, hww⟩ := (mem_curvedHodgeEigenspace_iff g ⟨k + 1, by omega⟩ hlam w).mp hw
  let dsw : CurvedL2Form g.toRoughMetric k := (curvedDOp g.toRoughMetric k)† ⟨w, hwd.2⟩
  let wOrth : CurvedL2Form g.toRoughMetric (k + 1) :=
    w - (Ck1.ker₀Star.orthogonalProjectionOnto w).1
  have hwOrth_o : wOrth ∈ Ck1.ker₀Starᗮ := sub_orthoProj_mem_orthogonal Ck1.ker₀Star w
  have hm := (curvedSegment g.toRoughMetric ⟨k, by omega⟩).im₁Star_le_ker₀Star
    (mem_rangeSub_iff.mpr ⟨⟨w, hwd.2⟩, rfl⟩)
  have hdsw_d0s_mem : dsw ∈ (curvedSegment g.toRoughMetric ⟨k, by omega⟩).d₀†.domain :=
    (mem_kerSub_iff.mp hm).1
  have hdsw_d0s_zero :
      (curvedSegment g.toRoughMetric ⟨k, by omega⟩).d₀† ⟨dsw, hdsw_d0s_mem⟩ = 0 :=
    (mem_kerSub_iff.mp hm).2
  have hfa : ∀ v : (curvedDOp g.toRoughMetric k)†.domain,
      ⟪lam • wOrth, v.1⟫ = ⟪dsw, (curvedDOp g.toRoughMetric k)† v⟫ := fun v => by
    let vKer : CurvedL2Form g.toRoughMetric (k + 1) := (Ck1.ker₀Star.orthogonalProjectionOnto v.1).1
    let vOrth : CurvedL2Form g.toRoughMetric (k + 1) := v.1 - vKer
    have hvKer_m : vKer ∈ Ck1.ker₀Star := (Ck1.ker₀Star.orthogonalProjectionOnto v.1).2
    have hvOrth_o : vOrth ∈ Ck1.ker₀Starᗮ := sub_orthoProj_mem_orthogonal Ck1.ker₀Star v.1
    have hvOrth_k1 : vOrth ∈ Ck1.ker₁ := Ck1.ker₀Star_orthogonal_le_ker₁ hvOrth_o
    have hvOrth_d0 : vOrth ∈ Ck1.d₀†.domain :=
      Ck1.d₀†.domain.sub_mem v.2 (mem_kerSub_iff.mp hvKer_m).1
    have hvOrth_d1 : vOrth ∈ Ck1.d₁.domain := (mem_kerSub_iff.mp hvOrth_k1).1
    have hds_eq : (⟨vOrth, hvOrth_d1, hvOrth_d0⟩ : Ck1.DomBoth).d₀StarApp =
        (curvedDOp g.toRoughMetric k)† v := by
      have hsub_elem : (⟨vOrth, hvOrth_d0⟩ : Ck1.d₀†.domain) =
          ⟨v.1, v.2⟩ - ⟨vKer, (mem_kerSub_iff.mp hvKer_m).1⟩ := Subtype.ext rfl
      have hsub : Ck1.d₀† ⟨vOrth, hvOrth_d0⟩ =
          Ck1.d₀† ⟨v.1, v.2⟩ - Ck1.d₀† ⟨vKer, (mem_kerSub_iff.mp hvKer_m).1⟩ := by
        rw [hsub_elem]; exact Ck1.d₀†.toFun.map_sub _ _
      rw [(mem_kerSub_iff.mp hvKer_m).2, sub_zero] at hsub
      exact hsub
    have hww' := hww ⟨vOrth, hvOrth_d1, hvOrth_d0⟩
    have hd1_zero : (⟨vOrth, hvOrth_d1, hvOrth_d0⟩ : Ck1.DomBoth).d₁App = 0 :=
      (mem_kerSub_iff.mp hvOrth_k1).2
    rw [hd1_zero, inner_zero_right, zero_add, hds_eq] at hww'
    have hproj : ⟪wOrth, v.1⟫ = ⟪w, vOrth⟫ := by
      have h1 : ⟪wOrth, vKer⟫ = 0 := by rw [real_inner_comm]; exact hwOrth_o vKer hvKer_m
      have h2 : ⟪(Ck1.ker₀Star.orthogonalProjectionOnto w).1, vOrth⟫ = 0 :=
        hvOrth_o _ (Ck1.ker₀Star.orthogonalProjectionOnto w).2
      rw [show v.1 = vKer + vOrth by dsimp only [vOrth]; abel, inner_add_right, h1, zero_add]
      dsimp only [wOrth]; rw [inner_sub_left, h2, sub_zero]
    rw [inner_smul_left, conj_trivial, hproj, ← hww']
    rfl
  -- Since d_k is closed and densely defined, (d_k†)† = d_k.
  have hd_mem : dsw ∈ (curvedDOp g.toRoughMetric k).domain := by
    have hcl := adjoint_adjoint_eq (curvedDOp_dense g.toRoughMetric k)
      (curvedDOp_isClosed g.toRoughMetric k)
    have hm : dsw ∈ ((curvedDOp g.toRoughMetric k)†)†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists dsw ⟨lam • wOrth, hfa⟩
    rwa [hcl] at hm
  have hd_eq : curvedDOp g.toRoughMetric k ⟨dsw, hd_mem⟩ = lam • wOrth := by
    have hcl := adjoint_adjoint_eq (curvedDOp_dense g.toRoughMetric k)
      (curvedDOp_isClosed g.toRoughMetric k)
    have hm : dsw ∈ ((curvedDOp g.toRoughMetric k)†)†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists dsw ⟨lam • wOrth, hfa⟩
    have h2 : ((curvedDOp g.toRoughMetric k)†)† ⟨dsw, hm⟩ = lam • wOrth :=
      LinearPMap.adjoint_apply_eq (adjoint_dense (curvedDOp_dense g.toRoughMetric k)
        (curvedDOp_isClosed g.toRoughMetric k)) ⟨dsw, hm⟩ hfa
    have heq_app : ((curvedDOp g.toRoughMetric k)†)† ⟨dsw, hm⟩ =
        curvedDOp g.toRoughMetric k ⟨dsw, hd_mem⟩ := by
      have h : ∀ (A B : CurvedL2Form g.toRoughMetric k →ₗ.[ℝ]
            CurvedL2Form g.toRoughMetric (k + 1))
          (_ : A = B) (hxA : dsw ∈ A.domain) (hxB : dsw ∈ B.domain),
          A ⟨dsw, hxA⟩ = B ⟨dsw, hxB⟩ := by
        rintro A _ rfl hxA hxB; rfl
      exact h _ _ hcl hm hd_mem
    rw [← heq_app, h2]
  refine ⟨hwd.2, hd_mem, hd_eq, ?_⟩
  have hd_mem' : dsw ∈ (curvedSegment g.toRoughMetric ⟨k, by omega⟩).d₁.domain := hd_mem
  refine (mem_curvedHodgeEigenspace_iff g ⟨k, by omega⟩ hlam dsw).mpr
    ⟨⟨hd_mem', hdsw_d0s_mem⟩, fun v => ?_⟩
  have hd0_zero :
      ((⟨dsw, hd_mem', hdsw_d0s_mem⟩ :
          (curvedSegment g.toRoughMetric ⟨k, by omega⟩).DomBoth).d₀StarApp) = 0 :=
    hdsw_d0s_zero
  rw [hd0_zero, inner_zero_left, add_zero]
  change ⟪curvedDOp g.toRoughMetric k ⟨dsw, hd_mem⟩, curvedDOp g.toRoughMetric k ⟨v.val, v.mem₁⟩⟫ =
    lam * ⟪dsw, v.val⟫
  rw [hd_eq, inner_smul_left, conj_trivial]
  congr 1
  let vd1 : (curvedDOp g.toRoughMetric k).domain := ⟨v.val, v.mem₁⟩
  have hdv_o : curvedDOp g.toRoughMetric k vd1 ∈ Ck1.ker₀Starᗮ := fun z hz => by
    have hfa_z := LinearPMap.adjoint_isFormalAdjoint (curvedDOp_dense g.toRoughMetric k)
      ⟨z, (mem_kerSub_iff.mp hz).1⟩ vd1
    have hz0 : (curvedDOp g.toRoughMetric k)† ⟨z, (mem_kerSub_iff.mp hz).1⟩ = 0 :=
      (mem_kerSub_iff.mp hz).2
    rw [hz0, inner_zero_left] at hfa_z
    exact hfa_z.symm
  have hdrop : ⟪wOrth, curvedDOp g.toRoughMetric k vd1⟫ =
      ⟪w, curvedDOp g.toRoughMetric k vd1⟫ := by
    dsimp only [wOrth]
    rw [inner_sub_left,
      hdv_o _ (Ck1.ker₀Star.orthogonalProjectionOnto w).2, sub_zero]
  rw [hdrop,
    ← LinearPMap.adjoint_isFormalAdjoint (curvedDOp_dense g.toRoughMetric k)
      ⟨w, hwd.2⟩ vd1]

/-- Differential `d_k : E_λ(Δ_{g,k}) →ₗ[ℝ] E_λ(Δ_{g,k+1})` on a curved Hodge eigenspace. -/
private def hodgeEigD {n : ℕ} (g : LipschitzMetric n) (k : ℕ) (hk : k < n)
    {lam : ℝ} (hlam : 0 < lam) :
    curvedHodgeEigenspace g ⟨k, by omega⟩ lam →ₗ[ℝ]
      curvedHodgeEigenspace g ⟨k + 1, by omega⟩ lam where
  toFun u :=
    let h := d_maps_curvedHodgeEigenspace g k hk hlam.le u.2
    ⟨curvedDOp g.toRoughMetric k ⟨u.1, h.choose⟩, h.choose_spec.choose_spec.2⟩
  map_add' u v := Subtype.ext (by
    have hu := (d_maps_curvedHodgeEigenspace g k hk hlam.le u.2).choose
    have hv := (d_maps_curvedHodgeEigenspace g k hk hlam.le v.2).choose
    exact LinearMap.map_add (curvedDOp g.toRoughMetric k).toFun ⟨u.1, hu⟩ ⟨v.1, hv⟩)
  map_smul' r u := Subtype.ext (by
    have hu := (d_maps_curvedHodgeEigenspace g k hk hlam.le u.2).choose
    exact LinearMap.map_smul (curvedDOp g.toRoughMetric k).toFun r ⟨u.1, hu⟩)

/-- For `λ > 0` and closed `u ∈ E_λ(Δ_{g,k'+1})`, its `ker d*`-projection vanishes. -/
private theorem hodgeEig_ker0Star_proj_eq_zero {n : ℕ} (g : LipschitzMetric n)
    (k' : ℕ) (hk' : k' < n) {lam : ℝ} (hlam : 0 < lam)
    {u : CurvedL2Form g.toRoughMetric (k' + 1)}
    (hu : u ∈ curvedHodgeEigenspace g ⟨k' + 1, by omega⟩ lam)
    (hclosed : u ∈ (curvedSegment g.toRoughMetric ⟨k' + 1, by omega⟩).ker₁) :
    haveI : CompleteSpace (curvedSegment g.toRoughMetric ⟨k' + 1, by omega⟩).ker₀Star :=
      (isClosed_kerSub (LinearPMap.adjoint_isClosed
        (curvedSegment g.toRoughMetric ⟨k' + 1, by omega⟩).d₀_dense)).completeSpace_coe
    ((curvedSegment g.toRoughMetric ⟨k' + 1, by omega⟩).ker₀Star
      |>.orthogonalProjectionOnto u).1 = 0 := by
  let Ck := curvedSegment g.toRoughMetric ⟨k' + 1, by omega⟩
  have : CompleteSpace Ck.ker₀Star :=
    (isClosed_kerSub (LinearPMap.adjoint_isClosed Ck.d₀_dense)).completeSpace_coe
  let uK0 : CurvedL2Form g.toRoughMetric (k' + 1) := (Ck.ker₀Star.orthogonalProjectionOnto u).1
  have huK0_k0 : uK0 ∈ Ck.ker₀Star := (Ck.ker₀Star.orthogonalProjectionOnto u).2
  have huO_o : u - uK0 ∈ Ck.ker₀Starᗮ := sub_orthoProj_mem_orthogonal Ck.ker₀Star u
  have huO_k1 : u - uK0 ∈ Ck.ker₁ := Ck.ker₀Star_orthogonal_le_ker₁ huO_o
  have huK0_k1 : uK0 ∈ Ck.ker₁ := by
    have hsub := Ck.ker₁.sub_mem hclosed huO_k1
    rwa [sub_sub_cancel] at hsub
  obtain ⟨_, hwu⟩ := (mem_curvedHodgeEigenspace_iff g ⟨k' + 1, by omega⟩ hlam.le u).mp hu
  let v : Ck.DomBoth := ⟨uK0, (mem_kerSub_iff.mp huK0_k1).1, (mem_kerSub_iff.mp huK0_k0).1⟩
  have hw := hwu v
  have hd1v : v.d₁App = 0 := (mem_kerSub_iff.mp huK0_k1).2
  have hd0v : v.d₀StarApp = 0 := (mem_kerSub_iff.mp huK0_k0).2
  rw [hd1v, hd0v, inner_zero_right, inner_zero_right, add_zero] at hw
  have h0 : ⟪u, uK0⟫ = 0 := (mul_eq_zero.mp hw.symm).resolve_left hlam.ne'
  have hp := Ck.ker₀Star.inner_starProjection_left_eq_right u uK0
  rw [Submodule.starProjection_eq_self_iff.mpr huK0_k0, Submodule.starProjection_apply,
    h0, real_inner_self_eq_norm_sq] at hp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)

/-- Alternating telescoping sum identity for `∑_{k=0}^m (-1)^k (rk k + rk (k+1))`. -/
private theorem alternating_telescoping {n : ℕ} (rk : Fin (n + 2) → ℕ) (m : ℕ) (hm : m ≤ n) :
    ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) *
      ((rk ⟨k.1, by omega⟩ : ℤ) + (rk ⟨k.1 + 1, by omega⟩ : ℤ)) =
    (rk ⟨0, by omega⟩ : ℤ) + (-1 : ℤ) ^ m * (rk ⟨m + 1, by omega⟩ : ℤ) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    ring

private theorem curvedL2Form_top_succ_eq_zero {n : ℕ} (g : RoughMetric n)
    (ω : CurvedL2Form g (n + 1)) : ω = 0 := by
  apply CurvedL2Form.ext; apply WithLp.ofLp_injective 2; funext I
  have hcard : I.val.card ≤ n := by simpa using Finset.card_le_univ I.val
  have hprop : I.val.card = n + 1 := I.prop
  exact absurd (hprop.symm.trans_le hcard) (by omega)

private theorem ker_hodgeEigD_zero {n : ℕ} (g : LipschitzMetric n) (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam) :
    LinearMap.ker (hodgeEigD g 0 hn hlam) = ⊥ := by
  ext u; simp only [Submodule.mem_bot, LinearMap.mem_ker]
  refine ⟨fun hdu => ?_, fun h0 => by subst h0; exact map_zero _⟩
  have h0 : curvedDOp g.toRoughMetric 0
      ⟨u.1, (d_maps_curvedHodgeEigenspace g 0 hn hlam.le u.2).choose⟩ = 0 :=
    congrArg Subtype.val hdu
  obtain ⟨hu_dom, hwu⟩ := (mem_curvedHodgeEigenspace_iff g ⟨0, by omega⟩ hlam.le u.1).mp u.2
  let eu : (curvedSegment g.toRoughMetric ⟨0, by omega⟩).DomBoth := ⟨u.1, hu_dom.1, hu_dom.2⟩
  have hw := hwu eu
  have hd0 : eu.d₀StarApp = 0 := by
    change _ = (0 : BotgeAnalysis2Lean.Flat.FlatZeroSpace)
    exact Subsingleton.elim _ _
  have hd1 : eu.d₁App = 0 := h0
  rw [hd1, hd0, inner_zero_left, inner_zero_left, add_zero,
    real_inner_self_eq_norm_sq] at hw
  exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hw.symm).resolve_left hlam.ne')))

private theorem ker_hodgeEigD_succ {n : ℕ} (g : LipschitzMetric n) (k' : ℕ) (hk' : k' + 1 < n)
    {lam : ℝ} (hlam : 0 < lam) :
    LinearMap.ker (hodgeEigD g (k' + 1) hk' hlam) =
      LinearMap.range (hodgeEigD g k' (Nat.lt_of_succ_lt hk') hlam) := by
  ext u; constructor
  · intro hker
    have hdu0 : curvedDOp g.toRoughMetric (k' + 1)
        ⟨u.1, (d_maps_curvedHodgeEigenspace g (k' + 1) hk' hlam.le u.2).choose⟩ = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hker)
    have hcl : u.1 ∈ (curvedSegment g.toRoughMetric ⟨k' + 1, Nat.lt_succ_of_lt hk'⟩).ker₁ :=
      mem_kerSub_iff.mpr
        ⟨(d_maps_curvedHodgeEigenspace g (k' + 1) hk' hlam.le u.2).choose, hdu0⟩
    obtain ⟨hds, hd, hd_eq, hmem⟩ :=
      dStar_maps_curvedHodgeEigenspace g k' (Nat.lt_of_succ_lt hk') hlam.le u.2
    have hproj0 := hodgeEig_ker0Star_proj_eq_zero g k' (Nat.lt_of_succ_lt hk') hlam u.2 hcl
    rw [hproj0, sub_zero] at hd_eq
    refine ⟨⟨lam⁻¹ • (curvedDOp g.toRoughMetric k')† ⟨u.1, hds⟩,
      Submodule.smul_mem _ _ hmem⟩, Subtype.ext ?_⟩
    have hsmul_elem :
        (⟨lam⁻¹ • (curvedDOp g.toRoughMetric k')† ⟨u.1, hds⟩,
          (d_maps_curvedHodgeEigenspace g k' (Nat.lt_of_succ_lt hk') hlam.le
            (Submodule.smul_mem _ _ hmem)).choose⟩ : (curvedDOp g.toRoughMetric k').domain) =
        lam⁻¹ • ⟨(curvedDOp g.toRoughMetric k')† ⟨u.1, hds⟩, hd⟩ := Subtype.ext rfl
    change (curvedDOp g.toRoughMetric k').toFun ⟨lam⁻¹ • _, _⟩ = u.1
    rw [hsmul_elem, (curvedDOp g.toRoughMetric k').toFun.map_smul]
    change lam⁻¹ • curvedDOp g.toRoughMetric k' ⟨(curvedDOp g.toRoughMetric k')† ⟨u.1, hds⟩, hd⟩
      = u.1
    rw [hd_eq, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  · rintro ⟨w, rfl⟩
    apply LinearMap.mem_ker.mpr; apply Subtype.ext
    have hw_m := (d_maps_curvedHodgeEigenspace g k' (Nat.lt_of_succ_lt hk') hlam.le w.2).choose
    exact ((curvedSegment g.toRoughMetric ⟨k' + 1, Nat.lt_succ_of_lt hk'⟩).comp_zero ⟨w.1, hw_m⟩).2

private theorem range_hodgeEigD_last {n : ℕ} (g : LipschitzMetric n) (k' : ℕ) (hk' : k' + 1 = n)
    {lam : ℝ} (hlam : 0 < lam) :
    LinearMap.range (hodgeEigD g k' (by omega) hlam) = ⊤ := by
  ext u; simp only [Submodule.mem_top, iff_true]
  obtain ⟨hu_dom, _⟩ :=
    (mem_curvedHodgeEigenspace_iff g ⟨k' + 1, hk'.symm ▸ Nat.lt_succ_self n⟩ hlam.le u.1).mp u.2
  have hcl : u.1 ∈ (curvedSegment g.toRoughMetric ⟨k' + 1, hk'.symm ▸ Nat.lt_succ_self n⟩).ker₁ :=
    mem_kerSub_iff.mpr ⟨hu_dom.1, by subst hk'; exact curvedL2Form_top_succ_eq_zero _ _⟩
  obtain ⟨hds, hd, hd_eq, hmem⟩ :=
    dStar_maps_curvedHodgeEigenspace g k' (hk' ▸ Nat.lt_succ_self k') hlam.le u.2
  have hproj0 := hodgeEig_ker0Star_proj_eq_zero g k'
    (hk' ▸ Nat.lt_succ_self k') hlam u.2 hcl
  rw [hproj0, sub_zero] at hd_eq
  refine ⟨⟨lam⁻¹ • (curvedDOp g.toRoughMetric k')† ⟨u.1, hds⟩,
    Submodule.smul_mem _ _ hmem⟩, Subtype.ext ?_⟩
  have hsmul_elem :
      (⟨lam⁻¹ • (curvedDOp g.toRoughMetric k')† ⟨u.1, hds⟩,
        (d_maps_curvedHodgeEigenspace g k' (by omega) hlam.le
          (Submodule.smul_mem _ _ hmem)).choose⟩ : (curvedDOp g.toRoughMetric k').domain) =
      lam⁻¹ • ⟨(curvedDOp g.toRoughMetric k')† ⟨u.1, hds⟩, hd⟩ := Subtype.ext rfl
  change (curvedDOp g.toRoughMetric k').toFun ⟨lam⁻¹ • _, _⟩ = u.1
  rw [hsmul_elem, (curvedDOp g.toRoughMetric k').toFun.map_smul]
  change lam⁻¹ • curvedDOp g.toRoughMetric k' ⟨(curvedDOp g.toRoughMetric k')† ⟨u.1, hds⟩, hd⟩
    = u.1
  rw [hd_eq, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- Exact finite-dimensional cochain Euler cancellation: for every `λ > 0`,
`∑ k : Fin (n + 1), (-1)^k · dim E_λ(Δ_{g,k}) = 0`. -/
theorem euler_hodgeEigenspace_eq_zero {n : ℕ} (g : LipschitzMetric n) {lam : ℝ} (hlam : 0 < lam) :
    ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (k : ℕ) * (Module.finrank ℝ (curvedHodgeEigenspace g k lam) : ℤ) = 0 := by
  have : ∀ k : Fin (n + 1), FiniteDimensional ℝ (curvedHodgeEigenspace g k lam) :=
    fun k => curvedHodgeEigenspace_finiteDimensional g k hlam.le
  let rk : ℕ → ℕ := fun k =>
    if h : k < n then Module.finrank ℝ (LinearMap.range (hodgeEigD g k h hlam)) else 0
  let rk' : Fin (n + 2) → ℕ := fun k =>
    match k.1 with
    | 0 => 0
    | k' + 1 => rk k'
  have hdim_eq : ∀ k : Fin (n + 1),
      Module.finrank ℝ (curvedHodgeEigenspace g k lam) =
        rk' ⟨k.1, by omega⟩ + rk' ⟨k.1 + 1, by omega⟩ := fun ⟨kv, hkv⟩ => by
    by_cases hkn : kv < n
    · have hrn := LinearMap.finrank_range_add_finrank_ker (hodgeEigD g kv hkn hlam)
      have hrk_succ : rk' ⟨kv + 1, by omega⟩ =
          Module.finrank ℝ (LinearMap.range (hodgeEigD g kv hkn hlam)) := by
        simp only [rk', rk, dite_eq_left hkn]
      have hker_eq : Module.finrank ℝ (LinearMap.ker (hodgeEigD g kv hkn hlam)) =
          rk' ⟨kv, by omega⟩ := by
        cases kv with
        | zero =>
          rw [ker_hodgeEigD_zero g hkn hlam, finrank_bot]
        | succ k' =>
          have hk' : k' < n := Nat.lt_of_succ_lt hkn
          rw [ker_hodgeEigD_succ g k' hkn hlam]
          simp only [rk', rk, dite_eq_left hk']
      rw [← hrn, hrk_succ, hker_eq, add_comm]
    · have hrk_succ : rk' ⟨kv + 1, by omega⟩ = 0 := by
        simp only [rk', rk, dite_eq_right hkn]
      rw [hrk_succ, add_zero]
      cases kv with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0
        simp only [rk']
        have : Subsingleton (curvedHodgeEigenspace g ⟨0, hkv⟩ lam) := ⟨fun a b => Subtype.ext (by
          have hz : ∀ x : curvedHodgeEigenspace g ⟨0, hkv⟩ lam, x.1 = 0 := fun x => by
            obtain ⟨hx_dom, hwx⟩ :=
              (mem_curvedHodgeEigenspace_iff g ⟨0, hkv⟩ hlam.le x.1).mp x.2
            let ex : (curvedSegment g.toRoughMetric ⟨0, hkv⟩).DomBoth := ⟨x.1, hx_dom.1, hx_dom.2⟩
            have h := hwx ex
            have hd1 : ex.d₁App = 0 := curvedL2Form_top_succ_eq_zero _ _
            have hd0 : ex.d₀StarApp = 0 := by
              change _ = (0 : BotgeAnalysis2Lean.Flat.FlatZeroSpace)
              exact Subsingleton.elim _ _
            rw [hd1, hd0, inner_zero_left, inner_zero_left, add_zero,
              real_inner_self_eq_norm_sq] at h
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp
              ((mul_eq_zero.mp h.symm).resolve_left hlam.ne'))
          rw [hz a, hz b])⟩
        exact Module.finrank_zero_of_subsingleton
      | succ k' =>
        have hk' : k' < n := by omega
        simp only [rk', rk, dite_eq_left hk']
        rw [range_hodgeEigD_last g k' (by omega) hlam, finrank_top]
  have hsum := alternating_telescoping rk' n le_rfl
  have hr0 : rk' ⟨0, by omega⟩ = 0 := rfl
  have hrn1 : rk' ⟨n + 1, by omega⟩ = 0 := by
    simp only [rk', rk, dite_eq_right (Nat.lt_irrefl n)]
  rw [hr0, hrn1] at hsum
  simp only [Nat.cast_zero, mul_zero, add_zero] at hsum
  convert hsum using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hdim_eq k, Nat.cast_add]

end BotgeAnalysis2Lean.Frontiers
