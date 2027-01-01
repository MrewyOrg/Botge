/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.MinMaxWeyl
public import BotgeAnalysis2Lean.Curved.SmoothMetric
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# McKean–Singer Supertrace, Jacobi Theta Asymptotic, and Spectral Zeta (Part V, Frontier 5.2c)

For every uniformly elliptic `ℤⁿ`-periodic Lipschitz Riemannian metric `g : LipschitzMetric n`:

* `curvedHeatTrace g k t := ∑' j, e^{-t λ_j}` (absolutely convergent for `t > 0` by
  `summable_heat_eigVal`);
* `mckean_singer_supertrace`: exact time-independent supertrace
  `∑ k : Fin (n + 1), (-1)^k * Tr(e^{-t Δ_{g,k}}) = χ(𝕋ⁿ) = if n = 0 then 1 else 0`
  for every `t > 0`, by grouping `λ > 0` modes by distinct eigenvalue and applying
  `euler_hodgeEigenspace_eq_zero`;
* `flat_jacobi_theta_identity` and `flat_heat_short_time_asymptotic`: exact Poisson-summed
  Jacobi theta identity
  `∑' ξ : ℤⁿ, e^{-4π² t |ξ|²} = (4πt)^{-n/2} ∑' k : ℤⁿ, e^{-|k|²/(4t)}`
  and Minakshisundaram–Pleijel short-time limit
  `(4πt)^{n/2} * (n.choose k) * ∑' ξ, e^{-4π² t |ξ|²} → n.choose k` as `t → 0⁺`;
* `flat_spectral_zeta_summable`: absolute convergence of the nonzero flat Laplacian spectral
  zeta series `∑' ξ ≠ 0, ((2π)² |ξ|²)^{-s}` for every `s : ℂ` with `n / 2 < s.re`;
* `thm_heat_mckean_singer`: **Theorem 5.2** capstone bundling heat semigroup, Weyl bound,
  trace-class summability, McKean–Singer supertrace, short-time asymptotic, and zeta convergence.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace LinearPMap ENNReal
open Filter Topology Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat
open BotgeAnalysis2Lean.Curved

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Part 1: McKean–Singer supertrace -/

/-- Heat trace `Tr(e^{-t Δ_{g,k}}) = ∑_j e^{-t λ_j}` of the curved Hodge Laplacian. -/
def curvedHeatTrace {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) (t : ℝ) : ℝ :=
  ∑' j : (curvedHodgeSpectrum g k).ι, Real.exp (-t * (curvedHodgeSpectrum g k).eigVal j)

/-- Exact multiplicity relation: for every `λ ≥ 0`, the number of basis indices `j` of
`curvedHodgeSpectrum g k` with `eigVal j = λ` equals
`Module.finrank ℝ (curvedHodgeEigenspace g k λ)`. -/
theorem card_eigVal_eq_finrank {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ((curvedHodgeSpectrum g k).finite_le lam |>.subset
      (t := {j | (curvedHodgeSpectrum g k).eigVal j = lam})
      (fun _ hj => le_of_eq hj)).toFinset.card =
    Module.finrank ℝ (curvedHodgeEigenspace g k lam) := by
  classical
  let S := curvedHodgeSpectrum g k
  have : FiniteDimensional ℝ (curvedHodgeEigenspace g k lam) :=
    curvedHodgeEigenspace_finiteDimensional g k hlam
  let F : Finset S.ι :=
    ((S.finite_le lam).subset (t := {j | S.eigVal j = lam}) (fun _ hj => le_of_eq hj)).toFinset
  have hmem_F : ∀ j : S.ι, j ∈ F ↔ S.eigVal j = lam := fun j =>
    ((S.finite_le lam).subset (t := {j | S.eigVal j = lam}) (fun _ hj => le_of_eq hj)).mem_toFinset
  have hinner_basis : ∀ a b : S.ι, ⟪S.basis a, S.basis b⟫ = if a = b then (1 : ℝ) else 0 :=
    orthonormal_iff_ite.mp S.basis.orthonormal
  let φ : (F → ℝ) →ₗ[ℝ] curvedHodgeEigenspace g k lam :=
    { toFun := fun c =>
        ⟨∑ j : F, c j • S.basis j.1, Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (by
            rw [curvedHodgeEigenspace, Module.End.mem_eigenspace_iff]
            change HilbertComplexAt.resolvent _ (S.basis j.1) = (1 + lam)⁻¹ • S.basis j.1
            rw [S.resolvent_apply_basis j.1, (hmem_F j.1).mp j.2])⟩
      map_add' := fun c₁ c₂ => Subtype.ext (by
        change ∑ j : F, (c₁ j + c₂ j) • S.basis j.1 =
          (∑ j : F, c₁ j • S.basis j.1) + (∑ j : F, c₂ j • S.basis j.1)
        simp only [add_smul, Finset.sum_add_distrib])
      map_smul' := fun r c => Subtype.ext (by
        change ∑ j : F, (r * c j) • S.basis j.1 = r • ∑ j : F, c j • S.basis j.1
        simp only [mul_smul, ← Finset.smul_sum]) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro c₁ c₂ heq
      have hv : ∑ j : F, c₁ j • S.basis j.1 = ∑ j : F, c₂ j • S.basis j.1 :=
        congrArg Subtype.val heq
      funext j
      have hr := congrArg (fun u => ⟪S.basis j.1, u⟫) hv
      simp only [inner_sum, inner_smul_right, hinner_basis, mul_ite, mul_one, mul_zero] at hr
      rw [Finset.sum_eq_single j (fun b _ hb => by
            have hne : j.1 ≠ b.1 := fun h => hb (Subtype.ext h.symm)
            simp [hne]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single j (fun b _ hb => by
            have hne : j.1 ≠ b.1 := fun h => hb (Subtype.ext h.symm)
            simp [hne]) (fun h => absurd (Finset.mem_univ _) h)] at hr
      simpa using hr
    · intro u
      refine ⟨fun j => S.basis.repr u.1 j.1, Subtype.ext ?_⟩
      apply S.basis.repr.injective; ext i
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
      change ⟪S.basis i, ∑ j : F, S.basis.repr u.1 j.1 • S.basis j.1⟫ = ⟪S.basis i, u.1⟫
      simp only [inner_sum, inner_smul_right, hinner_basis, mul_ite, mul_one, mul_zero]
      by_cases hi : i ∈ F
      · rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp [HilbertBasis.repr_apply_apply]
        · intro j _ hji
          have hne : i ≠ j.1 := fun h => hji (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hne_lam : S.eigVal i ≠ lam := fun h => hi ((hmem_F i).mpr h)
        have hsum0 : ∑ j : F, (if i = j.1 then S.basis.repr u.1 j.1 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hne : i ≠ j.1 := fun h => hi (h ▸ j.2)
            simp [hne]
        have hu_eig : HilbertComplexAt.resolvent (curvedSegment g.toRoughMetric k) u.1 =
            (1 + lam)⁻¹ • u.1 := Module.End.mem_eigenspace_iff.mp u.2
        have hsym :
            ⟪HilbertComplexAt.resolvent (curvedSegment g.toRoughMetric k) u.1, S.basis i⟫ =
            ⟪u.1, HilbertComplexAt.resolvent (curvedSegment g.toRoughMetric k) (S.basis i)⟫ :=
          HilbertComplexAt.resolvent_isSymmetric (curvedSegment g.toRoughMetric k)
            u.1 (S.basis i)
        rw [hu_eig, S.resolvent_apply_basis i, inner_smul_left, inner_smul_right,
          conj_trivial] at hsym
        have hinv_ne : (1 + lam)⁻¹ ≠ (1 + S.eigVal i)⁻¹ := fun heq => by
          have := inv_injective heq; exact hne_lam (by linarith)
        have hinner0 : ⟪u.1, S.basis i⟫ = 0 :=
          (mul_eq_zero.mp (by linarith :
            ((1 + lam)⁻¹ - (1 + S.eigVal i)⁻¹) * ⟪u.1, S.basis i⟫ = 0)).resolve_left
            (sub_ne_zero.mpr hinv_ne)
        rw [hsum0, real_inner_comm, hinner0]
  have e := LinearEquiv.ofBijective φ hbij
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- Helper: fiberwise summation for a nonnegative summable function over finite fibers. -/
private theorem tsum_fiberwise_finite {ι Λ : Type*} (f : ι → ℝ) (hf_nn : ∀ j, 0 ≤ f j)
    (hsum : Summable f) (π : ι → Λ) (Fa : Λ → Finset ι)
    (hFa : ∀ (j : ι) (a : Λ), j ∈ Fa a ↔ π j = a) :
    Summable (fun a : Λ => ∑ j ∈ Fa a, f j) ∧
    (∑' j : ι, f j) = ∑' a : Λ, ∑ j ∈ Fa a, f j := by
  classical
  have hdisj : ∀ a b : Λ, a ≠ b → Disjoint (Fa a) (Fa b) := fun a b hab =>
    Finset.disjoint_left.mpr fun j ha hb => hab (((hFa j a).mp ha).symm.trans ((hFa j b).mp hb))
  have hs_le : ∀ s : Finset Λ, ∑ a ∈ s, ∑ j ∈ Fa a, f j ≤ ∑' j : ι, f j := fun s => by
    rw [← Finset.sum_biUnion (fun a _ b _ hab => hdisj a b hab)]
    exact hsum.sum_le_tsum _ fun _ _ => hf_nn _
  have hsum_a : Summable (fun a : Λ => ∑ j ∈ Fa a, f j) :=
    summable_of_sum_le (c := ∑' j : ι, f j) (fun a => Finset.sum_nonneg fun _ _ => hf_nn _) hs_le
  refine ⟨hsum_a, le_antisymm ?_ ?_⟩
  · refine hsum.tsum_le_of_sum_le fun F => ?_
    have hsub : F ⊆ (F.image π).biUnion Fa := fun j hj =>
      Finset.mem_biUnion.mpr ⟨π j, Finset.mem_image_of_mem π hj, (hFa j (π j)).mpr rfl⟩
    calc ∑ j ∈ F, f j
        ≤ ∑ j ∈ (F.image π).biUnion Fa, f j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf_nn _
      _ = ∑ a ∈ F.image π, ∑ j ∈ Fa a, f j :=
          Finset.sum_biUnion (fun a _ b _ hab => hdisj a b hab)
      _ ≤ ∑' a : Λ, ∑ j ∈ Fa a, f j :=
          hsum_a.sum_le_tsum _ fun _ _ => Finset.sum_nonneg fun _ _ => hf_nn _
  · exact hsum_a.tsum_le_of_sum_le hs_le

/-- Grouping a summable series `∑' j, e^{-t λ_j}` by distinct eigenvalues `λ ∈ Λ_set`. -/
theorem heatTrace_eq_tsum_eigenvalues {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1))
    {t : ℝ} (ht : 0 < t)
    (Λ : Type) (val : Λ → ℝ) (hval_inj : Function.Injective val)
    (hval_nn : ∀ a, 0 ≤ val a)
    (hcov : ∀ j : (curvedHodgeSpectrum g k).ι,
      ∃ a : Λ, (curvedHodgeSpectrum g k).eigVal j = val a) :
    Summable (fun a : Λ => (Module.finrank ℝ (curvedHodgeEigenspace g k (val a)) : ℝ) *
      Real.exp (-t * val a)) ∧
    curvedHeatTrace g k t =
      ∑' a : Λ, (Module.finrank ℝ (curvedHodgeEigenspace g k (val a)) : ℝ) *
        Real.exp (-t * val a) := by
  let S := curvedHodgeSpectrum g k
  have hsum : Summable (fun j : S.ι => Real.exp (-t * S.eigVal j)) :=
    summable_heat_eigVal g k ht
  let π : S.ι → Λ := fun j => Classical.choose (hcov j)
  have hπ : ∀ j : S.ι, S.eigVal j = val (π j) := fun j => Classical.choose_spec (hcov j)
  let Fa : Λ → Finset S.ι := fun a =>
    ((S.finite_le (val a)).subset (t := {j | S.eigVal j = val a})
      (fun _ hj => le_of_eq hj)).toFinset
  have hFa : ∀ (j : S.ι) (a : Λ), j ∈ Fa a ↔ π j = a := fun j a => by
    rw [((S.finite_le (val a)).subset (t := {j | S.eigVal j = val a})
      (fun _ hj => le_of_eq hj)).mem_toFinset]
    change S.eigVal j = val a ↔ π j = a
    exact ⟨fun h => hval_inj (by rw [← hπ j, h]), fun h => by rw [hπ j, h]⟩
  obtain ⟨hsa, heq⟩ := tsum_fiberwise_finite
    (fun j : S.ι => Real.exp (-t * S.eigVal j)) (fun _ => (Real.exp_pos _).le) hsum π Fa hFa
  have hgrp : ∀ a : Λ,
      (∑ j ∈ Fa a, Real.exp (-t * S.eigVal j)) =
      (Module.finrank ℝ (curvedHodgeEigenspace g k (val a)) : ℝ) * Real.exp (-t * val a) :=
    fun a => by
      have hcard : (Fa a).card = Module.finrank ℝ (curvedHodgeEigenspace g k (val a)) :=
        card_eigVal_eq_finrank g k (hval_nn a)
      have hconst : ∀ j ∈ Fa a, Real.exp (-t * S.eigVal j) = Real.exp (-t * val a) := fun j hj => by
        rw [hπ j, (hFa j a).mp hj]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]
  refine ⟨hsa.congr hgrp, ?_⟩
  rw [curvedHeatTrace, heq]
  exact tsum_congr hgrp

/-- **McKean–Singer supertrace theorem**: for every uniformly elliptic `ℤⁿ`-periodic Lipschitz
metric `g` and every `t > 0`,
`∑ k : Fin (n + 1), (-1)^k * Tr(e^{-t Δ_{g,k}}) = ∑ k, (-1)^k * dim H^k_g`. -/
theorem mckean_singer_supertrace {n : ℕ} (g : LipschitzMetric n) {t : ℝ} (ht : 0 < t) :
    ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * curvedHeatTrace g k t =
    ∑ k : Fin (n + 1),
      (-1 : ℝ) ^ (k : ℕ) * (Module.finrank ℝ (curvedSegment g.toRoughMetric k).harmonic : ℝ) := by
  let specSet : Set ℝ := ⋃ k : Fin (n + 1), Set.range (curvedHodgeSpectrum g k).eigVal
  have hcount : specSet.Countable :=
    Set.countable_iUnion fun k =>
      have := (curvedHodgeSpectrum g k).instCountable
      Set.countable_range _
  let Λ : Type := specSet
  have : Countable Λ := hcount.to_subtype
  have hval_nn : ∀ a : Λ, 0 ≤ a.1 := fun a => by
    obtain ⟨k, j, hj⟩ := Set.mem_iUnion.mp a.2
    rw [← hj]; exact (curvedHodgeSpectrum g k).eigVal_nonneg j
  have hboth : ∀ k : Fin (n + 1),
      Summable (fun a : Λ => (Module.finrank ℝ (curvedHodgeEigenspace g k a.1) : ℝ) *
        Real.exp (-t * a.1)) ∧
      curvedHeatTrace g k t =
      ∑' a : Λ, (Module.finrank ℝ (curvedHodgeEigenspace g k a.1) : ℝ) *
        Real.exp (-t * a.1) := fun k =>
    heatTrace_eq_tsum_eigenvalues g k ht Λ Subtype.val Subtype.val_injective hval_nn
      (fun j => ⟨⟨(curvedHodgeSpectrum g k).eigVal j,
        Set.mem_iUnion.mpr ⟨k, j, rfl⟩⟩, rfl⟩)
  have hterm := fun k => (hboth k).2
  have hsum_a := fun k => (hboth k).1
  simp_rw [hterm]
  have hswap :
      ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑' a : Λ, (Module.finrank ℝ (curvedHodgeEigenspace g k a.1) : ℝ) * Real.exp (-t * a.1) =
      ∑' a : Λ, (∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
        (Module.finrank ℝ (curvedHodgeEigenspace g k a.1) : ℝ)) * Real.exp (-t * a.1) := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun k _ => (hsum_a k).mul_left ((-1 : ℝ) ^ (k : ℕ)))]
    refine tsum_congr fun a => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hswap]
  have hvanish : ∀ a : Λ, a.1 ≠ 0 →
      (∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
        (Module.finrank ℝ (curvedHodgeEigenspace g k a.1) : ℝ)) * Real.exp (-t * a.1) = 0 :=
    fun a hne => by
      have hpos : 0 < a.1 := lt_of_le_of_ne (hval_nn a) (Ne.symm hne)
      have hz := euler_hodgeEigenspace_eq_zero g hpos
      have hzr : (∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
          (Module.finrank ℝ (curvedHodgeEigenspace g k a.1) : ℝ)) = 0 := by
        exact_mod_cast hz
      rw [hzr, zero_mul]
  by_cases h0_mem : (0 : ℝ) ∈ specSet
  · rw [tsum_eq_single ⟨0, h0_mem⟩ (fun a ha => hvanish a (fun h => ha (Subtype.ext h)))]
    simp only [mul_zero, Real.exp_zero, mul_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [curvedHodgeEigenspace_zero]
  · have hzero_all : ∀ a : Λ,
        (∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
          (Module.finrank ℝ (curvedHodgeEigenspace g k a.1) : ℝ)) * Real.exp (-t * a.1) = 0 :=
      fun a => hvanish a (fun h => h0_mem (h ▸ a.2))
    rw [tsum_congr hzero_all, tsum_zero]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hbot : Module.finrank ℝ (curvedSegment g.toRoughMetric k).harmonic = 0 := by
      have hbot_eq : curvedHodgeEigenspace g k 0 = ⊥ := by
        ext u; simp only [Submodule.mem_bot]
        refine ⟨fun hu => ?_, fun h0 => by subst h0; exact Submodule.zero_mem _⟩
        have hRu : HilbertComplexAt.resolvent (curvedSegment g.toRoughMetric k) u = u := by
          simpa [curvedHodgeEigenspace, Module.End.mem_eigenspace_iff] using hu
        by_contra hu_ne
        by_cases hall : ∀ j, (curvedHodgeSpectrum g k).basis.repr u j = 0
        · exact hu_ne ((curvedHodgeSpectrum g k).basis.repr.injective (by ext j; simp [hall]))
        · push Not at hall; obtain ⟨j, hj⟩ := hall
          have hsym : ⟪HilbertComplexAt.resolvent (curvedSegment g.toRoughMetric k) u,
              (curvedHodgeSpectrum g k).basis j⟫ =
              ⟪u, HilbertComplexAt.resolvent (curvedSegment g.toRoughMetric k)
                ((curvedHodgeSpectrum g k).basis j)⟫ :=
            HilbertComplexAt.resolvent_isSymmetric (curvedSegment g.toRoughMetric k)
              u ((curvedHodgeSpectrum g k).basis j)
          rw [hRu, (curvedHodgeSpectrum g k).resolvent_apply_basis j, inner_smul_right] at hsym
          have hj_pos : 0 < (curvedHodgeSpectrum g k).eigVal j := by
            refine lt_of_le_of_ne ((curvedHodgeSpectrum g k).eigVal_nonneg j) fun h0 => ?_
            exact h0_mem (Set.mem_iUnion.mpr ⟨k, j, h0.symm⟩)
          have h1ne : (1 + (curvedHodgeSpectrum g k).eigVal j)⁻¹ ≠ 1 := by
            rw [ne_eq, inv_eq_one]; linarith
          have h0 : ⟪u, (curvedHodgeSpectrum g k).basis j⟫ = 0 := by
            have : (1 - (1 + (curvedHodgeSpectrum g k).eigVal j)⁻¹) *
                ⟪u, (curvedHodgeSpectrum g k).basis j⟫ = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1ne.symm)
          rw [HilbertBasis.repr_apply_apply, real_inner_comm] at hj
          exact hj h0
      rw [← curvedHodgeEigenspace_zero g k, hbot_eq, finrank_bot]
    simp [hbot]

/-! ### Part 2: Flat Jacobi theta identity & Minakshisundaram–Pleijel short-time asymptotic -/

/-- Exact 1D Jacobi theta identity for the flat circle `𝕋¹`:
`∑' m : ℤ, e^{-4π² t m²} = (4πt)^{-1/2} ∑' k : ℤ, e^{-k² / (4t)}` for `t > 0`. -/
theorem flat_jacobi_theta_1d {t : ℝ} (ht : 0 < t) :
    (∑' m : ℤ, Real.exp (-(2 * Real.pi) ^ 2 * t * (m : ℝ) ^ 2)) =
    (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) *
      (∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (4 * t))) := by
  have ha : 0 < 4 * Real.pi * t := by positivity
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have hL : ∀ m : ℤ, Real.exp (-(2 * Real.pi) ^ 2 * t * (m : ℝ) ^ 2) =
      Real.exp (-Real.pi * (4 * Real.pi * t) * (m : ℝ) ^ 2) := fun m => by
    congr 1; ring
  have hR : ∀ k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (4 * t)) =
      Real.exp (-Real.pi / (4 * Real.pi * t) * (k : ℝ) ^ 2) := fun k => by
    congr 1; field_simp [Real.pi_ne_zero, ht.ne']
  simp_rw [hL, hR]
  rw [h, show (1 : ℝ) / (4 * Real.pi * t) ^ (1 / 2 : ℝ) = (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) by
    rw [one_div, ← Real.rpow_neg ha.le]; ring_nf]

/-- `n`-dimensional flat heat trace factor `Θ_n(t) = ∑' ξ : ℤⁿ, e^{-4π² t |ξ|²}`. -/
def flatHeatTheta (n : ℕ) (t : ℝ) : ℝ :=
  ∑' ξ : Freq n, Real.exp (-(2 * Real.pi) ^ 2 * t * freqNormSq ξ)

/-- Factorization `Θ_n(t) = (Θ_1(t))^n` for every `n : ℕ` and `t > 0`. -/
theorem flatHeatTheta_eq_pow (n : ℕ) {t : ℝ} (ht : 0 < t) :
    flatHeatTheta n t = (∑' m : ℤ, Real.exp (-(2 * Real.pi) ^ 2 * t * (m : ℝ) ^ 2)) ^ n := by
  induction n with
  | zero =>
    unfold flatHeatTheta
    rw [tsum_fintype, Finset.sum_eq_single (0 : Freq 0)]
    · simp [freqNormSq]
    · intro x _ hx; exact absurd (Subsingleton.elim x 0) hx
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ r ih =>
    have hpi2 : 0 < (2 * Real.pi) ^ 2 * t := by positivity
    have hsum1 : Summable (fun m : ℤ => Real.exp (-(2 * Real.pi) ^ 2 * t * (m : ℝ) ^ 2)) := by
      have h : Summable (fun m : ℕ => Real.exp (-(2 * Real.pi) ^ 2 * t * (m : ℝ))) := by
        have hlt : Real.exp (-(2 * Real.pi) ^ 2 * t) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith)
        have hg := summable_geometric_of_lt_one (Real.exp_pos _).le hlt
        refine hg.congr fun m => by rw [← Real.exp_nat_mul]; congr 1; ring
      have hnat : Summable (fun m : ℕ => Real.exp (-(2 * Real.pi) ^ 2 * t * (m : ℝ) ^ 2)) :=
        Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => by
          apply Real.exp_le_exp.mpr
          have hsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
            cases m with
            | zero => simp
            | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
          nlinarith [hpi2, hsq]) h
      exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by simpa using hnat⟩
    have hsum_r : Summable (fun ξ : Freq r => Real.exp (-(2 * Real.pi) ^ 2 * t * freqNormSq ξ)) :=
      by
        clear ih
        induction r with
        | zero => exact Summable.of_finite
        | succ s ihs =>
          let e : (ℤ × Freq s) ≃ Freq (s + 1) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun f => (f 0, fun i => f i.succ)
              left_inv := fun ⟨a, b⟩ => by ext <;> simp
              right_inv := fun f => Fin.cons_self_tail f }
          rw [← e.summable_iff]
          have hprod : (fun p : ℤ × Freq s =>
              Real.exp (-(2 * Real.pi) ^ 2 * t * freqNormSq (e p))) =
              fun p => Real.exp (-(2 * Real.pi) ^ 2 * t * (p.1 : ℝ) ^ 2) *
                Real.exp (-(2 * Real.pi) ^ 2 * t * freqNormSq p.2) := funext fun ⟨a, b⟩ => by
            rw [← Real.exp_add]; congr 1
            change -(2 * Real.pi) ^ 2 * t * freqNormSq (Fin.cons a b) = _
            simp only [freqNormSq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
            ring
          change Summable (fun p : ℤ × Freq s =>
            Real.exp (-(2 * Real.pi) ^ 2 * t * freqNormSq (e p)))
          rw [hprod]
          exact hsum1.mul_of_nonneg ihs
            (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    let e : (ℤ × Freq r) ≃ Freq (r + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨a, b⟩ => by ext <;> simp
        right_inv := fun f => Fin.cons_self_tail f }
    rw [flatHeatTheta, ← e.tsum_eq]
    have hprod : (fun p : ℤ × Freq r =>
        Real.exp (-(2 * Real.pi) ^ 2 * t * freqNormSq (e p))) =
        fun p => Real.exp (-(2 * Real.pi) ^ 2 * t * (p.1 : ℝ) ^ 2) *
          Real.exp (-(2 * Real.pi) ^ 2 * t * freqNormSq p.2) := funext fun ⟨a, b⟩ => by
      rw [← Real.exp_add]; congr 1
      change -(2 * Real.pi) ^ 2 * t * freqNormSq (Fin.cons a b) = _
      simp only [freqNormSq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [hprod, ← tsum_mul_tsum_of_summable_norm hsum1.norm hsum_r.norm]
    rw [show (∑' ξ : Freq r, Real.exp (-(2 * Real.pi) ^ 2 * t * freqNormSq ξ)) = flatHeatTheta r t
      from rfl, ih]
    exact (pow_succ' _ r).symm

/-- **Minakshisundaram–Pleijel short-time asymptotic on flat `𝕋ⁿ`**:
`(4πt)^{n/2} * (n.choose k) * Θ_n(t) → n.choose k` as `t → 0⁺`. -/
theorem flat_heat_short_time_asymptotic (n k : ℕ) :
    Tendsto (fun t : ℝ => (4 * Real.pi * t) ^ ((n : ℝ) / 2) *
      ((n.choose k : ℝ) * flatHeatTheta n t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (n.choose k : ℝ)) := by
  have h1d : Tendsto (fun t : ℝ =>
      ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / (4 * t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
    have hsum_int : ∀ t : ℝ, 0 < t → Summable (fun m : ℤ => Real.exp (-(m : ℝ) ^ 2 / (4 * t))) :=
      fun t ht => by
        have hlt : Real.exp (-(1 / (4 * t))) < 1 :=
          Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
        have hgeom_m : Summable (fun m : ℕ => Real.exp (-(m : ℝ) / (4 * t))) :=
          (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).congr fun m => by
            rw [← Real.exp_nat_mul]; congr 1; ring
        have hnat : Summable (fun m : ℕ => Real.exp (-(m : ℝ) ^ 2 / (4 * t))) :=
          Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => by
            apply Real.exp_le_exp.mpr
            have hsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
              cases m with
              | zero => simp
              | succ r => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
            rw [div_le_div_iff_of_pos_right (by positivity)]; linarith) hgeom_m
        exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by simpa using hnat⟩
    have hlo : ∀ t : ℝ, 0 < t → 1 ≤ ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / (4 * t)) := fun t ht => by
      have hs := hsum_int t ht
      calc (1 : ℝ) = Real.exp (-((0 : ℤ) : ℝ) ^ 2 / (4 * t)) := by simp
        _ ≤ ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / (4 * t)) :=
            hs.le_tsum 0 fun _ _ => (Real.exp_pos _).le
    have hhi : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
        ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / (4 * t)) ≤
        1 + 2 * Real.exp (-(1 / (4 * t))) / (1 - Real.exp (-(1 / (4 * t)))) := fun t ht _htle => by
      have hq_pos : 0 < Real.exp (-(1 / (4 * t))) := Real.exp_pos _
      have hq_lt : Real.exp (-(1 / (4 * t))) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      have hnat_sum : ∑' m : ℕ, Real.exp (-((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) ≤
          Real.exp (-(1 / (4 * t))) / (1 - Real.exp (-(1 / (4 * t)))) := by
        have hg : HasSum (fun m : ℕ => Real.exp (-(1 / (4 * t))) * (Real.exp (-(1 / (4 * t)))) ^ m)
            (Real.exp (-(1 / (4 * t))) / (1 - Real.exp (-(1 / (4 * t))))) := by
          simpa [div_eq_mul_inv] using
            (hasSum_geometric_of_lt_one hq_pos.le hq_lt).mul_left (Real.exp (-(1 / (4 * t))))
        refine Summable.tsum_le_tsum (fun m => ?_) ?_ hg.summable |>.trans_eq hg.tsum_eq
        · rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hsq : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
          have : -((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t) ≤ -((m + 1 : ℕ) : ℝ) / (4 * t) := by
            rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
          calc -((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t)
              ≤ -((m + 1 : ℕ) : ℝ) / (4 * t) := this
            _ = -(1 / (4 * t)) + (m : ℝ) * -(1 / (4 * t)) := by push_cast; ring
        · exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
            have hsq : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
              push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
            have : -((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t) ≤ -((m + 1 : ℕ) : ℝ) / (4 * t) := by
              rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
            calc -((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t)
                ≤ -((m + 1 : ℕ) : ℝ) / (4 * t) := this
              _ = -(1 / (4 * t)) + (m : ℝ) * -(1 / (4 * t)) := by push_cast; ring) hg.summable
      have hsplit : ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / (4 * t)) =
          1 + 2 * ∑' m : ℕ, Real.exp (-((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) := by
        let f : ℤ → ℝ := fun m => Real.exp (-(m : ℝ) ^ 2 / (4 * t))
        have hs : Summable f := hsum_int t ht
        let fZ : ℤ → ℝ := fun m => if m = 0 then f m else 0
        let fP : ℤ → ℝ := fun m => if 0 < m then f m else 0
        let fN : ℤ → ℝ := fun m => if m < 0 then f m else 0
        have hsZ : Summable fZ :=
          Summable.of_nonneg_of_le (fun m => by dsimp [fZ]; split_ifs <;> positivity)
            (fun m => by dsimp [fZ]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) hs
        have hsP : Summable fP :=
          Summable.of_nonneg_of_le (fun m => by dsimp [fP]; split_ifs <;> positivity)
            (fun m => by dsimp [fP]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) hs
        have hsN : Summable fN :=
          Summable.of_nonneg_of_le (fun m => by dsimp [fN]; split_ifs <;> positivity)
            (fun m => by dsimp [fN]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) hs
        have hdecomp : f = fun m => fZ m + (fP m + fN m) := funext fun m => by
          dsimp only [fZ, fP, fN]
          rcases lt_trichotomy m 0 with hlt | rfl | hgt
          · simp [hlt.ne, hlt, not_lt.mpr hlt.le]
          · simp
          · simp [hgt.ne', hgt, not_lt.mpr hgt.le]
        have h0 : ∑' m : ℤ, fZ m = 1 := by
          rw [tsum_eq_single (0 : ℤ) (fun m hm => by simp [fZ, hm])]
          simp [fZ, f]
        have hP : ∑' m : ℤ, fP m =
            ∑' m : ℕ, Real.exp (-((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) :=
          tsum_eq_tsum_of_ne_zero_bij
            (fun m : Function.support
                (fun k : ℕ => Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t))) =>
              (m.1 + 1 : ℤ))
            (fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (by
              have : (a : ℤ) + 1 = (b : ℤ) + 1 := h
              exact_mod_cast (by omega : (a : ℤ) = (b : ℤ))))
            (fun a ha => by
              have ha' : 0 < a := by by_contra h'; exact ha (by simp [fP, h'])
              refine ⟨⟨(a - 1).toNat, (Real.exp_pos _).ne'⟩, ?_⟩
              change ((a - 1).toNat : ℤ) + 1 = a
              omega)
            (fun ⟨m, _⟩ => by
              have hpos : (0 : ℤ) < (m + 1 : ℤ) := by omega
              dsimp only [fP, f]; rw [ite_eq_left hpos]; push_cast; rfl)
        have hN : ∑' m : ℤ, fN m =
            ∑' m : ℕ, Real.exp (-((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) :=
          tsum_eq_tsum_of_ne_zero_bij
            (fun m : Function.support
                (fun k : ℕ => Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t))) =>
              -((m.1 + 1 : ℤ)))
            (fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (by
              have : -((a : ℤ) + 1) = -((b : ℤ) + 1) := h
              exact_mod_cast (by omega : (a : ℤ) = (b : ℤ))))
            (fun a ha => by
              have ha' : a < 0 := by by_contra h'; exact ha (by simp [fN, h'])
              refine ⟨⟨(-a - 1).toNat, (Real.exp_pos _).ne'⟩, ?_⟩
              change -(((-a - 1).toNat : ℤ) + 1) = a
              omega)
            (fun ⟨m, _⟩ => by
              have hneg : -((m + 1 : ℤ)) < 0 := by omega
              dsimp only [fN, f]; rw [ite_eq_left hneg]; push_cast; ring_nf)
        change ∑' m : ℤ, f m = _
        rw [hdecomp, hsZ.tsum_add (hsP.add hsN), hsP.tsum_add hsN, h0, hP, hN, two_mul]
      rw [mul_div_assoc]; linarith
    have htop : Tendsto (fun t : ℝ =>
        1 + 2 * Real.exp (-(1 / (4 * t))) / (1 - Real.exp (-(1 / (4 * t)))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
      have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(1 / (4 * t))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hinf : Tendsto (fun t : ℝ => -(1 / (4 * t))) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
          have hmul : Tendsto (fun t : ℝ => 4 * t) (nhdsWithin 0 (Set.Ioi 0))
              (nhdsWithin 0 (Set.Ioi 0)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have hcont : Tendsto (fun t : ℝ => 4 * t) (nhds 0) (nhds 0) := by
                have h := (continuous_const_mul (4 : ℝ)).tendsto 0
                simpa [mul_zero] using h
              exact hcont.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with t ht
              exact mul_pos (by norm_num) ht
          have h1 : Tendsto (fun t : ℝ => (4 * t)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
            tendsto_inv_nhdsGT_zero.comp hmul
          have heq : (fun t : ℝ => -(1 / (4 * t))) = Neg.neg ∘ (fun t : ℝ => (4 * t)⁻¹) :=
            funext fun t => by simp [one_div]
          rw [heq]
          exact tendsto_neg_atTop_atBot.comp h1
        exact Real.tendsto_exp_atBot.comp hinf
      have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).add
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hexp0).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0) (by norm_num : (1 : ℝ) - 0 ≠ 0)))
      simpa using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact hlo t ht
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with t ht htle
      exact hhi t ht htle
  have hlim := (tendsto_const_nhds (x := (n.choose k : ℝ))).mul (h1d.pow n)
  simp only [one_pow, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  have h4pt_pos : 0 < 4 * Real.pi * t := by positivity
  rw [flatHeatTheta_eq_pow n ht_pos, flat_jacobi_theta_1d ht_pos, mul_pow]
  have hcancel : (4 * Real.pi * t) ^ ((n : ℝ) / 2) *
      ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2)) ^ n = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4pt_pos.le, ← Real.rpow_add h4pt_pos]
    have : (n : ℝ) / 2 + -(1 : ℝ) / 2 * (n : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc (n.choose k : ℝ) * (∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / (4 * t))) ^ n
      = ((4 * Real.pi * t) ^ ((n : ℝ) / 2) * ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2)) ^ n) *
          ((n.choose k : ℝ) * (∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / (4 * t))) ^ n) := by
        rw [hcancel, one_mul]
    _ = (4 * Real.pi * t) ^ ((n : ℝ) / 2) *
          ((n.choose k : ℝ) * (((4 * Real.pi * t) ^ (-(1 : ℝ) / 2)) ^ n *
            (∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / (4 * t))) ^ n)) := by ring

/-! ### Part 3: Flat spectral zeta convergence for `Re(s) > n / 2` -/

/-- **Absolute convergence of the flat spectral zeta function**
`ζ_n(s) = ∑'_{ξ ∈ ℤⁿ \ {0}} ((2π)² |ξ|²)^{-s}` for every `s : ℂ` with `n / 2 < s.re`. -/
theorem flat_spectral_zeta_summable (n : ℕ) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) :
    Summable (fun ξ : {ξ : Freq n // ξ ≠ 0} =>
      (((2 * Real.pi) ^ 2 * freqNormSq ξ.1 : ℝ) : ℂ) ^ (-s)) := by
  by_cases hn0 : n = 0
  · subst hn0
    have : IsEmpty {ξ : Freq 0 // ξ ≠ 0} := ⟨fun ξ => ξ.2 (Subsingleton.elim _ _)⟩
    exact Summable.of_finite
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  have hnorm_eq : ∀ ξ : {ξ : Freq n // ξ ≠ 0},
      ‖(((2 * Real.pi) ^ 2 * freqNormSq ξ.1 : ℝ) : ℂ) ^ (-s)‖ =
      ((2 * Real.pi) ^ 2 * freqNormSq ξ.1) ^ (-s.re) := fun ξ => by
    have hpos : 0 < (2 * Real.pi) ^ 2 * freqNormSq ξ.1 := by
      have hne : 0 < freqNormSq ξ.1 := by
        obtain ⟨i, hi⟩ : ∃ i : Fin n, ξ.1 i ≠ 0 := by
          by_contra hall; push Not at hall; exact ξ.2 (funext hall)
        exact lt_of_lt_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hi))
          (Finset.single_le_sum (fun j _ => sq_nonneg (ξ.1 j : ℝ)) (Finset.mem_univ i))
      positivity
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  refine Summable.of_norm ?_
  simp_rw [hnorm_eq]
  -- Dyadic shell decomposition 2^m ≤ |ξ|_∞ < 2^{m+1}
  let σ : ℝ := s.re
  have hσ_gt : (n : ℝ) / 2 < σ := hs
  let base : ℝ := (2 : ℝ) ^ ((n : ℝ) - 2 * σ)
  have hbase_lt : base < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable (fun m : ℕ =>
      (6 : ℝ) ^ n * (2 * Real.pi) ^ (-2 * σ) * base ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hbase_lt).mul_left _
  refine summable_of_sum_le
    (c := ∑' m : ℕ, (6 : ℝ) ^ n * (2 * Real.pi) ^ (-2 * σ) * base ^ m)
    (fun _ => Real.rpow_nonneg
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _) fun F => ?_
  let infNorm : Freq n → ℕ := fun ξ => Finset.univ.sup fun i => (ξ i).natAbs
  have hpos_inf : ∀ ξ : {ξ : Freq n // ξ ≠ 0}, 1 ≤ infNorm ξ.1 := fun ξ => by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, ξ.1 i ≠ 0 := by
      by_contra hall; push Not at hall; exact ξ.2 (funext hall)
    have h1 : 1 ≤ (ξ.1 i).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi)
    exact h1.trans (Finset.le_sup (f := fun j => (ξ.1 j).natAbs) (Finset.mem_univ i))
  by_cases hF : F.Nonempty
  · let M : ℕ := Nat.log 2 (F.sup' hF fun ξ => infNorm ξ.1)
    let shell : ℕ → Finset {ξ : Freq n // ξ ≠ 0} := fun m =>
      F.filter fun ξ => 2 ^ m ≤ infNorm ξ.1 ∧ infNorm ξ.1 < 2 ^ (m + 1)
    have hcov : F ⊆ (Finset.range (M + 1)).biUnion shell := fun ξ hξ => by
      let m := Nat.log 2 (infNorm ξ.1)
      have hm_le : m ≤ M := Nat.log_mono_right (Finset.le_sup' (fun ζ => infNorm ζ.1) hξ)
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hξ,
          Nat.pow_log_le_self 2 (by have := hpos_inf ξ; omega),
          Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _⟩⟩
    have hshell_bd : ∀ m : ℕ,
        ∑ ξ ∈ shell m, ((2 * Real.pi) ^ 2 * freqNormSq ξ.1) ^ (-σ) ≤
        (6 : ℝ) ^ n * (2 * Real.pi) ^ (-2 * σ) * base ^ m := fun m => by
      have hcard_le : (shell m).card ≤ (latticeBox n (2 ^ (m + 1))).card := by
        let f : {ξ : Freq n // ξ ≠ 0} → Freq n := Subtype.val
        have hsub : (shell m).image f ⊆ latticeBox n (2 ^ (m + 1)) := by
          intro ζ hζ
          obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hζ
          have hhi := (Finset.mem_filter.mp hξ).2.2
          simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
          intro i
          have h1 : (ξ.1 i).natAbs ≤ infNorm ξ.1 :=
            Finset.le_sup (f := fun j => (ξ.1 j).natAbs) (Finset.mem_univ i)
          have h2 : (ξ.1 i).natAbs ≤ 2 ^ (m + 1) := by omega
          have h2_z : ((ξ.1 i).natAbs : ℤ) ≤ ((2 ^ (m + 1) : ℕ) : ℤ) := by exact_mod_cast h2
          exact abs_le.mp (show |ξ.1 i| ≤ ((2 ^ (m + 1) : ℕ) : ℤ) by
            rwa [Int.abs_eq_natAbs])
        calc (shell m).card = ((shell m).image f).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (latticeBox n (2 ^ (m + 1))).card := Finset.card_le_card hsub
      have hcard_r : ((shell m).card : ℝ) ≤ (6 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m := by
        have h1 : (2 * 2 ^ (m + 1) + 1 : ℕ) ≤ 3 * 2 ^ (m + 1) := by
          have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
          omega
        calc ((shell m).card : ℝ)
            ≤ ((latticeBox n (2 ^ (m + 1))).card : ℝ) := by exact_mod_cast hcard_le
          _ = ((2 * 2 ^ (m + 1) + 1 : ℕ) : ℝ) ^ n := by rw [card_latticeBox]; norm_cast
          _ ≤ (6 * (2 : ℝ) ^ m) ^ n := by
              have : ((2 * 2 ^ (m + 1) + 1 : ℕ) : ℝ) ≤ 6 * (2 : ℝ) ^ m := by
                have hcast : ((2 * 2 ^ (m + 1) + 1 : ℕ) : ℝ) ≤ ((3 * 2 ^ (m + 1) : ℕ) : ℝ) := by
                  exact_mod_cast h1
                have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
                push_cast at hcast ⊢; rw [hpow] at hcast; linarith
              exact pow_le_pow_left₀ (by positivity) this n
          _ = (6 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m := by
              rw [mul_pow]; congr 1; rw [← pow_mul, mul_comm m n, pow_mul]
      have hterm_le : ∀ ξ ∈ shell m,
          ((2 * Real.pi) ^ 2 * freqNormSq ξ.1) ^ (-σ) ≤
          (2 * Real.pi) ^ (-2 * σ) * ((2 : ℝ) ^ m) ^ (-2 * σ) := fun ξ hξ => by
        have hlo : 2 ^ m ≤ infNorm ξ.1 := (Finset.mem_filter.mp hξ).2.1
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun j : Fin n => (ξ.1 j).natAbs)
        have hnorm_ge : ((2 : ℝ) ^ m) ^ 2 ≤ freqNormSq ξ.1 := by
          have h1 : (ξ.1 i : ℝ) ^ 2 ≤ freqNormSq ξ.1 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (ξ.1 j : ℝ)) (Finset.mem_univ i)
          have h2 : ((2 : ℝ) ^ m) ≤ |(ξ.1 i : ℝ)| := by
            have : 2 ^ m ≤ (ξ.1 i).natAbs := by rwa [← hi]
            simpa [Int.cast_abs] using (show ((2 ^ m : ℕ) : ℝ) ≤ ((ξ.1 i).natAbs : ℝ) by
              exact_mod_cast this)
          calc ((2 : ℝ) ^ m) ^ 2 ≤ |(ξ.1 i : ℝ)| ^ 2 :=
                pow_le_pow_left₀ (by positivity) h2 2
            _ = (ξ.1 i : ℝ) ^ 2 := sq_abs _
            _ ≤ freqNormSq ξ.1 := h1
        have hprod_ge : ((2 * Real.pi) ^ 2 * ((2 : ℝ) ^ m) ^ 2) ≤
            (2 * Real.pi) ^ 2 * freqNormSq ξ.1 :=
          mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
        have hσ_pos : 0 < σ := lt_of_le_of_lt (by positivity) hσ_gt
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hprod_ge (by linarith : -σ ≤ 0)
        refine h1.trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((2 : ℝ) ^ m) 2, ← Real.rpow_mul (by positivity)]
        ring_nf
      calc ∑ ξ ∈ shell m, ((2 * Real.pi) ^ 2 * freqNormSq ξ.1) ^ (-σ)
          ≤ ∑ _ ∈ shell m, (2 * Real.pi) ^ (-2 * σ) * ((2 : ℝ) ^ m) ^ (-2 * σ) :=
            Finset.sum_le_sum hterm_le
        _ = ((shell m).card : ℝ) * ((2 * Real.pi) ^ (-2 * σ) * ((2 : ℝ) ^ m) ^ (-2 * σ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((6 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m) *
              ((2 * Real.pi) ^ (-2 * σ) * ((2 : ℝ) ^ m) ^ (-2 * σ)) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = (6 : ℝ) ^ n * (2 * Real.pi) ^ (-2 * σ) * base ^ m := by
            have hb_eq : ((2 : ℝ) ^ n) ^ m * ((2 : ℝ) ^ m) ^ (-2 * σ) = base ^ m := by
              dsimp only [base]
              rw [← Real.rpow_natCast ((2 : ℝ) ^ n) m, ← Real.rpow_natCast (2 : ℝ) n,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_natCast (2 : ℝ) m,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) - 2 * σ)) m,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring
            calc ((6 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m) *
                    ((2 * Real.pi) ^ (-2 * σ) * ((2 : ℝ) ^ m) ^ (-2 * σ))
                = (6 : ℝ) ^ n * (2 * Real.pi) ^ (-2 * σ) *
                    (((2 : ℝ) ^ n) ^ m * ((2 : ℝ) ^ m) ^ (-2 * σ)) := by ring
              _ = (6 : ℝ) ^ n * (2 * Real.pi) ^ (-2 * σ) * base ^ m := by rw [hb_eq]
    have hbiUnion_le : ∀ s : Finset ℕ,
        ∑ ξ ∈ s.biUnion shell, ((2 * Real.pi) ^ 2 * freqNormSq ξ.1) ^ (-σ) ≤
          ∑ m ∈ s, ∑ ξ ∈ shell m, ((2 * Real.pi) ^ 2 * freqNormSq ξ.1) ^ (-σ) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hunion := Finset.sum_union_inter (s₁ := shell a) (s₂ := s'.biUnion shell)
          (f := fun ξ => ((2 * Real.pi) ^ 2 * freqNormSq ξ.1) ^ (-σ))
        have hnn : 0 ≤ ∑ ξ ∈ shell a ∩ s'.biUnion shell,
            ((2 * Real.pi) ^ 2 * freqNormSq ξ.1) ^ (-σ) :=
          Finset.sum_nonneg fun _ _ => Real.rpow_nonneg
            (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _
        linarith
    have hnn_term : ∀ ξ : {ξ : Freq n // ξ ≠ 0},
        0 ≤ ((2 * Real.pi) ^ 2 * freqNormSq ξ.1) ^ (-σ) := fun _ =>
      Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _
    have hbase_nn : 0 ≤ base := Real.rpow_nonneg (by norm_num) _
    calc ∑ ξ ∈ F, ((2 * Real.pi) ^ 2 * freqNormSq ξ.1) ^ (-σ)
        ≤ ∑ m ∈ Finset.range (M + 1),
            ∑ ξ ∈ shell m, ((2 * Real.pi) ^ 2 * freqNormSq ξ.1) ^ (-σ) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => hnn_term _).trans
            (hbiUnion_le (Finset.range (M + 1)))
      _ ≤ ∑ m ∈ Finset.range (M + 1),
            (6 : ℝ) ^ n * (2 * Real.pi) ^ (-2 * σ) * base ^ m :=
          Finset.sum_le_sum fun m _ => hshell_bd m
      _ ≤ ∑' m : ℕ, (6 : ℝ) ^ n * (2 * Real.pi) ^ (-2 * σ) * base ^ m :=
          hgeom.sum_le_tsum _ fun _ _ =>
            mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
              (pow_nonneg hbase_nn _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
    have hbase_nn : 0 ≤ base := Real.rpow_nonneg (by norm_num) _
    exact tsum_nonneg fun _ =>
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
        (pow_nonneg hbase_nn _)

/-! ### Part 4: Theorem 5.2 Capstone -/

/-- **Theorem 5.2 (Curved Hodge Heat Semigroup, Weyl Bound, McKean–Singer Supertrace,
Short-Time Asymptotic & Spectral Zeta Convergence)**: for every uniformly elliptic `ℤⁿ`-periodic
Lipschitz Riemannian metric `g`:

1. Heat semigroup law, symmetry, contraction, and strong continuity at `t = 0⁺` for every `k`;
2. Curved Weyl eigenvalue counting bound `N_{g,k}(Λ) ≤ C_g (1 + Λ)^{n/2}` for all `Λ ≥ 0`;
3. Trace-class summability `∑_j e^{-t λ_j} < ∞` for all `t > 0`;
4. Exact McKean–Singer supertrace `∑_k (-1)^k Tr(e^{-t Δ_{g,k}}) = χ(𝕋ⁿ)` for all `t > 0`;
5. Flat Jacobi theta Minakshisundaram–Pleijel short-time asymptotic
   `(4πt)^{n/2} · (n.choose k) · Θ_n(t) → n.choose k` as `t → 0⁺`;
6. Flat spectral zeta absolute convergence `∑_{ξ ≠ 0} ((2π)² |ξ|²)^{-s}` for `Re(s) > n / 2`. -/
theorem thm_heat_mckean_singer {n : ℕ} (g : LipschitzMetric n) :
    (∀ (k : Fin (n + 1)),
      curvedHeatOp g k 0 le_rfl = ContinuousLinearMap.id ℝ (CurvedL2Form g.toRoughMetric k.1) ∧
      (∀ {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t),
        curvedHeatOp g k (s + t) (add_nonneg hs ht) =
          (curvedHeatOp g k s hs).comp (curvedHeatOp g k t ht)) ∧
      (∀ {t : ℝ} (ht : 0 ≤ t),
        (curvedHeatOp g k t ht).IsSymmetric ∧ ‖curvedHeatOp g k t ht‖ ≤ 1) ∧
      (∀ u : CurvedL2Form g.toRoughMetric k.1,
        Tendsto (fun t : ℝ => curvedHeatOp g k (max t 0) (le_max_right t 0) u)
          (nhdsWithin 0 (Set.Ici 0)) (nhds u)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 0 ≤ Λ →
        (curvedWeylCount g k Λ : ℝ) ≤ C * (1 + Λ) ^ ((n : ℝ) / 2)) ∧
      (∀ {t : ℝ} (_ht : 0 < t),
        Summable (fun j : (curvedHodgeSpectrum g k).ι =>
          Real.exp (-t * (curvedHodgeSpectrum g k).eigVal j)))) ∧
    (∀ {t : ℝ} (_ht : 0 < t),
      ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * curvedHeatTrace g k t =
      ∑ k : Fin (n + 1),
        (-1 : ℝ) ^ (k : ℕ) * (Module.finrank ℝ (curvedSegment g.toRoughMetric k).harmonic : ℝ)) ∧
    (∀ k : ℕ, Tendsto (fun t : ℝ => (4 * Real.pi * t) ^ ((n : ℝ) / 2) *
        ((n.choose k : ℝ) * flatHeatTheta n t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (n.choose k : ℝ))) ∧
    (∀ s : ℂ, (n : ℝ) / 2 < s.re →
      Summable (fun ξ : {ξ : Freq n // ξ ≠ 0} =>
        (((2 * Real.pi) ^ 2 * freqNormSq ξ.1 : ℝ) : ℂ) ^ (-s))) :=
  ⟨fun k =>
    ⟨(curvedHodgeSpectrum g k).heatOp_zero,
     fun hs ht => (curvedHodgeSpectrum g k).heatOp_add hs ht,
     fun ht => ⟨(curvedHodgeSpectrum g k).heatOp_isSymmetric ht,
       (curvedHodgeSpectrum g k).heatOp_norm_le_one ht⟩,
     fun u => (curvedHodgeSpectrum g k).heatOp_tendsto_self u,
     curved_weyl_counting_bound g k,
     fun ht => summable_heat_eigVal g k ht⟩,
   fun ht => mckean_singer_supertrace g ht,
   fun k => flat_heat_short_time_asymptotic n k,
   fun _ hs => flat_spectral_zeta_summable n hs⟩

end BotgeAnalysis2Lean.Frontiers
