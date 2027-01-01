/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.HeatSemigroup

/-!
# Curved Weyl Eigenvalue Counting Bound and Trace-Class Heat Operator (Part V, Frontier 5.2b)

For every uniformly elliptic `ℤⁿ`-periodic Lipschitz Riemannian metric `g : LipschitzMetric n`
and every degree `k : Fin (n + 1)`, this module proves:

* `latticeBall`: finite set of lattice frequencies `{ξ : Freq n | 1 + (2π)² |ξ|² ≤ R}`, with
  explicit polynomial cardinality bound
  `(latticeBall n R).card ≤ (3 : ℝ) ^ n * (1 + max R 0) ^ ((n : ℝ) / 2)`.
* `curved_weyl_counting_bound`: direct Rayleigh–Gårding subspace-dimension comparison yields
  `∃ C_g > 0, ∀ Λ ≥ 0, (N_{g,k}(Λ) : ℝ) ≤ C_g * (1 + Λ) ^ ((n : ℝ) / 2)`, where `N_{g,k}(Λ)` is
  the number of orthonormal eigenmodes of `Δ_{g,k}` with eigenvalue `≤ Λ`.
* `summable_heat_eigVal`: **trace-class summability**
  `Summable (fun j => Real.exp (-t * (curvedHodgeSpectrum g k).eigVal j))` for every `t > 0`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace LinearPMap ENNReal
open Filter Topology Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat
open BotgeAnalysis2Lean.Curved

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Part 1: Lattice-point counting in `ℤⁿ` -/

/-- Finite box `[-B, B]ⁿ ⊆ ℤⁿ` of integer frequencies with `|ξ_i| ≤ B`. -/
def latticeBox (n : ℕ) (B : ℕ) : Finset (Freq n) :=
  Fintype.piFinset fun _ : Fin n => Finset.Icc (-(B : ℤ)) (B : ℤ)

theorem card_latticeBox (n B : ℕ) : (latticeBox n B).card = (2 * B + 1) ^ n := by
  simp only [latticeBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_fin]
  congr 1; omega

theorem mem_latticeBox_of_freqBracketSq_le {n : ℕ} {R : ℝ} (_hR : 0 ≤ R) {ξ : Freq n}
    (hξ : freqBracketSq ξ ≤ R) :
    ξ ∈ latticeBox n (Nat.floor (Real.sqrt R)) := by
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 : (ξ i : ℝ) ^ 2 ≤ freqNormSq ξ :=
    Finset.single_le_sum (fun j _ => sq_nonneg (ξ j : ℝ)) (Finset.mem_univ i)
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hsq : (ξ i : ℝ) ^ 2 ≤ R := by
    unfold freqBracketSq at hξ
    nlinarith [freqNormSq_nonneg ξ]
  have habs : |(ξ i : ℝ)| ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hnat : (ξ i).natAbs ≤ Nat.floor (Real.sqrt R) :=
    Nat.le_floor (by simpa [Int.cast_abs] using habs)
  have hnat_z : ((ξ i).natAbs : ℤ) ≤ (Nat.floor (Real.sqrt R) : ℤ) := by exact_mod_cast hnat
  omega

/-- Polynomial counting bound for `{ξ : Freq n | freqBracketSq ξ ≤ R}`:
card ≤ `3ⁿ * (1 + max R 0)^{n/2}`. -/
theorem card_freqBracketSq_le_bound (n : ℕ) (R : ℝ) :
    (((latticeBox n (Nat.floor (Real.sqrt (max R 0)))).filter
      fun ξ => freqBracketSq ξ ≤ R).card : ℝ) ≤
    (3 : ℝ) ^ n * (1 + max R 0) ^ ((n : ℝ) / 2) := by
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  have hsub : ((latticeBox n (Nat.floor (Real.sqrt (max R 0)))).filter
      fun ξ => freqBracketSq ξ ≤ R).card ≤
      (latticeBox n (Nat.floor (Real.sqrt (max R 0)))).card := Finset.card_filter_le _ _
  have hcard : ((latticeBox n (Nat.floor (Real.sqrt (max R 0)))).card : ℝ) =
      ((2 * Nat.floor (Real.sqrt (max R 0)) + 1 : ℕ) : ℝ) ^ n := by
    rw [card_latticeBox]; norm_cast
  have hbase : ((2 * Nat.floor (Real.sqrt (max R 0)) + 1 : ℕ) : ℝ) ≤
      3 * (1 + max R 0) ^ ((1 : ℝ) / 2) := by
    have hfl : (Nat.floor (Real.sqrt (max R 0)) : ℝ) ≤ Real.sqrt (max R 0) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hsq_le : Real.sqrt (max R 0) ≤ (1 + max R 0) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
    have h1_le : (1 : ℝ) ≤ (1 + max R 0) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have h := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + max R 0)
      simp [Real.sqrt_one] at h ⊢
    push_cast; linarith
  calc (((latticeBox n (Nat.floor (Real.sqrt (max R 0)))).filter
          fun ξ => freqBracketSq ξ ≤ R).card : ℝ)
      ≤ ((latticeBox n (Nat.floor (Real.sqrt (max R 0)))).card : ℝ) := by exact_mod_cast hsub
    _ = ((2 * Nat.floor (Real.sqrt (max R 0)) + 1 : ℕ) : ℝ) ^ n := hcard
    _ ≤ (3 * (1 + max R 0) ^ ((1 : ℝ) / 2)) ^ n :=
        pow_le_pow_left₀ (by positivity) hbase n
    _ = (3 : ℝ) ^ n * ((1 + max R 0) ^ ((1 : ℝ) / 2)) ^ n := mul_pow _ _ _
    _ = (3 : ℝ) ^ n * (1 + max R 0) ^ ((n : ℝ) / 2) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        ring_nf

/-! ### Part 2: Curved Weyl eigenvalue counting bound via Gårding comparison -/

/-- Orthogonal projection `L2Form n k →ₗ[ℝ] (FormIdx n k × latticeBox n B → ℝ)`
onto frequencies with `freqBracketSq ξ ≤ R`. -/
def lowFreqCoords (n k _B : ℕ) (S : Finset (Freq n)) :
    L2Form n k →ₗ[ℝ] ((FormIdx n k × {ξ : Freq n // ξ ∈ S}) → ℂ) where
  toFun ω p := (ω.ofLp p.1).coeff p.2.1
  map_add' _ _ := by funext p; rfl
  map_smul' _ _ := by funext p; rfl

/-- Real-dimension upper bound on any finite-dimensional subspace `V ⊆ H¹(𝕋ⁿ; Λ^k)`
satisfying the Rayleigh bound `‖u‖²_{H¹} ≤ M ‖u‖²_{L²}`:
`dim V ≤ 2 * (n.choose k) * #{ξ | freqBracketSq ξ ≤ 2 M}`. -/
theorem finrank_le_of_sobolev_rayleigh {n k : ℕ} {M : ℝ} (hM : 0 < M)
    (V : Submodule ℝ (SobolevForm n k 1))
    (hray : ∀ u ∈ V, ‖u‖ ^ 2 ≤ M * ‖flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2) :
    Module.finrank ℝ V ≤
      2 * (n.choose k) *
        ((latticeBox n (Nat.floor (Real.sqrt (max (2 * M) 0)))).filter
          fun ξ => freqBracketSq ξ ≤ 2 * M).card := by
  let B : ℕ := Nat.floor (Real.sqrt (max (2 * M) 0))
  let S : Finset (Freq n) := (latticeBox n B).filter fun ξ => freqBracketSq ξ ≤ 2 * M
  let W := (FormIdx n k × {ξ : Freq n // ξ ∈ S}) → ℂ
  let φ : V →ₗ[ℝ] W := (lowFreqCoords n k B S).comp
    ((flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1)).toLinearMap.comp V.subtype)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hcoeff0 : ∀ (I : FormIdx n k) (ξ : Freq n),
        freqBracketSq ξ ≤ 2 * M → ((u.1.ofLp I).coeff ξ) = 0 := fun I ξ hξ => by
      have hmem : ξ ∈ S := Finset.mem_filter.mpr
        ⟨mem_latticeBox_of_freqBracketSq_le (le_max_right _ _)
          (hξ.trans (le_max_left _ _)), hξ⟩
      have h0 : ((flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) u.1).ofLp I).coeff ξ = 0 :=
        congrFun hu (I, ⟨ξ, hmem⟩)
      simpa [flatFormEmbed_apply, sobolevEmbed_coeff] using h0
    have hlower : 2 * M * ‖flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) u.1‖ ^ 2 ≤
        ‖u.1‖ ^ 2 := by
      rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun I _ => ?_
      have hL2 : ‖((flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) u.1).ofLp I)‖ ^ 2 =
          ∑' ξ : Freq n, ‖(u.1.ofLp I).coeff ξ‖ ^ 2 := by
        rw [SobolevScalar.norm_sq_eq_tsum]
        refine tsum_congr fun ξ => ?_
        simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevWeight_zero]
      have hterm : ∀ ξ : Freq n,
          sobolevWeight 1 ξ ^ 2 * ‖(u.1.ofLp I).coeff ξ‖ ^ 2 =
            freqBracketSq ξ * ‖(u.1.ofLp I).coeff ξ‖ ^ 2 := fun ξ => by
        rw [sobolevWeight_one_sq]
      have hH1 : ‖u.1.ofLp I‖ ^ 2 =
          ∑' ξ : Freq n, freqBracketSq ξ * ‖(u.1.ofLp I).coeff ξ‖ ^ 2 := by
        rw [SobolevScalar.norm_sq_eq_tsum]
        exact tsum_congr hterm
      rw [hL2, hH1, ← tsum_mul_left]
      have hs1 : Summable (fun ξ : Freq n => ‖(u.1.ofLp I).coeff ξ‖ ^ 2) := by
        have h := ((flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) u.1).ofLp I)
          |>.summable_weighted_norm_sq
        simpa [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevWeight_zero] using h
      have hs2 : Summable (fun ξ : Freq n => freqBracketSq ξ * ‖(u.1.ofLp I).coeff ξ‖ ^ 2) := by
        have h := (u.1.ofLp I).summable_weighted_norm_sq
        simpa [hterm] using h
      refine Summable.tsum_le_tsum (fun ξ => ?_) (hs1.mul_left (2 * M)) hs2
      by_cases hle : freqBracketSq ξ ≤ 2 * M
      · simp [hcoeff0 I ξ hle]
      · exact mul_le_mul_of_nonneg_right (le_of_not_ge hle) (sq_nonneg _)
    have hupper := hray u.1 u.2
    have hL2_0 : ‖flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) u.1‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) u.1‖]
    have hH1_0 : ‖u.1‖ = 0 := by
      have h0 : ‖u.1‖ ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp h0
    exact Subtype.ext (norm_eq_zero.mp hH1_0)
  have hdim_le := LinearMap.finrank_le_finrank_of_injective hinj
  have hdim_W : Module.finrank ℝ W = 2 * (n.choose k) * S.card := by
    have hc : Module.finrank ℝ ℂ = 2 := by
      simpa using Module.finrank_eq_card_basis Complex.basisOneI
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, card_formIdx, Fintype.card_coe, hc, smul_eq_mul]
    ring
  rw [hdim_W] at hdim_le
  exact hdim_le

/-- Eigenvalue counting function `N_{g,k}(Λ) = #{j | λ_j ≤ Λ}` for `Δ_{g,k}`. -/
def curvedWeylCount {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) (Λ : ℝ) : ℕ :=
  ((curvedHodgeSpectrum g k).finite_le Λ).toFinset.card

/-- **Curved Weyl eigenvalue counting bound**: for every uniformly elliptic Lipschitz metric
`g` on `𝕋ⁿ` and every degree `k`, there exists `C_g > 0` such that
`N_{g,k}(Λ) ≤ C_g (1 + Λ)^{n/2}` for all `Λ ≥ 0`. -/
theorem curved_weyl_counting_bound {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 0 ≤ Λ →
      (curvedWeylCount g k Λ : ℝ) ≤ C * (1 + Λ) ^ ((n : ℝ) / 2) := by
  classical
  let S := curvedHodgeSpectrum g k
  obtain ⟨cG, CG, hcG, hCG, hgarding⟩ := curved_garding_ineq g k.1
  let hiM : ℝ := metricHi g.c₀ g.C₀ n k.1
  have hhiM : 0 < hiM := metricHi_pos g.hc₀ g.hle n k.1
  let α : ℝ := max (1 + CG) 1 * hiM / cG
  have hα : 0 < α := by positivity
  let C : ℝ := (2 * (n.choose k.1) : ℝ) * (3 : ℝ) ^ n * (1 + 2 * α) ^ ((n : ℝ) / 2)
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun Λ hΛ => ?_⟩
  let F : Finset S.ι := (S.finite_le Λ).toFinset
  let M : ℝ := α * (1 + Λ)
  have hM : 0 < M := mul_pos hα (by linarith)
  -- Embed span {e_j | j ∈ F} into SobolevForm n k.1 1 via Gaffney regularity
  let equivH1 := curvedDomBothEquivH1 g k
  let eDom : S.ι → (curvedSegment g.toRoughMetric k).DomBoth :=
    fun j => ⟨S.basis j, (S.basis_mem_dom j).1, (S.basis_mem_dom j).2⟩
  let toH1 : (F → ℝ) →ₗ[ℝ] SobolevForm n k.1 1 :=
    { toFun := fun c => equivH1 (∑ j : F, c j • eDom j.1)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
          RingHom.id_apply] }
  have htoH1_inj : Function.Injective toH1 := by
    intro c₁ c₂ heq
    have hd : ∑ j : F, c₁ j • eDom j.1 = ∑ j : F, c₂ j • eDom j.1 :=
      equivH1.injective heq
    have hsum_val : ∀ (s : Finset F) (f : F → (curvedSegment g.toRoughMetric k).DomBoth),
        (∑ j ∈ s, f j).val = ∑ j ∈ s, (f j).val := fun s f => by
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, HilbertComplexAt.DomBoth.val_add, ih]
    have hval : ∑ j : F, c₁ j • S.basis j.1 = ∑ j : F, c₂ j • S.basis j.1 := by
      have h := congrArg HilbertComplexAt.DomBoth.val hd
      rw [hsum_val, hsum_val] at h
      simpa only [HilbertComplexAt.DomBoth.val_smul, eDom] using h
    funext j
    have hr := congrArg (fun u => S.basis.repr u j.1) hval
    simp only [map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hr
    have hbasis : ∀ x : F, S.basis.repr (S.basis x.1) j.1 = if x = j then 1 else 0 := fun x => by
      rw [S.basis.repr_apply_apply, orthonormal_iff_ite.mp S.basis.orthonormal]
      by_cases hx : x = j
      · subst hx; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hne : j.1 ≠ x.1 := fun h => hx (Subtype.ext h.symm)
        rw [ite_eq_right hne, ite_eq_right hx]
    simp_rw [hbasis] at hr
    simpa using hr
  let V : Submodule ℝ (SobolevForm n k.1 1) := LinearMap.range toH1
  have : FiniteDimensional ℝ V := Module.Finite.range toH1
  have hray : ∀ u ∈ V, ‖u‖ ^ 2 ≤ M * ‖flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) u‖ ^ 2 := by
    rintro _ ⟨c, rfl⟩
    let v : (curvedSegment g.toRoughMetric k).DomBoth := ∑ j : F, c j • eDom j.1
    have hemb : flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) (equivH1 v) = v.val.ofFlat := by
      have h := congrArg (fun x => x.val.ofFlat) (equivH1.symm_apply_apply v)
      exact h
    have hgd := hgarding (equivH1 v)
    have hsum_val : ∀ (s : Finset F) (f : F → (curvedSegment g.toRoughMetric k).DomBoth),
        (∑ j ∈ s, f j).val = ∑ j ∈ s, (f j).val := fun s f => by
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, HilbertComplexAt.DomBoth.val_add, ih]
    have hdir_eq :
        ‖v.d₁App‖ ^ 2 + ‖v.d₀StarApp‖ ^ 2 =
          ∑ j : F, S.eigVal j.1 * (c j) ^ 2 := by
      have hsum_d1 : ∀ (s : Finset F) (f : F → (curvedSegment g.toRoughMetric k).DomBoth),
          (∑ j ∈ s, f j).d₁App = ∑ j ∈ s, (f j).d₁App := fun s f => by
        induction s using Finset.induction_on with
        | empty => exact HilbertComplexAt.DomBoth.d₁App_zero
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, HilbertComplexAt.DomBoth.d₁App_add, ih]
      have hsum_d0 : ∀ (s : Finset F) (f : F → (curvedSegment g.toRoughMetric k).DomBoth),
          (∑ j ∈ s, f j).d₀StarApp = ∑ j ∈ s, (f j).d₀StarApp := fun s f => by
        induction s using Finset.induction_on with
        | empty => exact HilbertComplexAt.DomBoth.d₀StarApp_zero
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, HilbertComplexAt.DomBoth.d₀StarApp_add,
            ih]
      have hd1 : v.d₁App = ∑ j : F, c j • (eDom j.1).d₁App := by
        dsimp only [v]; rw [hsum_d1]
        exact Finset.sum_congr rfl fun j _ => HilbertComplexAt.DomBoth.d₁App_smul _ _
      have hpair : ∀ i j : F,
          ⟪(eDom i.1).d₁App, (eDom j.1).d₁App⟫ +
          ⟪(eDom i.1).d₀StarApp, (eDom j.1).d₀StarApp⟫ =
          if i = j then S.eigVal i.1 else 0 := fun i j => by
        rw [S.weak_laplacian_basis i.1 (eDom j.1)]
        change S.eigVal i.1 * ⟪S.basis i.1, S.basis j.1⟫ = _
        have ho := orthonormal_iff_ite.mp S.basis.orthonormal i.1 j.1
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, S.basis.orthonormal.1 i.1,
            one_pow, mul_one]
        · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
          rw [ite_eq_right hij, ho, ite_eq_right hne, mul_zero]
      calc ‖v.d₁App‖ ^ 2 + ‖v.d₀StarApp‖ ^ 2
          = ⟪v.d₁App, v.d₁App⟫ + ⟪v.d₀StarApp, v.d₀StarApp⟫ := by
            rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        _ = ∑ i : F, ∑ j : F, c i * c j *
              (⟪(eDom i.1).d₁App, (eDom j.1).d₁App⟫ +
               ⟪(eDom i.1).d₀StarApp, (eDom j.1).d₀StarApp⟫) := by
            have hd0 : v.d₀StarApp = ∑ j : F, c j • (eDom j.1).d₀StarApp := by
              dsimp only [v]; rw [hsum_d0]
              exact Finset.sum_congr rfl fun j _ => HilbertComplexAt.DomBoth.d₀StarApp_smul _ _
            rw [hd1, hd0, sum_inner, sum_inner, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_sum, inner_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [inner_smul_left, inner_smul_right, conj_trivial]
            ring
        _ = ∑ i : F, S.eigVal i.1 * (c i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [hpair]; simp [sq, mul_comm]
    have hnorm_v : ‖v.val‖ ^ 2 = ∑ j : F, (c j) ^ 2 := by
      have hval : v.val = ∑ j : F, c j • S.basis j.1 := by
        dsimp only [v]; rw [hsum_val]
        exact Finset.sum_congr rfl fun j _ => HilbertComplexAt.DomBoth.val_smul _ _
      rw [hval, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
          S.basis.orthonormal.1 i.1, one_pow, mul_one, sq]
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h => hji.symm (Subtype.ext h)
        rw [inner_smul_left, inner_smul_right, conj_trivial,
          (orthonormal_iff_ite.mp S.basis.orthonormal) i.1 j.1, ite_eq_right hne, mul_zero,
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hdir_le : ‖v.d₁App‖ ^ 2 + ‖v.d₀StarApp‖ ^ 2 ≤ Λ * ‖v.val‖ ^ 2 := by
      rw [hdir_eq, hnorm_v, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : S.eigVal j.1 ≤ Λ := (S.finite_le Λ).mem_toFinset.mp j.2
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hnorm_hi : ‖v.val‖ ^ 2 ≤ hiM * ‖v.val.ofFlat‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, CurvedL2Form.inner_def]
      exact (metricOp_quad_bounds g.toRoughMetric k.1 v.val.ofFlat).2
    have hgd' : cG * ‖equivH1 v‖ ^ 2 ≤ ‖v.d₁App‖ ^ 2 + ‖v.d₀StarApp‖ ^ 2 + CG * ‖v.val‖ ^ 2 := by
      have h1_eq : ∀ (x y : CurvedL2Form g.toRoughMetric k.1)
          (hx : x ∈ (curvedDOp g.toRoughMetric k.1).domain)
          (hy : y ∈ (curvedSegment g.toRoughMetric k).d₁.domain),
          x = y → curvedDOp g.toRoughMetric k.1 ⟨x, hx⟩ =
            (curvedSegment g.toRoughMetric k).d₁ ⟨y, hy⟩ := by
        rintro x _ hx hy rfl; rfl
      have hvl : (⟨flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) (equivH1 v)⟩ :
          CurvedL2Form g.toRoughMetric k.1) = v.val := CurvedL2Form.ext hemb
      have hval_norm : ‖(⟨flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) (equivH1 v)⟩ :
          CurvedL2Form g.toRoughMetric k.1)‖ = ‖v.val‖ := congrArg norm hvl
      have hd1_norm : ‖curvedDOp g.toRoughMetric k.1
          ⟨⟨flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) (equivH1 v)⟩,
            flatFormEmbed_mem_curvedDOp g k.1 (equivH1 v)⟩‖ = ‖v.d₁App‖ :=
        congrArg norm (h1_eq _ _ _ v.mem₁ hvl)
      have hgd_val := hgd
      dsimp only at hgd_val
      cases k with | mk kv hkv =>
        cases kv with
        | zero =>
          dsimp only at hgd_val hd1_norm hval_norm ⊢
          have hv0 : v.d₀StarApp = 0 := by
            change _ = (0 : BotgeAnalysis2Lean.Flat.FlatZeroSpace)
            exact Subsingleton.elim _ _
          rw [hv0, norm_zero, zero_pow two_ne_zero, add_zero]
          have hnorm0 : ‖(0 : CurvedL2Form g.toRoughMetric 0)‖ ^ 2 = 0 := by simp
          rw [hnorm0, add_zero] at hgd_val
          rw [hd1_norm, hval_norm] at hgd_val
          exact hgd_val
        | succ k' =>
          have h0_eq : ∀ (x y : CurvedL2Form g.toRoughMetric (k' + 1))
              (hx : x ∈ (curvedDOp g.toRoughMetric k')†.domain)
              (hy : y ∈ (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀†.domain),
              x = y → (curvedDOp g.toRoughMetric k')† ⟨x, hx⟩ =
                (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨y, hy⟩ := by
            rintro x _ hx hy rfl; rfl
          have hd0_norm : ‖(curvedDOp g.toRoughMetric k')†
              ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) (equivH1 v)⟩,
                flatFormEmbed_mem_curvedDOp_adjoint g k' (equivH1 v)⟩‖ = ‖v.d₀StarApp‖ :=
            congrArg norm (h0_eq _ _ _ v.mem₀Star (CurvedL2Form.ext hemb))
          dsimp only at hgd_val hd1_norm hval_norm hd0_norm ⊢
          rw [hd1_norm, hd0_norm, hval_norm] at hgd_val
          exact hgd_val
    have hstep1 : cG * ‖equivH1 v‖ ^ 2 ≤ (Λ + CG) * hiM * ‖v.val.ofFlat‖ ^ 2 := by
      nlinarith [hgd', hdir_le, hnorm_hi, hΛ, hCG, hhiM]
    have hstep2 : (Λ + CG) * hiM ≤ cG * M := by
      dsimp only [M, α]
      have hle : Λ + CG ≤ max (1 + CG) 1 * (1 + Λ) := by
        nlinarith [le_max_left (1 + CG) 1, le_max_right (1 + CG) 1, hΛ, hCG]
      have hc : cG * (max (1 + CG) 1 * hiM / cG * (1 + Λ)) =
          max (1 + CG) 1 * (1 + Λ) * hiM := by field_simp [hcG.ne']
      rw [hc]
      exact mul_le_mul_of_nonneg_right hle hhiM.le
    change ‖equivH1 v‖ ^ 2 ≤ M * ‖flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) (equivH1 v)‖ ^ 2
    rw [hemb]
    have hsq_nn : 0 ≤ ‖v.val.ofFlat‖ ^ 2 := sq_nonneg _
    nlinarith [hstep1, hstep2, hcG, hsq_nn]
  have hdim_F : F.card = Module.finrank ℝ V := by
    have e : (F → ℝ) ≃ₗ[ℝ] V := LinearEquiv.ofInjective toH1 htoH1_inj
    rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  have hbound := finrank_le_of_sobolev_rayleigh hM V hray
  rw [← hdim_F] at hbound
  have hlat := card_freqBracketSq_le_bound n (2 * M)
  have hM_le : 1 + max (2 * M) 0 ≤ (1 + 2 * α) * (1 + Λ) := by
    rw [max_eq_left (by positivity : 0 ≤ 2 * M)]
    dsimp only [M]; nlinarith [hα, hΛ]
  have hpow_le : (1 + max (2 * M) 0) ^ ((n : ℝ) / 2) ≤
      (1 + 2 * α) ^ ((n : ℝ) / 2) * (1 + Λ) ^ ((n : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) hM_le (by positivity)
  calc (F.card : ℝ)
      ≤ (2 * (n.choose k.1) : ℝ) *
          (((latticeBox n (Nat.floor (Real.sqrt (max (2 * M) 0)))).filter
            fun ξ => freqBracketSq ξ ≤ 2 * M).card : ℝ) := by exact_mod_cast hbound
    _ ≤ (2 * (n.choose k.1) : ℝ) * ((3 : ℝ) ^ n * (1 + max (2 * M) 0) ^ ((n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hlat (by positivity)
    _ ≤ (2 * (n.choose k.1) : ℝ) *
          ((3 : ℝ) ^ n * ((1 + 2 * α) ^ ((n : ℝ) / 2) * (1 + Λ) ^ ((n : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          (by positivity)
    _ = C * (1 + Λ) ^ ((n : ℝ) / 2) := by dsimp only [C]; ring
    _ ≤ max C 1 * (1 + Λ) ^ ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ### Part 3: Trace-class summability of `e^{-t Δ_{g,k}}` for `t > 0` -/

/-- **Trace-class heat operator**: for every uniformly elliptic Lipschitz metric `g`, degree `k`,
and `t > 0`, `∑_j e^{-t λ_j} < ∞`. -/
theorem summable_heat_eigVal {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1))
    {t : ℝ} (ht : 0 < t) :
    Summable (fun j : (curvedHodgeSpectrum g k).ι =>
      Real.exp (-t * (curvedHodgeSpectrum g k).eigVal j)) := by
  classical
  let S := curvedHodgeSpectrum g k
  obtain ⟨C, hC, hweyl⟩ := curved_weyl_counting_bound g k
  -- Decompose into integer shells m ≤ λ_j < m + 1
  have hshell_le : ∀ m : ℕ,
      (((S.finite_le (m + 1 : ℝ)).toFinset.card : ℝ) * Real.exp (-t * (m : ℝ))) ≤
      C * ((m + 2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-t * (m : ℝ))) := fun m => by
    have h := hweyl (m + 1 : ℝ) (by positivity)
    rw [show 1 + (m + 1 : ℝ) = (m + 2 : ℝ) by ring] at h
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-t * (m : ℝ))).le
    change (curvedWeylCount g k (m + 1 : ℝ) : ℝ) * Real.exp (-t * (m : ℝ)) ≤ _
    linarith
  have hgeom_sum : Summable (fun m : ℕ =>
      C * ((m + 2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-t * (m : ℝ)))) := by
    refine Summable.mul_left C ?_
    have hr_pos : 0 < Real.exp (-t / 2) := Real.exp_pos _
    have hr_lt : Real.exp (-t / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    -- Bound (m+2)^{n/2} * exp(-t m) ≤ (m+2)^n * exp(-t m) = O(exp(-t m / 2))
    have hpol : Summable (fun m : ℕ => (m + 2 : ℝ) ^ n * Real.exp (-t * (m : ℝ))) := by
      have h1 : Summable (fun m : ℕ => ((m : ℝ) ^ n) * (Real.exp (-t)) ^ m) :=
        summable_pow_mul_geometric_of_norm_lt_one n (by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_lt_one_iff.mpr (by linarith))
      have h2 := h1.comp_injective (fun a b (h : a + 2 = b + 2) => by omega)
      have heq : (fun m : ℕ => (m + 2 : ℝ) ^ n * Real.exp (-t * (m : ℝ))) =
          fun m : ℕ => Real.exp (2 * t) * (((m + 2 : ℕ) : ℝ) ^ n * (Real.exp (-t)) ^ (m + 2)) :=
        funext fun m => by
          have hexp : (Real.exp (-t)) ^ (m + 2) = Real.exp (-(t * (m : ℝ)) - 2 * t) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [hexp, show -t * (m : ℝ) = -(t * (m : ℝ)) by ring]
          have : Real.exp (2 * t) * Real.exp (-(t * (m : ℝ)) - 2 * t) =
              Real.exp (-(t * (m : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (m + 2 : ℝ) ^ n * Real.exp (-(t * (m : ℝ)))
              = (m + 2 : ℝ) ^ n * (Real.exp (2 * t) * Real.exp (-(t * (m : ℝ)) - 2 * t)) := by
                rw [this]
            _ = Real.exp (2 * t) * (((m + 2 : ℕ) : ℝ) ^ n * Real.exp (-(t * (m : ℝ)) - 2 * t)) := by
                push_cast; ring
      rw [heq]; exact h2.mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hpol
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by
      linarith [Nat.cast_nonneg (α := ℝ) n])
  -- Use summable_of_sum_le: for any finset F, bound ∑_{j ∈ F} e^{-t λ_j} by ∑'_m shell_m
  refine summable_of_sum_le (c := ∑' m : ℕ,
      C * ((m + 2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-t * (m : ℝ)))) (fun _ => (Real.exp_pos _).le)
      fun F => ?_
  by_cases hF : F.Nonempty
  · let M : ℕ := Nat.ceil (F.sup' hF S.eigVal)
    have hpart : ∑ j ∈ F, Real.exp (-t * S.eigVal j) ≤
        ∑ m ∈ Finset.range (M + 1),
          ((S.finite_le (m + 1 : ℝ)).toFinset.card : ℝ) * Real.exp (-t * (m : ℝ)) := by
      let B : ℕ → Finset S.ι := fun m =>
        (S.finite_le (m + 1 : ℝ)).toFinset.filter fun j => (m : ℝ) ≤ S.eigVal j
      have hsub : F ⊆ (Finset.range (M + 1)).biUnion B := fun j hj => by
        let m := Nat.floor (S.eigVal j)
        have hm_le : m ≤ M := by
          have h1 : (m : ℝ) ≤ S.eigVal j := Nat.floor_le (S.eigVal_nonneg j)
          have h2 : S.eigVal j ≤ (M : ℝ) := (Finset.le_sup' S.eigVal hj).trans (Nat.le_ceil _)
          exact_mod_cast h1.trans h2
        exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le),
          Finset.mem_filter.mpr
            ⟨(S.finite_le (m + 1 : ℝ)).mem_toFinset.mpr
              (Nat.lt_floor_add_one (S.eigVal j)).le,
             Nat.floor_le (S.eigVal_nonneg j)⟩⟩
      have hbiUnion_le : ∀ s : Finset ℕ,
          ∑ j ∈ s.biUnion B, Real.exp (-t * S.eigVal j) ≤
            ∑ m ∈ s, ∑ j ∈ B m, Real.exp (-t * S.eigVal j) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hunion :
              ∑ j ∈ B a ∪ s'.biUnion B, Real.exp (-t * S.eigVal j) ≤
                ∑ j ∈ B a, Real.exp (-t * S.eigVal j) +
                ∑ j ∈ s'.biUnion B, Real.exp (-t * S.eigVal j) := by
            have := Finset.sum_union_inter (s₁ := B a) (s₂ := s'.biUnion B)
              (f := fun j => Real.exp (-t * S.eigVal j))
            have hnn : 0 ≤ ∑ j ∈ B a ∩ s'.biUnion B, Real.exp (-t * S.eigVal j) :=
              Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
            linarith
          linarith
      calc ∑ j ∈ F, Real.exp (-t * S.eigVal j)
          ≤ ∑ j ∈ (Finset.range (M + 1)).biUnion B, Real.exp (-t * S.eigVal j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
        _ ≤ ∑ m ∈ Finset.range (M + 1), ∑ j ∈ B m, Real.exp (-t * S.eigVal j) :=
            hbiUnion_le (Finset.range (M + 1))
        _ ≤ ∑ m ∈ Finset.range (M + 1),
              ((S.finite_le (m + 1 : ℝ)).toFinset.card : ℝ) * Real.exp (-t * (m : ℝ)) := by
            refine Finset.sum_le_sum fun m _ => ?_
            calc ∑ j ∈ B m, Real.exp (-t * S.eigVal j)
                ≤ ∑ _ ∈ B m, Real.exp (-t * (m : ℝ)) :=
                  Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr
                    (by nlinarith [(Finset.mem_filter.mp hj).2, ht])
              _ = ((B m).card : ℝ) * Real.exp (-t * (m : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((S.finite_le (m + 1 : ℝ)).toFinset.card : ℝ) * Real.exp (-t * (m : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (by
                      dsimp only [B]
                      exact_mod_cast (Finset.card_filter_le
                        (S.finite_le (m + 1 : ℝ)).toFinset fun j => (m : ℝ) ≤ S.eigVal j))
                    (Real.exp_pos _).le
    calc ∑ j ∈ F, Real.exp (-t * S.eigVal j)
        ≤ ∑ m ∈ Finset.range (M + 1),
            C * ((m + 2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-t * (m : ℝ))) :=
          hpart.trans (Finset.sum_le_sum fun m _ => hshell_le m)
      _ ≤ ∑' m : ℕ, C * ((m + 2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-t * (m : ℝ))) :=
          hgeom_sum.sum_le_tsum _ fun _ _ => by positivity
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
    exact tsum_nonneg fun _ => by positivity

end BotgeAnalysis2Lean.Frontiers
