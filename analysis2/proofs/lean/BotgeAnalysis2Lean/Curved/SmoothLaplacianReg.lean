/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.SmoothBootstrap

/-!
# Tier C (Part 2b): Second-order elliptic regularity for `Δ_{g,k}`

For any uniformly elliptic `ℤⁿ`-periodic smooth (`C^∞`) Riemannian metric `g`, proves the
explicit order-2 commutator operator `laplacianCommOp` and all-order second-order elliptic
regularity (`curved_laplacian_regularity`: `Δ_{g,k} ω = η ∈ H^m ⟹ ω ∈ H^{m+2}`).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators ENNReal
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Core
open BotgeAnalysis2Lean.Flat

/-! ### Part 3: Second-order elliptic regularity for `Δ_{g,k}` (`H^m → H^{m+2}`) -/

/-- Strong application predicate for the curved Hodge Laplacian `Δ_{g,k} ω = η`. -/
def IsCurvedLaplacianApp {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1))
    (ω η : CurvedL2Form g k.1) : Prop :=
  ∃ (hdom : ω ∈ (curvedSegment g k).d₁.domain ∧ ω ∈ (curvedSegment g k).d₀†.domain)
    (hd1 : (curvedSegment g k).d₁ ⟨ω, hdom.1⟩ ∈ (curvedSegment g k).d₁†.domain)
    (hd0 : (curvedSegment g k).d₀† ⟨ω, hdom.2⟩ ∈ (curvedSegment g k).d₀.domain),
    η = (curvedSegment g k).d₀ ⟨(curvedSegment g k).d₀† ⟨ω, hdom.2⟩, hd0⟩ +
      (curvedSegment g k).d₁† ⟨(curvedSegment g k).d₁ ⟨ω, hdom.1⟩, hd1⟩

private theorem curved_im0_orth_im1Star {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1))
    (x : (curvedSegment g k).d₀.domain) (y : (curvedSegment g k).d₁†.domain) :
    ⟪(curvedSegment g k).d₀ x, (curvedSegment g k).d₁† y⟫ = 0 := by
  have hfa := LinearPMap.adjoint_isFormalAdjoint (curvedSegment g k).d₁_dense y
    ⟨(curvedSegment g k).d₀ x, ((curvedSegment g k).comp_zero x).1⟩
  rw [real_inner_comm, hfa, ((curvedSegment g k).comp_zero x).2, inner_zero_right]

private theorem curved_d0Star_comp_zero {n : ℕ} (g : RoughMetric n) (k' : ℕ) (hkm : k' + 1 < n + 1)
    (ω : (curvedSegment g ⟨k' + 1, hkm⟩).d₀†.domain) :
    (curvedSegment g ⟨k' + 1, hkm⟩).d₀† ω ∈ (curvedSegment g ⟨k', Nat.lt_of_succ_lt hkm⟩).d₀†.domain
      ∧ ∀ h : (curvedSegment g ⟨k' + 1, hkm⟩).d₀† ω ∈
          (curvedSegment g ⟨k', Nat.lt_of_succ_lt hkm⟩).d₀†.domain,
        (curvedSegment g ⟨k', Nat.lt_of_succ_lt hkm⟩).d₀† ⟨(curvedSegment g ⟨k' + 1, hkm⟩).d₀† ω, h⟩
          = 0 := by
  have hk' : k' < n + 1 := Nat.lt_of_succ_lt hkm
  have horth : ∀ z : (curvedSegment g ⟨k', hk'⟩).d₀.domain,
      ⟪(0 : curvedDegPred g ⟨k', hk'⟩), z.1⟫ =
        ⟪(curvedSegment g ⟨k' + 1, hkm⟩).d₀† ω, (curvedSegment g ⟨k', hk'⟩).d₀ z⟫ := fun z => by
    rw [inner_zero_left]
    have hcz := (curvedSegment g ⟨k', hk'⟩).comp_zero z
    have hfa := LinearPMap.adjoint_isFormalAdjoint (curvedSegment g ⟨k' + 1, hkm⟩).d₀_dense ω
      ⟨(curvedSegment g ⟨k', hk'⟩).d₀ z, hcz.1⟩
    have hz' : (curvedSegment g ⟨k' + 1, hkm⟩).d₀
        ⟨(curvedSegment g ⟨k', hk'⟩).d₀ z, hcz.1⟩ = 0 := hcz.2
    rw [hfa, hz', inner_zero_right]
  have hmem := LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, horth⟩
  exact ⟨hmem, fun h => LinearPMap.adjoint_apply_eq (curvedSegment g ⟨k', hk'⟩).d₀_dense
    ⟨_, h⟩ horth⟩

theorem curvedSmoothLaplacian_embed_L2 {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) (s : ℕ)
    (ω : SobolevForm n k.1 ((s + 2 : ℕ) : ℝ)) :
    flatFormEmbed n k.1 (Nat.cast_nonneg s) (curvedSmoothLaplacian g k.1 s ω) =
      flatFormEmbed n k.1 (Nat.cast_nonneg 0)
        (curvedSmoothLaplacian g k.1 0
          (flatFormEmbed n k.1 (by push_cast; linarith : ((0 + 2 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ))
            ω)) := by
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
    unfold curvedSmoothLaplacian
    simp only [ContinuousLinearMap.comp_apply]
    have h1 := curvedSmoothCodiff_embed g 0 0 s (Nat.zero_le s)
      (flatD n 0 ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith) ω)
    rw [← flatFormEmbed_trans (Nat.cast_nonneg 0) (Nat.cast_le.mpr (Nat.zero_le s)), h1,
      flatD_embed_nat (s := 1) (t := s + 1) (by omega) ω]
  | succ k' =>
    unfold curvedSmoothLaplacian
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
    congr 1
    · rw [← flatFormEmbed_trans (Nat.cast_nonneg 0) (Nat.cast_le.mpr (Nat.zero_le s)),
        flatD_embed_nat (s := 0) (t := s) (Nat.zero_le s)]
      congr 1
      have h1 := curvedSmoothCodiff_embed g k' 1 (s + 1) (by omega) ω
      rw [h1]
    · have h1 := curvedSmoothCodiff_embed g (k' + 1) 0 s (Nat.zero_le s)
        (flatD n (k' + 1) ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith) ω)
      rw [← flatFormEmbed_trans (Nat.cast_nonneg 0) (Nat.cast_le.mpr (Nat.zero_le s)), h1,
        flatD_embed_nat (s := 1) (t := s + 1) (by omega) ω]

theorem curvedSmoothLaplacian_isApp {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) (s : ℕ)
    (ω : SobolevForm n k.1 ((s + 2 : ℕ) : ℝ)) :
    IsCurvedLaplacianApp g.toRoughMetric k
      ⟨flatFormEmbed n k.1 (Nat.cast_nonneg (s + 2)) ω⟩
      ⟨flatFormEmbed n k.1 (Nat.cast_nonneg s) (curvedSmoothLaplacian g k.1 s ω)⟩ := by
  have hω_d1 : (⟨flatFormEmbed n k.1 (Nat.cast_nonneg (s + 2)) ω⟩ :
      CurvedL2Form g.toRoughMetric k.1) ∈ (curvedSegment g.toRoughMetric k).d₁.domain :=
    flatFormEmbed_mem_curvedDOp_nat g (by omega) ω
  have hd1_val : ((curvedSegment g.toRoughMetric k).d₁ ⟨_, hω_d1⟩).ofFlat =
      flatFormEmbed n (k.1 + 1) (Nat.cast_nonneg (s + 1))
        (flatD n k.1 ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith) ω) :=
    curvedDOp_apply_embed_nat g ω
  have hd1_mem : (curvedSegment g.toRoughMetric k).d₁ ⟨_, hω_d1⟩ ∈
      (curvedSegment g.toRoughMetric k).d₁†.domain := by
    have heq : (curvedSegment g.toRoughMetric k).d₁ ⟨_, hω_d1⟩ =
        ⟨flatFormEmbed n (k.1 + 1) (Nat.cast_nonneg (s + 1))
          (flatD n k.1 ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith) ω)⟩ :=
      CurvedL2Form.ext hd1_val
    rw [heq]; exact flatFormEmbed_mem_curvedDOp_adjoint_nat g (by omega) _
  have hd1_s_val : ((curvedSegment g.toRoughMetric k).d₁† ⟨_, hd1_mem⟩).ofFlat =
      flatFormEmbed n k.1 (Nat.cast_nonneg s) (curvedSmoothCodiff g k.1 s
        (flatD n k.1 ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith) ω)) := by
    have hcs := curvedSmoothCodiff_eq_adjoint g k.1 s
      (flatD n k.1 ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith) ω)
    rw [hcs]; congr 1
    change (curvedDOp g.toRoughMetric k.1)† ⟨_, hd1_mem⟩ = (curvedDOp g.toRoughMetric k.1)† ⟨_, _⟩
    congr 1; exact Subtype.ext (CurvedL2Form.ext hd1_val)
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
    have hω_d0 : (⟨flatFormEmbed n 0 (Nat.cast_nonneg (s + 2)) ω⟩ :
        CurvedL2Form g.toRoughMetric 0) ∈ (curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₀†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun x => by
        rw [inner_zero_left]; change 0 = ⟪_, (0 : CurvedL2Form g.toRoughMetric 0)⟫
        rw [inner_zero_right]⟩
    have hd0_mem : (curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₀† ⟨_, hω_d0⟩ ∈
        (curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₀.domain := trivial
    refine ⟨⟨hω_d1, hω_d0⟩, hd1_mem, hd0_mem, CurvedL2Form.ext ?_⟩
    have hz : (curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₀ ⟨_, hd0_mem⟩ = 0 := rfl
    rw [hz, zero_add, hd1_s_val]; rfl
  | succ k' =>
    have hω_d0 : (⟨flatFormEmbed n (k' + 1) (Nat.cast_nonneg (s + 2)) ω⟩ :
        CurvedL2Form g.toRoughMetric (k' + 1)) ∈
        (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀†.domain :=
      flatFormEmbed_mem_curvedDOp_adjoint_nat g (by omega) ω
    have hd0_val : ((curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨_, hω_d0⟩).ofFlat =
        flatFormEmbed n k' (Nat.cast_nonneg (s + 1)) (curvedSmoothCodiff g k' (s + 1) ω) :=
      (curvedSmoothCodiff_eq_adjoint g k' (s + 1) ω).symm
    have hd0_mem : (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨_, hω_d0⟩ ∈
        (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀.domain := by
      have heq : (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨_, hω_d0⟩ =
          ⟨flatFormEmbed n k' (Nat.cast_nonneg (s + 1)) (curvedSmoothCodiff g k' (s + 1) ω)⟩ :=
        CurvedL2Form.ext hd0_val
      rw [heq]; exact flatFormEmbed_mem_curvedDOp_nat g (by omega) _
    have hd0_d_val : ((curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀ ⟨_, hd0_mem⟩).ofFlat =
        flatFormEmbed n (k' + 1) (Nat.cast_nonneg s)
          (flatD n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
            (curvedSmoothCodiff g k' (s + 1) ω)) := by
      rw [← curvedDOp_apply_embed_nat g (curvedSmoothCodiff g k' (s + 1) ω)]
      congr 1
      change curvedDOp g.toRoughMetric k' ⟨_, hd0_mem⟩ = curvedDOp g.toRoughMetric k' ⟨_, _⟩
      congr 1; exact Subtype.ext (CurvedL2Form.ext hd0_val)
    refine ⟨⟨hω_d1, hω_d0⟩, hd1_mem, hd0_mem, CurvedL2Form.ext ?_⟩
    change flatFormEmbed n (k' + 1) (Nat.cast_nonneg s)
      (flatD n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
          (curvedSmoothCodiff g k' (s + 1) ω) +
        curvedSmoothCodiff g (k' + 1) s
          (flatD n (k' + 1) ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith) ω)) =
      ((curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀ ⟨_, hd0_mem⟩).ofFlat +
      ((curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁† ⟨_, hd1_mem⟩).ofFlat
    rw [map_add, hd0_d_val, hd1_s_val]

/-- Explicit order-2 commutator operator `[Δ_g, ∂_j] : H^{s+2} →L[ℝ] H^s`. -/
def laplacianCommOp {n : ℕ} (g : SmoothMetric n) :
    ∀ (k s : ℕ), Fin n → SobolevForm n k ((s + 2 : ℕ) : ℝ) →L[ℝ] SobolevForm n k (s : ℝ)
  | 0, s, j => (codiffCommOp g 0 s j).comp
      (flatD n 0 ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith))
  | k' + 1, s, j =>
      (flatD n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)).comp
        (codiffCommOp g k' (s + 1) j) +
      (codiffCommOp g (k' + 1) s j).comp
        (flatD n (k' + 1) ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith))

theorem laplacianCommOp_eq_comm {n : ℕ} (g : SmoothMetric n) (k s : ℕ) (j : Fin n)
    (ω : SobolevForm n k ((s + 3 : ℕ) : ℝ)) :
    laplacianCommOp g k s j
        (flatFormEmbed n k (by push_cast; linarith : ((s + 2 : ℕ) : ℝ) ≤ ((s + 3 : ℕ) : ℝ)) ω) =
      curvedSmoothLaplacian g k s
        (partialDerivForm n k j ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ) (by push_cast; linarith) ω) -
      partialDerivForm n k j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
        (curvedSmoothLaplacian g k (s + 1) ω) := by
  cases k with
  | zero =>
    let d := flatD n 0 ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ) (by push_cast; linarith)
    let d1 := flatD n 0 ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
    have hcomm := codiffCommOp_eq_comm g 0 s j (d ω)
    have hd_comm : d1 (partialDerivForm n 0 j ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ)
        (by push_cast; linarith) ω) =
        partialDerivForm n 1 j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith) (d ω) :=
      by
      apply WithLp.ofLp_injective 2; funext J; ext m
      rw [flatD_apply, scalarSumCoeff, partialDerivForm_coeff, flatD_apply, scalarSumCoeff,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ J.val
      · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
          partialDeriv_coeff, partialDeriv_coeff, partialDerivForm_coeff]; ring
      · rw [dite_eq_right hr, dite_eq_right hr]; simp
    have hemb : flatFormEmbed n 1
        (by push_cast; linarith : ((s + 1 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ)) (d ω) =
        d1 (flatFormEmbed n 0
          (by push_cast; linarith : ((s + 2 : ℕ) : ℝ) ≤ ((s + 3 : ℕ) : ℝ)) ω) :=
      flatD_embed_nat (s := s + 1) (t := s + 2) (by omega) ω
    change codiffCommOp g 0 s j (d1 _) =
      curvedSmoothCodiff g 0 s (d1 (partialDerivForm _ _ _ _ _ _ ω)) -
      partialDerivForm _ _ _ _ _ _ (curvedSmoothCodiff g 0 (s + 1) (d ω))
    rw [← hemb, hcomm, hd_comm]
  | succ k' =>
    let d0 := flatD n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
    let d0' := flatD n k' ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
    let d1 := flatD n (k' + 1) ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
    let d1' := flatD n (k' + 1) ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ) (by push_cast; linarith)
    have hc1 := codiffCommOp_eq_comm g k' (s + 1) j ω
    have hc2 := codiffCommOp_eq_comm g (k' + 1) s j (d1' ω)
    have hemb : flatFormEmbed n (k' + 2)
        (by push_cast; linarith : ((s + 1 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ)) (d1' ω) =
        d1 (flatFormEmbed n (k' + 1)
          (by push_cast; linarith : ((s + 2 : ℕ) : ℝ) ≤ ((s + 3 : ℕ) : ℝ)) ω) :=
      flatD_embed_nat (s := s + 1) (t := s + 2) (by omega) ω
    have hd0_comm : d0 (partialDerivForm n k' j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
        (by push_cast; linarith) (curvedSmoothCodiff g k' (s + 2) ω)) =
        partialDerivForm n (k' + 1) j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
          (d0' (curvedSmoothCodiff g k' (s + 2) ω)) := by
      apply WithLp.ofLp_injective 2; funext J; ext m
      rw [flatD_apply, scalarSumCoeff, partialDerivForm_coeff, flatD_apply, scalarSumCoeff,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ J.val
      · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
          partialDeriv_coeff, partialDeriv_coeff, partialDerivForm_coeff]; ring
      · rw [dite_eq_right hr, dite_eq_right hr]; simp
    have hd1_comm : d1 (partialDerivForm n (k' + 1) j ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ)
        (by push_cast; linarith) ω) =
        partialDerivForm n (k' + 2) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
          (d1' ω) := by
      apply WithLp.ofLp_injective 2; funext J; ext m
      rw [flatD_apply, scalarSumCoeff, partialDerivForm_coeff, flatD_apply, scalarSumCoeff,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ J.val
      · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
          partialDeriv_coeff, partialDeriv_coeff, partialDerivForm_coeff]; ring
      · rw [dite_eq_right hr, dite_eq_right hr]; simp
    change d0 (codiffCommOp g k' (s + 1) j _) + codiffCommOp g (k' + 1) s j (d1 _) =
      (d0 (curvedSmoothCodiff g k' (s + 1) (partialDerivForm _ _ _ _ _ _ ω)) +
        curvedSmoothCodiff g (k' + 1) s (d1 (partialDerivForm _ _ _ _ _ _ ω))) -
      partialDerivForm _ _ _ _ _ _ (d0' (curvedSmoothCodiff g k' (s + 2) ω) +
        curvedSmoothCodiff g (k' + 1) (s + 1) (d1' ω))
    rw [← hemb, hc1, hc2, map_sub, map_add, hd0_comm, hd1_comm]; abel

theorem laplacianCommOp_embed_nat {n : ℕ} (g : SmoothMetric n) (k s t : ℕ) (hst : s ≤ t)
    (j : Fin n) (ω : SobolevForm n k ((t + 2 : ℕ) : ℝ)) :
    flatFormEmbed n k (Nat.cast_le.mpr hst) (laplacianCommOp g k t j ω) =
      laplacianCommOp g k s j
        (flatFormEmbed n k (Nat.cast_le.mpr (Nat.add_le_add_right hst 2)) ω) := by
  cases k with
  | zero =>
    unfold laplacianCommOp
    simp only [ContinuousLinearMap.comp_apply]
    rw [codiffCommOp_embed_nat g 0 s t hst j,
      flatD_embed_nat (s := s + 1) (t := t + 1) (Nat.add_le_add_right hst 1) ω]
  | succ k' =>
    unfold laplacianCommOp
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
    congr 1
    · rw [flatD_embed_nat (s := s) (t := t) hst,
        codiffCommOp_embed_nat g k' (s + 1) (t + 1) (Nat.add_le_add_right hst 1) j]
    · rw [codiffCommOp_embed_nat g (k' + 1) s t hst j,
        flatD_embed_nat (s := s + 1) (t := t + 1) (Nat.add_le_add_right hst 1) ω]

private theorem curved_laplacian_H2 {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ω η : CurvedL2Form g.toRoughMetric k.1),
        IsCurvedLaplacianApp g.toRoughMetric k ω η →
        ∃ ω2 : SobolevForm n k.1 2,
          flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 2) ω2 = ω.ofFlat ∧
          ‖ω2‖ ≤ C * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
  obtain ⟨Cb0, hCb0_nn, hCb0⟩ := curved_domBoth_L2_lift g k
  have h1_α : ∃ Cα : ℝ, 0 ≤ Cα ∧ ∀ (α : CurvedL2Form g.toRoughMetric (k.1 + 1))
      (hα_d : α ∈ (curvedDOp g.toRoughMetric (k.1 + 1)).domain)
      (hα_0 : curvedDOp g.toRoughMetric (k.1 + 1) ⟨α, hα_d⟩ = 0)
      (hα_s : α ∈ (curvedDOp g.toRoughMetric k.1)†.domain),
      ∃ α1 : SobolevForm n (k.1 + 1) 1,
        flatFormEmbed n (k.1 + 1) (by norm_num : (0 : ℝ) ≤ 1) α1 = α.ofFlat ∧
        ‖α1‖ ≤ Cα * (‖(curvedDOp g.toRoughMetric k.1)† ⟨α, hα_s⟩‖ + ‖α‖) := by
    by_cases hlt : k.1 < n
    · obtain ⟨Ca, hCa_nn, hCa⟩ := curved_domBoth_mem_H1 g.toLipschitzMetric ⟨k.1 + 1, by omega⟩
      refine ⟨Ca, hCa_nn.le, fun α hα_d hα_0 hα_s => ?_⟩
      let x : (curvedSegment g.toRoughMetric ⟨k.1 + 1, by omega⟩).DomBoth := ⟨α, hα_d, hα_s⟩
      obtain ⟨α1, he, hbd⟩ := hCa x
      refine ⟨α1, he, hbd.trans (mul_le_mul_of_nonneg_left ?_ hCa_nn.le)⟩
      have hsq : ‖x‖ ^ 2 ≤ (‖x.d₀StarApp‖ + ‖α‖) ^ 2 := by
        rw [HilbertComplexAt.DomBoth.norm_sq_def]
        have hz : x.d₁App = 0 := hα_0
        rw [hz, norm_zero, zero_pow (by norm_num)]
        nlinarith [norm_nonneg x.d₀StarApp, norm_nonneg α]
      exact le_of_sq_le_sq hsq (by positivity)
    · refine ⟨0, le_rfl, fun α _ _ _ => ?_⟩
      have hsub : Subsingleton (L2Form n (k.1 + 1)) :=
        ⟨fun a b => WithLp.ofLp_injective 2 (funext fun (I : FormIdx n (k.1 + 1)) => by
          have hc := Finset.card_le_univ I.val
          rw [I.prop, Fintype.card_fin] at hc; omega)⟩
      exact ⟨0, hsub.elim _ _, by simp⟩
  obtain ⟨Cα, hCα_nn, hα_reg⟩ := h1_α
  cases k with
  | mk kv hkv =>
    cases kv with
    | zero =>
      let hi_k := Real.sqrt (metricHi g.c₀ g.C₀ n 0)
      let lo_1 := Real.sqrt (metricLo g.c₀ g.C₀ n 1)
      have hlo1_pos : 0 < lo_1 := Real.sqrt_pos.mpr (metricLo_pos g.hc₀ g.hle n 1)
      let ratio : ℝ := hi_k / lo_1
      have hratio_nn : 0 ≤ ratio := by positivity
      obtain ⟨CF, hCF_nn, hCF⟩ := curved_firstOrder_bootstrap_zero g 1
      let C : ℝ := CF * (2 * Cα * hi_k + Cb0 * (1 + ratio))
      refine ⟨C, by positivity, fun ω η ⟨⟨hω1, hω0⟩, hd1, hd0, hη⟩ => ?_⟩
      have hds0 : (curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₀† ⟨ω, hω0⟩ = 0 :=
        Subsingleton.elim (α := FlatZeroSpace) _ _
      have hd0_z : (curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₀ ⟨_, hd0⟩ = 0 := rfl
      have hη_eq : η = (curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁† ⟨_, hd1⟩ := by
        rw [hη, hd0_z, zero_add]
      have hnorm_ds : ‖(curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁† ⟨_, hd1⟩‖ ≤ ‖η‖ := by
        rw [← hη_eq]
      have henergy : ‖(curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁ ⟨ω, hω1⟩‖ ≤ ‖η‖ + ‖ω‖ := by
        have hfa := LinearPMap.adjoint_isFormalAdjoint
          (curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁_dense ⟨_, hd1⟩ ⟨ω, hω1⟩
        have h1 : ‖(curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁ ⟨ω, hω1⟩‖ ^ 2 = ⟪η, ω⟫ := by
          rw [← real_inner_self_eq_norm_sq, ← hfa, ← hη_eq]
        have hcs := real_inner_le_norm η ω
        exact le_of_sq_le_sq (by nlinarith [norm_nonneg η, norm_nonneg ω]) (by positivity)
      obtain ⟨hα_dom, hα_zero⟩ := flatDOp_comp_zero n 0 ⟨ω.ofFlat, hω1⟩
      have hα_0 : curvedDOp g.toRoughMetric 1 ⟨_, hα_dom⟩ = 0 := CurvedL2Form.ext hα_zero
      obtain ⟨α1, hα1_e, hα1_bd⟩ := hα_reg _ hα_dom hα_0 hd1
      have hα1_le : ‖α1‖ ≤ Cα * (2 * hi_k * (‖η.ofFlat‖ + ‖ω.ofFlat‖)) := by
        refine hα1_bd.trans (mul_le_mul_of_nonneg_left ?_ hCα_nn)
        have hη_le : ‖η‖ ≤ hi_k * ‖η.ofFlat‖ := CurvedL2Form.norm_equiv_hi η
        have hω_le : ‖ω‖ ≤ hi_k * ‖ω.ofFlat‖ := CurvedL2Form.norm_equiv_hi ω
        have hsum_hi : ‖η‖ + ‖ω‖ ≤ hi_k * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
          rw [mul_add]; exact add_le_add hη_le hω_le
        have h2 : ‖(curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁† ⟨_, hd1⟩‖ +
            ‖(curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁ ⟨ω, hω1⟩‖ ≤ 2 * (‖η‖ + ‖ω‖) := by
          linarith only [hnorm_ds, henergy, norm_nonneg ω]
        exact h2.trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_hi (by norm_num))
      obtain ⟨ω1, hω1_e, hω1_bd⟩ := hCb0 ⟨ω, hω1, hω0⟩
      have hω1_le : ‖ω1‖ ≤ Cb0 * ((1 + ratio) * (‖η.ofFlat‖ + ‖ω.ofFlat‖)) := by
        refine hω1_bd.trans (mul_le_mul_of_nonneg_left ?_ hCb0_nn)
        have hds_n : ‖(⟨ω, hω1, hω0⟩ :
            (curvedSegment g.toRoughMetric ⟨0, hkv⟩).DomBoth).d₀StarApp‖ = 0 := by
          change ‖(curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₀† ⟨ω, hω0⟩‖ = 0
          rw [hds0, norm_zero]
        rw [hds_n, add_zero]
        have hd1_f : ‖((curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁ ⟨ω, hω1⟩).ofFlat‖ ≤
            ratio * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
          have hlo : lo_1 * ‖((curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁ ⟨ω, hω1⟩).ofFlat‖ ≤
              ‖(curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁ ⟨ω, hω1⟩‖ :=
            CurvedL2Form.norm_equiv_lo ((curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁ ⟨ω, hω1⟩)
          have hhi_η : ‖η‖ ≤ hi_k * ‖η.ofFlat‖ := CurvedL2Form.norm_equiv_hi η
          have hhi_ω : ‖ω‖ ≤ hi_k * ‖ω.ofFlat‖ := CurvedL2Form.norm_equiv_hi ω
          have hsum_hi : ‖η‖ + ‖ω‖ ≤ hi_k * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
            rw [mul_add]; exact add_le_add hhi_η hhi_ω
          have h1 : ‖((curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁ ⟨ω, hω1⟩).ofFlat‖ ≤
              lo_1⁻¹ * (hi_k * (‖η.ofFlat‖ + ‖ω.ofFlat‖)) := by
            have := mul_le_mul_of_nonneg_left (hlo.trans (henergy.trans hsum_hi))
              (inv_nonneg.mpr hlo1_pos.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hlo1_pos.ne', one_mul] at this
          calc _ ≤ lo_1⁻¹ * (hi_k * (‖η.ofFlat‖ + ‖ω.ofFlat‖)) := h1
            _ = ratio * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by dsimp only [ratio]; ring
        have hle1 : ‖ω.ofFlat‖ ≤ 1 * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
          linarith only [norm_nonneg η.ofFlat]
        calc ‖((curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁ ⟨ω, hω1⟩).ofFlat‖ + ‖ω.ofFlat‖
            ≤ ratio * (‖η.ofFlat‖ + ‖ω.ofFlat‖) + 1 * (‖η.ofFlat‖ + ‖ω.ofFlat‖) :=
              add_le_add hd1_f hle1
          _ = (1 + ratio) * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by ring
      let α1c : SobolevForm n 1 ((1 : ℕ) : ℝ) := sobolevFormCast (by norm_num) α1
      have hd_eq : flatD n 0 0 1 (by norm_num) ω1 =
          flatFormEmbed n 1 (Nat.cast_nonneg 1) α1c := by
        have hα1c_e : flatFormEmbed n 1 (Nat.cast_nonneg 1) α1c =
            ((curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₁ ⟨ω, hω1⟩).ofFlat := by
          apply WithLp.ofLp_injective 2; funext I; ext m
          have hc := congrArg (fun u => (u.ofLp I).coeff m) hα1_e
          rw [flatFormEmbed_apply, sobolevEmbed_coeff] at hc
          rw [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
          exact hc.trans (flatDOp_apply_coeff ⟨ω.ofFlat, hω1⟩ I m).symm
        rw [hα1c_e, ← flatDOp_apply_embed ω1]
        have hsub : (⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω1,
            flatFormEmbed_mem_flatDOp ω1⟩ : (flatDOp n 0).domain) = ⟨ω.ofFlat, hω1⟩ :=
          Subtype.ext hω1_e
        exact congrArg (fun x => flatDOp n 0 x) hsub
      obtain ⟨ω2, hω2_e, hω2_bd⟩ := hCF ω1 α1c hd_eq
      refine ⟨sobolevFormCast (by norm_num) ω2, ?_, ?_⟩
      · rw [show flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 2) (sobolevFormCast _ ω2) =
            flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1)
              (flatFormEmbed n 0 (by norm_num : (1 : ℝ) ≤ ((1 + 1 : ℕ) : ℝ)) ω2) from by
          apply WithLp.ofLp_injective 2; funext I; ext m
          simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff], hω2_e, hω1_e]
      · rw [sobolevFormCast_norm]
        have hαc_n : ‖α1c‖ = ‖α1‖ := sobolevFormCast_norm _ α1
        have htot : ‖α1c‖ + ‖ω1‖ ≤
            (2 * Cα * hi_k + Cb0 * (1 + ratio)) * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by linarith
        calc ‖ω2‖ ≤ CF * (‖α1c‖ + ‖ω1‖) := hω2_bd
          _ ≤ CF * ((2 * Cα * hi_k + Cb0 * (1 + ratio)) * (‖η.ofFlat‖ + ‖ω.ofFlat‖)) :=
              mul_le_mul_of_nonneg_left htot hCF_nn
          _ = C * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by dsimp only [C]; ring
    | succ k' =>
      let hi_k := Real.sqrt (metricHi g.c₀ g.C₀ n (k' + 1))
      obtain ⟨CF, hCF_nn, hCF⟩ := curved_firstOrder_bootstrap_succ (k' := k') g 1
      obtain ⟨Cβ, hCβ_nn, hCβ⟩ := curved_domBoth_mem_H1 g.toLipschitzMetric ⟨k', by omega⟩
      let lo_1 := Real.sqrt (metricLo g.c₀ g.C₀ n (k' + 2))
      have hlo1_pos : 0 < lo_1 := Real.sqrt_pos.mpr (metricLo_pos g.hc₀ g.hle n (k' + 2))
      let Cα_eff : ℝ := Cα * (2 * hi_k)
      let Cβ_eff : ℝ := Cβ * (2 * hi_k)
      let Cω1_eff : ℝ := Cb0 * (hi_k / lo_1 + hi_k + 1)
      let C : ℝ := CF * (Cα_eff + Cβ_eff + Cω1_eff)
      refine ⟨C, by positivity, fun ω η ⟨⟨hω1, hω0⟩, hd1, hd0, hη⟩ => ?_⟩
      have horth := curved_im0_orth_im1Star g.toRoughMetric ⟨k' + 1, hkv⟩ ⟨_, hd0⟩ ⟨_, hd1⟩
      have hpyth : ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀ ⟨_, hd0⟩‖ ^ 2 +
          ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁† ⟨_, hd1⟩‖ ^ 2 = ‖η‖ ^ 2 := by
        rw [hη, norm_add_sq_real, horth, mul_zero, add_zero]
      have hd0_le : ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀ ⟨_, hd0⟩‖ ≤ ‖η‖ :=
        le_of_sq_le_sq (by
          nlinarith [sq_nonneg
            ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁† ⟨_, hd1⟩‖]) (norm_nonneg η)
      have hd1s_le : ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁† ⟨_, hd1⟩‖ ≤ ‖η‖ :=
        le_of_sq_le_sq (by
          nlinarith [sq_nonneg
            ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀ ⟨_, hd0⟩‖]) (norm_nonneg η)
      have henergy : ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁ ⟨ω, hω1⟩‖ ≤ ‖η‖ + ‖ω‖ ∧
          ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨ω, hω0⟩‖ ≤ ‖η‖ + ‖ω‖ := by
        have hfa1 := LinearPMap.adjoint_isFormalAdjoint
          (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁_dense ⟨_, hd1⟩ ⟨ω, hω1⟩
        have hfa0 := LinearPMap.adjoint_isFormalAdjoint
          (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀_dense ⟨ω, hω0⟩ ⟨_, hd0⟩
        have hsum_sq : ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁ ⟨ω, hω1⟩‖ ^ 2 +
            ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨ω, hω0⟩‖ ^ 2 = ⟪η, ω⟫ := by
          rw [hη, inner_add_left, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          have h1 : ⟪(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀ ⟨_, hd0⟩, ω⟫ =
              ⟪(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨ω, hω0⟩,
               (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨ω, hω0⟩⟫ := by
            rw [real_inner_comm]; exact hfa0.symm
          have h2 : ⟪(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁† ⟨_, hd1⟩, ω⟫ =
              ⟪(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁ ⟨ω, hω1⟩,
               (curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁ ⟨ω, hω1⟩⟫ := hfa1
          rw [h1, h2]; ring
        have hcs := real_inner_le_norm η ω
        have hnn0 := sq_nonneg ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨ω, hω0⟩‖
        have hnn1 := sq_nonneg ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁ ⟨ω, hω1⟩‖
        constructor
        · exact le_of_sq_le_sq (by nlinarith [norm_nonneg η, norm_nonneg ω]) (by positivity)
        · exact le_of_sq_le_sq (by nlinarith [norm_nonneg η, norm_nonneg ω]) (by positivity)
      obtain ⟨hα_dom, hα_zero⟩ := flatDOp_comp_zero n (k' + 1) ⟨ω.ofFlat, hω1⟩
      have hα_0 : curvedDOp g.toRoughMetric (k' + 2) ⟨_, hα_dom⟩ = 0 := CurvedL2Form.ext hα_zero
      obtain ⟨α1, hα1_e, hα1_bd⟩ := hα_reg _ hα_dom hα_0 hd1
      have hη_hi : ‖η‖ ≤ hi_k * ‖η.ofFlat‖ := CurvedL2Form.norm_equiv_hi η
      have hω_hi : ‖ω‖ ≤ hi_k * ‖ω.ofFlat‖ := CurvedL2Form.norm_equiv_hi ω
      have hsum_hi : ‖η‖ + ‖ω‖ ≤ hi_k * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
        rw [mul_add]; exact add_le_add hη_hi hω_hi
      have hα1_le : ‖α1‖ ≤ Cα_eff * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
        refine hα1_bd.trans ?_
        have hsum : ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁† ⟨_, hd1⟩‖ +
            ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁ ⟨ω, hω1⟩‖ ≤
            2 * hi_k * (‖η.ofFlat‖ + ‖ω.ofFlat‖) :=
          (show _ ≤ 2 * (‖η‖ + ‖ω‖) by linarith only [hd1s_le, henergy.1, norm_nonneg ω]).trans
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_hi (by norm_num))
        calc Cα * _ ≤ Cα * (2 * hi_k * (‖η.ofFlat‖ + ‖ω.ofFlat‖)) :=
              mul_le_mul_of_nonneg_left hsum hCα_nn
          _ = Cα_eff * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by dsimp only [Cα_eff]; ring
      obtain ⟨hβ_dom, hβ_zero⟩ := curved_d0Star_comp_zero g.toRoughMetric k' hkv ⟨ω, hω0⟩
      let βdom : (curvedSegment g.toRoughMetric ⟨k', by omega⟩).DomBoth := ⟨_, hd0, hβ_dom⟩
      obtain ⟨β1, hβ1_e, hβ1_bd⟩ := hCβ βdom
      have hβ1_le : ‖β1‖ ≤ Cβ_eff * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
        refine hβ1_bd.trans ?_
        have hsq : ‖βdom‖ ^ 2 ≤ (‖βdom.d₁App‖ + ‖βdom.val‖) ^ 2 := by
          rw [HilbertComplexAt.DomBoth.norm_sq_def]
          have h0 : βdom.d₀StarApp = 0 := hβ_zero hβ_dom
          rw [h0, norm_zero, zero_pow (by norm_num)]
          nlinarith only [norm_nonneg βdom.d₁App, norm_nonneg βdom.val]
        have h1 : ‖βdom‖ ≤ 2 * hi_k * (‖η.ofFlat‖ + ‖ω.ofFlat‖) :=
          (le_of_sq_le_sq hsq (by positivity)).trans
            ((show ‖βdom.d₁App‖ + ‖βdom.val‖ ≤ 2 * (‖η‖ + ‖ω‖) by
              change ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀ ⟨_, hd0⟩‖ +
                ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨ω, hω0⟩‖ ≤ 2 * (‖η‖ + ‖ω‖)
              linarith only [hd0_le, henergy.2, norm_nonneg ω]).trans
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_hi (by norm_num)))
        calc Cβ * ‖βdom‖ ≤ Cβ * (2 * hi_k * (‖η.ofFlat‖ + ‖ω.ofFlat‖)) :=
              mul_le_mul_of_nonneg_left h1 hCβ_nn.le
          _ = Cβ_eff * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by dsimp only [Cβ_eff]; ring
      obtain ⟨ω1, hω1_e, hω1_bd⟩ := hCb0 ⟨ω, hω1, hω0⟩
      have hω1_le : ‖ω1‖ ≤ Cω1_eff * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
        refine hω1_bd.trans ?_
        have hd1_f : ‖((curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁ ⟨ω, hω1⟩).ofFlat‖ ≤
            (hi_k / lo_1) * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
          have hlo : lo_1 * ‖((curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁
              ⟨ω, hω1⟩).ofFlat‖ ≤ ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁ ⟨ω, hω1⟩‖ :=
            CurvedL2Form.norm_equiv_lo ((curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁ ⟨ω, hω1⟩)
          have h1 := mul_le_mul_of_nonneg_left (hlo.trans (henergy.1.trans hsum_hi))
            (inv_nonneg.mpr hlo1_pos.le)
          rw [← mul_assoc, inv_mul_cancel₀ hlo1_pos.ne', one_mul] at h1
          exact h1.trans (by rw [div_eq_mul_inv]; linarith)
        have hsum : ‖((curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁ ⟨ω, hω1⟩).ofFlat‖ +
            ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨ω, hω0⟩‖ + ‖ω.ofFlat‖ ≤
            (hi_k / lo_1 + hi_k + 1) * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
          have hb2 : ‖(curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨ω, hω0⟩‖ ≤
              hi_k * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := henergy.2.trans hsum_hi
          have hb3 : ‖ω.ofFlat‖ ≤ 1 * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by
            linarith only [norm_nonneg η.ofFlat]
          have := add_le_add (add_le_add hd1_f hb2) hb3
          linarith only [this]
        calc Cb0 * _ ≤ Cb0 * ((hi_k / lo_1 + hi_k + 1) * (‖η.ofFlat‖ + ‖ω.ofFlat‖)) :=
              mul_le_mul_of_nonneg_left hsum hCb0_nn
          _ = Cω1_eff * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by dsimp only [Cω1_eff]; ring
      let α1c : SobolevForm n (k' + 2) ((1 : ℕ) : ℝ) := sobolevFormCast (by norm_num) α1
      let β1c : SobolevForm n k' ((1 : ℕ) : ℝ) := sobolevFormCast (by norm_num) β1
      have hd_eq : flatD n (k' + 1) 0 1 (by norm_num) ω1 =
          flatFormEmbed n (k' + 2) (Nat.cast_nonneg 1) α1c := by
        have hα1c_e : flatFormEmbed n (k' + 2) (Nat.cast_nonneg 1) α1c =
            ((curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₁ ⟨ω, hω1⟩).ofFlat := by
          apply WithLp.ofLp_injective 2; funext I; ext m
          have hc := congrArg (fun u => (u.ofLp I).coeff m) hα1_e
          rw [flatFormEmbed_apply, sobolevEmbed_coeff] at hc
          rw [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
          exact hc.trans (flatDOp_apply_coeff ⟨ω.ofFlat, hω1⟩ I m).symm
        rw [hα1c_e, ← flatDOp_apply_embed ω1]
        change flatDOp n (k' + 1) ⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω1, _⟩ =
          flatDOp n (k' + 1) ⟨ω.ofFlat, hω1⟩
        congr 1; exact Subtype.ext hω1_e
      have hds_eq : curvedSmoothCodiff0 g k' ω1 =
          flatFormEmbed n k' (Nat.cast_nonneg 1) β1c := by
        have hβ1c_e : flatFormEmbed n k' (Nat.cast_nonneg 1) β1c =
            ((curvedSegment g.toRoughMetric ⟨k' + 1, hkv⟩).d₀† ⟨ω, hω0⟩).ofFlat := by
          rw [← hβ1_e]; apply WithLp.ofLp_injective 2; funext I; ext m
          simp [β1c, flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
        rw [hβ1c_e, curvedSmoothCodiff0_eq_adjoint g k' ω1]
        congr 1
        change (curvedDOp g.toRoughMetric k')† ⟨_, _⟩ = (curvedDOp g.toRoughMetric k')† ⟨_, _⟩
        congr 1; exact Subtype.ext (CurvedL2Form.ext hω1_e)
      obtain ⟨ω2, hω2_e, hω2_bd⟩ := hCF ω1 α1c β1c hd_eq hds_eq
      refine ⟨sobolevFormCast (by norm_num) ω2, ?_, ?_⟩
      · rw [show flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 2) (sobolevFormCast _ ω2) =
            flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1)
              (flatFormEmbed n (k' + 1) (by norm_num : (1 : ℝ) ≤ ((1 + 1 : ℕ) : ℝ)) ω2) from by
          apply WithLp.ofLp_injective 2; funext I; ext m
          simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff], hω2_e, hω1_e]
      · rw [sobolevFormCast_norm]
        have hαc_n : ‖α1c‖ = ‖α1‖ := sobolevFormCast_norm _ α1
        have hβc_n : ‖β1c‖ = ‖β1‖ := sobolevFormCast_norm _ β1
        calc ‖ω2‖ ≤ CF * (‖α1c‖ + ‖β1c‖ + ‖ω1‖) := hω2_bd
          _ ≤ CF * ((Cα_eff + Cβ_eff + Cω1_eff) * (‖η.ofFlat‖ + ‖ω.ofFlat‖)) :=
              mul_le_mul_of_nonneg_left (by linarith) hCF_nn
          _ = C * (‖η.ofFlat‖ + ‖ω.ofFlat‖) := by dsimp only [C]; ring

/-- **All-order second-order elliptic regularity (`H^m → H^{m+2}`) for `Δ_{g,k}`**. -/
theorem curved_laplacian_regularity {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ω η : CurvedL2Form g.toRoughMetric k.1) (ηm : SobolevForm n k.1 (m : ℝ)),
        IsCurvedLaplacianApp g.toRoughMetric k ω η →
        flatFormEmbed n k.1 (Nat.cast_nonneg m) ηm = η.ofFlat →
        ∃ ω' : SobolevForm n k.1 ((m + 2 : ℕ) : ℝ),
          flatFormEmbed n k.1 (Nat.cast_nonneg (m + 2)) ω' = ω.ofFlat ∧
          ‖ω'‖ ≤ C * (‖ηm‖ + ‖ω.ofFlat‖) := by
  induction m with
  | zero =>
    obtain ⟨C, hC_nn, hC⟩ := curved_laplacian_H2 g k
    refine ⟨C, hC_nn, fun ω η η0 happ hη0 => ?_⟩
    obtain ⟨ω2, hω2_e, hω2_bd⟩ := hC ω η happ
    refine ⟨ω2, hω2_e, ?_⟩
    have hn : ‖η.ofFlat‖ = ‖η0‖ := by rw [← hη0, flatFormEmbed_nat_zero_norm]
    rwa [hn] at hω2_bd
  | succ m ih =>
    cases m with
    | zero =>
      obtain ⟨C2, hC2_nn, hC2⟩ := curved_laplacian_H2 g k
      have hcomm_j : ∀ j : Fin n, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (h : ℝ), h ≠ 0 →
          ∀ v : SobolevForm n k.1 2,
            ‖curvedSmoothLaplacian g k.1 0 (diffQuotFormCLM n k.1 ((0 + 2 : ℕ) : ℝ) j h
                (sobolevFormCast (by norm_num) v)) -
              diffQuotFormCLM n k.1 ((0 : ℕ) : ℝ) j h
                (curvedSmoothLaplacian g k.1 0 (sobolevFormCast (by norm_num) v))‖ ≤ Cj * ‖v‖ :=
        fun j => by
          obtain ⟨Cj, hCj_nn, hCj⟩ := curvedSmoothLaplacian_diffQuot_comm_bound g k.1 0 j
          exact ⟨Cj, hCj_nn, fun h hh v =>
            (hCj h hh (sobolevFormCast (by norm_num) v)).trans (by rw [sobolevFormCast_norm])⟩
      choose Cj hCj_nn hCj using hcomm_j
      let Cc : ℝ := ∑ j : Fin n, Cj j
      have hCc_nn : 0 ≤ Cc := Finset.sum_nonneg fun j _ => hCj_nn j
      let K : ℝ := C2 * (1 + (1 + Cc) * C2)
      let C : ℝ := Real.sqrt (C2 ^ 2 + (n : ℝ) * K ^ 2)
      refine ⟨C, Real.sqrt_nonneg _, fun ω η η1 happ hη1 => ?_⟩
      obtain ⟨ω2, hω2_e, hω2_bd⟩ := hC2 ω η happ
      have hω2_le : ‖ω2‖ ≤ C2 * (‖η1‖ + ‖ω.ofFlat‖) := hω2_bd.trans (mul_le_mul_of_nonneg_left
        (add_le_add (by rw [← hη1]; exact flatFormEmbed_norm_le _ η1) le_rfl) hC2_nn)
      have hΔω2 : flatFormEmbed n k.1 (Nat.cast_nonneg 0)
          (curvedSmoothLaplacian g k.1 0 (sobolevFormCast (by norm_num) ω2)) =
          flatFormEmbed n k.1 (Nat.cast_nonneg 1) η1 := by
        have happ2 := curvedSmoothLaplacian_isApp g k 0 (sobolevFormCast (by norm_num) ω2)
        have hcast_e : flatFormEmbed n k.1 (Nat.cast_nonneg (0 + 2))
            (sobolevFormCast (by norm_num : (2 : ℝ) = ((0 + 2 : ℕ) : ℝ)) ω2) = ω.ofFlat := by
          rw [← hω2_e]; apply WithLp.ofLp_injective 2; funext I; ext m
          simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
        have huniq : ∀ (a b : CurvedL2Form g.toRoughMetric k.1),
            IsCurvedLaplacianApp g.toRoughMetric k ⟨ω.ofFlat⟩ a →
            IsCurvedLaplacianApp g.toRoughMetric k ⟨ω.ofFlat⟩ b → a = b := by
          rintro a b ⟨⟨h1a, h0a⟩, hd1a, hd0a, ha⟩ ⟨⟨h1b, h0b⟩, hd1b, hd0b, hb⟩
          rw [ha, hb]
        rw [hη1]
        exact congrArg CurvedL2Form.ofFlat (huniq _ _ (by rwa [hcast_e] at happ2) happ)
      have hbd : ∀ (r : ℕ) (j : Fin n),
          ‖diffQuotFormCLM n k.1 (2 : ℝ) j (1 / (r + 1 : ℝ)) ω2‖ ≤
            K * (‖η1‖ + ‖ω.ofFlat‖) := fun r j => by
        let h : ℝ := 1 / (r + 1 : ℝ)
        have hh : h ≠ 0 := ne_of_gt (by positivity : (0 : ℝ) < 1 / (r + 1 : ℝ))
        let q2 := diffQuotFormCLM n k.1 (2 : ℝ) j h ω2
        let ω2c : SobolevForm n k.1 ((0 + 2 : ℕ) : ℝ) := sobolevFormCast (by norm_num) ω2
        let q2c : SobolevForm n k.1 ((0 + 2 : ℕ) : ℝ) :=
          diffQuotFormCLM n k.1 ((0 + 2 : ℕ) : ℝ) j h ω2c
        have hq2c_e : flatFormEmbed n k.1 (Nat.cast_nonneg (0 + 2)) q2c =
            flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 2) q2 := by
          apply WithLp.ofLp_injective 2; funext I; ext m
          simp [q2c, q2, ω2c, flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff,
            diffQuotFormCLM_coeff]
        let rq := curvedSmoothLaplacian g k.1 0 q2c
        obtain ⟨q2', hq2'_e, hq2'_bd⟩ := hC2 _ _ (curvedSmoothLaplacian_isApp g k 0 q2c)
        have hq2'_eq : q2' = q2 :=
          flatFormEmbed_injective (by norm_num : (0 : ℝ) ≤ 2) (hq2'_e.trans hq2c_e)
        rw [hq2'_eq, hq2c_e] at hq2'_bd
        have hrq_le : ‖flatFormEmbed n k.1 (Nat.cast_nonneg 0) rq‖ ≤ ‖η1‖ + Cc * ‖ω2‖ := by
          have hsplit : rq = diffQuotFormCLM n k.1 ((0 : ℕ) : ℝ) j h
              (flatFormEmbed n k.1 (Nat.cast_le.mpr (Nat.zero_le 1)) η1) +
              (curvedSmoothLaplacian g k.1 0 q2c -
                diffQuotFormCLM n k.1 ((0 : ℕ) : ℝ) j h (curvedSmoothLaplacian g k.1 0 ω2c)) := by
            have hΔ_eq : curvedSmoothLaplacian g k.1 0 ω2c =
                flatFormEmbed n k.1 (Nat.cast_le.mpr (Nat.zero_le 1)) η1 :=
              flatFormEmbed_injective (Nat.cast_nonneg 0)
                (hΔω2.trans (flatFormEmbed_trans _ _ η1).symm)
            rw [← hΔ_eq]; dsimp only [rq]; abel
          rw [flatFormEmbed_nat_zero_norm, hsplit]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · have heq_d : diffQuotFormCLM n k.1 ((0 : ℕ) : ℝ) j h
                (flatFormEmbed n k.1 (Nat.cast_le.mpr (Nat.zero_le 1)) η1) =
                sobolevFormCast (by norm_num : (0 : ℝ) = ((0 : ℕ) : ℝ))
                  (diffQuotFormCLM n k.1 0 j h
                    (flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ (0 : ℝ) + 1)
                      (sobolevFormCast (by norm_num : ((0 + 1 : ℕ) : ℝ) = (0 : ℝ) + 1) η1))) := by
              apply WithLp.ofLp_injective 2; funext I; ext m
              simp [sobolevFormCast_coeff, flatFormEmbed_apply, sobolevEmbed_coeff,
                diffQuotFormCLM_coeff]
            rw [heq_d, sobolevFormCast_norm]
            exact (diffQuotFormCLM_norm_le_succ 0 j hh _).trans (by rw [sobolevFormCast_norm])
          · have hc_le : Cj j ≤ Cc := Finset.single_le_sum (fun i _ => hCj_nn i) (Finset.mem_univ j)
            exact (hCj j h hh ω2).trans (mul_le_mul_of_nonneg_right hc_le (norm_nonneg ω2))
        have hq0_le : ‖flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 2) q2‖ ≤ ‖ω2‖ := by
          rw [show q2 = diffQuotFormCLM n k.1 2 j h ω2 from rfl, diffQuotFormCLM_embed]
          have h1 : flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 2) ω2 =
              flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ (0 : ℝ) + 1)
                (flatFormEmbed n k.1 (by norm_num : (0 : ℝ) + 1 ≤ 2) ω2) :=
            (flatFormEmbed_trans _ _ ω2).symm
          rw [h1]
          exact (diffQuotFormCLM_norm_le_succ 0 j hh _).trans (flatFormEmbed_norm_le _ ω2)
        calc ‖q2‖ ≤ C2 * (‖flatFormEmbed n k.1 (Nat.cast_nonneg 0) rq‖ +
              ‖flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 2) q2‖) := hq2'_bd
          _ ≤ C2 * ((‖η1‖ + Cc * ‖ω2‖) + ‖ω2‖) :=
              mul_le_mul_of_nonneg_left (add_le_add hrq_le hq0_le) hC2_nn
          _ = C2 * (‖η1‖ + (1 + Cc) * ‖ω2‖) := by ring
          _ ≤ C2 * ((‖η1‖ + ‖ω.ofFlat‖) + (1 + Cc) * (C2 * (‖η1‖ + ‖ω.ofFlat‖))) :=
              mul_le_mul_of_nonneg_left (add_le_add (by linarith [norm_nonneg ω.ofFlat])
                (mul_le_mul_of_nonneg_left hω2_le (by linarith))) hC2_nn
          _ = K * (‖η1‖ + ‖ω.ofFlat‖) := by dsimp only [K]; ring
      obtain ⟨ω3, hω3_e, hω3_sq⟩ := sobolev_succ_of_diffQuot_bound (s := 2) ω2
        (K * (‖η1‖ + ‖ω.ofFlat‖)) (by positivity) hbd
      refine ⟨ω3, (flatFormEmbed_trans _ _ ω3).symm.trans (by rw [hω3_e, hω2_e]),
        le_of_sq_le_sq ?_ (by positivity)⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hω2_sq : ‖ω2‖ ^ 2 ≤ (C2 * (‖η1‖ + ‖ω.ofFlat‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hω2_le 2
      nlinarith [hω3_sq, hω2_sq]
    | succ r =>
      obtain ⟨Cp, hCp_nn, hCp⟩ := ih
      let Cj : Fin n → ℝ := fun j => ‖laplacianCommOp g k.1 (r + 1) j‖
      let Cc : ℝ := ∑ j : Fin n, Cj j
      have hCc_nn : 0 ≤ Cc := Finset.sum_nonneg fun j _ => norm_nonneg _
      let K : ℝ := Cp * (1 + (1 + Cc) * Cp)
      let C : ℝ := Real.sqrt (Cp ^ 2 + (n : ℝ) * K ^ 2)
      refine ⟨C, Real.sqrt_nonneg _, fun ω η ηm happ hηm => ?_⟩
      let ηp := flatFormEmbed n k.1
        (by push_cast; linarith : ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ)) ηm
      have hηp_e : flatFormEmbed n k.1 (Nat.cast_nonneg (r + 1)) ηp = η.ofFlat := by
        rw [flatFormEmbed_trans]; exact hηm
      obtain ⟨ωp, hωp_e, hωp_bd⟩ := hCp ω η ηp happ hηp_e
      have hωp_le : ‖ωp‖ ≤ Cp * (‖ηm‖ + ‖ω.ofFlat‖) := hωp_bd.trans (mul_le_mul_of_nonneg_left
        (add_le_add (flatFormEmbed_norm_le _ ηm) le_rfl) hCp_nn)
      have hΔωp : flatFormEmbed n k.1 (Nat.cast_nonneg (r + 1))
          (curvedSmoothLaplacian g k.1 (r + 1) ωp) = η.ofFlat := by
        have happ2 := curvedSmoothLaplacian_isApp g k (r + 1) ωp
        have huniq : ∀ (a b : CurvedL2Form g.toRoughMetric k.1),
            IsCurvedLaplacianApp g.toRoughMetric k ⟨ω.ofFlat⟩ a →
            IsCurvedLaplacianApp g.toRoughMetric k ⟨ω.ofFlat⟩ b → a = b := by
          rintro a b ⟨⟨h1a, h0a⟩, hd1a, hd0a, ha⟩ ⟨⟨h1b, h0b⟩, hd1b, hd0b, hb⟩
          rw [ha, hb]
        exact congrArg CurvedL2Form.ofFlat (huniq _ _ (by rwa [hωp_e] at happ2) happ)
      have hΔωp_eq : curvedSmoothLaplacian g k.1 (r + 1) ωp = ηp :=
        flatFormEmbed_injective (Nat.cast_nonneg (r + 1)) (hΔωp.trans hηp_e.symm)
      have hj : ∀ j : Fin n, ∃ wj : SobolevForm n k.1 ((r + 3 : ℕ) : ℝ),
          (∀ I m, (wj.ofLp I).coeff m =
            ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (ωp.ofLp I).coeff m) ∧
          ‖wj‖ ≤ K * (‖ηm‖ + ‖ω.ofFlat‖) := fun j => by
        let q : SobolevForm n k.1 ((r + 2 : ℕ) : ℝ) :=
          partialDerivForm n k.1 j ((r + 2 : ℕ) : ℝ) ((r + 3 : ℕ) : ℝ)
            (by push_cast; linarith) ωp
        let rq : SobolevForm n k.1 ((r + 1 : ℕ) : ℝ) :=
          partialDerivForm n k.1 j ((r + 1 : ℕ) : ℝ) ((r + 2 : ℕ) : ℝ)
            (by push_cast; linarith) ηm +
          laplacianCommOp g k.1 (r + 1) j ωp
        have hΔq_eq : curvedSmoothLaplacian g k.1 r q =
            flatFormEmbed n k.1 (by push_cast; linarith : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ)) rq := by
          have hcomm := laplacianCommOp_eq_comm g k.1 r j ωp
          have hce : flatFormEmbed n k.1 (by push_cast; linarith : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ))
              (laplacianCommOp g k.1 (r + 1) j ωp) =
              laplacianCommOp g k.1 r j
                (flatFormEmbed n k.1
                  (by push_cast; linarith : ((r + 2 : ℕ) : ℝ) ≤ ((r + 3 : ℕ) : ℝ)) ωp) :=
            laplacianCommOp_embed_nat g k.1 r (r + 1) (Nat.le_succ r) j ωp
          have hpe : flatFormEmbed n k.1 (by push_cast; linarith : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ))
              (partialDerivForm n k.1 j ((r + 1 : ℕ) : ℝ) ((r + 2 : ℕ) : ℝ)
                (by push_cast; linarith) ηm) =
              partialDerivForm n k.1 j (r : ℝ) ((r + 1 : ℕ) : ℝ) (by push_cast; linarith) ηp := by
            apply WithLp.ofLp_injective 2; funext I; ext m
            simp [ηp, partialDerivForm_coeff, flatFormEmbed_apply, sobolevEmbed_coeff]
          rw [hΔωp_eq] at hcomm
          have hres := eq_add_of_sub_eq hcomm.symm
          rw [map_add, hpe, hce, add_comm (partialDerivForm n k.1 j (r : ℝ) _ _ ηp)]
          exact hres
        have hq_app : IsCurvedLaplacianApp g.toRoughMetric k
            ⟨flatFormEmbed n k.1 (Nat.cast_nonneg (r + 2)) q⟩
            ⟨flatFormEmbed n k.1 (Nat.cast_nonneg (r + 1)) rq⟩ := by
          have happ_q := curvedSmoothLaplacian_isApp g k r q
          have heq_rhs : flatFormEmbed n k.1 (Nat.cast_nonneg r) (curvedSmoothLaplacian g k.1 r q) =
              flatFormEmbed n k.1 (Nat.cast_nonneg (r + 1)) rq := by
            rw [← flatFormEmbed_trans (Nat.cast_nonneg r)
              (by push_cast; linarith : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ)) rq]
            congr 1
          rwa [heq_rhs] at happ_q
        obtain ⟨wj, hwj_e, hwj_bd⟩ := hCp _ _ rq hq_app rfl
        have hwj_c : ∀ I m, (wj.ofLp I).coeff m =
            ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (ωp.ofLp I).coeff m := fun I m => by
          have h1 := congrArg (fun u => (u.ofLp I).coeff m) hwj_e
          rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatFormEmbed_apply, sobolevEmbed_coeff,
            partialDerivForm_coeff] at h1
          exact h1
        have hrq_le : ‖rq‖ ≤ ‖ηm‖ + Cc * ‖ωp‖ :=
          (norm_add_le _ _).trans (add_le_add (partialDerivForm_norm_le j _ _ _ ηm)
            (((laplacianCommOp g k.1 (r + 1) j).le_opNorm ωp).trans
              (mul_le_mul_of_nonneg_right
                (Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j))
                (norm_nonneg ωp))))
        have hq0_le : ‖flatFormEmbed n k.1 (Nat.cast_nonneg (r + 2)) q‖ ≤ ‖ωp‖ :=
          (flatFormEmbed_norm_le _ q).trans (partialDerivForm_norm_le j _ _ _ ωp)
        refine ⟨wj, hwj_c, hwj_bd.trans ?_⟩
        calc Cp * (‖rq‖ + ‖flatFormEmbed n k.1 (Nat.cast_nonneg (r + 2)) q‖)
            ≤ Cp * ((‖ηm‖ + Cc * ‖ωp‖) + ‖ωp‖) :=
              mul_le_mul_of_nonneg_left (add_le_add hrq_le hq0_le) hCp_nn
          _ = Cp * (‖ηm‖ + (1 + Cc) * ‖ωp‖) := by ring
          _ ≤ Cp * ((‖ηm‖ + ‖ω.ofFlat‖) + (1 + Cc) * (Cp * (‖ηm‖ + ‖ω.ofFlat‖))) :=
              mul_le_mul_of_nonneg_left (add_le_add (by linarith [norm_nonneg ω.ofFlat])
                (mul_le_mul_of_nonneg_left hωp_le (by linarith))) hCp_nn
          _ = K * (‖ηm‖ + ‖ω.ofFlat‖) := by dsimp only [K]; ring
      choose w hw_c hw_bd using hj
      obtain ⟨ω', hω'_e, hω'_sq⟩ := sobolev_succ_of_partialDeriv (s := r + 3) ωp w hw_c
      refine ⟨ω', (flatFormEmbed_trans _ _ ω').symm.trans (by rw [hω'_e, hωp_e]),
        le_of_sq_le_sq ?_ (by positivity)⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsum_le : ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (n : ℝ) * (K * (‖ηm‖ + ‖ω.ofFlat‖)) ^ 2 :=
        (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hw_bd j) 2).trans
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hωp_sq : ‖ωp‖ ^ 2 ≤ (Cp * (‖ηm‖ + ‖ω.ofFlat‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hωp_le 2
      have hsq_K : ‖ωp‖ ^ 2 + ∑ j : Fin n, ‖w j‖ ^ 2 ≤
          (Cp ^ 2 + (n : ℝ) * K ^ 2) * (‖ηm‖ + ‖ω.ofFlat‖) ^ 2 := by
        have h1 : (Cp * (‖ηm‖ + ‖ω.ofFlat‖)) ^ 2 = Cp ^ 2 * (‖ηm‖ + ‖ω.ofFlat‖) ^ 2 := mul_pow _ _ _
        have h2 : (K * (‖ηm‖ + ‖ω.ofFlat‖)) ^ 2 = K ^ 2 * (‖ηm‖ + ‖ω.ofFlat‖) ^ 2 := mul_pow _ _ _
        linarith
      linarith [hω'_sq, hsq_K]

end BotgeAnalysis2Lean.Curved
