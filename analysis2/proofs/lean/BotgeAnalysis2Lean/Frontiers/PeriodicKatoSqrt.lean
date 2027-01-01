/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.McIntoshCalculus
public import BotgeAnalysis2Lean.Frontiers.PeriodicKatoSetup

/-!
# Periodic Kato Square-Root Theorem & Theorem 5.4 Capstone (Part V, Frontier 5.4)

Wires `PeriodicKatoSetup` (`W1InfEllipticMatrix.periodic_kato_quadratic_estimates` and
`periodic_kato_quadratic_estimates_adjoint`) into `McIntoshCalculus` (`AKMQuadraticEstimates`
and `akm_abstract_kato_sqrt`) to prove:

* `W1InfEllipticMatrix.toAKMQuadraticEstimates`: all six AKM quadratic estimates for any real
  (not necessarily symmetric!) uniformly elliptic `W^{1,∞}(𝕋ⁿ; M_n(ℝ))` coefficient matrix `A`.
* `periodic_kato_sqrt`: exact Periodic Kato Square-Root Theorem on `𝕋ⁿ`:
  `dom(√(-div(A ∇))) = H¹(𝕋ⁿ; ℂ)` with exact sesquilinear form identity
  `⟪√(L_{Aᵀ}) w, √(L_A) u⟫_ℂ = ⟪∇ w, A ∇ u⟫_ℂ`, Calderón integral representations, and
  two-sided equivalence `c ‖∇ u‖_{L²} ≤ ‖√(L_A) u‖_{L²} ≤ C ‖∇ u‖_{L²}`.
* `thm_akm_kato_dirac`: **Theorem 5.4** capstone bundling abstract AKM topological Hodge
  splitting, uniform bisectorial resolvent bounds, bounded Calderón/`sgn(Π_B)` calculus,
  abstract Kato square root, and the periodic Kato square-root theorem for both `W^{1,∞}` and
  smooth uniformly elliptic matrix fields.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace
open MeasureTheory Set

namespace BotgeAnalysis2Lean.Frontiers

/-- Bundle the periodic AKM quadratic estimates for `A : W1InfEllipticMatrix n` and `Aᵀ`
into an `AKMQuadraticEstimates A.toAKMData` instance. -/
theorem W1InfEllipticMatrix.exists_AKMQuadraticEstimates {n : ℕ} (A : W1InfEllipticMatrix n) :
    Nonempty (AKMQuadraticEstimates A.toAKMData) := by
  obtain ⟨C₁, hC₁, hQ0, hpsi, hP0D, _⟩ := A.periodic_kato_quadratic_estimates
  obtain ⟨C₂, hC₂, hQ0', hpsi', hP0D', _⟩ := A.periodic_kato_quadratic_estimates_adjoint
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hsq : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC_pos.le
  refine ⟨{
    cQ := Real.sqrt C
    hC_Q := Real.sqrt_pos.mpr hC_pos
    psi0_sq := fun u _ => (hpsi u).trans (ENNReal.ofReal_le_ofReal (by
      rw [hsq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    Q0_sq := fun u _ => (hQ0 u).trans (ENNReal.ofReal_le_ofReal (by
      rw [hsq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    P0Div_sq := fun v => (hP0D v).trans (ENNReal.ofReal_le_ofReal (by
      rw [hsq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    adj_psi0_sq := fun u _ => (hpsi' u).trans (ENNReal.ofReal_le_ofReal (by
      rw [hsq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    adj_Q0_sq := fun u _ => (hQ0' u).trans (ENNReal.ofReal_le_ofReal (by
      rw [hsq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    adj_P0Div_sq := fun v => (hP0D' v).trans (ENNReal.ofReal_le_ofReal (by
      rw [hsq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) }⟩

/-- **Periodic Kato Square-Root Theorem**: for every real (not necessarily symmetric) uniformly
elliptic `W^{1,∞}(𝕋ⁿ; M_n(ℝ))` matrix field `A`, there exists a bounded Calderón square-root
operator `√(L_A) = sqrtOp0 D Q` on `dom(∇) = H¹(𝕋ⁿ; ℂ)` obeying the exact sesquilinear form
identity and explicit two-sided norm equivalence `c ‖∇ u‖_{L²} ≤ ‖√(L_A) u‖_{L²} ≤ C ‖∇ u‖_{L²}`. -/
theorem periodic_kato_sqrt {n : ℕ} (A : W1InfEllipticMatrix n) :
    let D := A.toAKMData
    ∃ (Q : AKMQuadraticEstimates D) (c C : ℝ), 0 < c ∧ 0 < C ∧
      (∀ u w : D.GraphDom,
        ⟪sqrtOp0 D.adjoint Q.adjoint ⟨w.val, w.mem⟩, sqrtOp0 D Q u⟫_ℂ = ⟪w.apply, D.B u.apply⟫_ℂ) ∧
      (∀ u : D.GraphDom, c * ‖u.apply‖ ≤ ‖sqrtOp0 D Q u‖ ∧ ‖sqrtOp0 D Q u‖ ≤ C * ‖u.apply‖) ∧
      (∀ (u : D.GraphDom) (g : KatoH0 n),
        ⟪sqrtOp0 D Q u, g⟫_ℂ = ((16 / Real.pi : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ), ((1 : ℂ) / (t : ℂ)) * ⟪D.Q1 t u.apply, D.adjoint.psi0 t g⟫_ℂ) ∧
      (∀ (u : D.GraphDom) (v : KatoH1 n),
        ⟪u.apply, v⟫_ℂ = ((16 / Real.pi : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ),
            ((1 : ℂ) / (t : ℂ)) * ⟪D.psi0 t (sqrtOp0 D Q u), D.adjoint.P0Div t v⟫_ℂ) := by
  dsimp only
  obtain ⟨Q⟩ := A.exists_AKMQuadraticEstimates
  obtain ⟨hform, hup_eq, hup, hlo_eq, hlo⟩ := akm_abstract_kato_sqrt A.toAKMData Q
  let C_lo : ℝ := (16 / Real.pi) * Q.cQ ^ 2
  let C_hi : ℝ := (16 / Real.pi) * A.toAKMData.M * Q.cQ ^ 2
  have hC_lo : 0 < C_lo := by
    dsimp only [C_lo]; have := Q.hC_Q; positivity
  have hC_hi : 0 < C_hi := by
    dsimp only [C_hi]; have := Q.hC_Q; have := A.toAKMData.hM_pos; positivity
  refine ⟨Q, C_lo⁻¹, C_hi, inv_pos.mpr hC_lo, hC_hi, hform, fun u => ?_, hup_eq, hlo_eq⟩
  exact ⟨(inv_mul_le_iff₀ hC_lo).mpr (hlo u), hup u⟩

/-- **Theorem 5.4 (AKM Bisectorial Calculus, McIntosh `H^∞` Calculus & Periodic Kato Square
Root)**: bundles:
1. Abstract AKM topological Hodge splitting `H₀ = N(T) ⊕ cl(R(T† B))`, `H₁ = N(T† B) ⊕ cl(R(T))`
   with bounded projection `‖P‖ ≤ M / κ`;
2. Uniform bisectorial resolvent bound `‖(I - i t Π_B)⁻¹‖ ≤ 2 + 2 M / κ + M / √κ + (√κ)⁻¹`
   and exact left-inverse identity;
3. Abstract McIntosh Calderón functional calculus bound and `sgn(Π_B)` on `H₀ × H₁`;
4. Abstract Kato square-root theorem `‖T u‖ ≍ ‖√(L₀) u‖` on `dom(T)`;
5. Periodic Kato square-root theorem `dom(√(-div(A ∇))) = H¹(𝕋ⁿ; ℂ)` with
   `c ‖∇ u‖_{L²} ≤ ‖√(-div(A ∇)) u‖_{L²} ≤ C ‖∇ u‖_{L²}` for every real non-symmetric
   `A : W1InfEllipticMatrix n` (in particular every smooth uniformly elliptic matrix). -/
theorem thm_akm_kato_dirac {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) (Q : AKMQuadraticEstimates D) {n : ℕ} (A : W1InfEllipticMatrix n) :
    ((Disjoint D.kerT D.clRangeTstarB ∧ D.kerT ⊔ D.clRangeTstarB = ⊤) ∧
      (Disjoint D.kerTstarB D.clRangeT ∧ D.kerTstarB ⊔ D.clRangeT = ⊤ ∧
        ∃ P : H₁ →L[ℂ] H₁, (∀ v, P v ∈ D.clRangeT) ∧ (∀ v, v - P v ∈ D.kerTstarB) ∧
          (∀ v ∈ D.clRangeT, P v = v) ∧ ‖P‖ ≤ D.M / D.κ)) ∧
    (∀ t : ℝ, ‖D.bisectorialRes t‖ ≤
      2 + 2 * D.M / D.κ + D.M / Real.sqrt D.κ + (Real.sqrt D.κ)⁻¹) ∧
    (∀ (t : ℝ) (u : D.GraphDom) (v : H₁) (w : H₀)
      (_hBv : ∀ z : D.GraphDom, ⟪z.apply, D.B v⟫_ℂ = ⟪z.val, w⟫_ℂ),
      D.bisectorialRes t (WithLp.toLp 2 (u.val - (t : ℂ) • Complex.I • w,
        v - (t : ℂ) • Complex.I • u.apply)) = WithLp.toLp 2 (u.val, v)) ∧
    (∀ {b : ℝ → ℂ} {Mb : ℝ} (hMb : 0 ≤ Mb)
      (hb_meas : AEStronglyMeasurable b (volume.restrict (Ioi 0)))
      (hb_bd : ∀ t ∈ Ioi (0 : ℝ), ‖b t‖ ≤ Mb),
      ‖calderonEval D Q b Mb hMb hb_meas hb_bd‖ ≤ 12 * Mb * Q.cQ ^ 2) ∧
    (∀ u : D.GraphDom,
      ‖sqrtOp0 D Q u‖ ≤ ((16 / Real.pi) * D.M * Q.cQ ^ 2) * ‖u.apply‖ ∧
      ‖u.apply‖ ≤ ((16 / Real.pi) * Q.cQ ^ 2) * ‖sqrtOp0 D Q u‖) ∧
    (∃ (QA : AKMQuadraticEstimates A.toAKMData) (c C : ℝ), 0 < c ∧ 0 < C ∧
      (∀ u w : A.toAKMData.GraphDom,
        ⟪sqrtOp0 A.toAKMData.adjoint QA.adjoint ⟨w.val, w.mem⟩, sqrtOp0 A.toAKMData QA u⟫_ℂ =
          ⟪w.apply, A.toAKMData.B u.apply⟫_ℂ) ∧
      (∀ u : A.toAKMData.GraphDom,
        c * ‖u.apply‖ ≤ ‖sqrtOp0 A.toAKMData QA u‖ ∧
        ‖sqrtOp0 A.toAKMData QA u‖ ≤ C * ‖u.apply‖)) := by
  obtain ⟨_, _, hup, _, hlo⟩ := akm_abstract_kato_sqrt D Q
  obtain ⟨QA, c, C, hc, hC, hform, hbounds, _, _⟩ := periodic_kato_sqrt A
  exact ⟨D.akm_hodge_splitting,
    D.norm_bisectorialRes_le,
    fun t u v w hBv => D.bisectorialRes_left_inv t u v w hBv,
    fun {b Mb} hMb hbm hbb => norm_calderonEval_le D Q b Mb hMb hbm hbb,
    fun u => ⟨hup u, hlo u⟩,
    ⟨QA, c, C, hc, hC, hform, hbounds⟩⟩

end BotgeAnalysis2Lean.Frontiers
