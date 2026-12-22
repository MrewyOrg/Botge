/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.PointwiseLefschetz

/-!
# Pointwise Fourier symbols and Kähler identities on `ℂᵐ`

Builds on `Kahler.PointwiseLefschetz` with:

* Pointwise Fourier symbols `dSymbol`, `dStarSymbol`, `delSymbol`, `delBarSymbol`,
  `delStarSymbol`, `delBarStarSymbol` and their adjoint and anticommutation identities.
* All four Kähler symbol identities:
  - `[Λ, ∂̄_ξ] = -i ∂^*_ξ`, `[Λ, ∂_ξ] = i ∂̄^*_ξ`
  - `[L, ∂̄^*_ξ] = -i ∂_ξ`, `[L, ∂^*_ξ] = i ∂̄_ξ`
  - `∂_ξ ∂̄^*_ξ + ∂̄^*_ξ ∂_ξ = 0`, `∂̄_ξ ∂^*_ξ + ∂^*_ξ ∂̄_ξ = 0`
  - `Δ_{d,ξ} = 2 Δ_{∂,ξ} = 2 Δ_{∂̄,ξ}` and `dSymbol_norm_sq` / `kahler_symbol_delBar_norm_sq`.
* Bidegree preservation for `delSymbol`, `delBarSymbol`, `delStarSymbol`, `delBarStarSymbol`,
  and the `(p, 0)` vanishing lemma `delBarStarSymbol_eq_zero_of_formPQ_zero`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part C: Pointwise Fourier symbols and Kähler identities -/

/-- Holomorphic frequency component `ζ_a = ½ (ξ_{x_a} - i ξ_{y_a})`. -/
def freqHolo {m : ℕ} (ξ : Fin (2 * m) → ℝ) (a : Fin m) : ℂ :=
  (1 / 2 : ℂ) * ((ξ (xIdx a) : ℂ) - Complex.I * (ξ (yIdx a) : ℂ))

/-- Full exterior-derivative symbol `i ∑_j ξ_j e_j`. -/
def dSymbol (m k : ℕ) (ξ : Fin (2 * m) → ℝ) : CExtForm m k →L[ℂ] CExtForm m (k + 1) :=
  Complex.I • ∑ j : Fin (2 * m), (ξ j : ℂ) • cWedgeUnit m k j

/-- Full codifferential symbol `-i ∑_j ξ_j ι_j = (dSymbol)^*`. -/
def dStarSymbol (m k : ℕ) (ξ : Fin (2 * m) → ℝ) : CExtForm m (k + 1) →L[ℂ] CExtForm m k :=
  (-Complex.I) • ∑ j : Fin (2 * m), (ξ j : ℂ) • cInteriorUnit m k j

/-- Holomorphic differential symbol `∂_ξ = i ∑_a ζ_a dz_a`. -/
def delSymbol (m k : ℕ) (ξ : Fin (2 * m) → ℝ) : CExtForm m k →L[ℂ] CExtForm m (k + 1) :=
  Complex.I • ∑ a : Fin m, freqHolo ξ a • dzOp m k a

/-- Antiholomorphic differential symbol `∂̄_ξ = i ∑_a conj(ζ_a) dz̄_a`. -/
def delBarSymbol (m k : ℕ) (ξ : Fin (2 * m) → ℝ) : CExtForm m k →L[ℂ] CExtForm m (k + 1) :=
  Complex.I • ∑ a : Fin m, conj (freqHolo ξ a) • dzbarOp m k a

/-- Adjoint symbol `∂^*_ξ = -i ∑_a conj(ζ_a) dz_a^*`. -/
def delStarSymbol (m k : ℕ) (ξ : Fin (2 * m) → ℝ) : CExtForm m (k + 1) →L[ℂ] CExtForm m k :=
  (-Complex.I) • ∑ a : Fin m, conj (freqHolo ξ a) • dzAdjoint m k a

/-- Adjoint symbol `∂̄^*_ξ = -i ∑_a ζ_a dz̄_a^*`. -/
def delBarStarSymbol (m k : ℕ) (ξ : Fin (2 * m) → ℝ) : CExtForm m (k + 1) →L[ℂ] CExtForm m k :=
  (-Complex.I) • ∑ a : Fin m, freqHolo ξ a • dzbarAdjoint m k a

theorem delSymbol_adjoint (m k : ℕ) (ξ : Fin (2 * m) → ℝ) :
    (delSymbol m k ξ).adjoint = delStarSymbol m k ξ := by
  rw [delSymbol, delStarSymbol, ContinuousLinearMap.adjoint.map_smulₛₗ,
    map_sum, Complex.conj_I]
  refine congrArg ((-Complex.I) • ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [ContinuousLinearMap.adjoint.map_smulₛₗ, dzOp_adjoint]

theorem delBarSymbol_adjoint (m k : ℕ) (ξ : Fin (2 * m) → ℝ) :
    (delBarSymbol m k ξ).adjoint = delBarStarSymbol m k ξ := by
  rw [delBarSymbol, delBarStarSymbol, ContinuousLinearMap.adjoint.map_smulₛₗ,
    map_sum, Complex.conj_I]
  refine congrArg ((-Complex.I) • ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_conj, dzbarOp_adjoint]

theorem delSymbol_add_delBarSymbol (m k : ℕ) (ξ : Fin (2 * m) → ℝ) :
    delSymbol m k ξ + delBarSymbol m k ξ = dSymbol m k ξ := by
  rw [delSymbol, delBarSymbol, dSymbol, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  have hsplit : (Finset.univ : Finset (Fin (2 * m))) =
      (Finset.univ.image xIdx) ∪ (Finset.univ.image yIdx) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    rcases fin2m_eq_xIdx_or_yIdx j with h | h
    · exact Or.inl ⟨pairIdx j, h.symm⟩
    · exact Or.inr ⟨pairIdx j, h.symm⟩
  have hdisj : Disjoint (Finset.univ.image (xIdx (m := m))) (Finset.univ.image yIdx) := by
    rw [Finset.disjoint_left]
    rintro _ hx hy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, hb⟩
    exact xIdx_ne_yIdx a b hb.symm
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => xIdx_injective h),
    Finset.sum_image (fun _ _ _ _ h => yIdx_injective h),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine ContinuousLinearMap.ext fun α => ?_
  simp only [add_apply, sub_apply, smul_apply, dzOp, dzbarOp,
    smul_add, smul_sub, smul_smul, freqHolo, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
  have hx_c : (1 / 2 : ℂ) * ((ξ (xIdx a) : ℂ) - Complex.I * (ξ (yIdx a) : ℂ)) +
      (conj (1 / 2 : ℂ)) * ((ξ (xIdx a) : ℂ) + Complex.I * (ξ (yIdx a) : ℂ)) =
      (ξ (xIdx a) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  have hy_c : ((1 / 2 : ℂ) * ((ξ (xIdx a) : ℂ) - Complex.I * (ξ (yIdx a) : ℂ))) * Complex.I -
      ((conj (1 / 2 : ℂ)) * ((ξ (xIdx a) : ℂ) + Complex.I * (ξ (yIdx a) : ℂ))) * Complex.I =
      (ξ (yIdx a) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  calc _ = ((1 / 2 : ℂ) * ((ξ (xIdx a) : ℂ) - Complex.I * (ξ (yIdx a) : ℂ)) +
          conj (1 / 2 : ℂ) * ((ξ (xIdx a) : ℂ) + Complex.I * (ξ (yIdx a) : ℂ))) •
            cWedgeUnit m k (xIdx a) α +
        (((1 / 2 : ℂ) * ((ξ (xIdx a) : ℂ) - Complex.I * (ξ (yIdx a) : ℂ))) * Complex.I -
          (conj (1 / 2 : ℂ) * ((ξ (xIdx a) : ℂ) + Complex.I * (ξ (yIdx a) : ℂ))) * Complex.I) •
            cWedgeUnit m k (yIdx a) α := by
        module
    _ = _ := by rw [hx_c, hy_c]

theorem delStarSymbol_add_delBarStarSymbol (m k : ℕ) (ξ : Fin (2 * m) → ℝ) :
    delStarSymbol m k ξ + delBarStarSymbol m k ξ = dStarSymbol m k ξ := by
  have h := congrArg ContinuousLinearMap.adjoint (delSymbol_add_delBarSymbol m k ξ)
  rw [ContinuousLinearMap.adjoint.map_add, delSymbol_adjoint, delBarSymbol_adjoint] at h
  rw [h, dSymbol, dStarSymbol, ContinuousLinearMap.adjoint.map_smulₛₗ,
    map_sum, Complex.conj_I]
  refine congrArg ((-Complex.I) • ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_ofReal, cWedgeUnit_adjoint]

theorem delSymbol_sq (m k : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m k) :
    delSymbol m (k + 1) ξ (delSymbol m k ξ α) = 0 := by
  simp only [delSymbol, smul_apply, sum_apply,
    map_smul, map_sum, Finset.smul_sum, smul_smul]
  rw [show (∑ a : Fin m, ∑ b : Fin m,
        (Complex.I * freqHolo ξ a * (Complex.I * freqHolo ξ b)) •
          dzOp m (k + 1) b (dzOp m k a α)) =
      (1 / 2 : ℂ) • ∑ a : Fin m, ∑ b : Fin m,
        (Complex.I * Complex.I * (freqHolo ξ a * freqHolo ξ b)) •
          (dzOp m (k + 1) a (dzOp m k b α) + dzOp m (k + 1) b (dzOp m k a α)) from by
    simp only [smul_add, Finset.sum_add_distrib]
    have hswap : (∑ a : Fin m, ∑ b : Fin m,
        (Complex.I * Complex.I * (freqHolo ξ a * freqHolo ξ b)) •
          dzOp m (k + 1) a (dzOp m k b α)) =
        ∑ a : Fin m, ∑ b : Fin m,
          (Complex.I * Complex.I * (freqHolo ξ a * freqHolo ξ b)) •
            dzOp m (k + 1) b (dzOp m k a α) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring_nf
    rw [hswap, ← two_smul ℂ, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [show Complex.I * freqHolo ξ a * (Complex.I * freqHolo ξ b) =
        Complex.I * Complex.I * (freqHolo ξ a * freqHolo ξ b) by ring]]
  simp_rw [dzOp_anticomm, smul_zero, Finset.sum_const_zero, smul_zero]

theorem delBarSymbol_sq (m k : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m k) :
    delBarSymbol m (k + 1) ξ (delBarSymbol m k ξ α) = 0 := by
  simp only [delBarSymbol, smul_apply, sum_apply,
    map_smul, map_sum, Finset.smul_sum, smul_smul]
  rw [show (∑ a : Fin m, ∑ b : Fin m,
        (Complex.I * conj (freqHolo ξ a) * (Complex.I * conj (freqHolo ξ b))) •
          dzbarOp m (k + 1) b (dzbarOp m k a α)) =
      (1 / 2 : ℂ) • ∑ a : Fin m, ∑ b : Fin m,
        (Complex.I * Complex.I * (conj (freqHolo ξ a) * conj (freqHolo ξ b))) •
          (dzbarOp m (k + 1) a (dzbarOp m k b α) + dzbarOp m (k + 1) b (dzbarOp m k a α)) from by
    simp only [smul_add, Finset.sum_add_distrib]
    have hswap : (∑ a : Fin m, ∑ b : Fin m,
        (Complex.I * Complex.I * (conj (freqHolo ξ a) * conj (freqHolo ξ b))) •
          dzbarOp m (k + 1) a (dzbarOp m k b α)) =
        ∑ a : Fin m, ∑ b : Fin m,
          (Complex.I * Complex.I * (conj (freqHolo ξ a) * conj (freqHolo ξ b))) •
            dzbarOp m (k + 1) b (dzbarOp m k a α) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring_nf
    rw [hswap, ← two_smul ℂ, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [show Complex.I * conj (freqHolo ξ a) * (Complex.I * conj (freqHolo ξ b)) =
        Complex.I * Complex.I * (conj (freqHolo ξ a) * conj (freqHolo ξ b)) by ring]]
  simp_rw [dzbarOp_anticomm, smul_zero, Finset.sum_const_zero, smul_zero]

theorem delSymbol_delBarSymbol_anti (m k : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m k) :
    delSymbol m (k + 1) ξ (delBarSymbol m k ξ α) +
    delBarSymbol m (k + 1) ξ (delSymbol m k ξ α) = 0 := by
  simp only [delSymbol, delBarSymbol, smul_apply,
    sum_apply, map_smul, map_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b a => _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hc : Complex.I * freqHolo ξ a * (Complex.I * conj (freqHolo ξ b)) =
      Complex.I * conj (freqHolo ξ b) * (Complex.I * freqHolo ξ a) := by ring
  rw [← hc, ← smul_add, dzOp_dzbarOp_anticomm, smul_zero]

/-- Elementary commutator `[Λ, dz̄_b] = i dz_b^*` on `1`-forms. -/
theorem dualLefschetz_comm_dzbarOp_one (m : ℕ) (b : Fin m) (α : CExtForm m 1) :
    dualLefschetzOp m 0 (dzbarOp m 1 b α) = Complex.I • dzAdjoint m 0 b α := by
  rw [dualLefschetzOp_eq_holo]
  simp only [smul_apply, sum_apply,
    comp_apply]
  have hterm : ∀ a : Fin m,
      dzbarAdjoint m 0 a (dzAdjoint m 1 a (dzbarOp m 1 b α)) =
      if b = a then (-2 : ℂ) • dzAdjoint m 0 b α else 0 := fun a => by
    have h1 := eq_neg_of_add_eq_zero_right (dzbar_dz_car_succ m 0 b a α)
    rw [h1, map_neg, dzbarAdjoint_dzbarOp_zero m b a (dzAdjoint m 0 a α)]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, smul_smul]
  have hc : (-Complex.I / 2 : ℂ) * (-2 : ℂ) = Complex.I := by ring
  rw [hc]

/-- Elementary commutator `[Λ, dz̄_b] = i dz_b^*` on `(k + 2)`-forms. -/
theorem dualLefschetz_comm_dzbarOp_succ (m k : ℕ) (b : Fin m) (α : CExtForm m (k + 2)) :
    dualLefschetzOp m (k + 1) (dzbarOp m (k + 2) b α) -
      dzbarOp m k b (dualLefschetzOp m k α) =
      Complex.I • dzAdjoint m (k + 1) b α := by
  rw [dualLefschetzOp_eq_holo, dualLefschetzOp_eq_holo]
  simp only [smul_apply, sum_apply,
    comp_apply, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ a : Fin m,
      dzbarAdjoint m (k + 1) a (dzAdjoint m (k + 2) a (dzbarOp m (k + 2) b α)) -
        dzbarOp m k b (dzbarAdjoint m k a (dzAdjoint m (k + 1) a α)) =
      if b = a then (-2 : ℂ) • dzAdjoint m (k + 1) b α else 0 := fun a => by
    have h1 := eq_neg_of_add_eq_zero_right (dzbar_dz_car_succ m (k + 1) b a α)
    rw [h1, map_neg]
    have h2 := dzbar_car_succ m k b a (dzAdjoint m (k + 1) a α)
    have h3 : -dzbarAdjoint m (k + 1) a (dzbarOp m (k + 1) b (dzAdjoint m (k + 1) a α)) -
        dzbarOp m k b (dzbarAdjoint m k a (dzAdjoint m (k + 1) a α)) =
        -(dzbarOp m k b (dzbarAdjoint m k a (dzAdjoint m (k + 1) a α)) +
          dzbarAdjoint m (k + 1) a (dzbarOp m (k + 1) b (dzAdjoint m (k + 1) a α))) := by abel
    rw [h3, h2]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, smul_smul]
  have hc : (-Complex.I / 2 : ℂ) * (-2 : ℂ) = Complex.I := by ring
  rw [hc]

/-- Elementary commutator `[Λ, dz_b] = -i dz̄_b^*` on `1`-forms. -/
theorem dualLefschetz_comm_dzOp_one (m : ℕ) (b : Fin m) (α : CExtForm m 1) :
    dualLefschetzOp m 0 (dzOp m 1 b α) = (-Complex.I) • dzbarAdjoint m 0 b α := by
  rw [dualLefschetzOp_eq_holo]
  simp only [smul_apply, sum_apply,
    comp_apply]
  have hterm : ∀ a : Fin m,
      dzbarAdjoint m 0 a (dzAdjoint m 1 a (dzOp m 1 b α)) =
      if b = a then (2 : ℂ) • dzbarAdjoint m 0 b α else 0 := fun a => by
    have h1 := eq_sub_of_add_eq' (dz_car_succ m 0 b a α)
    rw [h1, map_sub, dzbarAdjoint_dzOp_zero m b a (dzAdjoint m 0 a α), sub_zero]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, smul_smul]
  have hc : (-Complex.I / 2 : ℂ) * (2 : ℂ) = -Complex.I := by ring
  rw [hc]

/-- Elementary commutator `[Λ, dz_b] = -i dz̄_b^*` on `(k + 2)`-forms. -/
theorem dualLefschetz_comm_dzOp_succ (m k : ℕ) (b : Fin m) (α : CExtForm m (k + 2)) :
    dualLefschetzOp m (k + 1) (dzOp m (k + 2) b α) -
      dzOp m k b (dualLefschetzOp m k α) =
      (-Complex.I) • dzbarAdjoint m (k + 1) b α := by
  rw [dualLefschetzOp_eq_holo, dualLefschetzOp_eq_holo]
  simp only [smul_apply, sum_apply,
    comp_apply, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ a : Fin m,
      dzbarAdjoint m (k + 1) a (dzAdjoint m (k + 2) a (dzOp m (k + 2) b α)) -
        dzOp m k b (dzbarAdjoint m k a (dzAdjoint m (k + 1) a α)) =
      if b = a then (2 : ℂ) • dzbarAdjoint m (k + 1) b α else 0 := fun a => by
    have h1 := eq_sub_of_add_eq' (dz_car_succ m (k + 1) b a α)
    rw [h1, map_sub]
    have h2 := eq_neg_of_add_eq_zero_right (dz_dzbar_car_succ m k b a (dzAdjoint m (k + 1) a α))
    rw [h2, sub_neg_eq_add, add_sub_cancel_right]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, smul_smul]
  have hc : (-Complex.I / 2 : ℂ) * (2 : ℂ) = -Complex.I := by ring
  rw [hc]

/-- Kähler symbol identity `[Λ, ∂̄_ξ] = -i ∂^*_ξ` on `1`-forms. -/
theorem kahler_symbol_Lambda_delBar_one (m : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m 1) :
    dualLefschetzOp m 0 (delBarSymbol m 1 ξ α) = (-Complex.I) • delStarSymbol m 0 ξ α := by
  simp only [delBarSymbol, delStarSymbol, smul_apply,
    sum_apply, map_smul, map_sum, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dualLefschetz_comm_dzbarOp_one, smul_smul]
  congr 1; simp; ring

/-- Kähler symbol identity `[Λ, ∂̄_ξ] = -i ∂^*_ξ` on `(k + 2)`-forms. -/
theorem kahler_symbol_Lambda_delBar_succ (m k : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m (k + 2)) :
    dualLefschetzOp m (k + 1) (delBarSymbol m (k + 2) ξ α) -
      delBarSymbol m k ξ (dualLefschetzOp m k α) =
      (-Complex.I) • delStarSymbol m (k + 1) ξ α := by
  simp only [delBarSymbol, delStarSymbol, smul_apply,
    sum_apply, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dualLefschetz_comm_dzbarOp_succ, smul_smul]
  congr 1; simp; ring

/-- Kähler symbol identity `[Λ, ∂_ξ] = i ∂̄^*_ξ` on `1`-forms. -/
theorem kahler_symbol_Lambda_del_one (m : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m 1) :
    dualLefschetzOp m 0 (delSymbol m 1 ξ α) = Complex.I • delBarStarSymbol m 0 ξ α := by
  simp only [delSymbol, delBarStarSymbol, smul_apply,
    sum_apply, map_smul, map_sum, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dualLefschetz_comm_dzOp_one, smul_smul]
  congr 1; simp; ring

/-- Kähler symbol identity `[Λ, ∂_ξ] = i ∂̄^*_ξ` on `(k + 2)`-forms. -/
theorem kahler_symbol_Lambda_del_succ (m k : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m (k + 2)) :
    dualLefschetzOp m (k + 1) (delSymbol m (k + 2) ξ α) -
      delSymbol m k ξ (dualLefschetzOp m k α) =
      Complex.I • delBarStarSymbol m (k + 1) ξ α := by
  simp only [delSymbol, delBarStarSymbol, smul_apply,
    sum_apply, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dualLefschetz_comm_dzOp_succ, smul_smul]
  congr 1; simp; ring

/-- Kähler symbol identity `[L, ∂̄^*_ξ] = -i ∂_ξ` on `0`-forms. -/
theorem kahler_symbol_L_delBarStar_zero (m : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m 0) :
    delBarStarSymbol m 1 ξ (lefschetzOp m 0 α) = Complex.I • delSymbol m 0 ξ α := by
  have h := congrArg ContinuousLinearMap.adjoint
    (ContinuousLinearMap.ext fun β => kahler_symbol_Lambda_delBar_one m ξ β :
      (dualLefschetzOp m 0).comp (delBarSymbol m 1 ξ) = (-Complex.I) • delStarSymbol m 0 ξ)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint.map_smulₛₗ,
    show (dualLefschetzOp m 0).adjoint = lefschetzOp m 0 by
      rw [dualLefschetzOp, ContinuousLinearMap.adjoint_adjoint],
    delBarSymbol_adjoint,
    show (delStarSymbol m 0 ξ).adjoint = delSymbol m 0 ξ by
      rw [← delSymbol_adjoint, ContinuousLinearMap.adjoint_adjoint]] at h
  have hc : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
  rw [hc] at h
  exact congrArg (fun T => T α) h

/-- Kähler symbol identity `[L, ∂̄^*_ξ] = -i ∂_ξ` on `(k + 1)`-forms. -/
theorem kahler_symbol_L_delBarStar_succ (m k : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m (k + 1)) :
    lefschetzOp m k (delBarStarSymbol m k ξ α) -
      delBarStarSymbol m (k + 2) ξ (lefschetzOp m (k + 1) α) =
      (-Complex.I) • delSymbol m (k + 1) ξ α := by
  refine ext_inner_left ℂ fun β => ?_
  have h1 : ⟪β, lefschetzOp m k (delBarStarSymbol m k ξ α)⟫_ℂ =
      ⟪delBarSymbol m k ξ (dualLefschetzOp m k β), α⟫_ℂ := by
    calc ⟪β, lefschetzOp m k (delBarStarSymbol m k ξ α)⟫_ℂ
        = ⟪dualLefschetzOp m k β, delBarStarSymbol m k ξ α⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left (lefschetzOp m k) _ _).symm
      _ = ⟪delBarSymbol m k ξ (dualLefschetzOp m k β), α⟫_ℂ := by
            rw [← delBarSymbol_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have h2 : ⟪β, delBarStarSymbol m (k + 2) ξ (lefschetzOp m (k + 1) α)⟫_ℂ =
      ⟪dualLefschetzOp m (k + 1) (delBarSymbol m (k + 2) ξ β), α⟫_ℂ := by
    calc ⟪β, delBarStarSymbol m (k + 2) ξ (lefschetzOp m (k + 1) α)⟫_ℂ
        = ⟪delBarSymbol m (k + 2) ξ β, lefschetzOp m (k + 1) α⟫_ℂ := by
            rw [← delBarSymbol_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪dualLefschetzOp m (k + 1) (delBarSymbol m (k + 2) ξ β), α⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left (lefschetzOp m (k + 1)) _ _).symm
  have h3 : ⟪β, (-Complex.I) • delSymbol m (k + 1) ξ α⟫_ℂ =
      ⟪Complex.I • delStarSymbol m (k + 1) ξ β, α⟫_ℂ := by
    rw [inner_smul_right, inner_smul_left, ← delSymbol_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    simp
  rw [inner_sub_right, h1, h2, h3, ← inner_sub_left,
    ← neg_sub (dualLefschetzOp m (k + 1) (delBarSymbol m (k + 2) ξ β)),
    kahler_symbol_Lambda_delBar_succ m k ξ β, neg_smul, neg_neg]

/-- Kähler symbol identity `[L, ∂^*_ξ] = i ∂̄_ξ` on `0`-forms. -/
theorem kahler_symbol_L_delStar_zero (m : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m 0) :
    delStarSymbol m 1 ξ (lefschetzOp m 0 α) = (-Complex.I) • delBarSymbol m 0 ξ α := by
  refine ext_inner_left ℂ fun β => ?_
  calc ⟪β, delStarSymbol m 1 ξ (lefschetzOp m 0 α)⟫_ℂ
      = ⟪delSymbol m 1 ξ β, lefschetzOp m 0 α⟫_ℂ := by
          rw [← delSymbol_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪dualLefschetzOp m 0 (delSymbol m 1 ξ β), α⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left (lefschetzOp m 0) _ _).symm
    _ = ⟪Complex.I • delBarStarSymbol m 0 ξ β, α⟫_ℂ := by
          rw [kahler_symbol_Lambda_del_one m ξ β]
    _ = ⟪β, (-Complex.I) • delBarSymbol m 0 ξ α⟫_ℂ := by
          rw [inner_smul_left, inner_smul_right, ← delBarSymbol_adjoint,
            ContinuousLinearMap.adjoint_inner_left]
          simp

/-- Kähler symbol identity `[L, ∂^*_ξ] = i ∂̄_ξ` on `(k + 1)`-forms. -/
theorem kahler_symbol_L_delStar_succ (m k : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m (k + 1)) :
    lefschetzOp m k (delStarSymbol m k ξ α) -
      delStarSymbol m (k + 2) ξ (lefschetzOp m (k + 1) α) =
      Complex.I • delBarSymbol m (k + 1) ξ α := by
  refine ext_inner_left ℂ fun β => ?_
  have h1 : ⟪β, lefschetzOp m k (delStarSymbol m k ξ α)⟫_ℂ =
      ⟪delSymbol m k ξ (dualLefschetzOp m k β), α⟫_ℂ := by
    calc ⟪β, lefschetzOp m k (delStarSymbol m k ξ α)⟫_ℂ
        = ⟪dualLefschetzOp m k β, delStarSymbol m k ξ α⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left (lefschetzOp m k) _ _).symm
      _ = ⟪delSymbol m k ξ (dualLefschetzOp m k β), α⟫_ℂ := by
            rw [← delSymbol_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have h2 : ⟪β, delStarSymbol m (k + 2) ξ (lefschetzOp m (k + 1) α)⟫_ℂ =
      ⟪dualLefschetzOp m (k + 1) (delSymbol m (k + 2) ξ β), α⟫_ℂ := by
    calc ⟪β, delStarSymbol m (k + 2) ξ (lefschetzOp m (k + 1) α)⟫_ℂ
        = ⟪delSymbol m (k + 2) ξ β, lefschetzOp m (k + 1) α⟫_ℂ := by
            rw [← delSymbol_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪dualLefschetzOp m (k + 1) (delSymbol m (k + 2) ξ β), α⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left (lefschetzOp m (k + 1)) _ _).symm
  have h3 : ⟪β, Complex.I • delBarSymbol m (k + 1) ξ α⟫_ℂ =
      ⟪(-Complex.I) • delBarStarSymbol m (k + 1) ξ β, α⟫_ℂ := by
    rw [inner_smul_right, inner_smul_left, ← delBarSymbol_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    simp
  rw [inner_sub_right, h1, h2, h3, ← inner_sub_left,
    ← neg_sub (dualLefschetzOp m (k + 1) (delSymbol m (k + 2) ξ β)),
    kahler_symbol_Lambda_del_succ m k ξ β, neg_smul]

/-- Anticommutation `∂̄^*_ξ (∂_ξ α) = 0` on `0`-forms. -/
theorem kahler_symbol_del_delBarStar_anti_zero (m : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m 0) :
    delBarStarSymbol m 0 ξ (delSymbol m 0 ξ α) = 0 := by
  have h := kahler_symbol_Lambda_del_one m ξ (delSymbol m 0 ξ α)
  rw [delSymbol_sq m 0 ξ α, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero

/-- Anticommutation `∂_ξ ∂̄^*_ξ + ∂̄^*_ξ ∂_ξ = 0` on `(k + 1)`-forms. -/
theorem kahler_symbol_del_delBarStar_anti_succ (m k : ℕ) (ξ : Fin (2 * m) → ℝ)
    (α : CExtForm m (k + 1)) :
    delSymbol m k ξ (delBarStarSymbol m k ξ α) +
      delBarStarSymbol m (k + 1) ξ (delSymbol m (k + 1) ξ α) = 0 := by
  have h1 := kahler_symbol_Lambda_del_succ m k ξ (delSymbol m (k + 1) ξ α)
  rw [delSymbol_sq m (k + 1) ξ α, map_zero, zero_sub] at h1
  have h0 : Complex.I • (delSymbol m k ξ (delBarStarSymbol m k ξ α) +
      delBarStarSymbol m (k + 1) ξ (delSymbol m (k + 1) ξ α)) = 0 := by
    rw [smul_add, ← h1]
    cases k with
    | zero =>
      rw [kahler_symbol_Lambda_del_one m ξ α, map_smul, add_neg_cancel]
    | succ k' =>
      have h2 := kahler_symbol_Lambda_del_succ m k' ξ α
      have := congrArg (delSymbol m (k' + 1) ξ) h2
      rw [map_sub, map_smul, delSymbol_sq m k' ξ (dualLefschetzOp m k' α), sub_zero] at this
      rw [← this]
      change (delSymbol m (k' + 1) ξ) ((dualLefschetzOp m (k' + 1)) ((delSymbol m (k' + 2) ξ) α)) +
        -(delSymbol m (k' + 1) ξ) ((dualLefschetzOp m (k' + 1)) ((delSymbol m (k' + 2) ξ) α)) = 0
      abel
  exact (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero

/-- Anticommutation `∂^*_ξ (∂̄_ξ α) = 0` on `0`-forms. -/
theorem kahler_symbol_delBar_delStar_anti_zero (m : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m 0) :
    delStarSymbol m 0 ξ (delBarSymbol m 0 ξ α) = 0 := by
  have h := kahler_symbol_Lambda_delBar_one m ξ (delBarSymbol m 0 ξ α)
  rw [delBarSymbol_sq m 0 ξ α, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

/-- Anticommutation `∂̄_ξ ∂^*_ξ + ∂^*_ξ ∂̄_ξ = 0` on `(k + 1)`-forms. -/
theorem kahler_symbol_delBar_delStar_anti_succ (m k : ℕ) (ξ : Fin (2 * m) → ℝ)
    (α : CExtForm m (k + 1)) :
    delBarSymbol m k ξ (delStarSymbol m k ξ α) +
      delStarSymbol m (k + 1) ξ (delBarSymbol m (k + 1) ξ α) = 0 := by
  have h1 := kahler_symbol_Lambda_delBar_succ m k ξ (delBarSymbol m (k + 1) ξ α)
  rw [delBarSymbol_sq m (k + 1) ξ α, map_zero, zero_sub] at h1
  have h0 : (-Complex.I) • (delBarSymbol m k ξ (delStarSymbol m k ξ α) +
      delStarSymbol m (k + 1) ξ (delBarSymbol m (k + 1) ξ α)) = 0 := by
    rw [smul_add, ← h1]
    cases k with
    | zero =>
      rw [kahler_symbol_Lambda_delBar_one m ξ α, map_smul]
      abel
    | succ k' =>
      have h2 := kahler_symbol_Lambda_delBar_succ m k' ξ α
      have := congrArg (delBarSymbol m (k' + 1) ξ) h2
      rw [map_sub, map_smul, delBarSymbol_sq m k' ξ (dualLefschetzOp m k' α), sub_zero] at this
      rw [← this]; abel
  exact (smul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

/-- Equality of symbol Laplacians `Δ_{∂,ξ} = Δ_{∂̄,ξ}` and `Δ_{d,ξ} = 2 Δ_{∂̄,ξ}` on `0`-forms. -/
theorem kahler_symbol_laplacian_eq_zero (m : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m 0) :
    delStarSymbol m 0 ξ (delSymbol m 0 ξ α) =
      delBarStarSymbol m 0 ξ (delBarSymbol m 0 ξ α) ∧
    dStarSymbol m 0 ξ (dSymbol m 0 ξ α) =
      (2 : ℂ) • delBarStarSymbol m 0 ξ (delBarSymbol m 0 ξ α) := by
  have h1 : delStarSymbol m 0 ξ (delSymbol m 0 ξ α) =
      delBarStarSymbol m 0 ξ (delBarSymbol m 0 ξ α) := by
    have hA : delBarSymbol m 1 ξ (delSymbol m 0 ξ α) =
        -delSymbol m 1 ξ (delBarSymbol m 0 ξ α) :=
      eq_neg_of_add_eq_zero_right (delSymbol_delBarSymbol_anti m 0 ξ α)
    have hL := kahler_symbol_Lambda_delBar_one m ξ (delSymbol m 0 ξ α)
    rw [hA, map_neg] at hL
    have h3 : (-Complex.I) • delStarSymbol m 0 ξ (delSymbol m 0 ξ α) =
        (-Complex.I) • delBarStarSymbol m 0 ξ (delBarSymbol m 0 ξ α) := by
      rw [← hL]
      have h0 : dualLefschetzOp m 0 (delSymbol m 1 ξ (delBarSymbol m 0 ξ α)) =
          Complex.I • delBarStarSymbol m 0 ξ (delBarSymbol m 0 ξ α) :=
        kahler_symbol_Lambda_del_one m ξ (delBarSymbol m 0 ξ α)
      rw [h0, neg_smul]
    exact (smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero)).mp h3
  refine ⟨h1, ?_⟩
  rw [← delSymbol_add_delBarSymbol, ← delStarSymbol_add_delBarStarSymbol]
  simp only [add_apply, map_add,
    kahler_symbol_del_delBarStar_anti_zero, kahler_symbol_delBar_delStar_anti_zero,
    add_zero, zero_add, h1, two_smul]

private theorem kahler_symbol_del_laplacian_eq_delBar_one (m : ℕ) (ξ : Fin (2 * m) → ℝ)
    (α : CExtForm m 1) :
    (delSymbol m 0 ξ (delStarSymbol m 0 ξ α) +
      delStarSymbol m 1 ξ (delSymbol m 1 ξ α)) =
    (delBarSymbol m 0 ξ (delBarStarSymbol m 0 ξ α) +
      delBarStarSymbol m 1 ξ (delBarSymbol m 1 ξ α)) := by
  have hL : (-Complex.I) • (delSymbol m 0 ξ (delStarSymbol m 0 ξ α) +
      delStarSymbol m 1 ξ (delSymbol m 1 ξ α)) =
      (-Complex.I) • (delBarSymbol m 0 ξ (delBarStarSymbol m 0 ξ α) +
      delBarStarSymbol m 1 ξ (delBarSymbol m 1 ξ α)) := by
    have ha1 := kahler_symbol_Lambda_delBar_succ m 0 ξ (delSymbol m 1 ξ α)
    have hcomm1 : delBarSymbol m 2 ξ (delSymbol m 1 ξ α) =
        -delSymbol m 2 ξ (delBarSymbol m 1 ξ α) :=
      eq_neg_of_add_eq_zero_right (delSymbol_delBarSymbol_anti m 1 ξ α)
    rw [hcomm1, map_neg] at ha1
    have hterm2 : (-Complex.I) • delStarSymbol m 1 ξ (delSymbol m 1 ξ α) =
        -dualLefschetzOp m 1 (delSymbol m 2 ξ (delBarSymbol m 1 ξ α)) -
        delBarSymbol m 0 ξ (dualLefschetzOp m 0 (delSymbol m 1 ξ α)) := ha1.symm
    have hterm1 : (-Complex.I) • delSymbol m 0 ξ (delStarSymbol m 0 ξ α) =
        delSymbol m 0 ξ ((-Complex.I) • delStarSymbol m 0 ξ α) := (map_smul _ _ _).symm
    rw [smul_add, hterm1, hterm2]
    let A0 : CExtForm m 1 := dualLefschetzOp m 1 (delSymbol m 2 ξ (delBarSymbol m 1 ξ α))
    let B0 : CExtForm m 1 := delSymbol m 0 ξ (dualLefschetzOp m 0 (delBarSymbol m 1 ξ α))
    let C0 : CExtForm m 1 := delBarSymbol m 0 ξ (dualLefschetzOp m 0 (delSymbol m 1 ξ α))
    have hΛd : (-Complex.I) • delStarSymbol m 0 ξ α =
        dualLefschetzOp m 0 (delBarSymbol m 1 ξ α) :=
      (kahler_symbol_Lambda_delBar_one m ξ α).symm
    have hL1 : delSymbol m 0 ξ ((-Complex.I) • delStarSymbol m 0 ξ α) = B0 := by
      rw [hΛd]
    have hR1 : (-Complex.I) • delBarStarSymbol m 1 ξ (delBarSymbol m 1 ξ α) = -(A0 - B0) := by
      rw [neg_smul, ← kahler_symbol_Lambda_del_succ m 0 ξ (delBarSymbol m 1 ξ α)]
    have hR2 : (-Complex.I) • delBarSymbol m 0 ξ (delBarStarSymbol m 0 ξ α) = -C0 := by
      rw [neg_smul, ← map_smul, ← kahler_symbol_Lambda_del_one m ξ α]
    have hR0 : (-Complex.I) • (delBarSymbol m 0 ξ (delBarStarSymbol m 0 ξ α) +
        delBarStarSymbol m 1 ξ (delBarSymbol m 1 ξ α)) = -C0 + -(A0 - B0) := by
      rw [smul_add, hR2, hR1]
    rw [hL1, hR0]
    abel
  exact (smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero)).mp hL

private theorem kahler_symbol_del_laplacian_eq_delBar_add_two (m k' : ℕ) (ξ : Fin (2 * m) → ℝ)
    (α : CExtForm m (k' + 1 + 1)) :
    (delSymbol m (k' + 1) ξ (delStarSymbol m (k' + 1) ξ α) +
      delStarSymbol m (k' + 1 + 1) ξ (delSymbol m (k' + 1 + 1) ξ α)) =
    (delBarSymbol m (k' + 1) ξ (delBarStarSymbol m (k' + 1) ξ α) +
      delBarStarSymbol m (k' + 1 + 1) ξ (delBarSymbol m (k' + 1 + 1) ξ α)) := by
  have hL : (-Complex.I) • (delSymbol m (k' + 1) ξ (delStarSymbol m (k' + 1) ξ α) +
      delStarSymbol m (k' + 1 + 1) ξ (delSymbol m (k' + 1 + 1) ξ α)) =
      (-Complex.I) • (delBarSymbol m (k' + 1) ξ (delBarStarSymbol m (k' + 1) ξ α) +
      delBarStarSymbol m (k' + 1 + 1) ξ (delBarSymbol m (k' + 1 + 1) ξ α)) := by
    have ha1 := kahler_symbol_Lambda_delBar_succ m (k' + 1) ξ (delSymbol m (k' + 1 + 1) ξ α)
    have hcomm1 : delBarSymbol m (k' + 1 + 2) ξ (delSymbol m (k' + 1 + 1) ξ α) =
        -delSymbol m (k' + 1 + 2) ξ (delBarSymbol m (k' + 1 + 1) ξ α) :=
      eq_neg_of_add_eq_zero_right (delSymbol_delBarSymbol_anti m (k' + 1 + 1) ξ α)
    rw [hcomm1, map_neg] at ha1
    have hterm2 := ha1.symm
    have hterm1 : (-Complex.I) • delSymbol m (k' + 1) ξ (delStarSymbol m (k' + 1) ξ α) =
        delSymbol m (k' + 1) ξ ((-Complex.I) • delStarSymbol m (k' + 1) ξ α) :=
      (map_smul _ _ _).symm
    have hΛd := (kahler_symbol_Lambda_delBar_succ m k' ξ α).symm
    have hcomm2 : delSymbol m (k' + 1) ξ (delBarSymbol m k' ξ (dualLefschetzOp m k' α)) =
        -delBarSymbol m (k' + 1) ξ (delSymbol m k' ξ (dualLefschetzOp m k' α)) :=
      eq_neg_of_add_eq_zero_left (delSymbol_delBarSymbol_anti m k' ξ (dualLefschetzOp m k' α))
    have hL1 := congrArg (delSymbol m (k' + 1) ξ) hΛd
    rw [map_sub, hcomm2, sub_neg_eq_add] at hL1
    have hR1 : (-Complex.I) • delBarStarSymbol m (k' + 1 + 1) ξ
        (delBarSymbol m (k' + 1 + 1) ξ α) =
        -(dualLefschetzOp m (k' + 1 + 1)
            (delSymbol m (k' + 1 + 2) ξ (delBarSymbol m (k' + 1 + 1) ξ α)) -
          delSymbol m (k' + 1) ξ
            (dualLefschetzOp m (k' + 1) (delBarSymbol m (k' + 1 + 1) ξ α))) := by
      rw [neg_smul, ← kahler_symbol_Lambda_del_succ m (k' + 1) ξ
        (delBarSymbol m (k' + 1 + 1) ξ α)]
    have hR2 : (-Complex.I) • delBarSymbol m (k' + 1) ξ (delBarStarSymbol m (k' + 1) ξ α) =
        -(delBarSymbol m (k' + 1) ξ (dualLefschetzOp m (k' + 1) (delSymbol m (k' + 2) ξ α)) -
          delBarSymbol m (k' + 1) ξ (delSymbol m k' ξ (dualLefschetzOp m k' α))) := by
      rw [neg_smul, ← map_smul, ← kahler_symbol_Lambda_del_succ m k' ξ α, map_sub]
    rw [smul_add, hterm1, hterm2, hL1, smul_add, hR2, hR1]
    abel
  exact (smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero)).mp hL

/-- Equality of symbol Laplacians `Δ_{∂,ξ} = Δ_{∂̄,ξ}` and `Δ_{d,ξ} = 2 Δ_{∂̄,ξ}` on
`(k + 1)`-forms. -/
theorem kahler_symbol_laplacian_eq_succ (m k : ℕ) (ξ : Fin (2 * m) → ℝ)
    (α : CExtForm m (k + 1)) :
    (delSymbol m k ξ (delStarSymbol m k ξ α) +
      delStarSymbol m (k + 1) ξ (delSymbol m (k + 1) ξ α)) =
    (delBarSymbol m k ξ (delBarStarSymbol m k ξ α) +
      delBarStarSymbol m (k + 1) ξ (delBarSymbol m (k + 1) ξ α)) ∧
    (dSymbol m k ξ (dStarSymbol m k ξ α) +
      dStarSymbol m (k + 1) ξ (dSymbol m (k + 1) ξ α)) =
    (2 : ℂ) • (delBarSymbol m k ξ (delBarStarSymbol m k ξ α) +
      delBarStarSymbol m (k + 1) ξ (delBarSymbol m (k + 1) ξ α)) := by
  have h1 :
      (delSymbol m k ξ (delStarSymbol m k ξ α) +
        delStarSymbol m (k + 1) ξ (delSymbol m (k + 1) ξ α)) =
      (delBarSymbol m k ξ (delBarStarSymbol m k ξ α) +
        delBarStarSymbol m (k + 1) ξ (delBarSymbol m (k + 1) ξ α)) := by
    cases k with
    | zero => exact kahler_symbol_del_laplacian_eq_delBar_one m ξ α
    | succ k' => exact kahler_symbol_del_laplacian_eq_delBar_add_two m k' ξ α
  refine ⟨h1, ?_⟩
  rw [← delSymbol_add_delBarSymbol, ← delStarSymbol_add_delBarStarSymbol,
    ← delSymbol_add_delBarSymbol, ← delStarSymbol_add_delBarStarSymbol]
  simp only [add_apply, map_add]
  have ha1 := kahler_symbol_del_delBarStar_anti_succ m k ξ α
  have ha2 := kahler_symbol_delBar_delStar_anti_succ m k ξ α
  calc _ = (delSymbol m k ξ (delStarSymbol m k ξ α) +
          delStarSymbol m (k + 1) ξ (delSymbol m (k + 1) ξ α)) +
        (delBarSymbol m k ξ (delBarStarSymbol m k ξ α) +
          delBarStarSymbol m (k + 1) ξ (delBarSymbol m (k + 1) ξ α)) +
        ((delSymbol m k ξ (delBarStarSymbol m k ξ α) +
          delBarStarSymbol m (k + 1) ξ (delSymbol m (k + 1) ξ α)) +
        (delBarSymbol m k ξ (delStarSymbol m k ξ α) +
          delStarSymbol m (k + 1) ξ (delBarSymbol m (k + 1) ξ α))) := by abel
    _ = (2 : ℂ) • (delBarSymbol m k ξ (delBarStarSymbol m k ξ α) +
          delBarStarSymbol m (k + 1) ξ (delBarSymbol m (k + 1) ξ α)) := by
        rw [ha1, ha2, h1, add_zero, add_zero, two_smul]

/-- Complexified real Clifford norm identity:
`‖d_ξ α‖² + ‖d^*_ξ α‖² = (∑_j ξ_j²) ‖α‖²`. -/
theorem dSymbol_norm_sq (m k : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m k) :
    ‖dSymbol m k ξ α‖ ^ 2 +
      (match k with
        | 0 => (0 : ℝ)
        | k' + 1 => ‖dStarSymbol m k' ξ α‖ ^ 2) =
    (∑ j : Fin (2 * m), ξ j ^ 2) * ‖α‖ ^ 2 := by
  have hd : ‖dSymbol m k ξ α‖ ^ 2 =
      ‖∑ j : Fin (2 * m), ξ j • wedgeUnit (2 * m) k j α.re‖ ^ 2 +
      ‖∑ j : Fin (2 * m), ξ j • wedgeUnit (2 * m) k j α.im‖ ^ 2 := by
    rw [dSymbol, smul_apply, norm_smul, Complex.norm_I, one_mul,
      sum_apply, Complexify.norm_sq_def]
    have hre_s : (∑ j : Fin (2 * m), ((ξ j : ℂ) • cWedgeUnit m k j) α).re =
        ∑ j : Fin (2 * m), ξ j • wedgeUnit (2 * m) k j α.re := by
      rw [complexify_re_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [smul_apply, Complexify.complex_smul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
        rfl
    have him_s : (∑ j : Fin (2 * m), ((ξ j : ℂ) • cWedgeUnit m k j) α).im =
        ∑ j : Fin (2 * m), ξ j • wedgeUnit (2 * m) k j α.im := by
      rw [complexify_im_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [smul_apply, Complexify.complex_smul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add]
        rfl
    rw [hre_s, him_s]
  have hre := clifford_norm_sq (2 * m) k ξ α.re
  have him := clifford_norm_sq (2 * m) k ξ α.im
  have hα : ‖α‖ ^ 2 = ‖α.re‖ ^ 2 + ‖α.im‖ ^ 2 := Complexify.norm_sq_def α
  cases k with
  | zero =>
    dsimp only at hre him ⊢
    rw [hd, hα, mul_add]; linarith
  | succ k' =>
    have hds : ‖dStarSymbol m k' ξ α‖ ^ 2 =
        ‖∑ j : Fin (2 * m), ξ j • interiorUnit (2 * m) k' j α.re‖ ^ 2 +
        ‖∑ j : Fin (2 * m), ξ j • interiorUnit (2 * m) k' j α.im‖ ^ 2 := by
      rw [dStarSymbol, smul_apply, norm_smul, norm_neg, Complex.norm_I, one_mul,
        sum_apply, Complexify.norm_sq_def]
      have hre_s : (∑ j : Fin (2 * m), ((ξ j : ℂ) • cInteriorUnit m k' j) α).re =
          ∑ j : Fin (2 * m), ξ j • interiorUnit (2 * m) k' j α.re := by
        rw [complexify_re_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [smul_apply, Complexify.complex_smul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
          rfl
      have him_s : (∑ j : Fin (2 * m), ((ξ j : ℂ) • cInteriorUnit m k' j) α).im =
          ∑ j : Fin (2 * m), ξ j • interiorUnit (2 * m) k' j α.im := by
        rw [complexify_im_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [smul_apply, Complexify.complex_smul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add]
          rfl
      rw [hre_s, him_s]
    dsimp only at hre him ⊢
    rw [hd, hds, hα, mul_add]
    linarith

/-- Kähler symbol norm identity (key for `DomBoth = H¹` of the Dolbeault complex):
`‖∂̄_ξ α‖² + ‖∂̄^*_ξ α‖² = ½ (∑_j ξ_j²) ‖α‖²`. -/
theorem kahler_symbol_delBar_norm_sq (m k : ℕ) (ξ : Fin (2 * m) → ℝ) (α : CExtForm m k) :
    ‖delBarSymbol m k ξ α‖ ^ 2 +
      (match k with
        | 0 => (0 : ℝ)
        | k' + 1 => ‖delBarStarSymbol m k' ξ α‖ ^ 2) =
    (1 / 2 : ℝ) * (∑ j : Fin (2 * m), ξ j ^ 2) * ‖α‖ ^ 2 := by
  have hd := dSymbol_norm_sq m k ξ α
  have hnorm_re : ∀ {d : ℕ} (v : CExtForm m d),
      ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 := fun v => by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hinner_d : ∀ (x : CExtForm m k),
      ‖dSymbol m k ξ x‖ ^ 2 = (⟪x, dStarSymbol m k ξ (dSymbol m k ξ x)⟫_ℂ).re := fun x => by
    have hadj : (dSymbol m k ξ).adjoint = dStarSymbol m k ξ := by
      rw [← delSymbol_add_delBarSymbol, map_add, delSymbol_adjoint, delBarSymbol_adjoint,
        delStarSymbol_add_delBarStarSymbol]
    rw [← hadj, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    exact (hnorm_re (dSymbol m k ξ x)).symm
  have hinner_db : ∀ (x : CExtForm m k),
      ‖delBarSymbol m k ξ x‖ ^ 2 =
        (⟪x, delBarStarSymbol m k ξ (delBarSymbol m k ξ x)⟫_ℂ).re := fun x => by
    rw [← delBarSymbol_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    exact (hnorm_re (delBarSymbol m k ξ x)).symm
  cases k with
  | zero =>
    have hlap := (kahler_symbol_laplacian_eq_zero m ξ α).2
    have hre_eq : (⟪α, dStarSymbol m 0 ξ (dSymbol m 0 ξ α)⟫_ℂ).re =
        2 * (⟪α, delBarStarSymbol m 0 ξ (delBarSymbol m 0 ξ α)⟫_ℂ).re := by
      rw [hlap, inner_smul_right]; simp
    dsimp only at hd ⊢
    rw [add_zero] at hd ⊢
    rw [hinner_d α] at hd
    rw [hinner_db α]
    linarith
  | succ k' =>
    have hlap := (kahler_symbol_laplacian_eq_succ m k' ξ α).2
    have hds : ‖dStarSymbol m k' ξ α‖ ^ 2 =
        (⟪α, dSymbol m k' ξ (dStarSymbol m k' ξ α)⟫_ℂ).re := by
      have hd1 : (delSymbol m k' ξ).adjoint = delStarSymbol m k' ξ := delSymbol_adjoint m k' ξ
      have hd2 : (delBarSymbol m k' ξ).adjoint = delBarStarSymbol m k' ξ :=
        delBarSymbol_adjoint m k' ξ
      have hds1 : (delStarSymbol m k' ξ).adjoint = delSymbol m k' ξ := by
        rw [← hd1]; exact ContinuousLinearMap.adjoint_adjoint _
      have hds2 : (delBarStarSymbol m k' ξ).adjoint = delBarSymbol m k' ξ := by
        rw [← hd2]; exact ContinuousLinearMap.adjoint_adjoint _
      have hadj : (dStarSymbol m k' ξ).adjoint = dSymbol m k' ξ := by
        rw [← delStarSymbol_add_delBarStarSymbol, ContinuousLinearMap.adjoint.map_add,
          hds1, hds2, delSymbol_add_delBarSymbol]
      rw [← hadj, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      exact (hnorm_re (dStarSymbol m k' ξ α)).symm
    have hdbs : ‖delBarStarSymbol m k' ξ α‖ ^ 2 =
        (⟪α, delBarSymbol m k' ξ (delBarStarSymbol m k' ξ α)⟫_ℂ).re := by
      have hds2 : (delBarStarSymbol m k' ξ).adjoint = delBarSymbol m k' ξ := by
        rw [← delBarSymbol_adjoint]; exact ContinuousLinearMap.adjoint_adjoint _
      rw [← hds2, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      exact (hnorm_re (delBarStarSymbol m k' ξ α)).symm
    have hre_eq :
        (⟪α, dSymbol m k' ξ (dStarSymbol m k' ξ α) +
            dStarSymbol m (k' + 1) ξ (dSymbol m (k' + 1) ξ α)⟫_ℂ).re =
        2 * (⟪α, delBarSymbol m k' ξ (delBarStarSymbol m k' ξ α) +
            delBarStarSymbol m (k' + 1) ξ (delBarSymbol m (k' + 1) ξ α)⟫_ℂ).re := by
      rw [hlap, inner_smul_right]; simp
    rw [inner_add_right, inner_add_right, Complex.add_re, Complex.add_re] at hre_eq
    dsimp only at hd ⊢
    rw [hinner_d α, hds] at hd
    rw [hinner_db α, hdbs]
    linarith

/-- Pair-prefix sign `(-1)^{∑_{b < a} (1_{b ∈ P} + 1_{b ∈ Q})}` for slot `a`. -/
def pairPrefixSign {m : ℕ} (a : Fin m) (P Q : Finset (Fin m)) : ℝ :=
  (-1 : ℝ) ^ ∑ b ∈ Finset.univ.filter (· < a), pairDeg P Q b

private theorem wedgeSign_xIdx_eq_pairPrefixSign {m p q : ℕ} (a : Fin m)
    (P : FormIdx m p) (Q : FormIdx m q) (K : Finset (Fin (2 * m)))
    (hdeg : ∀ b : Fin m, b < a →
      (if xIdx b ∈ K then 1 else 0) + (if yIdx b ∈ K then 1 else 0) = pairDeg P.val Q.val b) :
    wedgeSign (xIdx a) K = pairPrefixSign a P.val Q.val := by
  rw [wedgeSign, pairPrefixSign]
  congr 1
  have h1 : (K.filter (· < xIdx a)).card =
      ∑ j : Fin (2 * m), if j < xIdx a ∧ j ∈ K then 1 else 0 := by
    have : K.filter (· < xIdx a) = Finset.univ.filter (fun j => j < xIdx a ∧ j ∈ K) := by
      ext j; simp [and_comm]
    rw [this, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  have hsplit : (Finset.univ : Finset (Fin (2 * m))) =
      (Finset.univ.image xIdx) ∪ (Finset.univ.image yIdx) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    rcases fin2m_eq_xIdx_or_yIdx j with h | h
    · exact Or.inl ⟨pairIdx j, h.symm⟩
    · exact Or.inr ⟨pairIdx j, h.symm⟩
  have hdisj : Disjoint (Finset.univ.image (xIdx (m := m))) (Finset.univ.image yIdx) := by
    rw [Finset.disjoint_left]
    rintro _ hx hy
    rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨c, _, hc⟩
    exact xIdx_ne_yIdx b c hc.symm
  rw [h1, hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => xIdx_injective h),
    Finset.sum_image (fun _ _ _ _ h => yIdx_injective h),
    ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hba : b < a
  · have hxlt : xIdx b < xIdx a := by change 2 * b.1 < 2 * a.1; omega
    have hylt : yIdx b < xIdx a := by change 2 * b.1 + 1 < 2 * a.1; omega
    simp only [hxlt, hylt, hba, true_and, ite_true]
    exact hdeg b hba
  · have hxlt : ¬(xIdx b < xIdx a) := by change ¬(2 * b.1 < 2 * a.1); omega
    have hylt : ¬(yIdx b < xIdx a) := by change ¬(2 * b.1 + 1 < 2 * a.1); omega
    simp [hxlt, hylt, hba]

private theorem wedgeSign_yIdx_eq_of_notMem {m : ℕ} (a : Fin m) (K : Finset (Fin (2 * m)))
    (hx : xIdx a ∉ K) : wedgeSign (yIdx a) K = wedgeSign (xIdx a) K := by
  rw [wedgeSign, wedgeSign]; congr 2; ext j
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hj, hlt⟩ => ⟨hj, ?_⟩, fun ⟨hj, hlt⟩ => ⟨hj, lt_trans hlt (xIdx_lt_yIdx a)⟩⟩
  change j.1 < 2 * a.1
  have h1 : j.1 < 2 * a.1 + 1 := hlt
  have hne : j.1 ≠ 2 * a.1 := fun heq => hx (by convert hj using 1; exact Fin.ext heq.symm)
  omega

private theorem wedgeSign_yIdx_eq_neg_of_mem {m : ℕ} (a : Fin m) (K : Finset (Fin (2 * m)))
    (hx : xIdx a ∈ K) : wedgeSign (yIdx a) K = -wedgeSign (xIdx a) K := by
  have hfilt : K.filter (· < yIdx a) = insert (xIdx a) (K.filter (· < xIdx a)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hj, hlt⟩
      by_cases hje : j = xIdx a
      · exact Or.inl hje
      · refine Or.inr ⟨hj, ?_⟩
        change j.1 < 2 * a.1
        have h1 : j.1 < 2 * a.1 + 1 := hlt
        have hne : j.1 ≠ 2 * a.1 := Fin.val_ne_of_ne hje
        omega
    · rintro (rfl | ⟨hj, hlt⟩)
      · exact ⟨hx, xIdx_lt_yIdx a⟩
      · exact ⟨hj, lt_trans hlt (xIdx_lt_yIdx a)⟩
  rw [wedgeSign, wedgeSign, hfilt, Finset.card_insert_of_notMem (by simp), pow_succ]; ring

/-- Action of `dzOp` on `holoBasisVec m p q P Q` preserves bidegree `(p + 1, q)`. -/
theorem dzOp_holoBasisVec_mem_formPQ {m p q : ℕ} (a : Fin m)
    (P : FormIdx m p) (Q : FormIdx m q) :
    cExtFormCast (show (p + q) + 1 = (p + 1) + q by omega)
      (dzOp m (p + q) a (holoBasisVec m p q P Q)) ∈ FormPQ m (p + 1) q := by
  have h2inv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) / 2 := by
    have hsq : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hr : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by field_simp [hne]; linarith
    exact_mod_cast hr
  have hsqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  by_cases haP : a ∈ P.val
  · have hzero : dzOp m (p + q) a (holoBasisVec m p q P Q) = 0 := by
      apply (cExtBasis m (p + q + 1)).repr.injective; ext K
      simp only [dzOp, add_apply, smul_apply, map_add, map_smul,
        WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        cWedgeUnit_repr, map_zero]
      by_cases hxK : xIdx a ∈ K.val
      · by_cases hyK : yIdx a ∈ K.val
        · rw [dite_eq_left hxK, dite_eq_left hyK, holoBasisVec_repr, holoBasisVec_repr]
          have hsign_rel :
              wedgeSign (yIdx a) (K.val.erase (yIdx a)) =
              -wedgeSign (xIdx a) (K.val.erase (xIdx a)) := by
            rw [wedgeSign_erase_self, wedgeSign_erase_self]
            exact wedgeSign_yIdx_eq_neg_of_mem a K.val hxK
          have htail : ∀ b : Fin m, b ≠ a →
              (xIdx b ∈ (eraseIdx K (xIdx a) hxK).val ↔ xIdx b ∈ K.val) ∧
              (yIdx b ∈ (eraseIdx K (xIdx a) hxK).val ↔ yIdx b ∈ K.val) ∧
              (xIdx b ∈ (eraseIdx K (yIdx a) hyK).val ↔ xIdx b ∈ K.val) ∧
              (yIdx b ∈ (eraseIdx K (yIdx a) hyK).val ↔ yIdx b ∈ K.val) := fun b hb => by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [eraseIdx_val,
              (show xIdx b ≠ xIdx a from fun h => hb (xIdx_injective h)),
              (show yIdx b ≠ yIdx a from fun h => hb (yIdx_injective h)),
              xIdx_ne_yIdx b a, (xIdx_ne_yIdx a b).symm]
          have hsplit : ∀ f : Fin m → ℂ, ∏ b : Fin m, f b = f a * ∏ b ∈ Finset.univ.erase a, f b :=
            fun f => (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)).symm
          rw [hsplit, hsplit]
          have hprod_eq :
              (∏ b ∈ Finset.univ.erase a,
                slotCoeff (decide (b ∈ P.val)) (decide (b ∈ Q.val))
                  (decide (xIdx b ∈ (eraseIdx K (xIdx a) hxK).val))
                  (decide (yIdx b ∈ (eraseIdx K (xIdx a) hxK).val))) =
              (∏ b ∈ Finset.univ.erase a,
                slotCoeff (decide (b ∈ P.val)) (decide (b ∈ Q.val))
                  (decide (xIdx b ∈ (eraseIdx K (yIdx a) hyK).val))
                  (decide (yIdx b ∈ (eraseIdx K (yIdx a) hyK).val))) :=
            Finset.prod_congr rfl fun b hb => by
              have ht := htail b (Finset.ne_of_mem_erase hb)
              rw [decide_eq_decide.mpr (ht.1.trans ht.2.2.1.symm),
                decide_eq_decide.mpr (ht.2.1.trans ht.2.2.2.symm)]
          rw [hprod_eq, hsign_rel]
          have hnx : xIdx a ∉ (eraseIdx K (xIdx a) hxK).val := Finset.notMem_erase _ _
          have hy1 : yIdx a ∈ (eraseIdx K (xIdx a) hxK).val :=
            Finset.mem_erase.mpr ⟨(xIdx_ne_yIdx a a).symm, hyK⟩
          have hx2 : xIdx a ∈ (eraseIdx K (yIdx a) hyK).val :=
            Finset.mem_erase.mpr ⟨xIdx_ne_yIdx a a, hxK⟩
          have hny : yIdx a ∉ (eraseIdx K (yIdx a) hyK).val := Finset.notMem_erase _ _
          rw [decide_eq_true haP, decide_eq_false hnx, decide_eq_true hy1,
            decide_eq_true hx2, decide_eq_false hny]
          by_cases haQ : a ∈ Q.val
          · simp [slotCoeff, haQ]
          · simp [slotCoeff, haQ]; ring
        · rw [dite_eq_left hxK, dite_eq_right hyK, mul_zero, add_zero, holoBasisVec_repr,
            Finset.prod_eq_zero (Finset.mem_univ a) (by
              have hnx : xIdx a ∉ (eraseIdx K (xIdx a) hxK).val := Finset.notMem_erase _ _
              have hny : yIdx a ∉ (eraseIdx K (xIdx a) hxK).val := fun hm =>
                hyK (Finset.mem_of_mem_erase hm)
              rw [decide_eq_true haP, decide_eq_false hnx, decide_eq_false hny]
              by_cases haQ : a ∈ Q.val <;> simp [slotCoeff, haQ]),
            mul_zero]
      · rw [dite_eq_right hxK, zero_add]
        by_cases hyK : yIdx a ∈ K.val
        · rw [dite_eq_left hyK, holoBasisVec_repr,
            Finset.prod_eq_zero (Finset.mem_univ a) (by
              have hnx : xIdx a ∉ (eraseIdx K (yIdx a) hyK).val := fun hm =>
                hxK (Finset.mem_of_mem_erase hm)
              have hny : yIdx a ∉ (eraseIdx K (yIdx a) hyK).val := Finset.notMem_erase _ _
              rw [decide_eq_true haP, decide_eq_false hnx, decide_eq_false hny]
              by_cases haQ : a ∈ Q.val <;> simp [slotCoeff, haQ]),
            mul_zero, mul_zero]
        · rw [dite_eq_right hyK, mul_zero]
    rw [hzero, map_zero]; exact Submodule.zero_mem _
  · have heq : dzOp m (p + q) a (holoBasisVec m p q P Q) =
        ((Real.sqrt 2 * pairPrefixSign a P.val Q.val : ℝ) : ℂ) •
          cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega)
            (holoBasisVec m (p + 1) q (insertIdx P a haP) Q) := by
      apply (cExtBasis m (p + q + 1)).repr.injective; ext K
      have hsplit : ∀ f : Fin m → ℂ, ∏ b : Fin m, f b = f a * ∏ b ∈ Finset.univ.erase a, f b :=
        fun f => (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)).symm
      simp only [dzOp, add_apply, smul_apply, map_add, map_smul,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cWedgeUnit_repr, cExtFormCast_repr, holoBasisVec_repr]
      have htail : ∀ (J : Finset (Fin (2 * m))),
          (∀ b : Fin m, b ≠ a → (xIdx b ∈ J ↔ xIdx b ∈ K.val) ∧ (yIdx b ∈ J ↔ yIdx b ∈ K.val)) →
          (∏ b ∈ Finset.univ.erase a,
            slotCoeff (decide (b ∈ P.val)) (decide (b ∈ Q.val))
              (decide (xIdx b ∈ J)) (decide (yIdx b ∈ J))) =
          (∏ b ∈ Finset.univ.erase a,
            slotCoeff (decide (b ∈ (insertIdx P a haP).val)) (decide (b ∈ Q.val))
              (decide (xIdx b ∈ K.val)) (decide (yIdx b ∈ K.val))) := fun J hJ =>
        Finset.prod_congr rfl fun b hb => by
          have hba := Finset.ne_of_mem_erase hb
          simp [insertIdx_val, hba, (hJ b hba).1, (hJ b hba).2]
      have hdeg_of_prod_ne : ∀ (J : Finset (Fin (2 * m))),
          (∏ b ∈ Finset.univ.erase a,
            slotCoeff (decide (b ∈ P.val)) (decide (b ∈ Q.val))
              (decide (xIdx b ∈ J)) (decide (yIdx b ∈ J))) ≠ 0 →
          ∀ b : Fin m, b < a →
            (if xIdx b ∈ J then 1 else 0) + (if yIdx b ∈ J then 1 else 0) =
              pairDeg P.val Q.val b := fun J hnz b hba => by
        have hb_nz : slotCoeff (decide (b ∈ P.val)) (decide (b ∈ Q.val))
            (decide (xIdx b ∈ J)) (decide (yIdx b ∈ J)) ≠ 0 :=
          fun hz => hnz (Finset.prod_eq_zero
            (Finset.mem_erase.mpr ⟨ne_of_lt hba, Finset.mem_univ b⟩) hz)
        dsimp only [pairDeg]
        by_cases hP : b ∈ P.val <;> by_cases hQ : b ∈ Q.val <;>
          by_cases hX : xIdx b ∈ J <;> by_cases hY : yIdx b ∈ J <;>
          simp [slotCoeff, hP, hQ, hX, hY] at hb_nz ⊢
      by_cases hxK : xIdx a ∈ K.val
      · have htx : ∀ b : Fin m, b ≠ a →
            (xIdx b ∈ (eraseIdx K (xIdx a) hxK).val ↔ xIdx b ∈ K.val) ∧
            (yIdx b ∈ (eraseIdx K (xIdx a) hxK).val ↔ yIdx b ∈ K.val) := fun b hb => by
          constructor <;> simp [eraseIdx_val,
            (show xIdx b ≠ xIdx a from fun h => hb (xIdx_injective h)),
            (xIdx_ne_yIdx a b).symm]
        by_cases hyK : yIdx a ∈ K.val
        · have hty : ∀ b : Fin m, b ≠ a →
              (xIdx b ∈ (eraseIdx K (yIdx a) hyK).val ↔ xIdx b ∈ K.val) ∧
              (yIdx b ∈ (eraseIdx K (yIdx a) hyK).val ↔ yIdx b ∈ K.val) := fun b hb => by
            constructor <;> simp [eraseIdx_val,
              (show yIdx b ≠ yIdx a from fun h => hb (yIdx_injective h)), xIdx_ne_yIdx b a]
          rw [dite_eq_left hxK, dite_eq_left hyK, hsplit, hsplit, hsplit,
            htail _ htx, htail _ hty]
          by_cases htz : (∏ b ∈ Finset.univ.erase a,
              slotCoeff (decide (b ∈ (insertIdx P a haP).val)) (decide (b ∈ Q.val))
                (decide (xIdx b ∈ K.val)) (decide (yIdx b ∈ K.val))) = 0
          · rw [htz]; ring
          · have hdeg : ∀ b : Fin m, b < a →
                (if xIdx b ∈ K.val.erase (xIdx a) then 1 else 0) +
                (if yIdx b ∈ K.val.erase (xIdx a) then 1 else 0) = pairDeg P.val Q.val b :=
              hdeg_of_prod_ne _ (htail _ htx ▸ htz)
            have hsx : wedgeSign (xIdx a) (K.val.erase (xIdx a)) = pairPrefixSign a P.val Q.val :=
              wedgeSign_xIdx_eq_pairPrefixSign a P Q _ hdeg
            have hsy : wedgeSign (yIdx a) (K.val.erase (yIdx a)) =
                -pairPrefixSign a P.val Q.val := by
              rw [wedgeSign_erase_self, wedgeSign_yIdx_eq_neg_of_mem a K.val hxK,
                ← wedgeSign_erase_self (xIdx a) K.val, hsx]
            rw [eraseIdx_val, eraseIdx_val, hsx, hsy]
            have hnx : xIdx a ∉ K.val.erase (xIdx a) := Finset.notMem_erase _ _
            have hy1 : yIdx a ∈ K.val.erase (xIdx a) :=
              Finset.mem_erase.mpr ⟨(xIdx_ne_yIdx a a).symm, hyK⟩
            have hx2 : xIdx a ∈ K.val.erase (yIdx a) :=
              Finset.mem_erase.mpr ⟨xIdx_ne_yIdx a a, hxK⟩
            have hny : yIdx a ∉ K.val.erase (yIdx a) := Finset.notMem_erase _ _
            rw [decide_eq_false haP, decide_eq_true hxK, decide_eq_true hyK,
              decide_eq_false hnx, decide_eq_true hy1, decide_eq_true hx2, decide_eq_false hny,
              decide_eq_true (show a ∈ (insertIdx P a haP).val by simp [insertIdx_val])]
            by_cases haQ : a ∈ Q.val
            · rw [decide_eq_true haQ]
              simp only [slotCoeff, Complex.ofReal_mul, Complex.ofReal_neg, h2inv]
              ring_nf
            · rw [decide_eq_false haQ]; simp [slotCoeff]
        · rw [dite_eq_left hxK, dite_eq_right hyK, mul_zero, add_zero, hsplit, hsplit, htail _ htx]
          by_cases htz : (∏ b ∈ Finset.univ.erase a,
              slotCoeff (decide (b ∈ (insertIdx P a haP).val)) (decide (b ∈ Q.val))
                (decide (xIdx b ∈ K.val)) (decide (yIdx b ∈ K.val))) = 0
          · rw [htz]; ring
          · have hsx : wedgeSign (xIdx a) (K.val.erase (xIdx a)) = pairPrefixSign a P.val Q.val :=
              wedgeSign_xIdx_eq_pairPrefixSign a P Q _ (hdeg_of_prod_ne _ (htail _ htx ▸ htz))
            rw [eraseIdx_val, hsx]
            have hnx : xIdx a ∉ K.val.erase (xIdx a) := Finset.notMem_erase _ _
            have hny : yIdx a ∉ K.val.erase (xIdx a) := fun hm => hyK (Finset.mem_of_mem_erase hm)
            rw [decide_eq_false haP, decide_eq_true hxK, decide_eq_false hyK,
              decide_eq_false hnx, decide_eq_false hny,
              decide_eq_true (show a ∈ (insertIdx P a haP).val by simp [insertIdx_val])]
            by_cases haQ : a ∈ Q.val
            · rw [decide_eq_true haQ]; simp [slotCoeff]
            · rw [decide_eq_false haQ]
              simp only [slotCoeff, Complex.ofReal_mul, h2inv]
              ring_nf
              simp only [hsqrt_sq]
              ring
      · rw [dite_eq_right hxK, zero_add]
        by_cases hyK : yIdx a ∈ K.val
        · have hty : ∀ b : Fin m, b ≠ a →
              (xIdx b ∈ (eraseIdx K (yIdx a) hyK).val ↔ xIdx b ∈ K.val) ∧
              (yIdx b ∈ (eraseIdx K (yIdx a) hyK).val ↔ yIdx b ∈ K.val) := fun b hb => by
            constructor <;> simp [eraseIdx_val,
              (show yIdx b ≠ yIdx a from fun h => hb (yIdx_injective h)), xIdx_ne_yIdx b a]
          rw [dite_eq_left hyK, hsplit, hsplit, htail _ hty]
          by_cases htz : (∏ b ∈ Finset.univ.erase a,
              slotCoeff (decide (b ∈ (insertIdx P a haP).val)) (decide (b ∈ Q.val))
                (decide (xIdx b ∈ K.val)) (decide (yIdx b ∈ K.val))) = 0
          · rw [htz]; ring
          · have hnx' : xIdx a ∉ K.val.erase (yIdx a) := fun hm => hxK (Finset.mem_of_mem_erase hm)
            have hsy : wedgeSign (yIdx a) (K.val.erase (yIdx a)) =
                pairPrefixSign a P.val Q.val := by
              rw [wedgeSign_yIdx_eq_of_notMem a _ hnx']
              exact wedgeSign_xIdx_eq_pairPrefixSign a P Q _ (hdeg_of_prod_ne _ (htail _ hty ▸ htz))
            rw [eraseIdx_val, hsy]
            have hny : yIdx a ∉ K.val.erase (yIdx a) := Finset.notMem_erase _ _
            rw [decide_eq_false haP, decide_eq_false hxK, decide_eq_true hyK,
              decide_eq_false hnx', decide_eq_false hny,
              decide_eq_true (show a ∈ (insertIdx P a haP).val by simp [insertIdx_val])]
            by_cases haQ : a ∈ Q.val
            · rw [decide_eq_true haQ]; simp [slotCoeff]
            · rw [decide_eq_false haQ]
              simp only [slotCoeff, Complex.ofReal_mul, h2inv]
              ring_nf
              simp only [hsqrt_sq]
              ring
        · rw [dite_eq_right hyK, hsplit]
          have hs0 : slotCoeff (decide (a ∈ (insertIdx P a haP).val)) (decide (a ∈ Q.val))
              (decide (xIdx a ∈ K.val)) (decide (yIdx a ∈ K.val)) = 0 := by
            rw [decide_eq_true (show a ∈ (insertIdx P a haP).val by simp [insertIdx_val]),
              decide_eq_false hxK, decide_eq_false hyK]
            by_cases haQ : a ∈ Q.val <;> simp [slotCoeff, haQ]
          rw [hs0]; ring
    rw [heq, map_smul]
    have hback : cExtFormCast (show (p + q) + 1 = (p + 1) + q by omega)
        (cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega)
          (holoBasisVec m (p + 1) q (insertIdx P a haP) Q)) =
        holoBasisVec m (p + 1) q (insertIdx P a haP) Q := by
      rw [cExtFormCast_cExtFormCast, cExtFormCast_refl]
    rw [hback]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(insertIdx P a haP, Q), rfl⟩)

/-- Action of `dzbarOp` on `holoBasisVec m p q P Q` preserves bidegree `(p, q + 1)`. -/
theorem dzbarOp_holoBasisVec_mem_formPQ {m p q : ℕ} (a : Fin m)
    (P : FormIdx m p) (Q : FormIdx m q) :
    dzbarOp m (p + q) a (holoBasisVec m p q P Q) ∈ FormPQ m p (q + 1) := by
  have hconj_dz : dzbarOp m (p + q) a (holoBasisVec m p q P Q) =
      Complexify.cconj (dzOp m (p + q) a (Complexify.cconj (holoBasisVec m p q P Q))) := by
    apply Complexify.ext <;>
      simp [dzOp, dzbarOp, cWedgeUnit, map_neg, sub_eq_add_neg]
  rw [hconj_dz, cconj_holoBasisVec, map_smul, Complexify.cconj_smul_complex]
  have hmem := dzOp_holoBasisVec_mem_formPQ a Q P
  have hcast_dz : dzOp m (p + q) a (cExtFormCast (Nat.add_comm q p) (holoBasisVec m q p Q P)) =
      cExtFormCast (Nat.add_comm (q + 1) p)
        (cExtFormCast (show (q + p) + 1 = (q + 1) + p by omega)
          (dzOp m (q + p) a (holoBasisVec m q p Q P))) := by
    have h1 : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (x : CExtForm m k₁),
        cExtFormCast (show k₁ + 1 = k₂ + 1 by omega) (dzOp m k₁ a x) =
        dzOp m k₂ a (cExtFormCast h x) := by intro k₁ k₂ h x; subst h; rfl
    rw [← h1 (Nat.add_comm q p)]
    exact (cExtFormCast_cExtFormCast _ _ _).symm
  rw [hcast_dz]
  have hcc := cconj_mem_formPQ hmem
  have hback : Complexify.cconj
      (cExtFormCast (Nat.add_comm (q + 1) p)
        (cExtFormCast (show (q + p) + 1 = (q + 1) + p by omega)
          (dzOp m (q + p) a (holoBasisVec m q p Q P)))) =
      cExtFormCast (Nat.add_comm (q + 1) p)
        (Complexify.cconj
          (cExtFormCast (show (q + p) + 1 = (q + 1) + p by omega)
            (dzOp m (q + p) a (holoBasisVec m q p Q P)))) := by
    apply Complexify.ext <;> simp [cExtFormCast]
  rw [hback]
  exact Submodule.smul_mem _ _ hcc

/-- `∂_ξ` preserves bidegree `(p, q) ↦ (p + 1, q)`. -/
theorem delSymbol_mem_formPQ {m p q : ℕ} (ξ : Fin (2 * m) → ℝ)
    {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) :
    cExtFormCast (show (p + q) + 1 = (p + 1) + q by omega) (delSymbol m (p + q) ξ α) ∈
      FormPQ m (p + 1) q := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hα
  · rintro _ ⟨⟨P, Q⟩, rfl⟩
    simp only [delSymbol, smul_apply, sum_apply,
      map_smul, map_sum]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (dzOp_holoBasisVec_mem_formPQ a P Q))
  · simp
  · intro u v _ _ hu hv; rw [map_add, map_add]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hu

/-- `∂̄_ξ` preserves bidegree `(p, q) ↦ (p, q + 1)`. -/
theorem delBarSymbol_mem_formPQ {m p q : ℕ} (ξ : Fin (2 * m) → ℝ)
    {α : CExtForm m (p + q)} (hα : α ∈ FormPQ m p q) :
    delBarSymbol m (p + q) ξ α ∈ FormPQ m p (q + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hα
  · rintro _ ⟨⟨P, Q⟩, rfl⟩
    simp only [delBarSymbol, smul_apply, sum_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (dzbarOp_holoBasisVec_mem_formPQ a P Q))
  · simp
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ _ hu

private theorem formPQ_of_cast {m p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    {x : CExtForm m (p₁ + q₁)} (hx : x ∈ FormPQ m p₁ q₁) :
    cExtFormCast (show p₁ + q₁ = p₂ + q₂ by omega) x ∈ FormPQ m p₂ q₂ := by
  subst hp; subst hq; rwa [cExtFormCast_refl]

/-- `∂̄^*_ξ` preserves bidegree `(p, q + 1) ↦ (p, q)`. -/
theorem delBarStarSymbol_mem_formPQ {m p q : ℕ} (ξ : Fin (2 * m) → ℝ)
    {α : CExtForm m (p + (q + 1))} (hα : α ∈ FormPQ m p (q + 1)) :
    delBarStarSymbol m (p + q) ξ α ∈ FormPQ m p q := by
  have hres := sum_projPQ_eq_id m (p + q) (delBarStarSymbol m (p + q) ξ α)
  rw [← hres]
  refine Submodule.sum_mem _ fun r _ => ?_
  by_cases hr : r.1 = p
  · exact formPQ_of_cast hr (by omega)
      (projPQ_mem m r.1 (p + q - r.1)
        ((cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)).symm
          (delBarStarSymbol m (p + q) ξ α)))
  · have hzero : projPQ m r.1 (p + q - r.1)
        ((cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)).symm
          (delBarStarSymbol m (p + q) ξ α)) = 0 := by
      rw [projPQ_apply]
      refine Finset.sum_eq_zero fun pq _ => ?_
      have hdb_mem : delBarSymbol m (p + q) ξ
          (cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)
            (holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2)) ∈
          FormPQAt m r.1 (p + q - r.1 + 1) (p + q + 1) := by
        simp only [FormPQAt, dite_eq_left (show r.1 + (p + q - r.1 + 1) = p + q + 1 by omega)]
        refine ⟨delBarSymbol m (r.1 + (p + q - r.1)) ξ (holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2),
          delBarSymbol_mem_formPQ ξ (Submodule.subset_span ⟨pq, rfl⟩), ?_⟩
        have h1 : ∀ {a b : ℕ} (h : a = b) (x : CExtForm m a),
            cExtFormCast (show a + 1 = b + 1 by omega) (delBarSymbol m a ξ x) =
            delBarSymbol m b ξ (cExtFormCast h x) := by intro a b h x; subst h; rfl
        exact h1 (show r.1 + (p + q - r.1) = p + q by omega) _
      have hα_mem : α ∈ FormPQAt m p (q + 1) (p + q + 1) := by
        simp only [FormPQAt, dite_eq_left (show p + (q + 1) = p + q + 1 by rfl)]
        exact ⟨α, hα, by apply Complexify.ext <;> simp [cExtFormCast, extFormCast]⟩
      have horth : ⟪holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2,
          (cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)).symm
            (delBarStarSymbol m (p + q) ξ α)⟫_ℂ = 0 := by
        have h1 := (cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)).inner_map_map
          (holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2)
          ((cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)).symm
            (delBarStarSymbol m (p + q) ξ α))
        rw [LinearIsometryEquiv.apply_symm_apply] at h1
        have h1' : ⟪holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2,
            (cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)).symm
              (delBarStarSymbol m (p + q) ξ α)⟫_ℂ =
            ⟪delBarSymbol m (p + q) ξ
              (cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)
                (holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2)), α⟫_ℂ := by
          rw [← h1, ← delBarSymbol_adjoint, ContinuousLinearMap.adjoint_inner_right]
        exact h1'.trans (formPQ_orthogonal (fun h => hr (congrArg Prod.fst h)) hdb_mem hα_mem)
      rw [horth, zero_smul]
    rw [hzero, map_zero]; exact Submodule.zero_mem _

/-- `∂^*_ξ` preserves bidegree `(p + 1, q) ↦ (p, q)`. -/
theorem delStarSymbol_mem_formPQ {m p q : ℕ} (ξ : Fin (2 * m) → ℝ)
    {α : CExtForm m ((p + 1) + q)} (hα : α ∈ FormPQ m (p + 1) q) :
    delStarSymbol m (p + q) ξ (cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega) α) ∈
      FormPQ m p q := by
  have hres := sum_projPQ_eq_id m (p + q)
    (delStarSymbol m (p + q) ξ (cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega) α))
  rw [← hres]
  refine Submodule.sum_mem _ fun r _ => ?_
  by_cases hr : r.1 = p
  · exact formPQ_of_cast hr (by omega)
      (projPQ_mem m r.1 (p + q - r.1)
        ((cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)).symm
          (delStarSymbol m (p + q) ξ (cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega) α))))
  · have hzero : projPQ m r.1 (p + q - r.1)
        ((cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)).symm
          (delStarSymbol m (p + q) ξ
            (cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega) α))) = 0 := by
      rw [projPQ_apply]
      refine Finset.sum_eq_zero fun pq _ => ?_
      have hd_mem : delSymbol m (p + q) ξ
          (cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)
            (holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2)) ∈
          FormPQAt m (r.1 + 1) (p + q - r.1) (p + q + 1) := by
        simp only [FormPQAt, dite_eq_left (show (r.1 + 1) + (p + q - r.1) = p + q + 1 by omega)]
        refine ⟨cExtFormCast (show (r.1 + (p + q - r.1)) + 1 = (r.1 + 1) + (p + q - r.1) by omega)
            (delSymbol m (r.1 + (p + q - r.1)) ξ (holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2)),
          delSymbol_mem_formPQ ξ (Submodule.subset_span ⟨pq, rfl⟩), ?_⟩
        have h1' : ∀ {a b : ℕ} (h : a = b) (x : CExtForm m a),
            cExtFormCast (show a + 1 = b + 1 by omega) (delSymbol m a ξ x) =
            delSymbol m b ξ (cExtFormCast h x) := by intro a b h x; subst h; rfl
        rw [← h1' (show r.1 + (p + q - r.1) = p + q by omega)]
        change cExtFormCast _ (cExtFormCast _ _) = cExtFormCast _ _
        exact cExtFormCast_cExtFormCast _ _ _
      have hα_mem : cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega) α ∈
          FormPQAt m (p + 1) q (p + q + 1) := by
        simp only [FormPQAt, dite_eq_left (show (p + 1) + q = (p + q) + 1 by omega)]
        exact ⟨α, hα, rfl⟩
      have horth : ⟪holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2,
          (cExtFormCast (show r.1 + (p + q - r.1) = p + q by omega)).symm
            (delStarSymbol m (p + q) ξ
              (cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega) α))⟫_ℂ = 0 := by
        let e := cExtFormCast (m := m) (show r.1 + (p + q - r.1) = p + q by omega)
        have h1' : ⟪holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2,
            e.symm (delStarSymbol m (p + q) ξ
              (cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega) α))⟫_ℂ =
            ⟪e (holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2),
              delStarSymbol m (p + q) ξ
                (cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega) α)⟫_ℂ := by
          have := e.inner_map_map (holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2)
            (e.symm (delStarSymbol m (p + q) ξ
              (cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega) α)))
          rw [e.apply_symm_apply] at this
          exact this.symm
        have h2' : ⟪e (holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2),
            delStarSymbol m (p + q) ξ
              (cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega) α)⟫_ℂ =
            ⟪delSymbol m (p + q) ξ (e (holoBasisVec m r.1 (p + q - r.1) pq.1 pq.2)),
              cExtFormCast (show (p + 1) + q = (p + q) + 1 by omega) α⟫_ℂ := by
          rw [← delSymbol_adjoint]
          exact ContinuousLinearMap.adjoint_inner_right _ _ _
        exact (h1'.trans h2').trans (formPQ_orthogonal
          (fun h => hr (by have := congrArg Prod.fst h; omega)) hd_mem hα_mem)
      rw [horth, zero_smul]
    rw [hzero, map_zero]; exact Submodule.zero_mem _

/-- `∂̄^*_ξ` vanishes on `(p' + 1, 0)`-forms. -/
theorem delBarStarSymbol_eq_zero_of_formPQ_zero {m p' : ℕ} (ξ : Fin (2 * m) → ℝ)
    {α : CExtForm m (p' + 1)} (hα : α ∈ FormPQ m (p' + 1) 0) :
    delBarStarSymbol m p' ξ α = 0 := by
  refine ext_inner_left ℂ fun β => ?_
  rw [inner_zero_right, ← sum_projPQ_eq_id m p' β, sum_inner]
  refine Finset.sum_eq_zero fun r _ => ?_
  set v := projPQ m r.1 (p' - r.1) ((cExtFormCast (show r.1 + (p' - r.1) = p' by omega)).symm β)
  have hdb : delBarSymbol m p' ξ (cExtFormCast (show r.1 + (p' - r.1) = p' by omega) v) ∈
      FormPQAt m r.1 (p' - r.1 + 1) (p' + 1) := by
    simp only [FormPQAt, dite_eq_left (show r.1 + (p' - r.1 + 1) = p' + 1 by omega)]
    refine ⟨delBarSymbol m (r.1 + (p' - r.1)) ξ v,
      delBarSymbol_mem_formPQ ξ (projPQ_mem m r.1 (p' - r.1) _), ?_⟩
    have h1 : ∀ {a b : ℕ} (h : a = b) (x : CExtForm m a),
        cExtFormCast (show a + 1 = b + 1 by omega) (delBarSymbol m a ξ x) =
        delBarSymbol m b ξ (cExtFormCast h x) := by intro a b h x; subst h; rfl
    exact h1 (show r.1 + (p' - r.1) = p' by omega) v
  have hα_at : α ∈ FormPQAt m (p' + 1) 0 (p' + 1) := by
    simp only [FormPQAt]
    exact ⟨α, hα, cExtFormCast_refl α⟩
  rw [← delBarSymbol_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact formPQ_orthogonal (fun h => by have := congrArg Prod.snd h; omega) hdb hα_at

/-- Norm identity on `(p, 0)`-forms: `‖∂̄_ξ α‖² = ½ |ξ|² ‖α‖²`. -/
theorem kahler_symbol_delBar_norm_sq_q0 {m p : ℕ} (ξ : Fin (2 * m) → ℝ)
    {α : CExtForm m (p + 0)} (hα : α ∈ FormPQ m p 0) :
    ‖delBarSymbol m (p + 0) ξ α‖ ^ 2 =
      (1 / 2 : ℝ) * (∑ j : Fin (2 * m), ξ j ^ 2) * ‖α‖ ^ 2 := by
  cases p with
  | zero =>
    have h := kahler_symbol_delBar_norm_sq m 0 ξ α
    simpa using h
  | succ p' =>
    have h := kahler_symbol_delBar_norm_sq m (p' + 1) ξ α
    have hz : delBarStarSymbol m p' ξ α = 0 := delBarStarSymbol_eq_zero_of_formPQ_zero ξ hα
    dsimp only at h
    rw [hz, norm_zero, zero_pow two_ne_zero, add_zero] at h
    exact h

end BotgeAnalysis2Lean.Kahler
