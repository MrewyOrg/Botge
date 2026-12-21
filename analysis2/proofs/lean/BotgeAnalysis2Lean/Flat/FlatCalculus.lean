/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Flat.ExteriorAlgebra
public import BotgeAnalysis2Lean.Flat.SobolevMultipliers

/-!
# Flat exterior calculus and Bochner identity on `𝕋ⁿ` (Theorem 2.1)

Constructs differential `k`-forms over `ℝ` in Sobolev regularity `H^s(𝕋ⁿ; Λ^k)`, together with
the exterior derivative `d`, Hodge star `⋆`, codifferential `d* = (-1)^{n(k+2)+1} ⋆ d ⋆` on
`(k + 1)`-forms, Hodge Laplacian `Δ = d* d + d d*`, and Green's operator `G`:

* `SobolevForm n k s`, `L2Form n k`, `AllSobolevForm n k`, `SmoothForm n k`.
* `flatFormEmbed`, `flatFormEmbed_isCompact` (Rellich–Kondrachov on `k`-forms), and
  `flatFormEmbed_denseRange`.
* `flatD`, `flatCodiff`, `flatHodgeStarPair`, `flatHodgeStar` (`⋆² = (-1)^{k(n-k)}`,
  `L²`-isometry), and `flatCodiff_eq_star_d_star`.
* `flatD_comp_zero`, `flatCodiff_comp_zero`, `flatCodiff_formal_adjoint`.
* `flatLaplacian`, `flatLaplacian_eq_scalarLaplacian` (flat Bochner identity via
  `wedgeSign_bochner_cancel`), `flatGreenForm`, `flatHarmProj`, and `flatLaplacian_comp_green`.
* `thm_flat_exterior_bochner`: capstone bundle for Theorem 2.1.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace BigOperators
open Finset

namespace BotgeAnalysis2Lean.Flat

/-! ### Sobolev, `L²`, and smooth `k`-forms on `𝕋ⁿ` -/

/-- Sobolev `k`-forms `H^s(𝕋ⁿ; Λ^k) := ⨁_{|I|=k} H^s(𝕋ⁿ)` with the `ℓ²` Hilbert norm. -/
abbrev SobolevForm (n k : ℕ) (s : ℝ) : Type :=
  PiLp 2 (fun _ : FormIdx n k => SobolevScalar n s)

/-- `L²` `k`-forms `L²(𝕋ⁿ; Λ^k) := H^0(𝕋ⁿ; Λ^k)`. -/
abbrev L2Form (n k : ℕ) : Type :=
  SobolevForm n k 0

/-- Smooth `k`-forms viewed as the intersection `⋂_s H^s(𝕋ⁿ; Λ^k)`. -/
abbrev AllSobolevForm (n k : ℕ) : Type :=
  FormIdx n k → AllSobolev n

/-- Classical smooth periodic `k`-forms `Ω^k(𝕋ⁿ)`. -/
abbrev SmoothForm (n k : ℕ) : Type :=
  FormIdx n k → SmoothPeriodic n

/-- Componentwise inner product formula on `SobolevForm n k s`. -/
theorem sobolevForm_inner_eq_sum {n k : ℕ} {s : ℝ} (ω η : SobolevForm n k s) :
    ⟪ω, η⟫ = ∑ I : FormIdx n k, ⟪ω.ofLp I, η.ofLp I⟫ := by
  rw [PiLp.inner_apply]

/-- Componentwise squared norm formula on `SobolevForm n k s`. -/
theorem sobolevForm_norm_sq_eq_sum {n k : ℕ} {s : ℝ} (ω : SobolevForm n k s) :
    ‖ω‖ ^ 2 = ∑ I : FormIdx n k, ‖ω.ofLp I‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

/-- Componentwise norm bound `‖ω_I‖ ≤ ‖ω‖`. -/
theorem sobolevForm_coord_norm_le {n k : ℕ} {s : ℝ} (ω : SobolevForm n k s) (I : FormIdx n k) :
    ‖ω.ofLp I‖ ≤ ‖ω‖ := by
  have hsq : ‖ω.ofLp I‖ ^ 2 ≤ ‖ω‖ ^ 2 := by
    rw [sobolevForm_norm_sq_eq_sum]
    exact Finset.single_le_sum (f := fun J : FormIdx n k => ‖ω.ofLp J‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ I)
  nlinarith [norm_nonneg (ω.ofLp I), norm_nonneg ω]

/-- Continuous projection `ω ↦ ω_I` on `SobolevForm n k s`. -/
def sobolevFormProj (n k : ℕ) (s : ℝ) (I : FormIdx n k) :
    SobolevForm n k s →L[ℝ] SobolevScalar n s :=
  LinearMap.mkContinuous
    { toFun := fun ω => ω.ofLp I
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun ω => by
      change ‖ω.ofLp I‖ ≤ 1 * ‖ω‖
      simpa [one_mul] using sobolevForm_coord_norm_le ω I)

/-- Continuous single-component inclusion `u ↦ u e_I` into `SobolevForm n k s`. -/
def sobolevFormSingle (n k : ℕ) (s : ℝ) (I : FormIdx n k) :
    SobolevScalar n s →L[ℝ] SobolevForm n k s :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (Pi.single I u)
      map_add' := fun u v => by
        apply WithLp.ofLp_injective 2; funext J
        by_cases hJ : J = I <;> simp [hJ]
      map_smul' := fun r u => by
        apply WithLp.ofLp_injective 2; funext J
        by_cases hJ : J = I <;> simp [hJ] }
    1 (fun u => by
      change ‖WithLp.toLp 2 (Pi.single I u : FormIdx n k → SobolevScalar n s)‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (Pi.single I u : FormIdx n k → SobolevScalar n s)‖ ^ 2 =
          ‖u‖ ^ 2 := by
        rw [sobolevForm_norm_sq_eq_sum, Finset.sum_eq_single I]
        · simp
        · intro J _ hJ; simp [Pi.single_eq_of_ne hJ]
        · intro h; exact absurd (Finset.mem_univ I) h
      nlinarith [norm_nonneg u,
        norm_nonneg (WithLp.toLp 2 (Pi.single I u : FormIdx n k → SobolevScalar n s))])

/-- Build a CLM on `SobolevForm` from a componentwise CLM. -/
def sobolevFormMap {n k : ℕ} {s t : ℝ} (T : SobolevScalar n t →L[ℝ] SobolevScalar n s) :
    SobolevForm n k t →L[ℝ] SobolevForm n k s :=
  LinearMap.mkContinuous
    { toFun := fun ω => WithLp.toLp 2 fun I => T (ω.ofLp I)
      map_add' := fun ω η => by apply WithLp.ofLp_injective 2; funext I; exact map_add T _ _
      map_smul' := fun r ω => by apply WithLp.ofLp_injective 2; funext I; exact map_smul T r _ }
    ‖T‖ (fun ω => by
      change ‖WithLp.toLp 2 fun I => T (ω.ofLp I)‖ ≤ ‖T‖ * ‖ω‖
      have hsq : ‖WithLp.toLp 2 fun I => T (ω.ofLp I)‖ ^ 2 ≤ (‖T‖ * ‖ω‖) ^ 2 := by
        rw [sobolevForm_norm_sq_eq_sum, mul_pow, sobolevForm_norm_sq_eq_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun I _ => ?_
        have h := T.le_opNorm (ω.ofLp I)
        nlinarith [norm_nonneg (T (ω.ofLp I)), norm_nonneg T, norm_nonneg (ω.ofLp I)]
      nlinarith [norm_nonneg (WithLp.toLp 2 fun I => T (ω.ofLp I)),
        mul_nonneg (norm_nonneg T) (norm_nonneg ω)])

@[simp]
theorem sobolevFormMap_apply {n k : ℕ} {s t : ℝ} (T : SobolevScalar n t →L[ℝ] SobolevScalar n s)
    (ω : SobolevForm n k t) (I : FormIdx n k) :
    (sobolevFormMap T ω).ofLp I = T (ω.ofLp I) := rfl

/-- Canonical Sobolev embedding `H^t(𝕋ⁿ; Λ^k) ↪ H^s(𝕋ⁿ; Λ^k)` for `s ≤ t`. -/
def flatFormEmbed (n k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    SobolevForm n k t →L[ℝ] SobolevForm n k s :=
  sobolevFormMap (sobolevEmbed hst)

@[simp]
theorem flatFormEmbed_apply {n k : ℕ} {s t : ℝ} (hst : s ≤ t)
    (ω : SobolevForm n k t) (I : FormIdx n k) :
    (flatFormEmbed n k hst ω).ofLp I = sobolevEmbed hst (ω.ofLp I) := rfl

/-- **Rellich–Kondrachov compactness on `k`-forms**: `H^t(𝕋ⁿ; Λ^k) ↪ H^s(𝕋ⁿ; Λ^k)` is compact
for every `s < t`. -/
theorem flatFormEmbed_isCompact {n k : ℕ} {s t : ℝ} (hst : s < t) :
    IsCompactOperator (flatFormEmbed n k hst.le) := by
  have heq : flatFormEmbed n k hst.le =
      ∑ I : FormIdx n k,
        (sobolevFormSingle n k s I).comp
          ((sobolevEmbed hst.le).comp (sobolevFormProj n k t I)) := by
    ext ω : 1; apply WithLp.ofLp_injective 2; funext J
    change sobolevEmbed hst.le (ω.ofLp J) =
      ((∑ I : FormIdx n k,
        (sobolevFormSingle n k s I).comp
          ((sobolevEmbed hst.le).comp (sobolevFormProj n k t I))) ω).ofLp J
    rw [sum_apply]
    change sobolevEmbed hst.le (ω.ofLp J) =
      (∑ I : FormIdx n k,
        (sobolevFormSingle n k s I) (sobolevEmbed hst.le (sobolevFormProj n k t I ω))).ofLp J
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single J]
    · simp only [sobolevFormSingle, sobolevFormProj, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Pi.single_eq_same]; rfl
    · intro I _ hI
      simp only [sobolevFormSingle, sobolevFormProj, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      exact Pi.single_eq_of_ne (Ne.symm hI) _
    · intro h; exact absurd (Finset.mem_univ J) h
  rw [heq]
  have hterm : ∀ I : FormIdx n k,
      IsCompactOperator ((sobolevFormSingle n k s I).comp
        ((sobolevEmbed hst.le).comp (sobolevFormProj n k t I))) := fun I =>
    ((sobolevEmbed_isCompact (n := n) hst).comp_clm (sobolevFormProj n k t I)).clm_comp
      (sobolevFormSingle n k s I)
  have hsum : ∀ F : Finset (FormIdx n k),
      IsCompactOperator ⇑(∑ I ∈ F, (sobolevFormSingle n k s I).comp
        ((sobolevEmbed hst.le).comp (sobolevFormProj n k t I))) := fun F => by
    induction F using Finset.induction with
    | empty => simpa using isCompactOperator_zero
    | @insert a F' ha ih =>
      rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

/-- `flatFormEmbed` has dense range for every `s ≤ t`. -/
theorem flatFormEmbed_denseRange {n k : ℕ} {s t : ℝ} (hst : s ≤ t) :
    DenseRange (flatFormEmbed n k hst) := by
  intro ω
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  by_cases hne : Nonempty (FormIdx n k)
  · have hcard : 0 < (Fintype.card (FormIdx n k) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr hne
    let δ : ℝ := ε / Real.sqrt (Fintype.card (FormIdx n k) : ℝ)
    have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hcard)
    have happrox : ∀ I : FormIdx n k, ∃ v : SobolevScalar n t,
        dist (ω.ofLp I) (sobolevEmbed hst v) < δ := fun I =>
      Metric.mem_closure_range_iff.mp (sobolevEmbed_denseRange (n := n) hst (ω.ofLp I)) δ hδ
    choose v hv using happrox
    refine ⟨WithLp.toLp 2 v, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖ω - flatFormEmbed n k hst (WithLp.toLp 2 v)‖ ^ 2 < ε ^ 2 := by
      rw [sobolevForm_norm_sq_eq_sum]
      calc ∑ I : FormIdx n k, ‖(ω - flatFormEmbed n k hst (WithLp.toLp 2 v)).ofLp I‖ ^ 2
          = ∑ I : FormIdx n k, ‖ω.ofLp I - sobolevEmbed hst (v I)‖ ^ 2 := rfl
        _ < ∑ _I : FormIdx n k, δ ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr hne) fun I _ => ?_
            have h1 := hv I
            rw [dist_eq_norm] at h1
            exact pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num : 2 ≠ 0)
        _ = (Fintype.card (FormIdx n k) : ℝ) * δ ^ 2 := by simp
        _ = ε ^ 2 := by
            dsimp only [δ]
            rw [div_pow, Real.sq_sqrt hcard.le]
            field_simp [hcard.ne']
    nlinarith [norm_nonneg (ω - flatFormEmbed n k hst (WithLp.toLp 2 v))]
  · have : IsEmpty (FormIdx n k) := not_nonempty_iff.mp hne
    refine ⟨0, ?_⟩
    have h0 : ω = 0 := by apply WithLp.ofLp_injective 2; ext I; exact isEmptyElim I
    rw [h0, map_zero, dist_self]; exact hε

/-! ### Exterior derivative `d`, Hodge star `⋆`, and codifferential `d*` -/

private theorem abs_wedgeSign {n : ℕ} (j : Fin n) (S : Finset (Fin n)) :
    |wedgeSign j S| = 1 := by
  have := wedgeSign_sq j S
  nlinarith [sq_abs (wedgeSign j S), abs_nonneg (wedgeSign j S)]

private theorem abs_hodgeSign {n : ℕ} (S : Finset (Fin n)) :
    |hodgeSign S| = 1 := by
  have := hodgeSign_sq S
  nlinarith [sq_abs (hodgeSign S), abs_nonneg (hodgeSign S)]

private theorem opNorm_partialDeriv_le_one (n : ℕ) (j : Fin n) (s t : ℝ) (hst : s + 1 ≤ t) :
    ‖partialDeriv n j s t hst‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  have hsq : ‖partialDeriv n j s t hst u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun m => ?_)
      (SobolevScalar.summable_weighted_norm_sq _)
      (SobolevScalar.summable_weighted_norm_sq _)
    rw [partialDeriv_coeff, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h1 : sobolevWeight s m * (2 * Real.pi * |(m j : ℝ)|) ≤ sobolevWeight t m :=
      calc sobolevWeight s m * (2 * Real.pi * |(m j : ℝ)|)
          ≤ sobolevWeight s m * sobolevWeight 1 m :=
            mul_le_mul_of_nonneg_left (two_pi_mul_coord_le_sobolevWeight_one j m)
              (sobolevWeight_pos s m).le
        _ = sobolevWeight (s + 1) m := (sobolevWeight_add s 1 m).symm
        _ ≤ sobolevWeight t m := sobolevWeight_mono hst m
    have h1sq : (sobolevWeight s m * (2 * Real.pi * |(m j : ℝ)|)) ^ 2 ≤
        (sobolevWeight t m) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (sobolevWeight_pos s m).le (by positivity)) h1 2
    have hmul := mul_le_mul_of_nonneg_right h1sq (sq_nonneg ‖u.coeff m‖)
    linarith [show (sobolevWeight s m * (2 * Real.pi * |(m j : ℝ)|)) ^ 2 * ‖u.coeff m‖ ^ 2 =
      sobolevWeight s m ^ 2 * (2 * Real.pi * |(m j : ℝ)| * ‖u.coeff m‖) ^ 2 by ring]
  nlinarith [norm_nonneg (partialDeriv n j s t hst u), norm_nonneg u]

/-- Exterior derivative `d : H^t(𝕋ⁿ; Λ^k) →L[ℝ] H^s(𝕋ⁿ; Λ^{k+1})` for `s + 1 ≤ t`. -/
def flatD (n k : ℕ) (s t : ℝ) (hst : s + 1 ≤ t := by linarith) :
    SobolevForm n k t →L[ℝ] SobolevForm n (k + 1) s :=
  LinearMap.mkContinuous
    { toFun := fun ω => WithLp.toLp 2 fun J =>
        ∑ j : Fin n, if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) • partialDeriv n j s t hst (ω.ofLp (eraseIdx J j hj))
        else 0
      map_add' := fun ω η => by
        apply WithLp.ofLp_injective 2; funext J
        change (∑ j : Fin n, if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) •
              partialDeriv n j s t hst ((ω + η).ofLp (eraseIdx J j hj))
          else 0) =
          (∑ j : Fin n, if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) • partialDeriv n j s t hst (ω.ofLp (eraseIdx J j hj))
          else 0) +
          (∑ j : Fin n, if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) • partialDeriv n j s t hst (η.ofLp (eraseIdx J j hj))
          else 0)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ J.val
        · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]
          change wedgeSign j (J.val.erase j) •
              partialDeriv n j s t hst (ω.ofLp (eraseIdx J j hj) + η.ofLp (eraseIdx J j hj)) = _
          rw [map_add, smul_add]
        · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj, add_zero]
      map_smul' := fun r ω => by
        apply WithLp.ofLp_injective 2; funext J
        change (∑ j : Fin n, if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) •
              partialDeriv n j s t hst ((r • ω).ofLp (eraseIdx J j hj))
          else 0) =
          r • (∑ j : Fin n, if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) • partialDeriv n j s t hst (ω.ofLp (eraseIdx J j hj))
          else 0)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ J.val
        · rw [dite_eq_left hj, dite_eq_left hj]
          change wedgeSign j (J.val.erase j) •
              partialDeriv n j s t hst (r • ω.ofLp (eraseIdx J j hj)) = _
          rw [map_smul, smul_comm]
        · rw [dite_eq_right hj, dite_eq_right hj, smul_zero] }
    ((n : ℝ) * Real.sqrt (Fintype.card (FormIdx n (k + 1)) : ℝ))
    (fun ω => by
      change ‖WithLp.toLp 2 fun J : FormIdx n (k + 1) =>
          ∑ j : Fin n, if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) • partialDeriv n j s t hst (ω.ofLp (eraseIdx J j hj))
          else 0‖ ≤
        ((n : ℝ) * Real.sqrt (Fintype.card (FormIdx n (k + 1)) : ℝ)) * ‖ω‖
      have hsq : ‖WithLp.toLp 2 fun J : FormIdx n (k + 1) =>
          ∑ j : Fin n, if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) • partialDeriv n j s t hst (ω.ofLp (eraseIdx J j hj))
          else 0‖ ^ 2 ≤
          (((n : ℝ) * Real.sqrt (Fintype.card (FormIdx n (k + 1)) : ℝ)) * ‖ω‖) ^ 2 := by
        rw [sobolevForm_norm_sq_eq_sum, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hJ : ∀ J : FormIdx n (k + 1),
            ‖∑ j : Fin n, if hj : j ∈ J.val then
              wedgeSign j (J.val.erase j) • partialDeriv n j s t hst (ω.ofLp (eraseIdx J j hj))
            else 0‖ ^ 2 ≤ (n : ℝ) ^ 2 * ‖ω‖ ^ 2 := fun J => by
          have h1 : ‖∑ j : Fin n, if hj : j ∈ J.val then
              wedgeSign j (J.val.erase j) • partialDeriv n j s t hst (ω.ofLp (eraseIdx J j hj))
            else 0‖ ≤ (n : ℝ) * ‖ω‖ := by
            calc _ ≤ ∑ j : Fin n,
                  ‖if hj : j ∈ J.val then
                    wedgeSign j (J.val.erase j) •
                      partialDeriv n j s t hst (ω.ofLp (eraseIdx J j hj))
                  else 0‖ := norm_sum_le _ _
              _ ≤ ∑ _j : Fin n, ‖ω‖ := Finset.sum_le_sum fun j _ => by
                  by_cases hj : j ∈ J.val
                  · rw [dite_eq_left hj, norm_smul, Real.norm_eq_abs, abs_wedgeSign, one_mul]
                    have hp := (partialDeriv n j s t hst).le_opNorm (ω.ofLp (eraseIdx J j hj))
                    have hpn := opNorm_partialDeriv_le_one n j s t hst
                    have hc := sobolevForm_coord_norm_le ω (eraseIdx J j hj)
                    nlinarith [norm_nonneg (partialDeriv n j s t hst),
                      norm_nonneg (ω.ofLp (eraseIdx J j hj)), norm_nonneg ω]
                  · rw [dite_eq_right hj, norm_zero]; exact norm_nonneg ω
              _ = (n : ℝ) * ‖ω‖ := by simp
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by rw [mul_pow])
        exact (Finset.sum_le_sum fun J _ => hJ J).trans (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring_nf; exact le_rfl)
      have hnn_d : 0 ≤ ‖(WithLp.toLp 2 fun J : FormIdx n (k + 1) =>
          ∑ j : Fin n, if hj : j ∈ J.val then
            wedgeSign j (J.val.erase j) • partialDeriv n j s t hst (ω.ofLp (eraseIdx J j hj))
          else 0 : SobolevForm n (k + 1) s)‖ := norm_nonneg _
      have hnn_r : 0 ≤ (n : ℝ) * Real.sqrt (Fintype.card (FormIdx n (k + 1)) : ℝ) * ‖ω‖ :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)) (norm_nonneg ω)
      exact le_of_sq_le_sq hsq hnn_r)

@[simp]
theorem flatD_apply {n k : ℕ} (s t : ℝ) (hst : s + 1 ≤ t)
    (ω : SobolevForm n k t) (J : FormIdx n (k + 1)) :
    (flatD n k s t hst ω).ofLp J =
      ∑ j : Fin n, if hj : j ∈ J.val then
        wedgeSign j (J.val.erase j) • partialDeriv n j s t hst (ω.ofLp (eraseIdx J j hj))
      else 0 := rfl

/-- Codifferential `d* : H^t(𝕋ⁿ; Λ^{k+1}) →L[ℝ] H^s(𝕋ⁿ; Λ^k)` for `s + 1 ≤ t`, with Fourier
symbol `-ι_{2π i m}`. -/
def flatCodiff (n k : ℕ) (s t : ℝ) (hst : s + 1 ≤ t := by linarith) :
    SobolevForm n (k + 1) t →L[ℝ] SobolevForm n k s :=
  LinearMap.mkContinuous
    { toFun := fun η => WithLp.toLp 2 fun I =>
        ∑ j : Fin n, if hj : j ∉ I.val then
          (-wedgeSign j I.val) • partialDeriv n j s t hst (η.ofLp (insertIdx I j hj))
        else 0
      map_add' := fun η ζ => by
        apply WithLp.ofLp_injective 2; funext I
        change (∑ j : Fin n, if hj : j ∉ I.val then
            (-wedgeSign j I.val) • partialDeriv n j s t hst ((η + ζ).ofLp (insertIdx I j hj))
          else 0) =
          (∑ j : Fin n, if hj : j ∉ I.val then
            (-wedgeSign j I.val) • partialDeriv n j s t hst (η.ofLp (insertIdx I j hj))
          else 0) +
          (∑ j : Fin n, if hj : j ∉ I.val then
            (-wedgeSign j I.val) • partialDeriv n j s t hst (ζ.ofLp (insertIdx I j hj))
          else 0)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∉ I.val
        · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]
          change (-wedgeSign j I.val) •
              partialDeriv n j s t hst (η.ofLp (insertIdx I j hj) + ζ.ofLp (insertIdx I j hj)) = _
          rw [map_add, smul_add]
        · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj, add_zero]
      map_smul' := fun r η => by
        apply WithLp.ofLp_injective 2; funext I
        change (∑ j : Fin n, if hj : j ∉ I.val then
            (-wedgeSign j I.val) • partialDeriv n j s t hst ((r • η).ofLp (insertIdx I j hj))
          else 0) =
          r • (∑ j : Fin n, if hj : j ∉ I.val then
            (-wedgeSign j I.val) • partialDeriv n j s t hst (η.ofLp (insertIdx I j hj))
          else 0)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∉ I.val
        · rw [dite_eq_left hj, dite_eq_left hj]
          change (-wedgeSign j I.val) •
              partialDeriv n j s t hst (r • η.ofLp (insertIdx I j hj)) = _
          rw [map_smul, smul_comm]
        · rw [dite_eq_right hj, dite_eq_right hj, smul_zero] }
    ((n : ℝ) * Real.sqrt (Fintype.card (FormIdx n k) : ℝ))
    (fun η => by
      change ‖WithLp.toLp 2 fun I : FormIdx n k =>
          ∑ j : Fin n, if hj : j ∉ I.val then
            (-wedgeSign j I.val) • partialDeriv n j s t hst (η.ofLp (insertIdx I j hj))
          else 0‖ ≤
        ((n : ℝ) * Real.sqrt (Fintype.card (FormIdx n k) : ℝ)) * ‖η‖
      have hsq : ‖WithLp.toLp 2 fun I : FormIdx n k =>
          ∑ j : Fin n, if hj : j ∉ I.val then
            (-wedgeSign j I.val) • partialDeriv n j s t hst (η.ofLp (insertIdx I j hj))
          else 0‖ ^ 2 ≤
          (((n : ℝ) * Real.sqrt (Fintype.card (FormIdx n k) : ℝ)) * ‖η‖) ^ 2 := by
        rw [sobolevForm_norm_sq_eq_sum, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hI : ∀ I : FormIdx n k,
            ‖∑ j : Fin n, if hj : j ∉ I.val then
              (-wedgeSign j I.val) • partialDeriv n j s t hst (η.ofLp (insertIdx I j hj))
            else 0‖ ^ 2 ≤ (n : ℝ) ^ 2 * ‖η‖ ^ 2 := fun I => by
          have h1 : ‖∑ j : Fin n, if hj : j ∉ I.val then
              (-wedgeSign j I.val) • partialDeriv n j s t hst (η.ofLp (insertIdx I j hj))
            else 0‖ ≤ (n : ℝ) * ‖η‖ := by
            calc _ ≤ ∑ j : Fin n,
                  ‖if hj : j ∉ I.val then
                    (-wedgeSign j I.val) • partialDeriv n j s t hst (η.ofLp (insertIdx I j hj))
                  else 0‖ := norm_sum_le _ _
              _ ≤ ∑ _j : Fin n, ‖η‖ := Finset.sum_le_sum fun j _ => by
                  by_cases hj : j ∉ I.val
                  · rw [dite_eq_left hj, norm_smul, Real.norm_eq_abs, abs_neg,
                      abs_wedgeSign, one_mul]
                    have hp := (partialDeriv n j s t hst).le_opNorm (η.ofLp (insertIdx I j hj))
                    have hpn := opNorm_partialDeriv_le_one n j s t hst
                    have hc := sobolevForm_coord_norm_le η (insertIdx I j hj)
                    nlinarith [norm_nonneg (partialDeriv n j s t hst),
                      norm_nonneg (η.ofLp (insertIdx I j hj)), norm_nonneg η]
                  · rw [dite_eq_right hj, norm_zero]; exact norm_nonneg η
              _ = (n : ℝ) * ‖η‖ := by simp
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by rw [mul_pow])
        exact (Finset.sum_le_sum fun I _ => hI I).trans (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring_nf; exact le_rfl)
      have hnn_r : 0 ≤ (n : ℝ) * Real.sqrt (Fintype.card (FormIdx n k) : ℝ) * ‖η‖ :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)) (norm_nonneg η)
      exact le_of_sq_le_sq hsq hnn_r)

@[simp]
theorem flatCodiff_apply {n k : ℕ} (s t : ℝ) (hst : s + 1 ≤ t)
    (η : SobolevForm n (k + 1) t) (I : FormIdx n k) :
    (flatCodiff n k s t hst η).ofLp I =
      ∑ j : Fin n, if hj : j ∉ I.val then
        (-wedgeSign j I.val) • partialDeriv n j s t hst (η.ofLp (insertIdx I j hj))
      else 0 := rfl

/-- Hodge star on Sobolev `k`-forms for `k + m = n`: isometric equivalence
`⋆ : H^s(𝕋ⁿ; Λ^k) ≃ₗᵢ[ℝ] H^s(𝕋ⁿ; Λ^m)`. -/
def flatHodgeStarPair {n k m : ℕ} (h : k + m = n) (s : ℝ) :
    SobolevForm n k s ≃ₗᵢ[ℝ] SobolevForm n m s where
  toFun ω := WithLp.toLp 2 fun J => hodgeSign J.valᶜ • ω.ofLp ((complIdx h).symm J)
  invFun η := WithLp.toLp 2 fun I => hodgeSign I.val • η.ofLp (complIdx h I)
  left_inv ω := by
    apply WithLp.ofLp_injective 2; funext I
    change hodgeSign I.val • (hodgeSign (complIdx h I).valᶜ •
      ω.ofLp ((complIdx h).symm (complIdx h I))) = ω.ofLp I
    rw [Equiv.symm_apply_apply, complIdx_val, compl_compl, smul_smul, hodgeSign_sq, one_smul]
  right_inv η := by
    apply WithLp.ofLp_injective 2; funext J
    change hodgeSign J.valᶜ • (hodgeSign ((complIdx h).symm J).val •
      η.ofLp (complIdx h ((complIdx h).symm J))) = η.ofLp J
    have hv : ((complIdx h).symm J).val = J.valᶜ := rfl
    rw [Equiv.apply_symm_apply, hv, smul_smul, hodgeSign_sq, one_smul]
  map_add' ω η := by apply WithLp.ofLp_injective 2; funext J; exact smul_add _ _ _
  map_smul' r ω := by
    apply WithLp.ofLp_injective 2; funext J
    exact smul_comm (hodgeSign J.valᶜ) r (ω.ofLp ((complIdx h).symm J))
  norm_map' ω := by
    change ‖WithLp.toLp 2 fun J : FormIdx n m =>
      hodgeSign J.valᶜ • ω.ofLp ((complIdx h).symm J)‖ = ‖ω‖
    have hsq : ‖WithLp.toLp 2 fun J : FormIdx n m =>
        hodgeSign J.valᶜ • ω.ofLp ((complIdx h).symm J)‖ ^ 2 = ‖ω‖ ^ 2 := by
      rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum]
      refine Fintype.sum_equiv (complIdx h).symm _ _ fun J => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_hodgeSign, one_mul]
    nlinarith [norm_nonneg (WithLp.toLp 2 fun J : FormIdx n m =>
      hodgeSign J.valᶜ • ω.ofLp ((complIdx h).symm J)), norm_nonneg ω]

@[simp]
theorem flatHodgeStarPair_apply {n k m : ℕ} (h : k + m = n) (s : ℝ)
    (ω : SobolevForm n k s) (J : FormIdx n m) :
    (flatHodgeStarPair h s ω).ofLp J = hodgeSign J.valᶜ • ω.ofLp ((complIdx h).symm J) := rfl

/-- Hodge star involution `⋆² = (-1)^{k m}` for `k + m = n`. -/
theorem flatHodgeStarPair_comp_self {n k m : ℕ} (h : k + m = n) (s : ℝ)
    (ω : SobolevForm n k s) :
    flatHodgeStarPair (add_comm k m ▸ h) s (flatHodgeStarPair h s ω) =
      (-1 : ℝ) ^ (k * m) • ω := by
  apply WithLp.ofLp_injective 2; funext I
  rw [flatHodgeStarPair_apply, flatHodgeStarPair_apply]
  have hsymm : (complIdx (add_comm k m ▸ h)).symm I = complIdx h I := Subtype.ext rfl
  have hinv : (complIdx h).symm (complIdx h I) = I := Equiv.symm_apply_apply _ _
  rw [hsymm, hinv, complIdx_val, compl_compl, smul_smul, mul_comm, hodgeSign_compl]
  have hc : I.val.card = k := I.prop
  have hs : n - k = m := by omega
  rw [hc, hs]; rfl

/-- Hodge star `⋆ : H^s(𝕋ⁿ; Λ^k) ≃ₗᵢ[ℝ] H^s(𝕋ⁿ; Λ^{n - k})` for `k ≤ n`. -/
def flatHodgeStar {n k : ℕ} (hk : k ≤ n) (s : ℝ) :
    SobolevForm n k s ≃ₗᵢ[ℝ] SobolevForm n (n - k) s :=
  flatHodgeStarPair (Nat.add_sub_of_le hk) s

theorem flatHodgeStar_hodgeStar {n k : ℕ} (hk : k ≤ n) (s : ℝ) (ω : SobolevForm n k s) :
    flatHodgeStarPair (Nat.sub_add_cancel hk) s (flatHodgeStar hk s ω) =
      (-1 : ℝ) ^ (k * (n - k)) • ω :=
  flatHodgeStarPair_comp_self (Nat.add_sub_of_le hk) s ω

/-- **Exact codifferential identity**: on `(k + 1)`-forms (`k + 1 ≤ n`),
`d* = (-1)^{n(k+2)+1} ⋆ d ⋆`. -/
theorem flatCodiff_eq_star_d_star {n k : ℕ} (hk : k + 1 ≤ n) (s t : ℝ) (hst : s + 1 ≤ t)
    (η : SobolevForm n (k + 1) t) :
    flatCodiff n k s t hst η =
      (-1 : ℝ) ^ (n * (k + 2) + 1) •
        flatHodgeStarPair (show (n - (k + 1)) + 1 + k = n by omega) s
          (flatD n (n - (k + 1)) s t hst (flatHodgeStar hk t η)) := by
  apply WithLp.ofLp_injective 2; funext I
  rw [flatCodiff_apply, WithLp.ofLp_smul, Pi.smul_apply, flatHodgeStarPair_apply,
    flatD_apply, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  set K : FormIdx n (n - (k + 1) + 1) := (complIdx (show (n - (k + 1)) + 1 + k = n by omega)).symm I
  have hKval : K.val = I.valᶜ := rfl
  by_cases hj : j ∉ I.val
  · have hjK : j ∈ K.val := by rw [hKval]; exact Finset.mem_compl.mpr hj
    rw [dite_eq_left hj, dite_eq_left hjK, flatHodgeStar, flatHodgeStarPair_apply]
    set J := insertIdx I j hj
    have hidx : (complIdx (Nat.add_sub_of_le hk)).symm (eraseIdx K j hjK) = J := by
      apply Subtype.ext
      change (K.val.erase j)ᶜ = insert j I.val
      rw [hKval]; ext r; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      by_cases hr : r = j <;> simp [hr]
    have hcompl_er : (eraseIdx K j hjK).valᶜ = J.val := congrArg Subtype.val hidx
    have hK_er : K.val.erase j = J.valᶜ := by
      have hcc := congrArg (fun S : Finset (Fin n) => Sᶜ) hcompl_er
      simpa [compl_compl] using hcc
    have hI_er : J.val.erase j = I.val := Finset.erase_insert hj
    have hjJ : j ∈ J.val := Finset.mem_insert_self j I.val
    have hsign := hodgeSign_codiff (n := n) (k := k) (J := J.val) (j := j) J.prop hjJ
    have hJ_ins : insert j J.valᶜ = I.valᶜ := by
      ext r; simp only [Finset.mem_insert, Finset.mem_compl, J, insertIdx_val]
      by_cases hr : r = j
      · subst hr; simp [hj]
      · simp [hr]
    rw [hidx, hcompl_er, hK_er, map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [hI_er, hJ_ins] at hsign
    linear_combination -hsign
  · have hjK : j ∉ K.val := by rw [hKval]; simpa using hj
    rw [dite_eq_right hj, dite_eq_right hjK, smul_zero, smul_zero]

/-! ### Nilpotency `d² = 0`, `(d*)² = 0`, and formal adjointness -/

private theorem scalar_sum_coeff {ι : Type*} {n : ℕ} {s : ℝ} (F : Finset ι)
    (g : ι → SobolevScalar n s) (m : Freq n) :
    (∑ i ∈ F, g i).coeff m = ∑ i ∈ F, (g i).coeff m := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert a F' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SobolevScalar.add_coeff, ih]

/-- `d² = 0` on Sobolev forms: `flatD (k+1) ∘ flatD k = 0`. -/
theorem flatD_comp_zero (n k : ℕ) (s : ℝ) (ω : SobolevForm n k (s + 2)) :
    flatD n (k + 1) s (s + 1) (by linarith)
      (flatD n k (s + 1) (s + 2) (by linarith) ω) = 0 := by
  apply WithLp.ofLp_injective 2; funext K
  change (∑ i : Fin n, if hi : i ∈ K.val then
      wedgeSign i (K.val.erase i) •
        partialDeriv n i s (s + 1) (by linarith)
          (∑ j : Fin n, if hj : j ∈ (eraseIdx K i hi).val then
            wedgeSign j ((eraseIdx K i hi).val.erase j) •
              partialDeriv n j (s + 1) (s + 2) (by linarith)
                (ω.ofLp (eraseIdx (eraseIdx K i hi) j hj))
          else 0)
    else 0) = 0
  ext m
  rw [scalar_sum_coeff, SobolevScalar.zero_coeff]
  have hrew : ∀ i : Fin n,
      (if hi : i ∈ K.val then
        wedgeSign i (K.val.erase i) •
          partialDeriv n i s (s + 1) (by linarith)
            (∑ j : Fin n, if hj : j ∈ (eraseIdx K i hi).val then
              wedgeSign j ((eraseIdx K i hi).val.erase j) •
                partialDeriv n j (s + 1) (s + 2) (by linarith)
                  (ω.ofLp (eraseIdx (eraseIdx K i hi) j hj))
            else 0)
      else 0).coeff m =
      ∑ j : Fin n,
        if h : i ∈ K.val ∧ j ∈ K.val ∧ i ≠ j then
          ((wedgeSign i (K.val.erase i) * wedgeSign j ((K.val.erase i).erase j) : ℝ) : ℂ) *
            (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
            (ω.ofLp ⟨(K.val.erase i).erase j, by
              change ((K.val.erase i).erase j).card = k
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩),
                Finset.card_erase_of_mem h.1, K.prop]; omega⟩).coeff m
        else 0 := fun i => by
    by_cases hi : i ∈ K.val
    · rw [dite_eq_left hi, SobolevScalar.smul_coeff, partialDeriv_coeff, scalar_sum_coeff,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : j ∈ K.val ∧ i ≠ j
      · have hj : j ∈ (eraseIdx K i hi).val := Finset.mem_erase.mpr ⟨hij.2.symm, hij.1⟩
        rw [dite_eq_left hj, dite_eq_left ⟨hi, hij.1, hij.2⟩,
          SobolevScalar.smul_coeff, partialDeriv_coeff]
        have hidx : eraseIdx (eraseIdx K i hi) j hj =
            ⟨(K.val.erase i).erase j, by
              change ((K.val.erase i).erase j).card = k
              have hc : K.val.card = k + 2 := K.prop
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.2.symm, hij.1⟩),
                Finset.card_erase_of_mem hi, hc]; omega⟩ := rfl
        rw [hidx, eraseIdx_val]; push_cast; ring
      · have hj : j ∉ (eraseIdx K i hi).val := by
          intro hmem; have := Finset.mem_erase.mp hmem; exact hij ⟨this.2, this.1.symm⟩
        rw [dite_eq_right hj, dite_eq_right (fun hc => hij ⟨hc.2.1, hc.2.2⟩),
          SobolevScalar.zero_coeff, mul_zero, mul_zero]
    · rw [dite_eq_right hi, SobolevScalar.zero_coeff]
      symm; refine Finset.sum_eq_zero fun j _ => dite_eq_right fun hc => hi hc.1
  simp_rw [hrew]
  let f : Fin n → Fin n → ℂ := fun i j =>
    if h : i ∈ K.val ∧ j ∈ K.val ∧ i ≠ j then
      ((wedgeSign i (K.val.erase i) * wedgeSign j ((K.val.erase i).erase j) : ℝ) : ℂ) *
        (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
        (ω.ofLp ⟨(K.val.erase i).erase j, by
          change ((K.val.erase i).erase j).card = k
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩),
            Finset.card_erase_of_mem h.1, K.prop]; omega⟩).coeff m
    else 0
  have hanti : ∀ i j : Fin n, f i j + f j i = 0 := fun i j => by
    by_cases h : i ∈ K.val ∧ j ∈ K.val ∧ i ≠ j
    · have h' : j ∈ K.val ∧ i ∈ K.val ∧ j ≠ i := ⟨h.2.1, h.1, h.2.2.symm⟩
      dsimp only [f]; rw [dite_eq_left h, dite_eq_left h']
      set S : Finset (Fin n) := (K.val.erase i).erase j
      have hcomm : (K.val.erase j).erase i = S := Finset.erase_right_comm
      have hiS : i ∉ S := by simp [S]
      have hjS : j ∉ S := by simp [S]
      have hKi : K.val.erase i = insert j S :=
        (Finset.insert_erase (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)).symm
      have hKj : K.val.erase j = insert i S := by
        rw [← hcomm]; exact (Finset.insert_erase (Finset.mem_erase.mpr ⟨h.2.2, h.1⟩)).symm
      have hsign : wedgeSign i (K.val.erase i) * wedgeSign j S +
          wedgeSign j (K.val.erase j) * wedgeSign i S = 0 := by
        rw [hKi, hKj, add_comm]
        have := wedgeSign_anticomm h.2.2 hiS hjS
        linarith
      have hidx : (⟨(K.val.erase j).erase i, by
            change ((K.val.erase j).erase i).card = k
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h'.2.2.symm, h'.2.1⟩),
              Finset.card_erase_of_mem h'.1, K.prop]; omega⟩ : FormIdx n k) =
          ⟨S, by
            change S.card = k
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩),
              Finset.card_erase_of_mem h.1, K.prop]; omega⟩ := Subtype.ext hcomm
      simp_rw [hidx, hcomm]
      have hfac : (((wedgeSign i (K.val.erase i) * wedgeSign j S +
            wedgeSign j (K.val.erase j) * wedgeSign i S : ℝ) : ℂ)) = 0 := by
        rw [hsign, Complex.ofReal_zero]
      calc _ = (((wedgeSign i (K.val.erase i) * wedgeSign j S +
              wedgeSign j (K.val.erase j) * wedgeSign i S : ℝ) : ℂ)) *
            (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
            (ω.ofLp ⟨S, _⟩).coeff m := by push_cast; ring
        _ = 0 := by rw [hfac]; ring
    · have h' : ¬(j ∈ K.val ∧ i ∈ K.val ∧ j ≠ i) :=
        fun hc => h ⟨hc.2.1, hc.1, hc.2.2.symm⟩
      dsimp only [f]; rw [dite_eq_right h, dite_eq_right h', add_zero]
  have hswap : ∑ i : Fin n, ∑ j : Fin n, f i j = ∑ i : Fin n, ∑ j : Fin n, f j i :=
    Finset.sum_comm
  have h2 : (2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n, f i j = 0 := by
    calc (2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n, f i j
        = ∑ i : Fin n, ∑ j : Fin n, f i j + ∑ i : Fin n, ∑ j : Fin n, f j i := by
          rw [← hswap]; ring
      _ = ∑ i : Fin n, ∑ j : Fin n, (f i j + f j i) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hanti i j
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Formal `L²` adjointness: `⟪d ω, η⟫_{L²} = ⟪ω, d* η⟫_{L²}` for all `ω ∈ H¹(Λ^k)`,
`η ∈ H¹(Λ^{k+1})`. -/
theorem flatCodiff_formal_adjoint (n k : ℕ)
    (ω : SobolevForm n k 1) (η : SobolevForm n (k + 1) 1) :
    ⟪flatD n k 0 1 (by norm_num) ω, flatFormEmbed n (k + 1) (by norm_num : (0 : ℝ) ≤ 1) η⟫ =
    ⟪flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω, flatCodiff n k 0 1 (by norm_num) η⟫ := by
  rw [sobolevForm_inner_eq_sum, sobolevForm_inner_eq_sum]
  simp_rw [flatD_apply, flatCodiff_apply, flatFormEmbed_apply, sum_inner, inner_sum]
  have hswap_l : ∑ J : FormIdx n (k + 1), ∑ j : Fin n,
      ⟪if hj : j ∈ J.val then
          wedgeSign j (J.val.erase j) •
            partialDeriv n j 0 1 (by norm_num) (ω.ofLp (eraseIdx J j hj))
        else 0, sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (η.ofLp J)⟫ =
    ∑ j : Fin n, ∑ J : FormIdx n (k + 1),
      if hj : j ∈ J.val then
        wedgeSign j (J.val.erase j) *
          ⟪partialDeriv n j 0 1 (by norm_num) (ω.ofLp (eraseIdx J j hj)),
            sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (η.ofLp J)⟫
      else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun J _ => ?_
    by_cases hj : j ∈ J.val
    · rw [dite_eq_left hj, dite_eq_left hj, real_inner_smul_left]
    · rw [dite_eq_right hj, dite_eq_right hj, inner_zero_left]
  have hswap_r : ∑ I : FormIdx n k, ∑ j : Fin n,
      ⟪sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (ω.ofLp I),
        if hj : j ∉ I.val then
          (-wedgeSign j I.val) • partialDeriv n j 0 1 (by norm_num) (η.ofLp (insertIdx I j hj))
        else 0⟫ =
    ∑ j : Fin n, ∑ I : FormIdx n k,
      if hj : j ∉ I.val then
        (-wedgeSign j I.val) *
          ⟪sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (ω.ofLp I),
            partialDeriv n j 0 1 (by norm_num) (η.ofLp (insertIdx I j hj))⟫
      else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I _ => ?_
    by_cases hj : j ∉ I.val
    · rw [dite_eq_left hj, dite_eq_left hj, real_inner_smul_right]
    · rw [dite_eq_right hj, dite_eq_right hj, inner_zero_right]
  rw [hswap_l, hswap_r]
  refine Finset.sum_congr rfl fun j _ => ?_
  let fJ : FormIdx n (k + 1) → ℝ := fun J =>
    if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) *
        ⟪partialDeriv n j 0 1 (by norm_num) (ω.ofLp (eraseIdx J j hj)),
          sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (η.ofLp J)⟫
    else 0
  let fI : FormIdx n k → ℝ := fun I =>
    if hj : j ∉ I.val then
      (-wedgeSign j I.val) *
        ⟪sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1) (ω.ofLp I),
          partialDeriv n j 0 1 (by norm_num) (η.ofLp (insertIdx I j hj))⟫
    else 0
  change ∑ J ∈ Finset.univ, fJ J = ∑ I ∈ Finset.univ, fI I
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun J : FormIdx n (k + 1) => j ∈ J.val) fJ,
    Finset.sum_eq_zero (s := Finset.univ.filter fun J : FormIdx n (k + 1) => j ∉ J.val)
      (fun J hJ => by
        dsimp only [fJ]
        exact dite_eq_right (Finset.mem_filter.mp hJ).2), add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : FormIdx n k => j ∉ I.val) fI,
    Finset.sum_eq_zero (s := Finset.univ.filter fun I : FormIdx n k => ¬ j ∉ I.val)
      (fun I hI => by
        dsimp only [fI]
        exact dite_eq_right (Finset.mem_filter.mp hI).2), add_zero]
  refine Finset.sum_bij (fun J hJ => eraseIdx J j (Finset.mem_filter.mp hJ).2) ?_ ?_ ?_ ?_
  · intro J hJ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j J.val⟩
  · intro J₁ hJ₁ J₂ hJ₂ heq
    have hv : J₁.val.erase j = J₂.val.erase j := congrArg Subtype.val heq
    apply Subtype.ext
    rw [← Finset.insert_erase (Finset.mem_filter.mp hJ₁).2,
      ← Finset.insert_erase (Finset.mem_filter.mp hJ₂).2, hv]
  · intro I hI
    have hjI : j ∉ I.val := (Finset.mem_filter.mp hI).2
    exact ⟨insertIdx I j hjI,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j I.val⟩,
      eraseIdx_insertIdx I j hjI⟩
  · intro J hJ
    have hjJ : j ∈ J.val := (Finset.mem_filter.mp hJ).2
    have hnot : j ∉ (eraseIdx J j hjJ).val := Finset.notMem_erase j J.val
    dsimp only [fJ, fI]
    rw [dite_eq_left hjJ, dite_eq_left hnot, insertIdx_eraseIdx J j hjJ, eraseIdx_val,
      partialDeriv_skew]
    ring

/-- `(d*)² = 0` on Sobolev forms: `flatCodiff k ∘ flatCodiff (k+1) = 0`. -/
theorem flatCodiff_comp_zero (n k : ℕ) (s : ℝ) (ω : SobolevForm n (k + 2) (s + 2)) :
    flatCodiff n k s (s + 1) (by linarith)
      (flatCodiff n (k + 1) (s + 1) (s + 2) (by linarith) ω) = 0 := by
  by_cases hk : k + 2 ≤ n
  · rw [flatCodiff_eq_star_d_star (by omega : k + 1 ≤ n),
      flatCodiff_eq_star_d_star hk]
    have hdeg : n - (k + 2) + 1 = n - (k + 1) := by omega
    have hinner : ∀ (d : ℕ) (hd : d + (k + 1) = n) (he : d = n - (k + 1))
        (β : SobolevForm n d (s + 1)),
        flatHodgeStar (by omega : k + 1 ≤ n) (s + 1) (flatHodgeStarPair hd (s + 1) β) =
          (-1 : ℝ) ^ (d * (k + 1)) • he ▸ β := fun d hd he β => by
      subst he
      exact flatHodgeStarPair_comp_self hd (s + 1) β
    rw [map_smul, hinner (n - (k + 2) + 1) (by omega) hdeg _]
    have hzero : flatD n (n - (k + 1)) s (s + 1) (by linarith)
        (hdeg ▸ flatD n (n - (k + 2)) (s + 1) (s + 2) (by linarith)
          (flatHodgeStar hk (s + 2) ω)) = 0 := by
      have hgen : ∀ (a b : ℕ) (hab : a + 1 = b) (α : SobolevForm n a (s + 2)),
          flatD n b s (s + 1) (by linarith)
            (hab ▸ flatD n a (s + 1) (s + 2) (by linarith) α) = 0 := by
        rintro a _ rfl α
        exact flatD_comp_zero n a s α
      exact hgen (n - (k + 2)) (n - (k + 1)) hdeg _
    rw [map_smul, map_smul, map_smul, hzero, smul_zero, map_zero, smul_zero, smul_zero]
  · have : IsEmpty (FormIdx n (k + 2)) := by
      refine ⟨fun J => hk ?_⟩
      have hcard : J.val.card = k + 2 := J.prop
      have hle : J.val.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ J.val
      omega
    have hω0 : ω = 0 := by apply WithLp.ofLp_injective 2; funext J; exact isEmptyElim J
    rw [hω0, map_zero, map_zero]

/-! ### Flat Hodge Laplacian, Bochner identity, and Green's operator -/

/-- Flat Hodge Laplacian `Δ = d* d + d d* : H^{s+2}(𝕋ⁿ; Λ^k) →L[ℝ] H^s(𝕋ⁿ; Λ^k)`. -/
def flatLaplacian (n : ℕ) : ∀ (k : ℕ) (s : ℝ),
    SobolevForm n k (s + 2) →L[ℝ] SobolevForm n k s
  | 0, s =>
    (flatCodiff n 0 s (s + 1) (by linarith)).comp (flatD n 0 (s + 1) (s + 2) (by linarith))
  | k + 1, s =>
    (flatD n k s (s + 1) (by linarith)).comp (flatCodiff n k (s + 1) (s + 2) (by linarith)) +
    (flatCodiff n (k + 1) s (s + 1) (by linarith)).comp
      (flatD n (k + 1) (s + 1) (s + 2) (by linarith))

/-- **Flat Bochner / Weitzenböck identity**: `(Δ ω)_I = Δ_0 (ω_I)` with Fourier symbol
`(2π)² |m|²`. -/
theorem flatLaplacian_eq_scalarLaplacian (n k : ℕ) (s : ℝ)
    (ω : SobolevForm n k (s + 2)) (I : FormIdx n k) :
    (flatLaplacian n k s ω).ofLp I = scalarLaplacianFlat n s (ω.ofLp I) := by
  ext m
  rw [scalarLaplacianFlat_eq_neg_sum_deriv, SobolevScalar.neg_coeff, scalar_sum_coeff,
    ← Finset.sum_neg_distrib]
  have hup : ((flatCodiff n k s (s + 1) (by linarith)
      (flatD n k (s + 1) (s + 2) (by linarith) ω)).ofLp I).coeff m =
      ∑ j : Fin n, ∑ i : Fin n,
        if h : j ∉ I.val ∧ i ∈ insert j I.val then
          ((-wedgeSign j I.val * wedgeSign i ((insert j I.val).erase i) : ℝ) : ℂ) *
            (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
            (ω.ofLp (eraseIdx (insertIdx I j h.1) i h.2)).coeff m
        else 0 := by
    rw [flatCodiff_apply, scalar_sum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ I.val
    · rw [dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff,
        flatD_apply, scalar_sum_coeff, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ (insertIdx I j hj).val
      · have hi' : i ∈ insert j I.val := hi
        rw [dite_eq_left hi, dite_eq_left ⟨hj, hi'⟩, SobolevScalar.smul_coeff, partialDeriv_coeff]
        simp only [insertIdx_val]
        push_cast; ring
      · have hi' : ¬(j ∉ I.val ∧ i ∈ insert j I.val) := fun hc => hi hc.2
        rw [dite_eq_right hi, dite_eq_right hi', SobolevScalar.zero_coeff,
          mul_zero, mul_zero]
    · rw [dite_eq_right hj, SobolevScalar.zero_coeff]
      symm; refine Finset.sum_eq_zero fun i _ => dite_eq_right fun hc => hj hc.1
  have hterm_diag : ∀ j : Fin n,
      -(partialDeriv n j s (s + 1) (by linarith)
        (partialDeriv n j (s + 1) (s + 2) (by linarith) (ω.ofLp I))).coeff m =
      -((((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) * (ω.ofLp I).coeff m) := fun j => by
    rw [partialDeriv_coeff, partialDeriv_coeff]; ring
  simp_rw [hterm_diag]
  cases k with
  | zero =>
    have hI_empty : I.val = ∅ := Finset.card_eq_zero.mp I.prop
    change ((flatCodiff n 0 s (s + 1) (by linarith)
      (flatD n 0 (s + 1) (s + 2) (by linarith) ω)).ofLp I).coeff m = _
    rw [hup]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · have hj : j ∉ I.val := by simp [hI_empty]
      have hjj : j ∈ insert j I.val := Finset.mem_insert_self j I.val
      rw [dite_eq_left ⟨hj, hjj⟩]
      have her : (insert j I.val).erase j = I.val := Finset.erase_insert hj
      rw [her, eraseIdx_insertIdx I j hj]
      have hs : -wedgeSign j I.val * wedgeSign j I.val = -1 := by
        linear_combination -wedgeSign_sq j I.val
      rw [hs]; push_cast; ring
    · intro i _ hij
      exact dite_eq_right fun hc => by
        rw [hI_empty] at hc; exact hij (Finset.mem_singleton.mp hc.2)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  | succ k' =>
    have hdown : ((flatD n k' s (s + 1) (by linarith)
        (flatCodiff n k' (s + 1) (s + 2) (by linarith) ω)).ofLp I).coeff m =
        ∑ j : Fin n, ∑ i : Fin n,
          if h : j ∈ I.val ∧ i ∉ I.val.erase j then
            ((-wedgeSign j (I.val.erase j) * wedgeSign i (I.val.erase j) : ℝ) : ℂ) *
              (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
              (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
              (ω.ofLp (insertIdx (eraseIdx I j h.1) i h.2)).coeff m
          else 0 := by
      rw [flatD_apply, scalar_sum_coeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ I.val
      · rw [dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff,
          flatCodiff_apply, scalar_sum_coeff, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∉ (eraseIdx I j hj).val
        · have hi' : i ∉ I.val.erase j := hi
          rw [dite_eq_left hi, dite_eq_left ⟨hj, hi'⟩, SobolevScalar.smul_coeff, partialDeriv_coeff]
          simp only [eraseIdx_val]
          push_cast; ring
        · have hi' : ¬(j ∈ I.val ∧ i ∉ I.val.erase j) := fun hc => hi hc.2
          rw [dite_eq_right hi, dite_eq_right hi', SobolevScalar.zero_coeff,
            mul_zero, mul_zero]
      · rw [dite_eq_right hj, SobolevScalar.zero_coeff]
        symm; refine Finset.sum_eq_zero fun i _ => dite_eq_right fun hc => hj hc.1
    change ((flatD n k' s (s + 1) (by linarith)
        (flatCodiff n k' (s + 1) (s + 2) (by linarith) ω)).ofLp I +
      (flatCodiff n (k' + 1) s (s + 1) (by linarith)
        (flatD n (k' + 1) (s + 1) (s + 2) (by linarith) ω)).ofLp I).coeff m = _
    rw [SobolevScalar.add_coeff, hdown, hup,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j i =>
          if h : j ∉ I.val ∧ i ∈ insert j I.val then
            ((-wedgeSign j I.val * wedgeSign i ((insert j I.val).erase i) : ℝ) : ℂ) *
              (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
              (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
              (ω.ofLp (eraseIdx (insertIdx I j h.1) i h.2)).coeff m
          else 0),
      ← Finset.sum_add_distrib]
    have hsplit_pair : ∀ j i : Fin n,
        (if h : j ∈ I.val ∧ i ∉ I.val.erase j then
            ((-wedgeSign j (I.val.erase j) * wedgeSign i (I.val.erase j) : ℝ) : ℂ) *
              (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
              (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
              (ω.ofLp (insertIdx (eraseIdx I j h.1) i h.2)).coeff m
          else 0) +
        (if h : i ∉ I.val ∧ j ∈ insert i I.val then
            ((-wedgeSign i I.val * wedgeSign j ((insert i I.val).erase j) : ℝ) : ℂ) *
              (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
              (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
              (ω.ofLp (eraseIdx (insertIdx I i h.1) j h.2)).coeff m
          else 0) =
        if j = i then
          -((((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) * (ω.ofLp I).coeff m)
        else 0 := fun j i => by
      by_cases hij : j = i
      · subst hij
        rw [ite_eq_left rfl]
        by_cases hj : j ∈ I.val
        · rw [dite_eq_left ⟨hj, Finset.notMem_erase j I.val⟩,
            dite_eq_right (fun hc => hc.1 hj), add_zero, insertIdx_eraseIdx I j hj]
          have hs : -wedgeSign j (I.val.erase j) * wedgeSign j (I.val.erase j) = -1 := by
            linear_combination -wedgeSign_sq j (I.val.erase j)
          rw [hs]; push_cast; ring
        · rw [dite_eq_right (fun hc => hj hc.1),
            dite_eq_left ⟨hj, Finset.mem_insert_self j I.val⟩, zero_add,
            eraseIdx_insertIdx I j hj, Finset.erase_insert hj]
          have hs : -wedgeSign j I.val * wedgeSign j I.val = -1 := by
            linear_combination -wedgeSign_sq j I.val
          rw [hs]; push_cast; ring
      · rw [ite_eq_right hij]
        by_cases hcond : j ∈ I.val ∧ i ∉ I.val
        · have h1 : j ∈ I.val ∧ i ∉ I.val.erase j :=
            ⟨hcond.1, fun hm => hcond.2 (Finset.mem_of_mem_erase hm)⟩
          have h2 : i ∉ I.val ∧ j ∈ insert i I.val :=
            ⟨hcond.2, Finset.mem_insert_of_mem hcond.1⟩
          rw [dite_eq_left h1, dite_eq_left h2]
          set S : Finset (Fin n) := I.val.erase j
          have hjS : j ∉ S := Finset.notMem_erase j I.val
          have hiS : i ∉ S := h1.2
          have hset : (insert i I.val).erase j = insert i S := by
            ext r; simp only [Finset.mem_erase, Finset.mem_insert, S]
            by_cases hr : r = j
            · subst hr; exact ⟨fun h => (h.1 rfl).elim, fun h => by
                rcases h with rfl | h'
                · exact (hij rfl).elim
                · exact (hjS (Finset.mem_erase.mpr h')).elim⟩
            · by_cases hri : r = i
              · subst hri; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨Ne.symm hij, Or.inl rfl⟩⟩
              · simp [hr, hri]
          have hI_eq : I.val = insert j S := (Finset.insert_erase hcond.1).symm
          have hidx : eraseIdx (insertIdx I i h2.1) j h2.2 =
              insertIdx (eraseIdx I j h1.1) i h1.2 := Subtype.ext hset
          rw [hidx, hset]
          have hsign_i : wedgeSign i I.val = wedgeSign i (insert j S) := by rw [hI_eq]
          rw [hsign_i]
          have hcancel := wedgeSign_bochner_cancel (Ne.symm hij) hiS hjS
          have hfac : ((-wedgeSign j S * wedgeSign i S +
              -wedgeSign i (insert j S) * wedgeSign j (insert i S) : ℝ) : ℂ) = 0 := by
            have : -wedgeSign j S * wedgeSign i S +
                -wedgeSign i (insert j S) * wedgeSign j (insert i S) = 0 := by
              linarith [hcancel]
            rw [this, Complex.ofReal_zero]
          calc _ = ((-wedgeSign j S * wedgeSign i S +
                  -wedgeSign i (insert j S) * wedgeSign j (insert i S) : ℝ) : ℂ) *
                (((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I) *
                (((2 * Real.pi * (m i : ℝ) : ℝ) : ℂ) * Complex.I) *
                (ω.ofLp (insertIdx (eraseIdx I j h1.1) i h1.2)).coeff m := by push_cast; ring
            _ = 0 := by rw [hfac]; ring
        · have h1 : ¬(j ∈ I.val ∧ i ∉ I.val.erase j) := fun hc =>
            hcond ⟨hc.1, fun hiI => hc.2 (Finset.mem_erase.mpr ⟨Ne.symm hij, hiI⟩)⟩
          have h2 : ¬(i ∉ I.val ∧ j ∈ insert i I.val) := fun hc => by
            rcases Finset.mem_insert.mp hc.2 with rfl | hjI
            · exact hij rfl
            · exact hcond ⟨hjI, hc.1⟩
          rw [dite_eq_right h1, dite_eq_right h2, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => hsplit_pair j i),
      Finset.sum_ite_eq Finset.univ j]
    simp

/-- Flat Green's operator `G : H^s(𝕋ⁿ; Λ^k) →L[ℝ] H^{s+2}(𝕋ⁿ; Λ^k)` (componentwise
`scalarGreenFlat n s`). -/
def flatGreenForm (n k : ℕ) (s : ℝ) : SobolevForm n k s →L[ℝ] SobolevForm n k (s + 2) :=
  sobolevFormMap (scalarGreenFlat n s)

/-- Harmonic projection onto constant `k`-forms `P_H : H^s(𝕋ⁿ; Λ^k) →L[ℝ] H^s(𝕋ⁿ; Λ^k)`. -/
def flatHarmProj (n k : ℕ) (s : ℝ) : SobolevForm n k s →L[ℝ] SobolevForm n k s :=
  sobolevFormMap ((SobolevScalar.constCLM n s).comp (SobolevScalar.meanCLM n s))

/-- `Δ (G ω) = ω - P_H ω` on `H^s(𝕋ⁿ; Λ^k)`. -/
theorem flatLaplacian_comp_green (n k : ℕ) (s : ℝ) (ω : SobolevForm n k s) :
    flatLaplacian n k s (flatGreenForm n k s ω) = ω - flatHarmProj n k s ω := by
  apply WithLp.ofLp_injective 2; funext I
  rw [flatLaplacian_eq_scalarLaplacian, flatGreenForm, sobolevFormMap_apply,
    scalarLaplacianFlat_comp_green]
  rfl

/-- **Theorem 2.1 (Flat Exterior Calculus & Bochner Identity on `𝕋ⁿ`)**: bundles `d² = 0`,
`(d*)² = 0`, `L²`-isometry and involution of `⋆`, the exact codifferential identity
`d* = (-1)^{n(k+2)+1} ⋆ d ⋆`, formal adjointness `⟪d ω, η⟫ = ⟪ω, d* η⟫`, the Bochner identity
`(Δ ω)_I = Δ_0 (ω_I)`, and `Δ (G ω) = ω - P_H ω`. -/
theorem thm_flat_exterior_bochner (n k : ℕ) :
    (∀ (s : ℝ) (ω : SobolevForm n k (s + 2)),
      flatD n (k + 1) s (s + 1) (by linarith)
        (flatD n k (s + 1) (s + 2) (by linarith) ω) = 0) ∧
    (∀ (s : ℝ) (ω : SobolevForm n (k + 2) (s + 2)),
      flatCodiff n k s (s + 1) (by linarith)
        (flatCodiff n (k + 1) (s + 1) (s + 2) (by linarith) ω) = 0) ∧
    (∀ (hk : k ≤ n) (s : ℝ) (ω : SobolevForm n k s),
      flatHodgeStarPair (Nat.sub_add_cancel hk) s (flatHodgeStar hk s ω) =
        (-1 : ℝ) ^ (k * (n - k)) • ω) ∧
    (∀ (hk : k + 1 ≤ n) (s t : ℝ) (hst : s + 1 ≤ t) (η : SobolevForm n (k + 1) t),
      flatCodiff n k s t hst η =
        (-1 : ℝ) ^ (n * (k + 2) + 1) •
          flatHodgeStarPair (show (n - (k + 1)) + 1 + k = n by omega) s
            (flatD n (n - (k + 1)) s t hst (flatHodgeStar hk t η))) ∧
    (∀ (ω : SobolevForm n k 1) (η : SobolevForm n (k + 1) 1),
      ⟪flatD n k 0 1 (by norm_num) ω, flatFormEmbed n (k + 1) (by norm_num : (0 : ℝ) ≤ 1) η⟫ =
      ⟪flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω, flatCodiff n k 0 1 (by norm_num) η⟫) ∧
    (∀ (s : ℝ) (ω : SobolevForm n k (s + 2)) (I : FormIdx n k),
      (flatLaplacian n k s ω).ofLp I = scalarLaplacianFlat n s (ω.ofLp I)) ∧
    (∀ (s : ℝ) (ω : SobolevForm n k s),
      flatLaplacian n k s (flatGreenForm n k s ω) = ω - flatHarmProj n k s ω) :=
  ⟨fun s ω => flatD_comp_zero n k s ω,
    fun s ω => flatCodiff_comp_zero n k s ω,
    fun hk s ω => flatHodgeStar_hodgeStar hk s ω,
    fun hk s t hst η => flatCodiff_eq_star_d_star hk s t hst η,
    fun ω η => flatCodiff_formal_adjoint n k ω η,
    fun s ω I => flatLaplacian_eq_scalarLaplacian n k s ω I,
    fun s ω => flatLaplacian_comp_green n k s ω⟩

end BotgeAnalysis2Lean.Flat
