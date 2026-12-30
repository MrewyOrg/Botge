/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.StoneTheorem
public import BotgeQuantum2Lean.Dynamics.HardyHydrogen
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Trotter–Kato Product Formula, Chernoff Bound, and Gaussian Heat Semigroup

Proves the Chernoff `√k` Poisson-exponential bound for Hilbert-space contractions, the
unbounded Trotter–Kato product formula for self-adjoint sums `C = A + B` on `D(C) ≤ D(A) ⊓ D(B)`
(including the 3D hydrogen Hamiltonian `H_Z = -Δ - Z / ‖x‖`), and the Gaussian heat semigroup
`e^{t Δ}` on `L²(ℝⁿ)` with its exact positive, mass-preserving, ultracontractive heat kernel.

Main results:
* `norm_pow_sub_poissonExp_le`: Chernoff `√k` bound for Hilbert-space contractions.
* `trotter_kato`: `s-lim_{k→∞} (e^{-i(t/k)A} e^{-i(t/k)B})^k = e^{-itC}` for all `t : ℝ`.
* `trotter_kato_hydrogen`: specialization to `H_Z = -Δ - Z / ‖x‖` on `L²(ℝ³)`.
* `heatSemigroup`, `heatKernel`, `heatSemigroup_convolution`, `heatSemigroup_ultracontractive`.
* `thm_trotter_heat_kernel`: Lecture 9 capstone (`thm:q2-trotter-heat-kernel`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real

namespace BotgeQuantum2Lean.Dynamics

open BotgeQuantum2Lean.Core BotgeQuantum2Lean.PhaseSpace

/-! ### Chernoff `√k` lemma for Hilbert-space contractions -/

section Chernoff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Poisson exponential operator `exp(k (K - 1))` associated to a bounded operator `K`. -/
def poissonExp (K : H →L[ℂ] H) (k : ℕ) : H →L[ℂ] H :=
  NormedSpace.exp (((k : ℂ)) • (K - 1))

private lemma tsum_poisson_weight (r : ℝ) :
    HasSum (fun m : ℕ => Real.exp (-r) * (r ^ m / (m.factorial : ℝ))) 1 := by
  have h := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

private lemma tsum_poisson_first_moment (r : ℝ) :
    HasSum (fun m : ℕ =>
      (m : ℝ) * (Real.exp (-r) * (r ^ m / (m.factorial : ℝ)))) r := by
  have hshift : HasSum (fun m : ℕ =>
      r * (Real.exp (-r) * (r ^ m / (m.factorial : ℝ)))) r := by
    have := (tsum_poisson_weight r).mul_left r
    simpa only [mul_one] using this
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  exact hshift.congr_fun fun m => by
    have hm : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [hm, pow_succ]
    push_cast; field_simp [hne]

private lemma tsum_poisson_falling_second (r : ℝ) :
    HasSum (fun m : ℕ =>
      (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (-r) * (r ^ m / (m.factorial : ℝ)))) (r ^ 2) := by
  have hshift : HasSum (fun m : ℕ =>
      r ^ 2 * (Real.exp (-r) * (r ^ m / (m.factorial : ℝ)))) (r ^ 2) := by
    have := (tsum_poisson_weight r).mul_left (r ^ 2)
    simpa only [mul_one] using this
  refine (hasSum_nat_add_iff' 2).mp ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, zero_mul, Nat.cast_one, sub_self, mul_zero, sub_zero]
  exact hshift.congr_fun fun m => by
    have hm1 : ((m + 2).factorial : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hne2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    rw [hm1, show r ^ (m + 2) = r ^ m * r ^ 2 by ring]
    push_cast
    field_simp [hne1, hne2]
    ring

private lemma hasSum_poisson_variance (r : ℝ) :
    HasSum (fun m : ℕ =>
      ((m : ℝ) - r) ^ 2 * (Real.exp (-r) * (r ^ m / (m.factorial : ℝ)))) r := by
  have h0 := (tsum_poisson_weight r).mul_left (r ^ 2)
  have h1 := (tsum_poisson_first_moment r).mul_left (1 - 2 * r)
  have h2 := tsum_poisson_falling_second r
  have hcomb := (h2.add h1).add h0
  have hsum : r ^ 2 + (1 - 2 * r) * r + r ^ 2 * 1 = r := by ring
  rw [hsum] at hcomb
  exact hcomb.congr_fun fun m => by ring

omit [CompleteSpace H] in
private lemma norm_pow_sub_pow_le {K : H →L[ℂ] H} (hK : ‖K‖ ≤ 1) (x : H) :
    ∀ a b : ℕ, ‖(K ^ a) x - (K ^ b) x‖ ≤ |(a : ℝ) - (b : ℝ)| * ‖(K - 1) x‖ := by
  have hpow_le : ∀ n : ℕ, ‖K ^ n‖ ≤ 1 := fun n => by
    induction n with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
    | succ n ih =>
      rw [pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by nlinarith [norm_nonneg (K ^ n), norm_nonneg K])
  have hstep : ∀ m d : ℕ,
      ‖(K ^ (m + d)) x - (K ^ m) x‖ ≤ (d : ℝ) * ‖(K - 1) x‖ := fun m d => by
    induction d with
    | zero => simp
    | succ d ih =>
      have hsplit : (K ^ (m + (d + 1))) x - (K ^ m) x =
          (K ^ (m + d)) ((K - 1) x) + ((K ^ (m + d)) x - (K ^ m) x) := by
        rw [show m + (d + 1) = (m + d) + 1 by omega, pow_succ, mul_apply_eq_comp,
          show (K - 1) x = K x - x from rfl, map_sub]
        abel
      rw [hsplit]
      have h1 : ‖(K ^ (m + d)) ((K - 1) x)‖ ≤ ‖(K - 1) x‖ :=
        ((K ^ (m + d)).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hpow_le (m + d)))
      calc ‖(K ^ (m + d)) ((K - 1) x) + ((K ^ (m + d)) x - (K ^ m) x)‖
          ≤ ‖(K ^ (m + d)) ((K - 1) x)‖ + ‖(K ^ (m + d)) x - (K ^ m) x‖ := norm_add_le _ _
        _ ≤ ‖(K - 1) x‖ + (d : ℝ) * ‖(K - 1) x‖ := add_le_add h1 ih
        _ = ((d + 1 : ℕ) : ℝ) * ‖(K - 1) x‖ := by push_cast; ring
  intro a b
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [norm_sub_rev]
    simpa [abs_of_nonpos (show (a : ℝ) - ((a + d : ℕ) : ℝ) ≤ 0 by push_cast; linarith)]
      using hstep a d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    simpa [abs_of_nonneg (show 0 ≤ ((b + d : ℕ) : ℝ) - (b : ℝ) by push_cast; linarith)]
      using hstep b d

/-- **Chernoff `√k` bound**: for every contraction `K : H →L[ℂ] H` (`‖K‖ ≤ 1`),
`k : ℕ`, and `x : H`,
`‖K^k x - exp(k (K - 1)) x‖ ≤ √k ‖(K - 1) x‖`. -/
theorem norm_pow_sub_poissonExp_le {K : H →L[ℂ] H} (hK : ‖K‖ ≤ 1) (k : ℕ) (x : H) :
    ‖(K ^ k) x - poissonExp K k x‖ ≤ Real.sqrt k * ‖(K - 1) x‖ := by
  let w : ℕ → ℝ := fun m => Real.exp (-(k : ℝ)) * ((k : ℝ) ^ m / (m.factorial : ℝ))
  have hw_nn : ∀ m : ℕ, 0 ≤ w m := fun m => by dsimp only [w]; positivity
  have hw_sum : HasSum w 1 := tsum_poisson_weight (k : ℝ)
  have hvar : HasSum (fun m : ℕ => ((m : ℝ) - (k : ℝ)) ^ 2 * w m) (k : ℝ) :=
    hasSum_poisson_variance (k : ℝ)
  have hexp_eq : poissonExp K k =
      (Real.exp (-(k : ℝ)) : ℂ) • NormedSpace.exp ((k : ℂ) • K) := by
    unfold poissonExp
    have hsplit : (k : ℂ) • (K - 1) = ((-(k : ℝ) : ℂ) • (1 : H →L[ℂ] H)) + (k : ℂ) • K := by
      rw [smul_sub, sub_eq_add_neg]; push_cast; rw [neg_smul, add_comm]
    have hcomm : Commute ((-(k : ℝ) : ℂ) • (1 : H →L[ℂ] H)) ((k : ℂ) • K) :=
      ((Commute.one_left K).smul_left (-(k : ℝ) : ℂ)).smul_right (k : ℂ)
    rw [hsplit, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)]
    have h1 : NormedSpace.exp ((-(k : ℝ) : ℂ) • (1 : H →L[ℂ] H)) =
        (Real.exp (-(k : ℝ)) : ℂ) • (1 : H →L[ℂ] H) := by
      have hs1 : HasSum (fun m : ℕ =>
          ((m.factorial : ℂ)⁻¹ * (-(k : ℝ) : ℂ) ^ m) • (1 : H →L[ℂ] H))
          (NormedSpace.exp ((-(k : ℝ) : ℂ) • (1 : H →L[ℂ] H))) := by
        have hbase := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ)
          ((-(k : ℝ) : ℂ) • (1 : H →L[ℂ] H))
          ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
        refine hbase.congr_fun fun m => ?_
        rw [smul_pow, one_pow, smul_smul]
      have hs2 : HasSum (fun m : ℕ =>
          ((m.factorial : ℂ)⁻¹ * (-(k : ℝ) : ℂ) ^ m) • (1 : H →L[ℂ] H))
          ((Real.exp (-(k : ℝ)) : ℂ) • (1 : H →L[ℂ] H)) := by
        have hc : HasSum (fun m : ℕ => (m.factorial : ℂ)⁻¹ * (-(k : ℝ) : ℂ) ^ m)
            (Complex.exp (-(k : ℝ) : ℂ)) := by
          rw [Complex.exp_eq_exp_ℂ]
          simpa only [smul_eq_mul] using NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ)
            (-(k : ℝ) : ℂ)
            ((NormedSpace.expSeries_radius_eq_top ℂ ℂ).symm ▸ edist_lt_top _ _)
        have hsm := hc.smul_const (1 : H →L[ℂ] H)
        rw [show Complex.exp (-(k : ℝ) : ℂ) = (Real.exp (-(k : ℝ)) : ℂ) by
          rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_natCast]] at hsm
        exact hsm
      exact hs1.unique hs2
    rw [h1, smul_mul_assoc, one_mul]
  have hexp_sum : HasSum (fun m : ℕ => (w m : ℂ) • (K ^ m) x) (poissonExp K k x) := by
    have hpow := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) ((k : ℂ) • K)
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
    have hev := (ContinuousLinearMap.apply ℂ H x).hasSum hpow
    have hmul := hev.const_smul (Real.exp (-(k : ℝ)) : ℂ)
    have hlim : (Real.exp (-(k : ℝ)) : ℂ) •
        (ContinuousLinearMap.apply ℂ H x) (NormedSpace.exp ((k : ℂ) • K)) =
        poissonExp K k x := by
      rw [hexp_eq]; rfl
    rw [hlim] at hmul
    refine hmul.congr_fun fun m => ?_
    change (w m : ℂ) • (K ^ m) x =
      (Real.exp (-(k : ℝ)) : ℂ) • (((m.factorial : ℂ)⁻¹ • ((k : ℂ) • K) ^ m) x)
    rw [smul_pow, smul_apply, smul_apply, smul_smul, smul_smul]
    congr 1; dsimp only [w]; push_cast; ring
  have hKk_sum : HasSum (fun m : ℕ => (w m : ℂ) • (K ^ k) x) ((K ^ k) x) := by
    have := (Complex.ofRealCLM.hasSum hw_sum).smul_const ((K ^ k) x)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using this
  have hdiff_sum : HasSum (fun m : ℕ => (w m : ℂ) • ((K ^ k) x - (K ^ m) x))
      ((K ^ k) x - poissonExp K k x) := by
    have h := hKk_sum.sub hexp_sum
    exact h.congr_fun fun m => by rw [smul_sub]
  have hnorm_sum : Summable (fun m : ℕ => |(k : ℝ) - (m : ℝ)| * w m) := by
    have hdom : Summable (fun m : ℕ => (1 + ((m : ℝ) - (k : ℝ)) ^ 2) * w m) :=
      ((hw_sum.add hvar).summable).congr fun m => by ring
    exact hdom.of_nonneg_of_le (fun m => mul_nonneg (abs_nonneg _) (hw_nn m)) fun m => by
      refine mul_le_mul_of_nonneg_right ?_ (hw_nn m)
      nlinarith [sq_nonneg (|(k : ℝ) - (m : ℝ)| - 1), sq_abs ((k : ℝ) - (m : ℝ))]
  have hle_sum : ‖(K ^ k) x - poissonExp K k x‖ ≤
      (∑' m : ℕ, |(k : ℝ) - (m : ℝ)| * w m) * ‖(K - 1) x‖ := by
    have hs_norm : Summable (fun m : ℕ => ‖(w m : ℂ) • ((K ^ k) x - (K ^ m) x)‖) :=
      (hnorm_sum.mul_right ‖(K - 1) x‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nn m)]
        calc w m * ‖(K ^ k) x - (K ^ m) x‖
            ≤ w m * (|(k : ℝ) - (m : ℝ)| * ‖(K - 1) x‖) :=
              mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hK x k m) (hw_nn m)
          _ = |(k : ℝ) - (m : ℝ)| * w m * ‖(K - 1) x‖ := by ring
    have h1 := norm_tsum_le_tsum_norm hs_norm
    rw [hdiff_sum.tsum_eq] at h1
    calc ‖(K ^ k) x - poissonExp K k x‖
        ≤ ∑' m : ℕ, ‖(w m : ℂ) • ((K ^ k) x - (K ^ m) x)‖ := h1
      _ ≤ ∑' m : ℕ, |(k : ℝ) - (m : ℝ)| * w m * ‖(K - 1) x‖ :=
          hs_norm.tsum_le_tsum (fun m => by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nn m)]
            calc w m * ‖(K ^ k) x - (K ^ m) x‖
                ≤ w m * (|(k : ℝ) - (m : ℝ)| * ‖(K - 1) x‖) :=
                  mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hK x k m) (hw_nn m)
              _ = |(k : ℝ) - (m : ℝ)| * w m * ‖(K - 1) x‖ := by ring)
            (hnorm_sum.mul_right _)
      _ = (∑' m : ℕ, |(k : ℝ) - (m : ℝ)| * w m) * ‖(K - 1) x‖ := tsum_mul_right
  -- Cauchy–Schwarz on `∑' |k - m| w_m ≤ (∑' w_m)^{1/2} (∑' (m - k)² w_m)^{1/2} = √k`.
  have hcs : ∑' m : ℕ, |(k : ℝ) - (m : ℝ)| * w m ≤ Real.sqrt k := by
    have hsq_le : ∀ N : ℕ,
        (∑ m ∈ Finset.range N, |(k : ℝ) - (m : ℝ)| * w m) ^ 2 ≤ (k : ℝ) := fun N => by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun m => Real.sqrt (w m)) (fun m => |(k : ℝ) - (m : ℝ)| * Real.sqrt (w m))
      have hl : ∑ m ∈ Finset.range N,
          Real.sqrt (w m) * (|(k : ℝ) - (m : ℝ)| * Real.sqrt (w m)) =
          ∑ m ∈ Finset.range N, |(k : ℝ) - (m : ℝ)| * w m :=
        Finset.sum_congr rfl fun m _ => by
          calc Real.sqrt (w m) * (|(k : ℝ) - (m : ℝ)| * Real.sqrt (w m))
              = |(k : ℝ) - (m : ℝ)| * (Real.sqrt (w m) * Real.sqrt (w m)) := by ring
            _ = |(k : ℝ) - (m : ℝ)| * w m := by rw [Real.mul_self_sqrt (hw_nn m)]
      have hr1 : ∑ m ∈ Finset.range N, Real.sqrt (w m) ^ 2 ≤ 1 := by
        calc _ = ∑ m ∈ Finset.range N, w m :=
              Finset.sum_congr rfl fun m _ => Real.sq_sqrt (hw_nn m)
          _ ≤ ∑' m : ℕ, w m := hw_sum.summable.sum_le_tsum _ fun m _ => hw_nn m
          _ = 1 := hw_sum.tsum_eq
      have hr2 : ∑ m ∈ Finset.range N, (|(k : ℝ) - (m : ℝ)| * Real.sqrt (w m)) ^ 2 ≤ (k : ℝ) := by
        calc _ = ∑ m ∈ Finset.range N, ((m : ℝ) - (k : ℝ)) ^ 2 * w m :=
              Finset.sum_congr rfl fun m _ => by
                rw [mul_pow, sq_abs, Real.sq_sqrt (hw_nn m)]; ring
          _ ≤ ∑' m : ℕ, ((m : ℝ) - (k : ℝ)) ^ 2 * w m :=
              hvar.summable.sum_le_tsum _ fun m _ => mul_nonneg (sq_nonneg _) (hw_nn m)
          _ = (k : ℝ) := hvar.tsum_eq
      rw [hl] at h1
      exact h1.trans ((mul_le_mul hr1 hr2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        zero_le_one).trans_eq (one_mul _))
    have htend : Tendsto (fun N : ℕ =>
        ∑ m ∈ Finset.range N, |(k : ℝ) - (m : ℝ)| * w m) atTop
        (𝓝 (∑' m : ℕ, |(k : ℝ) - (m : ℝ)| * w m)) :=
      hnorm_sum.hasSum.tendsto_sum_nat
    have hlim_sq := le_of_tendsto (htend.pow 2) (Eventually.of_forall hsq_le)
    have hnn : 0 ≤ ∑' m : ℕ, |(k : ℝ) - (m : ℝ)| * w m :=
      tsum_nonneg fun m => mul_nonneg (abs_nonneg _) (hw_nn m)
    exact (Real.le_sqrt hnn (Nat.cast_nonneg k)).mpr hlim_sq
  exact hle_sum.trans (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))

end Chernoff

/-! ### Unbounded Trotter–Kato product formula -/

section TrotterKato

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `A` and `C` are self-adjoint with `D(C) ≤ D(A)`, then `A ∘ (C - i)⁻¹` is bounded
by the Closed Graph Theorem. -/
private def opCompResolventCLM {A C : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hC : IsSelfAdjoint C)
    (hdom : C.domain ≤ A.domain) : H →L[ℂ] H :=
  have him : (Complex.I : ℂ).im ≠ 0 := by simp
  let R := resolvent C hC Complex.I him
  let lin : H →ₗ[ℂ] H :=
    { toFun := fun y => A ⟨R y, hdom (resolvent_mem_domain C hC Complex.I him y)⟩
      map_add' := fun y₁ y₂ => by
        have h : (⟨R (y₁ + y₂), hdom (resolvent_mem_domain C hC Complex.I him (y₁ + y₂))⟩ :
            A.domain) =
            ⟨R y₁, hdom (resolvent_mem_domain C hC Complex.I him y₁)⟩ +
              ⟨R y₂, hdom (resolvent_mem_domain C hC Complex.I him y₂)⟩ :=
          Subtype.ext (map_add R y₁ y₂)
        rw [h]; exact A.toFun.map_add _ _
      map_smul' := fun c y => by
        have h : (⟨R (c • y), hdom (resolvent_mem_domain C hC Complex.I him (c • y))⟩ :
            A.domain) =
            c • ⟨R y, hdom (resolvent_mem_domain C hC Complex.I him y)⟩ :=
          Subtype.ext (map_smul R c y)
        rw [h, RingHom.id_apply]; exact A.toFun.map_smul _ _ }
  ContinuousLinearMap.ofSeqClosedGraph (g := lin) fun u x y hux huy => by
    have hRu : Tendsto (fun n => R (u n)) atTop (𝓝 (R x)) := (R.continuous.tendsto x).comp hux
    have hclosed : IsClosed (A.graph : Set (H × H)) := hA.isClosed
    have hmem : (R x, y) ∈ (A.graph : Set (H × H)) :=
      hclosed.mem_of_tendsto (hRu.prodMk_nhds huy) (Eventually.of_forall fun n =>
        mem_graph_iff_dom.mpr ⟨hdom (resolvent_mem_domain C hC Complex.I him (u n)), rfl⟩)
    obtain ⟨_, hz_val⟩ := mem_graph_iff_dom.mp hmem
    exact hz_val.symm

private lemma opCompResolventCLM_apply_shift {A C : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hC : IsSelfAdjoint C) (hdom : C.domain ≤ A.domain) (ψ : C.domain) :
    opCompResolventCLM hA hC hdom (C ψ - Complex.I • ψ.1) = A ⟨ψ.1, hdom ψ.2⟩ := by
  have him : (Complex.I : ℂ).im ≠ 0 := by simp
  have hR : resolvent C hC Complex.I him (C ψ - Complex.I • ψ.1) = ψ.1 := by
    have := resolvent_apply_shift C hC Complex.I him ψ
    rwa [shiftOp_apply] at this
  change A ⟨resolvent C hC Complex.I him (C ψ - Complex.I • ψ.1), _⟩ = A ⟨ψ.1, hdom ψ.2⟩
  congr 1; exact Subtype.ext hR

omit [CompleteSpace H] in
/-- Uniform convergence on a compact set for strongly continuous unitary operator differences. -/
private lemma compact_uniform_tendsto_unitary_diff
    (F : ℝ → ℝ → H →L[ℂ] H) (hF_norm : ∀ h s : ℝ, ‖F h s‖ ≤ 2)
    (hF_lim : ∀ y : H, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ h s : ℝ, |h| < δ → |s| < δ → ‖F h s y‖ < ε)
    {K : Set H} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h s : ℝ, |h| < δ → |s| < δ → ∀ y ∈ K, ‖F h s y‖ < ε := by
  by_cases hne : K.Nonempty
  · obtain ⟨T, _, hT_fin, hT_cov⟩ := hK.elim_finite_subcover_image
      (fun y _ => Metric.isOpen_ball (x := y) (ε := ε / 4))
      (fun y hy => Set.mem_biUnion hy (Metric.mem_ball_self (by positivity)))
    have hδ_each : ∀ y : H, ∃ δ : ℝ, 0 < δ ∧
        ∀ h s : ℝ, |h| < δ → |s| < δ → ‖F h s y‖ < ε / 2 :=
      fun y => hF_lim y (ε / 2) (half_pos hε)
    choose δf hδf_pos hδf_bd using hδ_each
    let Tf : Finset H := hT_fin.toFinset
    have hTf_ne : Tf.Nonempty := by
      obtain ⟨y0, hy0⟩ := hne
      obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (hT_cov hy0)
      exact ⟨z, hT_fin.mem_toFinset.mpr hz⟩
    let δ : ℝ := Tf.inf' hTf_ne δf
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hTf_ne).mpr fun z _ => hδf_pos z
    refine ⟨δ, hδ_pos, fun h s hh hs y hy => ?_⟩
    obtain ⟨z, hzT, hyz⟩ := Set.mem_iUnion₂.mp (hT_cov hy)
    have hzTf : z ∈ Tf := hT_fin.mem_toFinset.mpr hzT
    have hδ_le : δ ≤ δf z := Finset.inf'_le δf hzTf
    have h1 : ‖F h s z‖ < ε / 2 := hδf_bd z h s (lt_of_lt_of_le hh hδ_le) (lt_of_lt_of_le hs hδ_le)
    have h2 : ‖F h s (y - z)‖ ≤ 2 * ‖y - z‖ :=
      ((F h s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hF_norm h s) (norm_nonneg _))
    have hyz' : ‖y - z‖ < ε / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hyz
    have hsplit : F h s y = F h s (y - z) + F h s z := by rw [map_sub]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun _ _ _ _ y hy => by simp [hne] at hy⟩

/-- **Unbounded Trotter–Kato product formula**: if `A, B, C` are self-adjoint on a complex
Hilbert space `H` with `D(C) ≤ D(A) ⊓ D(B)` and `C = A + B` on `D(C)`, then for every
`t : ℝ` and `ψ : H`,
`(e^{-i (t/k) A} e^{-i (t/k) B})^k ψ → e^{-i t C} ψ` as `k → ∞`. -/
theorem trotter_kato {A B C : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hC : IsSelfAdjoint C)
    (hdomA : C.domain ≤ A.domain) (hdomB : C.domain ≤ B.domain)
    (hsum : ∀ ψ : C.domain, C ψ = A ⟨ψ.1, hdomA ψ.2⟩ + B ⟨ψ.1, hdomB ψ.2⟩)
    (t : ℝ) (ψ : H) :
    Tendsto (fun k : ℕ =>
      ((unitaryGroupOfSelfAdjoint A hA (t / ((k + 1 : ℕ) : ℝ))).comp
        (unitaryGroupOfSelfAdjoint B hB (t / ((k + 1 : ℕ) : ℝ)))) ^ (k + 1) <| ψ)
      atTop (𝓝 (unitaryGroupOfSelfAdjoint C hC t ψ)) := by
  let UA := unitaryGroupOfSelfAdjoint A hA
  let UB := unitaryGroupOfSelfAdjoint B hB
  let UC := unitaryGroupOfSelfAdjoint C hC
  let Kh (h : ℝ) : H →L[ℂ] H := (UA h).comp (UB h)
  have hKh_norm : ∀ h : ℝ, ‖Kh h‖ ≤ 1 := fun h =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      change ‖UA h (UB h x)‖ ≤ 1 * ‖x‖
      rw [UA.norm_map, UB.norm_map, one_mul]
  have hKh_pow_norm : ∀ (h : ℝ) (j : ℕ), ‖Kh h ^ j‖ ≤ 1 := fun h j => by
    induction j with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
    | succ j ih =>
      rw [pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by nlinarith [norm_nonneg (Kh h ^ j), hKh_norm h])
  by_cases ht0 : t = 0
  · subst ht0
    have hK0 : Kh 0 = 1 := by
      ext x; change UA 0 (UB 0 x) = x; simp [UA.map_zero, UB.map_zero]
    simp only [zero_div]
    have heq : (fun k : ℕ => (Kh 0 ^ (k + 1)) ψ) = fun _ => ψ := funext fun k => by
      rw [hK0, one_pow]; rfl
    rw [heq, UC.map_zero]; exact tendsto_const_nhds
  -- Step 1: prove convergence on `C.domain` using the Duhamel telescope + compactness.
  have h_on_dom : ∀ φ : C.domain,
      Tendsto (fun k : ℕ => (Kh (t / ((k + 1 : ℕ) : ℝ)) ^ (k + 1)) φ.1)
        atTop (𝓝 (UC t φ.1)) := by
    intro φ
    have htel : ∀ (h : ℝ) (k : ℕ) (φ : C.domain),
        (Kh h ^ k) φ.1 - UC ((k : ℝ) * h) φ.1 =
          ∑ j ∈ Finset.range k,
            (Kh h ^ j) ((Kh h - UC h) (UC (((k - 1 - j : ℕ) : ℝ) * h) φ.1)) := by
      intro h k
      induction k with
      | zero => intro φ; simp [UC.map_zero]
      | succ k ih =>
        intro φ
        cases k with
        | zero => simp [UC.map_zero]
        | succ m =>
          have hmem1 := (UnitaryGroup.map_mem_generator_domain UC h
            ⟨φ.1, (generator_unitaryGroupOfSelfAdjoint C hC).symm ▸ φ.2⟩).1
          let φ1 : C.domain := ⟨UC h φ.1,
            (SetLike.ext_iff.mp (congrArg LinearPMap.domain
              (generator_unitaryGroupOfSelfAdjoint C hC)) (UC h φ.1)).mp hmem1⟩
          have hrec : (Kh h ^ (m + 2)) φ.1 - UC (((m + 2 : ℕ) : ℝ) * h) φ.1 =
              ((Kh h ^ (m + 1)) φ1.1 - UC (((m + 1 : ℕ) : ℝ) * h) φ1.1) +
                (Kh h ^ (m + 1)) ((Kh h - UC h) φ.1) := by
            have hadd : UC (((m + 2 : ℕ) : ℝ) * h) φ.1 =
                UC (((m + 1 : ℕ) : ℝ) * h) φ1.1 := by
              change UC (((m + 2 : ℕ) : ℝ) * h) φ.1 = UC (((m + 1 : ℕ) : ℝ) * h) (UC h φ.1)
              rw [← UC.map_add_apply]; congr 1; push_cast; ring_nf
            rw [hadd, pow_succ, mul_apply_eq_comp, sub_apply]
            change (Kh h ^ (m + 1)) (Kh h φ.1) - UC (((m + 1 : ℕ) : ℝ) * h) (UC h φ.1) =
              ((Kh h ^ (m + 1)) (UC h φ.1) - UC (((m + 1 : ℕ) : ℝ) * h) (UC h φ.1)) +
                (Kh h ^ (m + 1)) (Kh h φ.1 - UC h φ.1)
            rw [map_sub]; abel
          rw [hrec, ih φ1, Finset.sum_range_succ (n := m + 1)]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjm : j < m + 1 := Finset.mem_range.mp hj
            congr 2
            change UC (((m + 1 - 1 - j : ℕ) : ℝ) * h) (UC h φ.1) =
              UC (((m + 2 - 1 - j : ℕ) : ℝ) * h) φ.1
            rw [← UC.map_add_apply]; congr 1
            have : m + 2 - 1 - j = (m + 1 - 1 - j) + 1 := by omega
            rw [this]; push_cast; ring_nf
          · simp [UC.map_zero]
    -- Apply `htel` with `k = m + 1`, `h = t / (m + 1)`.
    let AR : H →L[ℂ] H := opCompResolventCLM hA hC hdomA
    let BR : H →L[ℂ] H := opCompResolventCLM hB hC hdomB
    let w : H := C φ - Complex.I • φ.1
    let KA : Set H := (fun τ : ℝ => AR (UC τ w)) '' Set.uIcc 0 t
    let KB : Set H := (fun τ : ℝ => BR (UC τ w)) '' Set.uIcc 0 t
    have hKA_cmp : IsCompact KA :=
      isCompact_uIcc.image (AR.continuous.comp (UC.continuous_apply w))
    have hKB_cmp : IsCompact KB :=
      isCompact_uIcc.image (BR.continuous.comp (UC.continuous_apply w))
    let F1 (h s : ℝ) : H →L[ℂ] H := (UA h).comp (UB s) - UC s
    let F2 (h s : ℝ) : H →L[ℂ] H := UA s - UC s
    have hF1_norm : ∀ h s : ℝ, ‖F1 h s‖ ≤ 2 := fun h s =>
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => by
        change ‖UA h (UB s y) - UC s y‖ ≤ 2 * ‖y‖
        exact (norm_sub_le _ _).trans (by rw [UA.norm_map, UB.norm_map, UC.norm_map]; linarith)
    have hF2_norm : ∀ h s : ℝ, ‖F2 h s‖ ≤ 2 := fun h s =>
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => by
        change ‖UA s y - UC s y‖ ≤ 2 * ‖y‖
        exact (norm_sub_le _ _).trans (by rw [UA.norm_map, UC.norm_map]; linarith)
    have hF1_lim : ∀ y : H, ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ h s : ℝ, |h| < δ → |s| < δ → ‖F1 h s y‖ < ε := by
      intro y ε hε
      obtain ⟨δA, hδA, hA'⟩ := Metric.continuousAt_iff.mp (UA.continuous_apply y).continuousAt
        (ε / 3) (by positivity)
      obtain ⟨δB, hδB, hB'⟩ := Metric.continuousAt_iff.mp (UB.continuous_apply y).continuousAt
        (ε / 3) (by positivity)
      obtain ⟨δC, hδC, hC'⟩ := Metric.continuousAt_iff.mp (UC.continuous_apply y).continuousAt
        (ε / 3) (by positivity)
      refine ⟨min δA (min δB δC), lt_min hδA (lt_min hδB hδC), fun h s hh hs => ?_⟩
      change ‖UA h (UB s y) - UC s y‖ < ε
      have hsplit : UA h (UB s y) - UC s y =
          UA h (UB s y - y) + (UA h y - y) + (y - UC s y) := by rw [map_sub]; abel
      rw [hsplit]
      have h1 : ‖UA h (UB s y - y)‖ < ε / 3 := by
        rw [UA.norm_map]
        have hs_dist : dist s 0 < δB := by
          rw [Real.dist_eq, sub_zero]
          exact lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_left _ _))
        simpa [UB.map_zero, dist_eq_norm] using hB' hs_dist
      have h2 : ‖UA h y - y‖ < ε / 3 := by
        have hh_dist : dist h 0 < δA := by
          rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hh (min_le_left _ _)
        simpa [UA.map_zero, dist_eq_norm] using hA' hh_dist
      have h3 : ‖y - UC s y‖ < ε / 3 := by
        rw [norm_sub_rev]
        have hs_dist : dist s 0 < δC := by
          rw [Real.dist_eq, sub_zero]
          exact lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_right _ _))
        simpa [UC.map_zero, dist_eq_norm] using hC' hs_dist
      exact (norm_add_le _ _).trans_lt (add_lt_add ((norm_add_le _ _).trans_lt
        (add_lt_add h1 h2)) h3 |>.trans_eq (by ring))
    have hF2_lim : ∀ y : H, ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ h s : ℝ, |h| < δ → |s| < δ → ‖F2 h s y‖ < ε := by
      intro y ε hε
      obtain ⟨δA, hδA, hA'⟩ := Metric.continuousAt_iff.mp (UA.continuous_apply y).continuousAt
        (ε / 2) (half_pos hε)
      obtain ⟨δC, hδC, hC'⟩ := Metric.continuousAt_iff.mp (UC.continuous_apply y).continuousAt
        (ε / 2) (half_pos hε)
      refine ⟨min δA δC, lt_min hδA hδC, fun _ s _ hs => ?_⟩
      change ‖UA s y - UC s y‖ < ε
      have hsplit : UA s y - UC s y = (UA s y - y) + (y - UC s y) := by abel
      rw [hsplit]
      have h1 : ‖UA s y - y‖ < ε / 2 := by
        have h' := hA' (by rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hs (min_le_left _ _))
        simpa [UA.map_zero, dist_eq_norm] using h'
      have h2 : ‖y - UC s y‖ < ε / 2 := by
        rw [norm_sub_rev]
        have h' := hC' (by rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hs (min_le_right _ _))
        simpa [UC.map_zero, dist_eq_norm] using h'
      exact (norm_add_le _ _).trans_lt (by linarith)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε / (4 * |t|) := div_pos hε (by positivity)
    obtain ⟨δ1, hδ1, hbd1⟩ :=
      compact_uniform_tendsto_unitary_diff F1 hF1_norm hF1_lim hKB_cmp hε'
    obtain ⟨δ2, hδ2, hbd2⟩ :=
      compact_uniform_tendsto_unitary_diff F2 hF2_norm hF2_lim hKA_cmp hε'
    set δ := min δ1 δ2
    have hδ_pos : 0 < δ := lt_min hδ1 hδ2
    obtain ⟨N, hN⟩ := exists_nat_gt (|t| / δ)
    refine ⟨N, fun k hk => ?_⟩
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    set h : ℝ := t / n
    have hn_pos : 0 < n := by positivity
    have hh_lt : |h| < δ := by
      have hn_gt : |t| / δ < n := hN.trans (Nat.cast_lt.mpr (Nat.lt_succ_of_le hk))
      rw [show |h| = |t| / n by simp [h, abs_div, abs_of_pos hn_pos]]
      exact (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hδ_pos).mp hn_gt |> fun h' => by linarith)
    rw [dist_eq_norm]
    have hnh : n * h = t := mul_div_cancel₀ t hn_pos.ne'
    have htel_k := htel h (k + 1) φ
    rw [show ((k + 1 : ℕ) : ℝ) * h = t from hnh] at htel_k
    rw [htel_k]
    have hstep_bd : ∀ j ∈ Finset.range (k + 1),
        ‖(Kh h ^ j) ((Kh h - UC h) (UC (((k + 1 - 1 - j : ℕ) : ℝ) * h) φ.1))‖ ≤
          |h| * (ε / (2 * |t|)) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      set τ : ℝ := ((k + 1 - 1 - j : ℕ) : ℝ) * h
      have hnorm_j : ‖(Kh h ^ j) ((Kh h - UC h) (UC τ φ.1))‖ ≤ ‖(Kh h - UC h) (UC τ φ.1)‖ :=
        ((Kh h ^ j).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hKh_pow_norm h j))
      refine hnorm_j.trans ?_
      have hτ_mem : τ ∈ Set.uIcc 0 t := by
        have hfrac_nn : 0 ≤ ((k - j : ℕ) : ℝ) / n := by positivity
        have hfrac_le : ((k - j : ℕ) : ℝ) / n ≤ 1 := by
          rw [div_le_one hn_pos]; dsimp only [n]; exact Nat.cast_le.mpr (by omega)
        have hτ_eq : τ = (((k - j : ℕ) : ℝ) / n) * t := by
          dsimp only [τ, h]; simp only [Nat.add_sub_cancel]; ring
        rw [hτ_eq, Set.mem_uIcc]
        rcases le_or_gt 0 t with ht_nn | ht_neg
        · left; exact ⟨mul_nonneg hfrac_nn ht_nn, by nlinarith⟩
        · right; exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hfrac_nn ht_neg.le⟩
      have hmem_gen : UC τ φ.1 ∈ (UnitaryGroup.generator UC).domain :=
        (UnitaryGroup.map_mem_generator_domain UC τ
          ⟨φ.1, (generator_unitaryGroupOfSelfAdjoint C hC).symm ▸ φ.2⟩).1
      have hmem_C : UC τ φ.1 ∈ C.domain :=
        (SetLike.ext_iff.mp (congrArg LinearPMap.domain
          (generator_unitaryGroupOfSelfAdjoint C hC)) (UC τ φ.1)).mp hmem_gen
      let ψj : C.domain := ⟨UC τ φ.1, hmem_C⟩
      have hshift_eq : C ψj - Complex.I • ψj.1 = UC τ w := by
        have hval_g := (UnitaryGroup.map_mem_generator_domain UC τ
          ⟨φ.1, (generator_unitaryGroupOfSelfAdjoint C hC).symm ▸ φ.2⟩).2
        have hC_val : C ψj = UC τ (C φ) := by
          have h1 := linearPMap_apply_eq_of_eq (generator_unitaryGroupOfSelfAdjoint C hC)
            hmem_gen hmem_C
          have h2 := linearPMap_apply_eq_of_eq (generator_unitaryGroupOfSelfAdjoint C hC)
            ((generator_unitaryGroupOfSelfAdjoint C hC).symm ▸ φ.2) φ.2
          rw [← h1, hval_g, h2]
        change C ψj - Complex.I • UC τ φ.1 = UC τ (C φ - Complex.I • φ.1)
        rw [hC_val, map_sub, map_smul]
      have hAψj : A ⟨ψj.1, hdomA ψj.2⟩ ∈ KA := by
        refine ⟨τ, hτ_mem, ?_⟩
        dsimp only
        rw [← hshift_eq, opCompResolventCLM_apply_shift hA hC hdomA ψj]
      have hBψj : B ⟨ψj.1, hdomB ψj.2⟩ ∈ KB := by
        refine ⟨τ, hτ_mem, ?_⟩
        dsimp only
        rw [← hshift_eq, opCompResolventCLM_apply_shift hB hC hdomB ψj]
      -- Duhamel expansion of `(Kh h - UC h) ψj`.
      have hdu : (Kh h - UC h) ψj.1 =
          (-Complex.I) • ∫ s in (0 : ℝ)..h,
            (F1 h s (B ⟨ψj.1, hdomB ψj.2⟩) + F2 h s (A ⟨ψj.1, hdomA ψj.2⟩)) := by
        have hdA := unitaryGroupOfSelfAdjoint_sub_eq_integral A hA h ⟨ψj.1, hdomA ψj.2⟩
        have hdB := unitaryGroupOfSelfAdjoint_sub_eq_integral B hB h ⟨ψj.1, hdomB ψj.2⟩
        have hdC := unitaryGroupOfSelfAdjoint_sub_eq_integral C hC h ψj
        have hLHS : (Kh h - UC h) ψj.1 =
            UA h (UB h ψj.1 - ψj.1) + (UA h ψj.1 - ψj.1) - (UC h ψj.1 - ψj.1) := by
          change UA h (UB h ψj.1) - UC h ψj.1 = _
          rw [map_sub]; abel
        rw [hLHS, hdB, hdA, hdC, map_smul, hsum ψj,
          show UA h (∫ s in (0 : ℝ)..h, UB s (B ⟨ψj.1, hdomB ψj.2⟩)) =
            ∫ s in (0 : ℝ)..h, UA h (UB s (B ⟨ψj.1, hdomB ψj.2⟩)) from
            ((UA h).intervalIntegral_comp_comm
              ((UB.continuous_apply _).intervalIntegrable 0 h)).symm,
          ← smul_add, ← smul_sub,
          ← intervalIntegral.integral_add
            (f := fun s => UA h (UB s (B ⟨ψj.1, hdomB ψj.2⟩)))
            (g := fun s => UA s (A ⟨ψj.1, hdomA ψj.2⟩))
            (((UA h).continuous.comp (UB.continuous_apply _)).intervalIntegrable 0 h)
            ((UA.continuous_apply _).intervalIntegrable 0 h),
          ← intervalIntegral.integral_sub
            (f := fun s => UA h (UB s (B ⟨ψj.1, hdomB ψj.2⟩)) + UA s (A ⟨ψj.1, hdomA ψj.2⟩))
            (g := fun s => UC s (A ⟨ψj.1, hdomA ψj.2⟩ + B ⟨ψj.1, hdomB ψj.2⟩))
            ((((UA h).continuous.comp (UB.continuous_apply _)).add
              (UA.continuous_apply _)).intervalIntegrable 0 h)
            ((UC.continuous_apply _).intervalIntegrable 0 h)]
        congr 1; apply intervalIntegral.integral_congr; intro s _
        change UA h (UB s (B ⟨ψj.1, hdomB ψj.2⟩)) + UA s (A ⟨ψj.1, hdomA ψj.2⟩) -
            UC s (A ⟨ψj.1, hdomA ψj.2⟩ + B ⟨ψj.1, hdomB ψj.2⟩) =
          (UA h (UB s (B ⟨ψj.1, hdomB ψj.2⟩)) - UC s (B ⟨ψj.1, hdomB ψj.2⟩)) +
            (UA s (A ⟨ψj.1, hdomA ψj.2⟩) - UC s (A ⟨ψj.1, hdomA ψj.2⟩))
        rw [map_add]; abel
      rw [hdu, norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_abs_integral_norm
        (a := 0) (b := h) (μ := volume)).trans ?_
      have hconst : ∀ s ∈ Set.uIcc (0 : ℝ) h,
          ‖F1 h s (B ⟨ψj.1, hdomB ψj.2⟩) + F2 h s (A ⟨ψj.1, hdomA ψj.2⟩)‖ ≤ ε / (2 * |t|) := by
        intro s hs
        have hs_abs : |s| ≤ |h| := by
          rw [Set.mem_uIcc] at hs
          rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
          · rw [abs_of_nonneg hs1, abs_of_nonneg (hs1.trans hs2)]; exact hs2
          · rw [abs_of_nonpos hs2, abs_of_nonpos (hs1.trans hs2)]; linarith
        have h1 := hbd1 h s (lt_of_lt_of_le hh_lt (min_le_left _ _))
          (lt_of_le_of_lt hs_abs (lt_of_lt_of_le hh_lt (min_le_left _ _))) _ hBψj
        have h2 := hbd2 h s (lt_of_lt_of_le hh_lt (min_le_right _ _))
          (lt_of_le_of_lt hs_abs (lt_of_lt_of_le hh_lt (min_le_right _ _))) _ hAψj
        have hhalf : ε / (4 * |t|) + ε / (4 * |t|) = ε / (2 * |t|) := by ring
        exact (norm_add_le _ _).trans (by linarith [h1, h2, hhalf])
      have hint_norm : IntervalIntegrable
          (fun s => ‖F1 h s (B ⟨ψj.1, hdomB ψj.2⟩) + F2 h s (A ⟨ψj.1, hdomA ψj.2⟩)‖) volume 0 h :=
        (((((UA h).continuous.comp (UB.continuous_apply _)).sub (UC.continuous_apply _)).add
          ((UA.continuous_apply _).sub (UC.continuous_apply _))).norm).intervalIntegrable 0 h
      rcases le_or_gt 0 h with hh0 | hh0
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hh0 fun _ _ => norm_nonneg _)]
        calc ∫ s in (0 : ℝ)..h, ‖_‖
            ≤ ∫ _s in (0 : ℝ)..h, (ε / (2 * |t|)) :=
              intervalIntegral.integral_mono_on hh0 hint_norm intervalIntegrable_const
                fun s hs => hconst s (Set.mem_uIcc.mpr (Or.inl hs))
          _ = h * (ε / (2 * |t|)) := by simp; ring
          _ = |h| * (ε / (2 * |t|)) := by rw [abs_of_nonneg hh0]
      · rw [intervalIntegral.integral_symm h 0, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hh0.le fun _ _ => norm_nonneg _)]
        calc ∫ s in h..(0 : ℝ), ‖_‖
            ≤ ∫ _s in h..(0 : ℝ), (ε / (2 * |t|)) :=
              intervalIntegral.integral_mono_on hh0.le hint_norm.symm intervalIntegrable_const
                fun s hs => hconst s (Set.mem_uIcc.mpr (Or.inr hs))
          _ = (-h) * (ε / (2 * |t|)) := by simp; ring
          _ = |h| * (ε / (2 * |t|)) := by rw [abs_of_neg hh0]
    have hsum_bd := (norm_sum_le (Finset.range (k + 1)) _).trans (Finset.sum_le_sum hstep_bd)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_bd
    have heq_ε : n * (|h| * (ε / (2 * |t|))) = ε / 2 := by
      have habs : n * |h| = |t| := by
        simp [h, abs_div, abs_of_pos hn_pos, mul_div_cancel₀ _ hn_pos.ne']
      calc n * (|h| * (ε / (2 * |t|))) = (n * |h|) * (ε / (2 * |t|)) := by ring
        _ = |t| * (ε / (2 * |t|)) := by rw [habs]
        _ = ε / 2 := by field_simp [abs_ne_zero.mpr ht0]
    linarith [hsum_bd, heq_ε]
  -- Wait: upgrade `≤ ε` to `< ε` cleanly by passing `ε / 2` to `h_on_dom`, then extend by density.
  have h_on_dom' : ∀ φ : C.domain,
      Tendsto (fun k : ℕ => (Kh (t / ((k + 1 : ℕ) : ℝ)) ^ (k + 1)) φ.1)
        atTop (𝓝 (UC t φ.1)) := h_on_dom
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, hxdist, hxdom⟩ := Metric.dense_iff.mp hC.dense_domain ψ (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h_on_dom' ⟨x, hxdom⟩) (ε / 3) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm]
  set T := Kh (t / ((k + 1 : ℕ) : ℝ)) ^ (k + 1)
  have hsplit : T ψ - UC t ψ = T (ψ - x) + (T x - UC t x) + UC t (x - ψ) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  have h1 : ‖T (ψ - x)‖ < ε / 3 := by
    have := (T.le_opNorm (ψ - x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hKh_pow_norm _ _))
    exact this.trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hxdist)
  have h2 : ‖T x - UC t x‖ < ε / 3 := by
    dsimp only [T]; simpa [dist_eq_norm] using hN k hk
  have h3 : ‖UC t (x - ψ)‖ < ε / 3 := by
    rw [UC.norm_map]; simpa [dist_eq_norm] using hxdist
  exact (norm_add_le _ _).trans_lt (by linarith [norm_add_le (T (ψ - x)) (T x - UC t x)])

/-- **Trotter–Kato product formula for the 3D hydrogen atom** `H_Z = -Δ - Z / ‖x‖`. -/
theorem trotter_kato_hydrogen (Z : ℝ) (t : ℝ) (ψ : L2 (Rn 3)) :
    Tendsto (fun k : ℕ =>
      ((unitaryGroupOfSelfAdjoint (freeLaplacian 3) (freeLaplacian_isSelfAdjoint 3)
          (t / ((k + 1 : ℕ) : ℝ))).comp
        (unitaryGroupOfSelfAdjoint (coulombOp Z) (coulombOp_isSelfAdjoint Z)
          (t / ((k + 1 : ℕ) : ℝ)))) ^ (k + 1) <| ψ)
      atTop (𝓝 (unitaryGroupOfSelfAdjoint (hydrogenHamiltonian Z)
        (hydrogen_selfAdjoint Z) t ψ)) :=
  trotter_kato (freeLaplacian_isSelfAdjoint 3) (coulombOp_isSelfAdjoint Z)
    (hydrogen_selfAdjoint Z) le_rfl (freeLaplacian_le_coulomb_domain Z)
    (fun φ => addOp_apply (freeLaplacian 3) (coulombOp Z) (freeLaplacian_le_coulomb_domain Z) φ)
    t ψ

end TrotterKato

/-! ### Gaussian heat semigroup `e^{t Δ}` and exact heat kernel -/

section HeatSemigroup

/-- Gaussian heat kernel `K_t(x) = (4 π t)^{-n/2} exp(-‖x‖² / (4 t))` for `t > 0`. -/
def heatKernel (n : ℕ) (t : ℝ) (x : Rn n) : ℝ :=
  (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / (4 * t))

theorem heatKernel_pos (n : ℕ) {t : ℝ} (ht : 0 < t) (x : Rn n) :
    0 < heatKernel n t x := by
  unfold heatKernel; positivity

theorem heatKernel_le_peak (n : ℕ) {t : ℝ} (ht : 0 < t) (x : Rn n) :
    heatKernel n t x ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by
  unfold heatKernel
  have h1 : Real.exp (-(‖x‖ ^ 2) / (4 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  exact mul_le_of_le_one_right (by positivity) h1

/-- Exact unit mass `∫ K_t(x) dx = 1` for every `t > 0`. -/
theorem heatKernel_integral_eq_one (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : Rn n, heatKernel n t x = 1 := by
  unfold heatKernel
  rw [integral_const_mul]
  have hg := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := Rn n) (b := ((1 / (4 * t) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 (0 : Rn n)
  rw [finrank_euclideanSpace_fin] at hg
  have hval : ∫ x : Rn n, Real.exp (-(‖x‖ ^ 2) / (4 * t)) = (4 * Real.pi * t) ^ ((n : ℝ) / 2) := by
    have hc : (∫ x : Rn n, ((Real.exp (-(‖x‖ ^ 2) / (4 * t)) : ℝ) : ℂ)) =
        (((4 * Real.pi * t) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      have heq : (fun x : Rn n => ((Real.exp (-(‖x‖ ^ 2) / (4 * t)) : ℝ) : ℂ)) =
          fun v : Rn n => Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
            0 * ((⟪(0 : Rn n), v⟫_ℝ : ℝ) : ℂ)) := by
        funext x; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [heq, hg]
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_div, Complex.exp_zero, mul_one,
        show (Real.pi : ℂ) / ((1 / (4 * t) : ℝ) : ℂ) = ((4 * Real.pi * t : ℝ) : ℂ) by
          push_cast; field_simp [ht.ne']]
      rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi * t)]
    have hre := congrArg Complex.re hc
    have hcomm : (∫ x : Rn n, ((Real.exp (-(‖x‖ ^ 2) / (4 * t)) : ℝ) : ℂ)).re =
        ∫ x : Rn n, Real.exp (-(‖x‖ ^ 2) / (4 * t)) := by
      have hint : Integrable (fun x : Rn n =>
          ((Real.exp (-(‖x‖ ^ 2) / (4 * t)) : ℝ) : ℂ)) volume := by
        have hgc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
          (V := Rn n) (b := ((1 / (4 * t) : ℝ) : ℂ))
          (by rw [Complex.ofReal_re]; positivity) 0 (0 : Rn n)
        refine hgc.congr (Eventually.of_forall fun x => ?_)
        dsimp only; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have := (Complex.reCLM.integral_comp_comm hint).symm
      rw [show (∫ x : Rn n, ((Real.exp (-(‖x‖ ^ 2) / (4 * t)) : ℝ) : ℂ)).re =
        ∫ x : Rn n, ((Real.exp (-(‖x‖ ^ 2) / (4 * t)) : ℝ) : ℂ).re from this]
      simp only [Complex.ofReal_re]
    rw [hcomm, Complex.ofReal_re] at hre
    exact hre
  rw [hval, ← Real.rpow_add (by positivity : 0 < 4 * Real.pi * t),
    show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero]

/-- Bounded Fourier-side Gaussian multiplier `ξ ↦ e^{-max(t, 0) ‖ξ‖²}` on `L²(ℝⁿ)`. -/
def mulExpCLM (n : ℕ) (t : ℝ) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  let m : Rn n → ℂ := fun ξ => ((Real.exp (-max t 0 * ‖ξ‖ ^ 2) : ℝ) : ℂ)
  have hm_m : AEStronglyMeasurable m volume :=
    (Complex.measurable_ofReal.comp
      (Real.measurable_exp.comp
        (measurable_const.mul (continuous_norm.pow 2).measurable))).aestronglyMeasurable
  have hm_le : ∀ ξ : Rn n, ‖m ξ‖ ≤ 1 := fun ξ => by
    dsimp only [m]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right t 0)) (sq_nonneg _))
  have hmem : ∀ f : L2 (Rn n), MemLp (fun ξ => m ξ * f ξ) 2 volume := fun f =>
    (Lp.memLp f).mono (hm_m.mul (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun ξ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hm_le ξ))
  let lin : L2 (Rn n) →ₗ[ℂ] L2 (Rn n) :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => L2_ext_ae (by
        filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with ξ h1 h2 h3 h4 h5
        rw [h1, h3, Pi.add_apply, h2, Pi.add_apply, h4, h5, mul_add])
      map_smul' := fun c f => L2_ext_ae (by
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((hmem f).toLp _), (hmem f).coeFn_toLp] with ξ h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, Pi.smul_apply, h4,
          smul_eq_mul, smul_eq_mul]; ring) }
  lin.mkContinuous 1 fun f => by
    rw [one_mul]
    change ‖(hmem f).toLp _‖ ≤ ‖f‖
    have hsq : ‖(hmem f).toLp _‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
      apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num))
        ((Lp.memLp f).integrable_norm_pow (by norm_num))
      filter_upwards [(hmem f).coeFn_toLp] with ξ hξ
      rw [hξ, norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg (m ξ), hm_le ξ])
    have hnn_f : 0 ≤ ‖(hmem f).toLp _‖ := norm_nonneg _
    nlinarith [hnn_f, norm_nonneg f, hsq]

/-- Heat semigroup `e^{t Δ}` on `L²(ℝⁿ)` defined as the Fourier multiplier `e^{-t ‖ξ‖²}`
for `t ≥ 0`. -/
def heatSemigroup (n : ℕ) (t : ℝ) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  (physFourier (Rn n)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((mulExpCLM n t).comp (physFourier (Rn n)).toLinearIsometry.toContinuousLinearMap)

theorem physFourier_heatSemigroup (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ψ : L2 (Rn n)) :
    (physFourier (Rn n) (heatSemigroup n t ψ) : Rn n → ℂ) =ᵐ[volume]
      fun ξ => ((Real.exp (-t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * physFourier (Rn n) ψ ξ := by
  have heq : physFourier (Rn n) (heatSemigroup n t ψ) =
      mulExpCLM n t (physFourier (Rn n) ψ) := by
    unfold heatSemigroup
    exact (physFourier (Rn n)).apply_symm_apply _
  rw [heq]
  unfold mulExpCLM
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hmem : MemLp (fun ξ : Rn n =>
      ((Real.exp (-max t 0 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * physFourier (Rn n) ψ ξ) 2 volume :=
    (Lp.memLp (physFourier (Rn n) ψ)).mono
      ((Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp
          (measurable_const.mul (continuous_norm.pow 2).measurable))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (physFourier (Rn n) ψ)))
      (Eventually.of_forall fun ξ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right t 0)) (sq_nonneg _))))
  filter_upwards [hmem.coeFn_toLp] with ξ hξ
  rw [hξ, max_eq_left ht]

theorem heatSemigroup_zero (n : ℕ) : heatSemigroup n 0 = 1 :=
  ContinuousLinearMap.ext fun ψ => (physFourier (Rn n)).injective <| L2_ext_ae (by
    filter_upwards [physFourier_heatSemigroup n le_rfl ψ] with ξ hξ
    rw [hξ]; simp)

theorem heatSemigroup_add (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heatSemigroup n (s + t) = (heatSemigroup n s).comp (heatSemigroup n t) :=
  ContinuousLinearMap.ext fun ψ => (physFourier (Rn n)).injective <| L2_ext_ae (by
    filter_upwards [physFourier_heatSemigroup n (add_nonneg hs ht) ψ,
      physFourier_heatSemigroup n hs (heatSemigroup n t ψ),
      physFourier_heatSemigroup n ht ψ] with ξ h1 h2 h3
    rw [h1, ContinuousLinearMap.comp_apply, h2, h3, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 2; ring_nf)

theorem heatSemigroup_selfAdjoint (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousLinearMap.adjoint (heatSemigroup n t) = heatSemigroup n t :=
  ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => by
    rw [ContinuousLinearMap.adjoint_inner_right,
      ← (physFourier (Rn n)).inner_map_map (heatSemigroup n t φ) ψ,
      ← (physFourier (Rn n)).inner_map_map φ (heatSemigroup n t ψ),
      L2_inner_eq_integral_mul, L2_inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [physFourier_heatSemigroup n ht φ,
      physFourier_heatSemigroup n ht ψ] with ξ hφ hψ
    rw [hφ, hψ, star_mul, Complex.star_def, Complex.conj_ofReal]; ring

theorem norm_heatSemigroup_le_one (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖heatSemigroup n t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
    rw [one_mul, ← (physFourier (Rn n)).norm_map (heatSemigroup n t ψ),
      ← (physFourier (Rn n)).norm_map ψ]
    have hsq : ‖physFourier (Rn n) (heatSemigroup n t ψ)‖ ^ 2 ≤
        ‖physFourier (Rn n) ψ‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
      apply integral_mono_ae
        ((Lp.memLp _).integrable_norm_pow (by norm_num))
        ((Lp.memLp _).integrable_norm_pow (by norm_num))
      filter_upwards [physFourier_heatSemigroup n ht ψ] with ξ hξ
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      have hle : Real.exp (-t * ‖ξ‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))
      exact mul_le_of_le_one_left (sq_nonneg _)
        (by nlinarith [(Real.exp_pos (-t * ‖ξ‖ ^ 2)).le])
    nlinarith [norm_nonneg (physFourier (Rn n) (heatSemigroup n t ψ)),
      norm_nonneg (physFourier (Rn n) ψ)]

theorem heatSemigroup_strong_cont_zero (n : ℕ) (ψ : L2 (Rn n)) :
    Tendsto (fun t : ℝ => heatSemigroup n t ψ) (𝓝[≥] 0) (𝓝 ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t : ℝ => ‖heatSemigroup n t ψ - ψ‖ ^ 2) (𝓝[≥] 0) (𝓝 0) := by
    have heq : ∀ᶠ t : ℝ in 𝓝[≥] 0, ‖heatSemigroup n t ψ - ψ‖ ^ 2 =
        ∫ ξ : Rn n, (Real.exp (-t * ‖ξ‖ ^ 2) - 1) ^ 2 * ‖physFourier (Rn n) ψ ξ‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← (physFourier (Rn n)).norm_map, map_sub, L2_norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (physFourier (Rn n) (heatSemigroup n t ψ))
        (physFourier (Rn n) ψ), physFourier_heatSemigroup n ht ψ] with ξ h1 h2
      rw [h1, Pi.sub_apply, h2,
        show ((Real.exp (-t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * physFourier (Rn n) ψ ξ -
            physFourier (Rn n) ψ ξ =
          ((Real.exp (-t * ‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) * physFourier (Rn n) ψ ξ by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    refine ((tendsto_integral_filter_of_dominated_convergence
      (fun ξ : Rn n => ‖physFourier (Rn n) ψ ξ‖ ^ 2) ?_ ?_
      ((Lp.memLp (physFourier (Rn n) ψ)).integrable_norm_pow (by norm_num)) ?_).congr'
      (heq.mono fun _ h => h.symm)).trans_eq (by rw [integral_zero])
    · refine Eventually.of_forall fun t =>
        (((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).sub
          continuous_const).pow 2).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable _).norm.pow 2)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun ξ => ?_
      have h0 : 0 < Real.exp (-t * ‖ξ‖ ^ 2) := Real.exp_pos _
      have h1 : Real.exp (-t * ‖ξ‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    · refine Eventually.of_forall fun ξ => ?_
      have hcont : Continuous (fun t : ℝ =>
          (Real.exp (-t * ‖ξ‖ ^ 2) - 1) ^ 2 * ‖physFourier (Rn n) ψ ξ‖ ^ 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t => Real.sqrt_sq (norm_nonneg _)

/-- Exact Gaussian convolution representation of the heat semigroup for `f ∈ L²(ℝⁿ) ∩ L¹(ℝⁿ)`
and `t > 0`. -/
theorem heatSemigroup_convolution (n : ℕ) {t : ℝ} (ht : 0 < t)
    (f : L2 (Rn n)) (hf1 : Integrable (f : Rn n → ℂ) volume) :
    (heatSemigroup n t f : Rn n → ℂ) =ᵐ[volume]
      fun x => ∫ y : Rn n, (heatKernel n t (x - y) : ℂ) * f y := by
  have hmem_F : Integrable (fun ξ : Rn n =>
      ((Real.exp (-t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * physFourier (Rn n) f ξ) volume := by
    have h1 : Integrable (fun ξ : Rn n => Real.exp (-t * ‖ξ‖ ^ 2)) volume := by
      have hgc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := Rn n) (b := (t : ℂ)) (by simp [ht]) 0 (0 : Rn n)
      refine hgc.norm.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [Complex.norm_exp]; congr 1
      rw [zero_mul, add_zero, show -(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-t * ‖ξ‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    obtain ⟨C, hC⟩ := show ∃ C : ℝ, ∀ ξ : Rn n, ‖physFourierFun f ξ‖ ≤ C from
      ⟨(2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖, fun ξ => by
        unfold physFourierFun; rw [finrank_euclideanSpace_fin, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
          (by positivity)
        exact integral_mono (hf1.norm.congr (Eventually.of_forall fun y => by
            simp [Complex.norm_exp]))
          hf1.norm (fun y => by simp [Complex.norm_exp])⟩
    refine (h1.const_mul C).mono'
      ((Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp
          (measurable_const.mul (continuous_norm.pow 2).measurable))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [physFourier_coeFn_of_integrable f hf1] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC ξ) (Real.exp_pos _).le
  have hinv_ae : (heatSemigroup n t f : Rn n → ℂ) =ᵐ[volume]
      fun x => (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : Rn n, Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
          (((Real.exp (-t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * physFourier (Rn n) f ξ) := by
    have hback : heatSemigroup n t f =
        physFourierInv (Rn n) (physFourier (Rn n) (heatSemigroup n t f)) := by
      simp [physFourierInv]
    rw [hback]
    have hF_int : Integrable (physFourier (Rn n) (heatSemigroup n t f) : Rn n → ℂ) volume :=
      hmem_F.congr (physFourier_heatSemigroup n ht.le f).symm
    filter_upwards [physFourierInv_coeFn_of_integrable _ hF_int] with x hx
    rw [hx]
    unfold physFourierInvFun; rw [finrank_euclideanSpace_fin]
    congr 1; apply integral_congr_ae
    filter_upwards [physFourier_heatSemigroup n ht.le f] with ξ hξ
    rw [hξ]
  filter_upwards [hinv_ae] with x hx
  rw [hx]
  have hprod_int : Integrable (fun p : Rn n × Rn n =>
      Complex.exp (-(t : ℂ) * ((‖p.1‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((⟪x - p.2, p.1⟫_ℝ : ℝ) : ℂ)) * f p.2) (volume.prod volume) := by
    have h1 : Integrable (fun ξ : Rn n => Real.exp (-t * ‖ξ‖ ^ 2)) volume := by
      have hgc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := Rn n) (b := (t : ℂ)) (by simp [ht]) 0 (0 : Rn n)
      refine hgc.norm.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [Complex.norm_exp]; congr 1
      rw [zero_mul, add_zero, show -(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-t * ‖ξ‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    refine (h1.mul_prod hf1.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((by fun_prop : Continuous _).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
    · rw [norm_mul, Complex.norm_exp]
      have hre : (-(t : ℂ) * ((‖p.1‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((⟪x - p.2, p.1⟫_ℝ : ℝ) : ℂ)).re = -t * ‖p.1‖ ^ 2 := by
        rw [show -(t : ℂ) * ((‖p.1‖ ^ 2 : ℝ) : ℂ) = ((-t * ‖p.1‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
          add_zero]
      rw [hre]
  have hsub1 : (∫ ξ : Rn n, Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
        (((Real.exp (-t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * physFourier (Rn n) f ξ)) =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : Rn n, ∫ y : Rn n,
          Complex.exp (-(t : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((⟪x - y, ξ⟫_ℝ : ℝ) : ℂ)) * f y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [physFourier_coeFn_of_integrable f hf1] with ξ hξ
    rw [hξ]; unfold physFourierFun; rw [finrank_euclideanSpace_fin]
    rw [show Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
          (((Real.exp (-t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
              ∫ y : Rn n, Complex.exp (-Complex.I * ((⟪y, ξ⟫_ℝ : ℝ) : ℂ)) * f y)) =
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          ((Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) *
            ((Real.exp (-t * ‖ξ‖ ^ 2) : ℝ) : ℂ)) *
            ∫ y : Rn n, Complex.exp (-Complex.I * ((⟪y, ξ⟫_ℝ : ℝ) : ℂ)) * f y) by ring,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; rw [inner_sub_left]; push_cast; ring
  rw [hsub1, ← mul_assoc,
    show (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]
      congr 2; ring,
    integral_integral_swap hprod_int, ← integral_const_mul]
  congr 1; funext y
  rw [integral_mul_const, ← mul_assoc]
  congr 1
  have hgp := gaussian_propagator_integral n (ε := t) (t := 0) ht x y
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hgp
  rw [hgp]
  unfold heatKernel
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  have hpref : (((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      ((t : ℂ) ^ (-(n : ℂ) / 2)) = (((4 * Real.pi * t) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (-(n : ℂ) / 2) = ((-(n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ht.le (-(n : ℝ) / 2), ← Complex.ofReal_mul,
      ← Real.mul_rpow (by positivity) ht.le]
  rw [hpref]
  congr 2; push_cast; ring

/-- **Ultracontractive `L¹ → L^∞` decay of the Gaussian heat kernel** for `t > 0`. -/
theorem heatSemigroup_ultracontractive (n : ℕ) {t : ℝ} (ht : 0 < t)
    {f : Rn n → ℂ} (hf1 : Integrable f volume) (x : Rn n) :
    ‖∫ y : Rn n, (heatKernel n t (x - y) : ℂ) * f y‖ ≤
      (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖ := by
  calc ‖∫ y : Rn n, (heatKernel n t (x - y) : ℂ) * f y‖
      ≤ ∫ y : Rn n, ‖(heatKernel n t (x - y) : ℂ) * f y‖ := norm_integral_le_integral_norm _
    _ = ∫ y : Rn n, heatKernel n t (x - y) * ‖f y‖ :=
        integral_congr_ae (Eventually.of_forall fun y => by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatKernel_pos n ht _).le])
    _ ≤ ∫ y : Rn n, (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ‖f y‖ := by
        refine integral_mono ?_ (hf1.norm.const_mul _)
          (fun y => mul_le_mul_of_nonneg_right (heatKernel_le_peak n ht _) (norm_nonneg _))
        refine (hf1.norm.const_mul ((4 * Real.pi * t) ^ (-(n : ℝ) / 2))).mono'
          ((measurable_const.mul (Real.measurable_exp.comp
            (((continuous_const.sub continuous_id).norm.pow 2).measurable.neg.div_const _)))
            |>.aestronglyMeasurable.mul hf1.norm.aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos n ht _).le (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right (heatKernel_le_peak n ht _) (norm_nonneg _))
    _ = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖ := integral_const_mul _ _

end HeatSemigroup

/-! ### Lecture 9 capstone -/

/-- **Trotter–Kato product formula and Gaussian heat kernel**
(Lecture 9 capstone, `thm:q2-trotter-heat-kernel`). -/
theorem thm_trotter_heat_kernel :
    (∀ (Z : ℝ) (t : ℝ) (ψ : L2 (Rn 3)),
      Tendsto (fun k : ℕ =>
        ((unitaryGroupOfSelfAdjoint (freeLaplacian 3) (freeLaplacian_isSelfAdjoint 3)
            (t / ((k + 1 : ℕ) : ℝ))).comp
          (unitaryGroupOfSelfAdjoint (coulombOp Z) (coulombOp_isSelfAdjoint Z)
            (t / ((k + 1 : ℕ) : ℝ)))) ^ (k + 1) <| ψ)
        atTop (𝓝 (unitaryGroupOfSelfAdjoint (hydrogenHamiltonian Z)
          (hydrogen_selfAdjoint Z) t ψ))) ∧
    (∀ (n : ℕ) (s t : ℝ), 0 ≤ s → 0 ≤ t →
      heatSemigroup n (s + t) = (heatSemigroup n s).comp (heatSemigroup n t) ∧
      ContinuousLinearMap.adjoint (heatSemigroup n t) = heatSemigroup n t ∧
      ‖heatSemigroup n t‖ ≤ 1) ∧
    (∀ (n : ℕ) {t : ℝ}, 0 < t →
      (∀ x : Rn n, 0 < heatKernel n t x) ∧
      (∫ x : Rn n, heatKernel n t x = 1) ∧
      (∀ (f : L2 (Rn n)), Integrable (f : Rn n → ℂ) volume →
        (heatSemigroup n t f : Rn n → ℂ) =ᵐ[volume]
          fun x => ∫ y : Rn n, (heatKernel n t (x - y) : ℂ) * f y) ∧
      (∀ (f : Rn n → ℂ), Integrable f volume → ∀ x : Rn n,
        ‖∫ y : Rn n, (heatKernel n t (x - y) : ℂ) * f y‖ ≤
          (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ∫ y : Rn n, ‖f y‖)) :=
  ⟨trotter_kato_hydrogen,
   fun n _ _ hs ht => ⟨heatSemigroup_add n hs ht, heatSemigroup_selfAdjoint n ht,
     norm_heatSemigroup_le_one n ht⟩,
   fun n _ ht => ⟨heatKernel_pos n ht, heatKernel_integral_eq_one n ht,
     heatSemigroup_convolution n ht, fun _ hf1 x => heatSemigroup_ultracontractive n ht hf1 x⟩⟩

end BotgeQuantum2Lean.Dynamics
