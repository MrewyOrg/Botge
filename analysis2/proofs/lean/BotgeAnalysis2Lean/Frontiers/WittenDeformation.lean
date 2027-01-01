/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.PeriodicForms

/-!
# Witten Deformation, Betti Invariance, and Critical-Point Localization (Part V, Frontier 5.3a)

For any smooth `ℤⁿ`-periodic potential `f : SmoothPeriodic n` and deformation parameter `s : ℝ`:

* `wittenD f s k ω := e^{-sf} d(e^{sf} ω) = dω + s df ∧ ω` and
  `wittenCodiff f s k ω := e^{sf} d*(e^{-sf} ω) = d*ω + s ι_{∇f} ω`.
* `wittenDeRhamEquiv` and `finrank_wittenDeRham`: exact **Betti invariance**
  `H^k(d_{sf}) ≃ₗ[ℝ] H^k(d)` and `dim H^k(d_{sf}) = n.choose k`.
* `witten_bochner_identity`: exact integrated flat **Witten–Bochner identity** for all degrees `k`:
  `‖d_{sf} ω‖² + ‖d*_{sf} ω‖² = ‖dω‖² + ‖d*ω‖² + s² ∫ |∇f|² |ω|² + s ∫ ⟨H_f ω, ω⟩`.
* `witten_ims_localization`: exact IMS cutoff energy formula
  `‖d_{sf}(χ ω)‖² + ‖d*_{sf}(χ ω)‖² = ⟨d_{sf} ω, d_{sf}(χ² ω)⟩ + ⟨d*_{sf} ω, d*_{sf}(χ² ω)⟩`
  `+ ∫ |∇χ|² |ω|²`.
* `witten_critical_localization`: true **`O(s^{-2})` critical-point localization** on
  `{x | δ ≤ |∇f(x)|}` for any smooth cutoff `χ` supported there and any Witten-harmonic form `ω`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved

namespace BotgeAnalysis2Lean.Frontiers

/-- Local `CommRing` instance on `SmoothPeriodic n` reusing existing operations. -/
local instance spCommRingWD (n : ℕ) : CommRing (SmoothPeriodic n) :=
  { (inferInstance : AddCommGroup (SmoothPeriodic n)),
    (inferInstance : Mul (SmoothPeriodic n)),
    (inferInstance : One (SmoothPeriodic n)) with
    mul_assoc := fun a b c => sp_ext fun x => mul_assoc (a x) (b x) (c x)
    one_mul := fun a => sp_ext fun x => one_mul (a x)
    mul_one := fun a => sp_ext fun x => mul_one (a x)
    left_distrib := fun a b c => sp_ext fun x => mul_add (a x) (b x) (c x)
    right_distrib := fun a b c => sp_ext fun x => add_mul (a x) (b x) (c x)
    zero_mul := fun a => sp_ext fun x => zero_mul (a x)
    mul_zero := fun a => sp_ext fun x => mul_zero (a x)
    mul_comm := fun a b => sp_ext fun x => mul_comm (a x) (b x) }

/-- The zero-order Witten Hessian operator `∑_{j,l} (∂_j ∂_l f) [dx_j ∧, ι_{∂_l}]` on `SPForm n k`
(realizing `2 ∑_{j,l} (∂_j ∂_l f) dx_j ∧ ι_{∂_l} - (∑_j ∂_j² f)` in the flat Bochner identity). -/
def wittenHessOp {n k : ℕ} (f : SmoothPeriodic n) (ω : SPForm n k) : SPForm n k :=
  (match k with
    | 0 => 0
    | _ + 1 => (2 : ℝ) • fun I =>
        ∑ j : Fin n, ∑ l : Fin n,
          SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n l f) *
            spCoordWedge j (spCoordContract l ω) I) -
  spMulForm (∑ j : Fin n, SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n j f)) ω

/-- Exact cross-term identity (for ALL degrees `k`):
`2 (⟪dω, df ∧ ω⟫ + ⟪d*ω, ι_{∇f} ω⟫) = ⟪ω, H_f ω⟫`. -/
theorem witten_cross_term_eq_hess {n : ℕ} (f : SmoothPeriodic n) :
    ∀ {k : ℕ} (ω : SPForm n k),
      2 * (spFormInner (spD n k ω) (spWedgeGrad f ω) +
        (match k with | 0 => 0 | _ + 1 => spFormInner (spCodiff n _ ω) (spContractGrad f ω))) =
      spFormInner ω (wittenHessOp f ω) := by
  intro k ω
  cases k with
  | zero =>
    simp only [add_zero, wittenHessOp, zero_sub]
    have hL : spFormInner (spD n 0 ω) (spWedgeGrad f ω) =
        ∑ I : FormIdx n 0, ∑ j : Fin n,
          spIntegral (SmoothPeriodic.partialDeriv n j f *
            (ω I * SmoothPeriodic.partialDeriv n j (ω I))) := by
      have hpt : (∑ J : FormIdx n 1, spD n 0 ω J * spWedgeGrad f ω J) =
          ∑ j : Fin n, SmoothPeriodic.partialDeriv n j f *
            ∑ I : FormIdx n 0, ω I * SmoothPeriodic.partialDeriv n j (ω I) := by
        have h1 : ∀ J, spD n 0 ω J * spWedgeGrad f ω J =
            ∑ l : Fin n, SmoothPeriodic.partialDeriv n l f *
              (spCoordWedge l ω J * spD n 0 ω J) := fun J => by
          rw [mul_comm]; simp only [spWedgeGrad, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum]
        have := spCoordWedge_pt_adjoint l ω (spD n 0 ω)
        rw [this]; congr 1
        refine Finset.sum_congr rfl fun I _ => ?_
        congr 1
        change spCoordContract l (fun J => spD n 0 ω J) I = SmoothPeriodic.partialDeriv n l (ω I)
        rw [show (fun J => spD n 0 ω J) = fun J => ∑ j : Fin n,
            spCoordWedge j (fun K => SmoothPeriodic.partialDeriv n j (ω K)) J from
          funext fun J => spD_eq_sum_coord ω J]
        have hlin : spCoordContract l (fun J => ∑ j : Fin n,
            spCoordWedge j (fun K => SmoothPeriodic.partialDeriv n j (ω K)) J) I =
            ∑ j : Fin n, spCoordContract l
              (spCoordWedge j (fun K => SmoothPeriodic.partialDeriv n j (ω K))) I := by
          simp only [spCoordContract]
          by_cases hl : l ∉ I.val
          · rw [dite_eq_left hl, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_left hl]
          · simp [hl]
        rw [hlin, Finset.sum_eq_single l]
        · rw [spCoord_anticomm_zero l l, ite_eq_left rfl]
        · intro j _ hjl; rw [spCoord_anticomm_zero j l, ite_eq_right hjl]; rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      have := congrArg spIntegral hpt
      simp only [spIntegral_sum, spFormInner] at this ⊢
      rw [this]
      simp_rw [Finset.mul_sum, spIntegral_sum]
      exact Finset.sum_comm
    rw [hL]
    have hsum : 2 * ∑ I : FormIdx n 0, ∑ j : Fin n,
          spIntegral (SmoothPeriodic.partialDeriv n j f *
            (ω I * SmoothPeriodic.partialDeriv n j (ω I))) =
        ∑ I : FormIdx n 0, ∑ j : Fin n,
          -spIntegral (SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n j f) *
            (ω I * ω I)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : SmoothPeriodic.partialDeriv n j (ω I * ω I) =
          (2 : ℝ) • (ω I * SmoothPeriodic.partialDeriv n j (ω I)) := by
        apply sp_ext; intro x
        rw [sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply, sp_smul_apply, sp_mul_apply]; ring
      have hibp := spIntegral_ibp j (SmoothPeriodic.partialDeriv n j f) (ω I * ω I)
      rw [hsq, show SmoothPeriodic.partialDeriv n j f *
          ((2 : ℝ) • (ω I * SmoothPeriodic.partialDeriv n j (ω I))) =
          (2 : ℝ) • (SmoothPeriodic.partialDeriv n j f *
            (ω I * SmoothPeriodic.partialDeriv n j (ω I))) by
        apply sp_ext; intro x; simp [mul_left_comm], spIntegral_smul] at hibp
      linarith
    rw [hsum]
    simp only [spFormInner, Pi.neg_apply, spMulForm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [show ω I * -((∑ j : Fin n,
          SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n j f)) * ω I) =
        ∑ j : Fin n, -(SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n j f) *
          (ω I * ω I)) by
      apply sp_ext; intro x
      simp only [sp_mul_apply, sp_neg_apply, sp_sum_apply, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring,
      spIntegral_sum]
    exact Finset.sum_congr rfl fun j _ => (spIntegral_neg _).symm
  | succ r =>
    -- Direct reduction: write both inner products as `∑_{j, l} ∫ (∂_l f) ⟨∂_j ω, ...⟩`
    have hterm1 : spFormInner (spD n (r + 1) ω) (spWedgeGrad f ω) =
        ∑ j : Fin n, ∑ l : Fin n,
          spIntegral (SmoothPeriodic.partialDeriv n l f *
            ∑ K : FormIdx n (r + 1),
              SmoothPeriodic.partialDeriv n j (ω K) * spCoordContract j (spCoordWedge l ω) K) := by
      have hpt : (∑ J : FormIdx n (r + 2), spD n (r + 1) ω J * spWedgeGrad f ω J) =
          ∑ j : Fin n, ∑ l : Fin n,
            SmoothPeriodic.partialDeriv n l f *
              ∑ K : FormIdx n (r + 1),
                SmoothPeriodic.partialDeriv n j (ω K) * spCoordContract j (spCoordWedge l ω) K := by
        have hstep : ∀ J, spD n (r + 1) ω J * spWedgeGrad f ω J =
            ∑ j : Fin n, ∑ l : Fin n,
              SmoothPeriodic.partialDeriv n l f *
                (spCoordWedge j (fun K => SmoothPeriodic.partialDeriv n j (ω K)) J *
                  spCoordWedge l ω J) := fun J => by
          rw [spD_eq_sum_coord ω J, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [spWedgeGrad, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum, spCoordWedge_pt_adjoint]
      simpa only [spFormInner, spIntegral_sum] using congrArg spIntegral hpt
    have hterm2 : spFormInner (spCodiff n r ω) (spContractGrad f ω) =
        -(∑ j : Fin n, ∑ l : Fin n,
          spIntegral (SmoothPeriodic.partialDeriv n l f *
            ∑ K : FormIdx n (r + 1),
              SmoothPeriodic.partialDeriv n j (ω K) * spCoordWedge j (spCoordContract l ω) K)) := by
      have hpt : (∑ I : FormIdx n r, spCodiff n r ω I * spContractGrad f ω I) =
          -(∑ j : Fin n, ∑ l : Fin n,
            SmoothPeriodic.partialDeriv n l f *
              ∑ K : FormIdx n (r + 1),
                SmoothPeriodic.partialDeriv n j (ω K) *
                  spCoordWedge j (spCoordContract l ω) K) := by
        have hstep : ∀ I, spCodiff n r ω I * spContractGrad f ω I =
            -(∑ j : Fin n, ∑ l : Fin n,
              SmoothPeriodic.partialDeriv n l f *
                (spCoordContract j (fun K => SmoothPeriodic.partialDeriv n j (ω K)) I *
                  spCoordContract l ω I)) := fun I => by
          rw [spCodiff_eq_neg_sum_coord ω I, neg_mul, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          simp only [spContractGrad, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hstep, Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum]
        have hswap : (∑ I : FormIdx n r,
            spCoordContract j (fun K => SmoothPeriodic.partialDeriv n j (ω K)) I *
              spCoordContract l ω I) =
            ∑ K : FormIdx n (r + 1),
              SmoothPeriodic.partialDeriv n j (ω K) * spCoordWedge j (spCoordContract l ω) K := by
          have := spCoordWedge_pt_adjoint j (spCoordContract l ω)
            (fun K => SmoothPeriodic.partialDeriv n j (ω K))
          calc ∑ I : FormIdx n r,
                  spCoordContract j (fun K => SmoothPeriodic.partialDeriv n j (ω K)) I *
                    spCoordContract l ω I
              = ∑ I : FormIdx n r,
                  spCoordContract l ω I *
                    spCoordContract j (fun K => SmoothPeriodic.partialDeriv n j (ω K)) I :=
                Finset.sum_congr rfl fun I _ => mul_comm _ _
            _ = ∑ K : FormIdx n (r + 1),
                  spCoordWedge j (spCoordContract l ω) K *
                    SmoothPeriodic.partialDeriv n j (ω K) := this.symm
            _ = ∑ K : FormIdx n (r + 1),
                  SmoothPeriodic.partialDeriv n j (ω K) *
                    spCoordWedge j (spCoordContract l ω) K :=
                Finset.sum_congr rfl fun K _ => mul_comm _ _
        rw [hswap]
      simpa only [spFormInner, spIntegral_sum, spIntegral_neg] using congrArg spIntegral hpt
    have hcomb : spFormInner (spD n (r + 1) ω) (spWedgeGrad f ω) +
        spFormInner (spCodiff n r ω) (spContractGrad f ω) =
        ∑ j : Fin n, ∑ l : Fin n,
          spIntegral (SmoothPeriodic.partialDeriv n l f *
            ∑ K : FormIdx n (r + 1),
              SmoothPeriodic.partialDeriv n j (ω K) *
                (spCoordContract j (spCoordWedge l ω) K -
                  spCoordWedge j (spCoordContract l ω) K)) := by
      rw [hterm1, hterm2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← spIntegral_sub]; congr 1
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun K _ => (mul_sub _ _ _).symm
    have hsym_pair : ∀ j l : Fin n,
        (∑ K : FormIdx n (r + 1),
          SmoothPeriodic.partialDeriv n j (ω K) * spCoordWedge l (spCoordContract j ω) K) +
        (∑ K : FormIdx n (r + 1),
          ω K * spCoordWedge l (spCoordContract j (fun M =>
            SmoothPeriodic.partialDeriv n j (ω M))) K) =
        SmoothPeriodic.partialDeriv n j
          (∑ K : FormIdx n (r + 1), ω K * spCoordWedge l (spCoordContract j ω) K) := fun j l => by
      rw [sp_pd_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [sp_pd_mul]
      congr 1
      have hcomm : SmoothPeriodic.partialDeriv n j (spCoordWedge l (spCoordContract j ω) K) =
          spCoordWedge l (spCoordContract j (fun M =>
            SmoothPeriodic.partialDeriv n j (ω M))) K := by
        by_cases hl : l ∈ K.val
        · simp only [spCoordWedge, dite_eq_left hl, sp_pd_smul]
          by_cases hj : j ∉ (eraseIdx K l hl).val
          · simp only [spCoordContract, dite_eq_left hj, sp_pd_smul]
          · simp only [spCoordContract, dite_eq_right hj,
              show (0 : SmoothPeriodic n) = spConst n 0 from rfl, sp_pd_const]
        · simp only [spCoordWedge, dite_eq_right hl,
            show (0 : SmoothPeriodic n) = spConst n 0 from rfl, sp_pd_const]
      rw [hcomm]
    have hswap_sym : ∀ j l : Fin n,
        (∑ K : FormIdx n (r + 1),
          ω K * spCoordWedge l (spCoordContract j (fun M =>
            SmoothPeriodic.partialDeriv n j (ω M))) K) =
        (∑ K : FormIdx n (r + 1),
          SmoothPeriodic.partialDeriv n j (ω K) * spCoordWedge j (spCoordContract l ω) K) :=
      fun j l => by
        rw [show (∑ K : FormIdx n (r + 1),
            ω K * spCoordWedge l (spCoordContract j (fun M =>
              SmoothPeriodic.partialDeriv n j (ω M))) K) =
            ∑ I : FormIdx n r,
              spCoordContract l ω I *
                spCoordContract j (fun M => SmoothPeriodic.partialDeriv n j (ω M)) I by
          have := spCoordWedge_pt_adjoint l
            (spCoordContract j (fun M => SmoothPeriodic.partialDeriv n j (ω M))) ω
          rw [show (∑ K : FormIdx n (r + 1),
              ω K * spCoordWedge l (spCoordContract j (fun M =>
                SmoothPeriodic.partialDeriv n j (ω M))) K) =
              ∑ K : FormIdx n (r + 1),
                spCoordWedge l (spCoordContract j (fun M =>
                  SmoothPeriodic.partialDeriv n j (ω M))) K * ω K from
            Finset.sum_congr rfl fun K _ => mul_comm _ _, this]
          exact Finset.sum_congr rfl fun I _ => mul_comm _ _]
        have := spCoordWedge_pt_adjoint j (spCoordContract l ω)
          (fun M => SmoothPeriodic.partialDeriv n j (ω M))
        rw [← this]
        exact Finset.sum_congr rfl fun K _ => mul_comm _ _
    have hdiag_ibp : ∀ j : Fin n,
        2 * spIntegral (SmoothPeriodic.partialDeriv n j f *
          ∑ K : FormIdx n (r + 1), SmoothPeriodic.partialDeriv n j (ω K) * ω K) =
        -spIntegral (SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n j f) *
          spFormPtNormSq ω) := fun j => by
      have hsq : SmoothPeriodic.partialDeriv n j (spFormPtNormSq ω) =
          (2 : ℝ) • ∑ K : FormIdx n (r + 1), SmoothPeriodic.partialDeriv n j (ω K) * ω K := by
        apply sp_ext; intro x
        rw [spFormPtNormSq, sp_pd_sum, sp_smul_apply, sp_sum_apply, sp_sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun K _ => by
          rw [sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply]; ring
      have hibp := spIntegral_ibp j (SmoothPeriodic.partialDeriv n j f) (spFormPtNormSq ω)
      rw [hsq, show SmoothPeriodic.partialDeriv n j f *
          ((2 : ℝ) • ∑ K : FormIdx n (r + 1), SmoothPeriodic.partialDeriv n j (ω K) * ω K) =
          (2 : ℝ) • (SmoothPeriodic.partialDeriv n j f *
            ∑ K : FormIdx n (r + 1), SmoothPeriodic.partialDeriv n j (ω K) * ω K) by
        apply sp_ext; intro x; simp [mul_left_comm], spIntegral_smul] at hibp
      linarith
    have hrew : 2 * (spFormInner (spD n (r + 1) ω) (spWedgeGrad f ω) +
        spFormInner (spCodiff n r ω) (spContractGrad f ω)) =
        (∑ j : Fin n, 2 * spIntegral (SmoothPeriodic.partialDeriv n j f *
          ∑ K : FormIdx n (r + 1), SmoothPeriodic.partialDeriv n j (ω K) * ω K)) -
        2 * ∑ j : Fin n, ∑ l : Fin n,
          spIntegral (SmoothPeriodic.partialDeriv n l f *
            ∑ K : FormIdx n (r + 1),
              SmoothPeriodic.partialDeriv n j (ω K) *
                (spCoordWedge l (spCoordContract j ω) K +
                  spCoordWedge j (spCoordContract l ω) K)) := by
      rw [hcomb]
      have hsplit : ∀ j l : Fin n,
          spIntegral (SmoothPeriodic.partialDeriv n l f *
            ∑ K : FormIdx n (r + 1),
              SmoothPeriodic.partialDeriv n j (ω K) *
                (spCoordContract j (spCoordWedge l ω) K -
                  spCoordWedge j (spCoordContract l ω) K)) =
          (if j = l then
            spIntegral (SmoothPeriodic.partialDeriv n j f *
              ∑ K : FormIdx n (r + 1), SmoothPeriodic.partialDeriv n j (ω K) * ω K)
          else 0) -
          spIntegral (SmoothPeriodic.partialDeriv n l f *
            ∑ K : FormIdx n (r + 1),
              SmoothPeriodic.partialDeriv n j (ω K) *
                (spCoordWedge l (spCoordContract j ω) K +
                  spCoordWedge j (spCoordContract l ω) K)) := fun j l => by
        have hac := congrFun (spCoord_anticomm_succ l j ω)
        have hsub : ∀ K, spCoordContract j (spCoordWedge l ω) K -
            spCoordWedge j (spCoordContract l ω) K =
            (if l = j then ω K else 0) -
              (spCoordWedge l (spCoordContract j ω) K +
                spCoordWedge j (spCoordContract l ω) K) := fun K => by
          apply sp_ext; intro x
          have hk := congrArg (fun a : SmoothPeriodic n => a x) (hac K)
          rw [Pi.add_apply, sp_add_apply] at hk
          rw [sp_sub_apply, sp_sub_apply, sp_add_apply]
          by_cases hlj : l = j
          · rw [ite_eq_left hlj] at hk ⊢; linarith
          · rw [ite_eq_right hlj] at hk ⊢
            change (spCoordWedge l (spCoordContract j ω) K).toFun x +
              (spCoordContract j (spCoordWedge l ω) K).toFun x = 0 at hk
            change (spCoordContract j (spCoordWedge l ω) K).toFun x -
              (spCoordWedge j (spCoordContract l ω) K).toFun x =
              0 - ((spCoordWedge l (spCoordContract j ω) K).toFun x +
                (spCoordWedge j (spCoordContract l ω) K).toFun x)
            linarith
        simp_rw [hsub]
        have h1 : (SmoothPeriodic.partialDeriv n l f *
            ∑ K : FormIdx n (r + 1), SmoothPeriodic.partialDeriv n j (ω K) *
              ((if l = j then ω K else 0) -
                (spCoordWedge l (spCoordContract j ω) K +
                  spCoordWedge j (spCoordContract l ω) K))) =
            (if j = l then SmoothPeriodic.partialDeriv n j f *
              ∑ K : FormIdx n (r + 1), SmoothPeriodic.partialDeriv n j (ω K) * ω K else 0) -
            (SmoothPeriodic.partialDeriv n l f *
              ∑ K : FormIdx n (r + 1), SmoothPeriodic.partialDeriv n j (ω K) *
                (spCoordWedge l (spCoordContract j ω) K +
                  spCoordWedge j (spCoordContract l ω) K)) := by
          apply sp_ext; intro x
          by_cases hjl : j = l
          · subst hjl
            simp only [ite_true, sp_sub_apply, sp_mul_apply, sp_sum_apply, Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun K _ => by
              simp only [sp_add_apply]; ring
          · have hlj : l ≠ j := Ne.symm hjl
            simp only [ite_eq_right hjl, ite_eq_right hlj, sp_mul_apply,
              sp_sum_apply, zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun K _ => by
              rw [sp_neg_apply, sp_neg_apply, sp_mul_apply, sp_mul_apply]; ring
        rw [h1, spIntegral_sub]
        by_cases hjl : j = l <;> simp [hjl, spIntegral]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [mul_sub, Finset.mul_sum]
    rw [hrew]
    have hdiag_eq : ∑ j : Fin n, 2 * spIntegral (SmoothPeriodic.partialDeriv n j f *
          ∑ K : FormIdx n (r + 1), SmoothPeriodic.partialDeriv n j (ω K) * ω K) =
        -spFormInner ω (spMulForm (∑ j : Fin n,
          SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n j f)) ω) := by
      simp_rw [hdiag_ibp]
      rw [Finset.sum_neg_distrib]
      congr 1
      rw [spFormInner, spFormPtNormSq]
      simp_rw [Finset.mul_sum, spIntegral_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [← spIntegral_sum]; congr 1
      apply sp_ext; intro x
      simp only [spMulForm, sp_mul_apply, sp_sum_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hoff_eq : -(2 * ∑ j : Fin n, ∑ l : Fin n,
          spIntegral (SmoothPeriodic.partialDeriv n l f *
            ∑ K : FormIdx n (r + 1),
              SmoothPeriodic.partialDeriv n j (ω K) *
                (spCoordWedge l (spCoordContract j ω) K +
                  spCoordWedge j (spCoordContract l ω) K))) =
        spFormInner ω ((2 : ℝ) • fun I =>
          ∑ j : Fin n, ∑ l : Fin n,
            SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n l f) *
              spCoordWedge j (spCoordContract l ω) I) := by
      have hibp_sum : ∀ j l : Fin n,
          spIntegral (SmoothPeriodic.partialDeriv n l f *
            ∑ K : FormIdx n (r + 1),
              SmoothPeriodic.partialDeriv n j (ω K) *
                (spCoordWedge l (spCoordContract j ω) K +
                  spCoordWedge j (spCoordContract l ω) K)) =
          -spIntegral (SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n l f) *
            ∑ K : FormIdx n (r + 1), ω K * spCoordWedge l (spCoordContract j ω) K) :=
        fun j l => by
          have h := spIntegral_ibp j (SmoothPeriodic.partialDeriv n l f)
            (∑ K : FormIdx n (r + 1), ω K * spCoordWedge l (spCoordContract j ω) K)
          rw [← hsym_pair j l, hswap_sym j l] at h
          rw [show (∑ K : FormIdx n (r + 1),
                SmoothPeriodic.partialDeriv n j (ω K) *
                  (spCoordWedge l (spCoordContract j ω) K +
                    spCoordWedge j (spCoordContract l ω) K)) =
              (∑ K : FormIdx n (r + 1),
                SmoothPeriodic.partialDeriv n j (ω K) * spCoordWedge l (spCoordContract j ω) K) +
              (∑ K : FormIdx n (r + 1),
                SmoothPeriodic.partialDeriv n j (ω K) * spCoordWedge j (spCoordContract l ω) K) by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun K _ => mul_add _ _ _]
          exact h
      simp_rw [hibp_sum, Finset.sum_neg_distrib, mul_neg, neg_neg]
      rw [spFormInner_smul_right]; congr 1
      rw [spFormInner]
      simp_rw [Finset.mul_sum, spIntegral_sum]
      exact (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => rfl).trans (by
          calc ∑ j : Fin n, ∑ l : Fin n, ∑ K : FormIdx n (r + 1),
                spIntegral (SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n l f) *
                  (ω K * spCoordWedge l (spCoordContract j ω) K))
              = ∑ K : FormIdx n (r + 1), ∑ j : Fin n, ∑ l : Fin n,
                spIntegral (ω K *
                  (SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n l f) *
                    spCoordWedge j (spCoordContract l ω) K)) := by
                conv_lhs =>
                  arg 2; ext j
                  rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun K _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
                rw [sp_pd_comm j l]; congr 1; apply sp_ext; intro x
                simp only [sp_mul_apply]; ring)
    rw [sub_eq_add_neg, hdiag_eq, hoff_eq, wittenHessOp, spFormInner_sub_right]
    ring

/-! ### Part 4: Witten exterior derivative, Betti invariance, Bochner & localization -/

/-- Witten exterior derivative `d_{sf} ω = e^{-sf} d(e^{sf} ω)`. -/
def wittenD {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) (k : ℕ) :
    SPForm n k →ₗ[ℝ] SPForm n (k + 1) where
  toFun ω := spMulForm (spExp (-s) f) (spD n k (spMulForm (spExp s f) ω))
  map_add' ω η := by rw [spMulForm_add, map_add, spMulForm_add]
  map_smul' c ω := by
    simp only [RingHom.id_apply, spMulForm_smul, map_smul]

/-- Witten codifferential `d*_{sf} η = e^{sf} d*(e^{-sf} η)`. -/
def wittenCodiff {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) (k : ℕ) :
    SPForm n (k + 1) →ₗ[ℝ] SPForm n k where
  toFun η := spMulForm (spExp s f) (spCodiff n k (spMulForm (spExp (-s) f) η))
  map_add' η₁ η₂ := by rw [spMulForm_add, map_add, spMulForm_add]
  map_smul' c η := by
    simp only [RingHom.id_apply, spMulForm_smul, map_smul]

/-- Explicit Leibniz expansion `d_{sf} ω = dω + s • (df ∧ ω)`. -/
theorem wittenD_eq_add {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) (k : ℕ) (ω : SPForm n k) :
    wittenD f s k ω = spD n k ω + s • spWedgeGrad f ω := by
  change spMulForm (spExp (-s) f) (spD n k (spMulForm (spExp s f) ω)) = _
  rw [spD_mul, spMulForm_add, spMulForm_mul, spExp_mul, neg_add_cancel, spExp_zero, spMulForm_one]
  congr 1
  funext J; apply sp_ext; intro x
  simp only [spMulForm, spWedgeGrad, spCoordWedge, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, sp_mul_apply, sp_sum_apply, sp_smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sp_pd_spExp, sp_smul_apply, sp_mul_apply]
  by_cases hj : j ∈ J.val
  · simp only [dite_eq_left hj, sp_smul_apply]
    have hcan : spExp (-s) f x * spExp s f x = 1 := by
      have := congrArg (fun a : SmoothPeriodic n => a x) (spExp_mul (-s) s f)
      rw [neg_add_cancel, spExp_zero, sp_mul_apply, sp_one_apply] at this; exact this
    calc spExp (-s) f x * (s * (SmoothPeriodic.partialDeriv n j f x * spExp s f x) *
            (wedgeSign j (J.val.erase j) * ω (eraseIdx J j hj) x))
        = (spExp (-s) f x * spExp s f x) *
            (s * (SmoothPeriodic.partialDeriv n j f x *
              (wedgeSign j (J.val.erase j) * ω (eraseIdx J j hj) x))) := by ring
      _ = s * (SmoothPeriodic.partialDeriv n j f x *
            (wedgeSign j (J.val.erase j) * ω (eraseIdx J j hj) x)) := by rw [hcan, one_mul]
  · simp [hj]

/-- Explicit Leibniz expansion `d*_{sf} η = d*η + s • ι_{∇f} η`. -/
theorem wittenCodiff_eq_add {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) (k : ℕ) (η : SPForm n (k + 1)) :
    wittenCodiff f s k η = spCodiff n k η + s • spContractGrad f η := by
  change spMulForm (spExp s f) (spCodiff n k (spMulForm (spExp (-s) f) η)) = _
  rw [spCodiff_mul, sub_eq_add_neg, spMulForm_add, spMulForm_mul, spExp_mul,
    add_neg_cancel, spExp_zero, spMulForm_one]
  congr 1
  funext I; apply sp_ext; intro x
  simp only [spMulForm, spContractGrad, spCoordContract, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.neg_apply, Pi.smul_apply, sp_mul_apply, sp_neg_apply, sp_sum_apply, sp_smul_apply,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sp_pd_spExp, sp_smul_apply, sp_mul_apply]
  by_cases hj : j ∉ I.val
  · simp only [dite_eq_left hj, sp_smul_apply]
    have hcan : spExp s f x * spExp (-s) f x = 1 := by
      have := congrArg (fun a : SmoothPeriodic n => a x) (spExp_mul s (-s) f)
      rw [add_neg_cancel, spExp_zero, sp_mul_apply, sp_one_apply] at this; exact this
    calc spExp s f x * -((-s) * (SmoothPeriodic.partialDeriv n j f x * spExp (-s) f x) *
            (wedgeSign j I.val * η (insertIdx I j hj) x))
        = (spExp s f x * spExp (-s) f x) *
            (s * (SmoothPeriodic.partialDeriv n j f x *
              (wedgeSign j I.val * η (insertIdx I j hj) x))) := by ring
      _ = s * (SmoothPeriodic.partialDeriv n j f x *
            (wedgeSign j I.val * η (insertIdx I j hj) x)) := by rw [hcan, one_mul]
  · simp [hj]

/-- `d_{sf} ∘ d_{sf} = 0` for every smooth periodic potential `f` and `s : ℝ`. -/
theorem wittenD_comp_wittenD {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) (k : ℕ) (ω : SPForm n k) :
    wittenD f s (k + 1) (wittenD f s k ω) = 0 := by
  change spMulForm (spExp (-s) f) (spD n (k + 1) (spMulForm (spExp s f)
    (spMulForm (spExp (-s) f) (spD n k (spMulForm (spExp s f) ω))))) = 0
  rw [spMulForm_mul, spExp_mul, add_neg_cancel, spExp_zero, spMulForm_one, spD_comp_spD]
  funext K; apply sp_ext; intro x; simp [spMulForm]

/-- `wittenD` and `wittenCodiff` are exact `L²(𝕋ⁿ)` adjoints. -/
theorem wittenD_adjoint {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) (k : ℕ)
    (ω : SPForm n k) (η : SPForm n (k + 1)) :
    spFormInner (wittenD f s k ω) η = spFormInner ω (wittenCodiff f s k η) := by
  rw [wittenD_eq_add, wittenCodiff_eq_add, spFormInner_add_left, spFormInner_add_right,
    spFormInner_smul_left, spFormInner_smul_right, spD_adjoint, spWedgeGrad_adjoint]

/-- Smooth gauge equivalence `ω ↦ e^{sf} ω` on `SPForm n k`. -/
def wittenGaugeEquiv {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) (k : ℕ) :
    SPForm n k ≃ₗ[ℝ] SPForm n k where
  toFun := spMulForm (spExp s f)
  invFun := spMulForm (spExp (-s) f)
  map_add' := spMulForm_add (spExp s f)
  map_smul' c ω := spMulForm_smul (spExp s f) c ω
  left_inv ω := by rw [spMulForm_mul, spExp_mul, neg_add_cancel, spExp_zero, spMulForm_one]
  right_inv ω := by rw [spMulForm_mul, spExp_mul, add_neg_cancel, spExp_zero, spMulForm_one]

/-- Degree-adjusted incoming `d_{sf}` on `k : Fin (n + 1)` (zero at `k = 0`). -/
def wittenDIn {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) (k : Fin (n + 1)) :
    spDegPred n k →ₗ[ℝ] SPForm n k.1 :=
  match k with
  | ⟨0, _⟩ => 0
  | ⟨i + 1, _⟩ => wittenD f s i

/-- Exact **Witten de Rham cohomology** `H^k(d_{sf}) = ker d_{sf} / im d_{sf}`. -/
abbrev WittenDeRham {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) (k : Fin (n + 1)) : Type :=
  LinearMap.ker (wittenD f s k.1) ⧸
    (LinearMap.range (wittenDIn f s k)).comap (LinearMap.ker (wittenD f s k.1)).subtype

/-- Exact **Betti invariance**: `H^k(d_{sf}) ≃ₗ[ℝ] SmoothDeRham n k`. -/
def wittenDeRhamEquiv {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) (k : Fin (n + 1)) :
    WittenDeRham f s k ≃ₗ[ℝ] SmoothDeRham n k := by
  let eOut : SPForm n k.1 ≃ₗ[ℝ] AllSobolevForm n k.1 :=
    (wittenGaugeEquiv f s k.1).trans (spFormEquivAllSobolev n k.1)
  have hker : ∀ ω : SPForm n k.1,
      wittenD f s k.1 ω = 0 ↔ smoothD n k.1 (eOut ω) = 0 := fun ω => by
    change spMulForm (spExp (-s) f) (spD n k.1 (spMulForm (spExp s f) ω)) = 0 ↔
      smoothD n k.1 (spFormEquivAllSobolev n k.1 (spMulForm (spExp s f) ω)) = 0
    rw [← spFormEquivAllSobolev_d]
    constructor
    · intro h
      have h1 : spD n k.1 (spMulForm (spExp s f) ω) = 0 := by
        have := congrArg (spMulForm (spExp s f)) h
        rw [spMulForm_mul, spExp_mul, add_neg_cancel, spExp_zero, spMulForm_one] at this
        have h0 : spMulForm (spExp s f) (0 : SPForm n (k.1 + 1)) = 0 := by
          funext J; exact sp_ext fun x => by simp [spMulForm]
        exact this.trans h0
      rw [h1, map_zero]
    · intro h
      have h1 := (spFormEquivAllSobolev n (k.1 + 1)).injective (h.trans (map_zero _).symm)
      rw [h1]; funext J; apply sp_ext; intro x; simp [spMulForm]
  have him : ∀ ω : SPForm n k.1,
      ω ∈ LinearMap.range (wittenDIn f s k) ↔
        eOut ω ∈ LinearMap.range (smoothDIn n k) := fun ω => by
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [wittenDIn, smoothDIn, LinearMap.range_zero, Submodule.mem_bot]
      exact ⟨fun h => by rw [h, map_zero], fun h => eOut.injective (h.trans (map_zero _).symm)⟩
    | succ r =>
      constructor
      · rintro ⟨α, rfl⟩
        refine ⟨spFormEquivAllSobolev n r (spMulForm (spExp s f) α), ?_⟩
        have := spFormEquivAllSobolev_d n r (spMulForm (spExp s f) α)
        change smoothD n r (spFormEquivAllSobolev n r (spMulForm (spExp s f) α)) =
          spFormEquivAllSobolev n (r + 1)
            (spMulForm (spExp s f) (spMulForm (spExp (-s) f)
              (spD n r (spMulForm (spExp s f) α))))
        rw [spMulForm_mul, spExp_mul, add_neg_cancel, spExp_zero, spMulForm_one, this]
      · rintro ⟨η, hη⟩
        refine ⟨spMulForm (spExp (-s) f) ((spFormEquivAllSobolev n r).symm η), ?_⟩
        apply eOut.injective
        have := spFormEquivAllSobolev_d n r ((spFormEquivAllSobolev n r).symm η)
        change spFormEquivAllSobolev n (r + 1)
            (spMulForm (spExp s f) (spMulForm (spExp (-s) f)
              (spD n r (spMulForm (spExp s f) (spMulForm (spExp (-s) f)
                ((spFormEquivAllSobolev n r).symm η)))))) = eOut ω
        rw [spMulForm_mul, spExp_mul, add_neg_cancel, spExp_zero, spMulForm_one,
          spMulForm_mul, spExp_mul, add_neg_cancel, spExp_zero, spMulForm_one, this,
          LinearEquiv.apply_symm_apply]
        exact hη
  let eKer : LinearMap.ker (wittenD f s k.1) ≃ₗ[ℝ] LinearMap.ker (smoothD n k.1) :=
    { toFun := fun ⟨ω, hω⟩ => ⟨eOut ω, (hker ω).mp hω⟩
      invFun := fun ⟨η, hη⟩ => ⟨eOut.symm η, (hker (eOut.symm η)).mpr (by simpa using hη)⟩
      map_add' := fun a b => Subtype.ext (eOut.map_add a.1 b.1)
      map_smul' := fun c a => Subtype.ext (eOut.map_smul c a.1)
      left_inv := fun a => Subtype.ext (eOut.symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext (eOut.apply_symm_apply a.1) }
  exact Submodule.Quotient.equiv
    ((LinearMap.range (wittenDIn f s k)).comap (LinearMap.ker (wittenD f s k.1)).subtype)
    ((LinearMap.range (smoothDIn n k)).comap (LinearMap.ker (smoothD n k.1)).subtype)
    eKer (by
      ext ⟨η, hη⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
      constructor
      · rintro ⟨⟨ω, hω⟩, hmem, heq⟩
        have hval : eOut ω = η := congrArg Subtype.val heq
        exact hval ▸ (him ω).mp hmem
      · intro hmem
        exact ⟨eKer.symm ⟨η, hη⟩, (him (eOut.symm η)).mpr (by simpa using hmem),
          eKer.apply_symm_apply ⟨η, hη⟩⟩)

theorem finrank_wittenDeRham {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) (k : Fin (n + 1)) :
    Module.finrank ℝ (WittenDeRham f s k) = n.choose k.1 := by
  rw [(wittenDeRhamEquiv f s k).finrank_eq, (smoothDeRhamEquivFlatHarmonic n k).finrank_eq,
    finrank_flatHarmonic]

/-- Exact **integrated flat Witten–Bochner identity** for all degrees `k`:
`‖d_{sf} ω‖² + ‖d*_{sf} ω‖² = ‖dω‖² + ‖d*ω‖² + s² ∫ |∇f|² |ω|² + s ∫ ⟨H_f ω, ω⟩`. -/
theorem witten_bochner_identity {n : ℕ} (f : SmoothPeriodic n) (s : ℝ) :
    ∀ {k : ℕ} (ω : SPForm n k),
      spFormNormSq (wittenD f s k ω) +
        (match k with | 0 => 0 | _ + 1 => spFormNormSq (wittenCodiff f s _ ω)) =
      spFormNormSq (spD n k ω) +
        (match k with | 0 => 0 | _ + 1 => spFormNormSq (spCodiff n _ ω)) +
      s ^ 2 * spIntegral (gradNormSqPt f * spFormPtNormSq ω) +
      s * spFormInner ω (wittenHessOp f ω) := by
  intro k ω
  have hcl := spClifford_energy f ω
  have hcr := witten_cross_term_eq_hess f ω
  cases k with
  | zero =>
    change spFormNormSq (wittenD f s 0 ω) + 0 =
      spFormNormSq (spD n 0 ω) + 0 +
        s ^ 2 * spIntegral (gradNormSqPt f * spFormPtNormSq ω) +
        s * spFormInner ω (wittenHessOp f ω)
    change spFormNormSq (spWedgeGrad f ω) + 0 =
      spIntegral (gradNormSqPt f * spFormPtNormSq ω) at hcl
    change 2 * (spFormInner (spD n 0 ω) (spWedgeGrad f ω) + 0) =
      spFormInner ω (wittenHessOp f ω) at hcr
    rw [wittenD_eq_add, spFormNormSq_add, spFormInner_smul_right,
      show spFormNormSq (s • spWedgeGrad f ω) = s ^ 2 * spFormNormSq (spWedgeGrad f ω) by
        change spFormInner _ _ = s ^ 2 * spFormInner _ _
        rw [spFormInner_smul_left, spFormInner_smul_right]; ring]
    rw [show s ^ 2 * spIntegral (gradNormSqPt f * spFormPtNormSq ω) =
        s ^ 2 * spFormNormSq (spWedgeGrad f ω) by rw [← hcl, add_zero],
      ← hcr]; ring
  | succ r =>
    change spFormNormSq (wittenD f s (r + 1) ω) + spFormNormSq (wittenCodiff f s r ω) =
      spFormNormSq (spD n (r + 1) ω) + spFormNormSq (spCodiff n r ω) +
        s ^ 2 * spIntegral (gradNormSqPt f * spFormPtNormSq ω) +
        s * spFormInner ω (wittenHessOp f ω)
    change spFormNormSq (spWedgeGrad f ω) + spFormNormSq (spContractGrad f ω) =
      spIntegral (gradNormSqPt f * spFormPtNormSq ω) at hcl
    change 2 * (spFormInner (spD n (r + 1) ω) (spWedgeGrad f ω) +
      spFormInner (spCodiff n r ω) (spContractGrad f ω)) =
      spFormInner ω (wittenHessOp f ω) at hcr
    rw [wittenD_eq_add, wittenCodiff_eq_add, spFormNormSq_add, spFormNormSq_add,
      spFormInner_smul_right, spFormInner_smul_right,
      show spFormNormSq (s • spWedgeGrad f ω) = s ^ 2 * spFormNormSq (spWedgeGrad f ω) by
        change spFormInner _ _ = s ^ 2 * spFormInner _ _
        rw [spFormInner_smul_left, spFormInner_smul_right]; ring,
      show spFormNormSq (s • spContractGrad f ω) = s ^ 2 * spFormNormSq (spContractGrad f ω) by
        change spFormInner _ _ = s ^ 2 * spFormInner _ _
        rw [spFormInner_smul_left, spFormInner_smul_right]; ring]
    rw [← hcl, ← hcr]; ring

/-- Product rule for `wittenD`: `d_{sf}(χ ω) = χ d_{sf} ω + dχ ∧ ω`. -/
theorem wittenD_mul {n : ℕ} (f χ : SmoothPeriodic n) (s : ℝ) (k : ℕ) (ω : SPForm n k) :
    wittenD f s k (spMulForm χ ω) = spMulForm χ (wittenD f s k ω) + spWedgeGrad χ ω := by
  change spMulForm (spExp (-s) f) (spD n k (spMulForm (spExp s f) (spMulForm χ ω))) = _
  rw [spMulForm_mul, show spExp s f * χ = χ * spExp s f from mul_comm _ _, ← spMulForm_mul,
    spD_mul, spMulForm_add]
  congr 1
  · rw [spMulForm_mul, show spExp (-s) f * χ = χ * spExp (-s) f from mul_comm _ _, ← spMulForm_mul]
    rw [show spMulForm (spExp (-s) f) (spD n k (spMulForm (spExp s f) ω)) = wittenD f s k ω
      from rfl]
  · funext J; apply sp_ext; intro x
    simp only [spMulForm, spWedgeGrad, spCoordWedge, LinearMap.coe_mk, AddHom.coe_mk,
      sp_mul_apply, sp_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · simp only [dite_eq_left hj, sp_smul_apply, sp_mul_apply]
      have hcan : spExp (-s) f x * spExp s f x = 1 := by
        have := congrArg (fun a : SmoothPeriodic n => a x) (spExp_mul (-s) s f)
        rw [neg_add_cancel, spExp_zero, sp_mul_apply, sp_one_apply] at this; exact this
      calc spExp (-s) f x * (SmoothPeriodic.partialDeriv n j χ x *
              (wedgeSign j (J.val.erase j) * (spExp s f x * ω (eraseIdx J j hj) x)))
          = (spExp (-s) f x * spExp s f x) *
              (SmoothPeriodic.partialDeriv n j χ x *
                (wedgeSign j (J.val.erase j) * ω (eraseIdx J j hj) x)) := by ring
        _ = SmoothPeriodic.partialDeriv n j χ x *
              (wedgeSign j (J.val.erase j) * ω (eraseIdx J j hj) x) := by rw [hcan, one_mul]
    · simp [hj]

/-- Product rule for `wittenCodiff`: `d*_{sf}(χ η) = χ d*_{sf} η - ι_{∇χ} η`. -/
theorem wittenCodiff_mul {n : ℕ} (f χ : SmoothPeriodic n) (s : ℝ) (k : ℕ) (η : SPForm n (k + 1)) :
    wittenCodiff f s k (spMulForm χ η) =
      spMulForm χ (wittenCodiff f s k η) - spContractGrad χ η := by
  change spMulForm (spExp s f) (spCodiff n k (spMulForm (spExp (-s) f) (spMulForm χ η))) = _
  rw [spMulForm_mul, show spExp (-s) f * χ = χ * spExp (-s) f from mul_comm _ _, ← spMulForm_mul,
    spCodiff_mul, spMulForm_sub]
  congr 1
  · rw [spMulForm_mul, show spExp s f * χ = χ * spExp s f from mul_comm _ _, ← spMulForm_mul]
    rw [show spMulForm (spExp s f) (spCodiff n k (spMulForm (spExp (-s) f) η)) =
      wittenCodiff f s k η from rfl]
  · funext I; apply sp_ext; intro x
    simp only [spMulForm, spContractGrad, spCoordContract, LinearMap.coe_mk, AddHom.coe_mk,
      sp_mul_apply, sp_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ I.val
    · simp only [dite_eq_left hj, sp_smul_apply, sp_mul_apply]
      have hcan : spExp s f x * spExp (-s) f x = 1 := by
        have := congrArg (fun a : SmoothPeriodic n => a x) (spExp_mul s (-s) f)
        rw [add_neg_cancel, spExp_zero, sp_mul_apply, sp_one_apply] at this; exact this
      calc spExp s f x * (SmoothPeriodic.partialDeriv n j χ x *
              (wedgeSign j I.val * (spExp (-s) f x * η (insertIdx I j hj) x)))
          = (spExp s f x * spExp (-s) f x) *
              (SmoothPeriodic.partialDeriv n j χ x *
                (wedgeSign j I.val * η (insertIdx I j hj) x)) := by ring
        _ = SmoothPeriodic.partialDeriv n j χ x *
              (wedgeSign j I.val * η (insertIdx I j hj) x) := by rw [hcan, one_mul]
    · simp [hj]

/-- **Exact IMS cutoff energy formula**: for any smooth cutoff `χ : SmoothPeriodic n` and any
smooth `k`-form `ω`,
`‖d_{sf}(χ ω)‖² + ‖d*_{sf}(χ ω)‖² = ⟨d_{sf} ω, d_{sf}(χ² ω)⟩ + ⟨d*_{sf} ω, d*_{sf}(χ² ω)⟩ +
∫_{𝕋ⁿ} |∇χ|² |ω|²`. -/
theorem witten_ims_localization {n : ℕ} (f χ : SmoothPeriodic n) (s : ℝ) :
    ∀ {k : ℕ} (ω : SPForm n k),
      spFormNormSq (wittenD f s k (spMulForm χ ω)) +
        (match k with | 0 => 0 | _ + 1 => spFormNormSq (wittenCodiff f s _ (spMulForm χ ω))) =
      spFormInner (wittenD f s k ω) (wittenD f s k (spMulForm (χ * χ) ω)) +
        (match k with
          | 0 => 0
          | _ + 1 => spFormInner (wittenCodiff f s _ ω) (wittenCodiff f s _ (spMulForm (χ * χ) ω)))
        + spIntegral (gradNormSqPt χ * spFormPtNormSq ω) := by
  intro k ω
  have hcl := spClifford_energy χ ω
  have hdχ2 : spWedgeGrad (χ * χ) ω = (2 : ℝ) • spMulForm χ (spWedgeGrad χ ω) := by
    funext J; apply sp_ext; intro x
    simp only [spWedgeGrad, spCoordWedge, spMulForm, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, sp_smul_apply, sp_mul_apply, sp_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply]; ring
  have hcχ2 : ∀ {r : ℕ} (η : SPForm n (r + 1)),
      spContractGrad (χ * χ) η = (2 : ℝ) • spMulForm χ (spContractGrad χ η) := fun η => by
    funext I; apply sp_ext; intro x
    simp only [spContractGrad, spCoordContract, spMulForm, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, sp_smul_apply, sp_mul_apply, sp_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sp_pd_mul, sp_add_apply, sp_mul_apply, sp_mul_apply]; ring
  have hmul_sq : ∀ {m : ℕ} (a : SPForm n m),
      spFormInner a (spMulForm (χ * χ) a) = spFormNormSq (spMulForm χ a) := fun a => by
    rw [spFormNormSq, spFormInner, spFormInner]
    exact Finset.sum_congr rfl fun I _ => by congr 1; apply sp_ext; intro x; simp [spMulForm]; ring
  have hmul_cross : ∀ {m : ℕ} (a b : SPForm n m),
      spFormInner a (spMulForm χ b) = spFormInner (spMulForm χ a) b := fun a b =>
    Finset.sum_congr rfl fun I _ => by congr 1; apply sp_ext; intro x; simp [spMulForm]; ring
  cases k with
  | zero =>
    change spFormNormSq (wittenD f s 0 (spMulForm χ ω)) + 0 =
      spFormInner (wittenD f s 0 ω) (wittenD f s 0 (spMulForm (χ * χ) ω)) + 0 +
        spIntegral (gradNormSqPt χ * spFormPtNormSq ω)
    change spFormNormSq (spWedgeGrad χ ω) + 0 =
      spIntegral (gradNormSqPt χ * spFormPtNormSq ω) at hcl
    rw [wittenD_mul f χ s 0 ω, wittenD_mul f (χ * χ) s 0 ω, hdχ2,
      spFormNormSq_add, spFormInner_add_right, spFormInner_smul_right,
      hmul_sq, hmul_cross]; linarith [hcl]
  | succ r =>
    change spFormNormSq (wittenD f s (r + 1) (spMulForm χ ω)) +
        spFormNormSq (wittenCodiff f s r (spMulForm χ ω)) =
      spFormInner (wittenD f s (r + 1) ω) (wittenD f s (r + 1) (spMulForm (χ * χ) ω)) +
        spFormInner (wittenCodiff f s r ω) (wittenCodiff f s r (spMulForm (χ * χ) ω)) +
        spIntegral (gradNormSqPt χ * spFormPtNormSq ω)
    change spFormNormSq (spWedgeGrad χ ω) + spFormNormSq (spContractGrad χ ω) =
      spIntegral (gradNormSqPt χ * spFormPtNormSq ω) at hcl
    rw [wittenD_mul f χ s (r + 1) ω, wittenCodiff_mul f χ s r ω,
      wittenD_mul f (χ * χ) s (r + 1) ω, wittenCodiff_mul f (χ * χ) s r ω,
      hdχ2, hcχ2, spFormNormSq_add, spFormNormSq_sub,
      spFormInner_add_right, spFormInner_sub_right,
      spFormInner_smul_right, spFormInner_smul_right,
      hmul_sq, hmul_sq, hmul_cross, hmul_cross]; linarith [hcl]

/-- **True `O(s^{-2})` critical-point localization**: if `ω` is Witten-harmonic
(`d_{sf} ω = 0` and `d*_{sf} ω = 0`), `χ` is supported in `{x | δ ≤ |∇f(x)|}` (`δ > 0`), and
`M` bounds the Hessian operator (`|⟨H_f η, η⟩| ≤ M ∫ |η|²` on `χ ω`), then for every
`s ≥ 2 M / δ²`:
`∫_{𝕋ⁿ} χ² |ω|² ≤ (2 / (δ² s²)) ∫_{𝕋ⁿ} |∇χ|² |ω|²`. -/
theorem witten_critical_localization {n k : ℕ} (f χ : SmoothPeriodic n)
    {s δ M : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hs_large : 2 * M ≤ s * δ ^ 2)
    (hsupp : ∀ x, χ x ≠ 0 → δ ^ 2 ≤ gradNormSqPt f x)
    (ω : SPForm n k)
    (hd : wittenD f s k ω = 0)
    (hdstar : match k with | 0 => True | _ + 1 => wittenCodiff f s _ ω = 0)
    (hhess : -M * spFormNormSq (spMulForm χ ω) ≤
      spFormInner (spMulForm χ ω) (wittenHessOp f (spMulForm χ ω))) :
    spFormNormSq (spMulForm χ ω) ≤
      (2 / (δ ^ 2 * s ^ 2)) * spIntegral (gradNormSqPt χ * spFormPtNormSq ω) := by
  have hims := witten_ims_localization f χ s ω
  have hzero_in : ∀ {m : ℕ} (a : SPForm n m), spFormInner 0 a = 0 := fun _ => by
    simp [spFormInner, spIntegral]
  have hims0 : spFormNormSq (wittenD f s k (spMulForm χ ω)) +
      (match k with | 0 => 0 | _ + 1 => spFormNormSq (wittenCodiff f s _ (spMulForm χ ω))) =
      spIntegral (gradNormSqPt χ * spFormPtNormSq ω) := by
    cases k with
    | zero =>
      change spFormNormSq (wittenD f s 0 (spMulForm χ ω)) + 0 =
        spFormInner (wittenD f s 0 ω) (wittenD f s 0 (spMulForm (χ * χ) ω)) + 0 +
          spIntegral (gradNormSqPt χ * spFormPtNormSq ω) at hims
      have hterm0 : spFormInner (wittenD f s 0 ω) (wittenD f s 0 (spMulForm (χ * χ) ω)) = 0 := by
        rw [hd]; exact hzero_in _
      linarith [hims, hterm0]
    | succ r =>
      change spFormNormSq (wittenD f s (r + 1) (spMulForm χ ω)) +
          spFormNormSq (wittenCodiff f s r (spMulForm χ ω)) =
        spFormInner (wittenD f s (r + 1) ω) (wittenD f s (r + 1) (spMulForm (χ * χ) ω)) +
          spFormInner (wittenCodiff f s r ω) (wittenCodiff f s r (spMulForm (χ * χ) ω)) +
          spIntegral (gradNormSqPt χ * spFormPtNormSq ω) at hims
      change wittenCodiff f s r ω = 0 at hdstar
      rw [hd, hdstar, hzero_in, hzero_in, add_zero, zero_add] at hims; exact hims
  have hboch := witten_bochner_identity f s (spMulForm χ ω)
  have hgrad_lb : δ ^ 2 * spFormNormSq (spMulForm χ ω) ≤
      spIntegral (gradNormSqPt f * spFormPtNormSq (spMulForm χ ω)) := by
    rw [spFormNormSq_eq_integral_pt, ← spIntegral_smul]
    refine MeasureTheory.setIntegral_mono_on
      (spIntegral_integrable (δ ^ 2 • spFormPtNormSq (spMulForm χ ω)))
      (spIntegral_integrable (gradNormSqPt f * spFormPtNormSq (spMulForm χ ω)))
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x _ => ?_
    rw [sp_smul_apply, sp_mul_apply]
    by_cases hχx : χ x = 0
    · have h0 : spFormPtNormSq (spMulForm χ ω) x = 0 := by
        rw [spFormPtNormSq, sp_sum_apply]
        exact Finset.sum_eq_zero fun I _ => by simp [spMulForm, hχx]
      simp [h0]
    · have hpt_nn : 0 ≤ spFormPtNormSq (spMulForm χ ω) x := by
        rw [spFormPtNormSq, sp_sum_apply]
        exact Finset.sum_nonneg fun I _ => by rw [sp_mul_apply]; exact mul_self_nonneg _
      exact mul_le_mul_of_nonneg_right (hsupp x hχx) hpt_nn
  have hfree_nn : 0 ≤ spFormNormSq (spD n k (spMulForm χ ω)) +
      (match k with | 0 => 0 | _ + 1 => spFormNormSq (spCodiff n _ (spMulForm χ ω))) := by
    apply add_nonneg (spFormNormSq_nonneg _)
    cases k with | zero => exact le_rfl | succ _ => exact spFormNormSq_nonneg _
  have hmain : (1 / 2 : ℝ) * (δ ^ 2 * s ^ 2) * spFormNormSq (spMulForm χ ω) ≤
      spIntegral (gradNormSqPt χ * spFormPtNormSq ω) := by
    have h1 : s ^ 2 * (δ ^ 2 * spFormNormSq (spMulForm χ ω)) ≤
        s ^ 2 * spIntegral (gradNormSqPt f * spFormPtNormSq (spMulForm χ ω)) :=
      mul_le_mul_of_nonneg_left hgrad_lb (sq_nonneg s)
    have h2 : s * (-M * spFormNormSq (spMulForm χ ω)) ≤
        s * spFormInner (spMulForm χ ω) (wittenHessOp f (spMulForm χ ω)) :=
      mul_le_mul_of_nonneg_left hhess hs.le
    have h3 : (s * M) * spFormNormSq (spMulForm χ ω) ≤
        (1 / 2 : ℝ) * (δ ^ 2 * s ^ 2) * spFormNormSq (spMulForm χ ω) :=
      mul_le_mul_of_nonneg_right (by nlinarith [hs, hs_large]) (spFormNormSq_nonneg _)
    have hEq : spFormNormSq (spD n k (spMulForm χ ω)) +
        (match k with | 0 => 0 | _ + 1 => spFormNormSq (spCodiff n _ (spMulForm χ ω))) +
        s ^ 2 * spIntegral (gradNormSqPt f * spFormPtNormSq (spMulForm χ ω)) +
        s * spFormInner (spMulForm χ ω) (wittenHessOp f (spMulForm χ ω)) =
        spIntegral (gradNormSqPt χ * spFormPtNormSq ω) := by
      cases k with
      | zero => exact hboch.symm.trans hims0
      | succ _ => exact hboch.symm.trans hims0
    cases k with
    | zero =>
      dsimp only at hEq hfree_nn
      linarith [hEq, hfree_nn, h1, h2, h3]
    | succ r =>
      dsimp only at hEq hfree_nn
      linarith [hEq, hfree_nn, h1, h2, h3]
  have hpos : 0 < δ ^ 2 * s ^ 2 := by positivity
  rw [show (2 / (δ ^ 2 * s ^ 2)) * spIntegral (gradNormSqPt χ * spFormPtNormSq ω) =
      spIntegral (gradNormSqPt χ * spFormPtNormSq ω) / ((1 / 2 : ℝ) * (δ ^ 2 * s ^ 2)) by
    field_simp [hpos.ne']]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

end BotgeAnalysis2Lean.Frontiers
