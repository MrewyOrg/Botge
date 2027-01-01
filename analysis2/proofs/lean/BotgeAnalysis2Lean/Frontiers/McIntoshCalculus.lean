/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.McIntoshIntegrals

/-!
# McIntosh Quadratic Calculus and Abstract Kato Square-Root Theorem

Building on `BotgeAnalysis2Lean.Frontiers.McIntoshIntegrals`, this file proves:
1. The Frullani–Fubini square identity `(L₀^{-1/2})² (r⁻² (I - P_r^0)² x) = ψ_r(L₀) x`
   and the FTC bridge `bal_bridge_eq` for the Balakrishnan operators `sqrtInv0` and `sqrtBal`.
2. Bundled quadratic estimates `AKMQuadraticEstimates D` for `D = (T, B)` and `D.adjoint`.
3. Real-variable Calderón/Stieltjes functional calculus `calderonEval`, sharp quadratic-estimate
   operator-norm bound, reproducing identity `calderonEval D Q 1 = D.projKerTOrth`, Kato operators
   `kUpper` / `kLower`, and the bounded sign operator `sgnPiB` on `WithLp 2 (H₀ × H₁)`.
4. The **Abstract Kato Square-Root Theorem** `akm_abstract_kato_sqrt`: exact sesquilinear form
   identity `⟪√(L₀*) w, √(L₀) u⟫_ℂ = ⟪T w, B (T u)⟫_ℂ` and two-sided `dom(√(L₀)) = dom(T)`
   norm equivalence with explicit exact constant `16 / Real.pi` (matching
   `∫ s in Ioi 0, s ^ 2 / (1 + s ^ 2) ^ 3 = Real.pi / 16`).
-/

@[expose] public section

namespace BotgeAnalysis2Lean.Frontiers

open scoped InnerProductSpace ENNReal Topology
open Filter MeasureTheory Set

/-! ### Part 1: Frullani–Fubini square identity and FTC bridge -/

namespace AKMData

variable {H₀ H₁ : Type*}
variable [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable (D : AKMData H₀ H₁)

/-- Frullani integral identity for `D.P0` on `(ker T)ᗮ`. -/
theorem frullani_P0 {y : H₀} (hy : y ∈ D.kerTᗮ) {ρ : ℝ} (hρ : 0 < ρ)
    (hint : IntegrableOn (fun s : ℝ => s⁻¹ • (D.P0 s y - D.P0 (ρ * s) y)) (Ioi 0)) :
    ∫ s in Ioi (0 : ℝ), s⁻¹ • (D.P0 s y - D.P0 (ρ * s) y) = (Real.log ρ) • y := by
  have hci : ∀ {a b : ℝ}, 0 < a → 0 < b →
      IntervalIntegrable (fun s : ℝ => s⁻¹ • D.P0 s y) volume a b := fun {a b} ha hb => by
    have hm : 0 < min a b := lt_min ha hb
    have hcont : ContinuousOn (fun s : ℝ => s⁻¹ • D.P0 s y) (Icc (min a b) (max a b)) :=
      (continuousOn_id.inv₀ fun s (hs : s ∈ Icc (min a b) (max a b)) =>
        (lt_of_lt_of_le hm hs.1).ne').smul
        ((ContinuousLinearMap.apply ℂ H₀ y).continuous.comp_continuousOn
          (D.P0_continuousOn.mono fun s (hs : s ∈ Icc (min a b) (max a b)) =>
            lt_of_lt_of_le hm hs.1))
    rcases le_total a b with h | h
    · exact (hcont.mono (by simp [min_eq_left h, max_eq_right h])).intervalIntegrable_of_Icc h
    · exact ((hcont.mono (by simp [min_eq_right h, max_eq_left h])).intervalIntegrable_of_Icc
        h).symm
  have hI : ∀ k : ℕ, ∫ s in ((k + 1 : ℝ)⁻¹)..(k + 1 : ℝ), s⁻¹ • (D.P0 s y - D.P0 (ρ * s) y) =
      (∫ s in ((k + 1 : ℝ)⁻¹)..(ρ * (k + 1 : ℝ)⁻¹), s⁻¹ • D.P0 s y) -
        ∫ s in (k + 1 : ℝ)..(ρ * (k + 1 : ℝ)), s⁻¹ • D.P0 s y := fun k => by
    set ε := (k + 1 : ℝ)⁻¹; set R := (k + 1 : ℝ)
    have hε : 0 < ε := by positivity
    have hR : 0 < R := by positivity
    have hsub : ∫ s in ε..R, s⁻¹ • D.P0 (ρ * s) y =
        ∫ u in (ρ * ε)..(ρ * R), u⁻¹ • D.P0 u y := by
      have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ => u⁻¹ • D.P0 u y) (a := ε)
        (b := R) hρ.ne'
      calc ∫ s in ε..R, s⁻¹ • D.P0 (ρ * s) y
          = ρ • ∫ s in ε..R, (ρ * s)⁻¹ • D.P0 (ρ * s) y := by
              rw [← intervalIntegral.integral_smul]
              exact intervalIntegral.integral_congr fun s _ => by
                rw [mul_inv, smul_smul, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
        _ = ρ • ρ⁻¹ • ∫ u in (ρ * ε)..(ρ * R), u⁻¹ • D.P0 u y := by rw [h]
        _ = ∫ u in (ρ * ε)..(ρ * R), u⁻¹ • D.P0 u y := by
              rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    have hci_m : IntervalIntegrable (fun s : ℝ => s⁻¹ • D.P0 (ρ * s) y) volume ε R := by
      have h1 := ((hci (mul_pos hρ hε) (mul_pos hρ hR)).comp_mul_left (c := ρ)).smul ρ
      simp only [mul_div_cancel_left₀ _ hρ.ne'] at h1
      exact h1.congr fun s _ => by
        change ρ • (ρ * s)⁻¹ • D.P0 (ρ * s) y = s⁻¹ • D.P0 (ρ * s) y
        rw [mul_inv, smul_smul, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    rw [show ∫ s in ε..R, s⁻¹ • (D.P0 s y - D.P0 (ρ * s) y) =
        (∫ s in ε..R, s⁻¹ • D.P0 s y) - ∫ u in (ρ * ε)..(ρ * R), u⁻¹ • D.P0 u y by
        rw [← hsub, ← intervalIntegral.integral_sub (hci hε hR) hci_m]
        exact intervalIntegral.integral_congr fun _ _ => smul_sub _ _ _,
      ← intervalIntegral.integral_add_adjacent_intervals (hci hε (mul_pos hρ hε))
          (hci (mul_pos hρ hε) hR),
      ← intervalIntegral.integral_add_adjacent_intervals (hci (mul_pos hρ hε) hR)
          (hci hR (mul_pos hρ hR))]; abel
  have hwin : ∀ {a : ℝ} {g : ℝ → H₀} {δ : ℝ}, 0 < a → 0 ≤ δ →
      ContinuousOn g (uIcc a (ρ * a)) → (∀ s ∈ uIcc a (ρ * a), ‖g s‖ ≤ δ) →
      ‖∫ s in a..(ρ * a), s⁻¹ • g s‖ ≤ |Real.log ρ| * δ := fun {a g δ} ha hδ hcg hg => by
    have hlog := integral_inv_of_pos ha (mul_pos hρ ha); rw [mul_div_cancel_right₀ ρ ha.ne'] at hlog
    have hle : ∀ {p q : ℝ}, 0 < p → p ≤ q → ContinuousOn g (Icc p q) →
        (∀ s ∈ Icc p q, ‖g s‖ ≤ δ) →
        ‖∫ s in p..q, s⁻¹ • g s‖ ≤ (∫ s in p..q, s⁻¹) * δ := fun {p q} hp hpq hcp hgp => by
      refine (intervalIntegral.norm_integral_le_integral_norm hpq).trans ?_
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_on hpq
        (((continuousOn_id.inv₀ fun s (hs : s ∈ Icc p q) => (lt_of_lt_of_le hp hs.1).ne').smul
          hcp).norm.intervalIntegrable_of_Icc hpq)
        (((continuousOn_id.inv₀ fun s (hs : s ∈ Icc p q) =>
          (lt_of_lt_of_le hp hs.1).ne').mul_const δ).intervalIntegrable_of_Icc hpq)
        fun s hs => by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (lt_of_lt_of_le hp hs.1).le)]
          exact mul_le_mul_of_nonneg_left (hgp s hs) (inv_nonneg.mpr (lt_of_lt_of_le hp hs.1).le)
    rcases le_total a (ρ * a) with h | h
    · have h1 := hle ha h (uIcc_of_le h ▸ hcg) (uIcc_of_le h ▸ hg)
      rw [hlog] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hδ)
    · rw [intervalIntegral.integral_symm, norm_neg]
      have h1 := hle (mul_pos hρ ha) h (uIcc_of_ge h ▸ hcg) (uIcc_of_ge h ▸ hg)
      have hlog' : ∫ x in (ρ * a)..a, x⁻¹ = -Real.log ρ := by
        rw [intervalIntegral.integral_symm, hlog]
      rw [hlog'] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (neg_le_abs _) hδ)
  have hPc : ∀ (a : ℝ), 0 < a → ContinuousOn (fun s : ℝ => D.P0 s y) (uIcc a (ρ * a)) :=
    fun a ha => (ContinuousLinearMap.apply ℂ H₀ y).continuous.comp_continuousOn
      (D.P0_continuousOn.mono fun s hs => by
        rcases le_total a (ρ * a) with h | h
        · exact lt_of_lt_of_le ha (uIcc_of_le h ▸ hs).1
        · exact lt_of_lt_of_le (mul_pos hρ ha) (uIcc_of_ge h ▸ hs).1)
  have hRHS1 : Tendsto (fun k : ℕ =>
      ∫ s in ((k + 1 : ℝ)⁻¹)..(ρ * (k + 1 : ℝ)⁻¹), s⁻¹ • D.P0 s y)
      atTop (𝓝 ((Real.log ρ) • y)) := by
    rw [Metric.tendsto_nhds]; intro ε hε; let δ := ε / (|Real.log ρ| + 1)
    obtain ⟨η, hη, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (D.tendsto_P0_zero y) δ (by positivity)
    obtain ⟨k0, hk0⟩ := exists_nat_gt (max 1 ρ / η)
    filter_upwards [eventually_ge_atTop k0] with k hk
    set a := (k + 1 : ℝ)⁻¹; have ha : 0 < a := by positivity
    have hinv_int : IntervalIntegrable (fun s : ℝ => s⁻¹ • y) volume a (ρ * a) := by
      have h1 : ∀ {p q : ℝ}, 0 < p → p ≤ q →
          IntervalIntegrable (fun s : ℝ => s⁻¹ • y) volume p q := fun {p q} hp hpq =>
        ((continuousOn_id.inv₀ fun s (hs : s ∈ Icc p q) =>
          (lt_of_lt_of_le hp hs.1).ne').smul continuousOn_const).intervalIntegrable_of_Icc hpq
      rcases le_total a (ρ * a) with h | h
      · exact h1 ha h
      · exact (h1 (mul_pos hρ ha) h).symm
    rw [dist_eq_norm, show (Real.log ρ) • y = ∫ s in a..(ρ * a), s⁻¹ • y by
      rw [intervalIntegral.integral_smul_const, integral_inv_of_pos ha (mul_pos hρ ha),
        mul_div_cancel_right₀ ρ ha.ne'],
      ← intervalIntegral.integral_sub (hci ha (mul_pos hρ ha)) hinv_int,
      show (∫ s in a..(ρ * a), s⁻¹ • D.P0 s y - s⁻¹ • y) =
        ∫ s in a..(ρ * a), s⁻¹ • (D.P0 s y - y) from
        intervalIntegral.integral_congr fun _ _ => (smul_sub _ _ _).symm]
    have hbound : ‖∫ s in a..(ρ * a), s⁻¹ • (D.P0 s y - y)‖ ≤ |Real.log ρ| * δ :=
      hwin ha (by positivity) ((hPc a ha).sub continuousOn_const) fun s hs => by
        have hs0 : 0 < s := by
          rcases le_total a (ρ * a) with h | h
          · exact lt_of_lt_of_le ha (uIcc_of_le h ▸ hs).1
          · exact lt_of_lt_of_le (mul_pos hρ ha) (uIcc_of_ge h ▸ hs).1
        have hhi : s < η := by
          have hm : s ≤ max 1 ρ * a := by
            rcases le_total a (ρ * a) with h | h
            · exact (uIcc_of_le h ▸ hs).2.trans
                (mul_le_mul_of_nonneg_right (le_max_right 1 ρ) ha.le)
            · exact (uIcc_of_ge h ▸ hs).2.trans
                (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 ρ) ha.le)
          have hkc : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hdiv : max 1 ρ / η < (k + 1 : ℝ) := by linarith
          rw [div_lt_iff₀ hη] at hdiv
          calc s ≤ max 1 ρ / (k + 1 : ℝ) := by simpa [a, div_eq_mul_inv] using hm
            _ < η := by rw [div_lt_iff₀ (by positivity : 0 < (k + 1 : ℝ))]; linarith
        have hlt_s := hlt hs0 (by simpa [Real.dist_eq, abs_of_pos hs0] using hhi)
        rw [dist_eq_norm] at hlt_s
        exact hlt_s.le
    have hlt_eps : |Real.log ρ| * δ < ε := by
      have : |Real.log ρ| * δ < (|Real.log ρ| + 1) * δ :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      rwa [show (|Real.log ρ| + 1) * δ = ε from mul_div_cancel₀ ε (by positivity)] at this
    exact lt_of_le_of_lt hbound hlt_eps
  have hRHS2 : Tendsto (fun k : ℕ =>
      ∫ s in (k + 1 : ℝ)..(ρ * (k + 1 : ℝ)), s⁻¹ • D.P0 s y) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε; let δ := ε / (|Real.log ρ| + 1)
    obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.mp (D.tendsto_P0_atTop_of_mem_orth hy)
      δ (by positivity)
    filter_upwards [eventually_ge_atTop (Nat.ceil (max M0 1 / min 1 ρ))] with k hk
    set R := (k + 1 : ℝ); have hR : 0 < R := by positivity
    rw [dist_zero_right]
    have hbound : ‖∫ s in R..(ρ * R), s⁻¹ • D.P0 s y‖ ≤ |Real.log ρ| * δ :=
      hwin hR (by positivity) (hPc R hR) fun s hs => by
        have hlo : M0 ≤ s := by
          have hm : min 1 ρ * R ≤ s := by
            rcases le_total R (ρ * R) with h | h
            · have hle1 : min 1 ρ * R ≤ R := by
                have := mul_le_mul_of_nonneg_right (min_le_left 1 ρ) hR.le
                linarith
              exact hle1.trans (uIcc_of_le h ▸ hs).1
            · exact (mul_le_mul_of_nonneg_right (min_le_right 1 ρ) hR.le).trans
                (uIcc_of_ge h ▸ hs).1
          have hdiv : max M0 1 / min 1 ρ ≤ R := by
            have := Nat.le_ceil (max M0 1 / min 1 ρ)
            have h2 : (Nat.ceil (max M0 1 / min 1 ρ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          rw [div_le_iff₀ (lt_min zero_lt_one hρ)] at hdiv
          exact (le_max_left M0 1).trans (by linarith)
        have hM0_s := hM0 s hlo
        rw [dist_zero_right] at hM0_s
        exact hM0_s.le
    have hlt_eps : |Real.log ρ| * δ < ε := by
      have : |Real.log ρ| * δ < (|Real.log ρ| + 1) * δ :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      rwa [show (|Real.log ρ| + 1) * δ = ε from mul_div_cancel₀ ε (by positivity)] at this
    exact lt_of_le_of_lt hbound hlt_eps
  have hRHS_lim : Tendsto (fun k : ℕ =>
      (∫ s in ((k + 1 : ℝ)⁻¹)..(ρ * (k + 1 : ℝ)⁻¹), s⁻¹ • D.P0 s y) -
        ∫ s in (k + 1 : ℝ)..(ρ * (k + 1 : ℝ)), s⁻¹ • D.P0 s y) atTop (𝓝 ((Real.log ρ) • y)) := by
    simpa using hRHS1.sub hRHS2
  exact tendsto_nhds_unique (tendsto_interval_Ioi hint) (hRHS_lim.congr fun k => (hI k).symm)

/-- Exact Frullani–Fubini square identity: `(L₀^{-1/2})² (r⁻² (I - P_r^0)² x) = ψ_r(L₀) x`. -/
theorem sqrtInv0_sq_eq {r : ℝ} (hr : 0 < r) (x : H₀) :
    D.sqrtInv0 (D.sqrtInv0 ((r ^ 2)⁻¹ • (((ContinuousLinearMap.id ℂ H₀ - D.P0 r) ^ 2) x))) =
      D.psi0 r x := by
  let w := (ContinuousLinearMap.id ℂ H₀ - D.P0 r) x
  let y := D.P0 r w; let z := (r ^ 2)⁻¹ • (ContinuousLinearMap.id ℂ H₀ - D.P0 r) w
  rw [show (r ^ 2)⁻¹ • (((ContinuousLinearMap.id ℂ H₀ - D.P0 r) ^ 2) x) = z by
    simp only [z, w, sq]; rfl]
  have hres : ∀ {s t : ℝ}, 0 < s → 0 < t → t ≠ s →
      D.P0 s (D.P0 t z) = ((t ^ 2 - s ^ 2)⁻¹ : ℝ) • (D.P0 s y - D.P0 t y) :=
    fun {s t} hs ht hne => by
      have hpt : ∀ {q : ℝ}, 0 < q → (q ^ 2 : ℂ) • D.P0 q z = y - D.P0 q y := fun {q} hq => by
        have hq_eq := congrArg (fun T : H₀ →L[ℂ] H₀ => T w) (D.P0_comp_one_sub_P0_eq hq.ne' hr.ne')
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          sub_apply, ContinuousLinearMap.id_apply, map_sub] at hq_eq
        change (q ^ 2 : ℂ) • D.P0 q ((r ^ 2)⁻¹ • (w - D.P0 r w)) = _
        rw [rsmul_eq_csmul' (r ^ 2)⁻¹, map_smul, smul_smul, Complex.ofReal_inv,
          mul_smul, ← Complex.ofReal_inv, ← rsmul_eq_csmul' (r ^ 2)⁻¹, map_sub, hq_eq,
          rsmul_eq_csmul', smul_smul,
          show (q ^ 2 : ℂ) * ((q ^ 2)⁻¹ : ℝ) = 1 by
            rw [← Complex.ofReal_pow q 2, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (pow_ne_zero 2 hq.ne'),
              Complex.ofReal_one], one_smul]
        change D.P0 r w - D.P0 r (D.P0 q w) = _
        rw [show D.P0 r (D.P0 q w) = D.P0 q (D.P0 r w) from
          congrArg (fun T : H₀ →L[ℂ] H₀ => T w) (D.P0_comm r q)]
      have h1 : ((t ^ 2 - s ^ 2 : ℝ) : ℂ) • D.P0 s (D.P0 t z) = D.P0 s y - D.P0 t y := by
        have hrid := congrArg (fun T : H₀ →L[ℂ] H₀ => T z) (D.P0_resolvent_id t s)
        have hc := congrArg (fun T : H₀ →L[ℂ] H₀ => T z) (D.P0_comm t s)
        simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.comp_apply] at hrid hc
        rw [hc] at hrid; rw [← hrid, hpt ht, hpt hs]; abel
      have h2 := congrArg (((t ^ 2 - s ^ 2)⁻¹ : ℝ) • ·) h1
      rw [rsmul_eq_csmul', smul_smul] at h2
      have hsc : (((t ^ 2 - s ^ 2)⁻¹ : ℝ) : ℂ) * ((t ^ 2 - s ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by intro h; exact hne (by nlinarith)),
          Complex.ofReal_one]
      rw [hsc, one_smul] at h2
      exact h2
  have hnorm_st : ∀ {s t : ℝ}, 0 < s → 0 < t →
      ‖D.P0 s (D.P0 t z)‖ ≤ ((r ^ 2)⁻¹ * (4 + 16 * r ^ 2) ^ 2 * ‖x‖) *
        ((1 + s ^ 2)⁻¹ * (1 + t ^ 2)⁻¹) := fun {s t} hs ht => by
    have hEq : D.P0 s (D.P0 t z) = (r ^ 2)⁻¹ •
        ((D.P0 s).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 r))
          (((D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 r)) x) := by
      have hsm : ∀ (q : ℝ) (a : ℝ) (v : H₀), D.P0 q (a • v) = a • D.P0 q v := fun q a v => by
        rw [rsmul_eq_csmul', map_smul, ← rsmul_eq_csmul']
      simp only [z, w, hsm, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, map_sub]
      have htr := fun a => congrArg (fun T : H₀ →L[ℂ] H₀ => T a) (D.P0_comm t r)
      simp only [ContinuousLinearMap.comp_apply] at htr
      congr 1; congr 1
      · rw [htr x]
      · rw [htr (D.P0 r x)]
    rw [hEq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := (ContinuousLinearMap.le_opNorm
        ((D.P0 s).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 r))
        (((D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 r)) x)).trans
      (mul_le_mul (D.norm_P0_comp_one_sub_P0_le hr hs)
        ((ContinuousLinearMap.le_opNorm
            ((D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 r)) x).trans
          (mul_le_mul (D.norm_P0_comp_one_sub_P0_le hr ht) le_rfl (norm_nonneg x) (by positivity)))
        (norm_nonneg _) (by positivity))
    calc (r ^ 2)⁻¹ * ‖((D.P0 s).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 r))
            (((D.P0 t).comp (ContinuousLinearMap.id ℂ H₀ - D.P0 r)) x)‖
        ≤ (r ^ 2)⁻¹ * ((4 + 16 * r ^ 2) / (1 + s ^ 2) *
            ((4 + 16 * r ^ 2) / (1 + t ^ 2) * ‖x‖)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((r ^ 2)⁻¹ * (4 + 16 * r ^ 2) ^ 2 * ‖x‖) * ((1 + s ^ 2)⁻¹ * (1 + t ^ 2)⁻¹) := by ring
  let μ := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ × ℝ → H₀ := fun p =>
    ((p.2 ^ 2 - 1)⁻¹ : ℝ) • (p.1⁻¹ • (D.P0 p.1 y - D.P0 (p.2 * p.1) y))
  have hK_eq : ∀ {s ρ : ℝ}, 0 < s → 0 < ρ → ρ ≠ 1 → K (s, ρ) = s • D.P0 s (D.P0 (ρ * s) z) :=
    fun {s ρ} hs hρ h1 => by
      rw [hres hs (mul_pos hρ hs) (fun h => h1 (by nlinarith))]; simp only [K, smul_smul]; congr 1
      have hne : ρ ^ 2 - 1 ≠ 0 := by
        intro h; rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with h' | h'
        · exact h1 h'
        · linarith
      rw [show (ρ * s) ^ 2 - s ^ 2 = s ^ 2 * (ρ ^ 2 - 1) by ring]
      field_simp [hs.ne', hne]
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    let U : Set (ℝ × ℝ) := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) \ {p : ℝ × ℝ | p.2 = 1}
    have hU : MeasurableSet U :=
      (measurableSet_Ioi.prod measurableSet_Ioi).diff (measurableSet_eq_fun measurable_snd
        measurable_const)
    have hKc : ContinuousOn K U :=
      ((continuousOn_snd.pow 2 |>.sub continuousOn_const).inv₀ fun p (hp : p ∈ U) =>
        fun h => by
          rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with h' | h'
          · exact hp.2 h'
          · have : 0 < p.2 := hp.1.2; linarith).smul
        ((continuousOn_fst.inv₀ fun p (hp : p ∈ U) => hp.1.1.ne').smul
          (((ContinuousLinearMap.apply ℂ H₀ y).continuous.comp_continuousOn
              (D.P0_continuousOn.comp continuousOn_fst fun _ (hp : _ ∈ U) => hp.1.1)).sub
            ((ContinuousLinearMap.apply ℂ H₀ y).continuous.comp_continuousOn
              (D.P0_continuousOn.comp (continuousOn_snd.mul continuousOn_fst)
                fun _ (hp : _ ∈ U) => mul_pos hp.1.2 hp.1.1))))
    have hae : ∀ᵐ p ∂(μ.prod μ), p ∈ U := by
      have hprod : μ.prod μ = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
        Measure.prod_restrict _ _
      rw [hprod, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
      have hnull : (volume.prod volume : Measure (ℝ × ℝ)) (univ ×ˢ {(1 : ℝ)}) = 0 := by
        rw [Measure.prod_prod, measure_singleton, mul_zero]
      have hsub : {p : ℝ × ℝ | ¬(p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) → p ∈ U)} ⊆
          univ ×ˢ {(1 : ℝ)} := fun p hp =>
        ⟨Set.mem_univ _, by change p.2 = 1; by_contra hne; exact hp fun h0 => ⟨h0, hne⟩⟩
      exact measure_mono_null hsub hnull
    have hmeasU : AEStronglyMeasurable K ((μ.prod μ).restrict U) :=
      hKc.aestronglyMeasurable hU
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at hmeasU
  have hK_int1 : ∀ᵐ s ∂μ, Integrable (fun ρ : ℝ => K (s, ρ)) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hdom0 : IntegrableOn (fun ρ : ℝ => (1 + (s * ρ) ^ 2)⁻¹) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => (1 + t ^ 2)⁻¹) 0 hs).mpr
        (by simpa [mul_zero] using integrableOn_Ioi_inv_one_add_sq')
    have hdom : IntegrableOn (fun ρ : ℝ =>
        (s * ((r ^ 2)⁻¹ * (4 + 16 * r ^ 2) ^ 2 * ‖x‖ * (1 + s ^ 2)⁻¹)) *
          (1 + (s * ρ) ^ 2)⁻¹) (Ioi 0) :=
      Integrable.const_mul hdom0 _
    have hK_slice_meas : AEStronglyMeasurable (fun ρ : ℝ => K (s, ρ)) μ := by
      let V : Set ℝ := Ioi (0 : ℝ) \ {(1 : ℝ)}
      have hV : MeasurableSet V := measurableSet_Ioi.diff (measurableSet_singleton 1)
      have hVc : ContinuousOn (fun ρ : ℝ => K (s, ρ)) V :=
        ((continuousOn_id.pow 2 |>.sub continuousOn_const).inv₀ fun ρ (hρ : ρ ∈ V) =>
          fun h => by
            rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with h' | h'
            · exact hρ.2 h'
            · have : 0 < ρ := hρ.1; dsimp at h'; linarith).smul
          ((continuousOn_const (c := s⁻¹)).smul
            ((continuousOn_const (c := D.P0 s y)).sub
              ((ContinuousLinearMap.apply ℂ H₀ y).continuous.comp_continuousOn
                (D.P0_continuousOn.comp (continuousOn_id.mul continuousOn_const)
                  fun ρ (hρ : ρ ∈ V) => mul_pos hρ.1 hs))))
      have hV_ae : ∀ᵐ ρ ∂μ, ρ ∈ V := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine measure_mono_null (fun ρ hρ => ?_) (measure_singleton (1 : ℝ))
        change ρ = 1
        by_contra hne
        exact hρ fun h0 => ⟨h0, hne⟩
      have h := hVc.aestronglyMeasurable (μ := μ) hV
      rwa [Measure.restrict_eq_self_of_ae_mem hV_ae] at h
    refine hdom.mono' hK_slice_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)))] with ρ hρ h1
    rw [hK_eq hs hρ h1, norm_smul, Real.norm_of_nonneg hs.le]
    have hb := hnorm_st hs (mul_pos hρ hs)
    have hs0 : 0 ≤ s := hs.le
    have hmul := mul_le_mul_of_nonneg_left hb hs0
    calc s * ‖D.P0 s (D.P0 (ρ * s) z)‖
        ≤ s * (((r ^ 2)⁻¹ * (4 + 16 * r ^ 2) ^ 2 * ‖x‖) *
            ((1 + s ^ 2)⁻¹ * (1 + (ρ * s) ^ 2)⁻¹)) := hmul
      _ = (s * ((r ^ 2)⁻¹ * (4 + 16 * r ^ 2) ^ 2 * ‖x‖ * (1 + s ^ 2)⁻¹)) *
            (1 + (s * ρ) ^ 2)⁻¹ := by rw [mul_comm ρ s]; ring
  have hK_int2 : Integrable (fun s : ℝ => ∫ ρ : ℝ, ‖K (s, ρ)‖ ∂μ) μ :=
    (integrableOn_Ioi_inv_one_add_sq'.const_mul
      (((r ^ 2)⁻¹ * (4 + 16 * r ^ 2) ^ 2 * ‖x‖) * (Real.pi / 2))).mono'
      hK_meas.norm.integral_prod_right' (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have heq_t : ∫ ρ in Ioi (0 : ℝ), ‖K (s, ρ)‖ = ∫ t in Ioi (0 : ℝ), ‖D.P0 s (D.P0 t z)‖ := by
          have h := integral_comp_mul_left_Ioi (fun t : ℝ => ‖D.P0 s (D.P0 t z)‖) 0 hs
          simp only [mul_zero, smul_eq_mul] at h
          calc ∫ ρ in Ioi (0 : ℝ), ‖K (s, ρ)‖
              = ∫ ρ in Ioi (0 : ℝ), s * ‖D.P0 s (D.P0 (s * ρ) z)‖ :=
                  setIntegral_congr_ae measurableSet_Ioi (by
                    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with ρ h1 hρ
                    rw [hK_eq hs hρ h1, norm_smul, Real.norm_of_nonneg hs.le, mul_comm s ρ])
            _ = s * ∫ ρ in Ioi (0 : ℝ), ‖D.P0 s (D.P0 (s * ρ) z)‖ := integral_const_mul _ _
            _ = s * (s⁻¹ * ∫ t in Ioi (0 : ℝ), ‖D.P0 s (D.P0 t z)‖) := by rw [h]
            _ = ∫ t in Ioi (0 : ℝ), ‖D.P0 s (D.P0 t z)‖ := by
                  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq_t]
        let Cs : ℝ := (r ^ 2)⁻¹ * (4 + 16 * r ^ 2) ^ 2 * ‖x‖ * (1 + s ^ 2)⁻¹
        calc ∫ t in Ioi (0 : ℝ), ‖D.P0 s (D.P0 t z)‖
            ≤ ∫ t in Ioi (0 : ℝ), Cs * (1 + t ^ 2)⁻¹ :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (integrableOn_Ioi_inv_one_add_sq'.const_mul Cs)
                (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
                  simpa [Cs, mul_assoc] using hnorm_st hs ht)
          _ = (((r ^ 2)⁻¹ * (4 + 16 * r ^ 2) ^ 2 * ‖x‖) * (Real.pi / 2)) * (1 + s ^ 2)⁻¹ := by
              rw [integral_const_mul, integral_Ioi_inv_one_add_sq]
              simp only [Real.arctan_zero, sub_zero, Cs]; ring)
  have hK_int : Integrable K (μ.prod μ) :=
    (integrable_prod_iff hK_meas).mpr ⟨hK_int1, hK_int2⟩
  have htz_int : IntegrableOn (fun t : ℝ => D.P0 t z) (Ioi 0) :=
    IntegrableOn.congr_fun ((D.integrableOn_P0_one_sub_P0 hr w).smul (r ^ 2)⁻¹)
      (fun t _ => by simp only [z, rsmul_eq_csmul', map_smul]; rfl) measurableSet_Ioi
  calc D.sqrtInv0 (D.sqrtInv0 z)
      = (2 / Real.pi) ^ 2 • ∫ s in Ioi (0 : ℝ), D.P0 s (∫ t in Ioi (0 : ℝ), D.P0 t z) := by
          have hsm : ∀ (s : ℝ) (v : H₀), D.P0 s ((2 / Real.pi) • v) = (2 / Real.pi) • D.P0 s v :=
            fun s v => by rw [rsmul_eq_csmul', map_smul, ← rsmul_eq_csmul']
          simp only [sqrtInv0, hsm, integral_smul, smul_smul, ← sq]
    _ = (2 / Real.pi) ^ 2 • ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), D.P0 s (D.P0 t z) := by
          congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun s _ =>
            ((D.P0 s).integral_comp_comm htz_int).symm
    _ = (2 / Real.pi) ^ 2 • ∫ s in Ioi (0 : ℝ), ∫ ρ in Ioi (0 : ℝ), K (s, ρ) := by
          congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          have h := integral_comp_mul_left_Ioi (fun t : ℝ => D.P0 s (D.P0 t z)) 0 hs
          simp only [mul_zero] at h
          calc ∫ t in Ioi (0 : ℝ), D.P0 s (D.P0 t z)
              = s • s⁻¹ • ∫ t in Ioi (0 : ℝ), D.P0 s (D.P0 t z) := by
                  rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
            _ = s • ∫ ρ in Ioi (0 : ℝ), D.P0 s (D.P0 (s * ρ) z) := by rw [h]
            _ = ∫ ρ in Ioi (0 : ℝ), K (s, ρ) := by
                  rw [← integral_smul]
                  refine setIntegral_congr_ae measurableSet_Ioi ?_
                  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with ρ h1 hρ
                  rw [mul_comm s ρ]; exact (hK_eq hs hρ h1).symm
    _ = (2 / Real.pi) ^ 2 • ∫ ρ in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), K (s, ρ) := by
          congr 1; exact integral_integral_swap hK_int
    _ = (2 / Real.pi) ^ 2 • ∫ ρ in Ioi (0 : ℝ), (Real.log ρ / (ρ ^ 2 - 1)) • y := by
          congr 1; refine setIntegral_congr_ae measurableSet_Ioi ?_
          have hρ_ae : ∀ᵐ ρ ∂volume, ρ ∈ Ioi (0 : ℝ) → Integrable (fun s => K (s, ρ)) μ :=
            (ae_restrict_iff' measurableSet_Ioi).mp hK_int.prod_left_ae
          filter_upwards [hρ_ae,
            compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with ρ hρ h1 hρ0
          have hne : ρ ^ 2 - 1 ≠ 0 := by
            intro h; rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with h' | h'
            · exact h1 h'
            · have : 0 < ρ := hρ0; linarith
          have hρ_int : IntegrableOn (fun s : ℝ => s⁻¹ • (D.P0 s y - D.P0 (ρ * s) y)) (Ioi 0) :=
            IntegrableOn.congr_fun ((hρ hρ0).smul (ρ ^ 2 - 1))
              (fun s _ => by
                change (ρ ^ 2 - 1) • ((ρ ^ 2 - 1)⁻¹ • (s⁻¹ • (D.P0 s y - D.P0 (ρ * s) y))) = _
                rw [smul_smul, mul_inv_cancel₀ hne, one_smul])
              measurableSet_Ioi
          change ∫ s in Ioi (0 : ℝ), (ρ ^ 2 - 1)⁻¹ • (s⁻¹ • (D.P0 s y - D.P0 (ρ * s) y)) = _
          rw [integral_smul, D.frullani_P0 (show y ∈ D.kerTᗮ from D.psi0_mem_kerTOrth r x) hρ0
            hρ_int, smul_smul, div_eq_inv_mul]
    _ = y := by
          rw [integral_smul_const, integral_Ioi_log_div_sq_sub_one, smul_smul,
            show (2 / Real.pi) ^ 2 * (Real.pi ^ 2 / 4) = 1 by field_simp [Real.pi_ne_zero]; ring,
            one_smul]

/-- FTC bridge identity: `∫₀^∞ t⁻² (P_r x - P_t P_r x) = 8 ∫₀^∞ t⁻² ψ_t (P_r x - P_t P_r x)`. -/
theorem bal_bridge_eq {r : ℝ} (hr : 0 < r) (x : H₀) :
    ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ • (D.P0 r x - D.P0 t (D.P0 r x)) =
      (8 : ℝ) • ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ • D.psi0 t (D.P0 r x - D.P0 t (D.P0 r x)) := by
  let y := D.P0 r x
  let f1 : ℝ → H₀ := fun t => (t ^ 2)⁻¹ • (y - D.P0 t y)
  let f2 : ℝ → H₀ := fun t => (t ^ 2)⁻¹ • D.psi0 t (y - D.P0 t y)
  have h1 : IntegrableOn f1 (Ioi 0) := D.integrableOn_bal_P0 hr x
  have h2 : IntegrableOn f2 (Ioi 0) := (h1.norm.const_mul 2).mono'
    ((((continuousOn_id.pow 2).inv₀ fun t (ht : t ∈ Ioi (0 : ℝ)) =>
        pow_ne_zero 2 (ne_of_gt ht)).smul
      (D.psi0_continuousOn.clm_apply (continuousOn_const.sub
        ((ContinuousLinearMap.apply ℂ H₀ y).continuous.comp_continuousOn D.P0_continuousOn))))
      |>.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by
      simp only [f2, f1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg t))]
      have hψ := (ContinuousLinearMap.le_opNorm (D.psi0 t) (y - D.P0 t y)).trans
        (mul_le_mul_of_nonneg_right (D.norm_psi0_le t) (norm_nonneg _))
      have hinv : 0 ≤ (t ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg t)
      nlinarith)
  let F : ℝ → H₀ := fun t => t⁻¹ • ((2 : ℝ) • (D.P0 t y - D.P0 t (D.P0 t y)) - (y - D.P0 t y))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (f1 t - (8 : ℝ) • f2 t) t := fun t ht => by
    have hP0 := D.hasDerivAt_P0 ht
    have hP : HasDerivAt (fun s => D.P0 s y) ((-(2 / t) : ℝ) • D.psi0 t y) t :=
      (((ContinuousLinearMap.apply ℂ H₀ y).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t hP0
    have hPP0 := hasDerivAt_clm_compC hP0 hP0
    have hPP : HasDerivAt (fun s => D.P0 s (D.P0 s y))
        ((((D.P0 t).comp ((-(2 / t) : ℝ) • D.psi0 t) +
          ((-(2 / t) : ℝ) • D.psi0 t).comp (D.P0 t)) y)) t :=
      (((ContinuousLinearMap.apply ℂ H₀ y).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t hPP0
    have hF' := (hasDerivAt_inv ht.ne').smul
      (((hP.sub hPP).const_smul (2 : ℝ)).sub (hP.const_sub y))
    refine hF'.congr_deriv ?_
    have hsm : ∀ (a : ℝ) (v : H₀), D.P0 t (a • v) = a • D.P0 t v := fun a v => by
      rw [rsmul_eq_csmul', map_smul, ← rsmul_eq_csmul']
    simp only [f1, f2, psi0, ContinuousLinearMap.comp_apply, sub_apply,
      add_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, hsm,
      smul_sub, smul_add, smul_smul]
    have ht0 : t ≠ 0 := ht.ne'
    let v0 : H₀ := y
    let v1 : H₀ := D.P0 t y
    let v2 : H₀ := D.P0 t (D.P0 t y)
    let v3 : H₀ := D.P0 t (D.P0 t (D.P0 t y))
    have hL : t⁻¹ • ((2 : ℝ) • ((-(2 / t)) • (v1 - v2) -
          ((-(2 / t)) • (v2 - v3) + (-(2 / t)) • (v2 - v3))) -
          -((-(2 / t)) • (v1 - v2))) +
        -(t ^ 2)⁻¹ • ((2 : ℝ) • (v1 - v2) - (v0 - v1)) =
      (t ^ 2)⁻¹ • ((1 : ℝ) • v0 + (-9 : ℝ) • v1 + (16 : ℝ) • v2 + (-8 : ℝ) • v3) := by
      simp only [smul_sub, smul_add, smul_neg, smul_smul]
      have h1 : t⁻¹ * (2 * -(2 / t)) = -4 * (t ^ 2)⁻¹ := by field_simp [ht0]; ring
      have h2 : t⁻¹ * -(2 / t) = -2 * (t ^ 2)⁻¹ := by field_simp [ht0]
      have h3 : (-(t ^ 2)⁻¹ * 2 : ℝ) = -2 * (t ^ 2)⁻¹ := by ring
      have h4 : (-(t ^ 2)⁻¹ : ℝ) = -1 * (t ^ 2)⁻¹ := by ring
      rw [h1, h2, h3, h4]
      module
    have hR : (t ^ 2)⁻¹ • (v0 - v1) - (8 : ℝ) • (t ^ 2)⁻¹ • ((v1 - v2) - (v2 - v3)) =
      (t ^ 2)⁻¹ • ((1 : ℝ) • v0 + (-9 : ℝ) • v1 + (16 : ℝ) • v2 + (-8 : ℝ) • v3) := by
      simp only [smul_sub, smul_add, smul_smul]; module
    simpa only [v0, v1, v2, v3, Pi.sub_apply, Pi.smul_apply, smul_sub, smul_add, smul_neg,
      smul_smul] using hL.trans hR.symm
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (a := fun t : ℝ => t * ((r ^ 2)⁻¹ * (6 * ‖x‖))) (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hy_sub : y - D.P0 t y = (t ^ 2 / r ^ 2) •
          D.P0 t ((ContinuousLinearMap.id ℂ H₀ - D.P0 r) x) := by
        have h := congrArg (fun T : H₀ →L[ℂ] H₀ => T x) (D.P0_comp_one_sub_P0_eq hr.ne' ht.1.ne')
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          sub_apply, ContinuousLinearMap.id_apply, map_sub] at h
        have h2 := congrArg ((t ^ 2 : ℝ) • ·) h
        rw [smul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 ht.1.ne'), one_smul] at h2
        have hc := congrArg (fun T : H₀ →L[ℂ] H₀ => T x) (D.P0_comm r t)
        simp only [ContinuousLinearMap.comp_apply] at hc
        rw [hc] at h2
        simpa [div_eq_mul_inv, y] using h2
      have hEq : F t = t • (r ^ 2)⁻¹ •
          ((2 : ℝ) • D.P0 t (D.P0 t ((ContinuousLinearMap.id ℂ H₀ - D.P0 r) x)) -
            D.P0 t ((ContinuousLinearMap.id ℂ H₀ - D.P0 r) x)) := by
        have hsm : ∀ (a : ℝ) (v : H₀), D.P0 t (a • v) = a • D.P0 t v := fun a v => by
          rw [rsmul_eq_csmul', map_smul, ← rsmul_eq_csmul']
        have hc1 : t⁻¹ * 2 * (t ^ 2 / r ^ 2) = t * ((r ^ 2)⁻¹ * 2) := by
          field_simp [ht.1.ne', hr.ne']
        have hc2 : t⁻¹ * (t ^ 2 / r ^ 2) = t * (r ^ 2)⁻¹ := by
          field_simp [ht.1.ne', hr.ne']
        simp only [F, ← map_sub, smul_sub, smul_smul]
        rw [show t⁻¹ • y - t⁻¹ • D.P0 t y = t⁻¹ • (y - D.P0 t y) from (smul_sub _ _ _).symm,
          hy_sub, hsm, smul_smul, smul_smul, hc1, hc2]
      rw [hEq, norm_smul, Real.norm_of_nonneg ht.1.le, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
      have hid : ‖ContinuousLinearMap.id ℂ H₀‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hsub : ‖(ContinuousLinearMap.id ℂ H₀ - D.P0 r) x‖ ≤ 2 * ‖x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by
          have := (norm_sub_le (ContinuousLinearMap.id ℂ H₀) (D.P0 r)).trans
            (add_le_add hid (D.norm_P0_le r))
          nlinarith [norm_nonneg x])
      have hw : ‖D.P0 t ((ContinuousLinearMap.id ℂ H₀ - D.P0 r) x)‖ ≤ 2 * ‖x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by
          nlinarith [D.norm_P0_le t, norm_nonneg ((ContinuousLinearMap.id ℂ H₀ - D.P0 r) x)])
      have hmid : ‖(2 : ℝ) • D.P0 t (D.P0 t ((ContinuousLinearMap.id ℂ H₀ - D.P0 r) x)) -
          D.P0 t ((ContinuousLinearMap.id ℂ H₀ - D.P0 r) x)‖ ≤ 6 * ‖x‖ :=
        (norm_sub_le _ _).trans (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have := (ContinuousLinearMap.le_opNorm (D.P0 t)
            (D.P0 t ((ContinuousLinearMap.id ℂ H₀ - D.P0 r) x))).trans
            (mul_le_mul_of_nonneg_right (D.norm_P0_le t) (norm_nonneg _)); linarith)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by positivity)) ht.1.le)
      (by
        simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul_const ((r ^ 2)⁻¹ * (6 * ‖x‖)))
  have hFtop : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun t : ℝ => t⁻¹ * (6 * ‖y‖)) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [show ‖F t‖ = t⁻¹ * ‖(2 : ℝ) • D.P0 t (y - D.P0 t y) - (y - D.P0 t y)‖ by
        simp [F, ← map_sub, norm_smul, Real.norm_of_nonneg ht.le]]
      have hy1 : ‖y - D.P0 t y‖ ≤ 2 * ‖y‖ := (norm_sub_le _ _).trans (by
        have := (ContinuousLinearMap.le_opNorm (D.P0 t) y).trans
          (mul_le_mul_of_nonneg_right (D.norm_P0_le t) (norm_nonneg y)); linarith)
      have hbd : ‖(2 : ℝ) • D.P0 t (y - D.P0 t y) - (y - D.P0 t y)‖ ≤ 6 * ‖y‖ :=
        (norm_sub_le _ _).trans (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have := (ContinuousLinearMap.le_opNorm (D.P0 t) (y - D.P0 t y)).trans
            (mul_le_mul_of_nonneg_right (D.norm_P0_le t) (norm_nonneg _)); linarith)
      exact mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr ht.le))
      (by simpa using tendsto_inv_atTop_zero.mul_const (6 * ‖y‖))
  have hseq_gt : Tendsto (fun k : ℕ => (k + 1 : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      (Eventually.of_forall fun k : ℕ => by
        change (0 : ℝ) < (k + 1 : ℝ)⁻¹; positivity)
  have hFlim : Tendsto (fun k : ℕ => F (k + 1 : ℝ) - F ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (hFtop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub
      (hF0.comp hseq_gt)
  have hzero : ∫ t in Ioi (0 : ℝ), (f1 t - (8 : ℝ) • f2 t) = 0 :=
    tendsto_nhds_unique (tendsto_interval_Ioi (h1.sub (h2.smul 8))) (hFlim.congr fun k => by
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hle : (k + 1 : ℝ)⁻¹ ≤ (k + 1 : ℝ) := (inv_le_one_of_one_le₀ hk1).trans hk1
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
        (fun t ht =>
          (hderiv t (lt_of_lt_of_le (by positivity) ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t (lt_trans (by positivity) ht.1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
          ((h1.sub (h2.smul 8)).mono_set fun t (ht : t ∈ Ioc _ _) =>
            lt_trans (by positivity) ht.1))).symm)
  have hsub : ∫ t in Ioi (0 : ℝ), (f1 t - (8 : ℝ) • f2 t) =
      (∫ t in Ioi (0 : ℝ), f1 t) - ∫ t in Ioi (0 : ℝ), (8 : ℝ) • f2 t :=
    integral_sub h1 (h2.smul 8)
  rw [hsub, integral_smul] at hzero
  exact sub_eq_zero.mp hzero

end AKMData

/-! ### Part 3: Bundled AKM quadratic estimates -/

/-- Bundled quadratic estimates for an AKM operator pair `D = (T, B)` and its dual
`D.adjoint = (T, B*)`, with uniform constant `cQ > 0`. -/
structure AKMQuadraticEstimates {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) where
  /-- Uniform quadratic-estimate constant `cQ > 0`. -/
  cQ : ℝ
  /-- Strict positivity of `cQ`. -/
  hC_Q : 0 < cQ
  /-- Quadratic estimate for `ψ(t² L₀)` on `(ker T)ᗮ`. -/
  psi0_sq : ∀ u ∈ D.kerTᗮ,
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖D.psi0 t u‖ ^ 2 / t) ≤
      ENNReal.ofReal (cQ ^ 2 * ‖u‖ ^ 2)
  /-- Quadratic estimate for `Q_t^0 = t T P_t^0` on `(ker T)ᗮ`. -/
  Q0_sq : ∀ u ∈ D.kerTᗮ,
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖D.Q0 t u‖ ^ 2 / t) ≤
      ENNReal.ofReal (cQ ^ 2 * ‖u‖ ^ 2)
  /-- Quadratic estimate for `P0Div t = t P_t^0 T†` on `H₁`. -/
  P0Div_sq : ∀ v : H₁,
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖D.P0Div t v‖ ^ 2 / t) ≤
      ENNReal.ofReal (cQ ^ 2 * ‖v‖ ^ 2)
  /-- Dual quadratic estimate for `ψ(t² L₀*)` on `(ker T)ᗮ`. -/
  adj_psi0_sq : ∀ u ∈ D.kerTᗮ,
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖D.adjoint.psi0 t u‖ ^ 2 / t) ≤
      ENNReal.ofReal (cQ ^ 2 * ‖u‖ ^ 2)
  /-- Dual quadratic estimate for `Q_t^{0*} = t T P_t^{0*}` on `(ker T)ᗮ`. -/
  adj_Q0_sq : ∀ u ∈ D.kerTᗮ,
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖D.adjoint.Q0 t u‖ ^ 2 / t) ≤
      ENNReal.ofReal (cQ ^ 2 * ‖u‖ ^ 2)
  /-- Dual quadratic estimate for `P0Div* t = t P_t^{0*} T†` on `H₁`. -/
  adj_P0Div_sq : ∀ v : H₁,
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖D.adjoint.P0Div t v‖ ^ 2 / t) ≤
      ENNReal.ofReal (cQ ^ 2 * ‖v‖ ^ 2)

namespace AKMQuadraticEstimates

variable {H₀ H₁ : Type*}
variable [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable {D : AKMData H₀ H₁} (Q : AKMQuadraticEstimates D)

/-- Dual quadratic-estimates bundle for `D.adjoint`. -/
def adjoint : AKMQuadraticEstimates D.adjoint where
  cQ := Q.cQ
  hC_Q := Q.hC_Q
  psi0_sq := Q.adj_psi0_sq
  Q0_sq := Q.adj_Q0_sq
  P0Div_sq := Q.adj_P0Div_sq
  adj_psi0_sq := fun u hu => by simpa [D.adjoint_adjoint] using Q.psi0_sq u hu
  adj_Q0_sq := fun u hu => by simpa [D.adjoint_adjoint] using Q.Q0_sq u hu
  adj_P0Div_sq := fun v => by simpa [D.adjoint_adjoint] using Q.P0Div_sq v

/-- Unconditional quadratic estimate for `D.psi0` on all of `H₀`. -/
theorem psi0_sq_all (u : H₀) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖D.psi0 t u‖ ^ 2 / t) ≤
      ENNReal.ofReal (Q.cQ ^ 2 * ‖u‖ ^ 2) := by
  have heq : ∀ t : ℝ, D.psi0 t u = D.psi0 t (D.projKerTOrth u) := fun t => by
    change D.psi0 t u = D.psi0 t (u - (D.kerT.orthogonalProjectionOnto u : H₀))
    rw [map_sub, D.psi0_eq_zero_of_mem_kerT (D.kerT.orthogonalProjectionOnto u).2 t, sub_zero]
  simp_rw [heq]
  have hnorm : ‖D.projKerTOrth u‖ ≤ ‖u‖ := by
    have ho := D.projKerTOrth_mem u _ (D.kerT.orthogonalProjectionOnto u).2
    have h2 : ⟪D.projKerTOrth u, (D.kerT.orthogonalProjectionOnto u : H₀)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, ho, map_zero]
    have hpyth : ‖u‖ ^ 2 = ‖(D.kerT.orthogonalProjectionOnto u : H₀)‖ ^ 2 +
        ‖D.projKerTOrth u‖ ^ 2 := by
      have hre_self : ∀ v : H₀, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hsum : (D.kerT.orthogonalProjectionOnto u : H₀) + D.projKerTOrth u = u := by
        change (D.kerT.orthogonalProjectionOnto u : H₀) +
          (u - (D.kerT.orthogonalProjectionOnto u : H₀)) = u
        abel
      calc ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := (hre_self u).symm
        _ = (⟪(D.kerT.orthogonalProjectionOnto u : H₀) + D.projKerTOrth u,
              (D.kerT.orthogonalProjectionOnto u : H₀) + D.projKerTOrth u⟫_ℂ).re := by
              rw [hsum]
        _ = ‖(D.kerT.orthogonalProjectionOnto u : H₀)‖ ^ 2 + ‖D.projKerTOrth u‖ ^ 2 := by
              rw [inner_add_left, inner_add_right, inner_add_right, ho, h2, add_zero, zero_add,
                Complex.add_re, hre_self, hre_self]
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖(D.kerT.orthogonalProjectionOnto u : H₀)‖])
      (norm_nonneg u)
  exact (Q.psi0_sq _ (D.projKerTOrth_mem u)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)))

/-- Unconditional quadratic estimate for `D.Q1 = D.P0Div ∘ D.B` on all of `H₁`. -/
theorem Q1_sq (v : H₁) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖D.Q1 t v‖ ^ 2 / t) ≤
      ENNReal.ofReal ((Q.cQ * D.M) ^ 2 * ‖v‖ ^ 2) := by
  have hBv : ‖D.B v‖ ≤ D.M * ‖v‖ := (ContinuousLinearMap.le_opNorm D.B v).trans
    (mul_le_mul_of_nonneg_right D.hB_norm (norm_nonneg v))
  refine (Q.P0Div_sq (D.B v)).trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hBv 2, sq_nonneg Q.cQ]

end AKMQuadraticEstimates

/-! ### Part 4: Riesz representation, `calderonEval`, `kUpper`, `kLower`, and `sgnPiB` -/

section WeakCalderon

variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
variable (F : ℝ → X →L[ℂ] Z) (G : ℝ → Y →L[ℂ] Z) (b : ℝ → ℂ) {A B Mb : ℝ}

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z] in
/-- Integrability of a weak Calderón integral under uniform quadratic estimates. -/
theorem integrableOn_weak_calderon (hMb : 0 ≤ Mb)
    (hFc : ContinuousOn F (Ioi 0)) (hGc : ContinuousOn G (Ioi 0))
    (hbm : AEStronglyMeasurable b (volume.restrict (Ioi 0)))
    (hbb : ∀ t ∈ Ioi (0 : ℝ), ‖b t‖ ≤ Mb)
    (hFs : ∀ x, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖F t x‖ ^ 2 / t) ≤
      ENNReal.ofReal (A ^ 2 * ‖x‖ ^ 2))
    (hGs : ∀ y, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖G t y‖ ^ 2 / t) ≤
      ENNReal.ofReal (B ^ 2 * ‖y‖ ^ 2)) (x : X) (y : Y) :
    IntegrableOn (fun t : ℝ => (b t / (t : ℂ)) * ⟪F t x, G t y⟫_ℂ) (Ioi 0) := by
  have hFxc := (ContinuousLinearMap.apply ℂ Z x).continuous.comp_continuousOn hFc
  have hGyc := (ContinuousLinearMap.apply ℂ Z y).continuous.comp_continuousOn hGc
  have hinv_m : AEStronglyMeasurable (fun t : ℝ => (t : ℂ)⁻¹) (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.continuousOn.inv₀ fun t (ht : t ∈ Ioi (0 : ℝ)) =>
      Complex.ofReal_ne_zero.mpr (ne_of_gt ht)).aestronglyMeasurable measurableSet_Ioi
  refine ⟨((hbm.mul hinv_m).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => by
      simp [div_eq_mul_inv])).mul ((hFxc.inner hGyc).aestronglyMeasurable measurableSet_Ioi), ?_⟩
  rw [HasFiniteIntegral]
  have hmF : AEMeasurable (fun t : ℝ => ENNReal.ofReal (‖F t x‖ ^ 2 / t))
      (volume.restrict (Ioi 0)) :=
    ((hFxc.norm.pow 2).div continuousOn_id fun _ h => ne_of_gt h).aemeasurable (μ := volume)
      measurableSet_Ioi |>.ennreal_ofReal
  have hmG : AEMeasurable (fun t : ℝ => ENNReal.ofReal (‖G t y‖ ^ 2 / t))
      (volume.restrict (Ioi 0)) :=
    ((hGyc.norm.pow 2).div continuousOn_id fun _ h => ne_of_gt h).aemeasurable (μ := volume)
      measurableSet_Ioi |>.ennreal_ofReal
  calc ∫⁻ t in Ioi (0 : ℝ), ‖(b t / (t : ℂ)) * ⟪F t x, G t y⟫_ℂ‖ₑ
      ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Mb / 2) *
          (ENNReal.ofReal (‖F t x‖ ^ 2 / t) + ENNReal.ofReal (‖G t y‖ ^ 2 / t)) :=
          setLIntegral_mono_ae ((hmF.add hmG).const_mul _)
            (Eventually.of_forall fun t ht => by
              have ht0 : 0 < t := ht
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
              have ham : ‖F t x‖ * ‖G t y‖ ≤ (‖F t x‖ ^ 2 + ‖G t y‖ ^ 2) / 2 := by
                nlinarith [sq_nonneg (‖F t x‖ - ‖G t y‖)]
              calc ‖b t‖ / t * ‖⟪F t x, G t y⟫_ℂ‖
                  ≤ Mb / t * ((‖F t x‖ ^ 2 + ‖G t y‖ ^ 2) / 2) :=
                      mul_le_mul (div_le_div_of_nonneg_right (hbb t ht) ht0.le)
                        ((norm_inner_le_norm _ _).trans ham) (norm_nonneg _) (by positivity)
                _ = Mb / 2 * (‖F t x‖ ^ 2 / t + ‖G t y‖ ^ 2 / t) := by ring)
    _ = ENNReal.ofReal (Mb / 2) * ((∫⁻ t in Ioi 0, ENNReal.ofReal (‖F t x‖ ^ 2 / t)) +
          ∫⁻ t in Ioi 0, ENNReal.ofReal (‖G t y‖ ^ 2 / t)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmF]
    _ ≤ ENNReal.ofReal (Mb / 2) * (ENNReal.ofReal (A ^ 2 * ‖x‖ ^ 2) +
          ENNReal.ofReal (B ^ 2 * ‖y‖ ^ 2)) :=
          mul_le_mul_right (add_le_add (hFs x) (hGs y)) _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

/-- Riesz representation for a bounded weak Calderón integral with uniform quadratic bounds. -/
noncomputable def rieszOfWeakIntegral (c : ℝ) (hA : 0 < A) (hB : 0 < B) (hMb : 0 ≤ Mb)
    (hFc : ContinuousOn F (Ioi 0)) (hGc : ContinuousOn G (Ioi 0))
    (hbm : AEStronglyMeasurable b (volume.restrict (Ioi 0)))
    (hbb : ∀ t ∈ Ioi (0 : ℝ), ‖b t‖ ≤ Mb)
    (hFs : ∀ x, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖F t x‖ ^ 2 / t) ≤
      ENNReal.ofReal (A ^ 2 * ‖x‖ ^ 2))
    (hGs : ∀ y, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖G t y‖ ^ 2 / t) ≤
      ENNReal.ofReal (B ^ 2 * ‖y‖ ^ 2)) :
    { T : X →L[ℂ] Y //
      (∀ x y, ⟪T x, y⟫_ℂ = (c : ℂ) * ∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t x, G t y⟫_ℂ) ∧
      ‖T‖ ≤ |c| * Mb * A * B } := by
  have hint := integrableOn_weak_calderon F G b hMb hFc hGc hbm hbb hFs hGs
  have hbd : ∀ x y, ‖∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t x, G t y⟫_ℂ‖ ≤
      Mb * A * B * ‖x‖ * ‖y‖ := fun x y => by
    by_cases hx : ‖x‖ = 0; · rw [norm_eq_zero.mp hx]; simp
    by_cases hy : ‖y‖ = 0; · rw [norm_eq_zero.mp hy]; simp
    have hxp := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hyp := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    let r : ℝ := (B * ‖y‖) / (A * ‖x‖); have hr : 0 < r := by positivity
    have hFxc := (ContinuousLinearMap.apply ℂ Z x).continuous.comp_continuousOn hFc
    have hGyc := (ContinuousLinearMap.apply ℂ Z y).continuous.comp_continuousOn hGc
    have hmF : AEMeasurable (fun t : ℝ => ENNReal.ofReal (‖F t x‖ ^ 2 / t))
        (volume.restrict (Ioi 0)) :=
      ((hFxc.norm.pow 2).div continuousOn_id fun _ h => ne_of_gt h).aemeasurable (μ := volume)
        measurableSet_Ioi |>.ennreal_ofReal
    have hmG : AEMeasurable (fun t : ℝ => ENNReal.ofReal (‖G t y‖ ^ 2 / t))
        (volume.restrict (Ioi 0)) :=
      ((hGyc.norm.pow 2).div continuousOn_id fun _ h => ne_of_gt h).aemeasurable (μ := volume)
        measurableSet_Ioi |>.ennreal_ofReal
    have hlint : ∫⁻ t in Ioi (0 : ℝ), ‖(b t / (t : ℂ)) * ⟪F t x, G t y⟫_ℂ‖ₑ ≤
        ENNReal.ofReal (Mb * A * B * ‖x‖ * ‖y‖) := by
      calc _ ≤ ∫⁻ t in Ioi (0 : ℝ),
              (ENNReal.ofReal (Mb * r / 2) * ENNReal.ofReal (‖F t x‖ ^ 2 / t) +
                ENNReal.ofReal (Mb / (2 * r)) * ENNReal.ofReal (‖G t y‖ ^ 2 / t)) :=
            setLIntegral_mono_ae ((hmF.const_mul _).add (hmG.const_mul _))
              (Eventually.of_forall fun t ht => by
                have ht0 : 0 < t := ht
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_norm]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
                have ham : ‖F t x‖ * ‖G t y‖ ≤ (r / 2) * ‖F t x‖ ^ 2 +
                    (1 / (2 * r)) * ‖G t y‖ ^ 2 := by
                  have hsq := mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg (r * ‖F t x‖ - ‖G t y‖))
                  have h1 : (r / 2) * ‖F t x‖ ^ 2 + (1 / (2 * r)) * ‖G t y‖ ^ 2 -
                      ‖F t x‖ * ‖G t y‖ = r⁻¹ * (r * ‖F t x‖ - ‖G t y‖) ^ 2 / 2 := by
                    field_simp [hr.ne']; ring
                  linarith
                calc ‖b t‖ / t * ‖⟪F t x, G t y⟫_ℂ‖
                    ≤ Mb / t * ((r / 2) * ‖F t x‖ ^ 2 + (1 / (2 * r)) * ‖G t y‖ ^ 2) :=
                        mul_le_mul (div_le_div_of_nonneg_right (hbb t ht) ht0.le)
                          ((norm_inner_le_norm _ _).trans ham) (norm_nonneg _) (by positivity)
                  _ = Mb * r / 2 * (‖F t x‖ ^ 2 / t) + Mb / (2 * r) * (‖G t y‖ ^ 2 / t) := by
                        ring)
        _ = ENNReal.ofReal (Mb * r / 2) * (∫⁻ t in Ioi 0, ENNReal.ofReal (‖F t x‖ ^ 2 / t)) +
              ENNReal.ofReal (Mb / (2 * r)) *
                (∫⁻ t in Ioi 0, ENNReal.ofReal (‖G t y‖ ^ 2 / t)) := by
            rw [lintegral_add_left' (hmF.const_mul _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (Mb * r / 2) * ENNReal.ofReal (A ^ 2 * ‖x‖ ^ 2) +
              ENNReal.ofReal (Mb / (2 * r)) * ENNReal.ofReal (B ^ 2 * ‖y‖ ^ 2) :=
            add_le_add (mul_le_mul_right (hFs x) _) (mul_le_mul_right (hGs y) _)
        _ = ENNReal.ofReal (Mb * A * B * ‖x‖ * ‖y‖) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; simp only [r]; field_simp [hA.ne', hB.ne', hxp.ne', hyp.ne']; ring
    have he : ‖∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t x, G t y⟫_ℂ‖ₑ ≤
        ENNReal.ofReal (Mb * A * B * ‖x‖ * ‖y‖) :=
      (eNorm_integral_le_lintegral_eNorm _).trans hlint
    rw [← ofReal_norm] at he
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
  let φ : X → Y →L[ℂ] ℂ := fun x => LinearMap.mkContinuous
    { toFun := fun y => (c : ℂ) * ∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t x, G t y⟫_ℂ
      map_add' := fun y₁ y₂ => by
        rw [← mul_add, ← integral_add (hint x y₁) (hint x y₂)]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by
          simp [map_add, inner_add_right, mul_add]
      map_smul' := fun z y => by
        change (c : ℂ) * ∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t x, G t (z • y)⟫_ℂ = _
        have : ∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t x, G t (z • y)⟫_ℂ =
            z * ∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t x, G t y⟫_ℂ := by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by
            simp [map_smul, inner_smul_right]; ring
        rw [this]; change _ = z * _; ring }
    (|c| * Mb * A * B * ‖x‖) fun y => by
      change ‖(c : ℂ) * ∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t x, G t y⟫_ℂ‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith [mul_le_mul_of_nonneg_left (hbd x y) (abs_nonneg c)]
  refine ⟨LinearMap.mkContinuous
    { toFun := fun x => (InnerProductSpace.toDual ℂ Y).symm (φ x)
      map_add' := fun x₁ x₂ => by
        apply ext_inner_right ℂ; intro y
        rw [inner_add_left, InnerProductSpace.toDual_symm_apply,
          InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
        dsimp only [φ, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← mul_add, ← integral_add (hint x₁ y) (hint x₂ y)]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by
          simp [map_add, inner_add_left, mul_add]
      map_smul' := fun z x => by
        apply ext_inner_right ℂ; intro y
        change ⟪(InnerProductSpace.toDual ℂ Y).symm (φ (z • x)), y⟫_ℂ =
          ⟪z • (InnerProductSpace.toDual ℂ Y).symm (φ x), y⟫_ℂ
        rw [inner_smul_left, InnerProductSpace.toDual_symm_apply,
          InnerProductSpace.toDual_symm_apply]
        change (c : ℂ) * ∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t (z • x), G t y⟫_ℂ =
          starRingEnd ℂ z * ((c : ℂ) * ∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t x, G t y⟫_ℂ)
        have : ∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t (z • x), G t y⟫_ℂ =
            starRingEnd ℂ z * ∫ t in Ioi (0 : ℝ), (b t / (t : ℂ)) * ⟪F t x, G t y⟫_ℂ := by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by
            simp [map_smul, inner_smul_left]; ring
        rw [this]; ring }
    (|c| * Mb * A * B) fun x => by
      change ‖(InnerProductSpace.toDual ℂ Y).symm (φ x)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (by positivity) _,
    fun x y => InnerProductSpace.toDual_symm_apply,
    LinearMap.mkContinuous_norm_le _ (by positivity) _⟩

end WeakCalderon

section AKMOperators

variable {H₀ H₁ : Type*}
variable [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable (D : AKMData H₀ H₁) (Q : AKMQuadraticEstimates D)

/-- Real-variable Calderón functional calculus operator `b(L₀) : H₀ →L[ℂ] H₀`. -/
noncomputable def calderonEval (b : ℝ → ℂ) (Mb : ℝ) (hMb : 0 ≤ Mb)
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Ioi 0)))
    (hb_bd : ∀ t ∈ Ioi (0 : ℝ), ‖b t‖ ≤ Mb) : H₀ →L[ℂ] H₀ :=
  (rieszOfWeakIntegral D.psi0 D.adjoint.psi0 b 12 Q.hC_Q Q.hC_Q hMb
    D.psi0_continuousOn D.adjoint.psi0_continuousOn hb_meas hb_bd
    Q.psi0_sq_all Q.adjoint.psi0_sq_all).1

/-- McIntosh quadratic-estimate bound `‖calderonEval D Q b‖ ≤ 12 * Mb * C_Q²`. -/
theorem norm_calderonEval_le (b : ℝ → ℂ) (Mb : ℝ) (hMb : 0 ≤ Mb)
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Ioi 0)))
    (hb_bd : ∀ t ∈ Ioi (0 : ℝ), ‖b t‖ ≤ Mb) :
    ‖calderonEval D Q b Mb hMb hb_meas hb_bd‖ ≤ 12 * Mb * Q.cQ ^ 2 := by
  simpa [calderonEval, pow_two, mul_assoc] using
    (rieszOfWeakIntegral D.psi0 D.adjoint.psi0 b 12 Q.hC_Q Q.hC_Q hMb
      D.psi0_continuousOn D.adjoint.psi0_continuousOn hb_meas hb_bd
      Q.psi0_sq_all Q.adjoint.psi0_sq_all).2.2

/-- Calderón reproducing identity: `calderonEval D Q 1 = projKerTOrth`. -/
theorem calderonEval_one_eq_projOrth (u : H₀) :
    calderonEval D Q (fun _ => 1) 1 zero_le_one aestronglyMeasurable_const
      (fun _ _ => by simp) u = D.projKerTOrth u := by
  apply ext_inner_right ℂ; intro g
  rw [calderonEval, (rieszOfWeakIntegral D.psi0 D.adjoint.psi0 _ 12 Q.hC_Q Q.hC_Q zero_le_one
    D.psi0_continuousOn D.adjoint.psi0_continuousOn aestronglyMeasurable_const
    (fun _ _ => by simp) Q.psi0_sq_all Q.adjoint.psi0_sq_all).2.1]
  have hint := integrableOn_weak_calderon D.psi0 D.adjoint.psi0 (fun _ => 1) zero_le_one
    D.psi0_continuousOn D.adjoint.psi0_continuousOn aestronglyMeasurable_const
    (fun _ _ => by simp) Q.psi0_sq_all Q.adjoint.psi0_sq_all u g
  have hI : ∀ k : ℕ, (12 : ℂ) * ∫ t in ((k + 1 : ℝ)⁻¹)..(k + 1 : ℝ),
      ((1 : ℂ) / (t : ℂ)) * ⟪D.psi0 t u, D.adjoint.psi0 t g⟫_ℂ =
      ⟪((3 : ℝ) • D.P0 ((k + 1 : ℝ)⁻¹) ^ 2 - (2 : ℝ) • D.P0 ((k + 1 : ℝ)⁻¹) ^ 3) u -
        ((3 : ℝ) • D.P0 (k + 1 : ℝ) ^ 2 - (2 : ℝ) • D.P0 (k + 1 : ℝ) ^ 3) u, g⟫_ℂ := fun k => by
    have hε : 0 < (k + 1 : ℝ)⁻¹ := by positivity
    have hεR : (k + 1 : ℝ)⁻¹ ≤ (k + 1 : ℝ) :=
      (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
    have hftc := congrArg (fun T : H₀ →L[ℂ] H₀ => ⟪T u, g⟫_ℂ)
      (calderon_ftc_of_hasDerivAt D.P0 D.P0_continuousOn (fun ht => D.hasDerivAt_P0 ht) hε hεR)
    have hop : IntervalIntegrable (fun t : ℝ => t⁻¹ • (D.psi0 t).comp (D.psi0 t)) volume
        ((k + 1 : ℝ)⁻¹) (k + 1 : ℝ) :=
      ((continuousOn_id.inv₀ fun t (ht : t ∈ Icc _ _) => (lt_of_lt_of_le hε ht.1).ne').smul
        ((D.psi0_continuousOn.mono fun t (ht : t ∈ Icc _ _) => lt_of_lt_of_le hε ht.1).clm_comp
          (D.psi0_continuousOn.mono fun t (ht : t ∈ Icc _ _) =>
            lt_of_lt_of_le hε ht.1))).intervalIntegrable_of_Icc hεR
    have hL := (ContinuousLinearMap.apply ℂ H₀ u).intervalIntegral_comp_comm hop
    have hop_u : IntervalIntegrable (fun t : ℝ => t⁻¹ • D.psi0 t (D.psi0 t u)) volume
        ((k + 1 : ℝ)⁻¹) (k + 1 : ℝ) :=
      ((continuousOn_id.inv₀ fun t (ht : t ∈ Icc _ _) => (lt_of_lt_of_le hε ht.1).ne').smul
        ((D.psi0_continuousOn.mono fun t (ht : t ∈ Icc _ _) => lt_of_lt_of_le hε ht.1).clm_apply
          (((ContinuousLinearMap.apply ℂ H₀ u).continuous.comp_continuousOn
            D.psi0_continuousOn).mono fun t (ht : t ∈ Icc _ _) =>
              lt_of_lt_of_le hε ht.1))).intervalIntegrable_of_Icc hεR
    rw [show (12 : ℂ) * ∫ t in ((k + 1 : ℝ)⁻¹)..(k + 1 : ℝ),
        ((1 : ℂ) / (t : ℂ)) * ⟪D.psi0 t u, D.adjoint.psi0 t g⟫_ℂ =
      ⟪(12 : ℝ) • ((ContinuousLinearMap.apply ℂ H₀ u) (∫ t in ((k + 1 : ℝ)⁻¹)..(k + 1 : ℝ),
        t⁻¹ • (D.psi0 t).comp (D.psi0 t))), g⟫_ℂ by
      rw [rsmul_eq_csmul', inner_smul_left, Complex.conj_ofReal, ← hL,
        show (fun x : ℝ => ((ContinuousLinearMap.apply ℂ H₀) u)
          (x⁻¹ • (D.psi0 x).comp (D.psi0 x))) = fun x : ℝ => x⁻¹ • D.psi0 x (D.psi0 x u) from rfl,
        ← inner_conj_symm _ g, ← innerSL_apply_apply ℂ g,
        ← (innerSL ℂ g).intervalIntegral_comp_comm hop_u,
        intervalIntegral.integral_of_le hεR, intervalIntegral.integral_of_le hεR,
        ← integral_conj]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by
        change (1 / (t : ℂ)) * ⟪D.psi0 t u, D.adjoint.psi0 t g⟫_ℂ =
          starRingEnd ℂ ⟪g, t⁻¹ • D.psi0 t (D.psi0 t u)⟫_ℂ
        rw [inner_conj_symm, rsmul_eq_csmul', inner_smul_left, Complex.conj_ofReal, one_div]
        have h : ⟪D.psi0 t u, (D.psi0 t).adjoint g⟫_ℂ = ⟪D.psi0 t (D.psi0 t u), g⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right (A := D.psi0 t) (D.psi0 t u) g
        rw [D.psi0_adjoint_eq t] at h
        rw [h]; push_cast; rfl]
    simpa [AKMData.psi0, sub_apply] using hftc
  have hRHS := (tendsto_cubic_resolvent D.P0 zero_le_one D.norm_P0_le u
    (D.kerT.orthogonalProjectionOnto u : H₀) (D.tendsto_P0_zero u)
    (by
      have h1 := D.tendsto_P0_atTop_of_mem_orth (D.projKerTOrth_mem u)
      have hlim := h1.const_add (D.kerT.orthogonalProjectionOnto u : H₀)
      rw [add_zero] at hlim
      refine hlim.congr fun t => ?_
      rw [← D.P0_eq_self_of_mem_kerT (D.kerT.orthogonalProjectionOnto u).2 t, ← map_add]
      congr 1; change (D.kerT.orthogonalProjectionOnto u : H₀) +
        (u - (D.kerT.orthogonalProjectionOnto u : H₀)) = u; abel)
    (D.P0_eq_self_of_mem_kerT (D.kerT.orthogonalProjectionOnto u).2)).inner (𝕜 := ℂ)
      (tendsto_const_nhds (x := g))
  simpa [AKMData.projKerTOrth] using
    tendsto_nhds_unique ((tendsto_interval_Ioi hint).const_mul (12 : ℂ))
      (hRHS.congr fun k => (hI k).symm)

/-- Bounded upper Kato operator `kUpper : H₁ →L[ℂ] H₀` (symbol `L₀^{-1/2} T† B`). -/
noncomputable def kUpper : H₁ →L[ℂ] H₀ :=
  (rieszOfWeakIntegral D.Q1 D.adjoint.psi0 (fun _ => 1) (16 / Real.pi)
    (mul_pos Q.hC_Q D.hM_pos) Q.hC_Q zero_le_one
    D.Q1_continuousOn D.adjoint.psi0_continuousOn aestronglyMeasurable_const
    (fun _ _ => by simp) Q.Q1_sq Q.adjoint.psi0_sq_all).1

/-- Weak integral formula for `kUpper`. -/
theorem K_upper_inner (v : H₁) (g : H₀) :
    ⟪kUpper D Q v, g⟫_ℂ = ((16 / Real.pi : ℝ) : ℂ) *
      ∫ t in Ioi (0 : ℝ), ((1 : ℂ) / (t : ℂ)) * ⟪D.Q1 t v, D.adjoint.psi0 t g⟫_ℂ :=
  (rieszOfWeakIntegral D.Q1 D.adjoint.psi0 (fun _ => 1) (16 / Real.pi)
    (mul_pos Q.hC_Q D.hM_pos) Q.hC_Q zero_le_one
    D.Q1_continuousOn D.adjoint.psi0_continuousOn aestronglyMeasurable_const
    (fun _ _ => by simp) Q.Q1_sq Q.adjoint.psi0_sq_all).2.1 v g

/-- Operator-norm bound `‖kUpper‖ ≤ (16 / π) * M * C_Q²`. -/
theorem norm_K_upper_le : ‖kUpper D Q‖ ≤ (16 / Real.pi) * D.M * Q.cQ ^ 2 := by
  have h := (rieszOfWeakIntegral D.Q1 D.adjoint.psi0 (fun _ => 1) (16 / Real.pi)
    (mul_pos Q.hC_Q D.hM_pos) Q.hC_Q zero_le_one
    D.Q1_continuousOn D.adjoint.psi0_continuousOn aestronglyMeasurable_const
    (fun _ _ => by simp) Q.Q1_sq Q.adjoint.psi0_sq_all).2.2
  exact h.trans_eq (by rw [abs_of_pos (by positivity)]; ring)

/-- Bounded lower Kato operator `kLower : H₀ →L[ℂ] H₁` (symbol `T L₀^{-1/2}`). -/
noncomputable def kLower : H₀ →L[ℂ] H₁ :=
  (rieszOfWeakIntegral D.psi0 D.adjoint.P0Div (fun _ => 1) (16 / Real.pi)
    Q.hC_Q Q.hC_Q zero_le_one
    D.psi0_continuousOn D.adjoint.P0Div_continuousOn aestronglyMeasurable_const
    (fun _ _ => by simp) Q.psi0_sq_all Q.adj_P0Div_sq).1

/-- Weak integral formula for `kLower`. -/
theorem K_lower_inner (h : H₀) (v : H₁) :
    ⟪kLower D Q h, v⟫_ℂ = ((16 / Real.pi : ℝ) : ℂ) *
      ∫ t in Ioi (0 : ℝ), ((1 : ℂ) / (t : ℂ)) * ⟪D.psi0 t h, D.adjoint.P0Div t v⟫_ℂ :=
  (rieszOfWeakIntegral D.psi0 D.adjoint.P0Div (fun _ => 1) (16 / Real.pi)
    Q.hC_Q Q.hC_Q zero_le_one
    D.psi0_continuousOn D.adjoint.P0Div_continuousOn aestronglyMeasurable_const
    (fun _ _ => by simp) Q.psi0_sq_all Q.adj_P0Div_sq).2.1 h v

/-- Operator-norm bound `‖kLower‖ ≤ (16 / π) * C_Q²`. -/
theorem norm_K_lower_le : ‖kLower D Q‖ ≤ (16 / Real.pi) * Q.cQ ^ 2 := by
  have h := (rieszOfWeakIntegral D.psi0 D.adjoint.P0Div (fun _ => 1) (16 / Real.pi)
    Q.hC_Q Q.hC_Q zero_le_one
    D.psi0_continuousOn D.adjoint.P0Div_continuousOn aestronglyMeasurable_const
    (fun _ _ => by simp) Q.psi0_sq_all Q.adj_P0Div_sq).2.2
  exact h.trans_eq (by rw [abs_of_pos (by positivity)]; ring)

/-- Bounded AKM sign operator `sgn(Π_B) = [[0, kUpper], [kLower, 0]]` on `WithLp 2 (H₀ × H₁)`. -/
noncomputable def sgnPiB : WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (kUpper D Q p.snd, kLower D Q p.fst)
      map_add' := fun _ _ => by
        apply WithLp.ofLp_injective; exact Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ => by
        apply WithLp.ofLp_injective; exact Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
    ((16 / Real.pi) * (1 + D.M) * Q.cQ ^ 2) fun p => by
      have hM : 0 < D.M := D.hM_pos
      have hC : 0 ≤ (16 / Real.pi) * Q.cQ ^ 2 :=
        mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _)
      have hf : ‖p.fst‖ ≤ ‖p‖ := le_of_sq_le_sq
        (by rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖p.snd‖]) (norm_nonneg p)
      have hs : ‖p.snd‖ ≤ ‖p‖ := le_of_sq_le_sq
        (by rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖p.fst‖]) (norm_nonneg p)
      refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg (by norm_num) Real.pi_pos.le) (by linarith)) (sq_nonneg _)) (norm_nonneg p))
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have h1 := (ContinuousLinearMap.le_opNorm (kUpper D Q) p.snd).trans
        (mul_le_mul (norm_K_upper_le D Q) hs (norm_nonneg _) (by nlinarith))
      have h2 := (ContinuousLinearMap.le_opNorm (kLower D Q) p.fst).trans
        (mul_le_mul (norm_K_lower_le D Q) hf (norm_nonneg _) hC)
      have hsq1 := pow_le_pow_left₀ (norm_nonneg (kUpper D Q p.snd)) h1 2
      have hsq2 := pow_le_pow_left₀ (norm_nonneg (kLower D Q p.fst)) h2 2
      change ‖kUpper D Q p.snd‖ ^ 2 + ‖kLower D Q p.fst‖ ^ 2 ≤
        ((16 / Real.pi) * (1 + D.M) * Q.cQ ^ 2 * ‖p‖) ^ 2
      have hCp : 0 ≤ (16 / Real.pi) * Q.cQ ^ 2 * ‖p‖ := mul_nonneg hC (norm_nonneg p)
      calc ‖kUpper D Q p.snd‖ ^ 2 + ‖kLower D Q p.fst‖ ^ 2
          ≤ ((16 / Real.pi) * D.M * Q.cQ ^ 2 * ‖p‖) ^ 2 +
              ((16 / Real.pi) * Q.cQ ^ 2 * ‖p‖) ^ 2 := add_le_add hsq1 hsq2
        _ ≤ ((16 / Real.pi) * (1 + D.M) * Q.cQ ^ 2 * ‖p‖) ^ 2 := by
            nlinarith [mul_nonneg hCp (mul_nonneg hM.le hCp)]

/-- Adjoint duality `(kUpper D Q).adjoint = D.B.adjoint.comp (kLower D.adjoint Q.adjoint)`. -/
theorem K_upper_adjoint_eq :
    (kUpper D Q).adjoint = D.B.adjoint.comp (kLower D.adjoint Q.adjoint) := by
  ext g; apply ext_inner_left ℂ; intro v
  rw [ContinuousLinearMap.adjoint_inner_right, K_upper_inner,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (D.B v) (kLower D.adjoint Q.adjoint g), K_lower_inner,
    map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by
    rw [map_mul, map_div₀, map_one, Complex.conj_ofReal, inner_conj_symm, D.adjoint_adjoint]; rfl

/-- `kLower D Q` maps all of `H₀` into `cl(R(T))`. -/
theorem K_lower_mem_clRangeT (h : H₀) : kLower D Q h ∈ D.clRangeT := by
  have heq : D.clRangeT = (D.clRangeTᗮ)ᗮ := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq.symm
  rw [heq]; intro v hv
  have hP0 : ∀ t : ℝ, D.adjoint.P0Div t v = 0 := fun t => by
    by_cases ht : t ≠ 0
    · have h0 : ∀ w : D.adjoint.GraphDom, ⟪w.apply, v⟫_ℂ = 0 := fun w =>
        hv w.apply (Submodule.le_topologicalClosure _ ⟨⟨w.val, w.mem⟩, rfl⟩)
      have hd : D.adjoint.P0DivDom t v = 0 :=
        (D.adjoint.P0DivDom_unique ht v (u := 0) fun w => by
          rw [h0 w, show (0 : D.adjoint.GraphDom).val = 0 from rfl,
            show (0 : D.adjoint.GraphDom).apply = 0 from map_zero D.T.toFun]; simp).symm
      rw [show D.adjoint.P0Div t v = (D.adjoint.P0DivDom t v).val by
        simp only [AKMData.P0Div, dite_eq_left ht]; rfl, hd]; rfl
    · simp [AKMData.P0Div, ht]
  rw [← inner_conj_symm, K_lower_inner]; simp [hP0]


/-! ### Part 6: Abstract Kato Square-Root Theorem -/

/-- The abstract Kato square-root operator `√(L₀) : dom(T) → H₀` given by `kUpper ∘ T`. -/
noncomputable def sqrtOp0 (u : D.GraphDom) : H₀ := kUpper D Q u.apply

/-- Core domain element `P_r^0 (P_r^0 (I - P_r^0)² x) ∈ dom(T)`. -/
noncomputable def AKMData.psi0SqDom {r : ℝ} (_hr : 0 < r) (x : H₀) : D.GraphDom :=
  D.P0Dom r (D.P0 r (((ContinuousLinearMap.id ℂ H₀ - D.P0 r) ^ 2) x))

/-- Evaluation of `L₀` on the core element `psi0SqDom`. -/
theorem AKMData.psi0SqDom_L0 {r : ℝ} (hr : 0 < r) (x : H₀) (w : D.GraphDom) :
    ⟪w.apply, D.B (D.psi0SqDom hr x).apply⟫_ℂ =
      ⟪w.val, (r ^ 2)⁻¹ • D.P0 r (((ContinuousLinearMap.id ℂ H₀ - D.P0 r) ^ 3) x)⟫_ℂ := by
  have hs := D.P0Dom_spec hr.ne' (D.P0 r (((ContinuousLinearMap.id ℂ H₀ - D.P0 r) ^ 2) x)) w
  rw [← D.P0_apply hr.ne' _] at hs
  have hsub : (r ^ 2 : ℂ) * ⟪w.apply, D.B (D.psi0SqDom hr x).apply⟫_ℂ =
      ⟪w.val, D.P0 r (((ContinuousLinearMap.id ℂ H₀ - D.P0 r) ^ 2) x) -
        D.P0 r (D.P0 r (((ContinuousLinearMap.id ℂ H₀ - D.P0 r) ^ 2) x))⟫_ℂ := by
    rw [inner_sub_right]
    exact eq_sub_of_add_eq' hs
  have hm := congrArg (((r ^ 2)⁻¹ : ℂ) * ·) hsub
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')), one_mul,
    ← inner_smul_right,
    show ((r ^ 2)⁻¹ : ℂ) = (((r ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← rsmul_eq_csmul'] at hm
  rw [hm]; congr 2
  rw [← map_sub, pow_succ']; rfl

/-- Involution identity `Q.adjoint.adjoint = Q` (modulo `D.adjoint_adjoint`). -/
theorem AKMQuadraticEstimates.adjoint_adjoint_eq
    {D : AKMData H₀ H₁} (Q : AKMQuadraticEstimates D) :
    (kUpper D.adjoint Q.adjoint).adjoint = D.B.comp (kLower D Q) := by
  have h := K_upper_adjoint_eq D.adjoint Q.adjoint
  have hD : D.adjoint.adjoint = D := by
    cases D; dsimp [AKMData.adjoint]
    congr 1; exact ContinuousLinearMap.adjoint_adjoint _
  have hKL : kLower D.adjoint.adjoint Q.adjoint.adjoint = kLower D Q := by
    ext x; apply ext_inner_right ℂ; intro v
    rw [K_lower_inner, K_lower_inner]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      have hp : D.adjoint.adjoint.psi0 t = D.psi0 t := by rw [hD]
      have hd : D.adjoint.adjoint.adjoint.P0Div t = D.adjoint.P0Div t := by rw [hD]
      rw [hp, hd]
  rw [hKL] at h
  exact h.trans (by
    rw [show D.adjoint.B.adjoint = D.B from ContinuousLinearMap.adjoint_adjoint D.B])

/-- Agreement of `sqrtOp0` and `sqrtBal` on the core vectors `ψ_r(L₀)² x`. -/
theorem sqrtOp0_eq_sqrtBal_of_psi0_sq {r : ℝ} (hr : 0 < r) (x : H₀) :
    sqrtOp0 D Q (D.psi0SqDom hr x) = D.sqrtBal (D.psi0SqDom hr x).val := by
  let core := D.P0 r (((ContinuousLinearMap.id ℂ H₀ - D.P0 r) ^ 2) x)
  have hval : (D.psi0SqDom hr x).val = D.P0 r core := (D.P0_apply hr.ne' core).symm
  have hint_bal : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹ •
      ((D.psi0SqDom hr x).val - D.P0 t (D.psi0SqDom hr x).val)) (Ioi 0) := by
    simpa [hval] using D.integrableOn_bal_P0 hr core
  have hdiff_orth : sqrtOp0 D Q (D.psi0SqDom hr x) - D.sqrtBal (D.psi0SqDom hr x).val ∈ D.kerTᗮ :=
    D.kerTᗮ.sub_mem
      (fun v hv => by rw [sqrtOp0, ← inner_conj_symm, K_upper_inner]
                      simp [D.adjoint.psi0_eq_zero_of_mem_kerT hv])
      (fun v hv => by
        rw [AKMData.sqrtBal, ← inner_conj_symm, rsmul_eq_csmul', inner_smul_left,
          Complex.conj_ofReal, ← inner_conj_symm, ← innerSL_apply_apply ℂ v,
          ← (innerSL ℂ v).integral_comp_comm hint_bal]
        simp only [innerSL_apply_apply, rsmul_eq_csmul', inner_smul_right, inner_sub_right]
        rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => by
          rw [← ContinuousLinearMap.adjoint_inner_left, D.P0_adjoint_eq t,
            D.adjoint.P0_eq_self_of_mem_kerT hv t, sub_self, mul_zero]]
        simp)
  have hpsi_eq : ∀ s : ℝ, 0 < s →
      D.psi0 s (sqrtOp0 D Q (D.psi0SqDom hr x)) = D.psi0 s (D.sqrtBal (D.psi0SqDom hr x).val) :=
    fun s _ => by
      apply ext_inner_right ℂ; intro g
      rw [← ContinuousLinearMap.adjoint_inner_right, D.psi0_adjoint_eq s, sqrtOp0, K_upper_inner]
      have hcomm : ∀ a b, D.psi0 s (D.P0 a b) = D.P0 a (D.psi0 s b) := fun a b => by
        have h := fun c => congrArg (fun T : H₀ →L[ℂ] H₀ => T c) (D.P0_comm s a)
        simp only [AKMData.psi0, ContinuousLinearMap.comp_apply, sub_apply,
          ContinuousLinearMap.id_apply, map_sub] at h ⊢; rw [h, h]
      have hR : ⟪D.psi0 s (D.sqrtBal (D.psi0SqDom hr x).val), g⟫_ℂ =
          ((2 / Real.pi : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), (t ^ 2 : ℂ)⁻¹ *
            ⟪D.psi0 s ((D.psi0SqDom hr x).val - D.P0 t (D.psi0SqDom hr x).val), g⟫_ℂ := by
        rw [AKMData.sqrtBal, rsmul_eq_csmul', map_smul, ← rsmul_eq_csmul',
          ← (D.psi0 s).integral_comp_comm hint_bal,
          ← inner_conj_symm _ g, rsmul_eq_csmul', inner_smul_right,
          ← innerSL_apply_apply ℂ g,
          ← (innerSL ℂ g).integral_comp_comm ((D.psi0 s).integrable_comp hint_bal),
          map_mul, Complex.conj_ofReal, ← integral_conj]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by
          rw [innerSL_apply_apply, inner_conj_symm, rsmul_eq_csmul', map_smul, inner_smul_left,
            Complex.conj_ofReal]; push_cast; rfl
      rw [hR, show ∫ t in Ioi (0 : ℝ), ((1 : ℂ) / (t : ℂ)) *
          ⟪D.Q1 t (D.psi0SqDom hr x).apply, D.adjoint.psi0 t (D.adjoint.psi0 s g)⟫_ℂ =
        ∫ t in Ioi (0 : ℝ), (t ^ 2 : ℂ)⁻¹ *
          ⟪D.psi0 t (D.psi0 s ((D.psi0SqDom hr x).val - D.P0 t (D.psi0SqDom hr x).val)), g⟫_ℂ from
        setIntegral_congr_fun measurableSet_Ioi fun t ht => by
          rw [D.Q1_comp_T_eq ht.ne' (D.psi0SqDom hr x), ← D.psi0_adjoint_eq t,
            ContinuousLinearMap.adjoint_inner_right, ← D.psi0_adjoint_eq s,
            ContinuousLinearMap.adjoint_inner_right, rsmul_eq_csmul', map_smul, map_smul,
            inner_smul_left, Complex.conj_ofReal]
          have hsw : D.psi0 s (D.psi0 t ((D.psi0SqDom hr x).val - D.P0 t (D.psi0SqDom hr x).val)) =
              D.psi0 t (D.psi0 s ((D.psi0SqDom hr x).val - D.P0 t (D.psi0SqDom hr x).val)) := by
            simp only [AKMData.psi0, ContinuousLinearMap.comp_apply, sub_apply,
              ContinuousLinearMap.id_apply, map_sub]
            have h := fun a => congrArg (fun T : H₀ →L[ℂ] H₀ => T a) (D.P0_comm s t)
            simp only [ContinuousLinearMap.comp_apply] at h
            simp only [h]; abel
          rw [hsw]; push_cast; ring,
        show ((16 / Real.pi : ℝ) : ℂ) = ((2 / Real.pi : ℝ) : ℂ) * (8 : ℂ) by push_cast; ring,
        mul_assoc]; congr 1
      have hi1 := D.integrableOn_bal_P0 hr (D.psi0 s core)
      have hi2 : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹ •
          D.psi0 t (D.P0 r (D.psi0 s core) - D.P0 t (D.P0 r (D.psi0 s core)))) (Ioi 0) :=
        (hi1.norm.const_mul 2).mono'
          ((((continuousOn_id.pow 2).inv₀ fun t (ht : t ∈ Ioi (0 : ℝ)) =>
              pow_ne_zero 2 (ne_of_gt ht)).smul
            (D.psi0_continuousOn.clm_apply (continuousOn_const.sub
              ((ContinuousLinearMap.apply ℂ H₀ _).continuous.comp_continuousOn D.P0_continuousOn))))
            |>.aestronglyMeasurable measurableSet_Ioi)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by
            simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg t))]
            have hψ := (ContinuousLinearMap.le_opNorm (D.psi0 t)
                (D.P0 r (D.psi0 s core) - D.P0 t (D.P0 r (D.psi0 s core)))).trans
              (mul_le_mul_of_nonneg_right (D.norm_psi0_le t) (norm_nonneg _))
            have hinv : 0 ≤ (t ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg t)
            have hm := mul_le_mul_of_nonneg_left hψ hinv
            linarith)
      have hbr := congrArg (fun v => ⟪v, g⟫_ℂ) (D.bal_bridge_eq hr (D.psi0 s core))
      rw [← inner_conj_symm _ g, ← inner_conj_symm _ g,
        ← innerSL_apply_apply ℂ g, ← (innerSL ℂ g).integral_comp_comm hi1,
        rsmul_eq_csmul', inner_smul_right,
        ← innerSL_apply_apply ℂ g, ← (innerSL ℂ g).integral_comp_comm hi2,
        map_mul, Complex.conj_ofReal, ← integral_conj, ← integral_conj] at hbr
      rw [← integral_const_mul]
      calc ∫ t in Ioi (0 : ℝ), (8 : ℂ) * ((t ^ 2 : ℂ)⁻¹ *
              ⟪D.psi0 t (D.psi0 s ((D.psi0SqDom hr x).val - D.P0 t (D.psi0SqDom hr x).val)), g⟫_ℂ)
          = (8 : ℂ) * ∫ t in Ioi (0 : ℝ), starRingEnd ℂ (((innerSL ℂ) g)
              ((t ^ 2)⁻¹ • D.psi0 t
                (D.P0 r (D.psi0 s core) - D.P0 t (D.P0 r (D.psi0 s core))))) := by
              rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
                rw [hval, map_sub, hcomm r core, hcomm t, hcomm r core,
                  innerSL_apply_apply, inner_conj_symm,
                  rsmul_eq_csmul', inner_smul_left, Complex.conj_ofReal]; push_cast; rfl
        _ = ∫ t in Ioi (0 : ℝ), starRingEnd ℂ (((innerSL ℂ) g)
              ((t ^ 2)⁻¹ • (D.P0 r (D.psi0 s core) - D.P0 t (D.P0 r (D.psi0 s core))))) := by
              simpa [Complex.ofReal_ofNat] using hbr.symm
        _ = ∫ t in Ioi (0 : ℝ), (t ^ 2 : ℂ)⁻¹ *
              ⟪D.psi0 s ((D.psi0SqDom hr x).val - D.P0 t (D.psi0SqDom hr x).val), g⟫_ℂ :=
              setIntegral_congr_fun measurableSet_Ioi fun t _ => by
                rw [hval, map_sub, hcomm r core, hcomm t, hcomm r core,
                  innerSL_apply_apply, inner_conj_symm,
                  rsmul_eq_csmul', inner_smul_left, Complex.conj_ofReal]; push_cast; rfl
  have h0 := calderonEval_one_eq_projOrth D Q
    (sqrtOp0 D Q (D.psi0SqDom hr x) - D.sqrtBal (D.psi0SqDom hr x).val)
  rw [D.projKerTOrth_eq_self hdiff_orth] at h0
  have hz : calderonEval D Q (fun _ => 1) 1 zero_le_one aestronglyMeasurable_const
      (fun _ _ => by simp)
      (sqrtOp0 D Q (D.psi0SqDom hr x) - D.sqrtBal (D.psi0SqDom hr x).val) = 0 := by
    apply ext_inner_right ℂ; intro g
    rw [calderonEval, (rieszOfWeakIntegral D.psi0 D.adjoint.psi0 _ 12 Q.hC_Q Q.hC_Q zero_le_one
      D.psi0_continuousOn D.adjoint.psi0_continuousOn aestronglyMeasurable_const
      (fun _ _ => by simp) Q.psi0_sq_all Q.adjoint.psi0_sq_all).2.1]
    simp only [AKMData.psi0] at *
    rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => by
      rw [map_sub, hpsi_eq s hs, sub_self, inner_zero_left, mul_zero]]; simp
  exact sub_eq_zero.mp (h0.symm.trans hz)

/-- Exact Kato sesquilinear form identity on the core `{ψ_r(L₀)² x}`. -/
theorem sqrtBal_inner_eq_L0 {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (x z : H₀) :
    ⟪D.adjoint.sqrtBal (D.adjoint.psi0SqDom hr' z).val,
      D.sqrtBal (D.psi0SqDom hr x).val⟫_ℂ =
      ⟪(D.adjoint.psi0SqDom hr' z).apply, D.B (D.psi0SqDom hr x).apply⟫_ℂ := by
  let I0 := ContinuousLinearMap.id ℂ H₀ - D.P0 r
  let y := D.psi0SqDom hr x; let w := D.adjoint.psi0SqDom hr' z
  let Ly := (r ^ 2)⁻¹ • D.P0 r ((I0 ^ 3) x); let L2y := (r ^ 4)⁻¹ • (I0 ^ 4) x
  have hsm : ∀ (T : H₀ →L[ℂ] H₀) (a : ℝ) (v : H₀), T (a • v) = a • T v := fun T a v => by
    rw [rsmul_eq_csmul', map_smul, ← rsmul_eq_csmul']
  have hstep : I0 (D.P0 r ((I0 ^ 2) x)) = D.P0 r ((I0 ^ 3) x) := by
    change D.P0 r ((I0 ^ 2) x) - D.P0 r (D.P0 r ((I0 ^ 2) x)) = _
    rw [← map_sub, pow_succ']; rfl
  have h1 : D.sqrtBal y.val = D.sqrtInv0 Ly := by
    have hval : y.val = D.P0 r (D.P0 r ((I0 ^ 2) x)) := (D.P0_apply hr.ne' _).symm
    rw [hval, D.sqrtBal_P0_eq_sqrtInv0 hr (D.P0 r ((I0 ^ 2) x))]; congr 1
    exact congrArg ((r ^ 2)⁻¹ • ·) hstep
  have hLy_int : IntegrableOn (fun s : ℝ => D.P0 s Ly) (Ioi 0) :=
    IntegrableOn.congr_fun ((D.integrableOn_P0_one_sub_P0 hr (D.P0 r ((I0 ^ 2) x))).smul (r ^ 2)⁻¹)
      (fun s _ => by rw [show Ly = (r ^ 2)⁻¹ • D.P0 r ((I0 ^ 3) x) from rfl, hsm, ← hstep]; rfl)
      measurableSet_Ioi
  have h2_pt : ∀ t : ℝ, 0 < t → (t ^ 2)⁻¹ • (D.sqrtBal y.val - D.P0 t (D.sqrtBal y.val)) =
      D.P0 t (D.sqrtInv0 L2y) := fun t ht => by
    have hL2_int : IntegrableOn (fun s : ℝ => D.P0 s L2y) (Ioi 0) :=
      IntegrableOn.congr_fun ((D.integrableOn_P0_one_sub_P0 hr ((I0 ^ 3) x)).smul (r ^ 4)⁻¹)
        (fun s _ => by rw [show L2y = (r ^ 4)⁻¹ • (I0 ^ 4) x from rfl, hsm, pow_succ']; rfl)
        measurableSet_Ioi
    rw [h1, AKMData.sqrtInv0, hsm, ← smul_sub, ← (D.P0 t).integral_comp_comm hLy_int,
      AKMData.sqrtInv0, hsm, smul_comm (t ^ 2)⁻¹ (2 / Real.pi)]; congr 1
    rw [← integral_sub hLy_int ((D.P0 t).integrable_comp hLy_int),
      ← integral_smul, ← (D.P0 t).integral_comp_comm hL2_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    let w3 := (I0 ^ 3) x
    have hEq := congrArg (fun T : H₀ →L[ℂ] H₀ => T w3) (D.P0_comp_one_sub_P0_eq ht.ne' hr.ne')
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.id_apply, map_sub] at hEq
    have hts : D.P0 t (D.P0 s (D.P0 r w3)) = D.P0 s (D.P0 t (D.P0 r w3)) :=
      congrArg (fun T : H₀ →L[ℂ] H₀ => T (D.P0 r w3)) (D.P0_comm t s)
    have hst : D.P0 s (D.P0 t (I0 w3)) = D.P0 t (D.P0 s (I0 w3)) :=
      congrArg (fun T : H₀ →L[ℂ] H₀ => T (I0 w3)) (D.P0_comm s t)
    have htr : D.P0 t (D.P0 r w3) = D.P0 r (D.P0 t w3) :=
      congrArg (fun T : H₀ →L[ℂ] H₀ => T w3) (D.P0_comm t r)
    change (t ^ 2)⁻¹ • (D.P0 s ((r ^ 2)⁻¹ • D.P0 r w3) - D.P0 t (D.P0 s ((r ^ 2)⁻¹ • D.P0 r w3))) =
      D.P0 t (D.P0 s ((r ^ 4)⁻¹ • (I0 ^ 4) x))
    rw [hsm, hsm, ← smul_sub, smul_comm (t ^ 2)⁻¹ (r ^ 2)⁻¹, hts, ← map_sub,
      ← hsm (D.P0 s) (t ^ 2)⁻¹, htr, ← hEq, hsm, hsm, smul_smul,
      show (r ^ 2)⁻¹ * (r ^ 2)⁻¹ = (r ^ 4)⁻¹ by ring,
      show (I0 ^ 4) x = I0 w3 by rw [pow_succ']; rfl,
      ← map_sub, show w3 - D.P0 r w3 = I0 w3 from rfl, hsm, hst]
  have hL2y_int : IntegrableOn (fun t : ℝ => D.P0 t (D.sqrtInv0 L2y)) (Ioi 0) := by
    have hi : IntegrableOn (fun s : ℝ => D.P0 s ((r ^ 4)⁻¹ • (I0 ^ 3) x)) (Ioi 0) :=
      IntegrableOn.congr_fun ((D.integrableOn_P0_one_sub_P0 hr ((I0 ^ 2) x)).smul (r ^ 4)⁻¹)
        (fun s _ => by rw [hsm, pow_succ']; rfl) measurableSet_Ioi
    rw [show D.sqrtInv0 L2y = I0 (D.sqrtInv0 ((r ^ 4)⁻¹ • (I0 ^ 3) x)) by
      simp only [AKMData.sqrtInv0]; rw [hsm]; congr 1
      rw [← I0.integral_comp_comm hi]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by
        have hsr : D.P0 s (D.P0 r ((I0 ^ 3) x)) = D.P0 r (D.P0 s ((I0 ^ 3) x)) :=
          congrArg (fun T : H₀ →L[ℂ] H₀ => T ((I0 ^ 3) x)) (D.P0_comm s r)
        change D.P0 s ((r ^ 4)⁻¹ • (I0 ^ 4) x) =
          D.P0 s ((r ^ 4)⁻¹ • (I0 ^ 3) x) - D.P0 r (D.P0 s ((r ^ 4)⁻¹ • (I0 ^ 3) x))
        rw [hsm, hsm, hsm, ← smul_sub, ← hsr, ← map_sub]; congr 1]
    exact D.integrableOn_P0_one_sub_P0 hr _
  have hbal_sq : D.sqrtBal (D.sqrtBal y.val) = Ly := by
    rw [AKMData.sqrtBal, setIntegral_congr_fun measurableSet_Ioi fun t ht => h2_pt t ht]
    have hsq := D.sqrtInv0_sq_eq hr ((r ^ 2)⁻¹ • (I0 ^ 2) x)
    have harg : (r ^ 2)⁻¹ • ((I0 ^ 2) ((r ^ 2)⁻¹ • (I0 ^ 2) x)) = L2y := by
      rw [hsm, smul_smul, show (r ^ 2)⁻¹ * (r ^ 2)⁻¹ = (r ^ 4)⁻¹ by ring]
      change (r ^ 4)⁻¹ • (I0 ^ 2 * I0 ^ 2) x = (r ^ 4)⁻¹ • (I0 ^ 4) x; rw [← pow_add]
    have hres : D.psi0 r ((r ^ 2)⁻¹ • (I0 ^ 2) x) = Ly := by
      change D.P0 r (I0 ((r ^ 2)⁻¹ • (I0 ^ 2) x)) = (r ^ 2)⁻¹ • D.P0 r ((I0 ^ 3) x)
      rw [hsm, hsm]; congr 2
    rw [harg, hres] at hsq; exact hsq
  have hw_int : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹ • (w.val - D.adjoint.P0 t w.val)) (Ioi 0) := by
    have hval : w.val = D.adjoint.P0 r'
        (D.adjoint.P0 r' (((ContinuousLinearMap.id ℂ H₀ - D.adjoint.P0 r') ^ 2) z)) :=
      (D.adjoint.P0_apply hr'.ne' _).symm
    simpa [hval] using D.adjoint.integrableOn_bal_P0 hr'
      (D.adjoint.P0 r' (((ContinuousLinearMap.id ℂ H₀ - D.adjoint.P0 r') ^ 2) z))
  have hinner : ⟪D.adjoint.sqrtBal w.val, D.sqrtBal y.val⟫_ℂ =
      ⟪w.val, D.sqrtBal (D.sqrtBal y.val)⟫_ℂ := by
    rw [show D.adjoint.sqrtBal w.val = (2 / Real.pi) •
        ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ • (w.val - D.adjoint.P0 t w.val) from rfl,
      show D.sqrtBal (D.sqrtBal y.val) = (2 / Real.pi) •
        ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ • (D.sqrtBal y.val - D.P0 t (D.sqrtBal y.val)) from rfl,
      rsmul_eq_csmul', rsmul_eq_csmul', inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    congr 1; rw [← inner_conj_symm _ (D.sqrtBal y.val), ← innerSL_apply_apply ℂ (D.sqrtBal y.val),
      ← (innerSL ℂ (D.sqrtBal y.val)).integral_comp_comm hw_int, ← integral_conj,
      ← innerSL_apply_apply ℂ w.val, ← (innerSL ℂ w.val).integral_comp_comm
        (IntegrableOn.congr_fun hL2y_int (fun t ht => (h2_pt t ht).symm) measurableSet_Ioi)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      rw [innerSL_apply_apply, innerSL_apply_apply, inner_conj_symm, rsmul_eq_csmul',
        rsmul_eq_csmul', inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_sub_left,
        inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right, ← D.P0_adjoint_eq t,
        ContinuousLinearMap.adjoint_adjoint]
  rw [hinner, hbal_sq, ← D.psi0SqDom_L0 hr x ⟨w.val, w.mem⟩]; rfl

/-- Density criterion on `dom(T)` via the `ψ_r(L₀)²` core. -/
theorem AKMData.apply_eq_zero_of_psi0Sq (u : D.GraphDom) (g : H₁ →L[ℂ] ℂ)
    (hvan : ∀ {r : ℝ} (hr : 0 < r), g (D.psi0SqDom hr u.val).apply = 0) : g u.apply = 0 := by
  let ψ1 : ℝ → H₁ →L[ℂ] H₁ := fun r => (D.P1 r).comp (ContinuousLinearMap.id ℂ H₁ - D.P1 r)
  have hTpsi : ∀ {r : ℝ} (hr : 0 < r), (D.psi0SqDom hr u.val).apply = (ψ1 r).comp (ψ1 r) u.apply :=
    fun {r} hr => by
      let a1 := u - D.P0Dom r u.val; let a2 := a1 - D.P0Dom r a1.val
      have ha1v : a1.val = u.val - D.P0 r u.val := by
        change u.val - (D.P0Dom r u.val).val = u.val - D.P0 r u.val
        rw [← D.P0_apply hr.ne']
      have ha1a : a1.apply = u.apply - D.P1 r u.apply := by
        have hsub : a1.apply = u.apply - (D.P0Dom r u.val).apply :=
          map_sub D.T.toFun ⟨u.val, u.mem⟩ ⟨(D.P0Dom r u.val).val, (D.P0Dom r u.val).mem⟩
        rw [hsub, D.T_P0Dom_eq_P1 hr.ne' u]
      have ha2v : a2.val = ((ContinuousLinearMap.id ℂ H₀ - D.P0 r) ^ 2) u.val := by
        change a1.val - (D.P0Dom r a1.val).val = _
        rw [← D.P0_apply hr.ne', ha1v]; simp [sq, map_sub]
      have ha2a : a2.apply = ((ContinuousLinearMap.id ℂ H₁ - D.P1 r) ^ 2) u.apply := by
        have hsub : a2.apply = a1.apply - (D.P0Dom r a1.val).apply :=
          map_sub D.T.toFun ⟨a1.val, a1.mem⟩ ⟨(D.P0Dom r a1.val).val, (D.P0Dom r a1.val).mem⟩
        rw [hsub, D.T_P0Dom_eq_P1 hr.ne' a1, ha1a]; simp [sq, map_sub]
      have h3 := D.T_P0Dom_eq_P1 hr.ne' (D.P0Dom r a2.val)
      rw [show (D.P0Dom r a2.val).val = D.P0 r a2.val from (D.P0_apply hr.ne' _).symm,
        D.T_P0Dom_eq_P1 hr.ne' a2, ha2a] at h3
      change (D.P0Dom r (D.P0 r (((ContinuousLinearMap.id ℂ H₀ - D.P0 r) ^ 2) u.val))).apply = _
      rw [← ha2v, h3]; simp [ψ1, sq, map_sub]
  have hseq : ∀ k : ℕ, g (((3 : ℝ) • D.P1 ((k + 1 : ℝ)⁻¹) ^ 2 -
      (2 : ℝ) • D.P1 ((k + 1 : ℝ)⁻¹) ^ 3) u.apply -
      ((3 : ℝ) • D.P1 (k + 1 : ℝ) ^ 2 - (2 : ℝ) • D.P1 (k + 1 : ℝ) ^ 3) u.apply) = 0 := fun k => by
    have hε : 0 < (k + 1 : ℝ)⁻¹ := by positivity
    have hεR : (k + 1 : ℝ)⁻¹ ≤ (k + 1 : ℝ) :=
      (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
    have hψc : ContinuousOn ψ1 (Ioi 0) :=
      D.P1_continuousOn.clm_comp (continuousOn_const.sub D.P1_continuousOn)
    have hop : IntervalIntegrable (fun r : ℝ => r⁻¹ • (ψ1 r).comp (ψ1 r)) volume
        ((k + 1 : ℝ)⁻¹) (k + 1 : ℝ) :=
      ((continuousOn_id.inv₀ fun r (hr : r ∈ Icc _ _) => (lt_of_lt_of_le hε hr.1).ne').smul
        ((hψc.mono fun r (hr : r ∈ Icc _ _) => lt_of_lt_of_le hε hr.1).clm_comp
          (hψc.mono fun r (hr : r ∈ Icc _ _) =>
            lt_of_lt_of_le hε hr.1))).intervalIntegrable_of_Icc hεR
    have hop_u : IntervalIntegrable (fun r : ℝ => r⁻¹ • ((ψ1 r).comp (ψ1 r) u.apply)) volume
        ((k + 1 : ℝ)⁻¹) (k + 1 : ℝ) :=
      ((continuousOn_id.inv₀ fun r (hr : r ∈ Icc _ _) => (lt_of_lt_of_le hε hr.1).ne').smul
        ((hψc.mono fun r (hr : r ∈ Icc _ _) => lt_of_lt_of_le hε hr.1).clm_apply
          (((ContinuousLinearMap.apply ℂ H₁ u.apply).continuous.comp_continuousOn hψc).mono
            fun r (hr : r ∈ Icc _ _) =>
              lt_of_lt_of_le hε hr.1))).intervalIntegrable_of_Icc hεR
    have hsm : ∀ (a : ℝ) (v : H₁), g (a • v) = a • g v := fun a v => by
      rw [rsmul_eq_csmul', map_smul, ← rsmul_eq_csmul']
    rw [← sub_apply, (congrArg (fun T : H₁ →L[ℂ] H₁ => T u.apply)
        (calderon_ftc_of_hasDerivAt D.P1 D.P1_continuousOn
          (fun ht => D.hasDerivAt_P1 ht) hε hεR)).symm,
      smul_apply, hsm,
      show g ((∫ t in ((k + 1 : ℝ)⁻¹)..(k + 1 : ℝ), t⁻¹ • (ψ1 t).comp (ψ1 t)) u.apply) =
        g (((ContinuousLinearMap.apply ℂ H₁) u.apply)
          (∫ t in ((k + 1 : ℝ)⁻¹)..(k + 1 : ℝ), t⁻¹ • (ψ1 t).comp (ψ1 t))) from rfl,
      ← (ContinuousLinearMap.apply ℂ H₁ u.apply).intervalIntegral_comp_comm hop,
      show (fun x : ℝ => ((ContinuousLinearMap.apply ℂ H₁) u.apply)
        (x⁻¹ • (ψ1 x).comp (ψ1 x))) = fun x : ℝ => x⁻¹ • ((ψ1 x).comp (ψ1 x) u.apply) from rfl,
      ← g.intervalIntegral_comp_comm hop_u,
      intervalIntegral.integral_of_le hεR,
      setIntegral_congr_fun measurableSet_Ioc fun r hr => by
        rw [hsm, ← hTpsi (lt_trans hε hr.1), hvan (lt_trans hε hr.1), smul_zero]]; simp
  have hv_cl : u.apply ∈ D.clRangeT := Submodule.le_topologicalClosure _ ⟨⟨u.val, u.mem⟩, rfl⟩
  have hlim := tendsto_cubic_resolvent D.P1 (by have := D.hM_pos; have := D.hκ; positivity)
    D.norm_P1_le u.apply 0 (D.tendsto_P1_zero_of_mem_clRangeT hv_cl)
    (D.tendsto_P1_atTop_of_mem_clRangeT hv_cl) (fun _ => map_zero _)
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique (g.continuous.tendsto _ |>.comp hlim)
    (tendsto_const_nhds.congr fun k => (hseq k).symm)

/-- Exact Kato sesquilinear form identity on all of `dom(T)`. -/
theorem akm_kato_form_eq (u w : D.GraphDom) :
    ⟪sqrtOp0 D.adjoint Q.adjoint ⟨w.val, w.mem⟩, sqrtOp0 D Q u⟫_ℂ = ⟪w.apply, D.B u.apply⟫_ℂ := by
  have hstep1 : ∀ {r' : ℝ} (hr' : 0 < r') (z : H₀) (u : D.GraphDom),
      ⟪sqrtOp0 D.adjoint Q.adjoint (D.adjoint.psi0SqDom hr' z), sqrtOp0 D Q u⟫_ℂ =
        ⟪(D.adjoint.psi0SqDom hr' z).apply, D.B u.apply⟫_ℂ := fun hr' z u =>
    sub_eq_zero.mp <| D.apply_eq_zero_of_psi0Sq u
      ((innerSL ℂ (sqrtOp0 D.adjoint Q.adjoint (D.adjoint.psi0SqDom hr' z))).comp (kUpper D Q) -
        (innerSL ℂ (D.adjoint.psi0SqDom hr' z).apply).comp D.B) fun hr => by
      simp only [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [← sqrtOp0, sqrtOp0_eq_sqrtBal_of_psi0_sq D.adjoint Q.adjoint hr' z,
        sqrtOp0_eq_sqrtBal_of_psi0_sq D Q hr u.val]
      exact sub_eq_zero.mpr (sqrtBal_inner_eq_L0 D hr hr' u.val z)
  have h2 := D.adjoint.apply_eq_zero_of_psi0Sq ⟨w.val, w.mem⟩
    ((innerSL ℂ (sqrtOp0 D Q u)).comp (kUpper D.adjoint Q.adjoint) -
      innerSL ℂ (D.B u.apply)) fun hr' => by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    simpa [inner_conj_symm, sqrtOp0] using
      sub_eq_zero.mpr (congrArg (starRingEnd ℂ) (hstep1 hr' w.val u))
  have h2' := congrArg (starRingEnd ℂ) (sub_eq_zero.mp h2)
  have h2'' : ⟪sqrtOp0 D.adjoint Q.adjoint ⟨w.val, w.mem⟩, sqrtOp0 D Q u⟫_ℂ =
      ⟪(⟨w.val, w.mem⟩ : D.adjoint.GraphDom).apply, D.B u.apply⟫_ℂ := by
    simpa [inner_conj_symm, sqrtOp0] using h2'
  exact h2''.trans rfl
/-- Exact left-inverse identity `kLower (kUpper (T u)) = T u` for all `u ∈ dom(T)`. -/
theorem K_lower_comp_K_upper_eq (u : D.GraphDom) :
    kLower D Q (kUpper D Q u.apply) = u.apply := by
  have hmem : kLower D Q (kUpper D Q u.apply) - u.apply ∈ D.kerTstarB ⊓ D.clRangeT := by
    refine ⟨fun w => ?_, D.clRangeT.sub_mem (K_lower_mem_clRangeT D Q _)
      (Submodule.le_topologicalClosure _ ⟨⟨u.val, u.mem⟩, rfl⟩)⟩
    have hform := akm_kato_form_eq D Q u w
    have hw : (⟨w.val, w.mem⟩ : D.adjoint.GraphDom).apply = w.apply := rfl
    simp only [sqrtOp0, hw] at hform
    rw [← ContinuousLinearMap.adjoint_inner_right,
      AKMQuadraticEstimates.adjoint_adjoint_eq Q,
      ContinuousLinearMap.comp_apply] at hform
    rw [map_sub, inner_sub_right, hform, sub_self]
  have hdisj := D.akm_hodge_splitting.2.1
  rw [Submodule.disjoint_def] at hdisj
  exact sub_eq_zero.mp (hdisj _ hmem.1 hmem.2)

/-- **Abstract Kato Square-Root Theorem (Axelsson–Keith–McIntosh)**:
For any AKM pair `D = (T, B)` satisfying `Q : AKMQuadraticEstimates D`, `√(L₀) := sqrtOp0 D Q`
on `dom(T)` satisfies:
1. Exact sesquilinear form identity `⟪√(L₀*) w, √(L₀) u⟫_ℂ = ⟪T w, B (T u)⟫_ℂ`;
2. Exact upper integral representation
   `⟪√(L₀) u, g⟫_ℂ = (16 / π) ∫₀^∞ ⟪Q₁(t) (T u), ψ(t² L₀*) g⟫_ℂ / t dt`
   and bound `‖√(L₀) u‖ ≤ ((16 / π) * M * C_Q²) * ‖T u‖`;
3. Exact lower integral representation
   `⟪T u, v⟫_ℂ = (16 / π) ∫₀^∞ ⟪ψ(t² L₀) (√(L₀) u), P0Div*(t) v⟫_ℂ / t dt`
   and bound `‖T u‖ ≤ ((16 / π) * C_Q²) * ‖√(L₀) u‖`. -/
theorem akm_abstract_kato_sqrt :
    (∀ u w : D.GraphDom,
      ⟪sqrtOp0 D.adjoint Q.adjoint ⟨w.val, w.mem⟩, sqrtOp0 D Q u⟫_ℂ = ⟪w.apply, D.B u.apply⟫_ℂ) ∧
    (∀ (u : D.GraphDom) (g : H₀),
      ⟪sqrtOp0 D Q u, g⟫_ℂ = ((16 / Real.pi : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), ((1 : ℂ) / (t : ℂ)) * ⟪D.Q1 t u.apply, D.adjoint.psi0 t g⟫_ℂ) ∧
    (∀ u : D.GraphDom,
      ‖sqrtOp0 D Q u‖ ≤ ((16 / Real.pi) * D.M * Q.cQ ^ 2) * ‖u.apply‖) ∧
    (∀ (u : D.GraphDom) (v : H₁),
      ⟪u.apply, v⟫_ℂ = ((16 / Real.pi : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ),
          ((1 : ℂ) / (t : ℂ)) * ⟪D.psi0 t (sqrtOp0 D Q u), D.adjoint.P0Div t v⟫_ℂ) ∧
    (∀ u : D.GraphDom,
      ‖u.apply‖ ≤ ((16 / Real.pi) * Q.cQ ^ 2) * ‖sqrtOp0 D Q u‖) :=
  ⟨akm_kato_form_eq D Q,
   fun u g => K_upper_inner D Q u.apply g,
   fun u => (ContinuousLinearMap.le_opNorm (kUpper D Q) u.apply).trans
     (mul_le_mul_of_nonneg_right (norm_K_upper_le D Q) (norm_nonneg _)),
   fun u v => by
     have h := K_lower_inner D Q (sqrtOp0 D Q u) v
     rw [sqrtOp0, K_lower_comp_K_upper_eq D Q u] at h; exact h,
   fun u => by
     have h := (ContinuousLinearMap.le_opNorm (kLower D Q) (sqrtOp0 D Q u)).trans
       (mul_le_mul_of_nonneg_right (norm_K_lower_le D Q) (norm_nonneg _))
     rwa [sqrtOp0, K_lower_comp_K_upper_eq D Q u] at h⟩

end AKMOperators
end BotgeAnalysis2Lean.Frontiers
