/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.ParaCompositionCore

/-!
# Paradifferential Composition Theorem (Theorem 4.3 (2))

This module completes the proof of **Theorem 4.3 (2) (Composition)** of Analysis Book Three:
`T_a ∘ T_b - T_{a #_r b} : BesovSpace n s p q →L[ℂ] BesovSpace n (s - m₁ - m₂ + r) p q`
by proving the `L^p` bound on the order-`⌈r⌉` Taylor remainder (`exists_eLpNorm_compTaylorErr_le`)
and assembling the full Besov remainder operator (`paraCompRemainderCLM`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

section Composition

/-- Top-order derivative symbol `∂_ξ^α a` cast to exact order `m₁ - ⌈r⌉`. -/
private def compTaylorDerivSym {n : ℕ} {m₁ r : ℝ} (a : SymbolClass n m₁ r)
    (α : MultiIndex n) (hα : α ∈ multiIndexShell n (Nat.ceil r)) :
    SymbolClass n (m₁ - (Nat.ceil r : ℝ)) r :=
  have hord : m₁ - (Paradifferential.multiIndexAbs α : ℝ) = m₁ - (Nat.ceil r : ℝ) := by
    rw [mem_multiIndexShell_iff.mp hα]
  hord ▸ symDerivXi α a

/-- Continuous `(τ, t)` integrand for multi-index `α` (`|α| = ⌈r⌉`) in the Taylor remainder. -/
private def compTaylorIntegrand {n : ℕ} {m₁ m₂ r : ℝ}
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r)
    (α : MultiIndex n) (hα : α ∈ multiIndexShell n (Nat.ceil r))
    (k : ℤ) (u : PeriodicDist n) (τ : ℝ) (t : Torus n) : ℂ :=
  (((1 - τ) ^ (Nat.ceil r - 1) : ℝ) : ℂ) *
    ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
      (lpLowSmooth (k - 2) (wideElemCoeff (compTaylorDerivSym a α hα) k ℓ.1).toDist).onTorus t *
        (SmoothPeriodic.multiDeriv α (lpLowSmooth (k - 2) (elemCoeff b k ℓ.2).toDist)).onTorus
          (t + shiftTorusScaled τ k ℓ.1) *
        lpBlockFun k u (t + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)

/-- Pointwise integral representation of `(compTaylorErr a b k u).onTorus t` (`k ≥ 4`). -/
private theorem compTaylorErr_onTorus_eq {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) {k : ℤ} (hk : 4 ≤ k)
    (u : PeriodicDist n) (t : Torus n) :
    (compTaylorErr a b k u).onTorus t =
      ∑ x ∈ (multiIndexShell n (Nat.ceil r)).attach,
        ((((Nat.ceil r : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) *
          (Complex.I ^ Nat.ceil r)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nat.ceil r : ℝ) + m₂))) : ℝ) : ℂ)) *
          ∫ τ in (0 : ℝ)..1, compTaylorIntegrand a b x.1 x.2 k u τ t := by
  classical
  set Nr : ℕ := Nat.ceil r
  have hNr_ge1 : 1 ≤ Nr := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
  have hL0 : 0 ≤ lpUniformConst n * ‖metivierToContinuous n hr‖ :=
    mul_nonneg (lpUniformConst_nonneg n) (ContinuousLinearMap.opNorm_nonneg _)
  have htop_ex : ∀ x : {α // α ∈ multiIndexShell n Nr},
      ∃ Ctop : ℝ, 0 < Ctop ∧ ∀ (J : ℕ) (f : MetivierSpace n r),
        ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (J : ℤ) f.toDist)).onTorus‖ ≤
          Ctop * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖f‖ := fun x =>
    exists_topDeriv_lpLowSmooth_bound n hr x.1 (mem_multiIndexShell_iff.mp x.2)
  choose Ctop hCtop_pos hCtop_bd using htop_ex
  set J : ℕ := (k - 2).toNat
  have hJ_eq : (J : ℤ) = k - 2 := Int.toNat_of_nonneg (by omega)
  have hdec_b := elemCoeff_decay_and_reconstruct (n + 2) b
  rcases hdec_b.2 le_rfl k (by omega) with ⟨hsum_b, hrec_b⟩
  have hcast_val : ∀ {o₁ o₂ : ℝ} (h : o₁ = o₂) (w : SymbolClass n o₁ r)
      (ξ : EuclideanSpace ℝ (Fin n)), (h ▸ w : SymbolClass n o₂ r).val ξ = w.val ξ := by
    rintro o₁ _ rfl w ξ; rfl
  let aDeriv : {α // α ∈ multiIndexShell n Nr} → SymbolClass n (m₁ - (Nr : ℝ)) r := fun x =>
    compTaylorDerivSym a x.1 x.2
  let coeffA : {α // α ∈ multiIndexShell n Nr} → (Fin n → ℤ) → MetivierSpace n r :=
    fun x ℓ₁ => wideElemCoeff (aDeriv x) k ℓ₁
  obtain ⟨y, rfl⟩ := torusMk_surjective n t
  unfold compTaylorErr
  rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply]
  let S : Finset (Freq n) := (freqBox n (lpFreqBound k)).filter
    (fun q => dyadicBump k (freqToEuc q) ≠ 0)
  let vHat : Freq n → ℂ := fun q =>
    (dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q
  let qTerm : Freq n → SmoothPeriodic n := fun q =>
    ∑ p ∈ freqBox n (lpFreqBound (k - 2)),
      (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p •
        (lpLowSmooth (k - 2)
          (mvTaylorRemainder a.extVal Nr
            ((2 * Real.pi) • freqToEuc q) ((2 * Real.pi) • freqToEuc p)).toDist *
          SmoothPeriodic.fourierChar (q + p))
  change ∑ q ∈ freqBox n (lpFreqBound k), (vHat q • qTerm q) y = _
  have hfilt : ∑ q ∈ freqBox n (lpFreqBound k), (vHat q • qTerm q) y =
      ∑ q ∈ S, (vHat q • qTerm q) y :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => by
      simp only [Finset.mem_filter, hq, true_and, not_not] at hnot
      rw [SmoothPeriodic.smul_apply]; simp [vHat, hnot]).symm
  rw [hfilt]
  let evT : MetivierSpace n r →L[ℂ] ℂ :=
    (ContinuousMap.evalCLM ℂ (torusMk y)).comp (lpLowMetivierCLM n hr (k - 2))
  -- Expand each `(q, p)` term using Taylor remainder + `wideElemCoeff` + `hrec_b`.
  have hqp_term : ∀ q ∈ S, ∀ p ∈ freqBox n (lpFreqBound (k - 2)),
      (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p *
        ((lpLowSmooth (k - 2)
          (mvTaylorRemainder a.extVal Nr
            ((2 * Real.pi) • freqToEuc q) ((2 * Real.pi) • freqToEuc p)).toDist *
          SmoothPeriodic.fourierChar (q + p)) y) =
      ∑ x ∈ (multiIndexShell n Nr).attach,
        ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂))) : ℝ) : ℂ)) *
          ∫ τ in (0 : ℝ)..1,
            (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
              (∑' ℓ₁ : Fin n → ℤ,
                (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).onTorus (torusMk y) *
                  symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
                  symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p))) *
              (∑' ℓ₂ : Fin n → ℤ,
                (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                  (elemCoeff b k ℓ₂).toDist)).fourierCoeff p *
                  symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q)) *
              UnitAddTorus.mFourier (q + p) (torusMk y) := by
    intro q hq p _
    by_cases hp_low : dyadicLowBump (k - 2) (freqToEuc p) = 0
    · have h0_b : SmoothPeriodic.fourierCoeff
          (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist) p = 0 := by
        rw [fourierCoeff_lpLowSmooth, hp_low]; simp
      have h0_c : ∀ x : {α // α ∈ multiIndexShell n Nr}, ∀ ℓ₂ : Fin n → ℤ,
          (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
            (elemCoeff b k ℓ₂).toDist)).fourierCoeff p = 0 := fun x ℓ₂ => by
        rw [SmoothPeriodic.fourierCoeff_multiDeriv, fourierCoeff_lpLowSmooth, hp_low]; simp
      simp [h0_b, h0_c]
    · have hne_q : dyadicBump k (freqToEuc q) ≠ 0 := (Finset.mem_filter.mp hq).2
      have hq_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc q‖ := by
        by_contra hle; push Not at hle; exact hne_q (dyadicBump_eq_zero_of_norm_le (by omega) hle)
      have hq_hi : ‖freqToEuc q‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ k := by
        by_contra hge; push Not at hge; exact hne_q (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
      have hp_lt : ‖freqToEuc p‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ (k - 2) := by
        by_contra hge; push Not at hge
        exact hp_low (dyadicLowBump_eq_zero_of_norm_ge (by omega) hge)
      have h2sub : (2 : ℝ) ^ (k - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ k := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      rw [SmoothPeriodic.mul_apply, ← SmoothPeriodic.onTorus_torusMk,
        ← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]
      have htay := mvTaylorRemainder_eq_multiIndex_sum hNr_ge1
        (a.contDiff_extVal.of_le (by simp))
        ((2 * Real.pi) • freqToEuc q) ((2 * Real.pi) • freqToEuc p)
      have hev_tay : (lpLowSmooth (k - 2)
          (mvTaylorRemainder a.extVal Nr
            ((2 * Real.pi) • freqToEuc q) ((2 * Real.pi) • freqToEuc p)).toDist).onTorus
          (torusMk y) =
          ∑ x ∈ (multiIndexShell n Nr).attach,
            ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) *
              multiIndexMonomial x.1 ((2 * Real.pi) • freqToEuc p) : ℝ)) : ℂ) *
              ∫ τ in (0 : ℝ)..1, (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
                evT (partialDerivMulti x.1 a.extVal
                  ((2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p))) := by
        change evT (mvTaylorRemainder a.extVal Nr _ _) = _
        rw [htay, map_sum, ← Finset.sum_attach (multiIndexShell n Nr)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsm : evT ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ)) *
              multiIndexMonomial x.1 ((2 * Real.pi) • freqToEuc p)) •
              ∫ τ in (0 : ℝ)..1, ((1 - τ) ^ (Nr - 1)) •
                partialDerivMulti x.1 a.extVal
                  ((2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p))) =
            ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) *
              multiIndexMonomial x.1 ((2 * Real.pi) • freqToEuc p) : ℝ)) : ℂ) *
              evT (∫ τ in (0 : ℝ)..1, ((1 - τ) ^ (Nr - 1)) •
                partialDerivMulti x.1 a.extVal
                  ((2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p))) :=
          ((evT.restrictScalars ℝ).map_smul _ _).trans Complex.real_smul
        rw [hsm]; congr 1
        have hcont_int : Continuous (fun τ : ℝ => ((1 - τ) ^ (Nr - 1)) •
            partialDerivMulti x.1 a.extVal
              ((2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p))) := by
          have hpd_cont : Continuous (partialDerivMulti x.1 a.extVal) := by
            unfold partialDerivMulti
            exact (ContinuousMultilinearMap.apply ℝ
              (fun _ : Fin (Paradifferential.multiIndexAbs x.1) => EuclideanSpace ℝ (Fin n))
              (MetivierSpace n r)
              (fun j => EuclideanSpace.single (multiIndexTuple x.1 j) (1 : ℝ))).continuous.comp
              (a.contDiff_extVal.continuous_iteratedFDeriv (by simp))
          exact ((continuous_const.sub continuous_id).pow (Nr - 1)).smul
            (hpd_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
        change (evT.restrictScalars ℝ) (∫ τ in (0 : ℝ)..1, ((1 - τ) ^ (Nr - 1)) •
            partialDerivMulti x.1 a.extVal
              ((2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p))) = _
        rw [← (evT.restrictScalars ℝ).intervalIntegral_comp_comm
          (hcont_int.intervalIntegrable 0 1)]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        exact ((evT.restrictScalars ℝ).map_smul _ _).trans Complex.real_smul
      rw [hev_tay, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hα_abs : Paradifferential.multiIndexAbs x.1 = Nr := mem_multiIndexShell_iff.mp x.2
      -- Expand `b.val (2π q)` via `hrec_b` and convert `(2π p)^x.1` into `∂_x^{x.1}`!
      have hb_exp : ((multiIndexMonomial x.1 ((2 * Real.pi) • freqToEuc p) : ℝ) : ℂ) *
          (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p =
          (Complex.I ^ Nr)⁻¹ * ((((2 : ℝ) ^ ((k : ℝ) * m₂)) : ℝ) : ℂ) *
            ∑' ℓ₂ : Fin n → ℤ,
              (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                (elemCoeff b k ℓ₂).toDist)).fourierCoeff p *
                symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) := by
        rw [multiIndexMonomial_two_pi_freq_eq x.1 p, hα_abs, mul_assoc, mul_assoc]
        congr 1
        let fcpCLM : MetivierSpace n r →L[ℂ] ℂ :=
          LinearMap.mkContinuous
            { toFun := fun f =>
                SmoothPeriodic.fourierCoeff
                  (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2) f.toDist)) p
              map_add' := fun f g => by
                change SmoothPeriodic.fourierCoeff
                  (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2) (f.toDist + g.toDist))) p = _
                rw [map_add, map_add, SmoothPeriodic.fourierCoeff_add]
              map_smul' := fun c f => by
                change SmoothPeriodic.fourierCoeff
                  (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2) (c • f.toDist))) p = _
                rw [map_smul, map_smul, SmoothPeriodic.fourierCoeff_smul, RingHom.id_apply,
                  smul_eq_mul] }
            (‖fourierDerivSymbol x.1 p‖ * lpUniformConst n * ‖metivierToContinuous n hr‖)
            fun f => by
              change ‖SmoothPeriodic.fourierCoeff
                (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2) f.toDist)) p‖ ≤ _
              rw [SmoothPeriodic.fourierCoeff_multiDeriv, norm_mul]
              have hfc_le : ‖(lpLowSmooth (k - 2) f.toDist).fourierCoeff p‖ ≤
                  ‖(lpLowSmooth (k - 2) f.toDist).onTorus‖ :=
                norm_fourierCoeff_le_onTorus _ p
              have hlow_bd : ‖(lpLowSmooth (k - 2) f.toDist).onTorus‖ ≤
                  lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖f‖ :=
                ((lpLowMetivierCLM n hr (k - 2)).le_opNorm f).trans
                  (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (k - 2))
                    (norm_nonneg f))
              calc ‖fourierDerivSymbol x.1 p‖ * ‖(lpLowSmooth (k - 2) f.toDist).fourierCoeff p‖
                  ≤ ‖fourierDerivSymbol x.1 p‖ *
                      (lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖f‖) :=
                    mul_le_mul_of_nonneg_left (hfc_le.trans hlow_bd) (norm_nonneg _)
                _ = _ := by ring
        have hrb_q := hrec_b q (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])
          (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])
        have hterm_b : Summable (fun ℓ₂ : Fin n → ℤ =>
            symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) • elemCoeff b k ℓ₂) :=
          Summable.of_norm (by simpa only [norm_smul, norm_symExp, one_mul] using hsum_b)
        have h1 : fourierDerivSymbol x.1 p *
            (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p =
            fcpCLM (b.val ((2 * Real.pi) • freqToEuc q)) := by
          change _ = (SmoothPeriodic.multiDeriv x.1
            (lpLowSmooth (k - 2) (b.val _).toDist)).fourierCoeff p
          rw [SmoothPeriodic.fourierCoeff_multiDeriv]
        rw [h1, hrb_q]
        have hsm : ∀ v : MetivierSpace n r, fcpCLM (((2 : ℝ) ^ ((k : ℝ) * m₂)) • v) =
            ((((2 : ℝ) ^ ((k : ℝ) * m₂)) : ℝ) : ℂ) * fcpCLM v := fun v =>
          ((fcpCLM.restrictScalars ℝ).map_smul _ v).trans Complex.real_smul
        rw [hsm, ← (fcpCLM.hasSum hterm_b.hasSum).tsum_eq]
        congr 1; refine tsum_congr fun ℓ₂ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      -- Expand `evT (partialDerivMulti x.1 a.extVal (2π(q + τ p)))` via `wideElemCoeff`!
      have hdec_a := wideElemCoeff_decay_and_reconstruct (aDeriv x) hk
      have ha_exp : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
          evT (partialDerivMulti x.1 a.extVal
            ((2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p))) =
          ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ)))) : ℝ) : ℂ) *
            ∑' ℓ₁ : Fin n → ℤ,
              (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).onTorus (torusMk y) *
                symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
                symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p)) := fun τ hτ => by
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hτ
        set ζ : EuclideanSpace ℝ (Fin n) :=
          ((2 : ℝ) ^ (-k)) • symFreqToEuc q + τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p)
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num : (0 : ℝ) < 2) k
        have h2ζ : ((2 : ℝ) ^ k) • ζ = freqToEuc q + τ • freqToEuc p := by
          ext i
          simp only [ζ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, symFreqToEuc, freqToEuc,
            freqToReal]
          have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
          linear_combination (q i : ℝ) * hinv + τ * (p i : ℝ) * hinv
        have hζ_lo : (5 / 12 : ℝ) ≤ ‖ζ‖ := by
          have htri : ‖((2 : ℝ) ^ (-k)) • symFreqToEuc q‖ ≤
              ‖ζ‖ + ‖τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p)‖ := by
            have heq : ((2 : ℝ) ^ (-k)) • symFreqToEuc q =
                ζ - τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p) := by simp [ζ]
            conv_lhs => rw [heq]
            exact norm_sub_le _ _
          have hq1 : (3 / 4 : ℝ) < ‖((2 : ℝ) ^ (-k)) • symFreqToEuc q‖ := by
            rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
              inv_mul_eq_div, lt_div_iff₀ h2k_pos]; exact hq_lo
          have hp1 : ‖τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p)‖ < 1 / 3 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ.1,
              Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, inv_mul_eq_div,
              show ‖symFreqToEuc p‖ = ‖freqToEuc p‖ from rfl]
            have hdiv : ‖freqToEuc p‖ / (2 : ℝ) ^ k < 1 / 3 := by
              rw [div_lt_iff₀ h2k_pos]; linarith
            have hτ_le : τ * (‖freqToEuc p‖ / (2 : ℝ) ^ k) ≤ 1 * (‖freqToEuc p‖ / (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right hτ.2 (div_nonneg (norm_nonneg _) h2k_pos.le)
            linarith
          linarith
        have hζ_hi : ‖ζ‖ ≤ 3 := by
          have htri : ‖ζ‖ ≤ ‖((2 : ℝ) ^ (-k)) • symFreqToEuc q‖ +
              ‖τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p)‖ := norm_add_le _ _
          have hq1 : ‖((2 : ℝ) ^ (-k)) • symFreqToEuc q‖ < 8 / 3 := by
            rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
              inv_mul_eq_div, div_lt_iff₀ h2k_pos]; exact hq_hi
          have hp1 : ‖τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p)‖ < 1 / 3 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ.1,
              Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, inv_mul_eq_div,
              show ‖symFreqToEuc p‖ = ‖freqToEuc p‖ from rfl]
            have hdiv : ‖freqToEuc p‖ / (2 : ℝ) ^ k < 1 / 3 := by
              rw [div_lt_iff₀ h2k_pos]; linarith
            have hτ_le : τ * (‖freqToEuc p‖ / (2 : ℝ) ^ k) ≤ 1 * (‖freqToEuc p‖ / (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right hτ.2 (div_nonneg (norm_nonneg _) h2k_pos.le)
            linarith
          linarith
        have hpt_gt : (1 / 2 : ℝ) <
            ‖(2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p)‖ := by
          have heq : (2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p) =
              (2 * Real.pi * (2 : ℝ) ^ k) • ζ := by
            rw [show (2 * Real.pi * (2 : ℝ) ^ k) • ζ = (2 * Real.pi) • (((2 : ℝ) ^ k) • ζ) from
              mul_smul _ _ _, h2ζ, smul_add, smul_comm (2 * Real.pi) τ]
          rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
          have h2k16 : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
            calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
              _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
          have h64 : (64 : ℝ) ≤ 2 * Real.pi * (2 : ℝ) ^ k := by nlinarith [Real.two_le_pi, h2k16]
          nlinarith [h64, hζ_lo]
        have hpd_eq : partialDerivMulti x.1 a.extVal
            ((2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p)) =
            (aDeriv x).physVal (((2 : ℝ) ^ k) • ζ) := by
          have hev : a.extVal =ᶠ[𝓝 ((2 * Real.pi) • freqToEuc q +
              τ • ((2 * Real.pi) • freqToEuc p))] a.val := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hpt_gt]
              with w hw
            exact SymbolClass.extVal_eq_of_norm_ge a (le_of_lt hw)
          have h1 : partialDerivMulti x.1 a.extVal
                ((2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p)) =
              partialDerivMulti x.1 a.val
                ((2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p)) := by
            unfold partialDerivMulti
            rw [(hev.iteratedFDeriv ℝ (Paradifferential.multiIndexAbs x.1)).eq_of_nhds]
          rw [h1]
          have hval_d : ∀ w, (aDeriv x).val w = partialDerivMulti x.1 a.val w := fun w =>
            hcast_val _ (symDerivXi x.1 a) w
          unfold SymbolClass.physVal
          rw [hval_d, h2ζ, smul_add, smul_comm (2 * Real.pi) τ]
        rw [hpd_eq, hdec_a.2.2 ζ hζ_lo hζ_hi]
        have hterm_a : Summable (fun ℓ₁ : Fin n → ℤ => symExp ℓ₁ ζ • coeffA x ℓ₁) :=
          Summable.of_norm (by simpa only [norm_smul, norm_symExp, one_mul] using hdec_a.2.1)
        have hsm : ∀ v : MetivierSpace n r,
            evT (((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ)))) • v) =
              ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ)))) : ℝ) : ℂ) * evT v := fun v =>
          ((evT.restrictScalars ℝ).map_smul _ v).trans Complex.real_smul
        rw [hsm, ← (evT.hasSum hterm_a.hasSum).tsum_eq]
        congr 1; refine tsum_congr fun ℓ₁ => ?_
        rw [map_smul, smul_eq_mul, symExp_add]
        change symExp ℓ₁ _ * symExp ℓ₁ _ * (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).onTorus _
          = _
        ring
      -- Substitute `hb_exp` and `ha_exp` and pull constants out of the interval integral.
      have hint_rew : ∫ τ in (0 : ℝ)..1, (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
          evT (partialDerivMulti x.1 a.extVal
            ((2 * Real.pi) • freqToEuc q + τ • ((2 * Real.pi) • freqToEuc p))) =
          ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ)))) : ℝ) : ℂ) *
            ∫ τ in (0 : ℝ)..1, (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
              ∑' ℓ₁ : Fin n → ℤ,
                (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).onTorus (torusMk y) *
                  symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
                  symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [ha_exp τ hτ]; ring
      rw [hint_rew, Complex.ofReal_mul]
      have hpow_comb : ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ)))) : ℝ) : ℂ) *
          ((((2 : ℝ) ^ ((k : ℝ) * m₂)) : ℝ) : ℂ) =
          ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂))) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add two_pos]; congr 2; ring
      have hconst_in :
          (∑' ℓ₂ : Fin n → ℤ, (SmoothPeriodic.multiDeriv x.1
              (lpLowSmooth (k - 2) (elemCoeff b k ℓ₂).toDist)).fourierCoeff p *
              symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q)) *
            UnitAddTorus.mFourier (q + p) (torusMk y) *
            (∫ τ in (0 : ℝ)..1, (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
              ∑' ℓ₁ : Fin n → ℤ,
                (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).onTorus (torusMk y) *
                  symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
                  symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p))) =
          ∫ τ in (0 : ℝ)..1,
            (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
              (∑' ℓ₁ : Fin n → ℤ,
                (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).onTorus (torusMk y) *
                  symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
                  symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p))) *
              (∑' ℓ₂ : Fin n → ℤ,
                (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                  (elemCoeff b k ℓ₂).toDist)).fourierCoeff p *
                  symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q)) *
              UnitAddTorus.mFourier (q + p) (torusMk y) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ => by ring
      calc (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p *
              (((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) *
                ((multiIndexMonomial x.1 ((2 * Real.pi) • freqToEuc p) : ℝ) : ℂ)) *
              (((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ)))) : ℝ) : ℂ) *
                ∫ τ in (0 : ℝ)..1, _) * UnitAddTorus.mFourier (q + p) (torusMk y))
          = (((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) *
              (((multiIndexMonomial x.1 ((2 * Real.pi) • freqToEuc p) : ℝ) : ℂ) *
                SmoothPeriodic.fourierCoeff
                  (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist) p) *
              ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ)))) : ℝ) : ℂ) *
              (∫ τ in (0 : ℝ)..1, _) * UnitAddTorus.mFourier (q + p) (torusMk y) := by ring
        _ = (((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
              (((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ)))) : ℝ) : ℂ) *
                ((((2 : ℝ) ^ ((k : ℝ) * m₂)) : ℝ) : ℂ)) *
              ((∑' ℓ₂, (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                  (elemCoeff b k ℓ₂).toDist)).fourierCoeff p *
                  symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q)) *
                UnitAddTorus.mFourier (q + p) (torusMk y) *
                (∫ τ in (0 : ℝ)..1, _)) := by rw [hb_exp]; ring
        _ = _ := by rw [hpow_comb, hconst_in]
  -- Sum `hqp_term` over `q ∈ S` and `p ∈ freqBox n (lpFreqBound (k - 2))` and swap with `∫ τ`.
  have hq_sum : ∀ q ∈ S, (vHat q • qTerm q) y =
      ∑ x ∈ (multiIndexShell n Nr).attach,
        ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂))) : ℝ) : ℂ)) *
          ∑ p ∈ freqBox n (lpFreqBound (k - 2)),
            ∫ τ in (0 : ℝ)..1,
              vHat q * (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
                (∑' ℓ₁ : Fin n → ℤ,
                  (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).onTorus (torusMk y) *
                    symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
                    symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p))) *
                (∑' ℓ₂ : Fin n → ℤ,
                  (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                    (elemCoeff b k ℓ₂).toDist)).fourierCoeff p *
                    symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q)) *
                UnitAddTorus.mFourier (q + p) (torusMk y) := fun q hq => by
    dsimp only [qTerm]
    rw [SmoothPeriodic.smul_apply, smoothPeriodic_finset_sum_apply]
    rw [Finset.sum_congr rfl fun p hp => by rw [SmoothPeriodic.smul_apply, hqp_term q hq p hp]]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => by ring
  rw [Finset.sum_congr rfl hq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]; congr 1
  -- Swap finite sums over `q ∈ S` and `p ∈ box` inside `∫ τ in 0..1` and reconstruct integrand.
  have hdec_a := wideElemCoeff_decay_and_reconstruct (aDeriv x) hk
  have hcont_tsum_a : ∀ q p, Continuous (fun τ : ℝ =>
      ∑' ℓ₁ : Fin n → ℤ,
        (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).onTorus (torusMk y) *
          symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
          symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p))) := fun q p => by
    refine continuous_tsum (fun ℓ₁ => ?_) (hdec_a.2.1.mul_left
      (lpUniformConst n * ‖metivierToContinuous n hr‖)) fun ℓ₁ τ => ?_
    · unfold symExp; fun_prop
    · rw [norm_mul, norm_mul, norm_symExp, norm_symExp, mul_one, mul_one]
      exact (ContinuousMap.norm_coe_le_norm _ _).trans
        (((lpLowMetivierCLM n hr (k - 2)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (k - 2)) (norm_nonneg _)))
  let fqp : Freq n → Freq n → ℝ → ℂ := fun q p τ =>
    vHat q * (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
      (∑' ℓ₁ : Fin n → ℤ,
        (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).onTorus (torusMk y) *
          symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
          symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p))) *
      (∑' ℓ₂ : Fin n → ℤ,
        (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
          (elemCoeff b k ℓ₂).toDist)).fourierCoeff p *
          symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q)) *
      UnitAddTorus.mFourier (q + p) (torusMk y)
  have hint_qp : ∀ q ∈ S, ∀ p ∈ freqBox n (lpFreqBound (k - 2)),
      IntervalIntegrable (fqp q p) volume 0 1 := fun q _ p _ =>
    ((((continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_id).pow (Nr - 1)))).mul (hcont_tsum_a q p)).mul
        continuous_const).mul continuous_const).intervalIntegrable 0 1
  have hswap1 : ∀ q ∈ S,
      ∑ p ∈ freqBox n (lpFreqBound (k - 2)), ∫ τ in (0 : ℝ)..1, fqp q p τ =
      ∫ τ in (0 : ℝ)..1, ∑ p ∈ freqBox n (lpFreqBound (k - 2)), fqp q p τ := fun q hq =>
    (intervalIntegral_finset_sum _ _ (hint_qp q hq)).symm
  have hint_q_sum : ∀ q ∈ S, IntervalIntegrable
      (fun τ : ℝ => ∑ p ∈ freqBox n (lpFreqBound (k - 2)), fqp q p τ) volume 0 1 := fun q hq => by
    have heq : (fun τ : ℝ => ∑ p ∈ freqBox n (lpFreqBound (k - 2)), fqp q p τ) =
        ∑ p ∈ freqBox n (lpFreqBound (k - 2)), fqp q p :=
      funext fun τ => (Finset.sum_apply τ _ _).symm
    rw [heq]; exact IntervalIntegrable.sum _ (hint_qp q hq)
  change ∑ q ∈ S, ∑ p ∈ freqBox n (lpFreqBound (k - 2)), ∫ τ in (0 : ℝ)..1, fqp q p τ = _
  rw [Finset.sum_congr rfl hswap1, ← intervalIntegral_finset_sum _ _ hint_q_sum]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  -- At fixed `τ`, collapse the finite `(q, p)` sums into `compTaylorIntegrand`!
  have hprod_term : ∀ q ∈ S, ∀ p ∈ freqBox n (lpFreqBound (k - 2)),
      fqp q p τ =
      (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
        ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
          (lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus (torusMk y) *
            ((SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (elemCoeff b k ℓ.2).toDist)).fourierCoeff p *
              UnitAddTorus.mFourier p (torusMk y + shiftTorusScaled τ k ℓ.1)) *
            (vHat q * UnitAddTorus.mFourier q
              (torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)) := fun q _ p _ => by
    have hs1 : Summable (fun ℓ₁ : Fin n → ℤ =>
        (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).onTorus (torusMk y) *
          symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
          symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p))) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ₁ => by
        rw [norm_mul, norm_mul, norm_symExp, norm_symExp, mul_one, mul_one]
        exact (ContinuousMap.norm_coe_le_norm _ _).trans
          (((lpLowMetivierCLM n hr (k - 2)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (k - 2))
              (norm_nonneg _))))
        (hdec_a.2.1.mul_left (lpUniformConst n * ‖metivierToContinuous n hr‖)))
    have hs2 : Summable (fun ℓ₂ : Fin n → ℤ =>
        (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
          (elemCoeff b k ℓ₂).toDist)).fourierCoeff p *
          symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q)) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ₂ => by
        rw [norm_mul, norm_symExp, mul_one]
        exact (norm_fourierCoeff_le_onTorus _ p).trans (by
          simpa only [hJ_eq] using hCtop_bd x J (elemCoeff b k ℓ₂)))
        (hsum_b.mul_left (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)))))
    dsimp only [fqp]
    set S1 : ℂ := ∑' ℓ₁ : Fin n → ℤ,
      (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).onTorus (torusMk y) *
        symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
        symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p))
    set S2 : ℂ := ∑' ℓ₂ : Fin n → ℤ,
      (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
        (elemCoeff b k ℓ₂).toDist)).fourierCoeff p *
        symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q)
    rw [show vHat q * (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) * S1 * S2 *
          UnitAddTorus.mFourier (q + p) (torusMk y) =
        (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
          (S1 * S2 * (vHat q * UnitAddTorus.mFourier (q + p) (torusMk y))) by ring]
    congr 1
    dsimp only [S1, S2]
    rw [tsum_mul_tsum_of_summable_norm hs1.norm hs2.norm, ← tsum_mul_right]
    refine tsum_congr fun ℓ => ?_
    have hch_add : UnitAddTorus.mFourier (q + p) (torusMk y) =
        UnitAddTorus.mFourier q (torusMk y) * UnitAddTorus.mFourier p (torusMk y) := by
      simp [UnitAddTorus.mFourier, Finset.prod_mul_distrib]
    have hsh_q : symExp ℓ.1 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
        symExp ℓ.2 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
        UnitAddTorus.mFourier q (torusMk y) =
        UnitAddTorus.mFourier q (torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2) := by
      rw [mul_assoc, symExp_mul_mFourier, symExp_mul_mFourier]; congr 1; abel
    have hsh_p := symExp_scaled_mul_mFourier τ k ℓ.1 p (torusMk y)
    rw [hch_add]
    calc (lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus (torusMk y) *
            symExp ℓ.1 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
            symExp ℓ.1 (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p)) *
            ((SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (elemCoeff b k ℓ.2).toDist)).fourierCoeff p *
              symExp ℓ.2 (((2 : ℝ) ^ (-k)) • symFreqToEuc q)) *
            (vHat q * (UnitAddTorus.mFourier q (torusMk y) *
              UnitAddTorus.mFourier p (torusMk y)))
        = (lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus (torusMk y) *
            ((SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (elemCoeff b k ℓ.2).toDist)).fourierCoeff p *
              (symExp ℓ.1 (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p)) *
                UnitAddTorus.mFourier p (torusMk y))) *
            (vHat q * (symExp ℓ.1 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
              symExp ℓ.2 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
              UnitAddTorus.mFourier q (torusMk y))) := by ring
      _ = _ := by rw [hsh_p, hsh_q]
  have hprod_sum : Summable (fun ℓ : (Fin n → ℤ) × (Fin n → ℤ) =>
      ‖coeffA x ℓ.1‖ * ‖elemCoeff b k ℓ.2‖) :=
    hdec_a.2.1.mul_of_nonneg hsum_b (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hsum_qp : ∀ q ∈ S, ∀ p ∈ freqBox n (lpFreqBound (k - 2)),
      Summable (fun ℓ : (Fin n → ℤ) × (Fin n → ℤ) =>
        (lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus (torusMk y) *
          ((SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
            (elemCoeff b k ℓ.2).toDist)).fourierCoeff p *
            UnitAddTorus.mFourier p (torusMk y + shiftTorusScaled τ k ℓ.1)) *
          (vHat q * UnitAddTorus.mFourier q
            (torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2))) := fun q _ p _ =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
      rw [norm_mul, norm_mul, norm_mul, norm_mul,
        show ‖UnitAddTorus.mFourier p _‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply],
        show ‖UnitAddTorus.mFourier q _‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply],
        mul_one, mul_one]
      have ha1 : ‖(lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus (torusMk y)‖ ≤
          lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖coeffA x ℓ.1‖ :=
        (ContinuousMap.norm_coe_le_norm _ _).trans
          (((lpLowMetivierCLM n hr (k - 2)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (k - 2))
              (norm_nonneg _)))
      have hb1 : ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
          (elemCoeff b k ℓ.2).toDist)).fourierCoeff p‖ ≤
          Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖elemCoeff b k ℓ.2‖ :=
        (norm_fourierCoeff_le_onTorus _ p).trans
          (by simpa only [hJ_eq] using hCtop_bd x J (elemCoeff b k ℓ.2))
      calc _ ≤ (lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖coeffA x ℓ.1‖) *
              (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖elemCoeff b k ℓ.2‖) *
              ‖vHat q‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul ha1 hb1 (norm_nonneg _)
              (mul_nonneg hL0 (norm_nonneg _))) (norm_nonneg _)
        _ = (lpUniformConst n * ‖metivierToContinuous n hr‖ *
              (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r))) * ‖vHat q‖) *
              (‖coeffA x ℓ.1‖ * ‖elemCoeff b k ℓ.2‖) := by ring)
      (hprod_sum.mul_left _))
  have hinner_p : ∀ q ∈ S,
      ∑ p ∈ freqBox n (lpFreqBound (k - 2)), fqp q p τ =
      (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
        ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
          (lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus (torusMk y) *
            (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (elemCoeff b k ℓ.2).toDist)).onTorus (torusMk y + shiftTorusScaled τ k ℓ.1) *
            (vHat q * UnitAddTorus.mFourier q
              (torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)) := fun q hq => by
    rw [Finset.sum_congr rfl (hprod_term q hq), ← Finset.mul_sum]
    congr 1
    rw [← Summable.tsum_finsetSum (hsum_qp q hq)]
    refine tsum_congr fun ℓ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    -- Reconstruct `∂_x^{x.1} (S_{k-2} c^b)` from its finite Fourier sum on `freqBox`.
    set z : Torus n := torusMk y + shiftTorusScaled τ k ℓ.1
    obtain ⟨w, hw⟩ := torusMk_surjective n z
    rw [← hw, SmoothPeriodic.onTorus_torusMk]
    have hf_eq : SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2) (elemCoeff b k ℓ.2).toDist) =
        ∑ p ∈ freqBox n (lpFreqBound (k - 2)),
          SmoothPeriodic.fourierCoeff
            (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2) (elemCoeff b k ℓ.2).toDist)) p •
            SmoothPeriodic.fourierChar p := by
      apply (smoothFourierEquiv n).injective; ext p'
      change (SmoothPeriodic.multiDeriv x.1 _).fourierCoeff p' =
        (∑ p ∈ freqBox n (lpFreqBound (k - 2)),
          SmoothPeriodic.fourierCoeff
            (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2) (elemCoeff b k ℓ.2).toDist)) p •
            SmoothPeriodic.fourierChar p).fourierCoeff p'
      rw [fourierCoeff_finset_sum_smooth]
      simp_rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
      by_cases hp' : p' ∈ freqBox n (lpFreqBound (k - 2))
      · rw [Finset.sum_eq_single p' (fun p _ hne => by simp [hne]) (fun h => absurd hp' h)]
        simp
      · rw [Finset.sum_eq_zero fun p hp => by
          have hne : p ≠ p' := fun h => hp' (h ▸ hp); simp [hne]]
        rw [SmoothPeriodic.fourierCoeff_multiDeriv, fourierCoeff_lpLowSmooth]
        have h0 : dyadicLowBump (k - 2) (freqToEuc p') = 0 := by
          by_contra hne; exact hp' (mem_freqBox_of_dyadicLowBump_ne_zero hne)
        simp [h0]
    conv_rhs => rw [hf_eq]
    rw [smoothPeriodic_finset_sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [SmoothPeriodic.smul_apply, ← SmoothPeriodic.onTorus_torusMk,
      SmoothPeriodic.fourierChar_onTorus]
  rw [Finset.sum_congr rfl hinner_p, ← Finset.mul_sum]
  unfold compTaylorIntegrand; congr 1
  have hsum_q : ∀ q ∈ S, Summable (fun ℓ : (Fin n → ℤ) × (Fin n → ℤ) =>
      (lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus (torusMk y) *
        (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
          (elemCoeff b k ℓ.2).toDist)).onTorus (torusMk y + shiftTorusScaled τ k ℓ.1) *
        (vHat q * UnitAddTorus.mFourier q
          (torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2))) := fun q _ =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
      rw [norm_mul, norm_mul, norm_mul,
        show ‖UnitAddTorus.mFourier q _‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply],
        mul_one]
      have ha1 : ‖(lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus (torusMk y)‖ ≤
          lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖coeffA x ℓ.1‖ :=
        (ContinuousMap.norm_coe_le_norm _ _).trans
          (((lpLowMetivierCLM n hr (k - 2)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (k - 2))
              (norm_nonneg _)))
      have hb1 : ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
          (elemCoeff b k ℓ.2).toDist)).onTorus (torusMk y + shiftTorusScaled τ k ℓ.1)‖ ≤
          Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖elemCoeff b k ℓ.2‖ :=
        (ContinuousMap.norm_coe_le_norm _ _).trans (by
          simpa only [hJ_eq] using hCtop_bd x J (elemCoeff b k ℓ.2))
      calc _ ≤ (lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖coeffA x ℓ.1‖) *
              (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖elemCoeff b k ℓ.2‖) *
              ‖vHat q‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul ha1 hb1 (norm_nonneg _)
              (mul_nonneg hL0 (norm_nonneg _))) (norm_nonneg _)
        _ = (lpUniformConst n * ‖metivierToContinuous n hr‖ *
              (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r))) * ‖vHat q‖) *
              (‖coeffA x ℓ.1‖ * ‖elemCoeff b k ℓ.2‖) := by ring)
      (hprod_sum.mul_left _))
  rw [← Summable.tsum_finsetSum hsum_q]
  refine tsum_congr fun ℓ => ?_
  rw [← Finset.mul_sum]; congr 1
  set z : Torus n := torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2
  obtain ⟨w, hw⟩ := torusMk_surjective n z
  rw [← hw]; unfold lpBlockFun; rw [SmoothPeriodic.onTorus_torusMk]
  change ∑ q ∈ S, vHat q * UnitAddTorus.mFourier q (torusMk w) =
    (∑ q ∈ freqBox n (lpFreqBound k), vHat q • SmoothPeriodic.fourierChar q) w
  rw [smoothPeriodic_finset_sum_apply]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => by
    simp only [Finset.mem_filter, hq, true_and, not_not] at hnot; simp [vHat, hnot]).trans ?_
  refine Finset.sum_congr rfl fun q _ => by
    rw [SmoothPeriodic.smul_apply, ← SmoothPeriodic.onTorus_torusMk,
      SmoothPeriodic.fourierChar_onTorus]

theorem exists_eLpNorm_compTaylorErr_le {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {k : ℤ}, 4 ≤ k → ∀ u : PeriodicDist n,
      eLpNorm (compTaylorErr a b k u).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n) := by
  set Nr : ℕ := Nat.ceil r
  set Sbr : ℝ := ∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ))
  have hbr_sum : Summable (fun ℓ : Fin n → ℤ => (symBracket ℓ) ^ (-(n + 2 : ℝ))) :=
    summable_symBracket_rpow_neg (by linarith)
  have hSbr0 : 0 ≤ Sbr := tsum_nonneg fun _ => Real.rpow_nonneg (symBracket_pos _).le _
  set Db : ℝ := elemSymbolConst n (n + 2) m₂ (shellCutoffBound n (n + 2)) *
    physScaleConst m₂ (n + 2) * symbolSeminorm (n + 2) b
  have hDb0 : 0 ≤ Db := by
    unfold Db elemSymbolConst symDecayConst
    positivity [(isShellCutoff_shellCutoff n (n + 2)).nonneg,
      physScaleConst_pos m₂ (n + 2), symbolSeminorm_nonneg (n + 2) b]
  classical
  have htop_ex : ∀ x : {α // α ∈ multiIndexShell n Nr},
      ∃ Ctop : ℝ, 0 < Ctop ∧ ∀ (J : ℕ) (f : MetivierSpace n r),
        ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (J : ℤ) f.toDist)).onTorus‖ ≤
          Ctop * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖f‖ := fun x =>
    exists_topDeriv_lpLowSmooth_bound n hr x.1 (mem_multiIndexShell_iff.mp x.2)
  choose Ctop hCtop_pos hCtop_bd using htop_ex
  have hL0 : 0 ≤ lpUniformConst n * ‖metivierToContinuous n hr‖ :=
    mul_nonneg (lpUniformConst_nonneg n) (ContinuousLinearMap.opNorm_nonneg _)
  set Cα_fn : {α // α ∈ multiIndexShell n Nr} → ℝ := fun x =>
    ((Nr : ℝ) / (multiIndexFact x.1 : ℝ)) *
      (lpUniformConst n * ‖metivierToContinuous n hr‖) * Ctop x *
      (wideElemConst n (m₁ - (Nr : ℝ)) * symbolSeminorm (n + 2) (symDerivXi x.1 a) * Sbr) *
      (Db * Sbr)
  set C_tot : ℝ := ∑ x ∈ (multiIndexShell n Nr).attach, Cα_fn x
  have hCα_nn : ∀ x : {α // α ∈ multiIndexShell n Nr}, 0 ≤ Cα_fn x := fun x => by
    dsimp only [Cα_fn]
    have hfac : 0 < (multiIndexFact x.1 : ℝ) := Nat.cast_pos.mpr (multiIndexFact_pos x.1)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hfac.le)
      hL0) (hCtop_pos x).le) (mul_nonneg (mul_nonneg (wideElemConst_nonneg n _)
        (symbolSeminorm_nonneg _ _)) hSbr0)) (mul_nonneg hDb0 hSbr0)
  refine ⟨C_tot, Finset.sum_nonneg fun x _ => hCα_nn x, fun {p} hp {k} hk u => ?_⟩
  set J : ℕ := (k - 2).toNat
  have hJ_eq : (J : ℤ) = k - 2 := Int.toNat_of_nonneg (by omega)
  have hdec_b := elemCoeff_decay_and_reconstruct (n + 2) b
  rcases hdec_b.2 le_rfl k (by omega) with ⟨hsum_b, _⟩
  have hcast_sym : ∀ {o₁ o₂ : ℝ} (h : o₁ = o₂) (w : SymbolClass n o₁ r),
      symbolSeminorm (n + 2) (h ▸ w : SymbolClass n o₂ r) = symbolSeminorm (n + 2) w := by
    rintro o₁ _ rfl w; rfl
  let aDeriv : {α // α ∈ multiIndexShell n Nr} → SymbolClass n (m₁ - (Nr : ℝ)) r := fun x =>
    compTaylorDerivSym a x.1 x.2
  have hsym_eq : ∀ x : {α // α ∈ multiIndexShell n Nr},
      symbolSeminorm (n + 2) (aDeriv x) = symbolSeminorm (n + 2) (symDerivXi x.1 a) := fun x =>
    hcast_sym _ (symDerivXi x.1 a)
  let coeffA : {α // α ∈ multiIndexShell n Nr} → (Fin n → ℤ) → MetivierSpace n r :=
    fun x ℓ₁ => wideElemCoeff (aDeriv x) k ℓ₁
  let Gα : {α // α ∈ multiIndexShell n Nr} → ℝ → Torus n → ℂ := fun x =>
    compTaylorIntegrand a b x.1 x.2 k u
  have hpt_eq : ∀ t : Torus n,
      (compTaylorErr a b k u).onTorus t =
        ∑ x ∈ (multiIndexShell n Nr).attach,
          ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) *
            (Complex.I ^ Nr)⁻¹ *
            ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂))) : ℝ) : ℂ)) *
            ∫ τ in (0 : ℝ)..1, Gα x τ t := fun t =>
    compTaylorErr_onTorus_eq hr a b hk u t
  -- Now bound `eLpNorm` of each `α`-term using `eLpNorm_intervalIntegral_le_of_le`!
  have hterm_lp : ∀ x ∈ (multiIndexShell n Nr).attach,
      eLpNorm (fun t =>
          ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
            ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂))) : ℝ) : ℂ)) *
            ∫ τ in (0 : ℝ)..1, Gα x τ t) p (torusMeasure n) ≤
        ENNReal.ofReal (Cα_fn x * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n) := fun x _ => by
    have hdec_a := wideElemCoeff_decay_and_reconstruct (aDeriv x) hk
    have hprod_sum : Summable (fun ℓ : (Fin n → ℤ) × (Fin n → ℤ) =>
        ‖coeffA x ℓ.1‖ * ‖elemCoeff b k ℓ.2‖) :=
      hdec_a.2.1.mul_of_nonneg hsum_b (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    -- Joint continuity of `Function.uncurry (Gα x)` on `ℝ × Torus n` (via Weierstrass M-test!).
    have hG_cont : Continuous (Function.uncurry (Gα x)) := by
      have htsum_cont : Continuous (fun p : ℝ × Torus n =>
          ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
            (lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus p.2 *
              (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                (elemCoeff b k ℓ.2).toDist)).onTorus (p.2 + shiftTorusScaled p.1 k ℓ.1) *
              lpBlockFun k u (p.2 + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)) := by
        refine continuous_tsum (fun ℓ => ?_)
          (hprod_sum.mul_left (lpUniformConst n * ‖metivierToContinuous n hr‖ *
            (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r))) * ‖(lpBlockSmooth k u).onTorus‖))
          fun ℓ p => ?_
        · exact (((lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus.continuous.comp
            continuous_snd).mul
            ((SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (elemCoeff b k ℓ.2).toDist)).onTorus.continuous.comp
              (continuous_snd.add ((continuous_shiftTorusScaled k ℓ.1).comp continuous_fst)))).mul
            ((lpBlockFun_continuous k u).comp
              ((continuous_snd.add continuous_const).add continuous_const))
        · rw [norm_mul, norm_mul]
          have ha1 : ‖(lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus p.2‖ ≤
              lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖coeffA x ℓ.1‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans
              (((lpLowMetivierCLM n hr (k - 2)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (k - 2))
                  (norm_nonneg _)))
          have hb1 : ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (elemCoeff b k ℓ.2).toDist)).onTorus (p.2 + shiftTorusScaled p.1 k ℓ.1)‖ ≤
              Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖elemCoeff b k ℓ.2‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans (by
              simpa only [hJ_eq] using hCtop_bd x J (elemCoeff b k ℓ.2))
          have hA0 : 0 ≤ lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖coeffA x ℓ.1‖ :=
            mul_nonneg hL0 (norm_nonneg _)
          have hB0 : 0 ≤ Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖elemCoeff b k ℓ.2‖ :=
            mul_nonneg (mul_nonneg (hCtop_pos x).le (Real.rpow_nonneg zero_le_two _))
              (norm_nonneg _)
          exact (mul_le_mul (mul_le_mul ha1 hb1 (norm_nonneg _) hA0)
            (ContinuousMap.norm_coe_le_norm (lpBlockSmooth k u).onTorus _) (norm_nonneg _)
            (mul_nonneg hA0 hB0)).trans_eq (by ring)
      exact (Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_fst).pow (Nr - 1)))).mul htsum_cont
    -- Uniform `L^p` bound on `Gα x τ` for all `τ ∈ [0, 1]`.
    set Da : ℝ := wideElemConst n (m₁ - (Nr : ℝ)) * symbolSeminorm (n + 2) (symDerivXi x.1 a)
    have hDa0 : 0 ≤ Da := mul_nonneg (wideElemConst_nonneg n _) (symbolSeminorm_nonneg _ _)
    set M_G : ℝ := (lpUniformConst n * ‖metivierToContinuous n hr‖) * Ctop x *
      (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) * (Da * Sbr) * (Db * Sbr)
    have hK0 : 0 ≤ lpUniformConst n * ‖metivierToContinuous n hr‖ * Ctop x *
        (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) :=
      mul_nonneg (mul_nonneg hL0 (hCtop_pos x).le) (Real.rpow_nonneg zero_le_two _)
    have hG_lp : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        eLpNorm (Gα x τ) p (torusMeasure n) ≤
          ENNReal.ofReal M_G * eLpNorm (lpBlockFun k u) p (torusMeasure n) := fun τ hτ => by
      have h1τ : |(1 - τ) ^ (Nr - 1)| ≤ 1 := by
        rw [abs_pow, abs_of_nonneg (by linarith [hτ.2])]
        exact pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1])
      have hG_eq : Gα x τ = (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) • (fun t =>
          ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
            (lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus t *
              (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                (elemCoeff b k ℓ.2).toDist)).onTorus (t + shiftTorusScaled τ k ℓ.1) *
              lpBlockFun k u (t + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)) := rfl
      rw [hG_eq, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      have hle1 : ENNReal.ofReal |(1 - τ) ^ (Nr - 1)| ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal h1τ
      refine (mul_le_mul' hle1 le_rfl).trans ?_; rw [one_mul]
      have hcont_ℓ : ∀ ℓ : (Fin n → ℤ) × (Fin n → ℤ),
          Continuous (fun t : Torus n =>
            (lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus t *
              (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                (elemCoeff b k ℓ.2).toDist)).onTorus (t + shiftTorusScaled τ k ℓ.1) *
              lpBlockFun k u (t + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)) := fun ℓ =>
        ((lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus.continuous.mul
          ((SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
            (elemCoeff b k ℓ.2).toDist)).onTorus.continuous.comp
            (continuous_id.add continuous_const))).mul
          ((lpBlockFun_continuous k u).comp
            ((continuous_id.add continuous_const).add continuous_const))
      have hmink := eLpNorm_tsum_countable_le hp hcont_ℓ fun t =>
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
          rw [norm_mul, norm_mul]
          have ha1 : ‖(lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus t‖ ≤
              lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖coeffA x ℓ.1‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans
              (((lpLowMetivierCLM n hr (k - 2)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (k - 2))
                  (norm_nonneg _)))
          have hb1 : ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (elemCoeff b k ℓ.2).toDist)).onTorus (t + shiftTorusScaled τ k ℓ.1)‖ ≤
              Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖elemCoeff b k ℓ.2‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans (by
              simpa only [hJ_eq] using hCtop_bd x J (elemCoeff b k ℓ.2))
          have hA0 : 0 ≤ lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖coeffA x ℓ.1‖ :=
            mul_nonneg hL0 (norm_nonneg _)
          have hB0 : 0 ≤ Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖elemCoeff b k ℓ.2‖ :=
            mul_nonneg (mul_nonneg (hCtop_pos x).le (Real.rpow_nonneg zero_le_two _))
              (norm_nonneg _)
          exact (mul_le_mul (mul_le_mul ha1 hb1 (norm_nonneg _) hA0)
            (ContinuousMap.norm_coe_le_norm (lpBlockSmooth k u).onTorus _) (norm_nonneg _)
            (mul_nonneg hA0 hB0)).trans_eq (by ring))
          (hprod_sum.mul_left (lpUniformConst n * ‖metivierToContinuous n hr‖ *
            (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r))) *
            ‖(lpBlockSmooth k u).onTorus‖))
      have hJk_le : (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) ≤
          (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hδ : 0 ≤ (Nr : ℝ) - r := sub_nonneg.mpr (Nat.le_ceil r)
        have hJr : (J : ℝ) ≤ (k : ℝ) := by
          have : (J : ℝ) = (k : ℝ) - 2 := by exact_mod_cast hJ_eq
          linarith
        exact mul_le_mul_of_nonneg_right hJr hδ
      have hterm_ℓ : ∀ ℓ : (Fin n → ℤ) × (Fin n → ℤ),
          eLpNorm (fun t => (lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus t *
              (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                (elemCoeff b k ℓ.2).toDist)).onTorus (t + shiftTorusScaled τ k ℓ.1) *
              lpBlockFun k u (t + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)) p (torusMeasure n) ≤
            ENNReal.ofReal (lpUniformConst n * ‖metivierToContinuous n hr‖ * Ctop x *
              (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) *
              ‖coeffA x ℓ.1‖ * ‖elemCoeff b k ℓ.2‖) *
              eLpNorm (lpBlockFun k u) p (torusMeasure n) := fun ℓ => by
        set Cℓ : ℝ := lpUniformConst n * ‖metivierToContinuous n hr‖ * Ctop x *
          (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) * ‖coeffA x ℓ.1‖ * ‖elemCoeff b k ℓ.2‖
        have hCℓ0 : 0 ≤ Cℓ := mul_nonneg (mul_nonneg hK0 (norm_nonneg _)) (norm_nonneg _)
        have hpt : ∀ t : Torus n,
            ‖(lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus t *
              (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                (elemCoeff b k ℓ.2).toDist)).onTorus (t + shiftTorusScaled τ k ℓ.1) *
              lpBlockFun k u (t + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)‖ ≤
            ‖((Cℓ : ℂ) • (fun s => lpBlockFun k u (s + (shiftTorus k ℓ.1 + shiftTorus k ℓ.2))))
              t‖ := fun t => by
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hCℓ0, add_assoc]
          have ha1 : ‖(lpLowSmooth (k - 2) (coeffA x ℓ.1).toDist).onTorus t‖ ≤
              lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖coeffA x ℓ.1‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans
              (((lpLowMetivierCLM n hr (k - 2)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (k - 2))
                  (norm_nonneg _)))
          have hct : ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (elemCoeff b k ℓ.2).toDist)).onTorus‖ ≤
              Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖elemCoeff b k ℓ.2‖ := by
            simpa only [hJ_eq] using hCtop_bd x J (elemCoeff b k ℓ.2)
          have hb1 : ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (elemCoeff b k ℓ.2).toDist)).onTorus (t + shiftTorusScaled τ k ℓ.1)‖ ≤
              Ctop x * (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) * ‖elemCoeff b k ℓ.2‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans (hct.trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hJk_le (hCtop_pos x).le) (norm_nonneg _)))
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul ha1 hb1 (norm_nonneg _)
              (mul_nonneg hL0 (norm_nonneg _))).trans_eq (by dsimp only [Cℓ]; ring))
            (norm_nonneg _)
        refine (eLpNorm_mono (hcont_ℓ ℓ).aestronglyMeasurable hpt).trans_eq ?_
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hCℓ0,
          eLpNorm_translate_unitAddTorus (lpBlockFun_aestronglyMeasurable k u) _ p]
      have hsum_a_bd : ∑' ℓ₁ : Fin n → ℤ, ‖coeffA x ℓ₁‖ ≤ Da * Sbr := by
        have hpt : ∀ ℓ₁ : Fin n → ℤ, ‖coeffA x ℓ₁‖ ≤ Da * (symBracket ℓ₁) ^ (-(n + 2 : ℝ)) :=
          fun ℓ₁ => by
            have hd := hdec_a.1 ℓ₁
            rw [hsym_eq x] at hd
            have hpos_br : 0 < (symBracket ℓ₁) ^ (n + 2) := pow_pos (symBracket_pos ℓ₁) _
            rw [Real.rpow_neg (symBracket_pos ℓ₁).le, show ((n + 2 : ℝ)) = ((n + 2 : ℕ) : ℝ) by
              push_cast; ring, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_br, mul_comm]
            exact hd
        exact (Summable.tsum_le_tsum hpt hdec_a.2.1 (hbr_sum.mul_left Da)).trans_eq (tsum_mul_left)
      have hsum_b_bd : ∑' ℓ₂ : Fin n → ℤ, ‖elemCoeff b k ℓ₂‖ ≤ Db * Sbr := by
        have hpt : ∀ ℓ₂ : Fin n → ℤ, ‖elemCoeff b k ℓ₂‖ ≤ Db * (symBracket ℓ₂) ^ (-(n + 2 : ℝ)) :=
          fun ℓ₂ => by
            have hd := hdec_b.1 k (by omega) ℓ₂
            have hpos_br : 0 < (symBracket ℓ₂) ^ (n + 2) := pow_pos (symBracket_pos ℓ₂) _
            rw [Real.rpow_neg (symBracket_pos ℓ₂).le, show ((n + 2 : ℝ)) = ((n + 2 : ℕ) : ℝ) by
              push_cast; ring, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_br, mul_comm]
            simpa only [Db, mul_assoc] using hd
        exact (Summable.tsum_le_tsum hpt hsum_b (hbr_sum.mul_left Db)).trans_eq (tsum_mul_left)
      refine hmink.trans (((tsum_le_tsum hterm_ℓ).trans_eq ENNReal.tsum_mul_right).trans ?_)
      have hsum_scaled : Summable (fun ℓ : (Fin n → ℤ) × (Fin n → ℤ) =>
          lpUniformConst n * ‖metivierToContinuous n hr‖ * Ctop x *
            (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) * ‖coeffA x ℓ.1‖ * ‖elemCoeff b k ℓ.2‖) := by
        simpa only [mul_assoc] using hprod_sum.mul_left
          (lpUniformConst n * ‖metivierToContinuous n hr‖ * Ctop x *
            (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)))
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ => mul_nonneg (mul_nonneg hK0 (norm_nonneg _)) (norm_nonneg _)) hsum_scaled]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have hfac : (∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
            lpUniformConst n * ‖metivierToContinuous n hr‖ * Ctop x *
              (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) * ‖coeffA x ℓ.1‖ * ‖elemCoeff b k ℓ.2‖) =
          lpUniformConst n * ‖metivierToContinuous n hr‖ * Ctop x *
            (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) *
            ((∑' ℓ₁, ‖coeffA x ℓ₁‖) * (∑' ℓ₂, ‖elemCoeff b k ℓ₂‖)) := by
        simp_rw [mul_assoc]
        rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, hprod_sum.tsum_prod]
        simp_rw [tsum_mul_left, tsum_mul_right]
      rw [hfac]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul hsum_a_bd hsum_b_bd (tsum_nonneg fun _ => norm_nonneg _)
          (mul_nonneg hDa0 hSbr0)) hK0).trans_eq (by dsimp only [M_G]; ring)
    have hint_lp := eLpNorm_intervalIntegral_le_of_le hp hG_cont hG_lp
    have hsm : (fun t => ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂))) : ℝ) : ℂ)) *
          ∫ τ in (0 : ℝ)..1, Gα x τ t) =
        ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂))) : ℝ) : ℂ)) •
          (fun t => ∫ τ in (0 : ℝ)..1, Gα x τ t) := rfl
    rw [hsm, eLpNorm_const_smul, ← ofReal_norm]
    have hnorm_c : ‖(((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
        ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂))) : ℝ) : ℂ)‖ =
        ((Nr : ℝ) / (multiIndexFact x.1 : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂)) := by
      have hfac : 0 < (multiIndexFact x.1 : ℝ) := Nat.cast_pos.mpr (multiIndexFact_pos x.1)
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_I, one_pow, inv_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
    rw [hnorm_c]
    refine (mul_le_mul' le_rfl hint_lp).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by
      have hfac : 0 < (multiIndexFact x.1 : ℝ) := Nat.cast_pos.mpr (multiIndexFact_pos x.1)
      positivity)]
    congr 2
    dsimp only [M_G, Cα_fn, Da]
    have hpow : (2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂)) *
        (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) = (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc ((Nr : ℝ) / (multiIndexFact x.1 : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂)) *
            (lpUniformConst n * ‖metivierToContinuous n hr‖ * Ctop x *
              (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) *
              (wideElemConst n (m₁ - (Nr : ℝ)) * symbolSeminorm (n + 2) (symDerivXi x.1 a) * Sbr) *
              (Db * Sbr))
        = ((Nr : ℝ) / (multiIndexFact x.1 : ℝ)) *
            (lpUniformConst n * ‖metivierToContinuous n hr‖) * Ctop x *
            (wideElemConst n (m₁ - (Nr : ℝ)) * symbolSeminorm (n + 2) (symDerivXi x.1 a) * Sbr) *
            (Db * Sbr) *
            ((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂)) *
              (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r))) := by ring
      _ = _ := by rw [hpow]
  -- Sum over `x ∈ (multiIndexShell n Nr).attach`!
  have hsum_lp : ∀ (F : Finset {α // α ∈ multiIndexShell n Nr})
      (f : {α // α ∈ multiIndexShell n Nr} → Torus n → ℂ),
      eLpNorm (fun t => ∑ x ∈ F, f x t) p (torusMeasure n) ≤
        ∑ x ∈ F, eLpNorm (f x) p (torusMeasure n) := fun F f => by
    induction F using Finset.induction with
    | empty => simp
    | @insert z s hz ih =>
      have hrew : (fun t => ∑ x ∈ insert z s, f x t) = (f z) + (fun t => ∑ x ∈ s, f x t) :=
        funext fun t => Finset.sum_insert hz
      rw [hrew, Finset.sum_insert hz]
      exact (MeasureTheory.eLpNorm_add_le hp).trans (add_le_add le_rfl ih)
  have hfun : ((compTaylorErr a b k u).onTorus : Torus n → ℂ) =
      fun t => ∑ x ∈ (multiIndexShell n Nr).attach,
        ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Nr : ℝ) + m₂))) : ℝ) : ℂ)) *
          ∫ τ in (0 : ℝ)..1, Gα x τ t := funext hpt_eq
  rw [hfun]
  calc eLpNorm _ p (torusMeasure n)
      ≤ ∑ x ∈ (multiIndexShell n Nr).attach,
          ENNReal.ofReal (Cα_fn x * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) *
            eLpNorm (lpBlockFun k u) p (torusMeasure n) :=
        (hsum_lp _ _).trans (Finset.sum_le_sum hterm_lp)
    _ = ENNReal.ofReal (C_tot * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n) := by
        rw [← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity [hCα_nn x]),
          ← Finset.sum_mul]

/-- **Theorem 4.3 (2) — Paradifferential Composition (`B^s_{p,q}` norm bound):**
for `a ∈ Γ^{m₁}_r`, `b ∈ Γ^{m₂}_r` (`r > 0`), `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`, there exists a constant
`C ≥ 0` (independent of `u`) such that
`‖(T_a (T_b u) - T_{a #_r b} u)‖_{B^{s - m₁ - m₂ + r}_{p, q}} ≤ C * ‖u‖_{B^s_{p, q}}`. -/
theorem exists_besovNorm_paraComp_sub_le {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PeriodicDist n,
      besovNorm (s - (m₁ + m₂ - r)) p q
          (paraOp hr a (paraOp hr b u) - paraOp (symResidReg_pos hr) (symComp hr a b) u) ≤
        ENNReal.ofReal C * besovNorm s p q u := by
  have _ : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨Csm, hCsm0, hCsm⟩ := exists_eLpNorm_compSmoothErr_le hr a b
  obtain ⟨Ccm, hCcm0, hCcm⟩ := exists_eLpNorm_compCommErr_le hr a b
  obtain ⟨Cty, hCty0, hCty⟩ := exists_eLpNorm_compTaylorErr_le hr a b
  set Ca : ℝ := paraBlockConst n m₁ hr * symbolSeminorm (n + 2) a
  set Cb : ℝ := paraBlockConst n m₂ hr * symbolSeminorm (n + 2) b
  set Cab : ℝ := paraBlockConst n (m₁ + m₂) (symResidReg_pos hr) *
    symbolSeminorm (n + 2) (symComp hr a b)
  have hCa0 : 0 ≤ Ca := mul_nonneg (paraBlockConst_nonneg n m₁ hr) (symbolSeminorm_nonneg _ a)
  have hCb0 : 0 ≤ Cb := mul_nonneg (paraBlockConst_nonneg n m₂ hr) (symbolSeminorm_nonneg _ b)
  have hCab0 : 0 ≤ Cab := mul_nonneg (paraBlockConst_nonneg n (m₁ + m₂) (symResidReg_pos hr))
    (symbolSeminorm_nonneg _ (symComp hr a b))
  set C_low : ℝ :=
    (∑ j ∈ Finset.Icc (2 : ℤ) 4, Ca * (2 : ℝ) ^ ((j : ℝ) * m₁) * lpUniformConst n *
      (Cb * (2 : ℝ) ^ ((2 : ℝ) * m₂))) +
    (∑ j ∈ Finset.Icc (2 : ℤ) 5, Ca * (2 : ℝ) ^ ((j : ℝ) * m₁) * lpUniformConst n *
      (Cb * (2 : ℝ) ^ ((3 : ℝ) * m₂))) +
    Cab * (2 : ℝ) ^ ((2 : ℝ) * (m₁ + m₂)) + Cab * (2 : ℝ) ^ ((3 : ℝ) * (m₁ + m₂))
  have hC_low0 : 0 ≤ C_low := by
    dsimp only [C_low]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) (by positivity [hCab0]))
      (by positivity [hCab0])
    · exact Finset.sum_nonneg fun _ _ => by positivity [hCa0, hCb0, lpUniformConst_nonneg n]
    · exact Finset.sum_nonneg fun _ _ => by positivity [hCa0, hCb0, lpUniformConst_nonneg n]
  set C_hi : ℝ := Csm + Ccm + Cty
  have hC_hi0 : 0 ≤ C_hi := add_nonneg (add_nonneg hCsm0 hCcm0) hCty0
  set m' : ℝ := m₁ + m₂ - r
  set C_tot : ℝ := lpUniformConst n * (C_low * (2 : ℝ) ^ (6 * |m'|) + C_hi) *
    (besovBandedConst 7 (s - m')).toReal
  have hband_ne : besovBandedConst 7 (s - m') ≠ (∞ : ℝ≥0∞) := by
    unfold besovBandedConst; exact ENNReal.ofReal_ne_top
  refine ⟨C_tot, by positivity [lpUniformConst_nonneg n, hC_low0, hC_hi0], fun u => ?_⟩
  -- Apply `besovNorm_annularDecomp_le`!
  have hlow_supp : ∀ ξm : Freq n, (96 : ℝ) ≤ ‖freqToEuc ξm‖ →
      (compLowBlock hr a b u).fourierCoeff ξm = 0 := fun ξm h96 => by
    unfold compLowBlock
    rw [fourierCoeff_sub_smooth, fourierCoeff_sub_smooth, SmoothPeriodic.fourierCoeff_add,
      fourierCoeff_finset_sum_smooth, fourierCoeff_finset_sum_smooth,
      fourierCoeff_paraBlockSmooth_eq_zero_of_ge (symComp hr a b) u (by norm_num; linarith),
      fourierCoeff_paraBlockSmooth_eq_zero_of_ge (symComp hr a b) u (by norm_num; linarith)]
    have h1 : ∑ j ∈ Finset.Icc (2 : ℤ) 4,
        (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 2 u))).fourierCoeff ξm = 0 :=
      Finset.sum_eq_zero fun j hj => fourierCoeff_paraBlockSmooth_eq_zero_of_ge a _ (by
        have h2 : (2 : ℝ) ^ j ≤ 16 := by
          calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (4 : ℤ) := zpow_le_zpow_right₀ one_le_two
                (Finset.mem_Icc.mp hj).2
            _ = 16 := by norm_num
        linarith)
    have h2 : ∑ j ∈ Finset.Icc (2 : ℤ) 5,
        (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 3 u))).fourierCoeff ξm = 0 :=
      Finset.sum_eq_zero fun j hj => fourierCoeff_paraBlockSmooth_eq_zero_of_ge a _ (by
        have h2' : (2 : ℝ) ^ j ≤ 32 := by
          calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (5 : ℤ) := zpow_le_zpow_right₀ one_le_two
                (Finset.mem_Icc.mp hj).2
            _ = 32 := by norm_num
        linarith)
    rw [h1, h2]; simp
  have hdecomp : ∀ ξm : Freq n,
      PeriodicDist.fourierCoeff n
          (paraOp hr a (paraOp hr b u) - paraOp (symResidReg_pos hr) (symComp hr a b) u) ξm =
        (compLowBlock hr a b u).fourierCoeff ξm +
          ∑ k ∈ Finset.Icc (4 : ℤ) (annularCutoff ξm),
            (compExactBlock a b k u - paraBlockSmooth (symComp hr a b) k u).fourierCoeff ξm := by
    intro ξm
    rw [map_sub]
    change PeriodicDist.fourierCoeff n (paraOp hr a (paraOp hr b u)) ξm -
      PeriodicDist.fourierCoeff n (paraOp (symResidReg_pos hr) (symComp hr a b) u) ξm = _
    rw [fourierCoeff_paraOp, fourierCoeff_paraOp]
    -- Choose `K ≥ annularCutoff ξm` large enough for both `paraOp hr a` and `paraOp (symComp)`.
    set Jmax : ℤ := max (paraFreqCutoff ξm) (annularCutoff ξm + 1)
    set Kmax : ℤ := max (annularCutoff ξm) (Jmax + 2)
    have hK_ge3 : 3 ≤ Kmax := by
      have : (4 : ℤ) ≤ annularCutoff ξm := by unfold annularCutoff; omega
      omega
    have hcut_le : paraFreqCutoff ξm ≤ Kmax :=
      (le_max_left _ _).trans ((show Jmax ≤ Jmax + 2 by omega).trans (le_max_right _ _))
    rw [paraOpCoeff_eq_sum_of_ge a (paraOp hr b u) ξm
        (le_max_left (paraFreqCutoff ξm) (annularCutoff ξm + 1)),
      paraOpCoeff_eq_sum_of_ge (symComp hr a b) u ξm hcut_le]
    -- For each `j ∈ Icc 2 Jmax`, expand `paraBlockSmooth a j (T_b u)` over `k ∈ Icc 2 Kmax`.
    have hpb_j : ∀ j ∈ Finset.Icc (2 : ℤ) Jmax,
        (paraBlockSmooth a j (paraOp hr b u)).fourierCoeff ξm =
          ∑ k ∈ Finset.Icc (2 : ℤ) Kmax,
            (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b k u))).fourierCoeff ξm := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjJ : j ≤ Jmax := (Finset.mem_Icc.mp hj).2
      rw [fourierCoeff_paraBlockSmooth a hj2]
      simp_rw [fourierCoeff_paraBlockSmooth a hj2, fourierCoeff_smoothToDist]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      by_cases hη : dyadicBump j (freqToEuc η) = 0
      · simp [hη]
      · congr 1; congr 1
        rw [fourierCoeff_paraOp]
        have hη_hi : ‖freqToEuc η‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
          by_contra hge; push Not at hge; exact hη (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
        set L : ℤ := max (paraFreqCutoff η) Kmax
        rw [paraOpCoeff_eq_sum_of_ge b u η (le_max_left (paraFreqCutoff η) Kmax)]
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _))
          fun k hk hnot => ?_
        simp only [Finset.mem_Icc] at hk hnot
        refine fourierCoeff_paraBlockSmooth_eq_zero_of_le b u ?_
        have h2 : 8 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := by
          have : (2 : ℝ) ^ (j + 3) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two (by omega)
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
        linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) j]
    rw [Finset.sum_congr rfl hpb_j, Finset.sum_comm]
    -- `paraBlockSmooth a j (paraBlockSmooth b k u) = 0` when `j ∉ Icc (k-2) (k+1)` (`k ≥ 4`).
    -- or `j ≥ 5` for `k = 2`, or `j ≥ 6` for `k = 3`.
    have hzero_pair : ∀ k ∈ Finset.Icc (2 : ℤ) Kmax, ∀ j ∈ Finset.Icc (2 : ℤ) Jmax,
        (j < k - 2 ∨ k + 1 < j) →
          (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b k u))).fourierCoeff ξm = 0 := by
      intro k hk j hj hgap
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [fourierCoeff_paraBlockSmooth a hj2]
      refine Finset.sum_eq_zero fun η _ => ?_
      rw [fourierCoeff_smoothToDist]
      by_cases hη : dyadicBump j (freqToEuc η) = 0
      · simp [hη]
      · rcases hgap with hsmall | hbig
        · have hhi : ‖freqToEuc η‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
            by_contra hge; push Not at hge; exact hη (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
          have h2 : (2 : ℝ) ^ j ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ k := by
            have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 3) := zpow_le_zpow_right₀ one_le_two (by omega)
            rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
          rw [fourierCoeff_paraBlockSmooth_eq_zero_of_le b u
            (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])]
          simp
        · have hlo : (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc η‖ := by
            by_contra hle; push Not at hle; exact hη (dyadicBump_eq_zero_of_norm_le (by omega) hle)
          have h2 : 4 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := by
            have : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two (by omega)
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
          rw [fourierCoeff_paraBlockSmooth_eq_zero_of_ge b u
            (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])]
          simp
    -- Split `k ∈ Icc 2 Kmax` into `k = 2`, `k = 3`, `[4, annularCutoff ξm]`, and tail.
    have hsplit_Icc : ∀ f : ℤ → ℂ,
        ∑ k ∈ Finset.Icc (2 : ℤ) Kmax, f k =
          f 2 + f 3 + (∑ k ∈ Finset.Icc (4 : ℤ) (annularCutoff ξm), f k) +
            ∑ k ∈ Finset.Icc (annularCutoff ξm + 1) Kmax, f k := fun f => by
      have hcut4 : (4 : ℤ) ≤ annularCutoff ξm := by unfold annularCutoff; omega
      have h1 : Finset.Icc (2 : ℤ) Kmax = insert 2 (insert 3 (Finset.Icc 4 Kmax)) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h2 : Finset.Icc (4 : ℤ) Kmax =
          Finset.Icc 4 (annularCutoff ξm) ∪ Finset.Icc (annularCutoff ξm + 1) Kmax := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (4 : ℤ) (annularCutoff ξm))
          (Finset.Icc (annularCutoff ξm + 1) Kmax) :=
        Finset.disjoint_left.mpr fun z h1' h2' => by
          simp only [Finset.mem_Icc] at h1' h2'; omega
      rw [h2, Finset.sum_union hdisj]; ring
    rw [hsplit_Icc, hsplit_Icc]
    -- Show tail `k > annularCutoff ξm` vanishes on BOTH sums!
    have htail1 : ∑ k ∈ Finset.Icc (annularCutoff ξm + 1) Kmax,
        ∑ j ∈ Finset.Icc (2 : ℤ) Jmax,
          (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b k u))).fourierCoeff ξm = 0 := by
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
      have hk_gt : annularCutoff ξm < k := by simp only [Finset.mem_Icc] at hk; omega
      by_cases hgap : j < k - 2 ∨ k + 1 < j
      · exact hzero_pair k (Finset.mem_Icc.mpr (by
          simp only [Finset.mem_Icc] at hk
          have : (4 : ℤ) ≤ annularCutoff ξm := by unfold annularCutoff; omega
          omega)) j hj hgap
      · push Not at hgap
        refine fourierCoeff_paraBlockSmooth_eq_zero_of_le a _ ?_
        have hk4 : 4 ≤ k := by
          have : (4 : ℤ) ≤ annularCutoff ξm := by unfold annularCutoff; omega
          omega
        lift k to ℕ using (by omega)
        have h1 : 12 * ‖freqToEuc ξm‖ ≤ (k : ℝ) := by
          have hlt : Nat.ceil (12 * ‖freqToEuc ξm‖) ≤ k := by unfold annularCutoff at hk_gt; omega
          exact (Nat.le_ceil _).trans (by exact_mod_cast hlt)
        have h2 : (k : ℝ) ≤ (2 : ℝ) ^ (k : ℤ) := by
          rw [zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
        have h2j : (1 / 4 : ℝ) * (2 : ℝ) ^ (k : ℤ) ≤ (2 : ℝ) ^ j := by
          have : (2 : ℝ) ^ ((k : ℤ) - 2) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two hgap.1
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this
          rw [zpow_natCast]; linarith
        linarith
    have htail2 : ∑ k ∈ Finset.Icc (annularCutoff ξm + 1) Kmax,
        (paraBlockSmooth (symComp hr a b) k u).fourierCoeff ξm = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_gt : annularCutoff ξm < k := by simp only [Finset.mem_Icc] at hk; omega
      refine fourierCoeff_paraBlockSmooth_eq_zero_of_le (symComp hr a b) u ?_
      have hk4 : 4 ≤ k := by
        have : (4 : ℤ) ≤ annularCutoff ξm := by unfold annularCutoff; omega
        omega
      lift k to ℕ using (by omega)
      have h1 : 12 * ‖freqToEuc ξm‖ ≤ (k : ℝ) := by
        have hlt : Nat.ceil (12 * ‖freqToEuc ξm‖) ≤ k := by unfold annularCutoff at hk_gt; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hlt)
      have h2 : (k : ℝ) ≤ (2 : ℝ) ^ (k : ℤ) := by
        rw [zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
      linarith
    -- Match `k = 2`, `k = 3`, and `k ∈ Icc 4 (annularCutoff ξm)`!
    have hJ_ge5 : 5 ≤ Jmax := by
      have : (4 : ℤ) ≤ annularCutoff ξm := by unfold annularCutoff; omega
      exact le_trans (by omega) (le_max_right _ _)
    have hk2_eq : ∑ j ∈ Finset.Icc (2 : ℤ) Jmax,
        (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 2 u))).fourierCoeff ξm =
        ∑ j ∈ Finset.Icc (2 : ℤ) 4,
          (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 2 u))).fourierCoeff ξm := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hnot => ?_
      simp only [Finset.mem_Icc] at hj hnot
      exact hzero_pair 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) j (Finset.mem_Icc.mpr hj)
        (Or.inr (by omega))
    have hk3_eq : ∑ j ∈ Finset.Icc (2 : ℤ) Jmax,
        (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 3 u))).fourierCoeff ξm =
        ∑ j ∈ Finset.Icc (2 : ℤ) 5,
          (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 3 u))).fourierCoeff ξm := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hnot => ?_
      simp only [Finset.mem_Icc] at hj hnot
      exact hzero_pair 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j (Finset.mem_Icc.mpr hj)
        (Or.inr (by omega))
    have hk_mid : ∀ k ∈ Finset.Icc (4 : ℤ) (annularCutoff ξm),
        ∑ j ∈ Finset.Icc (2 : ℤ) Jmax,
          (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b k u))).fourierCoeff ξm =
        (compExactBlock a b k u).fourierCoeff ξm := fun k hk => by
      simp only [Finset.mem_Icc] at hk
      unfold compExactBlock; rw [fourierCoeff_finset_sum_smooth]; symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega)
        (le_trans (by omega : k + 1 ≤ annularCutoff ξm + 1) (le_max_right _ _)))
        fun j hj hnot => ?_
      simp only [Finset.mem_Icc] at hj hnot
      exact hzero_pair k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j (Finset.mem_Icc.mpr hj)
        (by omega)
    rw [htail1, htail2, add_zero, add_zero, hk2_eq, hk3_eq, Finset.sum_congr rfl hk_mid]
    unfold compLowBlock
    rw [fourierCoeff_sub_smooth, fourierCoeff_sub_smooth, SmoothPeriodic.fourierCoeff_add,
      fourierCoeff_finset_sum_smooth, fourierCoeff_finset_sum_smooth]
    simp_rw [fourierCoeff_sub_smooth]
    rw [Finset.sum_sub_distrib]
    ring
  -- Bound `eLpNorm (compLowBlock hr a b u).onTorus p` via `C_low`!
  have hlow_lp : eLpNorm (compLowBlock hr a b u).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal C_low * ∑ k ∈ Finset.Icc (-1 : ℤ) 6,
        eLpNorm (lpBlockFun k u) p (torusMeasure n) := by
    have hpair : ∀ (j k : ℤ), 2 ≤ j → 2 ≤ k →
        eLpNorm (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b k u))).onTorus p
            (torusMeasure n) ≤
          ENNReal.ofReal (Ca * (2 : ℝ) ^ ((j : ℝ) * m₁) * lpUniformConst n *
            (Cb * (2 : ℝ) ^ ((k : ℝ) * m₂))) *
            eLpNorm (lpBlockFun k u) p (torusMeasure n) := fun j k hj2 hk2 => by
      have h1 := eLpNorm_paraBlock_le hr hp a hj2 (smoothToDist n (paraBlockSmooth b k u))
      have h2 := eLpNorm_lpBlock_smoothToDist_le hp j (paraBlockSmooth b k u)
      have h3 := eLpNorm_paraBlock_le hr hp b hk2 u
      refine (h1.trans (mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h3)))).trans_eq ?_
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity [hCa0]),
        ← ENNReal.ofReal_mul (by positivity [hCa0, lpUniformConst_nonneg n])]
    set S6 : ℝ≥0∞ := ∑ k ∈ Finset.Icc (-1 : ℤ) 6, eLpNorm (lpBlockFun k u) p (torusMeasure n)
    have h2_le : eLpNorm (lpBlockFun 2 u) p (torusMeasure n) ≤ S6 :=
      Finset.single_le_sum (f := fun k => eLpNorm (lpBlockFun k u) p (torusMeasure n))
        (fun _ _ => bot_le) (show (2 : ℤ) ∈ Finset.Icc (-1 : ℤ) 6 by decide)
    have h3_le : eLpNorm (lpBlockFun 3 u) p (torusMeasure n) ≤ S6 :=
      Finset.single_le_sum (f := fun k => eLpNorm (lpBlockFun k u) p (torusMeasure n))
        (fun _ _ => bot_le) (show (3 : ℤ) ∈ Finset.Icc (-1 : ℤ) 6 by decide)
    have hA : eLpNorm (∑ j ∈ Finset.Icc (2 : ℤ) 4,
          paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 2 u))).onTorus p
          (torusMeasure n) ≤
        ENNReal.ofReal (∑ j ∈ Finset.Icc (2 : ℤ) 4, Ca * (2 : ℝ) ^ ((j : ℝ) * m₁) *
          lpUniformConst n * (Cb * (2 : ℝ) ^ ((2 : ℝ) * m₂))) * S6 := by
      have hf : (SmoothPeriodic.onTorus (∑ j ∈ Finset.Icc (2 : ℤ) 4,
            paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 2 u))) : Torus n → ℂ) =
          fun t => ∑ j ∈ Finset.Icc (2 : ℤ) 4,
            (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 2 u))).onTorus t := by
        ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
        rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply]
        refine Finset.sum_congr rfl fun j _ => by rw [SmoothPeriodic.onTorus_torusMk]
      rw [hf]
      refine (eLpNorm_finset_sum_le hp _ _).trans ?_
      calc _ ≤ ∑ j ∈ Finset.Icc (2 : ℤ) 4,
              ENNReal.ofReal (Ca * (2 : ℝ) ^ ((j : ℝ) * m₁) * lpUniformConst n *
                (Cb * (2 : ℝ) ^ ((2 : ℝ) * m₂))) * S6 :=
            Finset.sum_le_sum fun j hj =>
              (hpair j 2 (Finset.mem_Icc.mp hj).1 le_rfl).trans (mul_le_mul' le_rfl h2_le)
        _ = _ := by
            rw [← Finset.sum_mul,
              ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by
                positivity [hCa0, hCb0, lpUniformConst_nonneg n])]
    have hB : eLpNorm (∑ j ∈ Finset.Icc (2 : ℤ) 5,
          paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 3 u))).onTorus p
          (torusMeasure n) ≤
        ENNReal.ofReal (∑ j ∈ Finset.Icc (2 : ℤ) 5, Ca * (2 : ℝ) ^ ((j : ℝ) * m₁) *
          lpUniformConst n * (Cb * (2 : ℝ) ^ ((3 : ℝ) * m₂))) * S6 := by
      have hf : (SmoothPeriodic.onTorus (∑ j ∈ Finset.Icc (2 : ℤ) 5,
            paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 3 u))) : Torus n → ℂ) =
          fun t => ∑ j ∈ Finset.Icc (2 : ℤ) 5,
            (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 3 u))).onTorus t := by
        ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
        rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply]
        refine Finset.sum_congr rfl fun j _ => by rw [SmoothPeriodic.onTorus_torusMk]
      rw [hf]
      refine (eLpNorm_finset_sum_le hp _ _).trans ?_
      calc _ ≤ ∑ j ∈ Finset.Icc (2 : ℤ) 5,
              ENNReal.ofReal (Ca * (2 : ℝ) ^ ((j : ℝ) * m₁) * lpUniformConst n *
                (Cb * (2 : ℝ) ^ ((3 : ℝ) * m₂))) * S6 :=
            Finset.sum_le_sum fun j hj =>
              (hpair j 3 (Finset.mem_Icc.mp hj).1 (by omega)).trans (mul_le_mul' le_rfl h3_le)
        _ = _ := by
            rw [← Finset.sum_mul,
              ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by
                positivity [hCa0, hCb0, lpUniformConst_nonneg n])]
    have hC2 : eLpNorm (paraBlockSmooth (symComp hr a b) 2 u).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (Cab * (2 : ℝ) ^ ((2 : ℝ) * (m₁ + m₂))) * S6 :=
      (eLpNorm_paraBlock_le (symResidReg_pos hr) hp (symComp hr a b) le_rfl u).trans
        (mul_le_mul' le_rfl h2_le)
    have hC3 : eLpNorm (paraBlockSmooth (symComp hr a b) 3 u).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (Cab * (2 : ℝ) ^ ((3 : ℝ) * (m₁ + m₂))) * S6 :=
      (eLpNorm_paraBlock_le (symResidReg_pos hr) hp (symComp hr a b) (by omega) u).trans
        (mul_le_mul' le_rfl h3_le)
    have hlow_fun : ((compLowBlock hr a b u).onTorus : Torus n → ℂ) =
        (((∑ j ∈ Finset.Icc (2 : ℤ) 4,
            paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 2 u))).onTorus +
          (∑ j ∈ Finset.Icc (2 : ℤ) 5,
            paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 3 u))).onTorus) -
          (paraBlockSmooth (symComp hr a b) 2 u).onTorus) -
          (paraBlockSmooth (symComp hr a b) 3 u).onTorus := by
      ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
      unfold compLowBlock; simp [SmoothPeriodic.onTorus_torusMk]
    rw [hlow_fun]
    have hsub_le : ∀ f g : Torus n → ℂ,
        eLpNorm (f - g) p (torusMeasure n) ≤
          eLpNorm f p (torusMeasure n) + eLpNorm g p (torusMeasure n) := fun f g => by
      rw [sub_eq_add_neg]
      exact (MeasureTheory.eLpNorm_add_le hp).trans (by rw [eLpNorm_neg])
    calc eLpNorm _ p (torusMeasure n)
        ≤ (eLpNorm (∑ j ∈ Finset.Icc (2 : ℤ) 4,
              paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 2 u))).onTorus p
              (torusMeasure n) +
            eLpNorm (∑ j ∈ Finset.Icc (2 : ℤ) 5,
              paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 3 u))).onTorus p
              (torusMeasure n)) +
          eLpNorm (paraBlockSmooth (symComp hr a b) 2 u).onTorus p (torusMeasure n) +
          eLpNorm (paraBlockSmooth (symComp hr a b) 3 u).onTorus p (torusMeasure n) :=
          (hsub_le _ _).trans (add_le_add ((hsub_le _ _).trans
            (add_le_add (MeasureTheory.eLpNorm_add_le hp) le_rfl)) le_rfl)
      _ ≤ _ := by
          have hA0 : 0 ≤ ∑ j ∈ Finset.Icc (2 : ℤ) 4, Ca * (2 : ℝ) ^ ((j : ℝ) * m₁) *
              lpUniformConst n * (Cb * (2 : ℝ) ^ ((2 : ℝ) * m₂)) :=
            Finset.sum_nonneg fun _ _ => by positivity [hCa0, hCb0, lpUniformConst_nonneg n]
          have hB0 : 0 ≤ ∑ j ∈ Finset.Icc (2 : ℤ) 5, Ca * (2 : ℝ) ^ ((j : ℝ) * m₁) *
              lpUniformConst n * (Cb * (2 : ℝ) ^ ((3 : ℝ) * m₂)) :=
            Finset.sum_nonneg fun _ _ => by positivity [hCa0, hCb0, lpUniformConst_nonneg n]
          refine (add_le_add (add_le_add (add_le_add hA hB) hC2) hC3).trans_eq ?_
          rw [← add_mul, ← add_mul, ← add_mul, ← ENNReal.ofReal_add hA0 hB0,
            ← ENNReal.ofReal_add (add_nonneg hA0 hB0) (by positivity [hCab0]),
            ← ENNReal.ofReal_add (add_nonneg (add_nonneg hA0 hB0) (by positivity [hCab0]))
              (by positivity [hCab0])]
  -- Bound each high-frequency slice `k ≥ 4` via `compExactBlock_sub_eq`!
  have hhi_lp : ∀ k : ℤ, 4 ≤ k →
      eLpNorm (compExactBlock a b k u - paraBlockSmooth (symComp hr a b) k u).onTorus p
          (torusMeasure n) ≤
        ENNReal.ofReal (C_hi * (2 : ℝ) ^ ((k : ℝ) * m')) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n) := fun k hk => by
    rw [compExactBlock_sub_eq hr a b hk u]
    have hfun : (SmoothPeriodic.onTorus
        (compSmoothErr a b k u + compCommErr hr a b k u + compTaylorErr a b k u) :
        Torus n → ℂ) =
        ((compSmoothErr a b k u).onTorus + (compCommErr hr a b k u).onTorus) +
          (compTaylorErr a b k u).onTorus := by
      ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t; simp [SmoothPeriodic.onTorus_torusMk]
    rw [hfun]
    calc eLpNorm _ p (torusMeasure n)
        ≤ (eLpNorm (compSmoothErr a b k u).onTorus p (torusMeasure n) +
            eLpNorm (compCommErr hr a b k u).onTorus p (torusMeasure n)) +
          eLpNorm (compTaylorErr a b k u).onTorus p (torusMeasure n) :=
          (MeasureTheory.eLpNorm_add_le hp).trans
            (add_le_add (MeasureTheory.eLpNorm_add_le hp) le_rfl)
      _ ≤ (ENNReal.ofReal (Csm * (2 : ℝ) ^ ((k : ℝ) * m')) *
              eLpNorm (lpBlockFun k u) p (torusMeasure n) +
            ENNReal.ofReal (Ccm * (2 : ℝ) ^ ((k : ℝ) * m')) *
              eLpNorm (lpBlockFun k u) p (torusMeasure n)) +
          ENNReal.ofReal (Cty * (2 : ℝ) ^ ((k : ℝ) * m')) *
            eLpNorm (lpBlockFun k u) p (torusMeasure n) :=
          add_le_add (add_le_add (hCsm hp hk u) (hCcm hp hk u)) (hCty hp hk u)
      _ = ENNReal.ofReal (C_hi * (2 : ℝ) ^ ((k : ℝ) * m')) *
            eLpNorm (lpBlockFun k u) p (torusMeasure n) := by
          rw [← add_mul, ← add_mul,
            ← ENNReal.ofReal_add (by positivity [hCsm0]) (by positivity [hCcm0]),
            ← ENNReal.ofReal_add (by positivity [hCsm0, hCcm0]) (by positivity [hCty0])]
          congr 2; dsimp only [C_hi]; ring
  have hmain := besovNorm_annularDecomp_le m' s hp hq
    (paraOp hr a (paraOp hr b u) - paraOp (symResidReg_pos hr) (symComp hr a b) u) u
    (compLowBlock hr a b u)
    (fun k => compExactBlock a b k u - paraBlockSmooth (symComp hr a b) k u)
    hC_low0 hC_hi0 hlow_supp
    (fun k hk => (fourierCoeff_compExactBlock_sub_annulus hr a b hk u).1)
    (fun k hk => (fourierCoeff_compExactBlock_sub_annulus hr a b hk u).2)
    hdecomp hlow_lp hhi_lp
  refine hmain.trans_eq ?_
  rw [show besovBandedConst 7 (s - m') = ENNReal.ofReal (besovBandedConst 7 (s - m')).toReal from
    (ENNReal.ofReal_toReal hband_ne).symm,
    ← ENNReal.ofReal_mul (by positivity [lpUniformConst_nonneg n, hC_low0, hC_hi0])]

/-- **Theorem 4.3 (2) — Bundled Composition Remainder CLM:**
`T_a ∘ T_b - T_{a #_r b} : BesovSpace n s p q →L[ℂ] BesovSpace n (s - m₁ - m₂ + r) p q`. -/
def paraCompRemainderCLM {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) :
    BesovSpace n s p q →L[ℂ] BesovSpace n (s - m₁ - m₂ + r) p q := by
  have hex := exists_besovNorm_paraComp_sub_le hr s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) a b
  set C : ℝ := Classical.choose hex
  have hC0 : 0 ≤ C := (Classical.choose_spec hex).1
  have hC_bd := (Classical.choose_spec hex).2
  have hs_eq : s - (m₁ + m₂ - r) = s - m₁ - m₂ + r := by ring
  exact LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨paraOp hr a (paraOp hr b u.toDist) - paraOp (symResidReg_pos hr) (symComp hr a b) u.toDist,
          by
            rw [← hs_eq]
            exact (hC_bd u.toDist).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => BesovSpace.ext (by
        change paraOp hr a (paraOp hr b (u.toDist + v.toDist)) -
            paraOp (symResidReg_pos hr) (symComp hr a b) (u.toDist + v.toDist) =
          (paraOp hr a (paraOp hr b u.toDist) -
              paraOp (symResidReg_pos hr) (symComp hr a b) u.toDist) +
            (paraOp hr a (paraOp hr b v.toDist) -
              paraOp (symResidReg_pos hr) (symComp hr a b) v.toDist)
        simp only [map_add]; abel)
      map_smul' := fun c u => BesovSpace.ext (by
        change paraOp hr a (paraOp hr b (c • u.toDist)) -
            paraOp (symResidReg_pos hr) (symComp hr a b) (c • u.toDist) =
          c • (paraOp hr a (paraOp hr b u.toDist) -
            paraOp (symResidReg_pos hr) (symComp hr a b) u.toDist)
        simp only [map_smul, smul_sub]) }
    C fun u => by
      change (besovNorm (s - m₁ - m₂ + r) p q
          (paraOp hr a (paraOp hr b u.toDist) -
            paraOp (symResidReg_pos hr) (symComp hr a b) u.toDist)).toReal ≤ C * ‖u‖
      rw [← hs_eq]
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
        (hC_bd u.toDist)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr

theorem paraCompRemainderCLM_toDist {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) (u : BesovSpace n s p q) :
    (paraCompRemainderCLM hr s a b u).toDist =
      paraOp hr a (paraOp hr b u.toDist) - paraOp (symResidReg_pos hr) (symComp hr a b) u.toDist :=
  rfl

end Composition

end BotgeAnalysis3Lean.Paradifferential
