/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.ParacontrolledCommutator
public import BotgeAnalysis3Lean.Paradifferential.PeriodicLift

/-!
# Trilinearity and Smooth Consistency of the GIP Paraproduct Commutator

Completes **Theorem 5.3 (1)** on `𝕋ⁿ`:

* `gipComm_add_left`, `gipComm_add_mid`, `gipComm_add_right`, `gipComm_smul_left`: trilinearity
  under `GipSummable`.
* `gipComm_eq_sub_of_smooth_right`: exact consistency
  `gipComm f g (smoothToDist n h) = R(T_f g, h) - f · R(g, h)` via finite-truncation cancellation
  of `S_{j+6} f` and uniform convergence in `C(𝕋ⁿ)`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology FourierTransform SchwartzMap
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 3. Trilinearity and consistency for smooth `h` -/

private theorem smoothPeriodic_sub_mul {n : ℕ} (φ ψ χ : SmoothPeriodic n) :
    (φ - ψ) * χ = φ * χ - ψ * χ := by
  ext x; change (φ x - ψ x) * χ x = φ x * χ x - ψ x * χ x; exact sub_mul _ _ _

private def torusFourierCLM (n : ℕ) (m : Freq n) : C(Torus n, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ => torusFourierCoeff n φ m
      map_add' := fun φ₁ φ₂ => by
        unfold torusFourierCoeff
        have h1 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t • φ₁ t)
            (torusMeasure n) :=
          ((UnitAddTorus.mFourier (-m)).continuous.smul φ₁.continuous
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        have h2 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t • φ₂ t)
            (torusMeasure n) :=
          ((UnitAddTorus.mFourier (-m)).continuous.smul φ₂.continuous
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        simp_rw [ContinuousMap.add_apply, smul_add]
        exact integral_add h1 h2
      map_smul' := fun c φ => by
        unfold torusFourierCoeff
        simp only [ContinuousMap.smul_apply, smul_comm _ c, RingHom.id_apply]
        exact integral_smul c _ }
    1 fun φ => by
      rw [one_mul]
      refine (norm_torusFourierCoeff_le_integral n φ m).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const _) (Eventually.of_forall fun t =>
          ContinuousMap.norm_coe_le_norm φ t)).trans_eq ?_
      simp [integral_const]

private theorem tsum_nat_shift_eq_tsum_int (a : ℤ) (f : ℤ → ℂ) (hneg : ∀ j < a, f j = 0) :
    (∑' k : ℕ, f (a + (k : ℤ))) = ∑' j : ℤ, f j := by
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun k : Function.support (fun k : ℕ => f (a + (k : ℤ))) =>
      a + (k.1 : ℤ))
    (fun _ _ h => Subtype.ext (by dsimp at h; omega))
    (fun j hj => by
      have hj_ge : a ≤ j := by
        by_contra hlt; push Not at hlt; exact hj (hneg j hlt)
      refine ⟨⟨(j - a).toNat, ?_⟩, ?_⟩
      · change f (a + ((j - a).toNat : ℤ)) ≠ 0
        rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]; exact hj
      · dsimp; rw [Int.toNat_of_nonneg (by omega), add_sub_cancel])
    (fun _ => rfl)

theorem smoothResonantRemDecay {n : ℕ} {β : ℝ} {g : PeriodicDist n}
    (hg : MemBesov β ∞ ∞ g) (h : SmoothPeriodic n) (K : ℕ) :
    ∃ C : ℝ, ∀ m : Freq n,
      (freqBracket m) ^ K *
        ‖PeriodicDist.fourierCoeff n (resonantRem g (smoothToDist n h)) m‖ ≤ C := by
  have hs_h : MemBesov ((K : ℝ) + |β| + 2) ∞ ∞ (smoothToDist n h) :=
    memBesov_smoothToDist h ((K : ℝ) + |β| + 2) le_top le_top
  set γ : ℝ := (K : ℝ) + |β| + 2 + β
  have hres := besovNorm_resonantRem_le (s := (K : ℝ) + |β| + 2) (t := β)
    (by linarith [neg_abs_le β]) le_top le_top le_top le_top le_top le_top
    (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞) (q₁ := ∞) (q₂ := ∞)
    (by simp) (by simp) g (smoothToDist n h)
  have hfin : besovNorm γ ∞ ∞ (resonantRem g (smoothToDist n h)) < ⊤ :=
    hres.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
        unfold remainderSeqConst besovBandedConst
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) hg) hs_h)
  have hbd := besovNorm_fourierCoeff_le γ le_top le_top (resonantRem g (smoothToDist n h))
  refine ⟨2 * (4 : ℝ) ^ |γ| *
    (besovNorm γ ∞ ∞ (resonantRem g (smoothToDist n h))).toReal, fun m => ?_⟩
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) (hbd m)
  rw [toReal_eNorm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by have := freqBracket_pos m; positivity)] at hm
  have hle : (freqBracket m) ^ (K : ℝ) ≤ (freqBracket m) ^ γ :=
    Real.rpow_le_rpow_of_exponent_le (freqBracket_ge_one m) (by linarith [neg_abs_le β])
  have hpos := Real.rpow_pos_of_pos (freqBracket_pos m) γ
  have hmul : (freqBracket m) ^ K *
      ‖PeriodicDist.fourierCoeff n (resonantRem g (smoothToDist n h)) m‖ ≤
      (freqBracket m) ^ γ *
        ‖PeriodicDist.fourierCoeff n (resonantRem g (smoothToDist n h)) m‖ := by
    rw [← Real.rpow_natCast]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hinv : (freqBracket m) ^ γ * (freqBracket m) ^ (-γ) = 1 := by
    rw [← Real.rpow_add (freqBracket_pos m)]; simp
  exact hmul.trans <| (mul_le_mul_of_nonneg_left hm hpos.le).trans_eq <| by
    calc (freqBracket m) ^ γ *
          (2 * (4 : ℝ) ^ |γ| * (freqBracket m) ^ (-γ) *
            (besovNorm γ ∞ ∞ (resonantRem g (smoothToDist n h))).toReal)
        = 2 * (4 : ℝ) ^ |γ| *
            (besovNorm γ ∞ ∞ (resonantRem g (smoothToDist n h))).toReal *
            ((freqBracket m) ^ γ * (freqBracket m) ^ (-γ)) := by ring
      _ = _ := by rw [hinv, mul_one]

theorem gipComm_add_left {n : ℕ} {f₁ f₂ g h : PeriodicDist n}
    (h1 : GipSummable f₁ g h) (h2 : GipSummable f₂ g h) (h12 : GipSummable (f₁ + f₂) g h) :
    gipComm (f₁ + f₂) g h = gipComm f₁ g h + gipComm f₂ g h := by
  have hA : ∀ j, gipTermA j (f₁ + f₂) g h =
      gipTermA j f₁ g h + gipTermA j f₂ g h := fun j => by
    unfold gipTermA; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← smoothPeriodic_add_mul, ← Finset.sum_add_distrib]
      exact congrArg (· * _) (Finset.sum_congr rfl fun i _ => by
        rw [map_add, smoothPeriodic_add_mul, map_add, map_add, smoothPeriodic_add_mul]; abel)
  have hB : ∀ j, gipTermB j (f₁ + f₂) g h =
      gipTermB j f₁ g h + gipTermB j f₂ g h := fun j => by
    unfold gipTermB; rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ => by
      rw [← smoothPeriodic_add_mul, ← Finset.sum_add_distrib]
      exact congrArg (· * _) (Finset.sum_congr rfl fun i _ => by
        rw [map_add, map_add, show lpLowSmooth (j + 6) f₁ + lpLowSmooth (j + 6) f₂ -
          (lpLowSmooth (i - 2) f₁ + lpLowSmooth (i - 2) f₂) =
          (lpLowSmooth (j + 6) f₁ - lpLowSmooth (i - 2) f₁) +
          (lpLowSmooth (j + 6) f₂ - lpLowSmooth (i - 2) f₂) by abel, smoothPeriodic_add_mul])
  have hC : ∀ r, gipTermC r (f₁ + f₂) g h =
      gipTermC r f₁ g h + gipTermC r f₂ g h := fun r => by
    unfold gipTermC; rw [map_add, smoothPeriodic_add_mul]; abel
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (gipComm (f₁ + f₂) g h) m =
    PeriodicDist.fourierCoeff n (gipComm f₁ g h + gipComm f₂ g h) m
  rw [map_add, TempSeq.add_apply, fourierCoeff_gipComm h12, fourierCoeff_gipComm h1,
    fourierCoeff_gipComm h2]
  simp_rw [hA, hB, hC, SmoothPeriodic.fourierCoeff_add]
  rw [(summable_fc_of_enorm_lt_top h1.1 m).1.of_norm.tsum_add
      (summable_fc_of_enorm_lt_top h2.1 m).1.of_norm,
    (summable_fc_of_enorm_lt_top h1.2.1 m).1.of_norm.tsum_add
      (summable_fc_of_enorm_lt_top h2.2.1 m).1.of_norm,
    (summable_fc_of_enorm_lt_top h1.2.2 m).1.of_norm.tsum_add
      (summable_fc_of_enorm_lt_top h2.2.2 m).1.of_norm]; ring

theorem gipComm_add_mid {n : ℕ} {f g₁ g₂ h : PeriodicDist n}
    (h1 : GipSummable f g₁ h) (h2 : GipSummable f g₂ h) (h12 : GipSummable f (g₁ + g₂) h) :
    gipComm f (g₁ + g₂) h = gipComm f g₁ h + gipComm f g₂ h := by
  have hA : ∀ j, gipTermA j f (g₁ + g₂) h =
      gipTermA j f g₁ h + gipTermA j f g₂ h := fun j => by
    unfold gipTermA; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← smoothPeriodic_add_mul, ← Finset.sum_add_distrib]
      exact congrArg (· * _) (Finset.sum_congr rfl fun i _ => by
        rw [map_add, smoothPeriodic_mul_add, map_add, map_add, map_add, map_add,
          smoothPeriodic_mul_add]; abel)
  have hB : ∀ j, gipTermB j f (g₁ + g₂) h =
      gipTermB j f g₁ h + gipTermB j f g₂ h := fun j => by
    unfold gipTermB; rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ => by
      rw [← smoothPeriodic_add_mul, ← Finset.sum_add_distrib]
      exact congrArg (· * _) (Finset.sum_congr rfl fun i _ => by
        rw [map_add, map_add, map_add, smoothPeriodic_mul_add])
  have hC : ∀ r, gipTermC r f (g₁ + g₂) h =
      gipTermC r f g₁ h + gipTermC r f g₂ h := fun r => by
    unfold gipTermC; rw [← neg_add, ← smoothPeriodic_mul_add, ← Finset.sum_add_distrib]
    congr 2; exact Finset.sum_congr rfl fun j _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [map_add, smoothPeriodic_add_mul]
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (gipComm f (g₁ + g₂) h) m =
    PeriodicDist.fourierCoeff n (gipComm f g₁ h + gipComm f g₂ h) m
  rw [map_add, TempSeq.add_apply, fourierCoeff_gipComm h12, fourierCoeff_gipComm h1,
    fourierCoeff_gipComm h2]
  simp_rw [hA, hB, hC, SmoothPeriodic.fourierCoeff_add]
  rw [(summable_fc_of_enorm_lt_top h1.1 m).1.of_norm.tsum_add
      (summable_fc_of_enorm_lt_top h2.1 m).1.of_norm,
    (summable_fc_of_enorm_lt_top h1.2.1 m).1.of_norm.tsum_add
      (summable_fc_of_enorm_lt_top h2.2.1 m).1.of_norm,
    (summable_fc_of_enorm_lt_top h1.2.2 m).1.of_norm.tsum_add
      (summable_fc_of_enorm_lt_top h2.2.2 m).1.of_norm]; ring

theorem gipComm_add_right {n : ℕ} {f g h₁ h₂ : PeriodicDist n}
    (h1 : GipSummable f g h₁) (h2 : GipSummable f g h₂) (h12 : GipSummable f g (h₁ + h₂)) :
    gipComm f g (h₁ + h₂) = gipComm f g h₁ + gipComm f g h₂ := by
  have hA : ∀ j, gipTermA j f g (h₁ + h₂) =
      gipTermA j f g h₁ + gipTermA j f g h₂ := fun j => by
    unfold gipTermA; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [map_add, smoothPeriodic_mul_add]
  have hB : ∀ j, gipTermB j f g (h₁ + h₂) =
      gipTermB j f g h₁ + gipTermB j f g h₂ := fun j => by
    unfold gipTermB; rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ => by rw [map_add, smoothPeriodic_mul_add]
  have hC : ∀ r, gipTermC r f g (h₁ + h₂) =
      gipTermC r f g h₁ + gipTermC r f g h₂ := fun r => by
    unfold gipTermC; rw [← neg_add, ← smoothPeriodic_mul_add, ← Finset.sum_add_distrib]
    congr 2; exact Finset.sum_congr rfl fun j _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [map_add, smoothPeriodic_mul_add]
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (gipComm f g (h₁ + h₂)) m =
    PeriodicDist.fourierCoeff n (gipComm f g h₁ + gipComm f g h₂) m
  rw [map_add, TempSeq.add_apply, fourierCoeff_gipComm h12, fourierCoeff_gipComm h1,
    fourierCoeff_gipComm h2]
  simp_rw [hA, hB, hC, SmoothPeriodic.fourierCoeff_add]
  rw [(summable_fc_of_enorm_lt_top h1.1 m).1.of_norm.tsum_add
      (summable_fc_of_enorm_lt_top h2.1 m).1.of_norm,
    (summable_fc_of_enorm_lt_top h1.2.1 m).1.of_norm.tsum_add
      (summable_fc_of_enorm_lt_top h2.2.1 m).1.of_norm,
    (summable_fc_of_enorm_lt_top h1.2.2 m).1.of_norm.tsum_add
      (summable_fc_of_enorm_lt_top h2.2.2 m).1.of_norm]; ring

theorem gipComm_smul_left {n : ℕ} (c : ℂ) {f g h : PeriodicDist n}
    (hf : GipSummable f g h) (hcf : GipSummable (c • f) g h) :
    gipComm (c • f) g h = c • gipComm f g h := by
  have hA : ∀ j, gipTermA j (c • f) g h = c • gipTermA j f g h := fun j => by
    unfold gipTermA; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => by
      rw [← smoothPeriodic_smul_mul, Finset.smul_sum]
      exact congrArg (· * _) (Finset.sum_congr rfl fun i _ => by
        rw [map_smul, smoothPeriodic_smul_mul, map_smul, map_smul, smoothPeriodic_smul_mul,
          smul_sub])
  have hB : ∀ j, gipTermB j (c • f) g h = c • gipTermB j f g h := fun j => by
    unfold gipTermB; rw [smul_neg, Finset.smul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ => by
      rw [← smoothPeriodic_smul_mul, Finset.smul_sum]
      exact congrArg (· * _) (Finset.sum_congr rfl fun i _ => by
        rw [map_smul, map_smul, ← smul_sub, smoothPeriodic_smul_mul])
  have hC : ∀ r, gipTermC r (c • f) g h = c • gipTermC r f g h := fun r => by
    unfold gipTermC; rw [smul_neg, map_smul, smoothPeriodic_smul_mul]
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (gipComm (c • f) g h) m =
    PeriodicDist.fourierCoeff n (c • gipComm f g h) m
  rw [map_smul, TempSeq.smul_apply, fourierCoeff_gipComm hcf, fourierCoeff_gipComm hf]
  simp_rw [hA, hB, hC, SmoothPeriodic.fourierCoeff_smul, tsum_mul_left]; ring

/-- **Exact consistency of `gipComm` when `h` is smooth**:
for `f ∈ C_*^α(𝕋ⁿ)` (`0 < α < 1`), `g ∈ C_*^β(𝕋ⁿ)`, and `h ∈ C^∞(𝕋ⁿ)`,
`gipComm f g (smoothToDist n h) = R(T_f g, h) - f · R(g, h)`. -/
theorem gipComm_eq_sub_of_smooth_right {n : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f g : PeriodicDist n} (hf : MemBesov α ∞ ∞ f) (hg : MemBesov β ∞ ∞ g)
    (h : SmoothPeriodic n) (fC : C(Torus n, ℂ)) (hfC : continuousToDist n fC = f) :
    let hR_sm : SmoothPeriodic n :=
      (smoothFourierEquiv n).symm ⟨fun m =>
        PeriodicDist.fourierCoeff n (resonantRem g (smoothToDist n h)) m,
        smoothResonantRemDecay hg h⟩
    gipComm f g (smoothToDist n h) =
      resonantRem (paraproduct f g) (smoothToDist n h) -
        continuousToDist n (fC * hR_sm.onTorus) := by
  intro hR_sm
  set h' : PeriodicDist n := smoothToDist n h
  have hh_m : ∀ γ' : ℝ, MemBesov γ' ∞ ∞ h' :=
    fun γ' => memBesov_smoothToDist h γ' le_top le_top
  have hgip : GipSummable f g h' :=
    gipSummable_of_besov hα0 hα1 (γ := -β - α / 2) (by linarith) (by linarith) hf hg (hh_m _)
  have hpg : MemBesov β ∞ ∞ (paraproduct f g) := by
    have h1 := besovNorm_paraproduct_lp_le (n := n) β
      (p := ∞) (p₁ := ∞) (p₂ := ∞) (q := ∞)
      le_top le_top (by simp) (continuousToLp n ∞ fC) g
    have hfc_eq : lpToDist n ∞ (continuousToLp n ∞ fC) = f := hfC
    rw [hfc_eq] at h1
    refine h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (by unfold besovBandedConst; exact ENNReal.ofReal_lt_top)) ?_) hg)
    exact Lp.eLpNorm_lt_top (continuousToLp n ∞ fC)
  have hres_pg : ResonantSummable (paraproduct f g) h' :=
    resonantSummable_of_pos (s := |β| + 1) (t := β) (by linarith [neg_abs_le β])
      (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞)
      le_top le_top le_top (by simp) hpg (hh_m _)
  have hres_g : ResonantSummable g h' :=
    resonantSummable_of_pos (s := |β| + 1) (t := β) (by linarith [neg_abs_le β])
      (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞)
      le_top le_top le_top (by simp) hg (hh_m _)
  -- Symmetric resonant term: `∑_{k ∈ [j-2, j+2]} Δ_j a · Δ_k u`.
  let resSym : ℤ → PeriodicDist n → PeriodicDist n → SmoothPeriodic n :=
    fun j a u => ∑ k ∈ Finset.Icc (j - 2) (j + 2), lpBlockSmooth j a * lpBlockSmooth k u
  have hlp_sum : ∀ (j : ℤ), -1 ≤ j →
      ∑ i ∈ Finset.Icc (j - 2) (j + 2), lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g)) =
        lpBlockSmooth j g := fun j hj => by
    apply (smoothFourierEquiv n).injective; ext q
    change (∑ i ∈ Finset.Icc (j - 2) (j + 2),
      lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g))).fourierCoeff q =
      (lpBlockSmooth j g).fourierCoeff q
    rw [smooth_finset_sum_fc]
    simp_rw [fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist]
    simp_rw [fourierCoeff_lpBlockSmooth, ← mul_assoc, ← Complex.ofReal_mul]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 1; norm_cast
    by_cases h0 : dyadicBump j (freqToEuc q) = 0
    · simp [h0]
    · have hterm : ∑ i ∈ Finset.Icc (j - 2) (j + 2),
          dyadicBump j (freqToEuc q) * dyadicBump i (freqToEuc q) =
          dyadicBump j (freqToEuc q) *
            ∑ i ∈ Finset.Ico (-1 : ℤ) (j + 3), dyadicBump i (freqToEuc q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr_of_eq_on_inter
          (fun i hi hnot => by
            simp only [Finset.mem_Icc, Finset.mem_Ico] at hi hnot
            have : i < -1 := by omega
            have hz : dyadicBump i (freqToEuc q) = 0 := by simp [dyadicBump, this]
            rw [hz, mul_zero])
          (fun i hi hnot => by
            simp only [Finset.mem_Icc, Finset.mem_Ico] at hi hnot
            exact dyadicBump_mul_eq_zero (by
              rw [abs_of_pos (by omega)]; omega) (freqToEuc q))
          (fun _ _ _ => rfl)
      have hIco := sum_dyadicBump_Ico (j + 3).toNat (freqToEuc q)
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ j + 3)] at hIco
      have hlow1 : dyadicLowBump (j + 3) (freqToEuc q) = 1 := by
        simp only [dyadicLowBump, show ¬(j + 3 ≤ -1) by omega, ↓reduceIte]
        refine chi_eq_one_of_norm_le ?_
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg]
        have hhi := (norm_of_dyadicBump_ne_zero h0).2
        have hposj : 0 < (2 : ℝ) ^ j := zpow_pos two_pos j
        have hp : (2 : ℝ) ^ (j + 3) = 8 * (2 : ℝ) ^ j := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
        rw [inv_mul_le_iff₀ (zpow_pos two_pos (j + 3)), hp]; linarith
      rw [hterm, hIco, hlow1, mul_one]
  -- Pointwise finite-truncation identity for every `J : ℕ`.
  have htrunc : ∀ J : ℕ,
      (∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), (gipTermA j f g h' + gipTermB j f g h')) +
        ∑ r ∈ Finset.Icc (5 : ℤ) ((J : ℤ) + 6), gipTermC r f g h' =
      (∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j (paraproduct f g) h') -
        lpLowSmooth ((J : ℤ) + 7) f *
          ∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j g h' := by
    intro J
    have hAB : ∀ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ),
        gipTermA j f g h' + gipTermB j f g h' =
          resSym j (paraproduct f g) h' - lpLowSmooth (j + 6) f * resSym j g h' := fun j hj => by
      have hj1 : -1 ≤ j := (Finset.mem_Icc.mp hj).1
      unfold gipTermA gipTermB; dsimp only [resSym]
      rw [← sub_eq_add_neg]
      have hrhs : lpLowSmooth (j + 6) f * ∑ k ∈ Finset.Icc (j - 2) (j + 2),
          lpBlockSmooth j g * lpBlockSmooth k h' =
          ∑ k ∈ Finset.Icc (j - 2) (j + 2),
            lpLowSmooth (j + 6) f * (lpBlockSmooth j g * lpBlockSmooth k h') :=
        smoothPeriodic_mul_sum _ _ _
      rw [hrhs, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmid : (∑ i ∈ Finset.Icc (j - 2) (j + 2),
          (lpBlockSmooth j (smoothToDist n (lpLowSmooth (i - 2) f * lpBlockSmooth i g)) -
            lpLowSmooth (i - 2) f * lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g)))) -
          (∑ i ∈ Finset.Icc (j - 2) (j + 2),
            (lpLowSmooth (j + 6) f - lpLowSmooth (i - 2) f) *
              lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g))) =
          lpBlockSmooth j (paraproduct f g) - lpLowSmooth (j + 6) f * lpBlockSmooth j g := by
        rw [← Finset.sum_sub_distrib]
        have hcomb : ∀ i : ℤ,
            (lpBlockSmooth j (smoothToDist n (lpLowSmooth (i - 2) f * lpBlockSmooth i g)) -
              lpLowSmooth (i - 2) f * lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g))) -
            (lpLowSmooth (j + 6) f - lpLowSmooth (i - 2) f) *
              lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g)) =
            lpBlockSmooth j (smoothToDist n (paraproductTerm i f g)) -
              lpLowSmooth (j + 6) f * lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g)) :=
          fun i => by unfold paraproductTerm; rw [smoothPeriodic_sub_mul]; abel
        simp_rw [hcomb, Finset.sum_sub_distrib, ← smoothPeriodic_mul_sum, hlp_sum j hj1]
        congr 1
        apply smoothToDist_injective n; rw [map_sum]
        exact (lpBlock_paraproduct_eq_sum j f g).symm
      rw [← smoothPeriodic_sub_mul, hmid, smoothPeriodic_sub_mul]
      refine congrArg (lpBlockSmooth j (paraproduct f g) * lpBlockSmooth k h' - ·) ?_
      ext x
      exact mul_assoc (lpLowSmooth (j + 6) f x) (lpBlockSmooth j g x) (lpBlockSmooth k h' x)
    have hC_swap : ∑ r ∈ Finset.Icc (5 : ℤ) ((J : ℤ) + 6), gipTermC r f g h' =
        (∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), lpLowSmooth (j + 6) f * resSym j g h') -
          lpLowSmooth ((J : ℤ) + 7) f *
            ∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j g h' := by
      unfold gipTermC; rw [Finset.sum_neg_distrib]
      have hre : ∑ r ∈ Finset.Icc (5 : ℤ) ((J : ℤ) + 6),
          lpBlockSmooth r f * ∑ j ∈ Finset.Icc (-1 : ℤ) (r - 6), resSym j g h' =
          ∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ),
            (∑ r ∈ Finset.Icc (j + 6) ((J : ℤ) + 6), lpBlockSmooth r f) * resSym j g h' := by
        rw [Finset.sum_congr rfl fun r _ => smoothPeriodic_mul_sum _ _ _,
          Finset.sum_congr rfl fun j _ => smoothPeriodic_sum_mul _ _ _]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij (fun p => ⟨p.2, p.1⟩)
          (fun p hp => by
            simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
          (fun a _ b _ h => by cases a; cases b; cases h; rfl)
          (fun q hq => ⟨⟨q.2, q.1⟩, by
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega, rfl⟩)
          (fun _ _ => rfl)
      have hdiff : ∀ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ),
          ∑ r ∈ Finset.Icc (j + 6) ((J : ℤ) + 6), lpBlockSmooth r f =
            lpLowSmooth ((J : ℤ) + 7) f - lpLowSmooth (j + 6) f := fun j hj => by
        have hj1 : -1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj2 : j ≤ (J : ℤ) := (Finset.mem_Icc.mp hj).2
        have h1 := lpLowSmooth_eq_sum (J + 7) f
        have h2 := lpLowSmooth_eq_sum (j + 6).toNat f
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ j + 6)] at h2
        rw [show ((J + 7 : ℕ) : ℤ) = (J : ℤ) + 7 by push_cast; ring] at h1
        rw [h1, h2]
        have hdisj : Disjoint (Finset.Ico (-1 : ℤ) (j + 6))
            (Finset.Ico (j + 6) ((J : ℤ) + 7)) :=
          Finset.Ico_disjoint_Ico_consecutive (-1) (j + 6) ((J : ℤ) + 7)
        have hunion := Finset.Ico_union_Ico_eq_Ico
          (by omega : (-1 : ℤ) ≤ j + 6) (by omega : j + 6 ≤ (J : ℤ) + 7)
        have heq_set : Finset.Icc (j + 6) ((J : ℤ) + 6) = Finset.Ico (j + 6) ((J : ℤ) + 7) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [heq_set, ← hunion, Finset.sum_union hdisj]; abel
      rw [show (∑ r ∈ Finset.Icc (5 : ℤ) ((J : ℤ) + 6), lpBlockSmooth r f *
          ∑ j ∈ Finset.Icc (-1 : ℤ) (r - 6),
            ∑ k ∈ Finset.Icc (j - 2) (j + 2), lpBlockSmooth j g * lpBlockSmooth k h') =
          ∑ r ∈ Finset.Icc (5 : ℤ) ((J : ℤ) + 6),
            lpBlockSmooth r f * ∑ j ∈ Finset.Icc (-1 : ℤ) (r - 6), resSym j g h' from rfl,
        hre]
      rw [Finset.sum_congr rfl fun j hj => by rw [hdiff j hj, smoothPeriodic_sub_mul],
        Finset.sum_sub_distrib, ← smoothPeriodic_mul_sum]
      abel
    rw [Finset.sum_congr rfl hAB, Finset.sum_sub_distrib, hC_swap]; abel
  -- Helper: partial sums `∑_{j ∈ [a, a + N]} F j` converge to `∑' j : ℤ, F j`.
  have htend_Icc : ∀ (a : ℤ) (F : ℤ → SmoothPeriodic n)
      (hF : (∑' j : ℤ, ‖(F j).onTorus‖ₑ) < ⊤)
      (hneg : ∀ j : ℤ, j < a → F j = 0) (m : Freq n),
      Tendsto (fun J : ℕ => ∑ j ∈ Finset.Icc a (a + (J : ℤ)), (F j).fourierCoeff m)
        atTop (𝓝 (∑' j : ℤ, (F j).fourierCoeff m)) := fun a F hF hneg m => by
    have hs := (summable_fc_of_enorm_lt_top hF m).1.of_norm
    have hnat : Summable (fun k : ℕ => (F (a + (k : ℤ))).fourierCoeff m) :=
      hs.comp_injective fun _ _ h => by omega
    have hts_eq : ∑' k : ℕ, (F (a + (k : ℤ))).fourierCoeff m =
        ∑' j : ℤ, (F j).fourierCoeff m :=
      tsum_nat_shift_eq_tsum_int a (fun j => (F j).fourierCoeff m) fun j hj => by
        rw [hneg j hj, smoothPeriodic_fourierCoeff_zero]
    have hsum_eq : ∀ J : ℕ,
        ∑ j ∈ Finset.Icc a (a + (J : ℤ)), (F j).fourierCoeff m =
          ∑ k ∈ Finset.range (J + 1), (F (a + (k : ℤ))).fourierCoeff m := fun J =>
      Finset.sum_nbij (fun j => (j - a).toNat)
        (fun j hj => by
          simp only [Finset.mem_Icc] at hj
          exact Finset.mem_range.mpr (by
            rw [Int.toNat_lt (by omega : 0 ≤ j - a)]; push_cast; omega))
        (fun a₁ ha₁ a₂ ha₂ h => by
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
          have := congrArg Int.ofNat h
          dsimp only at this
          simp only [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ a₁ - a),
            Int.toNat_of_nonneg (by omega : 0 ≤ a₂ - a)] at this; omega)
        (fun k hk => ⟨a + (k : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
          simp only [Finset.mem_coe, Finset.mem_range] at hk; omega)), by
          dsimp only; rw [add_sub_cancel_left, Int.toNat_natCast]⟩)
        (fun j hj => by
          simp only [Finset.mem_Icc] at hj
          congr 2; rw [Int.toNat_of_nonneg (by omega : 0 ≤ j - a), add_sub_cancel])
    rw [← hts_eq]; simp_rw [hsum_eq]
    exact hnat.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  -- Helper: `resSym` partial sums converge uniformly in `C(𝕋ⁿ)` to `resonantRem`.
  have htend_resSym : ∀ (a : PeriodicDist n), MemBesov β ∞ ∞ a →
      ∃ L : C(Torus n, ℂ),
        (∀ m : Freq n, torusFourierCoeff n L m =
          PeriodicDist.fourierCoeff n (resonantRem a h') m) ∧
        Tendsto (fun J : ℕ => (∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j a h').onTorus)
          atTop (𝓝 L) := fun a ha => by
    have ha_res : ResonantSummable a h' :=
      resonantSummable_of_pos (s := |β| + 1) (t := β) (by linarith [neg_abs_le β])
        (p := ∞) (p₁ := ∞) (p₂ := ∞) (q₁ := ∞) (q₂ := ∞)
        le_top le_top le_top (by simp) ha (hh_m _)
    have hh1 : besovNorm (|β| + 1) ∞ ∞ h' ≠ ⊤ := (hh_m _).ne
    set Ma : ℝ := 5 * (2 : ℝ) ^ (2 * (|β| + 1)) *
      (besovNorm β ∞ ∞ a).toReal * (besovNorm (|β| + 1) ∞ ∞ h').toReal
    have hMa0 : 0 ≤ Ma := by positivity
    have hbd_rs0 : ∀ j : ℤ, 0 ≤ j →
        ‖(resSym j a h').onTorus‖ ≤ Ma * (2 : ℝ) ^ (-(j : ℝ)) :=
      fun j hj => by
        dsimp only [resSym]; rw [finset_sum_onTorus]
        refine (norm_sum_le _ _).trans ?_
        have hcard : ((Finset.Icc (j - 2) (j + 2)).card : ℝ) = 5 := by
          rw [Int.card_Icc, show j + 2 + 1 - (j - 2) = 5 by ring]; norm_num
        calc ∑ k ∈ Finset.Icc (j - 2) (j + 2),
                ‖(lpBlockSmooth j a * lpBlockSmooth k h').onTorus‖
            ≤ ∑ _k ∈ Finset.Icc (j - 2) (j + 2),
                ((2 : ℝ) ^ (-(j : ℝ) * β) * (besovNorm β ∞ ∞ a).toReal) *
                ((2 : ℝ) ^ (2 * (|β| + 1)) * (2 : ℝ) ^ (-(j : ℝ) * (|β| + 1)) *
                  (besovNorm (|β| + 1) ∞ ∞ h').toReal) := by
              refine Finset.sum_le_sum fun k hk => ?_
              simp only [Finset.mem_Icc] at hk
              rw [SmoothPeriodic.onTorus_mul]
              refine (norm_mul_le _ _).trans (mul_le_mul (norm_lpBlock_le_besov ha.ne (by omega)) ?_
                (norm_nonneg _) (by positivity))
              by_cases hkm : -1 ≤ k
              · refine (norm_lpBlock_le_besov hh1 hkm).trans ?_
                refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
                rw [← Real.rpow_add two_pos]
                refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
                have : (j : ℝ) - (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : j - k ≤ 2)
                have hpos_b : 0 ≤ |β| + 1 := by positivity
                nlinarith
              · rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega),
                  smoothPeriodic_onTorus_zero_cm, norm_zero]; positivity
          _ = Ma * (2 : ℝ) ^ (-(j : ℝ) * (β + |β| + 1)) := by
              simp only [Finset.sum_const, nsmul_eq_mul, hcard]
              have hp : (2 : ℝ) ^ (-(j : ℝ) * β) * (2 : ℝ) ^ (-(j : ℝ) * (|β| + 1)) =
                  (2 : ℝ) ^ (-(j : ℝ) * (β + |β| + 1)) := by
                rw [← Real.rpow_add two_pos]; congr 1; ring
              dsimp only [Ma]; rw [← hp]; ring
          _ ≤ Ma * (2 : ℝ) ^ (-(j : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by
                have hjr : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
                nlinarith [neg_abs_le β])) hMa0
    have hsum_rs : Summable (fun j : ℕ => ‖(resSym (j : ℤ) a h').onTorus‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => (hbd_rs0 j (Int.natCast_nonneg j)).trans_eq (by
          rw [Int.cast_natCast, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow]))
        ((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left Ma)
    have hsum_c : Summable (fun j : ℕ => (resSym (j : ℤ) a h').onTorus) :=
      Summable.of_norm hsum_rs
    let L : C(Torus n, ℂ) :=
      (resSym (-1) a h').onTorus + ∑' j : ℕ, (resSym (j : ℤ) a h').onTorus
    have htend : Tendsto (fun J : ℕ =>
          (∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j a h').onTorus)
        atTop (𝓝 L) := by
      have heq : ∀ J : ℕ, (∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j a h').onTorus =
          (resSym (-1) a h').onTorus +
            ∑ j ∈ Finset.range (J + 1), (resSym (j : ℤ) a h').onTorus :=
        fun J => by
          have hsp : Finset.Icc (-1 : ℤ) (J : ℤ) =
              insert (-1 : ℤ) ((Finset.range (J + 1)).image (fun k : ℕ => (k : ℤ))) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image,
              Finset.mem_range]
            constructor
            · intro ⟨h1, h2⟩
              by_cases hm1 : x = -1
              · exact Or.inl hm1
              · exact Or.inr ⟨x.toNat, by omega, Int.toNat_of_nonneg (by omega)⟩
            · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
          rw [hsp, Finset.sum_insert (by simp),
            Finset.sum_image (f := fun x : ℤ => resSym x a h')
              (fun _ _ _ _ h => by exact_mod_cast h),
            SmoothPeriodic.onTorus_add]
          exact congrArg ((resSym (-1) a h').onTorus + ·) (finset_sum_onTorus _ _)
      simp_rw [heq]
      exact tendsto_const_nhds.add (hsum_c.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    refine ⟨L, fun m => ?_, htend⟩
    -- Identify mode `m` of `L` with `resonantRem a h'` by comparing `resSym` and `resonantTerm`.
    have hfc_L : Tendsto (fun J : ℕ =>
        (∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j a h').fourierCoeff m)
        atTop (𝓝 (torusFourierCoeff n L m)) :=
      ((torusFourierCLM n m).continuous.tendsto L).comp htend
    have hfc_R : Tendsto (fun J : ℕ =>
        (∑ k ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resonantTerm k a h').fourierCoeff m)
        atTop (𝓝 (PeriodicDist.fourierCoeff n (resonantRem a h') m)) := by
      rw [fourierCoeff_resonantRem ha_res m]
      have hsr : Summable (fun k : ℤ => (resonantTerm k a h').fourierCoeff m) := by
        have h1 : (∑' k : ℤ, ENNReal.ofReal ‖(resonantTerm k a h').fourierCoeff m‖) < ⊤ :=
          lt_of_le_of_lt (tsum_le_tsum fun k => by
            refine (ENNReal.ofReal_le_ofReal (norm_fourierCoeff_le_eLpNorm_one _ m)).trans ?_
            rw [ENNReal.ofReal_toReal (by
              exact ((resonantTerm k a h').onTorus.continuous.memLp_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne)]
            unfold resonantTerm
            rw [finset_sum_onTorus]
            have hfun : ((∑ j ∈ Finset.Icc (k - 2) (k + 2),
                (lpBlockSmooth j a * lpBlockSmooth k h').onTorus : C(Torus n, ℂ)) :
                Torus n → ℂ) =
                fun t => ∑ j ∈ Finset.Icc (k - 2) (k + 2),
                  (lpBlockSmooth j a * lpBlockSmooth k h').onTorus t := by
              ext t; rw [ContinuousMap.coe_sum, Finset.sum_apply]
            rw [hfun]
            exact eLpNorm_finset_sum_le le_rfl _ _) ha_res
        exact (by simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
          ENNReal.summable_toReal h1.ne :
            Summable fun k => ‖(resonantTerm k a h').fourierCoeff m‖).of_norm
      have hnat : Summable (fun k : ℕ => (resonantTerm (-1 + (k : ℤ)) a h').fourierCoeff m) :=
        hsr.comp_injective fun _ _ h => by omega
      have hts_eq : ∑' k : ℕ, (resonantTerm (-1 + (k : ℤ)) a h').fourierCoeff m =
          ∑' k : ℤ, (resonantTerm k a h').fourierCoeff m :=
        tsum_nat_shift_eq_tsum_int (-1) (fun k => (resonantTerm k a h').fourierCoeff m)
          fun k hk => by
            rw [resonantTerm_eq_zero_of_lt_neg_one hk, smoothPeriodic_fourierCoeff_zero]
      have hsum_eq : ∀ J : ℕ,
          (∑ k ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resonantTerm k a h').fourierCoeff m =
            ∑ k ∈ Finset.range (J + 2), (resonantTerm (-1 + (k : ℤ)) a h').fourierCoeff m :=
        fun J => by
          rw [smooth_finset_sum_fc]
          refine Finset.sum_nbij (fun j => (j + 1).toNat)
            (fun j hj => by
              simp only [Finset.mem_Icc] at hj
              exact Finset.mem_range.mpr (by
                rw [Int.toNat_lt (by omega : 0 ≤ j + 1)]; push_cast; omega))
            (fun a₁ ha₁ a₂ ha₂ h => by
              simp only [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
              have := congrArg Int.ofNat h
              dsimp only at this
              simp only [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ a₁ + 1),
                Int.toNat_of_nonneg (by omega : 0 ≤ a₂ + 1)] at this; omega)
            (fun k hk => ⟨-1 + (k : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
              simp only [Finset.mem_coe, Finset.mem_range] at hk; omega)), by
              dsimp only; rw [show -1 + (k : ℤ) + 1 = (k : ℤ) by ring, Int.toNat_natCast]⟩)
            (fun j hj => by
              simp only [Finset.mem_Icc] at hj
              congr 2; rw [Int.toNat_of_nonneg (by omega : 0 ≤ j + 1)]; ring)
      rw [← hts_eq]; simp_rw [hsum_eq]
      exact hnat.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    have hdiff0 : Tendsto (fun J : ℕ =>
        (∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j a h').fourierCoeff m -
        (∑ k ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resonantTerm k a h').fourierCoeff m)
        atTop (𝓝 0) := by
      have hpair_bd : ∀ j k : ℤ, 0 ≤ j → -1 ≤ k → |j - k| ≤ 2 →
          ‖(lpBlockSmooth j a * lpBlockSmooth k h').fourierCoeff m‖ ≤
            (2 : ℝ) ^ (2 * (|β| + 1)) * (besovNorm β ∞ ∞ a).toReal *
              (besovNorm (|β| + 1) ∞ ∞ h').toReal * (2 : ℝ) ^ (-(j : ℝ)) :=
          fun j k hj0 hk hjk => by
        have hj : -1 ≤ j := by omega
        refine (norm_fourierCoeff_le_eLpNorm_one _ m).trans ?_
        have h1 : eLpNorm (lpBlockSmooth j a * lpBlockSmooth k h').onTorus 1 (torusMeasure n) ≤
            eLpNorm (lpBlockSmooth j a * lpBlockSmooth k h').onTorus ∞ (torusMeasure n) := by
          simpa [measure_univ] using eLpNorm_le_eLpNorm_of_exponent_le (μ := torusMeasure n)
            (le_top : (1 : ℝ≥0∞) ≤ ∞)
        rw [eLpNorm_top_continuousMap_eq] at h1
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        rw [ENNReal.toReal_ofReal (norm_nonneg _)] at htr
        refine htr.trans ?_; rw [SmoothPeriodic.onTorus_mul]
        refine (norm_mul_le _ _).trans ?_
        have hfa := norm_lpBlock_le_besov ha.ne hj
        have hfh := norm_lpBlock_le_besov hh1 hk
        have hkh : (2 : ℝ) ^ (-(k : ℝ) * (|β| + 1)) ≤
            (2 : ℝ) ^ (2 * (|β| + 1)) * (2 : ℝ) ^ (-(j : ℝ) * (|β| + 1)) := by
          rw [← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have : (j : ℝ) - (k : ℝ) ≤ 2 := by
            have := (abs_le.mp hjk).2; exact_mod_cast this
          have : 0 ≤ |β| + 1 := by positivity
          nlinarith
        calc ‖(lpBlockSmooth j a).onTorus‖ * ‖(lpBlockSmooth k h').onTorus‖
            ≤ ((2 : ℝ) ^ (-(j : ℝ) * β) * (besovNorm β ∞ ∞ a).toReal) *
                ((2 : ℝ) ^ (2 * (|β| + 1)) * (2 : ℝ) ^ (-(j : ℝ) * (|β| + 1)) *
                  (besovNorm (|β| + 1) ∞ ∞ h').toReal) :=
              mul_le_mul hfa (hfh.trans (mul_le_mul_of_nonneg_right hkh ENNReal.toReal_nonneg))
                (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (2 * (|β| + 1)) * (besovNorm β ∞ ∞ a).toReal *
                (besovNorm (|β| + 1) ∞ ∞ h').toReal *
                (2 : ℝ) ^ (-(j : ℝ) * (β + |β| + 1)) := by
              have hp : (2 : ℝ) ^ (-(j : ℝ) * β) * (2 : ℝ) ^ (-(j : ℝ) * (|β| + 1)) =
                  (2 : ℝ) ^ (-(j : ℝ) * (β + |β| + 1)) := by
                rw [← Real.rpow_add two_pos]; congr 1; ring
              rw [← hp]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by
                have hjr : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
                nlinarith [neg_abs_le β])) (by positivity)
      set B0 : ℝ := 6 * ((2 : ℝ) ^ (2 * (|β| + 1)) * (besovNorm β ∞ ∞ a).toReal *
        (besovNorm (|β| + 1) ∞ ∞ h').toReal)
      have hB0_nn : 0 ≤ B0 := by positivity
      refine squeeze_zero_norm' (a := fun J : ℕ => B0 * (2 : ℝ) ^ (-((J : ℝ) - 1))) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 2] with J hJ
        let S : Finset (ℤ × ℤ) :=
          (Finset.Icc (-1 : ℤ) (J : ℤ)).biUnion fun j =>
            ((Finset.Icc (j - 2) (j + 2)).filter (fun k => -1 ≤ k)).image (fun k => (j, k))
        let T : Finset (ℤ × ℤ) :=
          (Finset.Icc (-1 : ℤ) (J : ℤ)).biUnion fun k =>
            ((Finset.Icc (k - 2) (k + 2)).filter (fun j => -1 ≤ j)).image (fun j => (j, k))
        let w : ℤ × ℤ → ℂ :=
          fun p => (lpBlockSmooth p.1 a * lpBlockSmooth p.2 h').fourierCoeff m
        have hS_eq : (∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j a h').fourierCoeff m =
            ∑ p ∈ S, w p := by
          rw [smooth_finset_sum_fc, Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [smooth_finset_sum_fc, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
            symm
            exact Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => by
              simp only [Finset.mem_filter, not_and, not_le] at hnot
              dsimp only [w]
              rw [lpBlockSmooth_eq_zero_of_lt_neg_one (hnot hk), smoothPeriodic_mul_zero,
                smoothPeriodic_fourierCoeff_zero]
          · intro j₁ _ j₂ _ hne; simp only [Finset.disjoint_left, Finset.mem_image]
            rintro _ ⟨_, _, rfl⟩ ⟨_, _, heq⟩; exact hne (Prod.mk.inj heq).1.symm
        have hT_eq :
            (∑ k ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resonantTerm k a h').fourierCoeff m =
            ∑ p ∈ T, w p := by
          rw [smooth_finset_sum_fc, Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun k _ => ?_
            unfold resonantTerm
            rw [smooth_finset_sum_fc, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
            symm
            exact Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => by
              simp only [Finset.mem_filter, not_and, not_le] at hnot
              dsimp only [w]
              rw [lpBlockSmooth_eq_zero_of_lt_neg_one (hnot hj), smoothPeriodic_zero_mul,
                smoothPeriodic_fourierCoeff_zero]
          · intro k₁ _ k₂ _ hne; simp only [Finset.disjoint_left, Finset.mem_image]
            rintro _ ⟨_, _, rfl⟩ ⟨_, _, heq⟩; exact hne (Prod.mk.inj heq).2.symm
        rw [hS_eq, hT_eq]
        have hsub_eq : (∑ p ∈ S, w p) - (∑ p ∈ T, w p) =
            (∑ p ∈ S \ T, w p) - (∑ p ∈ T \ S, w p) := by
          have h1 := Finset.sum_sdiff (s₁ := S ∩ T) (s₂ := S) (f := w)
            Finset.inter_subset_left
          have h2 := Finset.sum_sdiff (s₁ := S ∩ T) (s₂ := T) (f := w)
            Finset.inter_subset_right
          rw [Finset.sdiff_inter_self_left] at h1
          rw [Finset.sdiff_inter_self_right] at h2
          linear_combination h2 - h1
        rw [hsub_eq]
        have hbd_st : ∀ p ∈ S \ T,
            ‖w p‖ ≤ B0 / 6 * (2 : ℝ) ^ (-((J : ℝ) - 1)) := fun p hp => by
          have hpS := (Finset.mem_sdiff.mp hp).1; have hpT := (Finset.mem_sdiff.mp hp).2
          simp only [S, T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
            Finset.mem_Icc] at hpS hpT
          obtain ⟨j, ⟨hj1, hj2⟩, k, ⟨⟨hk1, hk2⟩, hk3⟩, rfl⟩ := hpS
          have hk_gt : (J : ℤ) < k := by
            by_contra hle; push Not at hle
            exact hpT ⟨k, ⟨hk3, hle⟩, j, ⟨⟨by omega, by omega⟩, hj1⟩, rfl⟩
          have hj_ge : (J : ℤ) - 1 ≤ j := by omega
          refine (hpair_bd j k (by omega) hk3 (abs_le.mpr ⟨by omega, by omega⟩)).trans ?_
          have hb_eq : (2 : ℝ) ^ (2 * (|β| + 1)) * (besovNorm β ∞ ∞ a).toReal *
              (besovNorm (|β| + 1) ∞ ∞ h').toReal = B0 / 6 := by dsimp [B0]; ring
          rw [hb_eq]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by
            have : ((J : ℝ) - 1) ≤ (j : ℝ) := by exact_mod_cast hj_ge
            linarith)) (by positivity)
        have hbd_ts : ∀ p ∈ T \ S,
            ‖w p‖ ≤ B0 / 6 * (2 : ℝ) ^ (-((J : ℝ) - 1)) := fun p hp => by
          have hpT := (Finset.mem_sdiff.mp hp).1; have hpS := (Finset.mem_sdiff.mp hp).2
          simp only [S, T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
            Finset.mem_Icc] at hpS hpT
          obtain ⟨k, ⟨hk1, hk2⟩, j, ⟨⟨hj1, hj2⟩, hj3⟩, rfl⟩ := hpT
          have hj_gt : (J : ℤ) < j := by
            by_contra hle; push Not at hle
            exact hpS ⟨j, ⟨hj3, hle⟩, k, ⟨⟨by omega, by omega⟩, hk1⟩, rfl⟩
          have hj_ge : (J : ℤ) - 1 ≤ j := by omega
          refine (hpair_bd j k (by omega) hk1 (abs_le.mpr ⟨by omega, by omega⟩)).trans ?_
          have hb_eq : (2 : ℝ) ^ (2 * (|β| + 1)) * (besovNorm β ∞ ∞ a).toReal *
              (besovNorm (|β| + 1) ∞ ∞ h').toReal = B0 / 6 := by dsimp [B0]; ring
          rw [hb_eq]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by
            have : ((J : ℝ) - 1) ≤ (j : ℝ) := by exact_mod_cast hj_ge
            linarith)) (by positivity)
        have hcard_st : ((S \ T).card : ℝ) ≤ 3 := by
          have hsub : S \ T ⊆ {((J : ℤ) - 1, (J : ℤ) + 1), ((J : ℤ), (J : ℤ) + 1),
              ((J : ℤ), (J : ℤ) + 2)} := fun p hp => by
            have hpS := (Finset.mem_sdiff.mp hp).1; have hpT := (Finset.mem_sdiff.mp hp).2
            simp only [S, T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
              Finset.mem_Icc] at hpS hpT
            obtain ⟨j, ⟨hj1, hj2⟩, k, ⟨⟨hk1, hk2⟩, hk3⟩, rfl⟩ := hpS
            have hk_gt : (J : ℤ) < k := by
              by_contra hle; push Not at hle
              exact hpT ⟨k, ⟨hk3, hle⟩, j, ⟨⟨by omega, by omega⟩, hj1⟩, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
          have hc : (S \ T).card ≤ 3 :=
            (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
                (Nat.succ_le_succ (Finset.card_singleton _).le))))
          exact_mod_cast hc
        have hcard_ts : ((T \ S).card : ℝ) ≤ 3 := by
          have hsub : T \ S ⊆ {((J : ℤ) + 1, (J : ℤ) - 1), ((J : ℤ) + 1, (J : ℤ)),
              ((J : ℤ) + 2, (J : ℤ))} := fun p hp => by
            have hpT := (Finset.mem_sdiff.mp hp).1; have hpS := (Finset.mem_sdiff.mp hp).2
            simp only [S, T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
              Finset.mem_Icc] at hpS hpT
            obtain ⟨k, ⟨hk1, hk2⟩, j, ⟨⟨hj1, hj2⟩, hj3⟩, rfl⟩ := hpT
            have hj_gt : (J : ℤ) < j := by
              by_contra hle; push Not at hle
              exact hpS ⟨j, ⟨hj3, hle⟩, k, ⟨⟨by omega, by omega⟩, hk1⟩, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
          have hc : (T \ S).card ≤ 3 :=
            (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
                (Nat.succ_le_succ (Finset.card_singleton _).le))))
          exact_mod_cast hc
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖∑ p ∈ S \ T, w p‖ ≤ 3 * (B0 / 6 * (2 : ℝ) ^ (-((J : ℝ) - 1))) :=
          ((norm_sum_le _ _).trans (Finset.sum_le_sum hbd_st)).trans (by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_st (by positivity))
        have h2 : ‖∑ p ∈ T \ S, w p‖ ≤ 3 * (B0 / 6 * (2 : ℝ) ^ (-((J : ℝ) - 1))) :=
          ((norm_sum_le _ _).trans (Finset.sum_le_sum hbd_ts)).trans (by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_ts (by positivity))
        linarith
      · have : Tendsto (fun J : ℕ => (2 : ℝ) ^ (-((J : ℝ) - 1))) atTop (𝓝 0) := by
          have hrew : (fun J : ℕ => (2 : ℝ) ^ (-((J : ℝ) - 1))) =
              fun J : ℕ => 2 * ((2 : ℝ)⁻¹) ^ J := funext fun J => by
            rw [show -((J : ℝ) - 1) = 1 + -(J : ℝ) by ring, Real.rpow_add two_pos,
              Real.rpow_one, Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
          rw [hrew, show (0 : ℝ) = 2 * 0 by ring]
          exact tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        simpa [mul_zero] using this.const_mul B0
    have hdiff_eq := hfc_L.sub hfc_R
    have h0 := tendsto_nhds_unique hdiff_eq hdiff0
    exact sub_eq_zero.mp h0
  -- Uniform convergence `lpLowSmooth (J + 7) f → fC` in `C(𝕋ⁿ)`.
  have htend_f : Tendsto (fun J : ℕ => (lpLowSmooth ((J : ℤ) + 7) f).onTorus)
      atTop (𝓝 fC) := by
    have hsum_f : Summable (fun r : ℕ => (lpBlockSmooth (r : ℤ) f).onTorus) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun r => (norm_lpBlock_le_besov hf.ne (by omega)).trans_eq (by
          rw [Int.cast_natCast, mul_comm, show -(r : ℝ) * α = (-α) * (r : ℝ) by ring,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]))
        ((summable_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos (-α)).le
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).mul_left
          (besovNorm α ∞ ∞ f).toReal))
    let f_lim : C(Torus n, ℂ) :=
      (lpBlockSmooth (-1) f).onTorus + ∑' r : ℕ, (lpBlockSmooth (r : ℤ) f).onTorus
    have ht : Tendsto (fun J : ℕ => (lpLowSmooth ((J : ℤ) + 7) f).onTorus)
        atTop (𝓝 f_lim) := by
      have heq : ∀ J : ℕ, (lpLowSmooth ((J : ℤ) + 7) f).onTorus =
          (lpBlockSmooth (-1) f).onTorus +
            ∑ r ∈ Finset.range (J + 7), (lpBlockSmooth (r : ℤ) f).onTorus := fun J => by
        have h1 := lpLowSmooth_eq_sum (J + 7) f
        rw [show ((J + 7 : ℕ) : ℤ) = (J : ℤ) + 7 by push_cast; ring] at h1
        rw [h1]
        have hsp : Finset.Ico (-1 : ℤ) ((J : ℤ) + 7) =
            insert (-1 : ℤ) ((Finset.range (J + 7)).image (fun k : ℕ => (k : ℤ))) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hm1 : x = -1
            · exact Or.inl hm1
            · exact Or.inr ⟨x.toNat, by omega, Int.toNat_of_nonneg (by omega)⟩
          · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
        rw [hsp, Finset.sum_insert (by simp),
          Finset.sum_image (f := fun x : ℤ => lpBlockSmooth x f)
            (fun _ _ _ _ h => by exact_mod_cast h),
          SmoothPeriodic.onTorus_add, finset_sum_onTorus]
      simp_rw [heq]
      exact tendsto_const_nhds.add (hsum_f.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 7))
    have hfl_eq : f_lim = fC := by
      refine continuousToDist_injective n ?_
      apply (PeriodicDist.distFourierEquiv n).injective; ext q
      change PeriodicDist.fourierCoeff n (continuousToDist n f_lim) q =
        PeriodicDist.fourierCoeff n (continuousToDist n fC) q
      rw [fourierCoeff_continuousToDist, fourierCoeff_continuousToDist]
      have h1 := ((torusFourierCLM n q).continuous.tendsto f_lim).comp ht
      have h2 : Tendsto (fun J : ℕ => (lpLowSmooth ((J : ℤ) + 7) f).fourierCoeff q)
          atTop (𝓝 (torusFourierCoeff n fC q)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ((4 / 3 : ℝ) * ‖freqToEuc q‖))]
          with J hJ
        rw [fourierCoeff_lpLowSmooth, ← hfC, fourierCoeff_continuousToDist]
        have hlb1 : dyadicLowBump ((J : ℤ) + 7) (freqToEuc q) = 1 := by
          simp only [dyadicLowBump, show ¬((J : ℤ) + 7 ≤ -1) by omega, ↓reduceIte]
          refine chi_eq_one_of_norm_le ?_
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
            inv_mul_le_iff₀ (zpow_pos two_pos _)]
          have h1' : (4 / 3 : ℝ) * ‖freqToEuc q‖ ≤ (J : ℝ) :=
            (Nat.le_ceil _).trans (Nat.cast_le.mpr hJ)
          have h2' : (J : ℝ) ≤ (2 : ℝ) ^ ((J : ℤ) + 7) := by
            have : (J : ℤ) + 7 = ((J + 7 : ℕ) : ℤ) := by push_cast; ring
            rw [this, zpow_natCast]
            have := Nat.lt_two_pow_self (n := J + 7)
            exact_mod_cast (by omega : J ≤ 2 ^ (J + 7))
          linarith
        simp [hlb1]
      exact tendsto_nhds_unique h1 h2
    rwa [hfl_eq] at ht
  obtain ⟨L_pg, hL_pg_fc, hL_pg_t⟩ := htend_resSym (paraproduct f g) hpg
  obtain ⟨L_g, hL_g_fc, hL_g_t⟩ := htend_resSym g hg
  have hLg_eq : L_g = hR_sm.onTorus := by
    refine continuousToDist_injective n ?_
    apply (PeriodicDist.distFourierEquiv n).injective; ext q
    change PeriodicDist.fourierCoeff n (continuousToDist n L_g) q =
      PeriodicDist.fourierCoeff n (continuousToDist n hR_sm.onTorus) q
    rw [fourierCoeff_continuousToDist, fourierCoeff_continuousToDist, hL_g_fc q]
    change _ = hR_sm.fourierCoeff q
    dsimp only [hR_sm]
    exact (congrArg (fun s : SchwSeq n => s q)
      ((smoothFourierEquiv n).apply_symm_apply
        ⟨fun m => PeriodicDist.fourierCoeff n (resonantRem g (smoothToDist n h)) m,
          smoothResonantRemDecay hg h⟩)).symm
  rw [hLg_eq] at hL_g_t
  -- Conclude equality of every Fourier mode `m` by uniqueness of limits!
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (gipComm f g h') m =
    PeriodicDist.fourierCoeff n (resonantRem (paraproduct f g) h' -
      continuousToDist n (fC * hR_sm.onTorus)) m
  have hlhs_t : Tendsto (fun J : ℕ =>
      ((∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), (gipTermA j f g h' + gipTermB j f g h')) +
        ∑ r ∈ Finset.Icc (5 : ℤ) ((J : ℤ) + 6), gipTermC r f g h').fourierCoeff m)
      atTop (𝓝 (PeriodicDist.fourierCoeff n (gipComm f g h') m)) := by
    rw [fourierCoeff_gipComm hgip m]
    have hA_t := htend_Icc (-1) (fun j => gipTermA j f g h') hgip.1 (fun j hj => by
      unfold gipTermA; refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_eq_zero fun i hi => by
        have hi_le : i ≤ j + 2 := (Finset.mem_Icc.mp hi).2
        simp [lpLowSmooth_eq_zero_of_le_neg_one (by omega : i - 2 ≤ -1),
          lpBlockSmooth_eq_zero_of_lt_neg_one (by omega : j < -1),
          smoothPeriodic_zero_mul, smoothPeriodic_mul_zero],
        smoothPeriodic_zero_mul]) m
    have hB_t := htend_Icc (-1) (fun j => gipTermB j f g h') hgip.2.1 (fun j hj => by
      unfold gipTermB; rw [Finset.sum_eq_zero fun k _ => by
        rw [Finset.sum_eq_zero fun i _ => by
          simp [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega : j < -1),
            smoothPeriodic_mul_zero],
          smoothPeriodic_zero_mul], neg_zero]) m
    have hC_t := htend_Icc 5 (fun r => gipTermC r f g h') hgip.2.2 (fun r hr => by
      unfold gipTermC; rw [Finset.Icc_eq_empty (by omega : ¬(-1 : ℤ) ≤ r - 6),
        Finset.sum_empty, smoothPeriodic_mul_zero, neg_zero]) m
    have hsum_t := ((hA_t.add hB_t).add hC_t).comp (tendsto_add_atTop_nat 1)
    refine hsum_t.congr fun J => ?_
    rw [SmoothPeriodic.fourierCoeff_add, smooth_finset_sum_fc, smooth_finset_sum_fc]
    simp_rw [SmoothPeriodic.fourierCoeff_add, Finset.sum_add_distrib]
    dsimp only [Function.comp_apply]
    congr 1 <;> [congr 1; congr 1] <;> [skip; skip; congr 1] <;> push_cast <;> ring_nf
  have hrhs_t : Tendsto (fun J : ℕ =>
      ((∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j (paraproduct f g) h') -
        lpLowSmooth ((J : ℤ) + 7) f *
          ∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j g h').fourierCoeff m)
      atTop (𝓝 (PeriodicDist.fourierCoeff n (resonantRem (paraproduct f g) h' -
        continuousToDist n (fC * hR_sm.onTorus)) m)) := by
    rw [show PeriodicDist.fourierCoeff n (resonantRem (paraproduct f g) h' -
        continuousToDist n (fC * hR_sm.onTorus)) m =
      PeriodicDist.fourierCoeff n (resonantRem (paraproduct f g) h') m -
        PeriodicDist.fourierCoeff n (continuousToDist n (fC * hR_sm.onTorus)) m by
        rw [map_sub]; rfl]
    rw [fourierCoeff_continuousToDist, ← hL_pg_fc m]
    have hlim := ((torusFourierCLM n m).continuous.tendsto _).comp
      (hL_pg_t.sub (htend_f.mul hL_g_t))
    rw [map_sub] at hlim
    refine hlim.congr fun J => ?_
    change torusFourierCoeff n
      ((∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j (paraproduct f g) h').onTorus -
        (lpLowSmooth ((J : ℤ) + 7) f).onTorus *
          (∑ j ∈ Finset.Icc (-1 : ℤ) (J : ℤ), resSym j g h').onTorus) m = _
    rw [← ContinuousMap.coe_mul, ← ContinuousMap.coe_sub,
      ← SmoothPeriodic.onTorus_mul, ← smoothPeriodic_onTorus_sub]; rfl
  refine tendsto_nhds_unique hlhs_t (hrhs_t.congr fun J => ?_)
  exact congrArg (fun φ : SmoothPeriodic n => φ.fourierCoeff m) (htrunc J).symm

end BotgeAnalysis3Lean.Frontiers
