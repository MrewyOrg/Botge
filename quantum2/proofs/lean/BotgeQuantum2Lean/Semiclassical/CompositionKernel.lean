/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Semiclassical.CotlarStein
public import BotgeQuantum2Lean.Semiclassical.SymbolPartition
public import BotgeQuantum2Lean.Semiclassical.WeylQuantization

/-!
# Grossmann–Royer Composition Kernels and Phase-Space Localization

Provides the phase-space cube volume bounds, Gaussian symbol regularity, partition-localized
Weyl operators, exact Grossmann–Royer composition kernel formula, `(4n+2)`-order off-diagonal
box-norm decay bounds, and uniform Cotlar–Stein bounds on finite partial sums.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter Complex Real ContinuousLinearMap
open BotgeQuantum2Lean.PhaseSpace

namespace BotgeQuantum2Lean.Semiclassical

local instance instIsAddHaarMeasurePhaseCK (n : ℕ) :
    (volume : Measure (Rn n × Rn n)).IsAddHaarMeasure := by
  change (Measure.prod (volume : Measure (Rn n)) (volume : Measure (Rn n))).IsAddHaarMeasure
  infer_instance

/-! ### Auxiliary symbol, Gaussian, and box-volume bounds -/

section Helpers

theorem integrable_star_cv {n : ℕ} {f : Rn n × Rn n → ℂ} (hf : Integrable f volume) :
    Integrable (star ∘ f) volume :=
  hf.norm.mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun z => by simp)

theorem sympForm_continuous_left (n : ℕ) (w : Rn n × Rn n) :
    Continuous (fun z : Rn n × Rn n => sympForm z w) := by
  unfold sympForm
  exact (continuous_fst.inner continuous_const).sub (continuous_snd.inner continuous_const)

private lemma phaseCoordCLE_symm_measurePreserving (n : ℕ) :
    MeasurePreserving (phaseCoordCLE n).symm volume volume :=
  (phaseCoordCLE_measurePreserving n).symm (phaseCoordCLE n).toHomeomorph.toMeasurableEquiv

/-- Closed phase-space cube of half-width `R` centered at `c`, as a set in `Rn n × Rn n`. -/
def phaseCube (n : ℕ) (c : Rn n × Rn n) (R : ℝ) : Set (Rn n × Rn n) :=
  {z | ∀ l : Fin n ⊕ Fin n, |phaseToSum n (z - c) l| ≤ R}

theorem isCompact_phaseCube (n : ℕ) (c : Rn n × Rn n) (R : ℝ) :
    IsCompact (phaseCube n c R) := by
  have heq : phaseCube n c R =
      (fun z : Rn n × Rn n => phaseCoordCLE n (z - c)) ⁻¹'
        (Set.univ.pi fun _ : Fin n ⊕ Fin n => Metric.closedBall (0 : ℝ) R) := by
    ext z; simp [phaseCube, phaseCoordCLE, Metric.mem_closedBall]
  rw [heq]
  have hcb : IsCompact (Set.univ.pi fun _ : Fin n ⊕ Fin n => Metric.closedBall (0 : ℝ) R) :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℝ) R
  let e : (Rn n × Rn n) ≃ₜ (Fin n ⊕ Fin n → ℝ) :=
    (Homeomorph.subRight c).trans (phaseCoordCLE n).toHomeomorph
  exact e.isCompact_preimage.mpr hcb

theorem volume_phaseCube (n : ℕ) (c : Rn n × Rn n) {R : ℝ} (hR : 0 ≤ R) :
    volume (phaseCube n c R) = ENNReal.ofReal ((2 * R) ^ (2 * n)) := by
  let e : (Rn n × Rn n) ≃ᵐ (Fin n ⊕ Fin n → ℝ) :=
    (MeasurableEquiv.subRight c).trans (phaseCoordCLE n).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (phaseCoordCLE_measurePreserving n).comp (measurePreserving_sub_right volume c)
  have hpre : phaseCube n c R = e ⁻¹' (Set.univ.pi fun _ => Set.Icc (-R) R) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, phaseCube, Set.mem_ofPred_eq,
      e, MeasurableEquiv.trans_apply, abs_le]
    rfl
  rw [hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin n ⊕ Fin n => (volume : Measure ℝ))
    (Set.univ.pi fun _ => Set.Icc (-R) R) = ENNReal.ofReal ((2 * R) ^ (2 * n))
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add]
  have : (∏ _i : Fin n ⊕ Fin n, ENNReal.ofReal (R + R)) =
      (ENNReal.ofReal (2 * R)) ^ (2 * n) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]
    congr 1; ring
  rw [this, ENNReal.ofReal_pow (by linarith)]

theorem integral_le_volume_phaseCube {n : ℕ} {f : Rn n × Rn n → ℝ}
    {c : Rn n × Rn n} {R C : ℝ} (hR : 0 ≤ R) (_hC : 0 ≤ C)
    (hsupp : ∀ z, z ∉ phaseCube n c R → f z = 0)
    (hbd : ∀ z, f z ≤ C) (hf_int : Integrable f volume) :
    ∫ z, f z ≤ (2 * R) ^ (2 * n) * C := by
  have hle : ∀ z, f z ≤ (phaseCube n c R).indicator (fun _ => C) z := fun z => by
    by_cases hz : z ∈ phaseCube n c R
    · rw [Set.indicator_of_mem hz]; exact hbd z
    · rw [Set.indicator_of_notMem hz, hsupp z hz]
  have hint_ind : Integrable ((phaseCube n c R).indicator fun _ => C) volume := by
    refine integrable_indicator_iff (isCompact_phaseCube n c R).isClosed.measurableSet |>.mpr ?_
    exact integrableOn_const (by rw [volume_phaseCube n c hR]; exact ENNReal.ofReal_ne_top)
  calc ∫ z, f z
      ≤ ∫ z, (phaseCube n c R).indicator (fun _ => C) z := integral_mono hf_int hint_ind hle
    _ = (volume (phaseCube n c R)).toReal * C := by
        rw [integral_indicator_const _ (isCompact_phaseCube n c R).isClosed.measurableSet,
          smul_eq_mul, Measure.real_def]
    _ = (2 * R) ^ (2 * n) * C := by
        rw [volume_phaseCube n c hR, ENNReal.toReal_ofReal (by positivity)]

/-- Conjugate basis index swapping `inl ↔ inr` so that
`|sympForm (phaseBasis n (swapBasis l)) w| = |phaseToSum n w l|`. -/
def swapBasis {n : ℕ} : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | Sum.inl j => Sum.inr j
  | Sum.inr j => Sum.inl j

theorem abs_sympForm_swapBasis {n : ℕ} (l : Fin n ⊕ Fin n) (w : Rn n × Rn n) :
    |sympForm (phaseBasis n (swapBasis l)) w| = |phaseToSum n w l| := by
  cases l with
  | inl j => simp [swapBasis, sympForm_phaseBasis, phaseToSum]
  | inr j => simp [swapBasis, sympForm_phaseBasis, phaseToSum]

/-- Uniform bound on `symbolNorm N (fun z => phasePartition n (z - c))` independent of `c`. -/
theorem phasePartition_isBoundedSymbol (n N : ℕ) :
    IsBoundedSymbol n N (fun z => (phasePartition n z : ℂ)) := by
  have hcd : ContDiff ℝ ∞ (fun z => (phasePartition n z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (phasePartition_contDiff n)
  refine ⟨hcd.of_le (by simp), fun m hm => ?_⟩
  have hcs : HasCompactSupport (iteratedFDeriv ℝ m (fun z => (phasePartition n z : ℂ))) := by
    have hcs0 : HasCompactSupport (fun z => (phasePartition n z : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_phaseCube n 0 1) fun z hz => by
        by_contra hnot
        simp only [phaseCube, Set.mem_ofPred_eq, sub_zero, not_forall, not_le] at hnot
        obtain ⟨l, hl⟩ := hnot
        exact hz (by simp [phasePartition_eq_zero_of_one_le_coord l hl.le])
    exact hcs0.iteratedFDeriv m
  have hcont : Continuous (fun z => ‖iteratedFDeriv ℝ m (fun w => (phasePartition n w : ℂ)) z‖) :=
    (hcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨C, hC⟩ := hcs.norm.exists_bound_of_continuous hcont
  exact ⟨C, fun z => by simpa using hC z⟩

/-- Universal Leibniz constant `C_L(N) = ∑_{i=0}^N C(N, i)`. -/
def leibnizConst (N : ℕ) : ℝ := (2 : ℝ) ^ N

theorem symbolNorm_mul_le {n N : ℕ} {a b : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) (hb : IsBoundedSymbol n N b) :
    symbolNorm N (fun z => a z * b z) ≤
      (N + 1 : ℝ) * (2 : ℝ) ^ N * symbolNorm N a * symbolNorm N b := by
  have hterm : ∀ m ∈ Finset.range (N + 1),
      symbolOrderNorm m (fun z => a z * b z) ≤ (2 : ℝ) ^ N * symbolNorm N a * symbolNorm N b :=
    fun m hm => by
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      refine symbolOrderNorm_le_of_bound
        (by positivity [symbolNorm_nonneg N a, symbolNorm_nonneg N b])
        fun z => ?_
      calc ‖iteratedFDeriv ℝ m (fun w => a w * b w) z‖
          ≤ ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * symbolOrderNorm i a * symbolOrderNorm (m - i) b :=
            norm_iteratedFDeriv_mul_symbol_le ha hb hm_le z
        _ ≤ ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * symbolNorm N a * symbolNorm N b := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have ha_le : symbolOrderNorm i a ≤ symbolNorm N a :=
              Finset.single_le_sum (fun j _ => symbolOrderNorm_nonneg j a)
                (Finset.mem_range.mpr (by omega))
            have hb_le : symbolOrderNorm (m - i) b ≤ symbolNorm N b :=
              Finset.single_le_sum (fun j _ => symbolOrderNorm_nonneg j b)
                (Finset.mem_range.mpr (by omega))
            have h1 := mul_le_mul ha_le hb_le (symbolOrderNorm_nonneg _ _) (symbolNorm_nonneg N a)
            nlinarith [Nat.cast_nonneg (α := ℝ) (m.choose i)]
        _ = ((∑ i ∈ Finset.range (m + 1), m.choose i : ℕ) : ℝ) *
              symbolNorm N a * symbolNorm N b := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]; push_cast; rfl
        _ = (2 : ℝ) ^ m * symbolNorm N a * symbolNorm N b := by
            rw [Nat.sum_range_choose]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ N * symbolNorm N a * symbolNorm N b := by
            have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ N :=
              pow_le_pow_right₀ (by norm_num) hm_le
            have hnn : 0 ≤ symbolNorm N a * symbolNorm N b :=
              mul_nonneg (symbolNorm_nonneg N a) (symbolNorm_nonneg N b)
            nlinarith
  calc symbolNorm N (fun z => a z * b z)
      = ∑ m ∈ Finset.range (N + 1), symbolOrderNorm m (fun z => a z * b z) := rfl
    _ ≤ ∑ _m ∈ Finset.range (N + 1), ((2 : ℝ) ^ N * symbolNorm N a * symbolNorm N b) :=
        Finset.sum_le_sum hterm
    _ = (N + 1 : ℝ) * (2 : ℝ) ^ N * symbolNorm N a * symbolNorm N b := by
        simp; ring

theorem symbolNorm_translate {n N : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) (z₀ : Rn n × Rn n) :
    symbolNorm N (fun z => a (z + z₀)) = symbolNorm N a := by
  unfold symbolNorm
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  unfold symbolOrderNorm
  have hpt : ∀ z, ‖iteratedFDeriv ℝ m (fun w => a (w + z₀)) z‖ =
      ‖iteratedFDeriv ℝ m a (z + z₀)‖ := fun z => by
    rw [iteratedFDeriv_comp_add_right]
  simp_rw [hpt]
  obtain ⟨C, hC⟩ := ha.2 m hm_le
  have hCb : BddAbove (Set.range fun w => ‖iteratedFDeriv ℝ m a w‖) :=
    ⟨C, by rintro _ ⟨w, rfl⟩; exact hC w⟩
  have hTb : BddAbove (Set.range fun z => ‖iteratedFDeriv ℝ m a (z + z₀)‖) :=
    ⟨C, by rintro _ ⟨z, rfl⟩; exact hC (z + z₀)⟩
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun z => le_ciSup hCb (z + z₀)
  · exact ciSup_le fun w => by
      have hw : w = (w - z₀) + z₀ := by abel
      rw [hw]; exact le_ciSup hTb (w - z₀)

theorem symbolNorm_star_comp_le {n N : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) :
    symbolNorm N (star ∘ a) ≤ symbolNorm N a := by
  unfold symbolNorm
  refine Finset.sum_le_sum fun m hm => ?_
  have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine symbolOrderNorm_le_of_bound (symbolOrderNorm_nonneg m a) fun z => ?_
  have hcomp : iteratedFDeriv ℝ m (Complex.conjCLE.toContinuousLinearMap ∘ a) z =
      Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ m a z) :=
    Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left
      (ha.1.contDiffAt.of_le (by exact_mod_cast hm_le)) le_rfl
  change ‖iteratedFDeriv ℝ m (Complex.conjCLE.toContinuousLinearMap ∘ a) z‖ ≤ _
  rw [hcomp]
  have hnorm : ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
      (iteratedFDeriv ℝ m a z)‖ ≤ ‖iteratedFDeriv ℝ m a z‖ :=
    ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => by
      change ‖star (iteratedFDeriv ℝ m a z v)‖ ≤ _
      rw [norm_star]; exact ContinuousMultilinearMap.le_opNorm _ _
  exact hnorm.trans (norm_iteratedFDeriv_le_symbolOrderNorm ha hm_le z)

theorem symbolNorm_phasePartition_le (n N : ℕ) :
    0 ≤ symbolNorm N (fun z => (phasePartition n z : ℂ)) :=
  symbolNorm_nonneg N _

/-- Uniform phase-space Gaussian weight `w ↦ exp(-(‖w.1‖² + ‖w.2‖²))` is a bounded `C^∞` symbol. -/
def gaussWeight (n : ℕ) (w : Rn n × Rn n) : ℂ :=
  Complex.exp (-((‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 : ℝ) : ℂ))

private lemma pow_mul_exp_neg_sq_le (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-(r ^ 2)) ≤ (2 : ℝ) ^ m * (2 + (m.factorial : ℝ)) := by
  have h1 : (1 + r) ^ m ≤ (2 : ℝ) ^ m * (1 + r ^ m) := by
    by_cases hle : r ≤ 1
    · calc (1 + r) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        _ ≤ (2 : ℝ) ^ m * (1 + r ^ m) := le_mul_of_one_le_right (by positivity)
            (by linarith [pow_nonneg hr m])
    · push Not at hle
      calc (1 + r) ^ m ≤ (2 * r) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        _ = (2 : ℝ) ^ m * r ^ m := mul_pow 2 r m
        _ ≤ (2 : ℝ) ^ m * (1 + r ^ m) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : r ^ m ≤ 1 + r ^ (2 * m) := by
    by_cases hle : r ≤ 1
    · linarith [pow_le_one₀ hr hle (n := m), pow_nonneg hr (2 * m)]
    · push Not at hle
      have : r ^ m ≤ r ^ (2 * m) := pow_le_pow_right₀ hle.le (by omega)
      linarith
  have h3 : r ^ (2 * m) * Real.exp (-(r ^ 2)) ≤ (m.factorial : ℝ) := by
    have hpow := Real.pow_div_factorial_le_exp (r ^ 2) (sq_nonneg r) m
    rw [show (r ^ 2) ^ m = r ^ (2 * m) by rw [← pow_mul, mul_comm]] at hpow
    have hpos : (0 : ℝ) < m.factorial := by positivity
    have hmul : r ^ (2 * m) ≤ (m.factorial : ℝ) * Real.exp (r ^ 2) := by
      have := (div_le_iff₀ hpos).mp hpow; linarith
    calc r ^ (2 * m) * Real.exp (-(r ^ 2))
        ≤ (m.factorial : ℝ) * Real.exp (r ^ 2) * Real.exp (-(r ^ 2)) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (m.factorial : ℝ) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hexp_le : Real.exp (-(r ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc (1 + r) ^ m * Real.exp (-(r ^ 2))
      ≤ (2 : ℝ) ^ m * (1 + r ^ m) * Real.exp (-(r ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ (2 : ℝ) ^ m * (2 + r ^ (2 * m)) * Real.exp (-(r ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (Real.exp_pos _).le
    _ = (2 : ℝ) ^ m * (2 * Real.exp (-(r ^ 2)) + r ^ (2 * m) * Real.exp (-(r ^ 2))) := by ring
    _ ≤ (2 : ℝ) ^ m * (2 * 1 + (m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 : ℝ) ^ m * (2 + (m.factorial : ℝ)) := by ring

theorem norm_iteratedFDeriv_gauss_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
      ‖iteratedFDeriv ℝ m (fun y : E => Complex.exp (-(‖y‖ ^ 2 : ℂ))) x‖ ≤
        C * (1 + ‖x‖) ^ m * Real.exp (-(‖x‖ ^ 2)) := by
  let g : E → ℂ := fun y => Complex.exp (-(‖y‖ ^ 2 : ℂ))
  have hg_cd : ContDiff ℝ ∞ g := by
    have harg : ContDiff ℝ ∞ (fun y : E => -((‖y‖ : ℂ) ^ 2)) := by
      have heq : (fun y : E => -((‖y‖ : ℂ) ^ 2)) = fun y => -(Complex.ofRealCLM (‖y‖ ^ 2)) := by
        ext y; simp
      rw [heq]; exact (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)).neg
    exact Complex.contDiff_exp.comp harg
  let L : E →L[ℝ] (E →L[ℝ] ℂ) :=
    ((ContinuousLinearMap.compL ℝ E ℝ ℂ) Complex.ofRealCLM).comp (innerSL ℝ)
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y => ?_
    change ‖((⟪x, y⟫_ℝ : ℝ) : ℂ)‖ ≤ ‖x‖ * ‖y‖
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_real_inner_le_norm x y
  have hfderiv_g : fderiv ℝ g = fun x => ((-2 : ℂ) • g x) • L x := by
    funext x
    have hsq : HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      have heq : (fun t : E => ⟪id t, id t⟫_ℝ) = fun y => ‖y‖ ^ 2 := by
        ext y; exact real_inner_self_eq_norm_sq y
      rw [heq] at h
      refine h.congr_fderiv ?_
      ext y; simp [real_inner_comm, two_mul]
    have harg : HasFDerivAt (fun y : E => -(‖y‖ ^ 2 : ℂ))
        ((-2 : ℂ) • L x) x := by
      have hfn : (fun y : E => -(‖y‖ ^ 2 : ℂ)) = fun y => -(Complex.ofRealCLM (‖y‖ ^ 2)) := by
        ext y; simp
      rw [hfn]
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x hsq).neg
      refine h1.congr_fderiv ?_
      ext y
      change -((2 * ⟪x, y⟫_ℝ : ℝ) : ℂ) = (-2 : ℂ) * ((⟪x, y⟫_ℝ : ℝ) : ℂ)
      push_cast; ring
    have hexp := harg.cexp
    rw [hexp.fderiv]
    ext y
    simp only [smul_apply, smul_eq_mul]
    ring
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      cases m with
      | zero =>
          refine ⟨1, zero_le_one, fun x => ?_⟩
          rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, one_mul]
          rw [Complex.norm_exp]
          have : (-(‖x‖ ^ 2 : ℂ)).re = -(‖x‖ ^ 2) := by
            rw [show -(‖x‖ ^ 2 : ℂ) = ((-(‖x‖ ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
          rw [this]
      | succ m =>
          obtain ⟨Cm, hCm_nn, hCm⟩ := ih m (Nat.lt_succ_self m)
          have hprev : ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ x : E,
              m ≠ 0 → ‖iteratedFDeriv ℝ (m - 1) g x‖ ≤
                Cp * (1 + ‖x‖) ^ (m - 1) * Real.exp (-(‖x‖ ^ 2)) := by
            cases m with
            | zero => exact ⟨0, le_rfl, fun _ h => absurd rfl h⟩
            | succ k =>
                obtain ⟨Ck, hCk_nn, hCk⟩ := ih k (by omega)
                exact ⟨Ck, hCk_nn, fun x _ => by simpa using hCk x⟩
          obtain ⟨Cp, hCp_nn, hCp⟩ := hprev
          refine ⟨2 * (Cm + (m : ℝ) * Cp), by positivity, fun x => ?_⟩
          rw [← norm_iteratedFDeriv_fderiv, hfderiv_g]
          have h1 : ContDiff ℝ ∞ (fun y : E => (-2 : ℂ) • g y) :=
            (contDiff_const (c := (-2 : ℂ))).smul hg_cd
          have h2 : ContDiff ℝ ∞ (fun y : E => L y) := L.contDiff
          have hleib := norm_iteratedFDeriv_smul_le h1 h2 x (n := m) (by simp)
          have hsum_le : ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => (-2 : ℂ) • g y) x‖ *
                ‖iteratedFDeriv ℝ (m - i) (fun y => L y) x‖ ≤
              2 * (Cm + (m : ℝ) * Cp) * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2)) := by
            have hterm : ∀ i ∈ Finset.range (m + 1),
                (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => (-2 : ℂ) • g y) x‖ *
                  ‖iteratedFDeriv ℝ (m - i) (fun y => L y) x‖ ≤
                if i = m then 2 * Cm * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2))
                else if i + 1 = m then
                  2 * (m : ℝ) * Cp * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2))
                else 0 := fun i hi => by
              have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hsc_norm : ‖iteratedFDeriv ℝ i (fun y => (-2 : ℂ) • g y) x‖ =
                  2 * ‖iteratedFDeriv ℝ i g x‖ := by
                change ‖iteratedFDeriv ℝ i ((-2 : ℂ) • g) x‖ = 2 * ‖iteratedFDeriv ℝ i g x‖
                rw [iteratedFDeriv_const_smul_apply (hg_cd.contDiffAt.of_le (by simp)), norm_smul]
                norm_num
              rw [hsc_norm]
              by_cases h0 : m - i = 0
              · have him : i = m := by omega
                subst i
                rw [Nat.sub_self, norm_iteratedFDeriv_zero]
                simp only [Nat.choose_self, Nat.cast_one, one_mul, ite_true]
                have hLx : ‖L x‖ ≤ 1 + ‖x‖ := by
                  calc ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
                    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hL_norm (norm_nonneg x)
                    _ ≤ 1 + ‖x‖ := by linarith
                calc 2 * ‖iteratedFDeriv ℝ m g x‖ * ‖L x‖
                    ≤ 2 * (Cm * (1 + ‖x‖) ^ m * Real.exp (-(‖x‖ ^ 2))) * (1 + ‖x‖) := by
                      gcongr; exact hCm x
                  _ = 2 * Cm * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2)) := by
                      rw [pow_succ]; ring
              · by_cases h1d : m - i = 1
                · have him1 : i + 1 = m := by omega
                  have hne : i ≠ m := by omega
                  rw [h1d]
                  simp only [hne, him1, ↓reduceIte]
                  have hL1 : ‖iteratedFDeriv ℝ 1 (fun y => L y) x‖ ≤ 1 := by
                    rw [norm_iteratedFDeriv_one, L.fderiv]; exact hL_norm
                  have hch : m.choose i = m := by
                    rw [← Nat.choose_symm hi_le, h1d, Nat.choose_one_right]
                  have hm_ne : m ≠ 0 := by omega
                  have hgi : ‖iteratedFDeriv ℝ i g x‖ ≤
                      Cp * (1 + ‖x‖) ^ (m - 1) * Real.exp (-(‖x‖ ^ 2)) := by
                    rw [show i = m - 1 by omega]; exact hCp x hm_ne
                  have hp_le : (1 + ‖x‖) ^ (m - 1) ≤ (1 + ‖x‖) ^ (m + 1) :=
                    pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by omega)
                  calc (m.choose i : ℝ) * (2 * ‖iteratedFDeriv ℝ i g x‖) *
                        ‖iteratedFDeriv ℝ 1 (fun y => L y) x‖
                      ≤ (m : ℝ) * (2 * (Cp * (1 + ‖x‖) ^ (m - 1) * Real.exp (-(‖x‖ ^ 2)))) * 1 := by
                        rw [hch]; gcongr
                    _ = 2 * (m : ℝ) * Cp * (1 + ‖x‖) ^ (m - 1) * Real.exp (-(‖x‖ ^ 2)) := by ring
                    _ ≤ 2 * (m : ℝ) * Cp * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2)) := by
                        have hfac : 0 ≤ 2 * (m : ℝ) * Cp := by positivity
                        exact mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hp_le hfac) (Real.exp_pos _).le
                · have hne : i ≠ m := by omega
                  have hne1 : i + 1 ≠ m := by omega
                  simp only [ite_eq_right (fun h => absurd h hne),
                    ite_eq_right (fun h => absurd h hne1)]
                  have hL0 : ‖iteratedFDeriv ℝ (m - i) (fun y => L y) x‖ = 0 := by
                    obtain ⟨k, hk⟩ : ∃ k, m - i = k + 2 := ⟨m - i - 2, by omega⟩
                    rw [hk, ← norm_iteratedFDeriv_fderiv]
                    have hf1 : fderiv ℝ (fun y => L y) = fun _ => L := by
                      funext y; exact L.fderiv
                    rw [hf1, iteratedFDeriv_succ_const]; simp
                  rw [hL0, mul_zero]
            calc ∑ i ∈ Finset.range (m + 1), _
                ≤ ∑ i ∈ Finset.range (m + 1),
                    (if i = m then 2 * Cm * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2))
                    else if i + 1 = m then
                      2 * (m : ℝ) * Cp * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2))
                    else 0) := Finset.sum_le_sum hterm
              _ ≤ 2 * Cm * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2)) +
                  2 * (m : ℝ) * Cp * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2)) := by
                have hsplit1 : ∑ i ∈ Finset.range (m + 1),
                    (if i = m then 2 * Cm * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2)) else 0) =
                    2 * Cm * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2)) := by
                  simp
                have hsplit2 : ∑ i ∈ Finset.range (m + 1),
                    (if i + 1 = m then
                      2 * (m : ℝ) * Cp * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2))
                    else 0) ≤
                    2 * (m : ℝ) * Cp * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2)) := by
                  cases m with
                  | zero => simp
                  | succ k =>
                      rw [Finset.sum_eq_single k
                        (fun i _ hne => ite_eq_right (fun h => hne (by omega)))
                        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
                      simp
                have hle_sum : ∑ i ∈ Finset.range (m + 1),
                    (if i = m then 2 * Cm * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2))
                    else if i + 1 = m then
                      2 * (m : ℝ) * Cp * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2))
                    else 0) ≤
                    (∑ i ∈ Finset.range (m + 1),
                      if i = m then 2 * Cm * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2)) else 0) +
                    (∑ i ∈ Finset.range (m + 1),
                      if i + 1 = m then
                        2 * (m : ℝ) * Cp * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2))
                      else 0) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hnn1 : 0 ≤ 2 * Cm * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2)) := by
                    positivity
                  have hnn2 : 0 ≤ 2 * (m : ℝ) * Cp * (1 + ‖x‖) ^ (m + 1) *
                      Real.exp (-(‖x‖ ^ 2)) := by positivity
                  split_ifs <;> linarith
                rw [hsplit1] at hle_sum
                exact hle_sum.trans (add_le_add_right hsplit2 _)
              _ = 2 * (Cm + (m : ℝ) * Cp) * (1 + ‖x‖) ^ (m + 1) * Real.exp (-(‖x‖ ^ 2)) := by ring
          exact hleib.trans hsum_le

theorem gaussWeight_isBoundedSymbol (n N : ℕ) :
    IsBoundedSymbol n N (gaussWeight n) := by
  let eL : (Rn n × Rn n) →L[ℝ] WithLp 2 (Rn n × Rn n) :=
    (WithLp.linearEquiv 2 ℝ (Rn n × Rn n)).symm.toLinearMap.toContinuousLinearMap
  have hnorm_eL : ‖eL‖ ≤ Real.sqrt 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hsq : ‖eL w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
      rw [show ‖eL w‖ ^ 2 = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 from
        WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 w)]
      have h1 : ‖w.1‖ ≤ ‖w‖ := le_max_left _ _
      have h2 : ‖w.2‖ ≤ ‖w‖ := le_max_right _ _
      nlinarith [norm_nonneg w.1, norm_nonneg w.2]
    have hsr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hsr]
    exact hsq
  have heq : gaussWeight n = (fun y : WithLp 2 (Rn n × Rn n) =>
      Complex.exp (-(‖y‖ ^ 2 : ℂ))) ∘ eL := by
    ext w; unfold gaussWeight
    have hsq : ‖eL w‖ ^ 2 = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 w)
    simp only [Function.comp_apply, ← hsq]; push_cast; rfl
  rw [heq]
  have hcd_base : ContDiff ℝ ∞ (fun y : WithLp 2 (Rn n × Rn n) =>
      Complex.exp (-(‖y‖ ^ 2 : ℂ))) := by
    have harg : ContDiff ℝ ∞ (fun y : WithLp 2 (Rn n × Rn n) => -((‖y‖ : ℂ) ^ 2)) := by
      have heq' : (fun y : WithLp 2 (Rn n × Rn n) => -((‖y‖ : ℂ) ^ 2)) =
          fun y => -(Complex.ofRealCLM (‖y‖ ^ 2)) := by ext y; simp
      rw [heq']; exact (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)).neg
    exact Complex.contDiff_exp.comp harg
  refine ⟨(hcd_base.comp eL.contDiff).of_le (by simp), fun m _ => ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := norm_iteratedFDeriv_gauss_le (E := WithLp 2 (Rn n × Rn n)) m
  refine ⟨‖eL‖ ^ m * (C * ((2 : ℝ) ^ m * (2 + (m.factorial : ℝ)))), fun w => ?_⟩
  have hcomp := eL.iteratedFDeriv_comp_right hcd_base w (i := m) (by simp)
  rw [hcomp]
  have hnorm_le : ‖(iteratedFDeriv ℝ m (fun y : WithLp 2 (Rn n × Rn n) =>
      Complex.exp (-(‖y‖ ^ 2 : ℂ))) (eL w)).compContinuousLinearMap fun _ => eL‖ ≤
      ‖iteratedFDeriv ℝ m (fun y : WithLp 2 (Rn n × Rn n) =>
        Complex.exp (-(‖y‖ ^ 2 : ℂ))) (eL w)‖ * ‖eL‖ ^ m := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp
  calc _ ≤ ‖iteratedFDeriv ℝ m _ (eL w)‖ * ‖eL‖ ^ m := hnorm_le
    _ ≤ (C * (1 + ‖eL w‖) ^ m * Real.exp (-(‖eL w‖ ^ 2))) * ‖eL‖ ^ m := by
        gcongr; exact hC (eL w)
    _ ≤ (C * ((2 : ℝ) ^ m * (2 + (m.factorial : ℝ)))) * ‖eL‖ ^ m := by
        have hbd := pow_mul_exp_neg_sq_le m (norm_nonneg (eL w))
        have : C * (1 + ‖eL w‖) ^ m * Real.exp (-(‖eL w‖ ^ 2)) =
            C * ((1 + ‖eL w‖) ^ m * Real.exp (-(‖eL w‖ ^ 2))) := by ring
        rw [this]; gcongr
    _ = ‖eL‖ ^ m * (C * ((2 : ℝ) ^ m * (2 + (m.factorial : ℝ)))) := by ring

end Helpers

/-! ### Partition localization and Grossmann–Royer composition kernels -/

section CompositionKernel

/-- Smooth compactly supported partition piece `a_k(z) = χ(z - k) a(z)`. -/
def locSymbol (n : ℕ) (a : Rn n × Rn n → ℂ) (k : (Fin n → ℤ) × (Fin n → ℤ))
    (z : Rn n × Rn n) : ℂ :=
  (phasePartition n (z - latticePoint k) : ℂ) * a z

theorem locSymbol_eq_zero_of_notMem_cube {n : ℕ} {a : Rn n × Rn n → ℂ}
    {k : (Fin n → ℤ) × (Fin n → ℤ)} {z : Rn n × Rn n}
    (hz : z ∉ phaseCube n (latticePoint k) 1) :
    locSymbol n a k z = 0 := by
  simp only [phaseCube, Set.mem_ofPred_eq, not_forall, not_le] at hz
  obtain ⟨l, hl⟩ := hz
  simp [locSymbol, phasePartition_eq_zero_of_one_le_coord l hl.le]

theorem locSymbol_hasCompactSupport {n : ℕ} (a : Rn n × Rn n → ℂ)
    (k : (Fin n → ℤ) × (Fin n → ℤ)) :
    HasCompactSupport (locSymbol n a k) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_phaseCube n (latticePoint k) 1)
    fun z hz => by
      by_contra hnot
      exact hz (locSymbol_eq_zero_of_notMem_cube hnot)

theorem locSymbol_isBoundedSymbol {n N : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) (k : (Fin n → ℤ) × (Fin n → ℤ)) :
    IsBoundedSymbol n N (locSymbol n a k) := by
  have hχ : IsBoundedSymbol n N (fun z => (phasePartition n (z - latticePoint k) : ℂ)) := by
    have h := (phasePartition_isBoundedSymbol n N).translate (-latticePoint k)
    simpa [sub_eq_add_neg] using h
  exact hχ.mul ha

theorem locSymbol_integrable {n N : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n N a) (k : (Fin n → ℤ) × (Fin n → ℤ)) :
    Integrable (locSymbol n a k) volume :=
  ((locSymbol_isBoundedSymbol ha k).1.continuous).integrable_of_hasCompactSupport
    (locSymbol_hasCompactSupport a k)

/-- Localized Bochner-integral Weyl operator `T_k = Op_1^w(a_k)`. -/
def locWeylOp (n : ℕ) {N : ℕ} (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n N a)
    (k : (Fin n → ℤ) × (Fin n → ℤ)) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  weylOp1 n (locSymbol n a k) (locSymbol_integrable ha k)

/-- Grossmann–Royer composition kernel:
`K_{b,c}(w) = ∫_{ℝ^{2n}} e^{-2 i σ(z, w)} b(z + w) c(z) dz`. -/
def compKernel (n : ℕ) (b c : Rn n × Rn n → ℂ) (w : Rn n × Rn n) : ℂ :=
  ∫ z : Rn n × Rn n, Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) * (b (z + w) * c z)

/-- Exact composition kernel formula for two Bochner-integral Weyl operators:
`Op_1^w(b) Op_1^w(c) ψ = π^{-2n} ∫ K_{b,c}(w) W(2w) ψ dw`. -/
theorem weylOp1_comp_eq_kernel {n : ℕ} {b c : Rn n × Rn n → ℂ}
    (hb_cont : Continuous b) (hc_cont : Continuous c)
    (_hb_cs : HasCompactSupport b) (_hc_cs : HasCompactSupport c)
    (hb : Integrable b volume) (hc : Integrable c volume) (ψ : L2 (Rn n)) :
    (weylOp1 n b hb ∘L weylOp1 n c hc) ψ =
      (((Real.pi⁻¹ ^ (2 * n) : ℝ) : ℂ)) •
        ∫ w : Rn n × Rn n, compKernel n b c w • schrodingerOp ((2 : ℝ) • w) ψ := by
  have hint_c : Integrable (fun z₂ => c z₂ • grossmannRoyer n z₂ ψ) volume :=
    (hc.norm.mul_const ‖ψ‖).mono'
      (hc.aestronglyMeasurable.smul (grossmannRoyer_strongCont n ψ).aestronglyMeasurable)
      (Eventually.of_forall fun z₂ => by rw [norm_smul, grossmannRoyer_norm])
  have hint_prod : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      b p.1 • (c p.2 • (grossmannRoyer n p.1 ∘L grossmannRoyer n p.2) ψ))
      (volume.prod volume) := by
    have hcont_gr : Continuous (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        (grossmannRoyer n p.1 ∘L grossmannRoyer n p.2) ψ) := by
      have heq : (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
          (grossmannRoyer n p.1 ∘L grossmannRoyer n p.2) ψ) =
          fun p => Complex.exp (2 * Complex.I * (sympForm p.1 p.2 : ℂ)) •
            schrodingerOp ((2 : ℝ) • (p.1 - p.2)) ψ := by
        ext p; rw [grossmannRoyer_comp]; rfl
      rw [heq]
      refine (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ?_))).smul
        ((schrodingerOp_strongCont ψ).comp
          (continuous_const_smul (2 : ℝ) |>.comp (continuous_fst.sub continuous_snd)))
      unfold sympForm
      exact ((continuous_fst.comp continuous_fst).inner (continuous_snd.comp continuous_snd)).sub
        ((continuous_snd.comp continuous_fst).inner (continuous_fst.comp continuous_snd))
    refine ((hb.norm.mul_prod hc.norm).mul_const ‖ψ‖).mono'
      ((hb.aestronglyMeasurable.comp_fst).smul
        ((hc.aestronglyMeasurable.comp_snd).smul hcont_gr.aestronglyMeasurable))
      (Eventually.of_forall fun p => by
        rw [norm_smul, norm_smul, ContinuousLinearMap.comp_apply, grossmannRoyer_norm,
          grossmannRoyer_norm, mul_assoc])
  have h1 : (weylOp1 n b hb ∘L weylOp1 n c hc) ψ =
      (((Real.pi⁻¹ ^ (2 * n) : ℝ) : ℂ)) •
        ∫ z₁, ∫ z₂, b z₁ • (c z₂ • (grossmannRoyer n z₁ ∘L grossmannRoyer n z₂) ψ) := by
    change ((Real.pi⁻¹ ^ n : ℝ) : ℂ) • ∫ z₁, b z₁ •
        grossmannRoyer n z₁ (((Real.pi⁻¹ ^ n : ℝ) : ℂ) • ∫ z₂, c z₂ • grossmannRoyer n z₂ ψ) = _
    have hpull : ∀ z₁, b z₁ • grossmannRoyer n z₁
        (((Real.pi⁻¹ ^ n : ℝ) : ℂ) • ∫ z₂, c z₂ • grossmannRoyer n z₂ ψ) =
        ((Real.pi⁻¹ ^ n : ℝ) : ℂ) • ∫ z₂, b z₁ • (c z₂ •
          (grossmannRoyer n z₁ ∘L grossmannRoyer n z₂) ψ) := fun z₁ => by
      rw [map_smul, smul_comm, ← (grossmannRoyer n z₁).integral_comp_comm hint_c,
        ← integral_smul]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun z₂ => ?_)
      dsimp only; rw [map_smul]; rfl
    simp_rw [hpull]
    rw [integral_smul, smul_smul, ← Complex.ofReal_mul, ← pow_add, two_mul]
  rw [h1]
  congr 1
  -- Swap z₁, z₂ and shift z₁ = z₂ + w
  have hshift : ∀ z₂,
      ∫ z₁, b z₁ • (c z₂ • (grossmannRoyer n z₁ ∘L grossmannRoyer n z₂) ψ) =
      ∫ w, (Complex.exp (-2 * Complex.I * (sympForm z₂ w : ℂ)) * (b (z₂ + w) * c z₂)) •
        schrodingerOp ((2 : ℝ) • w) ψ := fun z₂ => by
    have htr := integral_add_left_eq_self (μ := (volume : Measure (Rn n × Rn n)))
      (fun z₁ => b z₁ • (c z₂ • (grossmannRoyer n z₁ ∘L grossmannRoyer n z₂) ψ)) z₂
    rw [← htr]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [grossmannRoyer_comp, smul_apply, add_sub_cancel_left,
      smul_smul, smul_smul]
    congr 1
    have hsf : sympForm (z₂ + w) z₂ = -sympForm z₂ w := by
      rw [sympForm_add_left, sympForm_self, sympForm_skew w z₂]; ring
    rw [hsf, show 2 * Complex.I * ((-sympForm z₂ w : ℝ) : ℂ) =
      -2 * Complex.I * (sympForm z₂ w : ℂ) by push_cast; ring]
    ring
  rw [integral_integral_swap hint_prod]
  simp_rw [hshift]
  have hint_prod2 : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      (Complex.exp (-2 * Complex.I * (sympForm p.1 p.2 : ℂ)) * (b (p.1 + p.2) * c p.1)) •
        schrodingerOp ((2 : ℝ) • p.2) ψ) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        (Complex.exp (-2 * Complex.I * (sympForm p.1 p.2 : ℂ)) * (b (p.1 + p.2) * c p.1)) •
          schrodingerOp ((2 : ℝ) • p.2) ψ) (volume.prod volume) := by
      have hc1 : Continuous (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
          Complex.exp (-2 * Complex.I * (sympForm p.1 p.2 : ℂ)) * (b (p.1 + p.2) * c p.1)) := by
        refine (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp ?_))).mul
          ((hb_cont.comp (continuous_fst.add continuous_snd)).mul (hc_cont.comp continuous_fst))
        unfold sympForm
        exact ((continuous_fst.comp continuous_fst).inner (continuous_snd.comp continuous_snd)).sub
          ((continuous_snd.comp continuous_fst).inner (continuous_fst.comp continuous_snd))
      exact (hc1.smul ((schrodingerOp_strongCont ψ).comp
        ((continuous_const_smul (2 : ℝ)).comp continuous_snd))).aestronglyMeasurable
    have hdom : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        ‖b (p.1 + p.2)‖ * ‖c p.1‖ * ‖ψ‖) (volume.prod volume) := by
      have h1 : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
          ‖c p.1‖ * ‖b (p.1 + p.2)‖) (volume.prod volume) := by
        refine (integrable_prod_iff (by fun_prop)).mpr ⟨?_, ?_⟩
        · exact Eventually.of_forall fun z₂ => (hb.norm.comp_add_left z₂).const_mul ‖c z₂‖
        · simp_rw [norm_mul, norm_norm]
          have hconst : ∀ z₂, ∫ w, ‖c z₂‖ * ‖b (z₂ + w)‖ = ‖c z₂‖ * ∫ u, ‖b u‖ := fun z₂ => by
            rw [integral_const_mul, integral_add_left_eq_self (μ := volume) (fun u => ‖b u‖) z₂]
          simp_rw [hconst]
          exact hc.norm.mul_const _
      exact (h1.mul_const ‖ψ‖).congr (Eventually.of_forall fun p => by ring)
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_exp,
      show (-2 * Complex.I * (sympForm p.1 p.2 : ℂ)).re = 0 by
        rw [show -2 * Complex.I * (sympForm p.1 p.2 : ℂ) =
          ((-2 * sympForm p.1 p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp,
      Real.exp_zero, one_mul, schrodingerOp_norm]
  rw [integral_integral_swap hint_prod2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  exact integral_smul_const _ _

theorem norm_compKernel_le_decay {n N : ℕ} {a : Rn n × Rn n → ℂ}
    (_ha : IsBoundedSymbol n N a) (hN : 0 < N)
    (b_fn c_fn : Rn n × Rn n → ℂ)
    (hb_bd : IsBoundedSymbol n N b_fn) (hc_bd : IsBoundedSymbol n N c_fn)
    (j k : (Fin n → ℤ) × (Fin n → ℤ))
    (hb_supp : ∀ z, z ∉ phaseCube n (latticePoint j) 1 → b_fn z = 0)
    (hc_supp : ∀ z, z ∉ phaseCube n (latticePoint k) 1 → c_fn z = 0) :
    ∀ w : Rn n × Rn n,
      (w ∉ phaseCube n (latticePoint (j - k)) 2 → compKernel n b_fn c_fn w = 0) ∧
      ‖compKernel n b_fn c_fn w‖ ≤
        (2 : ℝ) ^ (2 * n) * (8 : ℝ) ^ N * (N + 1 : ℝ) * (2 : ℝ) ^ N *
          symbolNorm N b_fn * symbolNorm N c_fn *
          (1 + boxNorm (j - k)) ^ (-(N : ℝ)) := by
  have hK_supp : ∀ w, w ∉ phaseCube n (latticePoint (j - k)) 2 → compKernel n b_fn c_fn w = 0 := by
    intro w hw
    unfold compKernel
    have hzero : ∀ z, b_fn (z + w) * c_fn z = 0 := fun z => by
      by_cases hcz : z ∈ phaseCube n (latticePoint k) 1
      · have hnot : z + w ∉ phaseCube n (latticePoint j) 1 := fun hzw => by
          apply hw; intro l
          have h1 := hzw l; have h2 := hcz l
          have hcoord : phaseToSum n (w - latticePoint (j - k)) l =
              phaseToSum n (z + w - latticePoint j) l - phaseToSum n (z - latticePoint k) l := by
            cases l <;> simp [phaseToSum, latticePoint] <;> ring
          rw [hcoord]
          linarith [abs_sub (phaseToSum n (z + w - latticePoint j) l)
            (phaseToSum n (z - latticePoint k) l)]
        rw [hb_supp (z + w) hnot, zero_mul]
      · rw [hc_supp z hcz, mul_zero]
    simp [hzero]
  intro w
  refine ⟨hK_supp w, ?_⟩
  by_cases hw : w ∈ phaseCube n (latticePoint (j - k)) 2
  · set M : ℝ := (N + 1 : ℝ) * (2 : ℝ) ^ N * symbolNorm N b_fn * symbolNorm N c_fn
    have hM_nn : 0 ≤ M := by
      dsimp only [M]; positivity [symbolNorm_nonneg N b_fn, symbolNorm_nonneg N c_fn]
    have hF_bd : IsBoundedSymbol n N (fun z => b_fn (z + w) * c_fn z) :=
      (hb_bd.translate w).mul hc_bd
    have hF_norm : symbolNorm N (fun z => b_fn (z + w) * c_fn z) ≤ M := by
      have h := symbolNorm_mul_le (hb_bd.translate w) hc_bd
      rw [symbolNorm_translate hb_bd w] at h
      exact h
    have hF_supp : ∀ z, z ∉ phaseCube n (latticePoint k) 1 → b_fn (z + w) * c_fn z = 0 :=
      fun z hz => by rw [hc_supp z hz, mul_zero]
    have hF_cs : HasCompactSupport (fun z => b_fn (z + w) * c_fn z) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_phaseCube n (latticePoint k) 1)
        fun z hz => by by_contra hnot; exact hz (hF_supp z hnot)
    by_cases hbig : boxNorm (j - k) < 3
    · -- Direct volume bound when boxNorm (j - k) < 3: 1 + boxNorm < 4 ≤ 8
      have hint : Integrable (fun z => ‖b_fn (z + w) * c_fn z‖) volume :=
        hF_bd.1.continuous.norm.integrable_of_hasCompactSupport hF_cs.norm
      have h0_le : ∀ z, ‖b_fn (z + w) * c_fn z‖ ≤ M := fun z => by
        have h1 : ‖b_fn (z + w) * c_fn z‖ =
            ‖iteratedFDeriv ℝ 0 (fun u => b_fn (u + w) * c_fn u) z‖ := by
          rw [norm_iteratedFDeriv_zero]
        rw [h1]
        have h2 := norm_iteratedFDeriv_le_symbolOrderNorm hF_bd (Nat.zero_le N) z
        have h3 : symbolOrderNorm 0 (fun u => b_fn (u + w) * c_fn u) ≤
            symbolNorm N (fun u => b_fn (u + w) * c_fn u) :=
          Finset.single_le_sum (fun m _ => symbolOrderNorm_nonneg m _)
            (Finset.mem_range.mpr (by omega))
        linarith
      have hvol := integral_le_volume_phaseCube (n := n) (c := latticePoint k) (R := 1)
        zero_le_one hM_nn (fun z hz => by simp [hF_supp z hz]) h0_le hint
      have hK_le : ‖compKernel n b_fn c_fn w‖ ≤ (2 : ℝ) ^ (2 * n) * M := by
        calc ‖compKernel n b_fn c_fn w‖
            ≤ ∫ z, ‖Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) *
                (b_fn (z + w) * c_fn z)‖ := norm_integral_le_integral_norm _
          _ = ∫ z, ‖b_fn (z + w) * c_fn z‖ := by
              congr 1 with z; rw [norm_mul, Complex.norm_exp,
                show (-2 * Complex.I * (sympForm z w : ℂ)).re = 0 by
                  rw [show -2 * Complex.I * (sympForm z w : ℂ) =
                    ((-2 * sympForm z w : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp,
                Real.exp_zero, one_mul]
          _ ≤ (2 * 1) ^ (2 * n) * M := hvol
          _ = (2 : ℝ) ^ (2 * n) * M := by norm_num
      have hpow_ge : 1 ≤ (8 : ℝ) ^ N * (1 + boxNorm (j - k)) ^ (-(N : ℝ)) := by
        have h1 : (1 + boxNorm (j - k)) ^ N ≤ (8 : ℝ) ^ N :=
          pow_le_pow_left₀ (by linarith [boxNorm_nonneg (j - k)]) (by linarith) N
        rw [Real.rpow_neg (by linarith [boxNorm_nonneg (j - k)]), Real.rpow_natCast]
        have hpos : 0 < (1 + boxNorm (j - k)) ^ N := by positivity [boxNorm_nonneg (j - k)]
        calc (1 : ℝ) = (1 + boxNorm (j - k)) ^ N * ((1 + boxNorm (j - k)) ^ N)⁻¹ :=
              (mul_inv_cancel₀ hpos.ne').symm
          _ ≤ (8 : ℝ) ^ N * ((1 + boxNorm (j - k)) ^ N)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
      calc ‖compKernel n b_fn c_fn w‖
          ≤ (2 : ℝ) ^ (2 * n) * M := hK_le
        _ ≤ (2 : ℝ) ^ (2 * n) * M * ((8 : ℝ) ^ N * (1 + boxNorm (j - k)) ^ (-(N : ℝ))) :=
            le_mul_of_one_le_right (by positivity) hpow_ge
        _ = (2 : ℝ) ^ (2 * n) * (8 : ℝ) ^ N * (N + 1 : ℝ) * (2 : ℝ) ^ N *
              symbolNorm N b_fn * symbolNorm N c_fn *
              (1 + boxNorm (j - k)) ^ (-(N : ℝ)) := by dsimp only [M]; ring
    · -- Integration by parts along the coordinate achieving boxNorm (j - k) ≥ 3
      push Not at hbig
      have hne_sum : (Finset.univ : Finset (Fin n ⊕ Fin n)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : boxNorm (j - k) = 0 := by
          unfold boxNorm; simp [hempty]
        linarith
      obtain ⟨l, _, hl_max⟩ := Finset.exists_mem_eq_sup' hne_sum
        (fun l => (Sum.elim (j - k).1 (j - k).2 l).natAbs)
      have hbox_eq : boxNorm (j - k) = ((Sum.elim (j - k).1 (j - k).2 l).natAbs : ℝ) := by
        unfold boxNorm
        have hsup : Finset.univ.sup (fun i => (Sum.elim (j - k).1 (j - k).2 i).natAbs) =
            (Sum.elim (j - k).1 (j - k).2 l).natAbs := by
          rw [← Finset.sup'_eq_sup hne_sum]; exact hl_max
        exact congrArg (fun m : ℕ => (m : ℝ)) hsup
      have hlat_abs : |phaseToSum n (latticePoint (j - k)) l| = boxNorm (j - k) := by
        rw [hbox_eq]
        cases l with
        | inl r =>
            change |(((j - k).1 r : ℤ) : ℝ)| = (((j - k).1 r).natAbs : ℝ)
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        | inr r =>
            change |(((j - k).2 r : ℤ) : ℝ)| = (((j - k).2 r).natAbs : ℝ)
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hw_lb : (1 + boxNorm (j - k)) / 4 ≤ |sympForm (phaseBasis n (swapBasis l)) w| := by
        rw [abs_sympForm_swapBasis]
        have hdiff := hw l
        have htri : |phaseToSum n (latticePoint (j - k)) l| - |phaseToSum n w l| ≤
            |phaseToSum n (w - latticePoint (j - k)) l| := by
          have heq : phaseToSum n (w - latticePoint (j - k)) l =
              phaseToSum n w l - phaseToSum n (latticePoint (j - k)) l := by
            cases l <;> simp [phaseToSum]
          have := abs_sub_abs_le_abs_sub (phaseToSum n (latticePoint (j - k)) l)
            (phaseToSum n w l)
          rw [abs_sub_comm, ← heq] at this
          exact this
        linarith
      have hω_pos : 0 < 2 * |sympForm (phaseBasis n (swapBasis l)) w| := by
        linarith [boxNorm_nonneg (j - k)]
      have hω_ne : sympForm (phaseBasis n (swapBasis l)) w ≠ 0 := fun h0 => by
        rw [h0, abs_zero, mul_zero] at hω_pos; exact lt_irrefl _ hω_pos
      have hibp := integral_exp_symp_mul_eq_iterDirDeriv n (swapBasis l) hω_ne hF_bd.1 hF_cs
      have hderiv_le : ∀ z, ‖iterDirDeriv (phaseBasis n (swapBasis l)) N
          (fun u => b_fn (u + w) * c_fn u) z‖ ≤ M := fun z => by
        have h1 := norm_iterDirDeriv_le (phaseBasis n (swapBasis l)) hF_bd.1 le_rfl z
        rw [norm_phaseBasis, one_pow, mul_one] at h1
        have h2 := norm_iteratedFDeriv_le_symbolOrderNorm hF_bd le_rfl z
        have h3 : symbolOrderNorm N (fun u => b_fn (u + w) * c_fn u) ≤
            symbolNorm N (fun u => b_fn (u + w) * c_fn u) :=
          Finset.single_le_sum (fun m _ => symbolOrderNorm_nonneg m _)
            (Finset.mem_range.mpr (Nat.lt_succ_self N))
        linarith
      have hderiv_supp : ∀ z, z ∉ phaseCube n (latticePoint k) 1 →
          iterDirDeriv (phaseBasis n (swapBasis l)) N
            (fun u => b_fn (u + w) * c_fn u) z = 0 := fun z hz => by
        have hnot : z ∉ tsupport (fun u => b_fn (u + w) * c_fn u) := fun hmem =>
          hz (closure_minimal (fun u hu => by by_contra hn; exact hu (hF_supp u hn))
            (isCompact_phaseCube n (latticePoint k) 1).isClosed hmem)
        have heq_zero : (fun u => b_fn (u + w) * c_fn u) =ᶠ[𝓝 z] (0 : Rn n × Rn n → ℂ) :=
          notMem_tsupport_iff_eventuallyEq.mp hnot
        have hzero_all : ∀ m, iterDirDeriv (phaseBasis n (swapBasis l)) m
            (fun u => b_fn (u + w) * c_fn u) =ᶠ[𝓝 z] (0 : Rn n × Rn n → ℂ) := fun m => by
          induction m with
          | zero => exact heq_zero
          | succ m ihm =>
              have hfe : fderiv ℝ (iterDirDeriv (phaseBasis n (swapBasis l)) m
                  (fun u => b_fn (u + w) * c_fn u)) =ᶠ[𝓝 z]
                  fderiv ℝ (0 : Rn n × Rn n → ℂ) := ihm.fderiv
              filter_upwards [hfe] with y hy
              rw [iterDirDeriv_succ, hy, fderiv_zero]; simp
        exact (hzero_all N).eq_of_nhds
      have hderiv_int : Integrable (fun z =>
          ‖iterDirDeriv (phaseBasis n (swapBasis l)) N
            (fun u => b_fn (u + w) * c_fn u) z‖) volume := by
        have hcont : Continuous (fun z => ‖iterDirDeriv (phaseBasis n (swapBasis l)) N
            (fun u => b_fn (u + w) * c_fn u) z‖) :=
          (contDiff_iterDirDeriv (phaseBasis n (swapBasis l)) hF_bd.1 le_rfl).continuous.norm
        exact hcont.integrable_of_hasCompactSupport
          (hasCompactSupport_iterDirDeriv (phaseBasis n (swapBasis l)) hF_cs N).norm
      have hvol := integral_le_volume_phaseCube (n := n) (c := latticePoint k) (R := 1)
        zero_le_one hM_nn (fun z hz => by simp [hderiv_supp z hz]) hderiv_le hderiv_int
      have hfac_le : (2 * |sympForm (phaseBasis n (swapBasis l)) w|)⁻¹ ^ N ≤
          (8 : ℝ) ^ N * (1 + boxNorm (j - k)) ^ (-(N : ℝ)) := by
        have hinv : (2 * |sympForm (phaseBasis n (swapBasis l)) w|)⁻¹ ≤
            8 * (1 + boxNorm (j - k))⁻¹ := by
          have h1 : (1 + boxNorm (j - k)) / 2 ≤ 2 * |sympForm (phaseBasis n (swapBasis l)) w| := by
            linarith
          have hp : 0 < (1 + boxNorm (j - k)) / 2 := by positivity [boxNorm_nonneg (j - k)]
          calc (2 * |sympForm (phaseBasis n (swapBasis l)) w|)⁻¹
              ≤ ((1 + boxNorm (j - k)) / 2)⁻¹ := inv_anti₀ hp h1
            _ = 2 * (1 + boxNorm (j - k))⁻¹ := by field_simp
            _ ≤ 8 * (1 + boxNorm (j - k))⁻¹ := by
                nlinarith [inv_nonneg.mpr (by linarith [boxNorm_nonneg (j - k)] :
                  0 ≤ 1 + boxNorm (j - k))]
        calc (2 * |sympForm (phaseBasis n (swapBasis l)) w|)⁻¹ ^ N
            ≤ (8 * (1 + boxNorm (j - k))⁻¹) ^ N :=
              pow_le_pow_left₀ (by positivity) hinv N
          _ = (8 : ℝ) ^ N * (1 + boxNorm (j - k)) ^ (-(N : ℝ)) := by
              rw [mul_pow, inv_pow, Real.rpow_neg (by linarith [boxNorm_nonneg (j - k)]),
                Real.rpow_natCast]
      calc ‖compKernel n b_fn c_fn w‖
          = ‖((2 * Complex.I * (sympForm (phaseBasis n (swapBasis l)) w : ℂ))⁻¹) ^ N *
              ∫ z, Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) *
                iterDirDeriv (phaseBasis n (swapBasis l)) N
                  (fun u => b_fn (u + w) * c_fn u) z‖ := by
            rw [← hibp]; rfl
        _ = (2 * |sympForm (phaseBasis n (swapBasis l)) w|)⁻¹ ^ N *
              ‖∫ z, Complex.exp (-2 * Complex.I * (sympForm z w : ℂ)) *
                iterDirDeriv (phaseBasis n (swapBasis l)) N
                  (fun u => b_fn (u + w) * c_fn u) z‖ := by
            rw [norm_mul, norm_pow, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
              Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (2 * |sympForm (phaseBasis n (swapBasis l)) w|)⁻¹ ^ N *
              ∫ z, ‖iterDirDeriv (phaseBasis n (swapBasis l)) N
                (fun u => b_fn (u + w) * c_fn u) z‖ := by
            gcongr
            calc ‖∫ z, _‖ ≤ ∫ z, ‖_‖ := norm_integral_le_integral_norm _
              _ = _ := by
                  congr 1 with z; rw [norm_mul, Complex.norm_exp,
                    show (-2 * Complex.I * (sympForm z w : ℂ)).re = 0 by
                      rw [show -2 * Complex.I * (sympForm z w : ℂ) =
                        ((-2 * sympForm z w : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp,
                    Real.exp_zero, one_mul]
        _ ≤ ((8 : ℝ) ^ N * (1 + boxNorm (j - k)) ^ (-(N : ℝ))) * ((2 : ℝ) ^ (2 * n) * M) :=
            mul_le_mul hfac_le (by simpa using hvol) (integral_nonneg fun _ => norm_nonneg _)
              (by positivity)
        _ = (2 : ℝ) ^ (2 * n) * (8 : ℝ) ^ N * (N + 1 : ℝ) * (2 : ℝ) ^ N *
              symbolNorm N b_fn * symbolNorm N c_fn *
              (1 + boxNorm (j - k)) ^ (-(N : ℝ)) := by dsimp only [M]; ring
  · rw [hK_supp w hw, norm_zero]
    positivity [symbolNorm_nonneg N b_fn, symbolNorm_nonneg N c_fn, boxNorm_nonneg (j - k)]

/-- Explicit universal Calderón–Vaillancourt constant depending only on the dimension `n`. -/
def cvOrder (n : ℕ) : ℕ := 4 * n + 2

/-- Off-diagonal kernel constant for `cvOrder n`. -/
def cvKernelConst (n : ℕ) : ℝ :=
  Real.pi⁻¹ ^ (2 * n) * (4 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * n) *
    (8 : ℝ) ^ (cvOrder n) * (cvOrder n + 1 : ℝ) * (2 : ℝ) ^ (cvOrder n) *
    (symbolNorm (cvOrder n) (fun z => (phasePartition n z : ℂ))) ^ 2 *
    ((cvOrder n + 1 : ℝ) * (2 : ℝ) ^ (cvOrder n)) ^ 2

/-- Explicit universal Calderón–Vaillancourt constant `C_{CV}(n)`. -/
def cvConst (n : ℕ) : ℝ :=
  Real.sqrt (cvKernelConst n) *
    ∑' k : (Fin n → ℤ) × (Fin n → ℤ), (1 + boxNorm k) ^ (-(2 * n + 1 : ℝ))

theorem cvConst_nonneg (n : ℕ) : 0 ≤ cvConst n := by
  unfold cvConst
  exact mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun k => Real.rpow_nonneg
    (by linarith [boxNorm_nonneg k]) _)

theorem norm_weylOp1_comp_le_kernel_const {n : ℕ}
    {a : Rn n × Rn n → ℂ} (ha : IsBoundedSymbol n (cvOrder n) a)
    (b_fn c_fn : Rn n × Rn n → ℂ)
    (hb_bd : IsBoundedSymbol n (cvOrder n) b_fn)
    (hc_bd : IsBoundedSymbol n (cvOrder n) c_fn)
    (hb_le : symbolNorm (cvOrder n) b_fn ≤
      (cvOrder n + 1 : ℝ) * (2 : ℝ) ^ (cvOrder n) *
        symbolNorm (cvOrder n) (fun z => (phasePartition n z : ℂ)) * symbolNorm (cvOrder n) a)
    (hc_le : symbolNorm (cvOrder n) c_fn ≤
      (cvOrder n + 1 : ℝ) * (2 : ℝ) ^ (cvOrder n) *
        symbolNorm (cvOrder n) (fun z => (phasePartition n z : ℂ)) * symbolNorm (cvOrder n) a)
    (j k : (Fin n → ℤ) × (Fin n → ℤ))
    (hb_supp : ∀ z, z ∉ phaseCube n (latticePoint j) 1 → b_fn z = 0)
    (hc_supp : ∀ z, z ∉ phaseCube n (latticePoint k) 1 → c_fn z = 0) :
    let hb_cs := HasCompactSupport.of_support_subset_isCompact
      (isCompact_phaseCube n (latticePoint j) 1)
      fun z hz => by by_contra hn; exact hz (hb_supp z hn)
    let hc_cs := HasCompactSupport.of_support_subset_isCompact
      (isCompact_phaseCube n (latticePoint k) 1)
      fun z hz => by by_contra hn; exact hz (hc_supp z hn)
    ‖weylOp1 n b_fn (hb_bd.1.continuous.integrable_of_hasCompactSupport hb_cs) ∘L
      weylOp1 n c_fn (hc_bd.1.continuous.integrable_of_hasCompactSupport hc_cs)‖ ≤
      cvKernelConst n * (symbolNorm (cvOrder n) a) ^ 2 *
        (1 + boxNorm (j - k)) ^ (-(cvOrder n : ℝ)) := by
  intro hb_cs hc_cs
  set N := cvOrder n
  have hN_pos : 0 < N := by dsimp only [N, cvOrder]; omega
  set hb : Integrable b_fn volume :=
    hb_bd.1.continuous.integrable_of_hasCompactSupport (μ := volume) hb_cs
  set hc : Integrable c_fn volume :=
    hc_bd.1.continuous.integrable_of_hasCompactSupport (μ := volume) hc_cs
  have hdec := norm_compKernel_le_decay ha hN_pos b_fn c_fn hb_bd hc_bd j k hb_supp hc_supp
  set B : ℝ := (2 : ℝ) ^ (2 * n) * (8 : ℝ) ^ N * (N + 1 : ℝ) * (2 : ℝ) ^ N *
    symbolNorm N b_fn * symbolNorm N c_fn * (1 + boxNorm (j - k)) ^ (-(N : ℝ))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    positivity [symbolNorm_nonneg N b_fn, symbolNorm_nonneg N c_fn, boxNorm_nonneg (j - k)]
  have hK_cont : Continuous (compKernel n b_fn c_fn) := by
    have hb_bd0 : ∀ z, ‖b_fn z‖ ≤ symbolNorm N b_fn := fun z =>
      (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := b_fn) (x := z)).symm ▸
        (norm_iteratedFDeriv_le_symbolOrderNorm hb_bd (Nat.zero_le N) z).trans
          (Finset.single_le_sum (fun m _ => symbolOrderNorm_nonneg m _)
            (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
    refine continuous_of_dominated
      (bound := fun z => symbolNorm N b_fn * ‖c_fn z‖)
      (fun w => ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (sympForm_continuous_left n w)))).mul
        ((hb_bd.1.continuous.comp (continuous_id.add continuous_const)).mul
          hc_bd.1.continuous)).aestronglyMeasurable)
      (fun w => Eventually.of_forall fun z => by
        rw [norm_mul, norm_mul, Complex.norm_exp,
          show (-2 * Complex.I * (sympForm z w : ℂ)).re = 0 by
            rw [show -2 * Complex.I * (sympForm z w : ℂ) =
              ((-2 * sympForm z w : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp,
          Real.exp_zero, one_mul]
        exact mul_le_mul_of_nonneg_right (hb_bd0 (z + w)) (norm_nonneg _))
      (hc.norm.const_mul _)
      (Eventually.of_forall fun z =>
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (by
            unfold sympForm
            exact (continuous_const.inner continuous_snd).sub
              (continuous_const.inner continuous_fst))))).mul
        ((hb_bd.1.continuous.comp (continuous_const.add continuous_id)).mul continuous_const))
  have hK_cs : HasCompactSupport (compKernel n b_fn c_fn) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_phaseCube n (latticePoint (j - k)) 2)
      fun w hw => by by_contra hn; exact hw ((hdec w).1 hn)
  have hK_int : Integrable (fun w => ‖compKernel n b_fn c_fn w‖) volume :=
    hK_cont.norm.integrable_of_hasCompactSupport hK_cs.norm
  have hvol := integral_le_volume_phaseCube (n := n) (c := latticePoint (j - k)) (R := 2)
    (by norm_num) hB_nn (fun w hw => by simp [(hdec w).1 hw]) (fun w => (hdec w).2) hK_int
  refine opNorm_le_bound _ (by
    dsimp only [cvKernelConst]
    positivity [symbolNorm_nonneg N (fun z => (phasePartition n z : ℂ)),
      symbolNorm_nonneg N a, boxNorm_nonneg (j - k)]) fun ψ => ?_
  rw [weylOp1_comp_eq_kernel hb_bd.1.continuous hc_bd.1.continuous hb_cs hc_cs hb hc ψ,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc Real.pi⁻¹ ^ (2 * n) * ‖∫ w, compKernel n b_fn c_fn w • schrodingerOp ((2 : ℝ) • w) ψ‖
      ≤ Real.pi⁻¹ ^ (2 * n) * ∫ w, ‖compKernel n b_fn c_fn w • schrodingerOp ((2 : ℝ) • w) ψ‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = Real.pi⁻¹ ^ (2 * n) * (∫ w, ‖compKernel n b_fn c_fn w‖) * ‖ψ‖ := by
        simp_rw [norm_smul, schrodingerOp_norm, integral_mul_const]; ring
    _ ≤ Real.pi⁻¹ ^ (2 * n) * ((4 : ℝ) ^ (2 * n) * B) * ‖ψ‖ := by
        have : (2 * 2 : ℝ) = 4 := by norm_num
        rw [this] at hvol
        gcongr
    _ ≤ cvKernelConst n * (symbolNorm N a) ^ 2 *
          (1 + boxNorm (j - k)) ^ (-(N : ℝ)) * ‖ψ‖ := by
        have hprod := mul_le_mul hb_le hc_le (symbolNorm_nonneg N c_fn)
          (by positivity [symbolNorm_nonneg N (fun z => (phasePartition n z : ℂ)),
            symbolNorm_nonneg N a])
        have hfac_nn : 0 ≤ Real.pi⁻¹ ^ (2 * n) * (4 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * n) *
            (8 : ℝ) ^ N * (N + 1 : ℝ) * (2 : ℝ) ^ N *
            (1 + boxNorm (j - k)) ^ (-(N : ℝ)) * ‖ψ‖ := by
          positivity [boxNorm_nonneg (j - k)]
        calc Real.pi⁻¹ ^ (2 * n) * ((4 : ℝ) ^ (2 * n) * B) * ‖ψ‖
            = (Real.pi⁻¹ ^ (2 * n) * (4 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * n) *
                (8 : ℝ) ^ N * (N + 1 : ℝ) * (2 : ℝ) ^ N *
                (1 + boxNorm (j - k)) ^ (-(N : ℝ)) * ‖ψ‖) *
              (symbolNorm N b_fn * symbolNorm N c_fn) := by dsimp only [B]; ring
          _ ≤ (Real.pi⁻¹ ^ (2 * n) * (4 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * n) *
                (8 : ℝ) ^ N * (N + 1 : ℝ) * (2 : ℝ) ^ N *
                (1 + boxNorm (j - k)) ^ (-(N : ℝ)) * ‖ψ‖) *
              (((N + 1 : ℝ) * (2 : ℝ) ^ N * symbolNorm N (fun z => (phasePartition n z : ℂ)) *
                  symbolNorm N a) *
               ((N + 1 : ℝ) * (2 : ℝ) ^ N * symbolNorm N (fun z => (phasePartition n z : ℂ)) *
                  symbolNorm N a)) := mul_le_mul_of_nonneg_left hprod hfac_nn
          _ = cvKernelConst n * (symbolNorm N a) ^ 2 *
                (1 + boxNorm (j - k)) ^ (-(N : ℝ)) * ‖ψ‖ := by
              dsimp only [cvKernelConst]; ring

theorem norm_locWeylOp_adjoint_comp_le {n : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n (cvOrder n) a) (j k : (Fin n → ℤ) × (Fin n → ℤ)) :
    ‖(locWeylOp n a ha j).adjoint ∘L locWeylOp n a ha k‖ ≤
      cvKernelConst n * (symbolNorm (cvOrder n) a) ^ 2 *
        (1 + boxNorm (j - k)) ^ (-(cvOrder n : ℝ)) := by
  have hχ : ∀ m, symbolNorm (cvOrder n)
      (fun z => (phasePartition n (z - latticePoint m) : ℂ)) =
      symbolNorm (cvOrder n) (fun z => (phasePartition n z : ℂ)) := fun m => by
    simpa [sub_eq_add_neg] using
      symbolNorm_translate (phasePartition_isBoundedSymbol n (cvOrder n)) (-latticePoint m)
  have hloc_le : ∀ m, symbolNorm (cvOrder n) (locSymbol n a m) ≤
      (cvOrder n + 1 : ℝ) * (2 : ℝ) ^ (cvOrder n) *
        symbolNorm (cvOrder n) (fun z => (phasePartition n z : ℂ)) * symbolNorm (cvOrder n) a :=
    fun m => by
      have hχm : IsBoundedSymbol n (cvOrder n)
          (fun z => (phasePartition n (z - latticePoint m) : ℂ)) := by
        simpa [sub_eq_add_neg] using
          (phasePartition_isBoundedSymbol n (cvOrder n)).translate (-latticePoint m)
      have h := symbolNorm_mul_le hχm ha
      rw [hχ m] at h; exact h
  have hadj : (locWeylOp n a ha j).adjoint =
      weylOp1 n (star ∘ locSymbol n a j) (integrable_star_cv (locSymbol_integrable ha j)) :=
    weylOp1_adjoint n _ _
  rw [hadj]
  have hbd := norm_weylOp1_comp_le_kernel_const ha
    (star ∘ locSymbol n a j) (locSymbol n a k)
    (locSymbol_isBoundedSymbol ha j).star_comp (locSymbol_isBoundedSymbol ha k)
    ((symbolNorm_star_comp_le (locSymbol_isBoundedSymbol ha j)).trans (hloc_le j))
    (hloc_le k) j k
    (fun z hz => by simp [locSymbol_eq_zero_of_notMem_cube hz])
    (fun z hz => locSymbol_eq_zero_of_notMem_cube hz)
  exact hbd

theorem norm_locWeylOp_comp_adjoint_le {n : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n (cvOrder n) a) (j k : (Fin n → ℤ) × (Fin n → ℤ)) :
    ‖locWeylOp n a ha j ∘L (locWeylOp n a ha k).adjoint‖ ≤
      cvKernelConst n * (symbolNorm (cvOrder n) a) ^ 2 *
        (1 + boxNorm (j - k)) ^ (-(cvOrder n : ℝ)) := by
  have hχ : ∀ m, symbolNorm (cvOrder n)
      (fun z => (phasePartition n (z - latticePoint m) : ℂ)) =
      symbolNorm (cvOrder n) (fun z => (phasePartition n z : ℂ)) := fun m => by
    simpa [sub_eq_add_neg] using
      symbolNorm_translate (phasePartition_isBoundedSymbol n (cvOrder n)) (-latticePoint m)
  have hloc_le : ∀ m, symbolNorm (cvOrder n) (locSymbol n a m) ≤
      (cvOrder n + 1 : ℝ) * (2 : ℝ) ^ (cvOrder n) *
        symbolNorm (cvOrder n) (fun z => (phasePartition n z : ℂ)) * symbolNorm (cvOrder n) a :=
    fun m => by
      have hχm : IsBoundedSymbol n (cvOrder n)
          (fun z => (phasePartition n (z - latticePoint m) : ℂ)) := by
        simpa [sub_eq_add_neg] using
          (phasePartition_isBoundedSymbol n (cvOrder n)).translate (-latticePoint m)
      have h := symbolNorm_mul_le hχm ha
      rw [hχ m] at h; exact h
  have hadj : (locWeylOp n a ha k).adjoint =
      weylOp1 n (star ∘ locSymbol n a k) (integrable_star_cv (locSymbol_integrable ha k)) :=
    weylOp1_adjoint n _ _
  rw [hadj]
  have hbd := norm_weylOp1_comp_le_kernel_const ha
    (locSymbol n a j) (star ∘ locSymbol n a k)
    (locSymbol_isBoundedSymbol ha j) (locSymbol_isBoundedSymbol ha k).star_comp
    (hloc_le j)
    ((symbolNorm_star_comp_le (locSymbol_isBoundedSymbol ha k)).trans (hloc_le k)) j k
    (fun z hz => locSymbol_eq_zero_of_notMem_cube hz)
    (fun z hz => by simp [locSymbol_eq_zero_of_notMem_cube hz])
  exact hbd

/-- Uniform Cotlar–Stein bound on every finite partial sum of localized Weyl operators. -/
theorem norm_sum_locWeylOp_le {n : ℕ} {a : Rn n × Rn n → ℂ}
    (ha : IsBoundedSymbol n (cvOrder n) a) (F : Finset ((Fin n → ℤ) × (Fin n → ℤ))) :
    ‖∑ k ∈ F, locWeylOp n a ha k‖ ≤ cvConst n * symbolNorm (cvOrder n) a := by
  have hs := summable_inv_one_add_boxNorm n
  have hM_nn : 0 ≤ cvConst n * symbolNorm (cvOrder n) a :=
    mul_nonneg (cvConst_nonneg n) (symbolNorm_nonneg _ _)
  have hrow : ∀ (f : (Fin n → ℤ) × (Fin n → ℤ) → ℝ),
      (∀ k, f k ≤ cvKernelConst n * (symbolNorm (cvOrder n) a) ^ 2 *
        (1 + boxNorm k) ^ (-(cvOrder n : ℝ))) →
      ∀ j, ∑ k ∈ F, Real.sqrt (f (j - k)) ≤ cvConst n * symbolNorm (cvOrder n) a := by
    intro f hf j
    calc ∑ k ∈ F, Real.sqrt (f (j - k))
        ≤ ∑ k ∈ F, Real.sqrt (cvKernelConst n) * symbolNorm (cvOrder n) a *
            (1 + boxNorm (j - k)) ^ (-(2 * n + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := Real.sqrt_le_sqrt (hf (j - k))
          refine h1.trans_eq ?_
          rw [Real.sqrt_mul (by
              dsimp only [cvKernelConst]
              positivity [symbolNorm_nonneg (cvOrder n) (fun z => (phasePartition n z : ℂ)),
                symbolNorm_nonneg (cvOrder n) a]),
            Real.sqrt_mul (by
              dsimp only [cvKernelConst]
              positivity [symbolNorm_nonneg (cvOrder n) (fun z => (phasePartition n z : ℂ))]),
            Real.sqrt_sq (symbolNorm_nonneg _ _),
            show (1 + boxNorm (j - k)) ^ (-(cvOrder n : ℝ)) =
              ((1 + boxNorm (j - k)) ^ (-(2 * n + 1 : ℝ))) ^ 2 by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [boxNorm_nonneg (j - k)])]
                congr 1; dsimp only [cvOrder]; push_cast; ring,
            Real.sqrt_sq (Real.rpow_nonneg (by linarith [boxNorm_nonneg (j - k)]) _)]
      _ = Real.sqrt (cvKernelConst n) * symbolNorm (cvOrder n) a *
            ∑ k ∈ F, (1 + boxNorm (j - k)) ^ (-(2 * n + 1 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.sqrt (cvKernelConst n) * symbolNorm (cvOrder n) a *
            ∑' k : (Fin n → ℤ) × (Fin n → ℤ), (1 + boxNorm k) ^ (-(2 * n + 1 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (Real.sqrt_nonneg _) (symbolNorm_nonneg _ _))
          have hsum_eq : ∑ k ∈ F, (1 + boxNorm (j - k)) ^ (-(2 * n + 1 : ℝ)) =
              ∑ m ∈ F.image (fun k => j - k), (1 + boxNorm m) ^ (-(2 * n + 1 : ℝ)) := by
            rw [Finset.sum_image (fun k₁ _ k₂ _ h => sub_right_injective h)]
          rw [hsum_eq]
          exact hs.sum_le_tsum _ fun m _ => Real.rpow_nonneg (by linarith [boxNorm_nonneg m]) _
      _ = cvConst n * symbolNorm (cvOrder n) a := by unfold cvConst; ring
  have h1 : ∀ j ∈ F, ∑ k ∈ F, Real.sqrt ‖(locWeylOp n a ha j).adjoint ∘L locWeylOp n a ha k‖ ≤
      cvConst n * symbolNorm (cvOrder n) a := fun j _ =>
    (Finset.sum_le_sum fun k _ => Real.sqrt_le_sqrt (norm_locWeylOp_adjoint_comp_le ha j k)).trans
      (hrow _ (fun _ => le_rfl) j)
  have h2 : ∀ j ∈ F, ∑ k ∈ F, Real.sqrt ‖locWeylOp n a ha j ∘L (locWeylOp n a ha k).adjoint‖ ≤
      cvConst n * symbolNorm (cvOrder n) a := fun j _ =>
    (Finset.sum_le_sum fun k _ => Real.sqrt_le_sqrt (norm_locWeylOp_comp_adjoint_le ha j k)).trans
      (hrow _ (fun _ => le_rfl) j)
  exact cotlar_stein_finset (locWeylOp n a ha) F hM_nn h1 h2

end CompositionKernel

end BotgeQuantum2Lean.Semiclassical
