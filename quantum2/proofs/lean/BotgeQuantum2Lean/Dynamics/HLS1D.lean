/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Symmetric 1D Hardy–Littlewood–Sobolev Inequality

Establishes the real Hölder conjugate helper `conjExpR` and the symmetric 1D
Hardy–Littlewood–Sobolev inequality (`hls_1d_symmetric`) for `0 < α < 1`,
`q = 2 / α > 2`, and `q' = conjExpR q`, via elementary dyadic level-set bucketing,
`ℓ^{q'} ↪ ℓ²`, diagonal Cauchy–Schwarz, and Monotone Convergence.
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal BigOperators
open MeasureTheory Filter Real

namespace BotgeQuantum2Lean.Dynamics

/-! ### Hölder conjugate exponent helpers -/

/-- Hölder conjugate exponent `p' = p / (p - 1)` as a real number. -/
def conjExpR (p : ℝ) : ℝ := p / (p - 1)

lemma conjExpR_pos {p : ℝ} (hp : 1 < p) : 0 < conjExpR p :=
  div_pos (by linarith) (by linarith)

lemma one_lt_conjExpR {p : ℝ} (hp : 1 < p) : 1 < conjExpR p := by
  unfold conjExpR; rw [one_lt_div (by linarith)]; linarith

lemma conjExpR_le_two {p : ℝ} (hp : 2 ≤ p) : conjExpR p ≤ 2 := by
  unfold conjExpR; rw [div_le_iff₀ (by linarith)]; linarith

lemma conjExpR_lt_two {p : ℝ} (hp : 2 < p) : conjExpR p < 2 := by
  unfold conjExpR; rw [div_lt_iff₀ (by linarith)]; linarith

lemma inv_add_inv_conjExpR {p : ℝ} (hp : 1 < p) : 1 / p + 1 / conjExpR p = 1 := by
  unfold conjExpR
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]; ring

section HLS1D

/-- Local Hardy–Littlewood–Sobolev kernel bound on a finite-measure set `A ⊆ ℝ`:
`∫_A |t - s|^{-α} ds ≤ (2 / (1 - α) + 2^α) |A|^{1 - α}` for `0 < α < 1`. -/
private lemma hls_1d_set_integral_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {A : Set ℝ} (hA : MeasurableSet A) (hAfin : volume A < ∞) (t : ℝ) :
    ∫⁻ s in A, ENNReal.ofReal (|t - s| ^ (-α)) ≤
      ENNReal.ofReal (2 / (1 - α) + (2 : ℝ) ^ α) * (volume A) ^ (1 - α) := by
  by_cases h0 : volume A = 0
  · rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]; exact zero_le
  set a : ℝ := (volume A).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos h0 hAfin.ne
  set R : ℝ := a / 2
  have hR_pos : 0 < R := half_pos ha_pos
  have hsplit : A = (A ∩ Metric.closedBall t R) ∪ (A \ Metric.closedBall t R) := by
    ext s; by_cases hs : s ∈ Metric.closedBall t R <;> simp
  have h1 : ∫⁻ s in A ∩ Metric.closedBall t R, ENNReal.ofReal (|t - s| ^ (-α)) ≤
      ENNReal.ofReal (2 / (1 - α) * a ^ (1 - α)) := by
    calc _ ≤ ∫⁻ s in Metric.closedBall t R, ENNReal.ofReal (|t - s| ^ (-α)) :=
          lintegral_mono_set Set.inter_subset_right
      _ = ∫⁻ u in Set.Icc (-R) R, ENNReal.ofReal (|u| ^ (-α)) := by
          rw [show Metric.closedBall t R = Set.Icc (t - R) (t + R) by
            ext s; simp only [Metric.mem_closedBall, Real.dist_eq, abs_le, Set.mem_Icc]
            constructor <;> intro h <;> constructor <;> linarith]
          rw [← lintegral_indicator measurableSet_Icc,
            ← lintegral_indicator measurableSet_Icc]
          have := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
            (fun u : ℝ => (Set.Icc (-R) R).indicator (fun w => ENNReal.ofReal (|w| ^ (-α))) u) (-t)
          conv_rhs => rw [← this]
          refine lintegral_congr_ae (Eventually.of_forall fun s => ?_)
          have hm : s ∈ Set.Icc (t - R) (t + R) ↔ s - t ∈ Set.Icc (-R) R := by
            simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
          by_cases hs : s ∈ Set.Icc (t - R) (t + R)
          · have hs' : s + -t ∈ Set.Icc (-R) R := by simpa [sub_eq_add_neg] using hm.mp hs
            dsimp only
            rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs',
              show |t - s| = |s + -t| by rw [← abs_neg]; congr 1; ring]
          · have hs' : s + -t ∉ Set.Icc (-R) R := by simpa [sub_eq_add_neg] using mt hm.mpr hs
            dsimp only
            rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
      _ ≤ ENNReal.ofReal (2 * (R ^ (1 - α) / (1 - α))) := by
          have hI : Set.Icc (-R) R = Set.Icc (-R) 0 ∪ Set.Icc 0 R := by
            ext u; simp only [Set.mem_Icc, Set.mem_union]
            constructor
            · intro h; rcases le_or_gt u 0 with hu | hu
              · exact Or.inl ⟨h.1, hu⟩
              · exact Or.inr ⟨hu.le, h.2⟩
            · rintro (h | h) <;> constructor <;> linarith
          have hpos_int : ∫⁻ u in Set.Icc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) =
              ENNReal.ofReal (R ^ (1 - α) / (1 - α)) := by
            have hae : (fun u : ℝ => ENNReal.ofReal (|u| ^ (-α))) =ᵐ[volume.restrict (Set.Icc 0 R)]
                fun u => ENNReal.ofReal (u ^ (-α)) :=
              ae_restrict_of_forall_mem measurableSet_Icc fun u hu => by
                dsimp only; rw [abs_of_nonneg hu.1]
            rw [lintegral_congr_ae hae, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
              ← ofReal_integral_eq_lintegral_ofReal
                (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)
                  |> fun hi => (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mp hi)
                (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
                  Real.rpow_nonneg hu.1.le _),
              ← intervalIntegral.integral_of_le hR_pos.le,
              integral_rpow (Or.inl (by linarith : -1 < -α)),
              show -α + 1 = 1 - α by ring, Real.zero_rpow (by linarith), sub_zero]
          have hneg_int : ∫⁻ u in Set.Icc (-R) (0 : ℝ), ENNReal.ofReal (|u| ^ (-α)) =
              ENNReal.ofReal (R ^ (1 - α) / (1 - α)) := by
            rw [← hpos_int, ← lintegral_indicator measurableSet_Icc,
              ← lintegral_indicator measurableSet_Icc]
            have hmp : MeasurePreserving (fun u : ℝ => -u) volume volume :=
              ⟨measurable_neg, Measure.map_neg_eq_self (volume : Measure ℝ)⟩
            have hemb := hmp.lintegral_comp_emb
              (MeasurableEquiv.neg ℝ).measurableEmbedding
              (fun w => (Set.Icc (-R) (0 : ℝ)).indicator (fun z => ENNReal.ofReal (|z| ^ (-α))) w)
            rw [← hemb]
            refine lintegral_congr_ae (Eventually.of_forall fun u => ?_)
            have hm : -u ∈ Set.Icc (-R) (0 : ℝ) ↔ u ∈ Set.Icc (0 : ℝ) R := by
              simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
            by_cases hu : u ∈ Set.Icc (0 : ℝ) R
            · simp [hm.mpr hu, hu]
            · simp [mt hm.mp hu, hu]
          calc _ ≤ (∫⁻ u in Set.Icc (-R) 0, ENNReal.ofReal (|u| ^ (-α))) +
                  (∫⁻ u in Set.Icc 0 R, ENNReal.ofReal (|u| ^ (-α))) := by
                rw [hI]; exact lintegral_union_le _ _ _
            _ = ENNReal.ofReal (2 * (R ^ (1 - α) / (1 - α))) := by
                rw [hneg_int, hpos_int, ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
      _ ≤ ENNReal.ofReal (2 / (1 - α) * a ^ (1 - α)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hRa : R ^ (1 - α) ≤ a ^ (1 - α) :=
            Real.rpow_le_rpow hR_pos.le (by dsimp only [R]; linarith) (by linarith)
          rw [show 2 * (R ^ (1 - α) / (1 - α)) = 2 / (1 - α) * R ^ (1 - α) by ring]
          exact mul_le_mul_of_nonneg_left hRa (by positivity)
  have h2 : ∫⁻ s in A \ Metric.closedBall t R, ENNReal.ofReal (|t - s| ^ (-α)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ α * a ^ (1 - α)) := by
    calc _ ≤ ∫⁻ _s in A \ Metric.closedBall t R, ENNReal.ofReal (R ^ (-α)) := by
          refine setLIntegral_mono' (hA.diff measurableSet_closedBall) fun s hs => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have hgt : R < |t - s| := by
            have := hs.2; simp only [Metric.mem_closedBall, Real.dist_eq, not_le] at this
            rwa [abs_sub_comm] at this
          exact Real.rpow_le_rpow_of_nonpos hR_pos hgt.le (neg_nonpos.mpr hα0.le)
      _ = ENNReal.ofReal (R ^ (-α)) * volume (A \ Metric.closedBall t R) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (R ^ (-α)) * volume A :=
          mul_le_mul_right (measure_mono Set.sdiff_subset) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ α * a ^ (1 - α)) := by
          rw [← ENNReal.ofReal_toReal hAfin.ne, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hRp : R ^ (-α) = (2 : ℝ) ^ α * a ^ (-α) := by
            dsimp only [R]; rw [div_eq_mul_inv, Real.mul_rpow ha_pos.le (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
          rw [hRp, mul_assoc, ← Real.rpow_add_one ha_pos.ne']
          congr 2; ring
  calc ∫⁻ s in A, ENNReal.ofReal (|t - s| ^ (-α))
      ≤ (∫⁻ s in A ∩ Metric.closedBall t R, ENNReal.ofReal (|t - s| ^ (-α))) +
        (∫⁻ s in A \ Metric.closedBall t R, ENNReal.ofReal (|t - s| ^ (-α))) := by
        conv_lhs => rw [hsplit]
        exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (2 / (1 - α) * a ^ (1 - α)) + ENNReal.ofReal ((2 : ℝ) ^ α * a ^ (1 - α)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (2 / (1 - α) + (2 : ℝ) ^ α) * (volume A) ^ (1 - α) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show 2 / (1 - α) * a ^ (1 - α) + (2 : ℝ) ^ α * a ^ (1 - α) =
            (2 / (1 - α) + (2 : ℝ) ^ α) * a ^ (1 - α) by ring,
          ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg ha_pos.le (by linarith),
          ENNReal.ofReal_toReal hAfin.ne]

/-- Double-set symmetric 1D HLS bound. -/
private lemma hls_1d_pair_set_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : volume A < ∞) (hBfin : volume B < ∞) :
    ∫⁻ t in B, ∫⁻ s in A, ENNReal.ofReal (|t - s| ^ (-α)) ≤
      ENNReal.ofReal (2 / (1 - α) + (2 : ℝ) ^ α) *
        min ((volume A) ^ (1 - α) * volume B) ((volume B) ^ (1 - α) * volume A) := by
  set Cα : ℝ≥0∞ := ENNReal.ofReal (2 / (1 - α) + (2 : ℝ) ^ α)
  have h1 : ∫⁻ t in B, ∫⁻ s in A, ENNReal.ofReal (|t - s| ^ (-α)) ≤
      Cα * ((volume A) ^ (1 - α) * volume B) := by
    calc _ ≤ ∫⁻ _t in B, Cα * (volume A) ^ (1 - α) :=
          setLIntegral_mono' hB fun t _ => hls_1d_set_integral_le hα0 hα1 hA hAfin t
      _ = Cα * ((volume A) ^ (1 - α) * volume B) := by rw [setLIntegral_const, mul_assoc]
  have h2 : ∫⁻ t in B, ∫⁻ s in A, ENNReal.ofReal (|t - s| ^ (-α)) ≤
      Cα * ((volume B) ^ (1 - α) * volume A) := by
    have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|p.1 - p.2| ^ (-α))) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_fst.sub continuous_snd).abs.measurable).pow_const (-α))
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc ∫⁻ s in A, ∫⁻ t in B, ENNReal.ofReal (|t - s| ^ (-α))
        = ∫⁻ s in A, ∫⁻ t in B, ENNReal.ofReal (|s - t| ^ (-α)) :=
          setLIntegral_congr_fun hA fun s _ =>
            setLIntegral_congr_fun hB fun t _ => by rw [abs_sub_comm]
      _ ≤ ∫⁻ _s in A, Cα * (volume B) ^ (1 - α) :=
          setLIntegral_mono' hA fun s _ => hls_1d_set_integral_le hα0 hα1 hB hBfin s
      _ = Cα * ((volume B) ^ (1 - α) * volume A) := by rw [setLIntegral_const, mul_assoc]
  rcases le_total ((volume A) ^ (1 - α) * volume B) ((volume B) ^ (1 - α) * volume A) with hle | hle
  · rw [min_eq_left hle]; exact h1
  · rw [min_eq_right hle]; exact h2

/-- Elementary geometric sum bound for a finite set of integers:
`∑_{j ∈ S} 2^j ≤ 2 * 2^{S.max' hS}`. -/
private lemma sum_two_zpow_le_two_mul_max (S : Finset ℤ) (hS : S.Nonempty) :
    ∑ j ∈ S, (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ (S.max' hS) := by
  set M : ℤ := S.max' hS
  have hsub : S ⊆ Finset.Icc (S.min' hS) M := fun j hj =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  set N : ℕ := (M - S.min' hS).toNat
  have hmin_le : S.min' hS ≤ M := Finset.min'_le S M (Finset.max'_mem S hS)
  have hbij : ∑ j ∈ Finset.Icc (S.min' hS) M, (2 : ℝ) ^ j =
      (2 : ℝ) ^ M * ∑ i ∈ Finset.range (N + 1), ((2 : ℝ)⁻¹) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => (M - j).toNat)
      (fun j hj => by
        have := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega))
      (fun j1 hj1 j2 hj2 heq => by
        have h1 := Finset.mem_Icc.mp hj1; have h2 := Finset.mem_Icc.mp hj2; omega)
      (fun i hi => by
        have := Finset.mem_range.mp hi
        exact ⟨M - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj => by
        have h1 := (Finset.mem_Icc.mp hj).2
        rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega)
  rw [hbij]
  have hgeo : ∑ i ∈ Finset.range (N + 1), ((2 : ℝ)⁻¹) ^ i ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ (N + 1) := by positivity
    have heq : (((2 : ℝ)⁻¹) ^ (N + 1) - 1) / ((2 : ℝ)⁻¹ - 1) = 2 - 2 * ((2 : ℝ)⁻¹) ^ (N + 1) := by
      ring
    linarith
  nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) M]

/-- Symmetric constant in the 1D Hardy–Littlewood–Sobolev inequality. -/
def hlsConst (α : ℝ) : ℝ :=
  let q := 2 / α
  let q' := conjExpR q
  4 * (2 / (1 - α) + (2 : ℝ) ^ α) * (2 : ℝ) ^ (1 / q) *
    ((2 : ℝ) ^ (1 + 1 / q')) ^ 2 *
    ((1 + (2 : ℝ) ^ (-(1 / q))) / (1 - (2 : ℝ) ^ (-(1 / q))))

lemma hlsConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < hlsConst α := by
  unfold hlsConst
  have hq : 2 < 2 / α := by rw [lt_div_iff₀ hα0]; linarith
  have hr : (2 : ℝ) ^ (-(1 / (2 / α))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity))
  have hden : 0 < 1 - (2 : ℝ) ^ (-(1 / (2 / α))) := by linarith
  positivity

/-- **Symmetric 1D Hardy–Littlewood–Sobolev inequality** on nonnegative measurable functions:
for `0 < α < 1`, `q = 2 / α > 2`, `q' = q / (q - 1)`,
`∬ f(t) |t - s|^{-α} g(s) ds dt ≤ hlsConst α · ‖f‖_{q'} · ‖g‖_{q'}`. -/
theorem hls_1d_symmetric {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ t : ℝ, ∫⁻ s : ℝ, f t * ENNReal.ofReal (|t - s| ^ (-α)) * g s ≤
      ENNReal.ofReal (hlsConst α) *
        (∫⁻ t : ℝ, f t ^ conjExpR (2 / α)) ^ (1 / conjExpR (2 / α)) *
        (∫⁻ s : ℝ, g s ^ conjExpR (2 / α)) ^ (1 / conjExpR (2 / α)) := by
  set q : ℝ := 2 / α
  set q' : ℝ := conjExpR q
  have hq_gt2 : 2 < q := by dsimp only [q]; rw [lt_div_iff₀ hα0]; linarith
  have hq'_gt1 : 1 < q' := one_lt_conjExpR (by linarith)
  have hq'_lt2 : q' < 2 := conjExpR_lt_two hq_gt2
  have hq'_pos : 0 < q' := by linarith
  have hinv : 1 / q + 1 / q' = 1 := inv_add_inv_conjExpR (by linarith)
  have hα_eq : α = 2 / q := by dsimp only [q]; field_simp [hα0.ne']
  -- Prove first for finite disjoint sums of finite-measure indicators with positive levels.
  have hsimple : ∀ (φ ψ : SimpleFunc ℝ ℝ≥0∞),
      (∫⁻ t : ℝ, φ t ^ q') < ∞ → (∫⁻ s : ℝ, ψ s ^ q') < ∞ →
      ∫⁻ t : ℝ, ∫⁻ s : ℝ, φ t * ENNReal.ofReal (|t - s| ^ (-α)) * ψ s ≤
        ENNReal.ofReal (hlsConst α) *
          (∫⁻ t : ℝ, φ t ^ q') ^ (1 / q') *
          (∫⁻ s : ℝ, ψ s ^ q') ^ (1 / q') := by
    intro φ ψ hφfin hψfin
    -- Decompose `φ` and `ψ` into dyadic level sets `A_j = {2^j ≤ φ < 2^{j+1}}`.
    have hlevels : ∀ (h : SimpleFunc ℝ ℝ≥0∞), (∫⁻ x : ℝ, h x ^ q') < ∞ →
        ∃ J : Finset ℤ, ∀ x : ℝ, h x ≠ 0 → h x ≠ ∞ →
          ∃ j ∈ J, (2 : ℝ) ^ j ≤ (h x).toReal ∧ (h x).toReal < (2 : ℝ) ^ (j + 1) := by
      intro h _
      let vals : Finset ℝ≥0∞ := h.range.filter fun v => v ≠ 0 ∧ v ≠ ∞
      let J : Finset ℤ := vals.image fun v => Int.floor (Real.log v.toReal / Real.log 2)
      refine ⟨J, fun x hx0 hxtop => ?_⟩
      have hv : h x ∈ vals := Finset.mem_filter.mpr ⟨h.mem_range_self x, hx0, hxtop⟩
      let j : ℤ := Int.floor (Real.log (h x).toReal / Real.log 2)
      refine ⟨j, Finset.mem_image_of_mem _ hv, ?_, ?_⟩
      · have hp : 0 < (h x).toReal := ENNReal.toReal_pos hx0 hxtop
        have hfl := Int.floor_le (Real.log (h x).toReal / Real.log 2)
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h1 : (j : ℝ) * Real.log 2 ≤ Real.log (h x).toReal :=
          (le_div_iff₀ hlog2).mp hfl
        rw [← Real.exp_log hp, ← Real.rpow_intCast (2 : ℝ) j,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr (by simpa [mul_comm] using h1)
      · have hp : 0 < (h x).toReal := ENNReal.toReal_pos hx0 hxtop
        have hfl := Int.lt_floor_add_one (Real.log (h x).toReal / Real.log 2)
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h1 : Real.log (h x).toReal < ((j + 1 : ℤ) : ℝ) * Real.log 2 := by
          push_cast; exact (div_lt_iff₀ hlog2).mp hfl
        rw [← Real.exp_log hp, show (2 : ℝ) ^ (j + 1) = Real.exp (((j + 1 : ℤ) : ℝ) * Real.log 2)
          by rw [← Real.rpow_intCast (2 : ℝ) (j + 1),
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]]
        exact Real.exp_lt_exp.mpr h1
    by_cases hφtop : volume {x : ℝ | φ x = ∞} ≠ 0
    · have : ∫⁻ x : ℝ, φ x ^ q' = ∞ := by
        have h1 := setLIntegral_mono' (μ := (volume : Measure ℝ)) (φ.measurableSet_fiber ∞)
          (f := fun _ => ∞) (g := fun x => φ x ^ q') fun x hx => by
            rw [show φ x = ∞ from hx, ENNReal.top_rpow_of_pos hq'_pos]
        rw [setLIntegral_const, show (⇑φ ⁻¹' {∞}) = {x : ℝ | φ x = ∞} from rfl,
          ENNReal.top_mul hφtop] at h1
        exact top_unique (h1.trans (setLIntegral_le_lintegral _ _))
      exact absurd this hφfin.ne
    by_cases hψtop : volume {x : ℝ | ψ x = ∞} ≠ 0
    · have : ∫⁻ x : ℝ, ψ x ^ q' = ∞ := by
        have h1 := setLIntegral_mono' (μ := (volume : Measure ℝ)) (ψ.measurableSet_fiber ∞)
          (f := fun _ => ∞) (g := fun x => ψ x ^ q') fun x hx => by
            rw [show ψ x = ∞ from hx, ENNReal.top_rpow_of_pos hq'_pos]
        rw [setLIntegral_const, show (⇑ψ ⁻¹' {∞}) = {x : ℝ | ψ x = ∞} from rfl,
          ENNReal.top_mul hψtop] at h1
        exact top_unique (h1.trans (setLIntegral_le_lintegral _ _))
      exact absurd this hψfin.ne
    push Not at hφtop hψtop
    obtain ⟨J0, hJ0⟩ := hlevels φ hφfin
    obtain ⟨K0, hK0⟩ := hlevels ψ hψfin
    let A (j : ℤ) : Set ℝ :=
      {x | φ x ≠ 0 ∧ φ x ≠ ∞ ∧ (2 : ℝ) ^ j ≤ (φ x).toReal ∧ (φ x).toReal < (2 : ℝ) ^ (j + 1)}
    let B (k : ℤ) : Set ℝ :=
      {x | ψ x ≠ 0 ∧ ψ x ≠ ∞ ∧ (2 : ℝ) ^ k ≤ (ψ x).toReal ∧ (ψ x).toReal < (2 : ℝ) ^ (k + 1)}
    have hAm : ∀ j, MeasurableSet (A j) := fun j =>
      (φ.measurableSet_fiber 0).compl.inter ((φ.measurableSet_fiber ∞).compl.inter
        ((measurableSet_le measurable_const (ENNReal.measurable_toReal.comp φ.measurable)).inter
        (measurableSet_lt (ENNReal.measurable_toReal.comp φ.measurable) measurable_const)))
    have hBm : ∀ k, MeasurableSet (B k) := fun k =>
      (ψ.measurableSet_fiber 0).compl.inter ((ψ.measurableSet_fiber ∞).compl.inter
        ((measurableSet_le measurable_const (ENNReal.measurable_toReal.comp ψ.measurable)).inter
        (measurableSet_lt (ENNReal.measurable_toReal.comp ψ.measurable) measurable_const)))
    have hAfin : ∀ j, volume (A j) < ∞ := fun j => by
      have h1 : ENNReal.ofReal ((2 : ℝ) ^ j) ^ q' * volume (A j) ≤ ∫⁻ x : ℝ, φ x ^ q' := by
        rw [← setLIntegral_const]
        exact (setLIntegral_mono' (hAm j) fun x hx =>
          ENNReal.rpow_le_rpow (by
            rw [← ENNReal.ofReal_toReal hx.2.1]; exact ENNReal.ofReal_le_ofReal hx.2.2.1)
            hq'_pos.le).trans (setLIntegral_le_lintegral _ _)
      by_contra hinf
      rw [not_lt, top_le_iff] at hinf
      rw [hinf, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
        ENNReal.ofReal_ne_top).ne'] at h1
      exact not_lt_of_ge h1 hφfin
    have hBfin : ∀ k, volume (B k) < ∞ := fun k => by
      have h1 : ENNReal.ofReal ((2 : ℝ) ^ k) ^ q' * volume (B k) ≤ ∫⁻ x : ℝ, ψ x ^ q' := by
        rw [← setLIntegral_const]
        exact (setLIntegral_mono' (hBm k) fun x hx =>
          ENNReal.rpow_le_rpow (by
            rw [← ENNReal.ofReal_toReal hx.2.1]; exact ENNReal.ofReal_le_ofReal hx.2.2.1)
            hq'_pos.le).trans (setLIntegral_le_lintegral _ _)
      by_contra hinf
      rw [not_lt, top_le_iff] at hinf
      rw [hinf, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
        ENNReal.ofReal_ne_top).ne'] at h1
      exact not_lt_of_ge h1 hψfin
    let J : Finset ℤ := J0.filter fun j => volume (A j) ≠ 0
    let K : Finset ℤ := K0.filter fun k => volume (B k) ≠ 0
    have hφ_ae : φ ≤ᵐ[volume] fun x => ∑ j ∈ J, (A j).indicator
        (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (j + 1))) x := by
      have hno_inf : ∀ᵐ x ∂volume, φ x ≠ ∞ := by rw [ae_iff]; push Not; exact hφtop
      have hno_null : ∀ᵐ x ∂volume, ∀ j ∈ J0, volume (A j) = 0 → x ∉ A j :=
        (ae_all_iff.mpr fun j : {j // j ∈ J0} =>
          if h0 : volume (A j.1) = 0 then by
            have : ∀ᵐ x ∂volume, x ∉ A j.1 := by rw [ae_iff]; push Not; exact h0
            exact this.mono fun x hx _ => hx
          else Eventually.of_forall fun _ h => absurd h h0).mono fun x hx j hj => hx ⟨j, hj⟩
      filter_upwards [hno_inf, hno_null] with x hxinf hxnn
      by_cases hx0 : φ x = 0
      · simp [hx0]
      · obtain ⟨j, hj0, hlo, hhi⟩ := hJ0 x hx0 hxinf
        have hxA : x ∈ A j := ⟨hx0, hxinf, hlo, hhi⟩
        have hj_ne : volume (A j) ≠ 0 := fun h0 => hxnn j hj0 h0 hxA
        have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨hj0, hj_ne⟩
        calc φ x = ENNReal.ofReal (φ x).toReal := (ENNReal.ofReal_toReal hxinf).symm
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) := ENNReal.ofReal_le_ofReal hhi.le
          _ = (A j).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (j + 1))) x :=
              (Set.indicator_of_mem hxA (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (j + 1)))).symm
          _ ≤ ∑ i ∈ J, (A i).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (i + 1))) x :=
              Finset.single_le_sum (f := fun i =>
                (A i).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (i + 1))) x)
                (fun _ _ => zero_le) hjJ
    have hψ_ae : ψ ≤ᵐ[volume] fun x => ∑ k ∈ K, (B k).indicator
        (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (k + 1))) x := by
      have hno_inf : ∀ᵐ x ∂volume, ψ x ≠ ∞ := by rw [ae_iff]; push Not; exact hψtop
      have hno_null : ∀ᵐ x ∂volume, ∀ k ∈ K0, volume (B k) = 0 → x ∉ B k :=
        (ae_all_iff.mpr fun k : {k // k ∈ K0} =>
          if h0 : volume (B k.1) = 0 then by
            have : ∀ᵐ x ∂volume, x ∉ B k.1 := by rw [ae_iff]; push Not; exact h0
            exact this.mono fun x hx _ => hx
          else Eventually.of_forall fun _ h => absurd h h0).mono fun x hx k hk => hx ⟨k, hk⟩
      filter_upwards [hno_inf, hno_null] with x hxinf hxnn
      by_cases hx0 : ψ x = 0
      · simp [hx0]
      · obtain ⟨k, hk0, hlo, hhi⟩ := hK0 x hx0 hxinf
        have hxB : x ∈ B k := ⟨hx0, hxinf, hlo, hhi⟩
        have hk_ne : volume (B k) ≠ 0 := fun h0 => hxnn k hk0 h0 hxB
        have hkK : k ∈ K := Finset.mem_filter.mpr ⟨hk0, hk_ne⟩
        calc ψ x = ENNReal.ofReal (ψ x).toReal := (ENNReal.ofReal_toReal hxinf).symm
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := ENNReal.ofReal_le_ofReal hhi.le
          _ = (B k).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (k + 1))) x :=
              (Set.indicator_of_mem hxB (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (k + 1)))).symm
          _ ≤ ∑ i ∈ K, (B i).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (i + 1))) x :=
              Finset.single_le_sum (f := fun i =>
                (B i).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (i + 1))) x)
                (fun _ _ => zero_le) hkK
    -- Bound the double integral over `J × K` using `hls_1d_pair_set_le`.
    set C0 : ℝ := 2 / (1 - α) + (2 : ℝ) ^ α
    let a (j : ℤ) : ℝ := (2 : ℝ) ^ (j + 1) * ((volume (A j)).toReal) ^ (1 / q')
    let b (k : ℤ) : ℝ := (2 : ℝ) ^ (k + 1) * ((volume (B k)).toReal) ^ (1 / q')
    let mj (j : ℤ) : ℤ := Int.floor (Real.log (volume (A j)).toReal / Real.log 2)
    let lk (k : ℤ) : ℤ := Int.floor (Real.log (volume (B k)).toReal / Real.log 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow_lo : ∀ {v : ℝ}, 0 < v →
        (2 : ℝ) ^ Int.floor (Real.log v / Real.log 2) ≤ v := fun {v} hv => by
      conv_rhs => rw [← Real.exp_log hv]
      rw [← Real.rpow_intCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by
        have hfl := (le_div_iff₀ hlog2).mp (Int.floor_le (Real.log v / Real.log 2))
        rw [mul_comm]; exact hfl)
    have hpow_hi : ∀ {v : ℝ}, 0 < v →
        v ≤ (2 : ℝ) ^ (Int.floor (Real.log v / Real.log 2) + 1) := fun {v} hv => by
      conv_lhs => rw [← Real.exp_log hv]
      rw [← Real.rpow_intCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by
        have hfl := (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one (Real.log v / Real.log 2))
        push_cast; linarith)
    have hLHS_le : ∫⁻ t : ℝ, ∫⁻ s : ℝ, φ t * ENNReal.ofReal (|t - s| ^ (-α)) * ψ s ≤
        ENNReal.ofReal (C0 * (2 : ℝ) ^ (1 / q) *
          ∑ j ∈ J, ∑ k ∈ K, a j * b k * (2 : ℝ) ^ (-(|(lk k - mj j : ℤ)| : ℝ) / q)) := by
      have h1 : ∫⁻ t : ℝ, ∫⁻ s : ℝ, φ t * ENNReal.ofReal (|t - s| ^ (-α)) * ψ s ≤
          ∑ j ∈ J, ∑ k ∈ K,
            ENNReal.ofReal ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (k + 1)) *
              ∫⁻ t in A j, ∫⁻ s in B k, ENNReal.ofReal (|t - s| ^ (-α)) := by
        have hstep1 : ∫⁻ t : ℝ, ∫⁻ s : ℝ, φ t * ENNReal.ofReal (|t - s| ^ (-α)) * ψ s ≤
            ∫⁻ t : ℝ, ∫⁻ s : ℝ,
              (∑ j ∈ J, (A j).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (j + 1))) t) *
              ENNReal.ofReal (|t - s| ^ (-α)) *
              (∑ k ∈ K, (B k).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (k + 1))) s) := by
          refine lintegral_mono_ae (hφ_ae.mono fun t ht =>
            lintegral_mono_ae (hψ_ae.mono fun s hs => ?_))
          exact mul_le_mul' (mul_le_mul_left ht _) hs
        refine hstep1.trans_eq ?_
        have hexp : ∀ t s : ℝ,
            (∑ j ∈ J, (A j).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (j + 1))) t) *
              ENNReal.ofReal (|t - s| ^ (-α)) *
              (∑ k ∈ K, (B k).indicator (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (k + 1))) s) =
            ∑ j ∈ J, ∑ k ∈ K,
              (A j).indicator (fun t' =>
                (B k).indicator (fun s' =>
                  ENNReal.ofReal ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (k + 1)) *
                    ENNReal.ofReal (|t' - s'| ^ (-α))) s) t := fun t s => by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases ht : t ∈ A j <;> by_cases hs : s ∈ B k <;>
            simp [ht, hs, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1)),
              mul_assoc, mul_left_comm, mul_comm]
        simp_rw [hexp]
        have hsum_s : ∀ t, ∫⁻ s : ℝ, ∑ j ∈ J, ∑ k ∈ K,
            (A j).indicator (fun t' =>
              (B k).indicator (fun s' =>
                ENNReal.ofReal ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (k + 1)) *
                  ENNReal.ofReal (|t' - s'| ^ (-α))) s) t =
            ∑ j ∈ J, ∑ k ∈ K,
              (A j).indicator (fun t' =>
                ENNReal.ofReal ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (k + 1)) *
                  ∫⁻ s in B k, ENNReal.ofReal (|t' - s| ^ (-α))) t := fun t => by
          have hk_meas : ∀ (j k : ℤ), Measurable (fun s : ℝ =>
              (A j).indicator (fun t' =>
                (B k).indicator (fun s' =>
                  ENNReal.ofReal ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (k + 1)) *
                    ENNReal.ofReal (|t' - s'| ^ (-α))) s) t) := fun j k => by
            by_cases ht : t ∈ A j
            · simp only [Set.indicator_of_mem ht]
              exact (measurable_const.mul (ENNReal.measurable_ofReal.comp
                (((continuous_const.sub continuous_id).abs.measurable).pow_const (-α)))).indicator
                (hBm k)
            · simp only [Set.indicator_of_notMem ht]; exact measurable_const
          rw [lintegral_finsetSum J fun j _ => Finset.measurable_sum K fun k _ => hk_meas j k]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_finsetSum K fun k _ => hk_meas j k]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases ht : t ∈ A j
          · simp only [Set.indicator_of_mem ht]
            rw [lintegral_indicator (hBm k), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          · simp only [Set.indicator_of_notMem ht, lintegral_zero]
        simp_rw [hsum_s]
        have hjm : ∀ (j k : ℤ), Measurable (fun t : ℝ =>
            (A j).indicator (fun t' =>
              ENNReal.ofReal ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (k + 1)) *
                ∫⁻ s in B k, ENNReal.ofReal (|t' - s| ^ (-α))) t) := fun j k =>
          (measurable_const.mul (Measurable.lintegral_prod_right'
            (ENNReal.measurable_ofReal.comp
              (((continuous_fst.sub continuous_snd).abs.measurable).pow_const (-α))))).indicator
            (hAm j)
        rw [lintegral_finsetSum J fun j _ => Finset.measurable_sum K fun k _ => hjm j k]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_finsetSum K fun k _ => hjm j k]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_indicator (hAm j), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hvA : 0 < (volume (A j)).toReal :=
        ENNReal.toReal_pos (Finset.mem_filter.mp hj).2 (hAfin j).ne
      have hvB : 0 < (volume (B k)).toReal :=
        ENNReal.toReal_pos (Finset.mem_filter.mp hk).2 (hBfin k).ne
      have hp := hls_1d_pair_set_le hα0 hα1 (hBm k) (hAm j) (hBfin k) (hAfin j)
      refine (mul_le_mul_right hp _).trans ?_
      rw [← mul_assoc, mul_comm (ENNReal.ofReal ((2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (k + 1))),
        mul_assoc]
      rw [show ENNReal.ofReal (C0 * (2 : ℝ) ^ (1 / q)) *
            ENNReal.ofReal (a j * b k * (2 : ℝ) ^ (-(|(lk k - mj j : ℤ)| : ℝ) / q)) =
          ENNReal.ofReal C0 *
            ENNReal.ofReal ((2 : ℝ) ^ (1 / q) *
              (a j * b k * (2 : ℝ) ^ (-(|(lk k - mj j : ℤ)| : ℝ) / q))) by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]
      refine mul_le_mul_right ?_ _
      -- Compare `min(|B|^{1-α} |A|, |A|^{1-α} |B|)` to `|A|^{1/q'} |B|^{1/q'} 2^{(1 - |l-m|)/q}`.
      have hmin_r : min ((volume (B k)).toReal ^ (1 - α) * (volume (A j)).toReal)
            ((volume (A j)).toReal ^ (1 - α) * (volume (B k)).toReal) ≤
          (volume (A j)).toReal ^ (1 / q') * (volume (B k)).toReal ^ (1 / q') *
            ((2 : ℝ) ^ (1 / q) * (2 : ℝ) ^ (-(|(lk k - mj j : ℤ)| : ℝ) / q)) := by
        have hratio : ∀ {u v : ℝ}, 0 < u → 0 < v →
            u ^ (1 - α) * v = u ^ (1 / q') * v ^ (1 / q') * (v / u) ^ (1 / q) :=
          fun {u v} hu hv => by
            rw [Real.div_rpow hv.le hu.le, div_eq_mul_inv (v ^ (1 / q)), ← Real.rpow_neg hu.le]
            calc u ^ (1 - α) * v
                = (u ^ (1 / q') * u ^ (-(1 / q))) * (v ^ (1 / q') * v ^ (1 / q)) := by
                  rw [← Real.rpow_add hu, ← Real.rpow_add hv,
                    show 1 / q' + 1 / q = 1 by linarith, Real.rpow_one]
                  have hexp_eq : 1 - α = 1 / q' + -(1 / q) := by
                    rw [hα_eq, show (2 : ℝ) / q = 2 * (1 / q) by ring]; linarith
                  rw [hexp_eq]
              _ = u ^ (1 / q') * v ^ (1 / q') * (v ^ (1 / q) * u ^ (-(1 / q))) := by ring
        rcases le_or_gt (mj j) (lk k) with hml | hlm
        · refine (min_le_left _ _).trans ?_
          rw [hratio hvB hvA, mul_comm ((volume (B k)).toReal ^ (1 / q'))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hdiv : (volume (A j)).toReal / (volume (B k)).toReal ≤
              (2 : ℝ) ^ ((1 : ℤ) - (lk k - mj j : ℤ)) := by
            have := div_le_div₀ (by positivity) (hpow_hi hvA) (by positivity) (hpow_lo hvB)
            rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this
            refine this.trans_eq ?_
            congr 1; dsimp only [mj, lk]; omega
          rw [← Real.rpow_intCast] at hdiv
          have h1 := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / q)
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
          refine h1.trans_eq ?_
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          rw [show (|(lk k - mj j : ℤ)| : ℝ) = ((lk k - mj j : ℤ) : ℝ) by
            exact_mod_cast abs_of_nonneg (sub_nonneg.mpr hml)]
          push_cast; ring
        · refine (min_le_right _ _).trans ?_
          rw [hratio hvA hvB]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hdiv : (volume (B k)).toReal / (volume (A j)).toReal ≤
              (2 : ℝ) ^ ((1 : ℤ) - (mj j - lk k : ℤ)) := by
            have := div_le_div₀ (by positivity) (hpow_hi hvB) (by positivity) (hpow_lo hvA)
            rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this
            refine this.trans_eq ?_
            congr 1; dsimp only [mj, lk]; omega
          rw [← Real.rpow_intCast] at hdiv
          have h1 := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / q)
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
          refine h1.trans_eq ?_
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          rw [show (|(lk k - mj j : ℤ)| : ℝ) = ((mj j - lk k : ℤ) : ℝ) by
            have := abs_of_neg (sub_neg.mpr hlm)
            rw [show -(lk k - mj j) = mj j - lk k by omega] at this
            exact_mod_cast this]
          push_cast; ring
      have heq_min : min ((volume (B k)) ^ (1 - α) * volume (A j))
            ((volume (A j)) ^ (1 - α) * volume (B k)) =
          ENNReal.ofReal (min ((volume (B k)).toReal ^ (1 - α) * (volume (A j)).toReal)
            ((volume (A j)).toReal ^ (1 - α) * (volume (B k)).toReal)) := by
        rw [ENNReal.ofReal_min,
          ENNReal.ofReal_mul (Real.rpow_nonneg hvB.le _),
          ENNReal.ofReal_mul (Real.rpow_nonneg hvA.le _),
          ← ENNReal.ofReal_rpow_of_nonneg hvB.le (by linarith),
          ← ENNReal.ofReal_rpow_of_nonneg hvA.le (by linarith),
          ENNReal.ofReal_toReal (hAfin j).ne, ENNReal.ofReal_toReal (hBfin k).ne]
      rw [heq_min, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left hmin_r
        (by positivity : 0 ≤ (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (k + 1))
      dsimp only [a, b]; linarith
    -- Bucket `J` by `m = mj j` and `K` by `l = lk k`, then apply Cauchy–Schwarz + geometric series.
    let Mset : Finset ℤ := J.image mj
    let Lset : Finset ℤ := K.image lk
    let U (m : ℤ) : ℝ := ∑ j ∈ J.filter fun j => mj j = m, a j
    let V (l : ℤ) : ℝ := ∑ k ∈ K.filter fun k => lk k = l, b k
    have hU_nn : ∀ m, 0 ≤ U m := fun _ => Finset.sum_nonneg fun _ _ => by dsimp only [a]; positivity
    have hV_nn : ∀ l, 0 ≤ V l := fun _ => Finset.sum_nonneg fun _ _ => by dsimp only [b]; positivity
    have hsum_bucket :
        ∑ j ∈ J, ∑ k ∈ K, a j * b k * (2 : ℝ) ^ (-(|(lk k - mj j : ℤ)| : ℝ) / q) =
        ∑ m ∈ Mset, ∑ l ∈ Lset, U m * V l * (2 : ℝ) ^ (-(|(l - m : ℤ)| : ℝ) / q) := by
      have hl : ∀ m : ℤ,
          ∑ j ∈ J.filter (fun j => mj j = m),
            ∑ k ∈ K, a j * b k * (2 : ℝ) ^ (-(|(lk k - mj j : ℤ)| : ℝ) / q) =
          ∑ l ∈ Lset, U m * V l * (2 : ℝ) ^ (-(|(l - m : ℤ)| : ℝ) / q) := fun m => by
        have h1 : ∀ j ∈ J.filter (fun j => mj j = m),
            ∑ k ∈ K, a j * b k * (2 : ℝ) ^ (-(|(lk k - mj j : ℤ)| : ℝ) / q) =
            ∑ l ∈ Lset, a j * V l * (2 : ℝ) ^ (-(|(l - m : ℤ)| : ℝ) / q) := fun j hj => by
          rw [(Finset.mem_filter.mp hj).2]
          rw [← Finset.sum_fiberwise_of_maps_to (g := lk)
            (fun k hk => Finset.mem_image_of_mem _ hk)]
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only [V]
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [U]; rw [Finset.sum_mul, Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := mj) (fun j hj => Finset.mem_image_of_mem _ hj)]
      exact Finset.sum_congr rfl fun m _ => hl m
    -- Bound `∑_m U_m² ≤ (2^{1+1/q'})² (∑_j a_j^{q'})^{2/q'}`.
    have hbucket_L2 : ∀ (S : Finset ℤ) (E : ℤ → Set ℝ) (mfn : ℤ → ℤ),
        (∀ i ∈ S, 0 < (volume (E i)).toReal) →
        (∀ i ∈ S, mfn i = Int.floor (Real.log (volume (E i)).toReal / Real.log 2)) →
        ∑ m ∈ S.image mfn,
          (∑ i ∈ S.filter (fun i => mfn i = m),
            (2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ 2 ≤
        ((2 : ℝ) ^ (1 + 1 / q')) ^ 2 *
          (∑ i ∈ S, ((2 : ℝ) ^ (i + 1)) ^ q' * (volume (E i)).toReal) ^ (2 / q') := by
      intro S E mfn hpos hmfn
      have hterm : ∀ m ∈ S.image mfn,
          (∑ i ∈ S.filter (fun i => mfn i = m),
            (2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ 2 ≤
          ((2 : ℝ) ^ (1 + 1 / q')) ^ 2 *
            ∑ i ∈ S.filter (fun i => mfn i = m),
              ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ 2 := fun m hm => by
        let Sm := S.filter fun i => mfn i = m
        have hSm_ne : Sm.Nonempty := by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
          exact ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
        set imax := Sm.max' hSm_ne
        have himax_mem : imax ∈ Sm := Finset.max'_mem Sm hSm_ne
        have hsum_le : ∑ i ∈ Sm, (2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q') ≤
            (2 : ℝ) ^ (1 + 1 / q') *
              ((2 : ℝ) ^ (imax + 1) * ((volume (E imax)).toReal) ^ (1 / q')) := by
          have hv_hi : ∀ i ∈ Sm,
              ((volume (E i)).toReal) ^ (1 / q') ≤ ((2 : ℝ) ^ (m + 1)) ^ (1 / q') := fun i hi =>
            Real.rpow_le_rpow (hpos i (Finset.filter_subset _ S hi)).le
              (by rw [← (Finset.mem_filter.mp hi).2, hmfn i (Finset.filter_subset _ S hi)]
                  exact hpow_hi (hpos i (Finset.filter_subset _ S hi))) (by positivity)
          have hv_lo : ((2 : ℝ) ^ m) ^ (1 / q') ≤ ((volume (E imax)).toReal) ^ (1 / q') :=
            Real.rpow_le_rpow (by positivity)
              (by rw [← (Finset.mem_filter.mp himax_mem).2,
                    hmfn imax (Finset.filter_subset _ S himax_mem)]
                  exact hpow_lo (hpos imax (Finset.filter_subset _ S himax_mem))) (by positivity)
          have h1 : ∑ i ∈ Sm, (2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q') ≤
              ((2 : ℝ) ^ (m + 1)) ^ (1 / q') * ∑ i ∈ Sm, (2 : ℝ) ^ (i + 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i hi =>
              (mul_le_mul_of_nonneg_left (hv_hi i hi) (by positivity)).trans_eq (mul_comm _ _)
          have h2 : ∑ i ∈ Sm, (2 : ℝ) ^ (i + 1) ≤ 2 * (2 : ℝ) ^ (imax + 1) := by
            have := sum_two_zpow_le_two_mul_max Sm hSm_ne
            rw [show ∑ i ∈ Sm, (2 : ℝ) ^ (i + 1) = 2 * ∑ i ∈ Sm, (2 : ℝ) ^ i by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by
                rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring]
            rw [show (2 : ℝ) ^ (imax + 1) = 2 * (2 : ℝ) ^ imax by
              rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring]
            linarith
          have h3 : ((2 : ℝ) ^ (m + 1)) ^ (1 / q') =
              (2 : ℝ) ^ (1 / q') * ((2 : ℝ) ^ m) ^ (1 / q') := by
            rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
              Real.mul_rpow (by positivity) (by norm_num), mul_comm]
          have h4 : (2 : ℝ) ^ (1 + 1 / q') = 2 * (2 : ℝ) ^ (1 / q') := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          calc _ ≤ ((2 : ℝ) ^ (m + 1)) ^ (1 / q') * (2 * (2 : ℝ) ^ (imax + 1)) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            _ = (2 : ℝ) ^ (1 + 1 / q') *
                  ((2 : ℝ) ^ (imax + 1) * ((2 : ℝ) ^ m) ^ (1 / q')) := by rw [h3, h4]; ring
            _ ≤ (2 : ℝ) ^ (1 + 1 / q') *
                  ((2 : ℝ) ^ (imax + 1) * ((volume (E imax)).toReal) ^ (1 / q')) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hv_lo (by positivity)) (by positivity)
        calc _ ≤ ((2 : ℝ) ^ (1 + 1 / q') *
                ((2 : ℝ) ^ (imax + 1) * ((volume (E imax)).toReal) ^ (1 / q'))) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_le 2
          _ = ((2 : ℝ) ^ (1 + 1 / q')) ^ 2 *
                ((2 : ℝ) ^ (imax + 1) * ((volume (E imax)).toReal) ^ (1 / q')) ^ 2 := by ring
          _ ≤ ((2 : ℝ) ^ (1 + 1 / q')) ^ 2 *
                ∑ i ∈ Sm, ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum
                  (f := fun i => ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ 2)
                  (fun _ _ => sq_nonneg _) himax_mem) (by positivity)
      have hfib : ∑ m ∈ S.image mfn, ∑ i ∈ S.filter (fun i => mfn i = m),
            ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ 2 =
          ∑ i ∈ S, ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ 2 :=
        Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) _
      -- `ℓ^{q'} ↪ ℓ²` since `q' < 2`.
      have hLq'_L2 : ∑ i ∈ S, ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ 2 ≤
          (∑ i ∈ S, ((2 : ℝ) ^ (i + 1)) ^ q' * (volume (E i)).toReal) ^ (2 / q') := by
        set T : ℝ := ∑ i ∈ S, ((2 : ℝ) ^ (i + 1)) ^ q' * (volume (E i)).toReal
        by_cases hT0 : T = 0
        · have hall0 : ∀ i ∈ S, ((2 : ℝ) ^ (i + 1)) ^ q' * (volume (E i)).toReal = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp hT0
          have : ∑ i ∈ S, ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ 2 = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hv0 := (mul_eq_zero.mp (hall0 i hi)).resolve_left
                (Real.rpow_pos_of_pos (by positivity) q').ne'
              rw [hv0, Real.zero_rpow (by positivity : (1 / q') ≠ 0), mul_zero,
                zero_pow (by norm_num : 2 ≠ 0)]
          rw [this]; positivity
        have hT_pos : 0 < T := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity)
          (Ne.symm hT0)
        have hle1 : ∑ i ∈ S,
            (((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) / T ^ (1 / q')) ^ 2 ≤ 1 := by
          calc _ ≤ ∑ i ∈ S,
                  (((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) /
                    T ^ (1 / q')) ^ q' := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hxi_nn : 0 ≤ (2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q') := by
                  positivity
                have hxq_le :
                    ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ q' ≤ T := by
                  have hrew : ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ q' =
                      ((2 : ℝ) ^ (i + 1)) ^ q' * (volume (E i)).toReal := by
                    rw [Real.mul_rpow (by positivity) (by positivity),
                      ← Real.rpow_mul (hpos i hi).le, one_div_mul_cancel hq'_pos.ne', Real.rpow_one]
                  rw [hrew]
                  exact Finset.single_le_sum
                    (f := fun i => ((2 : ℝ) ^ (i + 1)) ^ q' * (volume (E i)).toReal)
                    (fun _ _ => by positivity) hi
                have hdiv_le1 : ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) /
                    T ^ (1 / q') ≤ 1 := by
                  rw [div_le_one (by positivity)]
                  calc _ = (((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ q') ^
                          (1 / q') := by
                        rw [← Real.rpow_mul hxi_nn, mul_one_div_cancel hq'_pos.ne', Real.rpow_one]
                    _ ≤ T ^ (1 / q') := Real.rpow_le_rpow (by positivity) hxq_le (by positivity)
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) hdiv_le1
                  (by positivity) (by exact_mod_cast hq'_lt2.le)
            _ = 1 := by
                have heq : ∀ i ∈ S,
                    (((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) /
                      T ^ (1 / q')) ^ q' =
                    (((2 : ℝ) ^ (i + 1)) ^ q' * (volume (E i)).toReal) / T := fun i hi => by
                  rw [Real.div_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by positivity) (by positivity),
                    ← Real.rpow_mul (hpos i hi).le, ← Real.rpow_mul hT_pos.le,
                    one_div_mul_cancel hq'_pos.ne', Real.rpow_one, Real.rpow_one]
                rw [Finset.sum_congr rfl heq, ← Finset.sum_div, div_self hT_pos.ne']
        have hmul := mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hT_pos.le (2 / q'))
        rw [one_mul, Finset.sum_mul] at hmul
        refine (Finset.sum_congr rfl fun i _ => ?_).trans_le hmul
        rw [div_pow, ← Real.rpow_natCast (T ^ (1 / q')), ← Real.rpow_mul hT_pos.le,
          show (1 / q') * (2 : ℕ) = 2 / q' by push_cast; ring,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hT_pos _).ne']
      calc _ ≤ ((2 : ℝ) ^ (1 + 1 / q')) ^ 2 *
              ∑ m ∈ S.image mfn, ∑ i ∈ S.filter (fun i => mfn i = m),
                ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ = ((2 : ℝ) ^ (1 + 1 / q')) ^ 2 *
              ∑ i ∈ S, ((2 : ℝ) ^ (i + 1) * ((volume (E i)).toReal) ^ (1 / q')) ^ 2 := by rw [hfib]
        _ ≤ _ := mul_le_mul_of_nonneg_left hLq'_L2 (by positivity)
    -- Diagonal Cauchy–Schwarz + geometric series over `d ∈ Lset - Mset`.
    set ρ : ℝ := (2 : ℝ) ^ (-(1 / q))
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
    have hρ_lt1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (neg_lt_zero.mpr (by positivity))
    let Dset : Finset ℤ := (Mset ×ˢ Lset).image fun p => p.2 - p.1
    have hdiag_bd :
        ∑ m ∈ Mset, ∑ l ∈ Lset, U m * V l * (2 : ℝ) ^ (-(|(l - m : ℤ)| : ℝ) / q) ≤
        ((1 + ρ) / (1 - ρ)) *
          Real.sqrt (∑ m ∈ Mset, U m ^ 2) * Real.sqrt (∑ l ∈ Lset, V l ^ 2) := by
      have hre : ∑ m ∈ Mset, ∑ l ∈ Lset, U m * V l * (2 : ℝ) ^ (-(|(l - m : ℤ)| : ℝ) / q) =
          ∑ d ∈ Dset, ρ ^ d.natAbs *
            ∑ p ∈ (Mset ×ˢ Lset).filter (fun p => p.2 - p.1 = d), U p.1 * V p.2 := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.2 - p.1)
          (fun p hp => Finset.mem_image_of_mem _ hp)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpd : p.2 - p.1 = d := (Finset.mem_filter.mp hp).2
        rw [hpd, show ρ ^ d.natAbs = (2 : ℝ) ^ (-(|(d : ℤ)| : ℝ) / q) by
          dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          have hcast : (d.natAbs : ℝ) = (|d| : ℝ) := by
            rw [Nat.cast_natAbs, Int.cast_abs]
          rw [hcast]; ring]
        ring
      rw [hre]
      have hcs_d : ∀ d ∈ Dset,
          ∑ p ∈ (Mset ×ˢ Lset).filter (fun p => p.2 - p.1 = d), U p.1 * V p.2 ≤
            Real.sqrt (∑ m ∈ Mset, U m ^ 2) * Real.sqrt (∑ l ∈ Lset, V l ^ 2) := fun d _ => by
        let Sd := (Mset ×ˢ Lset).filter fun p => p.2 - p.1 = d
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq Sd (fun p => U p.1) (fun p => V p.2)
        have hU_le : ∑ p ∈ Sd, U p.1 ^ 2 ≤ ∑ m ∈ Mset, U m ^ 2 := by
          have hinj : Set.InjOn Prod.fst (Sd : Set (ℤ × ℤ)) := fun p1 hp1 p2 hp2 h =>
            Prod.ext h (by
              have h1' := (Finset.mem_filter.mp hp1).2
              have h2' := (Finset.mem_filter.mp hp2).2; omega)
          rw [← Finset.sum_image (f := fun m => U m ^ 2) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm => by
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
              exact (Finset.mem_product.mp (Finset.filter_subset _ _ hp)).1)
            (fun _ _ _ => sq_nonneg _)
        have hV_le : ∑ p ∈ Sd, V p.2 ^ 2 ≤ ∑ l ∈ Lset, V l ^ 2 := by
          have hinj : Set.InjOn Prod.snd (Sd : Set (ℤ × ℤ)) := fun p1 hp1 p2 hp2 h =>
            Prod.ext (by
              have h1' := (Finset.mem_filter.mp hp1).2
              have h2' := (Finset.mem_filter.mp hp2).2; omega) h
          rw [← Finset.sum_image (f := fun l => V l ^ 2) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun l hl => by
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
              exact (Finset.mem_product.mp (Finset.filter_subset _ _ hp)).2)
            (fun _ _ _ => sq_nonneg _)
        have hsq := h1.trans (mul_le_mul hU_le hV_le
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have hsr := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (Finset.sum_nonneg fun p _ => mul_nonneg (hU_nn _) (hV_nn _)),
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsr
        exact hsr
      have hgeo_Z : ∑ d ∈ Dset, ρ ^ d.natAbs ≤ (1 + ρ) / (1 - ρ) := by
        set N : ℕ := Dset.sup Int.natAbs
        have hsub : Dset ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun d hd => by
          have hle : d.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hd
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
        have hsplit : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ρ ^ d.natAbs ≤
            (∑ i ∈ Finset.range (N + 1), ρ ^ i) + (∑ i ∈ Finset.range N, ρ ^ (i + 1)) := by
          have h1 : Finset.Icc (-(N : ℤ)) (N : ℤ) =
              Finset.Icc 0 (N : ℤ) ∪ Finset.Ico (-(N : ℤ)) 0 := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
          rw [h1, Finset.sum_union (Finset.disjoint_left.mpr fun d h1' h2' => by
            simp only [Finset.mem_Icc, Finset.mem_Ico] at h1' h2'; omega)]
          have hp1 : ∑ d ∈ Finset.Icc (0 : ℤ) (N : ℤ), ρ ^ d.natAbs =
              ∑ i ∈ Finset.range (N + 1), ρ ^ i :=
            Finset.sum_bij (fun d _ => d.toNat)
              (fun d hd => by
                simp only [Finset.mem_Icc] at hd; exact Finset.mem_range.mpr (by omega))
              (fun d1 hd1 d2 hd2 h => by simp only [Finset.mem_Icc] at hd1 hd2; omega)
              (fun i hi => ⟨i, Finset.mem_Icc.mpr ⟨by omega, by
                have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
              (fun d hd => by simp only [Finset.mem_Icc] at hd; congr 1; omega)
          have hp2 : ∑ d ∈ Finset.Ico (-(N : ℤ)) 0, ρ ^ d.natAbs =
              ∑ i ∈ Finset.range N, ρ ^ (i + 1) :=
            Finset.sum_bij (fun d _ => (-d - 1).toNat)
              (fun d hd => by
                simp only [Finset.mem_Ico] at hd; exact Finset.mem_range.mpr (by omega))
              (fun d1 hd1 d2 hd2 h => by simp only [Finset.mem_Ico] at hd1 hd2; omega)
              (fun i hi => ⟨-(i + 1 : ℤ), Finset.mem_Ico.mpr ⟨by
                have := Finset.mem_range.mp hi; omega, by omega⟩, by omega⟩)
              (fun d hd => by simp only [Finset.mem_Ico] at hd; congr 1; omega)
          rw [hp1, hp2]
        have hg1 : ∑ i ∈ Finset.range (N + 1), ρ ^ i ≤ 1 / (1 - ρ) := by
          rw [geom_sum_eq hρ_lt1.ne,
            show (ρ ^ (N + 1) - 1) / (ρ - 1) = (1 - ρ ^ (N + 1)) / (1 - ρ) by
              field_simp [show ρ - 1 ≠ 0 by linarith, show 1 - ρ ≠ 0 by linarith]; ring]
          exact div_le_div_of_nonneg_right
            (by linarith [pow_nonneg hρ_pos.le (N + 1)]) (by linarith)
        have hg2 : ∑ i ∈ Finset.range N, ρ ^ (i + 1) ≤ ρ / (1 - ρ) := by
          rw [show ∑ i ∈ Finset.range N, ρ ^ (i + 1) = ρ * ∑ i ∈ Finset.range N, ρ ^ i by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']]
          have hg0 : ∑ i ∈ Finset.range N, ρ ^ i ≤ 1 / (1 - ρ) := by
            rw [geom_sum_eq hρ_lt1.ne,
              show (ρ ^ N - 1) / (ρ - 1) = (1 - ρ ^ N) / (1 - ρ) by
                field_simp [show ρ - 1 ≠ 0 by linarith, show 1 - ρ ≠ 0 by linarith]; ring]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_pos.le N]) (by linarith)
          exact (mul_le_mul_of_nonneg_left hg0 hρ_pos.le).trans_eq (by ring)
        exact hsplit.trans ((add_le_add hg1 hg2).trans_eq (by ring))
      calc _ ≤ ∑ d ∈ Dset, ρ ^ d.natAbs *
              (Real.sqrt (∑ m ∈ Mset, U m ^ 2) * Real.sqrt (∑ l ∈ Lset, V l ^ 2)) :=
            Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hcs_d d hd) (by positivity)
        _ = (∑ d ∈ Dset, ρ ^ d.natAbs) *
              (Real.sqrt (∑ m ∈ Mset, U m ^ 2) * Real.sqrt (∑ l ∈ Lset, V l ^ 2)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((1 + ρ) / (1 - ρ)) *
              (Real.sqrt (∑ m ∈ Mset, U m ^ 2) * Real.sqrt (∑ l ∈ Lset, V l ^ 2)) :=
            mul_le_mul_of_nonneg_right hgeo_Z (by positivity)
        _ = _ := by ring
    -- Compare `∑_j a_j^{q'}` to `∫ φ^{q'}` (losing at most a factor `2` per function).
    have hU_bd : Real.sqrt (∑ m ∈ Mset, U m ^ 2) ≤
        (2 : ℝ) ^ (1 + 1 / q') * ((∫⁻ t : ℝ, φ t ^ q').toReal) ^ (1 / q') * 2 := by
      have h1 := hbucket_L2 J A mj
        (fun j hj => ENNReal.toReal_pos (Finset.mem_filter.mp hj).2 (hAfin j).ne)
        (fun _ _ => rfl)
      have hsum_le : ∑ j ∈ J, ((2 : ℝ) ^ (j + 1)) ^ q' * (volume (A j)).toReal ≤
          (2 : ℝ) ^ q' * (∫⁻ t : ℝ, φ t ^ q').toReal := by
        have hdisj : Set.PairwiseDisjoint (J : Set ℤ) A := fun j1 _ j2 _ hne =>
          Set.disjoint_left.mpr fun x h1 h2 => by
            have := lt_or_gt_of_ne hne
            rcases this with hlt | hgt
            · have : (2 : ℝ) ^ (j1 + 1) ≤ (2 : ℝ) ^ j2 :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              linarith [h1.2.2.2, h2.2.2.1]
            · have : (2 : ℝ) ^ (j2 + 1) ≤ (2 : ℝ) ^ j1 :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              linarith [h2.2.2.2, h1.2.2.1]
        have hle_e : ENNReal.ofReal (∑ j ∈ J, ((2 : ℝ) ^ j) ^ q' * (volume (A j)).toReal) ≤
            ∫⁻ t : ℝ, φ t ^ q' := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
          have heq : ∑ j ∈ J, ENNReal.ofReal (((2 : ℝ) ^ j) ^ q' * (volume (A j)).toReal) =
              ∫⁻ t : ℝ, ∑ j ∈ J,
                (A j).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j) ^ q')) t := by
            rw [lintegral_finsetSum J fun j _ => measurable_const.indicator (hAm j)]
            exact Finset.sum_congr rfl fun j _ => by
              rw [lintegral_indicator (hAm j), setLIntegral_const,
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hAfin j).ne]
          rw [heq]
          refine lintegral_mono fun t => ?_
          by_cases ht : ∃ j ∈ J, t ∈ A j
          · obtain ⟨j0, hj0, htj0⟩ := ht
            rw [Finset.sum_eq_single j0
              (fun j hj hne => Set.indicator_of_notMem
                (fun htj => (hdisj hj0 hj hne.symm).le_bot ⟨htj0, htj⟩) _)
              (fun h => absurd hj0 h), Set.indicator_of_mem htj0]
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq'_pos.le,
              ← ENNReal.ofReal_toReal htj0.2.1]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htj0.2.2.1) hq'_pos.le
          · push Not at ht
            rw [Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (ht j hj) _]
            exact zero_le
        have hle_r := (ENNReal.toReal_mono hφfin.ne hle_e).trans_eq'
          (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity))
        calc ∑ j ∈ J, ((2 : ℝ) ^ (j + 1)) ^ q' * (volume (A j)).toReal
            = (2 : ℝ) ^ q' * ∑ j ∈ J, ((2 : ℝ) ^ j) ^ q' * (volume (A j)).toReal := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
                Real.mul_rpow (by positivity) (by norm_num)]; ring
          _ ≤ (2 : ℝ) ^ q' * (∫⁻ t : ℝ, φ t ^ q').toReal :=
              mul_le_mul_of_nonneg_left hle_r (by positivity)
      have hsr := Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum_le (by positivity))
        (by positivity)))
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel₀ _ hq'_pos.ne',
        Real.rpow_two,
        show Real.sqrt ((2 : ℝ) ^ 2 * (∫⁻ t : ℝ, φ t ^ q').toReal ^ (2 / q')) =
          2 * ((∫⁻ t : ℝ, φ t ^ q').toReal) ^ (1 / q') by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
          congr 1
          rw [show (2 / q') = (1 / q') * 2 by ring,
            Real.rpow_mul ENNReal.toReal_nonneg, Real.rpow_two,
            Real.sqrt_sq (by positivity)]] at hsr
      exact hsr.trans_eq (by ring)
    have hV_bd : Real.sqrt (∑ l ∈ Lset, V l ^ 2) ≤
        (2 : ℝ) ^ (1 + 1 / q') * ((∫⁻ s : ℝ, ψ s ^ q').toReal) ^ (1 / q') * 2 := by
      have h1 := hbucket_L2 K B lk
        (fun k hk => ENNReal.toReal_pos (Finset.mem_filter.mp hk).2 (hBfin k).ne)
        (fun _ _ => rfl)
      have hsum_le : ∑ k ∈ K, ((2 : ℝ) ^ (k + 1)) ^ q' * (volume (B k)).toReal ≤
          (2 : ℝ) ^ q' * (∫⁻ s : ℝ, ψ s ^ q').toReal := by
        have hdisj : Set.PairwiseDisjoint (K : Set ℤ) B := fun k1 _ k2 _ hne =>
          Set.disjoint_left.mpr fun x h1 h2 => by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (2 : ℝ) ^ (k1 + 1) ≤ (2 : ℝ) ^ k2 :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              linarith [h1.2.2.2, h2.2.2.1]
            · have : (2 : ℝ) ^ (k2 + 1) ≤ (2 : ℝ) ^ k1 :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              linarith [h2.2.2.2, h1.2.2.1]
        have hle_e : ENNReal.ofReal (∑ k ∈ K, ((2 : ℝ) ^ k) ^ q' * (volume (B k)).toReal) ≤
            ∫⁻ s : ℝ, ψ s ^ q' := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
          have heq : ∑ k ∈ K, ENNReal.ofReal (((2 : ℝ) ^ k) ^ q' * (volume (B k)).toReal) =
              ∫⁻ s : ℝ, ∑ k ∈ K,
                (B k).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ k) ^ q')) s := by
            rw [lintegral_finsetSum K fun k _ => measurable_const.indicator (hBm k)]
            exact Finset.sum_congr rfl fun k _ => by
              rw [lintegral_indicator (hBm k), setLIntegral_const,
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hBfin k).ne]
          rw [heq]
          refine lintegral_mono fun s => ?_
          by_cases hs : ∃ k ∈ K, s ∈ B k
          · obtain ⟨k0, hk0, hsk0⟩ := hs
            rw [Finset.sum_eq_single k0
              (fun k hk hne => Set.indicator_of_notMem
                (fun hsk => (hdisj hk0 hk hne.symm).le_bot ⟨hsk0, hsk⟩) _)
              (fun h => absurd hk0 h), Set.indicator_of_mem hsk0]
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq'_pos.le,
              ← ENNReal.ofReal_toReal hsk0.2.1]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsk0.2.2.1) hq'_pos.le
          · push Not at hs
            rw [Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (hs k hk) _]
            exact zero_le
        have hle_r := (ENNReal.toReal_mono hψfin.ne hle_e).trans_eq'
          (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity))
        calc ∑ k ∈ K, ((2 : ℝ) ^ (k + 1)) ^ q' * (volume (B k)).toReal
            = (2 : ℝ) ^ q' * ∑ k ∈ K, ((2 : ℝ) ^ k) ^ q' * (volume (B k)).toReal := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
                Real.mul_rpow (by positivity) (by norm_num)]; ring
          _ ≤ (2 : ℝ) ^ q' * (∫⁻ s : ℝ, ψ s ^ q').toReal :=
              mul_le_mul_of_nonneg_left hle_r (by positivity)
      have hsr := Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum_le (by positivity))
        (by positivity)))
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel₀ _ hq'_pos.ne',
        Real.rpow_two,
        show Real.sqrt ((2 : ℝ) ^ 2 * (∫⁻ s : ℝ, ψ s ^ q').toReal ^ (2 / q')) =
          2 * ((∫⁻ s : ℝ, ψ s ^ q').toReal) ^ (1 / q') by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
            show (2 / q') = (1 / q') * 2 by ring,
            Real.rpow_mul ENNReal.toReal_nonneg, Real.rpow_two,
            Real.sqrt_sq (by positivity)]] at hsr
      exact hsr.trans_eq (by ring)
    refine hLHS_le.trans ?_
    have hcomb_r :
        C0 * (2 : ℝ) ^ (1 / q) *
          ∑ j ∈ J, ∑ k ∈ K, a j * b k * (2 : ℝ) ^ (-(|(lk k - mj j : ℤ)| : ℝ) / q) ≤
        hlsConst α * ((∫⁻ t : ℝ, φ t ^ q').toReal) ^ (1 / q') *
          ((∫⁻ s : ℝ, ψ s ^ q').toReal) ^ (1 / q') := by
      rw [hsum_bucket]
      have hUV : Real.sqrt (∑ m ∈ Mset, U m ^ 2) * Real.sqrt (∑ l ∈ Lset, V l ^ 2) ≤
          4 * ((2 : ℝ) ^ (1 + 1 / q')) ^ 2 *
            ((∫⁻ t : ℝ, φ t ^ q').toReal) ^ (1 / q') *
            ((∫⁻ s : ℝ, ψ s ^ q').toReal) ^ (1 / q') := by
        exact (mul_le_mul hU_bd hV_bd (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
      calc _ ≤ C0 * (2 : ℝ) ^ (1 / q) *
              (((1 + ρ) / (1 - ρ)) *
                (Real.sqrt (∑ m ∈ Mset, U m ^ 2) * Real.sqrt (∑ l ∈ Lset, V l ^ 2))) := by
            have := hdiag_bd
            have hmul := mul_le_mul_of_nonneg_left this
              (by positivity : 0 ≤ C0 * (2 : ℝ) ^ (1 / q))
            linarith
        _ ≤ C0 * (2 : ℝ) ^ (1 / q) *
              (((1 + ρ) / (1 - ρ)) *
                (4 * ((2 : ℝ) ^ (1 + 1 / q')) ^ 2 *
                  ((∫⁻ t : ℝ, φ t ^ q').toReal) ^ (1 / q') *
                  ((∫⁻ s : ℝ, ψ s ^ q').toReal) ^ (1 / q'))) := by
            have hrho_nn : 0 ≤ (1 + ρ) / (1 - ρ) := div_nonneg (by linarith) (by linarith)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hUV hrho_nn) (by positivity)
        _ = hlsConst α * ((∫⁻ t : ℝ, φ t ^ q').toReal) ^ (1 / q') *
              ((∫⁻ s : ℝ, ψ s ^ q').toReal) ^ (1 / q') := by
            unfold hlsConst; dsimp only [C0, q, q', ρ]; ring
    refine (ENNReal.ofReal_le_ofReal hcomb_r).trans_eq ?_
    rw [ENNReal.ofReal_mul (by
          exact mul_nonneg (hlsConst_pos hα0 hα1).le (by positivity)),
      ENNReal.ofReal_mul (hlsConst_pos hα0 hα1).le,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hφfin.ne, ENNReal.ofReal_toReal hψfin.ne]
  -- Extend from `SimpleFunc` to all measurable `f, g : ℝ → ℝ≥0∞` via `SimpleFunc.eapprox` + MCT.
  have hmono_f : Monotone (SimpleFunc.eapprox f) := SimpleFunc.monotone_eapprox f
  have hmono_g : Monotone (SimpleFunc.eapprox g) := SimpleFunc.monotone_eapprox g
  by_cases hfin_f : ∫⁻ t : ℝ, f t ^ q' = ∞
  · by_cases hzero_g : ∫⁻ s : ℝ, g s ^ q' = 0
    · have hg0 : g =ᵐ[volume] 0 := by
        have := (lintegral_eq_zero_iff (hg.pow_const q')).mp hzero_g
        filter_upwards [this] with s hs
        by_contra hne
        exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) hq'_pos.le).ne' hs
      have : ∫⁻ t : ℝ, ∫⁻ s : ℝ, f t * ENNReal.ofReal (|t - s| ^ (-α)) * g s = 0 := by
        refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
        · exact (Measurable.lintegral_prod_right'
            (((hf.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp
              (((continuous_fst.sub continuous_snd).abs.measurable).pow_const (-α)))).mul
              (hg.comp measurable_snd))).aemeasurable
        · exact Eventually.of_forall fun t => lintegral_eq_zero_iff'
            (((measurable_const.mul (ENNReal.measurable_ofReal.comp
              (((continuous_const.sub continuous_id).abs.measurable).pow_const (-α)))).mul
                hg).aemeasurable)
            |>.mpr (hg0.mono fun s hs => by simp [hs])
      rw [this]; exact zero_le
    · have hg_rpow_ne : (∫⁻ s : ℝ, g s ^ q') ^ (1 / q') ≠ 0 := by
        by_cases ht : ∫⁻ s : ℝ, g s ^ q' = ∞
        · rw [ht, ENNReal.top_rpow_of_pos (by positivity : 0 < 1 / q')]
          exact ENNReal.top_ne_zero
        · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hzero_g) ht).ne'
      rw [hfin_f, ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hlsConst_pos hα0 hα1)).ne',
        ENNReal.top_mul hg_rpow_ne]
      exact le_top
  by_cases hfin_g : ∫⁻ s : ℝ, g s ^ q' = ∞
  · by_cases hzero_f : ∫⁻ t : ℝ, f t ^ q' = 0
    · have hf0 : f =ᵐ[volume] 0 := by
        have := (lintegral_eq_zero_iff (hf.pow_const q')).mp hzero_f
        filter_upwards [this] with t ht
        by_contra hne
        exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) hq'_pos.le).ne' ht
      have : ∫⁻ t : ℝ, ∫⁻ s : ℝ, f t * ENNReal.ofReal (|t - s| ^ (-α)) * g s = 0 :=
        (lintegral_eq_zero_iff' (Measurable.lintegral_prod_right'
          (((hf.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp
            (((continuous_fst.sub continuous_snd).abs.measurable).pow_const (-α)))).mul
            (hg.comp measurable_snd))).aemeasurable).mpr
          (hf0.mono fun t ht => by simp [ht])
      rw [this]; exact zero_le
    · rw [hfin_g, ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.mul_top (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hlsConst_pos hα0 hα1)).ne'
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hzero_f) hfin_f).ne').ne']
      exact le_top
  have heapprox_le_f : ∀ m t, SimpleFunc.eapprox f m t ≤ f t := fun m t => by
    rw [← SimpleFunc.iSup_eapprox_apply hf t]; exact le_iSup (fun m => SimpleFunc.eapprox f m t) m
  have heapprox_le_g : ∀ m s, SimpleFunc.eapprox g m s ≤ g s := fun m s => by
    rw [← SimpleFunc.iSup_eapprox_apply hg s]; exact le_iSup (fun m => SimpleFunc.eapprox g m s) m
  have hsup : ∫⁻ t : ℝ, ∫⁻ s : ℝ, f t * ENNReal.ofReal (|t - s| ^ (-α)) * g s =
      ⨆ m : ℕ, ∫⁻ t : ℝ, ∫⁻ s : ℝ,
        SimpleFunc.eapprox f m t * ENNReal.ofReal (|t - s| ^ (-α)) *
          SimpleFunc.eapprox g m s := by
    have hinner : ∀ t : ℝ,
        ∫⁻ s : ℝ, f t * ENNReal.ofReal (|t - s| ^ (-α)) * g s =
          ⨆ m : ℕ, ∫⁻ s : ℝ,
            SimpleFunc.eapprox f m t * ENNReal.ofReal (|t - s| ^ (-α)) *
              SimpleFunc.eapprox g m s := fun t => by
      have hm : Monotone (fun m : ℕ => fun s : ℝ =>
          SimpleFunc.eapprox f m t * ENNReal.ofReal (|t - s| ^ (-α)) *
            SimpleFunc.eapprox g m s) := fun m1 m2 h s =>
        mul_le_mul' (mul_le_mul_left (hmono_f h t) _) (hmono_g h s)
      rw [← lintegral_iSup
        (f := fun m s =>
          SimpleFunc.eapprox f m t * ENNReal.ofReal (|t - s| ^ (-α)) *
            SimpleFunc.eapprox g m s)
        (fun m => (measurable_const.mul (ENNReal.measurable_ofReal.comp
          (((continuous_const.sub continuous_id).abs.measurable).pow_const (-α)))).mul
        (SimpleFunc.eapprox g m).measurable) hm]
      refine lintegral_congr_ae (Eventually.of_forall fun s => ?_)
      have h1 := SimpleFunc.iSup_eapprox_apply hf t
      have h2 := SimpleFunc.iSup_eapprox_apply hg s
      refine le_antisymm ?_ (iSup_le fun m =>
        mul_le_mul' (mul_le_mul_left (heapprox_le_f m t) _)
          (heapprox_le_g m s))
      dsimp only
      rw [← h1, ← h2]
      calc (⨆ m, SimpleFunc.eapprox f m t) * ENNReal.ofReal (|t - s| ^ (-α)) *
            (⨆ m, SimpleFunc.eapprox g m s)
          = ⨆ m1, ⨆ m2, SimpleFunc.eapprox f m1 t * ENNReal.ofReal (|t - s| ^ (-α)) *
              SimpleFunc.eapprox g m2 s := by
            rw [ENNReal.iSup_mul, ENNReal.iSup_mul]
            refine iSup_congr fun m1 => by rw [ENNReal.mul_iSup]
        _ ≤ _ := iSup₂_le fun m1 m2 => le_iSup_of_le (max m1 m2)
            (mul_le_mul' (mul_le_mul_left (hmono_f (le_max_left _ _) t) _)
              (hmono_g (le_max_right _ _) s))
    simp_rw [hinner]
    exact lintegral_iSup (fun m => Measurable.lintegral_prod_right'
      ((((SimpleFunc.eapprox f m).measurable.comp measurable_fst).mul
        (ENNReal.measurable_ofReal.comp
          (((continuous_fst.sub continuous_snd).abs.measurable).pow_const (-α)))).mul
        ((SimpleFunc.eapprox g m).measurable.comp measurable_snd)))
      (fun m1 m2 h t => lintegral_mono fun s =>
        mul_le_mul' (mul_le_mul_left (hmono_f h t) _) (hmono_g h s))
  rw [hsup]
  refine iSup_le fun m => ?_
  have hf_le : ∫⁻ t : ℝ, SimpleFunc.eapprox f m t ^ q' ≤ ∫⁻ t : ℝ, f t ^ q' :=
    lintegral_mono fun t => ENNReal.rpow_le_rpow (heapprox_le_f m t) hq'_pos.le
  have hg_le : ∫⁻ s : ℝ, SimpleFunc.eapprox g m s ^ q' ≤ ∫⁻ s : ℝ, g s ^ q' :=
    lintegral_mono fun s => ENNReal.rpow_le_rpow (heapprox_le_g m s) hq'_pos.le
  exact (hsimple _ _ (lt_of_le_of_lt hf_le (lt_top_iff_ne_top.mpr hfin_f))
    (lt_of_le_of_lt hg_le (lt_top_iff_ne_top.mpr hfin_g))).trans
    (mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow hf_le (by positivity : 0 ≤ 1 / q')) _)
      (ENNReal.rpow_le_rpow hg_le (by positivity : 0 ≤ 1 / q')))

end HLS1D

end BotgeQuantum2Lean.Dynamics
