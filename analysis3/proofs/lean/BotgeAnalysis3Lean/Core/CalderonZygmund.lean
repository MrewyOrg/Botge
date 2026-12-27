/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.DyadicCubes
public import BotgeAnalysis3Lean.Core.Marcinkiewicz
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Calderón–Zygmund Singular Integrals on `𝕋ⁿ`

Formalizes Theorem 0.4 of Analysis Book Three (`analysis3/docs/botge-analysis3-book.tex`) on
`𝕋ⁿ = UnitAddTorus (Fin n)` with normalized Haar measure `volume`: `HormanderData`,
`czWeakConst`, `czStrongConst`, `cz_weak_one_of_memLp_top`, `cz_weak_one_of_memLp_two`,
`czExtend`, `czExtend_strongType_le_two`, `HormanderData.adjoint`,
`czExtend_strongType_complex`, and `thm_calderon_zygmund`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Topology ComplexConjugate InnerProductSpace
open Filter MeasureTheory Set
namespace BotgeAnalysis3Lean.Core

/-! ### Hörmander singular integral data and constants -/

/-- Data of a Hilbert- or Banach-valued Hörmander singular integral operator on `𝕋ⁿ`:
a bounded `ℂ`-linear operator `op : L²(𝕋ⁿ; ℂ) →L[ℂ] L²(𝕋ⁿ; H)` with `‖op‖ ≤ A`, a kernel
`kernel : 𝕋ⁿ → H` locally integrable away from `0` representing `op` off `supp f` for
`f ∈ L^∞(𝕋ⁿ)`, and the Hörmander integral condition with constant `B`. -/
structure HormanderData (n : ℕ) (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] where
  /-- Bounded linear operator `T : L²(𝕋ⁿ; ℂ) → L²(𝕋ⁿ; H)`. -/
  op : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
    Lp H 2 (volume : Measure (UnitAddTorus (Fin n)))
  /-- Singular kernel `K : 𝕋ⁿ → H` (value at `0` is immaterial). -/
  kernel : UnitAddTorus (Fin n) → H
  /-- Nonnegative `L² → L²` operator norm bound `A`. -/
  A : ℝ
  /-- Nonnegative Hörmander integral bound `B`. -/
  B : ℝ
  /-- Nonnegativity of `A`. -/
  hA : 0 ≤ A
  /-- Nonnegativity of `B`. -/
  hB : 0 ≤ B
  /-- Operator norm estimate `‖T‖_{L² → L²} ≤ A`. -/
  op_norm_le : ‖op‖ ≤ A
  /-- Measurability of the kernel `K`. -/
  kernel_meas : AEStronglyMeasurable kernel volume
  /-- Local integrability of `K` away from `0`. -/
  kernel_loc_int : ∀ δ : ℝ, 0 < δ →
    IntegrableOn kernel {x : UnitAddTorus (Fin n) | δ ≤ torusDist x 0} volume
  /-- Kernel representation `Tf(x) = ∫ K(x - y) f(y) dμ(y)` for a.e. `x ∉ supp f` when
  `f ∈ L^∞(𝕋ⁿ)`. -/
  kernel_repr : ∀ (f : UnitAddTorus (Fin n) → ℂ) (hf : MemLp f ∞ volume),
    ∀ᵐ x ∂(volume.restrict (closure (Function.support f))ᶜ),
      (op ((hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)).toLp f) :
        UnitAddTorus (Fin n) → H) x = ∫ y, f y • kernel (x - y)
  /-- Hörmander condition `sup_{y ≠ 0} ∫_{d(x,0) ≥ 2 d(y,0)} ‖K(x-y) - K(x)‖ ≤ B`. -/
  hormander_cond : ∀ y : UnitAddTorus (Fin n), y ≠ 0 →
    ∫ x in {x : UnitAddTorus (Fin n) | 2 * torusDist y 0 ≤ torusDist x 0},
      ‖kernel (x - y) - kernel x‖ ≤ B

/-- Representative function `𝕋ⁿ → H` of `D.op` applied to `f ∈ L²(𝕋ⁿ; ℂ)`. -/
abbrev HormanderData.eval {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (D : HormanderData n H) {f : UnitAddTorus (Fin n) → ℂ} (hf : MemLp f 2 volume) :
    UnitAddTorus (Fin n) → H :=
  (D.op (hf.toLp f) : UnitAddTorus (Fin n) → H)

/-- Explicit dimension-dependent weak-type `(1, 1)` constant `C_n` in Theorem 0.4. -/
def czWeakConst (n : ℕ) : ℝ :=
  max 1 ((2 : ℝ) ^ (n + 2) + euclideanUnitBallVol n * (Real.sqrt n) ^ n + 4)

/-- Explicit strong-type `(p, p)` constant `C_{n,p}` in Theorem 0.4 (`1 < p < ∞`). -/
def czStrongConst (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  if p = 2 then 1
  else if p < 2 then marcinkiewiczConst 1 2 p * (czWeakConst n) ^ (1 - interpTheta 1 2 p)
  else let q : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 1))
    marcinkiewiczConst 1 2 q * (czWeakConst n) ^ (1 - interpTheta 1 2 q)

theorem czWeakConst_ge_one (n : ℕ) : 1 ≤ czWeakConst n := le_max_left _ _
theorem czWeakConst_pos (n : ℕ) : 0 < czWeakConst n :=
  lt_of_lt_of_le zero_lt_one (czWeakConst_ge_one n)

private theorem conjExp_bounds {p : ℝ≥0∞} (h2lt : (2 : ℝ≥0∞) < p) (hp_top : p < ∞) :
    let q : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 1))
    2 < p.toReal ∧ q.toReal = p.toReal / (p.toReal - 1) ∧ 1 < q ∧ q < 2 ∧
      Real.HolderConjugate p.toReal q.toReal := by
  have hp_r : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by norm_num) hp_top.ne).mpr h2lt
  have hq_r : (ENNReal.ofReal (p.toReal / (p.toReal - 1))).toReal = p.toReal / (p.toReal - 1) :=
    ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))
  refine ⟨hp_r, hq_r,
    by rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) (by linarith)),
        one_lt_div (by linarith)]; linarith,
    by rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff (by norm_num),
        div_lt_iff₀ (by linarith)]; linarith,
    by rw [Real.holderConjugate_iff, hq_r]; exact ⟨by linarith, by field_simp; ring⟩⟩

theorem czStrongConst_pos (n : ℕ) {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ∞) :
    0 < czStrongConst n p := by
  unfold czStrongConst; by_cases hp2 : p = 2
  · simp [hp2]
  · simp only [hp2, ↓reduceIte]; by_cases hlt2 : p < 2
    · simp only [hlt2, ↓reduceIte]
      exact mul_pos (marcinkiewiczConst_pos le_rfl hp₁ hlt2)
        (Real.rpow_pos_of_pos (czWeakConst_pos n) _)
    · simp only [hlt2, ↓reduceIte]
      obtain ⟨_, _, h1q, hq2, _⟩ :=
        conjExp_bounds (lt_of_le_of_ne (not_lt.mp hlt2) (Ne.symm hp2)) hp_top
      exact mul_pos (marcinkiewiczConst_pos le_rfl h1q hq2)
        (Real.rpow_pos_of_pos (czWeakConst_pos n) _)

/-! ### Internal helpers -/

private abbrev Torus (n : ℕ) := UnitAddTorus (Fin n)

private theorem memLp_two_of_top {n : ℕ} {f : Torus n → ℂ} (hf : MemLp f ∞ volume) :
    MemLp f 2 volume := hf.mono_exponent le_top

private theorem czTrunc_memLp_two {n : ℕ} {f : Torus n → ℂ}
    (hf : AEStronglyMeasurable f volume) (k : ℕ) : MemLp (czTrunc f k) 2 volume :=
  memLp_two_of_top (czTrunc_memLp_top hf k)

private theorem volume_torus_univ (n : ℕ) : (volume : Measure (Torus n)) Set.univ = 1 := by
  have h := (DyadicCube.root n).volume_eq; rw [DyadicCube.root_toSet] at h
  simpa [DyadicCube.root] using h

private theorem eLpNorm_two_eq_ofReal_norm {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 (volume : Measure (Torus n))) :
    eLpNorm (u : Torus n → E) 2 volume = ENNReal.ofReal ‖u‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]

private theorem lintegral_eNorm_le_ofReal_norm {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 (volume : Measure (Torus n))) :
    ∫⁻ x, ‖(u : Torus n → E) x‖ₑ ≤ ENNReal.ofReal ‖u‖ := by
  have : IsProbabilityMeasure (volume : Measure (Torus n)) := ⟨volume_torus_univ n⟩
  rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u), ← eLpNorm_two_eq_ofReal_norm]
  exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two

private theorem lintegral_finset_sum_ae {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_norm_sub_tri {n : ℕ} {f g h : Torus n → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (hh : Integrable h volume) :
    ∫ x, ‖g x - h x‖ ≤ (∫ x, ‖f x - g x‖) + ∫ x, ‖f x - h x‖ := by
  have hi1 : Integrable (fun x => ‖f x - g x‖) volume := (hf.sub hg).norm
  have hi2 : Integrable (fun x => ‖f x - h x‖) volume := (hf.sub hh).norm
  rw [← integral_add hi1 hi2]
  refine integral_mono (hg.sub hh).norm (hi1.add hi2) fun x => ?_
  rw [show g x - h x = (f x - h x) - (f x - g x) by ring]
  exact (norm_sub_le _ _).trans_eq (add_comm _ _)

private theorem ae_eq_of_forall_distFunc_sub_eq_zero {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    {f g : Torus n → H}
    (h0 : ∀ ε : ℝ, 0 < ε → distFunc volume (fun x => f x - g x) ε = 0) : f =ᵐ[volume] g := by
  have hunion : {x : Torus n | f x ≠ g x} =
      ⋃ m : ℕ, {x | (1 / ((m : ℝ) + 1)) < ‖f x - g x‖} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hne => exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
      fun ⟨m, hm⟩ heq => by
        rw [heq, sub_self, norm_zero] at hm
        linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]⟩
  rw [Filter.EventuallyEq, ae_iff]; change volume {x : Torus n | f x ≠ g x} = 0
  rw [hunion, measure_iUnion_null_iff]; exact fun m => h0 (1 / ((m : ℝ) + 1)) (by positivity)

private theorem measurePreserving_sub_fst {n : ℕ} :
    MeasurePreserving (fun p : Torus n × Torus n => (p.1 - p.2, p.2))
      ((volume : Measure (Torus n)).prod volume) ((volume : Measure (Torus n)).prod volume) := by
  let μ : Measure (Torus n) := volume
  let e : Torus n × Torus n ≃ᵐ Torus n × Torus n :=
    { toFun := fun p => (p.1 - p.2, p.2), invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by ext <;> simp, right_inv := fun p => by ext <;> simp
      measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
  refine ⟨e.measurable, (Measure.prod_eq (μ := μ) (ν := μ) fun s t hs ht => ?_).symm⟩
  change (Measure.map e (μ.prod μ)) (s ×ˢ t) = μ s * μ t
  rw [Measure.map_apply e.measurable (hs.prod ht),
    Measure.prod_apply_symm ((hs.prod ht).preimage e.measurable)]
  have hswap : ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' (e ⁻¹' (s ×ˢ t))) ∂μ = ∫⁻ _ in t, μ s ∂μ := by
    rw [← lintegral_indicator ht]; refine lintegral_congr fun y => ?_; by_cases hy : y ∈ t
    · rw [Set.indicator_of_mem hy, show (fun x => (x, y)) ⁻¹' (e ⁻¹' (s ×ˢ t)) =
          (fun x => x - y) ⁻¹' s from by ext x; simp [e, hy]]
      exact (measurePreserving_sub_right μ y).measure_preimage hs.nullMeasurableSet
    · rw [Set.indicator_of_notMem hy,
        show (fun x => (x, y)) ⁻¹' (e ⁻¹' (s ×ˢ t)) = ∅ from by ext x; simp [e, hy], measure_empty]
  rw [hswap, setLIntegral_const]

private theorem measurableSet_torusDist_ge {n : ℕ} (r : ℝ) :
    MeasurableSet {x : Torus n | r ≤ torusDist x 0} :=
  (isClosed_le continuous_const
    ((continuous_torusNorm n).comp (continuous_id.sub continuous_const))).measurableSet

private theorem distFunc_tendsto_zero_of_ae_tendsto {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    {u : ℕ → Torus n → H} {v : Torus n → H}
    (hu : ∀ m, AEStronglyMeasurable (u m) volume) (hv : AEStronglyMeasurable v volume)
    (htend : ∀ᵐ x : Torus n, Filter.Tendsto (fun m => u m x) Filter.atTop (𝓝 (v x)))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun m => distFunc volume (fun x => u m x - v x) ε) Filter.atTop (𝓝 0) := by
  let u' : ℕ → Torus n → H := fun m => (hu m).mk (u m); let v' : Torus n → H := hv.mk v
  have hmeas_d : ∀ m, Measurable (fun x => ‖u' m x - v' x‖) := fun m =>
    ((hu m).stronglyMeasurable_mk.sub hv.stronglyMeasurable_mk).norm.measurable
  have htend' : ∀ᵐ x : Torus n, Filter.Tendsto (fun m => u' m x) Filter.atTop (𝓝 (v' x)) := by
    filter_upwards [htend, hv.ae_eq_mk, ae_all_iff.mpr fun m => (hu m).ae_eq_mk] with x hx hvx hux
    dsimp only [u', v']; rw [← hvx]; exact hx.congr fun m => hux m
  have h1 : Filter.Tendsto (fun m => ∫⁻ x, (Set.Ioi ε).indicator (1 : ℝ → ℝ≥0∞) ‖u' m x - v' x‖)
      Filter.atTop (𝓝 (∫⁻ _x : Torus n, (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞))
      (fun m => (measurable_const.indicator measurableSet_Ioi).comp (hmeas_d m))
      (fun m => Eventually.of_forall fun x => by
        dsimp only; by_cases h : ‖u' m x - v' x‖ ∈ Set.Ioi ε <;>
          [rw [Set.indicator_of_mem h]; rw [Set.indicator_of_notMem h]] <;> simp)
      (by simp) ?_
    filter_upwards [htend'] with x hx
    have hnorm : Filter.Tendsto (fun m => ‖u' m x - v' x‖) Filter.atTop (𝓝 0) := by
      simpa using (hx.sub (tendsto_const_nhds (x := v' x))).norm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnorm.eventually (Iio_mem_nhds hε)] with m hm
    exact (Set.indicator_of_notMem (not_lt.mpr hm.le) _).symm
  rw [lintegral_zero] at h1; refine h1.congr fun m => ?_
  rw [distFunc_congr_ae (by filter_upwards [(hu m).ae_eq_mk, hv.ae_eq_mk] with x h1 h2; rw [h1, h2])
    ε, distFunc, ← lintegral_indicator_one (s := {x | ε < ‖u' m x - v' x‖})
      (measurableSet_Ioi.preimage (hmeas_d m))]
  exact lintegral_congr fun x => by
    by_cases h : ε < ‖u' m x - v' x‖ <;> simp [Set.indicator, Set.mem_Ioi, h]

section HormanderOps

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

private theorem op_eLpNorm_two_le (D : HormanderData n H)
    (u : Lp ℂ 2 (volume : Measure (Torus n))) :
    eLpNorm (D.op u : Torus n → H) 2 volume ≤
      ENNReal.ofReal D.A * eLpNorm (u : Torus n → ℂ) 2 volume := by
  rw [eLpNorm_two_eq_ofReal_norm, eLpNorm_two_eq_ofReal_norm, ← ENNReal.ofReal_mul D.hA]
  exact ENNReal.ofReal_le_ofReal ((D.op.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right D.op_norm_le (norm_nonneg u)))

private theorem kernel_sub_aestronglyMeasurable (D : HormanderData n H) :
    AEStronglyMeasurable (fun p : Torus n × Torus n => D.kernel (p.1 - p.2))
      ((volume : Measure (Torus n)).prod volume) :=
  (D.kernel_meas.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
    measurePreserving_sub_fst.quasiMeasurePreserving

/-! ### Step 1: Bad-cube Hörmander estimate -/

private theorem lintegral_hormander_diff_le (D : HormanderData n H) {y : Torus n} (hy : y ≠ 0) :
    ∫⁻ x in {x : Torus n | 2 * torusDist y 0 ≤ torusDist x 0},
        ‖D.kernel (x - y) - D.kernel x‖ₑ ≤ ENNReal.ofReal D.B := by
  let S : Set (Torus n) := {x | 2 * torusDist y 0 ≤ torusDist x 0}
  have hy_pos : 0 < torusDist y 0 :=
    lt_of_le_of_ne (torusDist_nonneg y 0) (fun h => hy (torusDist_eq_zero.mp h.symm))
  have h2 : IntegrableOn (fun x => D.kernel (x - y)) S volume := by
    have hsub : (fun x => x - y) '' S ⊆ {u : Torus n | torusDist y 0 ≤ torusDist u 0} := by
      rintro _ ⟨x, hx, rfl⟩; simp only [S, Set.mem_ofPred_eq] at hx ⊢
      have hxy : torusDist x y = torusDist (x - y) 0 := by simp [torusDist]
      linarith [torusDist_triangle x y 0]
    have hpre : (fun x => x - y) ⁻¹' ((fun x => x - y) '' S) = S := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨z, hz, hzx⟩ => by
        rwa [← show z = x by simpa using congrArg (· + y) hzx], fun hx => ⟨x, hx, rfl⟩⟩
    have hcomp := ((measurePreserving_sub_right (volume : Measure (Torus n))
      y).integrableOn_comp_preimage (MeasurableEquiv.subRight y).measurableEmbedding
      (f := D.kernel)).mpr ((D.kernel_loc_int (torusDist y 0) hy_pos).mono_set hsub)
    rwa [hpre] at hcomp
  have hint : IntegrableOn (fun x => D.kernel (x - y) - D.kernel x) S volume :=
    h2.sub (D.kernel_loc_int (2 * torusDist y 0) (by positivity))
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
  exact ENNReal.ofReal_le_ofReal (D.hormander_cond y hy)

private theorem cz_bad_cube_lintegral_le (D : HormanderData n H) (hn : 0 < n)
    {f : Torus n → ℂ} (hf : MemLp f ∞ volume) (Q : DyadicCube n) :
    let hb : MemLp (czBad f Q) ∞ volume :=
      (hf.sub (memLp_const (cubeAvg f Q))).indicator Q.measurableSet.nullMeasurableSet
    ∫⁻ x in (torusBall Q.center (2 * Q.halfDiam))ᶜ,
      ‖D.eval (hb.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)) x‖ₑ ≤
      ENNReal.ofReal (D.B * ∫ y, ‖czBad f Q y‖) := by
  intro hb
  have hr_pos : 0 < Q.halfDiam := by
    unfold DyadicCube.halfDiam
    have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn); have := Q.sideLength_pos; positivity
  let Qstar : Set (Torus n) := torusBall Q.center (2 * Q.halfDiam)
  have hsub_compl : Qstarᶜ ⊆ (closure (Function.support (czBad f Q)))ᶜ := by
    intro x hx hcl
    have hx_le : torusDist x Q.center ≤ Q.halfDiam :=
      closure_minimal ((czBad_support_subset f Q).trans fun _ hy => Q.dist_center_le hy)
        (isClosed_torusClosedBall Q.center Q.halfDiam) hcl
    have hx_ge : 2 * Q.halfDiam ≤ torusDist x Q.center := not_lt.mp hx
    linarith
  have hrepr := ae_restrict_of_ae_restrict_of_subset hsub_compl (D.kernel_repr (czBad f Q) hb)
  have hcancel : ∀ x ∈ Qstarᶜ, ∫ y, czBad f Q y • D.kernel (x - y) =
      ∫ y in Q.toSet, czBad f Q y • (D.kernel (x - y) - D.kernel (x - Q.center)) := by
    intro x hx
    have hx_ge : 2 * Q.halfDiam ≤ torusDist x Q.center := not_lt.mp hx
    have hzero : ∫ y, czBad f Q y • D.kernel (x - Q.center) = 0 := by
      rw [integral_smul_const, czBad_integral_univ_eq_zero
        (memLp_one_iff_integrable.mp (hf.mono_exponent le_top)) Q, zero_smul]
    have hint1 : Integrable (fun y => czBad f Q y • D.kernel (x - y)) volume := by
      rw [show (fun y => czBad f Q y • D.kernel (x - y)) =
          Q.toSet.indicator (fun y => czBad f Q y • D.kernel (x - y)) from funext fun y => by
            by_cases hy : y ∈ Q.toSet <;> simp [hy, czBad],
        integrable_indicator_iff Q.measurableSet]
      have hK_int : IntegrableOn (fun y => D.kernel (x - y)) Q.toSet volume := by
        have hsub : (fun y => x - y) '' Q.toSet ⊆ {u : Torus n | Q.halfDiam ≤ torusDist u 0} := by
          rintro _ ⟨y, hy, rfl⟩; simp only [Set.mem_ofPred_eq]
          have hxy : torusDist x y = torusDist (x - y) 0 := by simp [torusDist]
          linarith [torusDist_triangle x y Q.center, Q.dist_center_le hy]
        have hmp : MeasurePreserving (fun y : Torus n => x - y) volume volume := by
          rw [show (fun y : Torus n => x - y) = (fun z => x + z) ∘ Neg.neg from
            funext fun y => sub_eq_add_neg x y]
          exact (measurePreserving_add_left (volume : Measure (Torus n)) x).comp
            (Measure.measurePreserving_neg volume)
        have heq_pre : (fun y => x - y) ⁻¹' ((fun y => x - y) '' Q.toSet) = Q.toSet := by
          ext y; simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun ⟨z, hz, hzy⟩ => by
            rwa [← show z = y by simpa [sub_sub_cancel] using congrArg (fun w => x - w) hzy],
            fun hy => ⟨y, hy, rfl⟩⟩
        have hcomp := (hmp.integrableOn_comp_preimage
          (MeasurableEquiv.subLeft x).measurableEmbedding (f := D.kernel)).mpr
          ((D.kernel_loc_int Q.halfDiam hr_pos).mono_set hsub)
        rwa [heq_pre] at hcomp
      refine (hK_int.norm.const_mul (eLpNorm (czBad f Q) ∞ volume).toReal).mono'
        (hb.aestronglyMeasurable.restrict.smul hK_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_of_ae (ae_le_eLpNormEssSup (f := czBad f Q) (μ := volume))]
        with y hy
      rw [← eLpNorm_exponent_top hb.aestronglyMeasurable] at hy; rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [toReal_eNorm] using ENNReal.toReal_mono hb.eLpNorm_ne_top hy) (norm_nonneg _)
    have hint2 := (memLp_one_iff_integrable.mp (hb.mono_exponent le_top)).smul_const
      (D.kernel (x - Q.center))
    rw [show ∫ y, czBad f Q y • D.kernel (x - y) =
        ∫ y, czBad f Q y • (D.kernel (x - y) - D.kernel (x - Q.center)) from by
      simp_rw [smul_sub]; rw [integral_sub hint1 hint2, hzero, sub_zero],
      ← integral_indicator Q.measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      by_cases hy : y ∈ Q.toSet <;> simp [hy, czBad])
  have hpoint : ∫⁻ x in Qstarᶜ, ‖D.eval (hb.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)) x‖ₑ ≤
      ∫⁻ x in Qstarᶜ, ∫⁻ y in Q.toSet,
        ‖czBad f Q y‖ₑ * ‖D.kernel (x - y) - D.kernel (x - Q.center)‖ₑ :=
    lintegral_mono_ae (by
      filter_upwards [hrepr, ae_restrict_mem (measurableSet_torusBall Q.center _).compl]
        with x hx hx_mem
      dsimp only [HormanderData.eval]; rw [hx, hcancel x hx_mem]
      exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
        (lintegral_congr fun _ => eNorm_smul _ _))
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun x y : Torus n =>
        ‖czBad f Q y‖ₑ * ‖D.kernel (x - y) - D.kernel (x - Q.center)‖ₑ)
      ((volume.restrict Qstarᶜ).prod (volume.restrict Q.toSet)) :=
    ((hb.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
      ((kernel_sub_aestronglyMeasurable D).sub ((D.kernel_meas.comp_quasiMeasurePreserving
        (measurePreserving_sub_right (volume : Measure (Torus n)) Q.center).quasiMeasurePreserving
        ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).eNorm).mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hinner : ∀ y ∈ Q.toSet,
      ∫⁻ x in Qstarᶜ, ‖D.kernel (x - y) - D.kernel (x - Q.center)‖ₑ ≤ ENNReal.ofReal D.B := by
    intro y hy
    let T : Set (Torus n) := {u | 2 * Q.halfDiam ≤ torusDist u 0}
    rw [show Qstarᶜ = (fun x => x - Q.center) ⁻¹' T from by
      ext x; simp [T, Qstar, torusBall, torusDist],
      show (∫⁻ x in (fun x => x - Q.center) ⁻¹' T,
          ‖D.kernel (x - y) - D.kernel (x - Q.center)‖ₑ) =
        ∫⁻ u in T, ‖D.kernel (u - (y - Q.center)) - D.kernel u‖ₑ from by
      simpa [sub_sub_sub_cancel_right] using
        (measurePreserving_sub_right (volume : Measure (Torus n))
          Q.center).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.subRight Q.center).measurableEmbedding
          (fun u => ‖D.kernel (u - (y - Q.center)) - D.kernel u‖ₑ) T]
    by_cases hyc : y - Q.center = 0
    · simp [hyc]
    · refine (lintegral_mono_set fun u hu => ?_).trans (lintegral_hormander_diff_le D hyc)
      simp only [T, Set.mem_ofPred_eq] at hu ⊢
      linarith [show torusDist (y - Q.center) 0 ≤ Q.halfDiam by
        simpa [torusDist] using Q.dist_center_le hy]
  calc ∫⁻ x in Qstarᶜ, ‖D.eval (hb.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)) x‖ₑ
      ≤ ∫⁻ y in Q.toSet, ‖czBad f Q y‖ₑ *
          ∫⁻ x in Qstarᶜ, ‖D.kernel (x - y) - D.kernel (x - Q.center)‖ₑ :=
        (hpoint.trans_eq (lintegral_lintegral_swap hmeas_prod)).trans_eq
          (lintegral_congr fun y => lintegral_const_mul'' _
            (((D.kernel_meas.comp_quasiMeasurePreserving
              (measurePreserving_sub_right volume y).quasiMeasurePreserving).sub
              (D.kernel_meas.comp_quasiMeasurePreserving (measurePreserving_sub_right volume
                Q.center).quasiMeasurePreserving)).eNorm.restrict))
    _ ≤ ∫⁻ y in Q.toSet, ENNReal.ofReal D.B * ‖czBad f Q y‖ₑ :=
        setLIntegral_mono_ae' Q.measurableSet (Eventually.of_forall fun y hy => by
          rw [mul_comm (ENNReal.ofReal D.B)]; gcongr; exact hinner y hy)
    _ = ENNReal.ofReal (D.B * ∫ y, ‖czBad f Q y‖) := by
        rw [lintegral_const_mul'' _ hb.aestronglyMeasurable.eNorm.restrict,
          ENNReal.ofReal_mul D.hB, ofReal_integral_norm_eq_lintegral_eNorm
            (memLp_one_iff_integrable.mp (hb.mono_exponent le_top))]
        congr 1; rw [← lintegral_indicator Q.measurableSet]
        exact lintegral_congr fun y => by by_cases hy : y ∈ Q.toSet <;> simp [hy, czBad]

/-! ### Step 2: Weak-type `(1, 1)` bound on `L^∞` and `L²` -/

/-- Weak-type `(1, 1)` estimate for `D.op` on `L^∞(𝕋ⁿ; ℂ)` with constant
`czWeakConst n * (A + B)`. -/
theorem cz_weak_one_of_memLp_top (D : HormanderData n H) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : MemLp f ∞ volume) {lam : ℝ} (hlam : 0 < lam) :
    distFunc volume (D.eval (hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞))) lam ≤
      ENNReal.ofReal (czWeakConst n * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
  have hf1 : Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent le_top)
  have hf2 : MemLp f 2 volume := memLp_two_of_top hf
  have hInt_nn : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg fun _ => norm_nonneg _
  have hω_nn : 0 ≤ euclideanUnitBallVol n := (euclideanUnitBallVol_pos n).le
  by_cases hAB0 : D.A + D.B = 0
  · have hop0 : D.op = 0 := norm_le_zero_iff.mp (by linarith [D.hA, D.hB, D.op_norm_le])
    change distFunc volume (D.op (hf2.toLp f) : Torus n → H) lam ≤ _
    rw [hop0, zero_apply, distFunc_congr_ae (Lp.coeFn_zero H 2 volume) lam,
      distFunc_zero volume hlam.le]; exact bot_le
  have hAB : 0 < D.A + D.B := lt_of_le_of_ne (add_nonneg D.hA D.hB) (Ne.symm hAB0)
  let α : ℝ := (D.A + D.B)⁻¹; have hα : 0 < α := inv_pos.mpr hAB
  by_cases hsmall : α * lam ≤ ∫ y, ‖f y‖
  · have h1 : 1 ≤ (D.A + D.B) * (∫ y, ‖f y‖) / lam := by
      rw [one_le_div hlam]; have := mul_le_mul_of_nonneg_left hsmall hAB.le
      rwa [← mul_assoc, mul_inv_cancel₀ hAB.ne', one_mul] at this
    refine ((measure_mono (Set.subset_univ _)).trans_eq (volume_torus_univ n)).trans ?_
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_; have := czWeakConst_ge_one n
    nlinarith [show czWeakConst n * (D.A + D.B) * (∫ y, ‖f y‖) / lam =
      czWeakConst n * ((D.A + D.B) * (∫ y, ‖f y‖) / lam) by ring]
  have ht : ∫ y, ‖f y‖ < α * lam := not_le.mp hsmall
  let t : ℝ := α * lam; have ht_pos : 0 < t := mul_pos hα hlam
  let cubes := {Q : DyadicCube n // IsCZCube f t Q}
  let g : Torus n → ℂ := czGood f t; let b : Torus n → ℂ := f - g
  have hg_top : MemLp g ∞ volume := memLp_top_of_bound (czGood_aestronglyMeasurable hf1 t)
    ((2 : ℝ) ^ n * t) (czGood_ae_norm_le hf1 ht)
  have hg2 : MemLp g 2 volume := memLp_two_of_top hg_top
  have hb2 : MemLp b 2 volume := memLp_two_of_top (hf.sub hg_top)
  have hT_split : ∀ᵐ x : Torus n, ‖D.eval hf2 x‖ ≤ ‖D.eval hg2 x‖ + ‖D.eval hb2 x‖ := by
    change ∀ᵐ x : Torus n, ‖(D.op (hf2.toLp f) : Torus n → H) x‖ ≤ _
    rw [show hf2.toLp f = hg2.toLp g + hb2.toLp b from by
      rw [← MemLp.toLp_add hg2 hb2]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ => by simp [b]), map_add]
    filter_upwards [Lp.coeFn_add (D.op (hg2.toLp g)) (D.op (hb2.toLp b))] with x hx
    rw [hx, Pi.add_apply]; exact norm_add_le _ _
  have hgood : distFunc volume (D.eval hg2) (lam / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n + 2) * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
    have hL2_g : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((2 : ℝ) ^ n * t * ∫ y, ‖f y‖) := by
      calc ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ n * t) * ∫⁻ x, ‖g x‖ₑ :=
            (lintegral_mono_ae (by
              filter_upwards [czGood_ae_norm_le hf1 ht] with x hx
              rw [ENNReal.rpow_two, sq]; gcongr; rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal hx)).trans_eq
              (lintegral_const_mul'' _ hg_top.aestronglyMeasurable.eNorm)
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * t * ∫ y, ‖f y‖) := by
            rw [← ofReal_integral_norm_eq_lintegral_eNorm (czGood_integrable hf1 ht),
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (czGood_l1_le hf1 ht) (by positivity))
    have heLp_sq : eLpNorm (D.eval hg2) 2 volume ^ (2 : ℝ) ≤
        ENNReal.ofReal (D.A ^ 2 * ((2 : ℝ) ^ n * t * ∫ y, ‖f y‖)) := by
      have hop := op_eLpNorm_two_le D (hg2.toLp g); rw [eLpNorm_congr_ae hg2.coeFn_toLp] at hop
      have hg_sq : eLpNorm g 2 volume ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hg_top.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
      calc eLpNorm (D.eval hg2) 2 volume ^ (2 : ℝ)
          ≤ ENNReal.ofReal D.A ^ (2 : ℝ) * eLpNorm g 2 volume ^ (2 : ℝ) := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; gcongr
        _ ≤ ENNReal.ofReal (D.A ^ 2 * ((2 : ℝ) ^ n * t * ∫ y, ‖f y‖)) := by
            rw [hg_sq, ENNReal.rpow_two, ← ENNReal.ofReal_pow D.hA,
              ENNReal.ofReal_mul (sq_nonneg D.A)]; gcongr
    have hA_le : D.A ^ 2 * α ≤ D.A + D.B := by
      have : D.A * α ≤ 1 := by dsimp [α]; rw [mul_inv_le_iff₀ hAB]; linarith [D.hB]
      nlinarith [D.hA, D.hB]
    have hcheb := distFunc_le_chebyshev (p := 2) (by norm_num) (by norm_num) (half_pos hlam)
      (f := D.eval hg2) (μ := volume)
    calc distFunc volume (D.eval hg2) (lam / 2)
        ≤ eLpNorm (D.eval hg2) 2 volume ^ (2 : ℝ) / ENNReal.ofReal ((lam / 2) ^ 2) :=
          (by simpa using hcheb : _ ≤ (eLpNorm (D.eval hg2) 2 volume /
            ENNReal.ofReal (lam / 2)) ^ (2 : ℝ)).trans_eq (by
              rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two, ENNReal.rpow_two,
                ← ENNReal.ofReal_pow (half_pos hlam).le])
      _ ≤ ENNReal.ofReal (D.A ^ 2 * ((2 : ℝ) ^ n * t * ∫ y, ‖f y‖) / (lam / 2) ^ 2) := by
          rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos (half_pos hlam))]; gcongr
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 2) * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show D.A ^ 2 * ((2 : ℝ) ^ n * t * ∫ y, ‖f y‖) / (lam / 2) ^ 2 =
            (2 : ℝ) ^ (n + 2) * (D.A ^ 2 * α) * (∫ y, ‖f y‖) / lam from by
            dsimp [t]; rw [pow_add]; field_simp]; gcongr
  have hbad : distFunc volume (D.eval hb2) (lam / 2) ≤
      ENNReal.ofReal ((euclideanUnitBallVol n * (Real.sqrt n) ^ n + 4) *
        (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
    cases n with
    | zero =>
      have hempty : IsEmpty cubes := ⟨fun Q => by
        have havg : cubeAbsAvg f Q.1 = ∫ y, ‖f y‖ := by
          rw [cubeAbsAvg, Q.1.volume_real_eq,
            show Q.1.toSet = Set.univ from by ext x; simp [DyadicCube.toSet], Measure.restrict_univ]
          simp
        linarith [Q.2.1]⟩
      have hb0 : b = 0 := funext fun x => by
        simpa [tsum_empty, g, b, sub_eq_zero] using cz_pointwise_decomp f t x
      have htoLp0 : hb2.toLp b = 0 := by
        rw [← MemLp.toLp_zero (p := 2) (μ := (volume : Measure (Torus 0)))]
        exact MemLp.toLp_congr hb2 MemLp.zero (Eventually.of_forall fun x => by simp [hb0])
      change distFunc volume (D.op (hb2.toLp b) : Torus 0 → H) (lam / 2) ≤ _
      rw [htoLp0, map_zero, distFunc_congr_ae (Lp.coeFn_zero H 2 volume) _,
        distFunc_zero volume (half_pos hlam).le]; exact bot_le
    | succ m =>
      classical
      have hn : 0 < m + 1 := Nat.succ_pos m
      have hωm_nn : 0 ≤ euclideanUnitBallVol (m + 1) := (euclideanUnitBallVol_pos (m + 1)).le
      let Ωstar : Set (Torus (m + 1)) := ⋃ Q : cubes, torusBall Q.1.center (2 * Q.1.halfDiam)
      have hΩ_meas : MeasurableSet Ωstar :=
        MeasurableSet.iUnion fun Q => measurableSet_torusBall Q.1.center (2 * Q.1.halfDiam)
      have hΩ_vol : volume Ωstar ≤
          ENNReal.ofReal (euclideanUnitBallVol (m + 1) * (Real.sqrt (↑(m + 1))) ^ (m + 1) *
            (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
        have hterm : ∀ Q : cubes, volume (torusBall Q.1.center (2 * Q.1.halfDiam)) ≤
            ENNReal.ofReal (euclideanUnitBallVol (m + 1) * (Real.sqrt (↑(m + 1))) ^ (m + 1)) *
              volume Q.1.toSet := fun Q => by
          have hr_pos : 0 < 2 * Q.1.halfDiam := by
            unfold DyadicCube.halfDiam
            have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn); have := Q.1.sideLength_pos; positivity
          refine (volume_torusBall_le Q.1.center hr_pos).trans_eq ?_
          rw [Q.1.volume_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1
          rw [show 2 * Q.1.halfDiam = Real.sqrt (↑(m + 1)) * Q.1.sideLength from by
            unfold DyadicCube.halfDiam; ring, mul_pow, DyadicCube.sideLength, ← pow_mul]; ring
        calc volume Ωstar
            ≤ ENNReal.ofReal (euclideanUnitBallVol (m + 1) * (Real.sqrt (↑(m + 1))) ^ (m + 1)) *
                ENNReal.ofReal (t⁻¹ * ∫ y, ‖f y‖) := by
              refine ((measure_iUnion_le _).trans (tsum_le_tsum hterm)).trans ?_
              rw [ENNReal.tsum_mul_left]; gcongr; exact czCubes_tsum_volume_le hf1 ht_pos
          _ = ENNReal.ofReal (euclideanUnitBallVol (m + 1) * (Real.sqrt (↑(m + 1))) ^ (m + 1) *
                (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [t, α]; field_simp
      let hbQ2 : ∀ Q : cubes, MemLp (czBad f Q.1) 2 volume := fun Q =>
        memLp_two_of_top ((hf.sub (memLp_const (cubeAvg f Q.1))).indicator
          Q.1.measurableSet.nullMeasurableSet)
      let Tq : cubes → Lp H 2 (volume : Measure (Torus (m + 1))) := fun Q =>
        D.op ((hbQ2 Q).toLp (czBad f Q.1))
      have hhasSum_T : HasSum Tq (D.op (hb2.toLp b)) := D.op.hasSum (czBad_hasSum_L2 hf ht)
      have hsum_coe : ∀ s : Finset cubes, ((∑ Q ∈ s, Tq Q : Lp H 2 volume) :
          Torus (m + 1) → H) =ᵐ[volume] fun x => ∑ Q ∈ s, (Tq Q : Torus (m + 1) → H) x := fun s =>
        by induction s using Finset.induction with
          | empty => exact (Lp.coeFn_zero H 2 _).trans (Eventually.of_forall fun _ => rfl)
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (Tq a) (∑ Q ∈ s, Tq Q), ih] with x hx1 hx2
            rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]
      have hoff_lint : ∫⁻ x in Ωstarᶜ, ‖D.eval hb2 x‖ₑ ≤ ENNReal.ofReal (2 * D.B * ∫ y, ‖f y‖) := by
        have htsum_bound : ∑' Q : cubes, ∫⁻ x in Ωstarᶜ, ‖(Tq Q : Torus (m + 1) → H) x‖ₑ ≤
            ENNReal.ofReal (2 * D.B * ∫ y, ‖f y‖) := by
          have hdisj : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) :=
            fun Q₁ Q₂ hne => isCZCube_pairwiseDisjoint f t Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
          have hsum_b : Summable (fun Q : cubes => ∫ y, ‖czBad f Q.1 y‖) :=
            Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
              (fun Q => czBad_l1_le_two_mul_cube hf1 Q.1)
              ((hasSum_integral_iUnion (fun Q : cubes => Q.1.measurableSet) hdisj
                hf1.norm.integrableOn).summable.mul_left 2)
          calc ∑' Q : cubes, ∫⁻ x in Ωstarᶜ, ‖(Tq Q : Torus (m + 1) → H) x‖ₑ
              ≤ ENNReal.ofReal (D.B * ∑' Q : cubes, ∫ y, ‖czBad f Q.1 y‖) := by
                rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
                  (fun _ => mul_nonneg D.hB (integral_nonneg fun _ => norm_nonneg _))
                  (hsum_b.mul_left D.B)]
                exact tsum_le_tsum fun Q => (lintegral_mono_set (Set.compl_subset_compl.mpr
                  (Set.subset_iUnion (fun Q' : cubes =>
                    torusBall Q'.1.center (2 * Q'.1.halfDiam)) Q))).trans
                  (cz_bad_cube_lintegral_le D hn hf Q.1)
            _ ≤ ENNReal.ofReal (2 * D.B * ∫ y, ‖f y‖) := ENNReal.ofReal_le_ofReal (by
                  have := mul_le_mul_of_nonneg_left (czBad_tsum_l1_le hf1 t) D.hB; linarith)
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hhasSum_T (ε : ℝ) (NNReal.coe_pos.mpr hε)
        have htri_ae : ∀ᵐ x : Torus (m + 1), ‖D.eval hb2 x‖ₑ ≤
            ‖(((∑ Q ∈ s, Tq Q) - D.op (hb2.toLp b) : Lp H 2 volume) : Torus (m + 1) → H) x‖ₑ +
            ∑ Q ∈ s, ‖(Tq Q : Torus (m + 1) → H) x‖ₑ := by
          filter_upwards [Lp.coeFn_sub (∑ Q ∈ s, Tq Q) (D.op (hb2.toLp b)), hsum_coe s]
            with x hx1 hx2
          rw [show D.eval hb2 x = -(((∑ Q ∈ s, Tq Q) - D.op (hb2.toLp b) : Lp H 2 volume) x) +
            ∑ Q ∈ s, (Tq Q : Torus (m + 1) → H) x by rw [hx1, Pi.sub_apply, hx2]; abel]
          exact (eNorm_add_le _ _).trans (by rw [eNorm_neg]; gcongr; exact eNorm_sum_le s _)
        have hrem_le : ∫⁻ x in Ωstarᶜ, ‖(((∑ Q ∈ s, Tq Q) - D.op (hb2.toLp b) : Lp H 2 volume) :
            Torus (m + 1) → H) x‖ₑ ≤ (ε : ℝ≥0∞) :=
          ((setLIntegral_le_lintegral _ _).trans (lintegral_eNorm_le_ofReal_norm _)).trans
            (by rw [← ENNReal.ofReal_coe_nnreal]
                exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using (hs s le_rfl).le))
        calc ∫⁻ x in Ωstarᶜ, ‖D.eval hb2 x‖ₑ
            ≤ (∫⁻ x in Ωstarᶜ, ‖(((∑ Q ∈ s, Tq Q) - D.op (hb2.toLp b) : Lp H 2 volume) :
                Torus (m + 1) → H) x‖ₑ) +
              ∑ Q ∈ s, ∫⁻ x in Ωstarᶜ, ‖(Tq Q : Torus (m + 1) → H) x‖ₑ := by
              rw [← lintegral_finset_sum_ae s (fun _ _ =>
                  (Lp.aestronglyMeasurable _).eNorm.restrict),
                ← lintegral_add_left' (Lp.aestronglyMeasurable _).eNorm.restrict]
              exact lintegral_mono_ae (ae_restrict_of_ae htri_ae)
          _ ≤ ENNReal.ofReal (2 * D.B * ∫ y, ‖f y‖) + (ε : ℝ≥0∞) := by
              rw [add_comm]; exact add_le_add ((sum_le_tsum s).trans htsum_bound) hrem_le
      have hoff_meas : volume ({x : Torus (m + 1) | lam / 2 < ‖D.eval hb2 x‖} ∩ Ωstarᶜ) ≤
          ENNReal.ofReal (4 * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
        have hpos2 : ENNReal.ofReal (lam / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hlam)).ne'
        have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume.restrict Ωstarᶜ)
          (Lp.aestronglyMeasurable (D.op (hb2.toLp b))).eNorm.restrict (ENNReal.ofReal (lam / 2))
        calc volume ({x | lam / 2 < ‖D.eval hb2 x‖} ∩ Ωstarᶜ)
            ≤ (ENNReal.ofReal (lam / 2))⁻¹ * (ENNReal.ofReal (lam / 2) *
                (volume.restrict Ωstarᶜ) {x | ENNReal.ofReal (lam / 2) ≤ ‖D.eval hb2 x‖ₑ}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hpos2 ENNReal.ofReal_ne_top, one_mul,
                ← Measure.restrict_apply' hΩ_meas.compl]
              exact measure_mono fun x hx => by
                simp only [Set.mem_ofPred_eq] at hx ⊢
                rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx.le
          _ ≤ (ENNReal.ofReal (lam / 2))⁻¹ * ENNReal.ofReal (2 * D.B * ∫ y, ‖f y‖) := by
              gcongr; exact hmarkov.trans hoff_lint
          _ ≤ ENNReal.ofReal (4 * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
              rw [← ENNReal.ofReal_inv_of_pos (half_pos hlam),
                ← ENNReal.ofReal_mul (inv_nonneg.mpr (half_pos hlam).le)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [show (lam / 2)⁻¹ * (2 * D.B * ∫ y, ‖f y‖) =
                4 * D.B * (∫ y, ‖f y‖) / lam from by field_simp; ring]
              have : D.B ≤ D.A + D.B := by linarith [D.hA]
              gcongr
      calc distFunc volume (D.eval hb2) (lam / 2)
          ≤ ENNReal.ofReal (euclideanUnitBallVol (m + 1) * (Real.sqrt (↑(m + 1))) ^ (m + 1) *
              (D.A + D.B) * (∫ y, ‖f y‖) / lam) +
            ENNReal.ofReal (4 * (D.A + D.B) * (∫ y, ‖f y‖) / lam) :=
            ((measure_mono fun x hx => if h : x ∈ Ωstar then Or.inl h else Or.inr ⟨hx, h⟩).trans
              (measure_union_le _ _)).trans (add_le_add hΩ_vol hoff_meas)
        _ = ENNReal.ofReal ((euclideanUnitBallVol (m + 1) * (Real.sqrt (↑(m + 1))) ^ (m + 1) + 4) *
              (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  calc distFunc volume (D.eval hf2) lam
      ≤ ENNReal.ofReal (((2 : ℝ) ^ (n + 2) + euclideanUnitBallVol n * (Real.sqrt n) ^ n + 4) *
          (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
        refine ((distFunc_add_half_le hT_split lam).trans (add_le_add hgood hbad)).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (czWeakConst n * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hC : (2 : ℝ) ^ (n + 2) + euclideanUnitBallVol n * (Real.sqrt n) ^ n + 4 ≤
            czWeakConst n := le_max_right _ _
        gcongr

private theorem cz_weak_one_of_approx (D : HormanderData n H) {f : Torus n → ℂ}
    (hf1 : Integrable f volume) {Tf : Torus n → H} {lam : ℝ} (hlam : 0 < lam)
    (happrox : ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun k : ℕ =>
      distFunc volume (fun x => Tf x -
        D.eval (czTrunc_memLp_two hf1.aestronglyMeasurable k) x) ε) Filter.atTop (𝓝 0)) :
    distFunc volume Tf lam ≤
      ENNReal.ofReal (czWeakConst n * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
  have hstep : ∀ ε : ℝ, 0 < ε → ε < lam →
      distFunc volume Tf lam ≤
        ENNReal.ofReal (czWeakConst n * (D.A + D.B) * (∫ y, ‖f y‖) / (lam - ε)) := by
    intro ε hε hε_lt; refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.mp (happrox ε hε) (η : ℝ≥0∞)
      (ENNReal.coe_pos.mpr hη)
    let fk2 := czTrunc_memLp_two hf1.aestronglyMeasurable k
    have hsplit := distFunc_add_le (show ∀ᵐ x : Torus n,
      ‖Tf x‖ ≤ ‖D.eval fk2 x‖ + ‖Tf x - D.eval fk2 x‖ from Eventually.of_forall fun x => by
        simpa [add_sub_cancel] using norm_add_le (D.eval fk2 x) (Tf x - D.eval fk2 x)) (lam - ε) ε
    rw [sub_add_cancel] at hsplit
    have h1 : distFunc volume (D.eval fk2) (lam - ε) ≤
        ENNReal.ofReal (czWeakConst n * (D.A + D.B) * (∫ y, ‖f y‖) / (lam - ε)) := by
      refine (cz_weak_one_of_memLp_top D (czTrunc_memLp_top hf1.aestronglyMeasurable k)
        (sub_pos.mpr hε_lt)).trans (ENNReal.ofReal_le_ofReal ?_)
      have := integral_mono (memLp_one_iff_integrable.mp (fk2.mono_exponent one_le_two)).norm
        hf1.norm (czTrunc_norm_le_self f k)
      have := add_nonneg D.hA D.hB; have := (czWeakConst_pos n).le
      have := sub_pos.mpr hε_lt; gcongr
    exact hsplit.trans (add_le_add h1 (hk k le_rfl))
  have htend_rhs : Filter.Tendsto
      (fun ε : ℝ => ENNReal.ofReal (czWeakConst n * (D.A + D.B) * (∫ y, ‖f y‖) / (lam - ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (czWeakConst n * (D.A + D.B) * (∫ y, ‖f y‖) / lam))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.div (by
      simpa using tendsto_const_nhds.sub
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)) hlam.ne')
  refine ge_of_tendsto htend_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT hlam] with ε hε; exact hstep ε hε.1 hε.2

/-- Weak-type `(1, 1)` estimate for `D.op` on all of `L²(𝕋ⁿ; ℂ)` with constant
`czWeakConst n * (A + B)`. -/
theorem cz_weak_one_of_memLp_two (D : HormanderData n H) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : MemLp f 2 volume) {lam : ℝ} (hlam : 0 < lam) :
    distFunc volume (D.eval hf) lam ≤
      ENNReal.ofReal (czWeakConst n * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
  refine cz_weak_one_of_approx D (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two))
    hlam fun ε hε => ?_
  rw [ENNReal.tendsto_atTop_zero]; intro η hη; by_cases htop : η = ⊤
  · subst htop; exact ⟨0, fun _ _ => le_top⟩
  have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (czTrunc_tendsto_L2 hf)
    (ε * Real.sqrt η.toReal / (D.A + 1)) (by have := D.hA; positivity)
  refine ⟨K, fun k hk => ?_⟩
  let fk2 := czTrunc_memLp_two hf.aestronglyMeasurable k
  let diff : Lp ℂ 2 (volume : Measure (Torus n)) := hf.toLp f - fk2.toLp (czTrunc f k)
  have hk_norm : ‖diff‖ < ε * Real.sqrt η.toReal / (D.A + 1) := by
    simpa [diff, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK k hk
  rw [distFunc_congr_ae (show (fun x => D.eval hf x - D.eval fk2 x) =ᵐ[volume]
    (D.op diff : Torus n → H) from by
      dsimp [diff, HormanderData.eval]; rw [map_sub]; exact (Lp.coeFn_sub _ _).symm)]
  have hop_norm : ‖D.op diff‖ ≤ ε * Real.sqrt η.toReal := by
    have h1 := (D.op.le_opNorm diff).trans (mul_le_mul_of_nonneg_right D.op_norm_le (norm_nonneg _))
    calc ‖D.op diff‖ ≤ (D.A + 1) * ‖diff‖ := by nlinarith [norm_nonneg diff]
      _ ≤ (D.A + 1) * (ε * Real.sqrt η.toReal / (D.A + 1)) :=
          mul_le_mul_of_nonneg_left hk_norm.le (by linarith [D.hA])
      _ = ε * Real.sqrt η.toReal := mul_div_cancel₀ _ (by linarith [D.hA])
  have hcheb := distFunc_le_chebyshev (p := 2) (by norm_num) (by norm_num) hε
    (f := (D.op diff : Torus n → H)) (μ := volume)
  calc distFunc volume (D.op diff : Torus n → H) ε
      ≤ ENNReal.ofReal ((‖D.op diff‖ / ε) ^ 2) :=
        (by simpa using hcheb : _ ≤ (eLpNorm (D.op diff : Torus n → H) 2 volume /
          ENNReal.ofReal ε) ^ (2 : ℝ)).trans_eq (by
            rw [eLpNorm_two_eq_ofReal_norm, ← ENNReal.ofReal_div_of_pos hε, ENNReal.rpow_two,
              ← ENNReal.ofReal_pow (div_nonneg (norm_nonneg _) hε.le)])
    _ ≤ ENNReal.ofReal ((ε * Real.sqrt η.toReal / ε) ^ 2) := ENNReal.ofReal_le_ofReal (by gcongr)
    _ = η := by
        rw [mul_div_cancel_left₀ _ hε.ne', Real.sq_sqrt hη_pos.le, ENNReal.ofReal_toReal htop]

/-! ### Step 3: Unique `L¹` weak-type `(1, 1)` extension via Borel–Cantelli completeness -/

/-- Existence of a rapidly converging subsequence of height truncations in `L¹(𝕋ⁿ; ℂ)`. -/
theorem czTrunc_fast_seq {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume) :
    ∃ idx : ℕ → ℕ, ∀ m : ℕ, ∫ x, ‖f x - czTrunc f (idx m) x‖ ≤ (2 : ℝ)⁻¹ ^ (2 * m) := by
  have h : ∀ m : ℕ, ∃ k : ℕ, ∫ x, ‖f x - czTrunc f k x‖ ≤ (2 : ℝ)⁻¹ ^ (2 * m) := fun m => by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (czTrunc_tendsto_L1 hf) ((2 : ℝ)⁻¹ ^ (2 * m))
      (by positivity)
    have h1 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h1
    exact ⟨K, h1.le⟩
  exact Classical.axiomOfChoice h

/-- Canonical extension of a Hörmander singular integral `D : HormanderData n H` from
`L²(𝕋ⁿ; ℂ)` to all of `L¹(𝕋ⁿ; ℂ)`, constructed as the a.e. pointwise limit of `D.op` along
a fast height-truncation sequence `czTrunc f (idx m)`. -/
def czExtend (D : HormanderData n H) (f : UnitAddTorus (Fin n) → ℂ) : UnitAddTorus (Fin n) → H := by
  classical
  exact if hf : Integrable f volume then
    fun x => limUnder Filter.atTop fun m : ℕ =>
      D.eval ((czTrunc_memLp_top hf.aestronglyMeasurable
        (Classical.choose (czTrunc_fast_seq hf) m)).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)) x
  else 0

private theorem czExtend_ae_tendsto_trunc (D : HormanderData n H) {f : Torus n → ℂ}
    (hf : Integrable f volume) :
    let idx : ℕ → ℕ := Classical.choose (czTrunc_fast_seq hf)
    ∀ᵐ x : Torus n, Filter.Tendsto (fun m : ℕ =>
      D.eval (czTrunc_memLp_two hf.aestronglyMeasurable (idx m)) x)
      Filter.atTop (𝓝 (czExtend D f x)) := by
  classical
  let idx : ℕ → ℕ := Classical.choose (czTrunc_fast_seq hf)
  have hidx := Classical.choose_spec (czTrunc_fast_seq hf)
  let u : ℕ → Lp H 2 (volume : Measure (Torus n)) := fun m =>
    D.op ((czTrunc_memLp_two hf.aestronglyMeasurable (idx m)).toLp (czTrunc f (idx m)))
  let E : ℕ → Set (Torus n) := fun m =>
    {x | (2 : ℝ)⁻¹ ^ m < ‖(u (m + 1) : Torus n → H) x - (u m : Torus n → H) x‖}
  have hvol_E : ∀ m : ℕ,
      volume (E m) ≤ ENNReal.ofReal (2 * czWeakConst n * (D.A + D.B) * (2 : ℝ)⁻¹ ^ m) := fun m => by
    let g_m : Torus n → ℂ := czTrunc f (idx (m + 1)) - czTrunc f (idx m)
    have hg_m : MemLp g_m 2 volume :=
      (czTrunc_memLp_two hf.aestronglyMeasurable (idx (m + 1))).sub
        (czTrunc_memLp_two hf.aestronglyMeasurable (idx m))
    have hae_eq : (fun x => (u (m + 1) : Torus n → H) x - (u m : Torus n → H) x) =ᵐ[volume]
        D.eval hg_m := by
      rw [HormanderData.eval, ← show u (m + 1) - u m = D.op (hg_m.toLp g_m) from by
        dsimp [u]; rw [← map_sub, ← MemLp.toLp_sub]]
      exact (Lp.coeFn_sub _ _).symm
    have hg_l1 : ∫ x, ‖g_m x‖ ≤ 2 * (2 : ℝ)⁻¹ ^ (2 * m) := by
      have htri : ∫ x, ‖g_m x‖ ≤
          (∫ x, ‖f x - czTrunc f (idx (m + 1)) x‖) + ∫ x, ‖f x - czTrunc f (idx m) x‖ :=
        integral_norm_sub_tri hf
          (memLp_one_iff_integrable.mp
            ((czTrunc_memLp_two hf.aestronglyMeasurable (idx (m + 1))).mono_exponent one_le_two))
          (memLp_one_iff_integrable.mp
            ((czTrunc_memLp_two hf.aestronglyMeasurable (idx m)).mono_exponent one_le_two))
      have hnext : (2 : ℝ)⁻¹ ^ (2 * (m + 1)) ≤ (2 : ℝ)⁻¹ ^ (2 * m) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hidx (m + 1), hidx m]
    rw [show volume (E m) = distFunc volume (D.eval hg_m) ((2 : ℝ)⁻¹ ^ m) from
      distFunc_congr_ae hae_eq _]
    refine (cz_weak_one_of_memLp_two D hg_m (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have := add_nonneg D.hA D.hB; have := (czWeakConst_pos n).le
    calc czWeakConst n * (D.A + D.B) * (∫ x, ‖g_m x‖) / (2 : ℝ)⁻¹ ^ m
        ≤ czWeakConst n * (D.A + D.B) * (2 * (2 : ℝ)⁻¹ ^ (2 * m)) / (2 : ℝ)⁻¹ ^ m := by gcongr
      _ = 2 * czWeakConst n * (D.A + D.B) * (2 : ℝ)⁻¹ ^ m := by
          rw [show (2 : ℝ)⁻¹ ^ (2 * m) = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ m from by
            rw [← pow_add, two_mul]]
          have : (2 : ℝ)⁻¹ ^ m ≠ 0 := by positivity
          field_simp
  have hsum_ne_top : ∑' m : ℕ, volume (E m) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by
        have := add_nonneg D.hA D.hB; have := (czWeakConst_pos n).le; positivity)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num)).mul_left (2 * czWeakConst n * (D.A + D.B)))]
      exact tsum_le_tsum hvol_E)
  have hbc : ∀ᵐ x : Torus n, ∀ᶠ m in Filter.atTop, x ∉ E m := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (measure_limsup_atTop_eq_zero hsum_ne_top)
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
    intro N; by_contra hnot; push Not at hnot
    exact hx (Filter.eventually_atTop.mpr ⟨N, fun m hm => hnot m hm⟩)
  filter_upwards [hbc] with x hx
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hx
  have hcauchy : CauchySeq (fun m : ℕ => (u m : Torus n → H) x) := by
    have hc_shift : CauchySeq (fun m : ℕ => (u (m + M) : Torus n → H) x) :=
      cauchySeq_of_le_geometric (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ ^ M) (by norm_num) fun m => by
        have h : ‖(u (m + M + 1) : Torus n → H) x - (u (m + M) : Torus n → H) x‖ ≤
            (2 : ℝ)⁻¹ ^ (m + M) := not_lt.mp (hM (m + M) (Nat.le_add_left M m))
        rw [dist_comm, dist_eq_norm, show m + 1 + M = m + M + 1 by omega]
        simpa [pow_add, mul_comm] using h
    rw [Metric.cauchySeq_iff] at hc_shift ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hc_shift ε hε
    refine ⟨N + M, fun a ha b hb => ?_⟩
    have h1 := hN (a - M) (by omega) (b - M) (by omega)
    rwa [Nat.sub_add_cancel (le_trans (Nat.le_add_left M N) ha),
      Nat.sub_add_cancel (le_trans (Nat.le_add_left M N) hb)] at h1
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [show czExtend D f x = y by simp only [czExtend, hf, ↓reduceDIte]; exact hy.limUnder_eq]

theorem czExtend_aestronglyMeasurable (D : HormanderData n H) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f volume) : AEStronglyMeasurable (czExtend D f) volume :=
  aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun _ => Lp.aestronglyMeasurable _) (czExtend_ae_tendsto_trunc D hf)

/-- Convergence in measure of `D.op f_k → czExtend D f` for any sequence `f_k ∈ L²` converging
to `f` in `L¹`. -/
theorem czExtend_tendsto_measure (D : HormanderData n H) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f volume) {g : ℕ → UnitAddTorus (Fin n) → ℂ} (hg : ∀ k, MemLp (g k) 2 volume)
    (hconv : Filter.Tendsto (fun k => ∫ x, ‖f x - g k x‖) Filter.atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun k => distFunc volume (fun x => czExtend D f x - D.eval (hg k) x) ε)
      Filter.atTop (𝓝 0) := by
  classical
  let idx : ℕ → ℕ := Classical.choose (czTrunc_fast_seq hf)
  have hidx := Classical.choose_spec (czTrunc_fast_seq hf)
  let u : ℕ → Torus n → H := fun m => D.eval (czTrunc_memLp_two hf.aestronglyMeasurable (idx m))
  have hu_tend := distFunc_tendsto_zero_of_ae_tendsto (fun _ => Lp.aestronglyMeasurable _)
    (czExtend_aestronglyMeasurable D hf) (czExtend_ae_tendsto_trunc D hf) (half_pos hε)
  rw [ENNReal.tendsto_atTop_zero]; intro η hη; by_cases htop : η = ⊤
  · subst htop; exact ⟨0, fun _ _ => le_top⟩
  let η₂ : ℝ≥0∞ := η / 2
  have hη₂_pos : 0 < η₂ := ENNReal.div_pos hη.ne' (by norm_num)
  have hη₂_top : η₂ ≠ ⊤ := ENNReal.div_ne_top htop (by norm_num)
  obtain ⟨m, hm⟩ := ENNReal.tendsto_atTop_zero.mp hu_tend η₂ hη₂_pos
  have hAB_nn : 0 ≤ D.A + D.B := add_nonneg D.hA D.hB
  let C : ℝ := czWeakConst n * (D.A + D.B) / (ε / 2) + 1
  have hC_pos : 0 < C := by have := (czWeakConst_pos n).le; positivity
  have hgap : 0 < η₂.toReal / (2 * C) :=
    div_pos (ENNReal.toReal_pos hη₂_pos.ne' hη₂_top) (mul_pos (by norm_num) hC_pos)
  obtain ⟨m', hm'⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (2 : ℝ)⁻¹ < 1)
  let M : ℕ := max m m'
  have htrunc_le : ∫ x, ‖f x - czTrunc f (idx M) x‖ < η₂.toReal / (2 * C) :=
    (hidx M).trans_lt ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt hm')
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hconv (η₂.toReal / (2 * C)) hgap
  refine ⟨K, fun k hk => ?_⟩
  have hk_l1 : ∫ x, ‖f x - g k x‖ < η₂.toReal / (2 * C) := by
    have := hK k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at this
  have hsplit := distFunc_add_half_le (show ∀ᵐ x : Torus n,
      ‖czExtend D f x - D.eval (hg k) x‖ ≤
        ‖u M x - czExtend D f x‖ + ‖u M x - D.eval (hg k) x‖ from Eventually.of_forall fun x => by
    rw [show czExtend D f x - D.eval (hg k) x =
      -(u M x - czExtend D f x) + (u M x - D.eval (hg k) x) by abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg])) ε
  let d_k : Torus n → ℂ := czTrunc f (idx M) - g k
  have hd_k : MemLp d_k 2 volume := (czTrunc_memLp_two hf.aestronglyMeasurable (idx M)).sub (hg k)
  have hd_eq : (fun x => u M x - D.eval (hg k) x) =ᵐ[volume] D.eval hd_k := by
    dsimp [u, HormanderData.eval]
    rw [← show D.op ((czTrunc_memLp_two hf.aestronglyMeasurable (idx M)).toLp (czTrunc f (idx M))) -
        D.op ((hg k).toLp (g k)) = D.op (hd_k.toLp d_k) from by rw [← map_sub, ← MemLp.toLp_sub]]
    exact (Lp.coeFn_sub _ _).symm
  have hd_l1 : ∫ x, ‖d_k x‖ ≤ η₂.toReal / C := by
    have htr : ∫ x, ‖d_k x‖ ≤ (∫ x, ‖f x - czTrunc f (idx M) x‖) + ∫ x, ‖f x - g k x‖ :=
      integral_norm_sub_tri hf
        (memLp_one_iff_integrable.mp
          ((czTrunc_memLp_two hf.aestronglyMeasurable (idx M)).mono_exponent one_le_two))
        (memLp_one_iff_integrable.mp ((hg k).mono_exponent one_le_two))
    have : η₂.toReal / (2 * C) + η₂.toReal / (2 * C) = η₂.toReal / C := by
      have := hC_pos.ne'; field_simp; ring
    linarith
  have h2 : distFunc volume (fun x => u M x - D.eval (hg k) x) (ε / 2) ≤ η₂ := by
    rw [distFunc_congr_ae hd_eq]
    refine (cz_weak_one_of_memLp_two D hd_k (half_pos hε)).trans ?_
    rw [← ENNReal.ofReal_toReal hη₂_top]; refine ENNReal.ofReal_le_ofReal ?_
    calc czWeakConst n * (D.A + D.B) * (∫ x, ‖d_k x‖) / (ε / 2)
        = (czWeakConst n * (D.A + D.B) / (ε / 2)) * ∫ x, ‖d_k x‖ := by ring
      _ ≤ C * (η₂.toReal / C) := mul_le_mul (by dsimp [C]; linarith) hd_l1
          (integral_nonneg fun _ => norm_nonneg _) hC_pos.le
      _ = η₂.toReal := mul_div_cancel₀ _ hC_pos.ne'
  exact (hsplit.trans (add_le_add (hm M (le_max_left _ _)) h2)).trans_eq (ENNReal.add_halves η)

theorem czExtend_ae_eq_op (D : HormanderData n H) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : MemLp f 2 volume) : czExtend D f =ᵐ[volume] D.eval hf :=
  ae_eq_of_forall_distFunc_sub_eq_zero fun ε hε =>
    tendsto_nhds_unique tendsto_const_nhds
      (czExtend_tendsto_measure D (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two))
        (g := fun _ => f) (fun _ => hf) (by simp) hε)

/-- `czExtend D` is of weak type `(1, 1)` on `L¹(𝕋ⁿ; ℂ)` with constant
`czWeakConst n * (A + B)`. -/
theorem czExtend_weakType_one (D : HormanderData n H) :
    WeakType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtend D) 1
      (czWeakConst n * (D.A + D.B)) :=
  weakType_one_of_integral (mul_nonneg (czWeakConst_pos n).le (add_nonneg D.hA D.hB))
    fun _f hf _lam hlam =>
      let hf1 := memLp_one_iff_integrable.mp hf
      cz_weak_one_of_approx D hf1 hlam fun _ hε =>
        czExtend_tendsto_measure D hf1 (czTrunc_memLp_two hf1.aestronglyMeasurable)
          (czTrunc_tendsto_L1 hf1) hε

private theorem czExtend_linear_comb_ae (D : HormanderData n H) (a b : ℂ) {f g : Torus n → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    czExtend D (a • f + b • g) =ᵐ[volume] fun x => a • czExtend D f x + b • czExtend D g x := by
  refine ae_eq_of_forall_distFunc_sub_eq_zero fun ε hε => le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_; rw [zero_add]
  have hη3 : 0 < (η : ℝ≥0∞) / 3 := ENNReal.div_pos (ENNReal.coe_pos.mpr hη).ne' (by norm_num)
  have hfk2 := czTrunc_memLp_two hf.aestronglyMeasurable
  have hgk2 := czTrunc_memLp_two hg.aestronglyMeasurable
  have hcomb2 : ∀ k, MemLp (a • czTrunc f k + b • czTrunc g k) 2 volume := fun k =>
    ((hfk2 k).const_smul a).add ((hgk2 k).const_smul b)
  have hfg_conv : Filter.Tendsto (fun k =>
      ∫ x, ‖(a • f + b • g) x - (a • czTrunc f k + b • czTrunc g k) x‖) Filter.atTop (𝓝 0) := by
    have hlim0 : Filter.Tendsto
        (fun k => ‖a‖ * (∫ x, ‖f x - czTrunc f k x‖) + ‖b‖ * ∫ x, ‖g x - czTrunc g k x‖)
        Filter.atTop (𝓝 0) := by
      simpa using ((czTrunc_tendsto_L1 hf).const_mul ‖a‖).add
        ((czTrunc_tendsto_L1 hg).const_mul ‖b‖)
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) hlim0
    have hi1 : Integrable (fun x => ‖f x - czTrunc f k x‖) volume :=
      (hf.sub (memLp_one_iff_integrable.mp ((hfk2 k).mono_exponent one_le_two))).norm
    have hi2 : Integrable (fun x => ‖g x - czTrunc g k x‖) volume :=
      (hg.sub (memLp_one_iff_integrable.mp ((hgk2 k).mono_exponent one_le_two))).norm
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
    refine integral_mono (((hf.smul a).add (hg.smul b)).sub
      (memLp_one_iff_integrable.mp ((hcomb2 k).mono_exponent one_le_two))).norm
      ((hi1.const_mul _).add (hi2.const_mul _)) fun x => ?_
    rw [show (a • f + b • g) x - (a • czTrunc f k + b • czTrunc g k) x =
      a • (f x - czTrunc f k x) + b • (g x - czTrunc g k x) by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    exact (norm_add_le _ _).trans_eq (by simp)
  obtain ⟨K1, hK1⟩ := ENNReal.tendsto_atTop_zero.mp (czExtend_tendsto_measure D
    ((hf.smul a).add (hg.smul b)) hcomb2 hfg_conv (by positivity : 0 < ε / 3)) _ hη3
  obtain ⟨K2, hK2⟩ := ENNReal.tendsto_atTop_zero.mp (czExtend_tendsto_measure D hf hfk2
    (czTrunc_tendsto_L1 hf) (by positivity : 0 < ε / 3 / (‖a‖ + 1))) _ hη3
  obtain ⟨K3, hK3⟩ := ENNReal.tendsto_atTop_zero.mp (czExtend_tendsto_measure D hg hgk2
    (czTrunc_tendsto_L1 hg) (by positivity : 0 < ε / 3 / (‖b‖ + 1))) _ hη3
  let k : ℕ := max K1 (max K2 K3)
  have hlin : D.eval (hcomb2 k) =ᵐ[volume]
      fun x => a • D.eval (hfk2 k) x + b • D.eval (hgk2 k) x := by
    dsimp [HormanderData.eval]
    rw [show D.op ((hcomb2 k).toLp (a • czTrunc f k + b • czTrunc g k)) =
      a • D.op ((hfk2 k).toLp (czTrunc f k)) + b • D.op ((hgk2 k).toLp (czTrunc g k)) from by
        rw [← map_smul, ← map_smul, ← map_add, ← MemLp.toLp_const_smul,
          ← MemLp.toLp_const_smul, ← MemLp.toLp_add]]
    filter_upwards [Lp.coeFn_add (a • D.op ((hfk2 k).toLp (czTrunc f k)))
      (b • D.op ((hgk2 k).toLp (czTrunc g k))),
      Lp.coeFn_smul a (D.op ((hfk2 k).toLp (czTrunc f k))),
      Lp.coeFn_smul b (D.op ((hgk2 k).toLp (czTrunc g k)))] with x h1 h2 h3
    simp only [h1, Pi.add_apply, h2, h3, Pi.smul_apply]
  let err1 : Torus n → H := fun x => czExtend D (a • f + b • g) x - D.eval (hcomb2 k) x
  let err2 : Torus n → H := fun x => a • (czExtend D f x - D.eval (hfk2 k) x)
  let err3 : Torus n → H := fun x => b • (czExtend D g x - D.eval (hgk2 k) x)
  have hsp1 := distFunc_add_le (show ∀ᵐ x : Torus n,
      ‖czExtend D (a • f + b • g) x - (a • czExtend D f x + b • czExtend D g x)‖ ≤
        ‖err1 x‖ + ‖err2 x + err3 x‖ from by
    filter_upwards [hlin] with x hx
    rw [show czExtend D (a • f + b • g) x - (a • czExtend D f x + b • czExtend D g x) =
      err1 x - (err2 x + err3 x) from by
        dsimp [err1, err2, err3]; rw [hx, smul_sub, smul_sub]; abel]
    exact norm_sub_le _ _) (ε / 3) (2 * ε / 3)
  rw [show ε / 3 + 2 * ε / 3 = ε by ring] at hsp1
  have hsp2 := distFunc_add_le (show ∀ᵐ x : Torus n, ‖err2 x + err3 x‖ ≤ ‖err2 x‖ + ‖err3 x‖ from
    Eventually.of_forall fun x => norm_add_le (err2 x) (err3 x)) (ε / 3) (ε / 3)
  rw [show ε / 3 + ε / 3 = 2 * ε / 3 by ring] at hsp2
  have hle_smul : ∀ (c : ℂ) (v : Torus n → H),
      distFunc volume (fun x => c • v x) (ε / 3) ≤ distFunc volume v (ε / 3 / (‖c‖ + 1)) :=
    fun c v => measure_mono fun x hx => by
      simp only [Set.mem_ofPred_eq, norm_smul] at hx ⊢; rw [div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (v x)]
  calc distFunc volume (fun x =>
          czExtend D (a • f + b • g) x - (a • czExtend D f x + b • czExtend D g x)) ε
      ≤ (η : ℝ≥0∞) / 3 + ((η : ℝ≥0∞) / 3 + (η : ℝ≥0∞) / 3) :=
        (hsp1.trans (add_le_add le_rfl hsp2)).trans (add_le_add (hK1 k (le_max_left _ _))
          (add_le_add ((hle_smul a _).trans (hK2 k (le_trans (le_max_left _ _) (le_max_right _ _))))
            ((hle_smul b _).trans (hK3 k (le_trans (le_max_right _ _) (le_max_right _ _))))))
    _ = (η : ℝ≥0∞) := by
        rw [← add_assoc, ENNReal.div_add_div_same, ENNReal.div_add_div_same,
          show (η : ℝ≥0∞) + (η : ℝ≥0∞) + (η : ℝ≥0∞) = (η : ℝ≥0∞) * 3 by ring,
          ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

theorem czExtend_add_ae (D : HormanderData n H) {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    czExtend D (f + g) =ᵐ[volume] fun x => czExtend D f x + czExtend D g x := by
  simpa using czExtend_linear_comb_ae D 1 1 hf hg

theorem czExtend_smul_ae (D : HormanderData n H) (c : ℂ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f volume) :
    czExtend D (c • f) =ᵐ[volume] fun x => c • czExtend D f x := by
  simpa using czExtend_linear_comb_ae D c 0 hf (integrable_zero _ _ _)

/-- Uniqueness of the weak-type `(1, 1)` extension from `L²` to `L¹`. -/
theorem czExtend_unique (D : HormanderData n H)
    (S : (UnitAddTorus (Fin n) → ℂ) → (UnitAddTorus (Fin n) → H))
    (hS_L2 : ∀ (g : UnitAddTorus (Fin n) → ℂ) (hg : MemLp g 2 volume), S g =ᵐ[volume] D.eval hg)
    (hS_cont : ∀ (f : UnitAddTorus (Fin n) → ℂ), Integrable f volume →
      ∀ (g : ℕ → UnitAddTorus (Fin n) → ℂ), (∀ k, MemLp (g k) 2 volume) →
      Filter.Tendsto (fun k => ∫ x, ‖f x - g k x‖) Filter.atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun k => distFunc volume (fun x => S f x - S (g k) x) ε)
          Filter.atTop (𝓝 0))
    {f : UnitAddTorus (Fin n) → ℂ} (hf : Integrable f volume) : S f =ᵐ[volume] czExtend D f := by
  refine ae_eq_of_forall_distFunc_sub_eq_zero fun ε hε => le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_; rw [zero_add]
  have hη2 : 0 < (η : ℝ≥0∞) / 2 := ENNReal.div_pos (ENNReal.coe_pos.mpr hη).ne' (by norm_num)
  have hfk2 := czTrunc_memLp_two hf.aestronglyMeasurable
  obtain ⟨K1, hK1⟩ := ENNReal.tendsto_atTop_zero.mp
    (hS_cont f hf (fun k => czTrunc f k) hfk2 (czTrunc_tendsto_L1 hf) (ε / 2) (half_pos hε)) _ hη2
  obtain ⟨K2, hK2⟩ := ENNReal.tendsto_atTop_zero.mp
    (czExtend_tendsto_measure D hf hfk2 (czTrunc_tendsto_L1 hf) (half_pos hε)) _ hη2
  let k : ℕ := max K1 K2
  have htri : ∀ᵐ x : Torus n, ‖S f x - czExtend D f x‖ ≤
      ‖S f x - S (czTrunc f k) x‖ + ‖czExtend D f x - D.eval (hfk2 k) x‖ := by
    filter_upwards [hS_L2 (czTrunc f k) (hfk2 k)] with x hx
    rw [show S f x - czExtend D f x =
      (S f x - S (czTrunc f k) x) - (czExtend D f x - D.eval (hfk2 k) x) by rw [hx]; abel]
    exact norm_sub_le _ _
  exact ((distFunc_add_half_le htri ε).trans
    (add_le_add (hK1 k (le_max_left _ _)) (hK2 k (le_max_right _ _)))).trans_eq
    (ENNReal.add_halves _)

/-! ### Step 4: Strong-type `(p, p)` for `1 < p ≤ 2` via Marcinkiewicz interpolation -/

/-- Strong-type `(2, 2)` bound for `czExtend D` with constant `D.A + D.B`. -/
theorem czExtend_strongType_two (D : HormanderData n H) :
    StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtend D) 2 (D.A + D.B) := by
  refine ⟨add_nonneg D.hA D.hB, fun f hf => ?_⟩
  rw [eLpNorm_congr_ae (czExtend_ae_eq_op D hf)]
  calc eLpNorm (D.eval hf) 2 volume
      ≤ ENNReal.ofReal D.A * eLpNorm f 2 volume := by
        rw [← eLpNorm_congr_ae hf.coeFn_toLp]; exact op_eLpNorm_two_le D (hf.toLp f)
    _ ≤ ENNReal.ofReal (D.A + D.B) * eLpNorm f 2 volume := by gcongr; linarith [D.hB]

/-- **Strong-type `(p, p)` for `1 < p ≤ 2` (Theorem 0.4, Part 2a).** -/
theorem czExtend_strongType_le_two (D : HormanderData n H) {p : ℝ≥0∞} (hp₁ : 1 < p)
    (hp₂ : p ≤ 2) :
    StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtend D) p
      (czStrongConst n p * (D.A + D.B)) := by
  rcases eq_or_lt_of_le hp₂ with rfl | hlt2
  · simpa [czStrongConst] using czExtend_strongType_two D
  have hsub : IsSublinearOn ℂ (volume : Measure (Torus n))
      (lpSumDomain volume 1 2) (czExtend D) := by
    have h1 : ∀ f : Torus n → ℂ, f ∈ lpSumDomain (volume : Measure (Torus n)) (1 : ℝ≥0∞) 2 →
        Integrable f volume := by
      rintro f ⟨_, _, hf₀, hf₁, rfl⟩
      exact (memLp_one_iff_integrable.mp hf₀).add
        (memLp_one_iff_integrable.mp (hf₁.mono_exponent one_le_two))
    exact isSublinearOn_of_ae_linear (fun _ hf _ hg => czExtend_add_ae D (h1 _ hf) (h1 _ hg))
      (fun c _ hf => czExtend_smul_ae D c (h1 _ hf))
  have hst := marcinkiewicz_strongType (𝕜 := ℂ) (p₀ := 1) (p₁ := 2) (p := p)
    (M₀ := czWeakConst n * (D.A + D.B)) (M₁ := D.A + D.B) le_rfl hp₁ hlt2 hsub
    (czExtend_weakType_one D) ((czExtend_strongType_two D).weakType (by norm_num))
    (fun _ hf => czExtend_aestronglyMeasurable D
      (memLp_one_iff_integrable.mp (hf.mono_exponent hp₁.le)))
  rwa [show marcinkiewiczConst 1 2 p * (czWeakConst n * (D.A + D.B)) ^ (1 - interpTheta 1 2 p) *
      (D.A + D.B) ^ interpTheta 1 2 p = czStrongConst n p * (D.A + D.B) from by
    have hθ := interpTheta_lt_one (p₀ := 1) (p₁ := 2) (p := p) le_rfl hp₁ hlt2
    have hAB := add_nonneg D.hA D.hB
    rw [Real.mul_rpow (czWeakConst_pos n).le hAB, mul_assoc, mul_assoc,
      show (D.A + D.B) ^ (1 - interpTheta 1 2 p) * (D.A + D.B) ^ interpTheta 1 2 p =
        D.A + D.B from by
          by_cases h0 : D.A + D.B = 0
          · rw [h0, Real.zero_rpow (by linarith), zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne hAB (Ne.symm h0)), sub_add_cancel, Real.rpow_one],
      show czStrongConst n p = marcinkiewiczConst 1 2 p * (czWeakConst n) ^ (1 - interpTheta 1 2 p)
        by simp [czStrongConst, hlt2.ne, hlt2]]; ring] at hst

end HormanderOps

/-! ### Step 5: Scalar `H = ℂ` adjoint and duality for `2 < p < ∞` -/

/-- Adjoint Hörmander operator `T^*` on `L²(𝕋ⁿ; ℂ)` with kernel `K^*(x) = conj (K (-x))`
and identical `L²` bound `A` and Hörmander bound `B`. -/
def HormanderData.adjoint {n : ℕ} (D : HormanderData n ℂ) : HormanderData n ℂ where
  op := ContinuousLinearMap.adjoint D.op
  kernel := fun x => star (D.kernel (-x))
  A := D.A; B := D.B; hA := D.hA; hB := D.hB
  op_norm_le := by rw [ContinuousLinearMap.adjoint.norm_map]; exact D.op_norm_le
  kernel_meas := (D.kernel_meas.comp_quasiMeasurePreserving
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving).star
  kernel_loc_int := fun δ hδ => by
    let S : Set (Torus n) := {x | δ ≤ torusDist x 0}
    have hcomp : IntegrableOn (fun x => D.kernel (-x)) S volume := by
      have h := ((Measure.measurePreserving_neg
        (volume : Measure (Torus n))).integrableOn_comp_preimage
        (MeasurableEquiv.neg _).measurableEmbedding (f := D.kernel)).mpr (D.kernel_loc_int δ hδ)
      rwa [show Neg.neg ⁻¹' S = S from by ext x; simp [S, torusDist]] at h
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hcomp
  kernel_repr := fun f hf => by
    let U : Set (Torus n) := (closure (Function.support f))ᶜ
    have hU_open : IsOpen U := isClosed_closure.isOpen_compl
    have hf2 : MemLp f 2 volume := memLp_two_of_top hf
    let lhs : Torus n → ℂ := (ContinuousLinearMap.adjoint D.op (hf2.toLp f) : Torus n → ℂ)
    let rhs : Torus n → ℂ := fun y => ∫ x, f x * star (D.kernel (-(y - x)))
    have hball_ae : ∀ (z : Torus n) (r : ℝ), 0 < r → torusClosedBall z (2 * r) ⊆ U →
        ∀ᵐ y ∂(volume.restrict (torusBall z r)), lhs y = rhs y := fun z r hr hcl_sub => by
      let B : Set (Torus n) := torusBall z r
      have hB_meas : MeasurableSet B := measurableSet_torusBall z r
      have hdist_r : ∀ x ∈ closure (Function.support f), ∀ y ∈ B, r ≤ torusDist x y :=
        fun x hx y hy => by
          have hx_out : 2 * r < torusDist x z := by
            by_contra hle; exact hcl_sub (not_lt.mp hle) hx
          linarith [torusDist_triangle x y z, show torusDist y z < r from hy]
      have hK_prod : Integrable (fun p : Torus n × Torus n => star (f p.1) * D.kernel (p.1 - p.2))
          ((volume : Measure (Torus n)).prod (volume.restrict B)) := by
        let Mf : ℝ := (eLpNorm f ∞ volume).toReal
        have hmeas_prod : AEStronglyMeasurable
            (fun p : Torus n × Torus n => star (f p.1) * D.kernel (p.1 - p.2))
            ((volume : Measure (Torus n)).prod (volume.restrict B)) :=
          (((hf.aestronglyMeasurable.star).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).mul
            (kernel_sub_aestronglyMeasurable D)).mono_measure
            (Measure.prod_mono le_rfl Measure.restrict_le_self)
        refine ⟨hmeas_prod, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hmeas_prod.eNorm]
        have hslice : ∀ y ∈ B, ∫⁻ x, ‖star (f x) * D.kernel (x - y)‖ₑ ≤
            ENNReal.ofReal Mf * ∫⁻ u in {u | r ≤ torusDist u 0}, ‖D.kernel u‖ₑ := fun y hy => by
          have hmp := measurePreserving_sub_right (volume : Measure (Torus n)) y
          calc ∫⁻ x, ‖star (f x) * D.kernel (x - y)‖ₑ
              ≤ ENNReal.ofReal Mf * ∫⁻ x,
                  {u | r ≤ torusDist u 0}.indicator (fun u => ‖D.kernel u‖ₑ) (x - y) :=
                (lintegral_mono_ae (by
                  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hxM
                  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hxM
                  by_cases hx0 : f x = 0
                  · simp [hx0]
                  · have hxy_ge : r ≤ torusDist (x - y) 0 := by
                      simpa [torusDist] using hdist_r x (subset_closure hx0) y hy
                    rw [Set.indicator_of_mem hxy_ge, eNorm_mul, ← ofReal_norm, norm_star,
                      ofReal_norm]; gcongr; rw [← ofReal_norm]
                    exact ENNReal.ofReal_le_ofReal (by
                      simpa [Mf, toReal_eNorm] using
                        ENNReal.toReal_mono hf.eLpNorm_ne_top hxM))).trans_eq
                  (lintegral_const_mul'' _ (((D.kernel_meas.eNorm).indicator
                    (measurableSet_torusDist_ge r)).comp_quasiMeasurePreserving
                    hmp.quasiMeasurePreserving))
            _ = ENNReal.ofReal Mf * ∫⁻ u in {u | r ≤ torusDist u 0}, ‖D.kernel u‖ₑ := by
                rw [hmp.lintegral_comp_emb (MeasurableEquiv.subRight y).measurableEmbedding _,
                  lintegral_indicator (measurableSet_torusDist_ge r) _]
        calc ∫⁻ y in B, ∫⁻ x, ‖star (f x) * D.kernel (x - y)‖ₑ
            ≤ ∫⁻ _ in B, ENNReal.ofReal Mf * ∫⁻ u in {u | r ≤ torusDist u 0}, ‖D.kernel u‖ₑ :=
              setLIntegral_mono_ae' hB_meas (Eventually.of_forall hslice)
          _ = ENNReal.ofReal Mf * (∫⁻ u in {u | r ≤ torusDist u 0}, ‖D.kernel u‖ₑ) * volume B :=
              by rw [setLIntegral_const]
          _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (D.kernel_loc_int r hr).hasFiniteIntegral) (measure_lt_top volume B)
      have hrhs_int : IntegrableOn rhs B volume := by
        rw [show rhs = fun y => conj (∫ x, star (f x) * D.kernel (x - y)) from by
          ext y; rw [← integral_conj]
          exact integral_congr_ae (Eventually.of_forall fun _ => by simp [neg_sub])]
        exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hK_prod.integral_prod_right
      have hlhs_int : IntegrableOn lhs B volume :=
        (memLp_one_iff_integrable.mp ((Lp.memLp _).mono_exponent one_le_two)).integrableOn
      have hset_eq : ∀ s : Set (Torus n), MeasurableSet s → (volume.restrict B) s < ⊤ →
          ∫ y in s, star (lhs y) ∂(volume.restrict B) =
            ∫ y in s, star (rhs y) ∂(volume.restrict B) := fun s hs _ => by
        let t : Set (Torus n) := s ∩ B; have ht_meas : MeasurableSet t := hs.inter hB_meas
        let g : Torus n → ℂ := t.indicator 1
        have hg_top : MemLp g ∞ volume := (memLp_const (1 : ℂ)).indicator ht_meas.nullMeasurableSet
        have hg2 : MemLp g 2 volume := memLp_two_of_top hg_top
        have hsupp_f_sub : closure (Function.support f) ⊆ (closure (Function.support g))ᶜ := by
          intro x hx hxg
          have hx_out : 2 * r < torusDist x z := by
            by_contra hle; exact hcl_sub (not_lt.mp hle) hx
          have hx_in : torusDist x z ≤ r :=
            closure_minimal (fun y hy => torusBall_subset_torusClosedBall
              ((by by_contra hnot; exact hy (Set.indicator_of_notMem hnot _) : y ∈ t)).2)
              (isClosed_torusClosedBall z r) hxg
          linarith
        have hinner_adj := ContinuousLinearMap.adjoint_inner_left D.op (hg2.toLp g) (hf2.toLp f)
        rw [L2.inner_def, L2.inner_def] at hinner_adj
        have hlhs_eq : ∫ y, ⟪lhs y, (hg2.toLp g : Torus n → ℂ) y⟫_ℂ =
            ∫ y in s, star (lhs y) ∂(volume.restrict B) := by
          rw [Measure.restrict_restrict hs, ← integral_indicator ht_meas]
          refine integral_congr_ae ?_; filter_upwards [hg2.coeFn_toLp] with y hy
          rw [hy]; by_cases hyt : y ∈ t <;> simp [g, hyt, RCLike.inner_apply]
        have hDg_repr : ∀ᵐ x ∂(volume.restrict (closure (Function.support f))),
            D.eval hg2 x = ∫ y in t, D.kernel (x - y) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsupp_f_sub
            (D.kernel_repr g hg_top)] with x hx
          dsimp only [HormanderData.eval]; rw [hx, ← integral_indicator ht_meas]
          exact integral_congr_ae (Eventually.of_forall fun y => by
            by_cases hyt : y ∈ t <;> simp [g, hyt])
        have hrhs_eq : ∫ x, ⟪(hf2.toLp f : Torus n → ℂ) x, D.eval hg2 x⟫_ℂ =
            ∫ y in s, star (rhs y) ∂(volume.restrict B) := by
          have hsupp0 : ∀ x, x ∉ closure (Function.support f) → f x = 0 := fun x hx => by
            by_contra hne; exact hx (subset_closure hne)
          have h12 : ∫ x, ⟪(hf2.toLp f : Torus n → ℂ) x, D.eval hg2 x⟫_ℂ =
              ∫ x, ∫ y in t, star (f x) * D.kernel (x - y) := by
            have h1 : ∫ x, ⟪(hf2.toLp f : Torus n → ℂ) x, D.eval hg2 x⟫_ℂ =
                ∫ x in closure (Function.support f), star (f x) * D.eval hg2 x := by
              rw [← integral_indicator isClosed_closure.measurableSet]
              refine integral_congr_ae ?_; filter_upwards [hf2.coeFn_toLp] with x hx
              rw [hx]; by_cases hxf : x ∈ closure (Function.support f)
              · simp [Set.indicator_of_mem hxf, RCLike.inner_apply, mul_comm]
              · simp [Set.indicator_of_notMem hxf, hsupp0 x hxf]
            rw [h1, setIntegral_congr_ae isClosed_closure.measurableSet
                (by filter_upwards [(ae_restrict_iff' isClosed_closure.measurableSet).mp hDg_repr]
                      with x hx hxf; rw [hx hxf, ← integral_const_mul]),
              ← integral_indicator isClosed_closure.measurableSet]
            exact integral_congr_ae (Eventually.of_forall fun x => by
              by_cases hxf : x ∈ closure (Function.support f) <;> simp [hxf, hsupp0])
          have hKt : Integrable (Function.uncurry fun x y : Torus n =>
              star (f x) * D.kernel (x - y))
              ((volume : Measure (Torus n)).prod (volume.restrict t)) :=
            hK_prod.mono_measure (Measure.prod_mono le_rfl
              (Measure.restrict_mono (show t ⊆ B from Set.inter_subset_right) le_rfl))
          rw [h12, integral_integral_swap hKt, Measure.restrict_restrict hs]
          refine setIntegral_congr_fun ht_meas fun y _ => ?_
          change ∫ x, star (f x) * D.kernel (x - y) = conj (rhs y)
          dsimp [rhs]; rw [← integral_conj]
          exact integral_congr_ae (Eventually.of_forall fun _ => by simp [neg_sub])
        rw [← hlhs_eq, ← hrhs_eq]; exact hinner_adj
      filter_upwards [ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := volume.restrict B)
        (fun _ _ _ => (Complex.conjCLE.toContinuousLinearMap.integrable_comp hlhs_int).integrableOn)
        (fun _ _ _ => (Complex.conjCLE.toContinuousLinearMap.integrable_comp hrhs_int).integrableOn)
        hset_eq] with y hy
      exact star_injective hy
    let ℬ : Set (Set (Torus n)) :=
      {V | ∃ (z : Torus n) (r : ℝ), 0 < r ∧ torusClosedBall z (2 * r) ⊆ U ∧ V = torusBall z r}
    have hℬ_cov : U ⊆ ⋃₀ ℬ := fun x hx => by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
      exact ⟨torusBall x (δ / 3), ⟨x, δ / 3, by positivity, fun y hy =>
        hball (lt_of_le_of_lt ((dist_le_torusDist y x).trans hy) (by linarith)), rfl⟩,
        mem_torusBall_self x (by positivity)⟩
    obtain ⟨𝒞, h𝒞_count, h𝒞_sub, h𝒞_cov⟩ := TopologicalSpace.isOpen_sUnion_countable ℬ
      (by rintro _ ⟨z, r, _, _, rfl⟩; exact isOpen_torusBall z r)
    have hnull_U : volume ({y | lhs y ≠ rhs y} ∩ U) = 0 := by
      have hsub : {y | lhs y ≠ rhs y} ∩ U ⊆ ⋃ V ∈ 𝒞, ({y | lhs y ≠ rhs y} ∩ V) := fun y ⟨h1, h2⟩ =>
        by obtain ⟨V, hVC, hyV⟩ := Set.mem_sUnion.mp ((hℬ_cov.trans h𝒞_cov.symm.subset) h2)
           exact Set.mem_biUnion hVC ⟨h1, hyV⟩
      refine measure_mono_null hsub ((measure_biUnion_null_iff h𝒞_count).mpr fun V hV => ?_)
      obtain ⟨z, r, hr, hcl, rfl⟩ := h𝒞_sub hV
      have hne : volume.restrict (torusBall z r) {y | lhs y ≠ rhs y} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hball_ae z r hr hcl
      rwa [Measure.restrict_apply' (measurableSet_torusBall z r)] at hne
    have hres : volume.restrict U {y | lhs y ≠ rhs y} = 0 := by
      rwa [Measure.restrict_apply' hU_open.measurableSet]
    simpa [Filter.EventuallyEq, ae_iff, lhs, rhs] using hres
  hormander_cond := fun y hy => by
    let S : Set (Torus n) := {x | 2 * torusDist y 0 ≤ torusDist x 0}
    let S' : Set (Torus n) := {u | 2 * torusDist (-y) 0 ≤ torusDist u 0}
    rw [show ∫ x in S, ‖star (D.kernel (-(x - y))) - star (D.kernel (-x))‖ =
        ∫ u in S', ‖D.kernel (u - (-y)) - D.kernel u‖ from by
      rw [← integral_indicator (measurableSet_torusDist_ge _),
        ← integral_indicator (measurableSet_torusDist_ge _),
        show S.indicator (fun x => ‖star (D.kernel (-(x - y))) - star (D.kernel (-x))‖) =
          (S'.indicator (fun u => ‖D.kernel (u - (-y)) - D.kernel u‖)) ∘ Neg.neg from
          funext fun x => by
            have hmem : x ∈ S ↔ -x ∈ S' := by simp [S, S', torusDist]
            by_cases hx : x ∈ S
            · rw [Set.indicator_of_mem hx, Function.comp_apply, Set.indicator_of_mem (hmem.mp hx),
                ← star_sub, norm_star]; congr 3; abel
            · rw [Set.indicator_of_notMem hx, Function.comp_apply,
                Set.indicator_of_notMem (mt hmem.mpr hx)]]
      exact (Measure.measurePreserving_neg volume).integral_comp
        (MeasurableEquiv.neg _).measurableEmbedding _]
    exact D.hormander_cond (-y) (neg_ne_zero.mpr hy)

/-- **Scalar `H = ℂ` strong-type `(p, p)` for all `1 < p < ∞` by duality (Theorem 0.4).** -/
theorem czExtend_strongType_complex {n : ℕ} (D : HormanderData n ℂ)
    {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ∞) :
    StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtend D) p
      (czStrongConst n p * (D.A + D.B)) := by
  by_cases hp₂ : p ≤ 2
  · exact czExtend_strongType_le_two D hp₁ hp₂
  have h2lt : (2 : ℝ≥0∞) < p := not_le.mp hp₂
  let q : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 1))
  obtain ⟨hp_r, hq_toReal, hq₁, hq₂, hconj⟩ := conjExp_bounds h2lt hp_top
  have hq_nn : 0 ≤ q.toReal := by rw [hq_toReal]; exact div_nonneg (by linarith) (by linarith)
  have hC_eq : czStrongConst n p = czStrongConst n q := by
    unfold czStrongConst; simp [h2lt.ne', not_lt.mpr h2lt.le, hq₂.ne, hq₂, q]
  have hadj : StrongType (volume : Measure (Torus n)) volume (czExtend D.adjoint) q
      (czStrongConst n p * (D.A + D.B)) := by
    have h := czExtend_strongType_le_two D.adjoint hq₁ hq₂.le
    dsimp [HormanderData.adjoint] at h; rwa [← hC_eq] at h
  refine ⟨mul_nonneg (czStrongConst_pos n hp₁ hp_top).le (add_nonneg D.hA D.hB), fun f hf => ?_⟩
  have hf2 : MemLp f 2 volume := hf.mono_exponent h2lt.le
  let h : Torus n → ℂ := D.eval hf2
  rw [eLpNorm_congr_ae (czExtend_ae_eq_op D hf2)]
  have htrunc_bound : ∀ m : ℕ, eLpNorm (czTrunc h m) p volume ≤
      ENNReal.ofReal (czStrongConst n p * (D.A + D.B)) * eLpNorm f p volume := fun m => by
    let hm : Torus n → ℂ := czTrunc h m
    have hhm_top : MemLp hm ∞ volume := czTrunc_memLp_top (Lp.aestronglyMeasurable _) m
    have hhm_p : MemLp hm p volume := hhm_top.mono_exponent le_top
    let gm : Torus n → ℂ := fun x =>
      if hm x = 0 then 0 else ((‖hm x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * hm x
    have hgm_norm : ∀ x, ‖gm x‖ = ‖hm x‖ ^ (p.toReal - 1) := fun x => by
      dsimp [gm]; split_ifs with h0
      · simp [h0, Real.zero_rpow (by linarith : p.toReal - 1 ≠ 0)]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_add_one (norm_pos_iff.mpr h0).ne']; congr 1; ring
    have hgm_meas : AEStronglyMeasurable gm volume := by
      let k := hhm_top.aestronglyMeasurable.mk hm
      have hk := hhm_top.aestronglyMeasurable.stronglyMeasurable_mk
      have hsm : StronglyMeasurable (fun x =>
          if k x = 0 then (0 : ℂ) else ((‖k x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * k x) :=
        StronglyMeasurable.ite ((measurableSet_singleton 0).preimage hk.measurable)
          stronglyMeasurable_const ((Complex.continuous_ofReal.comp_stronglyMeasurable
            ((Real.continuous_rpow_const (by linarith : 0 ≤ p.toReal - 2)).comp_stronglyMeasurable
              hk.norm)).mul hk)
      exact hsm.aestronglyMeasurable.congr (by
        filter_upwards [hhm_top.aestronglyMeasurable.ae_eq_mk] with x hx
        dsimp only [gm, k]; rw [hx])
    have hgm_top : MemLp gm ∞ volume := memLp_top_of_bound hgm_meas ((m : ℝ) ^ (p.toReal - 1))
      (Eventually.of_forall fun x => by
        rw [hgm_norm]
        exact Real.rpow_le_rpow (norm_nonneg _) (czTrunc_norm_le h m x) (by linarith))
    have hgm2 : MemLp gm 2 volume := memLp_two_of_top hgm_top
    have hgm_q : MemLp gm q volume := hgm_top.mono_exponent le_top
    have hinner_eq : ⟪D.op (hf2.toLp f), hgm2.toLp gm⟫_ℂ = ((∫ x, ‖hm x‖ ^ p.toReal : ℝ) : ℂ) := by
      change _ = Complex.ofRealCLM (∫ x, ‖hm x‖ ^ p.toReal)
      rw [L2.inner_def, ← Complex.ofRealCLM.integral_comp_comm
        (hhm_p.integrable_norm_rpow (lt_trans zero_lt_one hp₁).ne' hp_top.ne)]
      refine integral_congr_ae ?_; filter_upwards [hgm2.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
      change star (h x) * gm x = ((‖hm x‖ ^ p.toReal : ℝ) : ℂ); dsimp [gm, hm, czTrunc]
      by_cases hle : ‖h x‖ ≤ (m : ℝ)
      · simp only [hle, ↓reduceIte]; by_cases h0 : h x = 0
        · simp [h0, Real.zero_rpow (by linarith : p.toReal ≠ 0)]
        · simp only [h0, ↓reduceIte]
          have hmul : conj (h x) * h x = ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [mul_left_comm, hmul, ← Complex.ofReal_mul, ← Real.rpow_two ‖h x‖,
            ← Real.rpow_add (norm_pos_iff.mpr h0), show p.toReal - 2 + 2 = p.toReal by ring]
      · simp [hle, Real.zero_rpow (by linarith : p.toReal ≠ 0)]
    have hdual := ContinuousLinearMap.adjoint_inner_right D.op (hf2.toLp f) (hgm2.toLp gm)
    rw [hinner_eq, L2.inner_def] at hdual
    have hnorm_inner : ∫ x, ‖hm x‖ ^ p.toReal ≤ ∫ x, ‖f x‖ * ‖czExtend D.adjoint gm x‖ := by
      rw [show ∫ x, ‖hm x‖ ^ p.toReal = ‖((∫ x, ‖hm x‖ ^ p.toReal : ℝ) : ℂ)‖ from by
        rw [Complex.norm_real, Real.norm_of_nonneg
          (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)], ← hdual,
        integral_congr_ae (by
          filter_upwards [hf2.coeFn_toLp, czExtend_ae_eq_op D.adjoint hgm2] with x hx1 hx2
          change czExtend D.adjoint gm x =
            (ContinuousLinearMap.adjoint D.op (hgm2.toLp gm) : Torus n → ℂ) x at hx2
          rw [hx1, ← hx2, RCLike.inner_apply, mul_comm])]
      exact (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (Eventually.of_forall fun _ => by simp))
    have hTg_meas := czExtend_aestronglyMeasurable D.adjoint
      (memLp_one_iff_integrable.mp (hgm_q.mono_exponent hq₁.le))
    have hholder_lint : ∫⁻ x, ‖f x‖ₑ * ‖czExtend D.adjoint gm x‖ₑ ≤
        eLpNorm f p volume * eLpNorm (czExtend D.adjoint gm) q volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
        hf.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (lt_trans zero_lt_one hq₁).ne' (hq₂.trans_le le_top).ne hTg_meas]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf.aestronglyMeasurable.eNorm
        hTg_meas.eNorm
    have hholder : ENNReal.ofReal (∫ x, ‖hm x‖ ^ p.toReal) ≤
        eLpNorm f p volume * eLpNorm (czExtend D.adjoint gm) q volume := by
      have hint_prod : Integrable (fun x => ‖f x‖ * ‖czExtend D.adjoint gm x‖) volume :=
        ⟨hf.aestronglyMeasurable.norm.mul hTg_meas.norm, by
          rw [hasFiniteIntegral_iff_eNorm, show ∫⁻ x, ‖‖f x‖ * ‖czExtend D.adjoint gm x‖‖ₑ =
              ∫⁻ x, ‖f x‖ₑ * ‖czExtend D.adjoint gm x‖ₑ from lintegral_congr fun _ => by
                rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
                  ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]]
          exact hholder_lint.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top
            (hadj.memLp hgm_q).eLpNorm_lt_top)⟩
      refine (ENNReal.ofReal_le_ofReal hnorm_inner).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint_prod
        (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact (lintegral_congr fun _ => by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]).trans_le hholder_lint
    have hhm_pow : ENNReal.ofReal (∫ x, ‖hm x‖ ^ p.toReal) = eLpNorm hm p volume ^ p.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
        hhm_p.aestronglyMeasurable, ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith),
        ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal
          (hhm_p.integrable_norm_rpow (lt_trans zero_lt_one hp₁).ne' hp_top.ne)
          (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun _ => by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    have hgm_pow : eLpNorm gm q volume = eLpNorm hm p volume ^ (p.toReal - 1) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hq₁).ne'
        (hq₂.trans_le le_top).ne hgm_meas, eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (lt_trans zero_lt_one hp₁).ne' hp_top.ne hhm_p.aestronglyMeasurable, ← ENNReal.rpow_mul,
        show 1 / q.toReal = 1 / p.toReal * (p.toReal - 1) by rw [hq_toReal]; field_simp]
      congr 1; exact lintegral_congr fun _ => by
        rw [← ofReal_norm, ← ofReal_norm, hgm_norm,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq_nn,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
          ← Real.rpow_mul (norm_nonneg _),
          show (p.toReal - 1) * q.toReal = p.toReal by
            have : p.toReal - 1 ≠ 0 := by linarith
            rw [hq_toReal]; field_simp]
    have hkey : eLpNorm hm p volume ^ p.toReal ≤
        (ENNReal.ofReal (czStrongConst n p * (D.A + D.B)) * eLpNorm f p volume) *
          eLpNorm hm p volume ^ (p.toReal - 1) := by
      rw [← hhm_pow]
      refine (hholder.trans (mul_le_mul' le_rfl (hadj.2 gm hgm_q))).trans_eq ?_
      rw [hgm_pow]; ring
    by_cases hhm0 : eLpNorm hm p volume = 0
    · rw [hhm0]; exact bot_le
    rw [show eLpNorm hm p volume ^ p.toReal =
      eLpNorm hm p volume * eLpNorm hm p volume ^ (p.toReal - 1) from by
        conv_lhs => rw [show p.toReal = 1 + (p.toReal - 1) by ring]
        rw [ENNReal.rpow_add 1 (p.toReal - 1) hhm0 hhm_p.eLpNorm_ne_top, ENNReal.rpow_one]] at hkey
    exact (ENNReal.mul_le_mul_iff_left
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hhm0) hhm_p.eLpNorm_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hhm_p.eLpNorm_ne_top)).mp hkey
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
    (Lp.aestronglyMeasurable _)]
  have hsup : (fun x => ‖h x‖ₑ ^ p.toReal) = fun x => ⨆ m : ℕ, ‖czTrunc h m x‖ₑ ^ p.toReal := by
    ext x; refine le_antisymm ?_ (iSup_le fun m => by
      gcongr; rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (czTrunc_norm_le_self h m x))
    obtain ⟨m, hm⟩ := exists_nat_ge ‖h x‖
    exact (show ‖h x‖ₑ ^ p.toReal = ‖czTrunc h m x‖ₑ ^ p.toReal by simp [czTrunc, hm]).trans_le
      (le_iSup (fun k => ‖czTrunc h k x‖ₑ ^ p.toReal) m)
  rw [hsup, lintegral_iSup' (fun m =>
      (czTrunc_aestronglyMeasurable (Lp.aestronglyMeasurable _) m).eNorm.pow_const p.toReal)
      (Eventually.of_forall fun x a b hab => by
        dsimp only [czTrunc]; gcongr
        split_ifs with ha hb
        · exact le_rfl
        · exact (hb (ha.trans (Nat.cast_le.mpr hab))).elim
        · simp
        · exact le_rfl)]
  have hpow_le : (⨆ m : ℕ, ∫⁻ x, ‖czTrunc h m x‖ₑ ^ p.toReal) ≤
      (ENNReal.ofReal (czStrongConst n p * (D.A + D.B)) * eLpNorm f p volume) ^ p.toReal :=
    iSup_le fun m => by
      have h1 := htrunc_bound m
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_trans zero_lt_one hp₁).ne' hp_top.ne
        (czTrunc_aestronglyMeasurable (Lp.aestronglyMeasurable _) m)] at h1
      have h2 := ENNReal.rpow_le_rpow h1 (by linarith : 0 ≤ p.toReal)
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one] at h2
  exact (ENNReal.rpow_le_rpow hpow_le (by positivity)).trans_eq (by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one])

/-! ### Theorem 0.4 (Combined Capstone) -/

/-- **Theorem 0.4 (Calderón–Zygmund Decomposition and Singular Integrals on `𝕋ⁿ`).**
Packages periodic CZ stopping-cube decomposition, Hilbert-valued Hörmander weak `(1, 1)` unique
extension and strong `(p, p)` (`1 < p ≤ 2`), and scalar `H = ℂ` strong `(p, p)` (`1 < p < ∞`). -/
theorem thm_calderon_zygmund (n : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (∀ (f : UnitAddTorus (Fin n) → ℂ) (lam : ℝ),
      Integrable f volume → ∫ y, ‖f y‖ < lam →
      let cubes := {Q : DyadicCube n // IsCZCube f lam Q}
      Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) ∧
      (∀ x, f x = czGood f lam x + ∑' Q : cubes, czBad f Q.1 x) ∧
      (∀ᵐ x, ‖czGood f lam x‖ ≤ (2 : ℝ) ^ n * lam) ∧
      (∫ x, ‖czGood f lam x‖ ≤ ∫ x, ‖f x‖) ∧
      (∀ Q : cubes, Function.support (czBad f Q.1) ⊆ Q.1.toSet ∧
        ∫ x in Q.1.toSet, czBad f Q.1 x = 0 ∧
        ∫ x, ‖czBad f Q.1 x‖ ≤ (2 : ℝ) ^ (n + 1) * lam * volume.real Q.1.toSet) ∧
      (∑' Q : cubes, volume Q.1.toSet ≤ ENNReal.ofReal (lam⁻¹ * ∫ y, ‖f y‖))) ∧
    (∀ D : HormanderData n H,
      0 < czWeakConst n ∧
      (∀ (f : UnitAddTorus (Fin n) → ℂ) (hf : MemLp f 2 volume),
        czExtend D f =ᵐ[volume] (D.op (hf.toLp f) : UnitAddTorus (Fin n) → H)) ∧
      WeakType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtend D) 1
        (czWeakConst n * (D.A + D.B)) ∧
      (∀ (S : (UnitAddTorus (Fin n) → ℂ) → (UnitAddTorus (Fin n) → H)),
        (∀ (g : UnitAddTorus (Fin n) → ℂ) (hg : MemLp g 2 volume),
          S g =ᵐ[volume] (D.op (hg.toLp g) : UnitAddTorus (Fin n) → H)) →
        (∀ (f : UnitAddTorus (Fin n) → ℂ), Integrable f volume →
          ∀ (g : ℕ → UnitAddTorus (Fin n) → ℂ), (∀ k, MemLp (g k) 2 volume) →
          Filter.Tendsto (fun k => ∫ x, ‖f x - g k x‖) Filter.atTop (𝓝 0) →
          ∀ ε : ℝ, 0 < ε →
            Filter.Tendsto (fun k => distFunc volume (fun x => S f x - S (g k) x) ε)
              Filter.atTop (𝓝 0)) →
        ∀ f : UnitAddTorus (Fin n) → ℂ, Integrable f volume →
          S f =ᵐ[volume] czExtend D f) ∧
      (∀ p : ℝ≥0∞, 1 < p → p ≤ 2 →
        0 < czStrongConst n p ∧
        StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtend D) p
          (czStrongConst n p * (D.A + D.B)))) ∧
    (∀ D : HormanderData n ℂ, ∀ p : ℝ≥0∞, 1 < p → p < ∞ →
      0 < czStrongConst n p ∧
      StrongType (volume : Measure (UnitAddTorus (Fin n))) volume (czExtend D) p
        (czStrongConst n p * (D.A + D.B))) :=
  ⟨fun _ _ hf hlam => calderon_zygmund_decomposition hf hlam,
   fun D => ⟨czWeakConst_pos n, fun _ hf => czExtend_ae_eq_op D hf, czExtend_weakType_one D,
     fun S hS2 hSc _ hf => czExtend_unique D S hS2 hSc hf,
     fun p hp₁ hp₂ => ⟨czStrongConst_pos n hp₁ (hp₂.trans_lt (by norm_num)),
       czExtend_strongType_le_two D hp₁ hp₂⟩⟩,
   fun D p hp₁ hp_top => ⟨czStrongConst_pos n hp₁ hp_top,
     czExtend_strongType_complex D hp₁ hp_top⟩⟩

end BotgeAnalysis3Lean.Core
