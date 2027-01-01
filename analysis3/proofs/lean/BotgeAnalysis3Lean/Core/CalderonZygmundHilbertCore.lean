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
# Hilbert-to-Hilbert Calderón–Zygmund Theory on `𝕋ⁿ`

Completes the full vector-valued statement of Theorem 0.4 (`thm:book-calderon-zygmund`) of
Analysis Book Three for operators `T : L²(𝕋ⁿ; H₁) → L²(𝕋ⁿ; H₂)` between arbitrary complex
Hilbert spaces `H₁, H₂`:

* `calderon_zygmund_decomposition_vec`: dyadic stopping-cube decomposition for `f ∈ L¹(𝕋ⁿ; H₁)`.
* `HormanderDataHH n H₁ H₂`: operator-valued kernel `K : 𝕋ⁿ → (H₁ →L[ℂ] H₂)` with Hörmander
  condition `∫_{d(x,0) ≥ 2 d(y,0)} ‖K(x - y) - K(x)‖_{op} ≤ B`.
* `czWeakConstHH`, `czStrongConstHH`, `czExtendHH`: unique weak-type `(1, 1)` extension to
  `L¹(𝕋ⁿ; H₁)` and strong-type `(p, p)` bounds for `1 < p ≤ 2` via Marcinkiewicz interpolation.
* `HormanderDataHH.adjoint`: adjoint kernel `K^*(x) = (K(-x))^*` giving strong-type `(p, p)` for
  all `1 < p < ∞` by Hilbert-space duality.
* `thm_calderon_zygmund_hilbert`: combined `H₁ → H₂` Calderón–Zygmund theorem.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Topology ComplexConjugate InnerProductSpace
open Filter MeasureTheory Set
namespace BotgeAnalysis3Lean.Core

section Helpers

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Canonical abbreviation for the unit `n`-torus `UnitAddTorus (Fin n)`. -/
abbrev TorusHH (n : ℕ) := UnitAddTorus (Fin n)

private theorem volume_torusHH_univ (n : ℕ) : (volume : Measure (TorusHH n)) Set.univ = 1 := by
  have h := (DyadicCube.root n).volume_eq; rw [DyadicCube.root_toSet] at h
  simpa [DyadicCube.root] using h

theorem eLpNorm_two_eq_ofReal_normHH {F : Type*} [NormedAddCommGroup F]
    (u : Lp F 2 (volume : Measure (TorusHH n))) :
    eLpNorm (u : TorusHH n → F) 2 volume = ENNReal.ofReal ‖u‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]

theorem lintegral_eNorm_le_ofReal_normHH {F : Type*} [NormedAddCommGroup F]
    (u : Lp F 2 (volume : Measure (TorusHH n))) :
    ∫⁻ x, ‖(u : TorusHH n → F) x‖ₑ ≤ ENNReal.ofReal ‖u‖ := by
  have : IsProbabilityMeasure (volume : Measure (TorusHH n)) := ⟨volume_torusHH_univ n⟩
  rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u), ← eLpNorm_two_eq_ofReal_normHH]
  exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two

theorem measurableSet_torusDist_geHH (r : ℝ) :
    MeasurableSet {x : TorusHH n | r ≤ torusDist x 0} :=
  (isClosed_le continuous_const
    ((continuous_torusNorm n).comp (continuous_id.sub continuous_const))).measurableSet

theorem measurePreserving_sub_fstHH :
    MeasurePreserving (fun p : TorusHH n × TorusHH n => (p.1 - p.2, p.2))
      ((volume : Measure (TorusHH n)).prod volume)
      ((volume : Measure (TorusHH n)).prod volume) := by
  let μ : Measure (TorusHH n) := volume
  let e : TorusHH n × TorusHH n ≃ᵐ TorusHH n × TorusHH n :=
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

theorem lintegral_finset_sum_aeHH {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem ae_eq_of_forall_distFunc_sub_eq_zeroHH {F : Type*} [NormedAddCommGroup F]
    {f g : TorusHH n → F}
    (h0 : ∀ ε : ℝ, 0 < ε → distFunc volume (fun x => f x - g x) ε = 0) : f =ᵐ[volume] g := by
  have hunion : {x : TorusHH n | f x ≠ g x} =
      ⋃ m : ℕ, {x | (1 / ((m : ℝ) + 1)) < ‖f x - g x‖} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hne => exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
      fun ⟨m, hm⟩ heq => by
        rw [heq, sub_self, norm_zero] at hm
        linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]⟩
  rw [Filter.EventuallyEq, ae_iff]; change volume {x : TorusHH n | f x ≠ g x} = 0
  rw [hunion, measure_iUnion_null_iff]; exact fun m => h0 (1 / ((m : ℝ) + 1)) (by positivity)

theorem distFunc_tendsto_zero_of_ae_tendstoHH {F : Type*} [NormedAddCommGroup F]
    {u : ℕ → TorusHH n → F} {v : TorusHH n → F}
    (hu : ∀ m, AEStronglyMeasurable (u m) volume) (hv : AEStronglyMeasurable v volume)
    (htend : ∀ᵐ x : TorusHH n, Filter.Tendsto (fun m => u m x) Filter.atTop (𝓝 (v x)))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun m => distFunc volume (fun x => u m x - v x) ε) Filter.atTop (𝓝 0) := by
  let u' : ℕ → TorusHH n → F := fun m => (hu m).mk (u m); let v' : TorusHH n → F := hv.mk v
  have hmeas_d : ∀ m, Measurable (fun x => ‖u' m x - v' x‖) := fun m =>
    ((hu m).stronglyMeasurable_mk.sub hv.stronglyMeasurable_mk).norm.measurable
  have htend' : ∀ᵐ x : TorusHH n, Filter.Tendsto (fun m => u' m x) Filter.atTop (𝓝 (v' x)) := by
    filter_upwards [htend, hv.ae_eq_mk, ae_all_iff.mpr fun m => (hu m).ae_eq_mk] with x hx hvx hux
    dsimp only [u', v']; rw [← hvx]; exact hx.congr fun m => hux m
  have h1 : Filter.Tendsto (fun m => ∫⁻ x, (Set.Ioi ε).indicator (1 : ℝ → ℝ≥0∞) ‖u' m x - v' x‖)
      Filter.atTop (𝓝 (∫⁻ _x : TorusHH n, (0 : ℝ≥0∞))) := by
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

theorem integral_norm_sub_triHH {F : Type*} [NormedAddCommGroup F] {f g h : TorusHH n → F}
    (hf : Integrable f volume) (hg : Integrable g volume) (hh : Integrable h volume) :
    ∫ x, ‖g x - h x‖ ≤ (∫ x, ‖f x - g x‖) + ∫ x, ‖f x - h x‖ := by
  have hi1 : Integrable (fun x => ‖f x - g x‖) volume := (hf.sub hg).norm
  have hi2 : Integrable (fun x => ‖f x - h x‖) volume := (hf.sub hh).norm
  rw [← integral_add hi1 hi2]
  refine integral_mono (hg.sub hh).norm (hi1.add hi2) fun x => ?_
  rw [show g x - h x = (f x - h x) - (f x - g x) by abel]
  exact (norm_sub_le _ _).trans_eq (add_comm _ _)

theorem conjExp_boundsHH {p : ℝ≥0∞} (h2lt : (2 : ℝ≥0∞) < p) (hp_top : p < ∞) :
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

/-! ### Vector height truncation on `𝕋ⁿ → E` -/

/-- Height truncation `f(x) · 1_{‖f(x)‖ ≤ k}` for a Banach-valued function `f : 𝕋ⁿ → E`. -/
def czTruncVec (f : UnitAddTorus (Fin n) → E) (k : ℕ) (x : UnitAddTorus (Fin n)) : E :=
  if ‖f x‖ ≤ (k : ℝ) then f x else 0

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem czTruncVec_norm_le (f : UnitAddTorus (Fin n) → E) (k : ℕ) (x : UnitAddTorus (Fin n)) :
    ‖czTruncVec f k x‖ ≤ (k : ℝ) := by
  unfold czTruncVec; split_ifs with h
  · exact h
  · rw [norm_zero]; exact Nat.cast_nonneg k

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem czTruncVec_norm_le_self (f : UnitAddTorus (Fin n) → E) (k : ℕ) (x : UnitAddTorus (Fin n)) :
    ‖czTruncVec f k x‖ ≤ ‖f x‖ := by
  unfold czTruncVec; split_ifs with h <;> simp

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem czTruncVec_aestronglyMeasurable {f : UnitAddTorus (Fin n) → E}
    (hf : AEStronglyMeasurable f volume) (k : ℕ) :
    AEStronglyMeasurable (czTruncVec f k) volume := by
  let g := hf.mk f
  have hsm : StronglyMeasurable (fun x => if ‖g x‖ ≤ (k : ℝ) then g x else 0) :=
    StronglyMeasurable.ite (measurableSet_Iic.preimage hf.stronglyMeasurable_mk.norm.measurable)
      hf.stronglyMeasurable_mk stronglyMeasurable_const
  exact hsm.aestronglyMeasurable.congr (hf.ae_eq_mk.mono fun x hx => by
    dsimp only [czTruncVec, g]; rw [hx])

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem czTruncVec_memLp_top {f : UnitAddTorus (Fin n) → E}
    (hf : AEStronglyMeasurable f volume) (k : ℕ) : MemLp (czTruncVec f k) ∞ volume :=
  memLp_top_of_bound (czTruncVec_aestronglyMeasurable hf k) (k : ℝ)
    (Eventually.of_forall (czTruncVec_norm_le f k))

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem czTruncVec_memLp_two {f : UnitAddTorus (Fin n) → E}
    (hf : AEStronglyMeasurable f volume) (k : ℕ) : MemLp (czTruncVec f k) 2 volume :=
  (czTruncVec_memLp_top hf k).mono_exponent le_top

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem czTruncVec_tendsto_L1 {f : UnitAddTorus (Fin n) → E} (hf : Integrable f volume) :
    Filter.Tendsto (fun k : ℕ => ∫ x, ‖f x - czTruncVec f k x‖) Filter.atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _x : TorusHH n, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun k => (hf.aestronglyMeasurable.sub
      (czTruncVec_aestronglyMeasurable hf.aestronglyMeasurable k)).norm)
    hf.norm (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (norm_nonneg _)]; unfold czTruncVec; split_ifs <;> simp
  · obtain ⟨K, hK⟩ := exists_nat_ge ‖f x‖
    exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => by
      have hle : ‖f x‖ ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk); simp [czTruncVec, hle]

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem czTruncVec_tendsto_L2 {f : UnitAddTorus (Fin n) → E} (hf : MemLp f 2 volume) :
    Filter.Tendsto
      (fun k : ℕ => ‖hf.toLp f - (czTruncVec_memLp_two hf.aestronglyMeasurable k).toLp
        (czTruncVec f k)‖) Filter.atTop (𝓝 0) := by
  have hsq : Filter.Tendsto (fun k : ℕ => ∫ x, ‖f x - czTruncVec f k x‖ ^ 2)
      Filter.atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x : TorusHH n, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2)
      (fun k => ((hf.aestronglyMeasurable.sub
        (czTruncVec_aestronglyMeasurable hf.aestronglyMeasurable k)).norm.pow 2))
      hf.norm.integrable_sq (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; unfold czTruncVec; split_ifs <;> simp
    · obtain ⟨K, hK⟩ := exists_nat_ge ‖f x‖
      exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => by
        have hle : ‖f x‖ ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk); simp [czTruncVec, hle]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k => ?_
  dsimp only [Function.comp_def]
  rw [← Real.sqrt_sq (norm_nonneg _), cz_Lp2_norm_sq_eq]
  congr 1; refine integral_congr_ae ?_
  let hfk := czTruncVec_memLp_two hf.aestronglyMeasurable k
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hfk.toLp (czTruncVec f k)),
    hf.coeFn_toLp, hfk.coeFn_toLp] with x hx1 hx2 hx3
  rw [hx1, Pi.sub_apply, hx2, hx3]

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem czTruncVec_fast_seq {f : UnitAddTorus (Fin n) → E} (hf : Integrable f volume) :
    ∃ idx : ℕ → ℕ, ∀ m : ℕ, ∫ x, ‖f x - czTruncVec f (idx m) x‖ ≤ (2 : ℝ)⁻¹ ^ (2 * m) := by
  have hex : ∀ m : ℕ, ∃ K : ℕ, ∫ x, ‖f x - czTruncVec f K x‖ ≤ (2 : ℝ)⁻¹ ^ (2 * m) := fun m => by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (czTruncVec_tendsto_L1 hf) ((2 : ℝ)⁻¹ ^ (2 * m))
      (by positivity)
    have h1 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h1
    exact ⟨K, h1.le⟩
  exact Classical.axiomOfChoice hex

end Helpers

/-! ### Part 1: Vector-valued Calderón–Zygmund decomposition on `𝕋ⁿ` -/

section VectorCZDecomp

variable {n : ℕ} {H₁ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]

/-- Scalar norm surrogate `x ↦ (‖f x‖ : ℂ)` allowing direct reuse of `IsCZCube`. -/
def czNormFn (f : UnitAddTorus (Fin n) → H₁) (x : UnitAddTorus (Fin n)) : ℂ :=
  (‖f x‖ : ℂ)

omit [NormedSpace ℂ H₁] [CompleteSpace H₁] in
private theorem norm_czNormFn (f : TorusHH n → H₁) (x : TorusHH n) : ‖czNormFn f x‖ = ‖f x‖ := by
  simp [czNormFn]

omit [NormedSpace ℂ H₁] [CompleteSpace H₁] in
private theorem integrable_czNormFn {f : TorusHH n → H₁} (hf : Integrable f volume) :
    Integrable (czNormFn f) volume :=
  Complex.ofRealCLM.integrable_comp hf.norm

/-- Cube average `μ(Q)⁻¹ ∫_Q f` for a Banach-valued function `f : 𝕋ⁿ → H₁`. -/
def cubeAvgVec (f : UnitAddTorus (Fin n) → H₁) (Q : DyadicCube n) : H₁ :=
  (volume.real Q.toSet)⁻¹ • ∫ y in Q.toSet, f y

omit [CompleteSpace H₁] in
/-- Norm bound `‖cubeAvgVec f Q‖ ≤ cubeAbsAvg (czNormFn f) Q`. -/
theorem norm_cubeAvgVec_le (f : UnitAddTorus (Fin n) → H₁) (Q : DyadicCube n) :
    ‖cubeAvgVec f Q‖ ≤ cubeAbsAvg (czNormFn f) Q := by
  unfold cubeAvgVec cubeAbsAvg
  have hvr_nn : 0 ≤ volume.real Q.toSet := by unfold Measure.real; exact ENNReal.toReal_nonneg
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvr_nn)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
    (inv_nonneg.mpr hvr_nn)
  exact integral_congr_ae (Eventually.of_forall fun y => (norm_czNormFn f y).symm)

/-- Good part of the vector Calderón–Zygmund decomposition at height `lam`. -/
def czGoodVec (f : UnitAddTorus (Fin n) → H₁) (lam : ℝ) (x : UnitAddTorus (Fin n)) : H₁ :=
  by
    classical
    exact if h : ∃ Q : DyadicCube n, IsCZCube (czNormFn f) lam Q ∧ x ∈ Q.toSet then
      cubeAvgVec f (Classical.choose h)
    else f x

/-- Bad piece supported on a dyadic cube `Q` with zero integral. -/
def czBadVec (f : UnitAddTorus (Fin n) → H₁) (Q : DyadicCube n) : UnitAddTorus (Fin n) → H₁ :=
  Q.toSet.indicator fun y => f y - cubeAvgVec f Q

omit [CompleteSpace H₁] in
theorem czBadVec_support_subset (f : UnitAddTorus (Fin n) → H₁) (Q : DyadicCube n) :
    Function.support (czBadVec f Q) ⊆ Q.toSet :=
  Set.support_indicator_subset

theorem czBadVec_integral_eq_zero {f : UnitAddTorus (Fin n) → H₁} (hf : Integrable f volume)
    (Q : DyadicCube n) : ∫ x in Q.toSet, czBadVec f Q x = 0 := by
  have hQ_ne : volume.real Q.toSet ≠ 0 :=
    (ENNReal.toReal_pos Q.volume_pos.ne' (measure_lt_top volume _).ne).ne'
  unfold czBadVec
  rw [setIntegral_congr_fun Q.measurableSet fun x hx => Set.indicator_of_mem hx _]
  rw [integral_sub hf.integrableOn (integrableOn_const (measure_lt_top volume _).ne),
    setIntegral_const, cubeAvgVec, smul_smul, mul_inv_cancel₀ hQ_ne, one_smul, sub_self]

theorem czBadVec_integral_univ_eq_zero {f : UnitAddTorus (Fin n) → H₁} (hf : Integrable f volume)
    (Q : DyadicCube n) : ∫ x, czBadVec f Q x = 0 := by
  have hQ_ne : volume.real Q.toSet ≠ 0 :=
    (ENNReal.toReal_pos Q.volume_pos.ne' (measure_lt_top volume _).ne).ne'
  rw [czBadVec, integral_indicator Q.measurableSet]
  rw [integral_sub hf.integrableOn (integrableOn_const (measure_lt_top volume _).ne),
    setIntegral_const, cubeAvgVec, smul_smul, mul_inv_cancel₀ hQ_ne, one_smul, sub_self]

omit [CompleteSpace H₁] in
theorem czBadVec_l1_le_two_mul_cube {f : UnitAddTorus (Fin n) → H₁} (hf : Integrable f volume)
    (Q : DyadicCube n) : ∫ x, ‖czBadVec f Q x‖ ≤ 2 * ∫ x in Q.toSet, ‖f x‖ := by
  have hQ_pos : 0 < volume.real Q.toSet :=
    ENNReal.toReal_pos Q.volume_pos.ne' (measure_lt_top volume _).ne
  calc ∫ x, ‖czBadVec f Q x‖
      = ∫ x in Q.toSet, ‖f x - cubeAvgVec f Q‖ := by
        rw [← integral_indicator Q.measurableSet]
        exact integral_congr_ae (Eventually.of_forall fun x => by
          by_cases hx : x ∈ Q.toSet <;> simp [czBadVec, hx])
    _ ≤ ∫ x in Q.toSet, (‖f x‖ + ‖cubeAvgVec f Q‖) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hf.norm.integrableOn.add (integrableOn_const (measure_lt_top volume _).ne))
          (Eventually.of_forall fun _ => norm_sub_le _ _)
    _ = (∫ x in Q.toSet, ‖f x‖) + volume.real Q.toSet * ‖cubeAvgVec f Q‖ := by
        rw [integral_add hf.norm.integrableOn (integrableOn_const (measure_lt_top volume _).ne),
          setIntegral_const, smul_eq_mul]
    _ ≤ 2 * ∫ x in Q.toSet, ‖f x‖ := by
        have havg : volume.real Q.toSet * ‖cubeAvgVec f Q‖ ≤ ∫ x in Q.toSet, ‖f x‖ := by
          have h := mul_le_mul_of_nonneg_left (norm_cubeAvgVec_le f Q) hQ_pos.le
          rw [cubeAbsAvg, ← mul_assoc, mul_inv_cancel₀ hQ_pos.ne', one_mul] at h
          exact h.trans_eq (integral_congr_ae (Eventually.of_forall fun y => norm_czNormFn f y))
        linarith

omit [CompleteSpace H₁] in
theorem czGoodVec_eq_of_mem {f : UnitAddTorus (Fin n) → H₁} {lam : ℝ} {Q : DyadicCube n}
    (hQ : IsCZCube (czNormFn f) lam Q) {x : UnitAddTorus (Fin n)} (hx : x ∈ Q.toSet) :
    czGoodVec f lam x = cubeAvgVec f Q := by
  classical
  have hex : ∃ Q' : DyadicCube n, IsCZCube (czNormFn f) lam Q' ∧ x ∈ Q'.toSet := ⟨Q, hQ, hx⟩
  simp only [czGoodVec, hex, ↓reduceDIte]
  obtain ⟨hQ', hx'⟩ := Classical.choose_spec hex
  have heq : Classical.choose hex = Q := by
    by_contra hne
    exact Set.disjoint_left.mp (isCZCube_pairwiseDisjoint (czNormFn f) lam hQ' hQ hne) hx' hx
  rw [heq]

omit [CompleteSpace H₁] in
theorem czGoodVec_eq_of_notMem {f : UnitAddTorus (Fin n) → H₁} {lam : ℝ}
    {x : UnitAddTorus (Fin n)} (hx : x ∉ czBadUnion (czNormFn f) lam) :
    czGoodVec f lam x = f x := by
  classical
  have hno : ¬ ∃ Q : DyadicCube n, IsCZCube (czNormFn f) lam Q ∧ x ∈ Q.toSet := by
    rintro ⟨Q, hQ, hxQ⟩; exact hx (Set.mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxQ⟩)
  simp only [czGoodVec, hno, ↓reduceDIte]

omit [CompleteSpace H₁] in
theorem czGoodVec_aestronglyMeasurable {f : UnitAddTorus (Fin n) → H₁}
    (hf : Integrable f volume) (lam : ℝ) : AEStronglyMeasurable (czGoodVec f lam) volume := by
  let cubes := {Q : DyadicCube n // IsCZCube (czNormFn f) lam Q}
  have hpw : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) := fun Q₁ Q₂ hne =>
    isCZCube_pairwiseDisjoint (czNormFn f) lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  have hbu_meas : MeasurableSet (czBadUnion (czNormFn f) lam) :=
    MeasurableSet.iUnion fun Q => Q.1.measurableSet
  let hfun : TorusHH n → H₁ := (czBadUnion (czNormFn f) lam)ᶜ.indicator f +
    fun x => ∑' Q : cubes, Q.1.toSet.indicator (fun _ => cubeAvgVec f Q.1) x
  have heq : czGoodVec f lam = hfun := funext fun x => by
    dsimp only [hfun, Pi.add_apply]
    by_cases hx : x ∈ czBadUnion (czNormFn f) lam
    · obtain ⟨Q₀, hxQ₀⟩ := Set.mem_iUnion.mp hx
      rw [czGoodVec_eq_of_mem Q₀.2 hxQ₀, Set.indicator_of_notMem (by simp [hx]), zero_add,
        tsum_eq_single Q₀ (fun Q hne => Set.indicator_of_notMem
          (fun hxQ => Set.disjoint_left.mp (hpw hne) hxQ hxQ₀) _), Set.indicator_of_mem hxQ₀]
    · rw [czGoodVec_eq_of_notMem hx, Set.indicator_of_mem hx,
        (tsum_congr fun Q => Set.indicator_of_notMem
          (fun hxQ => hx (Set.mem_iUnion.mpr ⟨Q, hxQ⟩)) _).trans tsum_zero, add_zero]
  rw [heq]
  refine (hf.aestronglyMeasurable.indicator hbu_meas.compl).add ?_
  refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset cubes))
    (f := fun s : Finset cubes => fun x : TorusHH n =>
      ∑ Q ∈ s, Q.1.toSet.indicator (fun _ => cubeAvgVec f Q.1) x)
    (fun s : Finset cubes =>
      Finset.aestronglyMeasurable_fun_sum s fun Q _ =>
        (aestronglyMeasurable_const (b := cubeAvgVec f Q.1)).indicator Q.1.measurableSet)
    (Eventually.of_forall fun x => ?_)
  have hhas : HasSum (fun Q : cubes => Q.1.toSet.indicator (fun _ => cubeAvgVec f Q.1) x)
      (∑' Q : cubes, Q.1.toSet.indicator (fun _ => cubeAvgVec f Q.1) x) := by
    by_cases hx : x ∈ czBadUnion (czNormFn f) lam
    · obtain ⟨Q₀, hxQ₀⟩ := Set.mem_iUnion.mp hx
      have hs : HasSum (fun Q : cubes => Q.1.toSet.indicator (fun _ => cubeAvgVec f Q.1) x)
          (Q₀.1.toSet.indicator (fun _ => cubeAvgVec f Q₀.1) x) :=
        hasSum_single Q₀ fun Q hne => Set.indicator_of_notMem
          (fun hxQ => Set.disjoint_left.mp (hpw hne) hxQ hxQ₀) _
      rwa [hs.tsum_eq]
    · have h0 : (fun Q : cubes => Q.1.toSet.indicator (fun _ => cubeAvgVec f Q.1) x) = 0 :=
        funext fun Q => Set.indicator_of_notMem (fun hxQ => hx (Set.mem_iUnion.mpr ⟨Q, hxQ⟩)) _
      have hs : HasSum (fun Q : cubes => Q.1.toSet.indicator (fun _ => cubeAvgVec f Q.1) x) 0 := by
        rw [h0]; exact hasSum_zero
      rwa [hs.tsum_eq]
  simpa [HasSum, SummationFilter.unconditional] using hhas

omit [CompleteSpace H₁] in
theorem czGoodVec_ae_norm_le {f : UnitAddTorus (Fin n) → H₁} (hf : Integrable f volume)
    {lam : ℝ} (hlam : ∫ y, ‖f y‖ < lam) :
    ∀ᵐ x : UnitAddTorus (Fin n), ‖czGoodVec f lam x‖ ≤ (2 : ℝ) ^ n * lam := by
  have hfn_int := integrable_czNormFn hf
  have hlam' : ∫ y, ‖czNormFn f y‖ < lam := by
    simpa only [norm_czNormFn] using hlam
  filter_upwards [czGood_ae_norm_le hfn_int hlam'] with x hx
  by_cases hmem : x ∈ czBadUnion (czNormFn f) lam
  · obtain ⟨Q₀, hxQ₀⟩ := Set.mem_iUnion.mp hmem
    rw [czGoodVec_eq_of_mem Q₀.2 hxQ₀]
    exact (norm_cubeAvgVec_le f Q₀.1).trans (isCZCube_avg_le hfn_int hlam' Q₀.2)
  · rw [czGoodVec_eq_of_notMem hmem, ← norm_czNormFn f x, ← czGood_eq_of_notMem hmem]
    exact hx

omit [CompleteSpace H₁] in
theorem czGoodVec_l1_le {f : UnitAddTorus (Fin n) → H₁} (hf : Integrable f volume)
    {lam : ℝ} (hlam : ∫ y, ‖f y‖ < lam) :
    ∫ x, ‖czGoodVec f lam x‖ ≤ ∫ x, ‖f x‖ := by
  have hfn_int := integrable_czNormFn hf
  have hlam' : ∫ y, ‖czNormFn f y‖ < lam := by simpa only [norm_czNormFn] using hlam
  have hg_int : Integrable (fun x => ‖czGoodVec f lam x‖) volume :=
    (memLp_top_of_bound (czGoodVec_aestronglyMeasurable hf lam) ((2 : ℝ) ^ n * lam)
      (czGoodVec_ae_norm_le hf hlam)).mono_exponent le_top |> memLp_one_iff_integrable.mp |>.norm
  have hgn_int : Integrable (fun x => ‖czGood (czNormFn f) lam x‖) volume :=
    (czGood_integrable hfn_int hlam').norm
  refine (integral_mono hg_int hgn_int fun x => ?_).trans
    ((czGood_l1_le hfn_int hlam').trans_eq (integral_congr_ae (Eventually.of_forall
      fun y => norm_czNormFn f y)))
  by_cases hmem : x ∈ czBadUnion (czNormFn f) lam
  · obtain ⟨Q₀, hxQ₀⟩ := Set.mem_iUnion.mp hmem
    rw [czGoodVec_eq_of_mem Q₀.2 hxQ₀, czGood_eq_of_mem_cube Q₀.2 hxQ₀]
    have h1 := norm_cubeAvgVec_le f Q₀.1
    have h2 : cubeAvg (czNormFn f) Q₀.1 = ((cubeAbsAvg (czNormFn f) Q₀.1 : ℝ) : ℂ) := by
      unfold cubeAvg cubeAbsAvg czNormFn
      have h := Complex.ofRealCLM.integral_comp_comm
        (hf.norm.integrableOn (s := Q₀.1.toSet))
      rw [show (∫ y in Q₀.1.toSet, (‖f y‖ : ℂ)) = ((∫ y in Q₀.1.toSet, ‖f y‖ : ℝ) : ℂ) from h]
      simp [Complex.real_smul, Complex.ofReal_mul]
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (cubeAbsAvg_nonneg _ _)]
    exact h1
  · rw [czGoodVec_eq_of_notMem hmem, czGood_eq_of_notMem hmem, norm_czNormFn]

omit [CompleteSpace H₁] in
theorem czBadVec_tsum_l1_le {f : UnitAddTorus (Fin n) → H₁} (hf : Integrable f volume) (lam : ℝ) :
    ∑' Q : {Q : DyadicCube n // IsCZCube (czNormFn f) lam Q}, ∫ x, ‖czBadVec f Q.1 x‖ ≤
      2 * ∫ x, ‖f x‖ := by
  let cubes := {Q : DyadicCube n // IsCZCube (czNormFn f) lam Q}
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) := fun Q₁ Q₂ hne =>
    isCZCube_pairwiseDisjoint (czNormFn f) lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  have hhs := hasSum_integral_iUnion (fun Q : cubes => Q.1.measurableSet) hdisj
    hf.norm.integrableOn
  calc ∑' Q : cubes, ∫ x, ‖czBadVec f Q.1 x‖
      ≤ ∑' Q : cubes, (2 * ∫ x in Q.1.toSet, ‖f x‖) :=
        Summable.tsum_le_tsum (fun Q => czBadVec_l1_le_two_mul_cube hf Q.1)
          (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
            (fun Q => czBadVec_l1_le_two_mul_cube hf Q.1) (hhs.summable.mul_left 2))
          (hhs.summable.mul_left 2)
    _ = 2 * ∫ x in czBadUnion (czNormFn f) lam, ‖f x‖ := by
        rw [tsum_mul_left, hhs.tsum_eq]; rfl
    _ ≤ 2 * ∫ x, ‖f x‖ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hf.norm (Eventually.of_forall fun _ => norm_nonneg _))
        (by norm_num)

omit [CompleteSpace H₁] in
theorem cz_pointwise_decomp_vec (f : UnitAddTorus (Fin n) → H₁) (lam : ℝ)
    (x : UnitAddTorus (Fin n)) :
    f x = czGoodVec f lam x +
      ∑' Q : {Q : DyadicCube n // IsCZCube (czNormFn f) lam Q}, czBadVec f Q.1 x := by
  let cubes := {Q : DyadicCube n // IsCZCube (czNormFn f) lam Q}
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) := fun Q₁ Q₂ hne =>
    isCZCube_pairwiseDisjoint (czNormFn f) lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  by_cases hmem : x ∈ czBadUnion (czNormFn f) lam
  · obtain ⟨Q₀, hxQ₀⟩ := Set.mem_iUnion.mp hmem
    rw [czGoodVec_eq_of_mem Q₀.2 hxQ₀, tsum_eq_single Q₀ (fun Q hne =>
        by unfold czBadVec; exact Set.indicator_of_notMem
            (fun hxQ => Set.disjoint_left.mp (hdisj hne) hxQ hxQ₀) _),
      czBadVec, Set.indicator_of_mem hxQ₀, add_sub_cancel]
  · rw [czGoodVec_eq_of_notMem hmem, (tsum_congr fun Q => by
        unfold czBadVec; exact Set.indicator_of_notMem
          (fun hxQ => hmem (Set.mem_iUnion.mpr ⟨Q, hxQ⟩)) _).trans tsum_zero, add_zero]

/-- **Vector-valued Calderón–Zygmund decomposition on `𝕋ⁿ`** (Theorem 0.4, Part 1 for `H₁`). -/
theorem calderon_zygmund_decomposition_vec {f : UnitAddTorus (Fin n) → H₁}
    (hf : Integrable f volume) {lam : ℝ} (hlam : ∫ y, ‖f y‖ < lam) :
    let cubes := {Q : DyadicCube n // IsCZCube (czNormFn f) lam Q}
    Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) ∧
    (∀ x, f x = czGoodVec f lam x + ∑' Q : cubes, czBadVec f Q.1 x) ∧
    (∀ᵐ x, ‖czGoodVec f lam x‖ ≤ (2 : ℝ) ^ n * lam) ∧
    (∫ x, ‖czGoodVec f lam x‖ ≤ ∫ x, ‖f x‖) ∧
    (∀ Q : cubes, Function.support (czBadVec f Q.1) ⊆ Q.1.toSet ∧
      ∫ x in Q.1.toSet, czBadVec f Q.1 x = 0 ∧
      ∫ x, ‖czBadVec f Q.1 x‖ ≤ (2 : ℝ) ^ (n + 1) * lam * volume.real Q.1.toSet) ∧
    (∑' Q : cubes, volume Q.1.toSet ≤ ENNReal.ofReal (lam⁻¹ * ∫ y, ‖f y‖)) := by
  have hfn_int := integrable_czNormFn hf
  have hlam' : ∫ y, ‖czNormFn f y‖ < lam := by simpa only [norm_czNormFn] using hlam
  have hlam_pos : 0 < lam := lt_of_le_of_lt (integral_nonneg fun _ => norm_nonneg _) hlam
  refine ⟨fun Q₁ Q₂ hne => isCZCube_pairwiseDisjoint (czNormFn f) lam Q₁.2 Q₂.2
      (fun h => hne (Subtype.ext h)),
    cz_pointwise_decomp_vec f lam,
    czGoodVec_ae_norm_le hf hlam,
    czGoodVec_l1_le hf hlam,
    fun Q => ⟨czBadVec_support_subset f Q.1, czBadVec_integral_eq_zero hf Q.1, ?_⟩,
    by simpa only [norm_czNormFn] using czCubes_tsum_volume_le hfn_int hlam_pos⟩
  have h1 := czBadVec_l1_le_two_mul_cube hf Q.1
  have hQ_pos : 0 < volume.real Q.1.toSet :=
    ENNReal.toReal_pos Q.1.volume_pos.ne' (measure_lt_top volume _).ne
  have h2 : cubeAbsAvg (czNormFn f) Q.1 ≤ (2 : ℝ) ^ n * lam :=
    isCZCube_avg_le hfn_int hlam' Q.2
  have h3 : ∫ x in Q.1.toSet, ‖f x‖ ≤ (2 : ℝ) ^ n * lam * volume.real Q.1.toSet := by
    have := mul_le_mul_of_nonneg_right h2 hQ_pos.le
    rw [cubeAbsAvg, show (volume.real Q.1.toSet)⁻¹ * (∫ y in Q.1.toSet, ‖czNormFn f y‖) *
        volume.real Q.1.toSet = ∫ y in Q.1.toSet, ‖f y‖ by
      rw [show (volume.real Q.1.toSet)⁻¹ * (∫ y in Q.1.toSet, ‖czNormFn f y‖) *
          volume.real Q.1.toSet = ∫ y in Q.1.toSet, ‖czNormFn f y‖ by field_simp]
      exact integral_congr_ae (Eventually.of_forall fun y => norm_czNormFn f y)] at this
    exact this
  rw [pow_succ]; linarith

omit [CompleteSpace H₁] in
theorem czBadVec_hasSum_L2 {f : UnitAddTorus (Fin n) → H₁} (hf : MemLp f ∞ volume)
    {t : ℝ} (ht : ∫ y, ‖f y‖ < t) :
    let cubes := {Q : DyadicCube n // IsCZCube (czNormFn f) t Q}
    let hf1 : Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent le_top)
    let hg : MemLp (czGoodVec f t) ∞ volume :=
      memLp_top_of_bound (czGoodVec_aestronglyMeasurable hf1 t) ((2 : ℝ) ^ n * t)
        (czGoodVec_ae_norm_le hf1 ht)
    let hb : MemLp (f - czGoodVec f t) 2 volume :=
      (hf.sub hg).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)
    let hbQ : ∀ Q : cubes, MemLp (czBadVec f Q.1) 2 volume := fun Q =>
      (((hf.sub (memLp_const (cubeAvgVec f Q.1))).indicator
        Q.1.measurableSet.nullMeasurableSet).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞))
    HasSum (fun Q : cubes => (hbQ Q).toLp (czBadVec f Q.1)) (hb.toLp (f - czGoodVec f t)) := by
  intro cubes hf1 hg hb hbQ
  have hfn_int := integrable_czNormFn hf1
  have ht' : ∫ y, ‖czNormFn f y‖ < t := by simpa only [norm_czNormFn] using ht
  have hb_top : MemLp (f - czGoodVec f t) ∞ volume := hf.sub hg
  let M : ℝ := (eLpNorm (f - czGoodVec f t) ∞ volume).toReal
  have hb_bound : ∀ᵐ x : TorusHH n, ‖(f - czGoodVec f t) x‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f - czGoodVec f t) (μ := volume)] with x hx
    rw [← eLpNorm_exponent_top hb_top.aestronglyMeasurable] at hx
    simpa [toReal_eNorm] using ENNReal.toReal_mono hb_top.eLpNorm_ne_top hx
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) := fun Q₁ Q₂ hne =>
    isCZCube_pairwiseDisjoint (czNormFn f) t Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  have hsum_vol : Summable (fun Q : cubes => volume.real Q.1.toSet) :=
    ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (czCubes_tsum_volume_le hfn_int
        (lt_of_le_of_lt (integral_nonneg fun _ => norm_nonneg _) ht')))
  change Filter.Tendsto (fun s : Finset cubes => ∑ Q ∈ s, (hbQ Q).toLp (czBadVec f Q.1))
    Filter.atTop (𝓝 (hb.toLp (f - czGoodVec f t)))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hsum_vol.hasSum (ε ^ 2 / (M ^ 2 + 1)) (by positivity)
  have hsum_coe_all : ∀ s' : Finset cubes, ((∑ Q ∈ s', (hbQ Q).toLp (czBadVec f Q.1) :
      Lp H₁ 2 volume) : TorusHH n → H₁) =ᵐ[volume] fun x => ∑ Q ∈ s', czBadVec f Q.1 x := by
    classical
    intro s'
    induction s' using Finset.induction with
    | empty => exact Lp.coeFn_zero H₁ 2 volume
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add ((hbQ a).toLp (czBadVec f a.1))
        (∑ Q ∈ s', (hbQ Q).toLp (czBadVec f Q.1)), (hbQ a).coeFn_toLp, ih] with x hx1 hx2 hx3
      rw [hx1, Pi.add_apply, hx2, hx3, Finset.sum_insert ha]
  refine ⟨s₀, fun s hs => ?_⟩
  have hsum_coe := hsum_coe_all s
  let R : Set (TorusHH n) := ⋃ Q : {Q : cubes // Q ∉ s}, Q.1.1.toSet
  have hR_meas : MeasurableSet R := MeasurableSet.iUnion fun Q => Q.1.1.measurableSet
  have hnorm_ae : ∀ᵐ x : TorusHH n,
      ‖((∑ Q ∈ s, (hbQ Q).toLp (czBadVec f Q.1)) - hb.toLp (f - czGoodVec f t) :
        Lp H₁ 2 volume) x‖ ^ 2 ≤ R.indicator (fun _ => M ^ 2) x := by
    filter_upwards [Lp.coeFn_sub (∑ Q ∈ s, (hbQ Q).toLp (czBadVec f Q.1))
      (hb.toLp (f - czGoodVec f t)), hsum_coe, hb.coeFn_toLp, hb_bound] with x hx1 hx2 hx3 hxM
    rw [hx1, Pi.sub_apply, hx2, hx3, Pi.sub_apply]
    by_cases hxR : x ∈ R
    · rw [Set.indicator_of_mem hxR]
      obtain ⟨Q₀, hxQ₀⟩ := Set.mem_iUnion.mp hxR
      have h0 : ∑ Q ∈ s, czBadVec f Q.1 x = 0 := Finset.sum_eq_zero fun Q hQs =>
        Set.indicator_of_notMem (fun hxQ =>
          Set.disjoint_left.mp (hdisj (fun h => Q₀.2 (by rwa [← h]))) hxQ hxQ₀) _
      rw [h0, zero_sub, norm_neg]
      rw [Pi.sub_apply] at hxM
      exact sq_le_sq' (by linarith [norm_nonneg (f x - czGoodVec f t x)]) hxM
    · rw [Set.indicator_of_notMem hxR]
      have hvan : (∑ Q ∈ s, czBadVec f Q.1 x) - (f x - czGoodVec f t x) = 0 := by
        by_cases hmem : x ∈ czBadUnion (czNormFn f) t
        · obtain ⟨Q₀, hxQ₀⟩ := Set.mem_iUnion.mp hmem
          have hQ₀s : Q₀ ∈ s := by
            by_contra hnot; exact hxR (Set.mem_iUnion.mpr ⟨⟨Q₀, hnot⟩, hxQ₀⟩)
          have hs1 : ∑ Q ∈ s, czBadVec f Q.1 x = czBadVec f Q₀.1 x :=
            Finset.sum_eq_single Q₀ (fun Q _ hne => Set.indicator_of_notMem
              (fun hxQ => Set.disjoint_left.mp (hdisj hne) hxQ hxQ₀) _) (fun h => (h hQ₀s).elim)
          have hts : ∑' Q : cubes, czBadVec f Q.1 x = czBadVec f Q₀.1 x :=
            tsum_eq_single Q₀ fun Q hne => Set.indicator_of_notMem
              (fun hxQ => Set.disjoint_left.mp (hdisj hne) hxQ hxQ₀) _
          have hdec := cz_pointwise_decomp_vec f t x
          rw [hs1, hdec, hts]; abel
        · have hs0 : ∑ Q ∈ s, czBadVec f Q.1 x = 0 := Finset.sum_eq_zero fun Q _ =>
            Set.indicator_of_notMem (fun hxQ => hmem (Set.mem_iUnion.mpr ⟨Q, hxQ⟩)) _
          rw [hs0, czGoodVec_eq_of_notMem hmem]; abel
      rw [hvan, norm_zero, sq_eq_zero_iff.mpr rfl]
  have hvol_R : volume.real R =
      (∑' Q : cubes, volume.real Q.1.toSet) - ∑ Q ∈ s, volume.real Q.1.toSet := by
    have hdisjR : Pairwise (Function.onFun Disjoint fun Q : {Q : cubes // Q ∉ s} => Q.1.1.toSet) :=
      fun a b hab => hdisj (fun h => hab (Subtype.ext h))
    have hR_eq : volume R = ∑' Q : {Q : cubes // Q ∉ s}, volume Q.1.1.toSet :=
      measure_iUnion hdisjR (fun Q => Q.1.1.measurableSet)
    have hsplit : ∑' Q : cubes, volume.real Q.1.toSet =
        (∑ Q ∈ s, volume.real Q.1.toSet) +
          ∑' Q : {Q : cubes // Q ∉ s}, volume.real Q.1.1.toSet := by
      have h := (hsum_vol.sum_add_tsum_subtype_compl s).symm
      convert h using 2
    have hto : volume.real R = ∑' Q : {Q : cubes // Q ∉ s}, volume.real Q.1.1.toSet := by
      simp_rw [Measure.real]
      rw [hR_eq, ← ENNReal.tsum_toReal_eq
        (fun Q : {Q : cubes // Q ∉ s} => measure_ne_top volume Q.1.1.toSet)]
    linarith
  have hle_sum : ∑ Q ∈ s, volume.real Q.1.toSet ≤ ∑' Q : cubes, volume.real Q.1.toSet :=
    hsum_vol.sum_le_tsum s (fun _ _ => ENNReal.toReal_nonneg)
  have hdist_s : (∑' Q : cubes, volume.real Q.1.toSet) - ∑ Q ∈ s, volume.real Q.1.toSet <
      ε ^ 2 / (M ^ 2 + 1) := by
    have h := hs₀ s hs
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_sum)] at h
  have hsq_lt :
      ‖(∑ Q ∈ s, (hbQ Q).toLp (czBadVec f Q.1)) - hb.toLp (f - czGoodVec f t)‖ ^ 2 < ε ^ 2 := by
    calc ‖(∑ Q ∈ s, (hbQ Q).toLp (czBadVec f Q.1)) - hb.toLp (f - czGoodVec f t)‖ ^ 2
        = ∫ x, ‖((∑ Q ∈ s, (hbQ Q).toLp (czBadVec f Q.1)) - hb.toLp (f - czGoodVec f t) :
            Lp H₁ 2 volume) x‖ ^ 2 := cz_Lp2_norm_sq_eq _
      _ ≤ ∫ x, R.indicator (fun _ => M ^ 2) x :=
          integral_mono_ae (Lp.memLp _).norm.integrable_sq ((integrable_const _).indicator hR_meas)
            hnorm_ae
      _ = M ^ 2 * volume.real R := by
          rw [integral_indicator hR_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (M ^ 2 + 1) * ((∑' Q : cubes, volume.real Q.1.toSet) -
            ∑ Q ∈ s, volume.real Q.1.toSet) := by
          rw [hvol_R]; exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hle_sum)
      _ < (M ^ 2 + 1) * (ε ^ 2 / (M ^ 2 + 1)) := mul_lt_mul_of_pos_left hdist_s (by positivity)
      _ = ε ^ 2 := mul_div_cancel₀ _ (by positivity)
  rw [dist_eq_norm]
  nlinarith [norm_nonneg ((∑ Q ∈ s, (hbQ Q).toLp (czBadVec f Q.1)) - hb.toLp (f - czGoodVec f t))]

end VectorCZDecomp

/-! ### Part 2: Operator-valued Hörmander singular integral data (`H₁ → H₂`) -/

/-- Data of an operator-valued Hörmander singular integral operator
`T : L²(𝕋ⁿ; H₁) →L[ℂ] L²(𝕋ⁿ; H₂)` represented off the diagonal by a locally integrable kernel
`K : 𝕋ⁿ → (H₁ →L[ℂ] H₂)` satisfying Hörmander's condition with constant `B`. -/
structure HormanderDataHH (n : ℕ) (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] where
  /-- Bounded linear operator `T : L²(𝕋ⁿ; H₁) →L[ℂ] L²(𝕋ⁿ; H₂)`. -/
  op : Lp H₁ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
    Lp H₂ 2 (volume : Measure (UnitAddTorus (Fin n)))
  /-- Operator-valued singular kernel `K : 𝕋ⁿ → (H₁ →L[ℂ] H₂)`. -/
  kernel : UnitAddTorus (Fin n) → (H₁ →L[ℂ] H₂)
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
  /-- Kernel representation `Tf(x) = ∫ K(x - y) (f y) dμ(y)` for a.e. `x ∉ supp f` when
  `f ∈ L^∞(𝕋ⁿ; H₁)`. -/
  kernel_repr : ∀ (f : UnitAddTorus (Fin n) → H₁) (hf : MemLp f ∞ volume),
    ∀ᵐ x ∂(volume.restrict (closure (Function.support f))ᶜ),
      (op ((hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)).toLp f) :
        UnitAddTorus (Fin n) → H₂) x = ∫ y, kernel (x - y) (f y)
  /-- Operator-norm Hörmander condition `sup_{y ≠ 0} ∫_{d(x,0) ≥ 2 d(y,0)} ‖K(x-y) - K(x)‖ ≤ B`. -/
  hormander_cond : ∀ y : UnitAddTorus (Fin n), y ≠ 0 →
    ∫ x in {x : UnitAddTorus (Fin n) | 2 * torusDist y 0 ≤ torusDist x 0},
      ‖kernel (x - y) - kernel x‖ ≤ B

/-- Representative function `𝕋ⁿ → H₂` of `D.op` applied to `f ∈ L²(𝕋ⁿ; H₁)`. -/
abbrev HormanderDataHH.eval {n : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (D : HormanderDataHH n H₁ H₂) {f : UnitAddTorus (Fin n) → H₁} (hf : MemLp f 2 volume) :
    UnitAddTorus (Fin n) → H₂ :=
  (D.op (hf.toLp f) : UnitAddTorus (Fin n) → H₂)

/-- Explicit dimension-dependent weak-type `(1, 1)` constant for `H₁ → H₂` CZ operators. -/
def czWeakConstHH (n : ℕ) : ℝ :=
  max 1 ((2 : ℝ) ^ (n + 2) + euclideanUnitBallVol n * (Real.sqrt n) ^ n + 4)

/-- Explicit strong-type `(p, p)` constant for `H₁ → H₂` CZ operators (`1 < p < ∞`). -/
def czStrongConstHH (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  if p = 2 then 1
  else if p < 2 then marcinkiewiczConst 1 2 p * (czWeakConstHH n) ^ (1 - interpTheta 1 2 p)
  else let q : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 1))
    marcinkiewiczConst 1 2 q * (czWeakConstHH n) ^ (1 - interpTheta 1 2 q)

theorem czWeakConstHH_ge_one (n : ℕ) : 1 ≤ czWeakConstHH n := le_max_left _ _
theorem czWeakConstHH_pos (n : ℕ) : 0 < czWeakConstHH n :=
  lt_of_lt_of_le zero_lt_one (czWeakConstHH_ge_one n)

theorem czStrongConstHH_pos (n : ℕ) {p : ℝ≥0∞} (hp₁ : 1 < p) (hp_top : p < ∞) :
    0 < czStrongConstHH n p := by
  unfold czStrongConstHH; by_cases hp2 : p = 2
  · simp [hp2]
  · simp only [hp2, ↓reduceIte]; by_cases hlt2 : p < 2
    · simp only [hlt2, ↓reduceIte]
      exact mul_pos (marcinkiewiczConst_pos le_rfl hp₁ hlt2)
        (Real.rpow_pos_of_pos (czWeakConstHH_pos n) _)
    · simp only [hlt2, ↓reduceIte]
      obtain ⟨_, _, h1q, hq2, _⟩ :=
        conjExp_boundsHH (lt_of_le_of_ne (not_lt.mp hlt2) (Ne.symm hp2)) hp_top
      exact mul_pos (marcinkiewiczConst_pos le_rfl h1q hq2)
        (Real.rpow_pos_of_pos (czWeakConstHH_pos n) _)

section HormanderHHOps

variable {n : ℕ} {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

theorem op_eLpNorm_two_leHH (D : HormanderDataHH n H₁ H₂)
    (u : Lp H₁ 2 (volume : Measure (TorusHH n))) :
    eLpNorm (D.op u : TorusHH n → H₂) 2 volume ≤
      ENNReal.ofReal D.A * eLpNorm (u : TorusHH n → H₁) 2 volume := by
  rw [eLpNorm_two_eq_ofReal_normHH, eLpNorm_two_eq_ofReal_normHH, ← ENNReal.ofReal_mul D.hA]
  exact ENNReal.ofReal_le_ofReal ((D.op.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right D.op_norm_le (norm_nonneg u)))

theorem kernel_sub_aestronglyMeasurableHH (D : HormanderDataHH n H₁ H₂) :
    AEStronglyMeasurable (fun p : TorusHH n × TorusHH n => D.kernel (p.1 - p.2))
      ((volume : Measure (TorusHH n)).prod volume) :=
  (D.kernel_meas.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
    measurePreserving_sub_fstHH.quasiMeasurePreserving

private theorem lintegral_hormander_diff_leHH (D : HormanderDataHH n H₁ H₂) {y : TorusHH n}
    (hy : y ≠ 0) :
    ∫⁻ x in {x : TorusHH n | 2 * torusDist y 0 ≤ torusDist x 0},
        ‖D.kernel (x - y) - D.kernel x‖ₑ ≤ ENNReal.ofReal D.B := by
  let S : Set (TorusHH n) := {x | 2 * torusDist y 0 ≤ torusDist x 0}
  have hy_pos : 0 < torusDist y 0 :=
    lt_of_le_of_ne (torusDist_nonneg y 0) (fun h => hy (torusDist_eq_zero.mp h.symm))
  have h2 : IntegrableOn (fun x => D.kernel (x - y)) S volume := by
    have hsub : (fun x => x - y) '' S ⊆ {u : TorusHH n | torusDist y 0 ≤ torusDist u 0} := by
      rintro _ ⟨x, hx, rfl⟩; simp only [S, Set.mem_ofPred_eq] at hx ⊢
      have hxy : torusDist x y = torusDist (x - y) 0 := by simp [torusDist]
      linarith [torusDist_triangle x y 0]
    have hpre : (fun x => x - y) ⁻¹' ((fun x => x - y) '' S) = S := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨z, hz, hzx⟩ => by
        rwa [← show z = x by simpa using congrArg (· + y) hzx], fun hx => ⟨x, hx, rfl⟩⟩
    have hcomp := ((measurePreserving_sub_right (volume : Measure (TorusHH n))
      y).integrableOn_comp_preimage (MeasurableEquiv.subRight y).measurableEmbedding
      (f := D.kernel)).mpr ((D.kernel_loc_int (torusDist y 0) hy_pos).mono_set hsub)
    rwa [hpre] at hcomp
  have hint : IntegrableOn (fun x => D.kernel (x - y) - D.kernel x) S volume :=
    h2.sub (D.kernel_loc_int (2 * torusDist y 0) (by positivity))
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
  exact ENNReal.ofReal_le_ofReal (D.hormander_cond y hy)

private theorem cz_bad_cube_lintegral_leHH (D : HormanderDataHH n H₁ H₂) (hn : 0 < n)
    {f : TorusHH n → H₁} (hf : MemLp f ∞ volume) (Q : DyadicCube n) :
    let hb : MemLp (czBadVec f Q) ∞ volume :=
      (hf.sub (memLp_const (cubeAvgVec f Q))).indicator Q.measurableSet.nullMeasurableSet
    ∫⁻ x in (torusBall Q.center (2 * Q.halfDiam))ᶜ,
      ‖D.eval (hb.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)) x‖ₑ ≤
      ENNReal.ofReal (D.B * ∫ y, ‖czBadVec f Q y‖) := by
  intro hb
  have hr_pos : 0 < Q.halfDiam := by
    unfold DyadicCube.halfDiam
    have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn); have := Q.sideLength_pos; positivity
  let Qstar : Set (TorusHH n) := torusBall Q.center (2 * Q.halfDiam)
  have hsub_compl : Qstarᶜ ⊆ (closure (Function.support (czBadVec f Q)))ᶜ := by
    intro x hx hcl
    have hx_le : torusDist x Q.center ≤ Q.halfDiam :=
      closure_minimal ((czBadVec_support_subset f Q).trans fun _ hy => Q.dist_center_le hy)
        (isClosed_torusClosedBall Q.center Q.halfDiam) hcl
    have hx_ge : 2 * Q.halfDiam ≤ torusDist x Q.center := not_lt.mp hx
    linarith
  have hrepr := ae_restrict_of_ae_restrict_of_subset hsub_compl (D.kernel_repr (czBadVec f Q) hb)
  have hcancel : ∀ x ∈ Qstarᶜ, ∫ y, D.kernel (x - y) (czBadVec f Q y) =
      ∫ y in Q.toSet, (D.kernel (x - y) - D.kernel (x - Q.center)) (czBadVec f Q y) := by
    intro x hx
    have hx_ge : 2 * Q.halfDiam ≤ torusDist x Q.center := not_lt.mp hx
    have hb_int : Integrable (czBadVec f Q) volume :=
      memLp_one_iff_integrable.mp (hb.mono_exponent le_top)
    have hzero : ∫ y, D.kernel (x - Q.center) (czBadVec f Q y) = 0 := by
      rw [ContinuousLinearMap.integral_comp_comm _ hb_int,
        czBadVec_integral_univ_eq_zero (memLp_one_iff_integrable.mp (hf.mono_exponent le_top)) Q,
        map_zero]
    have hint1 : Integrable (fun y => D.kernel (x - y) (czBadVec f Q y)) volume := by
      rw [show (fun y => D.kernel (x - y) (czBadVec f Q y)) =
          Q.toSet.indicator (fun y => D.kernel (x - y) (czBadVec f Q y)) from funext fun y => by
            by_cases hy : y ∈ Q.toSet <;> simp [hy, czBadVec],
        integrable_indicator_iff Q.measurableSet]
      have hK_int : IntegrableOn (fun y => D.kernel (x - y)) Q.toSet volume := by
        have hsub : (fun y => x - y) '' Q.toSet ⊆ {u : TorusHH n | Q.halfDiam ≤ torusDist u 0} := by
          rintro _ ⟨y, hy, rfl⟩; simp only [Set.mem_ofPred_eq]
          have hxy : torusDist x y = torusDist (x - y) 0 := by simp [torusDist]
          linarith [torusDist_triangle x y Q.center, Q.dist_center_le hy]
        have hmp : MeasurePreserving (fun y : TorusHH n => x - y) volume volume := by
          rw [show (fun y : TorusHH n => x - y) = (fun z => x + z) ∘ Neg.neg from
            funext fun y => sub_eq_add_neg x y]
          exact (measurePreserving_add_left (volume : Measure (TorusHH n)) x).comp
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
      refine (hK_int.norm.const_mul (eLpNorm (czBadVec f Q) ∞ volume).toReal).mono'
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hK_int.aestronglyMeasurable.prodMk hb.aestronglyMeasurable.restrict)) ?_
      filter_upwards [ae_restrict_of_ae (ae_le_eLpNormEssSup (f := czBadVec f Q) (μ := volume))]
        with y hy
      rw [← eLpNorm_exponent_top hb.aestronglyMeasurable] at hy
      calc ‖D.kernel (x - y) (czBadVec f Q y)‖
          ≤ ‖D.kernel (x - y)‖ * ‖czBadVec f Q y‖ := (D.kernel (x - y)).le_opNorm _
        _ ≤ ‖D.kernel (x - y)‖ * (eLpNorm (czBadVec f Q) ∞ volume).toReal :=
            mul_le_mul_of_nonneg_left
              (by simpa [toReal_eNorm] using ENNReal.toReal_mono hb.eLpNorm_ne_top hy)
              (norm_nonneg _)
        _ = (eLpNorm (czBadVec f Q) ∞ volume).toReal * ‖D.kernel (x - y)‖ := mul_comm _ _
    have hint2 : Integrable (fun y => D.kernel (x - Q.center) (czBadVec f Q y)) volume :=
      (D.kernel (x - Q.center)).integrable_comp hb_int
    rw [show ∫ y, D.kernel (x - y) (czBadVec f Q y) =
        ∫ y, (D.kernel (x - y) - D.kernel (x - Q.center)) (czBadVec f Q y) from by
      simp_rw [sub_apply]; rw [integral_sub hint1 hint2, hzero, sub_zero],
      ← integral_indicator Q.measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      by_cases hy : y ∈ Q.toSet <;> simp [hy, czBadVec])
  have hpoint : ∫⁻ x in Qstarᶜ, ‖D.eval (hb.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)) x‖ₑ ≤
      ∫⁻ x in Qstarᶜ, ∫⁻ y in Q.toSet,
        ‖czBadVec f Q y‖ₑ * ‖D.kernel (x - y) - D.kernel (x - Q.center)‖ₑ :=
    lintegral_mono_ae (by
      filter_upwards [hrepr, ae_restrict_mem (measurableSet_torusBall Q.center _).compl]
        with x hx hx_mem
      dsimp only [HormanderDataHH.eval]; rw [hx, hcancel x hx_mem]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm ‖czBadVec f Q y‖]
      exact ENNReal.ofReal_le_ofReal ((D.kernel (x - y) - D.kernel (x - Q.center)).le_opNorm _))
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun x y : TorusHH n =>
        ‖czBadVec f Q y‖ₑ * ‖D.kernel (x - y) - D.kernel (x - Q.center)‖ₑ)
      ((volume.restrict Qstarᶜ).prod (volume.restrict Q.toSet)) :=
    ((hb.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
      ((kernel_sub_aestronglyMeasurableHH D).sub ((D.kernel_meas.comp_quasiMeasurePreserving
        (measurePreserving_sub_right (volume : Measure (TorusHH n)) Q.center).quasiMeasurePreserving
        ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).eNorm).mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hinner : ∀ y ∈ Q.toSet,
      ∫⁻ x in Qstarᶜ, ‖D.kernel (x - y) - D.kernel (x - Q.center)‖ₑ ≤ ENNReal.ofReal D.B := by
    intro y hy
    let T : Set (TorusHH n) := {u | 2 * Q.halfDiam ≤ torusDist u 0}
    rw [show Qstarᶜ = (fun x => x - Q.center) ⁻¹' T from by
      ext x; simp [T, Qstar, torusBall, torusDist],
      show (∫⁻ x in (fun x => x - Q.center) ⁻¹' T,
          ‖D.kernel (x - y) - D.kernel (x - Q.center)‖ₑ) =
        ∫⁻ u in T, ‖D.kernel (u - (y - Q.center)) - D.kernel u‖ₑ from by
      simpa [sub_sub_sub_cancel_right] using
        (measurePreserving_sub_right (volume : Measure (TorusHH n))
          Q.center).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.subRight Q.center).measurableEmbedding
          (fun u => ‖D.kernel (u - (y - Q.center)) - D.kernel u‖ₑ) T]
    by_cases hyc : y - Q.center = 0
    · simp [hyc]
    · refine (lintegral_mono_set fun u hu => ?_).trans (lintegral_hormander_diff_leHH D hyc)
      simp only [T, Set.mem_ofPred_eq] at hu ⊢
      linarith [show torusDist (y - Q.center) 0 ≤ Q.halfDiam by
        simpa [torusDist] using Q.dist_center_le hy]
  calc ∫⁻ x in Qstarᶜ, ‖D.eval (hb.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞)) x‖ₑ
      ≤ ∫⁻ y in Q.toSet, ‖czBadVec f Q y‖ₑ *
          ∫⁻ x in Qstarᶜ, ‖D.kernel (x - y) - D.kernel (x - Q.center)‖ₑ :=
        (hpoint.trans_eq (lintegral_lintegral_swap hmeas_prod)).trans_eq
          (lintegral_congr fun y => lintegral_const_mul'' _
            (((D.kernel_meas.comp_quasiMeasurePreserving
              (measurePreserving_sub_right volume y).quasiMeasurePreserving).sub
              (D.kernel_meas.comp_quasiMeasurePreserving (measurePreserving_sub_right volume
                Q.center).quasiMeasurePreserving)).eNorm.restrict))
    _ ≤ ∫⁻ y in Q.toSet, ENNReal.ofReal D.B * ‖czBadVec f Q y‖ₑ :=
        setLIntegral_mono_ae' Q.measurableSet (Eventually.of_forall fun y hy => by
          rw [mul_comm (ENNReal.ofReal D.B)]; gcongr; exact hinner y hy)
    _ = ENNReal.ofReal (D.B * ∫ y, ‖czBadVec f Q y‖) := by
        rw [lintegral_const_mul'' _ hb.aestronglyMeasurable.eNorm.restrict,
          ENNReal.ofReal_mul D.hB, ofReal_integral_norm_eq_lintegral_eNorm
            (memLp_one_iff_integrable.mp (hb.mono_exponent le_top))]
        congr 1; rw [← lintegral_indicator Q.measurableSet]
        exact lintegral_congr fun y => by by_cases hy : y ∈ Q.toSet <;> simp [hy, czBadVec]

/-- Weak-type `(1, 1)` estimate for `D.op` on `L^∞(𝕋ⁿ; H₁)`. -/
theorem cz_weak_one_of_memLp_topHH (D : HormanderDataHH n H₁ H₂) {f : UnitAddTorus (Fin n) → H₁}
    (hf : MemLp f ∞ volume) {lam : ℝ} (hlam : 0 < lam) :
    distFunc volume (D.eval (hf.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ∞))) lam ≤
      ENNReal.ofReal (czWeakConstHH n * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
  have hf1 : Integrable f volume := memLp_one_iff_integrable.mp (hf.mono_exponent le_top)
  have hf2 : MemLp f 2 volume := hf.mono_exponent le_top
  by_cases hAB0 : D.A + D.B = 0
  · have hop0 : D.op = 0 := norm_le_zero_iff.mp (by linarith [D.hA, D.hB, D.op_norm_le])
    change distFunc volume (D.op (hf2.toLp f) : TorusHH n → H₂) lam ≤ _
    rw [hop0, zero_apply, distFunc_congr_ae (Lp.coeFn_zero H₂ 2 volume) lam,
      distFunc_zero volume hlam.le]; exact bot_le
  have hAB : 0 < D.A + D.B := lt_of_le_of_ne (add_nonneg D.hA D.hB) (Ne.symm hAB0)
  let α : ℝ := (D.A + D.B)⁻¹; have hα : 0 < α := inv_pos.mpr hAB
  by_cases hsmall : α * lam ≤ ∫ y, ‖f y‖
  · have h1 : 1 ≤ (D.A + D.B) * (∫ y, ‖f y‖) / lam := by
      rw [one_le_div hlam]; have := mul_le_mul_of_nonneg_left hsmall hAB.le
      rwa [← mul_assoc, mul_inv_cancel₀ hAB.ne', one_mul] at this
    refine ((measure_mono (Set.subset_univ _)).trans_eq (volume_torusHH_univ n)).trans ?_
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_; have := czWeakConstHH_ge_one n
    nlinarith [show czWeakConstHH n * (D.A + D.B) * (∫ y, ‖f y‖) / lam =
      czWeakConstHH n * ((D.A + D.B) * (∫ y, ‖f y‖) / lam) by ring]
  have ht : ∫ y, ‖f y‖ < α * lam := not_le.mp hsmall
  let t : ℝ := α * lam; have ht_pos : 0 < t := mul_pos hα hlam
  let cubes := {Q : DyadicCube n // IsCZCube (czNormFn f) t Q}
  let g : TorusHH n → H₁ := czGoodVec f t; let b : TorusHH n → H₁ := f - g
  have hg_top : MemLp g ∞ volume := memLp_top_of_bound (czGoodVec_aestronglyMeasurable hf1 t)
    ((2 : ℝ) ^ n * t) (czGoodVec_ae_norm_le hf1 ht)
  have hg2 : MemLp g 2 volume := hg_top.mono_exponent le_top
  have hb2 : MemLp b 2 volume := (hf.sub hg_top).mono_exponent le_top
  have hT_split : ∀ᵐ x : TorusHH n, ‖D.eval hf2 x‖ ≤ ‖D.eval hg2 x‖ + ‖D.eval hb2 x‖ := by
    change ∀ᵐ x : TorusHH n, ‖(D.op (hf2.toLp f) : TorusHH n → H₂) x‖ ≤ _
    rw [show hf2.toLp f = hg2.toLp g + hb2.toLp b from by
      rw [← MemLp.toLp_add hg2 hb2]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ => by simp [b]), map_add]
    filter_upwards [Lp.coeFn_add (D.op (hg2.toLp g)) (D.op (hb2.toLp b))] with x hx
    rw [hx, Pi.add_apply]; exact norm_add_le _ _
  have hgood : distFunc volume (D.eval hg2) (lam / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n + 2) * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
    have hg_int : Integrable g volume := memLp_one_iff_integrable.mp (hg_top.mono_exponent le_top)
    have hL2_g : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((2 : ℝ) ^ n * t * ∫ y, ‖f y‖) := by
      calc ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ n * t) * ∫⁻ x, ‖g x‖ₑ :=
            (lintegral_mono_ae (by
              filter_upwards [czGoodVec_ae_norm_le hf1 ht] with x hx
              rw [ENNReal.rpow_two, sq]; gcongr; rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal hx)).trans_eq
              (lintegral_const_mul'' _ hg_top.aestronglyMeasurable.eNorm)
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * t * ∫ y, ‖f y‖) := by
            rw [← ofReal_integral_norm_eq_lintegral_eNorm hg_int,
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (czGoodVec_l1_le hf1 ht) (by positivity))
    have heLp_sq : eLpNorm (D.eval hg2) 2 volume ^ (2 : ℝ) ≤
        ENNReal.ofReal (D.A ^ 2 * ((2 : ℝ) ^ n * t * ∫ y, ‖f y‖)) := by
      have hop := op_eLpNorm_two_leHH D (hg2.toLp g); rw [eLpNorm_congr_ae hg2.coeFn_toLp] at hop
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
        have havg : cubeAbsAvg (czNormFn f) Q.1 = ∫ y, ‖f y‖ := by
          rw [cubeAbsAvg, Q.1.volume_real_eq,
            show Q.1.toSet = Set.univ from by ext x; simp [DyadicCube.toSet], Measure.restrict_univ]
          simp [norm_czNormFn]
        linarith [Q.2.1]⟩
      have hb0 : b = 0 := funext fun x => by
        simpa [tsum_empty, g, b, sub_eq_zero] using cz_pointwise_decomp_vec f t x
      have htoLp0 : hb2.toLp b = 0 := by
        rw [← MemLp.toLp_zero (p := 2) (μ := (volume : Measure (TorusHH 0)))]
        exact MemLp.toLp_congr hb2 MemLp.zero (Eventually.of_forall fun x => by simp [hb0])
      change distFunc volume (D.op (hb2.toLp b) : TorusHH 0 → H₂) (lam / 2) ≤ _
      rw [htoLp0, map_zero, distFunc_congr_ae (Lp.coeFn_zero H₂ 2 volume) _,
        distFunc_zero volume (half_pos hlam).le]; exact bot_le
    | succ m =>
      classical
      have hn : 0 < m + 1 := Nat.succ_pos m
      have hfn_int := integrable_czNormFn hf1
      have hωm_nn : 0 ≤ euclideanUnitBallVol (m + 1) := (euclideanUnitBallVol_pos (m + 1)).le
      let Ωstar : Set (TorusHH (m + 1)) := ⋃ Q : cubes, torusBall Q.1.center (2 * Q.1.halfDiam)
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
              rw [ENNReal.tsum_mul_left]; gcongr
              simpa only [norm_czNormFn] using czCubes_tsum_volume_le hfn_int ht_pos
          _ = ENNReal.ofReal (euclideanUnitBallVol (m + 1) * (Real.sqrt (↑(m + 1))) ^ (m + 1) *
                (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [t, α]; field_simp
      let hbQ2 : ∀ Q : cubes, MemLp (czBadVec f Q.1) 2 volume := fun Q =>
        ((hf.sub (memLp_const (cubeAvgVec f Q.1))).indicator
          Q.1.measurableSet.nullMeasurableSet).mono_exponent le_top
      let Tq : cubes → Lp H₂ 2 (volume : Measure (TorusHH (m + 1))) := fun Q =>
        D.op ((hbQ2 Q).toLp (czBadVec f Q.1))
      have hhasSum_T : HasSum Tq (D.op (hb2.toLp b)) := D.op.hasSum (czBadVec_hasSum_L2 hf ht)
      have hsum_coe : ∀ s : Finset cubes, ((∑ Q ∈ s, Tq Q : Lp H₂ 2 volume) :
          TorusHH (m + 1) → H₂) =ᵐ[volume] fun x => ∑ Q ∈ s, (Tq Q : TorusHH (m + 1) → H₂) x :=
        fun s => by induction s using Finset.induction with
          | empty => exact (Lp.coeFn_zero H₂ 2 _).trans (Eventually.of_forall fun _ => rfl)
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (Tq a) (∑ Q ∈ s, Tq Q), ih] with x hx1 hx2
            rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]
      have hoff_lint : ∫⁻ x in Ωstarᶜ, ‖D.eval hb2 x‖ₑ ≤ ENNReal.ofReal (2 * D.B * ∫ y, ‖f y‖) := by
        have htsum_bound : ∑' Q : cubes, ∫⁻ x in Ωstarᶜ, ‖(Tq Q : TorusHH (m + 1) → H₂) x‖ₑ ≤
            ENNReal.ofReal (2 * D.B * ∫ y, ‖f y‖) := by
          have hdisj : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) :=
            fun Q₁ Q₂ hne => isCZCube_pairwiseDisjoint (czNormFn f) t Q₁.2 Q₂.2
              (fun h => hne (Subtype.ext h))
          have hsum_b : Summable (fun Q : cubes => ∫ y, ‖czBadVec f Q.1 y‖) :=
            Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
              (fun Q => czBadVec_l1_le_two_mul_cube hf1 Q.1)
              ((hasSum_integral_iUnion (fun Q : cubes => Q.1.measurableSet) hdisj
                hf1.norm.integrableOn).summable.mul_left 2)
          calc ∑' Q : cubes, ∫⁻ x in Ωstarᶜ, ‖(Tq Q : TorusHH (m + 1) → H₂) x‖ₑ
              ≤ ENNReal.ofReal (D.B * ∑' Q : cubes, ∫ y, ‖czBadVec f Q.1 y‖) := by
                rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
                  (fun _ => mul_nonneg D.hB (integral_nonneg fun _ => norm_nonneg _))
                  (hsum_b.mul_left D.B)]
                exact tsum_le_tsum fun Q => (lintegral_mono_set (Set.compl_subset_compl.mpr
                  (Set.subset_iUnion (fun Q' : cubes =>
                    torusBall Q'.1.center (2 * Q'.1.halfDiam)) Q))).trans
                  (cz_bad_cube_lintegral_leHH D hn hf Q.1)
            _ ≤ ENNReal.ofReal (2 * D.B * ∫ y, ‖f y‖) := ENNReal.ofReal_le_ofReal (by
                  have := mul_le_mul_of_nonneg_left (czBadVec_tsum_l1_le hf1 t) D.hB; linarith)
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hhasSum_T (ε : ℝ) (NNReal.coe_pos.mpr hε)
        have htri_ae : ∀ᵐ x : TorusHH (m + 1), ‖D.eval hb2 x‖ₑ ≤
            ‖(((∑ Q ∈ s, Tq Q) - D.op (hb2.toLp b) : Lp H₂ 2 volume) :
              TorusHH (m + 1) → H₂) x‖ₑ +
            ∑ Q ∈ s, ‖(Tq Q : TorusHH (m + 1) → H₂) x‖ₑ := by
          filter_upwards [Lp.coeFn_sub (∑ Q ∈ s, Tq Q) (D.op (hb2.toLp b)), hsum_coe s]
            with x hx1 hx2
          rw [show D.eval hb2 x = -(((∑ Q ∈ s, Tq Q) - D.op (hb2.toLp b) : Lp H₂ 2 volume) x) +
            ∑ Q ∈ s, (Tq Q : TorusHH (m + 1) → H₂) x by rw [hx1, Pi.sub_apply, hx2]; abel]
          exact (eNorm_add_le _ _).trans (by rw [eNorm_neg]; gcongr; exact eNorm_sum_le s _)
        have hrem_le : ∫⁻ x in Ωstarᶜ,
            ‖(((∑ Q ∈ s, Tq Q) - D.op (hb2.toLp b) : Lp H₂ 2 volume) :
              TorusHH (m + 1) → H₂) x‖ₑ ≤ (ε : ℝ≥0∞) :=
          ((setLIntegral_le_lintegral _ _).trans (lintegral_eNorm_le_ofReal_normHH _)).trans
            (by rw [← ENNReal.ofReal_coe_nnreal]
                exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using (hs s le_rfl).le))
        calc ∫⁻ x in Ωstarᶜ, ‖D.eval hb2 x‖ₑ
            ≤ (∫⁻ x in Ωstarᶜ, ‖(((∑ Q ∈ s, Tq Q) - D.op (hb2.toLp b) : Lp H₂ 2 volume) :
                TorusHH (m + 1) → H₂) x‖ₑ) +
              ∑ Q ∈ s, ∫⁻ x in Ωstarᶜ, ‖(Tq Q : TorusHH (m + 1) → H₂) x‖ₑ := by
              rw [← lintegral_finset_sum_aeHH s (fun _ _ =>
                  (Lp.aestronglyMeasurable _).eNorm.restrict),
                ← lintegral_add_left' (Lp.aestronglyMeasurable _).eNorm.restrict]
              exact lintegral_mono_ae (ae_restrict_of_ae htri_ae)
          _ ≤ ENNReal.ofReal (2 * D.B * ∫ y, ‖f y‖) + (ε : ℝ≥0∞) := by
              rw [add_comm]; exact add_le_add ((sum_le_tsum s).trans htsum_bound) hrem_le
      have hoff_meas : volume ({x : TorusHH (m + 1) | lam / 2 < ‖D.eval hb2 x‖} ∩ Ωstarᶜ) ≤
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
  have hAB_nn : 0 ≤ D.A + D.B := by linarith [D.hA, D.hB]
  have hf_int_nn : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg fun _ => norm_nonneg _
  have hωn_nn : 0 ≤ euclideanUnitBallVol n := (euclideanUnitBallVol_pos n).le
  calc distFunc volume (D.eval hf2) lam
      ≤ ENNReal.ofReal (((2 : ℝ) ^ (n + 2) + euclideanUnitBallVol n * (Real.sqrt n) ^ n + 4) *
          (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
        refine ((distFunc_add_half_le hT_split lam).trans (add_le_add hgood hbad)).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (czWeakConstHH n * (D.A + D.B) * (∫ y, ‖f y‖) / lam) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hC : (2 : ℝ) ^ (n + 2) + euclideanUnitBallVol n * (Real.sqrt n) ^ n + 4 ≤
            czWeakConstHH n := le_max_right _ _
        gcongr


end HormanderHHOps

end BotgeAnalysis3Lean.Core
