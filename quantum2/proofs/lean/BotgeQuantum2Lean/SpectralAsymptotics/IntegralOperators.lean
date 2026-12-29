/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.SpectralAsymptotics.SchattenIdeals
public import BotgeQuantum2Lean.Semiclassical.SharpGarding

/-!
# Hilbert–Schmidt Integral Operators, Weyl Isometry, and Anti-Wick Trace Formula

Connects the abstract Schatten ideals `𝔖₂` and `𝔖₁` from `SchattenIdeals` to concrete integral
operators on `L²(ℝⁿ)`:

* `separableSpace_L2` and `countable_basisIdx_L2`: separability of `L²(ℝⁿ)` from the coherent-state
  completeness theorem `ext_of_inner_coherent`, making every Hilbert basis of `L²(ℝⁿ)` countable.
* `intOp`: bounded `L²` integral operator `(T_K ψ)(x) = ∫ K(x, y) ψ(y) dy` for `K ∈ L²(ℝⁿ × ℝⁿ)`,
  with `intOp_isHilbertSchmidt` and exact isometry `hsNorm (intOp n K hK) ^ 2 = ∫ ‖K p‖² dp`.
* `weylOp1_isHilbertSchmidt`, `hsNorm_weylOp1_sq`, `weylOpH_isHilbertSchmidt`, `hsNorm_weylOpH_sq`:
  exact Hilbert–Schmidt Weyl isometry `‖Op_ℏ^w(a)‖₂² = (2πℏ)^{-n} ∫ ‖a(z)‖² dz` via Plancherel and
  the unit-Jacobian shear transformation.
* `cohWeighted`, `antiWick1_isTraceClass`, `opTrace_antiWick1`, `antiWickH_isTraceClass`,
  `traceNorm_antiWickH_le`, `opTrace_antiWickH`: factorization of `Op_ℏ^{AW}(a)` for
  `a ∈ C_b ∩ L¹` as a product of two weighted coherent-state Hilbert–Schmidt operators, yielding
  `‖Op_ℏ^{AW}(a)‖₁ ≤ (2πℏ)^{-n} ∫ ‖a‖` and the exact trace `(2πℏ)^{-n} ∫ a`.
* `thm_schatten_integral`: Lecture 12 capstone (`thm:q2-schatten-integral`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real ContinuousLinearMap TopologicalSpace
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Semiclassical

namespace BotgeQuantum2Lean.SpectralAsymptotics

local instance instIsAddHaarPhaseIO (n : ℕ) :
    (volume : Measure (Rn n × Rn n)).IsAddHaarMeasure := by
  change (Measure.prod (volume : Measure (Rn n)) (volume : Measure (Rn n))).IsAddHaarMeasure
  infer_instance

private theorem memLp_two_integrable_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private theorem memLp_two_star {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x => star (f x)) 2 μ :=
  (memLp_two_iff_integrable_sq_norm
    (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
    (by simpa [norm_star] using memLp_two_integrable_norm_sq hf)

private theorem summable_of_tsum_ofReal_ne_top_io {ι : Type*} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hne : ∑' i, ENNReal.ofReal (f i) ≠ ⊤) : Summable f :=
  (ENNReal.summable_toReal hne).congr fun i => ENNReal.toReal_ofReal (hf i)

private theorem L2_norm_sq_eq_integral_gen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ψ : Lp ℂ 2 μ) : ‖ψ‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 ∂μ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
  rw [L2.inner_def] at h
  have h1 : (fun x => ⟪ψ x, ψ x⟫_ℂ) = fun x => ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h1, integral_complex_ofReal] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  have hR : ((‖ψ‖ : ℂ) ^ 2).re = ‖ψ‖ ^ 2 := by
    rw [show ((‖ψ‖ : ℂ) ^ 2) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  exact hR.symm.trans hre.symm

private theorem lintegral_enorm_sq_eq_ofReal_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have h1 : (fun x => ‖f x‖ₑ ^ 2) = fun x => ENNReal.ofReal (‖f x‖ ^ 2) := by
    ext x; rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (memLp_two_integrable_norm_sq hf)
    (Eventually.of_forall fun _ => sq_nonneg _)]

/-! ### Separability of `L²(ℝⁿ)` and countability of Hilbert bases -/

/-- Any orthonormal family in a separable Hilbert space has a countable index type. -/
theorem countable_of_orthonormal {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SeparableSpace H] {u : ι → H} (hu : Orthonormal ℂ u) : Countable ι := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have hpick : ∀ i : ι, ∃ d : D, dist (u i) (d : H) < 1 / 2 := fun i => by
    obtain ⟨d, hdD, hlt⟩ := Metric.mem_closure_iff.mp (hDd (u i)) (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, hlt⟩
  choose f hf using hpick
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    have hdist : ‖u i - u j‖ = Real.sqrt 2 := by
      have hsq : ‖u i - u j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), hu.1 i, hu.1 j, hu.2 hne]; norm_num
      nlinarith [norm_nonneg (u i - u j), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sqrt_nonneg 2]
    have hlt : dist (u i) (u j) < 1 := by
      calc dist (u i) (u j)
          ≤ dist (u i) (f i : H) + dist (f j : H) (u j) := by
            rw [← hij]; exact dist_triangle _ _ _
        _ = dist (u i) (f i : H) + dist (u j) (f j : H) := by rw [dist_comm (f j : H)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf i) (hf j)
        _ = 1 := by norm_num
    rw [dist_eq_norm, hdist] at hlt
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have : Countable D := hDc.to_subtype
  exact Function.Injective.countable hinj

/-- Coherent state centered at `z ∈ ℝⁿ × ℝⁿ`: `g_z = W(z) g₀`. -/
def cohState (n : ℕ) (z : Rn n × Rn n) : L2 (Rn n) :=
  schrodingerOp z (gaussGround (Rn n))

@[simp]
theorem norm_cohState (n : ℕ) (z : Rn n × Rn n) : ‖cohState n z‖ = 1 := by
  unfold cohState; rw [schrodingerOp_norm, norm_gaussGround]

theorem continuous_cohState (n : ℕ) : Continuous (cohState n) :=
  schrodingerOp_strongCont (gaussGround (Rn n))

private def qEval (p : ℚ × ℚ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private def evalCohList (n : ℕ) : List ((ℚ × ℚ) × (Rn n × Rn n)) → L2 (Rn n)
  | [] => 0
  | p :: tl => qEval p.1 • cohState n p.2 + evalCohList n tl

private theorem evalCohList_append (n : ℕ) (l₁ l₂ : List ((ℚ × ℚ) × (Rn n × Rn n))) :
    evalCohList n (l₁ ++ l₂) = evalCohList n l₁ + evalCohList n l₂ := by
  induction l₁ with
  | nil => simp [evalCohList]
  | cons hd tl ih => simp [evalCohList, ih, add_assoc]

private theorem evalCohList_smul (n : ℕ) (q : ℚ × ℚ) (l : List ((ℚ × ℚ) × (Rn n × Rn n))) :
    evalCohList n (l.map fun p => ((q.1 * p.1.1 - q.2 * p.1.2, q.1 * p.1.2 + q.2 * p.1.1), p.2)) =
      qEval q • evalCohList n l := by
  induction l with
  | nil => simp [evalCohList]
  | cons hd tl ih =>
      simp only [List.map_cons, evalCohList, smul_add, ih, smul_smul]
      congr 2; dsimp only [qEval]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- `L²(ℝⁿ)` is separable (via countable rational-complex linear combinations of coherent states
on a countable dense subset of phase space, and coherent-state completeness). -/
theorem separableSpace_L2 (n : ℕ) : SeparableSpace (L2 (Rn n)) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Rn n × Rn n)
  have hQd : ∀ c : ℂ, ∀ ε : ℝ, 0 < ε → ∃ p : ℚ × ℚ, ‖c - qEval p‖ < ε := fun c ε hε => by
    obtain ⟨r1, hr1⟩ := exists_rat_btwn (show c.re - ε / 2 < c.re + ε / 2 by linarith)
    obtain ⟨r2, hr2⟩ := exists_rat_btwn (show c.im - ε / 2 < c.im + ε / 2 by linarith)
    refine ⟨(r1, r2), ?_⟩
    have hre : |(c - qEval (r1, r2)).re| < ε / 2 := by
      dsimp only [qEval]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ratCast_re, Complex.ratCast_im, mul_zero, abs_lt]
      constructor <;> linarith
    have him : |(c - qEval (r1, r2)).im| < ε / 2 := by
      dsimp only [qEval]
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ratCast_re, Complex.ratCast_im, mul_one, mul_zero, zero_add, add_zero, abs_lt]
      constructor <;> linarith
    calc ‖c - qEval (r1, r2)‖
        ≤ |(c - qEval (r1, r2)).re| + |(c - qEval (r1, r2)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ < ε / 2 + ε / 2 := add_lt_add hre him
      _ = ε := by ring
  let liftD : List ((ℚ × ℚ) × D) → L2 (Rn n) :=
    fun l => evalCohList n (l.map fun p => (p.1, p.2.1))
  let S : Set (L2 (Rn n)) := Set.range liftD
  have : Countable D := hDc.to_subtype
  have hSc : S.Countable := Set.countable_range liftD
  have hspan_sub : (Submodule.span ℂ (Set.range (cohState n)) : Set (L2 (Rn n))) ⊆ closure S := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ closure S) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨z, rfl⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hc := (continuous_cohState n).continuousAt (x := z)
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨δ, hδ, hδc⟩ := hc ε hε
      obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.mp (hDd z) δ hδ
      have h1 : liftD [((1, 0), ⟨d, hdD⟩)] = cohState n d := by
        simp [liftD, evalCohList, qEval]
      have hmem : cohState n d ∈ S := ⟨[((1, 0), ⟨d, hdD⟩)], h1⟩
      have hdist : dist d z < δ := by rwa [dist_comm]
      have hcd : dist (cohState n d) (cohState n z) < ε := hδc hdist
      exact ⟨cohState n d, hmem, by rwa [dist_comm]⟩
    · exact subset_closure ⟨[], rfl⟩
    · rintro x y _ _ hx hy
      rw [Metric.mem_closure_iff] at hx hy ⊢
      intro ε hε
      obtain ⟨_, ⟨lx, rfl⟩, hdx⟩ := hx (ε / 2) (by linarith)
      obtain ⟨_, ⟨ly, rfl⟩, hdy⟩ := hy (ε / 2) (by linarith)
      refine ⟨liftD (lx ++ ly), ⟨lx ++ ly, rfl⟩, ?_⟩
      change dist (x + y) (evalCohList n ((lx ++ ly).map _)) < ε
      rw [List.map_append, evalCohList_append]
      calc dist (x + y) (liftD lx + liftD ly)
          ≤ dist x (liftD lx) + dist y (liftD ly) := dist_add_add_le _ _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdx hdy
        _ = ε := by ring
    · rintro c x _ hx
      rw [Metric.mem_closure_iff] at hx ⊢
      intro ε hε
      have hc1 : 0 < ‖c‖ + 1 := by positivity
      obtain ⟨_, ⟨lx, rfl⟩, hdx⟩ := hx (ε / (2 * (‖c‖ + 1))) (by positivity)
      have hy1 : 0 < ‖liftD lx‖ + 1 := by positivity
      obtain ⟨q, hcq⟩ := hQd c (ε / (2 * (‖liftD lx‖ + 1))) (by positivity)
      let l' : List ((ℚ × ℚ) × D) :=
        lx.map fun p => ((q.1 * p.1.1 - q.2 * p.1.2, q.1 * p.1.2 + q.2 * p.1.1), p.2)
      have hsum' : liftD l' = qEval q • liftD lx := by
        have h := evalCohList_smul n q (lx.map fun p => (p.1, p.2.1))
        dsimp only [liftD, l']; rw [List.map_map]
        rw [List.map_map] at h
        exact h
      refine ⟨qEval q • liftD lx, ⟨l', hsum'⟩, ?_⟩
      calc dist (c • x) (qEval q • liftD lx)
          ≤ dist (c • x) (c • liftD lx) + dist (c • liftD lx) (qEval q • liftD lx) :=
            dist_triangle _ _ _
        _ = ‖c‖ * dist x (liftD lx) + ‖c - qEval q‖ * ‖liftD lx‖ := by
            rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
            congr 1; rw [dist_eq_norm, ← sub_smul, norm_smul]
        _ < (‖c‖ + 1) * (ε / (2 * (‖c‖ + 1))) +
              (ε / (2 * (‖liftD lx‖ + 1))) * (‖liftD lx‖ + 1) := by
            apply add_lt_add
            · nlinarith [dist_nonneg (x := x) (y := liftD lx), norm_nonneg c]
            · nlinarith [norm_nonneg (c - qEval q), norm_nonneg (liftD lx)]
        _ = ε := by field_simp [hc1.ne', hy1.ne']; ring
  have hdense_span : (Submodule.span ℂ (Set.range (cohState n))).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro ψ hψ
    have hzero : ∀ z, ⟪cohState n z, ψ⟫_ℂ = 0 := fun z =>
      hψ (cohState n z) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨z, rfl⟩))
    have hrank : rankOneCLM ψ ψ = (0 : L2 (Rn n) →L[ℂ] L2 (Rn n)) :=
      ext_of_inner_coherent _ _ fun b₁ b₂ => by
        rw [rankOneCLM_apply, inner_smul_right, zero_apply, inner_zero_right]
        rw [show ⟪schrodingerOp b₂ (gaussGround (Rn n)), ψ⟫_ℂ = 0 from hzero b₂, mul_zero]
    have hnorm : ‖ψ‖ ^ 4 = 0 := by
      have := congrArg (fun T : L2 (Rn n) →L[ℂ] L2 (Rn n) => ⟪ψ, T ψ⟫_ℂ) hrank
      simp only [rankOneCLM_apply, inner_smul_right, zero_apply, inner_zero_right] at this
      have hre := congrArg Complex.re this
      rw [← sq, inner_self_eq_norm_sq_to_K, Complex.zero_re] at hre
      have h4 : (((‖ψ‖ : ℝ) : ℂ) ^ 2) ^ 2 = ((‖ψ‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
      change ((((‖ψ‖ : ℝ) : ℂ) ^ 2) ^ 2).re = 0 at hre
      rw [h4, Complex.ofReal_re] at hre
      exact hre
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp hnorm)
  refine ⟨⟨S, hSc, ?_⟩⟩
  rw [dense_iff_closure_eq]
  have htop : closure (Submodule.span ℂ (Set.range (cohState n)) : Set (L2 (Rn n))) = Set.univ := by
    have := congrArg (fun M : Submodule ℂ (L2 (Rn n)) => (M : Set (L2 (Rn n)))) hdense_span
    simpa [Submodule.topologicalClosure_coe] using this
  exact Set.eq_univ_of_subset (closure_minimal hspan_sub isClosed_closure) htop

/-- Every chosen Hilbert basis index type for `L²(ℝⁿ)` is countable. -/
theorem countable_basisIdx_L2 (n : ℕ) : Countable (basisIdx (L2 (Rn n))) := by
  have : SeparableSpace (L2 (Rn n)) := separableSpace_L2 n
  exact countable_of_orthonormal (chosenBasis (L2 (Rn n))).orthonormal

/-! ### Unit-Jacobian shear transformation on phase space `ℝⁿ × ℝⁿ` -/

/-- Unit-Jacobian shear map `(u, v) ↦ (u + v/2, u - v/2)` preserves Lebesgue measure. -/
theorem measurePreserving_shear (n : ℕ) :
    MeasurePreserving
      (fun uv : Rn n × Rn n => (uv.1 + (1 / 2 : ℝ) • uv.2, uv.1 - (1 / 2 : ℝ) • uv.2))
      volume volume := by
  let φ : Rn n × Rn n → Rn n × Rn n :=
    fun uv => (uv.1 + (1 / 2 : ℝ) • uv.2, uv.1 - (1 / 2 : ℝ) • uv.2)
  have hmeas : Measurable φ :=
    (measurable_fst.add (measurable_snd.const_smul (1 / 2 : ℝ))).prodMk
      (measurable_fst.sub (measurable_snd.const_smul (1 / 2 : ℝ)))
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hmeas hs]
  have hm : Measurable (Set.indicator s (1 : Rn n × Rn n → ℝ≥0∞)) :=
    measurable_const.indicator hs
  have hpre_m : Measurable (Set.indicator (φ ⁻¹' s) (1 : Rn n × Rn n → ℝ≥0∞)) :=
    measurable_const.indicator (hmeas hs)
  have hcomp : Set.indicator (φ ⁻¹' s) (1 : Rn n × Rn n → ℝ≥0∞) =
      fun uv => Set.indicator s 1 (φ uv) := by
    ext uv; by_cases h : φ uv ∈ s <;> simp [h]
  calc volume (φ ⁻¹' s)
      = ∫⁻ uv, Set.indicator (φ ⁻¹' s) (1 : Rn n × Rn n → ℝ≥0∞) uv :=
        (lintegral_indicator_one (hmeas hs)).symm
    _ = ∫⁻ uv, Set.indicator s 1 (φ uv) := by rw [hcomp]
    _ = ∫⁻ u, ∫⁻ v, Set.indicator s 1 (u + (1 / 2 : ℝ) • v, u - (1 / 2 : ℝ) • v) :=
        MeasureTheory.lintegral_prod _ (hm.comp hmeas).aemeasurable
    _ = ∫⁻ v, ∫⁻ u, Set.indicator s 1 (u + (1 / 2 : ℝ) • v, u - (1 / 2 : ℝ) • v) :=
        MeasureTheory.lintegral_lintegral_swap (hm.comp hmeas).aemeasurable
    _ = ∫⁻ v, ∫⁻ x, Set.indicator s 1 (x, x - v) := by
        congr 1 with v
        have := lintegral_add_right_eq_self (μ := (volume : Measure (Rn n)))
          (fun x => Set.indicator s (1 : Rn n × Rn n → ℝ≥0∞) (x, x - v)) ((1 / 2 : ℝ) • v)
        refine (lintegral_congr fun u => ?_).trans this
        congr 1; apply Prod.ext
        · rfl
        · ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    _ = ∫⁻ x, ∫⁻ v, Set.indicator s 1 (x, x - v) :=
        MeasureTheory.lintegral_lintegral_swap
          (hm.comp (measurable_snd.prodMk (measurable_snd.sub measurable_fst))).aemeasurable
    _ = ∫⁻ x, ∫⁻ y, Set.indicator s 1 (x, y) := by
        congr 1 with x
        exact lintegral_sub_left_eq_self (μ := (volume : Measure (Rn n)))
          (fun y => Set.indicator s 1 (x, y)) x
    _ = ∫⁻ p, Set.indicator s 1 p :=
        (MeasureTheory.lintegral_prod _ hm.aemeasurable).symm
    _ = volume s := lintegral_indicator_one hs

private def shearMeasEquiv (n : ℕ) : (Rn n × Rn n) ≃ᵐ (Rn n × Rn n) where
  toFun uv := (uv.1 + (1 / 2 : ℝ) • uv.2, uv.1 - (1 / 2 : ℝ) • uv.2)
  invFun p := ((1 / 2 : ℝ) • (p.1 + p.2), p.1 - p.2)
  left_inv := fun ⟨u, v⟩ => by
    ext i <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  right_inv := fun ⟨x, y⟩ => by
    ext i <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  measurable_toFun :=
    (measurable_fst.add (measurable_snd.const_smul (1 / 2 : ℝ))).prodMk
      (measurable_fst.sub (measurable_snd.const_smul (1 / 2 : ℝ)))
  measurable_invFun :=
    ((measurable_fst.add measurable_snd).const_smul (1 / 2 : ℝ)).prodMk
      (measurable_fst.sub measurable_snd)

/-- Unit-Jacobian shear change of variables `(u, v) ↦ (u + v/2, u - v/2)` for `lintegral`. -/
theorem lintegral_shear_eq (n : ℕ) {f : Rn n × Rn n → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ u : Rn n, ∫⁻ v : Rn n, f (u + (1 / 2 : ℝ) • v, u - (1 / 2 : ℝ) • v) =
      ∫⁻ p : Rn n × Rn n, f p := by
  have hmp : MeasurePreserving (shearMeasEquiv n) volume volume := measurePreserving_shear n
  have hg : AEMeasurable (fun uv : Rn n × Rn n => f (shearMeasEquiv n uv)) volume :=
    hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  change ∫⁻ u : Rn n, ∫⁻ v : Rn n, f (shearMeasEquiv n (u, v)) = ∫⁻ p : Rn n × Rn n, f p
  rw [← MeasureTheory.lintegral_prod _ hg]
  exact hmp.lintegral_comp_emb (shearMeasEquiv n).measurableEmbedding f

/-! ### Hilbert–Schmidt integral operators `T_K` on `L²(ℝⁿ)` -/

theorem intOp_slice_memLp_and_bound (n : ℕ) {K : Rn n × Rn n → ℂ}
    (hK : MemLp K 2 volume) :
    (∀ᵐ x : Rn n, MemLp (fun y : Rn n => K (x, y)) 2 volume) ∧
      Integrable (fun x : Rn n => ∫ y : Rn n, ‖K (x, y)‖ ^ 2) volume ∧
      ∫ x : Rn n, (∫ y : Rn n, ‖K (x, y)‖ ^ 2) = ∫ p : Rn n × Rn n, ‖K p‖ ^ 2 := by
  have hK2 : Integrable (fun p : Rn n × Rn n => ‖K p‖ ^ 2) volume :=
    memLp_two_integrable_norm_sq hK
  have hprod : (∀ᵐ x : Rn n, Integrable (fun y : Rn n => ‖K (x, y)‖ ^ 2) volume) ∧
      Integrable (fun x : Rn n => ∫ y : Rn n, ‖K (x, y)‖ ^ 2) volume :=
    ⟨hK2.prod_right_ae, hK2.integral_prod_left⟩
  have hmeas_mk := hK.aestronglyMeasurable.stronglyMeasurable_mk
  have hae_mk : ∀ᵐ x : Rn n, (fun y : Rn n => K (x, y)) =ᵐ[volume]
      fun y : Rn n => hK.aestronglyMeasurable.mk K (x, y) :=
    Measure.ae_ae_of_ae_prod hK.aestronglyMeasurable.ae_eq_mk
  refine ⟨?_, hprod.2, MeasureTheory.integral_prod _ hK2 |>.symm⟩
  filter_upwards [hae_mk, hprod.1] with x hx_ae hx_i
  have hx_m : AEStronglyMeasurable (fun y : Rn n => K (x, y)) volume :=
    (hmeas_mk.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
      hx_ae.symm
  exact (memLp_two_iff_integrable_sq_norm hx_m).mpr hx_i

/-- Pointwise integral kernel action `(T_K ψ)(x) = ∫ K(x, y) ψ(y) dy`. -/
def intOpFun (n : ℕ) (K : Rn n × Rn n → ℂ) (ψ : L2 (Rn n)) (x : Rn n) : ℂ :=
  ∫ y : Rn n, K (x, y) * ψ y

theorem intOpFun_memLp (n : ℕ) {K : Rn n × Rn n → ℂ} (hK : MemLp K 2 volume) (ψ : L2 (Rn n)) :
    MemLp (intOpFun n K ψ) 2 volume ∧
      ∫ x : Rn n, ‖intOpFun n K ψ x‖ ^ 2 ≤ (∫ p : Rn n × Rn n, ‖K p‖ ^ 2) * ‖ψ‖ ^ 2 := by
  have ⟨hslice, hint_x, htot⟩ := intOp_slice_memLp_and_bound n hK
  have hmeas : AEStronglyMeasurable (intOpFun n K ψ) volume :=
    (hK.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable ψ).comp_snd)).integral_prod_right'
  have hpt : ∀ᵐ x : Rn n, ‖intOpFun n K ψ x‖ ^ 2 ≤
      (∫ y : Rn n, ‖K (x, y)‖ ^ 2) * ‖ψ‖ ^ 2 := by
    filter_upwards [hslice] with x hx
    have hcs := integral_mul_norm_le_Lp_mul_Lq (Real.HolderConjugate.two_two)
      (f := fun y : Rn n => ‖K (x, y)‖) (g := fun y : Rn n => ‖ψ y‖)
      (by simpa using hx.norm) (by simpa using (Lp.memLp ψ).norm)
    have hψ_sq : ∫ y : Rn n, ‖ψ y‖ ^ 2 = ‖ψ‖ ^ 2 := (L2_norm_sq_eq_integral_gen ψ).symm
    have hbd : ‖intOpFun n K ψ x‖ ≤
        (∫ y : Rn n, ‖K (x, y)‖ ^ 2) ^ (1 / 2 : ℝ) * (∫ y : Rn n, ‖ψ y‖ ^ 2) ^ (1 / 2 : ℝ) :=
      calc ‖∫ y, K (x, y) * ψ y‖
          ≤ ∫ y, ‖K (x, y) * ψ y‖ := norm_integral_le_integral_norm _
        _ = ∫ y, ‖K (x, y)‖ * ‖ψ y‖ := by congr 1 with y; rw [norm_mul]
        _ ≤ _ := by
            have hnn : ∫ y, ‖K (x, y)‖ * ‖ψ y‖ ≤ ∫ y, ‖‖K (x, y)‖ * ‖ψ y‖‖ :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
                (hx.norm.integrable_mul (Lp.memLp ψ).norm).norm
                (Eventually.of_forall fun _ => le_abs_self _)
            exact hnn.trans (by simpa [norm_mul, one_div] using hcs)
    have hsq : ‖intOpFun n K ψ x‖ ^ 2 ≤
        ((∫ y, ‖K (x, y)‖ ^ 2) ^ (1 / 2 : ℝ) * (∫ y, ‖ψ y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
      nlinarith [norm_nonneg (intOpFun n K ψ x),
        show 0 ≤ (∫ y, ‖K (x, y)‖ ^ 2) ^ (1 / 2 : ℝ) * (∫ y, ‖ψ y‖ ^ 2) ^ (1 / 2 : ℝ) by positivity]
    have hKnn : 0 ≤ ∫ y : Rn n, ‖K (x, y)‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hψnn : 0 ≤ ∫ y : Rn n, ‖ψ y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hpow2 : ∀ {r : ℝ}, 0 ≤ r → (r ^ (1 / 2 : ℝ)) ^ 2 = r := fun {r} hr => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num
    rw [mul_pow, hpow2 hKnn, hpow2 hψnn, hψ_sq] at hsq
    exact hsq
  have hint_lhs : Integrable (fun x : Rn n => ‖intOpFun n K ψ x‖ ^ 2) volume :=
    (hint_x.mul_const (‖ψ‖ ^ 2)).mono' (hmeas.norm.pow 2)
      (by filter_upwards [hpt] with x hx; rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hint_lhs, ?_⟩
  calc ∫ x, ‖intOpFun n K ψ x‖ ^ 2
      ≤ ∫ x, (∫ y, ‖K (x, y)‖ ^ 2) * ‖ψ‖ ^ 2 :=
        integral_mono_ae hint_lhs (hint_x.mul_const _) hpt
    _ = (∫ x, ∫ y, ‖K (x, y)‖ ^ 2) * ‖ψ‖ ^ 2 := integral_mul_const _ _
    _ = (∫ p, ‖K p‖ ^ 2) * ‖ψ‖ ^ 2 := by rw [htot]

/-- Bounded Hilbert–Schmidt integral operator `T_K : L²(ℝⁿ) →L[ℂ] L²(ℝⁿ)` with kernel
`K ∈ L²(ℝⁿ × ℝⁿ)`. -/
def intOp (n : ℕ) (K : Rn n × Rn n → ℂ) (hK : MemLp K 2 volume) :
    L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  let hslice := (intOp_slice_memLp_and_bound n hK).1
  let L : L2 (Rn n) →ₗ[ℂ] L2 (Rn n) :=
    { toFun := fun ψ => (intOpFun_memLp n hK ψ).1.toLp (intOpFun n K ψ)
      map_add' := fun ψ₁ ψ₂ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hslice] with x hx
        unfold intOpFun
        have h1 : (fun y => K (x, y) * (ψ₁ + ψ₂) y) =ᵐ[volume]
            fun y => K (x, y) * ψ₁ y + K (x, y) * ψ₂ y := by
          filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with y hy; rw [hy, Pi.add_apply, mul_add]
        have hI1 : Integrable (fun y => K (x, y) * ψ₁ y) volume :=
          hx.integrable_mul (Lp.memLp ψ₁)
        have hI2 : Integrable (fun y => K (x, y) * ψ₂ y) volume :=
          hx.integrable_mul (Lp.memLp ψ₂)
        rw [integral_congr_ae h1, integral_add hI1 hI2]
        rfl
      map_smul' := fun c ψ => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        unfold intOpFun
        have h1 : (fun y => K (x, y) * (c • ψ) y) =ᵐ[volume]
            fun y => c * (K (x, y) * ψ y) := by
          filter_upwards [Lp.coeFn_smul c ψ] with y hy; rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae h1, integral_const_mul]; rfl }
  L.mkContinuous (Real.sqrt (∫ p : Rn n × Rn n, ‖K p‖ ^ 2)) fun ψ => by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    have hsq : ‖(intOpFun_memLp n hK ψ).1.toLp (intOpFun n K ψ)‖ ^ 2 =
        ∫ x, ‖intOpFun n K ψ x‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral_gen]
      refine integral_congr_ae ?_
      filter_upwards [(intOpFun_memLp n hK ψ).1.coeFn_toLp] with x hx; rw [hx]
    have hle := (intOpFun_memLp n hK ψ).2
    have hprod_sq : (Real.sqrt (∫ p : Rn n × Rn n, ‖K p‖ ^ 2) * ‖ψ‖) ^ 2 =
        (∫ p : Rn n × Rn n, ‖K p‖ ^ 2) * ‖ψ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have hnn : 0 ≤ Real.sqrt (∫ p : Rn n × Rn n, ‖K p‖ ^ 2) * ‖ψ‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg ψ)
    nlinarith [norm_nonneg ((intOpFun_memLp n hK ψ).1.toLp (intOpFun n K ψ))]

theorem intOp_coeFn (n : ℕ) {K : Rn n × Rn n → ℂ} (hK : MemLp K 2 volume) (ψ : L2 (Rn n)) :
    (intOp n K hK ψ : Rn n → ℂ) =ᵐ[volume] intOpFun n K ψ := by
  rw [intOp, LinearMap.mkContinuous_apply]
  exact (intOpFun_memLp n hK ψ).1.coeFn_toLp

/-- Exact Hilbert–Schmidt isometry for integral operators on `L²(ℝⁿ)`:
`T_K ∈ 𝔖₂` and `‖T_K‖₂² = ∫ ‖K(x, y)‖² dx dy`. -/
theorem intOp_isHilbertSchmidt_and_hsNorm_sq (n : ℕ) {K : Rn n × Rn n → ℂ}
    (hK : MemLp K 2 volume) :
    IsHilbertSchmidt (intOp n K hK) ∧
      hsNorm (intOp n K hK) ^ 2 = ∫ p : Rn n × Rn n, ‖K p‖ ^ 2 := by
  let b := chosenBasis (L2 (Rn n))
  have : Countable (basisIdx (L2 (Rn n))) := countable_basisIdx_L2 n
  have ⟨hslice, hint_x, htot⟩ := intOp_slice_memLp_and_bound n hK
  have hparseval : ∀ᵐ x : Rn n,
      ∑' i, ‖intOpFun n K (b i) x‖ₑ ^ 2 = ∫⁻ y : Rn n, ‖K (x, y)‖ₑ ^ 2 := by
    filter_upwards [hslice] with x hx
    have hxs : MemLp (fun y => star (K (x, y))) 2 volume := memLp_two_star hx
    let kx : L2 (Rn n) := hxs.toLp (fun y => star (K (x, y)))
    have hinner : ∀ i, intOpFun n K (b i) x = ⟪kx, b i⟫_ℂ := fun i => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hxs.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, show (starRingEnd ℂ) (star (K (x, y))) = K (x, y) from
        Complex.conj_conj _, mul_comm]
    rw [tsum_congr (g := fun i => ‖⟪b i, kx⟫_ℂ‖ₑ ^ 2) fun i => by
        rw [hinner i, ← inner_conj_symm kx (b i), ← ofReal_norm, ← ofReal_norm, norm_conj],
      hilbertBasis_tsum_ennreal_norm_sq b kx]
    have hnorm : ‖kx‖ₑ ^ 2 = ENNReal.ofReal (∫ y : Rn n, ‖K (x, y)‖ ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), L2_norm_sq_eq_integral_gen]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hxs.coeFn_toLp] with y hy; rw [hy, norm_star]
    rw [hnorm, ← lintegral_enorm_sq_eq_ofReal_norm_sq hx]
  have htsum_enn : ∑' i, ‖intOp n K hK (b i)‖ₑ ^ 2 =
      ENNReal.ofReal (∫ p : Rn n × Rn n, ‖K p‖ ^ 2) := by
    have hterm : ∀ i, ‖intOp n K hK (b i)‖ₑ ^ 2 = ∫⁻ x : Rn n, ‖intOpFun n K (b i) x‖ₑ ^ 2 :=
      fun i => by
        have h1 : ‖intOp n K hK (b i)‖ₑ ^ 2 =
            ENNReal.ofReal (∫ x, ‖intOpFun n K (b i) x‖ ^ 2) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), L2_norm_sq_eq_integral_gen]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [intOp_coeFn n hK (b i)] with x hx; rw [hx]
        rw [h1, ← lintegral_enorm_sq_eq_ofReal_norm_sq (intOpFun_memLp n hK (b i)).1]
    simp_rw [hterm]
    rw [← lintegral_tsum fun i =>
        ((intOpFun_memLp n hK (b i)).1.aestronglyMeasurable.eNorm.pow_const 2)]
    rw [lintegral_congr_ae hparseval]
    have hK2 : ∫⁻ p : Rn n × Rn n, ‖K p‖ₑ ^ 2 = ENNReal.ofReal (∫ p, ‖K p‖ ^ 2) :=
      lintegral_enorm_sq_eq_ofReal_norm_sq hK
    rw [← hK2]
    exact (MeasureTheory.lintegral_prod _ (hK.aestronglyMeasurable.eNorm.pow_const 2)).symm
  have hsum : Summable (fun i => ‖intOp n K hK (b i)‖ ^ 2) := by
    refine summable_of_tsum_ofReal_ne_top_io (fun _ => sq_nonneg _) ?_
    have : (fun i => ENNReal.ofReal (‖intOp n K hK (b i)‖ ^ 2)) =
        fun i => ‖intOp n K hK (b i)‖ₑ ^ 2 := by
      ext i; rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [this, htsum_enn]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨basisIdx (L2 (Rn n)), b, hsum⟩, ?_⟩
  rw [hsNorm_sq]
  have hconv : ENNReal.ofReal (∑' i, ‖intOp n K hK (b i)‖ ^ 2) =
      ENNReal.ofReal (∫ p : Rn n × Rn n, ‖K p‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
    have : (fun i => ENNReal.ofReal (‖intOp n K hK (b i)‖ ^ 2)) =
        fun i => ‖intOp n K hK (b i)‖ₑ ^ 2 := by
      ext i; rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [this, htsum_enn]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)).mp hconv

/-! ### Weighted coherent-state analysis operator and anti-Wick trace formula -/

/-- Pointwise weighted coherent-state transform `(C_w ψ)(z) = (2π)^{-n/2} w(z) ⟪g_z, ψ⟫`. -/
def cohWeightedFun (n : ℕ) (w : Rn n × Rn n → ℂ) (ψ : L2 (Rn n)) (z : Rn n × Rn n) : ℂ :=
  (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * w z * ⟪cohState n z, ψ⟫_ℂ

theorem cohWeightedFun_memLp (n : ℕ) {w : Rn n × Rn n → ℂ} (hw : MemLp w 2 volume)
    (ψ : L2 (Rn n)) :
    MemLp (cohWeightedFun n w ψ) 2 volume ∧
      ∫ z, ‖cohWeightedFun n w ψ z‖ ^ 2 ≤ (2 * Real.pi)⁻¹ ^ n * (∫ z, ‖w z‖ ^ 2) * ‖ψ‖ ^ 2 := by
  have hcont_inn : Continuous (fun z => ⟪cohState n z, ψ⟫_ℂ) :=
    (continuous_cohState n).inner continuous_const
  have hmeas : AEStronglyMeasurable (cohWeightedFun n w ψ) volume :=
    (hw.aestronglyMeasurable.const_mul _).mul hcont_inn.aestronglyMeasurable
  have hpow_sq : ((2 * Real.pi) ^ (-(n : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hpt : ∀ z, ‖cohWeightedFun n w ψ z‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ ^ n * ‖w z‖ ^ 2 * ‖ψ‖ ^ 2 := fun z => by
    unfold cohWeightedFun
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, mul_pow, hpow_sq]
    have hi : ‖⟪cohState n z, ψ⟫_ℂ‖ ≤ ‖ψ‖ :=
      (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by rw [norm_cohState, one_mul])
    exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg ⟪cohState n z, ψ⟫_ℂ])
      (by positivity)
  have hint_dom : Integrable (fun z => (2 * Real.pi)⁻¹ ^ n * ‖w z‖ ^ 2 * ‖ψ‖ ^ 2) volume :=
    ((memLp_two_integrable_norm_sq hw).const_mul _).mul_const _
  have hint_lhs : Integrable (fun z => ‖cohWeightedFun n w ψ z‖ ^ 2) volume :=
    hint_dom.mono' (hmeas.norm.pow 2)
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hint_lhs, ?_⟩
  calc ∫ z, ‖cohWeightedFun n w ψ z‖ ^ 2
      ≤ ∫ z, (2 * Real.pi)⁻¹ ^ n * ‖w z‖ ^ 2 * ‖ψ‖ ^ 2 :=
        integral_mono hint_lhs hint_dom hpt
    _ = (2 * Real.pi)⁻¹ ^ n * (∫ z, ‖w z‖ ^ 2) * ‖ψ‖ ^ 2 := by
        rw [integral_mul_const, integral_const_mul]

/-- Bounded weighted coherent-state analysis operator
`C_w : L²(ℝⁿ) →L[ℂ] L²(ℝⁿ × ℝⁿ)` for `w ∈ L²(ℝⁿ × ℝⁿ)`. -/
def cohWeighted (n : ℕ) (w : Rn n × Rn n → ℂ) (hw : MemLp w 2 volume) :
    L2 (Rn n) →L[ℂ] L2 (Rn n × Rn n) :=
  let L : L2 (Rn n) →ₗ[ℂ] L2 (Rn n × Rn n) :=
    { toFun := fun ψ => (cohWeightedFun_memLp n hw ψ).1.toLp (cohWeightedFun n w ψ)
      map_add' := fun ψ₁ ψ₂ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
        change _ = cohWeightedFun n w ψ₁ z + cohWeightedFun n w ψ₂ z
        simp only [cohWeightedFun, inner_add_right, mul_add]
      map_smul' := fun c ψ => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
        change _ = c * cohWeightedFun n w ψ z
        simp only [cohWeightedFun, inner_smul_right]; ring }
  L.mkContinuous (Real.sqrt ((2 * Real.pi)⁻¹ ^ n * ∫ z, ‖w z‖ ^ 2)) fun ψ => by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    have hsq : ‖(cohWeightedFun_memLp n hw ψ).1.toLp (cohWeightedFun n w ψ)‖ ^ 2 =
        ∫ z, ‖cohWeightedFun n w ψ z‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral_gen]
      refine integral_congr_ae ?_
      filter_upwards [(cohWeightedFun_memLp n hw ψ).1.coeFn_toLp] with z hz; rw [hz]
    have hle := (cohWeightedFun_memLp n hw ψ).2
    have hprod_sq : (Real.sqrt ((2 * Real.pi)⁻¹ ^ n * ∫ z, ‖w z‖ ^ 2) * ‖ψ‖) ^ 2 =
        (2 * Real.pi)⁻¹ ^ n * (∫ z, ‖w z‖ ^ 2) * ‖ψ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))]
    have hnn : 0 ≤ Real.sqrt ((2 * Real.pi)⁻¹ ^ n * ∫ z, ‖w z‖ ^ 2) * ‖ψ‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg ψ)
    nlinarith [norm_nonneg ((cohWeightedFun_memLp n hw ψ).1.toLp (cohWeightedFun n w ψ))]

theorem cohWeighted_coeFn (n : ℕ) {w : Rn n × Rn n → ℂ} (hw : MemLp w 2 volume)
    (ψ : L2 (Rn n)) : (cohWeighted n w hw ψ : Rn n × Rn n → ℂ) =ᵐ[volume] cohWeightedFun n w ψ := by
  unfold cohWeighted; exact (cohWeightedFun_memLp n hw ψ).1.coeFn_toLp

/-- Exact Hilbert–Schmidt norm of `cohWeighted`:
`‖C_w‖₂² = (2π)^{-n} ∫ ‖w(z)‖² dz`. -/
theorem cohWeighted_isHilbertSchmidt_and_hsNorm_sq (n : ℕ) {w : Rn n × Rn n → ℂ}
    (hw : MemLp w 2 volume) :
    IsHilbertSchmidt (cohWeighted n w hw) ∧
      hsNorm (cohWeighted n w hw) ^ 2 = (2 * Real.pi)⁻¹ ^ n * ∫ z, ‖w z‖ ^ 2 := by
  let b := chosenBasis (L2 (Rn n))
  have : Countable (basisIdx (L2 (Rn n))) := countable_basisIdx_L2 n
  have hpow_sq : ((2 * Real.pi) ^ (-(n : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have htsum_enn : ∑' i, ‖cohWeighted n w hw (b i)‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n * ∫ z, ‖w z‖ ^ 2) := by
    have hterm : ∀ i, ‖cohWeighted n w hw (b i)‖ₑ ^ 2 =
        ∫⁻ z, ‖cohWeightedFun n w (b i) z‖ₑ ^ 2 := fun i => by
      have h1 : ‖cohWeighted n w hw (b i)‖ₑ ^ 2 =
          ENNReal.ofReal (∫ z, ‖cohWeightedFun n w (b i) z‖ ^ 2) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), L2_norm_sq_eq_integral_gen]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [cohWeighted_coeFn n hw (b i)] with z hz; rw [hz]
      rw [h1, ← lintegral_enorm_sq_eq_ofReal_norm_sq (cohWeightedFun_memLp n hw (b i)).1]
    simp_rw [hterm]
    rw [← lintegral_tsum fun i =>
        ((cohWeightedFun_memLp n hw (b i)).1.aestronglyMeasurable.eNorm.pow_const 2)]
    have hpt : ∀ z, ∑' i, ‖cohWeightedFun n w (b i) z‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n * ‖w z‖ ^ 2) := fun z => by
      have hf : ∀ i, ‖cohWeightedFun n w (b i) z‖ₑ ^ 2 =
          ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n * ‖w z‖ ^ 2) * ‖⟪b i, cohState n z⟫_ℂ‖ₑ ^ 2 :=
        fun i => by
          unfold cohWeightedFun
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            mul_pow, mul_pow, hpow_sq,
            ← inner_conj_symm (cohState n z) (b i), norm_conj,
            ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      simp_rw [hf]
      rw [ENNReal.tsum_mul_left, hilbertBasis_tsum_ennreal_norm_sq b (cohState n z)]
      have h1 : ‖cohState n z‖ₑ ^ 2 = 1 := by
        rw [← ofReal_norm, norm_cohState]; simp
      rw [h1, mul_one]
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal ((memLp_two_integrable_norm_sq hw).const_mul _)
      (Eventually.of_forall fun _ => by positivity), integral_const_mul]
  have hsum : Summable (fun i => ‖cohWeighted n w hw (b i)‖ ^ 2) := by
    refine summable_of_tsum_ofReal_ne_top_io (fun _ => sq_nonneg _) ?_
    have : (fun i => ENNReal.ofReal (‖cohWeighted n w hw (b i)‖ ^ 2)) =
        fun i => ‖cohWeighted n w hw (b i)‖ₑ ^ 2 := by
      ext i; rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [this, htsum_enn]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨basisIdx (L2 (Rn n)), b, hsum⟩, ?_⟩
  rw [hsNorm_sq]
  have hconv : ENNReal.ofReal (∑' i, ‖cohWeighted n w hw (b i)‖ ^ 2) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n * ∫ z, ‖w z‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
    have : (fun i => ENNReal.ofReal (‖cohWeighted n w hw (b i)‖ ^ 2)) =
        fun i => ‖cohWeighted n w hw (b i)‖ₑ ^ 2 := by
      ext i; rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [this, htsum_enn]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))).mp hconv

/-- Factorization of `antiWick1 n a` for `a ∈ C_b ∩ L¹` as `C_{f*}^* ∘L C_g`, yielding
trace-class membership, the `L¹` trace-norm bound, and the exact trace `(2π)^{-n} ∫ a`. -/
theorem antiWick1_traceClass_and_trace (n : ℕ) (a : Rn n × Rn n → ℂ)
    (ha_cont : Continuous a) {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M)
    (ha_int : Integrable a volume) :
    IsTraceClass (antiWick1 n a ha_cont hM ha_bd) ∧
      traceNorm (antiWick1 n a ha_cont hM ha_bd) ≤ (2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖ ∧
      opTrace (antiWick1 n a ha_cont hM ha_bd) = (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) * ∫ z, a z := by
  let f : Rn n × Rn n → ℂ := fun z => ((Real.sqrt ‖a z‖ : ℝ) : ℂ)
  let g : Rn n × Rn n → ℂ := fun z => if a z = 0 then 0 else a z / ((Real.sqrt ‖a z‖ : ℝ) : ℂ)
  have hf_norm_sq : ∀ z, ‖f z‖ ^ 2 = ‖a z‖ := fun z => by
    dsimp only [f]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (norm_nonneg _)]
  have hg_norm_sq : ∀ z, ‖g z‖ ^ 2 = ‖a z‖ := fun z => by
    dsimp only [g]; split_ifs with h
    · simp [h]
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt (norm_nonneg _), sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]
  have hf_meas : AEStronglyMeasurable f volume :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_norm.comp ha_cont)))
      |>.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume := by
    refine AEMeasurable.aestronglyMeasurable ?_
    exact (ha_cont.measurable.aemeasurable.div hf_meas.aemeasurable)
      |>.congr (Eventually.of_forall fun z => by
        dsimp only [g, f]; split_ifs with h <;> simp [h])
  have hf_lp : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq_norm hf_meas).mpr (by simpa [hf_norm_sq] using ha_int.norm)
  have hg_lp : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm hg_meas).mpr (by simpa [hg_norm_sq] using ha_int.norm)
  have hfg : ∀ z, f z * g z = a z := fun z => by
    dsimp only [f, g]; split_ifs with h
    · simp [h]
    · have hne : ((Real.sqrt ‖a z‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (norm_pos_iff.mpr h)).ne'
      field_simp [hne]
  have hf_star_lp : MemLp (fun z => star (f z)) 2 volume := memLp_two_star hf_lp
  let A : L2 (Rn n × Rn n) →L[ℂ] L2 (Rn n) :=
    (cohWeighted n (fun z => star (f z)) hf_star_lp).adjoint
  let B : L2 (Rn n) →L[ℂ] L2 (Rn n × Rn n) := cohWeighted n g hg_lp
  have hpow_sq : ((2 * Real.pi) ^ (-(n : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hfact : antiWick1 n a ha_cont hM ha_bd = A ∘L B := by
    refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
    rw [inner_antiWick1, comp_apply,
      show A (B ψ) = (cohWeighted n _ hf_star_lp).adjoint (B ψ) from rfl,
      adjoint_inner_right, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cohWeighted_coeFn n hf_star_lp φ, cohWeighted_coeFn n hg_lp ψ] with z hz1 hz2
    rw [hz1, hz2]; unfold cohWeightedFun
    simp only [RCLike.inner_apply, map_mul, starRingEnd_apply]
    have hstf : star (star (f z)) = f z := star_star _
    rw [hstf]
    have hcz : star (⟪cohState n z, φ⟫_ℂ) = ⟪φ, cohState n z⟫_ℂ := inner_conj_symm _ _
    rw [hcz]
    have hcp : (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hpow_sq]
    have hsc_star : star (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hsc_star]
    calc a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
          ⟪φ, schrodingerOp z (gaussGround (Rn n))⟫_ℂ *
          ⟪schrodingerOp z (gaussGround (Rn n)), ψ⟫_ℂ
        = (f z * g z) * ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)) *
          ⟪φ, cohState n z⟫_ℂ * ⟪cohState n z, ψ⟫_ℂ := by rw [hfg, hcp]; rfl
      _ = _ := by ring
  have hB_hs := cohWeighted_isHilbertSchmidt_and_hsNorm_sq n hg_lp
  have hF_hs := cohWeighted_isHilbertSchmidt_and_hsNorm_sq n hf_star_lp
  have hA_hs : IsHilbertSchmidt A := hF_hs.1.adjoint
  have htc : IsTraceClass (antiWick1 n a ha_cont hM ha_bd) :=
    ⟨L2 (Rn n × Rn n), inferInstance, inferInstance, inferInstance, A, B, hA_hs, hB_hs.1, hfact⟩
  have hnorm : traceNorm (antiWick1 n a ha_cont hM ha_bd) ≤
      (2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖ := by
    rw [hfact]
    calc traceNorm (A ∘L B) ≤ hsNorm A * hsNorm B := traceNorm_comp_hs_le hA_hs hB_hs.1
      _ = hsNorm (cohWeighted n _ hf_star_lp) * hsNorm (cohWeighted n g hg_lp) := by
          rw [hsNorm_adjoint hF_hs.1]
      _ = (2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖ := by
          have hA_sq : hsNorm (cohWeighted n _ hf_star_lp) ^ 2 =
              (2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖ := by
            rw [hF_hs.2]; congr 1; congr 1 with z; rw [norm_star, hf_norm_sq]
          have hB_sq : hsNorm (cohWeighted n g hg_lp) ^ 2 =
              (2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖ := by
            rw [hB_hs.2]; congr 1; congr 1 with z; rw [hg_norm_sq]
          have hnn : 0 ≤ (2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖ :=
            mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
          have h1 : hsNorm (cohWeighted n _ hf_star_lp) =
              Real.sqrt ((2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖) := by
            rw [← hA_sq, Real.sqrt_sq (hsNorm_nonneg _)]
          have h2 : hsNorm (cohWeighted n g hg_lp) =
              Real.sqrt ((2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖) := by
            rw [← hB_sq, Real.sqrt_sq (hsNorm_nonneg _)]
          rw [h1, h2, Real.mul_self_sqrt hnn]
  have htr : opTrace (antiWick1 n a ha_cont hM ha_bd) =
      (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) * ∫ z, a z := by
    let b := chosenBasis (L2 (Rn n))
    have : Countable (basisIdx (L2 (Rn n))) := countable_basisIdx_L2 n
    rw [opTrace_eq_tsum htc b]
    have hterm : ∀ i, ⟪b i, antiWick1 n a ha_cont hM ha_bd (b i)⟫_ℂ =
        ∫ z, a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) * ((‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
      fun i => by
        rw [inner_antiWick1]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [mul_assoc, mul_assoc]
        change a z * ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
            (⟪b i, cohState n z⟫_ℂ * ⟪cohState n z, b i⟫_ℂ)) = _
        rw [← inner_conj_symm (cohState n z) (b i), Complex.mul_conj']
        push_cast; ring
    simp_rw [hterm]
    have hsum_int : Summable (fun i =>
        ∫ z, ‖a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
          ((‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 : ℝ) : ℂ)‖) := by
      have hterm_bd : ∀ i, ∫ z, ‖a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
            ((‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 : ℝ) : ℂ)‖ =
          (2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖ * ‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 := fun i => by
        rw [← integral_const_mul]
        congr 1 with z
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        ring
      simp_rw [hterm_bd]
      refine Summable.mul_left _ ?_
      have hts : ∑' i, ENNReal.ofReal (∫ z, ‖a z‖ * ‖⟪b i, cohState n z⟫_ℂ‖ ^ 2) =
          ENNReal.ofReal (∫ z, ‖a z‖) := by
        have hconv : ∀ i, ENNReal.ofReal (∫ z, ‖a z‖ * ‖⟪b i, cohState n z⟫_ℂ‖ ^ 2) =
            ∫⁻ z, ENNReal.ofReal ‖a z‖ * ‖⟪b i, cohState n z⟫_ℂ‖ₑ ^ 2 := fun i => by
          have hi : Integrable (fun z => ‖a z‖ * ‖⟪b i, cohState n z⟫_ℂ‖ ^ 2) volume :=
            ha_int.norm.mono' (ha_cont.norm.mul
              (((continuous_const.inner (continuous_cohState n)).norm.pow 2))).aestronglyMeasurable
              (Eventually.of_forall fun z => by
                rw [Real.norm_of_nonneg (by positivity)]
                have h1 : ‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 ≤ 1 := by
                  have hle : ‖⟪b i, cohState n z⟫_ℂ‖ ≤ 1 :=
                    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by
                      rw [b.orthonormal.1 i, norm_cohState, mul_one])
                  nlinarith [norm_nonneg ⟪b i, cohState n z⟫_ℂ]
                exact mul_le_of_le_one_right (norm_nonneg (a z)) h1)
          rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity)]
          congr 1 with z
          rw [ENNReal.ofReal_mul (norm_nonneg _), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
        simp_rw [hconv]
        rw [← lintegral_tsum (f := fun i z => ENNReal.ofReal ‖a z‖ * ‖⟪b i, cohState n z⟫_ℂ‖ₑ ^ 2)
          fun i => ((ha_cont.norm.measurable.ennreal_ofReal.mul
            ((continuous_const.inner (continuous_cohState n)).measurable.eNorm.pow_const 2))
            |>.aemeasurable)]
        have hpt : ∀ z, ∑' i, ENNReal.ofReal ‖a z‖ * ‖⟪b i, cohState n z⟫_ℂ‖ₑ ^ 2 =
            ENNReal.ofReal ‖a z‖ := fun z => by
          rw [ENNReal.tsum_mul_left, hilbertBasis_tsum_ennreal_norm_sq b (cohState n z)]
          have h1 : ‖cohState n z‖ₑ ^ 2 = 1 := by rw [← ofReal_norm, norm_cohState]; simp
          rw [h1, mul_one]
        simp_rw [hpt]
        exact (ofReal_integral_eq_lintegral_ofReal ha_int.norm
          (Eventually.of_forall fun _ => norm_nonneg _)).symm
      exact summable_of_tsum_ofReal_ne_top_io
        (fun _ => integral_nonneg fun _ => by positivity) (by rw [hts]; exact ENNReal.ofReal_ne_top)
    have hmeas_i : ∀ i, AEStronglyMeasurable (fun z =>
        a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) * ((‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) volume :=
      fun i => ((ha_cont.mul continuous_const).mul
        (Complex.continuous_ofReal.comp
          ((continuous_const.inner (continuous_cohState n)).norm.pow 2))).aestronglyMeasurable
    rw [← integral_tsum hmeas_i (by
      have hconv : ∀ i, ∫⁻ z, ‖a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
            ((‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 : ℝ) : ℂ)‖ₑ =
          ENNReal.ofReal (∫ z, ‖a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
            ((‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 : ℝ) : ℂ)‖) := fun i => by
        have hi : Integrable (fun z => ‖a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
            ((‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 : ℝ) : ℂ)‖) volume :=
          (ha_int.norm.const_mul ((2 * Real.pi)⁻¹ ^ n)).mono' (hmeas_i i).norm
            (Eventually.of_forall fun z => by
              rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (by positivity), Complex.norm_real,
                Real.norm_of_nonneg (sq_nonneg _)]
              have h1 : ‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 ≤ 1 := by
                have hle : ‖⟪b i, cohState n z⟫_ℂ‖ ≤ 1 :=
                  (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by
                    rw [b.orthonormal.1 i, norm_cohState, mul_one])
                nlinarith [norm_nonneg ⟪b i, cohState n z⟫_ℂ]
              rw [mul_comm (‖a z‖)]
              exact mul_le_of_le_one_right (by positivity) h1)
        rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)]
        congr 1 with z; rw [ofReal_norm]
      simp_rw [hconv]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum_int]
      exact ENNReal.ofReal_ne_top)]
    have hpt_sum : ∀ z, ∑' i, a z * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        ((‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) * a z :=
      fun z => by
        rw [tsum_mul_left]
        have hp := (hilbertBasis_hasSum_norm_sq b (cohState n z)).tsum_eq
        rw [norm_cohState, one_pow] at hp
        have hc : ∑' i, ((‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
            ((∑' i, ‖⟪b i, cohState n z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
          (Complex.hasSum_ofReal.mpr (hilbertBasis_hasSum_norm_sq b (cohState n z)).summable.hasSum)
            |>.tsum_eq
        rw [hc, hp, Complex.ofReal_one, mul_one, mul_comm]
    simp_rw [hpt_sum, integral_const_mul]
  exact ⟨htc, hnorm, htr⟩

/-- Semiclassical anti-Wick trace-class membership, `L¹` bound, and exact trace formula:
`Tr(Op_ℏ^{AW}(a)) = (2πℏ)^{-n} ∫ a(z) dz`. -/
theorem antiWickH_traceClass_and_trace (n : ℕ) (h : ℝ) (hh : 0 < h) (a : Rn n × Rn n → ℂ)
    (ha_cont : Continuous a) {M : ℝ} (hM : 0 ≤ M) (ha_bd : ∀ z, ‖a z‖ ≤ M)
    (ha_int : Integrable a volume) :
    IsTraceClass (antiWickH n h hh a ha_cont hM ha_bd) ∧
      traceNorm (antiWickH n h hh a ha_cont hM ha_bd) ≤ (2 * Real.pi * h)⁻¹ ^ n * ∫ z, ‖a z‖ ∧
      opTrace (antiWickH n h hh a ha_cont hM ha_bd) =
        (((2 * Real.pi * h)⁻¹ ^ n : ℝ) : ℂ) * ∫ z, a z := by
  let U := semiclassicalScale n h hh
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have ha_sc_int : Integrable (fun z : Rn n × Rn n => a (Real.sqrt h • z)) volume :=
    ha_int.comp_smul hsh.ne'
  have h1 := antiWick1_traceClass_and_trace n (fun z => a (Real.sqrt h • z))
    (ha_cont.comp (continuous_const_smul _)) hM (fun _ => ha_bd _) ha_sc_int
  let A1 := antiWick1 n (fun z => a (Real.sqrt h • z))
    (ha_cont.comp (continuous_const_smul _)) hM (fun _ => ha_bd _)
  have heq : antiWickH n h hh a ha_cont hM ha_bd =
      U.toLinearIsometry.toContinuousLinearMap ∘L A1 ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap := rfl
  have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
  have hvol_sc : (Real.sqrt h ^ Module.finrank ℝ (Rn n × Rn n))⁻¹ = h⁻¹ ^ n := by
    rw [hfr, pow_mul, Real.sq_sqrt hh.le, inv_pow]
  have hint_sc : ∀ (f : Rn n × Rn n → ℂ),
      ∫ z, f (Real.sqrt h • z) = h⁻¹ ^ n • ∫ z, f z := fun f => by
    have := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n)) f
      (Real.sqrt h) (hR := hsh.le)
    rwa [hvol_sc] at this
  have hint_sc_r : ∀ (f : Rn n × Rn n → ℝ),
      ∫ z, f (Real.sqrt h • z) = h⁻¹ ^ n * ∫ z, f z := fun f => by
    have hvol : (Real.sqrt h ^ (n + n))⁻¹ = h⁻¹ ^ n := by
      rw [← two_mul, pow_mul, Real.sq_sqrt hh.le, inv_pow]
    have := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n)) f
      (Real.sqrt h) (hR := hsh.le)
    rw [hvol_sc, smul_eq_mul] at this
    exact this
  have hpow_comb : (2 * Real.pi)⁻¹ ^ n * h⁻¹ ^ n = (2 * Real.pi * h)⁻¹ ^ n := by
    rw [← mul_pow, ← mul_inv]
  have htc : IsTraceClass (antiWickH n h hh a ha_cont hM ha_bd) := by
    rw [heq]; exact (h1.1.comp_right _).comp_left _
  have hnorm : traceNorm (antiWickH n h hh a ha_cont hM ha_bd) ≤
      (2 * Real.pi * h)⁻¹ ^ n * ∫ z, ‖a z‖ := by
    obtain ⟨K, _, _, _, A, B, hA, hB, hAB⟩ := h1.1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hne : {r : ℝ | ∃ (K : Type _) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (A : K →L[ℂ] L2 (Rn n)) (B : L2 (Rn n) →L[ℂ] K),
        IsHilbertSchmidt A ∧ IsHilbertSchmidt B ∧ A1 = A ∘L B ∧
        r = hsNorm A * hsNorm B}.Nonempty :=
      ⟨_, K, inferInstance, inferInstance, inferInstance, A, B, hA, hB, hAB, rfl⟩
    have hlt : traceNorm A1 < ((2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a (Real.sqrt h • z)‖) + ε :=
      lt_of_le_of_lt h1.2.1 (lt_add_of_pos_right _ hε)
    obtain ⟨r, ⟨K', _, _, _, A', B', hA', hB', hAB', rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt hne hlt
    have hU : ‖U.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one fun _ => by simp
    have hUs : ‖U.symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one fun _ => by simp
    have heq' : antiWickH n h hh a ha_cont hM ha_bd =
        (U.toLinearIsometry.toContinuousLinearMap ∘L A') ∘L
          (B' ∘L U.symm.toLinearIsometry.toContinuousLinearMap) := by
      rw [heq, hAB']; ext ψ; rfl
    calc traceNorm (antiWickH n h hh a ha_cont hM ha_bd)
        = traceNorm ((U.toLinearIsometry.toContinuousLinearMap ∘L A') ∘L
            (B' ∘L U.symm.toLinearIsometry.toContinuousLinearMap)) := by rw [heq']
      _ ≤ hsNorm (U.toLinearIsometry.toContinuousLinearMap ∘L A') *
            hsNorm (B' ∘L U.symm.toLinearIsometry.toContinuousLinearMap) :=
          traceNorm_comp_hs_le (hA'.comp_left _) (hB'.comp_right _)
      _ ≤ (1 * hsNorm A') * (hsNorm B' * 1) :=
          mul_le_mul ((hsNorm_comp_left_le _ hA').trans
              (mul_le_mul_of_nonneg_right hU (hsNorm_nonneg _)))
            ((hsNorm_comp_right_le hB' _).trans
              (mul_le_mul_of_nonneg_left hUs (hsNorm_nonneg _)))
            (hsNorm_nonneg _) (by positivity [hsNorm_nonneg A'])
      _ = hsNorm A' * hsNorm B' := by ring
      _ ≤ ((2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a (Real.sqrt h • z)‖) + ε := hr.le
      _ = ((2 * Real.pi * h)⁻¹ ^ n * ∫ z, ‖a z‖) + ε := by
          rw [hint_sc_r (fun z => ‖a z‖), ← mul_assoc, hpow_comb]
  have htr : opTrace (antiWickH n h hh a ha_cont hM ha_bd) =
      (((2 * Real.pi * h)⁻¹ ^ n : ℝ) : ℂ) * ∫ z, a z := by
    rw [heq, opTrace_comp_comm _ (h1.1.comp_right _)]
    have hcomp : (A1 ∘L U.symm.toLinearIsometry.toContinuousLinearMap) ∘L
        U.toLinearIsometry.toContinuousLinearMap = A1 := by
      ext ψ; simp [comp_apply]
    have hint_a : ∫ z, a (Real.sqrt h • z) = h⁻¹ ^ n • ∫ z, a z := hint_sc a
    rw [hcomp, h1.2.2, hint_a, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hpow_comb]
  exact ⟨htc, hnorm, htr⟩

/-! ### Exact Hilbert–Schmidt Weyl isometry -/

/-- Integral kernel of `Op_1^w(a)`:
`K_a(x, y) = (2π)^{-n} ∫ e^{i ⟪x - y, ξ⟫} a((x + y)/2, ξ) dξ`. -/
def weylKernel1 (n : ℕ) (a : Rn n × Rn n → ℂ) (p : Rn n × Rn n) : ℂ :=
  (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
    physFourierInvFun (fun ξ => a ((1 / 2 : ℝ) • (p.1 + p.2), ξ)) (p.1 - p.2)

private theorem weylKernel1_aestronglyMeasurable (n : ℕ) {a : Rn n × Rn n → ℂ}
    (ha : Integrable a volume) :
    AEStronglyMeasurable (weylKernel1 n a) volume := by
  have hpow_sq : ((2 * Real.pi) ^ (-(n : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hrew : (fun uv : Rn n × Rn n => weylKernel1 n a (shearMeasEquiv n uv)) =
      fun uv => (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        ∫ ξ : Rn n, Complex.exp (Complex.I * ⟪uv.2, ξ⟫_ℝ) * a (uv.1, ξ) := by
    ext ⟨u, v⟩; unfold weylKernel1 physFourierInvFun shearMeasEquiv
    dsimp only [MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [finrank_euclideanSpace_fin,
      show (1 / 2 : ℝ) • (u + (1 / 2 : ℝ) • v + (u - (1 / 2 : ℝ) • v)) = u by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      show u + (1 / 2 : ℝ) • v - (u - (1 / 2 : ℝ) • v) = v by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      ← mul_assoc, ← Complex.ofReal_mul, ← sq, hpow_sq]
  have hmeas_sh : AEStronglyMeasurable
      (fun uv : Rn n × Rn n => weylKernel1 n a (shearMeasEquiv n uv)) volume := by
    rw [hrew]
    refine AEStronglyMeasurable.const_mul ?_ _
    have he : Continuous (fun q : (Rn n × Rn n) × Rn n =>
        Complex.exp (Complex.I * ⟪q.1.2, q.2⟫_ℝ)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          ((continuous_snd.comp continuous_fst).inner continuous_snd)))
    let μ : Measure (Rn n) := volume
    have h1 := MeasureTheory.measurePreserving_prodAssoc μ μ μ
    have h2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := μ) (ν := μ))
    have h3 := (MeasureTheory.measurePreserving_prodAssoc μ μ μ).symm
    have hproj_mp := (h3.comp h2).comp h1
    have ha_comp : AEStronglyMeasurable
        (fun q : (Rn n × Rn n) × Rn n => a (q.1.1, q.2))
        ((volume.prod volume).prod volume) :=
      (ha.aestronglyMeasurable.comp_fst).comp_quasiMeasurePreserving
        hproj_mp.quasiMeasurePreserving
    exact (he.aestronglyMeasurable.mul ha_comp).integral_prod_right'
  have hsh_inv_mp : MeasurePreserving (shearMeasEquiv n).symm volume volume :=
    (measurePreserving_shear n : MeasurePreserving (shearMeasEquiv n) volume volume).symm _
  have hcomp := hmeas_sh.comp_quasiMeasurePreserving hsh_inv_mp.quasiMeasurePreserving
  exact hcomp.congr (Eventually.of_forall fun p => by
    change weylKernel1 n a (shearMeasEquiv n ((shearMeasEquiv n).symm p)) = _
    rw [(shearMeasEquiv n).apply_symm_apply])

/-- `K_a ∈ L²(ℝ^{2n})` with exact Plancherel norm `∫ ‖K_a‖² = (2π)^{-n} ∫ ‖a‖²`
for `a ∈ L¹ ∩ L²`. -/
theorem weylKernel1_memLp_and_norm_sq (n : ℕ) {a : Rn n × Rn n → ℂ}
    (ha : Integrable a volume) (ha2 : MemLp a 2 volume) :
    MemLp (weylKernel1 n a) 2 volume ∧
      ∫ p : Rn n × Rn n, ‖weylKernel1 n a p‖ ^ 2 = (2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖ ^ 2 := by
  have ha_l1_ae : ∀ᵐ u : Rn n, Integrable (fun ξ => a (u, ξ)) volume := ha.prod_right_ae
  have ha_l2_ae : ∀ᵐ u : Rn n, MemLp (fun ξ => a (u, ξ)) 2 volume :=
    (intOp_slice_memLp_and_bound n ha2).1
  have hpow_sq : ((2 * Real.pi) ^ (-(n : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hK_meas : AEStronglyMeasurable (weylKernel1 n a) volume :=
    weylKernel1_aestronglyMeasurable n ha
  have hslice_eq : ∀ᵐ u : Rn n,
      ∫⁻ v : Rn n, ‖weylKernel1 n a (u + (1 / 2 : ℝ) • v, u - (1 / 2 : ℝ) • v)‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n) * ∫⁻ ξ : Rn n, ‖a (u, ξ)‖ₑ ^ 2 := by
    filter_upwards [ha_l1_ae, ha_l2_ae] with u hu1 hu2
    let au : L2 (Rn n) := hu2.toLp (fun ξ => a (u, ξ))
    have hau_int : Integrable (au : Rn n → ℂ) volume := hu1.congr hu2.coeFn_toLp.symm
    have hinv_ae := physFourierInv_coeFn_of_integrable au hau_int
    have hpt_ae : (fun v : Rn n => weylKernel1 n a (u + (1 / 2 : ℝ) • v,
          u - (1 / 2 : ℝ) • v)) =ᵐ[volume]
        fun v => (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (physFourierInv (Rn n) au v) := by
      filter_upwards [hinv_ae] with v hv
      unfold weylKernel1
      rw [show (1 / 2 : ℝ) • (u + (1 / 2 : ℝ) • v + (u - (1 / 2 : ℝ) • v)) = u by
            ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
          show u + (1 / 2 : ℝ) • v - (u - (1 / 2 : ℝ) • v) = v by
            ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
          hv]
      congr 1; unfold physFourierInvFun
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hu2.coeFn_toLp] with ξ hξ; rw [hξ]
    have hnorm_ae : (fun v : Rn n =>
          ‖weylKernel1 n a (u + (1 / 2 : ℝ) • v, u - (1 / 2 : ℝ) • v)‖ₑ ^ 2) =ᵐ[volume]
        fun v => ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n) * ‖physFourierInv (Rn n) au v‖ₑ ^ 2 := by
      filter_upwards [hpt_ae] with v hv
      rw [hv, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, hpow_sq,
        ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [lintegral_congr_ae hnorm_ae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [lintegral_enorm_sq_eq_ofReal_norm_sq (Lp.memLp _), ← L2_norm_sq_eq_integral_gen,
      (physFourierInv (Rn n)).norm_map, L2_norm_sq_eq_integral_gen,
      ← lintegral_enorm_sq_eq_ofReal_norm_sq (Lp.memLp au)]
    refine lintegral_congr_ae ?_
    filter_upwards [hu2.coeFn_toLp] with ξ hξ; rw [hξ]
  have htot_enn : ∫⁻ p : Rn n × Rn n, ‖weylKernel1 n a p‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖ ^ 2) := by
    rw [← lintegral_shear_eq n (hK_meas.eNorm.pow_const 2), lintegral_congr_ae hslice_eq,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← MeasureTheory.lintegral_prod _ (ha2.aestronglyMeasurable.eNorm.pow_const 2)]
    rw [show ∫⁻ z : Rn n × Rn n, ‖a z‖ₑ ^ 2 ∂volume.prod volume =
          ∫⁻ z : Rn n × Rn n, ‖a z‖ₑ ^ 2 ∂volume from rfl,
      lintegral_enorm_sq_eq_ofReal_norm_sq ha2, ← ENNReal.ofReal_mul (by positivity)]
  have hK_lp : MemLp (weylKernel1 n a) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hK_meas).mpr ?_
    refine ⟨hK_meas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    have h1 : (fun p => ENNReal.ofReal (‖weylKernel1 n a p‖ ^ 2)) =
        fun p => ‖weylKernel1 n a p‖ₑ ^ 2 := by
      ext p; rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h1, htot_enn]
    exact ENNReal.ofReal_lt_top
  refine ⟨hK_lp, ?_⟩
  have hconv := lintegral_enorm_sq_eq_ofReal_norm_sq hK_lp
  rw [htot_enn] at hconv
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))).mp hconv.symm

/-- For `a ∈ L¹ ∩ L²`, `weylOp1 n a ha` equals the integral operator `intOp n (weylKernel1 n a)`. -/
theorem weylOp1_eq_intOp (n : ℕ) {a : Rn n × Rn n → ℂ}
    (ha : Integrable a volume) (ha2 : MemLp a 2 volume) :
    weylOp1 n a ha = intOp n (weylKernel1 n a) (weylKernel1_memLp_and_norm_sq n ha ha2).1 := by
  have hK := (weylKernel1_memLp_and_norm_sq n ha ha2).1
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  rw [inner_weylOp1_eq_integral_wigner, L2.inner_def]
  have hL : ∫ x : Rn n, ⟪φ x, intOp n (weylKernel1 n a) hK ψ x⟫_ℂ =
      ∫ p : Rn n × Rn n, star (φ p.1) * weylKernel1 n a p * ψ p.2 := by
    have h1 : (fun x => ⟪φ x, intOp n (weylKernel1 n a) hK ψ x⟫_ℂ) =ᵐ[volume]
        fun x => ∫ y : Rn n, star (φ x) * weylKernel1 n a (x, y) * ψ y := by
      filter_upwards [intOp_coeFn n hK ψ] with x hx
      rw [hx, RCLike.inner_apply, intOpFun, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only; rw [mul_comm, ← mul_assoc]; rfl)
    rw [integral_congr_ae h1]
    have hmem_prod : Integrable (fun p : Rn n × Rn n =>
        star (φ p.1) * weylKernel1 n a p * ψ p.2) volume := by
      have hφψ : MemLp (fun p : Rn n × Rn n => star (φ p.1) * ψ p.2) 2 volume := by
        have hm : AEStronglyMeasurable (fun p : Rn n × Rn n => star (φ p.1) * ψ p.2) volume :=
          ((continuous_star.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable φ)).comp_fst).mul ((Lp.aestronglyMeasurable ψ).comp_snd)
        refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
        have hsq : (fun p : Rn n × Rn n => ‖star (φ p.1) * ψ p.2‖ ^ 2) =
            fun p => ‖φ p.1‖ ^ 2 * ‖ψ p.2‖ ^ 2 := by
          ext p; rw [norm_mul, norm_star, mul_pow]
        rw [hsq]
        exact (memLp_two_integrable_norm_sq (Lp.memLp φ)).mul_prod
          (memLp_two_integrable_norm_sq (Lp.memLp ψ))
      exact (hK.integrable_mul hφψ).congr (Eventually.of_forall fun p => by
        change weylKernel1 n a p * (star (φ p.1) * ψ p.2) = _; ring)
    exact (MeasureTheory.integral_prod _ hmem_prod).symm
  rw [hL]
  let e := shearMeasEquiv n
  have hmp : MeasurePreserving e volume volume := measurePreserving_shear n
  rw [← hmp.integral_comp e.measurableEmbedding
    (fun p => star (φ p.1) * weylKernel1 n a p * ψ p.2)]
  have hpow_sq : ((2 * Real.pi) ^ (-(n : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hjoint_int : Integrable (fun q : (Rn n × Rn n) × Rn n =>
      a q.1 * ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ⟪q.2, q.1.2⟫_ℝ) *
          ψ (q.1.1 + (1 / 2 : ℝ) • q.2) * star (φ (q.1.1 - (1 / 2 : ℝ) • q.2)))))
      (volume.prod volume) := by
    have hψ_bd : ∀ u : Rn n, ∫ y : Rn n, ‖ψ (u + (1 / 2 : ℝ) • y) *
        star (φ (u - (1 / 2 : ℝ) • y))‖ ≤ (2 : ℝ) ^ n * ‖ψ‖ * ‖φ‖ := fun u => by
      have hp := memLp_wignerPlus ψ u
      have hm := memLp_wignerMinus φ u
      have h1_sq : ∫ y : Rn n, ‖ψ (u + (1 / 2 : ℝ) • y)‖ ^ 2 = (2 : ℝ) ^ n * ‖ψ‖ ^ 2 := by
        have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n))
          (fun w : Rn n => ‖ψ (u + w)‖ ^ 2) (1 / 2 : ℝ) (hR := by norm_num)
        rw [finrank_euclideanSpace_fin, smul_eq_mul,
          show ((1 / 2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ n by rw [one_div, inv_pow, inv_inv]] at hsc
        rw [hsc, integral_add_left_eq_self (μ := (volume : Measure (Rn n)))
          (fun w => ‖ψ w‖ ^ 2) u, ← L2_norm_sq_eq_integral_gen]
      have h2_sq : ∫ y : Rn n, ‖φ (u - (1 / 2 : ℝ) • y)‖ ^ 2 = (2 : ℝ) ^ n * ‖φ‖ ^ 2 := by
        have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n))
          (fun w : Rn n => ‖φ (u - w)‖ ^ 2) (1 / 2 : ℝ) (hR := by norm_num)
        rw [finrank_euclideanSpace_fin, smul_eq_mul,
          show ((1 / 2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ n by rw [one_div, inv_pow, inv_inv]] at hsc
        rw [hsc, integral_sub_left_eq_self (μ := (volume : Measure (Rn n)))
          (fun w => ‖φ w‖ ^ 2) u, ← L2_norm_sq_eq_integral_gen]
      have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (f := fun y => ‖ψ (u + (1 / 2 : ℝ) • y)‖) (g := fun y => ‖φ (u - (1 / 2 : ℝ) • y)‖)
        (by simpa using hp.norm) (by simpa using hm.norm)
      have hpow2 : ∀ {r : ℝ}, 0 ≤ r → r ^ (1 / 2 : ℝ) = Real.sqrt r := fun {r} _ =>
        (Real.sqrt_eq_rpow r).symm
      calc ∫ y, ‖ψ (u + (1 / 2 : ℝ) • y) * star (φ (u - (1 / 2 : ℝ) • y))‖
          = ∫ y, ‖‖ψ (u + (1 / 2 : ℝ) • y)‖‖ * ‖‖φ (u - (1 / 2 : ℝ) • y)‖‖ := by
            congr 1 with y; simp
        _ ≤ (∫ y, ‖‖ψ (u + (1 / 2 : ℝ) • y)‖‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
              (∫ y, ‖‖φ (u - (1 / 2 : ℝ) • y)‖‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            simpa [one_div] using hcs
        _ = (2 : ℝ) ^ n * ‖ψ‖ * ‖φ‖ := by
            simp only [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two, h1_sq, h2_sq, hpow2
              (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n * ‖ψ‖ ^ 2),
              hpow2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n * ‖φ‖ ^ 2)]
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
            have hs : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
              Real.mul_self_sqrt (by positivity)
            calc Real.sqrt ((2 : ℝ) ^ n) * ‖ψ‖ * (Real.sqrt ((2 : ℝ) ^ n) * ‖φ‖)
                = (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n)) * ‖ψ‖ * ‖φ‖ := by ring
              _ = (2 : ℝ) ^ n * ‖ψ‖ * ‖φ‖ := by rw [hs]
    have hmeas_q : AEStronglyMeasurable (fun q : (Rn n × Rn n) × Rn n =>
        a q.1 * ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ⟪q.2, q.1.2⟫_ℝ) *
            ψ (q.1.1 + (1 / 2 : ℝ) • q.2) * star (φ (q.1.1 - (1 / 2 : ℝ) • q.2)))))
        (volume.prod volume) := by
      have he : Continuous (fun q : (Rn n × Rn n) × Rn n =>
          Complex.exp (-Complex.I * ⟪q.2, q.1.2⟫_ℝ)) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_snd.inner (continuous_snd.comp continuous_fst))))
      have hm_plus : QuasiMeasurePreserving
          (fun q : (Rn n × Rn n) × Rn n => q.1.1 + (1 / 2 : ℝ) • q.2)
          (volume.prod volume) volume := by
        have hmq : Measurable (fun q : (Rn n × Rn n) × Rn n => q.1.1 + (1 / 2 : ℝ) • q.2) :=
          (measurable_fst.comp measurable_fst).add (measurable_snd.const_smul (1 / 2 : ℝ))
        refine ⟨hmq.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
        rw [Measure.map_apply hmq hs]
        have hm : MeasurableSet
            ((fun q : (Rn n × Rn n) × Rn n => q.1.1 + (1 / 2 : ℝ) • q.2) ⁻¹' s) :=
          hs.preimage hmq
        rw [← lintegral_indicator_one hm]
        have hprod := MeasureTheory.lintegral_prod
          (μ := (volume : Measure (Rn n × Rn n))) (ν := (volume : Measure (Rn n)))
          (Set.indicator ((fun q : (Rn n × Rn n) × Rn n => q.1.1 + (1 / 2 : ℝ) • q.2) ⁻¹' s) 1)
          (measurable_const.indicator hm).aemeasurable
        rw [hprod]
        have hzero : ∀ z : Rn n × Rn n, ∫⁻ y : Rn n,
            Set.indicator ((fun q : (Rn n × Rn n) × Rn n =>
              q.1.1 + (1 / 2 : ℝ) • q.2) ⁻¹' s) 1 (z, y) = 0 := fun z => by
          have : (fun y : Rn n => Set.indicator ((fun q : (Rn n × Rn n) × Rn n =>
              q.1.1 + (1 / 2 : ℝ) • q.2) ⁻¹' s) (1 : ((Rn n × Rn n) × Rn n) → ℝ≥0∞) (z, y)) =
              fun y => Set.indicator s (1 : Rn n → ℝ≥0∞) (z.1 + (1 / 2 : ℝ) • y) := by
            ext y; by_cases hy : z.1 + (1 / 2 : ℝ) • y ∈ s
            · rw [Set.indicator_of_mem (by exact hy), Set.indicator_of_mem hy]; rfl
            · rw [Set.indicator_of_notMem (by exact hy), Set.indicator_of_notMem hy]
          rw [this]
          have hmap : Measure.map (fun y : Rn n => (1 / 2 : ℝ) • y) volume =
              ENNReal.ofReal |(((1 / 2 : ℝ) ^ Module.finrank ℝ (Rn n))⁻¹)| • volume :=
            Measure.map_addHaar_smul volume (by norm_num)
          have h1 : ∫⁻ y : Rn n, Set.indicator s (1 : Rn n → ℝ≥0∞) (z.1 + (1 / 2 : ℝ) • y) =
              ∫⁻ w : Rn n, Set.indicator s (1 : Rn n → ℝ≥0∞) (z.1 + w)
                ∂(Measure.map (fun y : Rn n => (1 / 2 : ℝ) • y) volume) :=
            (lintegral_map ((measurable_const.indicator hs).comp (measurable_const_add z.1))
              (measurable_const_smul (1 / 2 : ℝ))).symm
          rw [h1, hmap, lintegral_smul_measure,
            lintegral_add_left_eq_self (μ := (volume : Measure (Rn n)))
              (Set.indicator s (1 : Rn n → ℝ≥0∞)) z.1,
            lintegral_indicator_one hs, h0, smul_zero]
        simp_rw [hzero]; simp
      have hm_minus : QuasiMeasurePreserving
          (fun q : (Rn n × Rn n) × Rn n => q.1.1 - (1 / 2 : ℝ) • q.2)
          (volume.prod volume) volume := by
        have hmq : Measurable (fun q : (Rn n × Rn n) × Rn n => q.1.1 - (1 / 2 : ℝ) • q.2) :=
          (measurable_fst.comp measurable_fst).sub (measurable_snd.const_smul (1 / 2 : ℝ))
        refine ⟨hmq.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
        rw [Measure.map_apply hmq hs]
        have hm : MeasurableSet
            ((fun q : (Rn n × Rn n) × Rn n => q.1.1 - (1 / 2 : ℝ) • q.2) ⁻¹' s) :=
          hs.preimage hmq
        rw [← lintegral_indicator_one hm]
        have hprod := MeasureTheory.lintegral_prod
          (μ := (volume : Measure (Rn n × Rn n))) (ν := (volume : Measure (Rn n)))
          (Set.indicator ((fun q : (Rn n × Rn n) × Rn n => q.1.1 - (1 / 2 : ℝ) • q.2) ⁻¹' s) 1)
          (measurable_const.indicator hm).aemeasurable
        rw [hprod]
        have hzero : ∀ z : Rn n × Rn n, ∫⁻ y : Rn n,
            Set.indicator ((fun q : (Rn n × Rn n) × Rn n =>
              q.1.1 - (1 / 2 : ℝ) • q.2) ⁻¹' s) 1 (z, y) = 0 := fun z => by
          have : (fun y : Rn n => Set.indicator ((fun q : (Rn n × Rn n) × Rn n =>
              q.1.1 - (1 / 2 : ℝ) • q.2) ⁻¹' s) (1 : ((Rn n × Rn n) × Rn n) → ℝ≥0∞) (z, y)) =
              fun y => Set.indicator s (1 : Rn n → ℝ≥0∞) (z.1 - (1 / 2 : ℝ) • y) := by
            ext y; by_cases hy : z.1 - (1 / 2 : ℝ) • y ∈ s
            · rw [Set.indicator_of_mem (by exact hy), Set.indicator_of_mem hy]; rfl
            · rw [Set.indicator_of_notMem (by exact hy), Set.indicator_of_notMem hy]
          rw [this]
          have hmap : Measure.map (fun y : Rn n => (1 / 2 : ℝ) • y) volume =
              ENNReal.ofReal |(((1 / 2 : ℝ) ^ Module.finrank ℝ (Rn n))⁻¹)| • volume :=
            Measure.map_addHaar_smul volume (by norm_num)
          have h1 : ∫⁻ y : Rn n, Set.indicator s (1 : Rn n → ℝ≥0∞) (z.1 - (1 / 2 : ℝ) • y) =
              ∫⁻ w : Rn n, Set.indicator s (1 : Rn n → ℝ≥0∞) (z.1 - w)
                ∂(Measure.map (fun y : Rn n => (1 / 2 : ℝ) • y) volume) :=
            (lintegral_map ((measurable_const.indicator hs).comp (measurable_const_sub z.1))
              (measurable_const_smul (1 / 2 : ℝ))).symm
          rw [h1, hmap, lintegral_smul_measure,
            lintegral_sub_left_eq_self (μ := (volume : Measure (Rn n)))
              (Set.indicator s (1 : Rn n → ℝ≥0∞)) z.1,
            lintegral_indicator_one hs, h0, smul_zero]
        simp_rw [hzero]; simp
      exact (ha.aestronglyMeasurable.comp_fst).mul
        ((he.aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving hm_plus) |>.mul
          (continuous_star.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving hm_minus))).const_mul _)
    refine (integrable_prod_iff hmeas_q).mpr ⟨Eventually.of_forall fun z => ?_, ?_⟩
    · have hp := memLp_wignerPlus ψ z.1
      have hm := memLp_wignerMinus φ z.1
      have hi : Integrable (fun y => ‖ψ (z.1 + (1 / 2 : ℝ) • y) *
          star (φ (z.1 - (1 / 2 : ℝ) • y))‖) volume := by
        simpa [norm_mul, norm_star] using (hp.norm.integrable_mul hm.norm).norm
      have he : Continuous (fun y : Rn n => Complex.exp (-Complex.I * ⟪y, z.2⟫_ℝ)) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
      have hm_y : AEStronglyMeasurable (fun y =>
          a z * ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ⟪y, z.2⟫_ℝ) *
              ψ (z.1 + (1 / 2 : ℝ) • y) * star (φ (z.1 - (1 / 2 : ℝ) • y))))) volume :=
        (((he.aestronglyMeasurable.mul hp.aestronglyMeasurable).mul
          (continuous_star.comp_aestronglyMeasurable hm.aestronglyMeasurable)).const_mul _)
          |>.const_mul _
      exact (hi.const_mul (‖a z‖ * (2 * Real.pi)⁻¹ ^ n)).mono' hm_y
        (Eventually.of_forall fun y => by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hnorm_e : ‖Complex.exp (-Complex.I * ⟪y, z.2⟫_ℝ)‖ = 1 := by
            rw [show -Complex.I * (⟪y, z.2⟫_ℝ : ℂ) = ((-⟪y, z.2⟫_ℝ : ℝ) : ℂ) * Complex.I
              by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
          rw [hnorm_e, one_mul, norm_mul, norm_star]; ring_nf; exact le_rfl)
    · refine ((ha.norm.const_mul ((2 * Real.pi)⁻¹ ^ n * ((2 : ℝ) ^ n * ‖ψ‖ * ‖φ‖)))).mono'
        hmeas_q.norm.integral_prod_right' (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ y, ‖a z * ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ⟪y, z.2⟫_ℝ) *
              ψ (z.1 + (1 / 2 : ℝ) • y) * star (φ (z.1 - (1 / 2 : ℝ) • y))))‖
          = (2 * Real.pi)⁻¹ ^ n * ‖a z‖ *
              ∫ y, ‖ψ (z.1 + (1 / 2 : ℝ) • y) * star (φ (z.1 - (1 / 2 : ℝ) • y))‖ := by
            rw [← integral_const_mul]; congr 1 with y
            rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            have hnorm_e : ‖Complex.exp (-Complex.I * ⟪y, z.2⟫_ℝ)‖ = 1 := by
              rw [show -Complex.I * (⟪y, z.2⟫_ℝ : ℂ) = ((-⟪y, z.2⟫_ℝ : ℝ) : ℂ) * Complex.I
                by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
            rw [hnorm_e, one_mul, norm_mul, norm_star]; ring
        _ ≤ (2 * Real.pi)⁻¹ ^ n * ‖a z‖ * ((2 : ℝ) ^ n * ‖ψ‖ * ‖φ‖) :=
            mul_le_mul_of_nonneg_left (hψ_bd z.1) (by positivity)
        _ = (2 * Real.pi)⁻¹ ^ n * ((2 : ℝ) ^ n * ‖ψ‖ * ‖φ‖) * ‖a z‖ := by ring
  calc ∫ z : Rn n × Rn n, a z * wignerTransform ψ φ z
      = ∫ z : Rn n × Rn n, ∫ y : Rn n,
          a z * ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ⟪y, z.2⟫_ℝ) *
              ψ (z.1 + (1 / 2 : ℝ) • y) * star (φ (z.1 - (1 / 2 : ℝ) • y)))) := by
        congr 1 with z; unfold wignerTransform
        rw [finrank_euclideanSpace_fin, ← integral_const_mul, ← integral_const_mul]
    _ = ∫ u : Rn n, ∫ ξ : Rn n, ∫ y : Rn n,
          a (u, ξ) * ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ⟪y, ξ⟫_ℝ) *
              ψ (u + (1 / 2 : ℝ) • y) * star (φ (u - (1 / 2 : ℝ) • y)))) :=
        MeasureTheory.integral_prod _ hjoint_int.integral_prod_left
    _ = ∫ u : Rn n, ∫ y : Rn n, ∫ ξ : Rn n,
          a (u, ξ) * ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ⟪y, ξ⟫_ℝ) *
              ψ (u + (1 / 2 : ℝ) • y) * star (φ (u - (1 / 2 : ℝ) • y)))) := by
        have hassoc : Integrable (fun q : Rn n × (Rn n × Rn n) =>
            a (q.1, q.2.1) * ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * ⟪q.2.2, q.2.1⟫_ℝ) *
                ψ (q.1 + (1 / 2 : ℝ) • q.2.2) * star (φ (q.1 - (1 / 2 : ℝ) • q.2.2)))))
            (volume.prod (volume.prod volume)) :=
          ((MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Rn n)) volume volume).symm
            |>.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr
            hjoint_int
        refine integral_congr_ae ?_
        filter_upwards [hassoc.prod_right_ae] with u hu
        exact integral_integral_swap hu
    _ = ∫ u : Rn n, ∫ v : Rn n,
          star (φ (u + (1 / 2 : ℝ) • v)) *
            weylKernel1 n a (u + (1 / 2 : ℝ) • v, u - (1 / 2 : ℝ) • v) *
            ψ (u - (1 / 2 : ℝ) • v) := by
        congr 1 with u
        rw [← integral_neg_eq_self (μ := (volume : Measure (Rn n)))
          (fun v => star (φ (u + (1 / 2 : ℝ) • v)) *
            weylKernel1 n a (u + (1 / 2 : ℝ) • v, u - (1 / 2 : ℝ) • v) *
            ψ (u - (1 / 2 : ℝ) • v))]
        congr 1 with y
        unfold weylKernel1 physFourierInvFun
        rw [finrank_euclideanSpace_fin,
          show u + (1 / 2 : ℝ) • (-y) = u - (1 / 2 : ℝ) • y by
            ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
              PiLp.neg_apply, smul_eq_mul]; ring,
          show u - (1 / 2 : ℝ) • (-y) = u + (1 / 2 : ℝ) • y by
            ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
              PiLp.neg_apply, smul_eq_mul]; ring,
          show (1 / 2 : ℝ) • (u - (1 / 2 : ℝ) • y + (u + (1 / 2 : ℝ) • y)) = u by
            ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
          show u - (1 / 2 : ℝ) • y - (u + (1 / 2 : ℝ) • y) = -y by
            ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
              PiLp.neg_apply, smul_eq_mul]; ring]
        have hcp : (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, hpow_sq]
        have hR : star (φ (u - (1 / 2 : ℝ) • y)) *
              ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
                ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
                  ∫ ξ : Rn n, Complex.exp (Complex.I * ⟪-y, ξ⟫_ℝ) * a (u, ξ))) *
              ψ (u + (1 / 2 : ℝ) • y) =
            ∫ ξ : Rn n, a (u, ξ) * ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * ⟪y, ξ⟫_ℝ) *
                ψ (u + (1 / 2 : ℝ) • y) * star (φ (u - (1 / 2 : ℝ) • y)))) := by
          rw [← mul_assoc (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ), hcp,
            show star (φ (u - (1 / 2 : ℝ) • y)) *
                ((((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
                  ∫ ξ : Rn n, Complex.exp (Complex.I * ⟪-y, ξ⟫_ℝ) * a (u, ξ)) *
                ψ (u + (1 / 2 : ℝ) • y) =
              (star (φ (u - (1 / 2 : ℝ) • y)) * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
                ψ (u + (1 / 2 : ℝ) • y)) *
                ∫ ξ : Rn n, Complex.exp (Complex.I * ⟪-y, ξ⟫_ℝ) * a (u, ξ) by ring,
            ← integral_const_mul]
          congr 1 with ξ
          rw [inner_neg_left, Complex.ofReal_neg]; ring_nf
        exact hR.symm
    _ = ∫ uv : Rn n × Rn n, star (φ (e uv).1) * weylKernel1 n a (e uv) * ψ (e uv).2 := by
        have hint_rhs : Integrable (fun uv : Rn n × Rn n =>
            star (φ (e uv).1) * weylKernel1 n a (e uv) * ψ (e uv).2) volume := by
          refine (hmp.integrable_comp_emb (g := fun p => star (φ p.1) * weylKernel1 n a p * ψ p.2)
            e.measurableEmbedding).mpr ?_
          have hφψ : MemLp (fun p : Rn n × Rn n => star (φ p.1) * ψ p.2) 2 volume := by
            have hm : AEStronglyMeasurable (fun p : Rn n × Rn n => star (φ p.1) * ψ p.2) volume :=
              ((continuous_star.comp_aestronglyMeasurable
                (Lp.aestronglyMeasurable φ)).comp_fst).mul ((Lp.aestronglyMeasurable ψ).comp_snd)
            refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
            have hsq : (fun p : Rn n × Rn n => ‖star (φ p.1) * ψ p.2‖ ^ 2) =
                fun p => ‖φ p.1‖ ^ 2 * ‖ψ p.2‖ ^ 2 := by
              ext p; rw [norm_mul, norm_star, mul_pow]
            rw [hsq]
            exact (memLp_two_integrable_norm_sq (Lp.memLp φ)).mul_prod
              (memLp_two_integrable_norm_sq (Lp.memLp ψ))
          exact (hK.integrable_mul hφψ).congr (Eventually.of_forall fun p => by
            change weylKernel1 n a p * (star (φ p.1) * ψ p.2) = _; ring)
        exact (MeasureTheory.integral_prod (μ := (volume : Measure (Rn n)))
          (ν := (volume : Measure (Rn n)))
          (fun uv => star (φ (e uv).1) * weylKernel1 n a (e uv) * ψ (e uv).2) hint_rhs).symm

/-- Exact Hilbert–Schmidt Weyl isometry at `ℏ = 1`:
`Op_1^w(a) ∈ 𝔖₂` and `‖Op_1^w(a)‖₂² = (2π)^{-n} ∫ ‖a(z)‖² dz` for `a ∈ L¹ ∩ L²`. -/
theorem weylOp1_isHilbertSchmidt_and_hsNorm_sq (n : ℕ) {a : Rn n × Rn n → ℂ}
    (ha : Integrable a volume) (ha2 : MemLp a 2 volume) :
    IsHilbertSchmidt (weylOp1 n a ha) ∧
      hsNorm (weylOp1 n a ha) ^ 2 = (2 * Real.pi)⁻¹ ^ n * ∫ z, ‖a z‖ ^ 2 := by
  have hK := weylKernel1_memLp_and_norm_sq n ha ha2
  rw [weylOp1_eq_intOp n ha ha2]
  have hI := intOp_isHilbertSchmidt_and_hsNorm_sq n hK.1
  exact ⟨hI.1, hI.2.trans hK.2⟩

/-- Exact semiclassical Hilbert–Schmidt Weyl isometry:
`Op_ℏ^w(a) ∈ 𝔖₂` and `‖Op_ℏ^w(a)‖₂² = (2πℏ)^{-n} ∫ ‖a(z)‖² dz` for `a ∈ L¹ ∩ L²`. -/
theorem weylOpH_isHilbertSchmidt_and_hsNorm_sq (n : ℕ) (h : ℝ) (hh : 0 < h)
    {a : Rn n × Rn n → ℂ} (ha : Integrable a volume) (ha2 : MemLp a 2 volume) :
    IsHilbertSchmidt (weylOpH n h hh a ha) ∧
      hsNorm (weylOpH n h hh a ha) ^ 2 = (2 * Real.pi * h)⁻¹ ^ n * ∫ z, ‖a z‖ ^ 2 := by
  let U := semiclassicalScale n h hh
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have ha_sc : Integrable (fun z : Rn n × Rn n => a (Real.sqrt h • z)) volume :=
    ha.comp_smul hsh.ne'
  have ha2_sc : MemLp (fun z : Rn n × Rn n => a (Real.sqrt h • z)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (ha_sc.aestronglyMeasurable)).mpr ?_
    exact (memLp_two_integrable_norm_sq ha2).comp_smul hsh.ne'
  have h1 := weylOp1_isHilbertSchmidt_and_hsNorm_sq n ha_sc ha2_sc
  have heq : weylOpH n h hh a ha =
      U.toLinearIsometry.toContinuousLinearMap ∘L weylOp1 n (fun z => a (Real.sqrt h • z)) ha_sc ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap := rfl
  have hhs : IsHilbertSchmidt (weylOpH n h hh a ha) := by
    rw [heq]; exact (h1.1.comp_right _).comp_left _
  have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
  have hvol_sc : (Real.sqrt h ^ Module.finrank ℝ (Rn n × Rn n))⁻¹ = h⁻¹ ^ n := by
    rw [hfr, pow_mul, Real.sq_sqrt hh.le, inv_pow]
  have hint_sc_r : ∫ z, ‖a (Real.sqrt h • z)‖ ^ 2 = h⁻¹ ^ n * ∫ z, ‖a z‖ ^ 2 := by
    have := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n))
      (fun z => ‖a z‖ ^ 2) (Real.sqrt h) (hR := hsh.le)
    rwa [hvol_sc, smul_eq_mul] at this
  have hpow_comb : (2 * Real.pi)⁻¹ ^ n * h⁻¹ ^ n = (2 * Real.pi * h)⁻¹ ^ n := by
    rw [← mul_pow, ← mul_inv]
  have hnorm_sq : hsNorm (weylOpH n h hh a ha) ^ 2 =
      (2 * Real.pi * h)⁻¹ ^ n * ∫ z, ‖a z‖ ^ 2 := by
    let b := chosenBasis (L2 (Rn n))
    have ho : Orthonormal ℂ (fun i => U (b i)) := by
      refine ⟨fun i => by dsimp only; rw [U.norm_map, b.orthonormal.1 i],
        fun i j hij => by dsimp only; rw [U.inner_map_map, b.orthonormal.2 hij]⟩
    have horth : (Submodule.span ℂ (Set.range (fun i => U (b i))))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro ψ hψ
      have hz : ∀ i, ⟪b i, U.symm ψ⟫_ℂ = 0 := fun i => by
        rw [← U.inner_map_map, U.apply_symm_apply]
        exact hψ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hU0 : U.symm ψ = 0 := by
        have hp := (hilbertBasis_hasSum_norm_sq b (U.symm ψ)).tsum_eq
        simp_rw [hz, norm_zero, sq, mul_zero, tsum_zero] at hp
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (U.symm ψ)])
      have hψ' := congrArg U hU0
      simpa only [U.apply_symm_apply, map_zero] using hψ'
    let b' : HilbertBasis (basisIdx (L2 (Rn n))) ℂ (L2 (Rn n)) :=
      HilbertBasis.mkOfOrthogonalEqBot ho horth
    have hsq1 := hsNorm_sq_eq_tsum hhs b'
    rw [hsq1]
    have hterm : ∀ i, ‖weylOpH n h hh a ha (b' i)‖ ^ 2 =
        ‖weylOp1 n (fun z => a (Real.sqrt h • z)) ha_sc (b i)‖ ^ 2 := fun i => by
      have hb' : b' i = U (b i) := by simp [b']
      rw [hb', heq]
      change ‖U (weylOp1 n _ ha_sc (U.symm (U (b i))))‖ ^ 2 = _
      rw [U.symm_apply_apply, U.norm_map]
    rw [tsum_congr hterm, ← hsNorm_sq, h1.2, hint_sc_r, ← mul_assoc, hpow_comb]
  exact ⟨hhs, hnorm_sq⟩

/-! ### Lecture 12 Capstone: Schatten ideals and integral operators -/

/-- **Theorem (Schatten Ideals & Integral Operators, `thm:q2-schatten-integral`)**:
On `L²(ℝⁿ)`, (i) every `L²` kernel defines a Hilbert–Schmidt integral operator with exact isometry
`‖T_K‖₂² = ∫ ‖K‖²`, (ii) every `a ∈ C_b(ℝ^{2n}) ∩ L¹(ℝ^{2n})` gives a trace-class anti-Wick
operator `Op_ℏ^{AW}(a)` with `‖Op_ℏ^{AW}(a)‖₁ ≤ (2πℏ)^{-n} ∫ ‖a‖` and exact trace
`Tr(Op_ℏ^{AW}(a)) = (2πℏ)^{-n} ∫ a`, and (iii) the trace is cyclic on `B(ℋ) × 𝔖₁(ℋ)`. -/
theorem thm_schatten_integral (n : ℕ) (h : ℝ) (hh : 0 < h)
    {K : Rn n × Rn n → ℂ} (hK : MemLp K 2 volume)
    (a : Rn n × Rn n → ℂ) (ha_cont : Continuous a) {M : ℝ} (hM : 0 ≤ M)
    (ha_bd : ∀ z, ‖a z‖ ≤ M) (ha_int : Integrable a volume) :
    (IsHilbertSchmidt (intOp n K hK) ∧ hsNorm (intOp n K hK) ^ 2 = ∫ p, ‖K p‖ ^ 2) ∧
    (IsHilbertSchmidt (weylOpH n h hh a ha_int) ∧
      hsNorm (weylOpH n h hh a ha_int) ^ 2 = (2 * Real.pi * h)⁻¹ ^ n * ∫ z, ‖a z‖ ^ 2) ∧
    (IsTraceClass (antiWickH n h hh a ha_cont hM ha_bd) ∧
      traceNorm (antiWickH n h hh a ha_cont hM ha_bd) ≤ (2 * Real.pi * h)⁻¹ ^ n * ∫ z, ‖a z‖ ∧
      opTrace (antiWickH n h hh a ha_cont hM ha_bd) =
        (((2 * Real.pi * h)⁻¹ ^ n : ℝ) : ℂ) * ∫ z, a z) ∧
    (∀ S : L2 (Rn n) →L[ℂ] L2 (Rn n),
      opTrace (S ∘L antiWickH n h hh a ha_cont hM ha_bd) =
        opTrace (antiWickH n h hh a ha_cont hM ha_bd ∘L S)) :=
  have ha2 : MemLp a 2 volume :=
    (memLp_two_iff_integrable_sq_norm ha_cont.aestronglyMeasurable).mpr
      ((ha_int.norm.const_mul M).mono' (ha_cont.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right (ha_bd z) (norm_nonneg _)))
  let hI := intOp_isHilbertSchmidt_and_hsNorm_sq n hK
  let hW := weylOpH_isHilbertSchmidt_and_hsNorm_sq n h hh ha_int ha2
  let hA := antiWickH_traceClass_and_trace n h hh a ha_cont hM ha_bd ha_int
  ⟨hI, hW, hA, fun S => opTrace_comp_comm S hA.1⟩

end BotgeQuantum2Lean.SpectralAsymptotics
