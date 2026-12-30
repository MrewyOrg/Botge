/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Semiclassical.SharpGarding
public import BotgeQuantum2Lean.PhaseSpace.BargmannHusimi

/-!
# Semiclassical Defect Measures, Positivity, Diagonal Extraction, and Decoherence

Develops semiclassical (microlocal) defect measures on phase space `ℝⁿ × ℝⁿ` directly atop
`BotgeQuantum2Lean`'s Weyl quantization, anti-Wick quantization, and sharp Gårding inequality:

* `HasSemiclassicalLimit`: convergence `⟪ψ_k, Op_{ℏ_k}^w(a) ψ_k⟫ → L`.
* `IsSemiclassicalDefectMeasure`: finite Borel measure `μ` realizing all bounded-symbol limits.
* `semiclassical_limit_nonneg`, `semiclassical_limit_real`, `semiclassical_limit_norm_le_sup`:
  Sharp-Gårding positivity, reality, and sharp `L^∞` continuity `‖L‖ ≤ (sup ‖a‖) M²`.
* `exists_subseq_semiclassical_limit`: Cantor diagonalization yielding a strictly increasing
  subsequence extracting limits on any countable family of symbols.
* `semiclassicalCoherent`: unit-norm semiclassical coherent state centered at `z₀ ∈ ℝ²ⁿ`.
* `semiclassicalCoherent_defectMeasure_dirac`: exact Dirac defect measure `δ_{z₀}`.
* `semiclassicalCoherent_superposition_decoherence`: exact decoherence of two-point coherent
  superpositions `c₁ ψ_{ℏ, z₁} + c₂ ψ_{ℏ, z₂}` (`z₁ ≠ z₂`) to `|c₁|² δ_{z₁} + |c₂|² δ_{z₂}`.
* `thm_semiclassical_measures`: capstone theorem (`thm:q3-semiclassical-measures`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Semiclassical

namespace BotgeQuantum3Lean.Magnetic

local instance instIsAddHaarMeasurePhaseQ3 (n : ℕ) :
    (volume : Measure (Rn n × Rn n)).IsAddHaarMeasure := by
  change (Measure.prod (volume : Measure (Rn n)) (volume : Measure (Rn n))).IsAddHaarMeasure
  infer_instance

local instance instIsNegInvariantPhaseQ3 (n : ℕ) :
    (volume : Measure (Rn n × Rn n)).IsNegInvariant :=
  ⟨by
    change Measure.map (Prod.map Neg.neg Neg.neg) (Measure.prod volume volume) =
      Measure.prod (volume : Measure (Rn n)) (volume : Measure (Rn n))
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg,
      Measure.map_neg_eq_self]⟩

/-- Convergence of semiclassical Weyl expectations `⟪ψ_k, Op_{ℏ_k}^w(a) ψ_k⟫ → L`. -/
def HasSemiclassicalLimit (n : ℕ) (h : ℕ → ℝ) (hh : ∀ k, 0 < h k)
    (ψ : ℕ → L2 (Rn n)) (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n) a)
    (L : ℂ) : Prop :=
  Tendsto (fun k => ⟪ψ k, weylOpHBounded n (h k) (hh k) a ha (ψ k)⟫_ℂ) atTop (𝓝 L)

/-- A finite Borel measure `μ` on phase space `ℝⁿ × ℝⁿ` is a semiclassical defect measure for
`(ψ_k, ℏ_k)` if `⟪ψ_k, Op_{ℏ_k}^w(a) ψ_k⟫ → ∫ a dμ` for every bounded symbol `a ∈ C_b^{4n+2}`. -/
def IsSemiclassicalDefectMeasure (n : ℕ) (h : ℕ → ℝ) (hh : ∀ k, 0 < h k)
    (ψ : ℕ → L2 (Rn n)) (μ : Measure (Rn n × Rn n)) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n) a),
      HasSemiclassicalLimit n h hh ψ a ha (∫ z, a z ∂μ)

/-- Semiclassical coherent state centered at `z₀ ∈ ℝⁿ × ℝⁿ`:
`ψ_{ℏ, z₀} = U_ℏ W(z₀ / √ℏ) g₀`. -/
def semiclassicalCoherent (n : ℕ) (h : ℝ) (hh : 0 < h) (z₀ : Rn n × Rn n) : L2 (Rn n) :=
  semiclassicalScale n h hh (schrodingerOp ((Real.sqrt h)⁻¹ • z₀) (gaussGround (Rn n)))

/-- Every semiclassical coherent state is unit-normalized. -/
theorem semiclassicalCoherent_norm (n : ℕ) (h : ℝ) (hh : 0 < h) (z₀ : Rn n × Rn n) :
    ‖semiclassicalCoherent n h hh z₀‖ = 1 := by
  unfold semiclassicalCoherent
  rw [(semiclassicalScale n h hh).norm_map, schrodingerOp_norm, norm_gaussGround]

/-- Semiclassical limit of any real-valued symbol is real (`L.im = 0`). -/
theorem semiclassical_limit_real {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    {ψ : ℕ → L2 (Rn n)} {a : Rn n × Rn n → ℂ} (ha : IsBoundedSymbol n (cvOrder n) a)
    (hreal : ∀ z, (a z).im = 0) {L : ℂ} (hL : HasSemiclassicalLimit n h hh ψ a ha L) :
    L.im = 0 := by
  have hstar : star ∘ a = a := by
    ext z; exact Complex.ext (by simp) (by simp [hreal z])
  have hterm : ∀ k : ℕ, (⟪ψ k, weylOpHBounded n (h k) (hh k) a ha (ψ k)⟫_ℂ).im = 0 := fun k => by
    have hadj := weylOpHBounded_adjoint n (h k) (hh k) a ha
    have hself : (weylOpHBounded n (h k) (hh k) a ha).adjoint =
        weylOpHBounded n (h k) (hh k) a ha := by
      rw [hadj]; congr 1
    have hconj : starRingEnd ℂ ⟪ψ k, weylOpHBounded n (h k) (hh k) a ha (ψ k)⟫_ℂ =
        ⟪ψ k, weylOpHBounded n (h k) (hh k) a ha (ψ k)⟫_ℂ := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hself]
    exact Complex.conj_eq_iff_im.mp hconj
  have hlim : Tendsto (fun k => (⟪ψ k, weylOpHBounded n (h k) (hh k) a ha (ψ k)⟫_ℂ).im)
      atTop (𝓝 L.im) :=
    (Complex.continuous_im.continuousAt.tendsto).comp hL
  simp_rw [hterm] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Sharp-Gårding positivity** of semiclassical limits: if `ℏ_k → 0`, `‖ψ_k‖ ≤ M`, and `a` is
real nonnegative, then `0 ≤ L.re`. -/
theorem semiclassical_limit_nonneg {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    (hh0 : Tendsto h atTop (𝓝 0)) {ψ : ℕ → L2 (Rn n)} {M : ℝ} (hM : ∀ k, ‖ψ k‖ ≤ M)
    {a : Rn n × Rn n → ℂ} (ha : IsBoundedSymbol n (cvOrder n + 2) a)
    (hreal : ∀ z, (a z).im = 0) (hnn : ∀ z, 0 ≤ (a z).re) {L : ℂ}
    (hL : HasSemiclassicalLimit n h hh ψ a (ha.mono (Nat.le_add_right _ 2)) L) :
    0 ≤ L.re := by
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  have hlow : ∀ᶠ k in atTop,
      -(sharpGardingConst n * h k * symbolNorm (cvOrder n + 2) a) * M ^ 2 ≤
        (⟪ψ k, weylOpHBounded n (h k) (hh k) a (ha.mono (Nat.le_add_right _ 2)) (ψ k)⟫_ℂ).re := by
    filter_upwards [hh0.eventually (gt_mem_nhds zero_lt_one)] with k hk1
    have hsg := sharp_garding n (hh k) hk1.le a ha hreal hnn (ψ k)
    have hsq : ‖ψ k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM k) 2
    have hc_nn : 0 ≤ sharpGardingConst n * h k * symbolNorm (cvOrder n + 2) a :=
      mul_nonneg (mul_nonneg (sharpGardingConst_nonneg n) (hh k).le)
        (symbolNorm_nonneg _ _)
    nlinarith
  have hL_low : Tendsto (fun k =>
      -(sharpGardingConst n * h k * symbolNorm (cvOrder n + 2) a) * M ^ 2) atTop (𝓝 0) := by
    have := ((hh0.const_mul (sharpGardingConst n)).mul_const
      (symbolNorm (cvOrder n + 2) a)).neg.mul_const (M ^ 2)
    simpa using this
  have hL_re : Tendsto (fun k =>
      (⟪ψ k, weylOpHBounded n (h k) (hh k) a (ha.mono (Nat.le_add_right _ 2)) (ψ k)⟫_ℂ).re)
      atTop (𝓝 L.re) :=
    (Complex.continuous_re.continuousAt.tendsto).comp hL
  exact le_of_tendsto_of_tendsto hL_low hL_re hlow

/-- **Sharp `L^∞` continuity bound** of semiclassical limits via anti-Wick approximation:
if `ℏ_k → 0`, `‖ψ_k‖ ≤ M`, and `∀ z, ‖a z‖ ≤ A`, then `‖L‖ ≤ A * M²`. -/
theorem semiclassical_limit_norm_le_sup {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    (hh0 : Tendsto h atTop (𝓝 0)) {ψ : ℕ → L2 (Rn n)} {M : ℝ} (hM : ∀ k, ‖ψ k‖ ≤ M)
    {a : Rn n × Rn n → ℂ} (ha : IsBoundedSymbol n (cvOrder n + 2) a)
    {A : ℝ} (hA : 0 ≤ A) (ha_bd : ∀ z, ‖a z‖ ≤ A) {L : ℂ}
    (hL : HasSemiclassicalLimit n h hh ψ a (ha.mono (Nat.le_add_right _ 2)) L) :
    ‖L‖ ≤ A * M ^ 2 := by
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  have hbd : ∀ᶠ k in atTop,
      ‖⟪ψ k, weylOpHBounded n (h k) (hh k) a (ha.mono (Nat.le_add_right _ 2)) (ψ k)⟫_ℂ‖ ≤
        (A + sharpGardingConst n * h k * symbolNorm (cvOrder n + 2) a) * M ^ 2 := by
    filter_upwards [hh0.eventually (gt_mem_nhds zero_lt_one)] with k hk1
    set ha0 := ha.mono (Nat.le_add_right _ 2)
    set S := symbolOrderNorm 0 a
    have hS : 0 ≤ S := symbolOrderNorm_nonneg 0 a
    have hS_bd : ∀ z, ‖a z‖ ≤ S := fun z => by
      simpa [norm_iteratedFDeriv_zero] using
        norm_iteratedFDeriv_le_symbolOrderNorm ha (Nat.zero_le _) z
    have hdiff := norm_weylOpHBounded_sub_antiWickH_le n (hh k) hk1.le a ha
    have haw : ‖antiWickH n (h k) (hh k) a ha0.1.continuous hS hS_bd‖ ≤ A := by
      have heq : antiWickH n (h k) (hh k) a ha0.1.continuous hS hS_bd =
          antiWickH n (h k) (hh k) a ha0.1.continuous hA ha_bd := by
        ext φ : 1
        refine ext_inner_left ℂ fun χ => ?_
        unfold antiWickH
        have hc_s : Continuous (fun z => a (Real.sqrt (h k) • z)) :=
          ha0.1.continuous.comp (continuous_const_smul _)
        change ⟪χ, semiclassicalScale n (h k) (hh k)
          (antiWick1 n (fun z => a (Real.sqrt (h k) • z)) hc_s hS (fun _ => hS_bd _)
            ((semiclassicalScale n (h k) (hh k)).symm φ))⟫_ℂ =
          ⟪χ, semiclassicalScale n (h k) (hh k)
            (antiWick1 n (fun z => a (Real.sqrt (h k) • z)) hc_s hA (fun _ => ha_bd _)
              ((semiclassicalScale n (h k) (hh k)).symm φ))⟫_ℂ
        rw [← (semiclassicalScale n (h k) (hh k)).symm.inner_map_map χ,
          (semiclassicalScale n (h k) (hh k)).symm_apply_apply,
          ← (semiclassicalScale n (h k) (hh k)).symm.inner_map_map χ,
          (semiclassicalScale n (h k) (hh k)).symm_apply_apply,
          inner_antiWick1, inner_antiWick1]
      rw [heq]; exact antiWickH_norm_le n (h k) (hh k) a ha0.1.continuous hA ha_bd
    have hop : ‖weylOpHBounded n (h k) (hh k) a ha0‖ ≤
        A + sharpGardingConst n * h k * symbolNorm (cvOrder n + 2) a := by
      have htri := norm_add_le (antiWickH n (h k) (hh k) a ha0.1.continuous hS hS_bd)
        (weylOpHBounded n (h k) (hh k) a ha0 -
          antiWickH n (h k) (hh k) a ha0.1.continuous hS hS_bd)
      rw [add_sub_cancel] at htri
      exact htri.trans (add_le_add haw hdiff)
    have hsq : ‖ψ k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM k) 2
    calc ‖⟪ψ k, weylOpHBounded n (h k) (hh k) a ha0 (ψ k)⟫_ℂ‖
        ≤ ‖ψ k‖ * ‖weylOpHBounded n (h k) (hh k) a ha0 (ψ k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ k‖ * (‖weylOpHBounded n (h k) (hh k) a ha0‖ * ‖ψ k‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖weylOpHBounded n (h k) (hh k) a ha0‖ * ‖ψ k‖ ^ 2 := by ring
      _ ≤ (A + sharpGardingConst n * h k * symbolNorm (cvOrder n + 2) a) * M ^ 2 :=
          mul_le_mul hop hsq (sq_nonneg _)
            (add_nonneg hA (mul_nonneg (mul_nonneg (sharpGardingConst_nonneg n) (hh k).le)
              (symbolNorm_nonneg _ _)))
  have hL_hi : Tendsto (fun k =>
      (A + sharpGardingConst n * h k * symbolNorm (cvOrder n + 2) a) * M ^ 2)
      atTop (𝓝 (A * M ^ 2)) := by
    have := ((tendsto_const_nhds (x := A)).add ((hh0.const_mul (sharpGardingConst n)).mul_const
      (symbolNorm (cvOrder n + 2) a))).mul_const (M ^ 2)
    simpa using this
  exact le_of_tendsto_of_tendsto hL.norm hL_hi hbd

/-- Mass limit on the constant symbol `1`. -/
theorem semiclassical_limit_one {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    {ψ : ℕ → L2 (Rn n)} {c : ℝ} (hc : Tendsto (fun k => ‖ψ k‖) atTop (𝓝 c)) :
    HasSemiclassicalLimit n h hh ψ (fun _ => 1) (IsBoundedSymbol.const n (cvOrder n) 1)
      ((c ^ 2 : ℝ) : ℂ) := by
  unfold HasSemiclassicalLimit
  have heq : (fun k => ⟪ψ k, weylOpHBounded n (h k) (hh k) (fun _ => 1)
      (IsBoundedSymbol.const n (cvOrder n) 1) (ψ k)⟫_ℂ) =
      fun k => ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
    ext k
    rw [weylOpHBounded_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [heq]
  exact (Complex.continuous_ofReal.continuousAt.tendsto).comp (hc.pow 2)

/-- **Cantor diagonal extraction** of semiclassical limits on any countable family of symbols
`a : ℕ → Rn n × Rn n → ℂ`. -/
theorem exists_subseq_semiclassical_limit {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    (hh0 : Tendsto h atTop (𝓝 0)) {ψ : ℕ → L2 (Rn n)} {M : ℝ} (hM : ∀ k, ‖ψ k‖ ≤ M)
    (a : ℕ → Rn n × Rn n → ℂ) (ha : ∀ m, IsBoundedSymbol n (cvOrder n + 2) (a m)) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℂ), StrictMono φ ∧
      ∀ m : ℕ,
        HasSemiclassicalLimit n (h ∘ φ) (fun k => hh (φ k)) (ψ ∘ φ) (a m)
          ((ha m).mono (Nat.le_add_right _ 2)) (L m) ∧
        ‖L m‖ ≤ symbolOrderNorm 0 (a m) * M ^ 2 ∧
        ((∀ z, (a m z).im = 0) → (∀ z, 0 ≤ (a m z).re) → 0 ≤ (L m).re) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  have hseq_bd : ∀ (m : ℕ), ∃ B : ℝ, ∀ᶠ k in atTop,
      ‖⟪ψ k, weylOpHBounded n (h k) (hh k) (a m)
        ((ha m).mono (Nat.le_add_right _ 2)) (ψ k)⟫_ℂ‖ ≤ B := fun m => by
    refine ⟨cvConst n * symbolNorm (cvOrder n) (a m) * M ^ 2, ?_⟩
    filter_upwards [hh0.eventually (gt_mem_nhds zero_lt_one)] with k hk1
    have hop := norm_weylOpHBounded_le_uniform n (hh k) hk1.le (a m)
      ((ha m).mono (Nat.le_add_right _ 2))
    have hsq : ‖ψ k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM k) 2
    calc ‖⟪ψ k, weylOpHBounded n (h k) (hh k) (a m)
            ((ha m).mono (Nat.le_add_right _ 2)) (ψ k)⟫_ℂ‖
        ≤ ‖ψ k‖ * ‖weylOpHBounded n (h k) (hh k) (a m)
            ((ha m).mono (Nat.le_add_right _ 2)) (ψ k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ k‖ * (‖weylOpHBounded n (h k) (hh k) (a m)
            ((ha m).mono (Nat.le_add_right _ 2))‖ * ‖ψ k‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖weylOpHBounded n (h k) (hh k) (a m)
            ((ha m).mono (Nat.le_add_right _ 2))‖ * ‖ψ k‖ ^ 2 := by ring
      _ ≤ cvConst n * symbolNorm (cvOrder n) (a m) * M ^ 2 :=
          mul_le_mul hop hsq (sq_nonneg _) (mul_nonneg (cvConst_nonneg n) (symbolNorm_nonneg _ _))
  -- Build nested strictly increasing subsequences `σ : ℕ → ℕ → ℕ` by recursion.
  have hstep : ∀ (m : ℕ) (τ : ℕ → ℕ), StrictMono τ →
      ∃ (ρ : ℕ → ℕ) (l : ℂ), StrictMono ρ ∧
        Tendsto (fun k => ⟪ψ (τ (ρ k)),
          weylOpHBounded n (h (τ (ρ k))) (hh (τ (ρ k))) (a m)
            ((ha m).mono (Nat.le_add_right _ 2)) (ψ (τ (ρ k)))⟫_ℂ) atTop (𝓝 l) := by
    intro m τ hτ
    obtain ⟨B, hB⟩ := hseq_bd m
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hB
    have hmem : ∀ k : ℕ, ⟪ψ (τ (k + K)),
        weylOpHBounded n (h (τ (k + K))) (hh (τ (k + K))) (a m)
          ((ha m).mono (Nat.le_add_right _ 2)) (ψ (τ (k + K)))⟫_ℂ ∈
        Metric.closedBall (0 : ℂ) B := fun k => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hK (τ (k + K)) ((Nat.le_add_left K k).trans (hτ.id_le (k + K)))
    obtain ⟨l, _, ρ₀, hρ₀, hl⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq hmem
    refine ⟨fun k => ρ₀ k + K, l, fun i j hij => Nat.add_lt_add_right (hρ₀ hij) K, hl⟩
  let recState : ℕ → {p : (ℕ → ℕ) × ℂ // StrictMono p.1} := fun m =>
    Nat.rec
      ⟨(Classical.choose (hstep 0 id strictMono_id),
        Classical.choose (Classical.choose_spec (hstep 0 id strictMono_id))),
        (Classical.choose_spec (Classical.choose_spec (hstep 0 id strictMono_id))).1⟩
      (fun k prev =>
        let spec := hstep (k + 1) prev.val.1 prev.property
        let ρ := Classical.choose spec
        let l := Classical.choose (Classical.choose_spec spec)
        ⟨(prev.val.1 ∘ ρ, l),
          prev.property.comp (Classical.choose_spec (Classical.choose_spec spec)).1⟩) m
  let σ : ℕ → ℕ → ℕ := fun m => (recState m).val.1
  let L : ℕ → ℂ := fun m => (recState m).val.2
  have hσ_mono : ∀ m, StrictMono (σ m) := fun m => (recState m).property
  have hσ_lim : ∀ m, Tendsto (fun k => ⟪ψ (σ m k),
      weylOpHBounded n (h (σ m k)) (hh (σ m k)) (a m)
        ((ha m).mono (Nat.le_add_right _ 2)) (ψ (σ m k))⟫_ℂ) atTop (𝓝 (L m)) := fun m => by
    cases m with
    | zero => exact (Classical.choose_spec (Classical.choose_spec (hstep 0 id strictMono_id))).2
    | succ k =>
      exact (Classical.choose_spec
        (Classical.choose_spec (hstep (k + 1) (recState k).val.1 (recState k).property))).2
  have hsub_range : ∀ m k, ∃ j ≥ k, σ (m + 1) k = σ m j := fun m k => by
    let spec := hstep (m + 1) (recState m).val.1 (recState m).property
    let ρ := Classical.choose spec
    have hρ : StrictMono ρ := (Classical.choose_spec (Classical.choose_spec spec)).1
    exact ⟨ρ k, hρ.id_le k, rfl⟩
  let φ : ℕ → ℕ := fun k => σ k k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨j, hj, heq⟩ := hsub_range k (k + 1)
    change σ k k < σ (k + 1) (k + 1)
    rw [heq]
    exact hσ_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) hj)
  have hsub_le : ∀ m d, ∃ j ≥ m + d, σ (m + d) (m + d) = σ m j := fun m d => by
    induction d with
    | zero => exact ⟨m, le_rfl, rfl⟩
    | succ d ih =>
      obtain ⟨j₁, hj₁, heq₁⟩ := hsub_range (m + d) (m + d + 1)
      have hsub_mono : ∀ (a b : ℕ), a ≤ b → ∀ i, ∃ j ≥ i, σ b i = σ a j := fun a b hab => by
        induction hab with
        | refl => intro i; exact ⟨i, le_rfl, rfl⟩
        | step _ ihs =>
          intro i
          obtain ⟨j', hj', heq'⟩ := hsub_range _ i
          obtain ⟨j'', hj'', heq''⟩ := ihs j'
          exact ⟨j'', hj'.trans hj'', heq'.trans heq''⟩
      obtain ⟨j₂, hj₂, heq₂⟩ := hsub_mono m (m + d + 1) (by omega) (m + d + 1)
      exact ⟨j₂, by omega, heq₂⟩
  refine ⟨φ, L, hφ_mono, fun m => ?_⟩
  have hlim_m : HasSemiclassicalLimit n (h ∘ φ) (fun k => hh (φ k)) (ψ ∘ φ) (a m)
      ((ha m).mono (Nat.le_add_right _ 2)) (L m) := by
    rw [HasSemiclassicalLimit, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hσ_lim m) ε hε
    refine ⟨max m N, fun k hk => ?_⟩
    have hkm : m ≤ k := (le_max_left m N).trans hk
    obtain ⟨j, hj, heq⟩ := hsub_le m (k - m)
    have hadd : m + (k - m) = k := Nat.add_sub_of_le hkm
    rw [hadd] at hj heq
    have hφk : φ k = σ m j := heq
    have hjN : N ≤ j := (le_max_right m N).trans (hk.trans hj)
    simpa [Function.comp_apply, hφk] using hN j hjN
  have hA_bd : ∀ z, ‖a m z‖ ≤ symbolOrderNorm 0 (a m) := fun z => by
    simpa [norm_iteratedFDeriv_zero] using
      norm_iteratedFDeriv_le_symbolOrderNorm (ha m) (Nat.zero_le _) z
  refine ⟨hlim_m, ?_, ?_⟩
  · exact semiclassical_limit_norm_le_sup (hh0.comp hφ_mono.tendsto_atTop)
      (fun k => hM (φ k)) (ha m) (symbolOrderNorm_nonneg 0 (a m)) hA_bd hlim_m
  · intro hr hn
    exact semiclassical_limit_nonneg (hh0.comp hφ_mono.tendsto_atTop)
      (fun k => hM (φ k)) (ha m) hr hn hlim_m

/-- Exact Gaussian smoothing expectation of a Weyl operator on a semiclassical coherent state:
`⟪ψ_{ℏ, z₀}, Op_ℏ^w(a) ψ_{ℏ, z₀}⟫ = (gaussSmooth n ℏ a)(z₀)`. -/
theorem inner_weylOpHBounded_semiclassicalCoherent (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n) a) (z₀ : Rn n × Rn n) :
    ⟪semiclassicalCoherent n h hh z₀,
      weylOpHBounded n h hh a ha (semiclassicalCoherent n h hh z₀)⟫_ℂ =
      gaussSmooth n h a z₀ := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  set b : Rn n × Rn n := (Real.sqrt h)⁻¹ • z₀
  unfold semiclassicalCoherent weylOpHBounded
  change ⟪semiclassicalScale n h hh (schrodingerOp b (gaussGround (Rn n))),
    semiclassicalScale n h hh (weylOp1Bounded n (fun z => a (Real.sqrt h • z)) (ha.scale _)
      ((semiclassicalScale n h hh).symm
        (semiclassicalScale n h hh (schrodingerOp b (gaussGround (Rn n))))))⟫_ℂ = _
  rw [(semiclassicalScale n h hh).inner_map_map,
    (semiclassicalScale n h hh).symm_apply_apply,
    inner_weylOp1Bounded_coherent]
  have hw_eq : ∀ z : Rn n × Rn n,
      wignerTransform (schrodingerOp b (gaussGround (Rn n)))
        (schrodingerOp b (gaussGround (Rn n))) z = gaussSmoothKernel n 1 (b - z) := fun z => by
    rw [wignerTransform_coherent]
    unfold gaussSmoothKernel
    simp only [sympForm_self, sub_self, sympForm_zero_right, mul_one,
      ← two_smul ℝ b.1, ← two_smul ℝ b.2, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, div_one, Prod.fst_sub, Prod.snd_sub]
    rw [norm_sub_rev z.1 b.1, norm_sub_rev z.2 b.2, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_add]
    simp
  simp_rw [hw_eq]
  have heq1 : (∫ z : Rn n × Rn n, a (Real.sqrt h • z) * gaussSmoothKernel n 1 (b - z)) =
      ∫ w : Rn n × Rn n, a (Real.sqrt h • (b - w)) * gaussSmoothKernel n 1 w := by
    have := MeasureTheory.integral_sub_left_eq_self
      (fun z : Rn n × Rn n => a (Real.sqrt h • z) * gaussSmoothKernel n 1 (b - z)) volume b
    simpa [sub_sub_cancel] using this.symm
  rw [heq1]
  have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n))
    (fun u : Rn n × Rn n => gaussSmoothKernel n h u * a (z₀ - u)) (Real.sqrt h) (hR := hsh.le)
  have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
  rw [hfr, pow_mul, Real.sq_sqrt hh.le, Complex.real_smul, ← inv_pow] at hsc
  unfold gaussSmooth
  have heq2 : ∀ w : Rn n × Rn n,
      a (Real.sqrt h • (b - w)) * gaussSmoothKernel n 1 w =
        ((h ^ n : ℝ) : ℂ) *
          (gaussSmoothKernel n h (Real.sqrt h • w) * a (z₀ - Real.sqrt h • w)) := fun w => by
    have harg : Real.sqrt h • (b - w) = z₀ - Real.sqrt h • w := by
      dsimp only [b]; rw [smul_sub, smul_inv_smul₀ hsh.ne']
    rw [harg, mul_comm]
    rw [show ((h ^ n : ℝ) : ℂ) *
        (gaussSmoothKernel n h (Real.sqrt h • w) * a (z₀ - Real.sqrt h • w)) =
      (((h ^ n : ℝ) : ℂ) * gaussSmoothKernel n h (Real.sqrt h • w)) *
        a (z₀ - Real.sqrt h • w) by ring]
    congr 1
    unfold gaussSmoothKernel
    rw [← Complex.ofReal_mul]
    congr 1
    simp only [mul_one, div_one, Prod.smul_fst, Prod.smul_snd, norm_smul,
      Real.norm_of_nonneg hsh.le, mul_pow, Real.sq_sqrt hh.le]
    rw [show h * ‖w.1‖ ^ 2 + h * ‖w.2‖ ^ 2 = (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * h by ring,
      ← neg_mul, mul_div_cancel_right₀ _ hh.ne', mul_inv, mul_pow]
    have hh_ne : h ^ n ≠ 0 := pow_ne_zero n hh.ne'
    simp only [inv_pow]
    field_simp [hh_ne]
  simp_rw [heq2]
  rw [integral_const_mul, hsc, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow,
    mul_inv_cancel₀ hh.ne', one_pow, Complex.ofReal_one, one_mul]

/-- Gaussian smoothing converges pointwise to `a(z₀)` for every bounded continuous `a`. -/
theorem tendsto_gaussSmooth {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    (hh0 : Tendsto h atTop (𝓝 0)) (a : Rn n × Rn n → ℂ) (ha_cont : Continuous a)
    {M : ℝ} (ha_bd : ∀ z, ‖a z‖ ≤ M) (z₀ : Rn n × Rn n) :
    Tendsto (fun k => gaussSmooth n (h k) a z₀) atTop (𝓝 (a z₀)) := by
  have hk1 := gaussSmoothKernel_integrable_and_integral_eq_one n zero_lt_one
  have hrewrite : ∀ k : ℕ,
      gaussSmooth n (h k) a z₀ =
        ∫ w : Rn n × Rn n, (gaussSmoothKernel n 1 w : ℂ) * a (z₀ - Real.sqrt (h k) • w) := by
    intro k
    have hsh : 0 < Real.sqrt (h k) := Real.sqrt_pos.mpr (hh k)
    have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n))
      (fun u : Rn n × Rn n => (gaussSmoothKernel n (h k) u : ℂ) * a (z₀ - u))
      (Real.sqrt (h k)) (hR := hsh.le)
    have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
    rw [hfr, pow_mul, Real.sq_sqrt (hh k).le, Complex.real_smul, ← inv_pow] at hsc
    unfold gaussSmooth
    have heq : (fun w : Rn n × Rn n =>
        (gaussSmoothKernel n 1 w : ℂ) * a (z₀ - Real.sqrt (h k) • w)) =
      fun w => (((h k) ^ n : ℝ) : ℂ) *
        ((gaussSmoothKernel n (h k) (Real.sqrt (h k) • w) : ℂ) * a (z₀ - Real.sqrt (h k) • w)) := by
      ext w
      rw [← mul_assoc]
      congr 1
      unfold gaussSmoothKernel
      rw [← Complex.ofReal_mul]; congr 1
      simp only [mul_one, div_one, Prod.smul_fst, Prod.smul_snd, norm_smul,
        Real.norm_of_nonneg hsh.le, mul_pow, Real.sq_sqrt (hh k).le]
      rw [show h k * ‖w.1‖ ^ 2 + h k * ‖w.2‖ ^ 2 = (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) * h k by ring,
        ← neg_mul, mul_div_cancel_right₀ _ (hh k).ne', mul_inv, mul_pow, inv_pow]
      have hh_ne : (h k) ^ n ≠ 0 := pow_ne_zero n (hh k).ne'
      simp only [inv_pow]
      field_simp [hh_ne]
    rw [heq, integral_const_mul, hsc, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow,
      mul_inv_cancel₀ (hh k).ne', one_pow, Complex.ofReal_one, one_mul]
  simp_rw [hrewrite]
  have hval : a z₀ = ∫ w : Rn n × Rn n, (gaussSmoothKernel n 1 w : ℂ) * a z₀ := by
    rw [integral_mul_const]
    change a z₀ = (∫ w : Rn n × Rn n, Complex.ofRealCLM (gaussSmoothKernel n 1 w)) * a z₀
    rw [Complex.ofRealCLM.integral_comp_comm hk1.1, hk1.2, Complex.ofRealCLM_apply,
      Complex.ofReal_one, one_mul]
  rw [hval]
  refine tendsto_integral_of_dominated_convergence
    (fun w => gaussSmoothKernel n 1 w * M) ?_ ?_ ?_ ?_
  · intro k
    refine (Complex.continuous_ofReal.comp ?_).mul
      (ha_cont.comp (continuous_const.sub (continuous_const_smul _))) |>.aestronglyMeasurable
    unfold gaussSmoothKernel
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)).neg.div_const _))
  · exact hk1.1.mul_const M
  · intro k
    refine Eventually.of_forall fun w => ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (gaussSmoothKernel_nonneg n zero_lt_one w)]
    exact mul_le_mul_of_nonneg_left (ha_bd _) (gaussSmoothKernel_nonneg n zero_lt_one w)
  · refine Eventually.of_forall fun w => ?_
    have hsqrt0 : Tendsto (fun k => Real.sqrt (h k)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.continuousAt.tendsto).comp hh0
      rw [Real.sqrt_zero] at this
      exact this
    have harg : Tendsto (fun k => z₀ - Real.sqrt (h k) • w) atTop (𝓝 z₀) := by
      simpa using tendsto_const_nhds.sub (hsqrt0.smul_const w)
    exact ((ha_cont.continuousAt.tendsto).comp harg).const_mul _

/-- **Exact Dirac defect measure for semiclassical coherent states**:
`IsSemiclassicalDefectMeasure n h hh (fun k => ψ_{h_k, z₀}) (Measure.dirac z₀)`. -/
theorem semiclassicalCoherent_defectMeasure_dirac {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    (hh0 : Tendsto h atTop (𝓝 0)) (z₀ : Rn n × Rn n) :
    IsSemiclassicalDefectMeasure n h hh
      (fun k => semiclassicalCoherent n (h k) (hh k) z₀) (Measure.dirac z₀) := by
  refine ⟨inferInstance, fun a ha => ?_⟩
  unfold HasSemiclassicalLimit
  simp_rw [inner_weylOpHBounded_semiclassicalCoherent n _ _ a ha z₀]
  rw [integral_dirac]
  have hbd : ∀ z, ‖a z‖ ≤ symbolOrderNorm 0 a := fun z => by
    simpa [norm_iteratedFDeriv_zero] using
      norm_iteratedFDeriv_le_symbolOrderNorm ha (Nat.zero_le _) z
  exact @tendsto_gaussSmooth n h hh hh0 a ha.1.continuous (symbolOrderNorm 0 a) hbd z₀

/-- Off-diagonal anti-Wick matrix element between two distinct semiclassical coherent states decays
exponentially as `O(exp(-‖z₁ - z₂‖² / (8 ℏ)))`. -/
theorem norm_inner_antiWickH_coherent_cross_le (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Rn n × Rn n → ℂ) (ha_cont : Continuous a) {A : ℝ} (hA : 0 ≤ A) (ha_bd : ∀ z, ‖a z‖ ≤ A)
    (z₁ z₂ : Rn n × Rn n) :
    ‖⟪semiclassicalCoherent n h hh z₁,
      antiWickH n h hh a ha_cont hA ha_bd (semiclassicalCoherent n h hh z₂)⟫_ℂ‖ ≤
      A * Real.exp (-((‖z₁.1 - z₂.1‖ ^ 2 + ‖z₁.2 - z₂.2‖ ^ 2) / (8 * h))) := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  set b₁ : Rn n × Rn n := (Real.sqrt h)⁻¹ • z₁
  set b₂ : Rn n × Rn n := (Real.sqrt h)⁻¹ • z₂
  unfold semiclassicalCoherent antiWickH
  change ‖⟪semiclassicalScale n h hh (schrodingerOp b₁ (gaussGround (Rn n))),
    semiclassicalScale n h hh (antiWick1 n (fun z => a (Real.sqrt h • z))
      (ha_cont.comp (continuous_const_smul _)) hA (fun _ => ha_bd _)
      ((semiclassicalScale n h hh).symm
        (semiclassicalScale n h hh (schrodingerOp b₂ (gaussGround (Rn n))))))⟫_ℂ‖ ≤ _
  rw [(semiclassicalScale n h hh).inner_map_map,
    (semiclassicalScale n h hh).symm_apply_apply,
    inner_antiWick1]
  have hnorm_in : ∀ (b w : Rn n × Rn n),
      ‖⟪schrodingerOp w (gaussGround (Rn n)), schrodingerOp b (gaussGround (Rn n))⟫_ℂ‖ =
        Real.exp (-((‖b.1 - w.1‖ ^ 2 + ‖b.2 - w.2‖ ^ 2) / 4)) := fun b w => by
    have h1 : ⟪schrodingerOp w (gaussGround (Rn n)), schrodingerOp b (gaussGround (Rn n))⟫_ℂ =
        ⟪gaussGround (Rn n), schrodingerOp (-w) (schrodingerOp b (gaussGround (Rn n)))⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, schrodingerOp_adjoint]
    have h2 : schrodingerOp (-w) (schrodingerOp b (gaussGround (Rn n))) =
        Complex.exp (-(Complex.I / 2 * (sympForm (-w) b : ℂ))) •
          schrodingerOp (b - w) (gaussGround (Rn n)) := by
      have hccr := congrFun (congrArg DFunLike.coe (schrodingerOp_ccr (-w) b)) (gaussGround (Rn n))
      change (schrodingerOp (-w) (schrodingerOp b (gaussGround (Rn n)))) = _ at hccr
      simpa [sub_eq_add_neg, add_comm] using hccr
    rw [h1, h2, inner_smul_right, norm_mul, Complex.norm_exp,
      show (-(Complex.I / 2 * (sympForm (-w) b : ℂ))).re = 0 by simp, Real.exp_zero, one_mul,
      show schrodingerOp (b - w) (gaussGround (Rn n)) =
        (schrodingerWeyl (Rn n)).op (b - w) (gaussGround (Rn n)) from rfl,
      inner_gaussGround_schrodingerOp, Complex.norm_exp]
    congr 1
    rw [show -((‖(b - w).1‖ ^ 2 + ‖(b - w).2‖ ^ 2 : ℝ) : ℂ) / 4 =
      ((-((‖b.1 - w.1‖ ^ 2 + ‖b.2 - w.2‖ ^ 2) / 4) : ℝ) : ℂ) by
        simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring,
      Complex.ofReal_re]
  have hmid : ∀ w : Rn n × Rn n,
      -((‖b₁.1 - w.1‖ ^ 2 + ‖b₁.2 - w.2‖ ^ 2) / 4) +
        -((‖b₂.1 - w.1‖ ^ 2 + ‖b₂.2 - w.2‖ ^ 2) / 4) =
      -((‖z₁.1 - z₂.1‖ ^ 2 + ‖z₁.2 - z₂.2‖ ^ 2) / (8 * h)) +
        -((‖w.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 +
            ‖w.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2) / 2) := fun w => by
    have hpar : ∀ (u v x : Rn n),
        ‖u - x‖ ^ 2 + ‖v - x‖ ^ 2 =
          ‖u - v‖ ^ 2 / 2 + 2 * ‖x - (1 / 2 : ℝ) • (u + v)‖ ^ 2 := fun u v x => by
      set d : Rn n := (1 / 2 : ℝ) • (u - v)
      set m : Rn n := x - (1 / 2 : ℝ) • (u + v)
      have h1 : u - x = d - m := by
        dsimp only [d, m]; rw [smul_sub, smul_add]; module
      have h2 : v - x = -(d + m) := by
        dsimp only [d, m]; rw [smul_sub, smul_add]; module
      rw [h1, h2, norm_neg]
      have hsub := @norm_sub_sq_real (Rn n) _ _ d m
      have hadd := @norm_add_sq_real (Rn n) _ _ d m
      have hd_sq : ‖d‖ ^ 2 = ‖u - v‖ ^ 2 / 4 := by
        dsimp only [d]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
      linarith
    have hdiff : ∀ j : Rn n, ‖(Real.sqrt h)⁻¹ • j‖ ^ 2 = ‖j‖ ^ 2 / h := fun j => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsh.le), mul_pow, inv_pow,
        Real.sq_sqrt hh.le, inv_mul_eq_div]
    have hd1 : ‖b₁.1 - b₂.1‖ ^ 2 = ‖z₁.1 - z₂.1‖ ^ 2 / h := by
      rw [show b₁.1 - b₂.1 = (Real.sqrt h)⁻¹ • (z₁.1 - z₂.1) by simp [b₁, b₂, smul_sub]]
      exact hdiff _
    have hd2 : ‖b₁.2 - b₂.2‖ ^ 2 = ‖z₁.2 - z₂.2‖ ^ 2 / h := by
      rw [show b₁.2 - b₂.2 = (Real.sqrt h)⁻¹ • (z₁.2 - z₂.2) by simp [b₁, b₂, smul_sub]]
      exact hdiff _
    have hp1 := hpar b₁.1 b₂.1 w.1
    have hp2 := hpar b₁.2 b₂.2 w.2
    rw [hd1] at hp1; rw [hd2] at hp2
    have hsum : (‖b₁.1 - w.1‖ ^ 2 + ‖b₁.2 - w.2‖ ^ 2) +
        (‖b₂.1 - w.1‖ ^ 2 + ‖b₂.2 - w.2‖ ^ 2) =
        (‖z₁.1 - z₂.1‖ ^ 2 + ‖z₁.2 - z₂.2‖ ^ 2) / (2 * h) +
        2 * (‖w.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 +
          ‖w.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2) := by
      have hd_add : (‖z₁.1 - z₂.1‖ ^ 2 / h) / 2 + (‖z₁.2 - z₂.2‖ ^ 2 / h) / 2 =
          (‖z₁.1 - z₂.1‖ ^ 2 + ‖z₁.2 - z₂.2‖ ^ 2) / (2 * h) := by ring
      linarith
    have hq := congrArg (fun r : ℝ => -(r / 4)) hsum
    calc -((‖b₁.1 - w.1‖ ^ 2 + ‖b₁.2 - w.2‖ ^ 2) / 4) +
          -((‖b₂.1 - w.1‖ ^ 2 + ‖b₂.2 - w.2‖ ^ 2) / 4)
        = -((‖b₁.1 - w.1‖ ^ 2 + ‖b₁.2 - w.2‖ ^ 2 +
            (‖b₂.1 - w.1‖ ^ 2 + ‖b₂.2 - w.2‖ ^ 2)) / 4) := by ring
      _ = -(((‖z₁.1 - z₂.1‖ ^ 2 + ‖z₁.2 - z₂.2‖ ^ 2) / (2 * h) +
            2 * (‖w.1 - (1 / 2 : ℝ) • (b₁.1 + b₂.1)‖ ^ 2 +
              ‖w.2 - (1 / 2 : ℝ) • (b₁.2 + b₂.2)‖ ^ 2)) / 4) := hq
      _ = _ := by ring
  set mid : Rn n × Rn n := ((1 / 2 : ℝ) • (b₁.1 + b₂.1), (1 / 2 : ℝ) • (b₁.2 + b₂.2))
  have hg_int : ∫ w : Rn n × Rn n,
      (((2 * Real.pi)⁻¹ ^ n : ℝ) *
        Real.exp (-((‖w.1 - mid.1‖ ^ 2 + ‖w.2 - mid.2‖ ^ 2) / 2))) = 1 := by
    have hshift : (∫ w : Rn n × Rn n, ((2 * Real.pi)⁻¹ ^ n : ℝ) *
        Real.exp (-((‖w.1 - mid.1‖ ^ 2 + ‖w.2 - mid.2‖ ^ 2) / 2))) =
      ∫ u : Rn n × Rn n, ((2 * Real.pi)⁻¹ ^ n : ℝ) *
        Real.exp (-((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / 2)) :=
      MeasureTheory.integral_sub_right_eq_self
        (fun u : Rn n × Rn n => ((2 * Real.pi)⁻¹ ^ n : ℝ) *
          Real.exp (-((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / 2))) mid
    rw [hshift]
    have hg := gaussSmoothKernel_integrable_and_integral_eq_one n (by norm_num : (0 : ℝ) < 2)
    rw [← hg.2]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [gaussSmoothKernel]
    rw [mul_comm Real.pi 2]
    congr 2
    ring
  calc ‖∫ w : Rn n × Rn n, a (Real.sqrt h • w) * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
          ⟪schrodingerOp b₁ (gaussGround (Rn n)), schrodingerOp w (gaussGround (Rn n))⟫_ℂ *
          ⟪schrodingerOp w (gaussGround (Rn n)), schrodingerOp b₂ (gaussGround (Rn n))⟫_ℂ‖
      ≤ ∫ w : Rn n × Rn n, ‖a (Real.sqrt h • w) * (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) *
          ⟪schrodingerOp b₁ (gaussGround (Rn n)), schrodingerOp w (gaussGround (Rn n))⟫_ℂ *
          ⟪schrodingerOp w (gaussGround (Rn n)), schrodingerOp b₂ (gaussGround (Rn n))⟫_ℂ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w : Rn n × Rn n, A * Real.exp (-((‖z₁.1 - z₂.1‖ ^ 2 + ‖z₁.2 - z₂.2‖ ^ 2) / (8 * h))) *
          (((2 * Real.pi)⁻¹ ^ n : ℝ) *
            Real.exp (-((‖w.1 - mid.1‖ ^ 2 + ‖w.2 - mid.2‖ ^ 2) / 2))) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (Eventually.of_forall fun w => ?_)
        · have hg := (gaussSmoothKernel_integrable_and_integral_eq_one n
            (by norm_num : (0 : ℝ) < 2)).1
          have hsh_g := hg.comp_sub_right mid
          exact (hsh_g.congr (Eventually.of_forall fun w => by
            dsimp only [gaussSmoothKernel]
            simp only [Prod.fst_sub, Prod.snd_sub, mul_comm Real.pi 2]
            rw [add_comm (‖w.1 - mid.1‖ ^ 2) (‖w.2 - mid.2‖ ^ 2)]
            ring_nf)).const_mul _
        · dsimp only
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hswap : ‖⟪schrodingerOp b₁ (gaussGround (Rn n)),
              schrodingerOp w (gaussGround (Rn n))⟫_ℂ‖ =
              ‖⟪schrodingerOp w (gaussGround (Rn n)),
              schrodingerOp b₁ (gaussGround (Rn n))⟫_ℂ‖ := by
            rw [← inner_conj_symm, Complex.norm_conj]
          rw [hswap, hnorm_in b₁ w, hnorm_in b₂ w,
            show ‖a (Real.sqrt h • w)‖ * ((2 * Real.pi)⁻¹ ^ n) *
              Real.exp (-((‖b₁.1 - w.1‖ ^ 2 + ‖b₁.2 - w.2‖ ^ 2) / 4)) *
              Real.exp (-((‖b₂.1 - w.1‖ ^ 2 + ‖b₂.2 - w.2‖ ^ 2) / 4)) =
            ‖a (Real.sqrt h • w)‖ * (Real.exp (-((‖b₁.1 - w.1‖ ^ 2 + ‖b₁.2 - w.2‖ ^ 2) / 4) +
              -((‖b₂.1 - w.1‖ ^ 2 + ‖b₂.2 - w.2‖ ^ 2) / 4)) * ((2 * Real.pi)⁻¹ ^ n)) by
                rw [Real.exp_add]; ring,
            hmid w, Real.exp_add]
          calc ‖a (Real.sqrt h • w)‖ *
                (Real.exp (-((‖z₁.1 - z₂.1‖ ^ 2 + ‖z₁.2 - z₂.2‖ ^ 2) / (8 * h))) *
                  Real.exp (-((‖w.1 - mid.1‖ ^ 2 + ‖w.2 - mid.2‖ ^ 2) / 2)) *
                  ((2 * Real.pi)⁻¹ ^ n))
              ≤ A * (Real.exp (-((‖z₁.1 - z₂.1‖ ^ 2 + ‖z₁.2 - z₂.2‖ ^ 2) / (8 * h))) *
                  Real.exp (-((‖w.1 - mid.1‖ ^ 2 + ‖w.2 - mid.2‖ ^ 2) / 2)) *
                  ((2 * Real.pi)⁻¹ ^ n)) :=
                mul_le_mul_of_nonneg_right (ha_bd _) (by positivity)
            _ = _ := by ring
    _ = A * Real.exp (-((‖z₁.1 - z₂.1‖ ^ 2 + ‖z₁.2 - z₂.2‖ ^ 2) / (8 * h))) := by
        rw [integral_const_mul, hg_int, mul_one]

/-- **Semiclassical decoherence of two-point coherent superpositions**: for `z₁ ≠ z₂`, `c₁, c₂ ∈ ℂ`,
and `a ∈ C_b^{4n+4}(ℝ²ⁿ)`, the Weyl expectation of `c₁ ψ_{ℏ, z₁} + c₂ ψ_{ℏ, z₂}` converges to
`‖c₁‖² a(z₁) + ‖c₂‖² a(z₂)` (off-diagonal interference vanishes as `ℏ → 0`). -/
theorem semiclassicalCoherent_superposition_decoherence {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    (hh0 : Tendsto h atTop (𝓝 0)) {z₁ z₂ : Rn n × Rn n} (hne : z₁ ≠ z₂) (c₁ c₂ : ℂ)
    (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n + 2) a) :
    HasSemiclassicalLimit n h hh
      (fun k => c₁ • semiclassicalCoherent n (h k) (hh k) z₁ +
        c₂ • semiclassicalCoherent n (h k) (hh k) z₂)
      a (ha.mono (Nat.le_add_right _ 2))
      (((‖c₁‖ ^ 2 : ℝ) : ℂ) * a z₁ + ((‖c₂‖ ^ 2 : ℝ) : ℂ) * a z₂) := by
  set ha0 := ha.mono (Nat.le_add_right _ 2)
  set A := symbolOrderNorm 0 a
  have hA : 0 ≤ A := symbolOrderNorm_nonneg 0 a
  have ha_bd : ∀ z, ‖a z‖ ≤ A := fun z => by
    simpa [norm_iteratedFDeriv_zero] using
      norm_iteratedFDeriv_le_symbolOrderNorm ha (Nat.zero_le _) z
  have hpos_d : 0 < ‖z₁.1 - z₂.1‖ ^ 2 + ‖z₁.2 - z₂.2‖ ^ 2 := by
    by_contra h0
    push Not at h0
    apply hne
    ext j
    · have : ‖z₁.1 - z₂.1‖ = 0 := by nlinarith [sq_nonneg ‖z₁.1 - z₂.1‖, sq_nonneg ‖z₁.2 - z₂.2‖]
      exact congrArg (· j) (sub_eq_zero.mp (norm_eq_zero.mp this))
    · have : ‖z₁.2 - z₂.2‖ = 0 := by nlinarith [sq_nonneg ‖z₁.1 - z₂.1‖, sq_nonneg ‖z₁.2 - z₂.2‖]
      exact congrArg (· j) (sub_eq_zero.mp (norm_eq_zero.mp this))
  have hcross_zero : ∀ u v : Rn n × Rn n, 0 < ‖u.1 - v.1‖ ^ 2 + ‖u.2 - v.2‖ ^ 2 →
      Tendsto (fun k => ⟪semiclassicalCoherent n (h k) (hh k) u,
        weylOpHBounded n (h k) (hh k) a ha0
          (semiclassicalCoherent n (h k) (hh k) v)⟫_ℂ) atTop (𝓝 0) := by
    intro u v hd
    refine squeeze_zero_norm'
      (a := fun k =>
        A * Real.exp (-((‖u.1 - v.1‖ ^ 2 + ‖u.2 - v.2‖ ^ 2) / (8 * h k))) +
          sharpGardingConst n * h k * symbolNorm (cvOrder n + 2) a) ?_ ?_
    · filter_upwards [hh0.eventually (gt_mem_nhds zero_lt_one)] with k hk1
      have hdiff := norm_weylOpHBounded_sub_antiWickH_le n (hh k) hk1.le a ha
      have haw := norm_inner_antiWickH_coherent_cross_le n (h k) (hh k) a ha0.1.continuous
        hA ha_bd u v
      have hsplit : ⟪semiclassicalCoherent n (h k) (hh k) u,
            weylOpHBounded n (h k) (hh k) a ha0 (semiclassicalCoherent n (h k) (hh k) v)⟫_ℂ =
          ⟪semiclassicalCoherent n (h k) (hh k) u,
            antiWickH n (h k) (hh k) a ha0.1.continuous hA ha_bd
              (semiclassicalCoherent n (h k) (hh k) v)⟫_ℂ +
          ⟪semiclassicalCoherent n (h k) (hh k) u,
            (weylOpHBounded n (h k) (hh k) a ha0 -
              antiWickH n (h k) (hh k) a ha0.1.continuous hA ha_bd)
              (semiclassicalCoherent n (h k) (hh k) v)⟫_ℂ := by
        rw [sub_apply, inner_sub_right]; ring
      rw [hsplit]
      have hrem : ‖⟪semiclassicalCoherent n (h k) (hh k) u,
            (weylOpHBounded n (h k) (hh k) a ha0 -
              antiWickH n (h k) (hh k) a ha0.1.continuous hA ha_bd)
              (semiclassicalCoherent n (h k) (hh k) v)⟫_ℂ‖ ≤
          sharpGardingConst n * h k * symbolNorm (cvOrder n + 2) a := by
        set D := weylOpHBounded n (h k) (hh k) a ha0 -
          antiWickH n (h k) (hh k) a ha0.1.continuous hA ha_bd
        calc ‖⟪semiclassicalCoherent n (h k) (hh k) u,
                D (semiclassicalCoherent n (h k) (hh k) v)⟫_ℂ‖
            ≤ ‖semiclassicalCoherent n (h k) (hh k) u‖ *
                ‖D (semiclassicalCoherent n (h k) (hh k) v)‖ := norm_inner_le_norm _ _
          _ ≤ ‖semiclassicalCoherent n (h k) (hh k) u‖ *
                (‖D‖ * ‖semiclassicalCoherent n (h k) (hh k) v‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖D‖ := by rw [semiclassicalCoherent_norm, semiclassicalCoherent_norm]; ring
          _ ≤ sharpGardingConst n * h k * symbolNorm (cvOrder n + 2) a := hdiff
      exact (norm_add_le _ _).trans (add_le_add haw hrem)
    · have hexp0 : Tendsto (fun k =>
          A * Real.exp (-((‖u.1 - v.1‖ ^ 2 + ‖u.2 - v.2‖ ^ 2) / (8 * h k)))) atTop (𝓝 0) := by
        have hpos_div : Tendsto (fun k => (‖u.1 - v.1‖ ^ 2 + ‖u.2 - v.2‖ ^ 2) / (8 * h k))
            atTop atTop := by
          have h8 : Tendsto (fun k => 8 * h k) atTop (𝓝[>] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by simpa using hh0.const_mul 8)
              (Eventually.of_forall fun k => mul_pos (by norm_num) (hh k))
          exact (Filter.Tendsto.const_mul_atTop hd (tendsto_inv_nhdsGT_zero.comp h8)).congr
            fun k => by simp [div_eq_mul_inv]
        have hneg : Tendsto (fun k => -((‖u.1 - v.1‖ ^ 2 + ‖u.2 - v.2‖ ^ 2) / (8 * h k)))
            atTop atBot := tendsto_neg_atTop_atBot.comp hpos_div
        simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul A
      have hlin0 : Tendsto (fun k => sharpGardingConst n * h k * symbolNorm (cvOrder n + 2) a)
          atTop (𝓝 0) := by
        simpa using (hh0.const_mul (sharpGardingConst n)).mul_const (symbolNorm (cvOrder n + 2) a)
      simpa using hexp0.add hlin0
  have hdiag : ∀ u : Rn n × Rn n,
      Tendsto (fun k => ⟪semiclassicalCoherent n (h k) (hh k) u,
        weylOpHBounded n (h k) (hh k) a ha0
          (semiclassicalCoherent n (h k) (hh k) u)⟫_ℂ) atTop (𝓝 (a u)) := fun u => by
    simp_rw [inner_weylOpHBounded_semiclassicalCoherent n _ _ a ha0 u]
    exact @tendsto_gaussSmooth n h hh hh0 a ha0.1.continuous A ha_bd u
  have hexp : ∀ k : ℕ,
      ⟪c₁ • semiclassicalCoherent n (h k) (hh k) z₁ +
          c₂ • semiclassicalCoherent n (h k) (hh k) z₂,
        weylOpHBounded n (h k) (hh k) a ha0
          (c₁ • semiclassicalCoherent n (h k) (hh k) z₁ +
            c₂ • semiclassicalCoherent n (h k) (hh k) z₂)⟫_ℂ =
      ((‖c₁‖ ^ 2 : ℝ) : ℂ) *
        ⟪semiclassicalCoherent n (h k) (hh k) z₁,
          weylOpHBounded n (h k) (hh k) a ha0
            (semiclassicalCoherent n (h k) (hh k) z₁)⟫_ℂ +
      ((‖c₂‖ ^ 2 : ℝ) : ℂ) *
        ⟪semiclassicalCoherent n (h k) (hh k) z₂,
          weylOpHBounded n (h k) (hh k) a ha0
            (semiclassicalCoherent n (h k) (hh k) z₂)⟫_ℂ +
      starRingEnd ℂ c₁ * c₂ *
        ⟪semiclassicalCoherent n (h k) (hh k) z₁,
          weylOpHBounded n (h k) (hh k) a ha0
            (semiclassicalCoherent n (h k) (hh k) z₂)⟫_ℂ +
      starRingEnd ℂ c₂ * c₁ *
        ⟪semiclassicalCoherent n (h k) (hh k) z₂,
          weylOpHBounded n (h k) (hh k) a ha0
            (semiclassicalCoherent n (h k) (hh k) z₁)⟫_ℂ := fun k => by
    have hc1 : starRingEnd ℂ c₁ * c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hc2 : starRingEnd ℂ c₂ * c₂ = ((‖c₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right]
    rw [← hc1, ← hc2]; ring
  unfold HasSemiclassicalLimit
  simp_rw [hexp]
  have h12 := (hcross_zero z₁ z₂ hpos_d).const_mul (starRingEnd ℂ c₁ * c₂)
  have h21_pos : 0 < ‖z₂.1 - z₁.1‖ ^ 2 + ‖z₂.2 - z₁.2‖ ^ 2 := by
    rwa [norm_sub_rev z₂.1 z₁.1, norm_sub_rev z₂.2 z₁.2]
  have h21 := (hcross_zero z₂ z₁ h21_pos).const_mul (starRingEnd ℂ c₂ * c₁)
  have ht := (((hdiag z₁).const_mul ((‖c₁‖ ^ 2 : ℝ) : ℂ)).add
    ((hdiag z₂).const_mul ((‖c₂‖ ^ 2 : ℝ) : ℂ))).add h12 |>.add h21
  simpa using ht

/-- **Theorem 3.3 (`thm:q3-semiclassical-measures`)**:
Bundles Sharp-Gårding positivity, reality, sharp `L^∞` continuity, Cantor diagonal extraction on
countable observable families, exact Dirac defect measures for coherent states, and semiclassical
decoherence of two-point coherent superpositions. -/
theorem thm_semiclassical_measures {n : ℕ} {h : ℕ → ℝ} {hh : ∀ k, 0 < h k}
    (hh0 : Tendsto h atTop (𝓝 0)) :
    (∀ {ψ : ℕ → L2 (Rn n)} {M : ℝ}, (∀ k, ‖ψ k‖ ≤ M) →
      ∀ (a : Rn n × Rn n → ℂ) (ha : IsBoundedSymbol n (cvOrder n + 2) a) {L : ℂ},
        HasSemiclassicalLimit n h hh ψ a (ha.mono (Nat.le_add_right _ 2)) L →
        ((∀ z, (a z).im = 0) → L.im = 0) ∧
        ((∀ z, (a z).im = 0) → (∀ z, 0 ≤ (a z).re) → 0 ≤ L.re) ∧
        (∀ {A : ℝ}, 0 ≤ A → (∀ z, ‖a z‖ ≤ A) → ‖L‖ ≤ A * M ^ 2)) ∧
    (∀ {ψ : ℕ → L2 (Rn n)} {M : ℝ}, (∀ k, ‖ψ k‖ ≤ M) →
      ∀ (a : ℕ → Rn n × Rn n → ℂ) (ha : ∀ m, IsBoundedSymbol n (cvOrder n + 2) (a m)),
        ∃ (φ : ℕ → ℕ) (L : ℕ → ℂ), StrictMono φ ∧
          ∀ m : ℕ,
            HasSemiclassicalLimit n (h ∘ φ) (fun k => hh (φ k)) (ψ ∘ φ) (a m)
              ((ha m).mono (Nat.le_add_right _ 2)) (L m)) ∧
    (∀ z₀ : Rn n × Rn n,
      IsSemiclassicalDefectMeasure n h hh
        (fun k => semiclassicalCoherent n (h k) (hh k) z₀) (Measure.dirac z₀)) ∧
    (∀ {z₁ z₂ : Rn n × Rn n}, z₁ ≠ z₂ → ∀ (c₁ c₂ : ℂ) (a : Rn n × Rn n → ℂ)
      (ha : IsBoundedSymbol n (cvOrder n + 2) a),
      HasSemiclassicalLimit n h hh
        (fun k => c₁ • semiclassicalCoherent n (h k) (hh k) z₁ +
          c₂ • semiclassicalCoherent n (h k) (hh k) z₂)
        a (ha.mono (Nat.le_add_right _ 2))
        (((‖c₁‖ ^ 2 : ℝ) : ℂ) * a z₁ + ((‖c₂‖ ^ 2 : ℝ) : ℂ) * a z₂)) :=
  ⟨fun {_ _} hM a ha {_} hL =>
      ⟨fun hr => semiclassical_limit_real _ hr hL,
       fun hr hn => semiclassical_limit_nonneg hh0 hM ha hr hn hL,
       fun hA hb => semiclassical_limit_norm_le_sup hh0 hM ha hA hb hL⟩,
   fun hM a ha => by
     obtain ⟨φ, L, hφ, hL⟩ := exists_subseq_semiclassical_limit hh0 hM a ha
     exact ⟨φ, L, hφ, fun m => (hL m).1⟩,
   fun z₀ => semiclassicalCoherent_defectMeasure_dirac hh0 z₀,
   fun hne c₁ c₂ a ha => semiclassicalCoherent_superposition_decoherence hh0 hne c₁ c₂ a ha⟩

end BotgeQuantum3Lean.Magnetic
