/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeTheoremLean.Normalization
public import BotgeAnalysis3Lean.Paradifferential.BonyParaproduct
public import BotgeAnalysis3Lean.Paradifferential.Paralinearization

/-!
# Paradifferential Analysis of Compositing and Contrast Normalization

Connects the Botge Theorem and its perceptual contrast normalization directly to the Bony
paradifferential calculus of `BotgeAnalysis3Lean.Paradifferential` on `𝕋ⁿ`:

* **Part A (`thm:botge-bony-compositing`)**: Decomposes bounded Porter–Duff compositing
  `porterDuffLInf α b o = b + α(o - b)` into its exact Bony frequency-interaction channels
  `b + T_α(o - b) + T_{o - b}(α) + R(α, o - b)` in `𝒟'(𝕋ⁿ)`, establishes rough-mask matte
  modulation `L^∞ × B^s_{p,q} → B^s_{p,q}` for all `s : ℝ`, cross-scale resonant smoothing for
  `s + t > 0`, Moser tame Besov stability for `s > 0`, and Banach-algebra closure for
  `porterDuffBesov`.
* **Part B (`thm:botge-contrast-paralinearization`)**: Lifts `contrastCurve sinWindow g μ` to
  `sinContrastMap g μ : (Fin 1 → ℝ) → ℝ`, establishes explicit derivative-symbol ellipticity
  (`1 - (g - 1) π > 0` for `(g - 1) π < 1`), Moser `B^s_{p,q}` edge-regularity preservation, and
  Bony paralinearization `C(L) - T_{C'(L)} L ∈ B^{s+r}_{p,q}` for `L ∈ B^s_{p,q} ∩ C_*^r`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set
open BotgeAnalysis3Lean.Core (torusMeasure)
open BotgeAnalysis3Lean.LittlewoodPaley BotgeAnalysis3Lean.Besov
open BotgeAnalysis3Lean.Paradifferential

namespace BotgeTheoremLean

/-! ### Part A: Bony paraproduct compositing and Besov stability -/

private theorem eLpNorm_mask_le_one {n : ℕ} (α : OpacityMask n) :
    eLpNorm (fun x : Torus n => (α.toFun x : ℂ)) ⊤ (torusMeasure n) ≤ 1 := by
  have hmeas : AEStronglyMeasurable (fun x : Torus n => (α.toFun x : ℂ)) (torusMeasure n) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable α.aestronglyMeasurable
  have hbd : ∀ᵐ x ∂(torusMeasure n), ‖(α.toFun x : ℂ)‖ ≤ 1 := by
    filter_upwards [α.ae_mem_Icc] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact hx.2
  simpa [measure_univ] using eLpNorm_le_of_ae_bound hmeas hbd

/-- Membership of an `OpacityMask n` in `L^∞(𝕋ⁿ, ℂ)`. -/
theorem OpacityMask.memLp_top {n : ℕ} (α : OpacityMask n) :
    MemLp (fun x : Torus n => (α.toFun x : ℂ)) ⊤ (torusMeasure n) :=
  lt_of_le_of_lt (eLpNorm_mask_le_one α) ENNReal.one_lt_top

/-- Embed an `OpacityMask n` as a bounded element of `L^∞(𝕋ⁿ, ℂ)`. -/
def OpacityMask.toLInf {n : ℕ} (α : OpacityMask n) : Lp ℂ ⊤ (torusMeasure n) :=
  α.memLp_top.toLp (fun x => (α.toFun x : ℂ))

theorem OpacityMask.coeFn_toLInf {n : ℕ} (α : OpacityMask n) :
    (α.toLInf : Torus n → ℂ) =ᵐ[torusMeasure n] fun x => (α.toFun x : ℂ) :=
  α.memLp_top.coeFn_toLp

theorem OpacityMask.eLpNorm_toLInf_le_one {n : ℕ} (α : OpacityMask n) :
    eLpNorm (α.toLInf : Torus n → ℂ) ⊤ (torusMeasure n) ≤ 1 := by
  rw [eLpNorm_congr_ae α.coeFn_toLInf]
  exact eLpNorm_mask_le_one α

/-- Bounded Porter–Duff `(base, overlay)` composition `b ⊕_α o = b + α (o - b)` in `L^∞(𝕋ⁿ, ℂ)`. -/
def porterDuffLInf {n : ℕ} (α : OpacityMask n)
    (b o : Lp ℂ ⊤ (torusMeasure n)) : Lp ℂ ⊤ (torusMeasure n) :=
  b + lpMulTop α.toLInf (o - b)

theorem coeFn_porterDuffLInf {n : ℕ} (α : OpacityMask n)
    (b o : Lp ℂ ⊤ (torusMeasure n)) :
    (porterDuffLInf α b o : Torus n → ℂ) =ᵐ[torusMeasure n]
      fun x => ((1 - α.toFun x : ℝ) : ℂ) * b x + (α.toFun x : ℂ) * o x := by
  unfold porterDuffLInf
  filter_upwards [Lp.coeFn_add b (lpMulTop α.toLInf (o - b)),
    lpMulTop_coeFn α.toLInf (o - b), α.coeFn_toLInf, Lp.coeFn_sub o b] with
    x hadd hmul hα hsub
  rw [hadd, Pi.add_apply, hmul, hα, hsub, Pi.sub_apply]
  push_cast; ring

/-- Exact Bony paraproduct decomposition of Porter–Duff compositing in `𝒟'(𝕋ⁿ)`. -/
theorem porterDuffLInf_bony_decomp {n : ℕ} (α : OpacityMask n)
    {b o : Lp ℂ ⊤ (torusMeasure n)}
    (hα : MemBesov 0 1 1 (lpToDist n ⊤ α.toLInf))
    (hdiff : MemBesov 0 1 1 (lpToDist n ⊤ (o - b))) :
    lpToDist n ⊤ (porterDuffLInf α b o) =
      lpToDist n ⊤ b +
        paraproduct (lpToDist n ⊤ α.toLInf) (lpToDist n ⊤ (o - b)) +
        paraproduct (lpToDist n ⊤ (o - b)) (lpToDist n ⊤ α.toLInf) +
        resonantRem (lpToDist n ⊤ α.toLInf) (lpToDist n ⊤ (o - b)) := by
  unfold porterDuffLInf
  rw [map_add, bony_decomp_lpMulTop hα hdiff]
  abel

/-- Rough-mask matte-modulation bound: `T_α : B^s_{p,q} → B^s_{p,q}` for every `s ∈ ℝ`,
`1 ≤ p, q ≤ ∞`, and every opacity mask `α : OpacityMask n`. -/
theorem paraproduct_mask_besovNorm_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (α : OpacityMask n) (u : PeriodicDist n) :
    besovNorm s p q (paraproduct (lpToDist n ⊤ α.toLInf) u) ≤
      ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s * besovNorm s p q u := by
  have h := besovNorm_paraproduct_lp_le s hp hq (p₁ := ⊤) (p₂ := p) (by simp) α.toLInf u
  calc besovNorm s p q (paraproduct (lpToDist n ⊤ α.toLInf) u)
      ≤ ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s *
          eLpNorm (α.toLInf : Torus n → ℂ) ⊤ (torusMeasure n) * besovNorm s p q u := h
    _ ≤ ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s * 1 * besovNorm s p q u := by
        gcongr; exact α.eLpNorm_toLInf_le_one
    _ = ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s * besovNorm s p q u := by
        rw [mul_one]

/-- Cross-scale resonant smoothing bound for the mask-signal aliasing term `R(α, u)`. -/
theorem resonantRem_mask_besovNorm_le {n : ℕ} {s t : ℝ} (hst : 0 < s + t)
    {p p₁ p₂ q q₁ q₂ : ℝ≥0∞} (hp : 1 ≤ p) (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq : 1 ≤ q)
    (hp_rel : p⁻¹ = p₁⁻¹ + p₂⁻¹) (hq_rel : q⁻¹ = min 1 (q₁⁻¹ + q₂⁻¹))
    (α : OpacityMask n) (u : PeriodicDist n) :
    besovNorm (s + t) p q (resonantRem (lpToDist n ⊤ α.toLInf) u) ≤
      ENNReal.ofReal (lpUniformConst n) * remainderSeqConst s t 4 *
        besovNorm t p₁ q₁ (lpToDist n ⊤ α.toLInf) * besovNorm s p₂ q₂ u :=
  besovNorm_resonantRem_le hst hp hp₁ hp₂ hq₁ hq₂ hq hp_rel
    (hq_rel.le.trans (min_le_right _ _)) (lpToDist n ⊤ α.toLInf) u

/-- Moser tame Besov stability bound for Porter–Duff compositing (`s > 0`, `1 ≤ p, q ≤ ∞`). -/
theorem porterDuffLInf_besovNorm_le {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (α : OpacityMask n) (b o : Lp ℂ ⊤ (torusMeasure n)) :
    besovNorm s p q (lpToDist n ⊤ (porterDuffLInf α b o)) ≤
      besovNorm s p q (lpToDist n ⊤ b) +
        moserTameConst n s *
          (besovNorm s p q (lpToDist n ⊤ (o - b)) +
            eLpNorm ((o - b : Lp ℂ ⊤ (torusMeasure n)) : Torus n → ℂ) ⊤ (torusMeasure n) *
              besovNorm s p q (lpToDist n ⊤ α.toLInf)) := by
  unfold porterDuffLInf
  rw [map_add]
  have hadd := besovNorm_add_le s hp hq (lpToDist n ⊤ b) (lpToDist n ⊤ (lpMulTop α.toLInf (o - b)))
  have hmul := besovNorm_moser_tame_product hs hp hq α.toLInf (o - b)
  refine hadd.trans (add_le_add le_rfl (hmul.trans ?_))
  gcongr
  calc eLpNorm (α.toLInf : Torus n → ℂ) ⊤ (torusMeasure n) *
          besovNorm s p q (lpToDist n ⊤ (o - b))
      ≤ 1 * besovNorm s p q (lpToDist n ⊤ (o - b)) := by
        gcongr; exact α.eLpNorm_toLInf_le_one
    _ = besovNorm s p q (lpToDist n ⊤ (o - b)) := one_mul _

/-- `B^s_{p,q}` regularity closure of bounded Porter–Duff compositing (`s > 0`, `1 ≤ p, q ≤ ∞`). -/
theorem memBesov_porterDuffLInf {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (α : OpacityMask n) (b o : Lp ℂ ⊤ (torusMeasure n))
    (hα : MemBesov s p q (lpToDist n ⊤ α.toLInf))
    (hb : MemBesov s p q (lpToDist n ⊤ b))
    (ho : MemBesov s p q (lpToDist n ⊤ o)) :
    MemBesov s p q (lpToDist n ⊤ (porterDuffLInf α b o)) := by
  have hdiff : MemBesov s p q (lpToDist n ⊤ (o - b)) := by
    rw [map_sub, sub_eq_add_neg]
    refine lt_of_le_of_lt (besovNorm_add_le s hp hq _ _) ?_
    rw [besovNorm_neg]
    exact ENNReal.add_lt_top.mpr ⟨ho, hb⟩
  refine lt_of_le_of_lt (porterDuffLInf_besovNorm_le hs hp hq α b o) ?_
  refine ENNReal.add_lt_top.mpr ⟨hb, ENNReal.mul_lt_top (moserTameConst_ne_top n s).lt_top ?_⟩
  exact ENNReal.add_lt_top.mpr ⟨hdiff, ENNReal.mul_lt_top (Lp.eLpNorm_lt_top _) hα⟩

/-- Porter–Duff compositing `b ⊕_a o = b + a (o - b)` inside the Besov Banach algebra
`B^s_{p,q}(𝕋ⁿ)` (`s > 0` and `s > n/p ∨ (s = n/p ∧ q = 1)`). -/
def porterDuffBesov {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1))
    (a b o : BesovSpace n s p q) : BesovSpace n s p q :=
  b + besovAlgMul hs hcrit a (o - b)

theorem besovAlgToContinuous_porterDuffBesov {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1))
    (a b o : BesovSpace n s p q) :
    besovAlgToContinuous s p q hcrit (porterDuffBesov hs hcrit a b o) =
      besovAlgToContinuous s p q hcrit b +
        besovAlgToContinuous s p q hcrit a *
          (besovAlgToContinuous s p q hcrit o - besovAlgToContinuous s p q hcrit b) := by
  unfold porterDuffBesov
  rw [map_add, besovAlgToContinuous_mul, map_sub]

/-- Banach-algebra norm stability bound for `porterDuffBesov`. -/
theorem porterDuffBesov_norm_le {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b o : BesovSpace n s p q,
      ‖porterDuffBesov hs hcrit a b o‖ ≤ ‖b‖ + C * ‖a‖ * ‖o - b‖ := by
  obtain ⟨C, hC, hbd⟩ := besovAlgMul_norm_le (n := n) hs (p := p) (q := q) hcrit
  exact ⟨C, hC, fun a b o => (norm_add_le _ _).trans (add_le_add le_rfl (hbd a (o - b)))⟩

/-- **Bony Paraproduct Compositing and Besov Stability** (label `thm:botge-bony-compositing`):
decomposes Porter–Duff `(base, overlay)` compositing into matte modulation, alpha-edge
paraproduct, and cross-scale resonant remainder channels, with rough-mask `L^∞ × B^s_{p,q}`
stability, cross-scale smoothing, Moser tame `B^s_{p,q}` closure, and Banach-algebra bounds
(including Hölder–Zygmund spaces `C_*^s = B^s_{∞,∞}`). -/
theorem thm_botge_bony_compositing (n : ℕ) :
    -- (1) Pointwise formula and exact Bony decomposition in `𝒟'(𝕋ⁿ)`
    ((∀ (α : OpacityMask n) (b o : Lp ℂ ⊤ (torusMeasure n)),
        (porterDuffLInf α b o : Torus n → ℂ) =ᵐ[torusMeasure n]
          fun x => ((1 - α.toFun x : ℝ) : ℂ) * b x + (α.toFun x : ℂ) * o x) ∧
      (∀ (α : OpacityMask n) (b o : Lp ℂ ⊤ (torusMeasure n)),
        MemBesov 0 1 1 (lpToDist n ⊤ α.toLInf) →
        MemBesov 0 1 1 (lpToDist n ⊤ (o - b)) →
        lpToDist n ⊤ (porterDuffLInf α b o) =
          lpToDist n ⊤ b +
            paraproduct (lpToDist n ⊤ α.toLInf) (lpToDist n ⊤ (o - b)) +
            paraproduct (lpToDist n ⊤ (o - b)) (lpToDist n ⊤ α.toLInf) +
            resonantRem (lpToDist n ⊤ α.toLInf) (lpToDist n ⊤ (o - b)))) ∧
    -- (2) Rough-mask matte modulation `T_α : B^s_{p,q} → B^s_{p,q}` for all `s ∈ ℝ`
    (∀ (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∀ (α : OpacityMask n) (u : PeriodicDist n),
        besovNorm s p q (paraproduct (lpToDist n ⊤ α.toLInf) u) ≤
          ENNReal.ofReal (lpUniformConst n ^ 2) * besovBandedConst 2 s * besovNorm s p q u) ∧
    -- (3) Cross-scale resonant smoothing for `s + t > 0`
    (∀ {s t : ℝ}, 0 < s + t → ∀ {p p₁ p₂ q q₁ q₂ : ℝ≥0∞},
      1 ≤ p → 1 ≤ p₁ → 1 ≤ p₂ → 1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ q →
      p⁻¹ = p₁⁻¹ + p₂⁻¹ → q⁻¹ = min 1 (q₁⁻¹ + q₂⁻¹) →
      ∀ (α : OpacityMask n) (u : PeriodicDist n),
        besovNorm (s + t) p q (resonantRem (lpToDist n ⊤ α.toLInf) u) ≤
          ENNReal.ofReal (lpUniformConst n) * remainderSeqConst s t 4 *
            besovNorm t p₁ q₁ (lpToDist n ⊤ α.toLInf) * besovNorm s p₂ q₂ u) ∧
    -- (4) Moser tame Besov stability & closure (`s > 0`, `1 ≤ p, q ≤ ∞`)
    (∀ {s : ℝ}, 0 < s → ∀ {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∀ (α : OpacityMask n) (b o : Lp ℂ ⊤ (torusMeasure n)),
        besovNorm s p q (lpToDist n ⊤ (porterDuffLInf α b o)) ≤
          besovNorm s p q (lpToDist n ⊤ b) +
            moserTameConst n s *
              (besovNorm s p q (lpToDist n ⊤ (o - b)) +
                eLpNorm ((o - b : Lp ℂ ⊤ (torusMeasure n)) : Torus n → ℂ) ⊤ (torusMeasure n) *
                  besovNorm s p q (lpToDist n ⊤ α.toLInf)) ∧
        (MemBesov s p q (lpToDist n ⊤ α.toLInf) →
          MemBesov s p q (lpToDist n ⊤ b) →
          MemBesov s p q (lpToDist n ⊤ o) →
          MemBesov s p q (lpToDist n ⊤ (porterDuffLInf α b o)))) ∧
    -- (5) Banach-algebra closure & norm stability (including `C_*^s = B^s_{∞,∞}`)
    (∀ {s : ℝ} (hs : 0 < s) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (hcrit : (n : ℝ) * p⁻¹.toReal < s ∨ (s = (n : ℝ) * p⁻¹.toReal ∧ q = 1)),
        ∃ C : ℝ, 0 < C ∧ ∀ a b o : BesovSpace n s p q,
          besovAlgToContinuous s p q hcrit (porterDuffBesov hs hcrit a b o) =
            besovAlgToContinuous s p q hcrit b +
              besovAlgToContinuous s p q hcrit a *
                (besovAlgToContinuous s p q hcrit o - besovAlgToContinuous s p q hcrit b) ∧
          ‖porterDuffBesov hs hcrit a b o‖ ≤ ‖b‖ + C * ‖a‖ * ‖o - b‖) := by
  refine ⟨⟨fun α b o => coeFn_porterDuffLInf α b o,
      fun α _ _ hα hdiff => porterDuffLInf_bony_decomp α hα hdiff⟩,
    fun s _ _ hp hq α u => paraproduct_mask_besovNorm_le s hp hq α u,
    fun hst _ _ _ _ _ _ hp hp₁ hp₂ hq₁ hq₂ hq hprel hqrel α u =>
      resonantRem_mask_besovNorm_le hst hp hp₁ hp₂ hq₁ hq₂ hq hprel hqrel α u,
    fun hs _ _ hp hq α b o =>
      ⟨porterDuffLInf_besovNorm_le hs hp hq α b o,
        fun hα hb ho => memBesov_porterDuffLInf hs hp hq α b o hα hb ho⟩,
    fun hs p q _ _ hcrit => by
      obtain ⟨C, hC, hbd⟩ := porterDuffBesov_norm_le hs (p := p) (q := q) hcrit
      exact ⟨C, hC, fun a b o => ⟨besovAlgToContinuous_porterDuffBesov hs hcrit a b o, hbd a b o⟩⟩⟩

/-! ### Part B: Bony paralinearization of perceptual contrast normalization -/

/-- Scalar sine-tapered contrast curve lifted to `Fin 1 → ℝ` for Bony paralinearization. -/
def sinContrastMap (g μ : ℝ) : (Fin 1 → ℝ) → ℝ :=
  fun y => contrastCurve sinWindow g μ (y 0)

theorem sinContrastMap_zero (g μ : ℝ) : sinContrastMap g μ 0 = 0 :=
  contrastCurve_zero sinWindow g μ

theorem contDiff_sinContrastMap (g μ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (sinContrastMap g μ) := by
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 1 → ℝ => y 0) :=
    contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 1 → ℝ => Real.sin (Real.pi * y 0)) :=
    Real.contDiff_sin.comp (contDiff_const.mul hy)
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 1 → ℝ => (g - 1) * (y 0 - μ)) :=
    contDiff_const.mul (hy.sub contDiff_const)
  unfold sinContrastMap contrastCurve sinWindow
  exact hy.add (hlin.mul hsin)

theorem partialCoord_sinContrastMap (g μ : ℝ) (y : Fin 1 → ℝ) :
    partialCoord 0 (sinContrastMap g μ) y =
      1 + (g - 1) *
        (Real.sin (Real.pi * y 0) + (y 0 - μ) * (Real.pi * Real.cos (Real.pi * y 0))) := by
  unfold partialCoord
  have hcomp := (hasDerivAt_contrastCurve_sinWindow g μ (y 0)).comp_hasFDerivAt y
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).hasFDerivAt
  rw [show sinContrastMap g μ =
      contrastCurve sinWindow g μ ∘ ⇑(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) from rfl,
    hcomp.fderiv]
  simp

theorem partialCoord_sinContrastMap_ge {g μ y : ℝ}
    (hg : 1 ≤ g) (hμ : μ ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    1 - (g - 1) * Real.pi ≤ partialCoord 0 (sinContrastMap g μ) (fun _ => y) := by
  rw [partialCoord_sinContrastMap]
  have harg : Real.pi * y ∈ Icc (0 : ℝ) Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le hy.1, by nlinarith [Real.pi_pos, hy.2]⟩
  have hsin0 : 0 ≤ Real.sin (Real.pi * y) := Real.sin_nonneg_of_mem_Icc harg
  have hsub_abs : |y - μ| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hμ.1, hμ.2]
  have hcos_abs : |Real.cos (Real.pi * y)| ≤ 1 := Real.abs_cos_le_one _
  have hprod : -Real.pi ≤ (y - μ) * (Real.pi * Real.cos (Real.pi * y)) := by
    have habs : |(y - μ) * (Real.pi * Real.cos (Real.pi * y))| ≤ Real.pi := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      calc |y - μ| * (Real.pi * |Real.cos (Real.pi * y)|)
          ≤ 1 * (Real.pi * 1) := mul_le_mul hsub_abs
            (mul_le_mul_of_nonneg_left hcos_abs Real.pi_pos.le)
            (by positivity) zero_le_one
        _ = Real.pi := by ring
    exact (abs_le.mp habs).1
  have hsum : -Real.pi ≤ Real.sin (Real.pi * y) + (y - μ) * (Real.pi * Real.cos (Real.pi * y)) :=
    by linarith
  have hterm := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ g - 1)
  linarith

private theorem paralinearizationError_sinContrastMap_eq {n : ℕ} (g μ : ℝ)
    (L : Lp ℝ ∞ (torusMeasure n)) :
    paralinearizationError (sinContrastMap g μ) (contDiff_sinContrastMap g μ) (fun _ => L) =
      compDist (sinContrastMap g μ) (contDiff_sinContrastMap g μ).continuous (fun _ => L) -
        paraproduct
          (compDist (partialCoord 0 (sinContrastMap g μ))
            (contDiff_partialCoord 0 (contDiff_sinContrastMap g μ)).continuous (fun _ => L))
          (realLpToDist L) := by
  unfold paralinearizationError
  rw [Fin.sum_univ_one]

private theorem norm_const_fin1 {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖(fun _ : Fin 1 => x)‖ = ‖x‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ => le_rfl)
    (norm_le_pi_norm (fun _ : Fin 1 => x) 0)

/-- **Bony Paralinearization of Perceptual Contrast Normalization**
(label `thm:botge-contrast-paralinearization`):
applies Analysis Book Three's Bony paralinearization and Moser composition theorem to the
smooth sine-tapered contrast curve `contrastCurve sinWindow g μ`, combining explicit symbol
ellipticity (`1 - (g - 1) π > 0` for `(g - 1) π < 1`) with `B^s_{p,q}` edge-regularity
preservation and a strictly smoother `B^{s+r}_{p,q}` paralinearization remainder. -/
theorem thm_botge_contrast_paralinearization (n : ℕ) (g μ : ℝ)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    -- (1) Smoothness & endpoint vanishing
    (ContDiff ℝ (⊤ : ℕ∞) (sinContrastMap g μ) ∧ sinContrastMap g μ 0 = 0) ∧
    -- (2) Explicit derivative symbol & uniform ellipticity lower bound
    ((∀ y : Fin 1 → ℝ,
        partialCoord 0 (sinContrastMap g μ) y =
          1 + (g - 1) *
            (Real.sin (Real.pi * y 0) + (y 0 - μ) * (Real.pi * Real.cos (Real.pi * y 0)))) ∧
      (1 ≤ g → μ ∈ Icc (0 : ℝ) 1 → ∀ y ∈ Icc (0 : ℝ) 1,
        1 - (g - 1) * Real.pi ≤ partialCoord 0 (sinContrastMap g μ) (fun _ => y)) ∧
      (1 ≤ g → (g - 1) * Real.pi < 1 → μ ∈ Icc (0 : ℝ) 1 →
        0 < 1 - (g - 1) * Real.pi ∧
        ∀ L : Lp ℝ ∞ (torusMeasure n),
          (∀ᵐ x ∂(torusMeasure n), (L : Torus n → ℝ) x ∈ Icc (0 : ℝ) 1) →
          ∀ᵐ x ∂(torusMeasure n),
            1 - (g - 1) * Real.pi ≤
              partialCoord 0 (sinContrastMap g μ) (fun _ => (L : Torus n → ℝ) x))) ∧
    -- (3) Moser Besov composition regularity (`B^s_{p,q} ∩ L^∞ → B^s_{p,q}`)
    (∃ C_moser : ℝ → ℝ, Monotone C_moser ∧ (∀ R, 0 ≤ C_moser R) ∧
      ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (L : Lp ℝ ∞ (torusMeasure n)),
        besovNorm s p q
            (compDist (sinContrastMap g μ) (contDiff_sinContrastMap g μ).continuous
              (fun _ => L)) ≤
          ENNReal.ofReal (C_moser ‖L‖) * besovNorm s p q (realLpToDist L) ∧
        (MemBesov s p q (realLpToDist L) →
          MemBesov s p q
            (compDist (sinContrastMap g μ) (contDiff_sinContrastMap g μ).continuous
              (fun _ => L)))) ∧
    -- (4) Bony paralinearization with exact `s + r` regularity gain
    (∃ C_para : ℝ → ℝ, Monotone C_para ∧ (∀ R, 0 ≤ C_para R) ∧
      ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (L : Lp ℝ ∞ (torusMeasure n)),
        MemBesov r ∞ ∞ (realLpToDist L) →
        besovNorm (s + r) p q
            (compDist (sinContrastMap g μ) (contDiff_sinContrastMap g μ).continuous (fun _ => L) -
              paraproduct
                (compDist (partialCoord 0 (sinContrastMap g μ))
                  (contDiff_partialCoord 0 (contDiff_sinContrastMap g μ)).continuous (fun _ => L))
                (realLpToDist L)) ≤
          ENNReal.ofReal (C_para (besovNorm r ∞ ∞ (realLpToDist L)).toReal) *
            besovNorm s p q (realLpToDist L) ∧
        (MemBesov s p q (realLpToDist L) →
          MemBesov (s + r) p q
            (compDist (sinContrastMap g μ) (contDiff_sinContrastMap g μ).continuous (fun _ => L) -
              paraproduct
                (compDist (partialCoord 0 (sinContrastMap g μ))
                  (contDiff_partialCoord 0 (contDiff_sinContrastMap g μ)).continuous (fun _ => L))
                (realLpToDist L)))) := by
  obtain ⟨⟨C_para, hCp_mono, hCp_nn, hCp⟩, ⟨C_moser, hCm_mono, hCm_nn, hCm⟩⟩ :=
    thm_bony_paralinearization (n := n) (d := 1)
      (contDiff_sinContrastMap g μ) (sinContrastMap_zero g μ) hs hr
  refine ⟨⟨contDiff_sinContrastMap g μ, sinContrastMap_zero g μ⟩,
    ⟨partialCoord_sinContrastMap g μ,
      fun hg hμ _ hy => partialCoord_sinContrastMap_ge hg hμ hy,
      fun hg hg_pi hμ => ⟨by linarith, fun L hL => by
        filter_upwards [hL] with x hx
        exact partialCoord_sinContrastMap_ge hg hμ hx⟩⟩,
    ⟨C_moser, hCm_mono, hCm_nn, fun {p q} _ _ L => by
      have h := hCm (p := p) (q := q) (fun _ => L)
      rw [Fin.sum_univ_one, norm_const_fin1] at h
      exact ⟨h.1, fun hL => h.2 fun _ => hL⟩⟩,
    ⟨C_para, hCp_mono, hCp_nn, fun {p q} _ _ L hLr => by
      have h := hCp (p := p) (q := q) (fun _ => L) (fun _ => hLr)
      rw [paralinearizationError_sinContrastMap_eq, Fin.sum_univ_one] at h
      have hzy : vecZygmundNorm r (fun _ : Fin 1 => L) =
          (besovNorm r ∞ ∞ (realLpToDist L)).toReal := by
        unfold vecZygmundNorm
        rw [Fin.sum_univ_one]
      rw [hzy] at h
      exact ⟨h.1, fun hL => h.2 fun _ => hL⟩⟩⟩

end BotgeTheoremLean
