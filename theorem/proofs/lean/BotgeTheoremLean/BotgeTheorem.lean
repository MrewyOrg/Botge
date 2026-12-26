/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeTheoremLean.OverlayCore

/-!
# The Botge Theorem (`thm:botge-theorem`)

Establishes the complete multi-scale `(base, overlay)` Botge Theorem on `𝕋ⁿ = UnitAddTorus (Fin n)`
atop `BotgeAnalysis3Lean.Core.CalderonMellin`:

* **Mellin–unitary-flow duality & strong convergence** for `botgeComposeTorus`.
* **Endpoint and swap laws**: transparent overlay (`α_o = 0`), opaque overlay (`α_o = 1`),
  self-overlay (`o = b`), and swap duality `(b, o) ↦ (o, b) ↔ α_o ↦ 1 - α_o`.
* **Sharp `√2` energy stability law**:
  `‖ℬ_ψ^{α_o}(b, o)‖_{L²}² ≤ c₀ ‖b‖_{L²}² + c₁ ‖o‖_{L²}² ≤ ‖b‖_{L²}² + ‖o‖_{L²}²`.
* **Exact flat-vs-multi-scale dichotomy**: for every admissible `ψ`, multi-scale compositing
  equals flat pixel compositing (projected onto `(ker L)ᗮ`) for all `(b, o)` if and only if
  `α_o` is almost everywhere constant.
* **Iterated channel ergodic pinching**: `(Φ_{ψ,L}^m M_{α_o}) v → 𝒫_L(M_{α_o}) v` strongly.
* **Capstone theorem `thm_botge_theorem`** bundled with the unit-energy witness `unitHeatWavelet`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace
open Filter Topology MeasureTheory Set
open BotgeAnalysis3Lean.Core

namespace BotgeTheoremLean

/-! ### Sharp `√2` energy stability law -/

/-- Pointwise convexity identity for Porter–Duff alpha blending in `ℂ`:
for `0 ≤ t ≤ 1`, `‖(1 - t) z + t w‖² ≤ (1 - t) ‖z‖² + t ‖w‖²`. -/
private theorem norm_sq_convex_combo_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z w : ℂ) :
    ‖((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w‖ ^ 2 ≤ (1 - t) * ‖z‖ ^ 2 + t * ‖w‖ ^ 2 := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hre : ‖((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w‖ ^ 2 =
      (1 - t) ^ 2 * ‖z‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 + 2 * (1 - t) * t * (z * conj w).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have hcross : (((1 - t : ℝ) : ℂ) * z * conj ((t : ℂ) * w)).re =
        (1 - t) * t * (z * conj w).re := by
      simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hcross]; ring
  have hdiff : 0 ≤ ‖z - w‖ ^ 2 := sq_nonneg _
  have hsub : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * conj w).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hid : (1 - t) * ‖z‖ ^ 2 + t * ‖w‖ ^ 2 -
      ‖((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w‖ ^ 2 = (1 - t) * t * ‖z - w‖ ^ 2 := by
    rw [hre, hsub]; ring
  have hnn : 0 ≤ (1 - t) * t * ‖z - w‖ ^ 2 := mul_nonneg (mul_nonneg h1t ht0) hdiff
  linarith

/-- Pointwise `L²` energy bound for toroidal Porter–Duff compositing. -/
theorem norm_sq_porterDuffTorus_le {n : ℕ} (α : OpacityMask n) {c₀ c₁ : ℝ}
    (h₀ : ∀ᵐ x ∂(volume : Measure (Torus n)), 1 - α.toFun x ≤ c₀)
    (h₁ : ∀ᵐ x ∂(volume : Measure (Torus n)), α.toFun x ≤ c₁)
    (b o : TorusL2 n) :
    ‖porterDuffTorus α b o‖ ^ 2 ≤ c₀ * ‖b‖ ^ 2 + c₁ * ‖o‖ ^ 2 := by
  have hnorm_sq : ∀ f : TorusL2 n, ‖f‖ ^ 2 = ∫ x : Torus n, ‖f x‖ ^ 2 := by
    intro f
    have h := congrArg Complex.re (L2.inner_def f f)
    have hL : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) f
    have hR : (∫ x : Torus n, ⟪f x, f x⟫_ℂ).re = ∫ x : Torus n, ‖f x‖ ^ 2 := by
      have hre := ContinuousLinearMap.integral_comp_comm Complex.reCLM
        (L2.integrable_inner f f)
      change Complex.reCLM (∫ x : Torus n, ⟪f x, f x⟫_ℂ) = _
      rw [← hre]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (f x)
    rw [← hL, h, hR]
  have hsq_int : ∀ f : TorusL2 n, Integrable (fun x : Torus n => ‖f x‖ ^ 2) :=
    fun f => (Lp.memLp f).integrable_norm_pow two_ne_zero
  rw [hnorm_sq (porterDuffTorus α b o), hnorm_sq b, hnorm_sq o,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hsq_int b).const_mul c₀) ((hsq_int o).const_mul c₁)]
  refine integral_mono_ae (hsq_int _)
    (((hsq_int b).const_mul c₀).add ((hsq_int o).const_mul c₁)) ?_
  filter_upwards [coeFn_porterDuffTorus α b o, α.ae_mem_Icc, h₀, h₁] with x hpd hα hle0 hle1
  rw [hpd]
  have hconv := norm_sq_convex_combo_le hα.1 hα.2 (b x) (o x)
  exact hconv.trans (add_le_add
    (mul_le_mul_of_nonneg_right hle0 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)))

/-- **Sharp `√2` energy stability law** for the multi-scale Botge operator:
`‖ℬ_ψ^{α_o}(b, o)‖² ≤ c₀ ‖b‖² + c₁ ‖o‖²` whenever `1 - α_o ≤ c₀` and `α_o ≤ c₁` a.e. -/
theorem botgeComposeTorus_energy_sq_le {n : ℕ} (ψ : AdmissibleWavelet) (α : OpacityMask n)
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (h₀ : ∀ᵐ x ∂(volume : Measure (Torus n)), 1 - α.toFun x ≤ c₀)
    (h₁ : ∀ᵐ x ∂(volume : Measure (Torus n)), α.toFun x ≤ c₁)
    (b o : TorusL2 n) :
    ‖botgeComposeTorus ψ α b o‖ ^ 2 ≤ c₀ * ‖b‖ ^ 2 + c₁ * ‖o‖ ^ 2 := by
  let R : ℝ := Real.sqrt (c₀ * ‖b‖ ^ 2 + c₁ * ‖o‖ ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hnorm_le : ‖botgeComposeTorus ψ α b o‖ ≤ R := by
    rw [botgeComposeTorus, botgeCompose_eq_mellin_integral]
    calc ‖∫ ω : ℝ, mellinDensity ψ ω •
            imagPowOp (torusFourierBasis n) torusFreqNorm ω
              (porterDuffOp (maskMulOp α)
                (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) b)
                (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) o))‖
        ≤ ∫ ω : ℝ, ‖mellinDensity ψ ω •
            imagPowOp (torusFourierBasis n) torusFreqNorm ω
              (porterDuffOp (maskMulOp α)
                (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) b)
                (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) o))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω : ℝ, mellinDensity ψ ω * R := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_mellinDensity ψ).mul_const R) (Eventually.of_forall fun ω => ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (mellinDensity_nonneg ψ ω)]
          refine mul_le_mul_of_nonneg_left ?_ (mellinDensity_nonneg ψ ω)
          have hu_le : ‖imagPowOp (torusFourierBasis n) torusFreqNorm ω
              (porterDuffOp (maskMulOp α)
                (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) b)
                (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) o))‖ ≤
              ‖porterDuffTorus α
                (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) b)
                (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) o)‖ := by
            calc _ ≤ ‖imagPowOp (torusFourierBasis n) torusFreqNorm ω‖ *
                    ‖porterDuffTorus α
                      (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) b)
                      (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) o)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * ‖porterDuffTorus α
                      (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) b)
                      (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) o)‖ :=
                  mul_le_mul_of_nonneg_right
                    (norm_imagPowOp_le (torusFourierBasis n) torusFreqNorm ω) (norm_nonneg _)
              _ = _ := one_mul _
          have hpd_sq : ‖porterDuffTorus α
              (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) b)
              (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) o)‖ ^ 2 ≤
              c₀ * ‖b‖ ^ 2 + c₁ * ‖o‖ ^ 2 := by
            have h1 := norm_sq_porterDuffTorus_le α h₀ h₁
              (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) b)
              (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) o)
            have hb : ‖imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) b‖ ≤ ‖b‖ := by
              calc _ ≤ ‖imagPowOp (torusFourierBasis n) torusFreqNorm (-ω)‖ * ‖b‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right
                    (norm_imagPowOp_le (torusFourierBasis n) torusFreqNorm (-ω)) (norm_nonneg b)
                _ = ‖b‖ := one_mul _
            have ho : ‖imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) o‖ ≤ ‖o‖ := by
              calc _ ≤ ‖imagPowOp (torusFourierBasis n) torusFreqNorm (-ω)‖ * ‖o‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ 1 * ‖o‖ := mul_le_mul_of_nonneg_right
                    (norm_imagPowOp_le (torusFourierBasis n) torusFreqNorm (-ω)) (norm_nonneg o)
                _ = ‖o‖ := one_mul _
            exact h1.trans (add_le_add
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hc₀)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ho 2) hc₁))
          have hpd_le : ‖porterDuffTorus α
              (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) b)
              (imagPowOp (torusFourierBasis n) torusFreqNorm (-ω) o)‖ ≤ R := by
            have hsq : R ^ 2 = c₀ * ‖b‖ ^ 2 + c₁ * ‖o‖ ^ 2 :=
              Real.sq_sqrt (by positivity [norm_nonneg b, norm_nonneg o])
            exact le_of_sq_le_sq (by rw [hsq]; exact hpd_sq) hR_nn
          exact hu_le.trans hpd_le
      _ = (∫ ω : ℝ, mellinDensity ψ ω) * R := integral_mul_const _ _
      _ = R := by rw [integral_mellinDensity, one_mul]
  calc ‖botgeComposeTorus ψ α b o‖ ^ 2
      ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = c₀ * ‖b‖ ^ 2 + c₁ * ‖o‖ ^ 2 :=
        Real.sq_sqrt (by positivity [norm_nonneg b, norm_nonneg o])

/-- Unit-mask corollary: `‖ℬ_ψ^{α_o}(b, o)‖² ≤ ‖b‖² + ‖o‖²`. -/
theorem botgeComposeTorus_energy_sq_le_sum {n : ℕ} (ψ : AdmissibleWavelet) (α : OpacityMask n)
    (b o : TorusL2 n) :
    ‖botgeComposeTorus ψ α b o‖ ^ 2 ≤ ‖b‖ ^ 2 + ‖o‖ ^ 2 := by
  have h := botgeComposeTorus_energy_sq_le ψ α zero_le_one zero_le_one
    (by filter_upwards [α.ae_mem_Icc] with x hx; linarith)
    (by filter_upwards [α.ae_mem_Icc] with x hx; exact hx.2) b o
  simpa using h

/-! ### Exact flat-vs-multi-scale dichotomy on `𝕋ⁿ` -/

/-- If `α_o` is a.e. constant, `maskMulOp α` is scalar multiplication by `(c : ℂ)`. -/
private theorem maskMulOp_eq_smul_id_of_ae_const {n : ℕ} (α : OpacityMask n) {c : ℝ}
    (hc : ∀ᵐ x ∂(volume : Measure (Torus n)), α.toFun x = c) :
    maskMulOp α = (c : ℂ) • ContinuousLinearMap.id ℂ (TorusL2 n) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_maskMulOp α f, hc,
    Lp.coeFn_smul (c : ℂ) f] with x hmul hx hsm
  rw [hmul, hx]
  exact (hsm.trans (by simp [smul_eq_mul])).symm

/-- **Exact flat-vs-multi-scale dichotomy** (mean-zero formulation):
for every admissible wavelet `ψ` and opacity field `α_o`, multi-scale compositing agrees with
flat pixel compositing on `(ker L)ᗮ` for all `(b, o)` if and only if `α_o` is a.e. constant. -/
theorem botgeComposeTorus_eq_flat_iff_ae_const {n : ℕ} (ψ : AdmissibleWavelet)
    (α : OpacityMask n) :
    (∀ b o : TorusL2 n,
        botgeComposeTorus ψ α b o =
          kerPerpProj (torusFourierBasis n) torusFreqNorm
            (porterDuffTorus α
              (kerPerpProj (torusFourierBasis n) torusFreqNorm b)
              (kerPerpProj (torusFourierBasis n) torusFreqNorm o))) ↔
      ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure (Torus n)), α.toFun x = c := by
  let hB := torusFourierBasis n
  let P := kerPerpProj hB torusFreqNorm
  constructor
  · intro heq
    have hchan : calderonChannel hB torusFreqNorm ψ (maskMulOp α) =
        P.comp ((maskMulOp α).comp P) := by
      refine ContinuousLinearMap.ext fun o => ?_
      have h0 := heq 0 o
      simp only [botgeComposeTorus, botgeCompose, map_zero, zero_add,
        porterDuffTorus, porterDuffOp_apply, sub_zero] at h0
      exact h0
    have hoff := ((calderonChannel_fixed_iff hB torusFreqNorm torusFreqNorm_nonneg ψ
      (maskMulOp α)).2.2.mp
      ((calderonChannel_fixed_iff hB torusFreqNorm torusFreqNorm_nonneg ψ
        (maskMulOp α)).2.1.mp
        ((calderonChannel_fixed_iff hB torusFreqNorm torusFreqNorm_nonneg ψ
          (maskMulOp α)).1.mp hchan)))
    have hcoeff_zero : ∀ m : Fin n → ℤ, m ≠ 0 → hB.repr α.toL2 m = 0 := by
      intro m hm
      have hm_pos : 0 < torusFreqNorm m := (torusFreqNorm_pos_iff m).mpr hm
      have h2m_pos : 0 < torusFreqNorm (2 • m) := by
        rw [torusFreqNorm_two_smul]; linarith
      have hne : torusFreqNorm (2 • m) ≠ torusFreqNorm m := by
        rw [torusFreqNorm_two_smul]; linarith
      have hmat := hoff (2 • m) m h2m_pos hm_pos hne
      have hdiff : (m - 2 • m : Fin n → ℤ) = -m := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply]; ring
      rw [maskMulOp_matrix, hdiff] at hmat
      have hrepr : hB.repr α.toL2 m =
          ∫ x : Torus n, UnitAddTorus.mFourier (-m) x * (α.toFun x : ℂ) := by
        rw [hB.repr_apply_apply, coe_torusFourierBasis, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_torusFourierLp n m, α.coeFn_toL2] with x hx hα
        rw [hx, hα, RCLike.inner_apply, ← UnitAddTorus.mFourier_neg, mul_comm]
      rw [hrepr]
      exact hmat
    let cC : ℂ := hB.repr α.toL2 0
    have hL2_eq : α.toL2 = cC • torusFourierLp n 0 := by
      apply hB.repr.injective
      ext m
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        show torusFourierLp n 0 = hB 0 by rw [coe_torusFourierBasis],
        hB.repr_self]
      by_cases hm : m = 0
      · subst hm; simp [cC, lp.single_apply]
      · simp [hcoeff_zero m hm, lp.single_apply, hm]
    refine ⟨cC.re, ?_⟩
    have hcoe : (fun x : Torus n => (α.toFun x : ℂ)) =ᵐ[volume] fun _ => cC := by
      filter_upwards [α.coeFn_toL2, coeFn_torusFourierLp n 0,
        Lp.coeFn_smul cC (torusFourierLp n 0)] with x hα h0 hsm
      rw [← hα, hL2_eq, hsm, Pi.smul_apply, h0, UnitAddTorus.mFourier_zero,
        ContinuousMap.one_apply, smul_eq_mul, mul_one]
    filter_upwards [hcoe] with x hx
    exact_mod_cast congrArg Complex.re hx
  · rintro ⟨c, hc⟩ b o
    have hM := maskMulOp_eq_smul_id_of_ae_const α hc
    have hchan_id := calderonChannel_id hB torusFreqNorm torusFreqNorm_nonneg ψ
    change botgeCompose hB torusFreqNorm ψ (maskMulOp α) b o =
      P (porterDuffOp (maskMulOp α) (P b) (P o))
    rw [hM, botgeCompose_eq_base_add_diff hB torusFreqNorm torusFreqNorm_nonneg,
      map_smul, hchan_id, porterDuffOp_eq_base_add_diff]
    simp only [smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, map_sub]
    rw [show P (P b) = P b from congrFun (congrArg DFunLike.coe (kerPerpProj_idem hB _)) b,
      show P (P o) = P o from congrFun (congrArg DFunLike.coe (kerPerpProj_idem hB _)) o]

/-! ### Iterated ergodic pinching on `𝕋ⁿ` -/

/-- Strong convergence of iterated Botge mask averaging to the equal-frequency pinching
`𝒫_L(M_{α_o})`. -/
theorem botgeMask_iter_tendsto_spectralPinch {n : ℕ} (ψ : AdmissibleWavelet)
    (α : OpacityMask n) (v : TorusL2 n) :
    Tendsto (fun m : ℕ =>
        ((calderonChannel (torusFourierBasis n) torusFreqNorm ψ)^[m] (maskMulOp α)) v)
      atTop (𝓝 (spectralPinch (torusFourierBasis n) torusFreqNorm (maskMulOp α) v)) :=
  calderonChannel_iter_tendsto_spectralPinch (torusFourierBasis n) torusFreqNorm ψ (maskMulOp α) v

/-! ### Capstone theorem (`thm:botge-theorem`) -/

/-- **The Botge Theorem** (label `thm:botge-theorem`):
unifies multi-scale `(base, overlay)` compositing on `L²(𝕋ⁿ, ℂ)` with Mellin unitary-flow
duality, endpoint and swap symmetries, sharp `√2` energy stability, the exact
flat-vs-multi-scale dichotomy, iterated ergodic pinching, and the unit-energy witness
`unitHeatWavelet`. -/
theorem thm_botge_theorem (n : ℕ) (ψ : UnitWavelet) (α : OpacityMask n) :
    let hB := torusFourierBasis n
    let P := kerPerpProj hB torusFreqNorm
    let M := maskMulOp α
    let ψ₀ := ψ.toAdmissibleWavelet
    -- (1) Unit-energy Mellin–unitary-flow duality & strong scale convergence
    (calderonConst ψ₀ = 1 ∧
      (∀ b o : TorusL2 n,
        botgeComposeTorus ψ₀ α b o =
          ∫ ω : ℝ, mellinDensity ψ₀ ω •
            imagPowOp hB torusFreqNorm ω
              (porterDuffTorus α
                (imagPowOp hB torusFreqNorm (-ω) b)
                (imagPowOp hB torusFreqNorm (-ω) o))) ∧
      (∀ u b o : TorusL2 n,
        ∫ t in Ioi (0 : ℝ), t⁻¹ •
            ⟪psiOp hB torusFreqNorm ψ₀ t u,
              porterDuffTorus α (psiOp hB torusFreqNorm ψ₀ t b)
                (psiOp hB torusFreqNorm ψ₀ t o)⟫_ℂ =
          ⟪u, botgeComposeTorus ψ₀ α b o⟫_ℂ) ∧
      (∀ b o : TorusL2 n,
        Tendsto (fun N : ℕ => botgeComposeTorusTrunc ψ₀ α ((N + 1 : ℝ)⁻¹) (N + 1) b o)
          atTop (𝓝 (botgeComposeTorus ψ₀ α b o)))) ∧
    -- (2) Endpoint recovery & swap symmetry
    ((∀ b o : TorusL2 n, botgeCompose hB torusFreqNorm ψ₀ 0 b o = P b) ∧
      (∀ b o : TorusL2 n,
        botgeCompose hB torusFreqNorm ψ₀ (ContinuousLinearMap.id ℂ (TorusL2 n)) b o = P o) ∧
      (∀ b : TorusL2 n, botgeComposeTorus ψ₀ α b b = P b) ∧
      (∀ b o : TorusL2 n,
        botgeComposeTorus ψ₀ α o b =
          botgeCompose hB torusFreqNorm ψ₀ (ContinuousLinearMap.id ℂ (TorusL2 n) - M) b o)) ∧
    -- (3) Sharp √2 energy stability law
    ((∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 ≤ c₁ →
        (∀ᵐ x ∂(volume : Measure (Torus n)), 1 - α.toFun x ≤ c₀) →
        (∀ᵐ x ∂(volume : Measure (Torus n)), α.toFun x ≤ c₁) →
        ∀ b o : TorusL2 n,
          ‖botgeComposeTorus ψ₀ α b o‖ ^ 2 ≤ c₀ * ‖b‖ ^ 2 + c₁ * ‖o‖ ^ 2) ∧
      (∀ b o : TorusL2 n, ‖botgeComposeTorus ψ₀ α b o‖ ^ 2 ≤ ‖b‖ ^ 2 + ‖o‖ ^ 2)) ∧
    -- (4) Exact flat-vs-multi-scale dichotomy
    ((∀ b o : TorusL2 n,
        botgeComposeTorus ψ₀ α b o = P (porterDuffTorus α (P b) (P o))) ↔
      ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure (Torus n)), α.toFun x = c) ∧
    -- (5) Iterated channel ergodic pinching
    (∀ v : TorusL2 n,
      Tendsto (fun m : ℕ => ((calderonChannel hB torusFreqNorm ψ₀)^[m] M) v)
        atTop (𝓝 (spectralPinch hB torusFreqNorm M v))) ∧
    -- (6) Unit-energy non-vacuity witness
    calderonConst unitHeatWavelet.toAdmissibleWavelet = 1 :=
  ⟨⟨ψ.unit_energy,
      fun b o => botgeCompose_eq_mellin_integral _ _ _ _ b o,
      fun u b o => by
        simpa [botgeComposeTorus, porterDuffTorus, ψ.unit_energy] using
          botgeCompose_weak_duality (torusFourierBasis n) torusFreqNorm torusFreqNorm_nonneg
            ψ.toAdmissibleWavelet (maskMulOp α) u b o,
      fun b o => botgeCompose_strong_convergence _ _ torusFreqNorm_nonneg _ _ b o⟩,
    ⟨fun b o => botgeCompose_zero_mask _ _ torusFreqNorm_nonneg _ b o,
      fun b o => botgeCompose_one_mask _ _ torusFreqNorm_nonneg _ b o,
      fun b => botgeCompose_self _ _ torusFreqNorm_nonneg _ _ b,
      fun b o => botgeCompose_swap _ _ _ _ b o⟩,
    ⟨fun _ _ hc₀ hc₁ h₀ h₁ b o => botgeComposeTorus_energy_sq_le _ α hc₀ hc₁ h₀ h₁ b o,
      fun b o => botgeComposeTorus_energy_sq_le_sum _ α b o⟩,
    botgeComposeTorus_eq_flat_iff_ae_const _ α,
    botgeMask_iter_tendsto_spectralPinch _ α,
    calderonConst_unitHeatWavelet⟩

end BotgeTheoremLean
