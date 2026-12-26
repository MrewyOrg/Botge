/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.CalderonMellin
public import BotgeAnalysis3Lean.Core.YoungMinkowski
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Botge Theorem Core: Porter–Duff `(base, overlay)` Compositing on `𝕋ⁿ`

Defines the multi-scale Porter–Duff `(base, overlay)` compositing operator underlying the
Botge Theorem, both abstractly on a complex Hilbert space `H` (reusing
`BotgeAnalysis3Lean.Core.CalderonMellin`) and concretely on `L²(𝕋ⁿ, ℂ)`:

* `UnitWavelet` and the canonical unit-energy witness `unitHeatWavelet` (`C_ψ = 1`).
* Abstract `porterDuffOp`, `botgeCompose`, and `botgeComposeTrunc`, with Mellin–unitary-flow
  duality, weak scale-integral duality, strong truncation convergence, endpoint laws, and swap
  symmetry.
* Global-`volume` orthonormal Fourier basis `torusFourierBasis` on `𝕋ⁿ = UnitAddTorus (Fin n)`
  (free of Mathlib's local Haar instance diamond), frequency norm `torusFreqNorm`, `OpacityMask`,
  multiplication operator `maskMulOp`, and toroidal specializations `porterDuffTorus`,
  `botgeComposeTorus`, and `botgeComposeTorusTrunc`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace
open Filter Topology MeasureTheory Set
open BotgeAnalysis3Lean.Core

namespace BotgeTheoremLean

/-! ### Unit-energy admissible wavelets -/

/-- An admissible spectral wavelet normalized to unit Calderón energy `C_ψ = 1`. -/
structure UnitWavelet extends AdmissibleWavelet where
  /-- Unit Calderón energy `∫₀^∞ ‖ψ(t)‖² dt / t = 1`. -/
  unit_energy : calderonConst toAdmissibleWavelet = 1

/-- Canonical unit-energy heat wavelet `ψ(t) = 2 t e^{-t}` on `(0, ∞)` (`C_ψ = 1`). -/
def unitHeatWavelet : UnitWavelet where
  toFun t := (2 : ℂ) * heatWavelet.toFun t
  map_zero := by simp [heatWavelet.map_zero]
  continuousOn_pos := continuousOn_const.mul heatWavelet.continuousOn_pos
  bound := 2 * heatWavelet.bound
  bound_nonneg := mul_nonneg (by norm_num) heatWavelet.bound_nonneg
  norm_le t ht := by
    rw [norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (heatWavelet.norm_le t ht) (by norm_num)
  integrable_log := heatWavelet.integrable_log.const_mul (2 : ℂ)
  admissible_pos := by
    have heq : (fun u : ℝ => ‖(2 : ℂ) * heatWavelet.toFun (Real.exp u)‖ ^ 2) =
        fun u : ℝ => 4 * ‖heatWavelet.toFun (Real.exp u)‖ ^ 2 := by
      funext u; rw [norm_mul, Complex.norm_ofNat, mul_pow]; norm_num
    rw [heq, integral_const_mul]
    linarith [heatWavelet.admissible_pos]
  unit_energy := by
    rw [calderonConst]
    have heq : (fun t : ℝ => t⁻¹ * ‖(2 : ℂ) * heatWavelet.toFun t‖ ^ 2) =
        fun t : ℝ => 4 * (t⁻¹ * ‖heatWavelet.toFun t‖ ^ 2) := by
      funext t; rw [norm_mul, Complex.norm_ofNat, mul_pow]; ring
    change ∫ t in Ioi (0 : ℝ), t⁻¹ * ‖(2 : ℂ) * heatWavelet.toFun t‖ ^ 2 = 1
    rw [heq, integral_const_mul, ← calderonConst, calderonConst_heatWavelet]
    norm_num

theorem calderonConst_unitHeatWavelet : calderonConst unitHeatWavelet.toAdmissibleWavelet = 1 :=
  unitHeatWavelet.unit_energy

/-! ### Abstract Porter–Duff `(base, overlay)` compositing operator -/

section AbstractOverlay

variable {ι H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Abstract Porter–Duff `(base, overlay)` composition `b ⊕_M o = (I - M) b + M o`. -/
def porterDuffOp (M : H →L[ℂ] H) (b o : H) : H :=
  (ContinuousLinearMap.id ℂ H - M) b + M o

theorem porterDuffOp_apply (M : H →L[ℂ] H) (b o : H) :
    porterDuffOp M b o = b - M b + M o := by
  simp [porterDuffOp, sub_apply]

theorem porterDuffOp_eq_base_add_diff (M : H →L[ℂ] H) (b o : H) :
    porterDuffOp M b o = b + M (o - b) := by
  simp [porterDuffOp, sub_apply, map_sub]; abel

theorem porterDuffOp_zero_mask (b o : H) :
    porterDuffOp (0 : H →L[ℂ] H) b o = b := by
  simp [porterDuffOp]

theorem porterDuffOp_one_mask (b o : H) :
    porterDuffOp (ContinuousLinearMap.id ℂ H) b o = o := by
  simp [porterDuffOp]

theorem porterDuffOp_self (M : H →L[ℂ] H) (b : H) :
    porterDuffOp M b b = b := by
  rw [porterDuffOp_eq_base_add_diff, sub_self, map_zero, add_zero]

theorem porterDuffOp_swap (M : H →L[ℂ] H) (b o : H) :
    porterDuffOp M o b = porterDuffOp (ContinuousLinearMap.id ℂ H - M) b o := by
  simp [porterDuffOp, sub_apply]; abel

/-- Multi-scale Botge `(base, overlay)` compositing operator
`ℬ_{ψ,L}^M(b, o) = Φ_{ψ,L}(I - M) b + Φ_{ψ,L}(M) o`. -/
def botgeCompose (hB : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (M : H →L[ℂ] H) (b o : H) : H :=
  calderonChannel hB lam ψ (ContinuousLinearMap.id ℂ H - M) b +
    calderonChannel hB lam ψ M o

/-- Truncated multi-scale Botge Bochner integral
`C_ψ⁻¹ ∫_ε^R ψ(tL)* (ψ(tL) b ⊕_M ψ(tL) o) dt / t`. -/
def botgeComposeTrunc [CompleteSpace H] (hB : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (M : H →L[ℂ] H) (ε R : ℝ) (b o : H) : H :=
  ((calderonConst ψ : ℂ)⁻¹) •
    ∫ t in Icc ε R, t⁻¹ • (psiOp hB lam ψ t).adjoint
      (porterDuffOp M (psiOp hB lam ψ t b) (psiOp hB lam ψ t o))

/-- **Mellin unitary-flow representation** of the Botge operator:
`ℬ_{ψ,L}^M(b, o) = ∫_{-∞}^{∞} ρ_ψ(ω) L^{iω} (L^{-iω} b ⊕_M L^{-iω} o) dω`. -/
theorem botgeCompose_eq_mellin_integral (hB : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (M : H →L[ℂ] H) (b o : H) :
    botgeCompose hB lam ψ M b o =
      ∫ ω : ℝ, mellinDensity ψ ω •
        imagPowOp hB lam ω
          (porterDuffOp M (imagPowOp hB lam (-ω) b) (imagPowOp hB lam (-ω) o)) := by
  rw [botgeCompose, calderonChannel_apply, calderonChannel_apply,
    ← integral_add
      (integrable_mellin_conjugate hB lam ψ (ContinuousLinearMap.id ℂ H - M) b)
      (integrable_mellin_conjugate hB lam ψ M o)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [porterDuffOp, map_add, smul_add]

/-- **Weak Calderón–Mellin duality** for the Botge `(base, overlay)` operator. -/
theorem botgeCompose_weak_duality [CompleteSpace H] (hB : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : AdmissibleWavelet) (M : H →L[ℂ] H) (u b o : H) :
    ((calderonConst ψ : ℂ)⁻¹) *
        ∫ t in Ioi (0 : ℝ), t⁻¹ •
          ⟪psiOp hB lam ψ t u,
            porterDuffOp M (psiOp hB lam ψ t b) (psiOp hB lam ψ t o)⟫_ℂ =
      ⟪u, botgeCompose hB lam ψ M b o⟫_ℂ := by
  have h1 := (calderon_scale_integrable_and_bound hB lam hlam ψ
    (ContinuousLinearMap.id ℂ H - M) u b measurableSet_Ioi Subset.rfl).1
  have h2 := (calderon_scale_integrable_and_bound hB lam hlam ψ M u o
    measurableSet_Ioi Subset.rfl).1
  have hpt : (fun t : ℝ => t⁻¹ • ⟪psiOp hB lam ψ t u,
      porterDuffOp M (psiOp hB lam ψ t b) (psiOp hB lam ψ t o)⟫_ℂ) =
      fun t : ℝ =>
        t⁻¹ • ⟪psiOp hB lam ψ t u, (ContinuousLinearMap.id ℂ H - M) (psiOp hB lam ψ t b)⟫_ℂ +
        t⁻¹ • ⟪psiOp hB lam ψ t u, M (psiOp hB lam ψ t o)⟫_ℂ := by
    funext t; simp [porterDuffOp, inner_add_right, smul_add]
  rw [hpt, integral_add h1 h2, mul_add,
    calderon_weak_duality hB lam hlam ψ (ContinuousLinearMap.id ℂ H - M) u b,
    calderon_weak_duality hB lam hlam ψ M u o,
    botgeCompose, inner_add_right]

/-- Truncated Botge integral splits as the sum of the two truncated Calderón integrals. -/
theorem botgeComposeTrunc_eq_add [CompleteSpace H] (hB : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (M : H →L[ℂ] H) {ε R : ℝ} (hε : 0 < ε) (b o : H) :
    botgeComposeTrunc hB lam ψ M ε R b o =
      calderonTrunc hB lam ψ (ContinuousLinearMap.id ℂ H - M) ε R b +
        calderonTrunc hB lam ψ M ε R o := by
  have hsub : Icc ε R ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hε ht.1
  have h1 : IntegrableOn (fun t : ℝ =>
      t⁻¹ • (psiOp hB lam ψ t).adjoint
        ((ContinuousLinearMap.id ℂ H - M) (psiOp hB lam ψ t b))) (Icc ε R) :=
    ((continuousOn_psiOp_sandwich hB lam ψ (ContinuousLinearMap.id ℂ H - M) b).mono hsub)
      |>.integrableOn_compact isCompact_Icc
  have h2 : IntegrableOn (fun t : ℝ =>
      t⁻¹ • (psiOp hB lam ψ t).adjoint (M (psiOp hB lam ψ t o))) (Icc ε R) :=
    ((continuousOn_psiOp_sandwich hB lam ψ M o).mono hsub)
      |>.integrableOn_compact isCompact_Icc
  rw [botgeComposeTrunc, calderonTrunc, calderonTrunc, ← smul_add, ← integral_add h1 h2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  simp [porterDuffOp, map_add, smul_add]

/-- **Strong convergence** of the truncated Botge Bochner integrals to `botgeCompose`. -/
theorem botgeCompose_strong_convergence [CompleteSpace H] (hB : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : AdmissibleWavelet) (M : H →L[ℂ] H) (b o : H) :
    Tendsto (fun N : ℕ => botgeComposeTrunc hB lam ψ M ((N + 1 : ℝ)⁻¹) (N + 1) b o)
      atTop (𝓝 (botgeCompose hB lam ψ M b o)) := by
  have h1 := calderon_strong_convergence hB lam hlam ψ (ContinuousLinearMap.id ℂ H - M) b
  have h2 := calderon_strong_convergence hB lam hlam ψ M o
  have heq : (fun N : ℕ => botgeComposeTrunc hB lam ψ M ((N + 1 : ℝ)⁻¹) (N + 1) b o) =
      fun N : ℕ =>
        calderonTrunc hB lam ψ (ContinuousLinearMap.id ℂ H - M) ((N + 1 : ℝ)⁻¹) (N + 1) b +
        calderonTrunc hB lam ψ M ((N + 1 : ℝ)⁻¹) (N + 1) o := by
    funext N
    exact botgeComposeTrunc_eq_add hB lam ψ M (by positivity) b o
  rw [heq, botgeCompose]
  exact h1.add h2

/-- Decomposition `ℬ_{ψ,L}^M(b, o) = P₀^⊥ b + Φ_{ψ,L}(M) (o - b)`. -/
theorem botgeCompose_eq_base_add_diff [CompleteSpace H] (hB : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : AdmissibleWavelet) (M : H →L[ℂ] H) (b o : H) :
    botgeCompose hB lam ψ M b o =
      kerPerpProj hB lam b + calderonChannel hB lam ψ M (o - b) := by
  simp only [botgeCompose, map_sub, calderonChannel_id hB lam hlam ψ, sub_apply]
  abel

/-- Transparent overlay (`M = 0`) recovers `P₀^⊥ b`. -/
theorem botgeCompose_zero_mask [CompleteSpace H] (hB : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : AdmissibleWavelet) (b o : H) :
    botgeCompose hB lam ψ (0 : H →L[ℂ] H) b o = kerPerpProj hB lam b := by
  rw [botgeCompose_eq_base_add_diff hB lam hlam, map_zero, zero_apply, add_zero]

/-- Opaque overlay (`M = I`) recovers `P₀^⊥ o`. -/
theorem botgeCompose_one_mask [CompleteSpace H] (hB : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : AdmissibleWavelet) (b o : H) :
    botgeCompose hB lam ψ (ContinuousLinearMap.id ℂ H) b o = kerPerpProj hB lam o := by
  rw [botgeCompose_eq_base_add_diff hB lam hlam, calderonChannel_id hB lam hlam ψ, map_sub]
  abel

/-- Self-overlay (`o = b`) returns `P₀^⊥ b` for every mask `M`. -/
theorem botgeCompose_self [CompleteSpace H] (hB : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : AdmissibleWavelet) (M : H →L[ℂ] H) (b : H) :
    botgeCompose hB lam ψ M b b = kerPerpProj hB lam b := by
  rw [botgeCompose_eq_base_add_diff hB lam hlam, sub_self, map_zero, add_zero]

/-- Swapping `(b, o)` corresponds to inverting the mask `M ↦ I - M`. -/
theorem botgeCompose_swap (hB : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (M : H →L[ℂ] H) (b o : H) :
    botgeCompose hB lam ψ M o b =
      botgeCompose hB lam ψ (ContinuousLinearMap.id ℂ H - M) b o := by
  rw [botgeCompose, botgeCompose, show ContinuousLinearMap.id ℂ H -
    (ContinuousLinearMap.id ℂ H - M) = M by abel, add_comm]

end AbstractOverlay

/-! ### Toroidal specialization on `𝕋ⁿ = UnitAddTorus (Fin n)` -/

/-- Canonical unit `n`-torus `𝕋ⁿ = (ℝ/ℤ)ⁿ`. -/
abbrev Torus (n : ℕ) : Type := UnitAddTorus (Fin n)

/-- Square-integrable complex functions on `𝕋ⁿ` with global normalized Haar probability `volume`.
-/
abbrev TorusL2 (n : ℕ) : Type := Lp ℂ 2 (volume : Measure (Torus n))

/-- The `k`-th Fourier monomial `e_k(x) = ∏_j e^{2π i k_j x_j}` as an element of `L²(𝕋ⁿ, ℂ)`. -/
def torusFourierLp (n : ℕ) (k : Fin n → ℤ) : TorusL2 n :=
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (Torus n)) ℂ (UnitAddTorus.mFourier k)

theorem coeFn_torusFourierLp (n : ℕ) (k : Fin n → ℤ) :
    (torusFourierLp n k : Torus n → ℂ) =ᵐ[volume] UnitAddTorus.mFourier k :=
  ContinuousMap.coeFn_toLp (volume : Measure (Torus n)) (UnitAddTorus.mFourier k)

/-- Orthonormality of `{torusFourierLp n k}` in `L²(𝕋ⁿ, ℂ)` with respect to global `volume`. -/
theorem orthonormal_torusFourier (n : ℕ) : Orthonormal ℂ (torusFourierLp n) := by
  rw [orthonormal_iff_ite]
  intro k ℓ
  have hinner : ⟪torusFourierLp n k, torusFourierLp n ℓ⟫_ℂ =
      ∫ x : Torus n, UnitAddTorus.mFourier (ℓ - k) x := by
    rw [torusFourierLp, torusFourierLp, ContinuousMap.inner_toLp]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, sub_eq_add_neg]
  rw [hinner]
  split_ifs with h
  · subst h
    simp only [sub_self, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, integral_const,
      probReal_univ, one_smul]
  · have hprod : ∫ x : Torus n, UnitAddTorus.mFourier (ℓ - k) x =
        ∏ i : Fin n, ∫ y : UnitAddCircle, fourier (ℓ i - k i) y := by
      simpa [UnitAddTorus.mFourier, Pi.sub_apply] using
        (MeasureTheory.integral_fintype_prod_volume_eq_prod
          (fun (i : Fin n) (y : UnitAddCircle) => fourier (ℓ i - k i) y))
    rw [hprod]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h1d : ∫ y : UnitAddCircle, fourier (ℓ i - k i) y =
        ∫ y : UnitAddCircle, fourier (ℓ i - k i) y ∂AddCircle.haarAddCircle := by
      rw [unitAddCircle_haar_eq_volume]
    rw [h1d]
    have horth := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))) (k i) (ℓ i)
    have hval : ∫ y : UnitAddCircle, fourier (ℓ i - k i) y ∂AddCircle.haarAddCircle =
        ⟪fourierLp (T := (1 : ℝ)) 2 (k i), fourierLp (T := (1 : ℝ)) 2 (ℓ i)⟫_ℂ := by
      rw [ContinuousMap.inner_toLp]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]
    rw [hval, horth, ite_eq_right hi]

/-- Density of the linear span of `{torusFourierLp n k}` in `L²(𝕋ⁿ, ℂ)`. -/
theorem span_torusFourier_closure_eq_top (n : ℕ) :
    (Submodule.span ℂ (range (torusFourierLp n))).topologicalClosure = ⊤ := by
  have hd := (ContinuousMap.toLp_denseRange ℂ (volume : Measure (Torus n)) ℂ
    (p := 2) (by simp)).topologicalClosure_map_submodule
    (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin n))
  rw [Submodule.map_span] at hd
  convert hd using 3
  ext f
  simp [torusFourierLp]

/-- Orthonormal Fourier `HilbertBasis` of `L²(𝕋ⁿ, ℂ)` with respect to global `volume`. -/
def torusFourierBasis (n : ℕ) : HilbertBasis (Fin n → ℤ) ℂ (TorusL2 n) :=
  HilbertBasis.mk (orthonormal_torusFourier n) (span_torusFourier_closure_eq_top n).ge

@[simp]
theorem coe_torusFourierBasis (n : ℕ) : ⇑(torusFourierBasis n) = torusFourierLp n :=
  HilbertBasis.coe_mk _ _

/-- Euclidean frequency norm `|k| = √(∑_i k_i²)` (eigenvalue of `√(-Δ) / (2π)` on `𝕋ⁿ`). -/
def torusFreqNorm {n : ℕ} (k : Fin n → ℤ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (k i : ℝ) ^ 2)

theorem torusFreqNorm_nonneg {n : ℕ} (k : Fin n → ℤ) : 0 ≤ torusFreqNorm k :=
  Real.sqrt_nonneg _

theorem torusFreqNorm_pos_iff {n : ℕ} (k : Fin n → ℤ) : 0 < torusFreqNorm k ↔ k ≠ 0 := by
  rw [torusFreqNorm, Real.sqrt_pos]
  constructor
  · intro h hk
    subst hk; simp at h
  · intro hk
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    have hpos : 0 < (k i : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hi)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i))

theorem torusFreqNorm_two_smul {n : ℕ} (k : Fin n → ℤ) :
    torusFreqNorm (2 • k) = 2 * torusFreqNorm k := by
  rw [torusFreqNorm, torusFreqNorm]
  have hsum : ∑ i : Fin n, ((2 • k) i : ℝ) ^ 2 = 4 * ∑ i : Fin n, (k i : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ((2 • k) i : ℝ) = 2 * (k i : ℝ) := by
      change ((2 * k i : ℤ) : ℝ) = 2 * (k i : ℝ)
      push_cast; rfl
    rw [hi]; ring
  rw [hsum, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- A measurable opacity field `α_o : 𝕋ⁿ → [0, 1]` a.e. (the overlay's alpha channel). -/
structure OpacityMask (n : ℕ) where
  /-- Pointwise opacity field `α_o : 𝕋ⁿ → ℝ`. -/
  toFun : Torus n → ℝ
  /-- Strong measurability with respect to normalized Haar `volume`. -/
  aestronglyMeasurable : AEStronglyMeasurable toFun volume
  /-- Pointwise range `0 ≤ α_o(x) ≤ 1` almost everywhere. -/
  ae_mem_Icc : ∀ᵐ x ∂(volume : Measure (Torus n)), 0 ≤ toFun x ∧ toFun x ≤ 1

/-- Membership of `x ↦ (α x : ℂ) * f x` in `L²(𝕋ⁿ, ℂ)`. -/
theorem memLp_mask_mul {n : ℕ} (α : OpacityMask n) (f : TorusL2 n) :
    MemLp (fun x : Torus n => (α.toFun x : ℂ) * f x) 2 (volume : Measure (Torus n)) := by
  refine (Lp.memLp f).norm.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable α.aestronglyMeasurable).mul
      (Lp.memLp f).aestronglyMeasurable)
  · filter_upwards [α.ae_mem_Icc] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg (f x)) hx.2

/-- Bounded multiplication operator `M_{α_o} : L²(𝕋ⁿ, ℂ) → L²(𝕋ⁿ, ℂ)`. -/
def maskMulOp {n : ℕ} (α : OpacityMask n) : TorusL2 n →L[ℂ] TorusL2 n :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mask_mul α f).toLp (fun x => (α.toFun x : ℂ) * f x)
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mask_mul α (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mask_mul α f).toLp _) ((memLp_mask_mul α g).toLp _),
          (memLp_mask_mul α f).coeFn_toLp, (memLp_mask_mul α g).coeFn_toLp,
          Lp.coeFn_add f g] with x hfg hadd hf hg hfg'
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg', Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply]
        refine Lp.ext ?_
        filter_upwards [(memLp_mask_mul α (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mask_mul α f).toLp _),
          (memLp_mask_mul α f).coeFn_toLp, Lp.coeFn_smul c f] with x hcf hsm hf hcf'
        rw [hcf, hsm, Pi.smul_apply, hf, hcf', Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm] }
    1 (fun f => by
      change ‖(memLp_mask_mul α f).toLp (fun x => (α.toFun x : ℂ) * f x)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      have hmono : eLpNorm (fun x : Torus n => (α.toFun x : ℂ) * f x) 2 volume ≤
          eLpNorm (f : Torus n → ℂ) 2 volume := by
        have hle : ∀ᵐ x ∂(volume : Measure (Torus n)),
            ‖(α.toFun x : ℂ) * f x‖ ≤ ‖f x‖ := by
          filter_upwards [α.ae_mem_Icc] with x hα
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.1]
          exact mul_le_of_le_one_left (norm_nonneg (f x)) hα.2
        exact eLpNorm_mono_ae (memLp_mask_mul α f).aestronglyMeasurable hle
      rwa [← eLpNorm_congr_ae (memLp_mask_mul α f).coeFn_toLp] at hmono)

theorem coeFn_maskMulOp {n : ℕ} (α : OpacityMask n) (f : TorusL2 n) :
    (maskMulOp α f : Torus n → ℂ) =ᵐ[volume] fun x => (α.toFun x : ℂ) * f x :=
  (memLp_mask_mul α f).coeFn_toLp

theorem norm_maskMulOp_le_one {n : ℕ} (α : OpacityMask n) : ‖maskMulOp α‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Fourier matrix entry of `maskMulOp α`. -/
theorem maskMulOp_matrix {n : ℕ} (α : OpacityMask n) (k ℓ : Fin n → ℤ) :
    ⟪torusFourierBasis n k, maskMulOp α (torusFourierBasis n ℓ)⟫_ℂ =
      ∫ x : Torus n,
        UnitAddTorus.mFourier (ℓ - k) x * (α.toFun x : ℂ) := by
  rw [coe_torusFourierBasis, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_torusFourierLp n k, coeFn_maskMulOp α (torusFourierLp n ℓ),
    coeFn_torusFourierLp n ℓ] with x hk hmul hl
  rw [hk, hmul, hl, RCLike.inner_apply, ← UnitAddTorus.mFourier_neg]
  calc (α.toFun x : ℂ) * UnitAddTorus.mFourier ℓ x * UnitAddTorus.mFourier (-k) x
      = (UnitAddTorus.mFourier ℓ x * UnitAddTorus.mFourier (-k) x) * (α.toFun x : ℂ) := by ring
    _ = UnitAddTorus.mFourier (ℓ - k) x * (α.toFun x : ℂ) := by
        rw [← UnitAddTorus.mFourier_add, sub_eq_add_neg]

/-- Embed an `OpacityMask n` as an element of `L²(𝕋ⁿ, ℂ)`. -/
def OpacityMask.toL2 {n : ℕ} (α : OpacityMask n) : TorusL2 n :=
  maskMulOp α (torusFourierLp n 0)

theorem OpacityMask.coeFn_toL2 {n : ℕ} (α : OpacityMask n) :
    (α.toL2 : Torus n → ℂ) =ᵐ[volume] fun x => (α.toFun x : ℂ) := by
  rw [OpacityMask.toL2]
  filter_upwards [coeFn_maskMulOp α (torusFourierLp n 0),
    coeFn_torusFourierLp n 0] with x hm h0
  rw [hm, h0, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one]

/-- Toroidal Porter–Duff `(base, overlay)` composition `b ⊕_{α_o} o`. -/
def porterDuffTorus {n : ℕ} (α : OpacityMask n) (b o : TorusL2 n) : TorusL2 n :=
  porterDuffOp (maskMulOp α) b o

theorem coeFn_porterDuffTorus {n : ℕ} (α : OpacityMask n) (b o : TorusL2 n) :
    (porterDuffTorus α b o : Torus n → ℂ) =ᵐ[volume]
      fun x => ((1 - α.toFun x : ℝ) : ℂ) * b x + (α.toFun x : ℂ) * o x := by
  rw [porterDuffTorus, porterDuffOp_apply]
  filter_upwards [Lp.coeFn_add (b - maskMulOp α b) (maskMulOp α o),
    Lp.coeFn_sub b (maskMulOp α b), coeFn_maskMulOp α b, coeFn_maskMulOp α o] with
    x hadd hsub hmb hmo
  rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hmb, hmo]
  push_cast; ring

/-- Toroidal multi-scale Botge operator `ℬ_ψ^{α_o}(b, o)` on `L²(𝕋ⁿ, ℂ)`. -/
def botgeComposeTorus {n : ℕ} (ψ : AdmissibleWavelet) (α : OpacityMask n)
    (b o : TorusL2 n) : TorusL2 n :=
  botgeCompose (torusFourierBasis n) torusFreqNorm ψ (maskMulOp α) b o

/-- Truncated toroidal multi-scale Botge Bochner integral. -/
def botgeComposeTorusTrunc {n : ℕ} (ψ : AdmissibleWavelet) (α : OpacityMask n)
    (ε R : ℝ) (b o : TorusL2 n) : TorusL2 n :=
  botgeComposeTrunc (torusFourierBasis n) torusFreqNorm ψ (maskMulOp α) ε R b o

end BotgeTheoremLean
