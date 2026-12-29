/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.SpectralAsymptotics.IntegralOperators
public import BotgeQuantum2Lean.Dynamics.FreeSchrodinger

/-!
# Birman–Schwinger Principle in 1D and 3D

Formalizes the free resolvent `(-Δ + E)⁻¹`, the Birman–Schwinger operators
`K_E^{1/2} = V^{1/2} (-Δ + E)^{-1/2}` and `K_E = V^{1/2} (-Δ + E)⁻¹ V^{1/2}` on `L²(ℝⁿ)`,
the variational negative-eigenvalue counting bound, and exact Hilbert–Schmidt bounds in
dimensions `n = 1` and `n = 3`:

* `multOp`: bounded multiplication operator on `L²(ℝⁿ)` by an essentially bounded symbol.
* `freeRes`, `freeResHalf`: bounded self-adjoint Fourier multipliers `(‖ξ‖² + E)⁻¹` and
  `(‖ξ‖² + E)^{-1/2}` inverting `freeLaplacian n + E`.
* `bsHalfOp`, `bsOp`: Birman–Schwinger operators for a bounded non-negative potential `V ≥ 0`.
* `bsCount_le_hsNorm_bsHalf_sq` and `bsCount_le_hsNorm_bsOp_sq`: finite-rank variational counting
  bounds via Gram–Schmidt and `sum_norm_sq_le_hsNorm_sq`.
* `integral_inv_sq_add_1D`: exact `∫_ℝ (ξ² + E)⁻¹ dξ = π / √E`.
* `integral_inv_sq_add_sq_3D`: exact `∫_{ℝ³} (‖ξ‖² + E)^{-2} dξ = π² / √E` via Gaussian–Tonelli.
* `bsHalfOp_1D_hsNorm_sq_eq` and `bsOp_3D_hsNorm_sq_le`: exact 1D `(2√E)⁻¹ ∫ V` and 3D
  `(8π√E)⁻¹ ∫ V²` Birman–Schwinger bounds.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real ContinuousLinearMap
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

namespace BotgeQuantum2Lean.SpectralAsymptotics

/-! ### Bounded multiplication operators and free resolvent -/

/-- Pointwise multiplication by a bounded symbol preserves `L²(ℝⁿ)`. -/
theorem multOp_memLp (n : ℕ) (m : Rn n → ℂ) (hm : AEStronglyMeasurable m volume)
    {M : ℝ} (hbd : ∀ x, ‖m x‖ ≤ M) (ψ : L2 (Rn n)) :
    MemLp (fun x => m x * ψ x) 2 volume := by
  have hψ2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
  have hint : Integrable (fun x => ‖m x * ψ x‖ ^ 2) volume :=
    (hψ2.const_mul (M ^ 2)).mono' ((hm.mul (Lp.aestronglyMeasurable ψ)).norm.pow 2)
      (Eventually.of_forall fun x => by
        change ‖‖m x * ψ x‖ ^ 2‖ ≤ M ^ 2 * ‖ψ x‖ ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith [hbd x, norm_nonneg (m x)]) (sq_nonneg _))
  exact (memLp_two_iff_integrable_sq_norm (hm.mul (Lp.aestronglyMeasurable ψ))).mpr hint

/-- Bounded multiplication operator `(M_m ψ)(x) = m(x) ψ(x)` on `L²(ℝⁿ)`. -/
def multOp (n : ℕ) (m : Rn n → ℂ) (hm : AEStronglyMeasurable m volume)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, ‖m x‖ ≤ M) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  let L : L2 (Rn n) →ₗ[ℂ] L2 (Rn n) :=
    { toFun := fun ψ => (multOp_memLp n m hm hbd ψ).toLp (fun x => m x * ψ x)
      map_add' := fun ψ₁ ψ₂ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c ψ => by
        refine Lp.ext_iff.mpr ?_
        have h1 := MemLp.coeFn_toLp (multOp_memLp n m hm hbd (c • ψ))
        have h2 := Lp.coeFn_smul c ((multOp_memLp n m hm hbd ψ).toLp (fun x => m x * ψ x))
        have h3 := MemLp.coeFn_toLp (multOp_memLp n m hm hbd ψ)
        filter_upwards [h1, h2, h3, Lp.coeFn_smul c ψ] with x hx1 hx2 hx3 hx4
        dsimp only [RingHom.id_apply] at *
        rw [hx1, hx2, Pi.smul_apply, hx3, hx4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  L.mkContinuous M fun ψ => by
    have hψ2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
    have hsq_bd : ∀ x, ‖m x * ψ x‖ ^ 2 ≤ M ^ 2 * ‖ψ x‖ ^ 2 := fun x => by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hbd x, norm_nonneg (m x)]) (sq_nonneg _)
    have hm2 := multOp_memLp n m hm hbd ψ
    have hint := (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).mp hm2
    have hL : ‖hm2.toLp (fun x => m x * ψ x)‖ ^ 2 = ∫ x, ‖m x * ψ x‖ ^ 2 := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hm2.toLp (fun x => m x * ψ x))
      rw [L2.inner_def] at h
      have hc : (fun x => ⟪hm2.toLp (fun x => m x * ψ x) x,
          hm2.toLp (fun x => m x * ψ x) x⟫_ℂ) =ᵐ[volume]
          fun x => ((‖m x * ψ x‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hm2.coeFn_toLp] with x hx
        rw [hx, inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [integral_congr_ae hc, integral_complex_ofReal] at h
      have hre := congrArg Complex.re h
      rw [Complex.ofReal_re] at hre
      have hre_lhs : ((‖hm2.toLp (fun x => m x * ψ x)‖ : ℂ) ^ 2).re =
          ‖hm2.toLp (fun x => m x * ψ x)‖ ^ 2 := by
        rw [show ((‖hm2.toLp (fun x => m x * ψ x)‖ : ℂ) ^ 2) =
          ((‖hm2.toLp (fun x => m x * ψ x)‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      exact (hre_lhs.symm.trans hre.symm)
    have hR : ∫ x, ‖ψ x‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
      rw [L2.inner_def] at h
      have hc : (fun x => ⟪ψ x, ψ x⟫_ℂ) = fun x => ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        ext x; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hc, integral_complex_ofReal] at h
      have hre := congrArg Complex.re h
      rw [Complex.ofReal_re] at hre
      have hre_lhs : ((‖ψ‖ : ℂ) ^ 2).re = ‖ψ‖ ^ 2 := by
        rw [show ((‖ψ‖ : ℂ) ^ 2) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      exact hre.trans hre_lhs
    have hsq : ‖hm2.toLp (fun x => m x * ψ x)‖ ^ 2 ≤ (M * ‖ψ‖) ^ 2 := by
      rw [hL, mul_pow, ← hR, ← integral_const_mul]
      exact integral_mono hint (hψ2.const_mul _) hsq_bd
    exact le_of_sq_le_sq (show ‖L ψ‖ ^ 2 ≤ (M * ‖ψ‖) ^ 2 from hsq)
      (mul_nonneg hM (norm_nonneg ψ))

theorem multOp_coeFn (n : ℕ) (m : Rn n → ℂ) (hm : AEStronglyMeasurable m volume)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, ‖m x‖ ≤ M) (ψ : L2 (Rn n)) :
    (multOp n m hm hM hbd ψ : Rn n → ℂ) =ᵐ[volume] fun x => m x * ψ x := by
  rw [multOp, LinearMap.mkContinuous_apply]
  exact MemLp.coeFn_toLp (multOp_memLp n m hm hbd ψ)

theorem multOp_adjoint_real (n : ℕ) (m : Rn n → ℝ) (hm : AEStronglyMeasurable m volume)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, |m x| ≤ M) :
    (multOp n (fun x => (m x : ℂ)) (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hM
      (fun x => by rw [Complex.norm_real]; exact hbd x)).adjoint =
    multOp n (fun x => (m x : ℂ)) (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hM
      (fun x => by rw [Complex.norm_real]; exact hbd x) := by
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  rw [adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multOp_coeFn n _ _ hM _ φ, multOp_coeFn n _ _ hM _ ψ] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    show (starRingEnd ℂ) (m x : ℂ) = (m x : ℂ) from Complex.conj_ofReal _]
  ring

private theorem norm_L2_sq_eq_int (n : ℕ) (ψ : L2 (Rn n)) :
    ‖ψ‖ ^ 2 = ∫ x : Rn n, ‖ψ x‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
  rw [L2.inner_def] at h
  have hc : (fun x : Rn n => ⟪ψ x, ψ x⟫_ℂ) = fun x => ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hc, integral_complex_ofReal] at h
  have hre := congrArg Complex.re h
  rw [Complex.ofReal_re] at hre
  have hR : ((‖ψ‖ : ℂ) ^ 2).re = ‖ψ‖ ^ 2 := by
    rw [show ((‖ψ‖ : ℂ) ^ 2) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  exact hR.symm.trans hre.symm

/-- Resolvent Fourier symbol `(‖ξ‖² + E)⁻¹`. -/
def resSym (n : ℕ) (E : ℝ) (ξ : Rn n) : ℂ := (((‖ξ‖ ^ 2 + E)⁻¹ : ℝ) : ℂ)

/-- Square-root resolvent Fourier symbol `(‖ξ‖² + E)^{-1/2}`. -/
def resHalfSym (n : ℕ) (E : ℝ) (ξ : Rn n) : ℂ :=
  (((Real.sqrt (‖ξ‖ ^ 2 + E))⁻¹ : ℝ) : ℂ)

/-- Measurability of `resSym`. -/
theorem resSym_aestronglyMeasurable (n : ℕ) (E : ℝ) (hE : 0 < E) :
    AEStronglyMeasurable (resSym n E) volume :=
  (Complex.continuous_ofReal.comp
    ((continuous_norm.pow 2 |>.add continuous_const).inv₀ fun ξ =>
      (add_pos_of_nonneg_of_pos (sq_nonneg ‖ξ‖) hE).ne')).aestronglyMeasurable

/-- Measurability of `resHalfSym`. -/
theorem resHalfSym_aestronglyMeasurable (n : ℕ) (E : ℝ) (hE : 0 < E) :
    AEStronglyMeasurable (resHalfSym n E) volume :=
  (Complex.continuous_ofReal.comp
    ((Real.continuous_sqrt.comp (continuous_norm.pow 2 |>.add continuous_const)).inv₀ fun ξ =>
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg ‖ξ‖) hE)).ne')).aestronglyMeasurable

/-- Free resolvent `(-Δ + E)⁻¹` on `L²(ℝⁿ)` for `E > 0`. -/
def freeRes (n : ℕ) (E : ℝ) (hE : 0 < E) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  (physFourierInv (Rn n)).toLinearIsometry.toContinuousLinearMap ∘L
    multOp n (resSym n E) (resSym_aestronglyMeasurable n E hE)
      (inv_nonneg.mpr hE.le)
      (fun ξ => by
        rw [resSym, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).le)]
        exact inv_anti₀ hE (by linarith [sq_nonneg ‖ξ‖])) ∘L
    (physFourier (Rn n)).toLinearIsometry.toContinuousLinearMap

/-- Square root of the free resolvent `(-Δ + E)^{-1/2}` on `L²(ℝⁿ)` for `E > 0`. -/
def freeResHalf (n : ℕ) (E : ℝ) (hE : 0 < E) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  (physFourierInv (Rn n)).toLinearIsometry.toContinuousLinearMap ∘L
    multOp n (resHalfSym n E) (resHalfSym_aestronglyMeasurable n E hE)
      (inv_nonneg.mpr (Real.sqrt_nonneg E))
      (fun ξ => by
        rw [resHalfSym, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_anti₀ (Real.sqrt_pos.mpr hE)
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖]))) ∘L
    (physFourier (Rn n)).toLinearIsometry.toContinuousLinearMap

private theorem physFourier_physFourierInv_eq (n : ℕ) (ψ : L2 (Rn n)) :
    physFourier (Rn n) (physFourierInv (Rn n) ψ) = ψ :=
  (physFourier (Rn n)).apply_symm_apply ψ

theorem freeResHalf_adjoint (n : ℕ) (E : ℝ) (hE : 0 < E) :
    (freeResHalf n E hE).adjoint = freeResHalf n E hE := by
  let Mh := multOp n (resHalfSym n E) (resHalfSym_aestronglyMeasurable n E hE)
    (inv_nonneg.mpr (Real.sqrt_nonneg E))
    (fun ξ => by
      rw [resHalfSym, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_anti₀ (Real.sqrt_pos.mpr hE) (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])))
  have hMh_sa : Mh.adjoint = Mh := multOp_adjoint_real n (fun ξ => (Real.sqrt (‖ξ‖ ^ 2 + E))⁻¹)
    (((Real.continuous_sqrt.comp (continuous_norm.pow 2 |>.add continuous_const)).inv₀
      fun ξ => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hE)).ne')
      |>.aestronglyMeasurable)
    (inv_nonneg.mpr (Real.sqrt_nonneg E))
    (fun ξ => by
      rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_anti₀ (Real.sqrt_pos.mpr hE) (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])))
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  rw [adjoint_inner_right]
  have hL : ⟪freeResHalf n E hE φ, ψ⟫_ℂ =
      ⟪Mh (physFourier (Rn n) φ), physFourier (Rn n) ψ⟫_ℂ := by
    rw [← (physFourier (Rn n)).inner_map_map]
    change ⟪physFourier (Rn n) (physFourierInv (Rn n) (Mh (physFourier (Rn n) φ))),
      physFourier (Rn n) ψ⟫_ℂ = _
    rw [physFourier_physFourierInv_eq]
  have hR : ⟪φ, freeResHalf n E hE ψ⟫_ℂ =
      ⟪physFourier (Rn n) φ, Mh (physFourier (Rn n) ψ)⟫_ℂ := by
    rw [← (physFourier (Rn n)).inner_map_map]
    change ⟪physFourier (Rn n) φ,
      physFourier (Rn n) (physFourierInv (Rn n) (Mh (physFourier (Rn n) ψ)))⟫_ℂ = _
    rw [physFourier_physFourierInv_eq]
  rw [hL, hR, ← adjoint_inner_right, hMh_sa]

theorem freeResHalf_comp_self (n : ℕ) (E : ℝ) (hE : 0 < E) :
    freeResHalf n E hE ∘L freeResHalf n E hE = freeRes n E hE := by
  let Mh := multOp n (resHalfSym n E) (resHalfSym_aestronglyMeasurable n E hE)
    (inv_nonneg.mpr (Real.sqrt_nonneg E))
    (fun ξ => by
      rw [resHalfSym, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_anti₀ (Real.sqrt_pos.mpr hE) (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])))
  let Mr := multOp n (resSym n E) (resSym_aestronglyMeasurable n E hE)
    (inv_nonneg.mpr hE.le)
    (fun ξ => by
      rw [resSym, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).le)]
      exact inv_anti₀ hE (by linarith [sq_nonneg ‖ξ‖]))
  refine ContinuousLinearMap.ext fun ψ => ?_
  change physFourierInv (Rn n) (Mh (physFourier (Rn n)
      (physFourierInv (Rn n) (Mh (physFourier (Rn n) ψ))))) =
    physFourierInv (Rn n) (Mr (physFourier (Rn n) ψ))
  rw [physFourier_physFourierInv_eq]
  refine congrArg (physFourierInv (Rn n)) ?_
  refine Lp.ext_iff.mpr ?_
  filter_upwards [multOp_coeFn n (resHalfSym n E) _ _ _ (Mh (physFourier (Rn n) ψ)),
    multOp_coeFn n (resHalfSym n E) _ _ _ (physFourier (Rn n) ψ),
    multOp_coeFn n (resSym n E) _ _ _ (physFourier (Rn n) ψ)] with ξ h1 h2 h3
  rw [h1, h2, h3, resHalfSym, resSym, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).le]

/-- `freeRes` is a left inverse to `-Δ + E` on `dom(freeLaplacian n)`. -/
theorem freeRes_left_inv (n : ℕ) (E : ℝ) (hE : 0 < E) (ψ : (freeLaplacian n).domain) :
    freeRes n E hE (freeLaplacian n ψ + (E : ℂ) • ψ.1) = ψ.1 := by
  let Mr := multOp n (resSym n E) (resSym_aestronglyMeasurable n E hE)
    (inv_nonneg.mpr hE.le)
    (fun ξ => by
      rw [resSym, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).le)]
      exact inv_anti₀ hE (by linarith [sq_nonneg ‖ξ‖]))
  apply (physFourier (Rn n)).injective
  change physFourier (Rn n) (physFourierInv (Rn n)
    (Mr (physFourier (Rn n) (freeLaplacian n ψ + (E : ℂ) • ψ.1)))) = physFourier (Rn n) ψ.1
  rw [physFourier_physFourierInv_eq]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [multOp_coeFn n (resSym n E) _ _ _
      (physFourier (Rn n) (freeLaplacian n ψ + (E : ℂ) • ψ.1)),
    Lp.coeFn_add (physFourier (Rn n) (freeLaplacian n ψ))
      ((E : ℂ) • physFourier (Rn n) ψ.1),
    physFourier_freeLaplacian n ψ,
    Lp.coeFn_smul (E : ℂ) (physFourier (Rn n) ψ.1)] with ξ hm ha hf hs
  rw [hm, map_add, map_smul, resSym, ha, Pi.add_apply, hf, hs, Pi.smul_apply, smul_eq_mul,
    ← add_mul, ← mul_assoc, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).ne',
    Complex.ofReal_one, one_mul]

/-! ### Birman–Schwinger operators and variational counting bounds -/

/-- Half Birman–Schwinger operator `K_E^{1/2} = V^{1/2} (-Δ + E)^{-1/2}` on `L²(ℝⁿ)`. -/
def bsHalfOp (n : ℕ) (E : ℝ) (hE : 0 < E) (V : Rn n → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (_hM : 0 ≤ M) (_hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M) :
    L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  multOp n (fun x => ((Real.sqrt (V x) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable hVm))
    (Real.sqrt_nonneg M)
    (fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hVbd x)) ∘L
  freeResHalf n E hE

/-- Symmetric Birman–Schwinger operator `K_E = V^{1/2} (-Δ + E)⁻¹ V^{1/2}` on `L²(ℝⁿ)`. -/
def bsOp (n : ℕ) (E : ℝ) (hE : 0 < E) (V : Rn n → ℝ) (hVm : AEStronglyMeasurable V volume)
    {M : ℝ} (hM : 0 ≤ M) (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M) :
    L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  bsHalfOp n E hE V hVm hM hVnn hVbd ∘L (bsHalfOp n E hE V hVm hM hVnn hVbd).adjoint

theorem bsOp_eq_mult_res_mult (n : ℕ) (E : ℝ) (hE : 0 < E) (V : Rn n → ℝ)
    (hVm : AEStronglyMeasurable V volume) {M : ℝ} (hM : 0 ≤ M)
    (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M) :
    bsOp n E hE V hVm hM hVnn hVbd =
      multOp n (fun x => ((Real.sqrt (V x) : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (Real.continuous_sqrt.comp_aestronglyMeasurable hVm))
        (Real.sqrt_nonneg M)
        (fun x => by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt (hVbd x)) ∘L
      freeRes n E hE ∘L
      multOp n (fun x => ((Real.sqrt (V x) : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (Real.continuous_sqrt.comp_aestronglyMeasurable hVm))
        (Real.sqrt_nonneg M)
        (fun x => by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt (hVbd x)) := by
  unfold bsOp bsHalfOp
  rw [adjoint_comp, freeResHalf_adjoint]
  have hsa := multOp_adjoint_real n (fun x => Real.sqrt (V x))
    (Real.continuous_sqrt.comp_aestronglyMeasurable hVm)
    (Real.sqrt_nonneg M) (fun x => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hVbd x))
  rw [hsa]
  have hcomp : ∀ (A B C : L2 (Rn n) →L[ℂ] L2 (Rn n)),
      (A ∘L B) ∘L (B ∘L C) = A ∘L (B ∘L B) ∘L C := fun A B C => by ext ψ; rfl
  rw [hcomp, freeResHalf_comp_self]

/-- Helper: `(-Δ + E)^{1/2} ψ` for `ψ ∈ dom(freeLaplacian n)`. -/
private def freeEnergySqrt (n : ℕ) (E : ℝ) (hE : 0 < E) (ψ : (freeLaplacian n).domain) :
    L2 (Rn n) :=
  have hmem := (mem_freeLaplacian_domain_iff n ψ.1).mp ψ.2
  have hψ2 := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (physFourier (Rn n) ψ.1))).mp (Lp.memLp _)
  have hdom2 := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hm : AEStronglyMeasurable
      (fun ξ : Rn n => ((Real.sqrt (‖ξ‖ ^ 2 + E) : ℝ) : ℂ) * physFourier (Rn n) ψ.1 ξ) volume :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_norm.pow 2 |>.add continuous_const)))
      |>.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hint : Integrable (fun ξ : Rn n =>
      ‖((Real.sqrt (‖ξ‖ ^ 2 + E) : ℝ) : ℂ) * physFourier (Rn n) ψ.1 ξ‖ ^ 2) volume := by
    refine ((hdom2.add (hψ2.const_mul (E + 1)))).mono' (hm.norm.pow 2)
      (Eventually.of_forall fun ξ => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) hE.le)]
    have : ‖ξ‖ ^ 2 ≤ (‖ξ‖ ^ 2) ^ 2 + 1 := by nlinarith [sq_nonneg (‖ξ‖ ^ 2 - 1)]
    nlinarith [sq_nonneg ‖physFourier (Rn n) ψ.1 ξ‖]
  physFourierInv (Rn n) ((memLp_two_iff_integrable_sq_norm hm).mpr hint |>.toLp _)

private theorem freeEnergySqrt_fourier_coeFn (n : ℕ) (E : ℝ) (hE : 0 < E)
    (ψ : (freeLaplacian n).domain) :
    (physFourier (Rn n) (freeEnergySqrt n E hE ψ) : Rn n → ℂ) =ᵐ[volume]
      fun ξ => ((Real.sqrt (‖ξ‖ ^ 2 + E) : ℝ) : ℂ) * physFourier (Rn n) ψ.1 ξ := by
  unfold freeEnergySqrt
  rw [physFourier_physFourierInv_eq]
  exact MemLp.coeFn_toLp _

private theorem freeEnergySqrt_add (n : ℕ) (E : ℝ) (hE : 0 < E)
    (ψ₁ ψ₂ : (freeLaplacian n).domain) :
    freeEnergySqrt n E hE (ψ₁ + ψ₂) =
      freeEnergySqrt n E hE ψ₁ + freeEnergySqrt n E hE ψ₂ := by
  apply (physFourier (Rn n)).injective
  rw [map_add]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [freeEnergySqrt_fourier_coeFn n E hE (ψ₁ + ψ₂),
    Lp.coeFn_add (physFourier (Rn n) (freeEnergySqrt n E hE ψ₁))
      (physFourier (Rn n) (freeEnergySqrt n E hE ψ₂)),
    freeEnergySqrt_fourier_coeFn n E hE ψ₁,
    freeEnergySqrt_fourier_coeFn n E hE ψ₂,
    Lp.coeFn_add (physFourier (Rn n) ψ₁.1) (physFourier (Rn n) ψ₂.1)] with ξ h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4]
  have hm : physFourier (Rn n) (ψ₁ + ψ₂).1 =
      physFourier (Rn n) ψ₁.1 + physFourier (Rn n) ψ₂.1 := map_add _ _ _
  rw [hm, h5, Pi.add_apply, mul_add]

private theorem freeEnergySqrt_smul (n : ℕ) (E : ℝ) (hE : 0 < E)
    (a : ℂ) (ψ : (freeLaplacian n).domain) :
    freeEnergySqrt n E hE (a • ψ) = a • freeEnergySqrt n E hE ψ := by
  apply (physFourier (Rn n)).injective
  rw [map_smul]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [freeEnergySqrt_fourier_coeFn n E hE (a • ψ),
    Lp.coeFn_smul a (physFourier (Rn n) (freeEnergySqrt n E hE ψ)),
    freeEnergySqrt_fourier_coeFn n E hE ψ,
    Lp.coeFn_smul a (physFourier (Rn n) ψ.1)] with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  have hm : physFourier (Rn n) (a • ψ).1 = a • physFourier (Rn n) ψ.1 := map_smul _ _ _
  rw [hm, h4, Pi.smul_apply, smul_eq_mul]; ring

private theorem freeEnergySqrt_sum {N : ℕ} (n : ℕ) (E : ℝ) (hE : 0 < E)
    (c : Fin N → ℂ) (u : Fin N → (freeLaplacian n).domain) :
    ∑ k : Fin N, c k • freeEnergySqrt n E hE (u k) =
      freeEnergySqrt n E hE (∑ k : Fin N, c k • u k) := by
  have hsum : ∀ s : Finset (Fin N),
      ∑ k ∈ s, c k • freeEnergySqrt n E hE (u k) =
        freeEnergySqrt n E hE (∑ k ∈ s, c k • u k) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        apply (physFourier (Rn n)).injective; rw [map_zero]
        refine Lp.ext_iff.mpr ?_
        have h0 : physFourier (Rn n) ((0 : (freeLaplacian n).domain).1) = 0 := map_zero _
        filter_upwards [freeEnergySqrt_fourier_coeFn n E hE 0,
          Lp.coeFn_zero ℂ 2 (volume : Measure (Rn n))] with ξ h1 h2
        rw [h1, h0, h2, Pi.zero_apply, mul_zero]
    | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, freeEnergySqrt_add,
          freeEnergySqrt_smul, ih]
  exact hsum Finset.univ

private theorem freeResHalf_freeEnergySqrt (n : ℕ) (E : ℝ) (hE : 0 < E)
    (ψ : (freeLaplacian n).domain) :
    freeResHalf n E hE (freeEnergySqrt n E hE ψ) = ψ.1 := by
  let Mh := multOp n (resHalfSym n E) (resHalfSym_aestronglyMeasurable n E hE)
    (inv_nonneg.mpr (Real.sqrt_nonneg E))
    (fun ξ => by
      rw [resHalfSym, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_anti₀ (Real.sqrt_pos.mpr hE) (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])))
  apply (physFourier (Rn n)).injective
  change physFourier (Rn n) (physFourierInv (Rn n)
    (Mh (physFourier (Rn n) (freeEnergySqrt n E hE ψ)))) =
    physFourier (Rn n) ψ.1
  rw [physFourier_physFourierInv_eq]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [multOp_coeFn n (resHalfSym n E) _ _ _
      (physFourier (Rn n) (freeEnergySqrt n E hE ψ)),
    freeEnergySqrt_fourier_coeFn n E hE ψ] with ξ h1 h2
  rw [h1, h2, resHalfSym, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hE)).ne',
    Complex.ofReal_one, one_mul]

private theorem norm_sq_freeEnergySqrt (n : ℕ) (E : ℝ) (hE : 0 < E)
    (ψ : (freeLaplacian n).domain) :
    ‖freeEnergySqrt n E hE ψ‖ ^ 2 =
      (⟪ψ.1, freeLaplacian n ψ + (E : ℂ) • ψ.1⟫_ℂ).re := by
  rw [← (physFourier (Rn n)).norm_map, norm_L2_sq_eq_int]
  have h1 : (fun ξ : Rn n => ‖physFourier (Rn n) (freeEnergySqrt n E hE ψ) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ => (‖ξ‖ ^ 2 + E) * ‖physFourier (Rn n) ψ.1 ξ‖ ^ 2 := by
    filter_upwards [freeEnergySqrt_fourier_coeFn n E hE ψ] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).le]
  rw [integral_congr_ae h1, ← (physFourier (Rn n)).inner_map_map, L2.inner_def]
  have h2 : (fun ξ : Rn n => ⟪physFourier (Rn n) ψ.1 ξ,
        physFourier (Rn n) (freeLaplacian n ψ + (E : ℂ) • ψ.1) ξ⟫_ℂ) =ᵐ[volume]
      fun ξ => (((‖ξ‖ ^ 2 + E) * ‖physFourier (Rn n) ψ.1 ξ‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_add (physFourier (Rn n) (freeLaplacian n ψ))
        ((E : ℂ) • physFourier (Rn n) ψ.1),
      physFourier_freeLaplacian n ψ,
      Lp.coeFn_smul (E : ℂ) (physFourier (Rn n) ψ.1)] with ξ ha hf hs
    have hmap : physFourier (Rn n) (freeLaplacian n ψ + (E : ℂ) • ψ.1) =
        physFourier (Rn n) (freeLaplacian n ψ) + (E : ℂ) • physFourier (Rn n) ψ.1 := by
      rw [map_add, map_smul]
    rw [hmap, ha, Pi.add_apply, hf, hs, Pi.smul_apply, smul_eq_mul, ← add_mul,
      RCLike.inner_apply]
    have hstar : (starRingEnd ℂ) (physFourier (Rn n) ψ.1 ξ) * physFourier (Rn n) ψ.1 ξ =
        ((‖physFourier (Rn n) ψ.1 ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsum_cast : (starRingEnd ℂ) (((‖ξ‖ ^ 2 : ℝ) : ℂ) + (E : ℂ)) =
        (((‖ξ‖ ^ 2 + E : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_add, Complex.conj_ofReal]
    rw [show (((‖ξ‖ ^ 2 : ℝ) : ℂ) + (E : ℂ)) * physFourier (Rn n) ψ.1 ξ =
        (((‖ξ‖ ^ 2 + E : ℝ) : ℂ)) * physFourier (Rn n) ψ.1 ξ by push_cast; rfl]
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [integral_congr_ae h2, integral_complex_ofReal, Complex.ofReal_re]

/-- **Birman–Schwinger variational counting bound (trace-class / 1D form)**:
If `u : Fin N → dom(-Δ)` is an orthonormal family such that every linear combination
`ψ = ∑ c_j u_j` satisfies `Re ⟪ψ, (-Δ - V + E) ψ⟫ ≤ 0`, then `N ≤ ‖K_E^{1/2}‖₂²`. -/
theorem bsCount_le_hsNorm_bsHalf_sq (n : ℕ) (E : ℝ) (hE : 0 < E) (V : Rn n → ℝ)
    (hVm : AEStronglyMeasurable V volume) {M : ℝ} (hM : 0 ≤ M)
    (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M)
    (hHS : IsHilbertSchmidt (bsHalfOp n E hE V hVm hM hVnn hVbd))
    {N : ℕ} (u : Fin N → (freeLaplacian n).domain)
    (hu : Orthonormal ℂ (fun j => (u j).1))
    (hneg : ∀ c : Fin N → ℂ,
      (⟪(∑ j, c j • u j).1,
        freeLaplacian n (∑ j, c j • u j) + (E : ℂ) • (∑ j, c j • u j).1⟫_ℂ).re ≤
      ∫ x : Rn n, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) :
    (N : ℝ) ≤ hsNorm (bsHalfOp n E hE V hVm hM hVnn hVbd) ^ 2 := by
  let w : Fin N → L2 (Rn n) := fun j => freeEnergySqrt n E hE (u j)
  have hlin : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hzero : (∑ j, c j • (u j).1) = 0 := by
      calc ∑ j, c j • (u j).1
          = ∑ j, c j • freeResHalf n E hE (w j) :=
            Finset.sum_congr rfl fun j _ => by rw [freeResHalf_freeEnergySqrt]
        _ = freeResHalf n E hE (∑ j, c j • w j) := by simp [map_sum, map_smul]
        _ = 0 := by rw [hc, map_zero]
    exact Fintype.linearIndependent_iff.mp hu.linearIndependent c hzero
  let S : Submodule ℂ (L2 (Rn n)) := Submodule.span ℂ (Set.range w)
  have hdim : Module.finrank ℂ S = N := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  let eb : OrthonormalBasis (Fin N) ℂ S :=
    (stdOrthonormalBasis ℂ S).reindex (Fintype.equivFinOfCardEq (by simp [hdim]))
  let e : Fin N → L2 (Rn n) := fun j => (eb j).1
  have he : Orthonormal ℂ e :=
    ⟨fun j => eb.orthonormal.1 j, fun i j hij => eb.orthonormal.2 hij⟩
  have hpt : ∀ j : Fin N, 1 ≤ ‖bsHalfOp n E hE V hVm hM hVnn hVbd (e j)‖ ^ 2 := fun j => by
    have hmem : e j ∈ S := (eb j).2
    rw [show S = Submodule.span ℂ (Set.range w) from rfl, Submodule.mem_span_range_iff_exists_fun]
      at hmem
    obtain ⟨c, hc⟩ := hmem
    have hlin_sqrt : e j = freeEnergySqrt n E hE (∑ k, c k • u k) := by
      rw [← hc]; exact freeEnergySqrt_sum n E hE c u
    have hnorm_e : ‖e j‖ ^ 2 = 1 := by rw [he.1 j, one_pow]
    have hV_eq : ‖bsHalfOp n E hE V hVm hM hVnn hVbd (e j)‖ ^ 2 =
        ∫ x : Rn n, V x * ‖(∑ k, c k • u k).1 x‖ ^ 2 := by
      rw [hlin_sqrt]; unfold bsHalfOp
      rw [comp_apply, freeResHalf_freeEnergySqrt, norm_L2_sq_eq_int]
      refine integral_congr_ae ?_
      filter_upwards [multOp_coeFn n _ _ _ _ _] with x hx
      rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hVnn x)]
    rw [hV_eq, ← hnorm_e, hlin_sqrt, norm_sq_freeEnergySqrt]
    exact hneg c
  calc (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
    _ ≤ ∑ j : Fin N, ‖bsHalfOp n E hE V hVm hM hVnn hVbd (e j)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hpt j
    _ ≤ hsNorm (bsHalfOp n E hE V hVm hM hVnn hVbd) ^ 2 :=
        sum_norm_sq_le_hsNorm_sq he hHS

private theorem inner_comp_adjoint_self_re
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H) (x : H) :
    ‖K.adjoint x‖ ^ 2 = (⟪x, (K ∘L K.adjoint) x⟫_ℂ).re := by
  rw [comp_apply, ← adjoint_inner_left K (K.adjoint x) x]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (K.adjoint x)).symm

private theorem bs_step_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H) (e w : H) (he : ‖e‖ = 1) (hKw : e = K w) (hw_le : ‖w‖ ^ 2 ≤ 1) :
    1 ≤ ‖(K ∘L K.adjoint) e‖ ^ 2 := by
  have h1 : 1 ≤ ‖w‖ * ‖K.adjoint e‖ := by
    have heq : (1 : ℝ) = (⟪e, e⟫_ℂ).re := by
      have hself : (⟪e, e⟫_ℂ).re = ‖e‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) e
      rw [hself, he, one_pow]
    have hinner : ⟪e, e⟫_ℂ = ⟪K.adjoint e, w⟫_ℂ := by
      calc ⟪e, e⟫_ℂ = ⟪e, K w⟫_ℂ := congrArg (fun x => ⟪e, x⟫_ℂ) hKw
        _ = ⟪K.adjoint e, w⟫_ℂ := (adjoint_inner_left K w e).symm
    calc (1 : ℝ) = (⟪e, e⟫_ℂ).re := heq
      _ = (⟪K.adjoint e, w⟫_ℂ).re := by rw [hinner]
      _ ≤ ‖⟪K.adjoint e, w⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖K.adjoint e‖ * ‖w‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ = ‖w‖ * ‖K.adjoint e‖ := mul_comm _ _
  have hsq : 1 ≤ ‖w‖ ^ 2 * ‖K.adjoint e‖ ^ 2 := by
    nlinarith only [h1, norm_nonneg w, norm_nonneg (K.adjoint e)]
  have hkad_ge : 1 ≤ ‖K.adjoint e‖ ^ 2 := by
    nlinarith only [hsq, hw_le, sq_nonneg ‖K.adjoint e‖]
  have hsq1 : 1 ≤ (⟪e, (K ∘L K.adjoint) e⟫_ℂ).re :=
    hkad_ge.trans_eq (inner_comp_adjoint_self_re K e)
  have hre : (⟪e, (K ∘L K.adjoint) e⟫_ℂ).re ≤ ‖⟪e, (K ∘L K.adjoint) e⟫_ℂ‖ :=
    Complex.re_le_norm _
  have hcs : ‖⟪e, (K ∘L K.adjoint) e⟫_ℂ‖ ≤ ‖e‖ * ‖(K ∘L K.adjoint) e‖ :=
    norm_inner_le_norm (𝕜 := ℂ) e ((K ∘L K.adjoint) e)
  rw [he, one_mul] at hcs
  have hle : 1 ≤ ‖(K ∘L K.adjoint) e‖ := hsq1.trans (hre.trans hcs)
  nlinarith only [hle, norm_nonneg ((K ∘L K.adjoint) e)]

/-- **Birman–Schwinger variational counting bound (Hilbert–Schmidt / 3D form)**:
Under the same negative-energy subspace hypothesis, `N ≤ ‖K_E‖₂²`. -/
theorem bsCount_le_hsNorm_bsOp_sq (n : ℕ) (E : ℝ) (hE : 0 < E) (V : Rn n → ℝ)
    (hVm : AEStronglyMeasurable V volume) {M : ℝ} (hM : 0 ≤ M)
    (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M)
    (hHS : IsHilbertSchmidt (bsOp n E hE V hVm hM hVnn hVbd))
    {N : ℕ} (u : Fin N → (freeLaplacian n).domain)
    (hu : Orthonormal ℂ (fun j => (u j).1))
    (hneg : ∀ c : Fin N → ℂ,
      (⟪(∑ j, c j • u j).1,
        freeLaplacian n (∑ j, c j • u j) + (E : ℂ) • (∑ j, c j • u j).1⟫_ℂ).re ≤
      ∫ x : Rn n, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) :
    (N : ℝ) ≤ hsNorm (bsOp n E hE V hVm hM hVnn hVbd) ^ 2 := by
  let K := bsHalfOp n E hE V hVm hM hVnn hVbd
  let v : Fin N → L2 (Rn n) := fun j => K (freeEnergySqrt n E hE (u j))
  have hv_norm : ∀ c : Fin N → ℂ,
      ‖freeEnergySqrt n E hE (∑ k, c k • u k)‖ ^ 2 ≤ ‖∑ k, c k • v k‖ ^ 2 := fun c => by
    have hsum_v : ∑ k, c k • v k = K (freeEnergySqrt n E hE (∑ k, c k • u k)) := by
      rw [← freeEnergySqrt_sum]; simp [v, map_sum, map_smul]
    rw [hsum_v, norm_sq_freeEnergySqrt]
    have hV_eq : ‖K (freeEnergySqrt n E hE (∑ k, c k • u k))‖ ^ 2 =
        ∫ x : Rn n, V x * ‖(∑ k, c k • u k).1 x‖ ^ 2 := by
      dsimp only [K]; unfold bsHalfOp
      rw [comp_apply, freeResHalf_freeEnergySqrt, norm_L2_sq_eq_int]
      refine integral_congr_ae ?_
      filter_upwards [multOp_coeFn n _ _ _ _ _] with x hx
      rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hVnn x)]
    rw [hV_eq]; exact hneg c
  have hlin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hw0 : freeEnergySqrt n E hE (∑ k, c k • u k) = 0 := by
      have h := hv_norm c; rw [hc, norm_zero, zero_pow two_ne_zero] at h
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (freeEnergySqrt n E hE (∑ k, c k • u k))])
    have hu0 : ∑ k, c k • (u k).1 = 0 := by
      have hmap : freeResHalf n E hE (freeEnergySqrt n E hE (∑ k, c k • u k)) = 0 := by
        rw [hw0, map_zero]
      rw [freeResHalf_freeEnergySqrt] at hmap
      simpa using hmap
    exact Fintype.linearIndependent_iff.mp hu.linearIndependent c hu0
  let S : Submodule ℂ (L2 (Rn n)) := Submodule.span ℂ (Set.range v)
  have hdim : Module.finrank ℂ S = N := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let eb : OrthonormalBasis (Fin N) ℂ S :=
    (stdOrthonormalBasis ℂ S).reindex (Fintype.equivFinOfCardEq (by simp [hdim]))
  let e : Fin N → L2 (Rn n) := fun j => (eb j).1
  have he : Orthonormal ℂ e :=
    ⟨fun j => eb.orthonormal.1 j, fun i j hij => eb.orthonormal.2 hij⟩
  have hpt : ∀ j : Fin N, 1 ≤ ‖bsOp n E hE V hVm hM hVnn hVbd (e j)‖ ^ 2 := fun j => by
    have hmem : e j ∈ S := (eb j).2
    rw [show S = Submodule.span ℂ (Set.range v) from rfl, Submodule.mem_span_range_iff_exists_fun]
      at hmem
    obtain ⟨c, hc⟩ := hmem
    set w := freeEnergySqrt n E hE (∑ k, c k • u k)
    have hKw : e j = K w := by
      rw [← hc]
      change ∑ i, c i • v i = K (freeEnergySqrt n E hE (∑ k, c k • u k))
      rw [← freeEnergySqrt_sum]; simp [v, map_sum, map_smul]
    have hw_le : ‖w‖ ^ 2 ≤ 1 := by
      have h := hv_norm c; rw [hc, he.1 j, one_pow] at h; exact h
    exact bs_step_bound K (e j) w (he.1 j) hKw hw_le
  calc (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
    _ ≤ ∑ j : Fin N, ‖bsOp n E hE V hVm hM hVnn hVbd (e j)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hpt j
    _ ≤ hsNorm (bsOp n E hE V hVm hM hVnn hVbd) ^ 2 :=
        sum_norm_sq_le_hsNorm_sq he hHS

/-! ### Exact 1D and 3D resolvent integrals and Hilbert–Schmidt bounds -/

/-- Exact 1D resolvent integral: `∫_ℝ (ξ² + E)⁻¹ dξ = π / √E` for `E > 0`. -/
theorem integral_inv_sq_add_1D {E : ℝ} (hE : 0 < E) :
    ∫ ξ : ℝ, (ξ ^ 2 + E)⁻¹ = Real.pi / Real.sqrt E := by
  have hsh : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  have hrew : (fun ξ : ℝ => (ξ ^ 2 + E)⁻¹) =
      fun ξ => E⁻¹ * (1 + (Real.sqrt E⁻¹ * ξ) ^ 2)⁻¹ := by
    ext ξ; rw [mul_pow, Real.sq_sqrt (inv_pos.mpr hE).le]
    field_simp [hE.ne']; ring
  rw [hrew, integral_const_mul,
    Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) (Real.sqrt E⁻¹),
    integral_univ_inv_one_add_sq, Real.sqrt_inv, inv_inv, abs_of_pos hsh,
    smul_eq_mul]
  have hsq : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE.le
  field_simp [hE.ne', hsh.ne']
  linarith [hsq]

/-- Exact 3D squared-resolvent integral via Gaussian–Tonelli:
`∫_{ℝ³} (‖ξ‖² + E)^{-2} dξ = π² / √E` for `E > 0`. -/
theorem integral_inv_sq_add_sq_3D {E : ℝ} (hE : 0 < E) :
    ∫ ξ : Rn 3, ((‖ξ‖ ^ 2 + E)⁻¹) ^ 2 = Real.pi ^ 2 / Real.sqrt E := by
  have hsh : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  -- Representation: a⁻² = ∫_{t ∈ (0,∞)} t e^{-t a} dt for a > 0
  have hrep : ∀ {a : ℝ}, 0 < a → a⁻¹ ^ 2 = ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t * a) := by
    intro a ha
    have h1 : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t * a) =
        a⁻¹ ^ 2 * ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-s) := by
      have hsc := MeasureTheory.integral_comp_mul_left_Ioi (fun s => s * Real.exp (-s)) 0 ha
      rw [mul_zero] at hsc
      rw [← integral_const_mul]
      have : (fun t : ℝ => t * Real.exp (-t * a)) =
          fun t => a⁻¹ * ((a * t) * Real.exp (-(a * t))) := by
        ext t
        have he : -(a * t) = -t * a := by ring
        rw [he]; field_simp [ha.ne']
      rw [this, integral_const_mul, hsc, smul_eq_mul, ← mul_assoc, ← sq, ← integral_const_mul]
    symm; rw [h1]
    have hG : ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-s) = 1 := by
      have h := Real.Gamma_eq_integral (show (0 : ℝ) < 2 by norm_num)
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
        Nat.factorial_one, Nat.cast_one] at h
      have hcongr : ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-s) =
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ ((1 : ℝ) + 1 - 1) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ => by
          rw [show (1 : ℝ) + 1 - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
      exact hcongr.trans h.symm
    rw [hG, mul_one]
  have hprod_eq : ∫⁻ ξ : Rn 3, ENNReal.ofReal (((‖ξ‖ ^ 2 + E)⁻¹) ^ 2) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-E * t)) *
        ∫⁻ ξ : Rn 3, ENNReal.ofReal (Real.exp (-t * ‖ξ‖ ^ 2)) := by
    have hl : ∀ ξ : Rn 3, ENNReal.ofReal (((‖ξ‖ ^ 2 + E)⁻¹) ^ 2) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-t * (‖ξ‖ ^ 2 + E))) := fun ξ => by
      set a : ℝ := ‖ξ‖ ^ 2 + E
      have ha : 0 < a := add_pos_of_nonneg_of_pos (sq_nonneg _) hE
      have hi : IntegrableOn (fun t : ℝ => t * Real.exp (-t * a)) (Set.Ioi 0) volume := by
        have hG := Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num)
        have hsc : IntegrableOn
            (fun t : ℝ => Real.exp (-(a * t)) * (a * t) ^ ((2 : ℝ) - 1)) (Set.Ioi 0) volume :=
          (integrableOn_Ioi_comp_mul_left_iff
            (fun s : ℝ => Real.exp (-s) * s ^ ((2 : ℝ) - 1)) 0 ha).mpr (by simpa using hG)
        refine IntegrableOn.congr_fun (hsc.const_mul a⁻¹) (fun t _ => ?_) measurableSet_Ioi
        simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
        field_simp [ha.ne']
      rw [hrep ha, ofReal_integral_eq_lintegral_ofReal hi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          have : 0 < t := ht; positivity)]
    simp_rw [hl]
    rw [MeasureTheory.lintegral_lintegral_swap
      ((continuous_snd.mul (Real.continuous_exp.comp
        (continuous_snd.neg.mul ((continuous_norm.comp continuous_fst).pow 2 |>.add
          continuous_const)))).measurable.ennreal_ofReal.aemeasurable)]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    dsimp only
    have ht0 : 0 < t := ht
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1 with ξ
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_assoc, ← Real.exp_add]; congr 1; congr 1; ring
  have hgauss3 : ∀ {t : ℝ}, 0 < t →
      ∫⁻ ξ : Rn 3, ENNReal.ofReal (Real.exp (-t * ‖ξ‖ ^ 2)) =
        ENNReal.ofReal ((Real.pi / t) ^ (3 / 2 : ℝ)) := fun {t} ht => by
    have h1 : Integrable (fun x : ℝ => Real.exp (-t * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq ht
    have h3 : Integrable (fun ξ : Rn 3 => Real.exp (-t * ‖ξ‖ ^ 2)) volume := by
      have heq : (fun ξ : Rn 3 => Real.exp (-t * ‖ξ‖ ^ 2)) =
          fun ξ => ∏ i : Fin 3, Real.exp (-t * ξ i ^ 2) := by
        ext ξ; rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        congr 1; congr 1 with i; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
        |>.integrable_comp_of_integrable
        (Integrable.fintype_prod (f := fun (_ : Fin 3) (x : ℝ) =>
          Real.exp (-t * x ^ 2)) fun _ => h1)
    rw [← ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun _ => by positivity)]
    congr 1
    have heq : (fun ξ : Rn 3 => Real.exp (-t * ‖ξ‖ ^ 2)) =
        fun ξ => ∏ i : Fin 3, Real.exp (-t * ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ξ) i ^ 2)
        := by
      ext ξ; rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      congr 1; congr 1 with i; simp [Real.norm_eq_abs, sq_abs]
    rw [heq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
      (g := fun f : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-t * f i ^ 2)),
      MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun (_ : Fin 3) (x : ℝ) => Real.exp (-t * x ^ 2)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      integral_gaussian t]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have ht_int : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-E * t)) *
        ENNReal.ofReal ((Real.pi / t) ^ (3 / 2 : ℝ)) =
      ENNReal.ofReal (Real.pi ^ 2 / Real.sqrt E) := by
    have hsimp : ∀ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t * Real.exp (-E * t)) * ENNReal.ofReal ((Real.pi / t) ^ (3 / 2 : ℝ)) =
          ENNReal.ofReal (Real.pi ^ (3 / 2 : ℝ) * (t ^ (-1 / 2 : ℝ) * Real.exp (-E * t))) := by
      intro t ht; have ht0 : 0 < t := ht
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      rw [Real.div_rpow Real.pi_pos.le ht0.le]
      have hp : t * (t ^ (3 / 2 : ℝ))⁻¹ = t ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_neg ht0.le, ← Real.rpow_one_add' ht0.le (by norm_num)]; norm_num
      calc t * Real.exp (-E * t) * (Real.pi ^ (3 / 2 : ℝ) / t ^ (3 / 2 : ℝ))
          = Real.pi ^ (3 / 2 : ℝ) * ((t * (t ^ (3 / 2 : ℝ))⁻¹) * Real.exp (-E * t)) := by ring
        _ = Real.pi ^ (3 / 2 : ℝ) * (t ^ (-1 / 2 : ℝ) * Real.exp (-E * t)) := by rw [hp]
    rw [setLIntegral_congr_fun measurableSet_Ioi hsimp]
    have hGi : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) * Real.exp (-E * t))
        (Set.Ioi 0) volume := by
      have hG := Real.GammaIntegral_convergent (show (0 : ℝ) < 1 / 2 by norm_num)
      have hsc : IntegrableOn
          (fun t : ℝ => Real.exp (-(E * t)) * (E * t) ^ ((1 / 2 : ℝ) - 1)) (Set.Ioi 0) volume :=
        (integrableOn_Ioi_comp_mul_left_iff
          (fun s : ℝ => Real.exp (-s) * s ^ ((1 / 2 : ℝ) - 1)) 0 hE).mpr (by simpa using hG)
      refine IntegrableOn.congr_fun (hsc.const_mul (E ^ (1 / 2 : ℝ)))
        (fun t ht => ?_) measurableSet_Ioi
      have ht0 : 0 < t := ht
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, Real.mul_rpow hE.le ht0.le,
        show -(E * t) = -E * t by ring]
      have hcan : E ^ (1 / 2 : ℝ) * E ^ (-1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hE]; norm_num
      calc E ^ (1 / 2 : ℝ) * (Real.exp (-E * t) * (E ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)))
          = (E ^ (1 / 2 : ℝ) * E ^ (-1 / 2 : ℝ)) * (t ^ (-1 / 2 : ℝ) * Real.exp (-E * t)) := by
            ring
        _ = t ^ (-1 / 2 : ℝ) * Real.exp (-E * t) := by rw [hcan, one_mul]
    have hG : ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * Real.exp (-E * t) =
        Real.sqrt (Real.pi / E) := by
      have hsc := MeasureTheory.integral_comp_mul_left_Ioi
        (fun s : ℝ => Real.exp (-s) * s ^ ((1 / 2 : ℝ) - 1)) 0 hE
      rw [mul_zero] at hsc
      have hval := Real.Gamma_eq_integral (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.Gamma_one_half_eq] at hval
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * Real.exp (-E * t) =
          E ^ (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-(E * t)) * (E * t) ^ ((1 / 2 : ℝ) - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, Real.mul_rpow hE.le ht0.le,
          show -(E * t) = -E * t by ring]
        have hcan : E ^ (1 / 2 : ℝ) * E ^ (-1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hE]; norm_num
        calc t ^ (-1 / 2 : ℝ) * Real.exp (-E * t)
            = (E ^ (1 / 2 : ℝ) * E ^ (-1 / 2 : ℝ)) * (t ^ (-1 / 2 : ℝ) * Real.exp (-E * t)) := by
              rw [hcan, one_mul]
          _ = E ^ (1 / 2 : ℝ) * (Real.exp (-E * t) * (E ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ))) := by
              ring
      rw [hcongr, hsc, ← hval, smul_eq_mul, ← mul_assoc]
      have hEp : E ^ (1 / 2 : ℝ) * E⁻¹ = (Real.sqrt E)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one E, ← Real.rpow_add hE, ← Real.rpow_neg hE.le]
        norm_num
      rw [hEp, Real.sqrt_div Real.pi_pos.le]; ring
    have hpull : ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.pi ^ (3 / 2 : ℝ) * (t ^ (-1 / 2 : ℝ) * Real.exp (-E * t))) =
        ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ),
          Real.pi ^ (3 / 2 : ℝ) * (t ^ (-1 / 2 : ℝ) * Real.exp (-E * t))) :=
      (ofReal_integral_eq_lintegral_ofReal (hGi.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          have : 0 < t := ht; positivity)).symm
    rw [hpull, integral_const_mul, hG]
    congr 1
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    calc Real.pi ^ (3 / 2 : ℝ) * (Real.pi ^ (1 / 2 : ℝ) / E ^ (1 / 2 : ℝ))
        = (Real.pi ^ (3 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ)) / E ^ (1 / 2 : ℝ) := by ring
      _ = Real.pi ^ 2 / E ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add Real.pi_pos]; norm_num
  have hmem3 : Integrable (fun ξ : Rn 3 => ((‖ξ‖ ^ 2 + E)⁻¹) ^ 2) volume := by
    refine ⟨((continuous_norm.pow 2 |>.add continuous_const).inv₀ fun ξ =>
      (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).ne').pow 2 |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _), hprod_eq]
    have hc : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-E * t)) *
          ∫⁻ ξ : Rn 3, ENNReal.ofReal (Real.exp (-t * ‖ξ‖ ^ 2)) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-E * t)) *
          ENNReal.ofReal ((Real.pi / t) ^ (3 / 2 : ℝ)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hgauss3 ht]
    rw [hc, ht_int]; exact ENNReal.ofReal_lt_top
  have htot : ENNReal.ofReal (∫ ξ : Rn 3, ((‖ξ‖ ^ 2 + E)⁻¹) ^ 2) =
      ENNReal.ofReal (Real.pi ^ 2 / Real.sqrt E) := by
    rw [ofReal_integral_eq_lintegral_ofReal hmem3 (Eventually.of_forall fun _ => sq_nonneg _),
      hprod_eq, setLIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hgauss3 ht], ht_int]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
    (by positivity)).mp htot

/-- Exact 1D Birman–Schwinger Hilbert–Schmidt norm:
`‖V^{1/2} (-d²/dx² + E)^{-1/2}‖₂² = (2√E)⁻¹ ∫_ℝ V(x) dx`. -/
theorem bsHalfOp_1D_hsNorm_sq (E : ℝ) (hE : 0 < E) (V : Rn 1 → ℝ)
    (hVm : AEStronglyMeasurable V volume) {M : ℝ} (hM : 0 ≤ M)
    (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M) (hVint : Integrable V volume) :
    IsHilbertSchmidt (bsHalfOp 1 E hE V hVm hM hVnn hVbd) ∧
      hsNorm (bsHalfOp 1 E hE V hVm hM hVnn hVbd) ^ 2 =
        (2 * Real.sqrt E)⁻¹ * ∫ x : Rn 1, V x := by
  let K : Rn 1 × Rn 1 → ℂ := fun p =>
    (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.sqrt (V p.1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ⟪p.1, p.2⟫_ℝ) *
      (((Real.sqrt (‖p.2‖ ^ 2 + E))⁻¹ : ℝ) : ℂ)
  have hsq_K : ∀ p : Rn 1 × Rn 1, ‖K p‖ ^ 2 =
      (2 * Real.pi)⁻¹ * V p.1 * (‖p.2‖ ^ 2 + E)⁻¹ := fun p => by
    dsimp only [K]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have he : ‖Complex.exp (Complex.I * ⟪p.1, p.2⟫_ℝ)‖ = 1 := by
      rw [show Complex.I * (⟪p.1, p.2⟫_ℝ : ℂ) = (⟪p.1, p.2⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [he, mul_one, mul_pow, mul_pow, Real.sq_sqrt (hVnn _), inv_pow,
      Real.sq_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).le,
      ← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity)]
    rw [show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hres_int_1D : Integrable (fun x : ℝ => (x ^ 2 + E)⁻¹) volume := by
    have hrew : (fun x : ℝ => (x ^ 2 + E)⁻¹) =
        fun x => E⁻¹ * (1 + (Real.sqrt E⁻¹ * x) ^ 2)⁻¹ := by
      ext x; rw [mul_pow, Real.sq_sqrt (inv_pos.mpr hE).le]; field_simp [hE.ne']; ring
    rw [hrew]
    exact (integrable_inv_one_add_sq.comp_mul_left'
      (Real.sqrt_pos.mpr (inv_pos.mpr hE)).ne').const_mul E⁻¹
  let e1 : Rn 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp1 : MeasurePreserving e1 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  have hnorm1 : ∀ ξ : Rn 1, ‖ξ‖ ^ 2 = (e1 ξ) ^ 2 := fun ξ => by
    rw [EuclideanSpace.norm_sq_eq]; simp [e1, Real.norm_eq_abs, sq_abs]
  have hres_int : Integrable (fun ξ : Rn 1 => (‖ξ‖ ^ 2 + E)⁻¹) volume := by
    have := (hmp1.integrable_comp_emb e1.measurableEmbedding
      (g := fun x : ℝ => (x ^ 2 + E)⁻¹)).mpr hres_int_1D
    exact this.congr (Eventually.of_forall fun ξ => by
      dsimp only [Function.comp_apply]; rw [← hnorm1 ξ])
  have hres1 : ∫ ξ : Rn 1, (‖ξ‖ ^ 2 + E)⁻¹ = Real.pi / Real.sqrt E := by
    calc ∫ ξ : Rn 1, (‖ξ‖ ^ 2 + E)⁻¹
        = ∫ ξ : Rn 1, (e1 ξ ^ 2 + E)⁻¹ := by congr 1 with ξ; rw [hnorm1]
      _ = ∫ x : ℝ, (x ^ 2 + E)⁻¹ :=
          hmp1.integral_comp e1.measurableEmbedding (fun x : ℝ => (x ^ 2 + E)⁻¹)
      _ = Real.pi / Real.sqrt E := integral_inv_sq_add_1D hE
  have hK_lp : MemLp K 2 volume := by
    have hm_exp : AEStronglyMeasurable
        (fun p : Rn 1 × Rn 1 => Complex.exp (Complex.I * ⟪p.1, p.2⟫_ℝ)) volume :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd))))
        |>.aestronglyMeasurable
    have hm : AEStronglyMeasurable K volume :=
      ((((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_sqrt.comp_aestronglyMeasurable hVm)).comp_fst).const_mul _).mul
        hm_exp).mul
        (resHalfSym_aestronglyMeasurable 1 E hE).comp_snd
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    simp_rw [hsq_K]
    exact (hVint.const_mul (2 * Real.pi)⁻¹).mul_prod hres_int
  have hK_norm : ∫ p : Rn 1 × Rn 1, ‖K p‖ ^ 2 = (2 * Real.sqrt E)⁻¹ * ∫ x : Rn 1, V x := by
    simp_rw [hsq_K]
    change ∫ p : Rn 1 × Rn 1,
      ((2 * Real.pi)⁻¹ * V p.1) * (‖p.2‖ ^ 2 + E)⁻¹ ∂(volume.prod volume) = _
    rw [MeasureTheory.integral_prod_mul (f := fun x : Rn 1 => (2 * Real.pi)⁻¹ * V x)
      (g := fun ξ : Rn 1 => (‖ξ‖ ^ 2 + E)⁻¹), integral_const_mul, hres1]
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hE).ne']
  have heq : bsHalfOp 1 E hE V hVm hM hVnn hVbd =
      intOp 1 K hK_lp ∘L (physFourier (Rn 1)).toLinearIsometry.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun ψ => Lp.ext_iff.mpr ?_
    set f := physFourier (Rn 1) ψ
    set g := multOp 1 (resHalfSym 1 E) (resHalfSym_aestronglyMeasurable 1 E hE)
      (inv_nonneg.mpr (Real.sqrt_nonneg E))
      (fun ξ => by
        rw [resHalfSym, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact inv_anti₀ (Real.sqrt_pos.mpr hE)
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖]))) f
    have hg_int : Integrable (g : Rn 1 → ℂ) volume := by
      have hm_r : MemLp (fun ξ : Rn 1 => (((Real.sqrt (‖ξ‖ ^ 2 + E))⁻¹ : ℝ) : ℂ)) 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm
          (resHalfSym_aestronglyMeasurable 1 E hE)).mpr ?_
        refine hres_int.congr (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [resHalfSym, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          inv_pow, Real.sq_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).le]
      exact (hm_r.integrable_mul (Lp.memLp f)).congr (multOp_coeFn 1 _ _ _ _ f).symm
    have hinv_ae := physFourierInv_coeFn_of_integrable g hg_int
    unfold bsHalfOp freeResHalf
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    filter_upwards [multOp_coeFn 1 _ _ _ _ (physFourierInv (Rn 1) g), hinv_ae,
      intOp_coeFn 1 hK_lp f] with x h1 h2 h3
    rw [h1, h2, h3]; unfold physFourierInvFun intOpFun
    rw [finrank_euclideanSpace_fin, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [multOp_coeFn 1 _ _ _ _ f] with ξ hξ
    rw [hξ, resHalfSym]; dsimp only [K]; norm_num; ring
  rw [heq]
  have hI := intOp_isHilbertSchmidt_and_hsNorm_sq 1 hK_lp
  have hhs := hI.1.comp_right (physFourier (Rn 1)).toLinearIsometry.toContinuousLinearMap
  refine ⟨hhs, ?_⟩
  have hb := chosenBasis (L2 (Rn 1))
  have ho : Orthonormal ℂ (fun i => physFourierInv (Rn 1) (hb i)) :=
    ⟨fun i => by dsimp only; rw [(physFourierInv (Rn 1)).norm_map, hb.orthonormal.1 i],
     fun i j hij => by dsimp only; rw [(physFourierInv (Rn 1)).inner_map_map, hb.orthonormal.2 hij]⟩
  have horth : (Submodule.span ℂ (Set.range fun i => physFourierInv (Rn 1) (hb i)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ψ hψ
    have hz : ∀ i, ⟪hb i, physFourier (Rn 1) ψ⟫_ℂ = 0 := fun i => by
      have hi : ⟪physFourierInv (Rn 1) (hb i), ψ⟫_ℂ = 0 := hψ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [← (physFourier (Rn 1)).inner_map_map, physFourier_physFourierInv_eq] at hi
      exact hi
    have h0 : physFourier (Rn 1) ψ = 0 := by
      have hp := (hilbertBasis_hasSum_norm_sq hb (physFourier (Rn 1) ψ)).tsum_eq
      simp_rw [hz, norm_zero, sq, mul_zero, tsum_zero] at hp
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (physFourier (Rn 1) ψ)])
    exact (physFourier (Rn 1)).injective (by rwa [map_zero])
  let b' := HilbertBasis.mkOfOrthogonalEqBot ho horth
  rw [hsNorm_sq_eq_tsum hhs b']
  have ht : ∀ i, ‖(intOp 1 K hK_lp ∘L
        (physFourier (Rn 1)).toLinearIsometry.toContinuousLinearMap) (b' i)‖ ^ 2 =
      ‖intOp 1 K hK_lp (hb i)‖ ^ 2 := fun i => by
    have hb' : b' i = physFourierInv (Rn 1) (hb i) := by simp [b']
    rw [hb', comp_apply]
    change ‖intOp 1 K hK_lp (physFourier (Rn 1) (physFourierInv (Rn 1) (hb i)))‖ ^ 2 = _
    rw [physFourier_physFourierInv_eq]
  rw [tsum_congr ht]
  have hts : ∑' i, ‖intOp 1 K hK_lp (hb i)‖ ^ 2 = hsNorm (intOp 1 K hK_lp) ^ 2 :=
    (hsNorm_sq_eq_tsum hI.1 hb).symm
  rw [hts, hI.2, hK_norm]

/-- **3D Birman–Schwinger Hilbert–Schmidt bound**:
`‖V^{1/2} (-Δ + E)⁻¹ V^{1/2}‖₂² ≤ (8π√E)⁻¹ ∫_{ℝ³} V(x)² dx`. -/
theorem bsOp_3D_hsNorm_sq_le (E : ℝ) (hE : 0 < E) (V : Rn 3 → ℝ)
    (hVm : AEStronglyMeasurable V volume) {M : ℝ} (hM : 0 ≤ M)
    (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M) (hVint : Integrable V volume) :
    IsHilbertSchmidt (bsOp 3 E hE V hVm hM hVnn hVbd) ∧
      hsNorm (bsOp 3 E hE V hVm hM hVnn hVbd) ^ 2 ≤
        (8 * Real.pi * Real.sqrt E)⁻¹ * ∫ x : Rn 3, V x ^ 2 := by
  have hsh : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  have hg_lp : MemLp (fun ξ : Rn 3 => (((‖ξ‖ ^ 2 + E)⁻¹ : ℝ) : ℂ)) 2 volume := by
    have hm : AEStronglyMeasurable (fun ξ : Rn 3 => (((‖ξ‖ ^ 2 + E)⁻¹ : ℝ) : ℂ)) volume :=
      resSym_aestronglyMeasurable 3 E hE
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    have hi : Integrable (fun ξ : Rn 3 => ((‖ξ‖ ^ 2 + E)⁻¹) ^ 2) volume := by
      refine ⟨((continuous_norm.pow 2 |>.add continuous_const).inv₀ fun ξ =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).ne').pow 2 |>.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
      have hpos : 0 < ∫ ξ : Rn 3, ((‖ξ‖ ^ 2 + E)⁻¹) ^ 2 := by
        rw [integral_inv_sq_add_sq_3D hE]; positivity
      by_contra htop
      have hzero : ∫ ξ : Rn 3, ((‖ξ‖ ^ 2 + E)⁻¹) ^ 2 = 0 :=
        integral_undef fun hi' => htop ((hasFiniteIntegral_iff_ofReal
          (Eventually.of_forall fun _ => sq_nonneg _)).mp hi'.hasFiniteIntegral)
      linarith
    exact hi.congr (Eventually.of_forall fun ξ => by
      dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg
        (inv_nonneg.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).le)])
  let gVec : L2 (Rn 3) := hg_lp.toLp _
  let G : Rn 3 → ℂ := fun z =>
    (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (physFourierInv (Rn 3) gVec z)
  have hG_lp : MemLp G 2 volume := (Lp.memLp _).const_mul _
  have hG_norm_sq : ∫ z : Rn 3, ‖G z‖ ^ 2 = (8 * Real.pi * Real.sqrt E)⁻¹ := by
    have hpow : ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_neg (by positivity)]
      congr 1; ring
    calc ∫ z : Rn 3, ‖G z‖ ^ 2
        = (2 * Real.pi)⁻¹ ^ 3 * ∫ z : Rn 3, ‖physFourierInv (Rn 3) gVec z‖ ^ 2 := by
          rw [← integral_const_mul]; congr 1 with z; dsimp only [G]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, hpow]
      _ = (2 * Real.pi)⁻¹ ^ 3 * ‖gVec‖ ^ 2 := by
          rw [← norm_L2_sq_eq_int, (physFourierInv (Rn 3)).norm_map]
      _ = (2 * Real.pi)⁻¹ ^ 3 * ∫ ξ : Rn 3, ((‖ξ‖ ^ 2 + E)⁻¹) ^ 2 := by
          congr 1; rw [norm_L2_sq_eq_int]
          refine integral_congr_ae ?_
          filter_upwards [hg_lp.coeFn_toLp] with ξ hξ
          rw [hξ, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      _ = (8 * Real.pi * Real.sqrt E)⁻¹ := by
          rw [integral_inv_sq_add_sq_3D hE]
          field_simp [Real.pi_pos.ne', hsh.ne']; ring
  let K : Rn 3 × Rn 3 → ℂ := fun p =>
    ((Real.sqrt (V p.1) : ℝ) : ℂ) * star (G (p.2 - p.1)) * ((Real.sqrt (V p.2) : ℝ) : ℂ)
  have hV2_int : Integrable (fun x : Rn 3 => V x ^ 2) volume :=
    (hVint.const_mul M).mono' (hVm.pow 2) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hVbd x) (hVnn x))
  have hG2_int : Integrable (fun z : Rn 3 => ‖G z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hG_lp.aestronglyMeasurable).mp hG_lp
  have hK_sq : ∀ p : Rn 3 × Rn 3, ‖K p‖ ^ 2 = V p.1 * ‖G (p.2 - p.1)‖ ^ 2 * V p.2 := fun p => by
    dsimp only [K]
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt (hVnn _), Real.sq_sqrt (hVnn _)]
  have hsub_mp1 : MeasurePreserving (fun p : Rn 3 × Rn 3 => (p.1, p.2 - p.1)) volume volume := by
    have hmeas : Measurable (fun p : Rn 3 × Rn 3 => (p.1, p.2 - p.1)) :=
      measurable_fst.prodMk (measurable_snd.sub measurable_fst)
    refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hmeas hs]
    have hm : Measurable (Set.indicator s (1 : Rn 3 × Rn 3 → ℝ≥0∞)) :=
      measurable_const.indicator hs
    rw [← lintegral_indicator_one (hs.preimage hmeas)]
    change ∫⁻ p : Rn 3 × Rn 3,
      (Set.indicator s (1 : Rn 3 × Rn 3 → ℝ≥0∞) ∘ fun p : Rn 3 × Rn 3 => (p.1, p.2 - p.1)) p
        ∂(volume.prod volume) = _
    rw [MeasureTheory.lintegral_prod _ (hm.comp hmeas).aemeasurable]
    have hc : ∀ x : Rn 3, ∫⁻ y : Rn 3,
        (Set.indicator s (1 : Rn 3 × Rn 3 → ℝ≥0∞) ∘ fun p : Rn 3 × Rn 3 => (p.1, p.2 - p.1))
          (x, y) = ∫⁻ z : Rn 3, Set.indicator s (1 : Rn 3 × Rn 3 → ℝ≥0∞) (x, z) := fun x => by
      rw [← lintegral_sub_right_eq_self (μ := (volume : Measure (Rn 3)))
        (fun z => Set.indicator s (1 : Rn 3 × Rn 3 → ℝ≥0∞) (x, z)) x]
      rfl
    rw [lintegral_congr hc, ← MeasureTheory.lintegral_prod _ hm.aemeasurable,
      lintegral_indicator_one hs]
    rfl
  have h1_int : Integrable (fun p : Rn 3 × Rn 3 => V p.1 ^ 2 * ‖G (p.2 - p.1)‖ ^ 2) volume := by
    have hm : AEStronglyMeasurable
        (fun p : Rn 3 × Rn 3 => V p.1 ^ 2 * ‖G (p.2 - p.1)‖ ^ 2) volume :=
      (hV2_int.mul_prod hG2_int).aestronglyMeasurable.comp_quasiMeasurePreserving
        hsub_mp1.quasiMeasurePreserving
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · exact (hG2_int.comp_sub_right x).const_mul (V x ^ 2)
    · refine hV2_int.mul_const (∫ z, ‖G z‖ ^ 2) |>.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [integral_congr_ae (Eventually.of_forall fun y =>
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))),
        integral_const_mul, integral_sub_right_eq_self (μ := (volume : Measure (Rn 3)))
          (fun z => ‖G z‖ ^ 2) x]
  have h1_val : ∫ p : Rn 3 × Rn 3, V p.1 ^ 2 * ‖G (p.2 - p.1)‖ ^ 2 =
      (∫ x : Rn 3, V x ^ 2) * ∫ z : Rn 3, ‖G z‖ ^ 2 := by
    change ∫ p : Rn 3 × Rn 3, V p.1 ^ 2 * ‖G (p.2 - p.1)‖ ^ 2 ∂(volume.prod volume) = _
    rw [MeasureTheory.integral_prod _ h1_int]
    have hc : ∀ x : Rn 3, ∫ y : Rn 3, V x ^ 2 * ‖G (y - x)‖ ^ 2 =
        V x ^ 2 * ∫ z : Rn 3, ‖G z‖ ^ 2 := fun x => by
      rw [integral_const_mul, integral_sub_right_eq_self (μ := (volume : Measure (Rn 3)))
        (fun z => ‖G z‖ ^ 2) x]
    simp_rw [hc, integral_mul_const]
  have h2_int : Integrable (fun p : Rn 3 × Rn 3 => V p.2 ^ 2 * ‖G (p.2 - p.1)‖ ^ 2) volume := by
    have hmeas2 : Measurable (fun p : Rn 3 × Rn 3 => (p.2 - p.1, p.2)) :=
      (measurable_snd.sub measurable_fst).prodMk measurable_snd
    have hsub_mp2 : MeasurePreserving (fun p : Rn 3 × Rn 3 => (p.2 - p.1, p.2)) volume volume := by
      refine ⟨hmeas2, Measure.ext fun s hs => ?_⟩
      rw [Measure.map_apply hmeas2 hs]
      have hm : Measurable (Set.indicator s (1 : Rn 3 × Rn 3 → ℝ≥0∞)) :=
      measurable_const.indicator hs
      rw [← lintegral_indicator_one (hs.preimage hmeas2)]
      change ∫⁻ p : Rn 3 × Rn 3,
        (Set.indicator s (1 : Rn 3 × Rn 3 → ℝ≥0∞) ∘ fun p : Rn 3 × Rn 3 => (p.2 - p.1, p.2)) p
          ∂(volume.prod volume) = _
      rw [MeasureTheory.lintegral_prod_symm _ (hm.comp hmeas2).aemeasurable]
      have hc : ∀ y : Rn 3, ∫⁻ x : Rn 3,
          (Set.indicator s (1 : Rn 3 × Rn 3 → ℝ≥0∞) ∘ fun p : Rn 3 × Rn 3 => (p.2 - p.1, p.2))
            (x, y) = ∫⁻ z : Rn 3, Set.indicator s (1 : Rn 3 × Rn 3 → ℝ≥0∞) (z, y) := fun y => by
        rw [← lintegral_sub_left_eq_self (μ := (volume : Measure (Rn 3)))
          (fun z => Set.indicator s (1 : Rn 3 × Rn 3 → ℝ≥0∞) (z, y)) y]
        rfl
      rw [lintegral_congr hc, ← MeasureTheory.lintegral_prod_symm _ hm.aemeasurable,
        lintegral_indicator_one hs]
      rfl
    have hm : AEStronglyMeasurable
        (fun p : Rn 3 × Rn 3 => V p.2 ^ 2 * ‖G (p.2 - p.1)‖ ^ 2) volume := by
      have : AEStronglyMeasurable (fun q : Rn 3 × Rn 3 => ‖G q.1‖ ^ 2 * V q.2 ^ 2) volume :=
        (hG2_int.mul_prod hV2_int).aestronglyMeasurable
      refine (this.comp_quasiMeasurePreserving hsub_mp2.quasiMeasurePreserving).congr
        (Eventually.of_forall fun p => by dsimp only [Function.comp_apply]; ring)
    refine (integrable_prod_iff' hm).mpr ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact (hG2_int.comp_sub_left y).const_mul (V y ^ 2)
    · refine hV2_int.mul_const (∫ z, ‖G z‖ ^ 2) |>.congr (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [integral_congr_ae (Eventually.of_forall fun x =>
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))),
        integral_const_mul, integral_sub_left_eq_self (μ := (volume : Measure (Rn 3)))
          (fun z => ‖G z‖ ^ 2) y]
  have h2_val : ∫ p : Rn 3 × Rn 3, V p.2 ^ 2 * ‖G (p.2 - p.1)‖ ^ 2 =
      (∫ x : Rn 3, V x ^ 2) * ∫ z : Rn 3, ‖G z‖ ^ 2 := by
    change ∫ p : Rn 3 × Rn 3, V p.2 ^ 2 * ‖G (p.2 - p.1)‖ ^ 2 ∂(volume.prod volume) = _
    rw [MeasureTheory.integral_prod_symm _ h2_int]
    have hc : ∀ y : Rn 3, ∫ x : Rn 3, V y ^ 2 * ‖G (y - x)‖ ^ 2 =
        V y ^ 2 * ∫ z : Rn 3, ‖G z‖ ^ 2 := fun y => by
      rw [integral_const_mul, integral_sub_left_eq_self (μ := (volume : Measure (Rn 3)))
        (fun z => ‖G z‖ ^ 2) y]
    simp_rw [hc, integral_mul_const]
  have hdom_int : Integrable (fun p : Rn 3 × Rn 3 =>
      (V p.1 ^ 2 + V p.2 ^ 2) / 2 * ‖G (p.2 - p.1)‖ ^ 2) volume :=
    ((h1_int.add h2_int).div_const 2).congr (Eventually.of_forall fun p => by
      dsimp only [Pi.add_apply]; ring)
  have hK_lp : MemLp K 2 volume := by
    have hm : AEStronglyMeasurable K volume := by
      have hG_qmp : QuasiMeasurePreserving (fun p : Rn 3 × Rn 3 => p.2 - p.1) volume volume :=
        Measure.quasiMeasurePreserving_snd.comp hsub_mp1.quasiMeasurePreserving
      exact (((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_sqrt.comp_aestronglyMeasurable hVm)).comp_fst).mul
        (continuous_star.comp_aestronglyMeasurable
          (hG_lp.aestronglyMeasurable.comp_quasiMeasurePreserving hG_qmp))).mul
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (Real.continuous_sqrt.comp_aestronglyMeasurable hVm)).comp_snd)
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    refine hdom_int.mono' (hm.norm.pow 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hK_sq]
    nlinarith [sq_nonneg (V p.1 - V p.2), sq_nonneg ‖G (p.2 - p.1)‖]
  have hK_norm_le : ∫ p : Rn 3 × Rn 3, ‖K p‖ ^ 2 ≤
      (8 * Real.pi * Real.sqrt E)⁻¹ * ∫ x : Rn 3, V x ^ 2 := by
    have h1 := integral_mono
      ((memLp_two_iff_integrable_sq_norm hK_lp.aestronglyMeasurable).mp hK_lp)
      hdom_int fun p => by
        rw [hK_sq]; nlinarith [sq_nonneg (V p.1 - V p.2), sq_nonneg ‖G (p.2 - p.1)‖]
    have hdom_val : ∫ p : Rn 3 × Rn 3, (V p.1 ^ 2 + V p.2 ^ 2) / 2 * ‖G (p.2 - p.1)‖ ^ 2 =
        (8 * Real.pi * Real.sqrt E)⁻¹ * ∫ x : Rn 3, V x ^ 2 := by
      have hrew : (fun p : Rn 3 × Rn 3 =>
            (V p.1 ^ 2 + V p.2 ^ 2) / 2 * ‖G (p.2 - p.1)‖ ^ 2) =
          fun p => (V p.1 ^ 2 * ‖G (p.2 - p.1)‖ ^ 2 +
            V p.2 ^ 2 * ‖G (p.2 - p.1)‖ ^ 2) / 2 := by
        ext p; ring
      rw [hrew, integral_div, integral_add h1_int h2_int, h1_val, h2_val, hG_norm_sq]; ring
    exact h1.trans_eq hdom_val
  have hshift_eq : ∀ x : Rn 3,
      physFourierInv (Rn 3) (modL2 (-x) gVec) = shiftL2 x (physFourierInv (Rn 3) gVec) := fun x =>
    (physFourier (Rn 3)).injective (by
      rw [physFourier_physFourierInv_eq, physFourier_comp_shiftL2, physFourier_physFourierInv_eq])
  have heq : bsOp 3 E hE V hVm hM hVnn hVbd = intOp 3 K hK_lp := by
    rw [bsOp_eq_mult_res_mult]
    refine ContinuousLinearMap.ext fun ψ => Lp.ext_iff.mpr ?_
    set u := multOp 3 (fun x => ((Real.sqrt (V x) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_sqrt.comp_aestronglyMeasurable hVm))
      (Real.sqrt_nonneg M)
      (fun x => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hVbd x)) ψ
    set f := physFourier (Rn 3) u
    set h := multOp 3 (resSym 3 E) (resSym_aestronglyMeasurable 3 E hE)
      (inv_nonneg.mpr hE.le)
      (fun ξ => by
        rw [resSym, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hE).le)]
        exact inv_anti₀ hE (by linarith [sq_nonneg ‖ξ‖])) f
    have hh_int : Integrable (h : Rn 3 → ℂ) volume := by
      have hae : (h : Rn 3 → ℂ) =ᵐ[volume] fun ξ => gVec ξ * f ξ := by
        filter_upwards [multOp_coeFn 3 (resSym 3 E) _ _ _ f, hg_lp.coeFn_toLp] with ξ h1 h2
        rw [h1, h2]; rfl
      exact ((Lp.memLp gVec).integrable_mul (Lp.memLp f)).congr hae.symm
    have hinv_ae := physFourierInv_coeFn_of_integrable h hh_int
    have hres_ae : ∀ᵐ x : Rn 3,
        physFourierInv (Rn 3) h x = ∫ y : Rn 3, star (G (y - x)) * u y := by
      filter_upwards [hinv_ae] with x hx
      rw [hx]; unfold physFourierInvFun
      rw [finrank_euclideanSpace_fin]
      have hlhs : ∫ ξ : Rn 3, Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ) * h ξ =
          ⟪modL2 (-x) gVec, f⟫_ℂ := by
        rw [L2_inner_eq_integral_mul]
        refine integral_congr_ae ?_
        filter_upwards [multOp_coeFn 3 (resSym 3 E) _ _ _ f, hg_lp.coeFn_toLp,
          modL2_coeFn (-x) gVec] with ξ h1 h2 h3
        rw [h1, h3, resSym, star_mul, Complex.star_def, ← Complex.exp_conj]
        have hg_val : gVec ξ = (((‖ξ‖ ^ 2 + E)⁻¹ : ℝ) : ℂ) := h2
        rw [hg_val, Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.conj_ofReal,
          inner_neg_left, Complex.ofReal_neg]
        rw [show (-Complex.I * -((⟪x, ξ⟫_ℝ : ℝ) : ℂ)) = Complex.I * (⟪x, ξ⟫_ℝ : ℂ) by ring]
        ring
      rw [hlhs]
      have hparseval : ⟪modL2 (-x) gVec, f⟫_ℂ = ⟪shiftL2 x (physFourierInv (Rn 3) gVec), u⟫_ℂ := by
        rw [← hshift_eq x, ← (physFourier (Rn 3)).symm.inner_map_map]
        have hf_inv : (physFourier (Rn 3)).symm f = u := (physFourier (Rn 3)).symm_apply_apply u
        rw [hf_inv]; rfl
      rw [hparseval, L2_inner_eq_integral_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [shiftL2_coeFn x (physFourierInv (Rn 3) gVec)] with y hy
      rw [hy]; dsimp only [G]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    simp only [comp_apply, freeRes, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    filter_upwards [multOp_coeFn 3 _ _ _ _ (physFourierInv (Rn 3) h), hres_ae,
      intOp_coeFn 3 hK_lp ψ] with x h1 h2 h3
    rw [h1, h2, h3]; unfold intOpFun
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [multOp_coeFn 3 _ _ _ _ ψ] with y hy
    rw [hy]; dsimp only [K]; ring
  rw [heq]
  have hI := intOp_isHilbertSchmidt_and_hsNorm_sq 3 hK_lp
  exact ⟨hI.1, hI.2.le.trans hK_norm_le⟩

/-- **1D Birman–Schwinger counting bound**: `N(-d²/dx² - V, -E) ≤ (2√E)⁻¹ ∫ V`. -/
theorem bsCount_1D_le (E : ℝ) (hE : 0 < E) (V : Rn 1 → ℝ)
    (hVm : AEStronglyMeasurable V volume) {M : ℝ} (hM : 0 ≤ M)
    (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M) (hVint : Integrable V volume)
    {N : ℕ} (u : Fin N → (freeLaplacian 1).domain)
    (hu : Orthonormal ℂ (fun j => (u j).1))
    (hneg : ∀ c : Fin N → ℂ,
      (⟪(∑ j, c j • u j).1,
        freeLaplacian 1 (∑ j, c j • u j) + (E : ℂ) • (∑ j, c j • u j).1⟫_ℂ).re ≤
      ∫ x : Rn 1, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) :
    (N : ℝ) ≤ (2 * Real.sqrt E)⁻¹ * ∫ x : Rn 1, V x := by
  have hHS := bsHalfOp_1D_hsNorm_sq E hE V hVm hM hVnn hVbd hVint
  exact (bsCount_le_hsNorm_bsHalf_sq 1 E hE V hVm hM hVnn hVbd hHS.1 u hu hneg).trans_eq hHS.2

/-- **3D Birman–Schwinger counting bound**: `N(-Δ - V, -E) ≤ (8π√E)⁻¹ ∫ V²`. -/
theorem bsCount_3D_le (E : ℝ) (hE : 0 < E) (V : Rn 3 → ℝ)
    (hVm : AEStronglyMeasurable V volume) {M : ℝ} (hM : 0 ≤ M)
    (hVnn : ∀ x, 0 ≤ V x) (hVbd : ∀ x, V x ≤ M) (hVint : Integrable V volume)
    {N : ℕ} (u : Fin N → (freeLaplacian 3).domain)
    (hu : Orthonormal ℂ (fun j => (u j).1))
    (hneg : ∀ c : Fin N → ℂ,
      (⟪(∑ j, c j • u j).1,
        freeLaplacian 3 (∑ j, c j • u j) + (E : ℂ) • (∑ j, c j • u j).1⟫_ℂ).re ≤
      ∫ x : Rn 3, V x * ‖(∑ j, c j • u j).1 x‖ ^ 2) :
    (N : ℝ) ≤ (8 * Real.pi * Real.sqrt E)⁻¹ * ∫ x : Rn 3, V x ^ 2 := by
  have hHS := bsOp_3D_hsNorm_sq_le E hE V hVm hM hVnn hVbd hVint
  exact (bsCount_le_hsNorm_bsOp_sq 3 E hE V hVm hM hVnn hVbd hHS.1 u hu hneg).trans hHS.2

end BotgeQuantum2Lean.SpectralAsymptotics
