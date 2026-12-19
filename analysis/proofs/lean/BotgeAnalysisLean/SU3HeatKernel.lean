/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3ContinuumTorus
public import BotgeAnalysisLean.SU3MigdalChain
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuum Heat Kernel on `SU(3)`, Semigroup Law, and Strict Positivity

Defines the Peter–Weyl heat kernel `su3HeatKernelC z U` (`Re z > 0`) and its real restriction
`su3HeatKernel t U` (`t > 0`) on compact `SU(3)`:
1. Absolute and uniform convergence on `{z | t₀ ≤ z.re} × SU(3)`, continuity, reality,
   conjugation invariance, inversion symmetry, normalization `∫ K_t = 1`, `K_t(1) ≥ 1`, and
   `K_t(U) → 1` as `t → ∞`.
2. Exact renormalization-group semigroup `∫ K_{t₁}(U V⁻¹) K_{t₂}(V) dV = K_{t₁ + t₂}(U)` via
   `su3_char_conv`.
3. Continuum-area dictionary `t = 6 τ` linking Part IV to `tendsto_su3TorusRatio_continuum_ym2`.
4. Strict pointwise positivity `0 < su3HeatKernel t U` via the `A ≥ 4` Regime-2 upgrade of the
   `A`-fold normalized Wilson convolution `W_{6A/t}^{*A}(U) → K_t(U) ≥ 0`, upgraded to strict
   positivity by holomorphicity on `{Re z > 0}` and the isolated-zeros identity principle.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter MeasureTheory Topology

/-! ### Summability and Heat Kernel Definition -/

/-- Polynomial upper bound `irrepDim p q ≤ (p + q + 2)^3` used for Casimir decay domination. -/
theorem irrepDim_le_cube (p q : ℕ) : (irrepDim p q : ℝ) ≤ ((p + q + 2 : ℕ) : ℝ) ^ 3 := by
  have h2 := two_mul_irrepDim p q
  have hnat : irrepDim p q ≤ (p + q + 2) ^ 3 := by
    have h1 : p + 1 ≤ p + q + 2 := by omega
    have h2' : q + 1 ≤ p + q + 2 := by omega
    have hm : (p + 1) * (q + 1) ≤ (p + q + 2) * (p + q + 2) := Nat.mul_le_mul h1 h2'
    have hm3 : (p + 1) * (q + 1) * (p + q + 2) ≤ (p + q + 2) ^ 3 := by
      calc (p + 1) * (q + 1) * (p + q + 2)
          ≤ (p + q + 2) * (p + q + 2) * (p + q + 2) := Nat.mul_le_mul_right _ hm
        _ = (p + q + 2) ^ 3 := by ring
    omega
  exact_mod_cast hnat

/-- For any `s > 0` and integer `k : ℕ`, `d_{p,q}^k * exp(-s * C₂(p, q))` is summable. -/
theorem summable_dim_pow_mul_exp_neg_casimir (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable (fun r : ℕ × ℕ =>
      (irrepDim r.1 r.2 : ℝ) ^ k * Real.exp (-s * irrepCasimir r.1 r.2)) := by
  have hlin : Summable (fun r : ℕ × ℕ => Real.exp (-(s / 2) * irrepCasimir r.1 r.2)) :=
    summable_ym2_torus_term (by linarith)
  have hfac_lim : Tendsto (fun n : ℕ =>
      ((n + 2 : ℕ) : ℝ) ^ (3 * k) * Real.exp (-(s / 2) * ((n + 2 : ℕ) : ℝ))) atTop (nhds 0) := by
    have hsc : Tendsto (fun n : ℕ => (s / 2) * ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have hc := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (3 * k)).comp hsc
    have hc' := hc.const_mul ((s / 2) ^ (3 * k))⁻¹
    rw [mul_zero] at hc'
    refine hc'.congr fun n => ?_
    dsimp only [Function.comp_def]
    rw [mul_pow, show -(s / 2 * ((n + 2 : ℕ) : ℝ)) = -(s / 2) * ((n + 2 : ℕ) : ℝ) by ring]
    field_simp [(show s / 2 ≠ 0 by linarith)]
  obtain ⟨M, hM⟩ := hfac_lim.bddAbove_range
  let C : ℝ := max M 1 * Real.exp s
  have hC : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (3 * k) * Real.exp (-(s / 2) * (n : ℝ)) ≤ C := fun n => by
    have h1 := hM ⟨n, rfl⟩
    have hle : ((n + 2 : ℕ) : ℝ) ^ (3 * k) * Real.exp (-(s / 2) * ((n + 2 : ℕ) : ℝ)) ≤ max M 1 :=
      h1.trans (le_max_left _ _)
    have hexp : Real.exp (-(s / 2) * (n : ℝ)) =
        Real.exp (-(s / 2) * ((n + 2 : ℕ) : ℝ)) * Real.exp s := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) (hlin.mul_left C)
  have hd : (irrepDim r.1 r.2 : ℝ) ^ k ≤ ((r.1 + r.2 + 2 : ℕ) : ℝ) ^ (3 * k) := by
    calc (irrepDim r.1 r.2 : ℝ) ^ k
        ≤ (((r.1 + r.2 + 2 : ℕ) : ℝ) ^ 3) ^ k :=
          pow_le_pow_left₀ (by positivity) (irrepDim_le_cube r.1 r.2) k
      _ = ((r.1 + r.2 + 2 : ℕ) : ℝ) ^ (3 * k) := by rw [← pow_mul]
  have hc := irrepCasimir_ge_nat_sum r.1 r.2
  have hsplit : Real.exp (-s * irrepCasimir r.1 r.2) =
      Real.exp (-(s / 2) * irrepCasimir r.1 r.2) *
        Real.exp (-(s / 2) * irrepCasimir r.1 r.2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hhalf : Real.exp (-(s / 2) * irrepCasimir r.1 r.2) ≤
      Real.exp (-(s / 2) * ((r.1 + r.2 : ℕ) : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith
  calc (irrepDim r.1 r.2 : ℝ) ^ k * Real.exp (-s * irrepCasimir r.1 r.2)
      = ((irrepDim r.1 r.2 : ℝ) ^ k * Real.exp (-(s / 2) * irrepCasimir r.1 r.2)) *
          Real.exp (-(s / 2) * irrepCasimir r.1 r.2) := by rw [hsplit]; ring
    _ ≤ (((r.1 + r.2 + 2 : ℕ) : ℝ) ^ (3 * k) * Real.exp (-(s / 2) * ((r.1 + r.2 : ℕ) : ℝ))) *
          Real.exp (-(s / 2) * irrepCasimir r.1 r.2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul hd hhalf (Real.exp_pos _).le (by positivity)
    _ ≤ C * Real.exp (-(s / 2) * irrepCasimir r.1 r.2) :=
        mul_le_mul_of_nonneg_right (hC (r.1 + r.2)) (Real.exp_pos _).le

/-- Summability of `d_{p,q}² exp(-(t / 2) C₂(p, q))` for every `t > 0`. -/
theorem summable_dim_sq_mul_exp_neg_casimir {t : ℝ} (ht : 0 < t) :
    Summable (fun r : ℕ × ℕ =>
      (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) :=
  summable_dim_pow_mul_exp_neg_casimir 2 (by linarith)

/-- Complex-time Peter–Weyl heat-kernel term on `SU(3)`. -/
noncomputable def su3HeatKernelTermC (z : ℂ) (U : SU3) (r : ℕ × ℕ) : ℂ :=
  (irrepDim r.1 r.2 : ℂ) * su3MatChar r.1 r.2 U *
    Complex.exp (-(z / 2) * (irrepCasimir r.1 r.2 : ℂ))

/-- Complex-time Peter–Weyl heat kernel `K_z(U)` on `SU(3)`, convergent on `{Re z > 0}`. -/
noncomputable def su3HeatKernelC (z : ℂ) (U : SU3) : ℂ :=
  ∑' r : ℕ × ℕ, su3HeatKernelTermC z U r

/-- Real-time continuum heat kernel `K_t(U)` on `SU(3)` (`t > 0`). -/
noncomputable def su3HeatKernel (t : ℝ) (U : SU3) : ℝ :=
  (su3HeatKernelC (t : ℂ) U).re

theorem norm_su3HeatKernelTermC_le {t₀ : ℝ} {z : ℂ} (hz : t₀ ≤ z.re) (U : SU3) (r : ℕ × ℕ) :
    ‖su3HeatKernelTermC z U r‖ ≤
      (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t₀ / 2) * irrepCasimir r.1 r.2) := by
  unfold su3HeatKernelTermC
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp]
  have hre : (-(z / 2) * (irrepCasimir r.1 r.2 : ℂ)).re = -(z.re / 2) * irrepCasimir r.1 r.2 := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  rw [hre]
  have hd_nn : (0 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by positivity
  have hch := norm_su3MatChar_le r.1 r.2 U
  have hexp : Real.exp (-(z.re / 2) * irrepCasimir r.1 r.2) ≤
      Real.exp (-(t₀ / 2) * irrepCasimir r.1 r.2) := by
    refine Real.exp_le_exp.mpr ?_
    have hc := irrepCasimir_nonneg r.1 r.2
    nlinarith
  calc (irrepDim r.1 r.2 : ℝ) * ‖su3MatChar r.1 r.2 U‖ *
          Real.exp (-(z.re / 2) * irrepCasimir r.1 r.2)
      ≤ (irrepDim r.1 r.2 : ℝ) * (irrepDim r.1 r.2 : ℝ) *
          Real.exp (-(t₀ / 2) * irrepCasimir r.1 r.2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hch hd_nn) hexp (Real.exp_pos _).le ?_
        positivity
    _ = (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t₀ / 2) * irrepCasimir r.1 r.2) := by ring

theorem summable_su3HeatKernelTermC {z : ℂ} (hz : 0 < z.re) (U : SU3) :
    Summable (su3HeatKernelTermC z U) :=
  Summable.of_norm_bounded (summable_dim_sq_mul_exp_neg_casimir hz)
    (fun r => norm_su3HeatKernelTermC_le le_rfl U r)

theorem su3HeatKernelC_conj (z : ℂ) (Q U : SU3) :
    su3HeatKernelC z (Q * U * Q⁻¹) = su3HeatKernelC z U := by
  simp only [su3HeatKernelC, su3HeatKernelTermC, su3MatChar_conj]

theorem su3HeatKernel_conj (t : ℝ) (Q U : SU3) :
    su3HeatKernel t (Q * U * Q⁻¹) = su3HeatKernel t U := by
  simp only [su3HeatKernel, su3HeatKernelC_conj]

theorem su3HeatKernelC_inv_eq_star (t : ℝ) (U : SU3) :
    su3HeatKernelC (t : ℂ) U⁻¹ = star (su3HeatKernelC (t : ℂ) U) := by
  unfold su3HeatKernelC
  rw [Complex.star_def, Complex.conj_tsum]
  refine tsum_congr fun r => ?_
  unfold su3HeatKernelTermC
  rw [su3MatChar_inv, ← su3MatChar_star, Complex.star_def, map_mul, map_mul, Complex.conj_natCast,
    ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_ofNat]

theorem su3HeatKernelC_eq_conj_of_real (t : ℝ) (U : SU3) :
    star (su3HeatKernelC (t : ℂ) U) = su3HeatKernelC (t : ℂ) U := by
  let e : ℕ × ℕ ≃ ℕ × ℕ := Equiv.prodComm ℕ ℕ
  calc star (su3HeatKernelC (t : ℂ) U)
      = ∑' r : ℕ × ℕ, star (su3HeatKernelTermC (t : ℂ) U r) := by
        simpa [su3HeatKernelC, Complex.star_def] using
          Complex.conj_tsum (su3HeatKernelTermC (t : ℂ) U)
    _ = ∑' r : ℕ × ℕ, su3HeatKernelTermC (t : ℂ) U (e r) := by
        refine tsum_congr fun r => ?_
        dsimp [su3HeatKernelTermC, e]
        rw [map_mul, map_mul, Complex.conj_natCast, ← Complex.star_def,
          su3MatChar_star, Complex.star_def, ← Complex.exp_conj,
          irrepDim_symm r.2 r.1, irrepCasimir_symm r.2 r.1]
        congr 1
        simp only [map_mul, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_ofNat]
    _ = su3HeatKernelC (t : ℂ) U := e.tsum_eq (su3HeatKernelTermC (t : ℂ) U)

theorem su3HeatKernelC_im_eq_zero (t : ℝ) (U : SU3) :
    (su3HeatKernelC (t : ℂ) U).im = 0 := by
  have h := congrArg Complex.im (su3HeatKernelC_eq_conj_of_real t U)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

theorem su3HeatKernelC_ofReal_eq (t : ℝ) (U : SU3) :
    (su3HeatKernel t U : ℂ) = su3HeatKernelC (t : ℂ) U := by
  apply Complex.ext
  · rfl
  · exact (su3HeatKernelC_im_eq_zero t U).symm

theorem su3HeatKernel_inv (t : ℝ) (U : SU3) :
    su3HeatKernel t U⁻¹ = su3HeatKernel t U := by
  unfold su3HeatKernel
  rw [su3HeatKernelC_inv_eq_star, su3HeatKernelC_eq_conj_of_real t U]

theorem continuous_su3HeatKernel_of_pos {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Continuous (fun p : Set.Ici t₀ × SU3 => su3HeatKernelC (p.1.1 : ℂ) p.2) := by
  refine continuous_tsum (fun r => ?_) (summable_dim_sq_mul_exp_neg_casimir ht₀)
    (fun r p => norm_su3HeatKernelTermC_le (by rw [Complex.ofReal_re]; exact p.1.2) p.2 r)
  unfold su3HeatKernelTermC
  refine (continuous_const.mul ((continuous_su3MatChar r.1 r.2).comp continuous_snd)).mul ?_
  refine Complex.continuous_exp.comp ?_
  exact (((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).div_const 2)
    |>.neg).mul continuous_const

theorem continuous_su3HeatKernel_slice {t : ℝ} (ht : 0 < t) :
    Continuous (su3HeatKernel t) := by
  have hc : Continuous (fun U : SU3 => su3HeatKernelC (t : ℂ) U) := by
    let p : SU3 → Set.Ici t × SU3 := fun U => (⟨t, le_rfl⟩, U)
    have hp : Continuous p := continuous_const.prodMk continuous_id
    exact (continuous_su3HeatKernel_of_pos ht).comp hp
  exact Complex.continuous_re.comp hc

theorem su3HeatKernel_one {t : ℝ} (ht : 0 < t) :
    su3HeatKernel t 1 =
      ∑' r : ℕ × ℕ, (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2) := by
  have hsum : HasSum (fun r : ℕ × ℕ =>
      (((irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2) : ℝ) : ℂ))
      (su3HeatKernelC (t : ℂ) 1) := by
    refine (summable_su3HeatKernelTermC (by simpa using ht : 0 < (t : ℂ).re) 1).hasSum.congr_fun
      fun r => ?_
    unfold su3HeatKernelTermC
    rw [su3MatChar_one]
    push_cast
    have hcexp : Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) =
        ((Real.exp (-(t / 2) * irrepCasimir r.1 r.2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [hcexp]
    push_cast
    ring
  have hre := Complex.reCLM.hasSum hsum
  exact hre.tsum_eq.symm

theorem one_le_su3HeatKernel_one {t : ℝ} (ht : 0 < t) : 1 ≤ su3HeatKernel t 1 := by
  rw [su3HeatKernel_one ht]
  have hle := (summable_dim_sq_mul_exp_neg_casimir ht).le_tsum ((0, 0) : ℕ × ℕ)
    (fun r _ => by positivity)
  simpa [irrepDim_zero_zero, irrepCasimir_zero_zero] using hle

theorem integral_su3MatChar_eq_delta (p q : ℕ) :
    ∫ U : SU3, su3MatChar p q U ∂su3Haar = if p = 0 ∧ q = 0 then 1 else 0 := by
  have h := su3IrrepMat_orthogonality p q 0 0
  have h00 : ∀ U : SU3, su3IrrepMat 0 0 U ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := fun U => by
    have htr := su3IrrepMat_trace 0 0 U
    rw [su3MatChar_zero_zero] at htr
    simp only [Matrix.trace, Matrix.diag] at htr
    have hsum : ∑ i : Fin (irrepDim 0 0), su3IrrepMat 0 0 U i i =
        su3IrrepMat 0 0 U ⟨0, by decide⟩ ⟨0, by decide⟩ := by
      rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · intro i _ hi
        exfalso; apply hi; ext
        have hlt : i.val < 1 := by simpa [irrepDim_zero_zero] using i.isLt
        exact Nat.lt_one_iff.mp hlt
      · intro habs; exact absurd (Finset.mem_univ _) habs
    exact hsum.symm.trans htr
  let f : Fin (irrepDim p q) → SU3 → ℂ := fun i U =>
    su3IrrepMat p q U i i * star (su3IrrepMat 0 0 U ⟨0, by decide⟩ ⟨0, by decide⟩)
  have hf_int : ∀ i ∈ (Finset.univ : Finset (Fin (irrepDim p q))), Integrable (f i) su3Haar :=
    fun i _ =>
      ((continuous_su3IrrepMat_entry p q i i).mul
        (continuous_star.comp (continuous_su3IrrepMat_entry 0 0 _ _)))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htr : (fun U : SU3 => su3MatChar p q U) = fun U => ∑ i : Fin (irrepDim p q), f i U := by
    funext U
    dsimp only [f]
    simp_rw [h00 U, star_one, mul_one]
    exact (su3IrrepMat_trace p q U).symm
  rw [htr, integral_finsetSum Finset.univ hf_int]
  dsimp only [f]
  simp_rw [h]
  by_cases hpq : p = 0 ∧ q = 0
  · rcases hpq with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceDIte, Fin.cast_eq_self, ↓reduceIte, irrepDim_zero_zero,
      Nat.cast_one, div_one]
    rw [Finset.sum_eq_single ⟨0, by decide⟩]
    · simp only [↓reduceIte]
    · intro i _ hi
      exfalso; apply hi; ext
      have hlt : i.val < 1 := by simp
      exact Nat.lt_one_iff.mp hlt
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · simp [hpq]

theorem integral_su3HeatKernel_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ U : SU3, su3HeatKernel t U ∂su3Haar = 1 := by
  have hint_c : ∫ U : SU3, su3HeatKernelC (t : ℂ) U ∂su3Haar = 1 := by
    unfold su3HeatKernelC
    rw [integral_tsum (fun r => by
      have hc : Continuous (fun U : SU3 => su3HeatKernelTermC (t : ℂ) U r) :=
        (continuous_const.mul (continuous_su3MatChar r.1 r.2)).mul continuous_const
      exact hc.aestronglyMeasurable)]
    · rw [tsum_eq_single ((0, 0) : ℕ × ℕ)]
      · simp [su3HeatKernelTermC]
      · intro r hr
        have hne : ¬ (r.1 = 0 ∧ r.2 = 0) := fun ⟨h1, h2⟩ => hr (Prod.ext h1 h2)
        unfold su3HeatKernelTermC
        rw [integral_mul_const, integral_const_mul, integral_su3MatChar_eq_delta]
        simp [hne]
    · refine ne_of_lt ?_
      have hbd : ∀ r : ℕ × ℕ, ∫⁻ U : SU3, ‖su3HeatKernelTermC (t : ℂ) U r‖ₑ ∂su3Haar ≤
          ENNReal.ofReal ((irrepDim r.1 r.2 : ℝ) ^ 2 *
            Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) := fun r => by
        calc ∫⁻ U : SU3, ‖su3HeatKernelTermC (t : ℂ) U r‖ₑ ∂su3Haar
            ≤ ∫⁻ _ : SU3, ENNReal.ofReal ((irrepDim r.1 r.2 : ℝ) ^ 2 *
                Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) ∂su3Haar :=
              lintegral_mono fun U => by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (norm_su3HeatKernelTermC_le le_rfl U r)
          _ = ENNReal.ofReal ((irrepDim r.1 r.2 : ℝ) ^ 2 *
                Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) := by
              simp [lintegral_const, measure_univ]
      calc ∑' r : ℕ × ℕ, ∫⁻ U : SU3, ‖su3HeatKernelTermC (t : ℂ) U r‖ₑ ∂su3Haar
          ≤ ∑' r : ℕ × ℕ, ENNReal.ofReal ((irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) := tsum_le_tsum hbd
        _ = ENNReal.ofReal (∑' r : ℕ × ℕ, (irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
              (summable_dim_sq_mul_exp_neg_casimir ht)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
  have hre : (∫ U : SU3, su3HeatKernelC (t : ℂ) U ∂su3Haar).re =
      ∫ U : SU3, (su3HeatKernelC (t : ℂ) U).re ∂su3Haar := by
    have hc : Continuous (fun U : SU3 => su3HeatKernelC (t : ℂ) U) := by
      let p : SU3 → Set.Ici t × SU3 := fun U => (⟨t, le_rfl⟩, U)
      have hp : Continuous p := continuous_const.prodMk continuous_id
      exact (continuous_su3HeatKernel_of_pos ht).comp hp
    exact (Complex.reCLM.integral_comp_comm
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  change ∫ U : SU3, (su3HeatKernelC (t : ℂ) U).re ∂su3Haar = 1
  rw [← hre, hint_c, Complex.one_re]

theorem tendsto_su3HeatKernel_atTop (U : SU3) :
    Tendsto (fun t : ℝ => su3HeatKernel t U) atTop (nhds 1) := by
  have hbd : ∀ᶠ t : ℝ in atTop,
      ‖su3HeatKernelC (t : ℂ) U - 1‖ ≤
        ∑' r : ℕ × ℕ, if r = (0, 0) then 0
          else (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hs := summable_su3HeatKernelTermC (by simpa using ht : 0 < (t : ℂ).re) U
    have hsplit : su3HeatKernelC (t : ℂ) U - 1 =
        ∑' r : ℕ × ℕ, if r = (0, 0) then 0 else su3HeatKernelTermC (t : ℂ) U r := by
      have h0 : su3HeatKernelTermC (t : ℂ) U (0, 0) = 1 := by
        simp [su3HeatKernelTermC, irrepDim_zero_zero, irrepCasimir_zero_zero]
      have h1 : su3HeatKernelC (t : ℂ) U =
          su3HeatKernelTermC (t : ℂ) U (0, 0) +
            ∑' r : ℕ × ℕ, if r = (0, 0) then 0 else su3HeatKernelTermC (t : ℂ) U r := by
        have hsum_sub := hs.tsum_eq_add_tsum_ite (0, 0)
        simpa [su3HeatKernelC] using hsum_sub
      rw [h1, h0]
      ring
    rw [hsplit]
    refine norm_tsum_le_tsum_norm ?_ |>.trans ?_
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
        (summable_dim_sq_mul_exp_neg_casimir ht)
      split_ifs
      · simp only [norm_zero]; positivity
      · exact norm_su3HeatKernelTermC_le le_rfl U r
    · refine Summable.tsum_le_tsum (fun r => ?_) ?_ ?_
      · split_ifs
        · simp
        · exact norm_su3HeatKernelTermC_le le_rfl U r
      · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
          (summable_dim_sq_mul_exp_neg_casimir ht)
        split_ifs
        · simp only [norm_zero]; positivity
        · exact norm_su3HeatKernelTermC_le le_rfl U r
      · refine Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity) (fun r => ?_)
          (summable_dim_sq_mul_exp_neg_casimir ht)
        split_ifs <;> [positivity; exact le_rfl]
  have hlim_rhs : Tendsto (fun t : ℝ =>
      ∑' r : ℕ × ℕ, if r = (0, 0) then 0
        else (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2))
      atTop (nhds 0) := by
    let g : ℕ × ℕ → ℝ := fun r =>
      if r = (0, 0) then 0
      else (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(1 / 2 : ℝ) * irrepCasimir r.1 r.2)
    have hg : Summable g :=
      Summable.of_nonneg_of_le (fun r => by dsimp [g]; split_ifs <;> positivity)
        (fun r => by dsimp [g]; split_ifs <;> [positivity; exact le_rfl])
        (summable_dim_sq_mul_exp_neg_casimir one_pos)
    have ht0 : ∑' r : ℕ × ℕ, (0 : ℝ) = 0 := tsum_zero
    rw [← ht0]
    refine tendsto_tsum_of_dominated_convergence hg (fun r => ?_) ?_
    · by_cases hr : r = (0, 0)
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        have hne : r.1 ≠ 0 ∨ r.2 ≠ 0 := by
          by_contra h; push Not at h; exact hr (Prod.ext h.1 h.2)
        have hc : 0 < irrepCasimir r.1 r.2 := irrepCasimir_pos hne
        have hlin : Tendsto (fun t : ℝ => -(t / 2) * irrepCasimir r.1 r.2) atTop atBot := by
          have := (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_mul_const hc
          exact (tendsto_neg_atTop_atBot.comp this).congr fun t => by
            dsimp only [Function.comp_def, id_eq]; ring
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ((irrepDim r.1 r.2 : ℝ) ^ 2)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht r
      dsimp [g]
      split_ifs
      · simp
      · rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        have hc := irrepCasimir_nonneg r.1 r.2
        nlinarith
  have hc_lim : Tendsto (fun t : ℝ => su3HeatKernelC (t : ℂ) U) atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero_norm' (by
      filter_upwards [hbd] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact ht) hlim_rhs
  have hre_lim : Tendsto (fun t : ℝ => (su3HeatKernelC (t : ℂ) U).re) atTop (nhds 1) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hc_lim)
  exact hre_lim

/-! ### Exact RG Semigroup and `t = 6 τ` Continuum Bridge -/

/-- Exact RG convolution semigroup `∫ K_{t₁}(U V⁻¹) K_{t₂}(V) dV = K_{t₁ + t₂}(U)`. -/
theorem su3HeatKernel_semigroup {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (U : SU3) :
    ∫ V : SU3, su3HeatKernel t₁ (U * V⁻¹) * su3HeatKernel t₂ V ∂su3Haar =
      su3HeatKernel (t₁ + t₂) U := by
  have hconv_c :
      ∫ V : SU3, su3HeatKernelC (t₁ : ℂ) (U * V⁻¹) * su3HeatKernelC (t₂ : ℂ) V ∂su3Haar =
        su3HeatKernelC ((t₁ + t₂ : ℝ) : ℂ) U := by
    have hpt : ∀ V : SU3,
        su3HeatKernelC (t₁ : ℂ) (U * V⁻¹) * su3HeatKernelC (t₂ : ℂ) V =
          ∑' p : (ℕ × ℕ) × (ℕ × ℕ),
            su3HeatKernelTermC (t₁ : ℂ) (U * V⁻¹) p.1 * su3HeatKernelTermC (t₂ : ℂ) V p.2 := by
      intro V
      exact tsum_mul_tsum_of_summable_norm
        (summable_su3HeatKernelTermC (by rw [Complex.ofReal_re]; exact ht₁) (U * V⁻¹)).norm
        (summable_su3HeatKernelTermC (by rw [Complex.ofReal_re]; exact ht₂) V).norm
    simp_rw [hpt]
    have hdom_sum : Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        ((irrepDim p.1.1 p.1.2 : ℝ) ^ 2 * Real.exp (-(t₁ / 2) * irrepCasimir p.1.1 p.1.2)) *
        ((irrepDim p.2.1 p.2.2 : ℝ) ^ 2 * Real.exp (-(t₂ / 2) * irrepCasimir p.2.1 p.2.2))) :=
      (summable_dim_sq_mul_exp_neg_casimir ht₁).mul_of_nonneg
        (summable_dim_sq_mul_exp_neg_casimir ht₂) (fun _ => by positivity) (fun _ => by positivity)
    rw [integral_tsum (fun p => by
      have hc : Continuous (fun V : SU3 =>
          su3HeatKernelTermC (t₁ : ℂ) (U * V⁻¹) p.1 * su3HeatKernelTermC (t₂ : ℂ) V p.2) :=
        ((continuous_const.mul ((continuous_su3MatChar p.1.1 p.1.2).comp
          (continuous_const.mul continuous_inv))).mul continuous_const).mul
          ((continuous_const.mul (continuous_su3MatChar p.2.1 p.2.2)).mul continuous_const)
      exact hc.aestronglyMeasurable)]
    · have hterm : ∀ p : (ℕ × ℕ) × (ℕ × ℕ),
          (∫ V : SU3,
              su3HeatKernelTermC (t₁ : ℂ) (U * V⁻¹) p.1 * su3HeatKernelTermC (t₂ : ℂ) V p.2
              ∂su3Haar) =
            if p.1 = p.2 then su3HeatKernelTermC ((t₁ + t₂ : ℝ) : ℂ) U p.1 else 0 := fun p => by
        have hrew : (fun V : SU3 =>
            su3HeatKernelTermC (t₁ : ℂ) (U * V⁻¹) p.1 * su3HeatKernelTermC (t₂ : ℂ) V p.2) =
            fun V : SU3 =>
              ((irrepDim p.1.1 p.1.2 : ℂ) * (irrepDim p.2.1 p.2.2 : ℂ) *
                Complex.exp (-((t₁ : ℂ) / 2) * (irrepCasimir p.1.1 p.1.2 : ℂ)) *
                Complex.exp (-((t₂ : ℂ) / 2) * (irrepCasimir p.2.1 p.2.2 : ℂ))) *
              (su3MatChar p.1.1 p.1.2 (U * V⁻¹) * su3MatChar p.2.1 p.2.2 (V * 1)) := by
          funext V; unfold su3HeatKernelTermC; simp only [mul_one]; ring
        rw [hrew, integral_const_mul, su3_char_conv_inv]
        by_cases hp : p.1 = p.2
        · rcases p with ⟨r, s⟩
          dsimp only at hp ⊢
          subst hp
          simp only [and_self, ↓reduceIte, mul_one]
          have hd : (irrepDim r.1 r.2 : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (irrepDim_pos r.1 r.2).ne'
          unfold su3HeatKernelTermC
          have hexp :
              Complex.exp (-((t₁ : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) *
                Complex.exp (-((t₂ : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) =
              Complex.exp (-(((t₁ + t₂ : ℝ) : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          field_simp [hd]
          have h1 : Complex.exp (-((t₁ : ℂ) * (irrepCasimir r.1 r.2 : ℂ) / 2)) =
              Complex.exp (-((t₁ : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) := by congr 1; ring
          have h2 : Complex.exp (-((irrepCasimir r.1 r.2 : ℂ) * (t₂ : ℂ) / 2)) =
              Complex.exp (-((t₂ : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) := by congr 1; ring
          have h3 : Complex.exp (-((irrepCasimir r.1 r.2 : ℂ) * ((t₁ + t₂ : ℝ) : ℂ) / 2)) =
              Complex.exp (-(((t₁ + t₂ : ℝ) : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) := by
            congr 1; ring
          rw [h1, h2, h3, hexp, mul_comm]
        · have hne : ¬ (p.1.1 = p.2.1 ∧ p.1.2 = p.2.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
          simp [hp, hne]
      simp_rw [hterm]
      have hdiag_sum : Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
          if p.1 = p.2 then su3HeatKernelTermC ((t₁ + t₂ : ℝ) : ℂ) U p.1 else 0) := by
        refine Summable.of_norm_bounded hdom_sum fun p => ?_
        split_ifs with hp
        · rcases p with ⟨r, s⟩
          dsimp only at hp ⊢
          subst hp
          have hn : ‖su3HeatKernelTermC ((t₁ + t₂ : ℝ) : ℂ) U r‖ ≤
              (irrepDim r.1 r.2 : ℝ) ^ 2 *
                Real.exp (-((t₁ + t₂) / 2) * irrepCasimir r.1 r.2) :=
            norm_su3HeatKernelTermC_le le_rfl U r
          refine hn.trans ?_
          have hd1 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
            nlinarith
          have hexp : Real.exp (-((t₁ + t₂) / 2) * irrepCasimir r.1 r.2) =
              Real.exp (-(t₁ / 2) * irrepCasimir r.1 r.2) *
                Real.exp (-(t₂ / 2) * irrepCasimir r.1 r.2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]
          have hsq : (irrepDim r.1 r.2 : ℝ) ^ 2 ≤
              (irrepDim r.1 r.2 : ℝ) ^ 2 * (irrepDim r.1 r.2 : ℝ) ^ 2 :=
            le_mul_of_one_le_right (sq_nonneg _) hd1
          calc (irrepDim r.1 r.2 : ℝ) ^ 2 *
                  (Real.exp (-(t₁ / 2) * irrepCasimir r.1 r.2) *
                   Real.exp (-(t₂ / 2) * irrepCasimir r.1 r.2))
              ≤ ((irrepDim r.1 r.2 : ℝ) ^ 2 * (irrepDim r.1 r.2 : ℝ) ^ 2) *
                  (Real.exp (-(t₁ / 2) * irrepCasimir r.1 r.2) *
                   Real.exp (-(t₂ / 2) * irrepCasimir r.1 r.2)) :=
                mul_le_mul_of_nonneg_right hsq
                  (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            _ = (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t₁ / 2) * irrepCasimir r.1 r.2) *
                  ((irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t₂ / 2) * irrepCasimir r.1 r.2)) := by
                ring
        · simp only [norm_zero, neg_mul]; positivity
      rw [hdiag_sum.tsum_prod' fun b =>
        summable_of_ne_finset_zero (s := {b}) fun c hc => by
          simp [Ne.symm (Finset.notMem_singleton.mp hc)]]
      exact tsum_congr fun r => by simp
    · refine ne_of_lt ?_
      have hbd : ∀ p : (ℕ × ℕ) × (ℕ × ℕ),
          ∫⁻ V : SU3,
              ‖su3HeatKernelTermC (t₁ : ℂ) (U * V⁻¹) p.1 * su3HeatKernelTermC (t₂ : ℂ) V p.2‖ₑ
              ∂su3Haar ≤
            ENNReal.ofReal
              (((irrepDim p.1.1 p.1.2 : ℝ) ^ 2 * Real.exp (-(t₁ / 2) * irrepCasimir p.1.1 p.1.2)) *
               ((irrepDim p.2.1 p.2.2 : ℝ) ^ 2 *
                 Real.exp (-(t₂ / 2) * irrepCasimir p.2.1 p.2.2))) := fun p => by
        calc _ ≤ ∫⁻ _ : SU3, ENNReal.ofReal
              (((irrepDim p.1.1 p.1.2 : ℝ) ^ 2 * Real.exp (-(t₁ / 2) * irrepCasimir p.1.1 p.1.2)) *
               ((irrepDim p.2.1 p.2.2 : ℝ) ^ 2 *
                 Real.exp (-(t₂ / 2) * irrepCasimir p.2.1 p.2.2))) ∂su3Haar :=
              lintegral_mono fun V => by
                rw [← ofReal_norm, norm_mul]
                exact ENNReal.ofReal_le_ofReal (mul_le_mul
                  (norm_su3HeatKernelTermC_le le_rfl (U * V⁻¹) p.1)
                  (norm_su3HeatKernelTermC_le le_rfl V p.2)
                  (norm_nonneg _) (by positivity))
          _ = _ := by simp [lintegral_const, measure_univ]
      calc _ ≤ ∑' p : (ℕ × ℕ) × (ℕ × ℕ), ENNReal.ofReal
              (((irrepDim p.1.1 p.1.2 : ℝ) ^ 2 * Real.exp (-(t₁ / 2) * irrepCasimir p.1.1 p.1.2)) *
               ((irrepDim p.2.1 p.2.2 : ℝ) ^ 2 *
                 Real.exp (-(t₂ / 2) * irrepCasimir p.2.1 p.2.2))) := tsum_le_tsum hbd
        _ = ENNReal.ofReal (∑' p : (ℕ × ℕ) × (ℕ × ℕ),
              ((irrepDim p.1.1 p.1.2 : ℝ) ^ 2 * Real.exp (-(t₁ / 2) * irrepCasimir p.1.1 p.1.2)) *
              ((irrepDim p.2.1 p.2.2 : ℝ) ^ 2 *
                Real.exp (-(t₂ / 2) * irrepCasimir p.2.1 p.2.2))) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hdom_sum).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
  have hcast : (fun V : SU3 =>
      ((su3HeatKernel t₁ (U * V⁻¹) * su3HeatKernel t₂ V : ℝ) : ℂ)) =
      fun V => su3HeatKernelC (t₁ : ℂ) (U * V⁻¹) * su3HeatKernelC (t₂ : ℂ) V := by
    funext V
    rw [Complex.ofReal_mul, su3HeatKernelC_ofReal_eq t₁, su3HeatKernelC_ofReal_eq t₂]
  have hre_int : ((∫ V : SU3, su3HeatKernel t₁ (U * V⁻¹) * su3HeatKernel t₂ V ∂su3Haar : ℝ) : ℂ) =
      ∫ V : SU3, ((su3HeatKernel t₁ (U * V⁻¹) * su3HeatKernel t₂ V : ℝ) : ℂ) ∂su3Haar := by
    have hc : Continuous (fun V : SU3 => su3HeatKernel t₁ (U * V⁻¹) * su3HeatKernel t₂ V) :=
      ((continuous_su3HeatKernel_slice ht₁).comp (continuous_const.mul continuous_inv)).mul
        (continuous_su3HeatKernel_slice ht₂)
    exact (Complex.ofRealCLM.integral_comp_comm
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  have hre := congrArg Complex.re hconv_c
  rw [← hcast, ← hre_int, Complex.ofReal_re] at hre
  exact hre

/-- Continuum-area dictionary `t = 6 τ` linking Part IV's heat-kernel normalization to Part II's
Migdal–Witten torus continuum limit `tendsto_su3TorusRatio_continuum_ym2`. -/
theorem su3HeatKernel_torus_bridge {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun A : ℕ => su3TorusRatio A ((A : ℝ) / τ)) atTop
      (nhds (∑' r : ℕ × ℕ, Real.exp (-((6 * τ) / 2) * irrepCasimir r.1 r.2))) := by
  have h := tendsto_su3TorusRatio_continuum_ym2 hτ
  have heq : (fun r : ℕ × ℕ => Real.exp (-3 * irrepCasimir r.1 r.2 * τ)) =
      fun r : ℕ × ℕ => Real.exp (-((6 * τ) / 2) * irrepCasimir r.1 r.2) := by
    funext r; congr 1; ring
  rwa [heq] at h

/-! ### `A`-Fold Wilson Convolution and Strict Pointwise Positivity -/

/-- `A`-fold Haar convolution of the normalized Wilson plaquette weight
`exp((β / 3) Re Tr U) / z₁(β)`. -/
noncomputable def su3WilsonConv : ℕ → ℝ → SU3 → ℝ
  | 0, _, _ => 1
  | 1, β, U => su3HaarPlaqWeight β U / su3PlaqZ β
  | n + 2, β, U =>
      ∫ V : SU3, (su3HaarPlaqWeight β (U * V⁻¹) / su3PlaqZ β) * su3WilsonConv (n + 1) β V ∂su3Haar

theorem su3WilsonConv_nonneg_and_cont (β : ℝ) :
    ∀ A : ℕ, (∀ U : SU3, 0 ≤ su3WilsonConv A β U) ∧ Continuous (su3WilsonConv A β)
  | 0 => ⟨fun _ => zero_le_one, continuous_const⟩
  | 1 => ⟨fun U => div_nonneg (su3HaarPlaqWeight_pos β U).le (su3PlaqZ_pos β).le,
      (continuous_su3HaarPlaqWeight β).div_const _⟩
  | n + 2 => by
      obtain ⟨hnn, hcont⟩ := su3WilsonConv_nonneg_and_cont β (n + 1)
      have hW_cont : Continuous (fun U : SU3 => su3HaarPlaqWeight β U / su3PlaqZ β) :=
        (continuous_su3HaarPlaqWeight β).div_const _
      refine ⟨fun U => integral_nonneg fun V =>
        mul_nonneg (div_nonneg (su3HaarPlaqWeight_pos β _).le (su3PlaqZ_pos β).le) (hnn V), ?_⟩
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
      let B : ℝ := Real.exp (|β|) / su3PlaqZ β * max M 0
      refine continuous_of_dominated
        (fun U => ((hW_cont.comp (continuous_const.mul continuous_inv)).mul hcont)
          |>.aestronglyMeasurable)
        (fun U => ae_of_all _ fun V => ?_)
        (integrable_const B)
        (ae_of_all _ fun V =>
          (hW_cont.comp (continuous_id.mul continuous_const)).mul continuous_const)
      have hw : su3HaarPlaqWeight β (U * V⁻¹) / su3PlaqZ β ≤ Real.exp |β| / su3PlaqZ β := by
        refine div_le_div_of_nonneg_right ?_ (su3PlaqZ_pos β).le
        exact Real.exp_le_exp.mpr (by
          have htr : |(U * V⁻¹).mat.trace.re| ≤ 3 := by
            have hn := norm_su3MatChar_le 1 0 (U * V⁻¹)
            rw [su3MatChar_one_zero, irrepDim_one_zero] at hn
            exact (Complex.abs_re_le_norm _).trans (by simpa using hn)
          have h1 := (abs_le.mp htr).2
          have h2 := (abs_le.mp htr).1
          nlinarith [le_abs_self β, neg_le_abs β])
      have hv := (hM V (Set.mem_univ V)).trans (le_max_left M 0)
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (su3HaarPlaqWeight_pos β _).le
        (su3PlaqZ_pos β).le) (hnn V))]
      exact mul_le_mul hw (by rw [Real.norm_of_nonneg (hnn V)] at hv; exact hv) (hnn V)
        (div_nonneg (Real.exp_pos _).le (su3PlaqZ_pos β).le)

theorem su3WilsonConv_spectral {A : ℕ} (hA : 1 ≤ A) {β : ℝ} (hβ : 0 < β) (U : SU3) :
    (su3WilsonConv A β U : ℂ) =
      ∑' r : ℕ × ℕ,
        (irrepDim r.1 r.2 : ℂ) * (su3CharRatio r.1 r.2 β : ℂ) ^ A * su3MatChar r.1 r.2 U := by
  have hz_pos : 0 < su3PlaqZ β := su3PlaqZ_pos β
  have hsum_coeff : Summable (fun r : ℕ × ℕ =>
      (irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β * (irrepDim r.1 r.2 : ℝ)) := by
    refine (summable_abs_su3CharCoeff_mul_dim β |>.div_const (su3PlaqZ β)).congr fun r => ?_
    have hc_pos : 0 < su3CharCoeff r.1 r.2 β := by
      have hu := su3CharRatio_pos (p := r.1) (q := r.2) hβ
      unfold su3CharRatio at hu
      have hd : (0 : ℝ) < (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
      exact (div_pos_iff_of_pos_right (mul_pos hd hz_pos)).mp hu
    unfold su3CharRatio
    rw [abs_of_pos hc_pos]
    have hd : (irrepDim r.1 r.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos r.1 r.2).ne'
    field_simp [hd, hz_pos.ne']
  induction A, hA using Nat.le_induction generalizing U with
  | base =>
      simp only [su3WilsonConv, pow_one, Complex.ofReal_div]
      rw [su3_mat_boltzmann_expansion β U, ← tsum_div_const]
      refine tsum_congr fun r => ?_
      have hd : (irrepDim r.1 r.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos r.1 r.2).ne'
      unfold su3CharRatio
      push_cast
      field_simp [hd, (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
  | succ k hk ih =>
      have hstep : su3WilsonConv (k + 1) β U =
          ∫ V : SU3, (su3HaarPlaqWeight β (U * V⁻¹) / su3PlaqZ β) *
            su3WilsonConv k β V ∂su3Haar := by
        cases k with
        | zero => omega
        | succ m => rfl
      have hcont_integrand : Continuous (fun V : SU3 =>
          (su3HaarPlaqWeight β (U * V⁻¹) / su3PlaqZ β) * su3WilsonConv k β V) :=
        (((continuous_su3HaarPlaqWeight β).div_const _).comp
          (continuous_const.mul continuous_inv)).mul (su3WilsonConv_nonneg_and_cont β k).2
      rw [hstep, show ((∫ V : SU3, (su3HaarPlaqWeight β (U * V⁻¹) / su3PlaqZ β) *
            su3WilsonConv k β V ∂su3Haar : ℝ) : ℂ) =
          ∫ V : SU3, (((su3HaarPlaqWeight β (U * V⁻¹) / su3PlaqZ β) *
            su3WilsonConv k β V : ℝ) : ℂ) ∂su3Haar from
        (Complex.ofRealCLM.integral_comp_comm
          (hcont_integrand.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).symm]
      have hW_exp : ∀ V : SU3,
          ((su3HaarPlaqWeight β (U * V⁻¹) / su3PlaqZ β : ℝ) : ℂ) =
            ∑' r : ℕ × ℕ,
              (irrepDim r.1 r.2 : ℂ) * (su3CharRatio r.1 r.2 β : ℂ) *
                su3MatChar r.1 r.2 (U * V⁻¹) := fun V => by
        rw [Complex.ofReal_div, su3_mat_boltzmann_expansion β (U * V⁻¹), ← tsum_div_const]
        refine tsum_congr fun r => ?_
        have hd : (irrepDim r.1 r.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos r.1 r.2).ne'
        unfold su3CharRatio
        push_cast
        field_simp [hd, (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
      have hterm_bd : ∀ (n : ℕ) (hn : 1 ≤ n) (r : ℕ × ℕ) (W : SU3),
          ‖(irrepDim r.1 r.2 : ℂ) * (su3CharRatio r.1 r.2 β : ℂ) ^ n * su3MatChar r.1 r.2 W‖ ≤
            (irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β * (irrepDim r.1 r.2 : ℝ) := by
        intro n hn r W
        have hu_pos := su3CharRatio_pos (p := r.1) (q := r.2) hβ
        have hu_le1 : su3CharRatio r.1 r.2 β ≤ 1 := by
          by_cases hr : r.1 = 0 ∧ r.2 = 0
          · rw [hr.1, hr.2, su3CharRatio_zero_zero]
          · exact (su3CharRatio_lt_one (not_and_or.mp hr) β).le
        have hpow_le : su3CharRatio r.1 r.2 β ^ n ≤ su3CharRatio r.1 r.2 β := by
          calc su3CharRatio r.1 r.2 β ^ n
              ≤ su3CharRatio r.1 r.2 β ^ 1 := pow_le_pow_of_le_one hu_pos.le hu_le1 hn
            _ = su3CharRatio r.1 r.2 β := pow_one _
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hu_pos.le]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          (norm_su3MatChar_le r.1 r.2 W) (norm_nonneg _) (by positivity)
      have hprod_bd : Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
          ((irrepDim p.1.1 p.1.2 : ℝ) * su3CharRatio p.1.1 p.1.2 β * (irrepDim p.1.1 p.1.2 : ℝ)) *
          ((irrepDim p.2.1 p.2.2 : ℝ) * su3CharRatio p.2.1 p.2.2 β * (irrepDim p.2.1 p.2.2 : ℝ))) :=
        hsum_coeff.mul_of_nonneg hsum_coeff (fun r => by
          have := su3CharRatio_pos (p := r.1) (q := r.2) hβ; positivity)
          (fun r => by have := su3CharRatio_pos (p := r.1) (q := r.2) hβ; positivity)
      have hpt : ∀ V : SU3,
          (((su3HaarPlaqWeight β (U * V⁻¹) / su3PlaqZ β) * su3WilsonConv k β V : ℝ) : ℂ) =
            ∑' p : (ℕ × ℕ) × (ℕ × ℕ),
              ((irrepDim p.1.1 p.1.2 : ℂ) * (su3CharRatio p.1.1 p.1.2 β : ℂ) *
                su3MatChar p.1.1 p.1.2 (U * V⁻¹)) *
              ((irrepDim p.2.1 p.2.2 : ℂ) * (su3CharRatio p.2.1 p.2.2 β : ℂ) ^ k *
                su3MatChar p.2.1 p.2.2 V) := fun V => by
        rw [Complex.ofReal_mul, hW_exp V, ih V]
        exact tsum_mul_tsum_of_summable_norm
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => by
            have h1 := hterm_bd 1 le_rfl r (U * V⁻¹)
            rwa [pow_one] at h1) hsum_coeff)
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => hterm_bd k hk r V)
            hsum_coeff)
      simp_rw [hpt]
      rw [integral_tsum (fun p => by
        have hc : Continuous (fun V : SU3 =>
            ((irrepDim p.1.1 p.1.2 : ℂ) * (su3CharRatio p.1.1 p.1.2 β : ℂ) *
              su3MatChar p.1.1 p.1.2 (U * V⁻¹)) *
            ((irrepDim p.2.1 p.2.2 : ℂ) * (su3CharRatio p.2.1 p.2.2 β : ℂ) ^ k *
              su3MatChar p.2.1 p.2.2 V)) :=
          (continuous_const.mul ((continuous_su3MatChar p.1.1 p.1.2).comp
            (continuous_const.mul continuous_inv))).mul
            (continuous_const.mul (continuous_su3MatChar p.2.1 p.2.2))
        exact hc.aestronglyMeasurable)]
      · have hint_p : ∀ p : (ℕ × ℕ) × (ℕ × ℕ),
            (∫ V : SU3,
              ((irrepDim p.1.1 p.1.2 : ℂ) * (su3CharRatio p.1.1 p.1.2 β : ℂ) *
                su3MatChar p.1.1 p.1.2 (U * V⁻¹)) *
              ((irrepDim p.2.1 p.2.2 : ℂ) * (su3CharRatio p.2.1 p.2.2 β : ℂ) ^ k *
                su3MatChar p.2.1 p.2.2 V) ∂su3Haar) =
            if p.1 = p.2 then
              (irrepDim p.1.1 p.1.2 : ℂ) * (su3CharRatio p.1.1 p.1.2 β : ℂ) ^ (k + 1) *
                su3MatChar p.1.1 p.1.2 U
            else 0 := fun p => by
          have hrew : (fun V : SU3 =>
              ((irrepDim p.1.1 p.1.2 : ℂ) * (su3CharRatio p.1.1 p.1.2 β : ℂ) *
                su3MatChar p.1.1 p.1.2 (U * V⁻¹)) *
              ((irrepDim p.2.1 p.2.2 : ℂ) * (su3CharRatio p.2.1 p.2.2 β : ℂ) ^ k *
                su3MatChar p.2.1 p.2.2 V)) =
              fun V =>
                ((irrepDim p.1.1 p.1.2 : ℂ) * (irrepDim p.2.1 p.2.2 : ℂ) *
                  (su3CharRatio p.1.1 p.1.2 β : ℂ) * (su3CharRatio p.2.1 p.2.2 β : ℂ) ^ k) *
                (su3MatChar p.1.1 p.1.2 (U * V⁻¹) * su3MatChar p.2.1 p.2.2 (V * 1)) := by
            funext V; simp only [mul_one]; ring
          rw [hrew, integral_const_mul, su3_char_conv_inv]
          by_cases hp : p.1 = p.2
          · rcases p with ⟨r, s⟩
            dsimp only at hp ⊢
            subst hp
            simp only [and_self, ↓reduceIte, mul_one]
            have hd : (irrepDim r.1 r.2 : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (irrepDim_pos r.1 r.2).ne'
            rw [pow_succ']
            field_simp [hd]
          · have hne : ¬ (p.1.1 = p.2.1 ∧ p.1.2 = p.2.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
            simp [hp, hne]
        simp_rw [hint_p]
        have hdiag_sum : Summable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
            if p.1 = p.2 then
              (irrepDim p.1.1 p.1.2 : ℂ) * (su3CharRatio p.1.1 p.1.2 β : ℂ) ^ (k + 1) *
                su3MatChar p.1.1 p.1.2 U
            else 0) := by
          refine Summable.of_norm_bounded hprod_bd fun p => ?_
          split_ifs with hp
          · rcases p with ⟨r, s⟩
            dsimp only at hp ⊢
            subst hp
            have hu_pos := su3CharRatio_pos (p := r.1) (q := r.2) hβ
            have hu_le1 : su3CharRatio r.1 r.2 β ≤ 1 := by
              by_cases hr : r.1 = 0 ∧ r.2 = 0
              · rcases hr with ⟨h1, h2⟩; rw [h1, h2, su3CharRatio_zero_zero]
              · exact (su3CharRatio_lt_one (not_and_or.mp hr) β).le
            have hpow2 : su3CharRatio r.1 r.2 β ^ (k + 1) ≤ su3CharRatio r.1 r.2 β ^ 2 :=
              pow_le_pow_of_le_one hu_pos.le hu_le1 (by omega)
            have hd1 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by
              exact_mod_cast irrepDim_pos r.1 r.2
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
              Real.norm_of_nonneg hu_pos.le]
            calc (irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β ^ (k + 1) *
                    ‖su3MatChar r.1 r.2 U‖
                ≤ (irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β ^ 2 *
                    (irrepDim r.1 r.2 : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (by positivity))
                    (norm_su3MatChar_le r.1 r.2 U) (norm_nonneg _) (by positivity)
              _ = (irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ 2 := by ring
              _ ≤ ((irrepDim r.1 r.2 : ℝ) ^ 2) ^ 2 * su3CharRatio r.1 r.2 β ^ 2 := by
                  have hsq1 : (1 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 := by nlinarith
                  have hsq2 : (irrepDim r.1 r.2 : ℝ) ^ 2 ≤ ((irrepDim r.1 r.2 : ℝ) ^ 2) ^ 2 := by
                    rw [sq ((irrepDim r.1 r.2 : ℝ) ^ 2)]
                    exact le_mul_of_one_le_right (sq_nonneg _) hsq1
                  exact mul_le_mul_of_nonneg_right hsq2 (sq_nonneg _)
              _ = ((irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β *
                    (irrepDim r.1 r.2 : ℝ)) *
                  ((irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β *
                    (irrepDim r.1 r.2 : ℝ)) := by ring
          · simp only [norm_zero]; have := su3CharRatio_pos (p := p.1.1) (q := p.1.2) hβ
            have := su3CharRatio_pos (p := p.2.1) (q := p.2.2) hβ; positivity
        rw [hdiag_sum.tsum_prod' fun b =>
          summable_of_ne_finset_zero (s := {b}) fun c hc => by
            simp [Ne.symm (Finset.notMem_singleton.mp hc)]]
        exact tsum_congr fun r => by simp
      · refine ne_of_lt ?_
        have hbd : ∀ p : (ℕ × ℕ) × (ℕ × ℕ),
            ∫⁻ V : SU3,
              ‖((irrepDim p.1.1 p.1.2 : ℂ) * (su3CharRatio p.1.1 p.1.2 β : ℂ) *
                  su3MatChar p.1.1 p.1.2 (U * V⁻¹)) *
                ((irrepDim p.2.1 p.2.2 : ℂ) * (su3CharRatio p.2.1 p.2.2 β : ℂ) ^ k *
                  su3MatChar p.2.1 p.2.2 V)‖ₑ ∂su3Haar ≤
              ENNReal.ofReal
                (((irrepDim p.1.1 p.1.2 : ℝ) * su3CharRatio p.1.1 p.1.2 β *
                    (irrepDim p.1.1 p.1.2 : ℝ)) *
                 ((irrepDim p.2.1 p.2.2 : ℝ) * su3CharRatio p.2.1 p.2.2 β *
                    (irrepDim p.2.1 p.2.2 : ℝ))) := fun p => by
          calc _ ≤ ∫⁻ _ : SU3, ENNReal.ofReal
                (((irrepDim p.1.1 p.1.2 : ℝ) * su3CharRatio p.1.1 p.1.2 β *
                    (irrepDim p.1.1 p.1.2 : ℝ)) *
                 ((irrepDim p.2.1 p.2.2 : ℝ) * su3CharRatio p.2.1 p.2.2 β *
                    (irrepDim p.2.1 p.2.2 : ℝ))) ∂su3Haar :=
                lintegral_mono fun V => by
                  rw [← ofReal_norm, norm_mul]
                  exact ENNReal.ofReal_le_ofReal (mul_le_mul
                    (by simpa [pow_one] using hterm_bd 1 le_rfl p.1 (U * V⁻¹))
                    (hterm_bd k hk p.2 V)
                    (norm_nonneg _)
                    (by have := su3CharRatio_pos (p := p.1.1) (q := p.1.2) hβ; positivity))
            _ = _ := by simp [lintegral_const, measure_univ]
        calc _ ≤ ∑' p : (ℕ × ℕ) × (ℕ × ℕ), ENNReal.ofReal
                (((irrepDim p.1.1 p.1.2 : ℝ) * su3CharRatio p.1.1 p.1.2 β *
                    (irrepDim p.1.1 p.1.2 : ℝ)) *
                 ((irrepDim p.2.1 p.2.2 : ℝ) * su3CharRatio p.2.1 p.2.2 β *
                    (irrepDim p.2.1 p.2.2 : ℝ))) := tsum_le_tsum hbd
          _ = ENNReal.ofReal (∑' p : (ℕ × ℕ) × (ℕ × ℕ),
                ((irrepDim p.1.1 p.1.2 : ℝ) * su3CharRatio p.1.1 p.1.2 β *
                    (irrepDim p.1.1 p.1.2 : ℝ)) *
                ((irrepDim p.2.1 p.2.2 : ℝ) * su3CharRatio p.2.1 p.2.2 β *
                    (irrepDim p.2.1 p.2.2 : ℝ))) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun p => by
                have := su3CharRatio_pos (p := p.1.1) (q := p.1.2) hβ
                have := su3CharRatio_pos (p := p.2.1) (q := p.2.2) hβ
                positivity) hprod_bd).symm
          _ < ⊤ := ENNReal.ofReal_lt_top

/-- Local Parseval ratio bound (re-derived because `SU3ContinuumTorus.parseval_ratio_bound` is
private). -/
private theorem parseval_ratio_bound_local {β₀ mZ MZ : ℝ} (hmZ : 0 < mZ)
    (hZ : ∀ {β : ℝ}, β₀ ≤ β →
      mZ ≤ β ^ 4 * (Real.exp (-β) * su3PlaqZ β) ∧
        β ^ 4 * (Real.exp (-β) * su3PlaqZ β) ≤ MZ) :
    ∃ CP : ℝ, 0 < CP ∧ ∀ (p q : ℕ) {β : ℝ}, 0 < β → β₀ ≤ β →
      su3CharRatio p q β ^ 2 ≤ CP * β ^ 4 / (irrepDim p q : ℝ) ^ 2 := by
  refine ⟨MZ / (16 * mZ ^ 2), ?_, fun p q {β} hβ_pos hβ => ?_⟩
  · have hMZ_pos : 0 < MZ := by
      have hb := hZ (le_refl β₀)
      linarith
    positivity
  · have h2β : β₀ ≤ 2 * β := by linarith
    have hZ1 := (hZ hβ).1
    have hZ2 := (hZ h2β).2
    have hbes := su3_bessel_inequality {(p, q)} β
    rw [Finset.sum_singleton] at hbes
    have hz_pos : 0 < su3PlaqZ β := su3PlaqZ_pos β
    have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
    have hZ2_le : su3PlaqZ (2 * β) ≤ MZ * Real.exp (2 * β) / (2 * β) ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      calc su3PlaqZ (2 * β) * (2 * β) ^ 4
          = (2 * β) ^ 4 * su3PlaqZ (2 * β) := by ring
        _ ≤ MZ / Real.exp (-(2 * β)) := (le_div_iff₀' (Real.exp_pos _)).mpr (by linarith)
        _ = MZ * Real.exp (2 * β) := by rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
    have hmZ_sq : mZ ^ 2 * Real.exp (2 * β) / β ^ 8 ≤ su3PlaqZ β ^ 2 := by
      have h1 : mZ * Real.exp β / β ^ 4 ≤ su3PlaqZ β := by
        rw [div_le_iff₀ (by positivity)]
        calc mZ * Real.exp β = mZ / Real.exp (-β) := by rw [Real.exp_neg, div_inv_eq_mul]
          _ ≤ β ^ 4 * su3PlaqZ β := (div_le_iff₀' (Real.exp_pos _)).mpr (by linarith)
          _ = su3PlaqZ β * β ^ 4 := by ring
      have hsq := mul_le_mul h1 h1 (by positivity) (by positivity)
      rw [div_mul_div_comm] at hsq
      have hlhs : mZ * Real.exp β * (mZ * Real.exp β) / (β ^ 4 * β ^ 4) =
          mZ ^ 2 * Real.exp (2 * β) / β ^ 8 := by
        have he : Real.exp β * Real.exp β = Real.exp (2 * β) := by
          rw [← Real.exp_add, two_mul]
        calc mZ * Real.exp β * (mZ * Real.exp β) / (β ^ 4 * β ^ 4)
            = mZ ^ 2 * (Real.exp β * Real.exp β) / β ^ 8 := by ring
          _ = mZ ^ 2 * Real.exp (2 * β) / β ^ 8 := by rw [he]
      rw [hlhs, ← sq] at hsq
      exact hsq
    have hdiv : su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 ≤ (MZ / (16 * mZ ^ 2)) * β ^ 4 := by
      rw [div_le_iff₀ (pow_pos hz_pos 2)]
      have hmul := mul_le_mul_of_nonneg_left hmZ_sq
        (show 0 ≤ (MZ / (16 * mZ ^ 2)) * β ^ 4 by
          have : 0 < MZ := by linarith [(hZ hβ).1, (hZ hβ).2]
          positivity)
      have hsimp : (MZ / (16 * mZ ^ 2)) * β ^ 4 * (mZ ^ 2 * Real.exp (2 * β) / β ^ 8) =
          MZ * Real.exp (2 * β) / (2 * β) ^ 4 := by
        field_simp [hmZ.ne', hβ_pos.ne']; ring
      linarith
    have hratio_sq : su3CharRatio p q β ^ 2 =
        (su3CharCoeff p q β ^ 2 / su3PlaqZ β ^ 2) / (irrepDim p q : ℝ) ^ 2 := by
      unfold su3CharRatio; field_simp [hz_pos.ne', hd_pos.ne']
    rw [hratio_sq]
    exact div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hbes (by positivity)).trans hdiv) (by positivity)

private theorem pow_mul_one_sub_tendsto_zero_deg8 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun A : ℕ => (1 - c) ^ A * ((A : ℝ) + 4) ^ 8) atTop (nhds 0) := by
  let r : ℝ := -Real.log (1 - c)
  have hr_pos : 0 < r := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hsc : Tendsto (fun A : ℕ => r * (A : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hr_pos tendsto_natCast_atTop_atTop
  have hc := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp hsc).const_mul (r ^ 8)⁻¹
  rw [mul_zero] at hc
  have hshift : Tendsto (fun A : ℕ => (1 - c) ^ A * (A : ℝ) ^ 8) atTop (nhds 0) := by
    refine hc.congr fun A => ?_
    have h1c : (1 - c) ^ A = Real.exp (-(r * (A : ℝ))) := by
      rw [← Real.rpow_natCast (1 - c) A, Real.rpow_def_of_pos (by linarith)]
      congr 1; dsimp [r]; ring
    dsimp only [Function.comp_def]
    rw [h1c, mul_pow]
    field_simp [hr_pos.ne']
  have hcomb := (hshift.comp (Filter.tendsto_add_atTop_nat 4)).const_mul ((1 - c) ^ (-4 : ℤ))
  rw [mul_zero] at hcomb
  refine hcomb.congr fun A => ?_
  dsimp only [Function.comp_def]
  rw [zpow_neg, show A + 4 = 4 + A by omega, pow_add, Nat.cast_add, Nat.cast_ofNat]
  have hne : (1 - c) ^ 4 ≠ 0 := pow_ne_zero 4 (by linarith)
  field_simp [hne]; ring

/-- Weak pointwise non-negativity `0 ≤ K_t(U)` obtained as the `A → ∞` limit of the `A`-fold
normalized Wilson convolution `su3WilsonConv A (6 A / t) U ≥ 0` using the `A ≥ 4` Regime-2
upgrade (`d_r² u_r(β)^A ≤ O(d_r⁻²)`). -/
theorem su3HeatKernel_nonneg {t : ℝ} (ht : 0 < t) (U : SU3) : 0 ≤ su3HeatKernel t U := by
  let τ : ℝ := t / 6
  have hτ : 0 < τ := by dsimp [τ]; linarith
  rcases plaqz_rescaled_bounds with ⟨β₀, mZ, MZ, hβ₀, hmZ, hMZ, hZ⟩
  rcases regime1_exponential_bound hβ₀ hMZ (fun hβ => (hZ hβ).2) with ⟨c₁, hc₁, hR1⟩
  rcases regime2_oscillation_gap hβ₀ hMZ (fun hβ => (hZ hβ).2) with ⟨c₂, hc₂_pos, hc₂_lt, hR2⟩
  rcases parseval_ratio_bound_local hmZ hZ with ⟨CP, hCP, hParseval⟩
  obtain ⟨B, hB⟩ := (pow_mul_one_sub_tendsto_zero_deg8 hc₂_pos hc₂_lt).bddAbove_range
  let B₄ : ℝ := max B 1
  have hB₄ : ∀ n : ℕ, (1 - c₂) ^ n * ((n : ℝ) + 4) ^ 8 ≤ B₄ :=
    fun n => (hB ⟨n, rfl⟩).trans (le_max_left _ _)
  let N₀ : ℕ := max 4 (Nat.ceil (β₀ * τ) + 1)
  let bound : ℕ × ℕ → ℝ := fun r =>
    (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-c₁ * τ * irrepCasimir r.1 r.2) +
      (B₄ * CP ^ 2 / τ ^ 8) * ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹
  have hb_sum : Summable bound :=
    (summable_dim_pow_mul_exp_neg_casimir 2 (mul_pos hc₁ hτ) |>.congr fun r => by
      congr 2; ring).add (summable_inv_irrepDim_sq.mul_left _)
  let F : ℕ → ℕ × ℕ → ℂ := fun k r =>
    (irrepDim r.1 r.2 : ℂ) *
      (su3CharRatio r.1 r.2 (((k + N₀ : ℕ) : ℝ) / τ) : ℂ) ^ (k + N₀) *
      su3MatChar r.1 r.2 U
  have hF_lim : ∀ r : ℕ × ℕ,
      Tendsto (fun k => F k r) atTop (nhds (su3HeatKernelTermC (t : ℂ) U r)) := fun r => by
    have hβ_top : Tendsto (fun k : ℕ => ((k + N₀ : ℕ) : ℝ) / τ) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀)).atTop_div_const hτ
    have hsig := (tendsto_beta_mul_su3StringTension r.1 r.2).comp hβ_top
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hsig.const_mul (-τ))
    have hlim_eq : Real.exp (-τ * (3 * irrepCasimir r.1 r.2)) =
        Real.exp (-(t / 2) * irrepCasimir r.1 r.2) := by
      congr 1; dsimp [τ]; ring
    rw [hlim_eq] at hexp
    have hu_lim : Tendsto (fun k : ℕ => su3CharRatio r.1 r.2 (((k + N₀ : ℕ) : ℝ) / τ) ^ (k + N₀))
        atTop (nhds (Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) := by
      refine hexp.congr fun k => ?_
      have hβ_pos : 0 < ((k + N₀ : ℕ) : ℝ) / τ :=
        div_pos (by exact_mod_cast (by omega : 0 < k + N₀)) hτ
      have hu_pos : 0 < su3CharRatio r.1 r.2 (((k + N₀ : ℕ) : ℝ) / τ) := su3CharRatio_pos hβ_pos
      unfold su3StringTension
      have harg : -τ * ((((k + N₀ : ℕ) : ℝ) / τ) *
          -Real.log (su3CharRatio r.1 r.2 (((k + N₀ : ℕ) : ℝ) / τ))) =
          ((k + N₀ : ℕ) : ℝ) * Real.log (su3CharRatio r.1 r.2 (((k + N₀ : ℕ) : ℝ) / τ)) := by
        field_simp [hτ.ne']
      dsimp only [Function.comp_def]
      rw [harg, Real.exp_nat_mul, Real.exp_log hu_pos]
    have hcl := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hu_lim).const_mul
      (irrepDim r.1 r.2 : ℂ)).mul_const (su3MatChar r.1 r.2 U)
    refine hcl.congr (fun k => by dsimp [F]; push_cast; ring) |>.trans ?_
    simp only [su3HeatKernelTermC]
    have heq : (irrepDim r.1 r.2 : ℂ) * ((Real.exp (-(t / 2) * irrepCasimir r.1 r.2) : ℝ) : ℂ) *
        su3MatChar r.1 r.2 U =
        (irrepDim r.1 r.2 : ℂ) * su3MatChar r.1 r.2 U *
          Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) := by
      rw [Complex.ofReal_exp]; push_cast; ring
    rw [heq]
  have hF_bd : ∀ k : ℕ, ∀ r : ℕ × ℕ, ‖F k r‖ ≤ bound r := fun k r => by
    let A : ℕ := k + N₀
    let β : ℝ := (A : ℝ) / τ
    have hA4 : 4 ≤ A := le_trans (le_max_left _ _) (Nat.le_add_left N₀ k)
    have hβ_ge : β₀ ≤ β := by
      have hceil : β₀ * τ ≤ ((Nat.ceil (β₀ * τ) + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil (β₀ * τ); push_cast; linarith
      have hN : ((Nat.ceil (β₀ * τ) + 1 : ℕ) : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (Nat.le_add_left N₀ k)
      exact (le_div_iff₀ hτ).mpr (hceil.trans hN)
    have hβ_pos : 0 < β := lt_of_lt_of_le (by linarith) hβ_ge
    have hu_pos : 0 < su3CharRatio r.1 r.2 β := su3CharRatio_pos hβ_pos
    have hd_nn : (0 : ℝ) ≤ (irrepDim r.1 r.2 : ℝ) := by positivity
    have hn : ‖F k r‖ ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ A := by
      dsimp [F]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hu_pos.le]
      calc (irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β ^ A * ‖su3MatChar r.1 r.2 U‖
          ≤ (irrepDim r.1 r.2 : ℝ) * su3CharRatio r.1 r.2 β ^ A * (irrepDim r.1 r.2 : ℝ) :=
            mul_le_mul_of_nonneg_left (norm_su3MatChar_le r.1 r.2 U) (by positivity)
        _ = (irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ A := by ring
    refine hn.trans ?_
    dsimp [bound]
    by_cases hreg : (r.1 + r.2 : ℝ) ≤ 32 * Real.sqrt β
    · have hu_exp := hR1 r.1 r.2 hβ_ge hreg
      have hpow : su3CharRatio r.1 r.2 β ^ A ≤ Real.exp (-c₁ * τ * irrepCasimir r.1 r.2) := by
        calc su3CharRatio r.1 r.2 β ^ A
            ≤ Real.exp (-c₁ * irrepCasimir r.1 r.2 / β) ^ A :=
              pow_le_pow_left₀ hu_pos.le hu_exp A
          _ = Real.exp (-c₁ * τ * irrepCasimir r.1 r.2) := by
              rw [← Real.exp_nat_mul]; congr 1; dsimp [β]
              have hA_ne : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
              field_simp [hτ.ne', hA_ne]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) (by positivity)
    · have hu_gap := hR2 r.1 r.2 hβ_ge (not_le.mp hreg)
      have hpar := hParseval r.1 r.2 hβ_pos hβ_ge
      have hpar4 : su3CharRatio r.1 r.2 β ^ 4 ≤ CP ^ 2 * β ^ 8 / (irrepDim r.1 r.2 : ℝ) ^ 4 := by
        have hsq := mul_le_mul hpar hpar (by positivity) (by positivity)
        convert hsq using 1 <;> ring
      have hpowA : su3CharRatio r.1 r.2 β ^ A =
          su3CharRatio r.1 r.2 β ^ (A - 4) * su3CharRatio r.1 r.2 β ^ 4 := by
        conv_lhs => rw [show A = (A - 4) + 4 by omega, pow_add]
      have hB4_le : (1 - c₂) ^ (A - 4) * (A : ℝ) ^ 8 ≤ B₄ := by
        have h1' := hB₄ (A - 4)
        have hcast : ((A - 4 : ℕ) : ℝ) + 4 = (A : ℝ) := by
          exact_mod_cast (show (A - 4 : ℕ) + 4 = A by omega)
        rwa [hcast] at h1'
      have hd_pos : (0 : ℝ) < (irrepDim r.1 r.2 : ℝ) := by exact_mod_cast irrepDim_pos r.1 r.2
      have htail : (irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ A ≤
          (B₄ * CP ^ 2 / τ ^ 8) * ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹ := by
        calc (irrepDim r.1 r.2 : ℝ) ^ 2 * su3CharRatio r.1 r.2 β ^ A
            ≤ (irrepDim r.1 r.2 : ℝ) ^ 2 *
                ((1 - c₂) ^ (A - 4) * (CP ^ 2 * β ^ 8 / (irrepDim r.1 r.2 : ℝ) ^ 4)) := by
              rw [hpowA]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (pow_le_pow_left₀ hu_pos.le hu_gap (A - 4)) hpar4
                  (by positivity) (by positivity))
                (sq_nonneg _)
          _ = ((1 - c₂) ^ (A - 4) * (A : ℝ) ^ 8) *
                (CP ^ 2 / τ ^ 8 * ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹) := by
              dsimp [β]; rw [div_pow]; field_simp [hd_pos.ne', hτ.ne']
          _ ≤ B₄ * (CP ^ 2 / τ ^ 8 * ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_right hB4_le (by positivity)
          _ = (B₄ * CP ^ 2 / τ ^ 8) * ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹ := by ring
      exact le_add_of_nonneg_of_le (by positivity) htail
  have htsum_lim : Tendsto (fun k => (su3WilsonConv (k + N₀) (((k + N₀ : ℕ) : ℝ) / τ) U : ℂ))
      atTop (nhds (su3HeatKernelC (t : ℂ) U)) := by
    have hdom := tendsto_tsum_of_dominated_convergence hb_sum hF_lim
      (Filter.Eventually.of_forall hF_bd)
    refine hdom.congr fun k => ?_
    have hA1 : 1 ≤ k + N₀ := by have : 4 ≤ N₀ := le_max_left _ _; omega
    have hβ_pos : 0 < ((k + N₀ : ℕ) : ℝ) / τ :=
      div_pos (by exact_mod_cast (by omega : 0 < k + N₀)) hτ
    exact (su3WilsonConv_spectral hA1 hβ_pos U).symm
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp htsum_lim
  exact ge_of_tendsto hre_lim (Filter.Eventually.of_forall fun k =>
    (su3WilsonConv_nonneg_and_cont (((k + N₀ : ℕ) : ℝ) / τ) (k + N₀)).1 U)

/-- Holomorphicity of `z ↦ su3HeatKernelC z U` on the open right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_su3HeatKernelC (U : SU3) :
    DifferentiableOn ℂ (fun z : ℂ => su3HeatKernelC z U) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hre_pos : 0 < z₀.re / 2 := by linarith [Set.mem_ofPred_eq.mp hz₀]
  let S : Set ℂ := {z : ℂ | z₀.re / 2 < z.re}
  have hS_open : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hz₀_mem : z₀ ∈ S := by dsimp [S]; linarith
  have hdiff_S : DifferentiableOn ℂ (fun z : ℂ => su3HeatKernelC z U) S :=
    differentiableOn_tsum_of_summable_norm
      (summable_dim_sq_mul_exp_neg_casimir hre_pos)
      (fun r => (by unfold su3HeatKernelTermC; fun_prop :
        Differentiable ℂ (fun z : ℂ => su3HeatKernelTermC z U r)).differentiableOn)
      hS_open
      (fun r z hz => norm_su3HeatKernelTermC_le (le_of_lt hz) U r)
  exact (hdiff_S.differentiableAt (hS_open.mem_nhds hz₀_mem)).differentiableWithinAt

/-- Strict pointwise positivity `0 < K_t(U)` for all `t > 0` and all `U ∈ SU(3)`. -/
theorem su3HeatKernel_pos {t : ℝ} (ht : 0 < t) (U : SU3) : 0 < su3HeatKernel t U := by
  refine lt_of_le_of_ne (su3HeatKernel_nonneg ht U) ?_
  intro hzero
  have hzero_seg : ∀ u ∈ Set.Ioo (0 : ℝ) t, su3HeatKernelC (u : ℂ) U = 0 := by
    intro u hu
    have htu : 0 < t - u := by linarith [hu.2]
    have hsem := su3HeatKernel_semigroup hu.1 htu U
    rw [show u + (t - u) = t by ring, ← hzero] at hsem
    have hcont : Continuous (fun V : SU3 =>
        su3HeatKernel u (U * V⁻¹) * su3HeatKernel (t - u) V) :=
      ((continuous_su3HeatKernel_slice hu.1).comp (continuous_const.mul continuous_inv)).mul
        (continuous_su3HeatKernel_slice htu)
    have hnn : ∀ V : SU3, 0 ≤ su3HeatKernel u (U * V⁻¹) * su3HeatKernel (t - u) V :=
      fun V => mul_nonneg (su3HeatKernel_nonneg hu.1 _) (su3HeatKernel_nonneg htu _)
    have hae : (fun V : SU3 => su3HeatKernel u (U * V⁻¹) * su3HeatKernel (t - u) V) =ᵐ[su3Haar]
        0 := (integral_eq_zero_iff_of_nonneg hnn
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
          hsem
    have hpt0 : su3HeatKernel u (U * (1 : SU3)⁻¹) * su3HeatKernel (t - u) 1 = 0 := by
      have hall := (Continuous.ae_eq_iff_eq su3Haar hcont continuous_const).mp hae
      exact congrFun hall 1
    have hpos1 : 0 < su3HeatKernel (t - u) 1 :=
      lt_of_lt_of_le zero_lt_one (one_le_su3HeatKernel_one htu)
    simp only [inv_one, mul_one] at hpt0
    have hre0 : su3HeatKernel u U = 0 := (mul_eq_zero.mp hpt0).resolve_right hpos1.ne'
    rw [← su3HeatKernelC_ofReal_eq u U, hre0, Complex.ofReal_zero]
  let Ω : Set ℂ := {z : ℂ | 0 < z.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_conn : IsPreconnected Ω := (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have hanal : AnalyticOnNhd ℂ (fun z : ℂ => su3HeatKernelC z U) Ω :=
    (differentiableOn_su3HeatKernelC U).analyticOnNhd hΩ_open
  let z₀ : ℂ := ((t / 2 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ Ω := by dsimp [Ω, z₀]; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, su3HeatKernelC z U = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    rcases hV with ⟨W, hW_open, hz₀W, hWV⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hW_open z₀ hz₀W
    let δ : ℝ := min (ε / 2) (t / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    let z₁ : ℂ := ((t / 2 + δ : ℝ) : ℂ)
    refine ⟨z₁, hWV ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball]
      have hd : dist z₁ z₀ = δ := by
        dsimp [z₁, z₀]
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          show t / 2 + δ - t / 2 = δ by ring, abs_of_pos hδ_pos]
      rw [hd]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [z₁, z₀, Complex.ofReal_re] at hre
      linarith
    · refine hzero_seg (t / 2 + δ) ⟨by linarith, ?_⟩
      linarith [min_le_right (ε / 2) (t / 4)]
  have hall0 := hanal.eqOn_zero_of_preconnected_of_frequently_eq_zero hΩ_conn hz₀_mem hfreq
  have hcontra : Tendsto (fun s : ℝ => su3HeatKernel s U) atTop (nhds 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have h0 := hall0 (show (s : ℂ) ∈ Ω by simpa [Ω] using hs)
      simp [su3HeatKernel, h0])
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hcontra (tendsto_su3HeatKernel_atTop U)
  norm_num at h01

end

end BotgeAnalysisLean
