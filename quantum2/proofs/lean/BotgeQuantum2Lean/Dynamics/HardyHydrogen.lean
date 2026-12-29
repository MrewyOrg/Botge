/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Dynamics.FreeSchrodinger
public import BotgeQuantum2Lean.Dynamics.KatoRellich
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sharp Hardy Inequality, Coulomb Operator, and Stability of the Hydrogen Atom

Proves the sharp `n`-dimensional Hardy inequality (`n ≥ 3`), constructs the self-adjoint 3D
attractive Coulomb multiplication operator `V_Z(x) = -Z / ‖x‖`, derives its infinitesimal
relative bound with respect to `-Δ` directly from 3D Hardy + Cauchy–Schwarz + AM-GM, applies
`kato_rellich` to construct the self-adjoint hydrogen Hamiltonian `H_Z = -Δ - Z / ‖x‖` on
`H²(ℝ³)`, proves the stability lower bound `-Z² ‖ψ‖² ≤ Re⟨ψ, H_Z ψ⟩`, and exhibits a strictly
negative-energy Gaussian trial state for every `Z > 0`.

Main results:
* `hardy_schwartz` and `hardy_freeLaplacian_domain` (`n ≥ 3`).
* `coulombOp Z`, `coulombOp_isSelfAdjoint`, and `freeLaplacian_le_coulomb_domain`.
* `coulomb_rel_bound`: `‖V_Z ψ‖ ≤ a ‖-Δ ψ‖ + (Z² / a) ‖ψ‖` for every `a > 0`.
* `hydrogenHamiltonian Z`, `hydrogen_selfAdjoint`, `hydrogen_stability_bound`,
  `hydrogen_negative_energy_witness`.
* `thm_kato_rellich_hydrogen`: Lecture 8 capstone (`thm:q2-kato-rellich-hydrogen`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace FourierTransform Topology ENNReal BigOperators SchwartzMap
open scoped LineDeriv
open MeasureTheory Filter Complex Real

namespace BotgeQuantum2Lean.Dynamics

open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Core

/-! ### Coordinate partial derivatives and kinetic energy identity for Schwartz states -/

section KineticEnergy

/-- Unit basis vector `e_j` in `ℝⁿ`. -/
def stdBasisVec (n : ℕ) (j : Fin n) : Rn n := EuclideanSpace.single j (1 : ℝ)

/-- Plancherel identity relating `∑_j ‖∂_j f‖_{L²}²` to `Re⟨f, -Δ f⟩` on Schwartz functions. -/
theorem sum_lineDeriv_norm_sq_eq_laplacian_re (n : ℕ) (f : 𝓢(Rn n, ℂ)) :
    (∑ j : Fin n, ∫ x : Rn n, ‖(∂_{stdBasisVec n j} f) x‖ ^ 2) =
      (⟪f.toLp 2 volume,
        freeLaplacian n ⟨f.toLp 2 volume, schwartz_mem_freeLaplacian_domain n f⟩⟫_ℂ).re := by
  have hterm : ∀ j : Fin n,
      (∫ x : Rn n, ‖(∂_{stdBasisVec n j} f) x‖ ^ 2) =
        ∫ ξ : Rn n, (ξ j) ^ 2 * ‖physFourier (Rn n) (f.toLp 2 volume) ξ‖ ^ 2 := by
    intro j
    let df : 𝓢(Rn n, ℂ) := ∂_{stdBasisVec n j} f
    have hL2 : (∫ x : Rn n, ‖df x‖ ^ 2) = ‖physFourier (Rn n) (df.toLp 2 volume)‖ ^ 2 := by
      rw [(physFourier (Rn n)).norm_map, L2_norm_sq_eq_integral]
      exact integral_congr_ae (df.coeFn_toLp 2 volume |>.symm.mono fun x hx => by
        dsimp only; rw [hx])
    rw [hL2, L2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [physFourier_schwartz_coeFn df, physFourier_schwartz_coeFn f] with ξ hdf hf
    rw [hdf, hf]
    have hfour : physFourierFun df ξ =
        (Complex.I * (ξ j : ℂ)) * physFourierFun f ξ := by
      rw [physFourierFun_eq_fourier, physFourierFun_eq_fourier, finrank_euclideanSpace_fin]
      change (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          (𝓕 df) ((2 * Real.pi)⁻¹ • ξ) = _
      rw [SchwartzMap.fourier_lineDerivOp_eq]
      have htg : Function.HasTemperateGrowth (fun x : Rn n => inner ℝ x (stdBasisVec n j)) :=
        ((innerSL ℝ).flip (stdBasisVec n j)).hasTemperateGrowth
      simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul,
        inner_smul_left, RCLike.conj_to_real]
      have hinner : ⟪ξ, stdBasisVec n j⟫_ℝ = ξ j := by
        simp [stdBasisVec, EuclideanSpace.inner_single_right]
      rw [hinner]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
      change (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          ((2 * (Real.pi : ℂ) * Complex.I) *
            ((((2 * Real.pi)⁻¹ * ξ j : ℝ) : ℂ) * (𝓕 f) ((2 * Real.pi)⁻¹ • ξ))) =
          (Complex.I * (ξ j : ℂ)) *
            ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (𝓕 f) ((2 * Real.pi)⁻¹ • ξ))
      push_cast
      field_simp [h2pi]
    rw [hfour, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hterm]
  have hint_j : ∀ j : Fin n,
      Integrable (fun ξ : Rn n => (ξ j) ^ 2 * ‖physFourier (Rn n) (f.toLp 2 volume) ξ‖ ^ 2)
        volume := by
    intro j
    have hmem := (mem_freeLaplacian_domain_iff n (f.toLp 2 volume)).mp
      (schwartz_mem_freeLaplacian_domain n f)
    have hnorm_sq : Integrable
        (fun ξ : Rn n => ‖ξ‖ ^ 2 * ‖physFourier (Rn n) (f.toLp 2 volume) ξ‖ ^ 2) volume := by
      have h1 : Integrable
          (fun ξ : Rn n => ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) * physFourier (Rn n) (f.toLp 2 volume) ξ‖ *
            ‖physFourier (Rn n) (f.toLp 2 volume) ξ‖) volume :=
        hmem.norm.integrable_mul (Lp.memLp (physFourier (Rn n) (f.toLp 2 volume))).norm
      refine h1.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; ring
    refine hnorm_sq.mono'
      (((EuclideanSpace.proj j).continuous.pow 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).norm.pow 2))
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm := Finset.single_le_sum (fun i _ => sq_nonneg ‖ξ i‖) (Finset.mem_univ j)
      simpa [Real.norm_eq_abs, sq_abs] using hterm
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  rw [← integral_finsetSum Finset.univ (fun j _ => hint_j j)]
  have hsum_eq : (fun ξ : Rn n =>
      ∑ j : Fin n, (ξ j) ^ 2 * ‖physFourier (Rn n) (f.toLp 2 volume) ξ‖ ^ 2) =
      fun ξ : Rn n => ‖ξ‖ ^ 2 * ‖physFourier (Rn n) (f.toLp 2 volume) ξ‖ ^ 2 := by
    funext ξ
    rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [hsum_eq, show (⟪f.toLp 2 volume,
        freeLaplacian n ⟨f.toLp 2 volume, schwartz_mem_freeLaplacian_domain n f⟩⟫_ℂ) =
      ∫ ξ : Rn n, ((‖ξ‖ ^ 2 * ‖physFourier (Rn n) (f.toLp 2 volume) ξ‖ ^ 2 : ℝ) : ℂ) from
    freeLaplacian_inner_eq n ⟨f.toLp 2 volume, schwartz_mem_freeLaplacian_domain n f⟩]
  have hint_c : Integrable (fun ξ : Rn n =>
      ((‖ξ‖ ^ 2 * ‖physFourier (Rn n) (f.toLp 2 volume) ξ‖ ^ 2 : ℝ) : ℂ)) volume := by
    have hmem := (mem_freeLaplacian_domain_iff n (f.toLp 2 volume)).mp
      (schwartz_mem_freeLaplacian_domain n f)
    have hmul : Integrable (fun ξ : Rn n =>
        star (physFourier (Rn n) (f.toLp 2 volume) ξ) *
          (((‖ξ‖ ^ 2 : ℝ) : ℂ) * physFourier (Rn n) (f.toLp 2 volume) ξ)) volume :=
      (Lp.memLp (physFourier (Rn n) (f.toLp 2 volume))).star.integrable_mul hmem
    refine hmul.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← mul_assoc, mul_comm (star _), mul_assoc, Complex.star_def, Complex.conj_mul']
    push_cast; ring
  have hcomm := (Complex.reCLM.integral_comp_comm hint_c).symm
  change (∫ ξ : Rn n, ((‖ξ‖ ^ 2 * ‖physFourier (Rn n) (f.toLp 2 volume) ξ‖ ^ 2 : ℝ) : ℂ)).re =
    ∫ ξ : Rn n, ((‖ξ‖ ^ 2 * ‖physFourier (Rn n) (f.toLp 2 volume) ξ‖ ^ 2 : ℝ) : ℂ).re at hcomm
  simpa [Complex.ofReal_re, ← Complex.ofReal_pow] using hcomm.symm

end KineticEnergy

/-! ### Sharp `n`-dimensional Hardy inequality (`n ≥ 3`) -/

section Hardy

/-- Regularized 1D integration-by-parts identity for a coordinate vector field
`u_j(x) = x_j / (‖x‖² + ε²)` against `‖f(x)‖²` for `f : 𝓢(Rn n, ℂ)`. -/
private lemma coord_ibp_schwartz (n : ℕ) (f : 𝓢(Rn n, ℂ)) {ε : ℝ} (hε : 0 < ε) (j : Fin n) :
    (∫ x : Rn n, (x j / (‖x‖ ^ 2 + ε ^ 2)) *
        (2 * (star (f x) * (∂_{stdBasisVec n j} f) x).re)) =
      -∫ x : Rn n, ((1 / (‖x‖ ^ 2 + ε ^ 2)) - 2 * (x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) *
        ‖f x‖ ^ 2 := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    let e : Rn (m + 1) ≃ᵐ ℝ × (Fin m → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j)
    let mp : MeasurePreserving e volume (volume.prod volume) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j)
    let g1 (x : Rn (m + 1)) : ℝ :=
      (x j / (‖x‖ ^ 2 + ε ^ 2)) *
        (2 * (star (f x) * (∂_{stdBasisVec (m + 1) j} f) x).re)
    let g2 (x : Rn (m + 1)) : ℝ :=
      ((1 / (‖x‖ ^ 2 + ε ^ 2)) - 2 * (x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖f x‖ ^ 2
    have hnorm_e : ∀ p : ℝ × (Fin m → ℝ),
        ‖e.symm p‖ ^ 2 = p.1 ^ 2 + ∑ i : Fin m, (p.2 i) ^ 2 := by
      intro p
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ k : Fin (m + 1),
          (e.symm p) k = Fin.insertNth (α := fun _ => ℝ) j p.1 p.2 k := by
        intro k; rfl
      simp_rw [hcoord, Real.norm_eq_abs, sq_abs]
      exact Fin.sum_univ_succAbove
        (fun k => (Fin.insertNth (α := fun _ => ℝ) j p.1 p.2 k) ^ 2) j |>.trans (by
          simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove])
    have hu_bound : ∀ x : Rn (m + 1), |x j / (‖x‖ ^ 2 + ε ^ 2)| ≤ ε⁻¹ := by
      intro x
      rw [abs_div, abs_of_pos (by positivity : 0 < ‖x‖ ^ 2 + ε ^ 2)]
      have hxj : |x j| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      have hquad : ‖x‖ * ε ≤ ‖x‖ ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ε)]
      rw [div_le_iff₀ (by positivity)]
      calc |x j| ≤ ‖x‖ := hxj
        _ = ε⁻¹ * (‖x‖ * ε) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * (‖x‖ ^ 2 + ε ^ 2) := mul_le_mul_of_nonneg_left hquad (by positivity)
    have hdu_bound : ∀ x : Rn (m + 1),
        |1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * (x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2| ≤
          3 / ε ^ 2 := by
      intro x
      have hr : ε ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 := by linarith [sq_nonneg ‖x‖]
      have hx2 : (x j) ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 := by
        have h1 : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have ht := Finset.single_le_sum (fun i _ => sq_nonneg ‖x i‖) (Finset.mem_univ j)
          simpa [Real.norm_eq_abs, sq_abs] using ht
        linarith [sq_nonneg ε]
      have h1 : |1 / (‖x‖ ^ 2 + ε ^ 2)| ≤ 1 / ε ^ 2 := by
        rw [abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (by positivity) hr
      have h2 : |2 * (x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2| ≤ 2 / ε ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (‖x‖ ^ 2 + ε ^ 2)]
      calc _ ≤ |1 / (‖x‖ ^ 2 + ε ^ 2)| + |2 * (x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2| :=
            abs_sub _ _
        _ ≤ 1 / ε ^ 2 + 2 / ε ^ 2 := add_le_add h1 h2
        _ = 3 / ε ^ 2 := by ring
    have hg1_int : Integrable g1 volume := by
      let df := ∂_{stdBasisVec (m + 1) j} f
      have hdom : Integrable (fun x : Rn (m + 1) => (2 * ε⁻¹) * (‖f x‖ * ‖df x‖)) volume :=
        ((f.memLp 2 volume).norm.integrable_mul (df.memLp 2 volume).norm).const_mul (2 * ε⁻¹)
      refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun x => ?_)
      · exact ((EuclideanSpace.proj j).continuous.div (by fun_prop)
          (fun x => by positivity)).mul (by fun_prop)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hre : |(star (f x) * df x).re| ≤ ‖f x‖ * ‖df x‖ := by
          calc _ ≤ ‖star (f x) * df x‖ := Complex.abs_re_le_norm _
            _ = ‖f x‖ * ‖df x‖ := by rw [norm_mul, norm_star]
        calc _ ≤ ε⁻¹ * (2 * (‖f x‖ * ‖df x‖)) :=
              mul_le_mul (hu_bound x) (mul_le_mul_of_nonneg_left hre (by norm_num))
                (by positivity) (by positivity)
          _ = (2 * ε⁻¹) * (‖f x‖ * ‖df x‖) := by ring
    have hg2_int : Integrable g2 volume := by
      have hdom : Integrable (fun x : Rn (m + 1) => (3 / ε ^ 2) * ‖f x‖ ^ 2) volume :=
        ((f.memLp 2 volume).integrable_norm_pow (by norm_num)).const_mul (3 / ε ^ 2)
      refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun x => ?_)
      · exact ((continuous_const.div (by fun_prop) (fun x => by positivity)).sub
          ((continuous_const.mul ((EuclideanSpace.proj j).continuous.pow 2)).div
            (by fun_prop) (fun x => by positivity))).mul (by fun_prop)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
        exact mul_le_mul_of_nonneg_right (hdu_bound x) (sq_nonneg _)
    have hg1_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => g1 (e.symm p))
        (volume.prod volume) := by
      rw [← mp.symm.integrable_comp_emb e.symm.measurableEmbedding] at hg1_int
      exact hg1_int
    have hg2_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => g2 (e.symm p))
        (volume.prod volume) := by
      rw [← mp.symm.integrable_comp_emb e.symm.measurableEmbedding] at hg2_int
      exact hg2_int
    have hf2_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => ‖f (e.symm p)‖ ^ 2)
        (volume.prod volume) := by
      have h := (f.memLp 2 volume).integrable_norm_pow (by norm_num)
      rw [← mp.symm.integrable_comp_emb e.symm.measurableEmbedding] at h
      exact h
    have hprod_uv : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        (p.1 / (‖e.symm p‖ ^ 2 + ε ^ 2)) * ‖f (e.symm p)‖ ^ 2) (volume.prod volume) := by
      refine (hf2_prod.const_mul ε⁻¹).mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hc : Continuous (fun p : ℝ × (Fin m → ℝ) => e.symm p) := by
          refine (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp ?_
          exact continuous_pi fun k => by
            change Continuous fun p : ℝ × (Fin m → ℝ) =>
              Fin.insertNth (α := fun _ => ℝ) j p.1 p.2 k
            by_cases hk : k = j
            · subst hk; simpa [Fin.insertNth_apply_same] using continuous_fst
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
              rw [show (fun p : ℝ × (Fin m → ℝ) =>
                  Fin.insertNth (α := fun _ => ℝ) j p.1 p.2 (j.succAbove i)) =
                fun p => p.2 i from funext fun p => by simp [Fin.insertNth_apply_succAbove]]
              exact (continuous_apply i).comp continuous_snd
        exact ((continuous_fst.div (by fun_prop) (fun p => by positivity)).mul
          ((f.continuous.comp hc).norm.pow 2)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f (e.symm p)‖)]
        have hp1 : p.1 = (e.symm p) j := by
          change p.1 = Fin.insertNth (α := fun _ => ℝ) j p.1 p.2 j
          simp [Fin.insertNth_apply_same]
        rw [hp1]
        exact mul_le_mul_of_nonneg_right (hu_bound (e.symm p)) (sq_nonneg _)
    -- Rewrite both integrals over `ℝ × (Fin m → ℝ)` and integrate by parts in the `ℝ` variable.
    change ∫ x : Rn (m + 1), g1 x = -∫ x : Rn (m + 1), g2 x
    rw [← mp.symm.integral_comp' g1, ← mp.symm.integral_comp' g2,
      integral_prod_symm _ hg1_prod, integral_prod_symm _ hg2_prod, ← integral_neg]
    have hslice1 : ∀ᵐ y : Fin m → ℝ ∂volume,
        Integrable (fun t : ℝ => g1 (e.symm (t, y))) volume :=
      (integrable_prod_iff' hg1_prod.aestronglyMeasurable).mp hg1_prod |>.1
    have hslice2 : ∀ᵐ y : Fin m → ℝ ∂volume,
        Integrable (fun t : ℝ => g2 (e.symm (t, y))) volume :=
      (integrable_prod_iff' hg2_prod.aestronglyMeasurable).mp hg2_prod |>.1
    have hslice_uv : ∀ᵐ y : Fin m → ℝ ∂volume,
        Integrable (fun t : ℝ =>
          (t / (‖e.symm (t, y)‖ ^ 2 + ε ^ 2)) * ‖f (e.symm (t, y))‖ ^ 2) volume :=
      (integrable_prod_iff' hprod_uv.aestronglyMeasurable).mp hprod_uv |>.1
    apply integral_congr_ae
    filter_upwards [hslice1, hslice2, hslice_uv] with y hy1 hy2 hyuv
    let c : ℝ := (∑ i : Fin m, (y i) ^ 2) + ε ^ 2
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    let u : ℝ → ℝ := fun t => t / (t ^ 2 + c)
    let u' : ℝ → ℝ := fun t => 1 / (t ^ 2 + c) - 2 * t ^ 2 / (t ^ 2 + c) ^ 2
    let v : ℝ → ℝ := fun t => ‖f (e.symm (t, y))‖ ^ 2
    let v' : ℝ → ℝ := fun t =>
      2 * (star (f (e.symm (t, y))) *
        (∂_{stdBasisVec (m + 1) j} f) (e.symm (t, y))).re
    have hden_eq : ∀ t : ℝ, ‖e.symm (t, y)‖ ^ 2 + ε ^ 2 = t ^ 2 + c := fun t => by
      rw [hnorm_e (t, y)]; dsimp only [c]; ring
    have hxj_eq : ∀ t : ℝ, (e.symm (t, y)) j = t := fun t => by
      change Fin.insertNth (α := fun _ => ℝ) j t y j = t; simp [Fin.insertNth_apply_same]
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t => by
      have hd : HasDerivAt (fun s : ℝ => s ^ 2 + c) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const c
      have hq := (hasDerivAt_id t).div hd (by positivity)
      refine hq.congr_deriv ?_
      dsimp only [u', id]; field_simp [show t ^ 2 + c ≠ 0 by positivity]
    have hv_deriv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t => by
      have hline : HasDerivAt (fun s : ℝ => e.symm (s, y)) (stdBasisVec (m + 1) j) t := by
        have hfun : (fun s : ℝ => e.symm (s, y)) =
            fun s : ℝ => e.symm (0, y) + s • stdBasisVec (m + 1) j := by
          funext s; ext k
          change Fin.insertNth (α := fun _ => ℝ) j s y k =
            Fin.insertNth (α := fun _ => ℝ) j 0 y k + s * stdBasisVec (m + 1) j k
          by_cases hk : k = j
          · subst hk; simp [Fin.insertNth_apply_same, stdBasisVec]
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
            simp [Fin.insertNth_apply_succAbove, stdBasisVec, hk]
        rw [hfun]
        simpa using ((hasDerivAt_id t).smul_const (stdBasisVec (m + 1) j)).const_add
          (e.symm (0, y))
      have hf_d : HasDerivAt (fun s : ℝ => f (e.symm (s, y)))
          ((∂_{stdBasisVec (m + 1) j} f) (e.symm (t, y))) t := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        exact (f.differentiableAt.hasFDerivAt).comp_hasDerivAt t hline
      have hre_d : HasDerivAt (fun s : ℝ => (f (e.symm (s, y))).re)
          ((∂_{stdBasisVec (m + 1) j} f) (e.symm (t, y))).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf_d
      have him_d : HasDerivAt (fun s : ℝ => (f (e.symm (s, y))).im)
          ((∂_{stdBasisVec (m + 1) j} f) (e.symm (t, y))).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf_d
      have hsq_eq : v = fun s : ℝ =>
          (f (e.symm (s, y))).re ^ 2 + (f (e.symm (s, y))).im ^ 2 := by
        funext s; dsimp only [v]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq_eq]
      have hsum_d := (hre_d.pow 2).add (him_d.pow 2)
      convert hsum_d using 1
      dsimp only [v']
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ => hu_deriv t) (fun t _ => hv_deriv t)
      (by
        refine hy1.congr (Eventually.of_forall fun t => ?_)
        change (e.symm (t, y) j / (‖e.symm (t, y)‖ ^ 2 + ε ^ 2)) *
            (2 * (star (f (e.symm (t, y))) * (∂_{stdBasisVec (m + 1) j} f) (e.symm (t, y))).re) =
          u t * v' t
        rw [hxj_eq, hden_eq])
      (by
        refine hy2.congr (Eventually.of_forall fun t => ?_)
        change ((1 / (‖e.symm (t, y)‖ ^ 2 + ε ^ 2)) -
            2 * (e.symm (t, y) j) ^ 2 / (‖e.symm (t, y)‖ ^ 2 + ε ^ 2) ^ 2) *
            ‖f (e.symm (t, y))‖ ^ 2 = u' t * v t
        rw [hxj_eq, hden_eq])
      (by
        refine hyuv.congr (Eventually.of_forall fun t => ?_)
        change (t / (‖e.symm (t, y)‖ ^ 2 + ε ^ 2)) * ‖f (e.symm (t, y))‖ ^ 2 = u t * v t
        rw [hden_eq])
    simpa [g1, g2, u, u', v, v', hxj_eq, hden_eq] using hibp

/-- **Sharp `n`-dimensional Hardy inequality on Schwartz space** (`n ≥ 3`). -/
theorem hardy_schwartz {n : ℕ} (hn : 3 ≤ n) (f : 𝓢(Rn n, ℂ)) :
    ∫⁻ x : Rn n, ENNReal.ofReal (((n - 2 : ℝ) / 2) ^ 2 * (‖f x‖ ^ 2 / ‖x‖ ^ 2)) ≤
      ENNReal.ofReal
        (⟪f.toLp 2 volume,
          freeLaplacian n ⟨f.toLp 2 volume, schwartz_mem_freeLaplacian_domain n f⟩⟫_ℂ).re := by
  have hkin : (∑ j : Fin n, ∫ x : Rn n, ‖(∂_{stdBasisVec n j} f) x‖ ^ 2) =
      (⟪f.toLp 2 volume,
        freeLaplacian n ⟨f.toLp 2 volume, schwartz_mem_freeLaplacian_domain n f⟩⟫_ℂ).re :=
    sum_lineDeriv_norm_sq_eq_laplacian_re n f
  have hreg : ∀ ε : ℝ, 0 < ε →
      ((n - 2 : ℝ) / 2) ^ 2 * ∫ x : Rn n, ‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
        (⟪f.toLp 2 volume,
          freeLaplacian n ⟨f.toLp 2 volume, schwartz_mem_freeLaplacian_domain n f⟩⟫_ℂ).re := by
    intro ε hε
    set A : ℝ := ∫ x : Rn n, ‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)
    set K : ℝ :=
      (⟪f.toLp 2 volume,
        freeLaplacian n ⟨f.toLp 2 volume, schwartz_mem_freeLaplacian_domain n f⟩⟫_ℂ).re
    have hA_nn : 0 ≤ A := integral_nonneg fun _ => by positivity
    have hK_nn : 0 ≤ K := freeLaplacian_inner_re_nonneg n _
    have hA_int : Integrable (fun x : Rn n => ‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) volume := by
      refine ((f.memLp 2 volume).integrable_norm_pow (by norm_num) |>.const_mul (ε ^ 2)⁻¹).mono'
        ((f.continuous.norm.pow 2).div (by fun_prop) (fun _ => by positivity)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (by linarith [sq_nonneg ‖x‖])) (sq_nonneg _)
    have hsum_lhs_int : ∀ j : Fin n, Integrable (fun x : Rn n =>
        (x j / (‖x‖ ^ 2 + ε ^ 2)) *
          (2 * (star (f x) * (∂_{stdBasisVec n j} f) x).re)) volume := by
      intro j
      let df := ∂_{stdBasisVec n j} f
      have hdom := ((f.memLp 2 volume).norm.integrable_mul (df.memLp 2 volume).norm).const_mul
        (2 * ε⁻¹)
      refine hdom.mono' (((EuclideanSpace.proj j).continuous.div (by fun_prop)
          (fun _ => by positivity)).mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hxj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      have hu : |x j / (‖x‖ ^ 2 + ε ^ 2)| ≤ ε⁻¹ := by
        have hd_pos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
        rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
        have : ‖x‖ * ε ≤ ‖x‖ ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ε)]
        calc |x.ofLp j| ≤ ‖x‖ := hxj
          _ = ε⁻¹ * (‖x‖ * ε) := by field_simp [hε.ne']
          _ ≤ ε⁻¹ * (‖x‖ ^ 2 + ε ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      have hre : |(star (f x) * df x).re| ≤ ‖f x‖ * ‖df x‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
      calc _ ≤ ε⁻¹ * (2 * (‖f x‖ * ‖df x‖)) :=
            mul_le_mul hu (mul_le_mul_of_nonneg_left hre (by norm_num))
              (by positivity) (by positivity)
        _ = (2 * ε⁻¹) * (‖f x‖ * ‖df x‖) := by ring
    have hsum_rhs_int : ∀ j : Fin n, Integrable (fun x : Rn n =>
        ((1 / (‖x‖ ^ 2 + ε ^ 2)) - 2 * (x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖f x‖ ^ 2) volume := by
      intro j
      have hdom := ((f.memLp 2 volume).integrable_norm_pow (by norm_num)).const_mul (3 / ε ^ 2)
      refine hdom.mono' (((continuous_const.div (by fun_prop) (fun _ => by positivity)).sub
          ((continuous_const.mul ((EuclideanSpace.proj j).continuous.pow 2)).div
            (by fun_prop) (fun _ => by positivity))).mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
      have h1 : |1 / (‖x‖ ^ 2 + ε ^ 2)| ≤ 1 / ε ^ 2 := by
        rw [abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (by positivity) (by linarith [sq_nonneg ‖x‖])
      have hx2 : (x j) ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 := by
        have : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have ht := Finset.single_le_sum (fun i _ => sq_nonneg ‖x i‖) (Finset.mem_univ j)
          simpa [Real.norm_eq_abs, sq_abs] using ht
        linarith [sq_nonneg ε]
      have h2 : |2 * (x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2| ≤ 2 / ε ^ 2 := by
        rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (‖x‖ ^ 2 + ε ^ 2),
          show ε ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 by linarith [sq_nonneg ‖x‖]]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by
          calc |1 / (‖x‖ ^ 2 + ε ^ 2)| + |2 * (x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2|
              ≤ 1 / ε ^ 2 + 2 / ε ^ 2 := add_le_add h1 h2
            _ = 3 / ε ^ 2 := by ring)) (sq_nonneg _)
    -- Sum `coord_ibp_schwartz` over `j : Fin n`.
    have hsum_ibp : (∫ x : Rn n, ∑ j : Fin n,
          ((1 / (‖x‖ ^ 2 + ε ^ 2)) - 2 * (x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖f x‖ ^ 2) =
        -∫ x : Rn n, ∑ j : Fin n, (x j / (‖x‖ ^ 2 + ε ^ 2)) *
          (2 * (star (f x) * (∂_{stdBasisVec n j} f) x).re) := by
      rw [integral_finsetSum _ (fun j _ => hsum_rhs_int j),
        integral_finsetSum _ (fun j _ => hsum_lhs_int j), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by linarith [coord_ibp_schwartz n f hε j]
    -- Pointwise divergence lower bound: `∑_j ∂_j(x_j / rε) ≥ (n - 2) / rε`.
    have hdiv_lb : ∀ x : Rn n,
        (n - 2 : ℝ) * (‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ≤
          ∑ j : Fin n,
            ((1 / (‖x‖ ^ 2 + ε ^ 2)) - 2 * (x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) * ‖f x‖ ^ 2 := by
      intro x
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
      have hxs : ∑ j : Fin n, (x j) ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [hxs]
      have hfrac : (n - 2 : ℝ) / (‖x‖ ^ 2 + ε ^ 2) ≤
          (n : ℝ) * (1 / (‖x‖ ^ 2 + ε ^ 2)) - 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
        have hd : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
        field_simp [hd.ne']
        nlinarith [sq_nonneg ε]
      calc (n - 2 : ℝ) * (‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2))
          = ((n - 2 : ℝ) / (‖x‖ ^ 2 + ε ^ 2)) * ‖f x‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
    -- Pointwise AM-GM bound on the RHS for any `t > 0`:
    -- `-2 ∑_j (x_j/rε) Re(f̄ ∂_j f) ≤ t (‖f‖²/rε) + t⁻¹ ∑_j ‖∂_j f‖²`!
    have hgrad_int : ∀ j : Fin n,
        Integrable (fun x : Rn n => ‖(∂_{stdBasisVec n j} f) x‖ ^ 2) volume :=
      fun j => ((∂_{stdBasisVec n j} f).memLp 2 volume).integrable_norm_pow (by norm_num)
    have hquad_bd : ∀ t : ℝ, 0 < t → (n - 2 : ℝ) * A ≤ t * A + t⁻¹ * K := by
      intro t ht
      have hpt : ∀ x : Rn n,
          -(∑ j : Fin n, (x j / (‖x‖ ^ 2 + ε ^ 2)) *
              (2 * (star (f x) * (∂_{stdBasisVec n j} f) x).re)) ≤
            t * (‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) +
              t⁻¹ * ∑ j : Fin n, ‖(∂_{stdBasisVec n j} f) x‖ ^ 2 := by
        intro x
        rw [← Finset.sum_neg_distrib]
        have hterm_le : ∀ j : Fin n,
            -((x j / (‖x‖ ^ 2 + ε ^ 2)) *
                (2 * (star (f x) * (∂_{stdBasisVec n j} f) x).re)) ≤
              t * ((x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * ‖f x‖ ^ 2) +
                t⁻¹ * ‖(∂_{stdBasisVec n j} f) x‖ ^ 2 := by
          intro j
          set dj := ‖(∂_{stdBasisVec n j} f) x‖
          set uj := |x j| / (‖x‖ ^ 2 + ε ^ 2) * ‖f x‖
          have h1 : -((x j / (‖x‖ ^ 2 + ε ^ 2)) *
              (2 * (star (f x) * (∂_{stdBasisVec n j} f) x).re)) ≤
              2 * uj * dj := by
            have ha := neg_le_abs ((x j / (‖x‖ ^ 2 + ε ^ 2)) *
              (2 * (star (f x) * (∂_{stdBasisVec n j} f) x).re))
            have hb : |(x j / (‖x‖ ^ 2 + ε ^ 2)) *
                (2 * (star (f x) * (∂_{stdBasisVec n j} f) x).re)| ≤
                2 * uj * dj := by
              rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < ‖x‖ ^ 2 + ε ^ 2),
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hre := (Complex.abs_re_le_norm
                (star (f x) * (∂_{stdBasisVec n j} f) x)).trans_eq
                (by rw [norm_mul, norm_star])
              dsimp only [uj, dj]
              have hmul := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hre (by norm_num : (0 : ℝ) ≤ 2))
                (by positivity : 0 ≤ |x j| / (‖x‖ ^ 2 + ε ^ 2))
              linarith
            exact ha.trans hb
          have h2 : 2 * uj * dj ≤ t * uj ^ 2 + t⁻¹ * dj ^ 2 := by
            have hsq : 0 ≤ (Real.sqrt t * uj - (Real.sqrt t)⁻¹ * dj) ^ 2 := sq_nonneg _
            have hts : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
            have hti : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, hts]
            have hmid : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
              mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
            have hexp : (Real.sqrt t * uj - (Real.sqrt t)⁻¹ * dj) ^ 2 =
                t * uj ^ 2 - 2 * uj * dj + t⁻¹ * dj ^ 2 := by
              calc (Real.sqrt t * uj - (Real.sqrt t)⁻¹ * dj) ^ 2
                  = Real.sqrt t ^ 2 * uj ^ 2 -
                      2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * uj * dj +
                      (Real.sqrt t)⁻¹ ^ 2 * dj ^ 2 := by ring
                _ = t * uj ^ 2 - 2 * uj * dj + t⁻¹ * dj ^ 2 := by
                    rw [hts, hti, hmid]; ring
            linarith
          have hu2 : uj ^ 2 = (x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * ‖f x‖ ^ 2 := by
            dsimp only [uj]; rw [mul_pow, div_pow, sq_abs]
          calc -((x j / (‖x‖ ^ 2 + ε ^ 2)) *
                  (2 * (star (f x) * (∂_{stdBasisVec n j} f) x).re))
              ≤ 2 * uj * dj := h1
            _ ≤ t * uj ^ 2 + t⁻¹ * dj ^ 2 := h2
            _ = t * ((x j) ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 * ‖f x‖ ^ 2) + t⁻¹ * dj ^ 2 := by
                rw [hu2]
        have hcalc : ∑ j : Fin n, -((x j / (‖x‖ ^ 2 + ε ^ 2)) *
              (2 * (star (f x) * (∂_{stdBasisVec n j} f) x).re)) ≤
            t * (‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) +
              t⁻¹ * ∑ j : Fin n, ‖(∂_{stdBasisVec n j} f) x‖ ^ 2 := by
          refine (Finset.sum_le_sum fun j _ => hterm_le j).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_mul, ← Finset.sum_div]
          have hxs : ∑ j : Fin n, (x j) ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
          rw [hxs]
          have hle : ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 ≤ 1 / (‖x‖ ^ 2 + ε ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg ε, sq_nonneg ‖x‖]
          have h1 := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖f x‖)
          rw [show (1 / (‖x‖ ^ 2 + ε ^ 2)) * ‖f x‖ ^ 2 =
            ‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) by ring] at h1
          exact add_le_add (mul_le_mul_of_nonneg_left h1 ht.le) le_rfl
        convert hcalc using 1
      have h1 := integral_mono (hA_int.const_mul (n - 2 : ℝ))
        (integrable_finsetSum _ fun j _ => hsum_rhs_int j) hdiv_lb
      have h2 := integral_mono
        (integrable_finsetSum _ fun j _ => hsum_lhs_int j).neg
        ((hA_int.const_mul t).add
          ((integrable_finsetSum _ fun j _ => hgrad_int j).const_mul t⁻¹))
        hpt
      rw [integral_const_mul] at h1
      dsimp only [Pi.neg_apply, Pi.add_apply] at h2
      rw [integral_neg, integral_add (hA_int.const_mul t)
          ((integrable_finsetSum _ fun j _ => hgrad_int j).const_mul t⁻¹),
        integral_const_mul, integral_const_mul,
        integral_finsetSum _ (fun j _ => hgrad_int j), hkin] at h2
      linarith
    have hn2_pos : (0 : ℝ) < (n - 2 : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hopt := hquad_bd ((n - 2 : ℝ) / 2) (by positivity)
    have hstep : ((n - 2 : ℝ) / 2) * A ≤ (2 / (n - 2 : ℝ)) * K := by
      have : ((n - 2 : ℝ) / 2)⁻¹ = 2 / (n - 2 : ℝ) := by field_simp [hn2_pos.ne']
      rw [this] at hopt; linarith
    calc ((n - 2 : ℝ) / 2) ^ 2 * A
        = ((n - 2 : ℝ) / 2) * (((n - 2 : ℝ) / 2) * A) := by ring
      _ ≤ ((n - 2 : ℝ) / 2) * ((2 / (n - 2 : ℝ)) * K) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = K := by field_simp [hn2_pos.ne']
  -- Pass `ε_k = 1 / (k + 1) ↓ 0` by Monotone Convergence Theorem.
  let g : ℕ → Rn n → ℝ≥0∞ := fun k x =>
    ENNReal.ofReal (((n - 2 : ℝ) / 2) ^ 2 * (‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)))
  have hmeas : ∀ k, Measurable (g k) := fun k =>
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hmono : Monotone g := fun k l hkl x => by
    dsimp only [g]
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hsup_ae : (fun x : Rn n => ⨆ k : ℕ, g k x) =ᵐ[volume]
      fun x => ENNReal.ofReal (((n - 2 : ℝ) / 2) ^ 2 * (‖f x‖ ^ 2 / ‖x‖ ^ 2)) := by
    have hzero : ({(0 : Rn n)} : Set (Rn n))ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      have : Nontrivial (Rn n) := by
        rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; omega
      exact MeasureTheory.measure_singleton (0 : Rn n)
    filter_upwards [hzero] with x hx
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hlim : Tendsto (fun k : ℕ =>
        ((n - 2 : ℝ) / 2) ^ 2 * (‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)))
        atTop (𝓝 (((n - 2 : ℝ) / 2) ^ 2 * (‖f x‖ ^ 2 / ‖x‖ ^ 2))) := by
      have hd : Tendsto (fun k : ℕ => ‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
          atTop (𝓝 (‖x‖ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2)
      rw [zero_pow (by norm_num), add_zero] at hd
      exact tendsto_const_nhds.mul (tendsto_const_nhds.div hd hx_pos.ne')
    have hlim_e : Tendsto (fun k : ℕ => g k x) atTop
        (𝓝 (ENNReal.ofReal (((n - 2 : ℝ) / 2) ^ 2 * (‖f x‖ ^ 2 / ‖x‖ ^ 2)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hlim
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun a b hab => hmono hab x) hlim_e
  rw [← lintegral_congr_ae hsup_ae, lintegral_iSup hmeas hmono]
  refine iSup_le fun k => ?_
  have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (by positivity)
  have hint : Integrable (fun x : Rn n =>
      ((n - 2 : ℝ) / 2) ^ 2 * (‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2))) volume := by
    have hcont : Continuous (fun x : Rn n =>
        ((n - 2 : ℝ) / 2) ^ 2 * (‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2))) :=
      continuous_const.mul ((f.continuous.norm.pow 2).div (by fun_prop) (fun _ => by positivity))
    refine (((f.memLp 2 volume).integrable_norm_pow (by norm_num)).const_mul
      (((n - 2 : ℝ) / 2) ^ 2 * ((1 / ((k : ℝ) + 1)) ^ 2)⁻¹)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hc_nn : (0 : ℝ) ≤ (2⁻¹ * (n - 2 : ℝ)) ^ 2 := sq_nonneg _
    have hε_pos : 0 < (1 / ((k : ℝ) + 1)) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity), div_eq_inv_mul, mul_assoc]
    have hinv : (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)⁻¹ ≤ ((1 / ((k : ℝ) + 1)) ^ 2)⁻¹ :=
      inv_anti₀ hε_pos (by linarith [sq_nonneg ‖x‖])
    calc (2⁻¹ * (n - 2 : ℝ)) ^ 2 * (‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2))
        = (2⁻¹ * (n - 2 : ℝ)) ^ 2 * ((‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)⁻¹ * ‖f x‖ ^ 2) := by
          rw [div_eq_inv_mul]
      _ ≤ (2⁻¹ * (n - 2 : ℝ)) ^ 2 * (((1 / ((k : ℝ) + 1)) ^ 2)⁻¹ * ‖f x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)) hc_nn
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity),
    integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (hreg _ hε)

/-- **Sharp `n`-dimensional Hardy inequality on `(freeLaplacian n).domain`** (`n ≥ 3`). -/
theorem hardy_freeLaplacian_domain {n : ℕ} (hn : 3 ≤ n) (ψ : (freeLaplacian n).domain) :
    ∫⁻ x : Rn n, ENNReal.ofReal (((n - 2 : ℝ) / 2) ^ 2 * (‖ψ.1 x‖ ^ 2 / ‖x‖ ^ 2)) ≤
      ENNReal.ofReal (⟪ψ.1, freeLaplacian n ψ⟫_ℂ).re := by
  -- Approximate `k := (1 + ‖ξ‖²) (ℱψ)(ξ) ∈ L²` by Schwartz functions `s_m`, then set
  -- `f_m := ℱ⁻¹((1 + ‖ξ‖²)⁻¹ s_m) ∈ 𝓢(ℝⁿ, ℂ)`.
  have hmem := (mem_freeLaplacian_domain_iff n ψ.1).mp ψ.2
  set g : L2 (Rn n) := physFourier (Rn n) ψ.1
  have hmem_k : MemLp (fun ξ : Rn n => ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ) 2 volume := by
    refine ((Lp.memLp g).add hmem).ae_eq (Eventually.of_forall fun ξ => ?_)
    dsimp only [Pi.add_apply]; push_cast; ring
  let k : L2 (Rn n) := hmem_k.toLp _
  have hdense := SchwartzMap.denseRange_toLpCLM (E := Rn n) (F := ℂ) (p := 2)
    (by norm_num) (μ := volume)
  have hseq : ∃ s : ℕ → 𝓢(Rn n, ℂ),
      Tendsto (fun m => (s m).toLp 2 volume) atTop (𝓝 k) := by
    have hmem_cl : k ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 volume)) := by
      rw [hdense.closure_range]; trivial
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
    choose s hs using hu_mem
    exact ⟨s, hu_lim.congr fun m => (hs m).symm⟩
  obtain ⟨s, hs_lim⟩ := hseq
  have htg_inv : Function.HasTemperateGrowth (fun ξ : Rn n => (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow (Rn n) (-1)
  have htg_inv_c : Function.HasTemperateGrowth
      (fun ξ : Rn n => (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) := by
    have heq : (fun ξ : Rn n => (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) =
        fun ξ : Rn n => Complex.ofRealCLM ((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) := by
      funext ξ; simp [Real.rpow_neg_one]
    rw [heq]; exact Complex.ofRealCLM.hasTemperateGrowth.comp htg_inv
  let hsch : ℕ → 𝓢(Rn n, ℂ) := fun m =>
    SchwartzMap.smulLeftCLM ℂ (fun ξ : Rn n => (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) (s m)
  -- `physFourierInv` sends Schwartz functions to Schwartz functions.
  let fsch : ℕ → 𝓢(Rn n, ℂ) := fun m =>
    (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearEquiv.smulOfNeZero ℝ (Rn n) (2 * Real.pi)⁻¹
          (inv_ne_zero (by positivity : (2 * Real.pi) ≠ 0))).toContinuousLinearEquiv
        (𝓕⁻ (hsch m))
  have hf_fourier : ∀ m, (physFourier (Rn n) ((fsch m).toLp 2 volume) : Rn n → ℂ) =ᵐ[volume]
      hsch m := by
    intro m
    have hinv_eq : (fsch m).toLp 2 volume = physFourierInv (Rn n) ((hsch m).toLp 2 volume) := by
      apply (physFourier (Rn n)).injective
      rw [physFourierInv, (physFourier (Rn n)).apply_symm_apply]
      apply L2_ext_ae
      filter_upwards [physFourier_schwartz_coeFn (fsch m),
        (hsch m).coeFn_toLp 2 volume] with ξ h1 h2
      rw [h1, h2, physFourierFun_eq_fourier, finrank_euclideanSpace_fin]
      change (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          (𝓕 (fsch m : Rn n → ℂ)) ((2 * Real.pi)⁻¹ • ξ) = hsch m ξ
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
      have hF : (𝓕 (fsch m : Rn n → ℂ)) ((2 * Real.pi)⁻¹ • ξ) =
          (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * hsch m ξ := by
        rw [Real.fourier_eq']
        have hfun : (fun y : Rn n =>
            Complex.exp (((-2 * Real.pi * ⟪y, (2 * Real.pi)⁻¹ • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              fsch m y) =
            fun y : Rn n => (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
              (Complex.exp (((-2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
                (𝓕⁻ (hsch m)) ((2 * Real.pi)⁻¹ • y)) := by
          funext y
          change _ * ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (𝓕⁻ (hsch m)) ((2 * Real.pi)⁻¹ • y)) = _
          rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
          ring
        rw [show (fun y : Rn n =>
              Complex.exp ((-2 * Real.pi * ⟪y, (2 * Real.pi)⁻¹ • ξ⟫_ℝ : ℝ) * Complex.I) •
                fsch m y) =
            fun y : Rn n =>
              Complex.exp (((-2 * Real.pi * ⟪y, (2 * Real.pi)⁻¹ • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
                fsch m y from funext fun _ => by rw [smul_eq_mul]]
        rw [hfun, integral_const_mul]
        have hsub := Measure.integral_comp_smul volume
          (fun z : Rn n =>
            Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              (𝓕⁻ (hsch m)) z) (2 * Real.pi)⁻¹
        have hsc : |((2 * Real.pi)⁻¹ ^ Module.finrank ℝ (Rn n))⁻¹| = (2 * Real.pi) ^ n := by
          rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos h2pi_pos n)]
        rw [hsc, Complex.real_smul] at hsub
        rw [hsub]
        have hback : (∫ z : Rn n,
            Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              (𝓕⁻ (hsch m)) z) = (𝓕 ((𝓕⁻ (hsch m) : 𝓢(Rn n, ℂ)) : Rn n → ℂ)) ξ := by
          rw [Real.fourier_eq']
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only; rw [smul_eq_mul]
        have hfi : (𝓕 ((𝓕⁻ (hsch m) : 𝓢(Rn n, ℂ)) : Rn n → ℂ)) ξ = hsch m ξ := by
          rw [← SchwartzMap.fourier_coe]
          exact congrFun (congrArg DFunLike.coe
            (FourierTransform.fourier_fourierInv_eq (hsch m))) ξ
        rw [hback, hfi, ← mul_assoc]
        congr 1
        have hpow : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ n =
            (2 * Real.pi) ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add h2pi_pos]; congr 1; ring
        exact_mod_cast hpow
      rw [hF, ← mul_assoc]
      have hc : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ ((n : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add h2pi_pos, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      have hc' : (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) = 1 := by exact_mod_cast hc
      rw [hc', one_mul]
    rw [hinv_eq, physFourierInv, (physFourier (Rn n)).apply_symm_apply]
    exact (hsch m).coeFn_toLp 2 volume
  -- Show `f_m → ψ` in `L²` AND `Re⟨f_m, -Δ f_m⟩ → Re⟨ψ, -Δ ψ⟩`.
  have hL2_lim : Tendsto (fun m => (fsch m).toLp 2 volume) atTop (𝓝 ψ.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hs_lim)
    rw [← (physFourier (Rn n)).norm_map, map_sub]
    have hsq : ‖physFourier (Rn n) ((fsch m).toLp 2 volume) - g‖ ^ 2 ≤
        ‖(s m).toLp 2 volume - k‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
      apply integral_mono_ae
        ((Lp.memLp _).integrable_norm_pow (by norm_num))
        ((Lp.memLp _).integrable_norm_pow (by norm_num))
      filter_upwards [Lp.coeFn_sub (physFourier (Rn n) ((fsch m).toLp 2 volume)) g,
        hf_fourier m, Lp.coeFn_sub ((s m).toLp 2 volume) k,
        (s m).coeFn_toLp 2 volume, hmem_k.coeFn_toLp] with ξ h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, h4, h5]
      dsimp only [hsch]
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_inv_c, smul_eq_mul,
        show (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * s m ξ - g ξ =
          (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * (s m ξ - ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ) by
          have hd : (1 + (‖ξ‖ : ℂ) ^ 2) ≠ 0 := by
            exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
          push_cast; field_simp [hd],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
      have hinv_le : (1 + ‖ξ‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖ξ‖])
      exact mul_le_of_le_one_left (sq_nonneg _)
        (by nlinarith [show 0 ≤ (1 + ‖ξ‖ ^ 2)⁻¹ by positivity])
    nlinarith [norm_nonneg (physFourier (Rn n) ((fsch m).toLp 2 volume) - g),
      norm_nonneg ((s m).toLp 2 volume - k)]
  have hlap_lim : Tendsto (fun m =>
      freeLaplacian n ⟨(fsch m).toLp 2 volume, schwartz_mem_freeLaplacian_domain n (fsch m)⟩)
      atTop (𝓝 (freeLaplacian n ψ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hs_lim)
    rw [← (physFourier (Rn n)).norm_map, map_sub]
    have hsq : ‖physFourier (Rn n)
          (freeLaplacian n ⟨(fsch m).toLp 2 volume,
            schwartz_mem_freeLaplacian_domain n (fsch m)⟩) -
        physFourier (Rn n) (freeLaplacian n ψ)‖ ^ 2 ≤
        ‖(s m).toLp 2 volume - k‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
      apply integral_mono_ae
        ((Lp.memLp _).integrable_norm_pow (by norm_num))
        ((Lp.memLp _).integrable_norm_pow (by norm_num))
      filter_upwards [Lp.coeFn_sub
          (physFourier (Rn n) (freeLaplacian n ⟨(fsch m).toLp 2 volume,
            schwartz_mem_freeLaplacian_domain n (fsch m)⟩))
          (physFourier (Rn n) (freeLaplacian n ψ)),
        physFourier_freeLaplacian n ⟨(fsch m).toLp 2 volume,
          schwartz_mem_freeLaplacian_domain n (fsch m)⟩,
        physFourier_freeLaplacian n ψ, hf_fourier m,
        Lp.coeFn_sub ((s m).toLp 2 volume) k,
        (s m).coeFn_toLp 2 volume, hmem_k.coeFn_toLp] with ξ h1 h2 h3 h4 h5 h6 h7
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply, h6, h7]
      dsimp only [hsch]
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_inv_c, smul_eq_mul,
        show ((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * s m ξ) -
            ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ =
          (((‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ)) *
            (s m ξ - ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ) by
          have hd : (1 + (‖ξ‖ : ℂ) ^ 2) ≠ 0 := by
            exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
          push_cast; field_simp [hd],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
      have hfrac_le : ‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact mul_le_of_le_one_left (sq_nonneg _)
        (by nlinarith [show 0 ≤ ‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2) by positivity])
    nlinarith [norm_nonneg (physFourier (Rn n)
        (freeLaplacian n ⟨(fsch m).toLp 2 volume, schwartz_mem_freeLaplacian_domain n (fsch m)⟩) -
      physFourier (Rn n) (freeLaplacian n ψ)), norm_nonneg ((s m).toLp 2 volume - k)]
  obtain ⟨sub, hsub_mono, hsub_ae⟩ := exists_seq_tendsto_ae_of_tendsto_L2 hL2_lim
  have hkin_lim : Tendsto (fun m =>
      (⟪(fsch (sub m)).toLp 2 volume,
        freeLaplacian n ⟨(fsch (sub m)).toLp 2 volume,
          schwartz_mem_freeLaplacian_domain n (fsch (sub m))⟩⟫_ℂ).re)
      atTop (𝓝 (⟪ψ.1, freeLaplacian n ψ⟫_ℂ).re) :=
    (Complex.continuous_re.tendsto _).comp
      ((hL2_lim.comp hsub_mono.tendsto_atTop).inner (hlap_lim.comp hsub_mono.tendsto_atTop))
  have hfatou : ∫⁻ x : Rn n, ENNReal.ofReal (((n - 2 : ℝ) / 2) ^ 2 * (‖ψ.1 x‖ ^ 2 / ‖x‖ ^ 2)) ≤
      liminf (fun m => ∫⁻ x : Rn n,
        ENNReal.ofReal (((n - 2 : ℝ) / 2) ^ 2 * (‖fsch (sub m) x‖ ^ 2 / ‖x‖ ^ 2))) atTop := by
    have hae : (fun x : Rn n =>
        ENNReal.ofReal (((n - 2 : ℝ) / 2) ^ 2 * (‖ψ.1 x‖ ^ 2 / ‖x‖ ^ 2))) =ᵐ[volume]
        fun x => liminf (fun m =>
          ENNReal.ofReal (((n - 2 : ℝ) / 2) ^ 2 * (‖fsch (sub m) x‖ ^ 2 / ‖x‖ ^ 2))) atTop := by
      have hfm_ae : ∀ᵐ x : Rn n ∂volume, ∀ m : ℕ, (fsch (sub m)).toLp 2 volume x = fsch (sub m) x :=
        ae_all_iff.mpr fun m => (fsch (sub m)).coeFn_toLp 2 volume
      filter_upwards [hsub_ae, hfm_ae] with x hx hfx
      have hlim_x : Tendsto (fun m => fsch (sub m) x) atTop (𝓝 (ψ.1 x)) :=
        hx.congr fun m => hfx m
      exact ((ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.mul ((hlim_x.norm.pow 2).div_const (‖x‖ ^ 2)))).liminf_eq.symm
    rw [lintegral_congr_ae hae]
    exact lintegral_liminf_le fun m => ENNReal.measurable_ofReal.comp (by fun_prop)
  refine hfatou.trans ?_
  have hle_ev : ∀ m, ∫⁻ x : Rn n,
      ENNReal.ofReal (((n - 2 : ℝ) / 2) ^ 2 * (‖fsch (sub m) x‖ ^ 2 / ‖x‖ ^ 2)) ≤
      ENNReal.ofReal (⟪(fsch (sub m)).toLp 2 volume,
        freeLaplacian n ⟨(fsch (sub m)).toLp 2 volume,
          schwartz_mem_freeLaplacian_domain n (fsch (sub m))⟩⟫_ℂ).re :=
    fun m => hardy_schwartz hn (fsch (sub m))
  exact (liminf_le_liminf (Eventually.of_forall hle_ev)).trans_eq
    ((ENNReal.continuous_ofReal.tendsto _).comp hkin_lim).liminf_eq

end Hardy

/-! ### Self-adjoint 3D Coulomb operator and Hydrogen atom stability -/

section Hydrogen

/-- Real-valued attractive Coulomb multiplier `x ↦ -Z / ‖x‖` on `ℝ³`. -/
def coulombPotential (Z : ℝ) (x : Rn 3) : ℝ := -Z / ‖x‖

/-- Maximal multiplication domain for the 3D Coulomb operator `-Z / ‖x‖`. -/
def coulombDomain (Z : ℝ) : Submodule ℂ (L2 (Rn 3)) where
  carrier := {ψ : L2 (Rn 3) |
    MemLp (fun x : Rn 3 => ((coulombPotential Z x : ℝ) : ℂ) * ψ x) 2 volume}
  zero_mem' := by
    have : (fun x : Rn 3 => ((coulombPotential Z x : ℝ) : ℂ) * (0 : L2 (Rn 3)) x) =ᵐ[volume] 0 :=
      (Lp.coeFn_zero ℂ 2 volume).mono fun x _ => by simp
    exact (MemLp.zero).ae_eq this.symm
  add_mem' {ψ φ} hψ hφ :=
    (hψ.add hφ).ae_eq ((Lp.coeFn_add ψ φ).mono fun x hx => by
      dsimp only [Pi.add_apply]; rw [hx, Pi.add_apply, mul_add])
  smul_mem' c {ψ} hψ :=
    (hψ.const_smul c).ae_eq ((Lp.coeFn_smul c ψ).mono fun x hx => by
      dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hx, Pi.smul_apply, smul_eq_mul]; ring)

/-- Self-adjoint 3D attractive Coulomb multiplication operator `V_Z ψ(x) = (-Z / ‖x‖) ψ(x)`. -/
def coulombOp (Z : ℝ) : L2 (Rn 3) →ₗ.[ℂ] L2 (Rn 3) where
  domain := coulombDomain Z
  toFun :=
    { toFun := fun ψ => (show MemLp
        (fun x : Rn 3 => ((coulombPotential Z x : ℝ) : ℂ) * ψ.1 x) 2 volume from ψ.2).toLp _
      map_add' := fun ψ φ => by
        have hψ : MemLp (fun x : Rn 3 => ((coulombPotential Z x : ℝ) : ℂ) * ψ.1 x) 2 volume := ψ.2
        have hφ : MemLp (fun x : Rn 3 => ((coulombPotential Z x : ℝ) : ℂ) * φ.1 x) 2 volume := φ.2
        have hadd : MemLp
            (fun x : Rn 3 => ((coulombPotential Z x : ℝ) : ℂ) * (ψ + φ).1 x) 2 volume := (ψ + φ).2
        apply L2_ext_ae
        filter_upwards [hadd.coeFn_toLp, Lp.coeFn_add (hψ.toLp _) (hφ.toLp _),
          hψ.coeFn_toLp, hφ.coeFn_toLp, Lp.coeFn_add ψ.1 φ.1] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, show (ψ + φ).1 x = (ψ.1 + φ.1) x from rfl,
          h5, Pi.add_apply, mul_add]
      map_smul' := fun c ψ => by
        have hψ : MemLp (fun x : Rn 3 => ((coulombPotential Z x : ℝ) : ℂ) * ψ.1 x) 2 volume := ψ.2
        have hsm : MemLp
            (fun x : Rn 3 => ((coulombPotential Z x : ℝ) : ℂ) * (c • ψ).1 x) 2 volume := (c • ψ).2
        apply L2_ext_ae
        filter_upwards [hsm.coeFn_toLp, Lp.coeFn_smul c (hψ.toLp _),
          hψ.coeFn_toLp, Lp.coeFn_smul c ψ.1] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3,
          show (c • ψ).1 x = (c • ψ.1) x from rfl, h4, Pi.smul_apply, smul_eq_mul]; ring }

theorem coulombOp_coeFn (Z : ℝ) (ψ : (coulombOp Z).domain) :
    (coulombOp Z ψ : Rn 3 → ℂ) =ᵐ[volume]
      fun x => ((coulombPotential Z x : ℝ) : ℂ) * ψ.1 x :=
  (show MemLp (fun x : Rn 3 => ((coulombPotential Z x : ℝ) : ℂ) * ψ.1 x) 2 volume from ψ.2)
    |>.coeFn_toLp

theorem coulombOp_isSymmetric (Z : ℝ) : IsSymmetric (coulombOp Z) := by
  refine ⟨?_, fun ψ φ => ?_⟩
  · refine (freeLaplacian_isSelfAdjoint 3).dense_domain.mono fun ψ hψ => ?_
    exact (show (freeLaplacian 3).domain ≤ (coulombOp Z).domain from by
      intro φ hφ
      have hmeas : AEStronglyMeasurable
          (fun x : Rn 3 => ((coulombPotential Z x : ℝ) : ℂ) * φ x) volume :=
        ((Complex.measurable_ofReal.comp
          (measurable_const.div measurable_norm)).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable φ)
      refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ⟨hmeas.norm.pow 2, ?_⟩
      rw [HasFiniteIntegral]
      have hhardy := hardy_freeLaplacian_domain (n := 3) (by norm_num) ⟨φ, hφ⟩
      have hmul : ENNReal.ofReal (4 * Z ^ 2) *
          ∫⁻ x : Rn 3, ENNReal.ofReal ((((3 : ℕ) - 2 : ℝ) / 2) ^ 2 * (‖φ x‖ ^ 2 / ‖x‖ ^ 2)) ≤
          ENNReal.ofReal (4 * Z ^ 2) * ENNReal.ofReal (⟪φ, freeLaplacian 3 ⟨φ, hφ⟩⟫_ℂ).re :=
        mul_le_mul_right hhardy _
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (by positivity)] at hmul
      refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top
        (r := 4 * Z ^ 2 * (⟪φ, freeLaplacian 3 ⟨φ, hφ⟩⟫_ℂ).re))
      refine (lintegral_congr_ae (Eventually.of_forall fun x => ?_)).trans_le hmul
      rw [Real.eNorm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, coulombPotential, abs_div, abs_neg,
        abs_of_nonneg (norm_nonneg x), mul_pow, div_pow, sq_abs]
      norm_num; ring) hψ
  · rw [L2_inner_eq_integral_mul, L2_inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [coulombOp_coeFn Z ψ, coulombOp_coeFn Z φ] with x hψ hφ
    rw [hψ, hφ, star_mul, Complex.star_def, Complex.conj_ofReal]; ring

theorem coulombOp_isSelfAdjoint (Z : ℝ) : IsSelfAdjoint (coulombOp Z) := by
  have hrange : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      rangeSub (shiftOp (coulombOp Z) (Complex.I * (s : ℂ))) = ⊤ := by
    intro s hs
    rw [eq_top_iff]
    intro y _
    let m (x : Rn 3) : ℂ := (((coulombPotential Z x : ℝ) : ℂ) - Complex.I * (s : ℂ))⁻¹
    have hnorm_d : ∀ x : Rn 3,
        1 ≤ ‖((coulombPotential Z x : ℝ) : ℂ) - Complex.I * (s : ℂ)‖ := fun x => by
      have him := Complex.abs_im_le_norm
        (((coulombPotential Z x : ℝ) : ℂ) - Complex.I * (s : ℂ))
      rcases hs with rfl | rfl <;> simpa using him
    have hm_le : ∀ x : Rn 3, ‖m x‖ ≤ 1 := fun x => by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (hnorm_d x)
    have hVm_le : ∀ x : Rn 3, ‖((coulombPotential Z x : ℝ) : ℂ) * m x‖ ≤ 1 := fun x => by
      rw [norm_mul, norm_inv]
      have hre : ‖((coulombPotential Z x : ℝ) : ℂ)‖ ≤
          ‖((coulombPotential Z x : ℝ) : ℂ) - Complex.I * (s : ℂ)‖ := by
        simpa [Complex.norm_real] using Complex.abs_re_le_norm
          (((coulombPotential Z x : ℝ) : ℂ) - Complex.I * (s : ℂ))
      rw [mul_inv_le_iff₀ (lt_of_lt_of_le zero_lt_one (hnorm_d x)), one_mul]
      exact hre
    have hm_meas : Measurable m :=
      ((Complex.measurable_ofReal.comp
        (measurable_const.div measurable_norm)).sub measurable_const).inv
    have hmem_x : MemLp (fun x : Rn 3 => m x * y x) 2 volume :=
      (Lp.memLp y).norm.mono' (hm_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable y))
        (Eventually.of_forall fun x => by
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hm_le x))
    let xL2 : L2 (Rn 3) := hmem_x.toLp _
    have hmem_dom : xL2 ∈ (coulombOp Z).domain := by
      refine (Lp.memLp y).norm.mono'
        (((Complex.measurable_ofReal.comp
          (measurable_const.div measurable_norm)).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable xL2)) ?_
      filter_upwards [hmem_x.coeFn_toLp] with x hx
      rw [hx, ← mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hVm_le x)
    refine ⟨⟨xL2, hmem_dom⟩, ?_⟩
    apply L2_ext_ae
    filter_upwards [Lp.coeFn_sub (coulombOp Z ⟨xL2, hmem_dom⟩) ((Complex.I * (s : ℂ)) • xL2),
      coulombOp_coeFn Z ⟨xL2, hmem_dom⟩,
      Lp.coeFn_smul (Complex.I * (s : ℂ)) xL2, hmem_x.coeFn_toLp] with x h1 h2 h3 h4
    change ⇑(coulombOp Z ⟨xL2, hmem_dom⟩ - (Complex.I * (s : ℂ)) • xL2) x = y x
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4,
      show ((coulombPotential Z x : ℝ) : ℂ) * (m x * y x) - Complex.I * (s : ℂ) * (m x * y x) =
        (((coulombPotential Z x : ℝ) : ℂ) - Complex.I * (s : ℂ)) * m x * y x by ring]
    have hne : ((coulombPotential Z x : ℝ) : ℂ) - Complex.I * (s : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hnorm_d x))
    rw [mul_inv_cancel₀ hne, one_mul]
  exact isSelfAdjoint_of_range_pm_I_mul (coulombOp_isSymmetric Z) zero_lt_one
    (by simpa using hrange 1 (Or.inl rfl))
    (by simpa using hrange (-1) (Or.inr rfl))

/-- Domain inclusion `H²(ℝ³) ≤ D(V_Z)` and exact 3D Hardy bound on `‖V_Z ψ‖²`. -/
theorem coulomb_norm_sq_le_hardy (Z : ℝ) (ψ : (freeLaplacian 3).domain) :
    ∫⁻ x : Rn 3, ENNReal.ofReal (‖((coulombPotential Z x : ℝ) : ℂ) * ψ.1 x‖ ^ 2) ≤
      ENNReal.ofReal (4 * Z ^ 2 * (⟪ψ.1, freeLaplacian 3 ψ⟫_ℂ).re) := by
  have hhardy := hardy_freeLaplacian_domain (n := 3) (by norm_num) ψ
  have hmul : ENNReal.ofReal (4 * Z ^ 2) *
      ∫⁻ x : Rn 3, ENNReal.ofReal ((((3 : ℕ) - 2 : ℝ) / 2) ^ 2 * (‖ψ.1 x‖ ^ 2 / ‖x‖ ^ 2)) ≤
      ENNReal.ofReal (4 * Z ^ 2) * ENNReal.ofReal (⟪ψ.1, freeLaplacian 3 ψ⟫_ℂ).re :=
    mul_le_mul_right hhardy _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by positivity)] at hmul
  refine (lintegral_congr_ae (Eventually.of_forall fun x => ?_)).trans_le hmul
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, coulombPotential, abs_div, abs_neg,
    abs_of_nonneg (norm_nonneg x), mul_pow, div_pow, sq_abs]
  norm_num; ring

theorem freeLaplacian_le_coulomb_domain (Z : ℝ) :
    (freeLaplacian 3).domain ≤ (coulombOp Z).domain := by
  intro ψ hψ
  have hmeas : AEStronglyMeasurable
      (fun x : Rn 3 => ((coulombPotential Z x : ℝ) : ℂ) * ψ x) volume :=
    ((Complex.measurable_ofReal.comp
      (measurable_const.div measurable_norm)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable ψ)
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ⟨hmeas.norm.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  have hbd := coulomb_norm_sq_le_hardy Z ⟨ψ, hψ⟩
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top
    (r := 4 * Z ^ 2 * (⟪ψ, freeLaplacian 3 ⟨ψ, hψ⟩⟫_ℂ).re))
  refine (lintegral_congr_ae (Eventually.of_forall fun x => ?_)).trans_le hbd
  dsimp only; rw [Real.eNorm_of_nonneg (sq_nonneg _)]

/-- Infinitesimal relative bound of the 3D Coulomb potential with respect to `-Δ`:
for every `a > 0`, `‖V_Z ψ‖ ≤ a ‖-Δ ψ‖ + (Z² / a) ‖ψ‖` on `H²(ℝ³)`. -/
theorem coulomb_rel_bound (Z : ℝ) {a : ℝ} (ha : 0 < a) (ψ : (freeLaplacian 3).domain) :
    ‖coulombOp Z ⟨ψ.1, freeLaplacian_le_coulomb_domain Z ψ.2⟩‖ ≤
      a * ‖freeLaplacian 3 ψ‖ + (Z ^ 2 / a) * ‖ψ.1‖ := by
  let Vψ : L2 (Rn 3) := coulombOp Z ⟨ψ.1, freeLaplacian_le_coulomb_domain Z ψ.2⟩
  have hsq : ‖Vψ‖ ^ 2 ≤ 4 * Z ^ 2 * (⟪ψ.1, freeLaplacian 3 ψ⟫_ℂ).re := by
    have h1 := coulomb_norm_sq_le_hardy Z ψ
    have hint := (Lp.memLp Vψ).integrable_norm_pow (by norm_num)
    have hLHS : ENNReal.ofReal (‖Vψ‖ ^ 2) =
        ∫⁻ x : Rn 3, ENNReal.ofReal (‖((coulombPotential Z x : ℝ) : ℂ) * ψ.1 x‖ ^ 2) := by
      rw [L2_norm_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ => sq_nonneg _)]
      exact lintegral_congr_ae
        ((coulombOp_coeFn Z ⟨ψ.1, freeLaplacian_le_coulomb_domain Z ψ.2⟩).mono fun x hx => by
          change ENNReal.ofReal (‖Vψ x‖ ^ 2) = _; rw [hx])
    rw [← hLHS] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (freeLaplacian_inner_re_nonneg 3 ψ))).mp h1
  have hcs : (⟪ψ.1, freeLaplacian 3 ψ⟫_ℂ).re ≤ ‖ψ.1‖ * ‖freeLaplacian 3 ψ‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hamgm : 4 * Z ^ 2 * (‖ψ.1‖ * ‖freeLaplacian 3 ψ‖) ≤
      (a * ‖freeLaplacian 3 ψ‖ + (Z ^ 2 / a) * ‖ψ.1‖) ^ 2 := by
    have hdiff : 0 ≤ (a * ‖freeLaplacian 3 ψ‖ - (Z ^ 2 / a) * ‖ψ.1‖) ^ 2 := sq_nonneg _
    have hprod : a * ‖freeLaplacian 3 ψ‖ * ((Z ^ 2 / a) * ‖ψ.1‖) =
        Z ^ 2 * (‖ψ.1‖ * ‖freeLaplacian 3 ψ‖) := by field_simp [ha.ne']
    nlinarith
  have htot : ‖Vψ‖ ^ 2 ≤ (a * ‖freeLaplacian 3 ψ‖ + (Z ^ 2 / a) * ‖ψ.1‖) ^ 2 :=
    hsq.trans ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans hamgm)
  nlinarith [norm_nonneg Vψ,
    show 0 ≤ a * ‖freeLaplacian 3 ψ‖ + (Z ^ 2 / a) * ‖ψ.1‖ by positivity]

/-- The 3D nonrelativistic hydrogen Hamiltonian `H_Z = -Δ - Z / ‖x‖` on `H²(ℝ³)`. -/
def hydrogenHamiltonian (Z : ℝ) : L2 (Rn 3) →ₗ.[ℂ] L2 (Rn 3) :=
  addOp (freeLaplacian 3) (coulombOp Z) (freeLaplacian_le_coulomb_domain Z)

/-- **Kato–Rellich self-adjointness of hydrogen**: `H_Z` is self-adjoint on `H²(ℝ³)`. -/
theorem hydrogen_selfAdjoint (Z : ℝ) : IsSelfAdjoint (hydrogenHamiltonian Z) :=
  kato_rellich (freeLaplacian_isSelfAdjoint 3) (coulombOp_isSymmetric Z)
    (freeLaplacian_le_coulomb_domain Z)
    (a := 1 / 2) (b := 2 * Z ^ 2) (by norm_num) (by norm_num) (by positivity)
    (fun ψ => by
      have h := coulomb_rel_bound Z (a := 1 / 2) (by norm_num) ψ
      have hb : Z ^ 2 / (1 / 2 : ℝ) = 2 * Z ^ 2 := by ring
      rwa [hb] at h)

/-- **Stability of matter for the hydrogen atom**: `-Z² ‖ψ‖² ≤ Re⟨ψ, H_Z ψ⟩` on `H²(ℝ³)`. -/
theorem hydrogen_stability_bound (Z : ℝ) (ψ : (freeLaplacian 3).domain) :
    -(Z ^ 2) * ‖ψ.1‖ ^ 2 ≤ (⟪ψ.1, hydrogenHamiltonian Z ψ⟫_ℂ).re := by
  let Vψ : L2 (Rn 3) := coulombOp Z ⟨ψ.1, freeLaplacian_le_coulomb_domain Z ψ.2⟩
  have hadd : (⟪ψ.1, hydrogenHamiltonian Z ψ⟫_ℂ).re =
      (⟪ψ.1, freeLaplacian 3 ψ⟫_ℂ).re + (⟪ψ.1, Vψ⟫_ℂ).re := by
    change (⟪ψ.1, freeLaplacian 3 ψ + Vψ⟫_ℂ).re = _
    rw [inner_add_right, Complex.add_re]
  rw [hadd]
  set K : ℝ := (⟪ψ.1, freeLaplacian 3 ψ⟫_ℂ).re
  have hK_nn : 0 ≤ K := freeLaplacian_inner_re_nonneg 3 ψ
  have hV_norm : ‖Vψ‖ ≤ 2 * |Z| * Real.sqrt K := by
    have h1 := coulomb_norm_sq_le_hardy Z ψ
    have hint := (Lp.memLp Vψ).integrable_norm_pow (by norm_num)
    have hsq : ‖Vψ‖ ^ 2 ≤ 4 * Z ^ 2 * K := by
      have hLHS : ENNReal.ofReal (‖Vψ‖ ^ 2) =
          ∫⁻ x : Rn 3, ENNReal.ofReal (‖((coulombPotential Z x : ℝ) : ℂ) * ψ.1 x‖ ^ 2) := by
        rw [L2_norm_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ => sq_nonneg _)]
        exact lintegral_congr_ae
          ((coulombOp_coeFn Z ⟨ψ.1, freeLaplacian_le_coulomb_domain Z ψ.2⟩).mono fun x hx => by
            change ENNReal.ofReal (‖Vψ x‖ ^ 2) = _; rw [hx])
      rw [← hLHS] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hsq_rhs : (2 * |Z| * Real.sqrt K) ^ 2 = 4 * Z ^ 2 * K := by
      rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hK_nn]; ring
    nlinarith [norm_nonneg Vψ, show 0 ≤ 2 * |Z| * Real.sqrt K by positivity]
  have hV_lb : -(2 * |Z| * Real.sqrt K * ‖ψ.1‖) ≤ (⟪ψ.1, Vψ⟫_ℂ).re := by
    have hcs : |(⟪ψ.1, Vψ⟫_ℂ).re| ≤ ‖ψ.1‖ * ‖Vψ‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have hle := hcs.trans (mul_le_mul_of_nonneg_left hV_norm (norm_nonneg _))
    linarith [neg_abs_le (⟪ψ.1, Vψ⟫_ℂ).re]
  have hsq : 0 ≤ (Real.sqrt K - |Z| * ‖ψ.1‖) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt hK_nn, sq_abs Z]

/-- **Negative-energy witness** for `Z > 0`: a rescaled 3D Gaussian achieves strictly negative
energy `Re⟨ψ, H_Z ψ⟩ < 0`, proving the below-zero spectrum is nonempty. -/
theorem hydrogen_negative_energy_witness {Z : ℝ} (hZ : 0 < Z) :
    ∃ ψ : (freeLaplacian 3).domain, ψ.1 ≠ 0 ∧ (⟪ψ.1, hydrogenHamiltonian Z ψ⟫_ℂ).re < 0 := by
  let g0 : L2 (Rn 3) := gaussGround (Rn 3)
  have hg0_norm : ‖g0‖ = 1 := norm_gaussGround (V := Rn 3)
  have hg0_mem : g0 ∈ (freeLaplacian 3).domain := by
    rw [mem_freeLaplacian_domain_iff]
    have hg0F : physFourier (Rn 3) g0 = g0 := physFourier_gaussGround (V := Rn 3)
    rw [hg0F]
    have hsq_int : Integrable (fun ξ : Rn 3 => ‖ξ‖ ^ 4 * Real.exp (-‖ξ‖ ^ 2)) volume := by
      have hgc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := Rn 3) (b := (1 / 2 : ℂ)) (by norm_num) 0 (0 : Rn 3)
      have hhalf : Integrable (fun ξ : Rn 3 => Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2)) volume := by
        refine hgc.norm.congr (Eventually.of_forall fun ξ => ?_)
        dsimp only; simp [Complex.norm_exp, ← Complex.ofReal_pow]
      refine (hhalf.const_mul 16).mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have he : ‖ξ‖ ^ 2 / 2 ≤ Real.exp (‖ξ‖ ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (‖ξ‖ ^ 2 / 2)]
      have hsq : ‖ξ‖ ^ 4 / 4 ≤ Real.exp (‖ξ‖ ^ 2 / 2) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) he 2
        linarith [show (‖ξ‖ ^ 2 / 2) ^ 2 = ‖ξ‖ ^ 4 / 4 by ring]
      have hsplit : Real.exp (-‖ξ‖ ^ 2) =
          Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2) * (Real.exp (‖ξ‖ ^ 2 / 2))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      have he2 : ‖ξ‖ ^ 4 / 16 ≤ Real.exp (‖ξ‖ ^ 2 / 2) := by
        have h1 : ‖ξ‖ ^ 2 / 4 + 1 ≤ Real.exp (‖ξ‖ ^ 2 / 4) := Real.add_one_le_exp (‖ξ‖ ^ 2 / 4)
        have h2 : (‖ξ‖ ^ 2 / 4) ^ 2 ≤ Real.exp (‖ξ‖ ^ 2 / 4) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h3 : Real.exp (‖ξ‖ ^ 2 / 4) ^ 2 = Real.exp (‖ξ‖ ^ 2 / 2) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        linarith [show (‖ξ‖ ^ 2 / 4) ^ 2 = ‖ξ‖ ^ 4 / 16 by ring]
      rw [hsplit]
      have hexp_pos : 0 < Real.exp (‖ξ‖ ^ 2 / 2) := Real.exp_pos _
      calc ‖ξ‖ ^ 4 * (Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2) * (Real.exp (‖ξ‖ ^ 2 / 2))⁻¹)
          = (‖ξ‖ ^ 4 * (Real.exp (‖ξ‖ ^ 2 / 2))⁻¹) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2) := by ring
        _ ≤ 16 * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2) := by
            have := (div_le_iff₀ hexp_pos).mpr (by linarith : ‖ξ‖ ^ 4 ≤ 16 * Real.exp (‖ξ‖ ^ 2 / 2))
            exact mul_le_mul_of_nonneg_right (by simpa [div_eq_mul_inv] using this)
              (Real.exp_pos _).le
        _ = 16 * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ 2) := rfl
    have hmem_sq : Integrable (fun ξ : Rn 3 =>
        ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) * g0 ξ‖ ^ 2) volume := by
      refine (hsq_int.const_mul ((Real.pi ^ (-(3 : ℝ) / 4)) ^ 2)).congr ?_
      filter_upwards [gaussGround_coeFn (V := Rn 3)] with ξ hξ
      rw [hξ]; unfold gaussGroundFun
      rw [finrank_euclideanSpace_fin, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity),
        Complex.norm_exp, mul_pow, mul_pow]
      have hre : (-(‖ξ‖ ^ 2 : ℂ) / 2).re = -(‖ξ‖ ^ 2) / 2 := by
        rw [show -(‖ξ‖ ^ 2 : ℂ) / 2 = ((-(‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
        ring
      rw [hre, ← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * (-(‖ξ‖ ^ 2) / 2) = -‖ξ‖ ^ 2 by ring]
      ring
    exact (memLp_two_iff_integrable_sq_norm
      ((continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g0))).mpr hmem_sq
  set K0 : ℝ := (⟪g0, freeLaplacian 3 ⟨g0, hg0_mem⟩⟫_ℂ).re
  set V0 : ℝ := ∫ x : Rn 3, ‖g0 x‖ ^ 2 / ‖x‖
  have hV0_int : Integrable (fun x : Rn 3 => ‖g0 x‖ ^ 2 / ‖x‖) volume := by
    have hdom := (Lp.memLp g0).integrable_norm_pow (by norm_num)
    have hhardy := hardy_freeLaplacian_domain (n := 3) (by norm_num) ⟨g0, hg0_mem⟩
    have hsq_int : Integrable (fun x : Rn 3 => ‖g0 x‖ ^ 2 / ‖x‖ ^ 2) volume := by
      refine ⟨((Lp.aestronglyMeasurable g0).norm.pow 2).mul
        ((continuous_norm.pow 2).measurable.inv.aestronglyMeasurable) |>.congr
        (Eventually.of_forall fun _ => by simp [div_eq_mul_inv]), ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top
        (r := 4 * (⟪g0, freeLaplacian 3 ⟨g0, hg0_mem⟩⟫_ℂ).re))
      have h1 : ∫⁻ x : Rn 3, ‖‖g0 x‖ ^ 2 / ‖x‖ ^ 2‖ₑ =
          ENNReal.ofReal 4 * ∫⁻ x : Rn 3,
            ENNReal.ofReal ((((3 : ℕ) - 2 : ℝ) / 2) ^ 2 * (‖g0 x‖ ^ 2 / ‖x‖ ^ 2)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          Real.eNorm_of_nonneg (by positivity)]
        congr 1; norm_num; ring
      rw [h1]
      exact (mul_le_mul_right hhardy _).trans_eq
        (by rw [← ENNReal.ofReal_mul (by norm_num)])
    refine (hdom.add hsq_int).mono'
      ((((Lp.aestronglyMeasurable g0).norm.pow 2).mul
        (continuous_norm.measurable.inv.aestronglyMeasurable)).congr
        (Eventually.of_forall fun _ => by simp [div_eq_mul_inv]))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases h1 : ‖x‖ ≤ 1
    · have hle : ‖g0 x‖ ^ 2 / ‖x‖ ≤ ‖g0 x‖ ^ 2 / ‖x‖ ^ 2 := by
        by_cases h0 : ‖x‖ = 0
        · simp [h0]
        · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          rw [div_le_div_iff₀ hpos (sq_pos_of_pos hpos)]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      exact hle.trans (le_add_of_nonneg_left (sq_nonneg _))
    · push Not at h1
      exact (div_le_self (sq_nonneg _) h1.le).trans (le_add_of_nonneg_right (by positivity))
  have hV0_pos : 0 < V0 := by
    have hV0_eq : V0 = ∫ x : Rn 3, ‖gaussGroundFun (Rn 3) x‖ ^ 2 / ‖x‖ :=
      integral_congr_ae ((gaussGround_coeFn (V := Rn 3)).mono fun x hx => by
        dsimp only [g0]; rw [hx])
    rw [hV0_eq]
    have hint_f : Integrable (fun x : Rn 3 => ‖gaussGroundFun (Rn 3) x‖ ^ 2 / ‖x‖) volume :=
      hV0_int.congr ((gaussGround_coeFn (V := Rn 3)).mono fun x hx => by
        dsimp only [g0]; rw [hx])
    refine (integral_pos_iff_support_of_nonneg (fun _ => by positivity) hint_f).mpr ?_
    have hsup : ({(0 : Rn 3)} : Set (Rn 3))ᶜ ⊆
        Function.support (fun x : Rn 3 => ‖gaussGroundFun (Rn 3) x‖ ^ 2 / ‖x‖) := by
      intro x hx
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      simp only [Function.mem_support, ne_eq]
      refine div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)) hpos.ne'
      unfold gaussGroundFun
      exact mul_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos Real.pi_pos _).ne')
        (Complex.exp_ne_zero _)
    have hm : 0 < volume (({(0 : Rn 3)} : Set (Rn 3))ᶜ) := by
      have : Nontrivial (Rn 3) := by
        rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; norm_num
      rw [measure_compl (measurableSet_singleton 0) (by simp), measure_singleton, tsub_zero]
      exact Measure.measure_univ_pos.mpr (NeZero.ne volume)
    exact lt_of_lt_of_le hm (measure_mono hsup)
  -- Rescale `ψ_r(x) = r^{-3/2} g0(r⁻¹ x)` with LARGE `r := 2 (K0 + 1) / (Z V0)`:
  -- `Re⟨ψ_r, -Δ ψ_r⟩ = r⁻² K0`, `∫ ‖ψ_r‖² / ‖x‖ = r⁻¹ V0`.
  have hK0_nn : 0 ≤ K0 := freeLaplacian_inner_re_nonneg 3 ⟨g0, hg0_mem⟩
  let r : ℝ := 2 * (K0 + 1) / (Z * V0)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  let ψr : L2 (Rn 3) := scaleL2 r hr_pos.ne' g0
  have hψr_int : Integrable (ψr : Rn 3 → ℂ) volume := by
    refine ((integrable_gaussGround (V := Rn 3)).comp_smul (inv_ne_zero hr_pos.ne')
      |>.const_mul ((r ^ (-(3 : ℝ) / 2) : ℝ) : ℂ)).congr ?_
    filter_upwards [scaleL2_coeFn r hr_pos.ne' g0] with x hx
    rw [hx, finrank_euclideanSpace_fin, abs_of_pos hr_pos]
    dsimp only [g0]; simp only [Nat.cast_ofNat]
  have hF_scale : (physFourier (Rn 3) ψr : Rn 3 → ℂ) =ᵐ[volume]
      fun ξ => ((r ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * g0 (r • ξ) := by
    have hg0F : g0 = physFourier (Rn 3) g0 := (physFourier_gaussGround (V := Rn 3)).symm
    have hF_ae : (g0 : Rn 3 → ℂ) =ᵐ[volume] physFourierFun g0 := by
      conv_lhs => rw [hg0F]
      exact physFourier_coeFn_of_integrable g0 (integrable_gaussGround (V := Rn 3))
    have hsmul_ae : (fun η : Rn 3 => g0 (r • η)) =ᵐ[volume]
        fun η => gaussGroundFun (Rn 3) (r • η) :=
      (Measure.quasiMeasurePreserving_smul volume hr_pos.ne').ae (gaussGround_coeFn (V := Rn 3))
    have hc1 : Continuous (physFourierFun g0) := by
      unfold physFourierFun
      refine continuous_const.mul (continuous_of_dominated
        (bound := fun y => ‖g0 y‖) ?_ ?_ (integrable_gaussGround (V := Rn 3)).norm ?_)
      · intro η; exact (by fun_prop : Continuous _).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable g0)
      · intro η; exact Eventually.of_forall fun y => by
          rw [norm_mul, Complex.norm_exp]; simp
      · exact Eventually.of_forall fun y => by fun_prop
    have hc2 : Continuous (gaussGroundFun (Rn 3)) := by unfold gaussGroundFun; fun_prop
    have hfg_eq : physFourierFun g0 = gaussGroundFun (Rn 3) :=
      (hc1.ae_eq_iff_eq volume hc2).mp (hF_ae.symm.trans (gaussGround_coeFn (V := Rn 3)))
    filter_upwards [physFourier_coeFn_of_integrable ψr hψr_int, hsmul_ae] with ξ h1 hsm
    rw [h1]
    have hval : physFourierFun ψr ξ =
        ((r ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * physFourierFun g0 (r • ξ) := by
      unfold physFourierFun
      rw [finrank_euclideanSpace_fin]
      have hae : (fun y : Rn 3 => Complex.exp (-Complex.I * ((⟪y, ξ⟫_ℝ : ℝ) : ℂ)) * ψr y)
          =ᵐ[volume]
          fun y => ((r ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ((⟪r⁻¹ • y, r • ξ⟫_ℝ : ℝ) : ℂ)) * g0 (r⁻¹ • y)) := by
        filter_upwards [scaleL2_coeFn r hr_pos.ne' g0] with y hy
        rw [hy, finrank_euclideanSpace_fin, abs_of_pos hr_pos, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, show r⁻¹ * (r * ⟪y, ξ⟫_ℝ) = ⟪y, ξ⟫_ℝ by field_simp [hr_pos.ne']]
        ring_nf
      rw [integral_congr_ae hae, integral_const_mul]
      have hsub := Measure.integral_comp_smul volume
        (fun z : Rn 3 => Complex.exp (-Complex.I * ((⟪z, r • ξ⟫_ℝ : ℝ) : ℂ)) * g0 z) r⁻¹
      have hsc : |(r⁻¹ ^ Module.finrank ℝ (Rn 3))⁻¹| = r ^ 3 := by
        rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr_pos 3)]
      rw [hsc, Complex.real_smul] at hsub
      rw [hsub]
      have hpow : r ^ (-(3 : ℝ) / 2) * r ^ (3 : ℕ) = r ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr_pos]; norm_num
      calc (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            (((r ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
              (((r ^ 3 : ℝ) : ℂ) *
                ∫ z : Rn 3, Complex.exp (-Complex.I * ((⟪z, r • ξ⟫_ℝ : ℝ) : ℂ)) * g0 z))
          = (((r ^ (-(3 : ℝ) / 2) * r ^ 3 : ℝ) : ℂ)) *
              ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
                ∫ z : Rn 3, Complex.exp (-Complex.I * ((⟪z, r • ξ⟫_ℝ : ℝ) : ℂ)) * g0 z) := by
              push_cast; ring
        _ = ((r ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
              ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
                ∫ z : Rn 3, Complex.exp (-Complex.I * ((⟪z, r • ξ⟫_ℝ : ℝ) : ℂ)) * g0 z) := by
              rw [hpow]
    rw [hval, congrFun hfg_eq (r • ξ), ← hsm]
  have hψr_dom : ψr ∈ (freeLaplacian 3).domain := by
    rw [mem_freeLaplacian_domain_iff]
    have hmem0 := (mem_freeLaplacian_domain_iff 3 g0).mp hg0_mem
    rw [physFourier_gaussGround (V := Rn 3)] at hmem0
    have hsq_int : Integrable (fun ξ : Rn 3 =>
        ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) * (((r ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * g0 (r • ξ))‖ ^ 2) volume := by
      have h0 : Integrable (fun z : Rn 3 => ‖((‖z‖ ^ 2 : ℝ) : ℂ) * g0 z‖ ^ 2) volume :=
        hmem0.integrable_norm_pow (by norm_num)
      have hsub := (h0.comp_smul hr_pos.ne').const_mul (r⁻¹ ^ 4 * r ^ 3)
      refine hsub.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _),
        Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg hr_pos.le,
        mul_pow, mul_pow, mul_pow, mul_pow]
      have hp : (r ^ ((3 : ℝ) / 2)) ^ 2 = r ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
      calc r⁻¹ ^ 4 * r ^ 3 * ((r ^ 2) ^ 2 * (‖ξ‖ ^ 2) ^ 2 * ‖g0 (r • ξ)‖ ^ 2)
          = (‖ξ‖ ^ 2) ^ 2 * (r ^ 3 * ‖g0 (r • ξ)‖ ^ 2) := by field_simp [hr_pos.ne']
        _ = (‖ξ‖ ^ 2) ^ 2 * ((r ^ ((3 : ℝ) / 2)) ^ 2 * ‖g0 (r • ξ)‖ ^ 2) := by rw [hp]
        _ = (‖ξ‖ ^ 2) ^ 2 * (r ^ ((3 : ℝ) / 2) * ‖g0 (r • ξ)‖) ^ 2 := by rw [mul_pow]
    have hmem_rhs : MemLp (fun ξ : Rn 3 =>
        ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (((r ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * g0 (r • ξ))) 2 volume :=
      (memLp_two_iff_integrable_sq_norm
        ((continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.mul
            ((Lp.aestronglyMeasurable g0).comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_smul volume hr_pos.ne'))))).mpr hsq_int
    exact hmem_rhs.ae_eq (hF_scale.mono fun ξ hξ => by dsimp only; rw [hξ])
  refine ⟨⟨ψr, hψr_dom⟩, ?_, ?_⟩
  · intro h0
    have h1 := (scaleL2 r hr_pos.ne').norm_map g0
    change ‖ψr‖ = ‖g0‖ at h1
    change ψr = 0 at h0
    rw [h0, norm_zero, hg0_norm] at h1
    norm_num at h1
  · have hadd : (⟪ψr, hydrogenHamiltonian Z ⟨ψr, hψr_dom⟩⟫_ℂ).re =
        (⟪ψr, freeLaplacian 3 ⟨ψr, hψr_dom⟩⟫_ℂ).re -
          Z * ∫ x : Rn 3, ‖ψr x‖ ^ 2 / ‖x‖ := by
      let Vψ : L2 (Rn 3) := coulombOp Z ⟨ψr, freeLaplacian_le_coulomb_domain Z hψr_dom⟩
      change (⟪ψr, freeLaplacian 3 ⟨ψr, hψr_dom⟩ + Vψ⟫_ℂ).re = _
      rw [inner_add_right, Complex.add_re]
      congr 1
      have hae : (fun x : Rn 3 => star (ψr x) * Vψ x) =ᵐ[volume]
          fun x => ((-Z * (‖ψr x‖ ^ 2 / ‖x‖) : ℝ) : ℂ) := by
        filter_upwards [coulombOp_coeFn Z ⟨ψr, freeLaplacian_le_coulomb_domain Z hψr_dom⟩] with x hx
        rw [show Vψ x = _ from hx, ← mul_assoc, mul_comm (star (ψr x)), mul_assoc,
          Complex.star_def, Complex.conj_mul', coulombPotential]
        push_cast; ring
      have hint_c : Integrable (fun x : Rn 3 => ((-Z * (‖ψr x‖ ^ 2 / ‖x‖) : ℝ) : ℂ)) volume :=
        ((Lp.memLp ψr).star.integrable_mul
          (Lp.memLp Vψ)).congr hae
      rw [L2_inner_eq_integral_mul, integral_congr_ae hae]
      have hre := (Complex.reCLM.integral_comp_comm hint_c).symm
      change (∫ x : Rn 3, ((-Z * (‖ψr x‖ ^ 2 / ‖x‖) : ℝ) : ℂ)).re =
        ∫ x : Rn 3, ((-Z * (‖ψr x‖ ^ 2 / ‖x‖) : ℝ) : ℂ).re at hre
      rw [hre]; simp only [Complex.ofReal_re, integral_const_mul]; ring
    change (⟪ψr, hydrogenHamiltonian Z ⟨ψr, hψr_dom⟩⟫_ℂ).re < 0
    rw [hadd]
    have hK_eq : (⟪ψr, freeLaplacian 3 ⟨ψr, hψr_dom⟩⟫_ℂ).re = r⁻¹ ^ 2 * K0 := by
      have hre_fn : ∀ φ : (freeLaplacian 3).domain,
          (⟪φ.1, freeLaplacian 3 φ⟫_ℂ).re =
            ∫ ξ : Rn 3, ‖ξ‖ ^ 2 * ‖physFourier (Rn 3) φ.1 ξ‖ ^ 2 := fun φ => by
        rw [freeLaplacian_inner_eq]
        have hint_c : Integrable (fun ξ : Rn 3 =>
            ((‖ξ‖ ^ 2 * ‖physFourier (Rn 3) φ.1 ξ‖ ^ 2 : ℝ) : ℂ)) volume := by
          have hm := (mem_freeLaplacian_domain_iff 3 φ.1).mp φ.2
          refine ((Lp.memLp (physFourier (Rn 3) φ.1)).star.integrable_mul hm).congr
            (Eventually.of_forall fun ξ => ?_)
          dsimp only [Pi.mul_apply, Pi.star_apply]
          rw [← mul_assoc, mul_comm (star _), mul_assoc, Complex.star_def, Complex.conj_mul']
          push_cast; ring
        have hcomm := (Complex.reCLM.integral_comp_comm hint_c).symm
        change (∫ ξ : Rn 3, ((‖ξ‖ ^ 2 * ‖physFourier (Rn 3) φ.1 ξ‖ ^ 2 : ℝ) : ℂ)).re =
          ∫ ξ : Rn 3, ((‖ξ‖ ^ 2 * ‖physFourier (Rn 3) φ.1 ξ‖ ^ 2 : ℝ) : ℂ).re at hcomm
        simpa only [Complex.ofReal_re] using hcomm
      dsimp only [K0]
      rw [hre_fn ⟨ψr, hψr_dom⟩, hre_fn ⟨g0, hg0_mem⟩]
      rw [show physFourier (Rn 3) (⟨g0, hg0_mem⟩ : (freeLaplacian 3).domain).1 = g0 from
        physFourier_gaussGround (V := Rn 3)]
      have hae : (fun ξ : Rn 3 => ‖ξ‖ ^ 2 * ‖physFourier (Rn 3) ψr ξ‖ ^ 2) =ᵐ[volume]
          fun ξ => r⁻¹ ^ 2 * (r ^ 3 * (‖r • ξ‖ ^ 2 * ‖g0 (r • ξ)‖ ^ 2)) :=
        hF_scale.mono fun ξ hξ => by
          dsimp only at hξ ⊢
          rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _),
            mul_pow, norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow]
          have hp : (r ^ ((3 : ℝ) / 2)) ^ 2 = r ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
          rw [hp]; field_simp [hr_pos.ne']
      rw [integral_congr_ae hae, integral_const_mul, integral_const_mul]
      have hsub := Measure.integral_comp_smul volume
        (fun z : Rn 3 => ‖z‖ ^ 2 * ‖g0 z‖ ^ 2) r
      simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hsub
      rw [hsub, abs_of_pos (inv_pos.mpr (pow_pos hr_pos 3))]
      field_simp [hr_pos.ne']
    have hV_eq : ∫ x : Rn 3, ‖ψr x‖ ^ 2 / ‖x‖ = r⁻¹ * V0 := by
      have hae : (fun x : Rn 3 => ‖ψr x‖ ^ 2 / ‖x‖) =ᵐ[volume]
          fun x => r⁻¹ * (r⁻¹ ^ 3 * (‖g0 (r⁻¹ • x)‖ ^ 2 / ‖r⁻¹ • x‖)) :=
        (scaleL2_coeFn r hr_pos.ne' g0).mono fun x hx => by
          change ‖(scaleL2 r hr_pos.ne' g0) x‖ ^ 2 / ‖x‖ =
            r⁻¹ * (r⁻¹ ^ 3 * (‖g0 (r⁻¹ • x)‖ ^ 2 / ‖r⁻¹ • x‖))
          rw [hx, finrank_euclideanSpace_fin, abs_of_pos hr_pos, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), mul_pow,
            show ‖r⁻¹ • x‖ = r⁻¹ * ‖x‖ by
              rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le]]
          have hp : (r ^ (-(3 : ℝ) / 2)) ^ 2 = r⁻¹ ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
              show (-(3 : ℝ) / 2) * (2 : ℕ) = -3 by norm_num, Real.rpow_neg hr_pos.le,
              inv_pow, Real.rpow_ofNat]
          rw [Nat.cast_ofNat, hp]; field_simp [hr_pos.ne']
      rw [integral_congr_ae hae, integral_const_mul, integral_const_mul]
      have hsub := Measure.integral_comp_smul volume
        (fun z : Rn 3 => ‖g0 z‖ ^ 2 / ‖z‖) r⁻¹
      have hsc : |(r⁻¹ ^ Module.finrank ℝ (Rn 3))⁻¹| = r ^ 3 := by
        rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr_pos 3)]
      rw [hsc, smul_eq_mul] at hsub
      rw [hsub]; dsimp only [V0]; field_simp [hr_pos.ne']
    rw [hK_eq, hV_eq]
    have hr_inv : r⁻¹ = Z * V0 / (2 * (K0 + 1)) := by dsimp only [r]; field_simp
    rw [hr_inv]
    field_simp [show K0 + 1 ≠ 0 by linarith]
    nlinarith [mul_pos (sq_pos_of_pos hZ) (sq_pos_of_pos hV0_pos)]

/-- **Kato–Rellich self-adjointness and stability of the 3D hydrogen atom**
(Lecture 8 capstone, `thm:q2-kato-rellich-hydrogen`). -/
theorem thm_kato_rellich_hydrogen {Z : ℝ} (hZ : 0 < Z) :
    (freeLaplacian 3).domain ≤ (coulombOp Z).domain ∧
    (∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 ≤ b ∧ ∀ ψ : (freeLaplacian 3).domain,
      ‖coulombOp Z ⟨ψ.1, freeLaplacian_le_coulomb_domain Z ψ.2⟩‖ ≤
        a * ‖freeLaplacian 3 ψ‖ + b * ‖ψ.1‖) ∧
    IsSelfAdjoint (hydrogenHamiltonian Z) ∧
    (∀ ψ : (freeLaplacian 3).domain,
      -(Z ^ 2) * ‖ψ.1‖ ^ 2 ≤ (⟪ψ.1, hydrogenHamiltonian Z ψ⟫_ℂ).re) ∧
    (∃ ψ : (freeLaplacian 3).domain,
      ψ.1 ≠ 0 ∧ (⟪ψ.1, hydrogenHamiltonian Z ψ⟫_ℂ).re < 0) :=
  ⟨freeLaplacian_le_coulomb_domain Z,
   fun a ha => ⟨Z ^ 2 / a, by positivity, fun ψ => coulomb_rel_bound Z ha ψ⟩,
   hydrogen_selfAdjoint Z,
   hydrogen_stability_bound Z,
   hydrogen_negative_energy_witness hZ⟩

end Hydrogen

end BotgeQuantum2Lean.Dynamics
