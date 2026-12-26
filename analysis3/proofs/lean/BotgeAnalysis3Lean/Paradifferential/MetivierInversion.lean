/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.SymbolicCalculus
public import BotgeAnalysis3Lean.Paradifferential.Paralinearization

/-!
# Algebra Laws, Fourier-Limit `L^∞` Bound, and Uniform Inversion in `MetivierSpace n r`

This module provides the spatial Métivier-space algebra and inversion engine used by
`EllipticInversion.lean` and `EllipticRegularity.lean` (Theorem 4.4 of Analysis Book Three):

* Unital commutative algebra structure of `MetivierSpace n r` (`metivierOne`, associativity,
  commutativity, unit laws, and real-bilinear multiplication `metivierMulRealCLM`).
* Fourier-limit `L^∞` bound `distLInfNorm_le_of_tendsto_fourierCoeff` (Parseval + `lpLowSmooth` +
  a.e. subsequence extraction), reusable for both `W^{k, ∞}` inversion (`r = k ∈ ℕ`) and
  `W^{k, ∞}` nonlinear composition.
* Smooth inversion cutoff `invCutoff` and uniform inversion `exists_metivier_inv_bound` /
  `metivierInv` in `MetivierSpace n r` for EVERY `r > 0` (covering both `r = k ∈ ℕ` via smooth
  Leibniz induction and `r ∉ ℕ` via `moser_composition_zygmund_le`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 1. Unit and algebra laws in `MetivierSpace n r` -/

private theorem tendsto_finset_sum' {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem distDeriv_smoothToDist {n : ℕ} (α : MultiIndex n) (φ : SmoothPeriodic n) :
    PeriodicDist.distDeriv α (smoothToDist n φ) =
      smoothToDist n (SmoothPeriodic.multiDeriv α φ) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n _ m = PeriodicDist.fourierCoeff n _ m
  rw [PeriodicDist.fourierCoeff_distDeriv, fourierCoeff_smoothToDist,
    fourierCoeff_smoothToDist, SmoothPeriodic.fourierCoeff_multiDeriv]

theorem sobolevInfNorm_smoothToDist_lt_top {n : ℕ} (k : ℕ) (φ : SmoothPeriodic n) :
    sobolevInfNorm k (smoothToDist n φ) < ∞ := by
  unfold sobolevInfNorm
  refine ENNReal.sum_lt_top.mpr fun α _ => ?_
  rw [distDeriv_smoothToDist, ← lpToDist_comp_smoothToLp n ∞, distLInfNorm_lpToDist]
  exact Lp.eLpNorm_lt_top _

/-- Constant `1` element of `MetivierSpace n r`. -/
def metivierOne (n : ℕ) (r : ℝ) : MetivierSpace n r where
  toDist := smoothToDist n (SmoothPeriodic.fourierChar (0 : Freq n))
  mem := by
    by_cases hnat : ∃ k : ℕ, r = (k : ℝ)
    · rcases hnat with ⟨k, rfl⟩
      rw [metivierNorm_natCast]; exact sobolevInfNorm_smoothToDist_lt_top k _
    · push Not at hnat
      rw [metivierNorm_of_not_nat hnat]
      have hle := besovNorm_le_sobolevInfNorm n (Nat.floor (max 0 r) + 1)
        (smoothToDist n (SmoothPeriodic.fourierChar (0 : Freq n)))
      have hr_lt : r < ((Nat.floor (max 0 r) + 1 : ℕ) : ℝ) := by
        have h1 := Nat.lt_floor_add_one (max 0 r)
        have h2 : r ≤ max 0 r := le_max_right 0 r
        push_cast; linarith
      have hsub := besovNorm_lt_s hr_lt ∞ le_top le_top
        (smoothToDist n (SmoothPeriodic.fourierChar (0 : Freq n)))
      exact hsub.trans_lt (ENNReal.mul_lt_top
        (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top)
        (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (sobolevInfNorm_smoothToDist_lt_top _ _))))

theorem metivierToContinuous_metivierOne {n : ℕ} {r : ℝ} (hr : 0 < r) :
    metivierToContinuous n hr (metivierOne n r) = 1 := by
  apply continuousToDist_injective n
  rw [continuousToDist_metivierToContinuous hr (metivierOne n r)]
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (smoothToDist n (SmoothPeriodic.fourierChar 0)) m =
    PeriodicDist.fourierCoeff n (continuousToDist n 1) m
  rw [fourierCoeff_smoothToDist, fourierCoeff_continuousToDist]
  change torusFourierCoeff n (SmoothPeriodic.fourierChar (0 : Freq n)).onTorus m =
    torusFourierCoeff n (1 : C(Torus n, ℂ)) m
  congr 1; ext t; rw [SmoothPeriodic.fourierChar_onTorus]; simp [UnitAddTorus.mFourier]

theorem metivierMul_comm {n : ℕ} {r : ℝ} (hr : 0 < r) (u v : MetivierSpace n r) :
    metivierMul n hr u v = metivierMul n hr v u := by
  apply MetivierSpace.ext
  change continuousToDist n (metivierToContinuous n hr u * metivierToContinuous n hr v) =
    continuousToDist n (metivierToContinuous n hr v * metivierToContinuous n hr u)
  rw [mul_comm]

theorem metivierMul_assoc {n : ℕ} {r : ℝ} (hr : 0 < r) (u v w : MetivierSpace n r) :
    metivierMul n hr (metivierMul n hr u v) w = metivierMul n hr u (metivierMul n hr v w) := by
  apply MetivierSpace.ext
  change continuousToDist n
      (metivierToContinuous n hr (metivierMul n hr u v) * metivierToContinuous n hr w) =
    continuousToDist n
      (metivierToContinuous n hr u * metivierToContinuous n hr (metivierMul n hr v w))
  rw [metivierToContinuous_metivierMul, metivierToContinuous_metivierMul, mul_assoc]

theorem metivierMul_one_left {n : ℕ} {r : ℝ} (hr : 0 < r) (u : MetivierSpace n r) :
    metivierMul n hr (metivierOne n r) u = u := by
  apply MetivierSpace.ext
  change continuousToDist n
      (metivierToContinuous n hr (metivierOne n r) * metivierToContinuous n hr u) = u.toDist
  rw [metivierToContinuous_metivierOne hr, one_mul, continuousToDist_metivierToContinuous hr u]

theorem metivierMul_one_right {n : ℕ} {r : ℝ} (hr : 0 < r) (u : MetivierSpace n r) :
    metivierMul n hr u (metivierOne n r) = u := by
  rw [metivierMul_comm hr, metivierMul_one_left hr]

theorem norm_metivierMul_le {n : ℕ} {r : ℝ} (hr : 0 < r) (u v : MetivierSpace n r) :
    ‖metivierMul n hr u v‖ ≤ metivierMulConst n hr * ‖u‖ * ‖v‖ := by
  change (metivierNorm r (continuousToDist n
      (metivierToContinuous n hr u * metivierToContinuous n hr v))).toReal ≤ _
  have h := (Classical.choose_spec (exists_metivierNorm_mul_bound n hr)).2 u v
  change metivierNorm r _ ≤ ENNReal.ofReal (metivierMulConst n hr) * _ * _ at h
  rw [← MetivierSpace.ofReal_norm_eq u, ← MetivierSpace.ofReal_norm_eq v,
    ← ENNReal.ofReal_mul (metivierMulConst_pos n hr).le,
    ← ENNReal.ofReal_mul (mul_nonneg (metivierMulConst_pos n hr).le (norm_nonneg u))] at h
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (by positivity [metivierMulConst_pos n hr])] at htr

/-- Real-linear continuous bilinear multiplication on `MetivierSpace n r`. -/
def metivierMulRealCLM (n : ℕ) {r : ℝ} (hr : 0 < r) :
    MetivierSpace n r →L[ℝ] MetivierSpace n r →L[ℝ] MetivierSpace n r :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => metivierMul n hr u v
          map_add' := fun v₁ v₂ => map_add (metivierMul n hr u) v₁ v₂
          map_smul' := fun c v => by
            change metivierMul n hr u ((c : ℂ) • v) = (c : ℂ) • metivierMul n hr u v
            exact map_smul (metivierMul n hr u) (c : ℂ) v }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
        change metivierMul n hr (u₁ + u₂) v = metivierMul n hr u₁ v + metivierMul n hr u₂ v
        rw [map_add]; rfl
      map_smul' := fun c u => LinearMap.ext fun v => by
        change metivierMul n hr ((c : ℂ) • u) v = (c : ℂ) • metivierMul n hr u v
        rw [map_smul]; rfl }
    (metivierMulConst n hr) fun u v => norm_metivierMul_le hr u v

theorem metivierMulRealCLM_apply {n : ℕ} {r : ℝ} (hr : 0 < r) (u v : MetivierSpace n r) :
    metivierMulRealCLM n hr u v = metivierMul n hr u v := rfl

/-! ### 2. Fourier-limit `L^∞` bound (`distLInfNorm_le_of_tendsto_fourierCoeff`) -/

/-- If `w J : SmoothPeriodic n` satisfies `‖(w J).onTorus‖ ≤ M` uniformly and its Fourier
coefficients converge pointwise to those of `v : PeriodicDist n`, then `v ∈ L^∞(𝕋ⁿ)` with
`distLInfNorm v ≤ ENNReal.ofReal (lpUniformConst n * M)`. -/
theorem distLInfNorm_le_of_tendsto_fourierCoeff {n : ℕ} {w : ℕ → SmoothPeriodic n}
    {v : PeriodicDist n} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ J : ℕ, ‖(w J).onTorus‖ ≤ M)
    (htend : ∀ m : Freq n,
      Tendsto (fun J : ℕ => (w J).fourierCoeff m) atTop (𝓝 (PeriodicDist.fourierCoeff n v m))) :
    distLInfNorm v ≤ ENNReal.ofReal (lpUniformConst n * M) := by
  have hsum_fin : ∀ F : Finset (Freq n),
      ∑ m ∈ F, ‖PeriodicDist.fourierCoeff n v m‖ ^ 2 ≤ M ^ 2 := fun F => by
    have hlim : Tendsto (fun J : ℕ => ∑ m ∈ F, ‖(w J).fourierCoeff m‖ ^ 2)
        atTop (𝓝 (∑ m ∈ F, ‖PeriodicDist.fourierCoeff n v m‖ ^ 2)) :=
      tendsto_finset_sum' F fun m _ => ((htend m).norm).pow 2
    refine le_of_tendsto hlim (Eventually.of_forall fun J => ?_)
    have hpars := hasSum_sq_torusFourierCoeff (continuousToLp n 2 (w J).onTorus)
    have hfc_eq : ∀ m : Freq n,
        torusFourierCoeff n (continuousToLp n 2 (w J).onTorus : Torus n → ℂ) m =
          (w J).fourierCoeff m := fun m =>
      integral_congr_ae ((continuousToLp_coeFn (p := 2) (w J).onTorus).mono fun t ht => by
        dsimp only; rw [ht])
    have hsum_J : ∑ m ∈ F, ‖(w J).fourierCoeff m‖ ^ 2 ≤
        ∫ t : Torus n, ‖(continuousToLp n 2 (w J).onTorus : Torus n → ℂ) t‖ ^ 2 := by
      have h1 := (hpars.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq hpars.tsum_eq
      simpa only [hfc_eq] using h1
    have hint_le : (∫ t : Torus n, ‖(continuousToLp n 2 (w J).onTorus : Torus n → ℂ) t‖ ^ 2) ≤
        M ^ 2 := by
      have hcongr : (∫ t : Torus n, ‖(continuousToLp n 2 (w J).onTorus : Torus n → ℂ) t‖ ^ 2) =
          ∫ t : Torus n, ‖(w J).onTorus t‖ ^ 2 :=
        integral_congr_ae ((continuousToLp_coeFn (p := 2) (w J).onTorus).mono fun t ht => by
          dsimp only; rw [ht])
      rw [hcongr]
      exact (integral_mono
        (((w J).onTorus.continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (integrable_const (M ^ 2)) fun t =>
          pow_le_pow_left₀ (norm_nonneg _)
            ((ContinuousMap.norm_coe_le_norm _ t).trans (hbd J)) 2).trans_eq (by simp)
    exact hsum_J.trans hint_le
  have hv_mem2 : Memℓp (fun m : Freq n => PeriodicDist.fourierCoeff n v m) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_of_sum_le (fun _ => sq_nonneg _) hsum_fin
  let f₂ : Lp ℂ 2 (volume : Measure (Torus n)) :=
    (torusFourierBasis n).repr.symm ⟨fun m => PeriodicDist.fourierCoeff n v m, hv_mem2⟩
  have hf₂_fc : ∀ m : Freq n,
      torusFourierCoeff n (f₂ : Torus n → ℂ) m = PeriodicDist.fourierCoeff n v m := fun m => by
    rw [← torusFourierBasis_repr]
    change ((torusFourierBasis n).repr ((torusFourierBasis n).repr.symm _)) m = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hlow_bd : ∀ Q : ℕ, ‖(lpLowSmooth (Q : ℤ) v).onTorus‖ ≤ lpUniformConst n * M := fun Q => by
    rw [ContinuousMap.norm_le _ (mul_nonneg (lpUniformConst_nonneg n) hM)]
    intro t
    have hpt_lim : Tendsto (fun J : ℕ => (lpLowSmooth (Q : ℤ) (smoothToDist n (w J))).onTorus t)
        atTop (𝓝 ((lpLowSmooth (Q : ℤ) v).onTorus t)) := by
      have hexp : ∀ u : PeriodicDist n, (lpLowSmooth (Q : ℤ) u).onTorus t =
          ∑ m ∈ freqBox n (lpFreqBound (Q : ℤ)),
            ((dyadicLowBump (Q : ℤ) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m) *
              (SmoothPeriodic.fourierChar m).onTorus t := fun u => by
        obtain ⟨x, rfl⟩ := torusMk_surjective n t
        rw [SmoothPeriodic.onTorus_torusMk]
        change (∑ m ∈ freqBox n (lpFreqBound (Q : ℤ)),
          ((dyadicLowBump (Q : ℤ) (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m) •
            SmoothPeriodic.fourierChar m) x = _
        rw [finset_sum_apply_smooth]
        exact Finset.sum_congr rfl fun m _ => by rw [SmoothPeriodic.onTorus_torusMk]; rfl
      simp_rw [hexp, fourierCoeff_smoothToDist]
      exact tendsto_finset_sum' _ fun m _ =>
        ((tendsto_const_nhds.mul (htend m)).mul tendsto_const_nhds)
    refine le_of_tendsto hpt_lim.norm (Eventually.of_forall fun J => ?_)
    have h1 := eLpNorm_lpLow_le (p := ∞) (Q : ℤ) (continuousToLp n ∞ (w J).onTorus)
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_lt_top _).ne) h1
    rw [← norm_onTorus_eq_eLpNorm_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (lpUniformConst_nonneg n), ← Lp.norm_def,
      continuousToLp_top_isometry n (w J).onTorus] at htr
    have hdist_eq : lpToDist n ∞ (continuousToLp n ∞ (w J).onTorus) = smoothToDist n (w J) := by
      rw [← lpToDist_comp_smoothToLp n ∞ (w J)]; rfl
    rw [hdist_eq] at htr
    exact (ContinuousMap.norm_coe_le_norm _ t).trans
      (htr.trans (mul_le_mul_of_nonneg_left (hbd J) (lpUniformConst_nonneg n)))
  have hL2_tend : Tendsto (fun Q : ℕ =>
      eLpNorm (fun t : Torus n =>
        (lpLowSmooth (Q : ℤ) v).onTorus t - (f₂ : Torus n → ℂ) t) 2 (torusMeasure n))
      atTop (𝓝 0) := by
    have hnorm_sq : ∀ Q : ℕ,
        ‖continuousToLp n 2 (lpLowSmooth (Q : ℤ) v).onTorus - f₂‖ ^ 2 =
          ∑' m : Freq n,
            ‖((dyadicLowBump (Q : ℤ) (freqToEuc m) : ℂ) - 1) *
              PeriodicDist.fourierCoeff n v m‖ ^ 2 := fun Q => by
      let g : Lp ℂ 2 (volume : Measure (Torus n)) :=
        continuousToLp n 2 (lpLowSmooth (Q : ℤ) v).onTorus - f₂
      have hpars := hasSum_sq_torusFourierCoeff g
      have hL2_sq : ‖g‖ ^ 2 = ∫ t : Torus n, ‖(g : Torus n → ℂ) t‖ ^ 2 := by
        rw [Lp.norm_def, toReal_eLpNorm,
          lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
            (Lp.aestronglyMeasurable g)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
        norm_num
      change ‖g‖ ^ 2 = _
      rw [hL2_sq, ← hpars.tsum_eq]
      refine tsum_congr fun m => ?_
      congr 1; congr 1
      have hsub_fc : torusFourierCoeff n (g : Torus n → ℂ) m =
          (lpLowSmooth (Q : ℤ) v).fourierCoeff m - torusFourierCoeff n (f₂ : Torus n → ℂ) m := by
        have hi1 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t •
            (continuousToLp n 2 (lpLowSmooth (Q : ℤ) v).onTorus : Torus n → ℂ) t)
            (torusMeasure n) :=
          ((Lp.memLp _).integrable one_le_two).bdd_mul (c := 1)
            (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
            (Eventually.of_forall fun t => le_of_eq (by
              simp [UnitAddTorus.mFourier, fourier_apply]))
        have hi2 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t •
            (f₂ : Torus n → ℂ) t) (torusMeasure n) :=
          ((Lp.memLp f₂).integrable one_le_two).bdd_mul (c := 1)
            (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
            (Eventually.of_forall fun t => le_of_eq (by
              simp [UnitAddTorus.mFourier, fourier_apply]))
        have hcongr1 : (∫ t, UnitAddTorus.mFourier (-m) t •
              (continuousToLp n 2 (lpLowSmooth (Q : ℤ) v).onTorus : Torus n → ℂ) t) =
            (lpLowSmooth (Q : ℤ) v).fourierCoeff m :=
          integral_congr_ae ((continuousToLp_coeFn (p := 2) _).mono fun t ht => by
            dsimp only; rw [ht])
        unfold torusFourierCoeff
        rw [← hcongr1, ← integral_sub hi1 hi2]
        exact integral_congr_ae ((Lp.coeFn_sub _ f₂).mono fun t ht => by
          dsimp only [g]; rw [ht, Pi.sub_apply, smul_sub])
      rw [hsub_fc, fourierCoeff_lpLowSmooth, hf₂_fc m]; ring
    have htsum_tend : Tendsto (fun Q : ℕ => ∑' m : Freq n,
        ‖((dyadicLowBump (Q : ℤ) (freqToEuc m) : ℂ) - 1) *
          PeriodicDist.fourierCoeff n v m‖ ^ 2) atTop (𝓝 0) := by
      have hdom : Summable fun m : Freq n => 4 * ‖PeriodicDist.fourierCoeff n v m‖ ^ 2 := by
        have hs2 : Summable fun m : Freq n => ‖PeriodicDist.fourierCoeff n v m‖ ^ 2 := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
            (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hv_mem2
        exact hs2.mul_left 4
      have hzero : (∑' _ : Freq n, (0 : ℝ)) = 0 := tsum_zero
      rw [← hzero]
      refine tendsto_tsum_of_dominated_convergence hdom (fun m => ?_)
        (Eventually.of_forall fun Q m => ?_)
      · refine tendsto_const_nhds.congr' (Eventually.mono
          (eventually_ge_atTop (Nat.ceil (2 * ‖freqToEuc m‖) + 2)) fun Q hQ => Eq.symm ?_)
        have hlow1 : dyadicLowBump (Q : ℤ) (freqToEuc m) = 1 := by
          unfold dyadicLowBump
          simp only [show ¬((Q : ℤ) ≤ -1) by omega, ↓reduceIte]
          refine chi_eq_one_of_norm_le ?_
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, zpow_natCast,
            inv_mul_le_iff₀ (by positivity)]
          have hc : 2 * ‖freqToEuc m‖ ≤ (Nat.ceil (2 * ‖freqToEuc m‖) : ℝ) := Nat.le_ceil _
          have hQ' : (Nat.ceil (2 * ‖freqToEuc m‖) + 2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
          have h2 : (Q : ℝ) ≤ (2 : ℝ) ^ Q := by exact_mod_cast Nat.lt_two_pow_self.le
          linarith
        dsimp only; rw [hlow1]; simp
      · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hle1 : ‖(dyadicLowBump (Q : ℤ) (freqToEuc m) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          unfold dyadicLowBump
          split_ifs
          · simp
          · rw [abs_of_nonneg (chi_nonneg _)]; exact chi_le_one _
        have hle2 : ‖(dyadicLowBump (Q : ℤ) (freqToEuc m) : ℂ) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [show ‖(1 : ℂ)‖ = 1 by simp])
        have hsq : ‖(dyadicLowBump (Q : ℤ) (freqToEuc m) : ℂ) - 1‖ ^ 2 ≤ 4 := by
          nlinarith [norm_nonneg ((dyadicLowBump (Q : ℤ) (freqToEuc m) : ℂ) - 1)]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hnorm_tend : Tendsto (fun Q : ℕ =>
        ‖continuousToLp n 2 (lpLowSmooth (Q : ℤ) v).onTorus - f₂‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htsum_tend
      simp only [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun Q => by
        dsimp only [Function.comp_def]; rw [← hnorm_sq Q, Real.sqrt_sq (norm_nonneg _)]
    have henn := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm_tend
    simp only [ENNReal.ofReal_zero] at henn
    refine henn.congr fun Q => ?_
    dsimp only [Function.comp_def]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (continuousToLp n 2 (lpLowSmooth (Q : ℤ) v).onTorus) f₂,
      continuousToLp_coeFn (p := 2) (lpLowSmooth (Q : ℤ) v).onTorus] with t h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hmeas : TendstoInMeasure (torusMeasure n)
      (fun Q : ℕ => ((lpLowSmooth (Q : ℤ) v).onTorus : Torus n → ℂ)) atTop
      (f₂ : Torus n → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hL2_tend
  obtain ⟨ns, _, hae_tend⟩ := hmeas.exists_seq_tendsto_ae
  have hae_bd : ∀ᵐ t ∂(torusMeasure n), ‖(f₂ : Torus n → ℂ) t‖ ≤ lpUniformConst n * M := by
    filter_upwards [hae_tend] with t ht
    exact le_of_tendsto ht.norm (Eventually.of_forall fun k =>
      (ContinuousMap.norm_coe_le_norm _ t).trans (hlow_bd (ns k)))
  have hmem_top : MemLp (f₂ : Torus n → ℂ) ∞ (torusMeasure n) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable f₂) (lpUniformConst n * M) hae_bd
  let f_inf : Lp ℂ ∞ (torusMeasure n) := hmem_top.toLp (f₂ : Torus n → ℂ)
  have hf_dist : lpToDist n ∞ f_inf = v := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (lpToDist n ∞ f_inf) m = PeriodicDist.fourierCoeff n v m
    rw [fourierCoeff_lpToDist, ← hf₂_fc m]
    exact integral_congr_ae ((MemLp.coeFn_toLp hmem_top).mono fun t ht => by dsimp only; rw [ht])
  rw [← hf_dist, distLInfNorm_lpToDist, eLpNorm_congr_ae (MemLp.coeFn_toLp hmem_top),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f₂)]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hae_bd] with t ht
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal ht

/-! ### 3. Smooth inversion cutoff and uniform inversion in `MetivierSpace n r` -/

/-- Smooth cutoff `ℝ → ℝ` equal to `0` on `(-∞, c / 4]` and `t⁻¹` on `[c / 2, ∞)` (`c > 0`). -/
def invCutoff (c : ℝ) (t : ℝ) : ℝ :=
  if t ≤ c / 4 then 0 else Real.smoothTransition ((t - c / 4) / (c / 4)) * t⁻¹

theorem invCutoff_zero {c : ℝ} (hc : 0 < c) : invCutoff c 0 = 0 := by
  unfold invCutoff; simp [show (0 : ℝ) ≤ c / 4 by linarith]

theorem invCutoff_eq_inv {c t : ℝ} (hc : 0 < c) (ht : c / 2 ≤ t) : invCutoff c t = t⁻¹ := by
  unfold invCutoff
  have hnot : ¬(t ≤ c / 4) := by linarith
  have hge1 : (1 : ℝ) ≤ (t - c / 4) / (c / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
  simp only [hnot, ↓reduceIte, Real.smoothTransition.one_of_one_le hge1, one_mul]

theorem contDiff_invCutoff {c : ℝ} (hc : 0 < c) : ContDiff ℝ (⊤ : ℕ∞) (invCutoff c) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < c / 4
  · have hopen : IsOpen {x : ℝ | x < c / 4} := isOpen_lt continuous_id continuous_const
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ht] with x hx
    unfold invCutoff; simp [hx.le]
  · push Not at ht
    have hopen : IsOpen {x : ℝ | c / 8 < x} := isOpen_lt continuous_const continuous_id
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : ℝ => Real.smoothTransition ((x - c / 4) / (c / 4)) * x⁻¹) t :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt.mul
        (contDiffAt_inv ℝ (show t ≠ 0 by linarith))
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by linarith : c / 8 < t)] with x hx
    unfold invCutoff
    by_cases hxle : x ≤ c / 4
    · simp only [hxle, ↓reduceIte]
      have hnp : (x - c / 4) / (c / 4) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [Real.smoothTransition.zero_of_nonpos hnp, zero_mul]
    · simp only [hxle, ↓reduceIte]

/-- Uniform inversion in `MetivierSpace n k = W^{k, ∞}(𝕋ⁿ)` (`k ≥ 1`) via smooth Leibniz
induction on `h_J := (S_J f)⁻¹` and `distLInfNorm_le_of_tendsto_fourierCoeff`. -/
private theorem exists_metivier_inv_bound_nat (n k : ℕ) (hk : 1 ≤ k) {c M : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : MetivierSpace n (k : ℝ),
      ‖f‖ ≤ M →
      (∀ t : Torus n, c ≤ ‖metivierToContinuous n (by exact_mod_cast hk) f t‖) →
      ∃ g : MetivierSpace n (k : ℝ),
        metivierMul n (by exact_mod_cast hk) g f = metivierOne n (k : ℝ) ∧ ‖g‖ ≤ K := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let B : ℕ → ℝ := fun m => Nat.rec (2 * c⁻¹)
    (fun m' bm => max bm
      (2 * c⁻¹ * (((m' + 2) ^ n : ℕ) : ℝ) * ((2 : ℝ) ^ (m' + 1)) * bm *
        (lpUniformConst n * M))) m
  have hB_nn : ∀ m, 0 ≤ B m := by
    intro m; induction m with
    | zero => dsimp [B]; positivity
    | succ m' ih => exact le_trans ih (le_max_left _ _)
  let K : ℝ := ((SmoothPeriodic.multiIndexBall n k).card : ℝ) * (lpUniformConst n * B k)
  refine ⟨K, mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (lpUniformConst_nonneg n) (hB_nn k)),
    fun f hfM hfc => ?_⟩
  set fC : C(Torus n, ℂ) := metivierToContinuous n hk_pos f
  have hfc_ne : ∀ t : Torus n, fC t ≠ 0 := fun t h0 => by
    have := hfc t; rw [h0, norm_zero] at this; linarith
  let gC : C(Torus n, ℂ) := ⟨fun t => (fC t)⁻¹, Continuous.inv₀ fC.continuous hfc_ne⟩
  have happrox : ∃ J₀ : ℕ, ∀ J ≥ J₀, ‖(lpLowSmooth (J : ℤ) f.toDist).onTorus - fC‖ ≤ c / 2 := by
    have hlt : (2 : ℝ) ^ (-(k : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hk_pos)
    have htend0 : Tendsto (fun J : ℕ =>
        (metivierToBesovConst n (k : ℝ) * (1 - (2 : ℝ) ^ (-(k : ℝ)))⁻¹ * ‖f‖) *
          ((2 : ℝ) ^ (-(k : ℝ))) ^ J) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).const_mul _
    have hev := (tendsto_order.mp htend0).2 (c / 2) (by linarith)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨J₀, hJ₀⟩ := hev
    refine ⟨J₀, fun J hJ => ?_⟩
    have hbd := norm_metivier_sub_lpLow_le hk_pos J f
    have hpow : (2 : ℝ) ^ (-(J : ℝ) * (k : ℝ)) = ((2 : ℝ) ^ (-(k : ℝ))) ^ J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
    have hle := (hJ₀ J hJ).le
    rw [← hpow] at hle
    rw [norm_sub_rev]
    exact hbd.trans (by
      have hcomm : metivierToBesovConst n (k : ℝ) / (1 - (2 : ℝ) ^ (-(k : ℝ))) *
          (2 : ℝ) ^ (-(J : ℝ) * (k : ℝ)) * ‖f‖ =
          metivierToBesovConst n (k : ℝ) * (1 - (2 : ℝ) ^ (-(k : ℝ)))⁻¹ * ‖f‖ *
          (2 : ℝ) ^ (-(J : ℝ) * (k : ℝ)) := by ring
      rw [hcomm]; exact hle)
  obtain ⟨J₀, hJ₀⟩ := happrox
  have hS_lower : ∀ J : ℕ, ∀ x : Fin n → ℝ,
      c / 2 ≤ ‖(lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x‖ := fun J x => by
    have h1 := hfc (torusMk x)
    have h2 : ‖(lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist).onTorus (torusMk x) - fC (torusMk x)‖ ≤
        c / 2 :=
      (ContinuousMap.norm_coe_le_norm _ _).trans (hJ₀ (J₀ + J) (Nat.le_add_right J₀ J))
    rw [SmoothPeriodic.onTorus_torusMk] at h2
    have htri : ‖fC (torusMk x)‖ ≤
        ‖(lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x‖ +
          ‖(lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x - fC (torusMk x)‖ := by
      have hsub : fC (torusMk x) = (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x -
          ((lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x - fC (torusMk x)) :=
        (sub_sub_cancel _ _).symm
      calc ‖fC (torusMk x)‖ = ‖(lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x -
              ((lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x - fC (torusMk x))‖ :=
            congrArg norm hsub
        _ ≤ _ := norm_sub_le _ _
    linarith
  let hS : ℕ → SmoothPeriodic n := fun J =>
    { toFun := fun x => ((lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x)⁻¹
      smooth' := by
        rw [contDiff_iff_contDiffAt]
        intro x
        exact ((lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist).smooth.contDiffAt).inv
          (fun h0 => by have := hS_lower J x; rw [h0, norm_zero] at this; linarith)
      periodic' := fun x m => by
        congr 1; exact (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist).periodic x m }
  have hS_deriv : ∀ J : ℕ, ∀ γ : MultiIndex n, LittlewoodPaley.multiIndexAbs γ ≤ k →
      ‖(SmoothPeriodic.multiDeriv γ (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist)).onTorus‖ ≤
        lpUniformConst n * M := fun J γ hγ => by
    rw [← lpLowSmooth_distDeriv ((J₀ + J : ℕ) : ℤ) γ f.toDist]
    have h1 := eLpNorm_lpLow_distLInf_le ((J₀ + J : ℕ) : ℤ) (PeriodicDist.distDeriv γ f.toDist)
    have h2 : distLInfNorm (PeriodicDist.distDeriv γ f.toDist) ≤ ENNReal.ofReal M := by
      have hmem : γ ∈ SmoothPeriodic.multiIndexBall n k :=
        SmoothPeriodic.mem_multiIndexBall_iff.mpr hγ
      have hle : distLInfNorm (PeriodicDist.distDeriv γ f.toDist) ≤
          metivierNorm (k : ℝ) f.toDist := by
        rw [metivierNorm_natCast]
        exact Finset.single_le_sum
          (f := fun β => distLInfNorm (PeriodicDist.distDeriv β f.toDist))
          (fun _ _ => zero_le) hmem
      exact hle.trans (by rw [← MetivierSpace.ofReal_norm_eq f]; exact ENNReal.ofReal_le_ofReal hfM)
    have hcomb := h1.trans (mul_le_mul_right h2 _)
    rw [← ENNReal.ofReal_mul (lpUniformConst_nonneg n)] at hcomb
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
    rwa [← norm_onTorus_eq_eLpNorm_top,
      ENNReal.toReal_ofReal (mul_nonneg (lpUniformConst_nonneg n) hM)] at htr
  have hhS_deriv : ∀ J : ℕ, ∀ m : ℕ, m ≤ k → ∀ α : MultiIndex n,
      LittlewoodPaley.multiIndexAbs α ≤ m →
      ‖(SmoothPeriodic.multiDeriv α (hS J)).onTorus‖ ≤ B m := by
    intro J m
    induction m with
    | zero =>
      intro _ α hα
      have hα0 : α = 0 := funext fun i => by
        have hi := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        change α i ≤ LittlewoodPaley.multiIndexAbs α at hi
        change α i = 0; omega
      subst hα0; rw [SmoothPeriodic.multiDeriv_zero]
      rw [ContinuousMap.norm_le _ (hB_nn 0)]
      intro t; obtain ⟨x, rfl⟩ := torusMk_surjective n t
      rw [SmoothPeriodic.onTorus_torusMk]
      change ‖((lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x)⁻¹‖ ≤ 2 * c⁻¹
      rw [norm_inv]
      calc ‖(lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x‖⁻¹
          ≤ (c / 2)⁻¹ := inv_anti₀ (by linarith) (hS_lower J x)
        _ = 2 * c⁻¹ := by field_simp
    | succ m' ih =>
      intro hm' α hα
      by_cases hle : LittlewoodPaley.multiIndexAbs α ≤ m'
      · exact (ih (by omega) α hle).trans (le_max_left _ _)
      · have hα_eq : LittlewoodPaley.multiIndexAbs α = m' + 1 := by omega
        have hprod1 : hS J * lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist =
            SmoothPeriodic.fourierChar (0 : Freq n) := by
          ext x
          change ((lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x)⁻¹ *
            (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x =
            (SmoothPeriodic.fourierChar (0 : Freq n)) x
          have hne : (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x ≠ 0 := fun h0 => by
            have := hS_lower J x; rw [h0, norm_zero] at this; linarith
          rw [inv_mul_cancel₀ hne, ← SmoothPeriodic.onTorus_torusMk,
            SmoothPeriodic.fourierChar_onTorus]
          simp [UnitAddTorus.mFourier]
        have hderiv0 :
            SmoothPeriodic.multiDeriv α (SmoothPeriodic.fourierChar (0 : Freq n)) = 0 := by
          apply (smoothFourierEquiv n).injective; ext ξ
          change (SmoothPeriodic.multiDeriv α (SmoothPeriodic.fourierChar 0)).fourierCoeff ξ =
            (0 : SmoothPeriodic n).fourierCoeff ξ
          have h0fc : (0 : SmoothPeriodic n).fourierCoeff ξ = 0 := by
            unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
            rw [smoothPeriodic_onTorus_zero]; simp
          rw [h0fc, SmoothPeriodic.fourierCoeff_multiDeriv,
            SmoothPeriodic.fourierCoeff_fourierChar]
          by_cases hξ : (0 : Freq n) = ξ
          · subst hξ
            have hne_α : ∃ i : Fin n, 0 < α i := by
              by_contra hall; push Not at hall
              have h0 : LittlewoodPaley.multiIndexAbs α = 0 := by
                simp [LittlewoodPaley.multiIndexAbs, fun i => Nat.eq_zero_of_le_zero (hall i)]
              omega
            obtain ⟨i, hi⟩ := hne_α
            have hsym0 : fourierDerivSymbol α (0 : Freq n) = 0 := by
              unfold fourierDerivSymbol
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              simp [zero_pow hi.ne']
            rw [hsym0, zero_mul]
          · simp [hξ]
        have hleib := smoothPeriodic_multiDeriv_mul α (hS J)
          (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist)
        rw [hprod1, hderiv0] at hleib
        let S_α := Fintype.piFinset (fun i : Fin n => Finset.range (α i + 1))
        have hα_mem : α ∈ S_α := by
          simp [S_α, Fintype.mem_piFinset]
        have hsplit := (Finset.add_sum_erase _ _ hα_mem).trans hleib.symm
        have hmain_term : ((∏ i : Fin n, (α i).choose (α i) : ℕ) : ℂ) •
            (SmoothPeriodic.multiDeriv α (hS J) *
              SmoothPeriodic.multiDeriv (α - α) (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist)) =
            SmoothPeriodic.multiDeriv α (hS J) * lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist := by
          have hsub0 : α - α = 0 := funext fun i => Nat.sub_self (α i)
          rw [hsub0, SmoothPeriodic.multiDeriv_zero]
          simp only [Nat.choose_self, Finset.prod_const_one, Nat.cast_one, one_smul]
        rw [hmain_term] at hsplit
        refine le_trans ?_ (le_max_right (B m') _)
        rw [ContinuousMap.norm_le _ (by positivity [hB_nn m', lpUniformConst_nonneg n])]
        intro t; obtain ⟨x, rfl⟩ := torusMk_surjective n t
        rw [SmoothPeriodic.onTorus_torusMk]
        have heval := congrArg (fun φ : SmoothPeriodic n => φ x) hsplit
        have hmul_eq : (SmoothPeriodic.multiDeriv α (hS J)) x *
            (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x =
            - ∑ γ ∈ S_α.erase α, ((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℂ) *
              ((SmoothPeriodic.multiDeriv γ (hS J)) x *
                (SmoothPeriodic.multiDeriv (α - γ)
                  (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist)) x) := by
          change (SmoothPeriodic.multiDeriv α (hS J)) x *
              (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x +
              (∑ γ ∈ S_α.erase α, ((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℂ) •
                (SmoothPeriodic.multiDeriv γ (hS J) *
                  SmoothPeriodic.multiDeriv (α - γ)
                    (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist))) x = 0 at heval
          rw [finset_sum_apply_smooth] at heval
          exact eq_neg_of_add_eq_zero_left heval
        have hnorm_prod : ‖(SmoothPeriodic.multiDeriv α (hS J)) x‖ *
            ‖(lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x‖ ≤
            (((m' + 2) ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (m' + 1) * B m' * (lpUniformConst n * M) := by
          rw [← norm_mul, hmul_eq, norm_neg]
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ γ ∈ S_α.erase α,
              ‖((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℂ) *
                ((SmoothPeriodic.multiDeriv γ (hS J)) x *
                  (SmoothPeriodic.multiDeriv (α - γ)
                    (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist)) x)‖ ≤
                (2 : ℝ) ^ (m' + 1) * B m' * (lpUniformConst n * M) := fun γ hγ => by
            have hγ_ne : γ ≠ α := (Finset.mem_erase.mp hγ).1
            have hγ_le : ∀ i : Fin n, γ i ≤ α i := fun i =>
              Nat.lt_succ_iff.mp (Finset.mem_range.mp
                (Fintype.mem_piFinset.mp (Finset.mem_erase.mp hγ).2 i))
            have hγ_abs : LittlewoodPaley.multiIndexAbs γ ≤ m' := by
              have hlt : LittlewoodPaley.multiIndexAbs γ < LittlewoodPaley.multiIndexAbs α := by
                have hex : ∃ i : Fin n, γ i < α i := by
                  by_contra hall; push Not at hall
                  exact hγ_ne (funext fun i => le_antisymm (hγ_le i) (hall i))
                obtain ⟨i, hi⟩ := hex
                exact Finset.sum_lt_sum (fun j _ => hγ_le j) ⟨i, Finset.mem_univ i, hi⟩
              omega
            have hsub_abs : LittlewoodPaley.multiIndexAbs (α - γ) ≤ k := by
              have hle_α : LittlewoodPaley.multiIndexAbs (α - γ) ≤
                  LittlewoodPaley.multiIndexAbs α :=
                Finset.sum_le_sum fun i _ => Nat.sub_le (α i) (γ i)
              omega
            have hch : (∏ i : Fin n, (α i).choose (γ i) : ℕ) ≤ 2 ^ (m' + 1) := by
              calc ∏ i : Fin n, (α i).choose (γ i)
                  ≤ ∏ i : Fin n, 2 ^ α i :=
                    Finset.prod_le_prod fun i _ => by
                      have := Nat.sum_range_choose (α i)
                      have hmem : γ i ∈ Finset.range (α i + 1) :=
                        Finset.mem_range.mpr (Nat.lt_succ_of_le (hγ_le i))
                      exact (Finset.single_le_sum (f := fun r => (α i).choose r)
                        (fun _ _ => Nat.zero_le _) hmem).trans_eq this
                _ = 2 ^ (∑ i : Fin n, α i) := by rw [Finset.prod_pow_eq_pow_sum]
                _ = 2 ^ (m' + 1) := by rw [← hα_eq]; rfl
            have hch_r :
                ‖((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℂ)‖ ≤ (2 : ℝ) ^ (m' + 1) := by
              rw [Complex.norm_natCast]; exact_mod_cast hch
            have h1 : ‖(SmoothPeriodic.multiDeriv γ (hS J)) x‖ ≤ B m' :=
              (SmoothPeriodic.norm_le_norm_onTorus _ x).trans (ih (by omega) γ hγ_abs)
            have h2 : ‖(SmoothPeriodic.multiDeriv (α - γ)
                (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist)) x‖ ≤ lpUniformConst n * M :=
              (SmoothPeriodic.norm_le_norm_onTorus _ x).trans (hS_deriv J (α - γ) hsub_abs)
            rw [norm_mul, norm_mul, ← mul_assoc]
            exact mul_le_mul (mul_le_mul hch_r h1 (norm_nonneg _) (by positivity)) h2
              (norm_nonneg _) (mul_nonneg (by positivity) (hB_nn m'))
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (S_α.erase α).card ≤ (m' + 2) ^ n := by
            calc (S_α.erase α).card ≤ S_α.card := Finset.card_erase_le
              _ = ∏ i : Fin n, (α i + 1) := by simp [S_α, Fintype.card_piFinset]
              _ ≤ ∏ _ : Fin n, (m' + 2) :=
                    Finset.prod_le_prod fun i _ => by
                    have hi := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
                      (Finset.mem_univ i)
                    change α i ≤ LittlewoodPaley.multiIndexAbs α at hi; omega
              _ = (m' + 2) ^ n := by simp
          have hcard_r : ((S_α.erase α).card : ℝ) ≤ (((m' + 2) ^ n : ℕ) : ℝ) := by
            exact_mod_cast hcard
          calc ((S_α.erase α).card : ℝ) *
                ((2 : ℝ) ^ (m' + 1) * B m' * (lpUniformConst n * M))
              ≤ (((m' + 2) ^ n : ℕ) : ℝ) *
                  ((2 : ℝ) ^ (m' + 1) * B m' * (lpUniformConst n * M)) :=
                mul_le_mul_of_nonneg_right hcard_r
                  (by positivity [hB_nn m', lpUniformConst_nonneg n])
            _ = _ := by ring
        have hlo := hS_lower J x
        have hmul_c : ‖(SmoothPeriodic.multiDeriv α (hS J)) x‖ * (c / 2) ≤
            (((m' + 2) ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (m' + 1) * B m' * (lpUniformConst n * M) :=
          (mul_le_mul_of_nonneg_left hlo (norm_nonneg _)).trans hnorm_prod
        calc ‖(SmoothPeriodic.multiDeriv α (hS J)) x‖
            = 2 * c⁻¹ * (‖(SmoothPeriodic.multiDeriv α (hS J)) x‖ * (c / 2)) := by
              field_simp [hc.ne']
          _ ≤ 2 * c⁻¹ * ((((m' + 2) ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (m' + 1) * B m' *
                (lpUniformConst n * M)) :=
              mul_le_mul_of_nonneg_left hmul_c (by positivity)
          _ = _ := by ring
  -- Pass to `J → ∞` in Fourier coefficients for every `α ∈ multiIndexBall n k`.
  have hhS_tend : Tendsto (fun J : ℕ => (hS J).onTorus) atTop (𝓝 gC) := by
    have hS_tend : Tendsto (fun J : ℕ => (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist).onTorus)
        atTop (𝓝 fC) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlt : (2 : ℝ) ^ (-(k : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hk_pos)
      have hup : Tendsto (fun J : ℕ =>
          (metivierToBesovConst n (k : ℝ) * (1 - (2 : ℝ) ^ (-(k : ℝ)))⁻¹ * ‖f‖) *
            ((2 : ℝ) ^ (-(k : ℝ))) ^ (J₀ + J)) atTop (𝓝 0) := by
        have hshift : Tendsto (fun J : ℕ => J₀ + J) atTop atTop :=
          (tendsto_add_atTop_nat J₀).congr fun J => Nat.add_comm J J₀
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).comp
          hshift).const_mul
          (metivierToBesovConst n (k : ℝ) * (1 - (2 : ℝ) ^ (-(k : ℝ)))⁻¹ * ‖f‖)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun J => ?_) hup
      rw [norm_sub_rev]
      have hbd := norm_metivier_sub_lpLow_le hk_pos (J₀ + J) f
      have hpow : (2 : ℝ) ^ (-((J₀ + J : ℕ) : ℝ) * (k : ℝ)) =
          ((2 : ℝ) ^ (-(k : ℝ))) ^ (J₀ + J) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
      rw [hpow] at hbd; exact hbd.trans_eq (by ring)
    rw [tendsto_iff_norm_sub_tendsto_zero] at hS_tend ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun J => ?_)
      (by simpa only [mul_zero] using hS_tend.const_mul (2 * c⁻¹ * c⁻¹))
    rw [ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg _))]
    intro t; obtain ⟨x, rfl⟩ := torusMk_surjective n t
    rw [ContinuousMap.sub_apply, SmoothPeriodic.onTorus_torusMk]
    change ‖((lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x)⁻¹ - (fC (torusMk x))⁻¹‖ ≤ _
    have hne1 : (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x ≠ 0 := fun h0 => by
      have := hS_lower J x; rw [h0, norm_zero] at this; linarith
    have hinv_diff : ((lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x)⁻¹ - (fC (torusMk x))⁻¹ =
        ((lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x)⁻¹ *
          (fC (torusMk x) - (lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x) *
          (fC (torusMk x))⁻¹ := by
      field_simp [hne1, hfc_ne (torusMk x)]
    rw [hinv_diff, norm_mul, norm_mul, norm_inv, norm_inv, norm_sub_rev]
    have h1 : ‖(lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x‖⁻¹ ≤ 2 * c⁻¹ := by
      calc _ ≤ (c / 2)⁻¹ := inv_anti₀ (by linarith) (hS_lower J x)
        _ = 2 * c⁻¹ := by field_simp
    have h2 : ‖fC (torusMk x)‖⁻¹ ≤ c⁻¹ := inv_anti₀ hc (hfc (torusMk x))
    have h3 : ‖(lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist) x - fC (torusMk x)‖ ≤
        ‖(lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist).onTorus - fC‖ := by
      rw [← SmoothPeriodic.onTorus_torusMk, ← ContinuousMap.sub_apply]
      exact ContinuousMap.norm_coe_le_norm
        ((lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist).onTorus - fC) (torusMk x)
    calc _ ≤ (2 * c⁻¹ * ‖(lpLowSmooth ((J₀ + J : ℕ) : ℤ) f.toDist).onTorus - fC‖) * c⁻¹ :=
          mul_le_mul (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)) h2 (by positivity)
            (by positivity)
      _ = _ := by ring
  have hhS_fc : ∀ m : Freq n,
      Tendsto (fun J : ℕ => (hS J).fourierCoeff m) atTop
        (𝓝 (PeriodicDist.fourierCoeff n (continuousToDist n gC) m)) := fun m => by
    rw [fourierCoeff_continuousToDist, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun J => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hhS_tend)
    have hdiff : (hS J).fourierCoeff m - torusFourierCoeff n gC m =
        torusFourierCoeff n ((hS J).onTorus - gC) m := by
      unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
      have hi : ∀ φ : C(Torus n, ℂ),
          Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t • φ t) (torusMeasure n) :=
        fun φ => ((UnitAddTorus.mFourier (-m)).continuous.smul
          φ.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub (hi _) (hi _)]
      exact integral_congr_ae (Eventually.of_forall fun t => by simp [mul_sub])
    rw [hdiff]
    exact (norm_torusFourierCoeff_le_integral n _ m).trans ((integral_mono
      (((hS J).onTorus - gC).continuous.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun t =>
        ContinuousMap.norm_coe_le_norm ((hS J).onTorus - gC) t).trans_eq (by simp))
  have hsob_le : sobolevInfNorm k (continuousToDist n gC) ≤ ENNReal.ofReal K := by
    unfold sobolevInfNorm
    have hterm : ∀ α ∈ SmoothPeriodic.multiIndexBall n k,
        distLInfNorm (PeriodicDist.distDeriv α (continuousToDist n gC)) ≤
          ENNReal.ofReal (lpUniformConst n * B k) := fun α hα => by
      refine distLInfNorm_le_of_tendsto_fourierCoeff (hB_nn k)
        (fun J => hhS_deriv J k le_rfl α (SmoothPeriodic.mem_multiIndexBall_iff.mp hα))
        fun m => ?_
      rw [PeriodicDist.fourierCoeff_distDeriv]
      simp_rw [SmoothPeriodic.fourierCoeff_multiDeriv]
      exact (hhS_fc m).const_mul _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  let g : MetivierSpace n (k : ℝ) :=
    ⟨continuousToDist n gC, by
      rw [metivierNorm_natCast]; exact hsob_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨g, ?_, ?_⟩
  · apply MetivierSpace.ext
    change continuousToDist n (metivierToContinuous n hk_pos g * fC) =
      (metivierOne n (k : ℝ)).toDist
    have hgC_eq : metivierToContinuous n hk_pos g = gC :=
      continuousToDist_injective n (continuousToDist_metivierToContinuous hk_pos g)
    rw [hgC_eq, ← continuousToDist_metivierToContinuous hk_pos (metivierOne n (k : ℝ)),
      metivierToContinuous_metivierOne hk_pos]
    congr 1; ext t; exact inv_mul_cancel₀ (hfc_ne t)
  · change (metivierNorm (k : ℝ) g.toDist).toReal ≤ K
    rw [metivierNorm_natCast]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsob_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (lpUniformConst_nonneg n) (hB_nn k)))] at htr

/-- Uniform inversion in `MetivierSpace n r = B^r_{∞, ∞}(𝕋ⁿ)` (`r > 0`, `r ∉ ℕ`) via
`1 / f = f̄ * invCutoff (c²) (|f|²)` and `moser_composition_zygmund_le`. -/
private theorem exists_metivier_inv_bound_not_nat (n : ℕ) {r : ℝ} (hr : 0 < r)
    (hnot : ∀ k : ℕ, r ≠ (k : ℝ)) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : MetivierSpace n r,
      ‖f‖ ≤ M → (∀ t : Torus n, c ≤ ‖metivierToContinuous n hr f t‖) →
      ∃ g : MetivierSpace n r, metivierMul n hr g f = metivierOne n r ∧ ‖g‖ ≤ K := by
  let H : (Fin 1 → ℝ) → ℝ := fun y => invCutoff (c ^ 2) (y 0)
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) H :=
    (contDiff_invCutoff (sq_pos_of_pos hc)).comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)
  have hH0 : H 0 = 0 := invCutoff_zero (sq_pos_of_pos hc)
  obtain ⟨CH, hCH_mono, hCH_nn, hCH⟩ := moser_composition_zygmund_le (n := n) hH_cd hH0 hr
  set C_c : ℝ := metivierToBesovConst n r * (1 - (2 : ℝ) ^ (-r))⁻¹ * (2 : ℝ) ^ r
  have hden : 0 < 1 - (2 : ℝ) ^ (-r) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))
  have hCc_nn : 0 ≤ C_c :=
    mul_nonneg (mul_nonneg (metivierToBesovConst_pos n r).le (inv_nonneg.mpr hden.le))
      (by positivity)
  set M_sq : ℝ := (C_c * M) ^ 2
  set K_inv : ℝ := CH M_sq * (metivierMulConst n hr * M * M)
  set K : ℝ := metivierMulConst n hr * M * K_inv
  have hK_nn : 0 ≤ K := by positivity [metivierMulConst_pos n hr, hCH_nn M_sq]
  refine ⟨K, hK_nn, fun f hfM hfc => ?_⟩
  set fC : C(Torus n, ℂ) := metivierToContinuous n hr f
  have hfc_ne : ∀ t : Torus n, fC t ≠ 0 := fun t h0 => by
    have := hfc t; rw [h0, norm_zero] at this; linarith
  let fbar : MetivierSpace n r := metivierConj n r f
  have hfbar_norm : ‖fbar‖ = ‖f‖ := norm_metivierConj f
  let fsq : MetivierSpace n r := metivierMul n hr f fbar
  have hfbar_C : metivierToContinuous n hr fbar =
      ⟨fun t => star (fC t), continuous_star.comp fC.continuous⟩ := by
    apply continuousToDist_injective n
    rw [continuousToDist_metivierToContinuous hr fbar]
    change distConj f.toDist = _
    rw [← continuousToDist_metivierToContinuous hr f]
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (distConj (continuousToDist n fC)) m =
      PeriodicDist.fourierCoeff n (continuousToDist n _) m
    rw [fourierCoeff_distConj, fourierCoeff_continuousToDist, fourierCoeff_continuousToDist]
    unfold torusFourierCoeff
    change (starRingEnd ℂ) (∫ t : Torus n, UnitAddTorus.mFourier (- -m) t • fC t ∂torusMeasure n) =
      ∫ t : Torus n, UnitAddTorus.mFourier (-m) t • star (fC t) ∂torusMeasure n
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul, map_mul, neg_neg]
    congr 1; simp [UnitAddTorus.mFourier, fourier_apply]
  have hfsq_C : ∀ t : Torus n, metivierToContinuous n hr fsq t = ((‖fC t‖ ^ 2 : ℝ) : ℂ) :=
    fun t => by
      rw [metivierToContinuous_metivierMul hr f fbar, ContinuousMap.mul_apply, hfbar_C]
      change fC t * star (fC t) = _
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  let sqRealC : C(Torus n, ℝ) := ⟨fun t => ‖fC t‖ ^ 2, fC.continuous.norm.pow 2⟩
  have hsq_mem : MemLp (sqRealC : Torus n → ℝ) ∞ (torusMeasure n) :=
    sqRealC.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let u_sq : Fin 1 → Lp ℝ ∞ (torusMeasure n) := fun _ => hsq_mem.toLp (sqRealC : Torus n → ℝ)
  have hu_sq_dist : realLpToDist (u_sq 0) = fsq.toDist := by
    rw [← continuousToDist_metivierToContinuous hr fsq]
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (realLpToDist (u_sq 0)) m =
      PeriodicDist.fourierCoeff n (continuousToDist n (metivierToContinuous n hr fsq)) m
    rw [realLpToDist, fourierCoeff_lpToDist, fourierCoeff_continuousToDist]
    refine integral_congr_ae ?_
    filter_upwards [realLpToComplexLp_coeFn (u_sq 0), MemLp.coeFn_toLp hsq_mem] with t h1 h2
    rw [h1, h2, hfsq_C t]; rfl
  have hu_sq_norm : ‖u_sq‖ ≤ M_sq := by
    have hfC_bd : ‖fC‖ ≤ C_c * M := by
      have h0 : ‖fC‖ ≤ (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹ *
          (metivierToBesovConst n r * ‖f‖) := by
        have hbes := besovNorm_le_metivierNorm n r f.toDist
        have htri : ‖fC‖ ≤ ‖(lpLowSmooth 0 f.toDist).onTorus‖ +
            ‖fC - (lpLowSmooth 0 f.toDist).onTorus‖ := by
          have hadd : fC = (lpLowSmooth 0 f.toDist).onTorus +
              (fC - (lpLowSmooth 0 f.toDist).onTorus) := (add_sub_cancel _ _).symm
          calc ‖fC‖ = ‖(lpLowSmooth 0 f.toDist).onTorus +
                  (fC - (lpLowSmooth 0 f.toDist).onTorus)‖ := congrArg norm hadd
            _ ≤ _ := norm_add_le _ _
        have htail0 := norm_metivier_sub_lpLow_le hr 0 f
        simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] at htail0
        have hm1 : ‖(lpLowSmooth 0 f.toDist).onTorus‖ ≤
            (2 : ℝ) ^ r * (metivierToBesovConst n r * ‖f‖) := by
          rw [lpLowSmooth_zero_eq]
          have hle : dyadicWeight r (-1) * eLpNorm (lpBlockFun (-1) f.toDist) ∞ (torusMeasure n) ≤
              ENNReal.ofReal (metivierToBesovConst n r * ‖f‖) := by
            have h1 :=
              (dyadicWeight_mul_le_besovSeqNorm (s := r) (q := ∞) le_top _ (-1)).trans hbes
            rw [← MetivierSpace.ofReal_norm_eq f,
              ← ENNReal.ofReal_mul (metivierToBesovConst_pos n r).le] at h1
            exact h1
          rw [dyadicWeight_of_ge le_rfl] at hle
          have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            ENNReal.toReal_ofReal (mul_nonneg (metivierToBesovConst_pos n r).le (norm_nonneg f))]
            at htr
          change (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * r) *
            (eLpNorm (lpBlockSmooth (-1) f.toDist).onTorus ∞ (torusMeasure n)).toReal ≤ _ at htr
          rw [← norm_onTorus_eq_eLpNorm_top] at htr
          have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (-r) := Real.rpow_pos_of_pos two_pos (-r)
          have hinv : (2 : ℝ) ^ r = ((2 : ℝ) ^ (-r))⁻¹ := by
            rw [← Real.rpow_neg zero_le_two, neg_neg]
          simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at htr
          rw [hinv, inv_mul_eq_div, le_div_iff₀ h2r_pos, mul_comm]; exact htr
        have hcomb : (2 : ℝ) ^ r + (1 - (2 : ℝ) ^ (-r))⁻¹ =
            (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹ := by
          have h2r : (2 : ℝ) ^ r * (2 : ℝ) ^ (-r) = 1 := by
            rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
          field_simp [hden.ne']; linarith
        calc ‖fC‖ ≤ (2 : ℝ) ^ r * (metivierToBesovConst n r * ‖f‖) +
              (1 - (2 : ℝ) ^ (-r))⁻¹ * (metivierToBesovConst n r * ‖f‖) :=
            htri.trans (add_le_add hm1 (htail0.trans_eq (by ring)))
          _ = ((2 : ℝ) ^ r + (1 - (2 : ℝ) ^ (-r))⁻¹) * (metivierToBesovConst n r * ‖f‖) := by ring
          _ = _ := by rw [hcomb]
      exact h0.trans (by
        calc (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ (-r))⁻¹ * (metivierToBesovConst n r * ‖f‖)
            = C_c * ‖f‖ := by dsimp only [C_c]; ring
          _ ≤ C_c * M := mul_le_mul_of_nonneg_left hfM hCc_nn)
    rw [pi_norm_le_iff_of_nonneg (sq_nonneg _)]
    intro i
    rw [Lp.norm_def]
    have htop : eLpNorm (u_sq i : Torus n → ℝ) ∞ (torusMeasure n) ≤ ENNReal.ofReal M_sq := by
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp hsq_mem),
        eLpNorm_exponent_top sqRealC.continuous.aestronglyMeasurable]
      refine essSup_le_of_ae_le _ (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      change ‖‖fC t‖ ^ 2‖ ≤ (C_c * M) ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((ContinuousMap.norm_coe_le_norm fC t).trans hfC_bd) 2
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top htop
    rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at htr
  have hcomp_bd : besovNorm r ∞ ∞ (compDist H hH_cd.continuous u_sq) ≤ ENNReal.ofReal K_inv := by
    have hmos := hCH u_sq
    rw [Fin.sum_univ_one, hu_sq_dist] at hmos
    have hfsq_bes : besovNorm r ∞ ∞ fsq.toDist ≤
        ENNReal.ofReal (metivierMulConst n hr * M * M) := by
      rw [← metivierNorm_of_not_nat hnot, ← MetivierSpace.ofReal_norm_eq fsq]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖fsq‖ ≤ metivierMulConst n hr * ‖f‖ * ‖fbar‖ := norm_metivierMul_le hr f fbar
        _ = metivierMulConst n hr * ‖f‖ * ‖f‖ := by rw [hfbar_norm]
        _ ≤ metivierMulConst n hr * M * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfM (metivierMulConst_pos n hr).le) hfM
            (norm_nonneg f) (mul_nonneg (metivierMulConst_pos n hr).le hM)
    refine hmos.trans ?_
    calc ENNReal.ofReal (CH ‖u_sq‖) * besovNorm r ∞ ∞ fsq.toDist
        ≤ ENNReal.ofReal (CH M_sq) * ENNReal.ofReal (metivierMulConst n hr * M * M) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (hCH_mono hu_sq_norm)) hfsq_bes
      _ = ENNReal.ofReal K_inv := (ENNReal.ofReal_mul (hCH_nn M_sq)).symm
  let invSq : MetivierSpace n r :=
    ⟨compDist H hH_cd.continuous u_sq, by
      rw [metivierNorm_of_not_nat hnot]; exact hcomp_bd.trans_lt ENNReal.ofReal_lt_top⟩
  have hinvSq_C : metivierToContinuous n hr invSq =
      ⟨fun t => (((‖fC t‖ ^ 2)⁻¹ : ℝ) : ℂ),
        Complex.continuous_ofReal.comp ((fC.continuous.norm.pow 2).inv₀ fun t =>
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (hfc_ne t)))⟩ := by
    apply continuousToDist_injective n
    rw [continuousToDist_metivierToContinuous hr invSq]
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (compDist H hH_cd.continuous u_sq) m =
      PeriodicDist.fourierCoeff n (continuousToDist n _) m
    rw [compDist, fourierCoeff_lpToDist, fourierCoeff_continuousToDist]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_compFun hH_cd.continuous u_sq),
      MemLp.coeFn_toLp hsq_mem] with t h1 h2
    dsimp only [compLp]
    rw [h1]; dsimp only [compFun, H]
    have hval : u_sq 0 t = ‖fC t‖ ^ 2 := h2
    rw [hval, invCutoff_eq_inv (sq_pos_of_pos hc) (by
      have hsq : c ^ 2 ≤ ‖fC t‖ ^ 2 := pow_le_pow_left₀ hc.le (hfc t) 2
      linarith [sq_pos_of_pos hc])]
    rfl
  let g : MetivierSpace n r := metivierMul n hr fbar invSq
  refine ⟨g, ?_, ?_⟩
  · apply MetivierSpace.ext
    change continuousToDist n (metivierToContinuous n hr g * fC) = (metivierOne n r).toDist
    rw [metivierToContinuous_metivierMul hr fbar invSq, hfbar_C, hinvSq_C,
      ← continuousToDist_metivierToContinuous hr (metivierOne n r),
      metivierToContinuous_metivierOne hr]
    congr 1; ext t
    change star (fC t) * (((‖fC t‖ ^ 2)⁻¹ : ℝ) : ℂ) * fC t = 1
    have hmul : star (fC t) * (((‖fC t‖ ^ 2)⁻¹ : ℝ) : ℂ) * fC t =
        (fC t * (starRingEnd ℂ) (fC t)) * (((‖fC t‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def]; ring
    rw [hmul, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hfc_ne t))), Complex.ofReal_one]
  · have hinvSq_norm : ‖invSq‖ ≤ K_inv := by
      change (metivierNorm r invSq.toDist).toReal ≤ K_inv
      rw [metivierNorm_of_not_nat hnot]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp_bd
      rwa [ENNReal.toReal_ofReal (by positivity [hCH_nn M_sq, metivierMulConst_pos n hr])] at htr
    calc ‖g‖ ≤ metivierMulConst n hr * ‖fbar‖ * ‖invSq‖ := norm_metivierMul_le hr fbar invSq
      _ = metivierMulConst n hr * ‖f‖ * ‖invSq‖ := by rw [hfbar_norm]
      _ ≤ metivierMulConst n hr * M * K_inv :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfM (metivierMulConst_pos n hr).le) hinvSq_norm
          (norm_nonneg _) (mul_nonneg (metivierMulConst_pos n hr).le hM)

/-- **Uniform inversion in `MetivierSpace n r`** for EVERY `r > 0` (both `r ∈ ℕ` and `r ∉ ℕ`). -/
theorem exists_metivier_inv_bound (n : ℕ) {r : ℝ} (hr : 0 < r) {c M : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : MetivierSpace n r,
      ‖f‖ ≤ M → (∀ t : Torus n, c ≤ ‖metivierToContinuous n hr f t‖) →
      ∃ g : MetivierSpace n r, metivierMul n hr g f = metivierOne n r ∧ ‖g‖ ≤ K := by
  by_cases hnat : ∃ k : ℕ, r = (k : ℝ)
  · rcases hnat with ⟨k, rfl⟩
    have hk : 1 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk0 : k = 0 := by omega
      subst hk0; simp at hr
    exact exists_metivier_inv_bound_nat n k hk hc hM
  · push Not at hnat
    exact exists_metivier_inv_bound_not_nat n hr hnat hc hM

/-- Uniqueness of multiplicative inverse in `MetivierSpace n r` (`r > 0`). -/
theorem metivierMul_inv_unique {n : ℕ} {r : ℝ} (hr : 0 < r) {f g₁ g₂ : MetivierSpace n r}
    (h₁ : metivierMul n hr g₁ f = metivierOne n r)
    (h₂ : metivierMul n hr g₂ f = metivierOne n r) : g₁ = g₂ := by
  calc g₁ = metivierMul n hr g₁ (metivierOne n r) := (metivierMul_one_right hr g₁).symm
    _ = metivierMul n hr g₁ (metivierMul n hr f g₂) := by rw [metivierMul_comm hr f g₂, h₂]
    _ = metivierMul n hr (metivierMul n hr g₁ f) g₂ := (metivierMul_assoc hr g₁ f g₂).symm
    _ = metivierMul n hr (metivierOne n r) g₂ := by rw [h₁]
    _ = g₂ := metivierMul_one_left hr g₂

theorem exists_metivier_inv {n : ℕ} {r : ℝ} (hr : 0 < r) (f : MetivierSpace n r)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ t : Torus n, c ≤ ‖metivierToContinuous n hr f t‖) :
    ∃ g : MetivierSpace n r, metivierMul n hr g f = metivierOne n r := by
  obtain ⟨c, hc_pos, hfc⟩ := hc
  obtain ⟨K, _, hK⟩ := exists_metivier_inv_bound n hr hc_pos (norm_nonneg f)
  obtain ⟨g, hg, _⟩ := hK f le_rfl hfc
  exact ⟨g, hg⟩

/-- Explicit inverse `f⁻¹ ∈ MetivierSpace n r` whenever `|f(t)| ≥ c > 0` everywhere on `𝕋ⁿ`. -/
def metivierInv {n : ℕ} {r : ℝ} (hr : 0 < r) (f : MetivierSpace n r)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ t : Torus n, c ≤ ‖metivierToContinuous n hr f t‖) :
    MetivierSpace n r :=
  Classical.choose (exists_metivier_inv hr f hc)

theorem metivierMul_metivierInv_left {n : ℕ} {r : ℝ} (hr : 0 < r) (f : MetivierSpace n r)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ t : Torus n, c ≤ ‖metivierToContinuous n hr f t‖) :
    metivierMul n hr (metivierInv hr f hc) f = metivierOne n r :=
  Classical.choose_spec (exists_metivier_inv hr f hc)

theorem metivierMul_metivierInv_right {n : ℕ} {r : ℝ} (hr : 0 < r) (f : MetivierSpace n r)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ t : Torus n, c ≤ ‖metivierToContinuous n hr f t‖) :
    metivierMul n hr f (metivierInv hr f hc) = metivierOne n r := by
  rw [metivierMul_comm hr]; exact metivierMul_metivierInv_left hr f hc

end BotgeAnalysis3Lean.Paradifferential
