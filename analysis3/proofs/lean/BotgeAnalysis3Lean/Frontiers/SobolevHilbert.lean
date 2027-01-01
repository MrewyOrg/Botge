/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.MatrixSymbols
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hilbert Structure on `(H^s)^N` and Bessel Symbols

Foundation for **Theorem 5.2** (`thm:book-garding-coercivity`) and **Theorem 5.4**
(`thm:book-parabolic-transport`) of Analysis Book Three:

1. `CompleteSpace (SobolevH n s)`, `Inner ℂ (SobolevH n s)`, and
   `InnerProductSpace ℂ (SobolevH n s)` extending the existing `NormedAddCommGroup` /
   `NormedSpace ℂ` instances directly.
2. `VecSobolevHL2 n N s := PiLp 2 (fun _ : Fin N => SobolevH n s)`, exact Bessel potential
   isometry `sobolevHLift` / `vecSobolevHLift`, `L²` Parseval identity
   `inner_sobolevH_zero_eq_integral`, `H^s`–`H^{-s}` Cauchy–Schwarz pairing duality
   `norm_tsum_fourier_pairing_le`, continuous embeddings `sobolevHEmbed` / `vecSobolevHL2Embed`,
   and density of smooth periodic functions `dense_sobolevHOfSmooth`.
3. Derivative bounds `exists_norm_iteratedFDeriv_quad_rpow` and
   `exists_norm_iteratedFDeriv_eucBracket_rpow` for `ξ ↦ (1 + a ‖ξ‖²)^{α/2}` (`a > 0`), yielding
   the spatial-constant Bessel symbols `besselSymbol` and `matBesselSymbol` in `Γ^s_r`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Hilbert space structure on `SobolevH n s` and `VecSobolevHL2 n N s` -/

/-- Exact Sobolev Fourier weight `W_s(m) = (1 + (2π)² |m|²)^s`. -/
def sobolevWeight {n : ℕ} (s : ℝ) (m : Freq n) : ℝ :=
  (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s

theorem sobolevWeight_pos {n : ℕ} (s : ℝ) (m : Freq n) : 0 < sobolevWeight s m :=
  Real.rpow_pos_of_pos (by have := freqNormSq_nonneg m; positivity) s

theorem sobolevWeight_zero {n : ℕ} (m : Freq n) : sobolevWeight 0 m = 1 := by
  simp [sobolevWeight]

theorem sobolevWeight_eq_besselWeight_sq {n : ℕ} (s : ℝ) (m : Freq n) :
    sobolevWeight s m = besselWeight s m ^ 2 := by
  unfold sobolevWeight besselWeight
  have hbase : 0 < 1 + (2 * Real.pi) ^ 2 * freqNormSq m := by
    have := freqNormSq_nonneg m; positivity
  rw [← Real.rpow_natCast ((1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ (s / 2)) 2,
    ← Real.rpow_mul hbase.le]
  congr 1; ring

theorem sobolevWeight_add {n : ℕ} (s t : ℝ) (m : Freq n) :
    sobolevWeight (s + t) m = sobolevWeight s m * sobolevWeight t m := by
  have hbase : 0 < 1 + (2 * Real.pi) ^ 2 * freqNormSq m := by
    have := freqNormSq_nonneg m; positivity
  unfold sobolevWeight; rw [Real.rpow_add hbase]

/-- Completeness of `SobolevH n s`, transferred from `BesovSpace n s 2 2`. -/
instance instCompleteSpaceSobolevH (n : ℕ) (s : ℝ) : CompleteSpace (SobolevH n s) := by
  let e := besovTwoTwoEquivSobolevH n s
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have huc : CauchySeq (fun k => e.symm (u k)) :=
    e.symm.toContinuousLinearMap.lipschitzWith.uniformContinuous.comp_cauchySeq hu
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete huc
  refine ⟨e v, ?_⟩
  have hconv := (e.continuous.tendsto v).comp hv
  simpa [Function.comp_def] using hconv

/-- Summability of the weighted Fourier series defining `sobolevHNormSq`. -/
theorem summable_sobolevH_term {n : ℕ} {s : ℝ} (u : SobolevH n s) :
    Summable fun m : Freq n =>
      sobolevWeight s m * ‖PeriodicDist.fourierCoeff n u.toDist m‖ ^ 2 := by
  have hlt : sobolevHNormSq s u.toDist < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    have htop : sobolevHNorm s u.toDist = ∞ := by
      unfold sobolevHNorm; rw [h, ENNReal.top_rpow_of_pos (by norm_num)]
    exact u.mem.ne htop
  refine ENNReal.summable_toReal (f := fun m : Freq n =>
    ENNReal.ofReal (sobolevWeight s m * ‖PeriodicDist.fourierCoeff n u.toDist m‖ ^ 2)) hlt.ne
    |>.congr fun m => ENNReal.toReal_ofReal (mul_nonneg (sobolevWeight_pos s m).le (sq_nonneg _))

theorem tsum_sobolevH_term_eq_norm_sq {n : ℕ} {s : ℝ} (u : SobolevH n s) :
    ∑' m : Freq n, sobolevWeight s m * ‖PeriodicDist.fourierCoeff n u.toDist m‖ ^ 2 =
      ‖u‖ ^ 2 := by
  have hlt : sobolevHNormSq s u.toDist < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    have htop : sobolevHNorm s u.toDist = ∞ := by
      unfold sobolevHNorm; rw [h, ENNReal.top_rpow_of_pos (by norm_num)]
    exact u.mem.ne htop
  have htsum : (sobolevHNormSq s u.toDist).toReal =
      ∑' m : Freq n, sobolevWeight s m * ‖PeriodicDist.fourierCoeff n u.toDist m‖ ^ 2 := by
    unfold sobolevHNormSq
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun m =>
      ENNReal.toReal_ofReal (mul_nonneg (sobolevWeight_pos s m).le (sq_nonneg _))
  rw [← htsum]
  change (sobolevHNormSq s u.toDist).toReal =
    ((sobolevHNormSq s u.toDist) ^ (1 / 2 : ℝ)).toReal ^ 2
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

/-- Summability of the weighted Fourier inner-product series on `SobolevH n s`. -/
theorem summable_sobolevH_inner {n : ℕ} {s : ℝ} (u v : SobolevH n s) :
    Summable fun m : Freq n =>
      (sobolevWeight s m : ℂ) *
        (star (PeriodicDist.fourierCoeff n u.toDist m) *
          PeriodicDist.fourierCoeff n v.toDist m) := by
  have hdom : Summable fun m : Freq n =>
      sobolevWeight s m * ‖PeriodicDist.fourierCoeff n u.toDist m‖ ^ 2 +
        sobolevWeight s m * ‖PeriodicDist.fourierCoeff n v.toDist m‖ ^ 2 :=
    (summable_sobolevH_term u).add (summable_sobolevH_term v)
  refine Summable.of_norm_bounded hdom fun m => ?_
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_pos s m).le]
  have hw := (sobolevWeight_pos s m).le
  nlinarith [sq_nonneg (‖PeriodicDist.fourierCoeff n u.toDist m‖ -
    ‖PeriodicDist.fourierCoeff n v.toDist m‖)]

/-- Hermitian inner product `⟪u, v⟫_{H^s} = ∑' m, W_s(m) · conj(û(m)) · v̂(m)`
(conjugate-linear in the first slot, linear in the second slot). -/
instance instInnerSobolevH (n : ℕ) (s : ℝ) : Inner ℂ (SobolevH n s) where
  inner u v := ∑' m : Freq n,
    (sobolevWeight s m : ℂ) *
      (star (PeriodicDist.fourierCoeff n u.toDist m) * PeriodicDist.fourierCoeff n v.toDist m)

theorem inner_sobolevH_eq {n : ℕ} {s : ℝ} (u v : SobolevH n s) :
    inner ℂ u v = ∑' m : Freq n,
      (sobolevWeight s m : ℂ) *
        (star (PeriodicDist.fourierCoeff n u.toDist m) *
          PeriodicDist.fourierCoeff n v.toDist m) := rfl

/-- Hilbert space structure on `SobolevH n s`, extending the existing norm instances directly. -/
instance instInnerProductSpaceSobolevH (n : ℕ) (s : ℝ) : InnerProductSpace ℂ (SobolevH n s) where
  norm_sq_eq_re_inner u := by
    rw [inner_sobolevH_eq]
    have hterm : ∀ m : Freq n,
        (sobolevWeight s m : ℂ) *
          (star (PeriodicDist.fourierCoeff n u.toDist m) *
            PeriodicDist.fourierCoeff n u.toDist m) =
        ((sobolevWeight s m * ‖PeriodicDist.fourierCoeff n u.toDist m‖ ^ 2 : ℝ) : ℂ) := fun m => by
      have hc : star (PeriodicDist.fourierCoeff n u.toDist m) *
          PeriodicDist.fourierCoeff n u.toDist m =
          ((‖PeriodicDist.fourierCoeff n u.toDist m‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [hc, Complex.ofReal_mul]
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum]
    change ‖u‖ ^ 2 = ((∑' a : Freq n,
      sobolevWeight s a * ‖PeriodicDist.fourierCoeff n u.toDist a‖ ^ 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    exact (tsum_sobolevH_term_eq_norm_sq u).symm
  conj_inner_symm u v := by
    rw [inner_sobolevH_eq, inner_sobolevH_eq, starRingEnd_apply,
      show star (∑' m : Freq n, _) = ∑' m : Freq n, star _ from
        (Complex.conjCLE.toContinuousLinearMap.map_tsum (summable_sobolevH_inner v u))]
    refine tsum_congr fun m => ?_
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  add_left u₁ u₂ v := by
    rw [inner_sobolevH_eq, inner_sobolevH_eq, inner_sobolevH_eq,
      ← (summable_sobolevH_inner u₁ v).tsum_add (summable_sobolevH_inner u₂ v)]
    refine tsum_congr fun m => ?_
    change (sobolevWeight s m : ℂ) *
        (star (PeriodicDist.fourierCoeff n (u₁.toDist + u₂.toDist) m) *
          PeriodicDist.fourierCoeff n v.toDist m) = _
    rw [map_add]; simp only [TempSeq.add_apply, star_add]; ring
  smul_left u v c := by
    rw [inner_sobolevH_eq, inner_sobolevH_eq, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    change (sobolevWeight s m : ℂ) *
        (star (PeriodicDist.fourierCoeff n (c • u.toDist) m) *
          PeriodicDist.fourierCoeff n v.toDist m) = _
    rw [map_smul]
    change (sobolevWeight s m : ℂ) *
        (star (c * PeriodicDist.fourierCoeff n u.toDist m) *
          PeriodicDist.fourierCoeff n v.toDist m) = _
    rw [star_mul, Complex.star_def, starRingEnd_apply]; ring

/-- Hilbert-space `ℓ²` product `(H^s(𝕋ⁿ))^N = PiLp 2 (fun _ : Fin N => SobolevH n s)`. -/
abbrev VecSobolevHL2 (n N : ℕ) (s : ℝ) := PiLp 2 (fun _ : Fin N => SobolevH n s)

theorem inner_vecSobolevHL2_eq {n N : ℕ} {s : ℝ} (u v : VecSobolevHL2 n N s) :
    inner ℂ u v = ∑ i : Fin N, inner ℂ (u i) (v i) := by
  exact PiLp.inner_apply u v

theorem norm_vecSobolevHL2_sq {n N : ℕ} {s : ℝ} (u : VecSobolevHL2 n N s) :
    ‖u‖ ^ 2 = ∑ i : Fin N, ‖u i‖ ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Topological linear equivalence between `VecSobolevHL2 n N s` and `VecSobolevH n N s`. -/
def vecSobolevHL2Equiv (n N : ℕ) (s : ℝ) : VecSobolevHL2 n N s ≃L[ℂ] VecSobolevH n N s :=
  PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => SobolevH n s)

@[simp]
theorem vecSobolevHL2Equiv_apply {n N : ℕ} {s : ℝ} (u : VecSobolevHL2 n N s) (i : Fin N) :
    vecSobolevHL2Equiv n N s u i = u i := rfl

@[simp]
theorem vecSobolevHL2Equiv_symm_apply {n N : ℕ} {s : ℝ} (u : VecSobolevH n N s) (i : Fin N) :
    (vecSobolevHL2Equiv n N s).symm u i = u i := rfl

/-- Exact isometric Bessel lift `J^σ : H^s(𝕋ⁿ) ≃ₗᵢ[ℂ] H^{s - σ}(𝕋ⁿ)`. -/
def sobolevHLift (n : ℕ) (s σ : ℝ) : SobolevH n s ≃ₗᵢ[ℂ] SobolevH n (s - σ) := by
  have hnorm_eq : ∀ (r t : ℝ) (u : PeriodicDist n),
      sobolevHNorm (r - t) (besselPotential t u) = sobolevHNorm r u := fun r t u => by
    unfold sobolevHNorm sobolevHNormSq
    congr 1; refine tsum_congr fun m => ?_
    rw [fourierCoeff_besselPotential, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (besselWeight_pos t m).le, mul_pow (besselWeight t m)]
    have hrew : (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ (r - t) *
        (besselWeight t m ^ 2 * ‖PeriodicDist.fourierCoeff n u m‖ ^ 2) =
      (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ r * ‖PeriodicDist.fourierCoeff n u m‖ ^ 2 := by
      change sobolevWeight (r - t) m * (besselWeight t m ^ 2 * _) = sobolevWeight r m * _
      rw [← mul_assoc, ← sobolevWeight_eq_besselWeight_sq t m, ← sobolevWeight_add, sub_add_cancel]
    exact congrArg ENNReal.ofReal hrew
  exact
    { toFun := fun u => ⟨besselPotential σ u.toDist, by rw [hnorm_eq]; exact u.mem⟩
      map_add' := fun u v => SobolevH.ext (map_add (besselPotential σ) u.toDist v.toDist)
      map_smul' := fun c u => SobolevH.ext (map_smul (besselPotential σ) c u.toDist)
      invFun := fun v => ⟨besselPotential (-σ) v.toDist, by
        have h := hnorm_eq (s - σ) (-σ) v.toDist
        rw [sub_neg_eq_add, sub_add_cancel] at h; rw [h]; exact v.mem⟩
      left_inv := fun u => SobolevH.ext (besselPotential_neg_comp σ u.toDist)
      right_inv := fun v => SobolevH.ext (besselPotential_comp_neg σ v.toDist)
      norm_map' := fun u => by
        change (sobolevHNorm (s - σ) (besselPotential σ u.toDist)).toReal =
          (sobolevHNorm s u.toDist).toReal
        rw [hnorm_eq] }

@[simp]
theorem sobolevHLift_toDist {n : ℕ} {s σ : ℝ} (u : SobolevH n s) :
    (sobolevHLift n s σ u).toDist = besselPotential σ u.toDist := rfl

/-- Exact isometric Bessel lift `J^s : H^s(𝕋ⁿ) ≃ₗᵢ[ℂ] H^0(𝕋ⁿ)`. -/
def sobolevHLiftZero (n : ℕ) (s : ℝ) : SobolevH n s ≃ₗᵢ[ℂ] SobolevH n 0 :=
  (sobolevHLift n s s).trans
    { toFun := fun u => ⟨u.toDist, by simpa [sub_self] using u.mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨u.toDist, by simpa [sub_self] using u.mem⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun u =>
        congrArg (fun x : ℝ => (sobolevHNorm x u.toDist).toReal) (sub_self s).symm }

@[simp]
theorem sobolevHLiftZero_toDist {n : ℕ} {s : ℝ} (u : SobolevH n s) :
    (sobolevHLiftZero n s u).toDist = besselPotential s u.toDist := rfl

/-- Vector-valued exact Bessel lift `J^σ : (H^s)^N ≃ₗᵢ[ℂ] (H^{s - σ})^N`. -/
def vecSobolevHLift (n N : ℕ) (s σ : ℝ) :
    VecSobolevHL2 n N s ≃ₗᵢ[ℂ] VecSobolevHL2 n N (s - σ) where
  toFun u := WithLp.toLp 2 (fun i => sobolevHLift n s σ (u i))
  map_add' u v := PiLp.ext fun i => map_add (sobolevHLift n s σ) (u i) (v i)
  map_smul' c u := PiLp.ext fun i => map_smul (sobolevHLift n s σ) c (u i)
  invFun v := WithLp.toLp 2 (fun i => (sobolevHLift n s σ).symm (v i))
  left_inv u := PiLp.ext fun i => (sobolevHLift n s σ).left_inv (u i)
  right_inv v := PiLp.ext fun i => (sobolevHLift n s σ).right_inv (v i)
  norm_map' u := by
    simp only [PiLp.norm_eq_of_L2]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    change ‖sobolevHLift n s σ (u i)‖ ^ 2 = ‖u i‖ ^ 2
    rw [(sobolevHLift n s σ).norm_map]

theorem inner_sobolevH_eq_zero_lift {n : ℕ} {s : ℝ} (u v : SobolevH n s) :
    inner ℂ u v = inner ℂ (sobolevHLiftZero n s u) (sobolevHLiftZero n s v) := by
  rw [inner_sobolevH_eq, inner_sobolevH_eq]
  refine tsum_congr fun m => ?_
  rw [sobolevWeight_zero, Complex.ofReal_one, one_mul,
    sobolevHLiftZero_toDist, sobolevHLiftZero_toDist,
    fourierCoeff_besselPotential, fourierCoeff_besselPotential,
    star_mul, Complex.star_def, Complex.conj_ofReal, sobolevWeight_eq_besselWeight_sq]
  push_cast; ring

/-- Embedding of smooth periodic functions into `SobolevH n s`. -/
def sobolevHOfSmooth {n : ℕ} (s : ℝ) (u : SmoothPeriodic n) : SobolevH n s :=
  ⟨smoothToDist n u, by
    have hlt : sobolevHNormSq s (smoothToDist n u) < ∞ := by
      set K : ℕ := Nat.ceil (max 0 s)
      obtain ⟨C, _, hC⟩ := (smoothToSchw n u).decay (K + n + 1)
      have hdom : Summable fun m : Freq n =>
          (2 * Real.pi) ^ (2 * |s|) * C ^ 2 * ((freqBracket m) ^ (n + 1))⁻¹ :=
        (summable_freqBracket_inv_pow_succ n).mul_left _
      have hterm : ∀ m : Freq n,
          sobolevWeight s m * ‖PeriodicDist.fourierCoeff n (smoothToDist n u) m‖ ^ 2 ≤
            (2 * Real.pi) ^ (2 * |s|) * C ^ 2 * ((freqBracket m) ^ (n + 1))⁻¹ := fun m => by
        rw [fourierCoeff_smoothToDist]
        have hbr : 1 ≤ freqBracket m := freqBracket_ge_one m
        have hw : sobolevWeight s m ≤ (2 * Real.pi) ^ (2 * |s|) * (freqBracket m) ^ (2 * K) := by
          rw [sobolevWeight_eq_besselWeight_sq]
          calc besselWeight s m ^ 2
              ≤ ((2 * Real.pi) ^ |s| * (freqBracket m) ^ K) ^ 2 :=
                pow_le_pow_left₀ (besselWeight_pos s m).le (besselWeight_le_poly s m) 2
            _ = ((2 * Real.pi) ^ |s|) ^ 2 * ((freqBracket m) ^ K) ^ 2 := mul_pow _ _ _
            _ = (2 * Real.pi) ^ (2 * |s|) * (freqBracket m) ^ (2 * K) := by
                rw [← Real.rpow_natCast ((2 * Real.pi) ^ |s|) 2,
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
                  ← pow_mul, Nat.cast_ofNat, mul_comm |s| 2, mul_comm K 2]
        have hfc : ‖u.fourierCoeff m‖ ≤ C * ((freqBracket m) ^ (K + n + 1))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (freqBracket_pos m) _), mul_comm]
          exact hC m
        have hfc2 : ‖u.fourierCoeff m‖ ^ 2 ≤
            C ^ 2 * ((freqBracket m) ^ (2 * K + 2 * (n + 1)))⁻¹ := by
          calc ‖u.fourierCoeff m‖ ^ 2
              ≤ (C * ((freqBracket m) ^ (K + n + 1))⁻¹) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hfc 2
            _ = C ^ 2 * (((freqBracket m) ^ (K + n + 1)) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
            _ = C ^ 2 * ((freqBracket m) ^ (2 * K + 2 * (n + 1)))⁻¹ := by
                congr 2; rw [← pow_mul]; congr 1; omega
        calc sobolevWeight s m * ‖u.fourierCoeff m‖ ^ 2
            ≤ ((2 * Real.pi) ^ (2 * |s|) * (freqBracket m) ^ (2 * K)) *
                (C ^ 2 * ((freqBracket m) ^ (2 * K + 2 * (n + 1)))⁻¹) :=
              mul_le_mul hw hfc2 (sq_nonneg _) (by positivity)
          _ = (2 * Real.pi) ^ (2 * |s|) * C ^ 2 * ((freqBracket m) ^ (2 * (n + 1)))⁻¹ := by
              rw [pow_add, mul_inv]; field_simp [(freqBracket_pos m).ne']
          _ ≤ (2 * Real.pi) ^ (2 * |s|) * C ^ 2 * ((freqBracket m) ^ (n + 1))⁻¹ := by
              have hle : n + 1 ≤ 2 * (n + 1) := by omega
              gcongr
      unfold sobolevHNormSq
      refine lt_of_le_of_lt (tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal (hterm m)) ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (by positivity) _) (sq_nonneg C))
        (inv_nonneg.mpr (pow_nonneg (freqBracket_pos _).le _))) hdom]
      exact ENNReal.ofReal_lt_top
    unfold sobolevHNorm; exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne⟩

/-- `H^s`–`H^{-s}` Cauchy–Schwarz pairing duality bound. -/
theorem norm_tsum_fourier_pairing_le {n : ℕ} (s : ℝ) (u : SobolevH n s) (v : SobolevH n (-s)) :
    Summable (fun m : Freq n =>
      star (PeriodicDist.fourierCoeff n u.toDist m) * PeriodicDist.fourierCoeff n v.toDist m) ∧
    ‖∑' m : Freq n,
      star (PeriodicDist.fourierCoeff n u.toDist m) * PeriodicDist.fourierCoeff n v.toDist m‖ ≤
      ‖u‖ * ‖v‖ := by
  let u0 : SobolevH n 0 := sobolevHLiftZero n s u
  let v0 : SobolevH n 0 := sobolevHLiftZero n (-s) v
  have hterm : ∀ m : Freq n,
      star (PeriodicDist.fourierCoeff n u.toDist m) * PeriodicDist.fourierCoeff n v.toDist m =
        (sobolevWeight 0 m : ℂ) *
          (star (PeriodicDist.fourierCoeff n u0.toDist m) *
            PeriodicDist.fourierCoeff n v0.toDist m) := fun m => by
    have hinv : besselWeight s m * besselWeight (-s) m = 1 := by
      rw [← besselWeight_add, add_neg_cancel, besselWeight_zero]
    rw [sobolevWeight_zero, Complex.ofReal_one, one_mul]
    change _ = star (PeriodicDist.fourierCoeff n (besselPotential s u.toDist) m) *
      PeriodicDist.fourierCoeff n (besselPotential (-s) v.toDist) m
    rw [fourierCoeff_besselPotential, fourierCoeff_besselPotential,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    calc starRingEnd ℂ (PeriodicDist.fourierCoeff n u.toDist m) *
            PeriodicDist.fourierCoeff n v.toDist m
        = ((besselWeight s m * besselWeight (-s) m : ℝ) : ℂ) *
            (starRingEnd ℂ (PeriodicDist.fourierCoeff n u.toDist m) *
              PeriodicDist.fourierCoeff n v.toDist m) := by rw [hinv]; simp
      _ = _ := by push_cast; ring
  have hsum : Summable fun m : Freq n =>
      star (PeriodicDist.fourierCoeff n u.toDist m) * PeriodicDist.fourierCoeff n v.toDist m :=
    (summable_sobolevH_inner u0 v0).congr fun m => (hterm m).symm
  refine ⟨hsum, ?_⟩
  have heq : ∑' m : Freq n,
      star (PeriodicDist.fourierCoeff n u.toDist m) * PeriodicDist.fourierCoeff n v.toDist m =
      inner ℂ u0 v0 := by
    rw [inner_sobolevH_eq]; exact tsum_congr hterm
  rw [heq]
  calc ‖inner ℂ u0 v0‖ ≤ ‖u0‖ * ‖v0‖ := norm_inner_le_norm (𝕜 := ℂ) u0 v0
    _ = ‖u‖ * ‖v‖ := congrArg₂ (· * ·) ((sobolevHLiftZero n s).norm_map u)
        ((sobolevHLiftZero n (-s)).norm_map v)

/-- Continuous embedding `H^{s₂}(𝕋ⁿ) →L[ℂ] H^{s₁}(𝕋ⁿ)` for `s₁ ≤ s₂` (norm `≤ 1`). -/
def sobolevHEmbed {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : SobolevH n s₂ →L[ℂ] SobolevH n s₁ :=
  have hnorm_le : ∀ u : PeriodicDist n, sobolevHNorm s₁ u ≤ sobolevHNorm s₂ u := fun u => by
    unfold sobolevHNorm sobolevHNormSq
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal ?_) (by norm_num)
    have hge1 : (1 : ℝ) ≤ 1 + (2 * Real.pi) ^ 2 * freqNormSq m := by
      have := freqNormSq_nonneg m; nlinarith [sq_nonneg (2 * Real.pi)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hge1 h) (sq_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toDist, (hnorm_le u.toDist).trans_lt u.mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by
      rw [one_mul]; exact ENNReal.toReal_mono u.mem.ne (hnorm_le u.toDist)

@[simp]
theorem sobolevHEmbed_toDist {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : SobolevH n s₂) :
    (sobolevHEmbed h u).toDist = u.toDist := rfl

/-- Vector-valued Sobolev embedding `(H^{s₂})^N →L[ℂ] (H^{s₁})^N` for `s₁ ≤ s₂`. -/
def vecSobolevHL2Embed {n N : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    VecSobolevHL2 n N s₂ →L[ℂ] VecSobolevHL2 n N s₁ :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (fun i => sobolevHEmbed h (u i))
      map_add' := fun u v => PiLp.ext fun i => map_add (sobolevHEmbed h) (u i) (v i)
      map_smul' := fun c u => PiLp.ext fun i => map_smul (sobolevHEmbed h) c (u i) }
    1 fun u => by
      change ‖WithLp.toLp 2 (fun i => sobolevHEmbed h (u i))‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun i => sobolevHEmbed h (u i))‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [norm_vecSobolevHL2_sq, norm_vecSobolevHL2_sq]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ‖sobolevHEmbed (n := n) h (u i)‖ ≤ ‖u i‖ := by
          refine ENNReal.toReal_mono (u i).mem.ne ?_
          unfold sobolevHNorm sobolevHNormSq
          refine ENNReal.rpow_le_rpow (tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal ?_)
            (by norm_num)
          have hge1 : (1 : ℝ) ≤ 1 + (2 * Real.pi) ^ 2 * freqNormSq m := by
            have := freqNormSq_nonneg m; nlinarith [sq_nonneg (2 * Real.pi)]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hge1 h) (sq_nonneg _)
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => sobolevHEmbed h (u i))), norm_nonneg u]

/-- Density of smooth periodic functions in `SobolevH n s`. -/
theorem dense_sobolevHOfSmooth (n : ℕ) (s : ℝ) :
    Dense (Set.range (sobolevHOfSmooth (n := n) s)) := by
  let e := besovTwoTwoEquivSobolevH n s
  have hd : Dense (trigPolySubmodule n s 2 2 : Set (BesovSpace n s 2 2)) :=
    dense_trigPolySubmodule (by norm_num)
  have hsub : e '' (trigPolySubmodule n s 2 2 : Set (BesovSpace n s 2 2)) ⊆
      Set.range (sobolevHOfSmooth (n := n) s) := by
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.span_induction (p := fun w _ =>
      e w ∈ Set.range (sobolevHOfSmooth (n := n) s)) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨m, rfl⟩; exact ⟨SmoothPeriodic.fourierChar m, SobolevH.ext rfl⟩
    · exact ⟨0, SobolevH.ext (map_zero (smoothToDist n))⟩
    · rintro x y _ _ ⟨fx, hfx⟩ ⟨fy, hfy⟩
      refine ⟨fx + fy, SobolevH.ext ?_⟩
      change smoothToDist n (fx + fy) = (e (x + y)).toDist
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) (congrArg SobolevH.toDist hfx) (congrArg SobolevH.toDist hfy)
    · rintro c x _ ⟨fx, hfx⟩
      refine ⟨c • fx, SobolevH.ext ?_⟩
      change smoothToDist n (c • fx) = (e (c • x)).toDist
      rw [map_smul, map_smul]
      exact congrArg (c • ·) (congrArg SobolevH.toDist hfx)
  intro y
  have hy : e (e.symm y) ∈ closure (e '' (trigPolySubmodule n s 2 2 : Set (BesovSpace n s 2 2))) :=
    image_closure_subset_closure_image e.continuous ⟨e.symm y, hd (e.symm y), rfl⟩
  rw [e.apply_symm_apply] at hy
  exact closure_mono hsub hy

/-- Exact `L²(𝕋ⁿ)` Parseval identity via uniformly convergent Fourier partial sums. -/
theorem inner_sobolevH_zero_eq_integral {n : ℕ} (u v : SmoothPeriodic n) :
    inner ℂ (sobolevHOfSmooth 0 u) (sobolevHOfSmooth 0 v) =
      ∫ t : Torus n, star (u.onTorus t) * v.onTorus t ∂(torusMeasure n) := by
  have horth : ∀ m k : Freq n,
      ∫ t : Torus n, star (UnitAddTorus.mFourier m t) * UnitAddTorus.mFourier k t
          ∂(torusMeasure n) = if m = k then (1 : ℂ) else 0 := fun m k => by
    have hstar : ∀ t : Torus n, star (UnitAddTorus.mFourier m t) =
        UnitAddTorus.mFourier (-m) t := fun t => by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, star_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [fourier_neg]; rfl
    have hcoeff := SmoothPeriodic.fourierCoeff_fourierChar (n := n) k m
    rw [SmoothPeriodic.fourierCoeff, SmoothPeriodic.fourierChar_onTorus, torusFourierCoeff]
      at hcoeff
    by_cases hmk : m = k
    · subst hmk; simpa only [hstar, smul_eq_mul, mul_comm, ↓reduceIte] using hcoeff
    · simp only [hmk, Ne.symm hmk, ↓reduceIte] at hcoeff ⊢
      simpa only [hstar, smul_eq_mul, mul_comm] using hcoeff
  have hsum_fc : ∀ w : SmoothPeriodic n,
      Summable fun m : Freq n => ‖w.fourierCoeff m‖ := fun w => by
    obtain ⟨C, _, hC⟩ := (smoothToSchw n w).decay (n + 1)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by
      have hm := hC m; rw [mul_comm] at hm
      calc ‖w.fourierCoeff m‖
          = (‖w.fourierCoeff m‖ * freqBracket m ^ (n + 1)) * (freqBracket m ^ (n + 1))⁻¹ := by
              field_simp [(freqBracket_pos m).ne']
        _ ≤ C * (freqBracket m ^ (n + 1))⁻¹ := mul_le_mul_of_nonneg_right hm
              (inv_nonneg.mpr (pow_nonneg (freqBracket_pos m).le _)))
      ((summable_freqBracket_inv_pow_succ n).mul_left C)
  have hint_sum : ∀ (F : Finset (Freq n)) (g : Freq n → Torus n → ℂ),
      (∀ m ∈ F, Integrable (g m) (torusMeasure n)) →
      Integrable (fun t => ∑ m ∈ F, g m t) (torusMeasure n) ∧
      ∫ t : Torus n, ∑ m ∈ F, g m t ∂(torusMeasure n) =
        ∑ m ∈ F, ∫ t : Torus n, g m t ∂(torusMeasure n) := fun F g hg => by
    classical
    induction F using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have ⟨hs_int, hs_eq⟩ := ih fun m hm => hg m (Finset.mem_insert_of_mem hm)
      have ha_int := hg a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (congrArg _ hs_eq)⟩
  let S : SmoothPeriodic n → ℕ → Torus n → ℂ := fun w K t =>
    ∑ m ∈ freqBox n K, w.fourierCoeff m * UnitAddTorus.mFourier m t
  have hS_parseval : ∀ K : ℕ,
      ∫ t : Torus n, star (S u K t) * S v K t ∂(torusMeasure n) =
        ∑ m ∈ freqBox n K, star (u.fourierCoeff m) * v.fourierCoeff m := fun K => by
    have hpt : ∀ t : Torus n, star (S u K t) * S v K t =
        ∑ m ∈ freqBox n K, ∑ k ∈ freqBox n K,
          (star (u.fourierCoeff m) * v.fourierCoeff k) *
            (star (UnitAddTorus.mFourier m t) * UnitAddTorus.mFourier k t) := fun t => by
      dsimp only [S]; rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul]; ring
    simp_rw [hpt]
    rw [(hint_sum _ _ fun m _ => Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (HasCompactSupport.of_compactSpace _)).2]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(hint_sum _ _ fun k _ => Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (HasCompactSupport.of_compactSpace _)).2]
    simp_rw [integral_const_mul, horth]
    rw [Finset.sum_eq_single m (fun k _ hkm => by simp [Ne.symm hkm]) (fun h => (h hm).elim)]
    simp
  have hbox_tendsto : ∀ {f : Freq n → ℂ}, Summable f →
      Tendsto (fun K : ℕ => ∑ m ∈ freqBox n K, f m) atTop (𝓝 (∑' m : Freq n, f m)) := by
    intro f hf
    have hmono : Monotone (freqBox n) := fun a b hab m hm => by
      rw [mem_freqBox_iff] at hm ⊢; exact fun i => (hm i).trans (by exact_mod_cast hab)
    have hcov : ∀ m : Freq n, ∃ K : ℕ, m ∈ freqBox n K := fun m =>
      ⟨Finset.univ.sup fun i => (m i).natAbs, mem_freqBox_iff.mpr fun i => by
        have h1 : (m i).natAbs ≤ Finset.univ.sup fun j => (m j).natAbs :=
          Finset.le_sup (f := fun j => (m j).natAbs) (Finset.mem_univ i)
        have h2 : |m i| = ((m i).natAbs : ℤ) := Int.abs_eq_natAbs (m i)
        omega⟩
    have hdir : Tendsto (fun K : ℕ => freqBox n K) atTop atTop :=
      Filter.tendsto_atTop.mpr fun F => by
        choose Kf hKf using hcov
        refine Filter.eventually_atTop.mpr ⟨F.sup Kf, fun K hK m hm =>
          hmono ((Finset.le_sup (f := Kf) hm).trans hK) (hKf m)⟩
    exact hf.hasSum.comp hdir
  have hS_lim : ∀ (w : SmoothPeriodic n) (t : Torus n),
      Tendsto (fun K : ℕ => S w K t) atTop (𝓝 (w.onTorus t)) := fun w t => by
    obtain ⟨x, rfl⟩ := torusMk_surjective n t
    have hinv_eq : w = schwToSmooth n (smoothToSchw n w) :=
      ((smoothFourierEquiv n).symm_apply_apply w).symm
    have hinv : w.onTorus (torusMk x) =
        ∑' m : Freq n, w.fourierCoeff m * UnitAddTorus.mFourier m (torusMk x) := by
      rw [SmoothPeriodic.onTorus_torusMk]
      conv_lhs => rw [hinv_eq]
      exact tsum_congr fun m => by
        rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]; rfl
    rw [hinv]
    exact hbox_tendsto ((hsum_fc w).of_norm_bounded fun m => by
      rw [norm_mul, show ‖UnitAddTorus.mFourier m (torusMk x)‖ = 1 by
        simp [UnitAddTorus.mFourier, fourier_apply], mul_one])
  have hS_bd : ∀ (w : SmoothPeriodic n) (K : ℕ) (t : Torus n),
      ‖S w K t‖ ≤ ∑' m : Freq n, ‖w.fourierCoeff m‖ := fun w K t =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => by
      rw [norm_mul, show ‖UnitAddTorus.mFourier m t‖ = 1 by
        simp [UnitAddTorus.mFourier, fourier_apply], mul_one]).trans
      ((hsum_fc w).sum_le_tsum (freqBox n K) fun _ _ => norm_nonneg _))
  have hlhs : Tendsto (fun K : ℕ => ∑ m ∈ freqBox n K, star (u.fourierCoeff m) * v.fourierCoeff m)
      atTop (𝓝 (inner ℂ (sobolevHOfSmooth 0 u) (sobolevHOfSmooth 0 v))) := by
    have heq : inner ℂ (sobolevHOfSmooth 0 u) (sobolevHOfSmooth 0 v) =
        ∑' m : Freq n, star (u.fourierCoeff m) * v.fourierCoeff m := by
      rw [inner_sobolevH_eq]; exact tsum_congr fun m => by
        simp [sobolevWeight_zero, sobolevHOfSmooth, fourierCoeff_smoothToDist]
    rw [heq]
    exact hbox_tendsto
      (((hsum_fc u).mul_left (∑' k, ‖v.fourierCoeff k‖)).of_norm_bounded fun m => by
      rw [norm_mul, norm_star, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hsum_fc v).le_tsum m fun _ _ => norm_nonneg _)
        (norm_nonneg _))
  have hrhs : Tendsto (fun K : ℕ => ∫ t : Torus n, star (S u K t) * S v K t ∂(torusMeasure n))
      atTop (𝓝 (∫ t : Torus n, star (u.onTorus t) * v.onTorus t ∂(torusMeasure n))) :=
    tendsto_integral_of_dominated_convergence
      (fun _ => (∑' m : Freq n, ‖u.fourierCoeff m‖) * (∑' m : Freq n, ‖v.fourierCoeff m‖))
      (fun K => Continuous.aestronglyMeasurable (by fun_prop))
      (integrable_const _)
      (fun K => Eventually.of_forall fun t => by
        rw [norm_mul, norm_star]
        exact mul_le_mul (hS_bd u K t) (hS_bd v K t) (norm_nonneg _)
          (tsum_nonneg fun _ => norm_nonneg _))
      (Eventually.of_forall fun t => (continuous_star.continuousAt.tendsto.comp (hS_lim u t)).mul
        (hS_lim v t))
  exact tendsto_nhds_unique (hlhs.congr fun K => (hS_parseval K).symm) hrhs

/-! ### 2. Quadratic-weight derivative bounds and Bessel symbols -/

/-- Exact derivative bound `‖D^k ((1 + a ‖ξ‖²)^{α/2})‖ ≤ C (1 + a ‖ξ‖²)^{(α - k)/2}` for all
`a > 0`, `α : ℝ`, and `k : ℕ`. -/
theorem exists_norm_iteratedFDeriv_quad_rpow (n : ℕ) {a : ℝ} (ha : 0 < a) (α : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k (fun ζ : EuclideanSpace ℝ (Fin n) =>
        (1 + a * ‖ζ‖ ^ 2) ^ (α / 2)) ξ‖ ≤ C * (1 + a * ‖ξ‖ ^ 2) ^ ((α - (k : ℝ)) / 2) := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun ζ => 1 + a * ‖ζ‖ ^ 2
  have hq_pos : ∀ ζ, 0 < q ζ := fun ζ => by dsimp only [q]; positivity
  have hq_ge1 : ∀ ζ, 1 ≤ q ζ := fun ζ => by dsimp only [q]; nlinarith [sq_nonneg ‖ζ‖]
  have hf_cd : ∀ β : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun ζ => (q ζ) ^ (β / 2)) := fun β =>
    (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).rpow_const_of_ne
      (fun ζ => (hq_pos ζ).ne')
  have hf_fderiv : ∀ β : ℝ, ∀ ζ,
      fderiv ℝ (fun w => (q w) ^ (β / 2)) ζ =
        (β * a) • ((q ζ) ^ ((β - 2) / 2) • innerSL ℝ ζ) := fun β ζ => by
    have hns : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ ζ) ζ := by
      have hi := (hasFDerivAt_id ζ).inner ℝ (hasFDerivAt_id ζ)
      have heq : (fun t : EuclideanSpace ℝ (Fin n) => inner ℝ (id t) (id t)) = fun w => ‖w‖ ^ 2 :=
        funext fun w => real_inner_self_eq_norm_sq w
      rw [heq] at hi
      convert hi using 1; ext v
      simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, id_eq, fderivInnerCLM_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_comm v ζ]
      ring
    have hq_fd : HasFDerivAt q ((2 * a) • innerSL ℝ ζ) ζ := by
      have h1 := (hasFDerivAt_const (1 : ℝ) ζ).add (hns.const_mul a)
      convert h1 using 1; ext v; simp [mul_comm, mul_assoc]
    have hpow := hq_fd.rpow_const (p := β / 2) (Or.inl (hq_pos ζ).ne')
    rw [hpow.fderiv]; ext v
    have hexp : β / 2 - 1 = (β - 2) / 2 := by ring
    rw [hexp]; simp only [smul_apply, smul_eq_mul]; ring
  have hin_bd : ∀ j : ℕ, ∃ Di : ℝ, 0 ≤ Di ∧ ∀ ξ,
      ‖iteratedFDeriv ℝ j (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ξ‖ ≤
        Di * (q ξ) ^ ((1 - (j : ℝ)) / 2) := fun j => by
    cases j with
    | zero =>
      refine ⟨(Real.sqrt a)⁻¹, by positivity, fun ξ => ?_⟩
      rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, innerSL_apply_norm]
      have hsq : a * ‖ξ‖ ^ 2 ≤ q ξ := by dsimp only [q]; linarith
      have hrt : Real.sqrt a * ‖ξ‖ ≤ (q ξ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc Real.sqrt a * ‖ξ‖ = Real.sqrt (a * ‖ξ‖ ^ 2) := by
              rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg ξ)]
          _ ≤ Real.sqrt (q ξ) := Real.sqrt_le_sqrt hsq
      exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr ha)).mpr hrt
    | succ j' =>
      cases j' with
      | zero =>
        refine ⟨1, zero_le_one, fun ξ => ?_⟩
        rw [show (0 : ℕ) + 1 = 1 from rfl, norm_iteratedFDeriv_one,
          ContinuousLinearMap.fderiv, Nat.cast_one, sub_self, zero_div,
          Real.rpow_zero, mul_one]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          rw [one_mul, innerSL_apply_norm]
      | succ j'' =>
        refine ⟨0, le_rfl, fun ξ => ?_⟩
        have hfd : fderiv ℝ (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
            StrongDual ℝ (EuclideanSpace ℝ (Fin n))) = fun _ => innerSL ℝ :=
          funext fun _ => ContinuousLinearMap.fderiv _
        rw [show j'' + 2 = (j'' + 1) + 1 by omega, ← norm_iteratedFDeriv_fderiv, hfd,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j''), Pi.zero_apply, norm_zero, zero_mul]
  choose Di hDi0 hDi using hin_bd
  suffices hstrong : ∀ N : ℕ, ∀ j ≤ N, ∀ β : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖iteratedFDeriv ℝ j (fun ζ => (q ζ) ^ (β / 2)) ξ‖ ≤
        C * (q ξ) ^ ((β - (j : ℝ)) / 2) by
    exact hstrong k k le_rfl α
  intro N; induction N with
  | zero =>
    intro j hj β; obtain rfl : j = 0 := by omega
    refine ⟨1, zero_le_one, fun ξ => ?_⟩
    rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, one_mul,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (hq_pos ξ) _).le]
  | succ N ih =>
    intro j hj β
    by_cases hjN : j ≤ N
    · exact ih j hjN β
    · obtain rfl : j = N + 1 := by omega
      have hch : ∀ i : Fin (N + 1), ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ ξ,
          ‖iteratedFDeriv ℝ i.1 (fun ζ => (q ζ) ^ ((β - 2) / 2)) ξ‖ ≤
            Ci * (q ξ) ^ ((β - 2 - (i.1 : ℝ)) / 2) := fun i =>
        ih i.1 (Nat.lt_succ_iff.mp i.2) (β - 2)
      choose Ci hCi0 hCi using hch
      set Ctot : ℝ := |β * a| * ∑ i : Fin (N + 1), (N.choose i.1 : ℝ) * Ci i * Di (N - i.1)
      refine ⟨Ctot, mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCi0 i)) (hDi0 _)), fun ξ => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun w => (q w) ^ (β / 2)) =
          fun ζ => (β * a) • ((q ζ) ^ ((β - 2) / 2) • innerSL ℝ ζ) from
        funext (hf_fderiv β)]
      have hsm_cd : ContDiffAt ℝ (N : ℕ∞)
          (fun ζ => (q ζ) ^ ((β - 2) / 2) • (innerSL ℝ ζ : StrongDual ℝ _)) ξ :=
        (((hf_cd (β - 2)).smul (innerSL ℝ).contDiff).contDiffAt).of_le (by simp)
      rw [show (fun ζ => (β * a) • ((q ζ) ^ ((β - 2) / 2) • (innerSL ℝ ζ : StrongDual ℝ _))) =
          (β * a) • (fun ζ => (q ζ) ^ ((β - 2) / 2) • (innerSL ℝ ζ : StrongDual ℝ _)) from rfl,
        iteratedFDeriv_const_smul_apply hsm_cd, norm_smul, Real.norm_eq_abs]
      have hleib := norm_iteratedFDeriv_smul_le_leibniz (hf_cd (β - 2)) (innerSL ℝ).contDiff ξ
        (k := N) (by simp)
      refine (mul_le_mul_of_nonneg_left hleib (abs_nonneg _)).trans ?_
      have hsum_eq : ∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun ζ => (q ζ) ^ ((β - 2) / 2)) ξ‖ *
            ‖iteratedFDeriv ℝ (N - i) (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
              StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ξ‖ =
          ∑ i : Fin (N + 1),
            (N.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (fun ζ => (q ζ) ^ ((β - 2) / 2)) ξ‖ *
              ‖iteratedFDeriv ℝ (N - i.1) (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
                StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ξ‖ := by
        rw [← Fin.sum_univ_eq_sum_range]
      rw [hsum_eq, show Ctot * (q ξ) ^ ((β - ((N + 1 : ℕ) : ℝ)) / 2) =
          |β * a| * ∑ i : Fin (N + 1), (N.choose i.1 : ℝ) * Ci i * Di (N - i.1) *
            (q ξ) ^ ((β - ((N + 1 : ℕ) : ℝ)) / 2) by
        dsimp only [Ctot]; rw [mul_assoc, Finset.sum_mul]]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (abs_nonneg _)
      have hiN : i.1 ≤ N := Nat.lt_succ_iff.mp i.2
      have hpow : (q ξ) ^ ((β - 2 - (i.1 : ℝ)) / 2) *
          (q ξ) ^ ((1 - ((N - i.1 : ℕ) : ℝ)) / 2) =
          (q ξ) ^ ((β - ((N + 1 : ℕ) : ℝ)) / 2) := by
        rw [← Real.rpow_add (hq_pos ξ)]; congr 1
        rw [Nat.cast_sub hiN]; push_cast; ring
      calc _ ≤ (N.choose i.1 : ℝ) * (Ci i * (q ξ) ^ ((β - 2 - (i.1 : ℝ)) / 2)) *
              (Di (N - i.1) * (q ξ) ^ ((1 - ((N - i.1 : ℕ) : ℝ)) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hCi i ξ) (Nat.cast_nonneg _))
              (hDi (N - i.1) ξ) (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCi0 i)
                (Real.rpow_nonneg (hq_pos ξ).le _)))
        _ = (N.choose i.1 : ℝ) * Ci i * Di (N - i.1) *
              ((q ξ) ^ ((β - 2 - (i.1 : ℝ)) / 2) *
                (q ξ) ^ ((1 - ((N - i.1 : ℕ) : ℝ)) / 2)) := by ring
        _ = _ := by rw [hpow]

/-- Exact comparability between `(1 + a ‖ξ‖²)^{1/2}` and `eucBracket ξ` for `a > 0`. -/
theorem quad_rpow_le_eucBracket_rpow {n : ℕ} {a : ℝ} (ha : 0 < a) (γ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 + a * ‖ξ‖ ^ 2) ^ (γ / 2) ≤ (max 1 a / min 1 a) ^ (|γ| / 2) * (eucBracket ξ) ^ γ := by
  have h1 : min 1 a * (1 + ‖ξ‖ ^ 2) ≤ 1 + a * ‖ξ‖ ^ 2 := by
    have hmin1 : min 1 a ≤ 1 := min_le_left 1 a
    have hmina : min 1 a ≤ a := min_le_right 1 a
    nlinarith [sq_nonneg ‖ξ‖]
  have h2 : 1 + a * ‖ξ‖ ^ 2 ≤ max 1 a * (1 + ‖ξ‖ ^ 2) := by
    have hmax1 : 1 ≤ max 1 a := le_max_left 1 a
    have hmaxa : a ≤ max 1 a := le_max_right 1 a
    nlinarith [sq_nonneg ‖ξ‖]
  have hmin_pos : 0 < min 1 a := lt_min zero_lt_one ha
  have hmax_ge1 : 1 ≤ max 1 a := le_max_left 1 a
  have hbr_eq : (eucBracket ξ) ^ γ = (1 + ‖ξ‖ ^ 2) ^ (γ / 2) := by
    unfold eucBracket; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [hbr_eq]
  have hratio_ge : max 1 a ≤ max 1 a / min 1 a :=
    le_div_self (by linarith) hmin_pos (min_le_left 1 a)
  have hinv_ge : (min 1 a)⁻¹ ≤ max 1 a / min 1 a := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hmax_ge1 hmin_pos.le
  rcases le_or_gt 0 γ with hγ | hγ
  · rw [abs_of_nonneg hγ]
    calc (1 + a * ‖ξ‖ ^ 2) ^ (γ / 2)
        ≤ (max 1 a * (1 + ‖ξ‖ ^ 2)) ^ (γ / 2) :=
          Real.rpow_le_rpow (by positivity) h2 (by linarith)
      _ = (max 1 a) ^ (γ / 2) * (1 + ‖ξ‖ ^ 2) ^ (γ / 2) :=
          Real.mul_rpow (by linarith) (by positivity)
      _ ≤ (max 1 a / min 1 a) ^ (γ / 2) * (1 + ‖ξ‖ ^ 2) ^ (γ / 2) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by linarith) hratio_ge (by linarith)) (by positivity)
  · rw [abs_of_neg hγ]
    calc (1 + a * ‖ξ‖ ^ 2) ^ (γ / 2)
        ≤ (min 1 a * (1 + ‖ξ‖ ^ 2)) ^ (γ / 2) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hmin_pos (by positivity)) h1 (by linarith)
      _ = (min 1 a) ^ (γ / 2) * (1 + ‖ξ‖ ^ 2) ^ (γ / 2) :=
          Real.mul_rpow hmin_pos.le (by positivity)
      _ = ((min 1 a)⁻¹) ^ (-γ / 2) * (1 + ‖ξ‖ ^ 2) ^ (γ / 2) := by
          rw [Real.inv_rpow hmin_pos.le, ← Real.rpow_neg hmin_pos.le]; congr 2; ring
      _ ≤ (max 1 a / min 1 a) ^ (-γ / 2) * (1 + ‖ξ‖ ^ 2) ^ (γ / 2) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (inv_nonneg.mpr hmin_pos.le) hinv_ge (by linarith)) (by positivity)

/-- Derivative bound for powers of the Japanese bracket:
`⟨ξ⟩^{k - α} ‖D^k (⟨ξ⟩^α)‖ ≤ C`. -/
theorem exists_norm_iteratedFDeriv_eucBracket_rpow (n : ℕ) (α : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
      (eucBracket ξ) ^ ((k : ℝ) - α) *
        ‖iteratedFDeriv ℝ k (fun ζ : EuclideanSpace ℝ (Fin n) => (eucBracket ζ) ^ α) ξ‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_quad_rpow n zero_lt_one α k
  refine ⟨C, hC0, fun ξ => ?_⟩
  have hfun : (fun ζ : EuclideanSpace ℝ (Fin n) => (eucBracket ζ) ^ α) =
      fun ζ => (1 + 1 * ‖ζ‖ ^ 2) ^ (α / 2) := funext fun ζ => by
    unfold eucBracket; rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hfun]
  have hbr : (1 + 1 * ‖ξ‖ ^ 2) ^ ((α - (k : ℝ)) / 2) = (eucBracket ξ) ^ (α - (k : ℝ)) := by
    unfold eucBracket; rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  calc (eucBracket ξ) ^ ((k : ℝ) - α) * _
      ≤ (eucBracket ξ) ^ ((k : ℝ) - α) * (C * (eucBracket ξ) ^ (α - (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (by rw [← hbr]; exact hC ξ)
          (Real.rpow_nonneg (eucBracket_pos ξ).le _)
    _ = C * ((eucBracket ξ) ^ ((k : ℝ) - α) * (eucBracket ξ) ^ (α - (k : ℝ))) := by ring
    _ = C := by
        rw [← Real.rpow_add (eucBracket_pos ξ), show ((k : ℝ) - α) + (α - (k : ℝ)) = 0 by ring,
          Real.rpow_zero, mul_one]

/-- Physical-to-integer Bessel bracket identity:
`⟨2π k⟩^s = (1 + (2π)² |k|²)^{s/2} = besselWeight s k`. -/
theorem eucBracket_two_pi_mul_freqToEuc_rpow {n : ℕ} (s : ℝ) (k : Freq n) :
    (eucBracket ((2 * Real.pi) • freqToEuc k)) ^ s = besselWeight s k := by
  unfold eucBracket besselWeight
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_pow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  have hnorm : ‖freqToEuc k‖ ^ 2 = freqNormSq k := by
    rw [EuclideanSpace.norm_sq_eq]; unfold freqNormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖(k i : ℝ)‖ ^ 2 = (k i : ℝ) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]; congr 1; ring

/-- Spatial-constant Bessel symbol `⟨ξ⟩^s = (1 + ‖ξ‖²)^{s/2} ∈ Γ^s_r(𝕋ⁿ)` (which evaluates to
`besselWeight s k` at physical frequency `ξ = 2π k`). -/
def besselSymbol (n : ℕ) (s r : ℝ) : SymbolClass n s r :=
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => (eucBracket ξ) ^ s
  let emb : ℝ →L[ℝ] MetivierSpace n r :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (metivierOne n r)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := by
    have heq : φ = fun ξ => (1 + ‖ξ‖ ^ 2) ^ (s / 2) := funext fun ξ => by
      unfold φ eucBracket; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [heq]
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ => by positivity
  { val := fun ξ => emb (φ ξ)
    smooth := (emb.contDiff.comp hφ_cd).contDiffOn
    deriv_bound := fun k => by
      obtain ⟨Ck, hCk0, hCk⟩ := exists_norm_iteratedFDeriv_eucBracket_rpow n s k
      refine ⟨‖emb‖ * Ck, mul_nonneg (norm_nonneg _) hCk0, fun ξ _ => ?_⟩
      have hcomp := emb.iteratedFDeriv_comp_left (x := ξ) (f := φ) (i := k)
        hφ_cd.contDiffAt (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
      have hnorm : ‖iteratedFDeriv ℝ k (fun ζ => emb (φ ζ)) ξ‖ ≤
          ‖emb‖ * ‖iteratedFDeriv ℝ k φ ξ‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
        have hv : iteratedFDeriv ℝ k (fun ζ => emb (φ ζ)) ξ v =
            emb (iteratedFDeriv ℝ k φ ξ v) := congrArg (fun L => L v) hcomp
        rw [hv, mul_assoc]
        exact (emb.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (ContinuousMultilinearMap.le_opNorm _ v) (norm_nonneg _))
      calc (eucBracket ξ) ^ ((k : ℝ) - s) * ‖iteratedFDeriv ℝ k (fun ζ => emb (φ ζ)) ξ‖
          ≤ (eucBracket ξ) ^ ((k : ℝ) - s) * (‖emb‖ * ‖iteratedFDeriv ℝ k φ ξ‖) :=
            mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (eucBracket_pos ξ).le _)
        _ = ‖emb‖ * ((eucBracket ξ) ^ ((k : ℝ) - s) * ‖iteratedFDeriv ℝ k φ ξ‖) := by ring
        _ ≤ ‖emb‖ * Ck := mul_le_mul_of_nonneg_left (hCk ξ) (norm_nonneg _) }

/-- Scalar diagonal Bessel matrix symbol `⟨ξ⟩^s I_N ∈ Γ^s_r(𝕋ⁿ; ℂ^{N × N})`. -/
def matBesselSymbol (n N : ℕ) (s r : ℝ) : MatrixSymbol n N s r :=
  fun i j => if i = j then besselSymbol n s r else symZero n s r

theorem besselSymbol_val_toDist {n : ℕ} (s r : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ((besselSymbol n s r).val ξ).toDist =
      (((eucBracket ξ) ^ s : ℝ) : ℂ) • (metivierOne n r).toDist := by
  change (((eucBracket ξ) ^ s : ℝ) • metivierOne n r).toDist = _
  rw [← algebraMap_smul ℂ]; rfl

theorem besselSymbol_eval {n : ℕ} {s r : ℝ} (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin n)) (x : Torus n) :
    metivierToContinuous n hr ((besselSymbol n s r).val ξ) x =
      (((eucBracket ξ) ^ s : ℝ) : ℂ) := by
  have h : (besselSymbol n s r).val ξ =
      (((eucBracket ξ) ^ s : ℝ) : ℂ) • metivierOne n r := by
    change ((eucBracket ξ) ^ s : ℝ) • metivierOne n r = _
    exact (algebraMap_smul ℂ _ _).symm
  rw [h, show metivierToContinuous n hr (_ • metivierOne n r) x =
    _ * metivierToContinuous n hr (metivierOne n r) x from
      congrArg (fun g : C(Torus n, ℂ) => g x) (map_smul (metivierToContinuous n hr) _ _),
    show metivierToContinuous n hr (metivierOne n r) x = 1 from
      congrArg (fun g : C(Torus n, ℂ) => g x) (metivierToContinuous_metivierOne hr), mul_one]

end BotgeAnalysis3Lean.Frontiers
