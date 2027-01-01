/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.GardingCoercivity
public import BotgeAnalysis3Lean.Frontiers.HeatSemigroupBesov
public import BotgeAnalysis3Lean.Frontiers.ParacontrolledAndersonCore
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rough-Velocity Transport, Real Besov Spaces, and Moser Nonlinearities

Core infrastructure for **Theorem 5.4** (`thm:book-parabolic-transport`) of Analysis Book Three:

1. **Rough-velocity transport (`r > 1`, `1 - r < s < r`, real `v ∈ (W^{r,∞})^n`)**:
   `coordSymbol`, `transportSymbol`, exact paraproduct identity `paraOp_transportSymbol_eq`,
   skew-Hermitian property `transportSymbol_skew`, zero-loss `H^s` remainder bound
   `transportRem_sobolevH_le`, energy estimate `transportOp_energy_le` (via Theorem 5.2's
   `paradiff_skew_adjoint_energy_le`), Grönwall bound `transportOp_gronwall_le`, and uniqueness
   `transportOp_unique`.
2. **Real Besov Banach spaces**: `RealBesovSpace n s p q` (closed `ℝ`-subspace via
   `fourierCoeffBesovCLM`), real heat semigroup CLMs, real Duhamel integrals, and continuous
   real embedding `realBesovToCont` for `0 < s`, `n / p < s`.
3. **Moser nonlinearities**: `realBesovComp`, tame bound `moser_realBesov_tame`, and local
   Lipschitz bound `moser_realBesov_lipschitz` via Hadamard's formula `F(a) - F(b) = (a - b) *
   (F'(0) + H(a, b))`, `moser_composition_le` (`d = 2`), and `besovNorm_moser_tame_product`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Rough-velocity transport symbol, energy estimate, and Grönwall uniqueness -/

section RoughTransport

private theorem norm_iteratedFDeriv_clm_eq_zero' {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (k + 2) (L : E → G) x‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv]
  have hfd : fderiv ℝ (L : E → G) = fun _ => L := funext fun _ => L.fderiv
  rw [hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]

/-- Underlying continuous linear map `ξ ↦ (i ξ_k) • f` for `coordSymbol`. -/
def coordSymbolCLM {n : ℕ} {r : ℝ} (k : Fin n) (f : MetivierSpace n r) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] MetivierSpace n r :=
  LinearMap.mkContinuous
    { toFun := fun ξ => (Complex.I * (ξ k : ℂ)) • f
      map_add' := fun ξ η => by
        rw [PiLp.add_apply, Complex.ofReal_add, mul_add, add_smul]
      map_smul' := fun c ξ => by
        rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply]
        change (Complex.I * ((c : ℂ) * (ξ k : ℂ))) • f = c • ((Complex.I * (ξ k : ℂ)) • f)
        rw [show Complex.I * ((c : ℂ) * (ξ k : ℂ)) = (c : ℂ) * (Complex.I * (ξ k : ℂ)) by ring,
          mul_smul, Complex.coe_smul] }
    ‖f‖ fun ξ => by
      change ‖(Complex.I * (ξ k : ℂ)) • f‖ ≤ ‖f‖ * ‖ξ‖
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      have hk : ‖ξ k‖ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ k
      exact (mul_le_mul_of_nonneg_right hk (norm_nonneg f)).trans_eq (mul_comm _ _)

/-- Linear coordinate symbol `ξ ↦ (i ξ_k) • f` in `Γ^1_r(𝕋ⁿ)`. -/
def coordSymbol {n : ℕ} {r : ℝ} (k : Fin n) (f : MetivierSpace n r) : SymbolClass n 1 r :=
  { val := coordSymbolCLM k f
    smooth := (coordSymbolCLM k f).contDiff.contDiffOn
    deriv_bound := fun d => by
      let L := coordSymbolCLM k f
      match d with
      | 0 =>
        refine ⟨‖f‖, norm_nonneg f, fun ξ _ => ?_⟩
        rw [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_sub, Real.rpow_neg (eucBracket_pos ξ).le,
          Real.rpow_one]
        have hL := (L.le_opNorm ξ).trans
          (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _)
            (norm_nonneg ξ))
        have hbr : ‖ξ‖ ≤ eucBracket ξ := by
          unfold eucBracket; exact Real.le_sqrt_of_sq_le (by linarith)
        calc (eucBracket ξ)⁻¹ * ‖L ξ‖
            ≤ (eucBracket ξ)⁻¹ * (‖f‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr (eucBracket_pos ξ).le)
          _ = ‖f‖ * ((eucBracket ξ)⁻¹ * ‖ξ‖) := by ring
          _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left
              (by rw [inv_mul_le_iff₀ (eucBracket_pos ξ), mul_one]; exact hbr) (norm_nonneg f)
          _ = ‖f‖ := mul_one _
      | 1 =>
        refine ⟨‖f‖, norm_nonneg f, fun ξ _ => ?_⟩
        rw [Nat.cast_one, sub_self, Real.rpow_zero, one_mul, norm_iteratedFDeriv_one, L.fderiv]
        exact LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _
      | d + 2 =>
        refine ⟨0, le_rfl, fun ξ _ => ?_⟩
        rw [norm_iteratedFDeriv_clm_eq_zero' L d ξ, mul_zero] }

@[simp]
theorem coordSymbol_val {n : ℕ} {r : ℝ} (k : Fin n) (f : MetivierSpace n r)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (coordSymbol k f).val ξ = (Complex.I * (ξ k : ℂ)) • f := rfl

/-- Scalar `1 × 1` transport matrix symbol `A(x, ξ) = ∑_k i ξ_k v_k(x) ∈ Γ^1_r(𝕋ⁿ; ℂ^{1 × 1})`. -/
def transportSymbol {n : ℕ} {r : ℝ} (v : Fin n → MetivierSpace n r) :
    MatrixSymbol n 1 1 r :=
  fun _ _ => symFinSum (fun k => coordSymbol k (v k))

/-- Exact block identity `paraBlockSmooth (coordSymbol k f) j u = S_{j-2} f · Δ_j (∂_k u)`. -/
theorem paraBlockSmooth_coordSymbol {n : ℕ} {r : ℝ} (k : Fin n) (f : MetivierSpace n r)
    {j : ℤ} (hj : 2 ≤ j) (u : PeriodicDist n) :
    paraBlockSmooth (coordSymbol k f) j u =
      lpLowSmooth (j - 2) f.toDist * lpBlockSmooth j (PeriodicDist.distDeriv (Pi.single k 1) u) :=
  by
  unfold paraBlockSmooth
  simp only [hj, ↓reduceIte]
  ext x
  have heval : ∀ (F : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
      (∑ m ∈ F, g m) x = ∑ m ∈ F, g m x := fun F g => by
    classical
    induction F using Finset.induction with
    | empty => simp
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, SmoothPeriodic.add_apply, ih]
  change (∑ m ∈ freqBox n (lpFreqBound j),
      ((dyadicBump j (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m) •
        (lpLowSmooth (j - 2) ((coordSymbol k f).val ((2 * Real.pi) • freqToEuc m)).toDist *
          SmoothPeriodic.fourierChar m)) x =
    (lpLowSmooth (j - 2) f.toDist * lpBlockSmooth j (PeriodicDist.distDeriv (Pi.single k 1) u)) x
  rw [heval, SmoothPeriodic.mul_apply]
  change ∑ m ∈ freqBox n (lpFreqBound j), _ =
    (lpLowSmooth (j - 2) f.toDist) x *
      (∑ m ∈ freqBox n (lpFreqBound j),
        ((dyadicBump j (freqToEuc m) : ℂ) *
          PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv (Pi.single k 1) u) m) •
          SmoothPeriodic.fourierChar m) x
  rw [heval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfc : PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv (Pi.single k 1) u) m =
      (2 * (Real.pi : ℂ) * Complex.I * (m k : ℂ)) * PeriodicDist.fourierCoeff n u m := by
    rw [PeriodicDist.fourierCoeff_distDeriv]
    congr 1
    unfold fourierDerivSymbol
    rw [Finset.prod_eq_single k
      (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (fun h => (h (Finset.mem_univ k)).elim)]
    simp
  have hval : ((coordSymbol k f).val ((2 * Real.pi) • freqToEuc m)).toDist =
      (Complex.I * ((2 * Real.pi * (m k : ℝ) : ℝ) : ℂ)) • f.toDist := by
    rw [coordSymbol_val]
    change (Complex.I * (((2 * Real.pi) • freqToEuc m) k : ℂ)) • f.toDist = _
    congr 1
  rw [hval, map_smul, hfc]
  simp only [SmoothPeriodic.smul_apply, SmoothPeriodic.mul_apply, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring

/-- Exact paraproduct identity `paraOp hr (coordSymbol k f) u = T_f (∂_k u)`. -/
theorem paraOp_coordSymbol_eq_paraproduct {n : ℕ} {r : ℝ} (hr : 0 < r) (k : Fin n)
    (f : MetivierSpace n r) (u : PeriodicDist n) :
    paraOp hr (coordSymbol k f) u =
      paraproduct f.toDist (PeriodicDist.distDeriv (Pi.single k 1) u) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  change PeriodicDist.fourierCoeff n (paraOp hr (coordSymbol k f) u) ξm =
    PeriodicDist.fourierCoeff n (paraproduct f.toDist (PeriodicDist.distDeriv (Pi.single k 1) u)) ξm
  rw [fourierCoeff_paraOp, fourierCoeff_paraproduct, ← paraproductCoeff_eq_tsum]
  set J : ℤ := max (paraFreqCutoff ξm) (paraproductMaxJ ξm : ℤ)
  have h1 := paraOpCoeff_eq_sum_of_ge (coordSymbol k f) u ξm (J := J) (le_max_left _ _)
  have h2 : paraproductCoeff f.toDist (PeriodicDist.distDeriv (Pi.single k 1) u) ξm =
      ∑ j ∈ Finset.Icc (2 : ℤ) J,
        (paraproductTerm j f.toDist (PeriodicDist.distDeriv (Pi.single k 1) u)).fourierCoeff ξm :=
    by
    rw [paraproductCoeff_eq_tsum]
    refine tsum_eq_sum (s := Finset.Icc (2 : ℤ) J) fun j hj => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hj
    rcases hj with hlt | hgt
    · rw [paraproductTerm_eq_zero_of_le_one (by omega), smoothPeriodic_fourierCoeff_zero]
    · exact fourierCoeff_paraproductTerm_eq_zero_of_gt_maxJ
        (lt_of_le_of_lt (le_max_right _ _) hgt) _ _
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [paraBlockSmooth_coordSymbol k f (Finset.mem_Icc.mp hj).1 u]; rfl

/-- Exact matrix operator identity `T_{transportSymbol v} u = ∑_k T_{v_k} (∂_k u)`. -/
theorem matParaOp_transportSymbol_eq {n : ℕ} {r : ℝ} (hr : 0 < r)
    (v : Fin n → MetivierSpace n r) (u : PeriodicDist n) :
    matParaOp hr (transportSymbol v) (fun _ => u) 0 =
      ∑ k : Fin n, paraproduct (v k).toDist (PeriodicDist.distDeriv (Pi.single k 1) u) := by
  rw [matParaOp_apply,
    Finset.sum_eq_single (0 : Fin 1) (fun j _ hj => (hj (Subsingleton.elim j 0)).elim)
    (fun h => (h (Finset.mem_univ 0)).elim)]
  unfold transportSymbol
  rw [paraOp_symFinSum hr]
  exact Finset.sum_congr rfl fun k _ => paraOp_coordSymbol_eq_paraproduct hr k (v k) u

/-- Real `MetivierSpace` elements evaluate to purely real continuous functions. -/
theorem metivierToContinuous_im_eq_zero {n : ℕ} {r : ℝ} (hr : 0 < r) {f : MetivierSpace n r}
    (hf : IsRealDist f.toDist) (x : Torus n) :
    (metivierToContinuous n hr f x).im = 0 := by
  let fC : C(Torus n, ℂ) := metivierToContinuous n hr f
  have hconj : (⟨fun t => conj (fC t), continuous_star.comp fC.continuous⟩ : C(Torus n, ℂ)) = fC :=
    by
    apply continuousToDist_injective n
    rw [continuousToDist_metivierToContinuous hr f, ← hf,
      ← continuousToDist_metivierToContinuous hr f]
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
      PeriodicDist.fourierCoeff n (distConj (continuousToDist n fC)) m
    rw [fourierCoeff_distConj, fourierCoeff_continuousToDist, fourierCoeff_continuousToDist]
    unfold torusFourierCoeff
    change _ = conj (∫ t : Torus n, UnitAddTorus.mFourier (- -m) t • fC t ∂torusMeasure n)
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ContinuousMap.coe_mk, smul_eq_mul, map_mul, neg_neg]
    congr 1; simp [UnitAddTorus.mFourier, fourier_apply]
  have ht := congrArg (fun g : C(Torus n, ℂ) => (g x).im) hconj
  simp only [ContinuousMap.coe_mk, Complex.conj_im] at ht
  linarith

/-- Skew-Hermitian property of `transportSymbol v` for real velocities `v`. -/
theorem transportSymbol_skew {n : ℕ} {r : ℝ} (hr : 0 < r) {v : Fin n → MetivierSpace n r}
    (hv : ∀ k : Fin n, IsRealDist (v k).toDist) (ξ : EuclideanSpace ℝ (Fin n)) (x : Torus n) :
    (matEvalAt hr (matSymVal (transportSymbol v) ξ) x).conjTranspose =
      -matEvalAt hr (matSymVal (transportSymbol v) ξ) x := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, matEvalAt, matSymVal, transportSymbol]
  have hval : metivierToContinuous n hr ((symFinSum fun k => coordSymbol k (v k)).val ξ) x =
      ∑ k : Fin n, (Complex.I * (ξ k : ℂ)) * metivierToContinuous n hr (v k) x := by
    have heq : (symFinSum fun k => coordSymbol k (v k)).val ξ =
        ∑ k : Fin n, (Complex.I * (ξ k : ℂ)) • v k := by
      apply MetivierSpace.ext
      rw [symFinSum_val_toDist]
      have hsum : ∀ (S : Finset (Fin n)) (g : Fin n → MetivierSpace n r),
          (∑ k ∈ S, g k).toDist = ∑ k ∈ S, (g k).toDist := fun S g => by
        classical
        induction S using Finset.induction with
        | empty => rfl
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg ((g a).toDist + ·) ih
      rw [hsum]
      exact Finset.sum_congr rfl fun k _ => by rw [coordSymbol_val]
    rw [heq, map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  rw [hval, Complex.star_def, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hconj_v : conj (metivierToContinuous n hr (v k) x) = metivierToContinuous n hr (v k) x :=
    Complex.ext (Complex.conj_re _) (by
      rw [Complex.conj_im, metivierToContinuous_im_eq_zero hr (hv k) x, neg_zero])
  rw [hconj_v]; ring

/-- Rough-velocity transport operator `v · ∇u = ∑_k v_k ⋄ ∂_k u` on `𝒟'(𝕋ⁿ)`. -/
def transportOp {n : ℕ} {r : ℝ} (v : Fin n → MetivierSpace n r) (u : PeriodicDist n) :
    PeriodicDist n :=
  ∑ k : Fin n, bonyMul (v k).toDist (PeriodicDist.distDeriv (Pi.single k 1) u)

/-- Remainder `v · ∇u - T_{v · iξ} u = ∑_k (T_{∂_k u} v_k + R(v_k, ∂_k u))`. -/
def transportRem {n : ℕ} {r : ℝ} (v : Fin n → MetivierSpace n r) (u : PeriodicDist n) :
    PeriodicDist n :=
  ∑ k : Fin n, (paraproduct (PeriodicDist.distDeriv (Pi.single k 1) u) (v k).toDist +
    resonantRem (v k).toDist (PeriodicDist.distDeriv (Pi.single k 1) u))

theorem transportOp_eq_paraOp_add_rem {n : ℕ} {r : ℝ} (hr : 0 < r)
    (v : Fin n → MetivierSpace n r) (u : PeriodicDist n) :
    transportOp v u = matParaOp hr (transportSymbol v) (fun _ => u) 0 + transportRem v u := by
  rw [transportOp, matParaOp_transportSymbol_eq hr v u, transportRem, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bonyMul; abel

private theorem besovNorm_distDeriv_one_le {n : ℕ} (k : Fin n) (s : ℝ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (u : PeriodicDist n) :
    besovNorm (s - 1) p q (PeriodicDist.distDeriv (Pi.single k 1) u) ≤
      ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1)) *
        besovNorm s p q u := by
  have habs : LittlewoodPaley.multiIndexAbs (Pi.single k 1 : MultiIndex n) = 1 := by
    unfold LittlewoodPaley.multiIndexAbs
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
      (fun h => (h (Finset.mem_univ k)).elim)]
    simp
  have h := besovNorm_distDeriv_le (Pi.single k 1 : MultiIndex n) s hp hq u
  simpa [habs] using h

/-- Zero-loss `H^s` bound on `transportRem v u` for `r > 1` and `1 - r < s < r`
(valid for ALL `s ∈ (1 - r, r)`, uniting `s < 1` and `s ≥ 1` via
`t₀ = min (s - 1) (-(r - s)/2)`). -/
theorem exists_transportRem_sobolevH_le (n : ℕ) {r s : ℝ} (hr : 1 < r)
    (hs1 : 1 - r < s) (hs2 : s < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Fin n → MetivierSpace n r) (u : SobolevH n s),
      besovNorm s 2 2 (transportRem v u.toDist) ≤
        ENNReal.ofReal (C * (∑ k : Fin n, ‖v k‖)) * besovNorm s 2 2 u.toDist := by
  let t₀ : ℝ := min (s - 1) (-(r - s) / 2)
  have ht0_neg : t₀ < 0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have ht0_le : t₀ ≤ s - 1 := min_le_left _ _
  have hs_lt_rt0 : s < r + t₀ := by
    rcases le_total (s - 1) (-(r - s) / 2) with h | h
    · have : t₀ = s - 1 := min_eq_left h
      linarith
    · have : t₀ = -(r - s) / 2 := min_eq_right h
      linarith
  have hpos_res : 0 < (s - 1) + r := by linarith
  let cPara : ℝ := (ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 (r + t₀) *
    paraproductSeqConst t₀).toReal
  let cRes : ℝ := (ENNReal.ofReal (lpUniformConst n) * remainderSeqConst (s - 1) r 4).toReal
  let cEmb1 : ℝ := (besovScaleConst (r + t₀) s).toReal
  let cEmb2 : ℝ := (besovScaleConst ((s - 1) + r) s).toReal
  let cMonoD : ℝ := if h : t₀ = s - 1 then 1 else (besovScaleConst (s - 1) t₀).toReal
  let Ck : Fin n → ℝ := fun k =>
    (8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1) * metivierToBesovConst n r *
      (cEmb1 * cPara * cMonoD + cEmb2 * cRes)
  set C : ℝ := ∑ k : Fin n, max (Ck k) 0
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hp2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  refine ⟨C, hC0, fun v u => ?_⟩
  have hsum_le : ∀ S : Finset (Fin n),
      besovNorm s 2 2 (∑ k ∈ S,
        (paraproduct (PeriodicDist.distDeriv (Pi.single k 1) u.toDist) (v k).toDist +
          resonantRem (v k).toDist (PeriodicDist.distDeriv (Pi.single k 1) u.toDist))) ≤
        ∑ k ∈ S, besovNorm s 2 2
          (paraproduct (PeriodicDist.distDeriv (Pi.single k 1) u.toDist) (v k).toDist +
            resonantRem (v k).toDist (PeriodicDist.distDeriv (Pi.single k 1) u.toDist)) :=
    fun S => by
    classical
    induction S using Finset.induction with
    | empty => simp [besovNorm_zero]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (besovNorm_add_le s hp2 hp2 _ _).trans (add_le_add le_rfl ih)
  refine (hsum_le Finset.univ).trans ?_
  have hterm : ∀ k : Fin n,
      besovNorm s 2 2
        (paraproduct (PeriodicDist.distDeriv (Pi.single k 1) u.toDist) (v k).toDist +
          resonantRem (v k).toDist (PeriodicDist.distDeriv (Pi.single k 1) u.toDist)) ≤
        ENNReal.ofReal (max (Ck k) 0 * ‖v k‖) * besovNorm s 2 2 u.toDist := fun k => by
    set dk := PeriodicDist.distDeriv (Pi.single k 1) u.toDist
    have hdk : besovNorm (s - 1) 2 2 dk ≤
        ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1)) *
          besovNorm s 2 2 u.toDist := besovNorm_distDeriv_one_le k s hp2 hp2 u.toDist
    have hvk : besovNorm r ∞ ∞ (v k).toDist ≤
        ENNReal.ofReal (metivierToBesovConst n r * ‖v k‖) := by
      have h := besovNorm_le_metivierNorm n r (v k).toDist
      rw [← MetivierSpace.ofReal_norm_eq (v k)] at h
      exact h.trans_eq (ENNReal.ofReal_mul (metivierToBesovConst_pos n r).le).symm
    have hdt0 : besovNorm t₀ 2 2 dk ≤ ENNReal.ofReal cMonoD * besovNorm (s - 1) 2 2 dk := by
      by_cases heq : t₀ = s - 1
      · simp only [cMonoD, dite_eq_left heq, ENNReal.ofReal_one, one_mul, heq]
        exact le_rfl
      · have hlt : t₀ < s - 1 := lt_of_le_of_ne ht0_le heq
        simp only [cMonoD, dite_eq_right heq]
        rw [ENNReal.ofReal_toReal (by unfold besovScaleConst; exact ENNReal.ofReal_ne_top)]
        exact besovNorm_lt_s (n := n) hlt 2 (q₁ := 2) (q₂ := 2) hp2 hp2 dk
    have hp_term : besovNorm s 2 2 (paraproduct dk (v k).toDist) ≤
        ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1) *
          metivierToBesovConst n r * (cEmb1 * cPara * cMonoD) * ‖v k‖) *
          besovNorm s 2 2 u.toDist := by
      have h1 := besovNorm_lt_s (n := n) hs_lt_rt0 2 (q₁ := 2) (q₂ := 2) hp2 hp2
        (paraproduct dk (v k).toDist)
      have hfin : ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 (r + t₀) *
          paraproductSeqConst t₀ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (by unfold besovBandedConst; exact ENNReal.ofReal_ne_top))
          (by unfold paraproductSeqConst; exact ENNReal.ofReal_ne_top)
      have h2' : besovNorm (r + t₀) 2 2 (paraproduct dk (v k).toDist) ≤
          ENNReal.ofReal cPara * besovNorm t₀ 2 2 dk * besovNorm r ∞ ∞ (v k).toDist := by
        rw [show ENNReal.ofReal cPara =
          ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 (r + t₀) *
            paraproductSeqConst t₀ from ENNReal.ofReal_toReal hfin]
        exact besovNorm_paraproduct_neg_le (n := n) (s := r) (t := t₀) ht0_neg
          (p := 2) (p₁ := 2) (p₂ := ∞) (q := 2) (q₁ := 2) (q₂ := ∞)
          hp2 hp2 hp2 le_top hp2 (by simp) (by simp) dk (v k).toDist
      have hfin1 : besovScaleConst (r + t₀) s ≠ ⊤ := by
        unfold besovScaleConst; exact ENNReal.ofReal_ne_top
      refine (h1.trans (mul_le_mul_right h2' _)).trans ?_
      rw [← ENNReal.ofReal_toReal hfin1]
      refine (mul_le_mul_right (mul_le_mul (mul_le_mul_right (hdt0.trans
        (mul_le_mul_right hdk _)) _) hvk zero_le zero_le) _).trans_eq ?_
      have hc0 : 0 ≤ (8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1) :=
        mul_nonneg (by norm_num) (bernsteinDerivConst_nonneg n _)
      have hcm0 : 0 ≤ cMonoD := by
        dsimp only [cMonoD]; split_ifs
        · exact zero_le_one
        · exact ENNReal.toReal_nonneg
      rw [show ENNReal.ofReal cEmb1 * (ENNReal.ofReal cPara *
              (ENNReal.ofReal cMonoD *
                (ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1)) *
                  besovNorm s 2 2 u.toDist)) *
              ENNReal.ofReal (metivierToBesovConst n r * ‖v k‖)) =
          (ENNReal.ofReal cEmb1 * ENNReal.ofReal cPara * ENNReal.ofReal cMonoD *
            ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1)) *
            ENNReal.ofReal (metivierToBesovConst n r * ‖v k‖)) *
            besovNorm s 2 2 u.toDist by ring]
      congr 1
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          hcm0),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hcm0) hc0)]
      congr 1; ring
    have hr_term : besovNorm s 2 2 (resonantRem (v k).toDist dk) ≤
        ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1) *
          metivierToBesovConst n r * (cEmb2 * cRes) * ‖v k‖) *
          besovNorm s 2 2 u.toDist := by
      have h1 := besovNorm_lt_s (n := n) (by linarith : s < (s - 1) + r) 2 (q₁ := 2) (q₂ := 2)
        hp2 hp2 (resonantRem (v k).toDist dk)
      have h2 := besovNorm_resonantRem_le (n := n) (s := s - 1) (t := r) hpos_res
        (p := 2) (p₁ := ∞) (p₂ := 2) (q := 2) (q₁ := ∞) (q₂ := 2)
        hp2 le_top hp2 le_top hp2 hp2 (by simp) (by simp) (v k).toDist dk
      have hfin2 : besovScaleConst ((s - 1) + r) s ≠ ⊤ := by
        unfold besovScaleConst; exact ENNReal.ofReal_ne_top
      have hfinR : ENNReal.ofReal (lpUniformConst n) * remainderSeqConst (s - 1) r 4 ≠ ⊤ := by
        unfold remainderSeqConst besovBandedConst
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      refine (h1.trans (mul_le_mul_right h2 _)).trans ?_
      rw [← ENNReal.ofReal_toReal hfin2, ← ENNReal.ofReal_toReal hfinR]
      refine (mul_le_mul_right (mul_le_mul (mul_le_mul_right hvk _) hdk zero_le zero_le) _).trans_eq
        ?_
      have hc0 : 0 ≤ (8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1) :=
        mul_nonneg (by norm_num) (bernsteinDerivConst_nonneg n _)
      have hm0 : 0 ≤ metivierToBesovConst n r * ‖v k‖ :=
        mul_nonneg (metivierToBesovConst_pos n r).le (norm_nonneg _)
      rw [show ENNReal.ofReal cEmb2 * (ENNReal.ofReal cRes *
              ENNReal.ofReal (metivierToBesovConst n r * ‖v k‖) *
              (ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1)) *
                besovNorm s 2 2 u.toDist)) =
          (ENNReal.ofReal cEmb2 * ENNReal.ofReal cRes *
            ENNReal.ofReal (metivierToBesovConst n r * ‖v k‖) *
            ENNReal.ofReal ((8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1))) *
            besovNorm s 2 2 u.toDist by ring]
      congr 1
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          hm0)]
      congr 1; ring
    refine (besovNorm_add_le s hp2 hp2 _ _).trans ((add_le_add hp_term hr_term).trans ?_)
    have hnn1 : 0 ≤ (8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1) *
        metivierToBesovConst n r * (cEmb1 * cPara * cMonoD) * ‖v k‖ := by
      have := bernsteinDerivConst_nonneg n (Pi.single k 1 : MultiIndex n)
      have := (metivierToBesovConst_pos n r).le
      have : 0 ≤ cMonoD := by
        dsimp only [cMonoD]; split_ifs
        · exact zero_le_one
        · exact ENNReal.toReal_nonneg
      positivity
    have hnn2 : 0 ≤ (8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1) *
        metivierToBesovConst n r * (cEmb2 * cRes) * ‖v k‖ := by
      have := bernsteinDerivConst_nonneg n (Pi.single k 1 : MultiIndex n)
      have := (metivierToBesovConst_pos n r).le
      positivity
    rw [← add_mul, ← ENNReal.ofReal_add hnn1 hnn2]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have heq : (8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1) * metivierToBesovConst n r *
          (cEmb1 * cPara * cMonoD) * ‖v k‖ +
        (8 / 3 : ℝ) * bernsteinDerivConst n (Pi.single k 1) * metivierToBesovConst n r *
          (cEmb2 * cRes) * ‖v k‖ = Ck k * ‖v k‖ := by dsimp only [Ck]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (le_max_right _ _) (norm_nonneg _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => le_max_right (Ck j) 0) (Finset.mem_univ k))
      (norm_nonneg _)

/-- Bounded transport remainder CLM `H^s(𝕋ⁿ) →L[ℂ] H^s(𝕋ⁿ)` for `r > 1, 1 - r < s < r`. -/
def transportRemCLM {n : ℕ} {r s : ℝ} (hr : 1 < r) (hs1 : 1 - r < s) (hs2 : s < r)
    (v : Fin n → MetivierSpace n r) :
    VecSobolevHL2 n 1 s →L[ℂ] VecSobolevHL2 n 1 s :=
  let e := besovTwoTwoEquivSobolevH n s
  let C_rem := (exists_transportRem_sobolevH_le n hr hs1 hs2).choose
  let hC_rem := (exists_transportRem_sobolevH_le n hr hs1 hs2).choose_spec
  let K := ‖e.toContinuousLinearMap‖ * (C_rem * ∑ k : Fin n, ‖v k‖) * ‖e.symm.toContinuousLinearMap‖
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 fun _ =>
        e ⟨transportRem v (u 0).toDist, by
          have hb := hC_rem.2 v (u 0)
          exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (e.symm (u 0)).mem)⟩
      map_add' := fun u₁ u₂ => PiLp.ext fun i => SobolevH.ext (by
        rw [Subsingleton.elim i 0]
        change transportRem v ((u₁ 0).toDist + (u₂ 0).toDist) =
          transportRem v (u₁ 0).toDist + transportRem v (u₂ 0).toDist
        unfold transportRem
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : ResonantSummable (v k).toDist
            (PeriodicDist.distDeriv (Pi.single k 1) (u₁ 0).toDist) :=
          resonantSummable_of_pos (s := s - 1) (t := r) (by linarith : 0 < (s - 1) + r)
            (p := 2) (p₁ := ∞) (p₂ := 2) (q₁ := ∞) (q₂ := 2)
            (by norm_num) le_top (by norm_num) (by simp)
            ((besovNorm_le_metivierNorm n r (v k).toDist).trans_lt
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (v k).mem))
            ((besovNorm_distDeriv_one_le k s (by norm_num) (by norm_num) (u₁ 0).toDist).trans_lt
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (e.symm (u₁ 0)).mem))
        have h2 : ResonantSummable (v k).toDist
            (PeriodicDist.distDeriv (Pi.single k 1) (u₂ 0).toDist) :=
          resonantSummable_of_pos (s := s - 1) (t := r) (by linarith : 0 < (s - 1) + r)
            (p := 2) (p₁ := ∞) (p₂ := 2) (q₁ := ∞) (q₂ := 2)
            (by norm_num) le_top (by norm_num) (by simp)
            ((besovNorm_le_metivierNorm n r (v k).toDist).trans_lt
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (v k).mem))
            ((besovNorm_distDeriv_one_le k s (by norm_num) (by norm_num) (u₂ 0).toDist).trans_lt
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (e.symm (u₂ 0)).mem))
        rw [map_add, map_add, LinearMap.add_apply, resonantRem_add_right h1 h2]; abel)
      map_smul' := fun c u => PiLp.ext fun i => SobolevH.ext (by
        rw [Subsingleton.elim i 0]
        change transportRem v (c • (u 0).toDist) = c • transportRem v (u 0).toDist
        unfold transportRem
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : ResonantSummable (v k).toDist
            (PeriodicDist.distDeriv (Pi.single k 1) (u 0).toDist) :=
          resonantSummable_of_pos (s := s - 1) (t := r) (by linarith : 0 < (s - 1) + r)
            (p := 2) (p₁ := ∞) (p₂ := 2) (q₁ := ∞) (q₂ := 2)
            (by norm_num) le_top (by norm_num) (by simp)
            ((besovNorm_le_metivierNorm n r (v k).toDist).trans_lt
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (v k).mem))
            ((besovNorm_distDeriv_one_le k s (by norm_num) (by norm_num) (u 0).toDist).trans_lt
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (e.symm (u 0)).mem))
        rw [map_smul, map_smul, LinearMap.smul_apply, resonantRem_smul_right c h1, smul_add]) }
    K fun u => by
      have hnorm_l2 : ∀ w : VecSobolevHL2 n 1 s, ‖w‖ = ‖w 0‖ := fun w => by
        rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm_l2, hnorm_l2]
      have hb := hC_rem.2 v (u 0)
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (e.symm (u 0)).mem.ne) hb
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC_rem.1
        (Finset.sum_nonneg fun _ _ => norm_nonneg _))] at htr
      calc ‖e ⟨transportRem v (u 0).toDist, _⟩‖
          ≤ ‖e.toContinuousLinearMap‖ * ‖(⟨transportRem v (u 0).toDist, _⟩ : BesovSpace n s 2 2)‖ :=
            e.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖e.toContinuousLinearMap‖ *
              ((C_rem * ∑ k : Fin n, ‖v k‖) * ‖e.symm (u 0)‖) :=
            mul_le_mul_of_nonneg_left htr (norm_nonneg _)
        _ ≤ ‖e.toContinuousLinearMap‖ *
              ((C_rem * ∑ k : Fin n, ‖v k‖) * (‖e.symm.toContinuousLinearMap‖ * ‖u 0‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_opNorm _)
                (mul_nonneg hC_rem.1 (Finset.sum_nonneg fun _ _ => norm_nonneg _)))
              (norm_nonneg _)
        _ = K * ‖u 0‖ := by ring

/-- Full rough-velocity transport operator `v · ∇ : H^{max s (s+1)} →L[ℂ] H^s`. -/
def transportOpSobolevCLM {n : ℕ} {r s : ℝ} (hr : 1 < r) (hs1 : 1 - r < s) (hs2 : s < r)
    (v : Fin n → MetivierSpace n r) :
    VecSobolevHL2 n 1 (max s (s + 1)) →L[ℂ] VecSobolevHL2 n 1 s :=
  (vecSobolevHL2Embed (by linarith [le_max_right s (s + 1)] : s ≤ max s (s + 1) - 1)).comp
    (matParaOpSobolevCLM (by linarith : 0 < r) (max s (s + 1)) (transportSymbol v)) +
  (transportRemCLM hr hs1 hs2 v).comp (vecSobolevHL2Embed (le_max_left s (s + 1)))

theorem transportOpSobolevCLM_toDist {n : ℕ} {r s : ℝ} (hr : 1 < r) (hs1 : 1 - r < s) (hs2 : s < r)
    (v : Fin n → MetivierSpace n r) (u : VecSobolevHL2 n 1 (max s (s + 1))) :
    (transportOpSobolevCLM hr hs1 hs2 v u 0).toDist = transportOp v (u 0).toDist := by
  change (matParaOp (by linarith : 0 < r) (transportSymbol v) (fun j => (u j).toDist) 0) +
    transportRem v (u 0).toDist = _
  rw [show (fun j => (u j).toDist) = fun _ => (u 0).toDist from
    funext fun j => congrArg (fun i => (u i).toDist) (Subsingleton.elim j 0)]
  exact (transportOp_eq_paraOp_add_rem (by linarith : 0 < r) v (u 0).toDist).symm

/-- **Zero-loss rough-velocity transport energy estimate**: for `r > 1`, `1 - r < s < r`, and
real `v : Fin n → MetivierSpace n r`,
`|Re ⟨u, (v · ∇) u⟩_{H^s}| ≤ C ‖u‖_{H^s}²`. -/
theorem transportOp_energy_le {n : ℕ} {r s : ℝ} (hr : 1 < r) (hs1 : 1 - r < s) (hs2 : s < r)
    {v : Fin n → MetivierSpace n r} (hv : ∀ k : Fin n, IsRealDist (v k).toDist) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VecSobolevHL2 n 1 (max s (s + 1)),
      |(inner ℂ (vecSobolevHL2Embed (le_max_left s (s + 1)) u)
        (transportOpSobolevCLM hr hs1 hs2 v u)).re| ≤
        C * ‖vecSobolevHL2Embed (le_max_left s (s + 1)) u‖ ^ 2 := by
  obtain ⟨Cp, hCp0, hCp⟩ := paradiff_skew_adjoint_energy_le hr.le
    (A := transportSymbol v) (R₀ := 0)
    (fun ξ _ x => transportSymbol_skew (by linarith : 0 < r) hv ξ x) s
  let R := transportRemCLM hr hs1 hs2 v
  refine ⟨Cp + ‖R‖, add_nonneg hCp0 (norm_nonneg R), fun u => ?_⟩
  unfold transportOpSobolevCLM
  rw [add_apply, inner_add_right, Complex.add_re]
  refine (abs_add_le _ _).trans ?_
  have h1 := hCp u
  have h2 : |(inner ℂ (vecSobolevHL2Embed (le_max_left s (s + 1)) u)
      (R (vecSobolevHL2Embed (le_max_left s (s + 1)) u))).re| ≤
      ‖R‖ * ‖vecSobolevHL2Embed (le_max_left s (s + 1)) u‖ ^ 2 := by
    calc _ ≤ ‖inner ℂ (vecSobolevHL2Embed (le_max_left s (s + 1)) u)
              (R (vecSobolevHL2Embed (le_max_left s (s + 1)) u))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖vecSobolevHL2Embed (le_max_left s (s + 1)) u‖ *
            ‖R (vecSobolevHL2Embed (le_max_left s (s + 1)) u)‖ := norm_inner_le_norm _ _
      _ ≤ ‖vecSobolevHL2Embed (le_max_left s (s + 1)) u‖ *
            (‖R‖ * ‖vecSobolevHL2Embed (le_max_left s (s + 1)) u‖) := by
          gcongr; exact R.le_opNorm _
      _ = ‖R‖ * ‖vecSobolevHL2Embed (le_max_left s (s + 1)) u‖ ^ 2 := by ring
  dsimp only [ContinuousLinearMap.comp_apply] at h1 ⊢
  linarith

/-- **Grönwall energy estimate for rough-velocity transport**: if `∂_t u + (v · ∇) u = f` on
`[0, T]` with `‖f t‖_{H^s} ≤ M_f`, then `‖u t‖_{H^s}² ≤ gronwallBound ‖u 0‖² (2C + 1) M_f² t`. -/
theorem transportOp_gronwall_le {n : ℕ} {r s T C Mf : ℝ} (hr : 1 < r)
    (hs1 : 1 - r < s) (hs2 : s < r) {v : Fin n → MetivierSpace n r}
    (hC : ∀ w : VecSobolevHL2 n 1 (max s (s + 1)),
      |(inner ℂ (vecSobolevHL2Embed (le_max_left s (s + 1)) w)
        (transportOpSobolevCLM hr hs1 hs2 v w)).re| ≤
        C * ‖vecSobolevHL2Embed (le_max_left s (s + 1)) w‖ ^ 2)
    {u : ℝ → VecSobolevHL2 n 1 (max s (s + 1))} {f : ℝ → VecSobolevHL2 n 1 s}
    (hcont : ContinuousOn (fun t => vecSobolevHL2Embed (le_max_left s (s + 1)) (u t)) (Icc 0 T))
    (hderiv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun τ => vecSobolevHL2Embed (le_max_left s (s + 1)) (u τ))
        (f t - transportOpSobolevCLM hr hs1 hs2 v (u t)) (Ici t) t)
    (hf_bd : ∀ t ∈ Ico 0 T, ‖f t‖ ≤ Mf) :
    ∀ t ∈ Icc 0 T, ‖vecSobolevHL2Embed (le_max_left s (s + 1)) (u t)‖ ^ 2 ≤
      gronwallBound (‖vecSobolevHL2Embed (le_max_left s (s + 1)) (u 0)‖ ^ 2)
        (2 * C + 1) (Mf ^ 2) t := by
  let g : ℝ → VecSobolevHL2 n 1 s := fun t => vecSobolevHL2Embed (le_max_left s (s + 1)) (u t)
  let E : ℝ → ℝ := fun t => ‖g t‖ ^ 2
  let E' : ℝ → ℝ := fun t => 2 * (inner ℂ (g t) (f t - transportOpSobolevCLM hr hs1 hs2 v (u t))).re
  have hE_cont : ContinuousOn E (Icc 0 T) := (hcont.norm).pow 2
  have hE_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt E (E' t) (Ici t) t := fun t ht => by
    have hd := (hderiv t ht).inner ℂ (hderiv t ht)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hd
    have hre1 : HasDerivWithinAt E
        (Complex.reCLM
          (inner ℂ (g t) (f t - transportOpSobolevCLM hr hs1 hs2 v (u t)) +
            inner ℂ (f t - transportOpSobolevCLM hr hs1 hs2 v (u t)) (g t))) (Ici t) t :=
      hre.congr_of_eventuallyEq (Eventually.of_forall fun τ => by
        change ‖g τ‖ ^ 2 = RCLike.re (inner ℂ (g τ) (g τ))
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) (g τ)).symm)
        (by
          change ‖g t‖ ^ 2 = RCLike.re (inner ℂ (g t) (g t))
          exact (inner_self_eq_norm_sq (𝕜 := ℂ) (g t)).symm)
    refine hre1.congr_deriv ?_
    change (inner ℂ (g t) (f t - transportOpSobolevCLM hr hs1 hs2 v (u t)) +
      inner ℂ (f t - transportOpSobolevCLM hr hs1 hs2 v (u t)) (g t)).re = E' t
    have hsym : (inner ℂ (f t - transportOpSobolevCLM hr hs1 hs2 v (u t)) (g t)).re =
        (inner ℂ (g t) (f t - transportOpSobolevCLM hr hs1 hs2 v (u t))).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [Complex.add_re, hsym]; dsimp only [E']; ring
  have hbd : ∀ t ∈ Ico 0 T, E' t ≤ (2 * C + 1) * E t + Mf ^ 2 := fun t ht => by
    dsimp only [E', E]
    rw [inner_sub_right, Complex.sub_re]
    have h1 : 2 * (inner ℂ (g t) (f t)).re ≤ ‖g t‖ ^ 2 + Mf ^ 2 := by
      have hcs : (inner ℂ (g t) (f t)).re ≤ ‖g t‖ * ‖f t‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hfm : ‖f t‖ ≤ Mf := hf_bd t ht
      nlinarith [sq_nonneg (‖g t‖ - ‖f t‖), norm_nonneg (g t), norm_nonneg (f t)]
    have h2 : -(inner ℂ (g t) (transportOpSobolevCLM hr hs1 hs2 v (u t))).re ≤
        C * ‖g t‖ ^ 2 := (neg_le_abs _).trans (hC (u t))
    linarith
  intro t ht
  have hgr := le_gronwallBound_of_liminf_deriv_right_le hE_cont
    (fun x hx r hr => (hE_deriv x hx).liminf_right_slope_le hr) le_rfl hbd t ht
  simpa using hgr

/-- **Uniqueness for rough-velocity transport**: `∂_t u + (v · ∇) u = 0`, `u(0) = 0` ⇒ `u ≡ 0`. -/
theorem transportOp_unique {n : ℕ} {r s T : ℝ} (hr : 1 < r) (hs1 : 1 - r < s) (hs2 : s < r)
    {v : Fin n → MetivierSpace n r} (hv : ∀ k : Fin n, IsRealDist (v k).toDist)
    {u : ℝ → VecSobolevHL2 n 1 (max s (s + 1))}
    (hcont : ContinuousOn (fun t => vecSobolevHL2Embed (le_max_left s (s + 1)) (u t)) (Icc 0 T))
    (hderiv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun τ => vecSobolevHL2Embed (le_max_left s (s + 1)) (u τ))
        (-transportOpSobolevCLM hr hs1 hs2 v (u t)) (Ici t) t)
    (h0 : vecSobolevHL2Embed (le_max_left s (s + 1)) (u 0) = 0) :
    ∀ t ∈ Icc 0 T, vecSobolevHL2Embed (le_max_left s (s + 1)) (u t) = 0 := by
  obtain ⟨C, _, hC⟩ := transportOp_energy_le hr hs1 hs2 hv
  intro t ht
  have hgr := transportOp_gronwall_le hr hs1 hs2 hC (f := 0) (Mf := 0) hcont
    (fun τ hτ => by simpa using hderiv τ hτ) (fun _ _ => by simp) t ht
  rw [h0, norm_zero, zero_pow two_ne_zero, gronwallBound_ε0_δ0] at hgr
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hgr (sq_nonneg _)))

end RoughTransport

/-! ### 2. Real Besov Banach spaces and real heat / Duhamel operators -/

section RealBesov

/-- Closed `ℝ`-submodule of real-valued periodic distributions in `BesovSpace n s p q`. -/
def realBesovSubmodule (n : ℕ) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Submodule ℝ (BesovSpace n s p q) where
  carrier := { u | IsRealDist u.toDist }
  zero_mem' := by
    unfold IsRealDist
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (distConj 0) m = PeriodicDist.fourierCoeff n 0 m
    rw [fourierCoeff_distConj]; simp
  add_mem' := fun {u v} hu hv => by
    unfold IsRealDist at hu hv ⊢
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (distConj (u.toDist + v.toDist)) m =
      PeriodicDist.fourierCoeff n (u.toDist + v.toDist) m
    rw [fourierCoeff_distConj, map_add, TempSeq.add_apply, TempSeq.add_apply, star_add]
    have h1 := congrArg (fun d => PeriodicDist.fourierCoeff n d m) hu
    have h2 := congrArg (fun d => PeriodicDist.fourierCoeff n d m) hv
    rw [fourierCoeff_distConj] at h1 h2
    rw [h1, h2]
  smul_mem' := fun c {u} hu => by
    unfold IsRealDist at hu ⊢
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (distConj ((c : ℂ) • u.toDist)) m =
      PeriodicDist.fourierCoeff n ((c : ℂ) • u.toDist) m
    rw [fourierCoeff_distConj, map_smul, TempSeq.smul_apply, TempSeq.smul_apply,
      star_mul', mul_comm, Complex.star_def, Complex.conj_ofReal]
    have h1 := congrArg (fun d => PeriodicDist.fourierCoeff n d m) hu
    rw [fourierCoeff_distConj, Complex.star_def] at h1
    rw [mul_comm]; exact congrArg ((c : ℂ) * ·) h1

/-- Real-valued Besov Banach space `{ u ∈ B^s_{p,q}(𝕋ⁿ) | ū = u }`. -/
abbrev RealBesovSpace (n : ℕ) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :=
  realBesovSubmodule n s p q

theorem isClosed_realBesovSubmodule (n : ℕ) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsClosed (realBesovSubmodule n s p q : Set (BesovSpace n s p q)) := by
  have heq : (realBesovSubmodule n s p q : Set (BesovSpace n s p q)) =
      ⋂ m : Freq n,
        { u | star (fourierCoeffBesovCLM s p q (-m) u) = fourierCoeffBesovCLM s p q m u } := by
    ext u
    simp only [SetLike.mem_coe, realBesovSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_iInter, Set.mem_ofPred_eq, fourierCoeffBesovCLM_apply]
    constructor
    · intro hu m
      have := congrArg (fun d => PeriodicDist.fourierCoeff n d m) hu
      rwa [fourierCoeff_distConj] at this
    · intro h
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (distConj u.toDist) m =
        PeriodicDist.fourierCoeff n u.toDist m
      rw [fourierCoeff_distConj]; exact h m
  rw [heq]
  exact isClosed_iInter fun m => isClosed_eq
    (continuous_star.comp (fourierCoeffBesovCLM s p q (-m)).continuous)
    (fourierCoeffBesovCLM s p q m).continuous

instance instCompleteSpaceRealBesovSpace (n : ℕ) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] : CompleteSpace (RealBesovSpace n s p q) :=
  (isClosed_realBesovSubmodule n s p q).completeSpace_coe

/-- Real heat semigroup contraction on `RealBesovSpace n s p q` (`t ≥ 0`). -/
def heatOpRealSelfCLM {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    RealBesovSpace n s p q →L[ℝ] RealBesovSpace n s p q :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨heatOpBesovSelfCLM t ht s p q u.1, isRealDist_heatOp t ht u.2⟩
      map_add' := fun u v => Subtype.ext (map_add _ u.1 v.1)
      map_smul' := fun c u => Subtype.ext (by
        change heatOpBesovSelfCLM t ht s p q ((c : ℂ) • u.1) = (c : ℂ) • _
        exact map_smul _ (c : ℂ) u.1) }
    1 fun u => by
      change ‖heatOpBesovSelfCLM t ht s p q u.1‖ ≤ 1 * ‖u.1‖
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_heatOpBesovSelfCLM_le t ht s p q) (norm_nonneg _))

theorem norm_heatOpRealSelfCLM_le {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ‖heatOpRealSelfCLM (n := n) t ht s p q‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Real smoothing heat semigroup CLM `B^s_{p,q}(𝕋ⁿ; ℝ) →L[ℝ] B^{s+σ}_{p,q}(𝕋ⁿ; ℝ)`. -/
def heatOpRealCLM {n : ℕ} (t : ℝ) (ht : 0 < t) (s : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    RealBesovSpace n s p q →L[ℝ] RealBesovSpace n (s + σ) p q :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨heatOpBesovCLM t ht s hσ p q u.1, isRealDist_heatOp t ht.le u.2⟩
      map_add' := fun u v => Subtype.ext (map_add _ u.1 v.1)
      map_smul' := fun c u => Subtype.ext (by
        change heatOpBesovCLM t ht s hσ p q ((c : ℂ) • u.1) = (c : ℂ) • _
        exact map_smul _ (c : ℂ) u.1) }
    (heatSmoothingConst n σ hσ * (1 + t ^ (-σ / 2))) fun u => by
      change ‖heatOpBesovCLM t ht s hσ p q u.1‖ ≤ _ * ‖u.1‖
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_heatOpBesovCLM_le t ht s hσ p q) (norm_nonneg _))

theorem tendsto_heatOpRealSelfCLM_zero {n : ℕ} (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqt : q ≠ ⊤) (u : RealBesovSpace n s p q) :
    Tendsto (fun t : ℝ => if ht : 0 ≤ t then heatOpRealSelfCLM t ht s p q u else u)
      (𝓝[≥] 0) (𝓝 u) := by
  rw [tendsto_subtype_rng]
  exact (tendsto_heatOpBesovSelfCLM_zero s p q hqt u.1).congr fun t => by
    split_ifs <;> rfl

/-- Real Duhamel integral `∫_0^t e^{(t - τ) Δ} g(τ) dτ` in `RealBesovSpace n (s + γ) p q`. -/
def duhamelIntegralReal {n : ℕ} {t s γ : ℝ} (ht : 0 ≤ t) (hγ0 : 0 ≤ γ) (hγ2 : γ < 2)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (g : ℝ → RealBesovSpace n s p q)
    (hg_cont : ContinuousOn g (Icc 0 t)) : RealBesovSpace n (s + γ) p q :=
  have hcomp : ContinuousOn (fun τ => (g τ).1) (Icc 0 t) :=
    continuous_subtype_val.comp_continuousOn hg_cont
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc 0 t, ‖(g τ).1‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcomp.norm).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun τ hτ => (hM ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)⟩
  ⟨duhamelIntegral t s γ hγ0 p q (fun τ => (g τ).1),
    isRealDist_duhamelIntegral ht hγ0 hγ2 p q hM.choose_spec.1 hcomp hM.choose_spec.2
      (fun τ _ => (g τ).2)⟩

/-- Real self-space Duhamel integral `∫_0^t e^{(t - τ) Δ} g(τ) dτ` in `RealBesovSpace n s p q`. -/
def duhamelSelfIntegralReal {n : ℕ} {t s : ℝ} (ht : 0 ≤ t) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (g : ℝ → RealBesovSpace n s p q)
    (hg_cont : ContinuousOn g (Icc 0 t)) : RealBesovSpace n s p q :=
  have hcomp : ContinuousOn (fun τ => (g τ).1) (Icc 0 t) :=
    continuous_subtype_val.comp_continuousOn hg_cont
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc 0 t, ‖(g τ).1‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcomp.norm).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun τ hτ => (hM ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)⟩
  ⟨duhamelSelfIntegral t s p q (fun τ => (g τ).1), by
    change IsRealDist (duhamelSelfIntegral t s p q (fun τ => (g τ).1)).toDist
    rw [← duhamelIntegral_zero_eq_self ht p q hM.choose_spec.1 hcomp hM.choose_spec.2]
    exact isRealDist_duhamelIntegral ht le_rfl (by norm_num) p q hM.choose_spec.1 hcomp
      hM.choose_spec.2 (fun τ _ => (g τ).2)⟩

/-- Real embedding `B^s_{p,q}(𝕋ⁿ; ℝ) →L[ℝ] C(𝕋ⁿ, ℝ)` for `s > n / p`. -/
def realBesovToCont {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hgt : (n : ℝ) * p⁻¹.toReal < s) :
    RealBesovSpace n s p q →L[ℝ] C(Torus n, ℝ) :=
  let emb := besovAlgToContinuous s p q (Or.inl hgt)
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun x => (emb u.1 x).re, Complex.continuous_re.comp (emb u.1).continuous⟩
      map_add' := fun u v => by ext x; simp [map_add]
      map_smul' := fun c u => by
        ext x; change (emb ((c : ℂ) • u.1) x).re = c * (emb u.1 x).re
        rw [map_smul]; simp }
    ‖emb‖ fun u => by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg emb) (norm_nonneg u))]
      intro x
      exact (Complex.abs_re_le_norm _).trans
        ((ContinuousMap.norm_coe_le_norm _ x).trans (emb.le_opNorm u.1))

theorem realBesovToCont_ofReal_eq {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hgt : (n : ℝ) * p⁻¹.toReal < s) (u : RealBesovSpace n s p q) :
    (⟨fun x => (realBesovToCont s p q hgt u x : ℂ),
        Complex.continuous_ofReal.comp (realBesovToCont s p q hgt u).continuous⟩ : C(Torus n, ℂ)) =
      besovAlgToContinuous s p q (Or.inl hgt) u.1 := by
  let fC := besovAlgToContinuous s p q (Or.inl hgt) u.1
  have hconj : (⟨fun t => conj (fC t), continuous_star.comp fC.continuous⟩ : C(Torus n, ℂ)) = fC :=
    by
    apply continuousToDist_injective n
    have hu2 : distConj u.1.toDist = u.1.toDist := u.2
    rw [continuousToDist_besovAlgToContinuous, ← hu2,
      ← continuousToDist_besovAlgToContinuous (Or.inl hgt) u.1]
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
      PeriodicDist.fourierCoeff n (distConj (continuousToDist n fC)) m
    rw [fourierCoeff_distConj, fourierCoeff_continuousToDist, fourierCoeff_continuousToDist]
    unfold torusFourierCoeff
    change _ = conj (∫ t : Torus n, UnitAddTorus.mFourier (- -m) t • fC t ∂torusMeasure n)
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ContinuousMap.coe_mk, smul_eq_mul, map_mul, neg_neg]
    congr 1; simp [UnitAddTorus.mFourier, fourier_apply]
  ext x
  have hx := congrArg (fun g : C(Torus n, ℂ) => (g x).im) hconj
  simp only [ContinuousMap.coe_mk, Complex.conj_im] at hx
  exact Complex.ext rfl (by simp; linarith)

/-- Real `L^∞(𝕋ⁿ, ℝ)` representative of `u ∈ RealBesovSpace n s p q` (`s > n / p`). -/
def realBesovToLp {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hgt : (n : ℝ) * p⁻¹.toReal < s) (u : RealBesovSpace n s p q) : Lp ℝ ∞ (torusMeasure n) :=
  continuousRealToLp (realBesovToCont s p q hgt u)

theorem realLpToDist_realBesovToLp {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hgt : (n : ℝ) * p⁻¹.toReal < s) (u : RealBesovSpace n s p q) :
    realLpToDist (realBesovToLp s p q hgt u) = u.1.toDist := by
  unfold realBesovToLp
  rw [realLpToDist_continuousRealToLp, realBesovToCont_ofReal_eq,
    continuousToDist_besovAlgToContinuous]

theorem norm_realBesovToLp_le {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hgt : (n : ℝ) * p⁻¹.toReal < s) (u : RealBesovSpace n s p q) :
    ‖realBesovToLp s p q hgt u‖ ≤ ‖realBesovToCont s p q hgt u‖ := by
  rw [Lp.norm_def]
  have hle : eLpNorm (realBesovToLp s p q hgt u : Torus n → ℝ) ∞ (torusMeasure n) ≤
      ENNReal.ofReal ‖realBesovToCont s p q hgt u‖ := by
    rw [realBesovToLp, continuousRealToLp, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    simpa [measure_univ, Real.eNorm_of_nonneg (norm_nonneg _)] using
      eLpNorm_le_of_ae_bound (p := ∞) (μ := torusMeasure n)
        (realBesovToCont s p q hgt u).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm _ x)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at htr

/-! ### 3. Moser composition and local Lipschitz bounds on `RealBesovSpace` -/

/-- Single-variable wrapper `y ↦ F (y 0)` for `moser_composition_le` at `d = 1`. -/
def comp1 (F : ℝ → ℝ) : (Fin 1 → ℝ) → ℝ := fun y => F (y 0)

private def hadamardRem (F : ℝ → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun y => ∫ θ in Set.Ioc (0 : ℝ) 1, (deriv F (y 1 + θ * (y 0 - y 1)) - deriv F 0)

private theorem contDiff_deriv_of_infty {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv F) :=
  contDiff_infty.mpr fun m =>
    (hF.of_le (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'

private theorem contDiff_hadamardRem {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (hadamardRem F) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv F) := contDiff_deriv_of_infty hF
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => p.1 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).comp contDiff_fst
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => p.1 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).comp contDiff_fst
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun (y : Fin 2 → ℝ) (θ : ℝ) =>
      deriv F (y 1 + θ * (y 0 - y 1)) - deriv F 0) :=
    (hd.comp (h1.add (contDiff_snd.mul (h0.sub h1)))).sub contDiff_const
  exact contDiff_infty_integral_Ioc hsub

private theorem hadamardRem_zero {F : ℝ → ℝ} : hadamardRem F 0 = 0 := by
  simp [hadamardRem]

private theorem hadamard_identity {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (a b : ℝ) :
    F a - F b = (a - b) * (deriv F 0 + hadamardRem F ![a, b]) := by
  have hd_cont : Continuous (deriv F) := (contDiff_deriv_of_infty hF).continuous
  have hftc : (∫ θ in (0 : ℝ)..1, deriv F (b + θ * (a - b)) * (a - b)) = F a - F b := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => F (b + τ * (a - b))) (deriv F (b + θ * (a - b)) * (a - b)) θ :=
      fun θ _ => by
        have hlin : HasDerivAt (fun τ : ℝ => b + τ * (a - b)) (a - b) θ := by
          simpa using ((hasDerivAt_id θ).mul_const (a - b)).const_add b
        exact ((hF.differentiable (by simp)).differentiableAt.hasDerivAt).comp θ hlin
    have hcont : Continuous fun θ : ℝ => deriv F (b + θ * (a - b)) * (a - b) :=
      (hd_cont.comp (by fun_prop)).mul continuous_const
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable 0 1)
  rw [← hftc, mul_comm (a - b)]
  have h1 : (∫ θ in Set.Ioc (0 : ℝ) 1, (deriv F (b + θ * (a - b)) - deriv F 0)) +
      deriv F 0 = ∫ θ in (0 : ℝ)..1, deriv F (b + θ * (a - b)) := by
    have hcont_d : Continuous fun θ : ℝ => deriv F (b + θ * (a - b)) :=
      hd_cont.comp (continuous_const.add (continuous_id.mul continuous_const))
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (hcont_d.intervalIntegrable 0 1) intervalIntegrable_const]
    simp
  rw [hadamardRem]
  change _ = (deriv F 0 + ∫ θ in Set.Ioc (0 : ℝ) 1,
    (deriv F (b + θ * (a - b)) - deriv F 0)) * (a - b)
  rw [add_comm, h1, ← intervalIntegral.integral_mul_const]

/-- Smooth Nemytskii composition `u ↦ F(u)` on `RealBesovSpace n s p q` (`0 < s, n / p < s`). -/
def realBesovComp {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hgt : (n : ℝ) * p⁻¹.toReal < s) {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0)
    (u : RealBesovSpace n s p q) : RealBesovSpace n s p q :=
  let F1 : (Fin 1 → ℝ) → ℝ := comp1 F
  have hF1 : ContDiff ℝ (⊤ : ℕ∞) F1 := hF.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)
  have hF10 : F1 0 = 0 := hF0
  let uVec : Fin 1 → Lp ℝ ∞ (torusMeasure n) := fun _ => realBesovToLp s p q hgt u
  let d : PeriodicDist n := compDist F1 hF1.continuous uVec
  have hmem : MemBesov s p q d := by
    obtain ⟨C, _, _, hC⟩ := moser_composition_le (n := n) hF1 hF10 hs
    have hbd := hC (p := p) (q := q) uVec
    simp only [Fin.sum_univ_one, uVec, realLpToDist_realBesovToLp] at hbd
    exact hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.1.mem)
  have hreal : IsRealDist d := by
    unfold IsRealDist
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (distConj d) m = PeriodicDist.fourierCoeff n d m
    rw [fourierCoeff_distConj]
    change conj (PeriodicDist.fourierCoeff n (lpToDist n ∞ (compLp F1 hF1.continuous uVec)) (-m)) =
      PeriodicDist.fourierCoeff n (lpToDist n ∞ (compLp F1 hF1.continuous uVec)) m
    rw [fourierCoeff_lpToDist, fourierCoeff_lpToDist, torusFourierCoeff, torusFourierCoeff]
    have hcongr : ∀ k : Freq n,
        ∫ t : Torus n,
          UnitAddTorus.mFourier (-k) t • (compLp F1 hF1.continuous uVec : Torus n → ℂ) t
          ∂torusMeasure n =
        ∫ t : Torus n, UnitAddTorus.mFourier (-k) t * compFun F1 uVec t ∂torusMeasure n :=
      fun k => integral_congr_ae (by
        filter_upwards [MemLp.coeFn_toLp (memLp_compFun hF1.continuous uVec)] with t ht
        rw [compLp, ht, smul_eq_mul])
    rw [hcongr (-m), hcongr m, neg_neg, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [compFun, map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg]
  ⟨⟨d, hmem⟩, hreal⟩

/-- **Moser tame bound on `RealBesovSpace`**:
`‖F(u)‖_{B^s_{p,q}} ≤ C(‖u‖_{L^∞}) ‖u‖_{B^s_{p,q}}`. -/
theorem moser_realBesov_tame {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hgt : (n : ℝ) * p⁻¹.toReal < s)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0) :
    ∃ C : ℝ → ℝ, Monotone C ∧ (∀ R, 0 ≤ C R) ∧
      ∀ u : RealBesovSpace n s p q,
        ‖realBesovComp hs hgt hF hF0 u‖ ≤ C ‖realBesovToCont s p q hgt u‖ * ‖u‖ := by
  have hF1 : ContDiff ℝ (⊤ : ℕ∞) (comp1 F) := hF.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)
  obtain ⟨C, hmono, hC0, hC⟩ := moser_composition_le (n := n) hF1 hF0 hs
  refine ⟨C, hmono, hC0, fun u => ?_⟩
  let uVec : Fin 1 → Lp ℝ ∞ (torusMeasure n) := fun _ => realBesovToLp s p q hgt u
  have hbd := hC (p := p) (q := q) uVec
  simp only [Fin.sum_univ_one, uVec, realLpToDist_realBesovToLp] at hbd
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.1.mem.ne) hbd
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hC0 _)] at htr
  have hnorm_u : ‖uVec‖ ≤ ‖realBesovToCont s p q hgt u‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i; exact norm_realBesovToLp_le hgt u
  exact htr.trans (mul_le_mul_of_nonneg_right (hmono hnorm_u) (norm_nonneg u))

/-- **Moser local Lipschitz bound on `RealBesovSpace`** via Hadamard's formula
`F(a) - F(b) = (a - b) * (F'(0) + H(a, b))`, `moser_composition_le` (`d = 2`), and
`besovNorm_moser_tame_product`. -/
theorem moser_realBesov_lipschitz {n : ℕ} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hgt : (n : ℝ) * p⁻¹.toReal < s)
    {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF0 : F 0 = 0) :
    ∃ L : ℝ → ℝ, Monotone L ∧ (∀ R, 0 ≤ L R) ∧
      ∀ u v : RealBesovSpace n s p q,
        ‖realBesovComp hs hgt hF hF0 u - realBesovComp hs hgt hF hF0 v‖ ≤
          L (max ‖u‖ ‖v‖) * ‖u - v‖ := by
  let H : (Fin 2 → ℝ) → ℝ := hadamardRem F
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := contDiff_hadamardRem hF
  have hH0 : H 0 = 0 := hadamardRem_zero
  obtain ⟨CH, hCH_mono, hCH0, hCH⟩ := moser_composition_le (n := n) hH hH0 hs
  let emb := realBesovToCont s p q hgt
  let Ce : ℝ := ‖emb‖
  have hCe0 : 0 ≤ Ce := norm_nonneg emb
  let Ctame : ℝ := (moserTameConst n s).toReal
  have hCtame0 : 0 ≤ Ctame := ENNReal.toReal_nonneg
  let MH : ℝ → ℝ := fun R =>
    sSup { t : ℝ | t = 0 ∨ ∃ y ∈ Metric.closedBall (0 : Fin 2 → ℝ) (Ce * max R 0), t = ‖H y‖ }
  have hMH_bd : ∀ R : ℝ, 0 ≤ MH R ∧ (∀ y ∈ Metric.closedBall (0 : Fin 2 → ℝ) (Ce * max R 0),
      ‖H y‖ ≤ MH R) := fun R => by
    have hcp := (isCompact_closedBall (0 : Fin 2 → ℝ) (Ce * max R 0)).image hH.continuous.norm
    obtain ⟨B, hB⟩ := hcp.bddAbove
    have hbdd : BddAbove { t : ℝ | t = 0 ∨
        ∃ y ∈ Metric.closedBall (0 : Fin 2 → ℝ) (Ce * max R 0), t = ‖H y‖ } :=
      ⟨max B 0, by rintro t (rfl | ⟨y, hy, rfl⟩)
                   · exact le_max_right _ _
                   · exact (hB ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
    exact ⟨le_csSup hbdd (Or.inl rfl), fun y hy => le_csSup hbdd (Or.inr ⟨y, hy, rfl⟩)⟩
  have hMH_mono : Monotone MH := fun R₁ R₂ h12 => by
    have hcp := (isCompact_closedBall (0 : Fin 2 → ℝ) (Ce * max R₂ 0)).image hH.continuous.norm
    obtain ⟨B, hB⟩ := hcp.bddAbove
    have hbdd : BddAbove { t : ℝ | t = 0 ∨
        ∃ y ∈ Metric.closedBall (0 : Fin 2 → ℝ) (Ce * max R₂ 0), t = ‖H y‖ } :=
      ⟨max B 0, by rintro t (rfl | ⟨y, hy, rfl⟩)
                   · exact le_max_right _ _
                   · exact (hB ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro t (rfl | ⟨y, hy, rfl⟩)
    · exact le_csSup hbdd (Or.inl rfl)
    · refine le_csSup hbdd (Or.inr ⟨y, ?_, rfl⟩)
      exact Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_left (max_le_max h12 le_rfl) hCe0) hy
  let L : ℝ → ℝ := fun R =>
    |deriv F (0 : ℝ)| + Ctame * (MH R + Ce * (CH (Ce * max R 0) * (2 * max R 0)))
  have hL_mono : Monotone L := fun R₁ R₂ h12 => by
    dsimp only [L]
    have hm1 := hMH_mono h12
    have hm2 := hCH_mono (mul_le_mul_of_nonneg_left (max_le_max h12 (le_rfl : (0 : ℝ) ≤ 0)) hCe0)
    have hR1 := le_max_right R₁ 0
    have hR12 : max R₁ 0 ≤ max R₂ 0 := max_le_max h12 le_rfl
    have hc2 := hCH0 (Ce * max R₂ 0)
    have hmul : CH (Ce * max R₁ 0) * (2 * max R₁ 0) ≤ CH (Ce * max R₂ 0) * (2 * max R₂ 0) :=
      mul_le_mul hm2 (by linarith) (by linarith) hc2
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (add_le_add hm1 (mul_le_mul_of_nonneg_left hmul hCe0)) hCtame0) _
  have hL0 : ∀ R, 0 ≤ L R := fun R => by
    dsimp only [L]
    have := (hMH_bd R).1
    have := hCH0 (Ce * max R 0)
    have := le_max_right R 0
    positivity
  refine ⟨L, hL_mono, hL0, fun u v => ?_⟩
  set R : ℝ := max ‖u‖ ‖v‖
  have hR0 : 0 ≤ R := (norm_nonneg u).trans (le_max_left _ _)
  let uLp := realBesovToLp s p q hgt u
  let vLp := realBesovToLp s p q hgt v
  let dLp := realBesovToLp s p q hgt (u - v)
  let uvVec : Fin 2 → Lp ℝ ∞ (torusMeasure n) := ![uLp, vLp]
  let wLp : Lp ℂ ∞ (torusMeasure n) := compLp H hH.continuous uvVec
  have hdiff_eq : (realBesovComp hs hgt hF hF0 u - realBesovComp hs hgt hF hF0 v).1.toDist =
      ((deriv F (0 : ℝ) : ℝ) : ℂ) • (u - v).1.toDist +
        lpToDist n ∞ (lpMulTop (realLpToComplexLp dLp) wLp) := by
    have hF1_c : Continuous (comp1 F) :=
      (hF.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)).continuous
    have hlp_eq :
        compLp (comp1 F) hF1_c (fun _ => uLp) - compLp (comp1 F) hF1_c (fun _ => vLp) =
        ((deriv F (0 : ℝ) : ℝ) : ℂ) • realLpToComplexLp dLp +
          lpMulTop (realLpToComplexLp dLp) wLp := by
      apply Lp.ext
      have hu_ae := MemLp.coeFn_toLp (memLp_compFun hF1_c (fun _ => uLp))
      have hv_ae := MemLp.coeFn_toLp (memLp_compFun hF1_c (fun _ => vLp))
      have hw_ae := MemLp.coeFn_toLp (memLp_compFun hH.continuous uvVec)
      have hsub_ae : (dLp : Torus n → ℝ) =ᵐ[torusMeasure n] fun x => (uLp x) - (vLp x) := by
        have hm1 : MemLp (emb (u - v)) ∞ (torusMeasure n) :=
          (MemLp.of_bound (emb (u - v)).continuous.aestronglyMeasurable ‖emb (u - v)‖
            (Eventually.of_forall fun x => (emb (u - v)).norm_coe_le_norm x))
        have hm2 : MemLp (emb u) ∞ (torusMeasure n) :=
          (MemLp.of_bound (emb u).continuous.aestronglyMeasurable ‖emb u‖
            (Eventually.of_forall fun x => (emb u).norm_coe_le_norm x))
        have hm3 : MemLp (emb v) ∞ (torusMeasure n) :=
          (MemLp.of_bound (emb v).continuous.aestronglyMeasurable ‖emb v‖
            (Eventually.of_forall fun x => (emb v).norm_coe_le_norm x))
        filter_upwards [MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2, MemLp.coeFn_toLp hm3] with
          x h1 h2 h3
        change (hm1.toLp (emb (u - v)) : Torus n → ℝ) x =
          (hm2.toLp (emb u) : Torus n → ℝ) x - (hm3.toLp (emb v) : Torus n → ℝ) x
        rw [h1, h2, h3, map_sub, ContinuousMap.sub_apply]
      filter_upwards [
        Lp.coeFn_sub (compLp (comp1 F) hF1_c (fun _ => uLp))
          (compLp (comp1 F) hF1_c (fun _ => vLp)),
        Lp.coeFn_add (((deriv F (0 : ℝ) : ℝ) : ℂ) • realLpToComplexLp dLp)
          (lpMulTop (realLpToComplexLp dLp) wLp),
        Lp.coeFn_smul ((deriv F (0 : ℝ) : ℝ) : ℂ) (realLpToComplexLp dLp),
        lpMulTop_coeFn (realLpToComplexLp dLp) wLp, realLpToComplexLp_coeFn dLp,
        hu_ae, hv_ae, hw_ae, hsub_ae] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
      rw [h1, h2, Pi.sub_apply, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5]
      change ((memLp_compFun hF1_c (fun _ => uLp)).toLp _ : Torus n → ℂ) x -
          ((memLp_compFun hF1_c (fun _ => vLp)).toLp _ : Torus n → ℂ) x =
        ((deriv F (0 : ℝ) : ℝ) : ℂ) * (dLp x : ℂ) +
          (dLp x : ℂ) * ((memLp_compFun hH.continuous uvVec).toLp _ : Torus n → ℂ) x
      rw [h6, h7, h8, h9]
      simp only [compFun, comp1, uvVec]
      have hvec : (fun ℓ : Fin 2 => ((![uLp, vLp] ℓ) : Torus n → ℝ) x) = ![uLp x, vLp x] := by
        funext ℓ; fin_cases ℓ <;> rfl
      rw [hvec]
      have hid := hadamard_identity hF (uLp x) (vLp x)
      have : (F (uLp x) - F (vLp x) : ℂ) =
          (((uLp x - vLp x) * (deriv F 0 + H ![uLp x, vLp x]) : ℝ) : ℂ) := by exact_mod_cast hid
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add] at this
      rw [this]; push_cast; ring
    change lpToDist n ∞ _ - lpToDist n ∞ _ = _
    rw [← map_sub, hlp_eq, map_add, map_smul, show lpToDist n ∞ (realLpToComplexLp dLp) =
      realLpToDist dLp from rfl, realLpToDist_realBesovToLp]
  have hnorm_uv : ‖uvVec‖ ≤ Ce * max R 0 := by
    rw [max_eq_left hR0, pi_norm_le_iff_of_nonneg (mul_nonneg hCe0 hR0)]
    intro i; fin_cases i
    · exact (norm_realBesovToLp_le hgt u).trans
        ((emb.le_opNorm u).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hCe0))
    · exact (norm_realBesovToLp_le hgt v).trans
        ((emb.le_opNorm v).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hCe0))
  have hw_linf : eLpNorm (wLp : Torus n → ℂ) ∞ (torusMeasure n) ≤ ENNReal.ofReal (MH R) := by
    rw [show wLp = compLp H hH.continuous uvVec from rfl, compLp,
      eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    have hbd : ∀ᵐ x ∂(torusMeasure n), ‖compFun H uvVec x‖ ≤ MH R := by
      filter_upwards [ae_norm_vec_le uvVec] with x hx
      rw [compFun, Complex.norm_real]
      refine (hMH_bd R).2 _ ?_
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.trans hnorm_uv
    simpa [measure_univ] using eLpNorm_le_of_ae_bound
      ((memLp_compFun hH.continuous uvVec).aestronglyMeasurable) hbd
  have hd_linf : eLpNorm (realLpToComplexLp dLp : Torus n → ℂ) ∞ (torusMeasure n) ≤
      ENNReal.ofReal (Ce * ‖u - v‖) := by
    rw [eLpNorm_realLpToComplexLp]
    have h1 := (norm_realBesovToLp_le hgt (u - v)).trans (emb.le_opNorm (u - v))
    rw [Lp.norm_def] at h1
    have hfin := (Lp.memLp dLp).eLpNorm_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal h1
  have hw_besov : besovNorm s p q (lpToDist n ∞ wLp) ≤
      ENNReal.ofReal (CH (Ce * max R 0) * (2 * max R 0)) * ENNReal.ofReal 1 := by
    have hbd := hCH (p := p) (q := q) uvVec
    rw [ENNReal.ofReal_one, mul_one]
    simp only [Fin.sum_univ_two, uvVec, Matrix.cons_val_zero, Matrix.cons_val_one] at hbd
    rw [realLpToDist_realBesovToLp, realLpToDist_realBesovToLp] at hbd
    have hsum : besovNorm s p q u.1.toDist + besovNorm s p q v.1.toDist ≤
        ENNReal.ofReal (2 * max R 0) := by
      rw [max_eq_left hR0, ← BesovSpace.ofReal_norm_eq u.1, ← BesovSpace.ofReal_norm_eq v.1,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        have h1 : ‖u.1‖ ≤ R := le_max_left ‖u‖ ‖v‖
        have h2 : ‖v.1‖ ≤ R := le_max_right ‖u‖ ‖v‖
        linarith)
    refine hbd.trans ?_
    rw [ENNReal.ofReal_mul (hCH0 _)]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (hCH_mono hnorm_uv)) hsum zero_le zero_le
  have hprod : (besovNorm s p q (lpToDist n ∞ (lpMulTop (realLpToComplexLp dLp) wLp))).toReal ≤
      Ctame * (MH R + Ce * (CH (Ce * max R 0) * (2 * max R 0))) * ‖u - v‖ := by
    have h1 := besovNorm_moser_tame_product (n := n) hs (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q)
      (realLpToComplexLp dLp) wLp
    rw [show lpToDist n ∞ (realLpToComplexLp dLp) = (u - v).1.toDist from
      realLpToDist_realBesovToLp hgt (u - v)] at h1
    rw [ENNReal.ofReal_one, mul_one] at hw_besov
    have h2 := h1.trans (mul_le_mul_right (add_le_add
      (mul_le_mul hd_linf hw_besov zero_le zero_le)
      (mul_le_mul hw_linf (le_of_eq (BesovSpace.ofReal_norm_eq (u - v).1).symm)
        zero_le zero_le)) _)
    rw [show ‖(u - v).1‖ = ‖u - v‖ from rfl] at h2
    have hfin_c : moserTameConst n s ≠ ⊤ := moserTameConst_ne_top n s
    have hRHS_eq : moserTameConst n s *
        (ENNReal.ofReal (Ce * ‖u - v‖) * ENNReal.ofReal (CH (Ce * max R 0) * (2 * max R 0)) +
          ENNReal.ofReal (MH R) * ENNReal.ofReal ‖u - v‖) =
        ENNReal.ofReal (Ctame * (MH R + Ce * (CH (Ce * max R 0) * (2 * max R 0))) * ‖u - v‖) := by
      rw [← ENNReal.ofReal_toReal hfin_c,
        ← ENNReal.ofReal_mul (mul_nonneg hCe0 (norm_nonneg _)),
        ← ENNReal.ofReal_mul (hMH_bd R).1,
        ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hCe0 (norm_nonneg _))
          (mul_nonneg (hCH0 _) (by linarith [le_max_right R 0])))
          (mul_nonneg (hMH_bd R).1 (norm_nonneg _)),
        ← ENNReal.ofReal_mul hCtame0]
      congr 1; ring
    rw [hRHS_eq] at h2
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rwa [ENNReal.toReal_ofReal (by
      have := (hMH_bd R).1; have := hCH0 (Ce * max R 0); have := le_max_right R 0; positivity)]
      at htr
  change (besovNorm s p q
    (realBesovComp hs hgt hF hF0 u - realBesovComp hs hgt hF hF0 v).1.toDist).toReal ≤ _
  rw [hdiff_eq]
  have htri := besovNorm_add_le s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q)
    (((deriv F (0 : ℝ) : ℝ) : ℂ) • (u - v).1.toDist)
    (lpToDist n ∞ (lpMulTop (realLpToComplexLp dLp) wLp))
  have hsmul : besovNorm s p q (((deriv F (0 : ℝ) : ℝ) : ℂ) • (u - v).1.toDist) =
      ENNReal.ofReal (|deriv F (0 : ℝ)| * ‖u - v‖) := by
    rw [besovNorm_smul s (Fact.out : 1 ≤ q), ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      ← BesovSpace.ofReal_norm_eq (u - v).1, ← ENNReal.ofReal_mul (abs_nonneg _)]
    rfl
  rw [hsmul] at htri
  have hfin_p : besovNorm s p q (lpToDist n ∞ (lpMulTop (realLpToComplexLp dLp) wLp)) ≠ ⊤ := by
    have h1 := besovNorm_moser_tame_product (n := n) hs (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q)
      (realLpToComplexLp dLp) wLp
    rw [show lpToDist n ∞ (realLpToComplexLp dLp) = (u - v).1.toDist from
      realLpToDist_realBesovToLp hgt (u - v)] at h1
    refine (h1.trans_lt (ENNReal.mul_lt_top (moserTameConst_ne_top n s).lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (Lp.eLpNorm_lt_top _)
        (by rw [ENNReal.ofReal_one, mul_one] at hw_besov
            exact hw_besov.trans_lt ENNReal.ofReal_lt_top),
        ENNReal.mul_lt_top (Lp.eLpNorm_lt_top _) (u - v).1.mem⟩))).ne
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin_p⟩) htri
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_p,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (norm_nonneg _))] at htr
  dsimp only [L]
  linarith

end RealBesov

end BotgeAnalysis3Lean.Frontiers
