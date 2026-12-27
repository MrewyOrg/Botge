/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.ParaComposition

/-!
# Paradifferential Adjoint Core

This module constructs the formal `L^2(𝕋ⁿ)` adjoint `(T_a)^*` of a toroidal paradifferential
operator `T_a` (`a ∈ Γ^m_r(𝕋ⁿ)`, `r > 0`) and proves:
- `adjLowOpSmooth`, `adjBlockOpSmooth`, `paraBlockAdjointSmooth`, and `paraAdjoint`.
- Exact `L^2(𝕋ⁿ)` duality on `SmoothPeriodic n`: `torusInner_paraBlockSmooth_eq` and
  `tsum_fourierCoeff_paraOp_mul_star_eq`.
- Uniform `L^p` bounds `exists_eLpNorm_adjLowOp_le` and `exists_eLpNorm_adjBlockOp_le`
  (`1 ≤ p ≤ ∞`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

section AdjointCore

/-- Linearity of `∫ t : Torus n, · ∂(torusMeasure n)` over finite sums of integrable functions. -/
private theorem integral_finset_sum_torus {n : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Torus n → ℂ) (hf : ∀ i ∈ S, Integrable (f i) (torusMeasure n)) :
    ∫ t : Torus n, (∑ i ∈ S, f i t) ∂(torusMeasure n) =
      ∑ i ∈ S, ∫ t : Torus n, f i t ∂(torusMeasure n) := by
  classical
  have hboth : ∀ T : Finset ι, (∀ i ∈ T, Integrable (f i) (torusMeasure n)) →
      Integrable (fun t => ∑ i ∈ T, f i t) (torusMeasure n) ∧
        ∫ t : Torus n, (∑ i ∈ T, f i t) ∂(torusMeasure n) =
          ∑ i ∈ T, ∫ t : Torus n, f i t ∂(torusMeasure n) := fun T => by
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      intro hT
      have hfa := hT a (Finset.mem_insert_self a s)
      have ⟨hsi, hseq⟩ := ih fun i hi => hT i (Finset.mem_insert_of_mem hi)
      refine ⟨by simp_rw [Finset.sum_insert ha]; exact hfa.add hsi, ?_⟩
      simp_rw [Finset.sum_insert ha]
      rw [integral_add hfa hsi, hseq]
  exact (hboth S hf).2

/-- `‖freqToEuc ξ‖ ≤ freqBracket ξ`. -/
private theorem norm_freqToEuc_le_freqBracket {n : ℕ} (ξ : Freq n) :
    ‖freqToEuc ξ‖ ≤ freqBracket ξ := by
  rw [← freqNorm_eq_norm_freqToEuc]; unfold freqNorm freqBracket
  exact Real.sqrt_le_sqrt (by linarith)

/-- `dyadicLowBump` is even in frequency: `dyadicLowBump J (-ξ) = dyadicLowBump J ξ`. -/
private theorem dyadicLowBump_neg_freq {n : ℕ} (J : ℤ) (p : Freq n) :
    dyadicLowBump J (freqToEuc (-p)) = dyadicLowBump J (freqToEuc p) := by
  have hn : ‖freqToEuc (-p)‖ = ‖freqToEuc p‖ := by
    have : freqToEuc (-p) = -freqToEuc p := by ext i; simp [freqToEuc, freqToReal]
    rw [this, norm_neg]
  unfold dyadicLowBump
  split_ifs
  · rfl
  · exact chi_radial (by rw [norm_smul, norm_smul, hn])

/-- Conjugation identity for spatially smoothed Fourier coefficients:
`star ((S_J f)^(p)) = (S_J (distConj f))^(-p)`. -/
private theorem star_fourierCoeff_lpLowSmooth {n : ℕ} (J : ℤ) (f : PeriodicDist n) (p : Freq n) :
    star ((lpLowSmooth J f).fourierCoeff p) = (lpLowSmooth J (distConj f)).fourierCoeff (-p) := by
  rw [fourierCoeff_lpLowSmooth, fourierCoeff_lpLowSmooth, star_mul',
    Complex.star_def, Complex.conj_ofReal, dyadicLowBump_neg_freq, fourierCoeff_distConj,
    neg_neg, ← Complex.star_def, mul_comm]

/-- Fixed-smoothing adjoint block `Op_adj(S_J^x a)(j, v)` for `2 ≤ j`. -/
def adjLowOpSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (J j : ℤ)
    (v : PeriodicDist n) : SmoothPeriodic n :=
  if 2 ≤ j then
    ∑ k ∈ freqBox n (lpFreqBound j),
      ((dyadicBump j (freqToEuc k) : ℂ) *
        ∑ q ∈ freqBox n (lpFreqBound J),
          SmoothPeriodic.fourierCoeff
            (lpLowSmooth J ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q *
            PeriodicDist.fourierCoeff n v (k - q)) •
        SmoothPeriodic.fourierChar k
  else 0

/-- Single-shell adjoint block `Op_adj(Δ_ℓ^x a)(j, v)` for `0 ≤ ℓ`, `2 ≤ j`. -/
def adjBlockOpSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (ℓ j : ℤ)
    (v : PeriodicDist n) : SmoothPeriodic n :=
  if 2 ≤ j then
    ∑ k ∈ freqBox n (lpFreqBound j),
      ((dyadicBump j (freqToEuc k) : ℂ) *
        ∑ q ∈ freqBox n (lpFreqBound ℓ),
          SmoothPeriodic.fourierCoeff
            (lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q *
            PeriodicDist.fourierCoeff n v (k - q)) •
        SmoothPeriodic.fourierChar k
  else 0

/-- Dyadic adjoint block `(Op(S_{j-2}^x a) ∘ Δ_j)^* v` for `2 ≤ j`. -/
def paraBlockAdjointSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (j : ℤ)
    (v : PeriodicDist n) : SmoothPeriodic n :=
  adjLowOpSmooth a (j - 2) j v

theorem fourierCoeff_adjLowOpSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (J : ℤ)
    {j : ℤ} (hj : 2 ≤ j) (v : PeriodicDist n) (ξm : Freq n) :
    (adjLowOpSmooth a J j v).fourierCoeff ξm =
      (dyadicBump j (freqToEuc ξm) : ℂ) *
        ∑ q ∈ freqBox n (lpFreqBound J),
          SmoothPeriodic.fourierCoeff
            (lpLowSmooth J ((symConj a).val ((2 * Real.pi) • freqToEuc ξm)).toDist) q *
            PeriodicDist.fourierCoeff n v (ξm - q) := by
  unfold adjLowOpSmooth; simp only [hj, ↓reduceIte]
  rw [fourierCoeff_finset_sum_smooth]
  simp_rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
  by_cases hmem : ξm ∈ freqBox n (lpFreqBound j)
  · rw [Finset.sum_eq_single ξm (fun k _ hne => by simp [hne]) (fun h => absurd hmem h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk => by
      have hne : k ≠ ξm := fun h => hmem (h ▸ hk); simp [hne]]
    have h0 : dyadicBump j (freqToEuc ξm) = 0 := by
      by_contra hne; exact hmem (mem_freqBox_of_dyadicBump_ne_zero hne)
    simp [h0]

theorem fourierCoeff_paraBlockAdjointSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    {j : ℤ} (hj : 2 ≤ j) (v : PeriodicDist n) (ξm : Freq n) :
    (paraBlockAdjointSmooth a j v).fourierCoeff ξm =
      (dyadicBump j (freqToEuc ξm) : ℂ) *
        ∑ q ∈ freqBox n (lpFreqBound (j - 2)),
          SmoothPeriodic.fourierCoeff
            (lpLowSmooth (j - 2) ((symConj a).val ((2 * Real.pi) • freqToEuc ξm)).toDist) q *
            PeriodicDist.fourierCoeff n v (ξm - q) :=
  fourierCoeff_adjLowOpSmooth a (j - 2) hj v ξm

theorem fourierCoeff_adjLowOpSmooth_eq_zero_of_le {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    (J j : ℤ) (v : PeriodicDist n) {ξm : Freq n}
    (hle : ‖freqToEuc ξm‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ j) :
    (adjLowOpSmooth a J j v).fourierCoeff ξm = 0 := by
  by_cases hj : 2 ≤ j
  · rw [fourierCoeff_adjLowOpSmooth a J hj, dyadicBump_eq_zero_of_norm_le (by omega) hle]
    simp
  · unfold adjLowOpSmooth; simp [hj, fourierCoeff_zero_smooth]

theorem fourierCoeff_adjLowOpSmooth_eq_zero_of_ge {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    (J j : ℤ) (v : PeriodicDist n) {ξm : Freq n}
    (hge : (8 / 3 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc ξm‖) :
    (adjLowOpSmooth a J j v).fourierCoeff ξm = 0 := by
  by_cases hj : 2 ≤ j
  · rw [fourierCoeff_adjLowOpSmooth a J hj, dyadicBump_eq_zero_of_norm_ge (by omega) hge]
    simp
  · unfold adjLowOpSmooth; simp [hj, fourierCoeff_zero_smooth]

/-- Finite Fourier series reconstruction of `lpLowSmooth J f`. -/
private theorem lpLowSmooth_eq_sum_fourierChar {n : ℕ} (J : ℤ) (f : PeriodicDist n) :
    lpLowSmooth J f = ∑ q ∈ freqBox n (lpFreqBound J),
      (lpLowSmooth J f).fourierCoeff q • SmoothPeriodic.fourierChar q := by
  apply (smoothFourierEquiv n).injective; ext q'
  change (lpLowSmooth J f).fourierCoeff q' =
    SmoothPeriodic.fourierCoeff (∑ q ∈ freqBox n (lpFreqBound J), _) q'
  rw [fourierCoeff_finset_sum_smooth]
  simp_rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
  by_cases hq' : q' ∈ freqBox n (lpFreqBound J)
  · rw [Finset.sum_eq_single q' (fun q _ hne => by simp [hne]) (fun h => absurd hq' h)]; simp
  · rw [Finset.sum_eq_zero fun q hq => by
      have hne : q ≠ q' := fun h => hq' (h ▸ hq); simp [hne], fourierCoeff_lpLowSmooth]
    have h0 : dyadicLowBump J (freqToEuc q') = 0 := by
      by_contra hne; exact hq' (mem_freqBox_of_dyadicLowBump_ne_zero hne)
    simp [h0]

/-- Exact `L^2(𝕋ⁿ)` block adjoint identity on `SmoothPeriodic n`:
`⟨Op(S_{j-2}^x a)(Δ_j u), v⟩_{L²} = ⟨u, (Op(S_{j-2}^x a) Δ_j)^* v⟩_{L²}` for all `2 ≤ j`. -/
theorem torusInner_paraBlockSmooth_eq {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    {j : ℤ} (hj : 2 ≤ j) (u v : SmoothPeriodic n) :
    ∫ t : Torus n, (paraBlockSmooth a j (smoothToDist n u)).onTorus t * star (v.onTorus t)
        ∂(torusMeasure n) =
      ∫ t : Torus n, u.onTorus t * star ((paraBlockAdjointSmooth a j (smoothToDist n v)).onTorus t)
        ∂(torusMeasure n) := by
  have hint_char_star : ∀ (m' : Freq n),
      ∫ t : Torus n, UnitAddTorus.mFourier m' t * star (v.onTorus t) ∂(torusMeasure n) =
        star (v.fourierCoeff m') := fun m' => by
    unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [smul_eq_mul, map_mul, ← Complex.star_def]
    have hconj_ch : star (UnitAddTorus.mFourier (-m') t) = UnitAddTorus.mFourier m' t := by
      simp [UnitAddTorus.mFourier, fourier_apply]
    rw [hconj_ch]
  have hint_u_char : ∀ (k : Freq n),
      ∫ t : Torus n, u.onTorus t * star (UnitAddTorus.mFourier k t) ∂(torusMeasure n) =
        u.fourierCoeff k := fun k => by
    unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have hconj_ch : star (UnitAddTorus.mFourier k t) = UnitAddTorus.mFourier (-k) t := by
      simp [UnitAddTorus.mFourier, fourier_apply]
    rw [hconj_ch, smul_eq_mul, mul_comm]
  -- Expand LHS into finite double sum over `k ∈ box j`, `p ∈ box (j - 2)`.
  have hlhs : ∫ t : Torus n, (paraBlockSmooth a j (smoothToDist n u)).onTorus t * star (v.onTorus t)
      ∂(torusMeasure n) =
      ∑ k ∈ freqBox n (lpFreqBound j),
        (dyadicBump j (freqToEuc k) : ℂ) * u.fourierCoeff k *
          ∑ p ∈ freqBox n (lpFreqBound (j - 2)),
            SmoothPeriodic.fourierCoeff
              (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist) p *
              star (v.fourierCoeff (k + p)) := by
    have hfun : (fun t : Torus n =>
        (paraBlockSmooth a j (smoothToDist n u)).onTorus t * star (v.onTorus t)) =
        fun t => ∑ k ∈ freqBox n (lpFreqBound j),
          ((dyadicBump j (freqToEuc k) : ℂ) * u.fourierCoeff k) *
            ∑ p ∈ freqBox n (lpFreqBound (j - 2)),
              SmoothPeriodic.fourierCoeff
                (lpLowSmooth (j - 2) (a.val ((2 * Real.pi) • freqToEuc k)).toDist) p *
                (UnitAddTorus.mFourier (k + p) t * star (v.onTorus t)) := by
      ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
      unfold paraBlockSmooth; simp only [hj, ↓reduceIte]
      rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [SmoothPeriodic.smul_apply, fourierCoeff_smoothToDist, SmoothPeriodic.mul_apply,
        show (SmoothPeriodic.fourierChar k) y = UnitAddTorus.mFourier k (torusMk y) from by
          rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]]
      conv_lhs => rw [lpLowSmooth_eq_sum_fourierChar (j - 2)
        (a.val ((2 * Real.pi) • freqToEuc k)).toDist]
      rw [smoothPeriodic_finset_sum_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [SmoothPeriodic.smul_apply,
        show (SmoothPeriodic.fourierChar p) y = UnitAddTorus.mFourier p (torusMk y) from by
          rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]]
      have hch : UnitAddTorus.mFourier (k + p) (torusMk y) =
          UnitAddTorus.mFourier k (torusMk y) * UnitAddTorus.mFourier p (torusMk y) := by
        simp [UnitAddTorus.mFourier, Finset.prod_mul_distrib]
      rw [hch]; ring
    rw [hfun, integral_finset_sum_torus _ _ fun k _ => Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_finset_sum_torus _ _ fun p _ =>
      Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, hint_char_star]
  -- Expand RHS into finite sum over `k ∈ box j`, `q ∈ box (j - 2)`.
  have hrhs : ∫ t : Torus n, u.onTorus t *
      star ((paraBlockAdjointSmooth a j (smoothToDist n v)).onTorus t) ∂(torusMeasure n) =
      ∑ k ∈ freqBox n (lpFreqBound j),
        (dyadicBump j (freqToEuc k) : ℂ) * u.fourierCoeff k *
          ∑ q ∈ freqBox n (lpFreqBound (j - 2)),
            star (SmoothPeriodic.fourierCoeff
              (lpLowSmooth (j - 2) ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q) *
              star (v.fourierCoeff (k - q)) := by
    have hfun : (fun t : Torus n => u.onTorus t *
        star ((paraBlockAdjointSmooth a j (smoothToDist n v)).onTorus t)) =
        fun t => ∑ k ∈ freqBox n (lpFreqBound j),
          ((dyadicBump j (freqToEuc k) : ℂ) *
            ∑ q ∈ freqBox n (lpFreqBound (j - 2)),
              star (SmoothPeriodic.fourierCoeff
                (lpLowSmooth (j - 2) ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q) *
                star (v.fourierCoeff (k - q))) *
            (u.onTorus t * star (UnitAddTorus.mFourier k t)) := by
      ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
      unfold paraBlockAdjointSmooth adjLowOpSmooth; simp only [hj, ↓reduceIte]
      rw [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.onTorus_torusMk,
        smoothPeriodic_finset_sum_apply, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [SmoothPeriodic.smul_apply,
        show (SmoothPeriodic.fourierChar k) y = UnitAddTorus.mFourier k (torusMk y) from by
          rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus],
        star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_sum]
      simp_rw [fourierCoeff_smoothToDist, star_mul']
      ring
    rw [hfun, integral_finset_sum_torus _ (fun k t =>
        ((dyadicBump j (freqToEuc k) : ℂ) *
          ∑ q ∈ freqBox n (lpFreqBound (j - 2)),
            star (SmoothPeriodic.fourierCoeff
              (lpLowSmooth (j - 2) ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q) *
              star (v.fourierCoeff (k - q))) *
          (u.onTorus t * star (UnitAddTorus.mFourier k t)))
      fun k _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, hint_u_char]; ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  -- Reindex `p ↦ -p` in `freqBox n (lpFreqBound (j - 2))`!
  refine Finset.sum_bij (fun p _ => -p) (fun p hp => ?_) (fun _ _ _ _ h => neg_inj.mp h)
    (fun q hq => ⟨-q, ?_, neg_neg q⟩) (fun p _ => ?_)
  · simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hp ⊢
    intro i; have := hp i; simp only [Pi.neg_apply]; omega
  · simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hq ⊢
    intro i; have := hq i; simp only [Pi.neg_apply]; omega
  · rw [sub_neg_eq_add]
    change _ = star (SmoothPeriodic.fourierCoeff
      (lpLowSmooth (j - 2) (distConj (a.val ((2 * Real.pi) • freqToEuc k)).toDist)) (-p)) * _
    rw [← star_fourierCoeff_lpLowSmooth, star_star]

/-- Physical-space elementary-symbol expansion of `adjLowOpSmooth a J j (smoothToDist n w)`
for any `w : SmoothPeriodic n`, `J : ℤ`, `2 ≤ j`. -/
private theorem adjLowOpSmooth_onTorus_eq {n : ℕ} {m r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m r) (J : ℤ) {j : ℤ} (hj : 2 ≤ j) (w : SmoothPeriodic n) (x : Torus n) :
    (adjLowOpSmooth a J j (smoothToDist n w)).onTorus x =
      ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
        ∑' ℓ : Fin n → ℤ,
          lpBlockFun j (smoothToDist n
            (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w)) (x + shiftTorus j ℓ) := by
  have hdec := elemCoeff_decay_and_reconstruct (n + 2) (symConj a)
  rcases hdec.2 le_rfl j hj with ⟨hsum_a, hrec_a⟩
  obtain ⟨y, rfl⟩ := torusMk_surjective n x
  unfold adjLowOpSmooth; simp only [hj, ↓reduceIte]
  rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply]
  let S : Finset (Freq n) := (freqBox n (lpFreqBound j)).filter
    (fun k => dyadicBump j (freqToEuc k) ≠ 0)
  have hfilt : ∑ k ∈ freqBox n (lpFreqBound j),
        (((dyadicBump j (freqToEuc k) : ℂ) *
          ∑ q ∈ freqBox n (lpFreqBound J),
            SmoothPeriodic.fourierCoeff
              (lpLowSmooth J ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q *
              PeriodicDist.fourierCoeff n (smoothToDist n w) (k - q)) •
          SmoothPeriodic.fourierChar k) y =
      ∑ k ∈ S,
        (((dyadicBump j (freqToEuc k) : ℂ) *
          ∑ q ∈ freqBox n (lpFreqBound J),
            SmoothPeriodic.fourierCoeff
              (lpLowSmooth J ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q *
              w.fourierCoeff (k - q)) •
          SmoothPeriodic.fourierChar k) y :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => by
      simp only [Finset.mem_filter, hk, true_and, not_not] at hnot
      rw [SmoothPeriodic.smul_apply, hnot]; simp).symm.trans (Finset.sum_congr rfl fun k _ => by
        simp_rw [fourierCoeff_smoothToDist])
  rw [hfilt]
  -- Expand each `k ∈ S` term using `hrec_a`.
  have hk_term : ∀ k ∈ S,
      (((dyadicBump j (freqToEuc k) : ℂ) *
        ∑ q ∈ freqBox n (lpFreqBound J),
          SmoothPeriodic.fourierCoeff
            (lpLowSmooth J ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q *
            w.fourierCoeff (k - q)) •
        SmoothPeriodic.fourierChar k) y =
      ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
        ∑' ℓ : Fin n → ℤ,
          ((dyadicBump j (freqToEuc k) : ℂ) *
            (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w).fourierCoeff k) *
            UnitAddTorus.mFourier k (torusMk y + shiftTorus j ℓ) := fun k hk => by
    have hne : dyadicBump j (freqToEuc k) ≠ 0 := (Finset.mem_filter.mp hk).2
    have hk_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc k‖ := by
      by_contra hle; push Not at hle; exact hne (dyadicBump_eq_zero_of_norm_le (by omega) hle)
    have hk_hi : ‖freqToEuc k‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
      by_contra hge; push Not at hge; exact hne (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
    have hrk := hrec_a k (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) j])
      (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) j])
    let L : MetivierSpace n r →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun f => (lpLowSmooth J f.toDist * w).fourierCoeff k
          map_add' := fun f g => by
            have hadd : lpLowSmooth J (f.toDist + g.toDist) * w =
                lpLowSmooth J f.toDist * w + lpLowSmooth J g.toDist * w := by
              ext z; change (lpLowSmooth J (f.toDist + g.toDist) * w) z =
                (lpLowSmooth J f.toDist * w + lpLowSmooth J g.toDist * w) z
              simp [map_add, SmoothPeriodic.mul_apply, SmoothPeriodic.add_apply]; ring
            change (lpLowSmooth J (f.toDist + g.toDist) * w).fourierCoeff k = _
            rw [hadd, SmoothPeriodic.fourierCoeff_add]
          map_smul' := fun c f => by
            have hsm : lpLowSmooth J (c • f.toDist) * w = c • (lpLowSmooth J f.toDist * w) := by
              ext z; change (lpLowSmooth J (c • f.toDist) * w) z =
                (c • (lpLowSmooth J f.toDist * w)) z
              simp [map_smul, SmoothPeriodic.mul_apply, SmoothPeriodic.smul_apply]; ring
            change (lpLowSmooth J (c • f.toDist) * w).fourierCoeff k = _
            rw [hsm, SmoothPeriodic.fourierCoeff_smul, RingHom.id_apply, smul_eq_mul] }
        (lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖w.onTorus‖) fun f => by
          have h1 : ‖(lpLowSmooth J f.toDist * w).fourierCoeff k‖ ≤
              ‖(lpLowSmooth J f.toDist * w).onTorus‖ := norm_fourierCoeff_le_onTorus _ k
          have h2 : ‖(lpLowSmooth J f.toDist * w).onTorus‖ ≤
              ‖(lpLowSmooth J f.toDist).onTorus‖ * ‖w.onTorus‖ := by
            have : (lpLowSmooth J f.toDist * w).onTorus =
                (lpLowSmooth J f.toDist).onTorus * w.onTorus := by
              ext t; obtain ⟨z, rfl⟩ := torusMk_surjective n t
              simp [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.mul_apply]
            rw [this]; exact norm_mul_le _ _
          have h3 : ‖(lpLowSmooth J f.toDist).onTorus‖ ≤
              lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖f‖ :=
            ((lpLowMetivierCLM n hr J).le_opNorm f).trans
              (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr J) (norm_nonneg f))
          exact (h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))).trans_eq
            (by ring)
    have hconv : ∑ q ∈ freqBox n (lpFreqBound J),
          SmoothPeriodic.fourierCoeff
            (lpLowSmooth J ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q *
            w.fourierCoeff (k - q) =
        L ((symConj a).val ((2 * Real.pi) • freqToEuc k)) := by
      change _ = (lpLowSmooth J ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist *
        w).fourierCoeff k
      have hmul_eq : lpLowSmooth J ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist * w =
          ∑ q ∈ freqBox n (lpFreqBound J),
            SmoothPeriodic.fourierCoeff
              (lpLowSmooth J ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q •
              (SmoothPeriodic.fourierChar q * w) := by
        conv_lhs => rw [lpLowSmooth_eq_sum_fourierChar J
          ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist]
        ext z
        change ((∑ q ∈ freqBox n (lpFreqBound J),
            SmoothPeriodic.fourierCoeff
              (lpLowSmooth J ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q •
              SmoothPeriodic.fourierChar q) * w) z =
          (∑ q ∈ freqBox n (lpFreqBound J),
            SmoothPeriodic.fourierCoeff
              (lpLowSmooth J ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q •
              (SmoothPeriodic.fourierChar q * w)) z
        rw [SmoothPeriodic.mul_apply, smoothPeriodic_finset_sum_apply,
          smoothPeriodic_finset_sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by
          simp [SmoothPeriodic.smul_apply, SmoothPeriodic.mul_apply]; ring
      rw [hmul_eq, fourierCoeff_finset_sum_smooth]
      refine Finset.sum_congr rfl fun q _ => by
        rw [SmoothPeriodic.fourierCoeff_smul, fourierCoeff_fourierChar_mul]
    rw [SmoothPeriodic.smul_apply, hconv, hrk,
      show (SmoothPeriodic.fourierChar k) y = UnitAddTorus.mFourier k (torusMk y) from by
        rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]]
    have hsum_t : Summable (fun ℓ : Fin n → ℤ =>
        symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff (symConj a) j ℓ) :=
      Summable.of_norm (by simpa only [norm_smul, norm_symExp, one_mul] using hsum_a)
    have hsm : L (((2 : ℝ) ^ ((j : ℝ) * m)) •
          ∑' ℓ, symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff (symConj a) j ℓ) =
        ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
          L (∑' ℓ, symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff (symConj a) j ℓ) :=
      ((L.restrictScalars ℝ).map_smul _ _).trans Complex.real_smul
    rw [hsm, ← (L.hasSum hsum_t.hasSum).tsum_eq]
    rw [show (dyadicBump j (freqToEuc k) : ℂ) *
          (((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) * ∑' ℓ, _) * UnitAddTorus.mFourier k (torusMk y) =
        ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
          (((dyadicBump j (freqToEuc k) : ℂ) * UnitAddTorus.mFourier k (torusMk y)) * ∑' ℓ, _) by
      ring]
    congr 1; rw [← tsum_mul_left]
    refine tsum_congr fun ℓ => ?_
    rw [map_smul, smul_eq_mul]
    change _ * (symExp ℓ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) *
      (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w).fourierCoeff k) = _
    rw [← symExp_mul_mFourier j ℓ k (torusMk y)]; ring
  rw [Finset.sum_congr rfl hk_term, ← Finset.mul_sum]; congr 1
  have hsum_k : ∀ k ∈ S, Summable (fun ℓ : Fin n → ℤ =>
      ((dyadicBump j (freqToEuc k) : ℂ) *
        (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w).fourierCoeff k) *
        UnitAddTorus.mFourier k (torusMk y + shiftTorus j ℓ)) := fun k _ =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
      rw [norm_mul, norm_mul, show ‖UnitAddTorus.mFourier k _‖ = 1 by
        simp [UnitAddTorus.mFourier, fourier_apply], mul_one]
      have h1 := norm_fourierCoeff_le_onTorus
        (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w) k
      have h2 : ‖(lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w).onTorus‖ ≤
          lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff (symConj a) j ℓ‖ *
            ‖w.onTorus‖ := by
        have hmul : (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w).onTorus =
            (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist).onTorus * w.onTorus := by
          ext t; obtain ⟨z, rfl⟩ := torusMk_surjective n t
          simp [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.mul_apply]
        rw [hmul]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (((lpLowMetivierCLM n hr J).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr J) (norm_nonneg _)))
          (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)).trans_eq (by ring))
      (hsum_a.mul_left (‖(dyadicBump j (freqToEuc k) : ℂ)‖ *
        (lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖w.onTorus‖))))
  rw [← Summable.tsum_finsetSum hsum_k]
  refine tsum_congr fun ℓ => ?_
  set z : Torus n := torusMk y + shiftTorus j ℓ
  obtain ⟨u', hu'⟩ := torusMk_surjective n z
  rw [← hu']; unfold lpBlockFun; rw [SmoothPeriodic.onTorus_torusMk]
  simp only [lpBlockSmooth, LinearMap.coe_mk, AddHom.coe_mk]
  rw [smoothPeriodic_finset_sum_apply]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => by
    simp only [Finset.mem_filter, hk, true_and, not_not] at hnot
    simp [hnot]).trans ?_
  refine Finset.sum_congr rfl fun k _ => by
    rw [SmoothPeriodic.smul_apply, fourierCoeff_smoothToDist,
      show (SmoothPeriodic.fourierChar k) u' = UnitAddTorus.mFourier k (torusMk u') from by
        rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]]

/-- Pointwise bound on `lpBlockFun j (smoothToDist n (g * w))` via `lpUniformConst n`. -/
private theorem norm_lpBlockFun_mul_le {n : ℕ} (j : ℤ) (g w : SmoothPeriodic n) (x : Torus n) :
    ‖lpBlockFun j (smoothToDist n (g * w)) x‖ ≤
      lpUniformConst n * ‖g.onTorus‖ * ‖w.onTorus‖ := by
  have hinf := eLpNorm_lpBlock_smoothToDist_le (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) j (g * w)
  have hm : (g * w).onTorus = g.onTorus * w.onTorus := by
    ext t; obtain ⟨z, rfl⟩ := torusMk_surjective n t
    simp [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.mul_apply]
  set hc := (lpBlockSmooth j (smoothToDist n (g * w))).onTorus
  have htop : ‖lpBlockFun j (smoothToDist n (g * w)) x‖ ≤
      (eLpNorm (lpBlockFun j (smoothToDist n (g * w))) (∞ : ℝ≥0∞) (torusMeasure n)).toReal := by
    change ‖hc x‖ ≤ (eLpNorm hc (∞ : ℝ≥0∞) (torusMeasure n)).toReal
    rw [eLpNorm_top_continuousMap_eq hc, ENNReal.toReal_ofReal (norm_nonneg _)]
    exact ContinuousMap.norm_coe_le_norm hc x
  rw [eLpNorm_top_continuousMap_eq (g * w).onTorus,
    ← ENNReal.ofReal_mul (lpUniformConst_nonneg n)] at hinf
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hinf
  rw [ENNReal.toReal_ofReal (mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg _))] at htr
  exact (htop.trans (htr.trans (mul_le_mul_of_nonneg_left (hm ▸ norm_mul_le g.onTorus w.onTorus)
    (lpUniformConst_nonneg n)))).trans_eq (by ring)

/-- `L^p` bound for multiplying a smooth periodic function `w` by `g`. -/
private theorem eLpNorm_mul_smooth_le {n : ℕ} {p : ℝ≥0∞} (g w : SmoothPeriodic n) {M : ℝ}
    (hM0 : 0 ≤ M) (hg : ‖g.onTorus‖ ≤ M) :
    eLpNorm (g * w).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal M * eLpNorm w.onTorus p (torusMeasure n) := by
  have hpt : ∀ t : Torus n, ‖(g * w).onTorus t‖ ≤ ‖((M : ℂ) • (w.onTorus : Torus n → ℂ)) t‖ :=
    fun t => by
      obtain ⟨z, rfl⟩ := torusMk_surjective n t
      simp only [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.mul_apply, Pi.smul_apply,
        smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM0]
      have ha : ‖g z‖ ≤ M := by
        rw [← SmoothPeriodic.onTorus_torusMk]
        exact (ContinuousMap.norm_coe_le_norm g.onTorus _).trans hg
      exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  exact (eLpNorm_mono (g * w).onTorus.continuous.aestronglyMeasurable hpt).trans_eq (by
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM0])

/-- Uniform `L^p` bound for `adjLowOpSmooth a J j (smoothToDist n w)` (`2 ≤ j`, `1 ≤ p ≤ ∞`). -/
theorem exists_eLpNorm_adjLowOp_le {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ (J : ℤ) {j : ℤ}, 2 ≤ j → ∀ w : SmoothPeriodic n,
      eLpNorm (adjLowOpSmooth a J j (smoothToDist n w)).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * m)) * eLpNorm w.onTorus p (torusMeasure n) := by
  have hdec := elemCoeff_decay_and_reconstruct (n + 2) (symConj a)
  set Sbr : ℝ := ∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ))
  have hbr_sum : Summable (fun ℓ : Fin n → ℤ => (symBracket ℓ) ^ (-(n + 2 : ℝ))) :=
    summable_symBracket_rpow_neg (by linarith)
  have hSbr0 : 0 ≤ Sbr := tsum_nonneg fun _ => Real.rpow_nonneg (symBracket_pos _).le _
  set Da : ℝ := elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
    physScaleConst m (n + 2) * symbolSeminorm (n + 2) (symConj a)
  have hDa0 : 0 ≤ Da := by
    unfold Da elemSymbolConst symDecayConst
    positivity [(isShellCutoff_shellCutoff n (n + 2)).nonneg,
      physScaleConst_pos m (n + 2), symbolSeminorm_nonneg (n + 2) (symConj a)]
  have hL0 : 0 ≤ lpUniformConst n * (lpUniformConst n * ‖metivierToContinuous n hr‖) :=
    mul_nonneg (lpUniformConst_nonneg n)
      (mul_nonneg (lpUniformConst_nonneg n) (ContinuousLinearMap.opNorm_nonneg _))
  set C : ℝ := lpUniformConst n * (lpUniformConst n * ‖metivierToContinuous n hr‖) * (Da * Sbr)
  refine ⟨C, mul_nonneg hL0 (mul_nonneg hDa0 hSbr0), fun {p} hp J {j} hj w => ?_⟩
  rcases hdec.2 le_rfl j hj with ⟨hsum_a, _⟩
  have hfun_eq : ((adjLowOpSmooth a J j (smoothToDist n w)).onTorus : Torus n → ℂ) =
      ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) •
        (fun x => ∑' ℓ : Fin n → ℤ,
          lpBlockFun j (smoothToDist n
            (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w)) (x + shiftTorus j ℓ)) :=
    funext fun x => adjLowOpSmooth_onTorus_eq hr a J hj w x
  rw [hfun_eq, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
  have hcont_ℓ : ∀ ℓ : Fin n → ℤ, Continuous (fun x : Torus n =>
      lpBlockFun j (smoothToDist n
        (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w)) (x + shiftTorus j ℓ)) := fun ℓ =>
    (lpBlockFun_continuous j _).comp (continuous_id.add continuous_const)
  have hpt_bd : ∀ (ℓ : Fin n → ℤ) (x : Torus n),
      ‖lpBlockFun j (smoothToDist n
        (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w)) (x + shiftTorus j ℓ)‖ ≤
        (lpUniformConst n * (lpUniformConst n * ‖metivierToContinuous n hr‖) * ‖w.onTorus‖) *
          ‖elemCoeff (symConj a) j ℓ‖ := fun ℓ x => by
    have h1 := norm_lpBlockFun_mul_le j (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist) w
      (x + shiftTorus j ℓ)
    have h2 : ‖(lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist).onTorus‖ ≤
        lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff (symConj a) j ℓ‖ :=
      ((lpLowMetivierCLM n hr J).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr J) (norm_nonneg _))
    exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
      (lpUniformConst_nonneg n)) (norm_nonneg _))).trans_eq (by ring)
  have hmink := eLpNorm_tsum_countable_le hp hcont_ℓ fun x =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => hpt_bd ℓ x)
      (hsum_a.mul_left _)
  have hterm_ℓ : ∀ ℓ : Fin n → ℤ,
      eLpNorm (fun x => lpBlockFun j (smoothToDist n
        (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w)) (x + shiftTorus j ℓ)) p
        (torusMeasure n) ≤
        ENNReal.ofReal (lpUniformConst n * (lpUniformConst n * ‖metivierToContinuous n hr‖) *
          ‖elemCoeff (symConj a) j ℓ‖) * eLpNorm w.onTorus p (torusMeasure n) := fun ℓ => by
    rw [eLpNorm_translate_unitAddTorus (lpBlockFun_aestronglyMeasurable j _) _ p]
    have h1 := eLpNorm_lpBlock_smoothToDist_le hp j
      (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist * w)
    set Mℓ : ℝ := lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖elemCoeff (symConj a) j ℓ‖
    have hMℓ0 : 0 ≤ Mℓ := mul_nonneg (mul_nonneg (lpUniformConst_nonneg n)
      (ContinuousLinearMap.opNorm_nonneg _)) (norm_nonneg _)
    have h2 := eLpNorm_mul_smooth_le (p := p)
      (lpLowSmooth J (elemCoeff (symConj a) j ℓ).toDist) w hMℓ0
      (((lpLowMetivierCLM n hr J).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr J) (norm_nonneg _)))
    exact (h1.trans (mul_le_mul' le_rfl h2)).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (lpUniformConst_nonneg n)]; dsimp only [Mℓ]; ring_nf)
  have hsum_bd : ∑' ℓ : Fin n → ℤ, ‖elemCoeff (symConj a) j ℓ‖ ≤ Da * Sbr := by
    have hpt : ∀ ℓ : Fin n → ℤ,
        ‖elemCoeff (symConj a) j ℓ‖ ≤ Da * (symBracket ℓ) ^ (-(n + 2 : ℝ)) :=
      fun ℓ => by
        have hd := hdec.1 j hj ℓ
        have hpos_br : 0 < (symBracket ℓ) ^ (n + 2) := pow_pos (symBracket_pos ℓ) _
        rw [Real.rpow_neg (symBracket_pos ℓ).le, show ((n + 2 : ℝ)) = ((n + 2 : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_br, mul_comm]
        simpa only [Da, mul_assoc] using hd
    exact (Summable.tsum_le_tsum hpt hsum_a (hbr_sum.mul_left Da)).trans_eq tsum_mul_left
  refine mul_le_mul' le_rfl (hmink.trans ((tsum_le_tsum hterm_ℓ).trans_eq ENNReal.tsum_mul_right))
    |>.trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hL0 (norm_nonneg _))
    (hsum_a.mul_left _), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, tsum_mul_left]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_bd hL0)
    (Real.rpow_pos_of_pos two_pos _).le).trans_eq (by dsimp only [C]; ring)

/-- Single-shell adjoint block `L^p` bound with `2^{-ℓ r} 2^{j m}` decay (`0 ≤ ℓ`, `2 ≤ j`). -/
theorem exists_eLpNorm_adjBlockOp_le {n : ℕ} {m r : ℝ} (_hr : 0 < r) (a : SymbolClass n m r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {ℓ j : ℤ}, 0 ≤ ℓ → 2 ≤ j → ∀ w : SmoothPeriodic n,
      eLpNorm (adjBlockOpSmooth a ℓ j (smoothToDist n w)).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * (2 : ℝ) ^ ((j : ℝ) * m)) *
          eLpNorm w.onTorus p (torusMeasure n) := by
  have hdec := elemCoeff_decay_and_reconstruct (n + 2) (symConj a)
  set Sbr : ℝ := ∑' ℓ' : Fin n → ℤ, (symBracket ℓ') ^ (-(n + 2 : ℝ))
  have hbr_sum : Summable (fun ℓ' : Fin n → ℤ => (symBracket ℓ') ^ (-(n + 2 : ℝ))) :=
    summable_symBracket_rpow_neg (by linarith)
  have hSbr0 : 0 ≤ Sbr := tsum_nonneg fun _ => Real.rpow_nonneg (symBracket_pos _).le _
  set Da : ℝ := elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
    physScaleConst m (n + 2) * symbolSeminorm (n + 2) (symConj a)
  have hDa0 : 0 ≤ Da := by
    unfold Da elemSymbolConst symDecayConst
    positivity [(isShellCutoff_shellCutoff n (n + 2)).nonneg,
      physScaleConst_pos m (n + 2), symbolSeminorm_nonneg (n + 2) (symConj a)]
  set C : ℝ := lpUniformConst n * metivierToBesovConst n r * (Da * Sbr)
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (lpUniformConst_nonneg n)
    (metivierToBesovConst_pos n r).le) (mul_nonneg hDa0 hSbr0)
  refine ⟨C, hC0, fun {p} hp {ℓ j} hℓ hj w => ?_⟩
  rcases hdec.2 le_rfl j hj with ⟨hsum_a, hrec_a⟩
  -- For any `f : MetivierSpace n r`, `‖(lpBlockSmooth ℓ f.toDist).onTorus‖ ≤ K * 2^{-ℓ r} * ‖f‖`.
  have hblk_bd : ∀ f : MetivierSpace n r,
      ‖(lpBlockSmooth ℓ f.toDist).onTorus‖ ≤
        metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * ‖f‖ := fun f => by
    have hbes := besovNorm_le_metivierNorm n r f.toDist
    have h1 : ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * r)) *
        eLpNorm (lpBlockSmooth ℓ f.toDist).onTorus (∞ : ℝ≥0∞) (torusMeasure n) ≤
        besovNorm r (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) f.toDist := by
      rw [besovNorm, besovSeqNorm_top]
      refine le_trans ?_ (le_iSup (fun k => besovWeightedSeq r
        (fun i => eLpNorm (lpBlockFun i f.toDist) (∞ : ℝ≥0∞) (torusMeasure n)) k) ℓ)
      unfold besovWeightedSeq; rw [dyadicWeight_of_ge (by omega : -1 ≤ ℓ)]; rfl
    have hle := h1.trans hbes
    rw [eLpNorm_top_continuousMap_eq, ← MetivierSpace.ofReal_norm_eq f,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
      ← ENNReal.ofReal_mul (metivierToBesovConst_pos n r).le] at hle
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (norm_nonneg _)),
      ENNReal.toReal_ofReal (mul_nonneg (metivierToBesovConst_pos n r).le (norm_nonneg f))]
      at htr
    have hmul := mul_le_mul_of_nonneg_left htr (Real.rpow_pos_of_pos two_pos (-(ℓ : ℝ) * r)).le
    have hcan : (2 : ℝ) ^ (-(ℓ : ℝ) * r) * (2 : ℝ) ^ ((ℓ : ℝ) * r) = 1 := by
      rw [← Real.rpow_add two_pos, show -(ℓ : ℝ) * r + (ℓ : ℝ) * r = 0 by ring, Real.rpow_zero]
    calc ‖(lpBlockSmooth ℓ f.toDist).onTorus‖
        = ((2 : ℝ) ^ (-(ℓ : ℝ) * r) * (2 : ℝ) ^ ((ℓ : ℝ) * r)) *
            ‖(lpBlockSmooth ℓ f.toDist).onTorus‖ := by rw [hcan, one_mul]
      _ = (2 : ℝ) ^ (-(ℓ : ℝ) * r) *
            ((2 : ℝ) ^ ((ℓ : ℝ) * r) * ‖(lpBlockSmooth ℓ f.toDist).onTorus‖) := by ring
      _ ≤ (2 : ℝ) ^ (-(ℓ : ℝ) * r) * (metivierToBesovConst n r * ‖f‖) := hmul
      _ = metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * ‖f‖ := by ring
  -- Physical-space expansion identical to `adjLowOpSmooth_onTorus_eq` with `lpBlockSmooth ℓ`.
  have hfun_eq : ((adjBlockOpSmooth a ℓ j (smoothToDist n w)).onTorus : Torus n → ℂ) =
      ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) •
        (fun x => ∑' ℓ₁ : Fin n → ℤ,
          lpBlockFun j (smoothToDist n
            (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist * w)) (x + shiftTorus j ℓ₁)) := by
    ext x; obtain ⟨y, rfl⟩ := torusMk_surjective n x
    unfold adjBlockOpSmooth; simp only [hj, ↓reduceIte]
    rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply, Pi.smul_apply, smul_eq_mul]
    let S : Finset (Freq n) := (freqBox n (lpFreqBound j)).filter
      (fun k => dyadicBump j (freqToEuc k) ≠ 0)
    have hfilt : ∑ k ∈ freqBox n (lpFreqBound j),
          (((dyadicBump j (freqToEuc k) : ℂ) *
            ∑ q ∈ freqBox n (lpFreqBound ℓ),
              SmoothPeriodic.fourierCoeff
                (lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q *
                PeriodicDist.fourierCoeff n (smoothToDist n w) (k - q)) •
            SmoothPeriodic.fourierChar k) y =
        ∑ k ∈ S,
          (((dyadicBump j (freqToEuc k) : ℂ) *
            ∑ q ∈ freqBox n (lpFreqBound ℓ),
              SmoothPeriodic.fourierCoeff
                (lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q *
                w.fourierCoeff (k - q)) •
            SmoothPeriodic.fourierChar k) y :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => by
        simp only [Finset.mem_filter, hk, true_and, not_not] at hnot
        rw [SmoothPeriodic.smul_apply, hnot]; simp).symm.trans (Finset.sum_congr rfl fun k _ => by
          simp_rw [fourierCoeff_smoothToDist])
    rw [hfilt]
    have hk_term : ∀ k ∈ S,
        (((dyadicBump j (freqToEuc k) : ℂ) *
          ∑ q ∈ freqBox n (lpFreqBound ℓ),
            SmoothPeriodic.fourierCoeff
              (lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q *
              w.fourierCoeff (k - q)) •
          SmoothPeriodic.fourierChar k) y =
        ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
          ∑' ℓ₁ : Fin n → ℤ,
            ((dyadicBump j (freqToEuc k) : ℂ) *
              (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist * w).fourierCoeff k) *
              UnitAddTorus.mFourier k (torusMk y + shiftTorus j ℓ₁) := fun k hk => by
      have hne : dyadicBump j (freqToEuc k) ≠ 0 := (Finset.mem_filter.mp hk).2
      have hk_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc k‖ := by
        by_contra hle; push Not at hle; exact hne (dyadicBump_eq_zero_of_norm_le (by omega) hle)
      have hk_hi : ‖freqToEuc k‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
        by_contra hge; push Not at hge; exact hne (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
      have hrk := hrec_a k (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) j])
        (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) j])
      let L : MetivierSpace n r →L[ℂ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun f => (lpBlockSmooth ℓ f.toDist * w).fourierCoeff k
            map_add' := fun f g => by
              have hadd : lpBlockSmooth ℓ (f.toDist + g.toDist) * w =
                  lpBlockSmooth ℓ f.toDist * w + lpBlockSmooth ℓ g.toDist * w := by
                ext z; change (lpBlockSmooth ℓ (f.toDist + g.toDist) * w) z =
                  (lpBlockSmooth ℓ f.toDist * w + lpBlockSmooth ℓ g.toDist * w) z
                simp [map_add, SmoothPeriodic.mul_apply, SmoothPeriodic.add_apply]; ring
              change (lpBlockSmooth ℓ (f.toDist + g.toDist) * w).fourierCoeff k = _
              rw [hadd, SmoothPeriodic.fourierCoeff_add]
            map_smul' := fun c f => by
              have hsm : lpBlockSmooth ℓ (c • f.toDist) * w =
                  c • (lpBlockSmooth ℓ f.toDist * w) := by
                ext z; change (lpBlockSmooth ℓ (c • f.toDist) * w) z =
                  (c • (lpBlockSmooth ℓ f.toDist * w)) z
                simp [map_smul, SmoothPeriodic.mul_apply, SmoothPeriodic.smul_apply]; ring
              change (lpBlockSmooth ℓ (c • f.toDist) * w).fourierCoeff k = _
              rw [hsm, SmoothPeriodic.fourierCoeff_smul, RingHom.id_apply, smul_eq_mul] }
          (metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * ‖w.onTorus‖) fun f => by
            have h1 := norm_fourierCoeff_le_onTorus (lpBlockSmooth ℓ f.toDist * w) k
            have h2 : ‖(lpBlockSmooth ℓ f.toDist * w).onTorus‖ ≤
                ‖(lpBlockSmooth ℓ f.toDist).onTorus‖ * ‖w.onTorus‖ := by
              have : (lpBlockSmooth ℓ f.toDist * w).onTorus =
                  (lpBlockSmooth ℓ f.toDist).onTorus * w.onTorus := by
                ext t; obtain ⟨z, rfl⟩ := torusMk_surjective n t
                simp [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.mul_apply]
              rw [this]; exact norm_mul_le _ _
            exact (h1.trans (h2.trans (mul_le_mul_of_nonneg_right (hblk_bd f) (norm_nonneg _))))
              |>.trans_eq (by ring)
      have hconv : ∑ q ∈ freqBox n (lpFreqBound ℓ),
            SmoothPeriodic.fourierCoeff
              (lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q *
              w.fourierCoeff (k - q) =
          L ((symConj a).val ((2 * Real.pi) • freqToEuc k)) := by
        change _ = (lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist *
          w).fourierCoeff k
        have hblk_sum : lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist =
            ∑ q ∈ freqBox n (lpFreqBound ℓ),
              SmoothPeriodic.fourierCoeff
                (lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q •
                SmoothPeriodic.fourierChar q := by
          apply (smoothFourierEquiv n).injective; ext q'
          change (lpBlockSmooth ℓ _).fourierCoeff q' =
            SmoothPeriodic.fourierCoeff (∑ q ∈ freqBox n (lpFreqBound ℓ), _) q'
          rw [fourierCoeff_finset_sum_smooth]
          simp_rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
          by_cases hq' : q' ∈ freqBox n (lpFreqBound ℓ)
          · rw [Finset.sum_eq_single q' (fun q _ hne => by simp [hne])
              (fun h => absurd hq' h)]; simp
          · rw [Finset.sum_eq_zero fun q hq => by
              have hne : q ≠ q' := fun h => hq' (h ▸ hq); simp [hne]]
            rw [fourierCoeff_lpBlockSmooth]
            have h0 : dyadicBump ℓ (freqToEuc q') = 0 := by
              by_contra hne; exact hq' (mem_freqBox_of_dyadicBump_ne_zero hne)
            simp [h0]
        have hmul_eq : lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist * w =
            ∑ q ∈ freqBox n (lpFreqBound ℓ),
              SmoothPeriodic.fourierCoeff
                (lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q •
                (SmoothPeriodic.fourierChar q * w) := by
          conv_lhs => rw [hblk_sum]
          ext z
          change ((∑ q ∈ freqBox n (lpFreqBound ℓ),
              SmoothPeriodic.fourierCoeff
                (lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q •
                SmoothPeriodic.fourierChar q) * w) z =
            (∑ q ∈ freqBox n (lpFreqBound ℓ),
              SmoothPeriodic.fourierCoeff
                (lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc k)).toDist) q •
                (SmoothPeriodic.fourierChar q * w)) z
          rw [SmoothPeriodic.mul_apply, smoothPeriodic_finset_sum_apply,
            smoothPeriodic_finset_sum_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by
            simp [SmoothPeriodic.smul_apply, SmoothPeriodic.mul_apply]; ring
        rw [hmul_eq, fourierCoeff_finset_sum_smooth]
        refine Finset.sum_congr rfl fun q _ => by
          rw [SmoothPeriodic.fourierCoeff_smul, fourierCoeff_fourierChar_mul]
      rw [SmoothPeriodic.smul_apply, hconv, hrk,
        show (SmoothPeriodic.fourierChar k) y = UnitAddTorus.mFourier k (torusMk y) from by
          rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]]
      have hsum_t : Summable (fun ℓ₁ : Fin n → ℤ =>
          symExp ℓ₁ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff (symConj a) j ℓ₁) :=
        Summable.of_norm (by simpa only [norm_smul, norm_symExp, one_mul] using hsum_a)
      have hsm : L (((2 : ℝ) ^ ((j : ℝ) * m)) •
            ∑' ℓ₁, symExp ℓ₁ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff (symConj a) j ℓ₁) =
          ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
            L (∑' ℓ₁, symExp ℓ₁ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff (symConj a) j ℓ₁) :=
        ((L.restrictScalars ℝ).map_smul _ _).trans Complex.real_smul
      rw [hsm, ← (L.hasSum hsum_t.hasSum).tsum_eq]
      rw [show (dyadicBump j (freqToEuc k) : ℂ) *
            (((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) * ∑' ℓ₁, _) *
            UnitAddTorus.mFourier k (torusMk y) =
          ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
            (((dyadicBump j (freqToEuc k) : ℂ) * UnitAddTorus.mFourier k (torusMk y)) * ∑' ℓ₁, _) by
        ring]
      congr 1; rw [← tsum_mul_left]
      refine tsum_congr fun ℓ₁ => ?_
      rw [map_smul, smul_eq_mul]
      change _ * (symExp ℓ₁ (((2 : ℝ) ^ (-j)) • symFreqToEuc k) *
        (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist * w).fourierCoeff k) = _
      rw [← symExp_mul_mFourier j ℓ₁ k (torusMk y)]; ring
    rw [Finset.sum_congr rfl hk_term, ← Finset.mul_sum]; congr 1
    have hsum_k : ∀ k ∈ S, Summable (fun ℓ₁ : Fin n → ℤ =>
        ((dyadicBump j (freqToEuc k) : ℂ) *
          (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist * w).fourierCoeff k) *
          UnitAddTorus.mFourier k (torusMk y + shiftTorus j ℓ₁)) := fun k _ =>
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ₁ => by
        rw [norm_mul, norm_mul, show ‖UnitAddTorus.mFourier k _‖ = 1 by
          simp [UnitAddTorus.mFourier, fourier_apply], mul_one]
        have h1 := norm_fourierCoeff_le_onTorus
          (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist * w) k
        have h2 : ‖(lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist * w).onTorus‖ ≤
            metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) *
              ‖elemCoeff (symConj a) j ℓ₁‖ * ‖w.onTorus‖ := by
          have hm : (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist * w).onTorus =
              (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist).onTorus * w.onTorus := by
            ext t; obtain ⟨z, rfl⟩ := torusMk_surjective n t
            simp [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.mul_apply]
          rw [hm]
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hblk_bd _) (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)).trans_eq (by ring))
        (hsum_a.mul_left (‖(dyadicBump j (freqToEuc k) : ℂ)‖ *
          (metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * ‖w.onTorus‖))))
    rw [← Summable.tsum_finsetSum hsum_k]
    refine tsum_congr fun ℓ₁ => ?_
    set z : Torus n := torusMk y + shiftTorus j ℓ₁
    obtain ⟨u', hu'⟩ := torusMk_surjective n z
    rw [← hu']; unfold lpBlockFun; rw [SmoothPeriodic.onTorus_torusMk]
    simp only [lpBlockSmooth, LinearMap.coe_mk, AddHom.coe_mk]
    rw [smoothPeriodic_finset_sum_apply]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => by
      simp only [Finset.mem_filter, hk, true_and, not_not] at hnot
      simp [hnot]).trans ?_
    refine Finset.sum_congr rfl fun k _ => by
      rw [SmoothPeriodic.smul_apply, fourierCoeff_smoothToDist,
        show (SmoothPeriodic.fourierChar k) u' = UnitAddTorus.mFourier k (torusMk u') from by
          rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]]
  rw [hfun_eq, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
  have hcont_ℓ : ∀ ℓ₁ : Fin n → ℤ, Continuous (fun x : Torus n =>
      lpBlockFun j (smoothToDist n
        (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist * w)) (x + shiftTorus j ℓ₁)) :=
    fun ℓ₁ => (lpBlockFun_continuous j _).comp (continuous_id.add continuous_const)
  have hK0 : 0 ≤ lpUniformConst n * (metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r)) :=
    mul_nonneg (lpUniformConst_nonneg n)
      (mul_nonneg (metivierToBesovConst_pos n r).le (Real.rpow_nonneg zero_le_two _))
  have hpt_bd : ∀ (ℓ₁ : Fin n → ℤ) (x : Torus n),
      ‖lpBlockFun j (smoothToDist n
        (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist * w)) (x + shiftTorus j ℓ₁)‖ ≤
        (lpUniformConst n * (metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r)) * ‖w.onTorus‖) *
          ‖elemCoeff (symConj a) j ℓ₁‖ := fun ℓ₁ x => by
    have h1 := norm_lpBlockFun_mul_le j (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist) w
      (x + shiftTorus j ℓ₁)
    exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hblk_bd _)
      (lpUniformConst_nonneg n)) (norm_nonneg _))).trans_eq (by ring)
  have hmink := eLpNorm_tsum_countable_le hp hcont_ℓ fun x =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ₁ => hpt_bd ℓ₁ x)
      (hsum_a.mul_left _)
  have hterm_ℓ : ∀ ℓ₁ : Fin n → ℤ,
      eLpNorm (fun x => lpBlockFun j (smoothToDist n
        (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist * w)) (x + shiftTorus j ℓ₁)) p
        (torusMeasure n) ≤
        ENNReal.ofReal (lpUniformConst n * (metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r)) *
          ‖elemCoeff (symConj a) j ℓ₁‖) * eLpNorm w.onTorus p (torusMeasure n) := fun ℓ₁ => by
    rw [eLpNorm_translate_unitAddTorus (lpBlockFun_aestronglyMeasurable j _) _ p]
    have h1 := eLpNorm_lpBlock_smoothToDist_le hp j
      (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist * w)
    set Mℓ : ℝ := metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) *
      ‖elemCoeff (symConj a) j ℓ₁‖
    have hMℓ0 : 0 ≤ Mℓ := mul_nonneg (mul_nonneg (metivierToBesovConst_pos n r).le
      (Real.rpow_nonneg zero_le_two _)) (norm_nonneg _)
    have h2 := eLpNorm_mul_smooth_le (p := p)
      (lpBlockSmooth ℓ (elemCoeff (symConj a) j ℓ₁).toDist) w hMℓ0 (hblk_bd _)
    exact (h1.trans (mul_le_mul' le_rfl h2)).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (lpUniformConst_nonneg n)]; dsimp only [Mℓ]; ring_nf)
  have hsum_bd : ∑' ℓ₁ : Fin n → ℤ, ‖elemCoeff (symConj a) j ℓ₁‖ ≤ Da * Sbr := by
    have hpt : ∀ ℓ₁ : Fin n → ℤ,
        ‖elemCoeff (symConj a) j ℓ₁‖ ≤ Da * (symBracket ℓ₁) ^ (-(n + 2 : ℝ)) := fun ℓ₁ => by
      have hd := hdec.1 j hj ℓ₁
      have hpos_br : 0 < (symBracket ℓ₁) ^ (n + 2) := pow_pos (symBracket_pos ℓ₁) _
      rw [Real.rpow_neg (symBracket_pos ℓ₁).le, show ((n + 2 : ℝ)) = ((n + 2 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_br, mul_comm]
      simpa only [Da, mul_assoc] using hd
    exact (Summable.tsum_le_tsum hpt hsum_a (hbr_sum.mul_left Da)).trans_eq tsum_mul_left
  refine mul_le_mul' le_rfl (hmink.trans ((tsum_le_tsum hterm_ℓ).trans_eq ENNReal.tsum_mul_right))
    |>.trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hK0 (norm_nonneg _))
    (hsum_a.mul_left _), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, tsum_mul_left]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_bd hK0)
    (Real.rpow_pos_of_pos two_pos _).le).trans_eq (by dsimp only [C]; ring)

/-- Fourier-coefficient sum defining the formal adjoint `(T_a)^* v` at frequency `ξm`. -/
def paraAdjointCoeff {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (v : PeriodicDist n)
    (ξm : Freq n) : ℂ :=
  ∑ j ∈ Finset.Icc (2 : ℤ) (paraFreqCutoff ξm), (paraBlockAdjointSmooth a j v).fourierCoeff ξm

theorem paraAdjointCoeff_eq_sum_of_ge {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    (v : PeriodicDist n) (ξm : Freq n) {J : ℤ} (hJ : paraFreqCutoff ξm ≤ J) :
    paraAdjointCoeff a v ξm =
      ∑ j ∈ Finset.Icc (2 : ℤ) J, (paraBlockAdjointSmooth a j v).fourierCoeff ξm := by
  unfold paraAdjointCoeff
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hJ) fun j hj hnot => ?_
  simp only [Finset.mem_Icc] at hj hnot
  have hjgt : paraFreqCutoff ξm < j := by omega
  refine fourierCoeff_adjLowOpSmooth_eq_zero_of_le a (j - 2) j v ?_
  lift j to ℕ using (by omega)
  have h1 : (12 / 5 : ℝ) * ‖freqToEuc ξm‖ ≤ (j : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by unfold paraFreqCutoff at hjgt; omega :
      Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc ξm‖) ≤ j))
  have h2 : (j : ℝ) ≤ (2 : ℝ) ^ (j : ℤ) := by
    rw [zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  linarith

/-- Polynomial growth of `paraAdjointCoeff a v`, constructing `(T_a)^* v ∈ 𝒟'(𝕋ⁿ)`. -/
theorem paraAdjointCoeff_growth {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (v : PeriodicDist n) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ξm : Freq n,
      ‖paraAdjointCoeff a v ξm‖ ≤ C * (freqBracket ξm) ^ N := by
  obtain ⟨Nv, Cv, hCv0, hvb⟩ := (PeriodicDist.fourierCoeff n v).growth'
  obtain ⟨Ma, hMa0, hMa⟩ := a.deriv_bound 0
  have hL0 : 0 ≤ lpUniformConst n * ‖metivierToContinuous n hr‖ :=
    mul_nonneg (lpUniformConst_nonneg n) (ContinuousLinearMap.opNorm_nonneg _)
  set mNat : ℕ := Nat.ceil (max 0 m) + 1
  set N : ℕ := Nv + n + mNat + 2
  set C1 : ℝ := (lpUniformConst n * ‖metivierToContinuous n hr‖) * (Ma * Cv *
    ((9 : ℝ) ^ n * (8 : ℝ) ^ Nv * (32 * Real.pi) ^ mNat))
  have hC1_nn : 0 ≤ C1 := mul_nonneg hL0 (by positivity [hMa0, hCv0])
  refine ⟨N, 4 * C1, by positivity [hC1_nn], fun ξm => ?_⟩
  unfold paraAdjointCoeff
  -- At most 4 values of `j ∈ Icc 2 (paraFreqCutoff ξm)` have `dyadicBump j ξm ≠ 0`.
  have hterm : ∀ j ∈ Finset.Icc (2 : ℤ) (paraFreqCutoff ξm),
      ‖(paraBlockAdjointSmooth a j v).fourierCoeff ξm‖ ≤
        if (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc ξm‖ ∧
            ‖freqToEuc ξm‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j then
          C1 * (freqBracket ξm) ^ N
        else 0 := fun j hj => by
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    split_ifs with hband
    · rw [fourierCoeff_paraBlockAdjointSmooth a hj2, norm_mul]
      have hdb_le1 : ‖(dyadicBump j (freqToEuc ξm) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dyadicBump_nonneg j _)]
        exact dyadicBump_le_one j _
      have hbr_ge1 : (1 : ℝ) ≤ freqBracket ξm := by
        unfold freqBracket; exact Real.one_le_sqrt.mpr (by linarith [freqNormSq_nonneg ξm])
      have h2j_le : (2 : ℝ) ^ j ≤ (4 / 3 : ℝ) * freqBracket ξm := by
        have hle_br := norm_freqToEuc_le_freqBracket ξm
        linarith [hband.1]
      -- Bound `‖(symConj a).val (2π ξm)‖ ≤ Ma * (eucBracket (2π ξm)) ^ m`.
      have h2pi_ge : (1 / 2 : ℝ) ≤ ‖(2 * Real.pi) • freqToEuc ξm‖ := by
        have h2j4 : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
            _ ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two hj2
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        nlinarith [Real.two_le_pi, hband.1]
      have ha_norm : ‖(symConj a).val ((2 * Real.pi) • freqToEuc ξm)‖ ≤
          Ma * (32 * Real.pi) ^ mNat * (freqBracket ξm) ^ mNat := by
        have h0 := hMa ((2 * Real.pi) • freqToEuc ξm) h2pi_ge
        rw [Nat.cast_zero, zero_sub, norm_iteratedFDeriv_zero] at h0
        have heq_conj : ‖(symConj a).val ((2 * Real.pi) • freqToEuc ξm)‖ =
            ‖a.val ((2 * Real.pi) • freqToEuc ξm)‖ := norm_metivierConj _
        rw [heq_conj]
        have hpos_br := eucBracket_pos ((2 * Real.pi) • freqToEuc ξm)
        have hle_ma : ‖a.val ((2 * Real.pi) • freqToEuc ξm)‖ ≤
            Ma * (eucBracket ((2 * Real.pi) • freqToEuc ξm)) ^ m := by
          rw [Real.rpow_neg hpos_br.le, ← div_eq_inv_mul,
            div_le_iff₀ (Real.rpow_pos_of_pos hpos_br m)] at h0
          exact h0
        have hbr_ge1' : (1 : ℝ) ≤ eucBracket ((2 * Real.pi) • freqToEuc ξm) := by
          unfold eucBracket
          exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖(2 * Real.pi) • freqToEuc ξm‖])
        have hm_le : m ≤ (mNat : ℝ) := by
          have : max 0 m ≤ (Nat.ceil (max 0 m) : ℝ) := Nat.le_ceil _
          have : m ≤ max 0 m := le_max_right 0 m
          dsimp only [mNat]; push_cast; linarith
        have hpow1 : (eucBracket ((2 * Real.pi) • freqToEuc ξm)) ^ m ≤
            (eucBracket ((2 * Real.pi) • freqToEuc ξm)) ^ (mNat : ℕ) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hbr_ge1' hm_le
        have hbr_le :
            eucBracket ((2 * Real.pi) • freqToEuc ξm) ≤ 32 * Real.pi * freqBracket ξm := by
          have h1 : eucBracket ((2 * Real.pi) • freqToEuc ξm) ≤
              1 + ‖(2 * Real.pi) • freqToEuc ξm‖ := by
            unfold eucBracket
            refine (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ((2 * Real.pi) •
              freqToEuc ξm)])).trans_eq (Real.sqrt_sq (by positivity))
          rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
          have hle_br := norm_freqToEuc_le_freqBracket ξm
          nlinarith [Real.two_le_pi, hbr_ge1]
        have hpow2 : (eucBracket ((2 * Real.pi) • freqToEuc ξm)) ^ mNat ≤
            (32 * Real.pi) ^ mNat * (freqBracket ξm) ^ mNat := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hpos_br.le hbr_le mNat
        exact (hle_ma.trans (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hMa0)).trans_eq (by ring)
      -- Bound each term in the `q`-sum and the cardinality of `freqBox n (lpFreqBound (j - 2))`.
      have hq_bd : ∀ q ∈ freqBox n (lpFreqBound (j - 2)),
          ‖SmoothPeriodic.fourierCoeff
              (lpLowSmooth (j - 2) ((symConj a).val ((2 * Real.pi) • freqToEuc ξm)).toDist) q *
              PeriodicDist.fourierCoeff n v (ξm - q)‖ ≤
            (lpUniformConst n * ‖metivierToContinuous n hr‖ *
              (Ma * (32 * Real.pi) ^ mNat * (freqBracket ξm) ^ mNat)) *
              (Cv * ((8 : ℝ) ^ Nv * (freqBracket ξm) ^ Nv)) := fun q _ => by
        by_cases hq0 : dyadicLowBump (j - 2) (freqToEuc q) = 0
        · rw [fourierCoeff_lpLowSmooth, hq0, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
          exact mul_nonneg (mul_nonneg hL0 (by positivity [hMa0, hbr_ge1]))
            (by positivity [hCv0, hbr_ge1])
        · rw [norm_mul]
          have hfc_a : ‖SmoothPeriodic.fourierCoeff
              (lpLowSmooth (j - 2) ((symConj a).val ((2 * Real.pi) • freqToEuc ξm)).toDist) q‖ ≤
              lpUniformConst n * ‖metivierToContinuous n hr‖ *
                (Ma * (32 * Real.pi) ^ mNat * (freqBracket ξm) ^ mNat) :=
            (norm_fourierCoeff_le_onTorus _ q).trans
              (((lpLowMetivierCLM n hr (j - 2)).le_opNorm _).trans
                ((mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (j - 2))
                  (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left ha_norm hL0)))
          have hq_lt : ‖freqToEuc q‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ (j - 2) := by
            by_contra hge; push Not at hge
            exact hq0 (dyadicLowBump_eq_zero_of_norm_ge (by omega) hge)
          have h2sub : (2 : ℝ) ^ (j - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ j := by
            rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
          have hbr_sub : freqBracket (ξm - q) ≤ 8 * freqBracket ξm := by
            have h1 : freqBracket (ξm - q) ≤ 1 + ‖freqToEuc (ξm - q)‖ := by
              rw [← freqNorm_eq_norm_freqToEuc]; unfold freqBracket freqNorm
              refine (Real.sqrt_le_sqrt (by
                rw [add_sq, one_pow, Real.sq_sqrt (freqNormSq_nonneg _)]
                linarith [Real.sqrt_nonneg (freqNormSq (ξm - q))])).trans_eq
                (Real.sqrt_sq (by positivity))
            have htri : ‖freqToEuc (ξm - q)‖ ≤ ‖freqToEuc ξm‖ + ‖freqToEuc q‖ := by
              have : freqToEuc (ξm - q) = freqToEuc ξm - freqToEuc q := by
                ext i; simp [freqToEuc, freqToReal]
              rw [this]; exact norm_sub_le _ _
            have hle_br := norm_freqToEuc_le_freqBracket ξm
            linarith [hband.1, hbr_ge1]
          have hv_bd : ‖PeriodicDist.fourierCoeff n v (ξm - q)‖ ≤
              Cv * ((8 : ℝ) ^ Nv * (freqBracket ξm) ^ Nv) :=
            (hvb (ξm - q)).trans (mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (freqBracket_pos _).le hbr_sub Nv).trans_eq (mul_pow _ _ _)) hCv0)
          exact mul_le_mul hfc_a hv_bd (norm_nonneg _)
            (mul_nonneg hL0 (by positivity [hMa0, hbr_ge1]))
      have hcard : ((freqBox n (lpFreqBound (j - 2))).card : ℝ) ≤
          (9 : ℝ) ^ n * (freqBracket ξm) ^ n := by
        have hc : (freqBox n (lpFreqBound (j - 2))).card = (2 * lpFreqBound (j - 2) + 1) ^ n := by
          have hI : (Finset.Icc (-(lpFreqBound (j - 2) : ℤ)) (lpFreqBound (j - 2) : ℤ)).card =
              2 * lpFreqBound (j - 2) + 1 := by rw [Int.card_Icc]; omega
          unfold freqBox; rw [Fintype.card_piFinset_const, hI]
        rw [hc, Nat.cast_pow]
        have hB : (2 * lpFreqBound (j - 2) + 1 : ℝ) ≤ 9 * freqBracket ξm := by
          unfold lpFreqBound
          have hj20 : ¬(j - 2 < 0) := by omega
          simp only [hj20, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega),
            zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
          linarith [h2j_le, hbr_ge1]
        exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hB) n).trans_eq (mul_pow _ _ _)
      have hsum_le := (norm_sum_le _ _).trans (Finset.sum_le_sum hq_bd)
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hpow_le : (freqBracket ξm) ^ n * ((freqBracket ξm) ^ mNat * (freqBracket ξm) ^ Nv) ≤
          (freqBracket ξm) ^ N := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hbr_ge1 (by omega)
      calc ‖(dyadicBump j (freqToEuc ξm) : ℂ)‖ * ‖∑ q ∈ freqBox n (lpFreqBound (j - 2)), _‖
          ≤ 1 * ((9 : ℝ) ^ n * (freqBracket ξm) ^ n *
              ((lpUniformConst n * ‖metivierToContinuous n hr‖ *
                (Ma * (32 * Real.pi) ^ mNat * (freqBracket ξm) ^ mNat)) *
                (Cv * ((8 : ℝ) ^ Nv * (freqBracket ξm) ^ Nv)))) :=
            mul_le_mul hdb_le1 (hsum_le.trans (mul_le_mul_of_nonneg_right hcard
              (mul_nonneg (mul_nonneg hL0 (by positivity [hMa0, hbr_ge1]))
                (by positivity [hCv0, hbr_ge1])))) (norm_nonneg _) zero_le_one
        _ = C1 * ((freqBracket ξm) ^ n * ((freqBracket ξm) ^ mNat * (freqBracket ξm) ^ Nv)) := by
            dsimp only [C1]; ring
        _ ≤ C1 * (freqBracket ξm) ^ N := mul_le_mul_of_nonneg_left hpow_le hC1_nn
    · have h0 : (paraBlockAdjointSmooth a j v).fourierCoeff ξm = 0 := by
        push Not at hband
        by_cases hle : ‖freqToEuc ξm‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ j
        · exact fourierCoeff_adjLowOpSmooth_eq_zero_of_le a (j - 2) j v hle
        · push Not at hle
          exact fourierCoeff_adjLowOpSmooth_eq_zero_of_ge a (j - 2) j v (hband hle)
      rw [h0, norm_zero]
  -- At most 4 integers `j` satisfy `(3/4) 2^j < ‖ξm‖ < (8/3) 2^j` (since `32/9 < 4`).
  let Jset : Finset ℤ := (Finset.Icc (2 : ℤ) (paraFreqCutoff ξm)).filter fun j =>
    (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc ξm‖ ∧ ‖freqToEuc ξm‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j
  have hcard_J : Jset.card ≤ 4 := by
    by_cases hne : Jset.Nonempty
    · let j0 := Jset.min' hne
      have hj0 : j0 ∈ Jset := Finset.min'_mem Jset hne
      have hj0_b := (Finset.mem_filter.mp hj0).2
      have hsub : Jset ⊆ Finset.Icc j0 (j0 + 3) := fun j hj => by
        rw [Finset.mem_Icc]
        refine ⟨Finset.min'_le Jset j hj, ?_⟩
        have hjb := (Finset.mem_filter.mp hj).2
        by_contra hgt; push Not at hgt
        have h4 : 16 * (2 : ℝ) ^ j0 ≤ (2 : ℝ) ^ j := by
          have : (2 : ℝ) ^ (j0 + 4) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two (by omega)
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
        linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) j0, hj0_b.2, hjb.1]
      exact (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc ‖∑ j ∈ Finset.Icc (2 : ℤ) (paraFreqCutoff ξm),
          (paraBlockAdjointSmooth a j v).fourierCoeff ξm‖
      ≤ ∑ j ∈ Finset.Icc (2 : ℤ) (paraFreqCutoff ξm),
          if (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc ξm‖ ∧
              ‖freqToEuc ξm‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j then
            C1 * (freqBracket ξm) ^ N
          else 0 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (Jset.card : ℝ) * (C1 * (freqBracket ξm) ^ N) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (C1 * (freqBracket ξm) ^ N) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_J)
          (mul_nonneg hC1_nn (pow_nonneg (freqBracket_pos ξm).le _))
    _ = 4 * C1 * (freqBracket ξm) ^ N := by ring

/-- Formal `L^2(𝕋ⁿ)` adjoint `(T_a)^* : PeriodicDist n →ₗ[ℂ] PeriodicDist n` of `paraOp hr a`. -/
def paraAdjoint {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r) :
    PeriodicDist n →ₗ[ℂ] PeriodicDist n where
  toFun v := (PeriodicDist.distFourierEquiv n).symm
    ⟨paraAdjointCoeff a v, paraAdjointCoeff_growth hr a v⟩
  map_add' u v := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
    simp only [map_add, LinearEquiv.apply_symm_apply]
    change paraAdjointCoeff a (u + v) ξm = paraAdjointCoeff a u ξm + paraAdjointCoeff a v ξm
    unfold paraAdjointCoeff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [fourierCoeff_paraBlockAdjointSmooth a hj2, fourierCoeff_paraBlockAdjointSmooth a hj2,
      fourierCoeff_paraBlockAdjointSmooth a hj2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun q _ => by
      change _ * (PeriodicDist.fourierCoeff n u (ξm - q) +
        PeriodicDist.fourierCoeff n v (ξm - q)) = _
      ring
  map_smul' c v := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
    simp only [map_smul, LinearEquiv.apply_symm_apply, RingHom.id_apply]
    change paraAdjointCoeff a (c • v) ξm = c * paraAdjointCoeff a v ξm
    unfold paraAdjointCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [fourierCoeff_paraBlockAdjointSmooth a hj2, fourierCoeff_paraBlockAdjointSmooth a hj2,
      mul_left_comm c (dyadicBump j (freqToEuc ξm) : ℂ)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    change _ * (c * PeriodicDist.fourierCoeff n v (ξm - q)) =
      c * (_ * PeriodicDist.fourierCoeff n v (ξm - q))
    ring

theorem fourierCoeff_paraAdjoint {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (v : PeriodicDist n) (ξm : Freq n) :
    PeriodicDist.fourierCoeff n (paraAdjoint hr a v) ξm = paraAdjointCoeff a v ξm := by
  change (PeriodicDist.distFourierEquiv n (paraAdjoint hr a v)) ξm = _
  simp only [paraAdjoint, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]; rfl

/-- Exact full Parseval `L^2(𝕋ⁿ)` adjoint identity on `SmoothPeriodic n`:
`∑' ξ, (T_a u)^(ξ) * star (v^(ξ)) = ∑' k, u^(k) * star (((T_a)^* v)^(k))`
for every `u, v : SmoothPeriodic n` (both sides converge absolutely via rapid decay). -/
theorem tsum_fourierCoeff_paraOp_mul_star_eq {n : ℕ} {m r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m r) (u v : SmoothPeriodic n) :
    ∑' ξ : Freq n,
      PeriodicDist.fourierCoeff n (paraOp hr a (smoothToDist n u)) ξ * star (v.fourierCoeff ξ) =
    ∑' k : Freq n,
      u.fourierCoeff k *
        star (PeriodicDist.fourierCoeff n (paraAdjoint hr a (smoothToDist n v)) k) := by
  -- Both sides equal `∑' j : ℕ, ∫ t, (paraBlockSmooth a (j + 2) u)(t) * star (v(t))`!
  -- First, establish summability of the `(j, k)` double sum for both sides using rapid decay.
  have hblk_parseval : ∀ j : ℕ,
      ∑' ξ : Freq n, (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).fourierCoeff ξ *
          star (v.fourierCoeff ξ) =
      ∑' k : Freq n, u.fourierCoeff k *
          star ((paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).fourierCoeff k) :=
    fun j => by
    have hj : (2 : ℤ) ≤ (j : ℤ) + 2 := by omega
    have hL : ∑' ξ : Freq n, (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).fourierCoeff ξ *
          star (v.fourierCoeff ξ) =
        ∫ t : Torus n, (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).onTorus t *
          star (v.onTorus t) ∂(torusMeasure n) := by
      have hfin : ∀ ξ ∉ freqBox n (lpFreqBound ((j : ℤ) + 4)),
          (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).fourierCoeff ξ = 0 :=
        fun ξ hnot => by
        refine fourierCoeff_paraBlockSmooth_eq_zero_of_ge a _ ?_
        by_contra hlt; push Not at hlt
        apply hnot
        simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hi : |(ξ i : ℝ)| ≤ ‖freqToEuc ξ‖ := by
          simpa [freqToEuc, freqToReal, Real.norm_eq_abs] using PiLp.norm_apply_le (freqToEuc ξ) i
        have hB : 3 * (2 : ℝ) ^ ((j : ℤ) + 2) ≤ (lpFreqBound ((j : ℤ) + 4) : ℝ) := by
          unfold lpFreqBound
          have hnn : ¬((j : ℤ) + 4 < 0) := by omega
          simp only [hnn, ↓reduceIte]; push_cast
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega),
            show (2 : ℝ) ^ ((j : ℤ) + 4) = 4 * (2 : ℝ) ^ ((j : ℤ) + 2) by
              rw [show (j : ℤ) + 4 = ((j : ℤ) + 2) + 2 by omega,
                zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring]
          linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) ((j : ℤ) + 2)]
        have habs : |(ξ i : ℝ)| ≤ (lpFreqBound ((j : ℤ) + 4) : ℝ) := by linarith
        rw [abs_le] at habs; exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
      rw [tsum_eq_sum fun ξ hnot => by rw [hfin ξ hnot, zero_mul]]
      have hre : paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u) =
          ∑ ξ ∈ freqBox n (lpFreqBound ((j : ℤ) + 4)),
            (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).fourierCoeff ξ •
              SmoothPeriodic.fourierChar ξ := by
        apply (smoothFourierEquiv n).injective; ext ξ'
        change (paraBlockSmooth a ((j : ℤ) + 2) _).fourierCoeff ξ' =
          SmoothPeriodic.fourierCoeff (∑ ξ ∈ freqBox n (lpFreqBound ((j : ℤ) + 4)), _) ξ'
        rw [fourierCoeff_finset_sum_smooth]
        simp_rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
        by_cases hξ' : ξ' ∈ freqBox n (lpFreqBound ((j : ℤ) + 4))
        · rw [Finset.sum_eq_single ξ' (fun ξ _ hne => by simp [hne]) (fun h => absurd hξ' h)]; simp
        · rw [Finset.sum_eq_zero fun ξ hξ => by
            have hne : ξ ≠ ξ' := fun h => hξ' (h ▸ hξ); simp [hne], hfin ξ' hξ']
      conv_rhs => rw [hre]
      have hfun : (fun t : Torus n =>
          (∑ ξ ∈ freqBox n (lpFreqBound ((j : ℤ) + 4)),
            (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).fourierCoeff ξ •
              SmoothPeriodic.fourierChar ξ).onTorus t * star (v.onTorus t)) =
          fun t => ∑ ξ ∈ freqBox n (lpFreqBound ((j : ℤ) + 4)),
            (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).fourierCoeff ξ *
              (UnitAddTorus.mFourier ξ t * star (v.onTorus t)) := by
        ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
        rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ξ _ => by
          rw [SmoothPeriodic.smul_apply,
            show (SmoothPeriodic.fourierChar ξ) y = UnitAddTorus.mFourier ξ (torusMk y) from by
              rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]]; ring
      rw [hfun, integral_finset_sum_torus _ (fun ξ t =>
          (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).fourierCoeff ξ *
            (UnitAddTorus.mFourier ξ t * star (v.onTorus t)))
        fun ξ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [integral_const_mul]; congr 1
      unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [smul_eq_mul, map_mul, ← Complex.star_def]
      have hconj : star (UnitAddTorus.mFourier (-ξ) t) = UnitAddTorus.mFourier ξ t := by
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [hconj]
    have hR : ∑' k : Freq n, u.fourierCoeff k *
          star ((paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).fourierCoeff k) =
        ∫ t : Torus n, u.onTorus t *
          star ((paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).onTorus t)
          ∂(torusMeasure n) := by
      have hfin : ∀ k ∉ freqBox n (lpFreqBound ((j : ℤ) + 2)),
          (paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).fourierCoeff k = 0 :=
        fun k hnot => by
        rw [fourierCoeff_paraBlockAdjointSmooth a hj]
        have h0 : dyadicBump ((j : ℤ) + 2) (freqToEuc k) = 0 := by
          by_contra hne; exact hnot (mem_freqBox_of_dyadicBump_ne_zero hne)
        simp [h0]
      rw [tsum_eq_sum fun k hnot => by rw [hfin k hnot, star_zero, mul_zero]]
      have hfun : (fun t : Torus n => u.onTorus t *
          star ((paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).onTorus t)) =
          fun t => ∑ k ∈ freqBox n (lpFreqBound ((j : ℤ) + 2)),
            star ((paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).fourierCoeff k) *
              (u.onTorus t * star (UnitAddTorus.mFourier k t)) := by
        ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
        conv_lhs => unfold paraBlockAdjointSmooth adjLowOpSmooth; simp only [hj, ↓reduceIte]
        rw [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.onTorus_torusMk,
          smoothPeriodic_finset_sum_apply, star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [SmoothPeriodic.smul_apply,
          show (SmoothPeriodic.fourierChar k) y = UnitAddTorus.mFourier k (torusMk y) from by
            rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus],
          ← fourierCoeff_paraBlockAdjointSmooth a hj, star_mul']
        ring
      rw [hfun, integral_finset_sum_torus _ (fun k t =>
          star ((paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).fourierCoeff k) *
            (u.onTorus t * star (UnitAddTorus.mFourier k t)))
        fun k _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, mul_comm]; congr 1
      unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      have hconj : star (UnitAddTorus.mFourier k t) = UnitAddTorus.mFourier (-k) t := by
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [hconj, smul_eq_mul, mul_comm]
    rw [hL, hR]; exact torusInner_paraBlockSmooth_eq a hj u v
  -- Exchange `∑' ξ` and `∑' j` on BOTH sides via absolute summability of the `(j, ξ)` product!
  obtain ⟨Ca, hCa0, hCa_adj⟩ := exists_eLpNorm_adjLowOp_le hr a
  set mNat : ℕ := Nat.ceil (max 0 m) + 1
  set Ndec : ℕ := mNat + 1 + (n + 1)
  have hm_le : m ≤ (mNat : ℝ) := by
    have h1 : max 0 m ≤ (Nat.ceil (max 0 m) : ℝ) := Nat.le_ceil _
    have h2 : m ≤ max 0 m := le_max_right 0 m
    dsimp only [mNat]; push_cast; linarith
  have h2m_bd : ∀ (j : ℕ), (2 : ℝ) ^ ((((j : ℤ) + 2 : ℤ) : ℝ) * m) ≤
      (4 : ℝ) ^ mNat * ((2 : ℝ) ^ j) ^ mNat := fun j => by
    have h1 : (2 : ℝ) ^ ((((j : ℤ) + 2 : ℤ) : ℝ) * m) ≤
        (2 : ℝ) ^ ((((j : ℤ) + 2 : ℤ) : ℝ) * (mNat : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left hm_le (by positivity))
    refine h1.trans_eq ?_
    rw [show ((((j : ℤ) + 2 : ℤ) : ℝ) * (mNat : ℝ)) =
        (((j + 2) * mNat : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, show (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j by
        rw [pow_add]; norm_num; ring, mul_pow]
  have hmaj_sum : Summable (fun p : ℕ × Freq n =>
      (1 / 2 : ℝ) ^ p.1 * ((freqBracket p.2) ^ (n + 1))⁻¹) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_of_nonneg
      (summable_freqBracket_inv_pow_succ n) (fun _ => by positivity)
      (fun m' => inv_nonneg.mpr (pow_nonneg (freqBracket_pos m').le _))
  -- Shared `(j, ξ)` product bound helper: combines `K * 4^mNat * ⟨ξ⟩^mNat` with rapid decay of `w`.
  have hprod_bound : ∀ {K Cw : ℝ} (hK0 : 0 ≤ K) (hCw0 : 0 ≤ Cw) (w : SmoothPeriodic n)
      (hwb : ∀ ξ : Freq n, (freqBracket ξ) ^ Ndec * ‖w.fourierCoeff ξ‖ ≤ Cw)
      {j : ℕ} {ξ : Freq n} (hlt : (2 : ℝ) ^ j < freqBracket ξ) {z : ℂ}
      (hz : ‖z‖ ≤ K * (2 : ℝ) ^ ((((j : ℤ) + 2 : ℤ) : ℝ) * m)),
      ‖z‖ * ‖w.fourierCoeff ξ‖ ≤
        (K * (4 : ℝ) ^ mNat * Cw) * ((1 / 2 : ℝ) ^ j * ((freqBracket ξ) ^ (n + 1))⁻¹) := by
    intro K Cw hK0 hCw0 w hwb j ξ hlt z hz
    have hbr_pos := freqBracket_pos ξ
    have hz' : ‖z‖ ≤ K * (4 : ℝ) ^ mNat * (freqBracket ξ) ^ mNat :=
      hz.trans ((mul_le_mul_of_nonneg_left ((h2m_bd j).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hlt.le mNat) (by positivity))) hK0).trans_eq (by ring))
    have hw_bd : ‖w.fourierCoeff ξ‖ ≤
        Cw * ((freqBracket ξ) ^ mNat)⁻¹ * (freqBracket ξ)⁻¹ *
          ((freqBracket ξ) ^ (n + 1))⁻¹ := by
      have hw0 : (freqBracket ξ) ^ Ndec * ‖w.fourierCoeff ξ‖ ≤ Cw := hwb ξ
      have hfac : (freqBracket ξ) ^ Ndec =
          (freqBracket ξ) ^ mNat * freqBracket ξ * (freqBracket ξ) ^ (n + 1) := by
        dsimp only [Ndec]; rw [pow_add, pow_add, pow_one]
      rw [hfac] at hw0
      rw [← le_div_iff₀' (by positivity), div_eq_mul_inv, mul_inv, mul_inv] at hw0
      exact hw0.trans_eq (by ring)
    have hinv_j : (freqBracket ξ)⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
      rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) hlt.le
    calc ‖z‖ * ‖w.fourierCoeff ξ‖
        ≤ (K * (4 : ℝ) ^ mNat * (freqBracket ξ) ^ mNat) *
            (Cw * ((freqBracket ξ) ^ mNat)⁻¹ * (freqBracket ξ)⁻¹ *
              ((freqBracket ξ) ^ (n + 1))⁻¹) :=
          mul_le_mul hz' hw_bd (norm_nonneg _) (by positivity [hK0])
      _ = (K * (4 : ℝ) ^ mNat * Cw) *
            (((freqBracket ξ) ^ mNat * ((freqBracket ξ) ^ mNat)⁻¹) *
              ((freqBracket ξ)⁻¹ * ((freqBracket ξ) ^ (n + 1))⁻¹)) := by ring
      _ = (K * (4 : ℝ) ^ mNat * Cw) * ((freqBracket ξ)⁻¹ * ((freqBracket ξ) ^ (n + 1))⁻¹) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ hbr_pos.ne'), one_mul]
      _ ≤ (K * (4 : ℝ) ^ mNat * Cw) * ((1 / 2 : ℝ) ^ j * ((freqBracket ξ) ^ (n + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_j
            (inv_nonneg.mpr (pow_nonneg hbr_pos.le _))) (by positivity [hK0, hCw0])
  have hsum_L : Summable (fun p : ℕ × Freq n =>
      (paraBlockSmooth a ((p.1 : ℤ) + 2) (smoothToDist n u)).fourierCoeff p.2 *
        star (v.fourierCoeff p.2)) := by
    obtain ⟨Cv, hCv0, hvb⟩ := (smoothFourierEquiv n v).decay Ndec
    set KL : ℝ := paraBlockConst n m hr * symbolSeminorm (n + 2) a *
      (lpUniformConst n * ‖u.onTorus‖)
    have hKL0 : 0 ≤ KL := mul_nonneg (mul_nonneg (paraBlockConst_nonneg n m hr)
      (symbolSeminorm_nonneg _ a)) (mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg _))
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      (hmaj_sum.mul_left (KL * (4 : ℝ) ^ mNat * Cv)))
    rcases p with ⟨j, ξ⟩
    by_cases hlt : (2 : ℝ) ^ j < freqBracket ξ
    · rw [norm_mul, norm_star]
      have hpb_inf := eLpNorm_paraBlock_le hr (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) a
        (by omega : (2 : ℤ) ≤ (j : ℤ) + 2) (smoothToDist n u)
      have hlp_inf := eLpNorm_lpBlock_smoothToDist_le (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞))
        ((j : ℤ) + 2) u
      change eLpNorm (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).onTorus (∞ : ℝ≥0∞)
          (torusMeasure n) ≤ _ * eLpNorm (lpBlockSmooth ((j : ℤ) + 2) (smoothToDist n u)).onTorus
          (∞ : ℝ≥0∞) (torusMeasure n) at hpb_inf
      change eLpNorm (lpBlockSmooth ((j : ℤ) + 2) (smoothToDist n u)).onTorus (∞ : ℝ≥0∞)
          (torusMeasure n) ≤ _ * eLpNorm u.onTorus (∞ : ℝ≥0∞) (torusMeasure n) at hlp_inf
      rw [eLpNorm_top_continuousMap_eq, eLpNorm_top_continuousMap_eq] at hpb_inf hlp_inf
      have hpb_comb : ENNReal.ofReal ‖(paraBlockSmooth a ((j : ℤ) + 2)
            (smoothToDist n u)).onTorus‖ ≤
          ENNReal.ofReal (KL * (2 : ℝ) ^ ((((j : ℤ) + 2 : ℤ) : ℝ) * m)) := by
        have hpa0 : 0 ≤ paraBlockConst n m hr * symbolSeminorm (n + 2) a *
            (2 : ℝ) ^ ((((j : ℤ) + 2 : ℤ) : ℝ) * m) :=
          mul_nonneg (mul_nonneg (paraBlockConst_nonneg n m hr) (symbolSeminorm_nonneg _ a))
            (Real.rpow_nonneg zero_le_two _)
        refine (hpb_inf.trans (mul_le_mul' le_rfl hlp_inf)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (lpUniformConst_nonneg n), ← ENNReal.ofReal_mul hpa0]
        congr 1; dsimp only [KL]; ring
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpb_comb
      rw [ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.toReal_ofReal (mul_nonneg hKL0 (Real.rpow_nonneg zero_le_two _))] at htr
      exact hprod_bound hKL0 hCv0 v hvb hlt ((norm_fourierCoeff_le_onTorus _ ξ).trans htr)
    · push Not at hlt
      have h0 : (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).fourierCoeff ξ = 0 :=
        fourierCoeff_paraBlockSmooth_eq_zero_of_le a _ (by
          have hle_br := norm_freqToEuc_le_freqBracket ξ
          have h2j2 : (2 : ℝ) ^ ((j : ℤ) + 2) = 4 * (2 : ℝ) ^ j := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; norm_num; ring
          linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j])
      rw [h0, zero_mul, norm_zero]
      exact mul_nonneg (by positivity [hKL0, hCv0])
        (mul_nonneg (by positivity) (inv_nonneg.mpr (pow_nonneg (freqBracket_pos ξ).le _)))
  have hsum_R : Summable (fun p : ℕ × Freq n =>
      u.fourierCoeff p.2 *
        star ((paraBlockAdjointSmooth a ((p.1 : ℤ) + 2) (smoothToDist n v)).fourierCoeff p.2)) := by
    obtain ⟨Cu, hCu0, hub⟩ := (smoothFourierEquiv n u).decay Ndec
    set KR : ℝ := Ca * ‖v.onTorus‖
    have hKR0 : 0 ≤ KR := mul_nonneg hCa0 (norm_nonneg _)
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      (hmaj_sum.mul_left (KR * (4 : ℝ) ^ mNat * Cu)))
    rcases p with ⟨j, k⟩
    by_cases hlt : (2 : ℝ) ^ j < freqBracket k
    · rw [norm_mul, norm_star, mul_comm]
      have hadj_inf := hCa_adj (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) (((j : ℤ) + 2) - 2)
        (by omega : (2 : ℤ) ≤ (j : ℤ) + 2) v
      rw [eLpNorm_top_continuousMap_eq, eLpNorm_top_continuousMap_eq,
        ← ENNReal.ofReal_mul (mul_nonneg hCa0 (Real.rpow_nonneg zero_le_two _))] at hadj_inf
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hadj_inf
      rw [ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hCa0 (Real.rpow_nonneg zero_le_two _))
          (norm_nonneg _))] at htr
      have htr' : ‖(paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).onTorus‖ ≤
          KR * (2 : ℝ) ^ ((((j : ℤ) + 2 : ℤ) : ℝ) * m) :=
        htr.trans_eq (by dsimp only [KR]; ring)
      exact hprod_bound hKR0 hCu0 u hub hlt ((norm_fourierCoeff_le_onTorus _ k).trans htr')
    · push Not at hlt
      have h0 : (paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).fourierCoeff k = 0 :=
        fourierCoeff_adjLowOpSmooth_eq_zero_of_le a _ _ _ (by
          have hle_br := norm_freqToEuc_le_freqBracket k
          have h2j2 : (2 : ℝ) ^ ((j : ℤ) + 2) = 4 * (2 : ℝ) ^ j := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; norm_num; ring
          linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j])
      rw [h0, star_zero, mul_zero, norm_zero]
      exact mul_nonneg (by positivity [hKR0, hCu0])
        (mul_nonneg (by positivity) (inv_nonneg.mpr (pow_nonneg (freqBracket_pos k).le _)))
  have hvan : ∀ (ξ : Freq n) (j : ℕ), paraFreqCutoff ξ < (j : ℤ) + 2 →
      (paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).fourierCoeff ξ = 0 :=
    fun ξ j hjgt => by
      unfold paraBlockAdjointSmooth
      refine fourierCoeff_adjLowOpSmooth_eq_zero_of_le a _ _ _ ?_
      have h1 : (12 / 5 : ℝ) * ‖freqToEuc ξ‖ ≤ ((j + 2 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by unfold paraFreqCutoff at hjgt; omega :
          Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc ξ‖) ≤ j + 2))
      have h2 : ((j + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((j : ℤ) + 2) := by
        rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by omega, zpow_natCast]
        exact_mod_cast (Nat.lt_two_pow_self (n := j + 2)).le
      linarith
  have hfiber_L : ∀ ξ : Freq n,
      PeriodicDist.fourierCoeff n (paraOp hr a (smoothToDist n u)) ξ * star (v.fourierCoeff ξ) =
        ∑' j : ℕ, (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).fourierCoeff ξ *
          star (v.fourierCoeff ξ) := fun ξ => by
    rw [fourierCoeff_paraOp, tsum_mul_right]; congr 1; unfold paraOpCoeff
    set Nξ : ℕ := (paraFreqCutoff ξ - 1).toNat
    have hcut2 : (2 : ℤ) ≤ paraFreqCutoff ξ := by unfold paraFreqCutoff; omega
    rw [tsum_eq_sum (s := Finset.range Nξ) fun j hj =>
      fourierCoeff_paraBlockSmooth_eq_zero_of_gt_cutoff a _
        (by simp only [Finset.mem_range, not_lt] at hj; dsimp only [Nξ] at hj; omega)]
    symm
    exact Finset.sum_bij (fun j _ => (j : ℤ) + 2)
      (fun j hj => by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h => by omega)
      (fun k hk => ⟨(k - 2).toNat, by simp only [Finset.mem_Icc] at hk; simp; omega,
        by simp only [Finset.mem_Icc] at hk; omega⟩) (fun _ _ => rfl)
  have hfiber_R : ∀ k : Freq n,
      u.fourierCoeff k *
          star (PeriodicDist.fourierCoeff n (paraAdjoint hr a (smoothToDist n v)) k) =
        ∑' j : ℕ, u.fourierCoeff k *
          star ((paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).fourierCoeff k) :=
    fun k => by
      rw [fourierCoeff_paraAdjoint, tsum_mul_left]; congr 1; unfold paraAdjointCoeff; rw [star_sum]
      set Nk : ℕ := (paraFreqCutoff k - 1).toNat
      have hcut2 : (2 : ℤ) ≤ paraFreqCutoff k := by unfold paraFreqCutoff; omega
      rw [tsum_eq_sum (s := Finset.range Nk) fun j hj => by
        rw [hvan k j (by simp only [Finset.mem_range, not_lt] at hj; dsimp only [Nk] at hj; omega),
          star_zero]]
      symm
      exact Finset.sum_bij (fun j _ => (j : ℤ) + 2)
        (fun j hj => by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h => by omega)
        (fun m' hm' => ⟨(m' - 2).toNat, by simp only [Finset.mem_Icc] at hm'; simp; omega,
          by simp only [Finset.mem_Icc] at hm'; omega⟩) (fun _ _ => rfl)
  simp_rw [hfiber_L, hfiber_R]
  have hL_comm := Summable.tsum_comm (f := fun (j : ℕ) (ξ : Freq n) =>
    (paraBlockSmooth a ((j : ℤ) + 2) (smoothToDist n u)).fourierCoeff ξ *
      star (v.fourierCoeff ξ)) hsum_L
  have hR_comm := (Summable.tsum_comm (f := fun (j : ℕ) (k : Freq n) =>
    u.fourierCoeff k *
      star ((paraBlockAdjointSmooth a ((j : ℤ) + 2) (smoothToDist n v)).fourierCoeff k))
    hsum_R).symm
  rw [hL_comm, tsum_congr hblk_parseval, ← hR_comm]

end AdjointCore

end BotgeAnalysis3Lean.Paradifferential
