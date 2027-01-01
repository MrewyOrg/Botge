/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.MatrixSquareRoot
public import BotgeAnalysis3Lean.Frontiers.MatrixEllipticSystems

/-!
# Sobolev Paradifferential Pairing, Smoothing Remainders, and Commutators

Analytical building blocks for **Theorem 5.2** (`thm:book-garding-coercivity`) of Analysis Book
Three (valid for all `r > 0`):

* `matParaOpSobolevCLM`: bounded realization `(H^s)^N →L[ℂ] (H^{s - m})^N` of `matParaOp`.
* `vecSobolevPairing`: continuous `H^s`–`H^{-s}` duality pairing extending `inner ℂ` at `s = 0`,
  plus density-extended Parseval duality `vecSobolevPairing_matParaOp_eq`.
* `compactFourierSupport_sobolevCLM`: universal smoothing upgrade for any linear map whose output
  Fourier coefficients vanish outside a bounded ball.
* `paraOp_besselSymbol_sub_besselPotential_smooth`: `T_{⟨ξ⟩^s} - J^s` is smoothing
  (`H^{s₁} → H^{s₂}`).
* `matParaOp_compactSupport_smooth`: compact-in-`ξ` matrix symbols give smoothing operators.
* `matSymConjTranspose`, `matParaAdjoint_sub_conjTranspose_CLM`: `(T_A)^* - T_{A^H}` has order
  `m - min 1 r` on `(H^s)^N`.
* `besselLift_comm_matParaOp_CLM`: `[J^s, T_A]` has order `s + m - min 1 r` on `(H^σ)^N`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Matrix paradifferential operators on Hilbert Sobolev spaces `(H^s)^N` -/

/-- Bounded matrix paradifferential operator `(H^s)^N →L[ℂ] (H^{s - m})^N`. -/
def matParaOpSobolevCLM {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (A : MatrixSymbol n N m r) :
    VecSobolevHL2 n N s →L[ℂ] VecSobolevHL2 n N (s - m) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let toB : VecSobolevHL2 n N s →L[ℂ] VecBesovSpace n N s 2 2 :=
    ContinuousLinearMap.pi fun i =>
      (besovTwoTwoEquivSobolevH n s).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => SobolevH n s) i).comp
          (vecSobolevHL2Equiv n N s).toContinuousLinearMap)
  let fromB : VecBesovSpace n N (s - m) 2 2 →L[ℂ] VecSobolevHL2 n N (s - m) :=
    (vecSobolevHL2Equiv n N (s - m)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i =>
        (besovTwoTwoEquivSobolevH n (s - m)).toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : Fin N => BesovSpace n (s - m) 2 2) i))
  exact fromB.comp ((matParaOpBesovCLM hr s (p := 2) (q := 2) A).comp toB)

@[simp]
theorem matParaOpSobolevCLM_toDist {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (A : MatrixSymbol n N m r) (u : VecSobolevHL2 n N s) (i : Fin N) :
    (matParaOpSobolevCLM hr s A u i).toDist =
      matParaOp hr A (fun j => (u j).toDist) i := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  change (besovTwoTwoEquivSobolevH n (s - m)
    (matParaOpBesovCLM hr s (p := 2) (q := 2) A
      (fun j => (besovTwoTwoEquivSobolevH n s).symm (u j)) i)).toDist = _
  change (matParaOpBesovCLM hr s (p := 2) (q := 2) A
    (fun j => (besovTwoTwoEquivSobolevH n s).symm (u j)) i).toDist = _
  rw [matParaOpBesovCLM_toDist]; rfl

/-- Bounded matrix formal adjoint `(H^s)^N →L[ℂ] (H^{s - m})^N`, realized as
`T_{A^{*_r}} + ((T_A)^* - T_{A^{*_r}})`. -/
def matParaAdjointSobolevCLM {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (A : MatrixSymbol n N m r) :
    VecSobolevHL2 n N s →L[ℂ] VecSobolevHL2 n N (s - m) :=
  let hle : s - m ≤ s - m + r := by linarith
  (matParaOpSobolevCLM (symResidReg_pos hr) s (matSymAdjoint hr A)) +
    (vecSobolevHL2Embed hle).comp
      (((vecSobolevHL2Equiv n N (s - m + r)).symm.toContinuousLinearMap.comp
        (matParaAdjointRemainderCLM hr s A)).comp
        (vecSobolevHL2Equiv n N s).toContinuousLinearMap)

@[simp]
theorem matParaAdjointSobolevCLM_toDist {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (A : MatrixSymbol n N m r) (u : VecSobolevHL2 n N s) (i : Fin N) :
    (matParaAdjointSobolevCLM hr s A u i).toDist =
      matParaAdjoint hr A (fun j => (u j).toDist) i := by
  change (matParaOpSobolevCLM (symResidReg_pos hr) s (matSymAdjoint hr A) u i).toDist +
    (matParaAdjointRemainderCLM hr s A (vecSobolevHL2Equiv n N s u) i).toDist = _
  rw [matParaOpSobolevCLM_toDist, matParaAdjointRemainderCLM_toDist]
  change matParaOp (symResidReg_pos hr) (matSymAdjoint hr A) (fun j => (u j).toDist) i +
    (matParaAdjoint hr A (fun j => (u j).toDist) i -
      matParaOp (symResidReg_pos hr) (matSymAdjoint hr A) (fun j => (u j).toDist) i) = _
  abel

/-! ### 2. Continuous `H^s`–`H^{-s}` duality pairing and Parseval extension -/

/-- Continuous vector Sobolev duality pairing `⟨u, v⟩ = ∑_i ∑'_k star(û_i(k)) v̂_i(k)`
between `(H^s)^N` and `(H^{-s})^N` (conjugate-linear in `u`, linear in `v`). -/
def vecSobolevPairing {n N : ℕ} (s : ℝ)
    (u : VecSobolevHL2 n N s) (v : VecSobolevHL2 n N (-s)) : ℂ :=
  ∑ i : Fin N, ∑' m : Freq n,
    star (PeriodicDist.fourierCoeff n (u i).toDist m) *
      PeriodicDist.fourierCoeff n (v i).toDist m

theorem vecSobolevPairing_zero_eq_inner {n N : ℕ}
    (u : VecSobolevHL2 n N 0) (v : VecSobolevHL2 n N (-0)) :
    vecSobolevPairing 0 u v = inner ℂ u (vecSobolevHL2Embed (by norm_num : (0 : ℝ) ≤ -0) v) := by
  rw [inner_vecSobolevHL2_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sobolevH_eq]
  refine tsum_congr fun m => ?_
  have hw0 : (sobolevWeight 0 m : ℂ) = 1 := by simp [sobolevWeight_zero]
  change star (PeriodicDist.fourierCoeff n (u i).toDist m) *
      PeriodicDist.fourierCoeff n (v i).toDist m =
    (sobolevWeight 0 m : ℂ) * (star (PeriodicDist.fourierCoeff n (u i).toDist m) *
      PeriodicDist.fourierCoeff n (v i).toDist m)
  rw [hw0, one_mul]

theorem vecSobolevPairing_norm_le {n N : ℕ} (s : ℝ)
    (u : VecSobolevHL2 n N s) (v : VecSobolevHL2 n N (-s)) :
    ‖vecSobolevPairing s u v‖ ≤ ‖u‖ * ‖v‖ := by
  calc ‖vecSobolevPairing s u v‖
      ≤ ∑ i : Fin N, ‖∑' m : Freq n,
          star (PeriodicDist.fourierCoeff n (u i).toDist m) *
            PeriodicDist.fourierCoeff n (v i).toDist m‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ‖u i‖ * ‖v i‖ :=
        Finset.sum_le_sum fun i _ => (norm_tsum_fourier_pairing_le s (u i) (v i)).2
    _ ≤ Real.sqrt (∑ i : Fin N, ‖u i‖ ^ 2) * Real.sqrt (∑ i : Fin N, ‖v i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
    _ = ‖u‖ * ‖v‖ := by simp only [PiLp.norm_eq_of_L2]

theorem vecSobolevPairing_add_left {n N : ℕ} (s : ℝ)
    (u₁ u₂ : VecSobolevHL2 n N s) (v : VecSobolevHL2 n N (-s)) :
    vecSobolevPairing s (u₁ + u₂) v =
      vecSobolevPairing s u₁ v + vecSobolevPairing s u₂ v := by
  unfold vecSobolevPairing; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (norm_tsum_fourier_pairing_le s (u₁ i) (v i)).1.tsum_add
    (norm_tsum_fourier_pairing_le s (u₂ i) (v i)).1]
  refine tsum_congr fun m => ?_
  change star (PeriodicDist.fourierCoeff n ((u₁ i).toDist + (u₂ i).toDist) m) * _ = _
  rw [map_add, TempSeq.add_apply, star_add, add_mul]

theorem vecSobolevPairing_add_right {n N : ℕ} (s : ℝ)
    (u : VecSobolevHL2 n N s) (v₁ v₂ : VecSobolevHL2 n N (-s)) :
    vecSobolevPairing s u (v₁ + v₂) =
      vecSobolevPairing s u v₁ + vecSobolevPairing s u v₂ := by
  unfold vecSobolevPairing; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (norm_tsum_fourier_pairing_le s (u i) (v₁ i)).1.tsum_add
    (norm_tsum_fourier_pairing_le s (u i) (v₂ i)).1]
  refine tsum_congr fun m => ?_
  change _ * PeriodicDist.fourierCoeff n ((v₁ i).toDist + (v₂ i).toDist) m = _
  rw [map_add, TempSeq.add_apply, mul_add]

theorem vecSobolevPairing_sub_left {n N : ℕ} (s : ℝ)
    (u₁ u₂ : VecSobolevHL2 n N s) (v : VecSobolevHL2 n N (-s)) :
    vecSobolevPairing s (u₁ - u₂) v =
      vecSobolevPairing s u₁ v - vecSobolevPairing s u₂ v := by
  have hneg : ∀ w : VecSobolevHL2 n N s,
      vecSobolevPairing s (-w) v = -vecSobolevPairing s w v := fun w => by
    unfold vecSobolevPairing; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tsum_neg]; refine tsum_congr fun m => ?_
    change star (PeriodicDist.fourierCoeff n (-(w i).toDist) m) * _ = _
    rw [map_neg]
    change star (-PeriodicDist.fourierCoeff n (w i).toDist m) * _ = _
    rw [star_neg, neg_mul]
  rw [sub_eq_add_neg, vecSobolevPairing_add_left, hneg, sub_eq_add_neg]

theorem vecSobolevPairing_sub_right {n N : ℕ} (s : ℝ)
    (u : VecSobolevHL2 n N s) (v₁ v₂ : VecSobolevHL2 n N (-s)) :
    vecSobolevPairing s u (v₁ - v₂) =
      vecSobolevPairing s u v₁ - vecSobolevPairing s u v₂ := by
  have hneg : ∀ w : VecSobolevHL2 n N (-s),
      vecSobolevPairing s u (-w) = -vecSobolevPairing s u w := fun w => by
    unfold vecSobolevPairing; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tsum_neg]; refine tsum_congr fun m => ?_
    change _ * PeriodicDist.fourierCoeff n (-(w i).toDist) m = _
    rw [map_neg]
    change _ * (-PeriodicDist.fourierCoeff n (w i).toDist m) = _
    rw [mul_neg]
  rw [sub_eq_add_neg, vecSobolevPairing_add_right, hneg, sub_eq_add_neg]

/-- Bounded Bessel lift `J^s : (H^s)^N →L[ℂ] (H^0)^N` as a continuous linear map. -/
def vecSobolevHLiftZeroCLM (n N : ℕ) (s : ℝ) :
    VecSobolevHL2 n N s →L[ℂ] VecSobolevHL2 n N 0 :=
  (vecSobolevHL2Equiv n N 0).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (sobolevHLiftZero n s).toLinearIsometry.toContinuousLinearMap.comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => SobolevH n s) i).comp
          (vecSobolevHL2Equiv n N s).toContinuousLinearMap))

theorem vecSobolevPairing_eq_inner_lift {n N : ℕ} (s : ℝ)
    (u : VecSobolevHL2 n N s) (v : VecSobolevHL2 n N (-s)) :
    vecSobolevPairing s u v =
      inner ℂ (vecSobolevHLiftZeroCLM n N s u) (vecSobolevHLiftZeroCLM n N (-s) v) := by
  unfold vecSobolevPairing
  rw [inner_vecSobolevHL2_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sobolevH_eq]
  refine tsum_congr fun m => ?_
  have hb : besselWeight s m * besselWeight (-s) m = 1 := by
    unfold besselWeight
    rw [← Real.rpow_add (by have := freqNormSq_nonneg m; nlinarith [sq_nonneg (2 * Real.pi)]),
      show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
  rw [sobolevWeight_zero, Complex.ofReal_one, one_mul]
  change star (PeriodicDist.fourierCoeff n (u i).toDist m) *
      PeriodicDist.fourierCoeff n (v i).toDist m =
    star (PeriodicDist.fourierCoeff n (besselPotential s (u i).toDist) m) *
      PeriodicDist.fourierCoeff n (besselPotential (-s) (v i).toDist) m
  rw [fourierCoeff_besselPotential, fourierCoeff_besselPotential, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  have hbc : (besselWeight s m : ℂ) * (besselWeight (-s) m : ℂ) = 1 := by
    exact_mod_cast hb
  calc star (PeriodicDist.fourierCoeff n (u i).toDist m) *
          PeriodicDist.fourierCoeff n (v i).toDist m
      = 1 * (star (PeriodicDist.fourierCoeff n (u i).toDist m) *
          PeriodicDist.fourierCoeff n (v i).toDist m) := (one_mul _).symm
    _ = ((besselWeight s m : ℂ) * (besselWeight (-s) m : ℂ)) *
          (star (PeriodicDist.fourierCoeff n (u i).toDist m) *
          PeriodicDist.fourierCoeff n (v i).toDist m) := by rw [hbc]
    _ = (starRingEnd ℂ) (PeriodicDist.fourierCoeff n (u i).toDist m) *
          (besselWeight s m : ℂ) *
          ((besselWeight (-s) m : ℂ) * PeriodicDist.fourierCoeff n (v i).toDist m) := by
          rw [Complex.star_def]; ring

theorem continuous_vecSobolevPairing_comp {n N : ℕ} {X : Type*} [TopologicalSpace X] (s : ℝ)
    {f : X → VecSobolevHL2 n N s} {g : X → VecSobolevHL2 n N (-s)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => vecSobolevPairing s (f x) (g x)) := by
  have heq : (fun x => vecSobolevPairing s (f x) (g x)) =
      fun x => inner ℂ (vecSobolevHLiftZeroCLM n N s (f x))
        (vecSobolevHLiftZeroCLM n N (-s) (g x)) :=
    funext fun x => vecSobolevPairing_eq_inner_lift s (f x) (g x)
  rw [heq]
  exact continuous_inner.comp (((vecSobolevHLiftZeroCLM n N s).continuous.comp hf).prodMk
    ((vecSobolevHLiftZeroCLM n N (-s)).continuous.comp hg))

theorem continuous_vecSobolevPairing {n N : ℕ} (s : ℝ) :
    Continuous (fun p : VecSobolevHL2 n N s × VecSobolevHL2 n N (-s) =>
      vecSobolevPairing s p.1 p.2) :=
  continuous_vecSobolevPairing_comp s continuous_fst continuous_snd

/-- Smooth vector embedding `(C^∞(𝕋ⁿ))^N → (H^s)^N`. -/
def vecSobolevHOfSmooth {n N : ℕ} (s : ℝ) (u : Fin N → SmoothPeriodic n) :
    VecSobolevHL2 n N s :=
  WithLp.toLp 2 (fun i => sobolevHOfSmooth s (u i))

theorem dense_vecSobolevHOfSmooth (n N : ℕ) (s : ℝ) :
    Dense (Set.range (vecSobolevHOfSmooth (n := n) (N := N) s)) := by
  intro u; rw [Metric.mem_closure_iff]; intro ε hε
  by_cases hN : N = 0
  · refine ⟨vecSobolevHOfSmooth s (fun i => (hN ▸ i).elim0), ⟨_, rfl⟩, ?_⟩
    have heq : u = vecSobolevHOfSmooth s (fun i => (hN ▸ i).elim0) :=
      PiLp.ext fun i => (hN ▸ i).elim0
    rw [heq, dist_self]; exact hε
  · have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hcomp : ∀ i : Fin N, ∃ w : SmoothPeriodic n,
        dist (u i) (sobolevHOfSmooth s w) < ε / Real.sqrt N := fun i => by
      have hm := Metric.mem_closure_iff.mp (dense_sobolevHOfSmooth n s (u i))
        (ε / Real.sqrt N) (div_pos hε (Real.sqrt_pos.mpr hNpos))
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hm; exact ⟨w, hw⟩
    choose w hw using hcomp
    refine ⟨vecSobolevHOfSmooth s w, ⟨w, rfl⟩, ?_⟩
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin N, ‖u i - sobolevHOfSmooth s (w i)‖ ^ 2 < ε ^ 2 := by
      calc ∑ i : Fin N, ‖u i - sobolevHOfSmooth s (w i)‖ ^ 2
          < ∑ _i : Fin N, (ε / Real.sqrt N) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩) fun i _ => by
                have hi : ‖u i - sobolevHOfSmooth s (w i)‖ < ε / Real.sqrt N := by
                  simpa [dist_eq_norm] using hw i
                exact pow_lt_pow_left₀ hi (norm_nonneg _) (by norm_num)
        _ = ε ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              div_pow, Real.sq_sqrt hNpos.le]
            field_simp [hNpos.ne']
    exact (Real.sqrt_lt' hε).mpr hsum

private theorem star_tsum_eq {α : Type*} (f : α → ℂ) :
    starRingEnd ℂ (∑' k : α, f k) = ∑' k : α, starRingEnd ℂ (f k) := by
  by_cases hf : Summable f
  · exact Complex.conjCLE.toContinuousLinearMap.map_tsum hf
  · rw [tsum_eq_zero_of_not_summable hf, map_zero,
      tsum_eq_zero_of_not_summable fun h => hf (by
        simpa using Complex.conjCLE.toContinuousLinearMap.summable h)]

private theorem vecSobolevPairing_matParaOp_smooth {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (A : MatrixSymbol n N m r) (w₁ w₂ : Fin N → SmoothPeriodic n) :
    inner ℂ (vecSobolevHL2Embed (by linarith [le_max_right s m] : (0 : ℝ) ≤ max s m - m)
        (matParaOpSobolevCLM hr (max s m) A (vecSobolevHOfSmooth (max s m) w₁)))
      (vecSobolevHL2Embed (le_max_left 0 (m - s)) (vecSobolevHOfSmooth (max 0 (m - s)) w₂)) =
    vecSobolevPairing s (vecSobolevHL2Embed (le_max_left s m) (vecSobolevHOfSmooth (max s m) w₁))
      (vecSobolevHL2Embed (by linarith [le_max_right 0 (m - s)] : -s ≤ max 0 (m - s) - m)
        (matParaAdjointSobolevCLM hr (max 0 (m - s)) A (vecSobolevHOfSmooth (max 0 (m - s)) w₂)))
    := by
  have hl :
      inner ℂ (vecSobolevHL2Embed (by linarith [le_max_right s m] : (0 : ℝ) ≤ max s m - m)
          (matParaOpSobolevCLM hr (max s m) A (vecSobolevHOfSmooth (max s m) w₁)))
        (vecSobolevHL2Embed (le_max_left 0 (m - s)) (vecSobolevHOfSmooth (max 0 (m - s)) w₂)) =
      ∑ i : Fin N, ∑' ξ : Freq n,
        (w₂ i).fourierCoeff ξ *
          star (PeriodicDist.fourierCoeff n
            (matParaOp hr A (fun j => smoothToDist n (w₁ j)) i) ξ) := by
    rw [inner_vecSobolevHL2_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sobolevH_eq]
    refine tsum_congr fun ξ => ?_
    simp only [sobolevWeight_zero, Complex.ofReal_one, one_mul, vecSobolevHL2Embed,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, sobolevHEmbed_toDist,
      matParaOpSobolevCLM_toDist, vecSobolevHOfSmooth, sobolevHOfSmooth,
      fourierCoeff_smoothToDist]
    ring
  have hr' :
      vecSobolevPairing s
        (vecSobolevHL2Embed (le_max_left s m) (vecSobolevHOfSmooth (max s m) w₁))
        (vecSobolevHL2Embed (by linarith [le_max_right 0 (m - s)] : -s ≤ max 0 (m - s) - m)
          (matParaAdjointSobolevCLM hr (max 0 (m - s)) A
            (vecSobolevHOfSmooth (max 0 (m - s)) w₂))) =
      ∑ j : Fin N, ∑' k : Freq n,
        PeriodicDist.fourierCoeff n
            (matParaAdjoint hr A (fun i => smoothToDist n (w₂ i)) j) k *
          star ((w₁ j).fourierCoeff k) := by
    unfold vecSobolevPairing
    refine Finset.sum_congr rfl fun j _ => tsum_congr fun k => ?_
    simp only [vecSobolevHL2Embed, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, sobolevHEmbed_toDist, matParaAdjointSobolevCLM_toDist,
      vecSobolevHOfSmooth, sobolevHOfSmooth, fourierCoeff_smoothToDist]
    ring
  rw [hl, hr']
  have hc := congrArg (starRingEnd ℂ) (matParaOp_parseval_duality hr A w₁ w₂)
  simp only [map_sum] at hc
  simp_rw [star_tsum_eq, map_mul, starRingEnd_apply, star_star] at hc
  simpa [mul_comm] using hc

private theorem ext_inner_eq_pairing_of_smooth {n N : ℕ} {a b s : ℝ}
    (f1 : VecSobolevHL2 n N a →L[ℂ] VecSobolevHL2 n N 0)
    (f2 : VecSobolevHL2 n N b →L[ℂ] VecSobolevHL2 n N 0)
    (g1 : VecSobolevHL2 n N a →L[ℂ] VecSobolevHL2 n N s)
    (g2 : VecSobolevHL2 n N b →L[ℂ] VecSobolevHL2 n N (-s))
    (hsmooth : ∀ (w₁ w₂ : Fin N → SmoothPeriodic n),
      inner ℂ (f1 (vecSobolevHOfSmooth a w₁)) (f2 (vecSobolevHOfSmooth b w₂)) =
        vecSobolevPairing s (g1 (vecSobolevHOfSmooth a w₁)) (g2 (vecSobolevHOfSmooth b w₂)))
    (u : VecSobolevHL2 n N a) (v : VecSobolevHL2 n N b) :
    inner ℂ (f1 u) (f2 v) = vecSobolevPairing s (g1 u) (g2 v) := by
  have hL : Continuous (fun p : VecSobolevHL2 n N a × VecSobolevHL2 n N b =>
      inner ℂ (f1 p.1) (f2 p.2)) :=
    continuous_inner.comp ((f1.continuous.comp continuous_fst).prodMk
      (f2.continuous.comp continuous_snd))
  have hR : Continuous (fun p : VecSobolevHL2 n N a × VecSobolevHL2 n N b =>
      vecSobolevPairing s (g1 p.1) (g2 p.2)) :=
    continuous_vecSobolevPairing_comp s (g1.continuous.comp continuous_fst)
      (g2.continuous.comp continuous_snd)
  have hd : Dense (Set.range (Prod.map
      (vecSobolevHOfSmooth (n := n) (N := N) a)
      (vecSobolevHOfSmooth (n := n) (N := N) b))) := by
    rw [Set.range_prodMap]
    exact (dense_vecSobolevHOfSmooth n N a).prod (dense_vecSobolevHOfSmooth n N b)
  exact congrFun (Continuous.ext_on hd hL hR (by
    rintro _ ⟨⟨w₁, w₂⟩, rfl⟩; exact hsmooth w₁ w₂)) (u, v)

/-- Exact Parseval duality extended by density to all Sobolev vectors:
`⟨T_A u, v⟩_{L²} = ⟨u, (T_A)^* v⟩_{H^s, H^{-s}}` for `u ∈ (H^{max s m})^N` and
`v ∈ (H^{max 0 (m - s)})^N`, so `T_A u ∈ L²` and `(T_A)^* v ∈ H^{-s}`. -/
theorem vecSobolevPairing_matParaOp_eq {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (A : MatrixSymbol n N m r)
    (u : VecSobolevHL2 n N (max s m)) (v : VecSobolevHL2 n N (max 0 (m - s))) :
    inner ℂ (vecSobolevHL2Embed (by linarith [le_max_right s m] : (0 : ℝ) ≤ max s m - m)
        (matParaOpSobolevCLM hr (max s m) A u))
      (vecSobolevHL2Embed (le_max_left 0 (m - s)) v) =
    vecSobolevPairing s (vecSobolevHL2Embed (le_max_left s m) u)
      (vecSobolevHL2Embed (by linarith [le_max_right 0 (m - s)] : -s ≤ max 0 (m - s) - m)
        (matParaAdjointSobolevCLM hr (max 0 (m - s)) A v)) :=
  ext_inner_eq_pairing_of_smooth
    ((vecSobolevHL2Embed (by linarith [le_max_right s m] : (0 : ℝ) ≤ max s m - m)).comp
      (matParaOpSobolevCLM hr (max s m) A))
    (vecSobolevHL2Embed (le_max_left 0 (m - s)))
    (vecSobolevHL2Embed (le_max_left s m))
    ((vecSobolevHL2Embed (by linarith [le_max_right 0 (m - s)] : -s ≤ max 0 (m - s) - m)).comp
      (matParaAdjointSobolevCLM hr (max 0 (m - s)) A))
    (vecSobolevPairing_matParaOp_smooth hr s A) u v

/-! ### 3. Universal smoothing upgrade for band-limited operators -/

/-- Any linear operator `T : 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)` bounded `H^{s₁} → H^{s₁'}` whose output Fourier
coefficients vanish outside `{‖freqToEuc ξm‖ < R}` extends to a bounded operator
`H^{s₁} →L[ℂ] H^{s₂}` for EVERY `s₂ : ℝ`. -/
def compactFourierSupportScalarCLM {n : ℕ} {s₁ s₁' s₂ R : ℝ}
    (T : PeriodicDist n →ₗ[ℂ] PeriodicDist n)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SobolevH n s₁,
      sobolevHNorm s₁' (T u.toDist) ≤ ENNReal.ofReal C * sobolevHNorm s₁ u.toDist)
    (hsupp : ∀ (u : PeriodicDist n) (ξm : Freq n), R ≤ ‖freqToEuc ξm‖ →
      PeriodicDist.fourierCoeff n (T u) ξm = 0) :
    SobolevH n s₁ →L[ℂ] SobolevH n s₂ := by
  set C : ℝ := Classical.choose hbd
  have hC0 : 0 ≤ C := (Classical.choose_spec hbd).1
  have hC : ∀ u : SobolevH n s₁,
      sobolevHNorm s₁' (T u.toDist) ≤ ENNReal.ofReal C * sobolevHNorm s₁ u.toDist :=
    (Classical.choose_spec hbd).2
  set B : ℝ := max 0 R
  set K : ℝ := (1 + (2 * Real.pi) ^ 2 * B ^ 2) ^ (|s₂ - s₁'| / 2)
  have hK0 : 0 ≤ K := by positivity
  have hw_le : ∀ (u : PeriodicDist n) (ξm : Freq n),
      sobolevWeight s₂ ξm * ‖PeriodicDist.fourierCoeff n (T u) ξm‖ ^ 2 ≤
        K ^ 2 * (sobolevWeight s₁' ξm * ‖PeriodicDist.fourierCoeff n (T u) ξm‖ ^ 2) :=
    fun u ξm => by
      by_cases hξ : R ≤ ‖freqToEuc ξm‖
      · rw [hsupp u ξm hξ, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero, mul_zero]
      · push Not at hξ
        have hbase_ge1 : (1 : ℝ) ≤ 1 + (2 * Real.pi) ^ 2 * freqNormSq ξm := by
          have := freqNormSq_nonneg ξm; nlinarith [sq_nonneg (2 * Real.pi)]
        have hfn : freqNormSq ξm ≤ B ^ 2 := by
          have h1 : ‖freqToEuc ξm‖ ≤ B := hξ.le.trans (le_max_right 0 R)
          have h2 : ‖freqToEuc ξm‖ ^ 2 = freqNormSq ξm := by
            rw [EuclideanSpace.norm_sq_eq]; unfold freqNormSq
            exact Finset.sum_congr rfl fun i _ => by
              change ‖(ξm i : ℝ)‖ ^ 2 = (ξm i : ℝ) ^ 2; rw [Real.norm_eq_abs, sq_abs]
          rw [← h2]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hbase_le : 1 + (2 * Real.pi) ^ 2 * freqNormSq ξm ≤ 1 + (2 * Real.pi) ^ 2 * B ^ 2 :=
          by gcongr
        have hK2 : K ^ 2 = (1 + (2 * Real.pi) ^ 2 * B ^ 2) ^ |s₂ - s₁'| := by
          dsimp only [K]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show |s₂ - s₁'| / 2 * ((2 : ℕ) : ℝ) = |s₂ - s₁'| by push_cast; ring]
        have hratio : sobolevWeight s₂ ξm ≤ K ^ 2 * sobolevWeight s₁' ξm := by
          unfold sobolevWeight
          have hs_eq : (1 + (2 * Real.pi) ^ 2 * freqNormSq ξm) ^ s₂ =
              (1 + (2 * Real.pi) ^ 2 * freqNormSq ξm) ^ (s₂ - s₁') *
                (1 + (2 * Real.pi) ^ 2 * freqNormSq ξm) ^ s₁' := by
            rw [← Real.rpow_add (by linarith), sub_add_cancel]
          rw [hs_eq, hK2]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
          calc (1 + (2 * Real.pi) ^ 2 * freqNormSq ξm) ^ (s₂ - s₁')
              ≤ (1 + (2 * Real.pi) ^ 2 * freqNormSq ξm) ^ |s₂ - s₁'| :=
                Real.rpow_le_rpow_of_exponent_le hbase_ge1 (le_abs_self _)
            _ ≤ (1 + (2 * Real.pi) ^ 2 * B ^ 2) ^ |s₂ - s₁'| :=
                Real.rpow_le_rpow (by linarith) hbase_le (abs_nonneg _)
        calc sobolevWeight s₂ ξm * ‖PeriodicDist.fourierCoeff n (T u) ξm‖ ^ 2
            ≤ (K ^ 2 * sobolevWeight s₁' ξm) * ‖PeriodicDist.fourierCoeff n (T u) ξm‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
          _ = K ^ 2 * (sobolevWeight s₁' ξm * ‖PeriodicDist.fourierCoeff n (T u) ξm‖ ^ 2) := by
              ring
  have hnorm_le : ∀ u : SobolevH n s₁,
      sobolevHNorm s₂ (T u.toDist) ≤ ENNReal.ofReal (K * C) * sobolevHNorm s₁ u.toDist :=
    fun u => by
    have hsq : sobolevHNormSq s₂ (T u.toDist) ≤
        ENNReal.ofReal (K ^ 2) * sobolevHNormSq s₁' (T u.toDist) := by
      unfold sobolevHNormSq
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun ξm => by
        rw [← ENNReal.ofReal_mul (sq_nonneg K)]; exact ENNReal.ofReal_le_ofReal (hw_le u.toDist ξm)
    have h1 : sobolevHNorm s₂ (T u.toDist) ≤ ENNReal.ofReal K * sobolevHNorm s₁' (T u.toDist) := by
      unfold sobolevHNorm
      calc (sobolevHNormSq s₂ (T u.toDist)) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (K ^ 2) * sobolevHNormSq s₁' (T u.toDist)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsq (by norm_num)
        _ = (ENNReal.ofReal (K ^ 2)) ^ (1 / 2 : ℝ) * (sobolevHNormSq s₁' (T u.toDist)) ^ (1 / 2 : ℝ)
            := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = ENNReal.ofReal K * (sobolevHNormSq s₁' (T u.toDist)) ^ (1 / 2 : ℝ) := by
            congr 1
            rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg K) (by norm_num : (0 : ℝ) ≤ 1 / 2),
              ← Real.rpow_natCast K 2, ← Real.rpow_mul hK0]
            norm_num
    calc sobolevHNorm s₂ (T u.toDist)
        ≤ ENNReal.ofReal K * (ENNReal.ofReal C * sobolevHNorm s₁ u.toDist) :=
          h1.trans (mul_le_mul_right (hC u) _)
      _ = ENNReal.ofReal (K * C) * sobolevHNorm s₁ u.toDist := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK0]
  exact LinearMap.mkContinuous
    { toFun := fun u => ⟨T u.toDist, (hnorm_le u).trans_lt (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => SobolevH.ext (map_add T u.toDist v.toDist)
      map_smul' := fun c u => SobolevH.ext (map_smul T c u.toDist) }
    (K * C) fun u => by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) (hnorm_le u)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hK0 hC0)] at h

@[simp]
theorem compactFourierSupportScalarCLM_toDist {n : ℕ} {s₁ s₁' s₂ R : ℝ}
    (T : PeriodicDist n →ₗ[ℂ] PeriodicDist n)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SobolevH n s₁,
      sobolevHNorm s₁' (T u.toDist) ≤ ENNReal.ofReal C * sobolevHNorm s₁ u.toDist)
    (hsupp : ∀ (u : PeriodicDist n) (ξm : Freq n), R ≤ ‖freqToEuc ξm‖ →
      PeriodicDist.fourierCoeff n (T u) ξm = 0)
    (u : SobolevH n s₁) :
    (compactFourierSupportScalarCLM (s₂ := s₂) T hbd hsupp u).toDist = T u.toDist := rfl

/-- Helper: `paraOp` satisfies the `sobolevHNorm` bound needed for
`compactFourierSupportScalarCLM`. -/
theorem paraOp_sobolevHNorm_le {n : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (a : SymbolClass n m r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SobolevH n s,
      sobolevHNorm (s - m) (paraOp hr a u.toDist) ≤ ENNReal.ofReal C * sobolevHNorm s u.toDist := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let L : SobolevH n s →L[ℂ] SobolevH n (s - m) :=
    ((besovTwoTwoEquivSobolevH n (s - m)).toContinuousLinearMap.comp
      (paraOpCLM hr s (p := 2) (q := 2) a)).comp
      (besovTwoTwoEquivSobolevH n s).symm.toContinuousLinearMap
  refine ⟨‖L‖, norm_nonneg L, fun u => ?_⟩
  have hmem : sobolevHNorm (s - m) (paraOp hr a u.toDist) < ∞ := (L u).mem
  have hle : ‖L u‖ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
  rw [← ENNReal.ofReal_toReal hmem.ne, ← ENNReal.ofReal_toReal u.mem.ne,
    ← ENNReal.ofReal_mul (norm_nonneg L)]
  exact ENNReal.ofReal_le_ofReal hle

/-- Vanishing of the Fourier coefficients of `T_{⟨ξ⟩^s} u - J^s u` for
`‖freqToEuc ξm‖ ≥ 16 / 3`. -/
theorem fourierCoeff_besselSymbol_sub_potential_eq_zero {n : ℕ} {s r : ℝ} (hr : 0 < r)
    (u : PeriodicDist n) (ξm : Freq n) (hξ : (16 / 3 : ℝ) ≤ ‖freqToEuc ξm‖) :
    PeriodicDist.fourierCoeff n
      (paraOp hr (besselSymbol n s r) u - besselPotential s u) ξm = 0 := by
  change PeriodicDist.fourierCoeff n (paraOp hr (besselSymbol n s r) u) ξm -
    PeriodicDist.fourierCoeff n (besselPotential s u) ξm = 0
  rw [fourierCoeff_paraOp, fourierCoeff_besselPotential]
  set J : ℕ := max 2 (Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc ξm‖) + 2)
  have hJge : paraFreqCutoff ξm ≤ (J : ℤ) := by
    unfold paraFreqCutoff; exact_mod_cast le_max_right 2 _
  rw [paraOpCoeff_eq_sum_of_ge (besselSymbol n s r) u ξm hJge]
  have hblk : ∀ j ∈ Finset.Icc (2 : ℤ) (J : ℤ),
      (paraBlockSmooth (besselSymbol n s r) j u).fourierCoeff ξm =
        (dyadicBump j (freqToEuc ξm) : ℂ) *
          ((besselWeight s ξm : ℂ) * PeriodicDist.fourierCoeff n u ξm) := fun j hj => by
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [fourierCoeff_paraBlockSmooth (besselSymbol n s r) hj2]
    have hterm : ∀ k : Freq n,
        ((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) *
          ((dyadicLowBump (j - 2) (freqToEuc (ξm - k)) : ℂ) *
            PeriodicDist.fourierCoeff n
              ((besselSymbol n s r).val ((2 * Real.pi) • freqToEuc k)).toDist (ξm - k)) =
        if k = ξm then (dyadicBump j (freqToEuc ξm) : ℂ) *
          ((besselWeight s ξm : ℂ) * PeriodicDist.fourierCoeff n u ξm) else 0 := fun k => by
      rw [besselSymbol_val_toDist, eucBracket_two_pi_mul_freqToEuc_rpow, map_smul,
        TempSeq.smul_apply]
      have h1fc : PeriodicDist.fourierCoeff n (metivierOne n r).toDist (ξm - k) =
          if k = ξm then 1 else 0 := by
        change PeriodicDist.fourierCoeff n
          (smoothToDist n (SmoothPeriodic.fourierChar 0)) (ξm - k) = _
        rw [fourierCoeff_smoothToDist, SmoothPeriodic.fourierCoeff_fourierChar]
        by_cases hk : k = ξm
        · subst hk; simp
        · rw [ite_eq_right (Ne.symm (sub_ne_zero.mpr (Ne.symm hk))), ite_eq_right hk]
      rw [h1fc]
      by_cases hk : k = ξm
      · subst hk
        have hlow0 : dyadicLowBump (j - 2) (freqToEuc (0 : Freq n)) = 1 := by
          have h0 : freqToEuc (0 : Freq n) = 0 := by ext i; simp [freqToEuc, freqToReal]
          rw [h0]; unfold dyadicLowBump
          have hnot : ¬(j - 2 ≤ -1) := by omega
          simp only [hnot, ↓reduceIte, smul_zero]; exact chi_eq_one_of_norm_le (by norm_num)
        rw [sub_self, hlow0]; simp; ring
      · simp [hk]
    simp_rw [hterm, Finset.sum_ite_eq']
    by_cases hdb : dyadicBump j (freqToEuc ξm) = 0
    · simp [hdb]
    · simp [mem_freqBox_of_dyadicBump_ne_zero hdb]
  rw [Finset.sum_congr rfl hblk, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have hsum1 : ∑ j ∈ Finset.Icc (2 : ℤ) (J : ℤ), dyadicBump j (freqToEuc ξm) = 1 := by
    have hlow : ∀ j ∈ Finset.Ico (-1 : ℤ) 2, dyadicBump j (freqToEuc ξm) = 0 := fun j hj => by
      simp only [Finset.mem_Ico] at hj
      have hcases : j = -1 ∨ j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · unfold dyadicBump; simp only [↓reduceIte]; exact chi_eq_zero_of_norm_ge (by linarith)
      · exact dyadicBump_eq_zero_of_norm_ge (by norm_num) (by norm_num; linarith)
      · exact dyadicBump_eq_zero_of_norm_ge (by norm_num) (by norm_num; linarith)
    have hpart : Finset.Ico (-1 : ℤ) ((J + 1 : ℕ) : ℤ) =
        Finset.Ico (-1 : ℤ) 2 ∪ Finset.Icc (2 : ℤ) (J : ℤ) := by
      ext z; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Ico (-1 : ℤ) 2) (Finset.Icc (2 : ℤ) (J : ℤ)) :=
      Finset.disjoint_left.mpr fun z h1 h2 => by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    have htot := sum_dyadicBump_Ico (J + 1) (freqToEuc ξm)
    rw [hpart, Finset.sum_union hdisj, Finset.sum_eq_zero hlow, zero_add] at htot
    rw [htot]; unfold dyadicLowBump
    have hnot : ¬(((J + 1 : ℕ) : ℤ) ≤ -1) := by omega
    simp only [hnot, ↓reduceIte]
    refine chi_eq_one_of_norm_le ?_
    rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, inv_mul_eq_div,
      div_le_iff₀ (zpow_pos two_pos _)]
    have hJ2 : (Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc ξm‖) : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_right _ 2) (le_max_right 2 _))
    have hpow : (J : ℝ) + 1 ≤ (2 : ℝ) ^ (((J + 1 : ℕ) : ℤ)) := by
      have h2 : ((J + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (J + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := J + 1)).le
      have h2J : (2 : ℝ) ^ (((J + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (J + 1) := by exact_mod_cast rfl
      rw [h2J]; push_cast at h2; exact h2
    have hceil := Nat.le_ceil ((12 / 5 : ℝ) * ‖freqToEuc ξm‖)
    linarith [hceil, hJ2, hpow]
  rw [hsum1, Complex.ofReal_one, one_mul, sub_self]

/-- **Smoothing theorem for `T_{⟨ξ⟩^s} - J^s`**: differs from `besselPotential s` only on
frequencies `‖freqToEuc ξm‖ < 16/3`, hence maps `H^{s₁} →L[ℂ] H^{s₂}` for ALL `s₁, s₂ : ℝ`. -/
def besselSymbolSubPotentialCLM {n : ℕ} {s r : ℝ} (hr : 0 < r) (s₁ s₂ : ℝ) :
    SobolevH n s₁ →L[ℂ] SobolevH n s₂ := by
  let T : PeriodicDist n →ₗ[ℂ] PeriodicDist n :=
    paraOp hr (besselSymbol n s r) - besselPotential s
  have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SobolevH n s₁,
      sobolevHNorm (s₁ - s) (T u.toDist) ≤ ENNReal.ofReal C * sobolevHNorm s₁ u.toDist := by
    obtain ⟨C1, hC10, hC1⟩ := paraOp_sobolevHNorm_le hr s₁ (besselSymbol n s r)
    refine ⟨C1 + 1, by linarith, fun u => ?_⟩
    have hnorm_p : sobolevHNorm (s₁ - s) (besselPotential s u.toDist) = sobolevHNorm s₁ u.toDist :=
      by
        unfold sobolevHNorm sobolevHNormSq; congr 1; refine tsum_congr fun m => ?_
        rw [fourierCoeff_besselPotential, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (besselWeight_pos s m).le, mul_pow (besselWeight s m)]
        change ENNReal.ofReal (sobolevWeight (s₁ - s) m *
          (besselWeight s m ^ 2 * _)) = ENNReal.ofReal (sobolevWeight s₁ m * _)
        rw [← mul_assoc, ← sobolevWeight_eq_besselWeight_sq s m, ← sobolevWeight_add,
          sub_add_cancel]
    have htri : sobolevHNorm (s₁ - s) (paraOp hr (besselSymbol n s r) u.toDist -
        besselPotential s u.toDist) ≤
      sobolevHNorm (s₁ - s) (paraOp hr (besselSymbol n s r) u.toDist) +
        sobolevHNorm (s₁ - s) (besselPotential s u.toDist) := by
      let h1 : SobolevH n (s₁ - s) := ⟨paraOp hr (besselSymbol n s r) u.toDist,
        (hC1 u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      let h2 : SobolevH n (s₁ - s) := ⟨besselPotential s u.toDist, by rw [hnorm_p]; exact u.mem⟩
      have hle := norm_sub_le h1 h2
      have hmem12 : sobolevHNorm (s₁ - s) (h1.toDist - h2.toDist) < ∞ := (h1 - h2).mem
      rw [← ENNReal.ofReal_toReal hmem12.ne, ← ENNReal.ofReal_toReal h1.mem.ne,
        ← ENNReal.ofReal_toReal h2.mem.ne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hle
    refine htri.trans ?_
    rw [hnorm_p]
    calc sobolevHNorm (s₁ - s) (paraOp hr (besselSymbol n s r) u.toDist) +
            sobolevHNorm s₁ u.toDist
        ≤ ENNReal.ofReal C1 * sobolevHNorm s₁ u.toDist + 1 * sobolevHNorm s₁ u.toDist :=
          add_le_add (hC1 u) (by rw [one_mul])
      _ = ENNReal.ofReal (C1 + 1) * sobolevHNorm s₁ u.toDist := by
          rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hC10 zero_le_one]
  exact compactFourierSupportScalarCLM (s₂ := s₂) T hbd
    (fourierCoeff_besselSymbol_sub_potential_eq_zero hr)

@[simp]
theorem besselSymbolSubPotentialCLM_toDist {n : ℕ} {s r : ℝ} (hr : 0 < r) (s₁ s₂ : ℝ)
    (u : SobolevH n s₁) :
    (besselSymbolSubPotentialCLM (s := s) hr s₁ s₂ u).toDist =
      paraOp hr (besselSymbol n s r) u.toDist - besselPotential s u.toDist := rfl

/-- **Smoothing theorem for compact-in-`ξ` matrix symbols**: if `(A i j).val ξ` has zero
distribution for all `‖ξ‖ ≥ R`, then `matParaOp hr A` maps `(H^{s₁})^N →L[ℂ] (H^{s₂})^N` for
ALL `s₁, s₂ : ℝ`. -/
def matParaOpCompactSupportCLM {n N : ℕ} {m r R : ℝ} (hr : 0 < r) (s₁ s₂ : ℝ)
    (A : MatrixSymbol n N m r)
    (hA : ∀ i j : Fin N, ∀ ξ : EuclideanSpace ℝ (Fin n), R ≤ ‖ξ‖ →
      ((A i j).val ξ).toDist = 0) :
    VecSobolevHL2 n N s₁ →L[ℂ] VecSobolevHL2 n N s₂ := by
  set J₀ : ℕ := max 2 (Nat.ceil ((4 / 3 : ℝ) * max 0 R) + 1)
  set R_out : ℝ := 3 * (2 : ℝ) ^ J₀
  have hsingle : ∀ i j : Fin N, SobolevH n s₁ →L[ℂ] SobolevH n s₂ := fun i j =>
    compactFourierSupportScalarCLM (R := R_out) (s₂ := s₂) (paraOp hr (A i j))
      (paraOp_sobolevHNorm_le hr s₁ (A i j)) fun u ξm hξ => by
        rw [fourierCoeff_paraOp]
        set J : ℤ := max (paraFreqCutoff ξm) (J₀ : ℤ)
        rw [paraOpCoeff_eq_sum_of_ge (A i j) u ξm (J := J) (le_max_left _ _)]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
        by_cases hlt : l < (J₀ : ℤ)
        · refine fourierCoeff_paraBlockSmooth_eq_zero_of_ge (A i j) u ?_
          have h2 : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ J₀ := by
            calc (2 : ℝ) ^ l ≤ (2 : ℝ) ^ (J₀ : ℤ) := zpow_le_zpow_right₀ one_le_two hlt.le
              _ = (2 : ℝ) ^ J₀ := by exact_mod_cast rfl
          linarith
        · push Not at hlt
          rw [fourierCoeff_paraBlockSmooth (A i j) hl2]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : ‖freqToEuc k‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ l
          · rw [dyadicBump_eq_zero_of_norm_le (by omega) hk]; simp
          · push Not at hk
            have h2l : (4 / 3 : ℝ) * max 0 R ≤ (2 : ℝ) ^ l := by
              have hnat : (J₀ : ℝ) ≤ (2 : ℝ) ^ J₀ := by
                exact_mod_cast (Nat.lt_two_pow_self (n := J₀)).le
              have h1 : (4 / 3 : ℝ) * max 0 R ≤ (J₀ : ℝ) :=
                (Nat.le_ceil _).trans (Nat.cast_le.mpr
                  (le_trans (Nat.le_add_right _ 1) (le_max_right 2 _)))
              calc (4 / 3 : ℝ) * max 0 R ≤ (J₀ : ℝ) := h1
                _ ≤ (2 : ℝ) ^ J₀ := hnat
                _ = (2 : ℝ) ^ (J₀ : ℤ) := by exact_mod_cast rfl
                _ ≤ (2 : ℝ) ^ l := zpow_le_zpow_right₀ one_le_two hlt
            have hR_le : R ≤ ‖(2 * Real.pi) • freqToEuc k‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
              have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
              have hnorm_ge : max 0 R ≤ ‖freqToEuc k‖ := by linarith
              calc R ≤ max 0 R := le_max_right 0 R
                _ ≤ ‖freqToEuc k‖ := hnorm_ge
                _ = 1 * ‖freqToEuc k‖ := (one_mul _).symm
                _ ≤ (2 * Real.pi) * ‖freqToEuc k‖ :=
                    mul_le_mul_of_nonneg_right hpi (norm_nonneg _)
            rw [hA i j _ hR_le]; simp
  exact (vecSobolevHL2Equiv n N s₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j : Fin N, (hsingle i j).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => SobolevH n s₁) j).comp
          (vecSobolevHL2Equiv n N s₁).toContinuousLinearMap))

@[simp]
theorem matParaOpCompactSupportCLM_toDist {n N : ℕ} {m r R : ℝ} (hr : 0 < r) (s₁ s₂ : ℝ)
    (A : MatrixSymbol n N m r)
    (hA : ∀ i j : Fin N, ∀ ξ : EuclideanSpace ℝ (Fin n), R ≤ ‖ξ‖ →
      ((A i j).val ξ).toDist = 0)
    (u : VecSobolevHL2 n N s₁) (i : Fin N) :
    (matParaOpCompactSupportCLM hr s₁ s₂ A hA u i).toDist =
      matParaOp hr A (fun j => (u j).toDist) i := by
  have hsum : ∀ (S : Finset (Fin N)) (f : Fin N → SobolevH n s₂),
      (∑ j ∈ S, f j).toDist = ∑ j ∈ S, (f j).toDist := fun S f => by
    classical
    induction S using Finset.induction with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (f a).toDist + (∑ j ∈ s, f j).toDist = _
      rw [ih]
  simp only [matParaOpCompactSupportCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, vecSobolevHL2Equiv_symm_apply, ContinuousLinearMap.pi_apply,
    sum_apply, ContinuousLinearMap.proj_apply, vecSobolevHL2Equiv_apply, matParaOp_apply]
  change (∑ j : Fin N,
    compactFourierSupportScalarCLM (paraOp hr (A i j)) _ _ (u j)).toDist = _
  rw [hsum]; rfl

/-! ### 4. Principal conjugate-transpose adjoint and Bessel commutator bounds -/

/-- Entrywise conjugate-transpose matrix symbol `(A^H)_{i j} = conj(A_{j i}) ∈ Γ^m_r`. -/
def matSymConjTranspose {n N : ℕ} {m r : ℝ} (A : MatrixSymbol n N m r) :
    MatrixSymbol n N m r :=
  fun i j => symConj (A j i)

theorem matSymConjTranspose_eval {n N : ℕ} {m r : ℝ} (hr : 0 < r)
    (A : MatrixSymbol n N m r) (ξ : EuclideanSpace ℝ (Fin n)) (x : Torus n) :
    matEvalAt hr (matSymVal (matSymConjTranspose A) ξ) x =
      (matEvalAt hr (matSymVal A ξ) x).conjTranspose := by
  ext i j
  simp only [matEvalAt, matSymVal, matSymConjTranspose, Matrix.conjTranspose_apply, symConj]
  change metivierToContinuous n hr (metivierConj n r ((A j i).val ξ)) x =
    star (metivierToContinuous n hr ((A j i).val ξ) x)
  have hconj : metivierToContinuous n hr (metivierConj n r ((A j i).val ξ)) =
      ContinuousMap.mk (fun y => star (metivierToContinuous n hr ((A j i).val ξ) y))
        (continuous_star.comp (metivierToContinuous n hr ((A j i).val ξ)).continuous) := by
    apply continuousToDist_injective n
    rw [continuousToDist_metivierToContinuous]
    apply (PeriodicDist.distFourierEquiv n).injective; ext k
    change PeriodicDist.fourierCoeff n (distConj ((A j i).val ξ).toDist) k =
      PeriodicDist.fourierCoeff n (continuousToDist n _) k
    rw [fourierCoeff_distConj, fourierCoeff_continuousToDist,
      ← continuousToDist_metivierToContinuous hr ((A j i).val ξ), fourierCoeff_continuousToDist]
    unfold torusFourierCoeff
    change (starRingEnd ℂ) (∫ t : Torus n, _ ∂torusMeasure n) = _
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul, map_mul, starRingEnd_apply]
    congr 1
    rw [UnitAddTorus.mFourier_neg]
    simp
  exact congrArg (fun g : C(Torus n, ℂ) => g x) hconj

/-- Higher-order terms `∑_{1 ≤ |α| < r} (i^{|α|} α!)⁻¹ ∂_x^α ∂_ξ^α ā` of `a^{*_r}` in
`Γ^{m - 1}_{symResidReg r}(𝕋ⁿ)`. -/
def symAdjointHigher {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r) :
    SymbolClass n (m - 1) (symResidReg r) :=
  let S := ((multiIndexBall n (Nat.ceil r)).erase 0).attach
  let term : {α : MultiIndex n // α ∈ (multiIndexBall n (Nat.ceil r)).erase 0} →
      SymbolClass n (m - 1) (symResidReg r) := fun ⟨α, hα⟩ => by
    have hα1 : 1 ≤ Paradifferential.multiIndexAbs α := by
      have hne : α ≠ 0 := (Finset.mem_erase.mp hα).1
      by_contra hlt; push Not at hlt
      apply hne; ext i
      have hi : α i ≤ ∑ j : Fin n, α j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h0 : ∑ j : Fin n, α j = 0 := by change Paradifferential.multiIndexAbs α = 0; omega
      change α i = 0; omega
    have hαlt : (Paradifferential.multiIndexAbs α : ℝ) < r :=
      Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp (Finset.mem_erase.mp hα).2)
    have hα_abs : Paradifferential.multiIndexAbs α = LittlewoodPaley.multiIndexAbs α := rfl
    have hdiff_le : Paradifferential.multiIndexAbs α ≤ Nat.ceil r - 1 := by
      have := Nat.lt_ceil.mpr hαlt; omega
    set d : ℕ := (Nat.ceil r - 1) - Paradifferential.multiIndexAbs α
    have hreg_eq : r - (LittlewoodPaley.multiIndexAbs α : ℝ) - (d : ℝ) = symResidReg r := by
      unfold symResidReg
      have hd : (d : ℝ) = ((Nat.ceil r - 1 : ℕ) : ℝ) - (LittlewoodPaley.multiIndexAbs α : ℝ) := by
        rw [← hα_abs]; exact Nat.cast_sub hdiff_le
      linarith
    have hd_lt : (d : ℝ) < r - (LittlewoodPaley.multiIndexAbs α : ℝ) := by
      linarith [symResidReg_pos hr]
    let a0 := symDerivX α (by rw [← hα_abs]; exact hαlt.le) (symDerivXi α (symConj a))
    let a1 := symSubNatReg d hd_lt a0
    let a2 : SymbolClass n (m - (Paradifferential.multiIndexAbs α : ℝ)) (symResidReg r) :=
      symCastReg hreg_eq a1
    have hord : m - (Paradifferential.multiIndexAbs α : ℝ) ≤ m - 1 := by
      have h1 : (1 : ℝ) ≤ (Paradifferential.multiIndexAbs α : ℝ) := by exact_mod_cast hα1
      linarith
    exact symSmul ((Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹)
      (symWeakenOrder hord a2)
  { val := fun ξ => ∑ x ∈ S, (term x).val ξ
    smooth := ContDiffOn.sum fun x _ => (term x).smooth
    deriv_bound := fun k => by
      let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
      have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
      refine ⟨∑ x ∈ S, symbolSeminorm k (term x),
        Finset.sum_nonneg fun x _ => symbolSeminorm_nonneg k (term x), fun ξ hξ => ?_⟩
      have hcd : ∀ x ∈ S, ContDiffAt ℝ k (term x).val ξ := fun x _ =>
        ((term x).smooth.contDiffAt
          (hU_open.mem_nhds (show (1 / 4 : ℝ) < ‖ξ‖ by linarith))).of_le (by simp)
      have hsum_d :
          ∀ (F : Finset {α : MultiIndex n // α ∈ (multiIndexBall n (Nat.ceil r)).erase 0}),
          (∀ x ∈ F, ContDiffAt ℝ k (term x).val ξ) →
          iteratedFDeriv ℝ k (fun y => ∑ x ∈ F, (term x).val y) ξ =
            ∑ x ∈ F, iteratedFDeriv ℝ k (term x).val ξ := fun F hF => by
        classical
        induction F using Finset.induction with
        | empty =>
          change iteratedFDeriv ℝ k (fun _ => (0 : MetivierSpace n (symResidReg r))) ξ = 0
          cases k with
          | zero => ext v; simp
          | succ k =>
            exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)
              (0 : MetivierSpace n (symResidReg r))) ξ
        | @insert a s ha ih =>
          have hfn : (fun y => ∑ x ∈ insert a s, (term x).val y) =
              (term a).val + (fun y => ∑ x ∈ s, (term x).val y) :=
            funext fun y => Finset.sum_insert ha
          rw [hfn, Finset.sum_insert ha,
            iteratedFDeriv_add_apply (hF a (Finset.mem_insert_self a s))
              (ContDiffAt.sum fun x hx => hF x (Finset.mem_insert_of_mem hx)),
            ih fun x hx => hF x (Finset.mem_insert_of_mem hx)]
      rw [hsum_d S hcd]
      calc (eucBracket ξ) ^ ((k : ℝ) - (m - 1)) * ‖∑ x ∈ S, iteratedFDeriv ℝ k (term x).val ξ‖
          ≤ (eucBracket ξ) ^ ((k : ℝ) - (m - 1)) * ∑ x ∈ S, ‖iteratedFDeriv ℝ k (term x).val ξ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg (eucBracket_pos ξ).le _)
        _ = ∑ x ∈ S, (eucBracket ξ) ^ ((k : ℝ) - (m - 1)) * ‖iteratedFDeriv ℝ k (term x).val ξ‖ :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ S, symbolSeminorm k (term x) :=
            Finset.sum_le_sum fun x _ => le_symbolSeminorm le_rfl (term x) hξ }

theorem paraOp_symAdjoint_eq_conj_add_higher {n : ℕ} {m r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m r) (u : PeriodicDist n) :
    paraOp (symResidReg_pos hr) (symAdjoint hr a) u =
      paraOp hr (symConj a) u + paraOp (symResidReg_pos hr) (symAdjointHigher hr a) u := by
  have hval : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ((symAdjoint hr a).val ξ).toDist =
        ((symConj a).val ξ).toDist + ((symAdjointHigher hr a).val ξ).toDist := fun ξ => by
    have htoDist_sum :
        ∀ (F : Finset {α : MultiIndex n // α ∈ (multiIndexBall n (Nat.ceil r)).erase 0})
          (g : {α : MultiIndex n // α ∈ (multiIndexBall n (Nat.ceil r)).erase 0} →
            MetivierSpace n (symResidReg r)),
        (∑ x ∈ F, g x).toDist = ∑ x ∈ F, (g x).toDist := fun F g => by
      classical
      induction F using Finset.induction with
      | empty => rfl
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact congrArg ((g x).toDist + ·) ih
    have hhi : ((symAdjointHigher hr a).val ξ).toDist =
        ∑ α ∈ (multiIndexBall n (Nat.ceil r)).erase 0,
          (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
            PeriodicDist.distDeriv α (partialDerivMulti α (symConj a).val ξ).toDist := by
      let fterm : {α : MultiIndex n // α ∈ (multiIndexBall n (Nat.ceil r)).erase 0} →
          MetivierSpace n (symResidReg r) := fun ⟨α, hα⟩ =>
        let hαlt : (Paradifferential.multiIndexAbs α : ℝ) < r :=
          Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp (Finset.mem_erase.mp hα).2)
        let hα_abs : Paradifferential.multiIndexAbs α = LittlewoodPaley.multiIndexAbs α := rfl
        let hdiff_le : Paradifferential.multiIndexAbs α ≤ Nat.ceil r - 1 := by
          have := Nat.lt_ceil.mpr hαlt; omega
        let d : ℕ := (Nat.ceil r - 1) - Paradifferential.multiIndexAbs α
        let hreg_eq : r - (LittlewoodPaley.multiIndexAbs α : ℝ) - (d : ℝ) = symResidReg r := by
          unfold symResidReg
          have hd : (d : ℝ) =
              ((Nat.ceil r - 1 : ℕ) : ℝ) - (LittlewoodPaley.multiIndexAbs α : ℝ) := by
            rw [← hα_abs]; exact Nat.cast_sub hdiff_le
          linarith
        let hd_lt : (d : ℝ) < r - (LittlewoodPaley.multiIndexAbs α : ℝ) := by
          linarith [symResidReg_pos hr]
        ((Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹) •
          (symCastReg hreg_eq (symSubNatReg d hd_lt
            (symDerivX α (by rw [← hα_abs]; exact hαlt.le) (symDerivXi α (symConj a))))).val ξ
      have hval_eq : (symAdjointHigher hr a).val ξ =
          ∑ x ∈ ((multiIndexBall n (Nat.ceil r)).erase 0).attach, fterm x := rfl
      rw [hval_eq, htoDist_sum ((multiIndexBall n (Nat.ceil r)).erase 0).attach fterm,
        ← Finset.sum_attach ((multiIndexBall n (Nat.ceil r)).erase 0)]
      refine Finset.sum_congr rfl fun ⟨α, hα⟩ _ => ?_
      have hcast : ∀ {m' r₁ r₂ : ℝ} (h : r₁ = r₂) (w : SymbolClass n m' r₁),
          ((symCastReg h w).val ξ).toDist = (w.val ξ).toDist := by rintro m' r₁ _ rfl w; rfl
      change (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
        ((symCastReg _ _).val ξ).toDist = _
      rw [hcast]; rfl
    rw [symAdjoint_val_toDist hr a ξ, hhi]
    have h0_abs : Paradifferential.multiIndexAbs (0 : MultiIndex n) = 0 := by
      change ∑ _ : Fin n, (0 : ℕ) = 0; simp
    have h0_mem : (0 : MultiIndex n) ∈ multiIndexBall n (Nat.ceil r) :=
      mem_multiIndexBall_iff.mpr (by rw [h0_abs]; exact Nat.ceil_pos.mpr hr)
    rw [← Finset.add_sum_erase _ _ h0_mem]
    congr 1
    simp only [h0_abs, pow_zero, one_mul,
      show multiIndexFact (0 : MultiIndex n) = 1 by unfold multiIndexFact; simp,
      Nat.cast_one, inv_one, one_smul]
    have hpa : partialDerivMulti 0 (symConj a).val ξ = (symConj a).val ξ := by
      unfold partialDerivMulti
      have hgen : ∀ (k : ℕ) (_ : k = 0) (v : Fin k → EuclideanSpace ℝ (Fin n)),
          iteratedFDeriv ℝ k (symConj a).val ξ v = (symConj a).val ξ := by
        rintro _ rfl v; exact iteratedFDeriv_zero_apply v
      exact hgen _ h0_abs _
    rw [hpa]
    apply (PeriodicDist.distFourierEquiv n).injective; ext k
    change PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv 0 ((symConj a).val ξ).toDist) k =
      PeriodicDist.fourierCoeff n ((symConj a).val ξ).toDist k
    rw [PeriodicDist.fourierCoeff_distDeriv]; simp [fourierDerivSymbol]
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  change PeriodicDist.fourierCoeff n (paraOp (symResidReg_pos hr) (symAdjoint hr a) u) ξm =
    PeriodicDist.fourierCoeff n
      (paraOp hr (symConj a) u + paraOp (symResidReg_pos hr) (symAdjointHigher hr a) u) ξm
  rw [map_add, TempSeq.add_apply, fourierCoeff_paraOp, fourierCoeff_paraOp, fourierCoeff_paraOp]
  unfold paraOpCoeff; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [fourierCoeff_paraBlockSmooth _ hj2, fourierCoeff_paraBlockSmooth _ hj2,
    fourierCoeff_paraBlockSmooth _ hj2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hval, map_add, TempSeq.add_apply, mul_add, mul_add]

/-- **Principal adjoint remainder CLM** `(T_A)^* - T_{A^H} : (H^s)^N →L[ℂ]
(H^{s - m + min 1 r})^N` for ALL `r > 0`. -/
def matParaAdjointSubConjCLM {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (A : MatrixSymbol n N m r) :
    VecSobolevHL2 n N s →L[ℂ] VecSobolevHL2 n N (s - m + min 1 r) :=
  let h1 : s - m + min 1 r ≤ s - m + r := by linarith [min_le_right 1 r]
  let h2 : s - m + min 1 r ≤ s - (m - 1) := by linarith [min_le_left 1 r]
  let remR : VecSobolevHL2 n N s →L[ℂ] VecSobolevHL2 n N (s - m + r) :=
    ((vecSobolevHL2Equiv n N (s - m + r)).symm.toContinuousLinearMap.comp
      (matParaAdjointRemainderCLM hr s A)).comp
      (vecSobolevHL2Equiv n N s).toContinuousLinearMap
  let matHi : MatrixSymbol n N (m - 1) (symResidReg r) :=
    fun i j => symAdjointHigher hr (A j i)
  (vecSobolevHL2Embed h1).comp remR +
    (vecSobolevHL2Embed h2).comp (matParaOpSobolevCLM (symResidReg_pos hr) s matHi)

@[simp]
theorem matParaAdjointSubConjCLM_toDist {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (A : MatrixSymbol n N m r) (u : VecSobolevHL2 n N s) (i : Fin N) :
    (matParaAdjointSubConjCLM hr s A u i).toDist =
      matParaAdjoint hr A (fun j => (u j).toDist) i -
        matParaOp hr (matSymConjTranspose A) (fun j => (u j).toDist) i := by
  simp only [matParaAdjointSubConjCLM, add_apply,
    ContinuousLinearMap.comp_apply]
  change (matParaAdjointRemainderCLM hr s A (vecSobolevHL2Equiv n N s u) i).toDist +
    (matParaOpSobolevCLM (symResidReg_pos hr) s
      (fun a b => symAdjointHigher hr (A b a)) u i).toDist = _
  rw [matParaAdjointRemainderCLM_toDist, matParaOpSobolevCLM_toDist]
  have hsplit : matParaOp (symResidReg_pos hr) (matSymAdjoint hr A) (fun j => (u j).toDist) i =
      matParaOp hr (matSymConjTranspose A) (fun j => (u j).toDist) i +
        matParaOp (symResidReg_pos hr) (fun a b => symAdjointHigher hr (A b a))
          (fun j => (u j).toDist) i := by
    simp only [matParaOp_apply, matSymAdjoint, matSymConjTranspose, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => paraOp_symAdjoint_eq_conj_add_higher hr (A j i) _
  change matParaAdjoint hr A (fun j => (u j).toDist) i -
      matParaOp (symResidReg_pos hr) (matSymAdjoint hr A) (fun j => (u j).toDist) i + _ = _
  rw [hsplit]; abel

/-- **Bessel-lift commutator CLM** `[J^s, T_A] : (H^σ)^N →L[ℂ]
(H^{σ - s - m + min 1 r})^N` for ALL `r > 0`, `s, σ ∈ ℝ`. -/
def besselLiftCommMatParaOpCLM {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s σ : ℝ)
    (A : MatrixSymbol n N m r) :
    VecSobolevHL2 n N σ →L[ℂ] VecSobolevHL2 n N (σ - s - m + min 1 r) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let Jsym : MatrixSymbol n N s r := matBesselSymbol n N s r
  let D : VecSobolevHL2 n N σ →L[ℂ] VecSobolevHL2 n N (σ - s - m + min 1 r) :=
    ((vecSobolevHL2Equiv n N (σ - s - m + min 1 r)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun i =>
        (besovTwoTwoEquivSobolevH n (σ - s - m + min 1 r)).toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℂ) i)).comp
        ((matParaCommRemainderCLM hr σ (p := 2) (q := 2) Jsym A).comp
          (ContinuousLinearMap.pi fun i =>
            (besovTwoTwoEquivSobolevH n σ).symm.toContinuousLinearMap.comp
              ((ContinuousLinearMap.proj (R := ℂ) i).comp
                (vecSobolevHL2Equiv n N σ).toContinuousLinearMap)))))
  let Svec (t₁ t₂ : ℝ) : VecSobolevHL2 n N t₁ →L[ℂ] VecSobolevHL2 n N t₂ :=
    (vecSobolevHL2Equiv n N t₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i =>
        (besselSymbolSubPotentialCLM (s := s) hr t₁ t₂).comp
          ((ContinuousLinearMap.proj (R := ℂ) i).comp
            (vecSobolevHL2Equiv n N t₁).toContinuousLinearMap))
  exact D - (Svec (σ - m) (σ - s - m + min 1 r)).comp (matParaOpSobolevCLM hr σ A) +
    (vecSobolevHL2Embed (by linarith : σ - s - m + min 1 r ≤ σ - s - m + min 1 r + m - m)).comp
      ((matParaOpSobolevCLM hr (σ - s - m + min 1 r + m) A).comp
        (Svec σ (σ - s - m + min 1 r + m)))

@[simp]
theorem besselLiftCommMatParaOpCLM_toDist {n N : ℕ} {m r : ℝ} (hr : 0 < r) (s σ : ℝ)
    (A : MatrixSymbol n N m r) (u : VecSobolevHL2 n N σ) (i : Fin N) :
    (besselLiftCommMatParaOpCLM hr s σ A u i).toDist =
      besselPotential s (matParaOp hr A (fun j => (u j).toDist) i) -
        matParaOp hr A (fun j => besselPotential s (u j).toDist) i := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hcomm_zero : matParaOp hr (matSymComm hr (matBesselSymbol n N s r) A)
      (fun j => (u j).toDist) i = 0 := by
    have hval0 : ∀ a b ξ, ((matSymComm hr (matBesselSymbol n N s r) A a b).val ξ).toDist =
        ((matSymZero n N (s + m) r a b).val ξ).toDist := fun a b ξ => by
      have hmul_eq : ∀ (a' b' : Fin N),
          ((matSymMul hr (matBesselSymbol n N s r) A a' b').val ξ).toDist =
            ((matSymCastOrder (add_comm m s)
              (matSymMul hr A (matBesselSymbol n N s r)) a' b').val ξ).toDist := fun a' b' => by
        change _ = ((symCastOrder (add_comm m s)
          (matSymMul hr A (matBesselSymbol n N s r) a' b')).val ξ).toDist
        rw [symCastOrder_val_toDist]
        simp only [matSymMul, symFinSum_val_toDist]
        have hL : ∑ k : Fin N, ((symMul hr (matBesselSymbol n N s r a' k) (A k b')).val ξ).toDist =
            ((symMul hr (besselSymbol n s r) (A a' b')).val ξ).toDist := by
          refine (Finset.sum_eq_single a' (fun k _ hne => ?_)
            (fun h => (h (Finset.mem_univ a')).elim)).trans (by simp [matBesselSymbol])
          dsimp only [symMul, matBesselSymbol]
          rw [ite_eq_right hne.symm, show (symZero n s r).val ξ = 0 from rfl,
            map_zero, zero_apply]; rfl
        have hR : ∑ k : Fin N, ((symMul hr (A a' k) (matBesselSymbol n N s r k b')).val ξ).toDist =
            ((symMul hr (A a' b') (besselSymbol n s r)).val ξ).toDist := by
          refine (Finset.sum_eq_single b' (fun k _ hne => ?_)
            (fun h => (h (Finset.mem_univ b')).elim)).trans (by simp [matBesselSymbol])
          dsimp only [symMul, matBesselSymbol]
          rw [ite_eq_right hne, show (symZero n s r).val ξ = 0 from rfl, map_zero]; rfl
        rw [hL, hR]
        change (metivierMul n hr ((besselSymbol n s r).val ξ) ((A a' b').val ξ)).toDist =
          (metivierMul n hr ((A a' b').val ξ) ((besselSymbol n s r).val ξ)).toDist
        rw [metivierMul_comm hr]
      have hsub : ((matSymSub (matSymMul hr (matBesselSymbol n N s r) A)
          (matSymCastOrder (add_comm m s)
            (matSymMul hr A (matBesselSymbol n N s r))) a b).val ξ).toDist =
          ((matSymMul hr (matBesselSymbol n N s r) A a b).val ξ).toDist -
          ((matSymCastOrder (add_comm m s)
            (matSymMul hr A (matBesselSymbol n N s r)) a b).val ξ).toDist := by
        change ((matSymMul hr (matBesselSymbol n N s r) A a b).val ξ).toDist +
          (-1 : ℂ) • ((matSymCastOrder (add_comm m s)
            (matSymMul hr A (matBesselSymbol n N s r)) a b).val ξ).toDist = _
        rw [neg_one_smul, sub_eq_add_neg]
      rw [matSymComm, hsub, hmul_eq a b, sub_self]; rfl
    rw [matParaOp_eq_of_val_toDist_eq hr hr _ (matSymZero n N (s + m) r) hval0, matParaOp_zero]; rfl
  have hS_eq : ∀ (w : VecPeriodicDist n N) (k : Fin N),
      matParaOp hr (matBesselSymbol n N s r) w k =
        paraOp hr (besselSymbol n s r) (w k) := fun w k => by
    rw [matParaOp_apply]
    refine (Finset.sum_eq_single k (fun j _ hne => ?_)
      (fun h => (h (Finset.mem_univ k)).elim)).trans (by simp [matBesselSymbol])
    simp [matBesselSymbol, hne.symm, paraOp_zero_eq hr]
  have hdef : (besselLiftCommMatParaOpCLM hr s σ A u i).toDist =
      (besovTwoTwoEquivSobolevH n (σ - s - m + min 1 r)
        (matParaCommRemainderCLM hr σ (p := 2) (q := 2) (matBesselSymbol n N s r) A
          (fun j => (besovTwoTwoEquivSobolevH n σ).symm (u j)) i)).toDist -
      (besselSymbolSubPotentialCLM (s := s) hr (σ - m) (σ - s - m + min 1 r)
        (matParaOpSobolevCLM hr σ A u i)).toDist +
      (matParaOpSobolevCLM hr (σ - s - m + min 1 r + m) A
        (WithLp.toLp 2 (fun j => besselSymbolSubPotentialCLM (s := s) hr σ
          (σ - s - m + min 1 r + m) (u j))) i).toDist := rfl
  rw [hdef, besselSymbolSubPotentialCLM_toDist, matParaOpSobolevCLM_toDist,
    matParaOpSobolevCLM_toDist]
  have hD : (besovTwoTwoEquivSobolevH n (σ - s - m + min 1 r)
      (matParaCommRemainderCLM hr σ (p := 2) (q := 2) (matBesselSymbol n N s r) A
        (fun j => (besovTwoTwoEquivSobolevH n σ).symm (u j)) i)).toDist =
      paraOp hr (besselSymbol n s r) (matParaOp hr A (fun j => (u j).toDist) i) -
        matParaOp hr A (fun j => paraOp hr (besselSymbol n s r) (u j).toDist) i := by
    change (matParaCommRemainderCLM hr σ (p := 2) (q := 2) (matBesselSymbol n N s r) A
      (fun j => (besovTwoTwoEquivSobolevH n σ).symm (u j)) i).toDist = _
    have hu_eq : (fun j => ((besovTwoTwoEquivSobolevH n σ).symm (u j)).toDist) =
        fun j => (u j).toDist := rfl
    rw [matParaCommRemainderCLM_toDist, hu_eq, hcomm_zero, sub_zero, hS_eq]
    congr 1; exact congrArg (matParaOp hr A · i) (funext fun j => hS_eq _ j)
  have hS_lin : matParaOp hr A
      (fun j => (besselSymbolSubPotentialCLM (s := s) hr σ
        (σ - s - m + min 1 r + m) (u j)).toDist) i =
      matParaOp hr A (fun j => paraOp hr (besselSymbol n s r) (u j).toDist) i -
        matParaOp hr A (fun j => besselPotential s (u j).toDist) i := by
    simp only [besselSymbolSubPotentialCLM_toDist]
    exact congrFun (map_sub (matParaOp hr A)
      (fun j => paraOp hr (besselSymbol n s r) (u j).toDist)
      (fun j => besselPotential s (u j).toDist)) i
  rw [hD, hS_lin]; abel

end BotgeAnalysis3Lean.Frontiers
