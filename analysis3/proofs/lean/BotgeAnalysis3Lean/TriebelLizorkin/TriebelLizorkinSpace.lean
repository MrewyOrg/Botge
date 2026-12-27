/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.TriebelLizorkin.TriebelLizorkinNorm
public import BotgeAnalysis3Lean.Besov.BesovLifting
public import BotgeAnalysis3Lean.Paradifferential.MultivariateCalculus

/-!
# Triebel–Lizorkin Spaces `F^s_{p,q}(𝕋ⁿ)`: Partition Invariance, Multipliers, and Lifting

This module completes Theorem 3.2 (`thm:book-triebel-lizorkin-core`) of Analysis Book Three on
`𝕋ⁿ = UnitAddTorus (Fin n)` for `s ∈ ℝ`, `1 < p < ∞`, and `1 < q ≤ ∞`, building on
`TriebelLizorkinNorm` and reusing `Besov.AdmissibleDyadicPartition` and `Besov.besselPotential`:

* **Partition invariance** (`partitionTLSeqNormENN`, `partitionTriebelLizorkinNorm`,
  `canonicalDyadicPartition_triebelLizorkinNorm`, `triebelLizorkinNorm_partition_le`,
  `triebelLizorkinNorm_partition_equiv`): any two admissible smooth dyadic partitions of unity
  induce equivalent norms on `F^s_{p,q}(𝕋ⁿ)`.
* **Smooth dyadic order-0 multipliers** (`IsOrderZeroSymbol`, `orderZeroMultiplier`,
  `triebelLizorkinNorm_orderZeroMultiplier_le`, `orderZeroMultiplierCLM`): boundedness of smooth
  order-0 Fourier multipliers on `F^s_{p,q}(𝕋ⁿ)`.
* **Bessel potential lifting** (`triebelLizorkinNorm_besselPotential_le`,
  `triebelLizorkinNorm_besselPotential_equiv`, `tlBesselPotentialEquiv`): for every `σ ∈ ℝ`,
  `J^σ = (1 - Δ)^{σ/2} : TriebelLizorkinSpace n s p q ≃L[ℂ] TriebelLizorkinSpace n (s - σ) p q`
  is a topological linear isomorphism with inverse `J^{-σ}`.
* **Theorem 3.2** (`BotgeAnalysis3Lean.TriebelLizorkin.thm_triebel_lizorkin_core`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal FourierTransform NNReal RealInnerProductSpace
open scoped SchwartzMap Topology
open Filter MeasureTheory Set BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.TriebelLizorkin

/-! ### Part 4: Partition invariance (`Theorem 3.2 (2a)`) -/

/-- Pointwise `ℓ^q` weighted dyadic sequence norm associated to an `AdmissibleDyadicPartition`. -/
def partitionTLSeqNormENN {n : ℕ} (P : AdmissibleDyadicPartition n) (s : ℝ) (q : ℝ≥0∞)
    (u : PeriodicDist n) (x : Torus n) : ℝ≥0∞ :=
  lqSeqNormENN q (fun k : ℕ =>
    dyadicWeight s (dyadicIdx k) * ‖P.blockFun (dyadicIdx k) u x‖ₑ)

/-- Triebel–Lizorkin norm `‖u‖_{F^s_{p,q}(P)}` induced by an `AdmissibleDyadicPartition`. -/
def partitionTriebelLizorkinNorm {n : ℕ} (P : AdmissibleDyadicPartition n) (s : ℝ) (p q : ℝ≥0∞)
    (u : PeriodicDist n) : ℝ≥0∞ :=
  eLpNorm (partitionTLSeqNormENN P s q u) p (torusMeasure n)

theorem measurable_partitionTLSeqNormENN {n : ℕ} (P : AdmissibleDyadicPartition n) (s : ℝ)
    (q : ℝ≥0∞) (u : PeriodicDist n) : Measurable (partitionTLSeqNormENN P s q u) := by
  unfold partitionTLSeqNormENN lqSeqNormENN
  have hm : ∀ k : ℕ, Measurable fun x : Torus n =>
      dyadicWeight s (dyadicIdx k) * ‖P.blockFun (dyadicIdx k) u x‖ₑ := fun k =>
    measurable_const.mul (P.blockSmooth (dyadicIdx k) u).onTorus.continuous.measurable.eNorm
  by_cases hqt : q = ⊤
  · simp only [hqt, ↓reduceIte]; exact Measurable.iSup hm
  · simp only [hqt, ↓reduceIte]
    exact (Measurable.tsum fun k => (hm k).pow_const q.toReal).pow_const _

theorem partitionTriebelLizorkinNorm_of_ne_zero_ne_top {n : ℕ} (P : AdmissibleDyadicPartition n)
    (s : ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (q : ℝ≥0∞) (u : PeriodicDist n) :
    partitionTriebelLizorkinNorm P s p q u =
      (∫⁻ x, partitionTLSeqNormENN P s q u x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) := by
  unfold partitionTriebelLizorkinNorm eLpNorm eLpNorm'
  simp only [hp0, hpt, ↓reduceIte,
    (measurable_partitionTLSeqNormENN P s q u).aestronglyMeasurable, one_div]; rfl

theorem canonicalDyadicPartition_triebelLizorkinNorm (n : ℕ) (s : ℝ) (p q : ℝ≥0∞)
    (u : PeriodicDist n) :
    partitionTriebelLizorkinNorm (canonicalDyadicPartition n) s p q u =
      triebelLizorkinNorm s p q u := by
  have hblk : ∀ j : ℤ, (canonicalDyadicPartition n).blockSmooth j u = lpBlockSmooth j u := by
    intro j; apply (smoothFourierEquiv n).injective; ext m
    change ((canonicalDyadicPartition n).blockSmooth j u).fourierCoeff m =
      (lpBlockSmooth j u).fourierCoeff m
    rw [(canonicalDyadicPartition n).fourierCoeff_blockSmooth, fourierCoeff_lpBlockSmooth]
    congr 1; unfold AdmissibleDyadicPartition.bump dyadicBump canonicalDyadicPartition
    by_cases h1 : j < -1
    · simp [h1]
    · by_cases h2 : j = -1 <;> simp [h1, h2] <;> rfl
  unfold partitionTriebelLizorkinNorm triebelLizorkinNorm partitionTLSeqNormENN tlSeqNormENN
    AdmissibleDyadicPartition.blockFun lpBlockFun
  simp_rw [hblk]

private theorem bump_sum_overlap {n : ℕ} (P₁ P₂ : AdmissibleDyadicPartition n) {j : ℤ}
    (hj : -1 ≤ j) (ξ : EuclideanSpace ℝ (Fin n)) :
    P₂.bump j ξ =
      ∑ d ∈ Finset.Icc (-(P₁.overlapBand P₂ : ℤ)) (P₁.overlapBand P₂ : ℤ),
        P₂.bump j ξ * P₁.bump (j + d) ξ := by
  have hpu : ∑ d ∈ Finset.Icc (-(P₁.overlapBand P₂ : ℤ)) (P₁.overlapBand P₂ : ℤ),
      P₂.bump j ξ * P₁.bump (j + d) ξ =
      P₂.bump j ξ * (P₁.chi ξ + ∑' k : ℕ, P₁.phi ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) := by
    have hfin : ∃ J : ℕ, ∀ k : ℕ, J ≤ k → P₁.phi ((2 : ℝ) ^ (-(k : ℤ)) • ξ) = 0 := by
      obtain ⟨J, hJ⟩ := exists_nat_gt (‖ξ‖ / P₁.phiInner)
      refine ⟨J, fun k hk => P₁.phi_support_inner _ ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg two_pos.le _), zpow_neg, zpow_natCast,
        inv_mul_le_iff₀ (pow_pos two_pos k)]
      have h1 : ‖ξ‖ / P₁.phiInner < (2 : ℝ) ^ k :=
        hJ.trans_le (by
          exact_mod_cast ((Nat.lt_two_pow_self (n := J)).le.trans
            (pow_le_pow_right₀ (by norm_num) hk)))
      exact ((div_lt_iff₀ P₁.phiInner_pos).mp h1).le
    obtain ⟨J, hJ⟩ := hfin
    rw [tsum_eq_sum (s := Finset.range J) fun k hk => hJ k (not_lt.mp (Finset.mem_range.not.mp hk))]
    set N₀ := P₁.overlapBand P₂
    let K : ℕ := max J (j.toNat + N₀ + 2)
    have hsum_K : P₁.chi ξ + ∑ k ∈ Finset.range J, P₁.phi ((2 : ℝ) ^ (-(k : ℤ)) • ξ) =
        ∑ m ∈ Finset.Ico (-1 : ℤ) (K : ℤ), P₁.bump m ξ := by
      have hsplit : Finset.Ico (-1 : ℤ) (K : ℤ) =
          insert (-1 : ℤ) (Finset.Ico (0 : ℤ) (K : ℤ)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hm1 : P₁.bump (-1) ξ = P₁.chi ξ := by simp [AdmissibleDyadicPartition.bump]
      rw [hm1]; congr 1
      have hbij : ∑ m ∈ Finset.Ico (0 : ℤ) (K : ℤ), P₁.bump m ξ =
          ∑ k ∈ Finset.range K, P₁.phi ((2 : ℝ) ^ (-(k : ℤ)) • ξ) := by
        refine Finset.sum_nbij (fun m => m.toNat)
          (fun m hm => Finset.mem_coe.mpr (Finset.mem_range.mpr (by
            simp only [Finset.mem_Ico] at hm; omega)))
          (fun a ha b hb h => by
            simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
            have h' := congrArg Int.ofNat h
            simp only [Int.ofNat_eq_natCast, Int.toNat_of_nonneg ha.1,
              Int.toNat_of_nonneg hb.1] at h'
            exact h')
          (fun k hk => ⟨(k : ℤ), Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by
            simp only [Finset.mem_coe, Finset.mem_range] at hk; omega⟩), Int.toNat_natCast k⟩)
          (fun m hm => by
            simp only [Finset.mem_Ico] at hm
            have h1 : ¬m < -1 := by omega
            have h2 : m ≠ -1 := by omega
            simp only [AdmissibleDyadicPartition.bump, h1, h2, ↓reduceIte,
              Int.toNat_of_nonneg hm.1])
      rw [hbij]
      dsimp only [K]
      exact Finset.sum_subset (Finset.range_mono (le_max_left J _))
        fun k _ hk => hJ k (not_lt.mp (Finset.mem_range.not.mp hk))
    rw [hsum_K, Finset.mul_sum]
    have hshift : ∑ d ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), P₂.bump j ξ * P₁.bump (j + d) ξ =
        ∑ m ∈ Finset.Icc (j - (N₀ : ℤ)) (j + (N₀ : ℤ)), P₂.bump j ξ * P₁.bump m ξ :=
      Finset.sum_nbij (fun d => j + d)
        (fun d hd => by simp only [Finset.mem_Icc] at hd ⊢; omega)
        (fun _ _ _ _ h => add_left_cancel h)
        (fun m hm => ⟨m - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hm; omega)), add_sub_cancel j m⟩)
        (fun _ _ => rfl)
    rw [hshift]
    let S₁ := Finset.Icc (j - (N₀ : ℤ)) (j + (N₀ : ℤ))
    let S₂ := Finset.Ico (-1 : ℤ) (K : ℤ)
    have h1 := Finset.sum_subset (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))
      (f := fun m => P₂.bump j ξ * P₁.bump m ξ) fun m _ hm =>
      P₁.bump_mul_eq_zero_of_overlapBand P₂ (by
        simp only [S₁, N₀, Finset.mem_Icc, not_and_or, not_le] at hm
        rcases hm with hlt | hgt
        · rw [abs_of_pos (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega) ξ
    have h2 := Finset.sum_subset (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))
      (f := fun m => P₂.bump j ξ * P₁.bump m ξ) fun m hmB hm => by
        simp only [S₂, Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
        rcases hm with hlt | hge
        · simp [AdmissibleDyadicPartition.bump, hlt]
        · have hmem1 : m ∈ S₁ :=
            (Finset.mem_union.mp hmB).resolve_right (by simp only [S₂, Finset.mem_Ico]; omega)
          simp only [S₁, Finset.mem_Icc] at hmem1; exfalso; dsimp [K] at hge; omega
    exact h1.trans h2.symm
  rw [hpu, P₁.partition_of_unity ξ, mul_one]

private theorem enorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.ofReal r‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem finset_sum_fourierCoeff {n : ℕ} {ι : Type*} (S : Finset ι)
    (g : ι → SmoothPeriodic n) (m : Freq n) :
    (∑ r ∈ S, g r).fourierCoeff m = ∑ r ∈ S, (g r).fourierCoeff m := by
  classical
  induction S using Finset.induction with
  | empty => change (smoothToSchw n (0 : SmoothPeriodic n)) m = 0; rw [map_zero]; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]

/-- One-sided partition invariance bound for `AdmissibleDyadicPartition` (`1 < p < ∞`,
`1 < q ≤ ∞`). -/
theorem triebelLizorkinNorm_partition_le {n : ℕ} (P₁ P₂ : AdmissibleDyadicPartition n) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PeriodicDist n,
      partitionTriebelLizorkinNorm P₂ s p q u ≤
        ENNReal.ofReal C * partitionTriebelLizorkinNorm P₁ s p q u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt.ne).mpr hp
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr
  set N₀ : ℕ := P₁.overlapBand P₂
  set R : ℝ := max P₂.chiRadius P₂.phiOuter
  have hR_nn : 0 ≤ R := le_trans P₂.chiRadius_pos.le (le_max_left _ _)
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_schwartz_deriv_bound P₂.chi (2 * n + 2)
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_schwartz_deriv_bound P₂.phi (2 * n + 2)
  set M : ℝ := max M₁ M₂ + 1
  have hM_pos : 0 < M := by positivity
  set C_supp : ℝ := max 1 (max P₁.chiRadius (P₁.phiOuter * (2 : ℝ) ^ N₀))
  have hCsupp : 1 ≤ C_supp := le_max_left _ _
  let lam : ℕ → ℝ := fun k => if k = 0 then 1 else (2 : ℝ) ^ (k - 1)
  have hlam : ∀ k, 1 ≤ lam k := fun k => by
    dsimp [lam]; split_ifs
    · exact le_rfl
    · exact one_le_pow₀ (by norm_num)
  let η : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := fun k => if k = 0 then P₂.chi else P₂.phi
  have hη_supp : ∀ k ξ, R < ‖ξ‖ → η k ξ = 0 := fun k ξ hξ => by
    dsimp [η]; split_ifs
    · exact P₂.chi_support ξ (lt_of_le_of_lt (le_max_left _ _) hξ).le
    · exact P₂.phi_support_outer ξ (lt_of_le_of_lt (le_max_right _ _) hξ).le
  have hη_deriv : ∀ k, ∀ d ≤ 2 * n + 2, ∀ ξ, ‖iteratedFDeriv ℝ d (η k) ξ‖ ≤ M := fun k d hd ξ => by
    dsimp [η]; split_ifs
    · exact (hM₁ d hd ξ).trans (by dsimp [M]; linarith [le_max_left M₁ M₂])
    · exact (hM₂ d hd ξ).trans (by dsimp [M]; linarith [le_max_right M₁ M₂])
  set C_mult : ℝ := vectorMultiplierConst n p.toReal q (n + 1 : ℝ) C_supp *
    (fourierDecayConst n (2 * n + 2) R * M)
  have hCmult_pos : 0 < C_mult :=
    mul_pos (vectorMultiplierConst_pos n hpr hq _ _)
      (mul_pos (fourierDecayConst_pos n (2 * n + 2) R) hM_pos)
  set C_tot : ℝ := ((2 * N₀ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((N₀ : ℝ) * |s|) * C_mult
  refine ⟨C_tot, by positivity, fun u => ?_⟩
  rw [partitionTriebelLizorkinNorm_of_ne_zero_ne_top P₂ s hp0 hpt.ne,
    partitionTriebelLizorkinNorm_of_ne_zero_ne_top P₁ s hp0 hpt.ne]
  let D : Finset ℤ := Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
  let piece : ℤ → ℕ → SmoothPeriodic n := fun d k =>
    Complex.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) •
      (∑ m ∈ freqBox n (P₂.freqBound (dyadicIdx k)),
        (P₂.bump (dyadicIdx k) (freqToEuc m) * P₁.bump (dyadicIdx k + d) (freqToEuc m) *
          PeriodicDist.fourierCoeff n u m) • SmoothPeriodic.fourierChar m)
  have hpiece_fc : ∀ (d : ℤ) (k : ℕ) (m : Freq n), (piece d k).fourierCoeff m =
      Complex.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) *
        (P₂.bump (dyadicIdx k) (freqToEuc m) * P₁.bump (dyadicIdx k + d) (freqToEuc m) *
          PeriodicDist.fourierCoeff n u m) := fun d k m => by
    dsimp only [piece]
    rw [SmoothPeriodic.fourierCoeff_smul, finset_sum_fourierCoeff]
    congr 1
    by_cases hm : m ∈ freqBox n (P₂.freqBound (dyadicIdx k))
    · rw [Finset.sum_eq_single m]
      · rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]; simp
      · intro r _ hrm
        rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]; simp [hrm]
      · exact fun h => absurd hm h
    · have hb0 : P₂.bump (dyadicIdx k) (freqToEuc m) = 0 := by
        by_contra hne; exact hm (P₂.mem_freqBox_of_bump_ne_zero hne)
      rw [hb0, zero_mul, zero_mul]
      exact Finset.sum_eq_zero fun r hr => by
        have hrm : r ≠ m := fun heq => hm (heq ▸ hr)
        rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]; simp [hrm]
  have hdecomp : ∀ (k : ℕ) (x : Torus n),
      dyadicWeight s (dyadicIdx k) * ‖P₂.blockFun (dyadicIdx k) u x‖ₑ ≤
        ∑ d ∈ D, ‖(piece d k).onTorus x‖ₑ := fun k x => by
    have hsum_sp : Complex.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) •
        P₂.blockSmooth (dyadicIdx k) u = ∑ d ∈ D, piece d k := by
      apply (smoothFourierEquiv n).injective; ext m
      change (Complex.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) •
          P₂.blockSmooth (dyadicIdx k) u).fourierCoeff m = (∑ d ∈ D, piece d k).fourierCoeff m
      rw [SmoothPeriodic.fourierCoeff_smul, P₂.fourierCoeff_blockSmooth, finset_sum_fourierCoeff,
        Finset.sum_congr rfl fun d _ => hpiece_fc d k m, ← Finset.mul_sum, ← Finset.sum_mul,
        ← bump_sum_overlap P₁ P₂ (dyadicIdx_ge k)]
    have hval_eq : dyadicWeight s (dyadicIdx k) * ‖P₂.blockFun (dyadicIdx k) u x‖ₑ =
        ‖(∑ d ∈ D, piece d k).onTorus x‖ₑ := by
      rw [← hsum_sp, SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply, smul_eq_mul, eNorm_mul,
        dyadicWeight_of_ge (dyadicIdx_ge k),
        enorm_ofReal_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]; rfl
    rw [hval_eq]
    have hsum_on : ∀ (S : Finset ℤ) (g : ℤ → SmoothPeriodic n),
        ‖(∑ d ∈ S, g d).onTorus x‖ₑ ≤ ∑ d ∈ S, ‖(g d).onTorus x‖ₑ := fun S g => by
      classical
      induction S using Finset.induction with
      | empty =>
        have h0 : (0 : SmoothPeriodic n).onTorus x = 0 := by
          obtain ⟨t, rfl⟩ := torusMk_surjective n x; simp
        simp [h0]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.onTorus_add,
          ContinuousMap.add_apply]
        exact (eNorm_add_le _ _).trans (add_le_add le_rfl ih)
    exact hsum_on D (fun d => piece d k)
  have hshift_bd : ∀ d ∈ D,
      (∫⁻ x, lqSeqNormENN q (fun k => ‖(piece d k).onTorus x‖ₑ) ^ p.toReal
        ∂(torusMeasure n)) ^ (1 / p.toReal) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|) * C_mult) *
        (∫⁻ x, partitionTLSeqNormENN P₁ s q u x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) := by
    intro d hd
    have hd_abs : |d| ≤ (N₀ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hd)
    let v : ℕ → SmoothPeriodic n := fun k =>
      Complex.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) • P₁.blockSmooth (dyadicIdx k + d) u
    have hv_supp : ∀ k (m : Freq n), C_supp * lam k < ‖freqToEuc m‖ → (v k).fourierCoeff m = 0 := by
      intro k m hm
      dsimp only [v]; rw [SmoothPeriodic.fourierCoeff_smul, P₁.fourierCoeff_blockSmooth]
      have hb0 : P₁.bump (dyadicIdx k + d) (freqToEuc m) = 0 := by
        by_cases h1 : dyadicIdx k + d < -1
        · simp [AdmissibleDyadicPartition.bump, h1]
        · by_cases h2 : dyadicIdx k + d = -1
          · simp only [AdmissibleDyadicPartition.bump, h2, ↓reduceIte]
            refine P₁.chi_support _ ?_
            have h1' : P₁.chiRadius ≤ C_supp := (le_max_left _ _).trans (le_max_right 1 _)
            nlinarith [hlam k, P₁.chiRadius_pos]
          · simp only [AdmissibleDyadicPartition.bump, h1, h2, ↓reduceIte]
            refine P₁.phi_support_outer _ ?_
            rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg two_pos.le _), zpow_neg,
              le_inv_mul_iff₀ (zpow_pos two_pos _)]
            have hpow_le : (2 : ℝ) ^ (dyadicIdx k + d) ≤ (2 : ℝ) ^ (N₀ : ℤ) * lam k := by
              have hlam_eq : lam k = (2 : ℝ) ^ (max (0 : ℤ) (dyadicIdx k)) := by
                rcases k with _ | k'
                · simp [lam, dyadicIdx]
                · simp [lam, dyadicIdx]
              rw [hlam_eq, ← zpow_add₀ two_pos.ne']
              exact zpow_le_zpow_right₀ one_le_two (by
                have := le_max_right (0 : ℤ) (dyadicIdx k)
                have := (abs_le.mp hd_abs).2; omega)
            have hpo : 0 < P₁.phiOuter := P₁.phiInner_pos.trans P₁.phiInner_lt_phiOuter
            have hC_ge : P₁.phiOuter * (2 : ℝ) ^ N₀ ≤ C_supp :=
              (le_max_right _ _).trans (le_max_right 1 _)
            calc (2 : ℝ) ^ (dyadicIdx k + d) * P₁.phiOuter
                = P₁.phiOuter * (2 : ℝ) ^ (dyadicIdx k + d) := mul_comm _ _
              _ ≤ P₁.phiOuter * ((2 : ℝ) ^ (N₀ : ℤ) * lam k) :=
                  mul_le_mul_of_nonneg_left hpow_le hpo.le
              _ = (P₁.phiOuter * (2 : ℝ) ^ N₀) * lam k := by rw [zpow_natCast]; ring
              _ ≤ C_supp * lam k := mul_le_mul_of_nonneg_right hC_ge (by linarith [hlam k])
              _ ≤ ‖freqToEuc m‖ := hm.le
      simp [hb0]
    have hconv_eq : ∀ (k : ℕ) (x : Torus n),
        (piece d k).onTorus x =
          torusConv (periodize n (dilateSchwartz (lam k) (lt_of_lt_of_le zero_lt_one (hlam k))
            (𝓕⁻ (η k)))).onTorus (v k).onTorus x := fun k x => by
      refine smoothPeriodic_eq_torusConv_of_fourierCoeff _ (η k) (v k) (piece d k) (fun m => ?_) x
      rw [hpiece_fc d k m]
      dsimp only [v]; rw [SmoothPeriodic.fourierCoeff_smul, P₁.fourierCoeff_blockSmooth]
      have hbump_eq : η k ((lam k)⁻¹ • freqToEuc m) = P₂.bump (dyadicIdx k) (freqToEuc m) := by
        rcases k with _ | k'
        · simp [η, lam, AdmissibleDyadicPartition.bump, dyadicIdx]
        · have h1 : ¬dyadicIdx (k' + 1) < -1 := by unfold dyadicIdx; omega
          have h2 : dyadicIdx (k' + 1) ≠ -1 := by unfold dyadicIdx; omega
          have h3 : -dyadicIdx (k' + 1) = -(k' : ℤ) := by unfold dyadicIdx; omega
          simp [η, lam, AdmissibleDyadicPartition.bump, h1, h2, h3, zpow_neg, zpow_natCast]
      rw [hbump_eq]; ring
    have hmult := tl_dyadic_multiplier_le hpr hq hR_nn hCsupp hM_pos.le hlam η hη_supp hη_deriv v
      hv_supp
    simp_rw [← hconv_eq] at hmult
    have hv_le : ∀ x : Torus n,
        lqSeqNormENN q (fun k => ‖(v k).onTorus x‖ₑ) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|)) * partitionTLSeqNormENN P₁ s q u x := by
      intro x
      have hterm : ∀ k : ℕ, ‖(v k).onTorus x‖ₑ ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|)) *
            (if (-1 : ℤ) ≤ dyadicIdx k + d then
              dyadicWeight s (dyadicIdx k + d) * ‖P₁.blockFun (dyadicIdx k + d) u x‖ₑ else 0) := by
        intro k
        by_cases hge : (-1 : ℤ) ≤ dyadicIdx k + d
        · dsimp only [v]
          simp only [hge, ↓reduceIte, SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply,
            smul_eq_mul, eNorm_mul, enorm_ofReal_of_nonneg (Real.rpow_pos_of_pos two_pos _).le,
            dyadicWeight_of_ge hge, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          rw [← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hd_r : (|d| : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hd_abs
          have h1 : -((d : ℝ) * s) ≤ (N₀ : ℝ) * |s| := by
            have h2 : |-((d : ℝ) * s)| ≤ (N₀ : ℝ) * |s| := by
              rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_right
                (by simpa [Int.cast_abs] using hd_r) (abs_nonneg s)
            linarith [le_abs_self (-((d : ℝ) * s))]
          push_cast; rw [add_mul]; linarith
        · simp only [hge, ↓reduceIte, mul_zero]
          have h0 : P₁.blockSmooth (dyadicIdx k + d) u = 0 := by
            apply (smoothFourierEquiv n).injective; ext m
            change (P₁.blockSmooth (dyadicIdx k + d) u).fourierCoeff m = (smoothToSchw n 0) m
            rw [map_zero, SchwSeq.zero_apply, P₁.fourierCoeff_blockSmooth]
            simp [AdmissibleDyadicPartition.bump, not_le.mp hge]
          have h0x : (v k).onTorus x = 0 := by
            dsimp only [v]; rw [h0, smul_zero]; obtain ⟨t, rfl⟩ := torusMk_surjective n x; simp
          simp [h0x]
      refine (lqSeqNormENN_mono' hq.le hterm).trans ?_
      rw [lqSeqNormENN_smul hq.le]
      refine mul_le_mul_right ?_ _
      unfold partitionTLSeqNormENN lqSeqNormENN
      by_cases hqt : q = ⊤
      · simp only [hqt, ↓reduceIte]
        refine iSup_le fun k => ?_
        by_cases hge : (-1 : ℤ) ≤ dyadicIdx k + d
        · simp only [hge, ↓reduceIte]
          let m : ℕ := (dyadicIdx k + d + 1).toNat
          have hm : dyadicIdx m = dyadicIdx k + d := by
            dsimp [m]; unfold dyadicIdx at hge ⊢; omega
          rw [← hm]; exact le_iSup (fun j => dyadicWeight s (dyadicIdx j) *
            ‖P₁.blockFun (dyadicIdx j) u x‖ₑ) m
        · simp [hge]
      · simp only [hqt, ↓reduceIte]
        have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq).ne' hqt
        refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hqr.le)
        have hsub_sum : ∑' k : ℕ, (if (-1 : ℤ) ≤ dyadicIdx k + d then
              dyadicWeight s (dyadicIdx k + d) * ‖P₁.blockFun (dyadicIdx k + d) u x‖ₑ else 0) ^
              q.toReal =
            ∑' k : {k : ℕ // (-1 : ℤ) ≤ dyadicIdx k + d},
              (dyadicWeight s (dyadicIdx (dyadicIdx k.1 + d + 1).toNat) *
                ‖P₁.blockFun (dyadicIdx (dyadicIdx k.1 + d + 1).toNat) u x‖ₑ) ^ q.toReal := by
          rw [← tsum_subtype_eq_of_support_subset (s := {k : ℕ | (-1 : ℤ) ≤ dyadicIdx k + d})]
          · refine tsum_congr fun k => ?_
            have hk : (-1 : ℤ) ≤ dyadicIdx k.1 + d := k.2
            have hm : dyadicIdx (dyadicIdx k.1 + d + 1).toNat = dyadicIdx k.1 + d := by
              unfold dyadicIdx at hk ⊢; omega
            simp only [hk, ↓reduceIte, hm]
          · intro k hk; simp only [Function.mem_support, ne_eq] at hk
            by_contra hlt; change ¬(-1 : ℤ) ≤ dyadicIdx k + d at hlt
            exact hk (by simp [hlt, ENNReal.zero_rpow_of_pos hqr])
        rw [hsub_sum]
        exact tsum_comp_le_tsum_of_injective
          (f := fun k : {k : ℕ // (-1 : ℤ) ≤ dyadicIdx k + d} => (dyadicIdx k.1 + d + 1).toNat)
          (fun k₁ k₂ h => Subtype.ext (by
            have h1 := k₁.2; have h2 := k₂.2
            have h' := congrArg Int.ofNat h
            simp only [Int.ofNat_eq_natCast,
              Int.toNat_of_nonneg (by omega : 0 ≤ dyadicIdx k₁.1 + d + 1),
              Int.toNat_of_nonneg (by omega : 0 ≤ dyadicIdx k₂.1 + d + 1)] at h'
            unfold dyadicIdx at h'; omega))
          (fun m : ℕ => (dyadicWeight s (dyadicIdx m) * ‖P₁.blockFun (dyadicIdx m) u x‖ₑ) ^
            q.toReal)
    refine hmult.trans ?_
    have hlp_le : (∫⁻ x, lqSeqNormENN q (fun k => ‖(v k).onTorus x‖ₑ) ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|)) *
          (∫⁻ x, partitionTLSeqNormENN P₁ s q u x ^ p.toReal ∂(torusMeasure n)) ^
            (1 / p.toReal) := by
      have hfin : ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|)) ^ p.toReal ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hpr0.le ENNReal.ofReal_ne_top
      calc (∫⁻ x, lqSeqNormENN q (fun k => ‖(v k).onTorus x‖ₑ) ^ p.toReal
              ∂(torusMeasure n)) ^ (1 / p.toReal)
          ≤ (∫⁻ x, (ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|)) *
              partitionTLSeqNormENN P₁ s q u x) ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hv_le x) hpr0.le)
              (one_div_nonneg.mpr hpr0.le)
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|)) *
              (∫⁻ x, partitionTLSeqNormENN P₁ s q u x ^ p.toReal ∂(torusMeasure n)) ^
                (1 / p.toReal) := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr0.le]
            rw [lintegral_const_mul' _ _ hfin,
              ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpr0.le),
              ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
    calc ENNReal.ofReal C_mult * (∫⁻ x, lqSeqNormENN q (fun k => ‖(v k).onTorus x‖ₑ) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal)
        ≤ ENNReal.ofReal C_mult * (ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|)) *
            (∫⁻ x, partitionTLSeqNormENN P₁ s q u x ^ p.toReal ∂(torusMeasure n)) ^
              (1 / p.toReal)) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|) * C_mult) *
            (∫⁻ x, partitionTLSeqNormENN P₁ s q u x ^ p.toReal ∂(torusMeasure n)) ^
              (1 / p.toReal) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCmult_pos.le, mul_comm C_mult]
  have hsum_lq : ∀ (S : Finset ℤ) (x : Torus n),
      lqSeqNormENN q (fun k => ∑ d ∈ S, ‖(piece d k).onTorus x‖ₑ) ≤
        ∑ d ∈ S, lqSeqNormENN q (fun k => ‖(piece d k).onTorus x‖ₑ) := fun S x => by
    classical
    induction S using Finset.induction with
    | empty => simp [lqSeqNormENN_zero hq.le]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (lqSeqNormENN_add_le' hq.le _ _).trans (add_le_add le_rfl ih)
  have hsum_lp : ∀ S : Finset ℤ,
      (∫⁻ x, (∑ d ∈ S, lqSeqNormENN q (fun k => ‖(piece d k).onTorus x‖ₑ)) ^ p.toReal
        ∂(torusMeasure n)) ^ (1 / p.toReal) ≤
      ∑ d ∈ S, (∫⁻ x, lqSeqNormENN q (fun k => ‖(piece d k).onTorus x‖ₑ) ^ p.toReal
        ∂(torusMeasure n)) ^ (1 / p.toReal) := fun S => by
    classical
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hpr0, lintegral_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpr0), le_rfl]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hm_piece : ∀ d : ℤ, Measurable fun x : Torus n =>
          lqSeqNormENN q (fun k => ‖(piece d k).onTorus x‖ₑ) := fun d => by
        unfold lqSeqNormENN; by_cases hqt : q = ⊤
        · simp only [hqt, ↓reduceIte]
          exact Measurable.iSup fun k => (piece d k).onTorus.continuous.measurable.eNorm
        · simp only [hqt, ↓reduceIte]
          exact (Measurable.tsum fun k =>
            (piece d k).onTorus.continuous.measurable.eNorm.pow_const _).pow_const _
      have hmink := ENNReal.lintegral_Lp_add_le (μ := torusMeasure n) (hm_piece a).aemeasurable
        (Finset.measurable_sum s fun d _ => hm_piece d).aemeasurable hpr.le
      exact hmink.trans (add_le_add le_rfl ih)
  have hcard : D.card = 2 * N₀ + 1 := by dsimp [D]; rw [Int.card_Icc]; omega
  calc (∫⁻ x, partitionTLSeqNormENN P₂ s q u x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (∑ d ∈ D, lqSeqNormENN q (fun k => ‖(piece d k).onTorus x‖ₑ)) ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow
          ((lqSeqNormENN_mono' hq.le fun k => hdecomp k x).trans (hsum_lq D x)) hpr0.le)
          (one_div_nonneg.mpr hpr0.le)
    _ ≤ ∑ d ∈ D, (∫⁻ x, lqSeqNormENN q (fun k => ‖(piece d k).onTorus x‖ₑ) ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal) := hsum_lp D
    _ ≤ ∑ _d ∈ D, ENNReal.ofReal ((2 : ℝ) ^ ((N₀ : ℝ) * |s|) * C_mult) *
          (∫⁻ x, partitionTLSeqNormENN P₁ s q u x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) :=
        Finset.sum_le_sum hshift_bd
    _ = ENNReal.ofReal C_tot *
          (∫⁻ x, partitionTLSeqNormENN P₁ s q u x ^ p.toReal ∂(torusMeasure n)) ^
            (1 / p.toReal) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 2; dsimp [C_tot]; ring

/-- **Two-sided partition invariance (`Theorem 3.2 (2a)`)**: any two admissible smooth dyadic
partitions of unity induce equivalent norms on `F^s_{p,q}(𝕋ⁿ)` for `1 < p < ∞`, `1 < q ≤ ∞`. -/
theorem triebelLizorkinNorm_partition_equiv {n : ℕ} (P₁ P₂ : AdmissibleDyadicPartition n) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 < p) (hpt : p < ⊤) (hq : 1 < q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : PeriodicDist n,
      ENNReal.ofReal c * partitionTriebelLizorkinNorm P₁ s p q u ≤
        partitionTriebelLizorkinNorm P₂ s p q u ∧
      partitionTriebelLizorkinNorm P₂ s p q u ≤
        ENNReal.ofReal C * partitionTriebelLizorkinNorm P₁ s p q u := by
  obtain ⟨C₁, hC₁, hle₁⟩ := triebelLizorkinNorm_partition_le P₂ P₁ s hp hpt hq
  obtain ⟨C₂, hC₂, hle₂⟩ := triebelLizorkinNorm_partition_le P₁ P₂ s hp hpt hq
  refine ⟨C₁⁻¹, C₂, inv_pos.mpr hC₁, hC₂, fun u => ⟨?_, hle₂ u⟩⟩
  have h1 := mul_le_mul_right (hle₁ u) (ENNReal.ofReal C₁⁻¹)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC₁.le),
    inv_mul_cancel₀ hC₁.ne', ENNReal.ofReal_one, one_mul] at h1

/-! ### Part 5: Smooth dyadic order-0 multipliers on `F^s_{p,q}(𝕋ⁿ)` (`Theorem 3.2 (2b)`) -/

/-- Smooth order-0 symbol `m ∈ S⁰_{1,0}(ℝⁿ)`: `m ∈ C^∞(ℝⁿ, ℂ)` with
`(1 + ‖ξ‖)^k ‖D^k m ξ‖ ≤ M` for all `k ≤ 2n + 2` and `ξ ∈ ℝⁿ`. -/
structure IsOrderZeroSymbol (n : ℕ) (m : EuclideanSpace ℝ (Fin n) → ℂ) (M : ℝ) : Prop where
  /-- Nonnegativity of the symbol constant `M`. -/
  nonneg : 0 ≤ M
  /-- `m` is `C^∞` on `ℝⁿ`. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) m
  /-- Symbol derivative estimates up to order `2n + 2`. -/
  deriv_bound : ∀ k ≤ 2 * n + 2, ∀ ξ : EuclideanSpace ℝ (Fin n),
    (1 + ‖ξ‖) ^ k * ‖iteratedFDeriv ℝ k m ξ‖ ≤ M

/-- Periodic Fourier multiplier `T_m : 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)` associated to a smooth order-0 symbol
`m` with `IsOrderZeroSymbol n m M`. -/
def orderZeroMultiplier {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsOrderZeroSymbol n m M) : PeriodicDist n →ₗ[ℂ] PeriodicDist n where
  toFun u := PeriodicDist.ofTempSeq n
    ⟨fun k => m (freqToEuc k) * PeriodicDist.fourierCoeff n u k, by
      obtain ⟨N, C, hC0, hC⟩ := ((PeriodicDist.distFourierEquiv n) u).2
      refine ⟨N, M * C, mul_nonneg hm.nonneg hC0, fun k => ?_⟩
      have hm0 : ‖m (freqToEuc k)‖ ≤ M := by
        simpa [norm_iteratedFDeriv_zero] using hm.deriv_bound 0 (Nat.zero_le _) (freqToEuc k)
      rw [norm_mul, mul_assoc]
      exact mul_le_mul hm0 (hC k) (norm_nonneg _) hm.nonneg⟩
  map_add' u v := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext k
    change (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _)) k =
      (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _ + PeriodicDist.ofTempSeq n _)) k
    rw [PeriodicDist.fourierCoeff_ofTempSeq]
    conv_rhs =>
      rw [map_add, PeriodicDist.fourierCoeff_ofTempSeq, PeriodicDist.fourierCoeff_ofTempSeq]
    change m (freqToEuc k) * PeriodicDist.fourierCoeff n (u + v) k =
      m (freqToEuc k) * PeriodicDist.fourierCoeff n u k +
        m (freqToEuc k) * PeriodicDist.fourierCoeff n v k
    rw [map_add]; change m (freqToEuc k) * (_ + _) = _; ring
  map_smul' c u := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext k
    change (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _)) k =
      (PeriodicDist.fourierCoeff n (c • PeriodicDist.ofTempSeq n _)) k
    rw [PeriodicDist.fourierCoeff_ofTempSeq]
    conv_rhs => rw [map_smul, PeriodicDist.fourierCoeff_ofTempSeq]
    change m (freqToEuc k) * PeriodicDist.fourierCoeff n (c • u) k =
      c * (m (freqToEuc k) * PeriodicDist.fourierCoeff n u k)
    rw [map_smul]; change m (freqToEuc k) * (c * _) = _; ring

theorem fourierCoeff_orderZeroMultiplier {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsOrderZeroSymbol n m M) (u : PeriodicDist n) (k : Freq n) :
    PeriodicDist.fourierCoeff n (orderZeroMultiplier hm u) k =
      m (freqToEuc k) * PeriodicDist.fourierCoeff n u k := by
  change (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _)) k = _
  rw [PeriodicDist.fourierCoeff_ofTempSeq]; rfl

/-- Fixed smooth ball cutoff `χ̃_ball ∈ 𝓢(ℝⁿ, ℂ)` equal to `1` on `{‖ξ‖ ≤ 2}` and vanishing on
`{‖ξ‖ ≥ 4}`. -/
def tlBallCutoff (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport (fun ξ => (chi ((1 / 3 : ℝ) • ξ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp ((contDiff_chi n).comp
      (((1 / 3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff)))
    4 fun ξ hξ => by
      have h : (4 / 3 : ℝ) ≤ ‖(1 / 3 : ℝ) • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]; linarith
      rw [chi_eq_zero_of_norm_ge h, Complex.ofReal_zero]

/-- Fixed smooth annular cutoff `φ̃_ann ∈ 𝓢(ℝⁿ, ℂ)` equal to `1` on `{3/4 ≤ ‖ξ‖ ≤ 8/3}` and
supported in `{3/8 ≤ ‖ξ‖ ≤ 6}`. -/
def tlAnnulusCutoff (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport
    (fun ξ => (chi ((1 / 4 : ℝ) • ξ) - chi ((2 : ℝ) • ξ) : ℂ))
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_chi n).comp
      (((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff))).sub
     (Complex.ofRealCLM.contDiff.comp ((contDiff_chi n).comp
      (((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff))))
    6 fun ξ hξ => by
      have h1 : (4 / 3 : ℝ) ≤ ‖(1 / 4 : ℝ) • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith
      have h2 : (4 / 3 : ℝ) ≤ ‖(2 : ℝ) • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      rw [chi_eq_zero_of_norm_ge h1, chi_eq_zero_of_norm_ge h2, sub_self]

private theorem tlBallCutoff_eq_one {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ ≤ 2) :
    tlBallCutoff n ξ = 1 := by
  change (chi ((1 / 3 : ℝ) • ξ) : ℂ) = 1
  rw [chi_eq_one_of_norm_le (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]; linarith)]
  simp

private theorem tlBallCutoff_eq_zero {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (h : 4 ≤ ‖ξ‖) :
    tlBallCutoff n ξ = 0 := by
  change (chi ((1 / 3 : ℝ) • ξ) : ℂ) = 0
  rw [chi_eq_zero_of_norm_ge (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]; linarith)]
  simp

private theorem tlAnnulusCutoff_eq_one {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (h1 : 3 / 4 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ 8 / 3) : tlAnnulusCutoff n ξ = 1 := by
  change (chi ((1 / 4 : ℝ) • ξ) - chi ((2 : ℝ) • ξ) : ℂ) = 1
  rw [chi_eq_one_of_norm_le (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith),
    chi_eq_zero_of_norm_ge (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith)]
  simp

private theorem tlAnnulusCutoff_eq_zero_of_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (h : ‖ξ‖ ≤ 3 / 8) : tlAnnulusCutoff n ξ = 0 := by
  change (chi ((1 / 4 : ℝ) • ξ) - chi ((2 : ℝ) • ξ) : ℂ) = 0
  rw [chi_eq_one_of_norm_le (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith),
    chi_eq_one_of_norm_le (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith)]
  simp

private theorem tlAnnulusCutoff_eq_zero_of_ge {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (h : 6 ≤ ‖ξ‖) : tlAnnulusCutoff n ξ = 0 := by
  change (chi ((1 / 4 : ℝ) • ξ) - chi ((2 : ℝ) • ξ) : ℂ) = 0
  rw [chi_eq_zero_of_norm_ge (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith),
    chi_eq_zero_of_norm_ge (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith)]
  simp

private theorem norm_iteratedFDeriv_comp_smul_global {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    ∀ (i : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : E → F}, ContDiff ℝ (⊤ : ℕ∞) f → ∀ x : E,
      ‖iteratedFDeriv ℝ i (fun y => f (r • y)) x‖ = r ^ i * ‖iteratedFDeriv ℝ i f (r • x)‖
  | 0, _, _, _, f, _, x => by simp [norm_iteratedFDeriv_zero]
  | i + 1, F, _, _, f, hf, x => by
    have hfd : fderiv ℝ (fun y => f (r • y)) = fun y => r • fderiv ℝ f (r • y) := by
      ext y v
      have hcomp := (hf.differentiable (by simp) (r • y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_smul r)
      rw [show (fun y => f (r • y)) = f ∘ (r • ·) from rfl, hcomp.fderiv]; simp
    have hf' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hcd : ContDiffAt ℝ i (fun y => fderiv ℝ f (r • y)) x :=
      (hf'.comp ((contDiff_const (c := r)).smul contDiff_id)).contDiffAt.of_le (by simp)
    have hsmul : iteratedFDeriv ℝ i (fun y => r • fderiv ℝ f (r • y)) x =
        r • iteratedFDeriv ℝ i (fun y => fderiv ℝ f (r • y)) x := by
      simpa only [Pi.smul_def] using iteratedFDeriv_const_smul_apply (a := r)
        (f := fun y => fderiv ℝ f (r • y)) hcd
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, hfd, hsmul, norm_smul, Real.norm_of_nonneg hr.le,
      norm_iteratedFDeriv_comp_smul_global hr i hf' x]
    ring

private theorem lpBlockSmooth_weighted_supp {n : ℕ} (s : ℝ) (u : PeriodicDist n)
    (k : ℕ) (freq : Freq n)
    (hf : 3 * (if k = 0 then (1 : ℝ) else (2 : ℝ) ^ (k - 1)) < ‖freqToEuc freq‖) :
    (Complex.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) •
      lpBlockSmooth (dyadicIdx k) u).fourierCoeff freq = 0 := by
  rw [SmoothPeriodic.fourierCoeff_smul, fourierCoeff_lpBlockSmooth]
  rcases k with _ | k'
  · simp only [↓reduceIte, mul_one] at hf
    have h0 : dyadicIdx 0 = -1 := rfl
    rw [h0]; simp only [dyadicBump, show ¬((-1 : ℤ) < -1) by omega, ↓reduceIte,
      chi_eq_zero_of_norm_ge (ξ := freqToEuc freq) (by linarith), Complex.ofReal_zero,
      zero_mul, mul_zero]
  · have hidx : dyadicIdx (k' + 1) = (k' : ℤ) := by unfold dyadicIdx; omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      add_tsub_cancel_right] at hf
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k' := pow_pos two_pos k'
    rw [hidx, dyadicBump_eq_zero_of_norm_ge (by omega) (by rw [zpow_natCast]; linarith),
      Complex.ofReal_zero, zero_mul, mul_zero]

private theorem lpBlockSmooth_weighted_eNorm {n : ℕ} (s : ℝ) (u : PeriodicDist n)
    (k : ℕ) (x : Torus n) :
    ‖(Complex.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) •
      lpBlockSmooth (dyadicIdx k) u).onTorus x‖ₑ =
      dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ := by
  rw [SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply, smul_eq_mul, eNorm_mul,
    dyadicWeight_of_ge (dyadicIdx_ge k),
    enorm_ofReal_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]; rfl

/-- **Smooth dyadic order-0 multiplier boundedness on `F^s_{p,q}(𝕋ⁿ)` (`Theorem 3.2 (2b)`)**:
there exists `C_{n,p,q} > 0` such that for every smooth order-0 symbol `m` with constant `M`,
every `s : ℝ`, and every `u ∈ 𝒟'(𝕋ⁿ)`,
`‖T_m u‖_{F^s_{p,q}} ≤ C_{n,p,q} * M * ‖u‖_{F^s_{p,q}}`. -/
theorem triebelLizorkinNorm_orderZeroMultiplier_le (n : ℕ) {p q : ℝ≥0∞} (hp : 1 < p) (hpt : p < ⊤)
    (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : IsOrderZeroSymbol n m M)
      (s : ℝ) (u : PeriodicDist n),
      triebelLizorkinNorm s p q (orderZeroMultiplier hm u) ≤
        ENNReal.ofReal (C * M) * triebelLizorkinNorm s p q u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt.ne).mpr hp
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_schwartz_deriv_bound (tlBallCutoff n) (2 * n + 2)
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_schwartz_deriv_bound (tlAnnulusCutoff n) (2 * n + 2)
  set B : ℝ := max B₁ B₂ + 1
  have hB_pos : 0 < B := by positivity
  set K_sym : ℝ := (16 / 3 : ℝ) ^ (2 * n + 2) * B
  have hKsym_pos : 0 < K_sym := by positivity
  set C : ℝ := vectorMultiplierConst n p.toReal q (n + 1 : ℝ) 3 *
    (fourierDecayConst n (2 * n + 2) 6 * K_sym)
  refine ⟨C, mul_pos (vectorMultiplierConst_pos n hpr hq _ _)
    (mul_pos (fourierDecayConst_pos n (2 * n + 2) 6) hKsym_pos), fun {m M} hm s u => ?_⟩
  rw [triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt.ne,
    triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt.ne]
  let lam : ℕ → ℝ := fun k => if k = 0 then 1 else (2 : ℝ) ^ (k - 1)
  have hlam : ∀ k, 1 ≤ lam k := fun k => by
    dsimp [lam]; split_ifs
    · exact le_rfl
    · exact one_le_pow₀ (by norm_num)
  let η : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := fun k =>
    if k = 0 then
      schwartzOfCompactSupport (fun ξ => m ξ * tlBallCutoff n ξ)
        (hm.smooth.mul ((tlBallCutoff n).smooth (⊤ : ℕ∞))) 6
        fun ξ hξ => by simp [tlBallCutoff_eq_zero (by linarith : 4 ≤ ‖ξ‖)]
    else
      schwartzOfCompactSupport (fun ξ => m ((2 : ℝ) ^ (k - 1) • ξ) * tlAnnulusCutoff n ξ)
        ((hm.smooth.comp ((contDiff_const (c := (2 : ℝ) ^ (k - 1))).smul contDiff_id)).mul
          ((tlAnnulusCutoff n).smooth (⊤ : ℕ∞))) 6
        fun ξ hξ => by simp [tlAnnulusCutoff_eq_zero_of_ge hξ.le]
  have hη_supp : ∀ k ξ, 6 < ‖ξ‖ → η k ξ = 0 := fun k ξ hξ => by
    dsimp [η]; split_ifs
    · change m ξ * tlBallCutoff n ξ = 0; simp [tlBallCutoff_eq_zero (by linarith : 4 ≤ ‖ξ‖)]
    · change m ((2 : ℝ) ^ (k - 1) • ξ) * tlAnnulusCutoff n ξ = 0
      simp [tlAnnulusCutoff_eq_zero_of_ge hξ.le]
  have hη_deriv : ∀ k, ∀ d ≤ 2 * n + 2, ∀ ξ, ‖iteratedFDeriv ℝ d (η k) ξ‖ ≤ K_sym * M := by
    intro k d hd ξ
    dsimp [η]; split_ifs with hk
    · have hle := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := d) hm.smooth
        ((tlBallCutoff n).smooth (⊤ : ℕ∞)) ξ (by simp)
      refine hle.trans ?_
      calc ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i m ξ‖ * ‖iteratedFDeriv ℝ (d - i) (tlBallCutoff n) ξ‖
          ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * M * B := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hm_i : ‖iteratedFDeriv ℝ i m ξ‖ ≤ M := by
              have h1 := hm.deriv_bound i (hid.trans hd) ξ
              have hge : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ i := one_le_pow₀ (by linarith [norm_nonneg ξ])
              nlinarith [norm_nonneg (iteratedFDeriv ℝ i m ξ)]
            have hb_i : ‖iteratedFDeriv ℝ (d - i) (tlBallCutoff n) ξ‖ ≤ B :=
              (hB₁ (d - i) ((Nat.sub_le d i).trans hd) ξ).trans
                (by dsimp [B]; linarith [le_max_left B₁ B₂])
            exact mul_le_mul (mul_le_mul_of_nonneg_left hm_i (Nat.cast_nonneg _)) hb_i
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hm.nonneg)
        _ = (2 : ℝ) ^ d * (B * M) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            have hbin : (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ)) = (2 : ℝ) ^ d := by
              exact_mod_cast Nat.sum_range_choose d
            rw [hbin]; ring
        _ ≤ K_sym * M := by
            dsimp [K_sym]
            have hpow : (2 : ℝ) ^ d ≤ (16 / 3 : ℝ) ^ (2 * n + 2) :=
              (pow_le_pow_left₀ (by norm_num) (by norm_num) d).trans
                (pow_le_pow_right₀ (by norm_num) hd)
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hB_pos.le) hm.nonneg
            linarith
    · by_cases hξ : ‖ξ‖ < 3 / 8
      · have hopen : {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < 3 / 8} ∈ 𝓝 ξ :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds hξ
        have hev : (fun y => m ((2 : ℝ) ^ (k - 1) • y) * tlAnnulusCutoff n y) =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [hopen] with y hy; simp [tlAnnulusCutoff_eq_zero_of_le (le_of_lt hy)]
        change ‖iteratedFDeriv ℝ d (fun y => m ((2 : ℝ) ^ (k - 1) • y) * tlAnnulusCutoff n y) ξ‖ ≤ _
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]
        have h0 : iteratedFDeriv ℝ d (0 : EuclideanSpace ℝ (Fin n) → ℂ) ξ = 0 := by
          rcases d with _ | d'
          · ext; simp
          · exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d') (0 : ℂ)) ξ
        rw [h0, norm_zero]; exact mul_nonneg hKsym_pos.le hm.nonneg
      · push Not at hξ
        have hle := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := d)
          (hm.smooth.comp ((contDiff_const (c := (2 : ℝ) ^ (k - 1))).smul contDiff_id))
          ((tlAnnulusCutoff n).smooth (⊤ : ℕ∞)) ξ (by simp)
        refine hle.trans ?_
        set r : ℝ := (2 : ℝ) ^ (k - 1)
        have hr_pos : 0 < r := by positivity
        have hm_i : ∀ i ≤ d, ‖iteratedFDeriv ℝ i (fun y => m (r • y)) ξ‖ ≤
            (8 / 3 : ℝ) ^ i * M := by
          intro i hid
          rw [norm_iteratedFDeriv_comp_smul_global hr_pos i hm.smooth ξ]
          have hr_le : r ≤ (8 / 3 : ℝ) * (1 + ‖r • ξ‖) := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith
          calc r ^ i * ‖iteratedFDeriv ℝ i m (r • ξ)‖
              ≤ ((8 / 3 : ℝ) * (1 + ‖r • ξ‖)) ^ i * ‖iteratedFDeriv ℝ i m (r • ξ)‖ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr_pos.le hr_le i) (norm_nonneg _)
            _ = (8 / 3 : ℝ) ^ i * ((1 + ‖r • ξ‖) ^ i * ‖iteratedFDeriv ℝ i m (r • ξ)‖) := by
                rw [mul_pow]; ring
            _ ≤ (8 / 3 : ℝ) ^ i * M :=
                mul_le_mul_of_nonneg_left (hm.deriv_bound i (hid.trans hd) (r • ξ)) (by positivity)
        calc ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun y => m (r • y)) ξ‖ *
                ‖iteratedFDeriv ℝ (d - i) (tlAnnulusCutoff n) ξ‖
            ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * ((8 / 3 : ℝ) ^ d * M) * B := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have h1 := (hm_i i hid).trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) hid) hm.nonneg)
              have h2 : ‖iteratedFDeriv ℝ (d - i) (tlAnnulusCutoff n) ξ‖ ≤ B :=
                (hB₂ (d - i) ((Nat.sub_le d i).trans hd) ξ).trans
                  (by dsimp [B]; linarith [le_max_right B₁ B₂])
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (by positivity [hm.nonneg])
          _ = (16 / 3 : ℝ) ^ d * B * M := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              have hbin : (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ)) = (2 : ℝ) ^ d := by
                exact_mod_cast Nat.sum_range_choose d
              rw [hbin, show (16 / 3 : ℝ) = 2 * (8 / 3) by norm_num, mul_pow]; ring
          _ ≤ K_sym * M := by
              dsimp [K_sym]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) hB_pos.le)
                hm.nonneg
  let v : ℕ → SmoothPeriodic n := fun k =>
    Complex.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) • lpBlockSmooth (dyadicIdx k) u
  have hconv_eq : ∀ (k : ℕ) (x : Torus n),
      dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) (orderZeroMultiplier hm u) x‖ₑ =
        ‖torusConv (periodize n (dilateSchwartz (lam k) (lt_of_lt_of_le zero_lt_one (hlam k))
          (𝓕⁻ (η k)))).onTorus (v k).onTorus x‖ₑ := fun k x => by
    let w : SmoothPeriodic n :=
      Complex.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) •
        lpBlockSmooth (dyadicIdx k) (orderZeroMultiplier hm u)
    have hw_eq : w.onTorus x = torusConv (periodize n (dilateSchwartz (lam k)
        (lt_of_lt_of_le zero_lt_one (hlam k)) (𝓕⁻ (η k)))).onTorus (v k).onTorus x := by
      refine smoothPeriodic_eq_torusConv_of_fourierCoeff _ (η k) (v k) w (fun freq => ?_) x
      dsimp only [w, v]
      rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_smul,
        fourierCoeff_lpBlockSmooth, fourierCoeff_lpBlockSmooth, fourierCoeff_orderZeroMultiplier]
      by_cases hb : dyadicBump (dyadicIdx k) (freqToEuc freq) = 0
      · simp [hb]
      · rcases k with _ | k'
        · have hnorm : ‖freqToEuc freq‖ ≤ 2 := by
            by_contra hgt; push Not at hgt
            exact hb (by
              simp only [dyadicIdx, dyadicBump, Nat.cast_zero, zero_sub,
                show ¬((-1 : ℤ) < -1) by omega, ↓reduceIte]
              exact chi_eq_zero_of_norm_ge (ξ := freqToEuc freq) (by linarith))
          have hη0 : η 0 ((lam 0)⁻¹ • freqToEuc freq) = m (freqToEuc freq) := by
            change m ((1 : ℝ)⁻¹ • freqToEuc freq) * tlBallCutoff n ((1 : ℝ)⁻¹ • freqToEuc freq) = _
            rw [inv_one, one_smul, tlBallCutoff_eq_one hnorm, mul_one]
          rw [hη0]; ring
        · have hidx : dyadicIdx (k' + 1) = (k' : ℤ) := by unfold dyadicIdx; omega
          rw [hidx] at hb
          have hlo : (3 / 4 : ℝ) * (2 : ℝ) ^ k' < ‖freqToEuc freq‖ := by
            by_contra hle; exact hb (dyadicBump_eq_zero_of_norm_le (by omega)
              (by rw [zpow_natCast]; exact not_lt.mp hle))
          have hhi : ‖freqToEuc freq‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ k' := by
            by_contra hge; exact hb (dyadicBump_eq_zero_of_norm_ge (by omega)
              (by rw [zpow_natCast]; exact not_lt.mp hge))
          have hsc_lo : 3 / 4 ≤ ‖((2 : ℝ) ^ k')⁻¹ • freqToEuc freq‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg two_pos.le k')),
              le_inv_mul_iff₀ (pow_pos two_pos k')]; linarith
          have hsc_hi : ‖((2 : ℝ) ^ k')⁻¹ • freqToEuc freq‖ ≤ 8 / 3 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg two_pos.le k')),
              inv_mul_le_iff₀ (pow_pos two_pos k')]; linarith
          have hηk : η (k' + 1) ((lam (k' + 1))⁻¹ • freqToEuc freq) = m (freqToEuc freq) := by
            change m ((2 : ℝ) ^ k' • (((2 : ℝ) ^ k')⁻¹ • freqToEuc freq)) *
              tlAnnulusCutoff n (((2 : ℝ) ^ k')⁻¹ • freqToEuc freq) = _
            rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero k' two_pos.ne'), one_smul,
              tlAnnulusCutoff_eq_one hsc_lo hsc_hi, mul_one]
          rw [hηk]; ring
    rw [← hw_eq]; exact (lpBlockSmooth_weighted_eNorm s (orderZeroMultiplier hm u) k x).symm
  have hmult := tl_dyadic_multiplier_le hpr hq (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num : (1 : ℝ) ≤ 3) (mul_nonneg hKsym_pos.le hm.nonneg) hlam η hη_supp hη_deriv v
    (fun k freq hf => lpBlockSmooth_weighted_supp s u k freq hf)
  unfold tlSeqNormENN
  simp_rw [hconv_eq, ← lpBlockSmooth_weighted_eNorm s u]
  exact hmult.trans_eq (by congr 2; dsimp [C]; ring)

/-- Bounded linear operator `orderZeroMultiplierCLM : F^s_{p,q}(𝕋ⁿ) →L[ℂ] F^s_{p,q}(𝕋ⁿ)` for a
smooth order-0 symbol `m`. -/
def orderZeroMultiplierCLM {n : ℕ} (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] [Fact (1 < q)]
    {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : IsOrderZeroSymbol n m M) :
    TriebelLizorkinSpace n s p q →L[ℂ] TriebelLizorkinSpace n s p q :=
  let hEx := triebelLizorkinNorm_orderZeroMultiplier_le n (Fact.out : 1 < p) (Fact.out : p < ⊤)
    (Fact.out : 1 < q)
  let C : ℝ := Classical.choose hEx
  let hC_pos : 0 < C := (Classical.choose_spec hEx).1
  let hC := (Classical.choose_spec hEx).2
  let L : TriebelLizorkinSpace n s p q →ₗ[ℂ] TriebelLizorkinSpace n s p q :=
    { toFun := fun u => ⟨orderZeroMultiplier hm u.toDist,
        (hC hm s u.toDist).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => TriebelLizorkinSpace.ext (map_add (orderZeroMultiplier hm) _ _)
      map_smul' := fun c u => TriebelLizorkinSpace.ext (map_smul (orderZeroMultiplier hm) c _) }
  L.mkContinuous (C * M) fun u => by
    change (triebelLizorkinNorm s p q (orderZeroMultiplier hm u.toDist)).toReal ≤
      (C * M) * (triebelLizorkinNorm s p q u.toDist).toReal
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
      (hC hm s u.toDist)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC_pos.le hm.nonneg)] at htr

/-! ### Part 6: Bessel lifting `J^σ : F^s_{p,q}(𝕋ⁿ) ≃L[ℂ] F^{s - σ}_{p,q}(𝕋ⁿ)` -/

/-- Smooth global extension of `t ↦ t^{σ/2}` on `[1, ∞)` vanishing near `(-∞, 3/8)`. -/
private def smoothRpowHalf (σ : ℝ) (t : ℝ) : ℝ :=
  if 0 < t then t ^ (σ / 2) * (1 - chi (WithLp.toLp 2 fun _ : Fin 1 => 2 * t)) else 0

private theorem smoothRpowHalf_eq_of_ge_one (σ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    smoothRpowHalf σ t = t ^ (σ / 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  simp only [smoothRpowHalf, ht0, ↓reduceIte]
  have hnorm : (4 / 3 : ℝ) ≤
      ‖(WithLp.toLp 2 fun _ : Fin 1 => 2 * t : EuclideanSpace ℝ (Fin 1))‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * t)]
    linarith
  rw [chi_eq_zero_of_norm_ge hnorm, sub_zero, mul_one]

private theorem contDiff_smoothRpowHalf (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothRpowHalf σ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hchi1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => chi (WithLp.toLp 2 fun _ : Fin 1 => 2 * x)) :=
    (contDiff_chi 1).comp (((piToEucCLE 1).contDiff).comp
      (contDiff_pi.mpr fun _ => contDiff_const.mul contDiff_id))
  by_cases ht : 0 < t
  · have hopen : Set.Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
    have hev : smoothRpowHalf σ =ᶠ[𝓝 t]
        fun x => x ^ (σ / 2) * (1 - chi (WithLp.toLp 2 fun _ : Fin 1 => 2 * x)) := by
      filter_upwards [hopen] with x hx; simp [smoothRpowHalf, Set.mem_Ioi.mp hx]
    exact (((contDiffAt_id.rpow_const_of_ne (by simpa using ht.ne')).mul
      (contDiffAt_const.sub hchi1.contDiffAt)).congr_of_eventuallyEq hev)
  · have hopen : Set.Iio (3 / 8 : ℝ) ∈ 𝓝 t :=
      isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (by linarith [not_lt.mp ht]))
    have hev : smoothRpowHalf σ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hopen] with x hx
      by_cases hx0 : 0 < x
      · simp only [smoothRpowHalf, hx0, ↓reduceIte]
        have hle : ‖(WithLp.toLp 2 fun _ : Fin 1 => 2 * x : EuclideanSpace ℝ (Fin 1))‖ ≤ 3 / 4 := by
          rw [EuclideanSpace.norm_eq]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * x)]
          linarith [Set.mem_Iio.mp hx]
        rw [chi_eq_one_of_norm_le hle, sub_self, mul_zero]
      · simp [smoothRpowHalf, hx0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- **One-sided Triebel–Lizorkin mapping bound for `Besov.besselPotential`**: for every `n : ℕ`,
`σ : ℝ`, `1 < p < ∞`, and `1 < q ≤ ∞`, there exists `C > 0` such that for all `s : ℝ` and
`u ∈ 𝒟'(𝕋ⁿ)`, `‖J^σ u‖_{F^{s - σ}_{p,q}} ≤ C * ‖u‖_{F^s_{p,q}}`. -/
theorem triebelLizorkinNorm_besselPotential_le (n : ℕ) (σ : ℝ) {p q : ℝ≥0∞} (hp : 1 < p)
    (hpt : p < ⊤) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (u : PeriodicDist n),
      triebelLizorkinNorm (s - σ) p q (besselPotential σ u) ≤
        ENNReal.ofReal C * triebelLizorkinNorm s p q u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt.ne).mpr hp
  let q₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => (2 * Real.pi) ^ 2 * ⟪ξ, ξ⟫
  have hq₀_cd : ContDiff ℝ (⊤ : ℕ∞) q₀ := contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  have hq₀_eq : ∀ ξ : EuclideanSpace ℝ (Fin n), q₀ ξ = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
    dsimp [q₀]; rw [real_inner_self_eq_norm_sq]
  let q_shift : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j ξ =>
    (2 : ℝ) ^ (-(2 * (j : ℤ))) + q₀ ξ
  have hq_cd : ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞) (q_shift j) := fun j => contDiff_const.add hq₀_cd
  set R_img : ℝ := 1 + (2 * Real.pi) ^ 2 * 6 ^ 2
  have hG_bd : ∀ d : ℕ, ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ t ∈ Set.Icc (0 : ℝ) R_img,
      ‖iteratedFDeriv ℝ d (smoothRpowHalf σ) t‖ ≤ Cg := fun d => by
    obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R_img)).exists_bound_of_continuousOn
      (((contDiff_smoothRpowHalf σ).continuous_iteratedFDeriv (by simp)).continuousOn)
    exact ⟨max Cg 0, le_max_right _ _, fun t ht => (hCg t ht).trans (le_max_left _ _)⟩
  choose Cg hCg0 hCg using hG_bd
  have hQ_bd : ∀ d : ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 6,
      ‖iteratedFDeriv ℝ d q₀ ξ‖ ≤ Cq := fun d => by
    obtain ⟨Cq, hCq⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 6).exists_bound_of_continuousOn
        ((hq₀_cd.continuous_iteratedFDeriv (by simp)).continuousOn)
    exact ⟨max Cq 0, le_max_right _ _, fun ξ hξ => (hCq ξ hξ).trans (le_max_left _ _)⟩
  choose Cq hCq0 hCq using hQ_bd
  let M_comp : ℕ → ℝ := fun d =>
    ∑ c : OrderedFinpartition d, Cg c.length * ∏ i : Fin c.length, Cq (c.partSize i)
  have hMcomp_nn : ∀ d, 0 ≤ M_comp d := fun d =>
    Finset.sum_nonneg fun c _ => mul_nonneg (hCg0 _) (Finset.prod_nonneg fun _ _ => hCq0 _)
  have hcomp_bd : ∀ (j d : ℕ) (ξ : EuclideanSpace ℝ (Fin n)), ‖ξ‖ ≤ 6 →
      ‖iteratedFDeriv ℝ d (fun y => (smoothRpowHalf σ (q_shift j y) : ℂ)) ξ‖ ≤ M_comp d := by
    intro j d ξ hξ
    have hnorm_c : ‖iteratedFDeriv ℝ d (fun y => (smoothRpowHalf σ (q_shift j y) : ℂ)) ξ‖ =
        ‖iteratedFDeriv ℝ d (smoothRpowHalf σ ∘ q_shift j) ξ‖ := by
      have h1 : (fun y => (smoothRpowHalf σ (q_shift j y) : ℂ)) =
          Complex.ofRealLI ∘ (smoothRpowHalf σ ∘ q_shift j) := rfl
      rw [h1]
      exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left
        ((contDiff_smoothRpowHalf σ).comp (hq_cd j)).contDiffAt (by simp)
    rw [hnorm_c]
    refine (norm_iteratedFDeriv_comp_faaDiBruno_le ((contDiff_smoothRpowHalf σ).of_le (by simp))
      ((hq_cd j).of_le (by simp)) ξ).trans (Finset.sum_le_sum fun c _ => ?_)
    have hq_mem : q_shift j ξ ∈ Set.Icc (0 : ℝ) R_img := by
      dsimp [q_shift, R_img]; rw [hq₀_eq]
      have h2le : (2 : ℝ) ^ (-(2 * (j : ℤ))) ≤ 1 := by
        rw [zpow_neg]; exact inv_le_one_of_one_le₀ (one_le_zpow₀ one_le_two (by omega))
      have hsq : ‖ξ‖ ^ 2 ≤ 6 ^ 2 := sq_le_sq' (by linarith [norm_nonneg ξ]) hξ
      exact ⟨by positivity, by nlinarith [sq_nonneg (2 * Real.pi)]⟩
    have hq_der : ∀ i : Fin c.length,
        ‖iteratedFDeriv ℝ (c.partSize i) (q_shift j) ξ‖ ≤ Cq (c.partSize i) := fun i => by
      have hpos : c.partSize i ≠ 0 := (c.partSize_pos i).ne'
      have heq : iteratedFDeriv ℝ (c.partSize i) (q_shift j) ξ =
          iteratedFDeriv ℝ (c.partSize i) q₀ ξ := by
        have hfun : q_shift j = (fun _ : EuclideanSpace ℝ (Fin n) => (2 : ℝ) ^ (-(2 * (j : ℤ)))) +
            q₀ := rfl
        rw [hfun, iteratedFDeriv_add_apply contDiff_const.contDiffAt
          (hq₀_cd.of_le (by simp)).contDiffAt,
          congrFun (iteratedFDeriv_const_of_ne hpos _) ξ, Pi.zero_apply, zero_add]
      rw [heq]
      exact hCq (c.partSize i) ξ (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ)
    exact mul_le_mul (hCg c.length _ hq_mem) (by gcongr with i; exact hq_der i)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hCg0 _)
  let η0 : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    schwartzOfCompactSupport
      (fun ξ => Complex.ofReal ((2 : ℝ) ^ σ * smoothRpowHalf σ (q_shift 0 ξ)) * tlBallCutoff n ξ)
      (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        ((contDiff_smoothRpowHalf σ).comp (hq_cd 0)))).mul ((tlBallCutoff n).smooth (⊤ : ℕ∞))))
      6 fun ξ hξ => by simp [tlBallCutoff_eq_zero (by linarith : 4 ≤ ‖ξ‖)]
  let η : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := fun k =>
    if k = 0 then η0
    else schwartzOfCompactSupport
      (fun ξ => (smoothRpowHalf σ (q_shift (k - 1) ξ) : ℂ) * tlAnnulusCutoff n ξ)
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_smoothRpowHalf σ).comp (hq_cd (k - 1)))).mul
        ((tlAnnulusCutoff n).smooth (⊤ : ℕ∞)))
      6 fun ξ hξ => by simp [tlAnnulusCutoff_eq_zero_of_ge hξ.le]
  obtain ⟨M0, hM0_nn, hM0⟩ := exists_schwartz_deriv_bound η0 (2 * n + 2)
  obtain ⟨B_ann, hBann0, hBann⟩ := exists_schwartz_deriv_bound (tlAnnulusCutoff n) (2 * n + 2)
  set M_cmax : ℝ := ∑ d ∈ Finset.range (2 * n + 3), M_comp d
  have hMcmax_nn : 0 ≤ M_cmax := Finset.sum_nonneg fun d _ => hMcomp_nn d
  set M_all : ℝ := max M0 ((2 : ℝ) ^ (2 * n + 2) * M_cmax * B_ann) + 1
  have hMall_pos : 0 < M_all := by positivity
  have hη_supp : ∀ k ξ, 6 < ‖ξ‖ → η k ξ = 0 := fun k ξ hξ => by
    dsimp [η]; split_ifs
    · change Complex.ofReal ((2 : ℝ) ^ σ * smoothRpowHalf σ (q_shift 0 ξ)) * tlBallCutoff n ξ = 0
      simp [tlBallCutoff_eq_zero (by linarith : 4 ≤ ‖ξ‖)]
    · change (smoothRpowHalf σ (q_shift (k - 1) ξ) : ℂ) * tlAnnulusCutoff n ξ = 0
      simp [tlAnnulusCutoff_eq_zero_of_ge hξ.le]
  have hη_deriv : ∀ k, ∀ d ≤ 2 * n + 2, ∀ ξ, ‖iteratedFDeriv ℝ d (η k) ξ‖ ≤ M_all := by
    intro k d hd ξ
    dsimp only [η]; split_ifs with hk
    · exact (hM0 d hd ξ).trans (by
        dsimp [M_all]; linarith [le_max_left M0 ((2 : ℝ) ^ (2 * n + 2) * M_cmax * B_ann)])
    · by_cases hξ : 6 < ‖ξ‖
      · have hopen : {y : EuclideanSpace ℝ (Fin n) | 6 < ‖y‖} ∈ 𝓝 ξ :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hξ
        have hev : (fun y => (smoothRpowHalf σ (q_shift (k - 1) y) : ℂ) * tlAnnulusCutoff n y)
            =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [hopen] with y hy; simp [tlAnnulusCutoff_eq_zero_of_ge (le_of_lt hy)]
        change ‖iteratedFDeriv ℝ d (fun y =>
          (smoothRpowHalf σ (q_shift (k - 1) y) : ℂ) * tlAnnulusCutoff n y) ξ‖ ≤ _
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]
        have h0 : iteratedFDeriv ℝ d (0 : EuclideanSpace ℝ (Fin n) → ℂ) ξ = 0 := by
          rcases d with _ | d'
          · ext; simp
          · exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d') (0 : ℂ)) ξ
        rw [h0, norm_zero]; exact hMall_pos.le
      · push Not at hξ
        have hle := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := d)
          (Complex.ofRealCLM.contDiff.comp ((contDiff_smoothRpowHalf σ).comp (hq_cd (k - 1))))
          ((tlAnnulusCutoff n).smooth (⊤ : ℕ∞)) ξ (by simp)
        refine hle.trans ?_
        calc ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun y => (smoothRpowHalf σ (q_shift (k - 1) y) : ℂ)) ξ‖ *
                ‖iteratedFDeriv ℝ (d - i) (tlAnnulusCutoff n) ξ‖
            ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * M_cmax * B_ann := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have h1 := (hcomp_bd (k - 1) i ξ hξ).trans
                (Finset.single_le_sum (f := M_comp) (s := Finset.range (2 * n + 3))
                  (fun r _ => hMcomp_nn r) (Finset.mem_range.mpr (by omega)))
              have h2 := hBann (d - i) ((Nat.sub_le d i).trans hd) ξ
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMcmax_nn)
          _ = (2 : ℝ) ^ d * M_cmax * B_ann := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              have hbin : (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ)) = (2 : ℝ) ^ d := by
                exact_mod_cast Nat.sum_range_choose d
              rw [hbin]
          _ ≤ (2 : ℝ) ^ (2 * n + 2) * M_cmax * B_ann :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) hMcmax_nn) hBann0
          _ ≤ M_all := by
              dsimp [M_all]; linarith [le_max_right M0 ((2 : ℝ) ^ (2 * n + 2) * M_cmax * B_ann)]
  set C : ℝ := vectorMultiplierConst n p.toReal q (n + 1 : ℝ) 3 *
    (fourierDecayConst n (2 * n + 2) 6 * M_all)
  refine ⟨C, mul_pos (vectorMultiplierConst_pos n hpr hq _ _)
    (mul_pos (fourierDecayConst_pos n (2 * n + 2) 6) hMall_pos), fun s u => ?_⟩
  rw [triebelLizorkinNorm_of_ne_zero_ne_top (s - σ) hp0 hpt.ne,
    triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt.ne]
  let lam : ℕ → ℝ := fun k => if k = 0 then 1 else (2 : ℝ) ^ (k - 1)
  have hlam : ∀ k, 1 ≤ lam k := fun k => by
    dsimp [lam]; split_ifs
    · exact le_rfl
    · exact one_le_pow₀ (by norm_num)
  let v : ℕ → SmoothPeriodic n := fun k =>
    Complex.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * s)) • lpBlockSmooth (dyadicIdx k) u
  have hconv_eq : ∀ (k : ℕ) (x : Torus n),
      dyadicWeight (s - σ) (dyadicIdx k) *
          ‖lpBlockFun (dyadicIdx k) (besselPotential σ u) x‖ₑ =
        ‖torusConv (periodize n (dilateSchwartz (lam k) (lt_of_lt_of_le zero_lt_one (hlam k))
          (𝓕⁻ (η k)))).onTorus (v k).onTorus x‖ₑ := fun k x => by
    let w : SmoothPeriodic n :=
      Complex.ofReal ((2 : ℝ) ^ ((dyadicIdx k : ℝ) * (s - σ))) •
        lpBlockSmooth (dyadicIdx k) (besselPotential σ u)
    have hw_eq : w.onTorus x = torusConv (periodize n (dilateSchwartz (lam k)
        (lt_of_lt_of_le zero_lt_one (hlam k)) (𝓕⁻ (η k)))).onTorus (v k).onTorus x := by
      refine smoothPeriodic_eq_torusConv_of_fourierCoeff _ (η k) (v k) w (fun freq => ?_) x
      dsimp only [w, v]
      rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_smul,
        fourierCoeff_lpBlockSmooth, fourierCoeff_lpBlockSmooth, fourierCoeff_besselPotential]
      by_cases hb : dyadicBump (dyadicIdx k) (freqToEuc freq) = 0
      · simp [hb]
      · rcases k with _ | k'
        · have hnorm : ‖freqToEuc freq‖ ≤ 2 := by
            by_contra hgt; push Not at hgt
            exact hb (by
              simp only [dyadicIdx, dyadicBump, Nat.cast_zero, zero_sub,
                show ¬((-1 : ℤ) < -1) by omega, ↓reduceIte]
              exact chi_eq_zero_of_norm_ge (ξ := freqToEuc freq) (by linarith))
          have hq_ge : 1 ≤ q_shift 0 (freqToEuc freq) := by
            dsimp [q_shift]; rw [hq₀_eq]
            simp only [zpow_ofNat, pow_zero, le_add_iff_nonneg_right]; positivity
          have hη0 : η 0 ((lam 0)⁻¹ • freqToEuc freq) =
              Complex.ofReal ((2 : ℝ) ^ σ * besselWeight σ freq) := by
            change Complex.ofReal ((2 : ℝ) ^ σ * smoothRpowHalf σ
              (q_shift 0 ((1 : ℝ)⁻¹ • freqToEuc freq))) *
              tlBallCutoff n ((1 : ℝ)⁻¹ • freqToEuc freq) = _
            rw [inv_one, one_smul, tlBallCutoff_eq_one hnorm, mul_one,
              smoothRpowHalf_eq_of_ge_one σ hq_ge]
            congr 2; unfold q_shift besselWeight
            rw [hq₀_eq, ← freqNorm_eq_norm_freqToEuc, freqNorm,
              Real.sq_sqrt (freqNormSq_nonneg freq)]
            simp [mul_pow]
          rw [hη0]
          have hpow : (2 : ℝ) ^ (((dyadicIdx 0 : ℤ) : ℝ) * (s - σ)) =
              (2 : ℝ) ^ σ * (2 : ℝ) ^ (((dyadicIdx 0 : ℤ) : ℝ) * s) := by
            rw [← Real.rpow_add two_pos]; congr 1; simp [dyadicIdx]; ring
          rw [hpow]; push_cast; ring
        · have hidx : dyadicIdx (k' + 1) = (k' : ℤ) := by unfold dyadicIdx; omega
          rw [hidx] at hb
          have hlo : (3 / 4 : ℝ) * (2 : ℝ) ^ k' < ‖freqToEuc freq‖ := by
            by_contra hle; exact hb (dyadicBump_eq_zero_of_norm_le (by omega)
              (by rw [zpow_natCast]; exact not_lt.mp hle))
          have hhi : ‖freqToEuc freq‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ k' := by
            by_contra hge; exact hb (dyadicBump_eq_zero_of_norm_ge (by omega)
              (by rw [zpow_natCast]; exact not_lt.mp hge))
          set ξ := ((2 : ℝ) ^ k')⁻¹ • freqToEuc freq
          have hsc_lo : 3 / 4 ≤ ‖ξ‖ := by
            dsimp [ξ]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg two_pos.le k')),
              le_inv_mul_iff₀ (pow_pos two_pos k')]; linarith
          have hsc_hi : ‖ξ‖ ≤ 8 / 3 := by
            dsimp [ξ]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg two_pos.le k')),
              inv_mul_le_iff₀ (pow_pos two_pos k')]; linarith
          have hq_ge : 1 ≤ q_shift k' ξ := by
            dsimp [q_shift]; rw [hq₀_eq]
            have hpi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
            have hsq1 : (16 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
            have hsq2 : (9 / 16 : ℝ) ≤ ‖ξ‖ ^ 2 := by nlinarith
            have h1 : 1 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by nlinarith
            linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(2 * (k' : ℤ)))]
          have hηk : η (k' + 1) ((lam (k' + 1))⁻¹ • freqToEuc freq) =
              Complex.ofReal ((2 : ℝ) ^ (-(k' : ℝ) * σ) * besselWeight σ freq) := by
            change (smoothRpowHalf σ (q_shift k' ξ) : ℂ) * tlAnnulusCutoff n ξ = _
            rw [tlAnnulusCutoff_eq_one hsc_lo hsc_hi, mul_one, smoothRpowHalf_eq_of_ge_one σ hq_ge]
            congr 1; unfold q_shift besselWeight; rw [hq₀_eq]
            have h2k : (0 : ℝ) < (2 : ℝ) ^ k' := pow_pos two_pos k'
            have hξ_sq : ‖ξ‖ ^ 2 = (2 : ℝ) ^ (-(2 * (k' : ℤ))) * freqNormSq freq := by
              dsimp [ξ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2k.le), mul_pow,
                inv_pow, ← pow_mul, mul_comm k' 2, ← zpow_natCast, ← zpow_neg,
                ← freqNorm_eq_norm_freqToEuc, freqNorm, Real.sq_sqrt (freqNormSq_nonneg freq)]
              push_cast; rfl
            have hfac : (2 : ℝ) ^ (-(2 * (k' : ℤ))) + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 =
                (2 : ℝ) ^ (-(2 * (k' : ℤ))) * (1 + (2 * Real.pi) ^ 2 * freqNormSq freq) := by
              rw [hξ_sq]; ring
            rw [hfac, Real.mul_rpow (zpow_nonneg two_pos.le _)
              (by have := freqNormSq_nonneg freq; positivity)]
            congr 1
            · rw [← Real.rpow_intCast 2, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
          rw [hηk]
          have hpow : (2 : ℝ) ^ (((dyadicIdx (k' + 1) : ℤ) : ℝ) * (s - σ)) =
              (2 : ℝ) ^ (-(k' : ℝ) * σ) * (2 : ℝ) ^ (((dyadicIdx (k' + 1) : ℤ) : ℝ) * s) := by
            rw [← Real.rpow_add two_pos, hidx]; congr 1; push_cast; ring
          rw [hpow]; push_cast; ring
    rw [← hw_eq]; exact (lpBlockSmooth_weighted_eNorm (s - σ) (besselPotential σ u) k x).symm
  have hmult := tl_dyadic_multiplier_le hpr hq (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num : (1 : ℝ) ≤ 3) hMall_pos.le hlam η hη_supp hη_deriv v
    (fun k freq hf => lpBlockSmooth_weighted_supp s u k freq hf)
  unfold tlSeqNormENN
  simp_rw [hconv_eq, ← lpBlockSmooth_weighted_eNorm s u]
  exact hmult

/-- **Two-sided Triebel–Lizorkin norm equivalence for `Besov.besselPotential`**:
`c ‖u‖_{F^s_{p,q}} ≤ ‖J^σ u‖_{F^{s - σ}_{p,q}} ≤ C ‖u‖_{F^s_{p,q}}`. -/
theorem triebelLizorkinNorm_besselPotential_equiv (n : ℕ) (σ : ℝ) {p q : ℝ≥0∞} (hp : 1 < p)
    (hpt : p < ⊤) (hq : 1 < q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (s : ℝ) (u : PeriodicDist n),
      ENNReal.ofReal c * triebelLizorkinNorm s p q u ≤
        triebelLizorkinNorm (s - σ) p q (besselPotential σ u) ∧
      triebelLizorkinNorm (s - σ) p q (besselPotential σ u) ≤
        ENNReal.ofReal C * triebelLizorkinNorm s p q u := by
  obtain ⟨C, hC, hle⟩ := triebelLizorkinNorm_besselPotential_le n σ hp hpt hq
  obtain ⟨C', hC', hle'⟩ := triebelLizorkinNorm_besselPotential_le n (-σ) hp hpt hq
  refine ⟨C'⁻¹, C, inv_pos.mpr hC', hC, fun s u => ⟨?_, hle s u⟩⟩
  have hinv := hle' (s - σ) (besselPotential σ u)
  rw [sub_neg_eq_add, sub_add_cancel, besselPotential_neg_comp] at hinv
  have hmul := mul_le_mul_right hinv (ENNReal.ofReal C'⁻¹)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC'.le),
    inv_mul_cancel₀ hC'.ne', ENNReal.ofReal_one, one_mul] at hmul

/-- **Bessel lifting topological linear isomorphism (`Theorem 3.2 (3)`)**:
`J^σ = (1 - Δ)^{σ/2} : TriebelLizorkinSpace n s p q ≃L[ℂ] TriebelLizorkinSpace n (s - σ) p q`
with inverse `J^{-σ}`, for all `s, σ : ℝ`, `1 < p < ∞`, and `1 < q ≤ ∞`. -/
def tlBesselPotentialEquiv (n : ℕ) (s σ : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] [Fact (1 < q)] :
    TriebelLizorkinSpace n s p q ≃L[ℂ] TriebelLizorkinSpace n (s - σ) p q :=
  let hEx := triebelLizorkinNorm_besselPotential_le n σ (Fact.out : 1 < p) (Fact.out : p < ⊤)
    (Fact.out : 1 < q)
  let hEx' := triebelLizorkinNorm_besselPotential_le n (-σ) (Fact.out : 1 < p) (Fact.out : p < ⊤)
    (Fact.out : 1 < q)
  let C : ℝ := Classical.choose hEx
  let hC_pos : 0 < C := (Classical.choose_spec hEx).1
  let hC := (Classical.choose_spec hEx).2
  let C' : ℝ := Classical.choose hEx'
  let hC'_pos : 0 < C' := (Classical.choose_spec hEx').1
  let hC' := (Classical.choose_spec hEx').2
  let toLin : TriebelLizorkinSpace n s p q →ₗ[ℂ] TriebelLizorkinSpace n (s - σ) p q :=
    { toFun := fun u => ⟨besselPotential σ u.toDist,
        (hC s u.toDist).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => TriebelLizorkinSpace.ext (map_add (besselPotential σ) _ _)
      map_smul' := fun c u => TriebelLizorkinSpace.ext (map_smul (besselPotential σ) c _) }
  let invLin : TriebelLizorkinSpace n (s - σ) p q →ₗ[ℂ] TriebelLizorkinSpace n s p q :=
    { toFun := fun v => ⟨besselPotential (-σ) v.toDist, by
        have h := hC' (s - σ) v.toDist
        rw [sub_neg_eq_add, sub_add_cancel] at h
        exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top v.mem)⟩
      map_add' := fun u v => TriebelLizorkinSpace.ext (map_add (besselPotential (-σ)) _ _)
      map_smul' := fun c u => TriebelLizorkinSpace.ext (map_smul (besselPotential (-σ)) c _) }
  let toCLM := toLin.mkContinuous C fun u => by
    change (triebelLizorkinNorm (s - σ) p q (besselPotential σ u.toDist)).toReal ≤
      C * (triebelLizorkinNorm s p q u.toDist).toReal
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
      (hC s u.toDist)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at htr
  let invCLM := invLin.mkContinuous C' fun v => by
    change (triebelLizorkinNorm s p q (besselPotential (-σ) v.toDist)).toReal ≤
      C' * (triebelLizorkinNorm (s - σ) p q v.toDist).toReal
    have h := hC' (s - σ) v.toDist; rw [sub_neg_eq_add, sub_add_cancel] at h
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v.mem.ne) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC'_pos.le] at htr
  ContinuousLinearEquiv.equivOfInverse toCLM invCLM
    (fun u => TriebelLizorkinSpace.ext (besselPotential_neg_comp σ u.toDist))
    (fun v => TriebelLizorkinSpace.ext (besselPotential_comp_neg σ v.toDist))

theorem tlBesselPotentialEquiv_toDist {n : ℕ} (s σ : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] [Fact (1 < q)]
    (u : TriebelLizorkinSpace n s p q) :
    (tlBesselPotentialEquiv n s σ p q u).toDist = besselPotential σ u.toDist := rfl

theorem tlBesselPotentialEquiv_symm_toDist {n : ℕ} (s σ : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 < p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] [Fact (1 < q)]
    (v : TriebelLizorkinSpace n (s - σ) p q) :
    ((tlBesselPotentialEquiv n s σ p q).symm v).toDist = besselPotential (-σ) v.toDist := rfl

/-! ### Part 7: Theorem 3.2 (`thm:book-triebel-lizorkin-core`) -/

/-- **Theorem 3.2 (Triebel–Lizorkin Spaces: Completeness, Invariance, and Lifting)**.
Faithful to `thm:book-triebel-lizorkin-core` in Analysis Book Three for `s ∈ ℝ`, `1 < p < ∞`,
and `1 < q ≤ ∞`:
1. `TriebelLizorkinSpace n s p q` is a Banach space (`CompleteSpace`) continuously embedded in
   `𝒟'(𝕋ⁿ)` via the Minkowski comparison `B^s_{p, min(p,q)} ↪ F^s_{p,q} ↪ B^s_{p, max(p,q)}`.
2. Any two admissible smooth dyadic partitions of unity induce equivalent norms on `F^s_{p,q}(𝕋ⁿ)`,
   and smooth order-0 Fourier multipliers are bounded on `F^s_{p,q}(𝕋ⁿ)`.
3. For every `σ ∈ ℝ`, the Bessel potential `J^σ = (1 - Δ)^{σ/2}` is a topological linear
   isomorphism `TriebelLizorkinSpace n s p q ≃L[ℂ] TriebelLizorkinSpace n (s - σ) p q`. -/
theorem thm_triebel_lizorkin_core (n : ℕ) :
    (∀ (s : ℝ) (p q : ℝ≥0∞) [Fact (1 < p)] [Fact (p < ⊤)] [Fact (1 < q)],
        letI : Fact (1 ≤ p) := ⟨(Fact.out : 1 < p).le⟩
        letI : Fact (1 ≤ q) := ⟨(Fact.out : 1 < q).le⟩
        CompleteSpace (TriebelLizorkinSpace n s p q) ∧
        Function.Injective (TriebelLizorkinSpace.toDistLM (n := n) (s := s) (p := p) (q := q)) ∧
        (∀ (u : TriebelLizorkinSpace n s p q) (φ : SmoothPeriodic n),
          ‖u.toDist φ‖ ≤
            besovDistEmbedConst n s * ‖u‖ * φ.smoothSeminorm (besovDistOrder n s)) ∧
        (∀ u : PeriodicDist n,
          besovNorm s p (max p q) u ≤ triebelLizorkinNorm s p q u ∧
          triebelLizorkinNorm s p q u ≤ besovNorm s p (min p q) u)) ∧
    (∀ (P₁ P₂ : AdmissibleDyadicPartition n) (s : ℝ) {p q : ℝ≥0∞}, 1 < p → p < ⊤ → 1 < q →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : PeriodicDist n,
          ENNReal.ofReal c * partitionTriebelLizorkinNorm P₁ s p q u ≤
            partitionTriebelLizorkinNorm P₂ s p q u ∧
          partitionTriebelLizorkinNorm P₂ s p q u ≤
            ENNReal.ofReal C * partitionTriebelLizorkinNorm P₁ s p q u) ∧
    (∀ {p q : ℝ≥0∞}, 1 < p → p < ⊤ → 1 < q →
        ∃ C : ℝ, 0 < C ∧ ∀ {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
          (hm : IsOrderZeroSymbol n m M) (s : ℝ) (u : PeriodicDist n),
          triebelLizorkinNorm s p q (orderZeroMultiplier hm u) ≤
            ENNReal.ofReal (C * M) * triebelLizorkinNorm s p q u) ∧
    (∀ (s σ : ℝ) (p q : ℝ≥0∞) [Fact (1 < p)] [Fact (p < ⊤)] [Fact (1 < q)],
        letI : Fact (1 ≤ p) := ⟨(Fact.out : 1 < p).le⟩
        letI : Fact (1 ≤ q) := ⟨(Fact.out : 1 < q).le⟩
        ∃ e : TriebelLizorkinSpace n s p q ≃L[ℂ] TriebelLizorkinSpace n (s - σ) p q,
          (∀ u, (e u).toDist = besselPotential σ u.toDist) ∧
          (∀ v, (e.symm v).toDist = besselPotential (-σ) v.toDist)) := by
  refine ⟨fun s p q _ _ _ => ?_,
    fun P₁ P₂ s {_ _} hp hpt hq => triebelLizorkinNorm_partition_equiv P₁ P₂ s hp hpt hq,
    fun {_ _} hp hpt hq => triebelLizorkinNorm_orderZeroMultiplier_le n hp hpt hq,
    fun s σ p q _ _ _ => ?_⟩
  · have : Fact (1 ≤ p) := ⟨(Fact.out : 1 < p).le⟩
    have : Fact (1 ≤ q) := ⟨(Fact.out : 1 < q).le⟩
    exact ⟨inferInstance, TriebelLizorkinSpace.toDistLM_injective,
      fun u φ => TriebelLizorkinSpace.toDist_pairing_le u φ,
      fun u => triebelLizorkinNorm_minkowski_comparison s (Fact.out : 1 < p).le
        (Fact.out : p < ⊤).ne (Fact.out : 1 < q).le u⟩
  · have : Fact (1 ≤ p) := ⟨(Fact.out : 1 < p).le⟩
    have : Fact (1 ≤ q) := ⟨(Fact.out : 1 < q).le⟩
    exact ⟨tlBesselPotentialEquiv n s σ p q,
      fun u => tlBesselPotentialEquiv_toDist s σ p q u,
      fun v => tlBesselPotentialEquiv_symm_toDist s σ p q v⟩

end BotgeAnalysis3Lean.TriebelLizorkin
