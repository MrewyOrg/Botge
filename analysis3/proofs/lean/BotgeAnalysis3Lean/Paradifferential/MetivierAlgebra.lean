/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.LittlewoodPaley.MihlinHormander
public import BotgeAnalysis3Lean.Paradifferential.MetivierSpace

/-!
# Algebra Structure and Product-Smoothing Commutator on `MetivierSpace n r`

This module equips `MetivierSpace n r` (`r > 0`) with its continuous Banach-algebra product
`metivierMul` and proves the product-smoothing commutator estimate used in Theorem 4.3
(`thm:book-paradifferential-calculus`):

1. `smoothPeriodic_multiDeriv_mul`: exact multi-index Leibniz rule on `SmoothPeriodic n`.
2. `exists_metivierNorm_mul_bound` & `metivierMul`: continuous bilinear multiplication on
   `MetivierSpace n r` (`W^{k, ∞}` for `r = k ∈ ℕ` via `L^2`-Parseval Leibniz limit; `C_*^r` for
   `r ∉ ℕ` via low-frequency splitting `S_{j-3}`).
3. `norm_lpLowSmooth_mul_comm_le`: `‖(S_J u)(S_J v) - S_J(u v)‖_∞ ≤ C 2^{-J r} ‖u‖ ‖v‖`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### Smooth product Leibniz rule, Banach algebra `metivierMul`, and smoothing commutator -/

private theorem smoothPeriodic_coordDeriv_mul {n : ℕ} (i : Fin n) (φ ψ : SmoothPeriodic n) :
    SmoothPeriodic.coordDeriv i (φ * ψ) =
      SmoothPeriodic.coordDeriv i φ * ψ + φ * SmoothPeriodic.coordDeriv i ψ := by
  ext x
  change fderiv ℝ ((φ : (Fin n → ℝ) → ℂ) * (ψ : (Fin n → ℝ) → ℂ)) x (Pi.single i 1) =
    fderiv ℝ (φ : (Fin n → ℝ) → ℂ) x (Pi.single i 1) * ψ x +
      φ x * fderiv ℝ (ψ : (Fin n → ℝ) → ℂ) x (Pi.single i 1)
  have hφ : HasFDerivAt (φ : (Fin n → ℝ) → ℂ) (fderiv ℝ (φ : (Fin n → ℝ) → ℂ) x) x :=
    (φ.smooth.differentiable (by simp) x).hasFDerivAt
  have hψ : HasFDerivAt (ψ : (Fin n → ℝ) → ℂ) (fderiv ℝ (ψ : (Fin n → ℝ) → ℂ) x) x :=
    (ψ.smooth.differentiable (by simp) x).hasFDerivAt
  rw [(hφ.mul hψ).fderiv]
  simp; ring

private theorem smoothPeriodic_multiDeriv_single_add {n : ℕ} (i : Fin n) (α : MultiIndex n)
    (φ : SmoothPeriodic n) :
    SmoothPeriodic.multiDeriv (α + Pi.single i 1) φ =
      SmoothPeriodic.coordDeriv i (SmoothPeriodic.multiDeriv α φ) := by
  apply (smoothFourierEquiv n).injective; ext m
  change (SmoothPeriodic.multiDeriv (α + Pi.single i 1) φ).fourierCoeff m =
    (SmoothPeriodic.coordDeriv i (SmoothPeriodic.multiDeriv α φ)).fourierCoeff m
  rw [SmoothPeriodic.fourierCoeff_multiDeriv, SmoothPeriodic.fourierCoeff_coordDeriv,
    SmoothPeriodic.fourierCoeff_multiDeriv]
  simp only [fourierDerivSymbol, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  have hprod : ∏ j : Fin n, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ (Pi.single i (1 : ℕ) j) =
      2 * Real.pi * Complex.I * (m i : ℂ) := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp [Pi.single_eq_same]
  rw [hprod]; ring

/-- Exact multi-index Leibniz rule for `SmoothPeriodic.multiDeriv` on `𝕋ⁿ`:
`∂^α (φ * ψ) = ∑_{γ ≤ α} (∏_i (α i).choose (γ i)) • ∂^γ φ * ∂^{α - γ} ψ`. -/
theorem smoothPeriodic_multiDeriv_mul {n : ℕ} (α : MultiIndex n) (φ ψ : SmoothPeriodic n) :
    SmoothPeriodic.multiDeriv α (φ * ψ) =
      ∑ γ ∈ Fintype.piFinset (fun i : Fin n => Finset.range (α i + 1)),
        ((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℂ) •
          (SmoothPeriodic.multiDeriv γ φ * SmoothPeriodic.multiDeriv (α - γ) ψ) := by
  have hind : ∀ k : ℕ, ∀ β : MultiIndex n, LittlewoodPaley.multiIndexAbs β = k →
      SmoothPeriodic.multiDeriv β (φ * ψ) =
        ∑ γ ∈ Fintype.piFinset (fun i : Fin n => Finset.range (β i + 1)),
          ((∏ i : Fin n, (β i).choose (γ i) : ℕ) : ℂ) •
            (SmoothPeriodic.multiDeriv γ φ * SmoothPeriodic.multiDeriv (β - γ) ψ) := by
    intro k
    induction k with
    | zero =>
      intro β hβ
      have hβ0 : β = 0 := funext fun i => by
        have hle := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Pi.zero_apply]; change β i ≤ LittlewoodPaley.multiIndexAbs β at hle; omega
      subst hβ0
      have hset : Fintype.piFinset (fun i : Fin n => Finset.range ((0 : MultiIndex n) i + 1)) =
          {0} := by
        ext γ; simp only [Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton,
          Pi.zero_apply]
        exact ⟨fun h => funext fun i => Nat.lt_one_iff.mp (h i), fun h => by subst h; simp⟩
      have hm0 : ∀ g : SmoothPeriodic n, SmoothPeriodic.multiDeriv 0 g = g := fun g => by
        apply (smoothFourierEquiv n).injective; ext m
        change (SmoothPeriodic.multiDeriv 0 g).fourierCoeff m = g.fourierCoeff m
        rw [SmoothPeriodic.fourierCoeff_multiDeriv, fourierDerivSymbol]; simp
      have h00 : (0 : MultiIndex n) - 0 = 0 := rfl
      rw [hset, Finset.sum_singleton, h00]; simp [hm0]
    | succ k ih =>
      intro β hβ
      have hne : ∃ i : Fin n, 0 < β i := by
        by_contra hall; push Not at hall
        have h0 : LittlewoodPaley.multiIndexAbs β = 0 := by
          simp [LittlewoodPaley.multiIndexAbs, fun i => Nat.eq_zero_of_le_zero (hall i)]
        omega
      obtain ⟨i, hi⟩ := hne
      let β' : MultiIndex n := Function.update β i (β i - 1)
      have hβ_eq : β = β' + Pi.single i 1 := funext fun j => by
        by_cases hji : j = i
        · subst hji; simp only [Pi.add_apply, β', Function.update_self, Pi.single_eq_same]; omega
        · simp [Pi.add_apply, β', Function.update_of_ne hji, Pi.single_eq_of_ne hji]
      have hβ'_abs : LittlewoodPaley.multiIndexAbs β' = k := by
        have hadd : LittlewoodPaley.multiIndexAbs β = LittlewoodPaley.multiIndexAbs β' + 1 := by
          rw [hβ_eq]; simp [LittlewoodPaley.multiIndexAbs, Finset.sum_add_distrib]
        omega
      rw [hβ_eq, smoothPeriodic_multiDeriv_single_add, ih β' hβ'_abs, map_sum]
      simp_rw [map_smul, smoothPeriodic_coordDeriv_mul, smul_add, Finset.sum_add_distrib,
        ← smoothPeriodic_multiDeriv_single_add]
      -- Verify equality of Fourier coefficients directly by Pascal's identity.
      have hset_eq : ∀ γ : MultiIndex n,
          (γ ∈ Fintype.piFinset fun j => Finset.range (β' j + 1)) ↔ ∀ j, γ j ≤ β' j := fun γ => by
        simp [Fintype.mem_piFinset, Finset.mem_range]
      have hsub_add : ∀ γ ∈ Fintype.piFinset (fun j => Finset.range (β' j + 1)),
          (β' - γ) + Pi.single i 1 = (β' + Pi.single i 1) - γ := fun γ hγ => by
        have hle := (hset_eq γ).mp hγ
        ext j; by_cases hji : j = i
        · subst hji; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; have := hle j; omega
        · simp [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hji]
      have hsub_shift : ∀ γ ∈ Fintype.piFinset (fun j => Finset.range (β' j + 1)),
          β' - γ = (β' + Pi.single i 1) - (γ + Pi.single i 1) := fun γ _ => by
        ext j; by_cases hji : j = i
        · subst hji; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hji]
      let e_i : MultiIndex n := Pi.single i 1
      let S := Fintype.piFinset (fun j : Fin n => Finset.range (β' j + 1))
      let T := Fintype.piFinset (fun j : Fin n => Finset.range ((β' + e_i) j + 1))
      let F : MultiIndex n → SmoothPeriodic n := fun δ =>
        SmoothPeriodic.multiDeriv δ φ * SmoothPeriodic.multiDeriv ((β' + e_i) - δ) ψ
      have hsum1 : (∑ γ ∈ S, ((∏ j : Fin n, (β' j).choose (γ j) : ℕ) : ℂ) •
            (SmoothPeriodic.multiDeriv (γ + e_i) φ *
              SmoothPeriodic.multiDeriv (β' - γ) ψ)) =
          ∑ δ ∈ T, (if 1 ≤ δ i then
            ((∏ j : Fin n, (β' j).choose ((δ - e_i) j) : ℕ) : ℂ) else 0) • F δ := by
        have hsum_img : (∑ γ ∈ S, ((∏ j : Fin n, (β' j).choose (γ j) : ℕ) : ℂ) •
              (SmoothPeriodic.multiDeriv (γ + e_i) φ *
                SmoothPeriodic.multiDeriv (β' - γ) ψ)) =
            ∑ δ ∈ S.image (· + e_i),
              ((∏ j : Fin n, (β' j).choose ((δ - e_i) j) : ℕ) : ℂ) • F δ := by
          rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
          refine Finset.sum_congr rfl fun γ hγ => ?_
          rw [show γ + e_i - e_i = γ by
            ext j; by_cases hji : j = i
            · subst hji; simp [e_i]
            · simp [e_i, Pi.single_eq_of_ne hji]]
          simp only [F, e_i, hsub_shift γ hγ]
        simp_rw [ite_smul, zero_smul]
        rw [hsum_img, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun δ hδ => rfl
        ext δ; simp only [Finset.mem_image, Finset.mem_filter, S, T, Fintype.mem_piFinset,
          Finset.mem_range, Nat.lt_succ_iff]
        constructor
        · rintro ⟨γ, hγ, rfl⟩
          refine ⟨fun j => ?_, by simp [e_i]⟩
          by_cases hji : j = i
          · subst hji; simp only [e_i, Pi.add_apply, Pi.single_eq_same]; have := hγ j; omega
          · simp [e_i, Pi.add_apply, Pi.single_eq_of_ne hji, hγ j]
        · rintro ⟨hδ, h1⟩
          refine ⟨δ - e_i, fun j => ?_, ?_⟩
          · by_cases hji : j = i
            · subst hji; simp only [e_i, Pi.sub_apply, Pi.single_eq_same]
              have := hδ j; simp only [e_i, Pi.add_apply, Pi.single_eq_same] at this; omega
            · simpa [e_i, Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hji] using hδ j
          · ext j; by_cases hji : j = i
            · subst hji; simp only [e_i, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
            · simp [e_i, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hji]
      have hsum2 : (∑ γ ∈ S, ((∏ j : Fin n, (β' j).choose (γ j) : ℕ) : ℂ) •
            (SmoothPeriodic.multiDeriv γ φ *
              SmoothPeriodic.multiDeriv ((β' - γ) + e_i) ψ)) =
          ∑ δ ∈ T, (if δ i ≤ β' i then
            ((∏ j : Fin n, (β' j).choose (δ j) : ℕ) : ℂ) else 0) • F δ := by
        have hsub : S = T.filter (fun δ => δ i ≤ β' i) := by
          ext δ; simp only [Finset.mem_filter, S, T, Fintype.mem_piFinset, Finset.mem_range,
            Nat.lt_succ_iff]
          constructor
          · intro hδ
            refine ⟨fun j => ?_, hδ i⟩
            by_cases hji : j = i
            · subst hji; simp only [e_i, Pi.add_apply, Pi.single_eq_same]; have := hδ j; omega
            · simp [e_i, Pi.add_apply, Pi.single_eq_of_ne hji, hδ j]
          · rintro ⟨hδ, hi'⟩ j
            by_cases hji : j = i
            · subst hji; exact hi'
            · have := hδ j; simpa [e_i, Pi.add_apply, Pi.single_eq_of_ne hji] using this
        simp_rw [ite_smul, zero_smul]
        rw [hsub, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun δ hδ => ?_
        have hδS : δ ∈ S := hsub.symm ▸ hδ
        simp only [F, e_i, hsub_add δ hδS]
      rw [hsum1, hsum2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [← add_smul]
      congr 1
      have hchoose : (∏ j : Fin n, ((β' + e_i) j).choose (δ j)) =
          (if 1 ≤ δ i then ∏ j : Fin n, (β' j).choose ((δ - e_i) j) else 0) +
            (if δ i ≤ β' i then ∏ j : Fin n, (β' j).choose (δ j) else 0) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hrest : ∏ j ∈ Finset.univ.erase i, ((β' + e_i) j).choose (δ j) =
            ∏ j ∈ Finset.univ.erase i, (β' j).choose (δ j) :=
          Finset.prod_congr rfl fun j hj => by
            simp [e_i, Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
        have hrest_sub : ∏ j ∈ Finset.univ.erase i, (β' j).choose ((δ - e_i) j) =
            ∏ j ∈ Finset.univ.erase i, (β' j).choose (δ j) :=
          Finset.prod_congr rfl fun j hj => by
            simp [e_i, Pi.sub_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest]
        have hti : (β' + e_i) i = β' i + 1 := by simp [e_i]
        rw [hti]
        by_cases h0 : δ i = 0
        · have h0' : ¬(1 ≤ 0) := by omega
          simp only [h0, Nat.choose_zero_right, one_mul, h0', ↓reduceIte, zero_add, Nat.zero_le]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h0, Nat.choose_zero_right, one_mul]
        · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have hsub_i : (δ - e_i) i = d := by simp [e_i, hd]
          have hchoose_step : (β' i + 1).choose (d + 1) = (β' i).choose d + (β' i).choose (d + 1) :=
            Nat.choose_succ_succ (β' i) d
          rw [hd, hchoose_step, add_mul]
          have h1 : 1 ≤ d + 1 := Nat.succ_pos d
          simp only [Nat.succ_eq_add_one, h1, ↓reduceIte]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hsub_i, hrest_sub]
          congr 1
          by_cases hle : d + 1 ≤ β' i
          · simp only [hle, ↓reduceIte]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hd]
          · simp only [hle, ↓reduceIte]
            rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      have hcast : ((∏ j : Fin n, ((β' + e_i) j).choose (δ j) : ℕ) : ℂ) =
          (if 1 ≤ δ i then ((∏ j : Fin n, (β' j).choose ((δ - e_i) j) : ℕ) : ℂ) else 0) +
            (if δ i ≤ β' i then ((∏ j : Fin n, (β' j).choose (δ j) : ℕ) : ℂ) else 0) := by
        rw [hchoose, Nat.cast_add]; congr 1 <;> split_ifs <;> simp
      exact hcast.symm
  exact hind (LittlewoodPaley.multiIndexAbs α) α rfl

/-- Parseval `L^2` convergence `‖S_N f - f‖_{L^2} → 0` for every `f ∈ L^∞(𝕋ⁿ)`. -/
private theorem tendsto_lpLowSmooth_L2 {n : ℕ} (f : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n)) :
    Tendsto (fun N : ℕ =>
      eLpNorm (fun t => (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus t - f t) 2
        (torusMeasure n)) atTop (𝓝 0) := by
  have hf2 : MemLp (f : Torus n → ℂ) 2 (torusMeasure n) :=
    (Lp.memLp f).mono_exponent le_top
  let f2 : Lp ℂ 2 (torusMeasure n) := hf2.toLp f
  have hf2_eq : (f2 : Torus n → ℂ) =ᵐ[torusMeasure n] f := hf2.coeFn_toLp
  have hf2_coeff : ∀ m : Freq n, torusFourierCoeff n f2 m = torusFourierCoeff n f m := fun m => by
    unfold torusFourierCoeff
    exact integral_congr_ae (hf2_eq.mono fun t ht => by dsimp only; rw [ht])
  have htsum : Summable (fun m : Freq n => ‖torusFourierCoeff n f m‖ ^ 2) :=
    (hasSum_sq_torusFourierCoeff f2).summable.congr fun m => by rw [hf2_coeff m]
  have heq : ∀ N : ℕ,
      eLpNorm (fun t => (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus t - f t) 2
        (torusMeasure n) =
      ENNReal.ofReal (Real.sqrt (∑' m : Freq n,
        (1 - dyadicLowBump (N : ℤ) (freqToEuc m)) ^ 2 * ‖torusFourierCoeff n f m‖ ^ 2)) := by
    intro N
    let gN : Lp ℂ 2 (torusMeasure n) :=
      (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.toLp _
    have hgN_ae : ((gN - f2 : Lp ℂ 2 (torusMeasure n)) : Torus n → ℂ) =ᵐ[torusMeasure n]
        fun t => (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus t - f t := by
      filter_upwards [Lp.coeFn_sub gN f2,
        ((lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus.continuous
          |>.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).coeFn_toLp, hf2_eq] with t h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [← eLpNorm_congr_ae hgN_ae]
    have hcoeff : ∀ m : Freq n,
        torusFourierCoeff n (gN - f2 : Lp ℂ 2 (torusMeasure n)) m =
          ((dyadicLowBump (N : ℤ) (freqToEuc m) - 1 : ℝ) : ℂ) *
            torusFourierCoeff n f m := fun m => by
      have h1 : torusFourierCoeff n (gN - f2 : Lp ℂ 2 (torusMeasure n)) m =
          (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).fourierCoeff m -
            torusFourierCoeff n f m := by
        unfold torusFourierCoeff SmoothPeriodic.fourierCoeff
        have hint_ae : ∫ t : Torus n, UnitAddTorus.mFourier (-m) t • (gN - f2) t ∂(torusMeasure n) =
            ∫ t : Torus n, UnitAddTorus.mFourier (-m) t •
              ((lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus t - f t)
              ∂(torusMeasure n) :=
          integral_congr_ae (hgN_ae.mono fun t ht => by dsimp only; rw [ht])
        have hsub : (fun t => UnitAddTorus.mFourier (-m) t •
              ((lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus t - f t)) =
            fun t => UnitAddTorus.mFourier (-m) t •
              (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus t -
              UnitAddTorus.mFourier (-m) t • f t := funext fun t => smul_sub _ _ _
        have hintA : Integrable (fun t => UnitAddTorus.mFourier (-m) t •
              (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus t) (torusMeasure n) :=
          ((UnitAddTorus.mFourier (-m)).continuous.smul
            (lpLowSmooth (N : ℤ) _).onTorus.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hintB : Integrable (fun t => UnitAddTorus.mFourier (-m) t • f t) (torusMeasure n) :=
          ((Lp.memLp f).integrable le_top).bdd_mul (c := 1)
            (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
            (Eventually.of_forall fun t => by simp [UnitAddTorus.mFourier, fourier_apply])
        rw [hint_ae, hsub, integral_sub hintA hintB]
        rfl
      rw [h1, fourierCoeff_lpLowSmooth, fourierCoeff_lpToDist]; push_cast; ring
    have hnorm_sq : ‖gN - f2‖ ^ 2 = ∑' m : Freq n,
        (1 - dyadicLowBump (N : ℤ) (freqToEuc m)) ^ 2 * ‖torusFourierCoeff n f m‖ ^ 2 := by
      have hp := (hasSum_sq_torusFourierCoeff (gN - f2)).tsum_eq
      have h1 : ‖gN - f2‖ ^ 2 = ∫ t, ‖(gN - f2) t‖ ^ 2 ∂(torusMeasure n) := by
        have hre : RCLike.re (inner ℂ (gN - f2) (gN - f2)) = ‖gN - f2‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp
        rw [← hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
        exact integral_congr_ae (Eventually.of_forall fun t => by
          dsimp only; rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp)
      rw [h1, ← hp]
      refine tsum_congr fun m => ?_
      rw [hcoeff m, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    rw [← ENNReal.ofReal_toReal (Lp.memLp (gN - f2)).eLpNorm_lt_top.ne, ← Lp.norm_def,
      ← Real.sqrt_sq (norm_nonneg (gN - f2)), hnorm_sq]
  simp_rw [heq]
  have hreal_tend : Tendsto (fun N : ℕ =>
      ∑' m : Freq n, (1 - dyadicLowBump (N : ℤ) (freqToEuc m)) ^ 2 *
        ‖torusFourierCoeff n f m‖ ^ 2) atTop (𝓝 0) := by
    have hdom : ∀ (N : ℕ) (m : Freq n),
        ‖(1 - dyadicLowBump (N : ℤ) (freqToEuc m)) ^ 2 * ‖torusFourierCoeff n f m‖ ^ 2‖ ≤
          ‖torusFourierCoeff n f m‖ ^ 2 := fun N m => by
      have h01 : 0 ≤ dyadicLowBump (N : ℤ) (freqToEuc m) ∧
          dyadicLowBump (N : ℤ) (freqToEuc m) ≤ 1 := by
        unfold dyadicLowBump; split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨chi_nonneg _, chi_le_one _⟩
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have hpt : ∀ m : Freq n,
        Tendsto (fun N : ℕ => (1 - dyadicLowBump (N : ℤ) (freqToEuc m)) ^ 2 *
          ‖torusFourierCoeff n f m‖ ^ 2) atTop (𝓝 0) := fun m => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * ‖freqToEuc m‖) + 1)] with N hN
      have hge : ‖freqToEuc m‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (N : ℤ) := by
        have h2N : ((N : ℕ) : ℝ) ≤ (2 : ℝ) ^ N := by
          exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
        have hceil : 2 * ‖freqToEuc m‖ ≤ (N : ℝ) := by
          have : (Nat.ceil (2 * ‖freqToEuc m‖) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (by omega : _ ≤ N)
          exact (Nat.le_ceil _).trans this
        rw [zpow_natCast]; linarith
      have hchi : dyadicLowBump (N : ℤ) (freqToEuc m) = 1 := by
        simp only [dyadicLowBump, show ¬((N : ℤ) ≤ -1) by omega, ↓reduceIte]
        refine chi_eq_one_of_norm_le ?_
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
          inv_mul_le_iff₀ (zpow_pos two_pos _)]
        linarith
      simp [hchi]
    simpa using tendsto_tsum_of_dominated_convergence htsum hpt (Eventually.of_forall hdom)
  have hcomp := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp
    hreal_tend
  have h0 : (ENNReal.ofReal ∘ Real.sqrt) 0 = 0 := by simp
  rw [h0] at hcomp
  exact hcomp

/-- Exact product bound in `MetivierSpace n r` (`r > 0`):
`metivierNorm r (u * v) ≤ C_{n, r} * metivierNorm r u * metivierNorm r v`. -/
theorem exists_metivierNorm_mul_bound (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : MetivierSpace n r,
      metivierNorm r (continuousToDist n
          (metivierToContinuous n hr u * metivierToContinuous n hr v)) ≤
        ENNReal.ofReal C * metivierNorm r u.toDist * metivierNorm r v.toDist := by
  by_cases hnat : ∃ k : ℕ, r = (k : ℝ)
  · rcases hnat with ⟨k, rfl⟩
    set C_k : ℝ := ∑ α ∈ SmoothPeriodic.multiIndexBall n k,
      ∑ γ ∈ Fintype.piFinset (fun i : Fin n => Finset.range (α i + 1)),
        ((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℝ)
    refine ⟨C_k + 1, by positivity, fun u v => ?_⟩
    have hmem_lp : ∀ (w : MetivierSpace n (k : ℝ)) (α : MultiIndex n),
        α ∈ SmoothPeriodic.multiIndexBall n k →
        distLInfNorm (PeriodicDist.distDeriv α w.toDist) < ∞ := fun w α hα => by
      have hw := w.mem
      rw [metivierNorm_natCast, sobolevInfNorm] at hw
      exact (Finset.single_le_sum (fun _ _ => zero_le) hα).trans_lt hw
    let fu : ∀ α ∈ SmoothPeriodic.multiIndexBall n k, Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n) :=
      fun α hα => Classical.choose (exists_lp_of_distLInfNorm_lt_top (hmem_lp u α hα))
    let fv : ∀ α ∈ SmoothPeriodic.multiIndexBall n k, Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n) :=
      fun α hα => Classical.choose (exists_lp_of_distLInfNorm_lt_top (hmem_lp v α hα))
    have hfu : ∀ α (hα : α ∈ SmoothPeriodic.multiIndexBall n k),
        lpToDist n (∞ : ℝ≥0∞) (fu α hα) = PeriodicDist.distDeriv α u.toDist ∧
        eLpNorm (fu α hα : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) ≤ sobolevInfNorm k u.toDist :=
      fun α hα => ⟨(Classical.choose_spec (exists_lp_of_distLInfNorm_lt_top (hmem_lp u α hα))).1,
        (Classical.choose_spec (exists_lp_of_distLInfNorm_lt_top (hmem_lp u α hα))).2.trans_le
          (Finset.single_le_sum (f := fun β => distLInfNorm (PeriodicDist.distDeriv β u.toDist))
            (fun _ _ => zero_le) hα)⟩
    have hfv : ∀ α (hα : α ∈ SmoothPeriodic.multiIndexBall n k),
        lpToDist n (∞ : ℝ≥0∞) (fv α hα) = PeriodicDist.distDeriv α v.toDist ∧
        eLpNorm (fv α hα : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) ≤ sobolevInfNorm k v.toDist :=
      fun α hα => ⟨(Classical.choose_spec (exists_lp_of_distLInfNorm_lt_top (hmem_lp v α hα))).1,
        (Classical.choose_spec (exists_lp_of_distLInfNorm_lt_top (hmem_lp v α hα))).2.trans_le
          (Finset.single_le_sum (f := fun β => distLInfNorm (PeriodicDist.distDeriv β v.toDist))
            (fun _ _ => zero_le) hα)⟩
    have hmul_memLp : ∀ (f g : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n)),
        MemLp (fun t => f t * g t) (∞ : ℝ≥0∞) (torusMeasure n) := fun f g => by
      have hbd : ∀ᵐ t ∂(torusMeasure n), ‖f t * g t‖ ≤ ‖f‖ * ‖g‖ := by
        filter_upwards [ae_le_eLpNormEssSup (f := (f : Torus n → ℂ)) (μ := torusMeasure n),
          ae_le_eLpNormEssSup (f := (g : Torus n → ℂ)) (μ := torusMeasure n)] with t hf hg
        rw [norm_mul]
        have h1 : ‖f t‖ ≤ ‖f‖ := by
          rw [Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
          exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
            (hf.trans_eq (eLpNorm_exponent_top (Lp.aestronglyMeasurable f)).symm)
        have h2 : ‖g t‖ ≤ ‖g‖ := by
          rw [Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
          exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_lt_top.ne
            (hg.trans_eq (eLpNorm_exponent_top (Lp.aestronglyMeasurable g)).symm)
        exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
      exact (eLpNorm_le_of_ae_bound ((Lp.aestronglyMeasurable f).mul
        (Lp.aestronglyMeasurable g)) hbd).trans_lt (by
          rw [measure_univ, ENNReal.one_rpow, one_mul]
          exact ENNReal.ofReal_lt_top)
    have hmul_eLp : ∀ (f g : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n)),
        eLpNorm (fun t => f t * g t) (∞ : ℝ≥0∞) (torusMeasure n) ≤
          eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) *
            eLpNorm (g : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) := fun f g => by
      have hbd : ∀ᵐ t ∂(torusMeasure n), ‖f t * g t‖ ≤ ‖f‖ * ‖g‖ := by
        filter_upwards [ae_le_eLpNormEssSup (f := (f : Torus n → ℂ)) (μ := torusMeasure n),
          ae_le_eLpNormEssSup (f := (g : Torus n → ℂ)) (μ := torusMeasure n)] with t hf hg
        rw [norm_mul]
        have h1 : ‖f t‖ ≤ ‖f‖ := by
          rw [Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
          exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
            (hf.trans_eq (eLpNorm_exponent_top (Lp.aestronglyMeasurable f)).symm)
        have h2 : ‖g t‖ ≤ ‖g‖ := by
          rw [Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
          exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_lt_top.ne
            (hg.trans_eq (eLpNorm_exponent_top (Lp.aestronglyMeasurable g)).symm)
        exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
      have h := eLpNorm_le_of_ae_bound (p := (∞ : ℝ≥0∞)) (μ := torusMeasure n)
        ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)) hbd
      change eLpNorm (fun t => f t * g t) (∞ : ℝ≥0∞) (torusMeasure n) ≤ _ at h
      rw [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_mul (norm_nonneg f),
        Lp.norm_def, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_lt_top.ne,
        ENNReal.ofReal_toReal (Lp.memLp g).eLpNorm_lt_top.ne] at h
      exact h
    -- Product of `L^2`-convergent sequences with uniform `L^∞` bound converges in Fourier coeffs:
    have hprod_coeff : ∀ (f g : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n)) (m : Freq n),
        Tendsto (fun N : ℕ =>
          torusFourierCoeff n
            (fun t => (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus t *
              (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) g)).onTorus t) m)
          atTop (𝓝 (torusFourierCoeff n (fun t => f t * g t) m)) := fun f g m => by
      have hfN_bd : ∀ N : ℕ, ‖(lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus‖ ≤
          lpUniformConst n * ‖f‖ := fun N => by
        have h := eLpNorm_lpLow_le (p := (∞ : ℝ≥0∞)) (N : ℤ) f
        rw [eLpNorm_top_continuousMap_eq] at h
        have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (Lp.memLp f).eLpNorm_lt_top.ne) h
        rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (lpUniformConst_nonneg n), ← Lp.norm_def] at htr
      have hdiff_le : ∀ N : ℕ,
          ‖torusFourierCoeff n (fun t => (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus t *
              (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) g)).onTorus t) m -
            torusFourierCoeff n (fun t => f t * g t) m‖ ≤
          (lpUniformConst n * ‖f‖) *
            (eLpNorm (fun t => (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) g)).onTorus t - g t) 2
              (torusMeasure n)).toReal +
          ‖g‖ *
            (eLpNorm (fun t => (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus t - f t) 2
              (torusMeasure n)).toReal := fun N => by
        let fN := (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus
        let gN := (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) g)).onTorus
        have hint1 : Integrable (fun t => UnitAddTorus.mFourier (-m) t • (fN t * gN t))
            (torusMeasure n) :=
          ((UnitAddTorus.mFourier (-m)).continuous.smul
            (fN.continuous.mul gN.continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint2 : Integrable (fun t => UnitAddTorus.mFourier (-m) t • (f t * g t))
            (torusMeasure n) :=
          ((hmul_memLp f g).integrable le_top).bdd_mul (c := 1)
            (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
            (Eventually.of_forall fun t => by simp [UnitAddTorus.mFourier, fourier_apply])
        unfold torusFourierCoeff
        rw [← integral_sub hint1 hint2]
        have hpt : ∀ᵐ t ∂(torusMeasure n),
            ‖UnitAddTorus.mFourier (-m) t • (fN t * gN t) -
                UnitAddTorus.mFourier (-m) t • (f t * g t)‖ ≤
              (lpUniformConst n * ‖f‖) * ‖gN t - g t‖ + ‖g‖ * ‖fN t - f t‖ := by
          filter_upwards [ae_le_eLpNormEssSup (f := (g : Torus n → ℂ)) (μ := torusMeasure n)]
            with t hg
          rw [← smul_sub, smul_eq_mul, norm_mul, show ‖UnitAddTorus.mFourier (-m) t‖ = 1 by
            simp [UnitAddTorus.mFourier, fourier_apply], one_mul,
            show fN t * gN t - f t * g t = fN t * (gN t - g t) + (fN t - f t) * g t by ring]
          have hg_le : ‖g t‖ ≤ ‖g‖ := by
            rw [Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
            exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_lt_top.ne
              (hg.trans_eq (eLpNorm_exponent_top (Lp.aestronglyMeasurable g)).symm)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              ((ContinuousMap.norm_coe_le_norm fN t).trans (hfN_bd N)) (norm_nonneg _)
          · rw [norm_mul, mul_comm ‖g‖]
            exact mul_le_mul_of_nonneg_left hg_le (norm_nonneg _)
        have hgN_int : Integrable (fun t => gN t) (torusMeasure n) :=
          gN.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hfN_int : Integrable (fun t => fN t) (torusMeasure n) :=
          fN.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hg_sub_int : Integrable (fun t => (lpUniformConst n * ‖f‖) * ‖gN t - g t‖)
            (torusMeasure n) :=
          ((hgN_int.sub ((Lp.memLp g).integrable le_top)).norm).const_mul _
        have hf_sub_int : Integrable (fun t => ‖g‖ * ‖fN t - f t‖) (torusMeasure n) :=
          ((hfN_int.sub ((Lp.memLp f).integrable le_top)).norm).const_mul _
        have hL1_L2 : ∀ (h : Torus n → ℂ), MemLp h 2 (torusMeasure n) →
            (∫ t, ‖h t‖ ∂(torusMeasure n)) ≤ (eLpNorm h 2 (torusMeasure n)).toReal := fun h hh => by
          rw [integral_norm_eq_lintegral_eNorm hh.aestronglyMeasurable]
          refine ENNReal.toReal_mono hh.eLpNorm_lt_top.ne ?_
          rw [← eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
          exact eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)
        have hg_sub_mem : MemLp (fun t => gN t - g t) 2 (torusMeasure n) :=
          (gN.continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).sub ((Lp.memLp g).mono_exponent le_top)
        have hf_sub_mem : MemLp (fun t => fN t - f t) 2 (torusMeasure n) :=
          (fN.continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).sub ((Lp.memLp f).mono_exponent le_top)
        calc ‖∫ t : Torus n, (UnitAddTorus.mFourier (-m) t • (fN t * gN t) -
                UnitAddTorus.mFourier (-m) t • (f t * g t)) ∂(torusMeasure n)‖
            ≤ ∫ t : Torus n, ‖UnitAddTorus.mFourier (-m) t • (fN t * gN t) -
                UnitAddTorus.mFourier (-m) t • (f t * g t)‖ ∂(torusMeasure n) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t : Torus n, ((lpUniformConst n * ‖f‖) * ‖gN t - g t‖ +
                ‖g‖ * ‖fN t - f t‖) ∂(torusMeasure n) :=
              integral_mono_ae (hint1.sub hint2).norm (hg_sub_int.add hf_sub_int) hpt
          _ = (lpUniformConst n * ‖f‖) * (∫ t, ‖gN t - g t‖ ∂(torusMeasure n)) +
                ‖g‖ * (∫ t, ‖fN t - f t‖ ∂(torusMeasure n)) := by
              rw [integral_add hg_sub_int hf_sub_int, integral_const_mul, integral_const_mul]
          _ ≤ (lpUniformConst n * ‖f‖) *
                (eLpNorm (fun t => gN t - g t) 2 (torusMeasure n)).toReal +
                ‖g‖ * (eLpNorm (fun t => fN t - f t) 2 (torusMeasure n)).toReal :=
              add_le_add
                (mul_le_mul_of_nonneg_left (hL1_L2 _ hg_sub_mem)
                  (mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg f)))
                (mul_le_mul_of_nonneg_left (hL1_L2 _ hf_sub_mem) (norm_nonneg g))
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) hdiff_le ?_
      have htg : Tendsto (fun N : ℕ =>
          (eLpNorm (fun t => (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) g)).onTorus t - g t) 2
            (torusMeasure n)).toReal) atTop (𝓝 0) := by
        have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_lpLowSmooth_L2 g)
        rw [ENNReal.toReal_zero] at h
        exact h
      have htf : Tendsto (fun N : ℕ =>
          (eLpNorm (fun t => (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞) f)).onTorus t - f t) 2
            (torusMeasure n)).toReal) atTop (𝓝 0) := by
        have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_lpLowSmooth_L2 f)
        rw [ENNReal.toReal_zero] at h
        exact h
      simpa using (htg.const_mul (lpUniformConst n * ‖f‖)).add (htf.const_mul ‖g‖)
    -- Bound each `distLInfNorm (distDeriv α (u * v))` via the Leibniz limit:
    rw [metivierNorm_natCast, metivierNorm_natCast, metivierNorm_natCast, sobolevInfNorm]
    have hα_bd : ∀ α ∈ SmoothPeriodic.multiIndexBall n k,
        distLInfNorm (PeriodicDist.distDeriv α (continuousToDist n
            (metivierToContinuous n hr u * metivierToContinuous n hr v))) ≤
          ENNReal.ofReal (∑ γ ∈ Fintype.piFinset (fun i : Fin n => Finset.range (α i + 1)),
              ((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℝ)) *
            sobolevInfNorm k u.toDist * sobolevInfNorm k v.toDist := by
      intro α hα
      have hαk : LittlewoodPaley.multiIndexAbs α ≤ k := SmoothPeriodic.mem_multiIndexBall_iff.mp hα
      have hγ_mem : ∀ γ ∈ Fintype.piFinset (fun i : Fin n => Finset.range (α i + 1)),
          γ ∈ SmoothPeriodic.multiIndexBall n k ∧
            α - γ ∈ SmoothPeriodic.multiIndexBall n k := fun γ hγ => by
        rw [Fintype.mem_piFinset] at hγ
        have hle : ∀ i, γ i ≤ α i := fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hγ i))
        refine ⟨SmoothPeriodic.mem_multiIndexBall_iff.mpr
          ((Finset.sum_le_sum fun i _ => hle i).trans hαk),
          SmoothPeriodic.mem_multiIndexBall_iff.mpr
            ((Finset.sum_le_sum fun i _ => Nat.sub_le (α i) (γ i)).trans hαk)⟩
      let Sα := Fintype.piFinset (fun i : Fin n => Finset.range (α i + 1))
      let gα : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n) :=
        ∑ γ ∈ Sα, if hγ : γ ∈ Sα then
          ((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℂ) •
            (hmul_memLp (fu γ (hγ_mem γ hγ).1) (fv (α - γ) (hγ_mem γ hγ).2)).toLp _
        else 0
      have hgα_eq : lpToDist n (∞ : ℝ≥0∞) gα =
          PeriodicDist.distDeriv α (continuousToDist n
            (metivierToContinuous n hr u * metivierToContinuous n hr v)) := by
        apply (PeriodicDist.distFourierEquiv n).injective; ext m
        change PeriodicDist.fourierCoeff n (lpToDist n (∞ : ℝ≥0∞) gα) m =
          PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv α _) m
        rw [PeriodicDist.fourierCoeff_distDeriv, fourierCoeff_continuousToDist]
        have h0m : (0 : MultiIndex n) ∈ SmoothPeriodic.multiIndexBall n k :=
          SmoothPeriodic.mem_multiIndexBall_iff.mpr (by simp [LittlewoodPaley.multiIndexAbs])
        have hfu0_ae : (fu 0 h0m : Torus n → ℂ) =ᵐ[torusMeasure n] metivierToContinuous n hr u := by
          have heq : lpToDist n (∞ : ℝ≥0∞) (fu 0 h0m) =
              lpToDist n (∞ : ℝ≥0∞)
                (continuousToLp n (∞ : ℝ≥0∞) (metivierToContinuous n hr u)) := by
            rw [(hfu 0 h0m).1, distDeriv_zero]
            exact (continuousToDist_metivierToContinuous hr u).symm
          rw [lpToDist_injective n (∞ : ℝ≥0∞) heq]
          exact continuousToLp_coeFn (p := (∞ : ℝ≥0∞)) _
        have hfv0_ae : (fv 0 h0m : Torus n → ℂ) =ᵐ[torusMeasure n] metivierToContinuous n hr v := by
          have heq : lpToDist n (∞ : ℝ≥0∞) (fv 0 h0m) =
              lpToDist n (∞ : ℝ≥0∞)
                (continuousToLp n (∞ : ℝ≥0∞) (metivierToContinuous n hr v)) := by
            rw [(hfv 0 h0m).1, distDeriv_zero]
            exact (continuousToDist_metivierToContinuous hr v).symm
          rw [lpToDist_injective n (∞ : ℝ≥0∞) heq]
          exact continuousToLp_coeFn (p := (∞ : ℝ≥0∞)) _
        have ht_rhs : Tendsto (fun N : ℕ =>
            (SmoothPeriodic.multiDeriv α
              (lpLowSmooth (N : ℤ) u.toDist * lpLowSmooth (N : ℤ) v.toDist)).fourierCoeff m)
            atTop (𝓝 (fourierDerivSymbol α m *
              torusFourierCoeff n
                (metivierToContinuous n hr u * metivierToContinuous n hr v) m)) := by
          have h1 := (hprod_coeff (fu 0 h0m) (fv 0 h0m) m).const_mul (fourierDerivSymbol α m)
          have hlim_eq : torusFourierCoeff n (fun t => fu 0 h0m t * fv 0 h0m t) m =
              torusFourierCoeff n
                (metivierToContinuous n hr u * metivierToContinuous n hr v) m := by
            unfold torusFourierCoeff
            exact integral_congr_ae
              (by filter_upwards [hfu0_ae, hfv0_ae] with t h1 h2; simp [h1, h2])
          rw [hlim_eq] at h1
          refine h1.congr fun N => ?_
          rw [SmoothPeriodic.fourierCoeff_multiDeriv]
          simp only [SmoothPeriodic.fourierCoeff, (hfu 0 h0m).1, (hfv 0 h0m).1, distDeriv_zero]
          congr 1
        have ht_lhs : Tendsto (fun N : ℕ =>
            (SmoothPeriodic.multiDeriv α
              (lpLowSmooth (N : ℤ) u.toDist * lpLowSmooth (N : ℤ) v.toDist)).fourierCoeff m)
            atTop (𝓝 (PeriodicDist.fourierCoeff n (lpToDist n (∞ : ℝ≥0∞) gα) m)) := by
          have hsum_t : Tendsto (fun N : ℕ =>
              ∑ γ ∈ Sα, if hγ : γ ∈ Sα then
                ((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℂ) *
                  torusFourierCoeff n
                    (fun t => (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞)
                        (fu γ (hγ_mem γ hγ).1))).onTorus t *
                      (lpLowSmooth (N : ℤ) (lpToDist n (∞ : ℝ≥0∞)
                        (fv (α - γ) (hγ_mem γ hγ).2))).onTorus t) m
              else 0) atTop (𝓝 (∑ γ ∈ Sα, if hγ : γ ∈ Sα then
                ((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℂ) *
                  torusFourierCoeff n
                    (fun t => fu γ (hγ_mem γ hγ).1 t * fv (α - γ) (hγ_mem γ hγ).2 t) m
              else 0)) :=
            tendsto_finsetSum Sα fun γ hγ => by
              simp only [hγ, ↓reduceDIte]
              exact (hprod_coeff (fu γ (hγ_mem γ hγ).1) (fv (α - γ) (hγ_mem γ hγ).2) m).const_mul _
          have hlim_gα : PeriodicDist.fourierCoeff n (lpToDist n (∞ : ℝ≥0∞) gα) m =
              ∑ γ ∈ Sα, if hγ : γ ∈ Sα then
                ((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℂ) *
                  torusFourierCoeff n
                    (fun t => fu γ (hγ_mem γ hγ).1 t * fv (α - γ) (hγ_mem γ hγ).2 t) m
              else 0 := by
            have hsum_apply : ∀ (S : Finset (MultiIndex n)) (h : MultiIndex n → TempSeq n),
                (∑ γ ∈ S, h γ) m = ∑ γ ∈ S, h γ m := fun S h => by
              classical
              induction S using Finset.induction with
              | empty => simp
              | @insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                exact congrArg (h a m + ·) ih
            simp only [gα, map_sum, hsum_apply]
            refine Finset.sum_congr rfl fun γ hγ => ?_
            simp only [hγ, ↓reduceDIte, map_smul, TempSeq.smul_apply, fourierCoeff_lpToDist]
            congr 1; unfold torusFourierCoeff
            exact integral_congr_ae ((hmul_memLp _ _).coeFn_toLp.mono fun t ht => by
              dsimp only; rw [ht])
          rw [hlim_gα]
          refine hsum_t.congr fun N => ?_
          rw [smoothPeriodic_multiDeriv_mul]
          have hfin : ∀ (S : Finset (MultiIndex n)) (h : MultiIndex n → SmoothPeriodic n),
              (∑ γ ∈ S, h γ).fourierCoeff m = ∑ γ ∈ S, (h γ).fourierCoeff m := fun S h => by
            classical
            induction S using Finset.induction with
            | empty =>
              change ∫ t : Torus n, UnitAddTorus.mFourier (-m) t • (0 : SmoothPeriodic n).onTorus t
                ∂(torusMeasure n) = 0
              have h0 : ∀ t : Torus n, (0 : SmoothPeriodic n).onTorus t = 0 := fun t => by
                obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
              simp_rw [h0, smul_zero, integral_zero]
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]
          rw [hfin]
          refine Finset.sum_congr rfl fun γ hγ => ?_
          have hγ' : γ ∈ Sα := hγ
          simp only [hγ', ↓reduceDIte, SmoothPeriodic.fourierCoeff_smul,
            (hfu γ (hγ_mem γ hγ).1).1, (hfv (α - γ) (hγ_mem γ hγ).2).1,
            lpLowSmooth_distDeriv]
          congr 1
        exact tendsto_nhds_unique ht_lhs ht_rhs
      rw [← hgα_eq, distLInfNorm_lpToDist]
      have hgα_le : eLpNorm (gα : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) ≤
          ∑ γ ∈ Sα, ENNReal.ofReal ((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℝ) *
            sobolevInfNorm k u.toDist * sobolevInfNorm k v.toDist := by
        have hsum_le : ∀ (S : Finset (MultiIndex n))
            (h : MultiIndex n → Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n)),
            eLpNorm ((∑ γ ∈ S, h γ : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n)) : Torus n → ℂ)
              (∞ : ℝ≥0∞) (torusMeasure n) ≤
              ∑ γ ∈ S, eLpNorm (h γ : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) := fun S h => by
          classical
          induction S using Finset.induction with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty,
              eLpNorm_congr_ae (Lp.coeFn_zero ℂ (∞ : ℝ≥0∞) (torusMeasure n)), eLpNorm_zero]
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha,
              eLpNorm_congr_ae (Lp.coeFn_add _ _)]
            exact (MeasureTheory.eLpNorm_add_le le_top).trans (add_le_add le_rfl ih)
        refine (hsum_le Sα _).trans (Finset.sum_le_sum fun γ hγ => ?_)
        simp only [hγ, ↓reduceDIte, eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul]
        rw [← ofReal_norm, Complex.norm_natCast, mul_assoc]
        refine mul_le_mul' le_rfl ?_
        rw [eLpNorm_congr_ae (hmul_memLp _ _).coeFn_toLp]
        exact (hmul_eLp _ _).trans (mul_le_mul' (hfu γ (hγ_mem γ hγ).1).2
          (hfv (α - γ) (hγ_mem γ hγ).2).2)
      refine hgα_le.trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
    calc ∑ α ∈ SmoothPeriodic.multiIndexBall n k,
            distLInfNorm (PeriodicDist.distDeriv α (continuousToDist n
              (metivierToContinuous n hr u * metivierToContinuous n hr v)))
        ≤ ∑ α ∈ SmoothPeriodic.multiIndexBall n k,
            ENNReal.ofReal (∑ γ ∈ Fintype.piFinset (fun i : Fin n => Finset.range (α i + 1)),
                ((∏ i : Fin n, (α i).choose (γ i) : ℕ) : ℝ)) *
              sobolevInfNorm k u.toDist * sobolevInfNorm k v.toDist :=
          Finset.sum_le_sum hα_bd
      _ = ENNReal.ofReal C_k * sobolevInfNorm k u.toDist * sobolevInfNorm k v.toDist := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
            (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C_k + 1) * sobolevInfNorm k u.toDist * sobolevInfNorm k v.toDist :=
          mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl) le_rfl
  · push Not at hnat
    set K_c : ℝ := ‖metivierToContinuous n hr‖
    set K_a : ℝ := metivierToBesovConst n r / (1 - (2 : ℝ) ^ (-r))
    have hden : 0 < 1 - (2 : ℝ) ^ (-r) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))
    have hK_a : 0 ≤ K_a := div_nonneg (metivierToBesovConst_pos n r).le hden.le
    set C_alg : ℝ :=
      max (lpUniformConst n * K_c ^ 2 * (2 : ℝ) ^ (3 * r))
        (lpUniformConst n * (lpUniformConst n + 1) * K_c * K_a * (2 : ℝ) ^ (3 * r)) + 1
    have hC_pos : 0 < C_alg := by
      have h1 : 0 ≤ lpUniformConst n * K_c ^ 2 * (2 : ℝ) ^ (3 * r) :=
        mul_nonneg (mul_nonneg (lpUniformConst_nonneg n) (sq_nonneg K_c))
          (Real.rpow_pos_of_pos two_pos _).le
      linarith [le_max_left (lpUniformConst n * K_c ^ 2 * (2 : ℝ) ^ (3 * r))
        (lpUniformConst n * (lpUniformConst n + 1) * K_c * K_a * (2 : ℝ) ^ (3 * r))]
    refine ⟨C_alg, hC_pos, fun u v => ?_⟩
    rw [metivierNorm_of_not_nat hnat, besovNorm, besovSeqNorm_top]
    set f := metivierToContinuous n hr u
    set g := metivierToContinuous n hr v
    refine iSup_le fun j => ?_
    by_cases hj : -1 ≤ j
    · by_cases hj3 : j < 3
      · rw [dyadicWeight_of_ge hj]
        have hblock := eLpNorm_lpBlock_distLInf_le j (continuousToDist n (f * g))
        rw [distLInfNorm_continuousToDist] at hblock
        have hfg : ‖f * g‖ ≤ K_c ^ 2 * ‖u‖ * ‖v‖ := by
          calc ‖f * g‖ ≤ ‖f‖ * ‖g‖ := norm_mul_le f g
            _ ≤ (K_c * ‖u‖) * (K_c * ‖v‖) :=
                mul_le_mul ((metivierToContinuous n hr).le_opNorm u)
                  ((metivierToContinuous n hr).le_opNorm v) (norm_nonneg _) (by positivity)
            _ = K_c ^ 2 * ‖u‖ * ‖v‖ := by ring
        have hpow_le : (2 : ℝ) ^ ((j : ℝ) * r) ≤ (2 : ℝ) ^ (3 * r) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 3)) hr.le)
        calc ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * r)) *
                eLpNorm (lpBlockFun j (continuousToDist n (f * g))) (∞ : ℝ≥0∞) (torusMeasure n)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * r)) *
                (ENNReal.ofReal (lpUniformConst n) * ENNReal.ofReal (K_c ^ 2 * ‖u‖ * ‖v‖)) :=
              mul_le_mul' le_rfl (hblock.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hfg)))
          _ = ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * r) * lpUniformConst n * K_c ^ 2) *
                metivierNorm r u.toDist * metivierNorm r v.toDist := by
              have hU0 : 0 ≤ lpUniformConst n := lpUniformConst_nonneg n
              have hP0 : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * r) := (Real.rpow_pos_of_pos two_pos _).le
              rw [← MetivierSpace.ofReal_norm_eq u, ← MetivierSpace.ofReal_norm_eq v,
                ← mul_assoc, ← ENNReal.ofReal_mul hP0,
                ← ENNReal.ofReal_mul (mul_nonneg hP0 hU0),
                ← ENNReal.ofReal_mul (by positivity [hP0, hU0]),
                ← ENNReal.ofReal_mul (by positivity [hP0, hU0])]
              congr 1; ring
          _ ≤ ENNReal.ofReal C_alg * metivierNorm r u.toDist * metivierNorm r v.toDist := by
              refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
              have h1 : (2 : ℝ) ^ ((j : ℝ) * r) * lpUniformConst n * K_c ^ 2 ≤
                  lpUniformConst n * K_c ^ 2 * (2 : ℝ) ^ (3 * r) := by
                have := mul_le_mul_of_nonneg_left hpow_le
                  (mul_nonneg (lpUniformConst_nonneg n) (sq_nonneg K_c))
                linarith
              dsimp only [C_alg]
              linarith [le_max_left (lpUniformConst n * K_c ^ 2 * (2 : ℝ) ^ (3 * r))
                (lpUniformConst n * (lpUniformConst n + 1) * K_c * K_a * (2 : ℝ) ^ (3 * r))]
      · have hj3' : 3 ≤ j := by omega
        set J : ℕ := (j - 3).toNat
        have hJ_cast : (J : ℤ) = j - 3 := by omega
        let fL := (lpLowSmooth (J : ℤ) u.toDist).onTorus
        let gL := (lpLowSmooth (J : ℤ) v.toDist).onTorus
        have hlow_zero : lpBlockSmooth j (continuousToDist n (fL * gL)) = 0 := by
          apply (smoothFourierEquiv n).injective; ext m
          rw [map_zero]
          change (lpBlockSmooth j (continuousToDist n (fL * gL))).fourierCoeff m = 0
          rw [fourierCoeff_lpBlockSmooth, fourierCoeff_continuousToDist]
          have hmul_eq : fL * gL =
              (lpLowSmooth (J : ℤ) u.toDist * lpLowSmooth (J : ℤ) v.toDist).onTorus := by
            ext t; simp [fL, gL, SmoothPeriodic.onTorus_mul]
          rw [hmul_eq]
          change (dyadicBump j (freqToEuc m) : ℂ) *
            (lpLowSmooth (J : ℤ) u.toDist * lpLowSmooth (J : ℤ) v.toDist).fourierCoeff m = 0
          by_cases hm : ‖freqToEuc m‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ j
          · rw [dyadicBump_eq_zero_of_norm_le (by omega) hm, Complex.ofReal_zero, zero_mul]
          · push Not at hm
            suffices h0 :
                (lpLowSmooth (J : ℤ) u.toDist * lpLowSmooth (J : ℤ) v.toDist).fourierCoeff m =
                  0 by
              rw [h0, mul_zero]
            change ((∑ p ∈ freqBox n (lpFreqBound (J : ℤ)),
                ((dyadicLowBump (J : ℤ) (freqToEuc p) : ℂ) *
                  PeriodicDist.fourierCoeff n u.toDist p) • SmoothPeriodic.fourierChar p) *
                lpLowSmooth (J : ℤ) v.toDist).fourierCoeff m = 0
            rw [fourierCoeff_mul_of_finset_sum]
            refine Finset.sum_eq_zero fun p _ => ?_
            rw [fourierCoeff_lpLowSmooth]
            by_cases hp : (4 / 3 : ℝ) * (2 : ℝ) ^ (J : ℤ) ≤ ‖freqToEuc p‖
            · rw [dyadicLowBump_eq_zero_of_norm_ge (by omega) hp]; simp
            · push Not at hp
              have hmp : (4 / 3 : ℝ) * (2 : ℝ) ^ (J : ℤ) ≤ ‖freqToEuc (m - p)‖ := by
                have htri : ‖freqToEuc m‖ ≤ ‖freqToEuc (m - p)‖ + ‖freqToEuc p‖ := by
                  have hsub : freqToEuc m = freqToEuc (m - p) + freqToEuc p := by
                    ext i; simp [freqToEuc, freqToReal]
                  conv_lhs => rw [hsub]
                  exact norm_add_le _ _
                have h2J : (2 : ℝ) ^ (J : ℤ) = (1 / 8 : ℝ) * (2 : ℝ) ^ j := by
                  rw [hJ_cast, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
                have hjpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
                linarith
              rw [dyadicLowBump_eq_zero_of_norm_ge (by omega) hmp]; simp
        have hsplit_fg : f * g = fL * gL + (fL * (g - gL) + (f - fL) * g) := by
          ext t; simp; ring
        have hblock_eq : lpBlockFun j (continuousToDist n (f * g)) =
            lpBlockFun j (continuousToDist n (fL * (g - gL) + (f - fL) * g)) := by
          unfold lpBlockFun
          rw [hsplit_fg, map_add, map_add, hlow_zero, zero_add]
        have hrem_norm : ‖fL * (g - gL) + (f - fL) * g‖ ≤
            (lpUniformConst n + 1) * K_c * K_a * (2 : ℝ) ^ (-(J : ℝ) * r) * ‖u‖ * ‖v‖ := by
          have hfL : ‖fL‖ ≤ lpUniformConst n * K_c * ‖u‖ :=
            (lpLowMetivierCLM n hr (J : ℤ)).le_opNorm u |>.trans
              (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (J : ℤ)) (norm_nonneg u))
          have hg_bd : ‖g‖ ≤ K_c * ‖v‖ := (metivierToContinuous n hr).le_opNorm v
          have hgd := norm_metivier_sub_lpLow_le hr J v
          have hfd := norm_metivier_sub_lpLow_le hr J u
          calc ‖fL * (g - gL) + (f - fL) * g‖
              ≤ ‖fL‖ * ‖g - gL‖ + ‖f - fL‖ * ‖g‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
            _ ≤ (lpUniformConst n * K_c * ‖u‖) * (K_a * (2 : ℝ) ^ (-(J : ℝ) * r) * ‖v‖) +
                  (K_a * (2 : ℝ) ^ (-(J : ℝ) * r) * ‖u‖) * (K_c * ‖v‖) := by
                have hU0 : 0 ≤ lpUniformConst n := lpUniformConst_nonneg n
                exact add_le_add (mul_le_mul hfL hgd (norm_nonneg _) (by positivity [hU0]))
                  (mul_le_mul hfd hg_bd (norm_nonneg _) (by positivity [hK_a]))
            _ = (lpUniformConst n + 1) * K_c * K_a * (2 : ℝ) ^ (-(J : ℝ) * r) * ‖u‖ * ‖v‖ := by
                ring
        have hpow_comb : (2 : ℝ) ^ ((j : ℝ) * r) * (2 : ℝ) ^ (-(J : ℝ) * r) =
            (2 : ℝ) ^ (3 * r) := by
          rw [← Real.rpow_add two_pos]; congr 1
          have hJreal : (J : ℝ) = (j : ℝ) - 3 := by exact_mod_cast hJ_cast
          rw [hJreal]; ring
        rw [dyadicWeight_of_ge hj, hblock_eq]
        have hb : eLpNorm (lpBlockFun j (continuousToDist n (fL * (g - gL) + (f - fL) * g)))
              (∞ : ℝ≥0∞) (torusMeasure n) ≤
            ENNReal.ofReal (lpUniformConst n) *
              ENNReal.ofReal ((lpUniformConst n + 1) * K_c * K_a *
                (2 : ℝ) ^ (-(J : ℝ) * r) * ‖u‖ * ‖v‖) := by
          refine (eLpNorm_lpBlock_distLInf_le j _).trans ?_
          rw [distLInfNorm_continuousToDist]
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hrem_norm)
        calc ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * r)) *
                eLpNorm (lpBlockFun j (continuousToDist n (fL * (g - gL) + (f - fL) * g)))
                  (∞ : ℝ≥0∞) (torusMeasure n)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * r)) *
                (ENNReal.ofReal (lpUniformConst n) *
                  ENNReal.ofReal ((lpUniformConst n + 1) * K_c * K_a *
                    (2 : ℝ) ^ (-(J : ℝ) * r) * ‖u‖ * ‖v‖)) := mul_le_mul' le_rfl hb
          _ = ENNReal.ofReal (lpUniformConst n * (lpUniformConst n + 1) * K_c * K_a *
                (2 : ℝ) ^ (3 * r)) * metivierNorm r u.toDist * metivierNorm r v.toDist := by
              have hU0 : 0 ≤ lpUniformConst n := lpUniformConst_nonneg n
              have hP0 : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * r) := (Real.rpow_pos_of_pos two_pos _).le
              have hQ0 : 0 ≤ (2 : ℝ) ^ (3 * r) := (Real.rpow_pos_of_pos two_pos _).le
              rw [← MetivierSpace.ofReal_norm_eq u, ← MetivierSpace.ofReal_norm_eq v,
                ← mul_assoc, ← ENNReal.ofReal_mul hP0,
                ← ENNReal.ofReal_mul (mul_nonneg hP0 hU0),
                ← ENNReal.ofReal_mul (by positivity [hU0, hK_a, hQ0]),
                ← ENNReal.ofReal_mul (by positivity [hU0, hK_a, hQ0])]
              congr 1
              calc (2 : ℝ) ^ ((j : ℝ) * r) * lpUniformConst n *
                    ((lpUniformConst n + 1) * K_c * K_a * (2 : ℝ) ^ (-(J : ℝ) * r) * ‖u‖ * ‖v‖)
                  = lpUniformConst n * (lpUniformConst n + 1) * K_c * K_a *
                      ((2 : ℝ) ^ ((j : ℝ) * r) * (2 : ℝ) ^ (-(J : ℝ) * r)) * ‖u‖ * ‖v‖ := by ring
                _ = _ := by rw [hpow_comb]
          _ ≤ ENNReal.ofReal C_alg * metivierNorm r u.toDist * metivierNorm r v.toDist := by
              refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
              dsimp only [C_alg]
              linarith [le_max_right (lpUniformConst n * K_c ^ 2 * (2 : ℝ) ^ (3 * r))
                (lpUniformConst n * (lpUniformConst n + 1) * K_c * K_a * (2 : ℝ) ^ (3 * r))]
    · rw [dyadicWeight_of_lt (not_le.mp hj), zero_mul]; exact zero_le

/-- Algebra constant for `metivierMul` on `MetivierSpace n r` (`r > 0`). -/
def metivierMulConst (n : ℕ) {r : ℝ} (hr : 0 < r) : ℝ :=
  Classical.choose (exists_metivierNorm_mul_bound n hr)

theorem metivierMulConst_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < metivierMulConst n hr :=
  (Classical.choose_spec (exists_metivierNorm_mul_bound n hr)).1

/-- Continuous bilinear multiplication
`MetivierSpace n r →L[ℂ] MetivierSpace n r →L[ℂ] MetivierSpace n r` for `r > 0`. -/
def metivierMul (n : ℕ) {r : ℝ} (hr : 0 < r) :
    MetivierSpace n r →L[ℂ] MetivierSpace n r →L[ℂ] MetivierSpace n r :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v =>
            ⟨continuousToDist n (metivierToContinuous n hr u * metivierToContinuous n hr v),
              ((Classical.choose_spec (exists_metivierNorm_mul_bound n hr)).2 u v).trans_lt
                (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem) v.mem)⟩
          map_add' := fun v₁ v₂ => MetivierSpace.ext
            (show continuousToDist n (metivierToContinuous n hr u *
                metivierToContinuous n hr (v₁ + v₂)) =
              continuousToDist n (metivierToContinuous n hr u * metivierToContinuous n hr v₁) +
                continuousToDist n (metivierToContinuous n hr u * metivierToContinuous n hr v₂) by
              simp [map_add, mul_add])
          map_smul' := fun c v => MetivierSpace.ext
            (show continuousToDist n (metivierToContinuous n hr u *
                metivierToContinuous n hr (c • v)) =
              c • continuousToDist n (metivierToContinuous n hr u * metivierToContinuous n hr v) by
              simp [map_smul]) }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => MetivierSpace.ext
        (show continuousToDist n (metivierToContinuous n hr (u₁ + u₂) *
            metivierToContinuous n hr v) =
          continuousToDist n (metivierToContinuous n hr u₁ * metivierToContinuous n hr v) +
            continuousToDist n (metivierToContinuous n hr u₂ * metivierToContinuous n hr v) by
          simp [map_add, add_mul])
      map_smul' := fun c u => LinearMap.ext fun v => MetivierSpace.ext
        (show continuousToDist n (metivierToContinuous n hr (c • u) *
            metivierToContinuous n hr v) =
          c • continuousToDist n (metivierToContinuous n hr u * metivierToContinuous n hr v) by
          simp [map_smul]) }
    (metivierMulConst n hr) fun u v => by
      change (metivierNorm r (continuousToDist n
          (metivierToContinuous n hr u * metivierToContinuous n hr v))).toReal ≤
        metivierMulConst n hr * ‖u‖ * ‖v‖
      have h : metivierNorm r (continuousToDist n
            (metivierToContinuous n hr u * metivierToContinuous n hr v)) ≤
          ENNReal.ofReal (metivierMulConst n hr) * metivierNorm r u.toDist *
            metivierNorm r v.toDist :=
        (Classical.choose_spec (exists_metivierNorm_mul_bound n hr)).2 u v
      rw [← MetivierSpace.ofReal_norm_eq u, ← MetivierSpace.ofReal_norm_eq v,
        ← ENNReal.ofReal_mul (metivierMulConst_pos n hr).le,
        ← ENNReal.ofReal_mul (mul_nonneg (metivierMulConst_pos n hr).le (norm_nonneg u))] at h
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      rwa [ENNReal.toReal_ofReal (by positivity [metivierMulConst_pos n hr])] at htr

theorem metivierToContinuous_metivierMul {n : ℕ} {r : ℝ} (hr : 0 < r)
    (u v : MetivierSpace n r) :
    metivierToContinuous n hr (metivierMul n hr u v) =
      metivierToContinuous n hr u * metivierToContinuous n hr v :=
  continuousToDist_injective n (continuousToDist_metivierToContinuous hr _)

/-- **Product-smoothing commutator estimate** for all `r > 0` and `J : ℕ`:
`‖(S_J u)(S_J v) - S_J(u v)‖_{L^∞} ≤ C_{n, r} * 2^{-J r} * ‖u‖ * ‖v‖`. -/
theorem norm_lpLowSmooth_mul_comm_le {n : ℕ} {r : ℝ} (hr : 0 < r) (J : ℕ)
    (u v : MetivierSpace n r) :
    ‖(lpLowSmooth (J : ℤ) u.toDist).onTorus * (lpLowSmooth (J : ℤ) v.toDist).onTorus -
        (lpLowSmooth (J : ℤ) (metivierMul n hr u v).toDist).onTorus‖ ≤
      ((lpUniformConst n + 1) * ‖metivierToContinuous n hr‖ + metivierMulConst n hr) *
        (metivierToBesovConst n r / (1 - (2 : ℝ) ^ (-r))) *
        (2 : ℝ) ^ (-(J : ℝ) * r) * ‖u‖ * ‖v‖ := by
  set f := metivierToContinuous n hr u
  set g := metivierToContinuous n hr v
  set fL := (lpLowSmooth (J : ℤ) u.toDist).onTorus
  set gL := (lpLowSmooth (J : ℤ) v.toDist).onTorus
  set fgL := (lpLowSmooth (J : ℤ) (metivierMul n hr u v).toDist).onTorus
  set K_a : ℝ := metivierToBesovConst n r / (1 - (2 : ℝ) ^ (-r))
  have hden : 0 < 1 - (2 : ℝ) ^ (-r) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))
  have hK_a : 0 ≤ K_a := div_nonneg (metivierToBesovConst_pos n r).le hden.le
  have hid : fL * gL - fgL = (fL - f) * gL + f * (gL - g) + (f * g - fgL) := by
    ext t; simp; ring
  have h1 : ‖fL - f‖ ≤ K_a * (2 : ℝ) ^ (-(J : ℝ) * r) * ‖u‖ := by
    rw [norm_sub_rev]; exact norm_metivier_sub_lpLow_le hr J u
  have h2 : ‖gL - g‖ ≤ K_a * (2 : ℝ) ^ (-(J : ℝ) * r) * ‖v‖ := by
    rw [norm_sub_rev]; exact norm_metivier_sub_lpLow_le hr J v
  have h3 : ‖f * g - fgL‖ ≤
      K_a * (2 : ℝ) ^ (-(J : ℝ) * r) * (metivierMulConst n hr * ‖u‖ * ‖v‖) := by
    rw [← metivierToContinuous_metivierMul hr u v]
    refine (norm_metivier_sub_lpLow_le hr J (metivierMul n hr u v)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact ((metivierMul n hr u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right
        (((metivierMul n hr).le_opNorm u).trans (mul_le_mul_of_nonneg_right
          (LinearMap.mkContinuous₂_norm_le _ (metivierMulConst_pos n hr).le _)
          (norm_nonneg u))) (norm_nonneg v))
  have hgL : ‖gL‖ ≤ lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖v‖ :=
    (lpLowMetivierCLM n hr (J : ℤ)).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (J : ℤ)) (norm_nonneg v))
  have hf_bd : ‖f‖ ≤ ‖metivierToContinuous n hr‖ * ‖u‖ := (metivierToContinuous n hr).le_opNorm u
  rw [hid]
  calc ‖(fL - f) * gL + f * (gL - g) + (f * g - fgL)‖
      ≤ ‖fL - f‖ * ‖gL‖ + ‖f‖ * ‖gL - g‖ + ‖f * g - fgL‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) le_rfl)
    _ ≤ (K_a * (2 : ℝ) ^ (-(J : ℝ) * r) * ‖u‖) *
            (lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖v‖) +
          (‖metivierToContinuous n hr‖ * ‖u‖) * (K_a * (2 : ℝ) ^ (-(J : ℝ) * r) * ‖v‖) +
          K_a * (2 : ℝ) ^ (-(J : ℝ) * r) * (metivierMulConst n hr * ‖u‖ * ‖v‖) :=
        add_le_add (add_le_add
          (mul_le_mul h1 hgL (norm_nonneg _) (by positivity))
          (mul_le_mul hf_bd h2 (norm_nonneg _) (by positivity))) h3
    _ = _ := by ring

end BotgeAnalysis3Lean.Paradifferential
