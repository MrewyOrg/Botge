/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.PeriodicLift

/-!
# Bony's Nonlinear Elliptic Regularity and Capstone Theorem 4.4

This module proves **Theorem 4.4 (2)** (`thm:book-elliptic-regularity`) of Analysis Book Three
and exports the capstone theorem
`BotgeAnalysis3Lean.Paradifferential.thm_paralinear_elliptic_regularity`:

1. **Linearized 2nd-order elliptic symbol & paralinearization (`linearizedSymbol2`,
   `paraOp_linearizedSymbol2_eq`, `isEllipticSymbol_linearizedSymbol2`, and
   `nonlinearPDE2_sub_paraOp_memBesov`):** exact reduction of `F(x, u, ∇u, D²u) = f` to
   `T_a u + g = f` with uniformly elliptic `a ∈ Γ^2_{r'}(𝕋ⁿ)` and `g ∈ B^{s - 2 + r'}_{p, q}(𝕋ⁿ)`.
2. **Bony's nonlinear elliptic bootstrap (`bony_elliptic_one_step`, `bony_elliptic_bootstrap`,
   `bony_elliptic_smooth`, and critical-threshold corollary `bony_elliptic_critical_threshold`):**
   * One-step gain `u ∈ B^{\min(t + 2, s + r)}_{p, q}(𝕋ⁿ)` for ALL `r > 0`, `s ≥ 2`, `1 ≤ p, q ≤ ∞`.
   * Iterated bootstrap `u ∈ B^{t + 2}_{p, q}(𝕋ⁿ)`.
   * Smoothness `f ∈ C^∞(𝕋ⁿ) ⇒ u ∈ C^∞(𝕋ⁿ)`.
   * Critical-threshold corollary `u ∈ B^s_{p, q}(𝕋ⁿ)` with `s > 2 + n / p`.
3. **Capstone export `thm_paralinear_elliptic_regularity`** bundling Parts (1) and (2).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 1. Second-order linearized elliptic symbol and paralinearization -/

/-- Order-1 linear symbol `(i ξ_j) • f ∈ Γ^1_r(𝕋ⁿ)` for `f ∈ MetivierSpace n r`. -/
def symLinearXi {n : ℕ} {r : ℝ} (j : Fin n) (f : MetivierSpace n r) :
    SymbolClass n 1 r where
  val ξ := (Complex.I * (ξ j : ℂ)) • f
  smooth := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] MetivierSpace n r :=
      (EuclideanSpace.proj j).smulRight (Complex.I • f)
    have hEq : (fun ξ : EuclideanSpace ℝ (Fin n) => (Complex.I * (ξ j : ℂ)) • f) = L := by
      funext ξ; apply MetivierSpace.ext
      change ((Complex.I * (ξ j : ℂ)) • f).toDist = (((ξ j : ℝ) : ℂ) • (Complex.I • f)).toDist
      rw [smul_smul, mul_comm]
    rw [hEq]; exact L.contDiff.contDiffOn
  deriv_bound := fun k => by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] MetivierSpace n r :=
      (EuclideanSpace.proj j).smulRight (Complex.I • f)
    have hEq : (fun ξ : EuclideanSpace ℝ (Fin n) => (Complex.I * (ξ j : ℂ)) • f) = L := by
      funext ξ; apply MetivierSpace.ext
      change ((Complex.I * (ξ j : ℂ)) • f).toDist = (((ξ j : ℝ) : ℂ) • (Complex.I • f)).toDist
      rw [smul_smul, mul_comm]
    rw [hEq]
    refine ⟨‖L‖, norm_nonneg L, fun ξ _ => ?_⟩
    cases k with
    | zero =>
      rw [Nat.cast_zero, zero_sub, norm_iteratedFDeriv_zero]
      have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
      have hle : ‖ξ‖ ≤ eucBracket ξ := by
        calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
          _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.rpow_neg hbr_pos.le, Real.rpow_one]
      calc (eucBracket ξ)⁻¹ * ‖L ξ‖ ≤ (eucBracket ξ)⁻¹ * (‖L‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left (L.le_opNorm ξ) (by positivity)
        _ = ‖L‖ * (‖ξ‖ / eucBracket ξ) := by ring
        _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hbr_pos).mpr hle) (norm_nonneg L)
        _ = ‖L‖ := mul_one _
    | succ k' =>
      cases k' with
      | zero =>
        rw [Nat.cast_one, sub_self, Real.rpow_zero, one_mul, norm_iteratedFDeriv_one,
          ContinuousLinearMap.fderiv]
      | succ k'' =>
        have hzero : iteratedFDeriv ℝ (k'' + 2) L ξ = 0 := by
          have hf : fderiv ℝ (L : EuclideanSpace ℝ (Fin n) → MetivierSpace n r) = fun _ => L :=
            funext fun _ => L.fderiv
          have h1 : ‖iteratedFDeriv ℝ (k'' + 2) L ξ‖ =
              ‖iteratedFDeriv ℝ (k'' + 1) (fderiv ℝ L) ξ‖ := (norm_iteratedFDeriv_fderiv).symm
          rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k''), Pi.zero_apply, norm_zero] at h1
          exact norm_eq_zero.mp h1
        rw [hzero, norm_zero, mul_zero]; exact norm_nonneg L

private theorem norm_iteratedFDeriv_smul_const_le {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {p : E → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) (f : M) (m : ℕ) (ξ : E) :
    ‖iteratedFDeriv ℝ m (fun y => p y • f) ξ‖ ≤ ‖iteratedFDeriv ℝ m p ξ‖ * ‖f‖ := by
  let S : ℝ →L[ℝ] M := ContinuousLinearMap.id ℝ ℝ |>.smulRight f
  have hS_eq : (fun y => p y • f) = S ∘ p := funext fun _ => rfl
  have hS_norm : ‖S‖ ≤ ‖f‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun t => by
    change ‖t • f‖ ≤ ‖f‖ * ‖t‖; rw [norm_smul, mul_comm]
  rw [hS_eq]
  have hle : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  exact ((S.norm_iteratedFDeriv_comp_left hp.contDiffAt (n := m) hle).trans
    (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _))).trans_eq (mul_comm _ _)

/-- Order-2 quadratic symbol `-(ξ_j ξ_k) • f ∈ Γ^2_r(𝕋ⁿ)` for `f ∈ MetivierSpace n r`. -/
def symQuadXi {n : ℕ} {r : ℝ} (j k : Fin n) (f : MetivierSpace n r) :
    SymbolClass n 2 r where
  val ξ := (-((ξ j * ξ k : ℝ) : ℂ)) • f
  smooth := by
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    let pk : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
    let p : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => -(pj ξ * pk ξ)
    have hp : ContDiff ℝ (⊤ : ℕ∞) p := (pj.contDiff.mul pk.contDiff).neg
    have hEq : (fun ξ : EuclideanSpace ℝ (Fin n) => (-((ξ j * ξ k : ℝ) : ℂ)) • f) =
        fun ξ => p ξ • f := by
      funext ξ; rw [← Complex.ofReal_neg]; exact Complex.coe_smul (p ξ) f
    rw [hEq]; exact hp.contDiffOn.smul contDiffOn_const
  deriv_bound := fun m => by
    let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    let pk : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
    let p : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => -(pj ξ * pk ξ)
    have hp_cd : ContDiff ℝ (⊤ : ℕ∞) p := (pj.contDiff.mul pk.contDiff).neg
    have hEq : (fun ξ : EuclideanSpace ℝ (Fin n) => (-((ξ j * ξ k : ℝ) : ℂ)) • f) =
        fun ξ => p ξ • f := by
      funext ξ; rw [← Complex.ofReal_neg]; exact Complex.coe_smul (p ξ) f
    rw [hEq]
    have hproj_norm : ∀ i : Fin n,
        ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ ≤ 1 :=
      fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
        rw [one_mul]; exact PiLp.norm_apply_le ξ i
    have hproj_d2 : ∀ (i : Fin n) (q : ℕ), 2 ≤ q → ∀ ξ : EuclideanSpace ℝ (Fin n),
        iteratedFDeriv ℝ q (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) → ℝ) ξ = 0 := by
      intro i q hq ξ
      obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
      let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
      have h1 : ‖iteratedFDeriv ℝ (q' + 2) (pi : EuclideanSpace ℝ (Fin n) → ℝ) ξ‖ =
          ‖iteratedFDeriv ℝ (q' + 1) (fderiv ℝ (pi : EuclideanSpace ℝ (Fin n) → ℝ)) ξ‖ :=
        (norm_iteratedFDeriv_fderiv).symm
      have hf : fderiv ℝ (pi : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ => pi :=
        funext fun _ => pi.fderiv
      rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero q'), Pi.zero_apply, norm_zero] at h1
      exact norm_eq_zero.mp h1
    have hp_bd : ∀ ξ : EuclideanSpace ℝ (Fin n),
        (eucBracket ξ) ^ ((m : ℝ) - 2) * ‖iteratedFDeriv ℝ m p ξ‖ ≤ 2 := fun ξ => by
      have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
      have hle : ‖ξ‖ ≤ eucBracket ξ := by
        calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
          _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hneg : ‖iteratedFDeriv ℝ m p ξ‖ =
          ‖iteratedFDeriv ℝ m (fun y : EuclideanSpace ℝ (Fin n) => pj y * pk y) ξ‖ := by
        change ‖iteratedFDeriv ℝ m (-fun y : EuclideanSpace ℝ (Fin n) => pj y * pk y) ξ‖ = _
        rw [iteratedFDeriv_neg_apply, norm_neg]
      rw [hneg]
      have hleib := norm_iteratedFDeriv_mul_le_leibniz pj.contDiff pk.contDiff ξ (k := m)
        (WithTop.coe_le_coe.mpr le_top)
      rcases m with _ | _ | _ | m3
      · rw [Nat.cast_zero, zero_sub, norm_iteratedFDeriv_zero, Real.rpow_neg hbr_pos.le,
          Real.rpow_two]
        have hmul : ‖pj ξ * pk ξ‖ ≤ ‖ξ‖ ^ 2 := by
          rw [norm_mul, sq]
          exact mul_le_mul (PiLp.norm_apply_le ξ j) (PiLp.norm_apply_le ξ k) (norm_nonneg _)
            (norm_nonneg _)
        calc ((eucBracket ξ) ^ 2)⁻¹ * ‖pj ξ * pk ξ‖
            ≤ ((eucBracket ξ) ^ 2)⁻¹ * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_left hmul (by positivity)
          _ ≤ ((eucBracket ξ) ^ 2)⁻¹ * (eucBracket ξ) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ξ) hle 2) (by positivity)
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hbr_pos.ne')
          _ ≤ 2 := by norm_num
      · change (eucBracket ξ) ^ (((1 : ℕ) : ℝ) - 2) *
          ‖iteratedFDeriv ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => pj y * pk y) ξ‖ ≤ 2
        rw [Nat.cast_one, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg hbr_pos.le,
          Real.rpow_one]
        have hleib1 : ‖iteratedFDeriv ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => pj y * pk y) ξ‖ ≤
            ∑ i ∈ Finset.range 2,
              ((1 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i pj ξ‖ *
                ‖iteratedFDeriv ℝ (1 - i) pk ξ‖ := hleib
        have hsum1 : ∑ i ∈ Finset.range 2,
            ((1 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i pj ξ‖ *
              ‖iteratedFDeriv ℝ (1 - i) pk ξ‖ ≤ 2 * ‖ξ‖ := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          have hsub : (1 : ℕ) - 1 = 0 := rfl
          rw [hsub]
          simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
            norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
          have h1 : ‖pj ξ‖ * ‖pk‖ ≤ ‖ξ‖ :=
            (mul_le_mul (PiLp.norm_apply_le ξ j) (hproj_norm k) (norm_nonneg _)
              (norm_nonneg _)).trans_eq (mul_one _)
          have h2 : ‖pj‖ * ‖pk ξ‖ ≤ ‖ξ‖ :=
            (mul_le_mul (hproj_norm j) (PiLp.norm_apply_le ξ k) (norm_nonneg _)
              zero_le_one).trans_eq (one_mul _)
          linarith
        calc (eucBracket ξ)⁻¹ * _ ≤ (eucBracket ξ)⁻¹ * (2 * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left (hleib1.trans hsum1) (by positivity)
          _ = 2 * (‖ξ‖ / eucBracket ξ) := by ring
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hbr_pos).mpr hle) zero_le_two
          _ = 2 := mul_one _
      · change (eucBracket ξ) ^ (((2 : ℕ) : ℝ) - 2) *
          ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => pj y * pk y) ξ‖ ≤ 2
        rw [Nat.cast_ofNat, sub_self, Real.rpow_zero, one_mul]
        have hleib2 : ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => pj y * pk y) ξ‖ ≤
            ∑ i ∈ Finset.range 3,
              ((2 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i pj ξ‖ *
                ‖iteratedFDeriv ℝ (2 - i) pk ξ‖ := hleib
        refine hleib2.trans ?_
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have hs1 : (2 : ℕ) - 1 = 1 := rfl
        have hs2 : (2 : ℕ) - 2 = 0 := rfl
        have hc1 : (2 : ℕ).choose 1 = 2 := rfl
        rw [hs1, hs2, hc1, Nat.sub_zero, hproj_d2 j 2 le_rfl ξ, hproj_d2 k 2 le_rfl ξ]
        simp only [norm_zero, mul_zero, zero_mul, add_zero, zero_add, Nat.cast_ofNat,
          norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
        have h1 : ‖pj‖ * ‖pk‖ ≤ 1 :=
          (mul_le_mul (hproj_norm j) (hproj_norm k) (norm_nonneg _) zero_le_one).trans_eq
            (mul_one 1)
        linarith
      · have hsum0 : ∑ i ∈ Finset.range (m3 + 3 + 1),
            (((m3 + 3 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i pj ξ‖ *
              ‖iteratedFDeriv ℝ (m3 + 3 - i) pk ξ‖) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            by_cases hi2 : 2 ≤ i
            · rw [hproj_d2 j i hi2 ξ, norm_zero, mul_zero, zero_mul]
            · rw [hproj_d2 k (m3 + 3 - i) (by omega) ξ, norm_zero, mul_zero]
        rw [hsum0] at hleib
        have h0 : ‖iteratedFDeriv ℝ (m3 + 3) (fun y : EuclideanSpace ℝ (Fin n) =>
            pj y * pk y) ξ‖ = 0 :=
          le_antisymm hleib (norm_nonneg _)
        rw [h0, mul_zero]; norm_num
    refine ⟨2 * ‖f‖, by positivity, fun ξ _ => ?_⟩
    have hsm_le := norm_iteratedFDeriv_smul_const_le hp_cd f m ξ
    calc (eucBracket ξ) ^ ((m : ℝ) - 2) * ‖iteratedFDeriv ℝ m (fun y => p y • f) ξ‖
        ≤ (eucBracket ξ) ^ ((m : ℝ) - 2) * (‖iteratedFDeriv ℝ m p ξ‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left hsm_le (Real.rpow_nonneg (eucBracket_pos ξ).le _)
      _ = ((eucBracket ξ) ^ ((m : ℝ) - 2) * ‖iteratedFDeriv ℝ m p ξ‖) * ‖f‖ := by ring
      _ ≤ 2 * ‖f‖ := mul_le_mul_of_nonneg_right (hp_bd ξ) (norm_nonneg f)

/-- Exact paraproduct reduction `paraOp hr (symOfSpatial f) u = paraproduct f.toDist u`. -/
theorem paraOp_symOfSpatial_eq_paraproduct {n : ℕ} {r : ℝ} (hr : 0 < r) (f : MetivierSpace n r)
    (u : PeriodicDist n) :
    paraOp hr (symOfSpatial f) u = paraproduct f.toDist u := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  change PeriodicDist.fourierCoeff n (paraOp hr (symOfSpatial f) u) ξm =
    PeriodicDist.fourierCoeff n (paraproduct f.toDist u) ξm
  rw [fourierCoeff_paraOp, fourierCoeff_paraproduct, ← paraproductCoeff_eq_tsum]
  set J : ℤ := max (paraFreqCutoff ξm) (paraproductMaxJ ξm : ℤ)
  have h1 : paraOpCoeff (symOfSpatial f) u ξm =
      ∑ j ∈ Finset.Icc (2 : ℤ) J, (paraBlockSmooth (symOfSpatial f) j u).fourierCoeff ξm :=
    paraOpCoeff_eq_sum_of_ge (symOfSpatial f) u ξm (le_max_left _ _)
  have h2 : paraproductCoeff f.toDist u ξm =
      ∑ j ∈ Finset.Icc (2 : ℤ) J, (paraproductTerm j f.toDist u).fourierCoeff ξm := by
    rw [paraproductCoeff_eq_tsum]
    refine tsum_eq_sum (s := Finset.Icc (2 : ℤ) J) fun j hj => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hj
    rcases hj with hlt | hgt
    · rw [paraproductTerm_eq_zero_of_le_one (by omega), smoothPeriodic_fourierCoeff_zero]
    · exact fourierCoeff_paraproductTerm_eq_zero_of_gt_maxJ
        (lt_of_le_of_lt (le_max_right _ _) hgt) f.toDist u
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [paraBlockSmooth_symOfSpatial f hj2 u]; rfl

private theorem paraOp_symLinearXi_eq {n : ℕ} {r : ℝ} (hr : 0 < r) (j : Fin n)
    (f : MetivierSpace n r) (u : PeriodicDist n) :
    paraOp hr (symLinearXi j f) u =
      paraproduct f.toDist (PeriodicDist.distDeriv (Pi.single j 1) u) := by
  rw [← paraOp_symOfSpatial_eq_paraproduct hr f]
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  change PeriodicDist.fourierCoeff n (paraOp hr (symLinearXi j f) u) ξm =
    PeriodicDist.fourierCoeff n (paraOp hr (symOfSpatial f) _) ξm
  rw [fourierCoeff_paraOp, fourierCoeff_paraOp]
  unfold paraOpCoeff
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  rw [fourierCoeff_paraBlockSmooth (symLinearXi j f) hℓ2,
    fourierCoeff_paraBlockSmooth (symOfSpatial f) hℓ2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PeriodicDist.fourierCoeff_distDeriv]
  have hsym : fourierDerivSymbol (Pi.single j 1) k =
      Complex.I * (((((2 * Real.pi) • freqToEuc k) j : ℝ) : ℂ)) := by
    unfold fourierDerivSymbol
    rw [Finset.prod_eq_single j]
    · simp [Pi.single_eq_same, freqToEuc, freqToReal]; ring
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hval : ((symLinearXi j f).val ((2 * Real.pi) • freqToEuc k)).toDist =
      (Complex.I * (((((2 * Real.pi) • freqToEuc k) j : ℝ) : ℂ))) • f.toDist := rfl
  have hval0 : ((symOfSpatial f).val ((2 * Real.pi) • freqToEuc k)).toDist = f.toDist := rfl
  rw [hval, hval0, map_smul, hsym]
  change _ * (_ * ((Complex.I * _) * PeriodicDist.fourierCoeff n f.toDist (ξm - k))) = _
  ring

private theorem paraOp_symQuadXi_eq {n : ℕ} {r : ℝ} (hr : 0 < r) (j k : Fin n)
    (f : MetivierSpace n r) (u : PeriodicDist n) :
    paraOp hr (symQuadXi j k f) u =
      paraproduct f.toDist (PeriodicDist.distDeriv (Pi.single j 1 + Pi.single k 1) u) := by
  rw [← paraOp_symOfSpatial_eq_paraproduct hr f]
  apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
  change PeriodicDist.fourierCoeff n (paraOp hr (symQuadXi j k f) u) ξm =
    PeriodicDist.fourierCoeff n (paraOp hr (symOfSpatial f) _) ξm
  rw [fourierCoeff_paraOp, fourierCoeff_paraOp]
  unfold paraOpCoeff
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  rw [fourierCoeff_paraBlockSmooth (symQuadXi j k f) hℓ2,
    fourierCoeff_paraBlockSmooth (symOfSpatial f) hℓ2]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PeriodicDist.fourierCoeff_distDeriv]
  have hsym : fourierDerivSymbol (Pi.single j 1 + Pi.single k 1) m =
      -(((((2 * Real.pi) • freqToEuc m) j * ((2 * Real.pi) • freqToEuc m) k : ℝ) : ℂ)) := by
    have hmul_sym : fourierDerivSymbol (Pi.single j 1 + Pi.single k 1) m =
        fourierDerivSymbol (Pi.single j 1) m * fourierDerivSymbol (Pi.single k 1) m := by
      unfold fourierDerivSymbol
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Pi.add_apply, pow_add]
    have hsingle : ∀ p : Fin n, fourierDerivSymbol (Pi.single p 1) m =
        Complex.I * (((((2 * Real.pi) • freqToEuc m) p : ℝ) : ℂ)) := fun p => by
      unfold fourierDerivSymbol
      rw [Finset.prod_eq_single p]
      · simp [Pi.single_eq_same, freqToEuc, freqToReal]; ring
      · intro i _ hip; simp [Pi.single_eq_of_ne hip]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hmul_sym, hsingle j, hsingle k, Complex.ofReal_mul]
    calc Complex.I * (((((2 * Real.pi) • freqToEuc m) j : ℝ) : ℂ)) *
          (Complex.I * (((((2 * Real.pi) • freqToEuc m) k : ℝ) : ℂ)))
        = Complex.I ^ 2 * (((((2 * Real.pi) • freqToEuc m) j : ℝ) : ℂ) *
            (((((2 * Real.pi) • freqToEuc m) k : ℝ) : ℂ))) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hval : ((symQuadXi j k f).val ((2 * Real.pi) • freqToEuc m)).toDist =
      (-(((((2 * Real.pi) • freqToEuc m) j * ((2 * Real.pi) • freqToEuc m) k : ℝ) : ℂ))) •
        f.toDist := rfl
  have hval0 : ((symOfSpatial f).val ((2 * Real.pi) • freqToEuc m)).toDist = f.toDist := rfl
  rw [hval, hval0, map_smul, hsym]
  change _ * (_ * ((-((_ : ℝ) : ℂ)) * PeriodicDist.fourierCoeff n f.toDist (ξm - m))) = _
  ring

/-- **Exact 2nd-order linearized symbol** `a ∈ Γ^2_r(𝕋ⁿ)` of `F(x, u, ∇u, D²u)` along a real
`u ∈ B^{2 + r}_{∞, ∞}(𝕋ⁿ)` (`r > 0`, `r ∉ ℕ`). -/
def linearizedSymbol2 {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
      packNonlinear2 F p.1 p.2))
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : PeriodicDist n} (hu_real : IsRealDist u) (hu_reg : MemBesov (2 + r) ∞ ∞ u) :
    SymbolClass n 2 r :=
  let Flift := periodicLift (packNonlinear2 F)
  let hFlift := contDiff_periodicLift hF
  let v := augJetLp hr hnot hu_real hu_reg
  let hv := augJetLp_memBesov_top hr hnot hu_real hu_reg
  let coeff : Fin (jetDim n) → MetivierSpace n r := fun ℓ =>
    metivierCompNotNat (contDiff_partialCoord (idxFiber ℓ) hFlift) hr hnot v hv
  let hessSum : SymbolClass n 2 r :=
    symFinsetSum Finset.univ fun p : Fin n × Fin n => symQuadXi p.1 p.2 (coeff (idxHess p.1 p.2))
  let gradSum : SymbolClass n 2 r :=
    symFinsetSum Finset.univ fun j : Fin n =>
      symWeakenOrder (by norm_num : (1 : ℝ) ≤ 2) (symLinearXi j (coeff (idxGrad j)))
  let valTerm : SymbolClass n 2 r :=
    symWeakenOrder (by norm_num : (0 : ℝ) ≤ 2) (symOfSpatial (coeff (idxVal n)))
  symAdd (symAdd hessSum gradSum) valTerm

/-- Exact operator equality `T_a u = ∑_{j,k} T_{∂_{p_{jk}} F} (∂_j ∂_k u) +
∑_j T_{∂_{q_j} F} (∂_j u) + T_{∂_z F} u`. -/
theorem paraOp_linearizedSymbol2_eq {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
      packNonlinear2 F p.1 p.2))
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : PeriodicDist n} (hu_real : IsRealDist u) (hu_reg : MemBesov (2 + r) ∞ ∞ u) :
    paraOp hr (linearizedSymbol2 F hF hr hnot hu_real hu_reg) u =
      ∑ ℓ : Fin (jetDim n),
        paraproduct
          (compDist (partialCoord (idxFiber ℓ) (periodicLift (packNonlinear2 F)))
            (contDiff_partialCoord (idxFiber ℓ) (contDiff_periodicLift hF)).continuous
            (augJetLp hr hnot hu_real hu_reg))
          (realLpToDist (augJetLp hr hnot hu_real hu_reg (idxFiber ℓ))) := by
  let Flift := periodicLift (packNonlinear2 F)
  let hFlift := contDiff_periodicLift hF
  let v := augJetLp hr hnot hu_real hu_reg
  let hv := augJetLp_memBesov_top hr hnot hu_real hu_reg
  let coeff : Fin (jetDim n) → MetivierSpace n r := fun ℓ =>
    metivierCompNotNat (contDiff_partialCoord (idxFiber ℓ) hFlift) hr hnot v hv
  have hsum_para : ∀ {ι : Type} [Fintype ι] (g : ι → SymbolClass n 2 r),
      paraOp hr (symFinsetSum Finset.univ g) u = ∑ i : ι, paraOp hr (g i) u := fun g => by
    have h := paraOp_eq_sum_of_val_toDist_eq hr (symFinsetSum Finset.univ g) Finset.univ
      (fun _ => 2) (fun _ => r) (fun _ _ => hr) g (fun ξ => symFinsetSum_val_toDist _ g ξ) u
    rw [h, Finset.sum_attach Finset.univ (fun i => paraOp hr (g i) u)]
  unfold linearizedSymbol2
  dsimp only
  rw [paraOp_add_eq, paraOp_add_eq, hsum_para (ι := Fin n × Fin n), hsum_para (ι := Fin n)]
  have hhess : ∑ p : Fin n × Fin n, paraOp hr (symQuadXi p.1 p.2 (coeff (idxHess p.1 p.2))) u =
      ∑ p : Fin n × Fin n,
        paraproduct (coeff (idxHess p.1 p.2)).toDist
          (realLpToDist (v (idxFiber (idxHess p.1 p.2)))) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [paraOp_symQuadXi_eq hr p.1 p.2, realLpToDist_augJet_idxHess]
  have hgrad : ∑ j : Fin n, paraOp hr (symWeakenOrder (by norm_num : (1 : ℝ) ≤ 2)
        (symLinearXi j (coeff (idxGrad j)))) u =
      ∑ j : Fin n,
        paraproduct (coeff (idxGrad j)).toDist (realLpToDist (v (idxFiber (idxGrad j)))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := paraOp_eq_of_val_toDist_eq hr hr
      (symWeakenOrder (by norm_num : (1 : ℝ) ≤ 2) (symLinearXi j (coeff (idxGrad j))))
      (symLinearXi j (coeff (idxGrad j))) (fun _ => rfl) u
    rw [h1, paraOp_symLinearXi_eq hr j, realLpToDist_augJet_idxGrad]
  have hval : paraOp hr (symWeakenOrder (by norm_num : (0 : ℝ) ≤ 2)
        (symOfSpatial (coeff (idxVal n)))) u =
      paraproduct (coeff (idxVal n)).toDist (realLpToDist (v (idxFiber (idxVal n)))) := by
    have h1 := paraOp_eq_of_val_toDist_eq hr hr
      (symWeakenOrder (by norm_num : (0 : ℝ) ≤ 2) (symOfSpatial (coeff (idxVal n))))
      (symOfSpatial (coeff (idxVal n))) (fun _ => rfl) u
    rw [h1, paraOp_symOfSpatial_eq_paraproduct hr, realLpToDist_augJet_idxVal]
  rw [hhess, hgrad, hval]
  -- Partition `Fin (jetDim n)` into `{idxVal n}`, `range idxGrad`, and `range idxHess`.
  let T : Fin (jetDim n) → PeriodicDist n := fun ℓ =>
    paraproduct (coeff ℓ).toDist (realLpToDist (v (idxFiber ℓ)))
  change (∑ p : Fin n × Fin n, T (idxHess p.1 p.2)) + (∑ j : Fin n, T (idxGrad j)) +
      T (idxVal n) = ∑ ℓ : Fin (jetDim n), T ℓ
  let S_val : Finset (Fin (jetDim n)) := {idxVal n}
  let S_grad : Finset (Fin (jetDim n)) := Finset.univ.image idxGrad
  let S_hess : Finset (Fin (jetDim n)) := Finset.univ.image (fun p : Fin n × Fin n =>
    idxHess p.1 p.2)
  have hdisj1 : Disjoint S_hess S_grad := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2
    simp only [S_hess, S_grad, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨⟨j, k⟩, rfl⟩; rcases h2 with ⟨i, hi⟩
    have hv := congrArg Fin.val hi; simp only [idxGrad, idxHess] at hv; omega
  have hdisj2 : Disjoint (S_hess ∪ S_grad) S_val := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2
    simp only [S_val, Finset.mem_singleton] at h2; subst h2
    simp only [Finset.mem_union, S_hess, S_grad, Finset.mem_image, Finset.mem_univ, true_and] at h1
    rcases h1 with ⟨⟨j, k⟩, hE⟩ | ⟨i, hE⟩
    · have hv := congrArg Fin.val hE; simp only [idxVal, idxHess] at hv; omega
    · have hv := congrArg Fin.val hE; simp only [idxVal, idxGrad] at hv; omega
  have huniv : (Finset.univ : Finset (Fin (jetDim n))) = (S_hess ∪ S_grad) ∪ S_val := by
    ext ℓ; simp only [Finset.mem_univ, true_iff, Finset.mem_union, S_hess, S_grad, S_val,
      Finset.mem_image, Finset.mem_singleton, true_and]
    by_cases h0 : ℓ.1 = 0
    · right; ext; simp [idxVal, h0]
    · by_cases h1 : ℓ.1 < 1 + n
      · left; right; exact ⟨⟨ℓ.1 - 1, by omega⟩, by ext; simp [idxGrad]; omega⟩
      · left; left
        have hn : 0 < n := by
          by_contra h0n; push Not at h0n
          have hn0 : n = 0 := by omega
          have hlt := ℓ.2; subst hn0; simp [jetDim] at hlt; omega
        set q := ℓ.1 - (1 + n)
        have hq : q < n * n := by have := ℓ.2; unfold jetDim at this; omega
        refine ⟨(⟨q / n, Nat.div_lt_of_lt_mul hq⟩, ⟨q % n, Nat.mod_lt q hn⟩), ?_⟩
        ext; simp only [idxHess]
        have hdiv := Nat.div_add_mod q n
        rw [mul_comm] at hdiv; omega
  have hinj_grad : Function.Injective (idxGrad (n := n)) := fun i₁ i₂ h => by
    ext; have hv := congrArg Fin.val h; simp only [idxGrad] at hv; omega
  have hinj_hess : Function.Injective (fun p : Fin n × Fin n => idxHess p.1 p.2) :=
    fun ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h => by
      have hv := congrArg Fin.val h; simp only [idxHess] at hv
      have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := j₁.2; omega)
      have hq : j₁.1 * n + k₁.1 = j₂.1 * n + k₂.1 := by omega
      have hj : j₁.1 = j₂.1 := by
        have h1 := congrArg (· / n) hq
        rw [mul_comm j₁.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt k₁.2, add_zero,
          mul_comm j₂.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt k₂.2, add_zero] at h1
        exact h1
      have hk : k₁.1 = k₂.1 := by
        have h1 := congrArg (· % n) hq
        rw [mul_comm j₁.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt k₁.2,
          mul_comm j₂.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt k₂.2] at h1
        exact h1
      exact Prod.ext (Fin.ext hj) (Fin.ext hk)
  rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
    Finset.sum_image (fun _ _ _ _ h => hinj_hess h),
    Finset.sum_image (fun _ _ _ _ h => hinj_grad h)]

/-- **Uniform ellipticity of `linearizedSymbol2`** whenever `F` is uniformly elliptic along `u`. -/
theorem isEllipticSymbol_linearizedSymbol2 {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
      packNonlinear2 F p.1 p.2))
    (hper : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin (jetDim n) → ℝ),
      packNonlinear2 F (fun i => x i + (m i : ℝ)) y = packNonlinear2 F x y)
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : PeriodicDist n} (hu_real : IsRealDist u) (hu_reg : MemBesov (2 + r) ∞ ∞ u)
    (hell : IsEllipticNonlinearPDE2 F hr hnot hu_real hu_reg) :
    ∃ c' R₀ : ℝ, IsEllipticSymbol hr (linearizedSymbol2 F hF hr hnot hu_real hu_reg) c' R₀ := by
  obtain ⟨c, hc_pos, hcell⟩ := hell
  let Flift := periodicLift (packNonlinear2 F)
  let hFlift := contDiff_periodicLift hF
  let v := augJetLp hr hnot hu_real hu_reg
  let hv := augJetLp_memBesov_top hr hnot hu_real hu_reg
  let coeff : Fin (jetDim n) → MetivierSpace n r := fun ℓ =>
    metivierCompNotNat (contDiff_partialCoord (idxFiber ℓ) hFlift) hr hnot v hv
  -- Continuous representative of each `coeff ℓ` at `torusMk x` is `partialCoord ℓ (F x) (jet x)`.
  have hcoeff_C : ∀ (ℓ : Fin (jetDim n)) (x : Fin n → ℝ),
      metivierToContinuous n hr (coeff ℓ) (torusMk x) =
        ((partialCoord ℓ (packNonlinear2 F x)
          (fun i => realC2JetCont hr hnot hu_real hu_reg i (torusMk x)) : ℝ) : ℂ) := fun ℓ x => by
    let g_cont : C(Torus n, ℂ) :=
      ⟨fun t => ((partialCoord (idxFiber ℓ) Flift (fun idx =>
          if h : idx.1 < 2 * n then
            if idx.1 % 2 = 0 then cosCont ⟨idx.1 / 2, by omega⟩ t
            else sinCont ⟨idx.1 / 2, by omega⟩ t
          else realC2JetCont hr hnot hu_real hu_reg ⟨idx.1 - 2 * n, by omega⟩ t) : ℝ) : ℂ),
        Complex.continuous_ofReal.comp ((contDiff_partialCoord (idxFiber ℓ) hFlift).continuous.comp
          (continuous_pi fun idx => by
            split_ifs with h1 h2
            · exact (cosCont _).continuous
            · exact (sinCont _).continuous
            · exact (realC2JetCont hr hnot hu_real hu_reg _).continuous))⟩
    have hEq : metivierToContinuous n hr (coeff ℓ) = g_cont := by
      apply continuousToDist_injective n
      rw [continuousToDist_metivierToContinuous hr (coeff ℓ)]
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (compDist _ _ v) m =
        PeriodicDist.fourierCoeff n (continuousToDist n g_cont) m
      rw [compDist, fourierCoeff_lpToDist, fourierCoeff_continuousToDist]
      have hae_all : ∀ᵐ t ∂(torusMeasure n),
          ∀ idx : Fin (2 * n + jetDim n), (v idx : Torus n → ℝ) t =
            if h : idx.1 < 2 * n then
              if idx.1 % 2 = 0 then cosCont ⟨idx.1 / 2, by omega⟩ t
              else sinCont ⟨idx.1 / 2, by omega⟩ t
            else realC2JetCont hr hnot hu_real hu_reg ⟨idx.1 - 2 * n, by omega⟩ t := by
        rw [ae_all_iff]; intro idx; unfold v augJetLp
        split_ifs <;> exact MemLp.coeFn_toLp _
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_compFun
        (contDiff_partialCoord (idxFiber ℓ) hFlift).continuous v), hae_all] with t h1 h2
      dsimp only [compLp]; rw [h1]; dsimp only [compFun, g_cont]
      congr 1; congr 1; congr 1; ext idx; exact h2 idx
    rw [hEq]
    change ((partialCoord (idxFiber ℓ) Flift _ : ℝ) : ℂ) = _
    congr 1
    have hvec : (fun idx : Fin (2 * n + jetDim n) =>
        if h : idx.1 < 2 * n then
          if idx.1 % 2 = 0 then cosCont ⟨idx.1 / 2, by omega⟩ (torusMk x)
          else sinCont ⟨idx.1 / 2, by omega⟩ (torusMk x)
        else realC2JetCont hr hnot hu_real hu_reg ⟨idx.1 - 2 * n, by omega⟩ (torusMk x)) =
        liftArg x (fun i => realC2JetCont hr hnot hu_real hu_reg i (torusMk x)) := by
      ext idx; unfold liftArg
      split_ifs with h1 h2
      · exact cosCont_torusMk _ x
      · exact sinCont_torusMk _ x
      · rfl
    rw [hvec]
    exact partialCoord_periodicLift_eq hF hper x _ ℓ
  set M0 : ℝ := ‖metivierToContinuous n hr (coeff (idxVal n))‖
  set R₀ : ℝ := max 1 (Real.sqrt (2 * M0 / c) + 1)
  refine ⟨c / 2, R₀, half_pos hc_pos, le_max_left 1 _, fun ξ hξ t => ?_⟩
  obtain ⟨x, rfl⟩ := torusMk_surjective n t
  -- Compute the real part of `a(torusMk x, ξ)`: the first-order terms are purely imaginary!
  have hval_eval : metivierToContinuous n hr
      ((linearizedSymbol2 F hF hr hnot hu_real hu_reg).val ξ) (torusMk x) =
      (- ∑ j : Fin n, ∑ k : Fin n,
          ((ξ j * ξ k : ℝ) : ℂ) * metivierToContinuous n hr (coeff (idxHess j k)) (torusMk x)) +
      (∑ j : Fin n, (Complex.I * (ξ j : ℂ)) *
          metivierToContinuous n hr (coeff (idxGrad j)) (torusMk x)) +
      metivierToContinuous n hr (coeff (idxVal n)) (torusMk x) := by
    unfold linearizedSymbol2
    dsimp only
    change metivierToContinuous n hr
      ((∑ p : Fin n × Fin n, (-((ξ p.1 * ξ p.2 : ℝ) : ℂ)) • coeff (idxHess p.1 p.2)) +
        (∑ j : Fin n, (Complex.I * (ξ j : ℂ)) • coeff (idxGrad j)) +
        coeff (idxVal n)) (torusMk x) = _
    simp only [map_add, map_sum, map_smul, ContinuousMap.add_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, neg_mul, Fintype.sum_prod_type]
    simp only [Finset.sum_neg_distrib]
  have hre : (metivierToContinuous n hr
      ((linearizedSymbol2 F hF hr hnot hu_real hu_reg).val ξ) (torusMk x)).re =
      -(∑ j : Fin n, ∑ k : Fin n,
        partialCoord (idxHess j k) (packNonlinear2 F x)
          (fun i => realC2JetCont hr hnot hu_real hu_reg i (torusMk x)) * ξ j * ξ k) +
      (metivierToContinuous n hr (coeff (idxVal n)) (torusMk x)).re := by
    rw [hval_eval]
    simp only [Complex.add_re, Complex.neg_re, Complex.re_sum, hcoeff_C]
    have hgrad_re : ∀ j : Fin n,
        (Complex.I * (ξ j : ℂ) * ((partialCoord (idxGrad j) (packNonlinear2 F x)
          (fun i => realC2JetCont hr hnot hu_real hu_reg i (torusMk x)) : ℝ) : ℂ)).re = 0 := by
      intro j
      rw [mul_assoc, ← Complex.ofReal_mul, Complex.mul_re]
      simp
    simp_rw [hgrad_re, Finset.sum_const_zero, add_zero]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have hM0_bd : |(metivierToContinuous n hr (coeff (idxVal n)) (torusMk x)).re| ≤ M0 :=
    (Complex.abs_re_le_norm _).trans (ContinuousMap.norm_coe_le_norm _ _)
  have hre_neg : c * ‖ξ‖ ^ 2 - M0 ≤
      -(metivierToContinuous n hr
        ((linearizedSymbol2 F hF hr hnot hu_real hu_reg).val ξ) (torusMk x)).re := by
    rw [hre]
    have h1 := hcell x ξ
    have h2 : (metivierToContinuous n hr (coeff (idxVal n)) (torusMk x)).re ≤ M0 :=
      (le_abs_self _).trans hM0_bd
    linarith
  have hξ_ge : Real.sqrt (2 * M0 / c) + 1 ≤ ‖ξ‖ := (le_max_right 1 _).trans hξ
  have hsq_ge : 2 * M0 / c ≤ ‖ξ‖ ^ 2 := by
    have h1 : Real.sqrt (2 * M0 / c) ≤ ‖ξ‖ := by linarith
    calc 2 * M0 / c = (Real.sqrt (2 * M0 / c)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hM0_half : M0 ≤ (c / 2) * ‖ξ‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq_ge hc_pos.le
    have hcancel : c * (2 * M0 / c) = 2 * M0 := by field_simp [hc_pos.ne']
    linarith
  have hlow : (c / 2) * ‖ξ‖ ^ 2 ≤
      |(metivierToContinuous n hr
        ((linearizedSymbol2 F hF hr hnot hu_real hu_reg).val ξ) (torusMk x)).re| := by
    have h1 : (c / 2) * ‖ξ‖ ^ 2 ≤
        -(metivierToContinuous n hr
          ((linearizedSymbol2 F hF hr hnot hu_real hu_reg).val ξ) (torusMk x)).re := by linarith
    exact h1.trans (neg_le_abs _)
  rw [Real.rpow_two]
  exact hlow.trans (Complex.abs_re_le_norm _)

/-- **Paralinearization of `F(x, u, ∇u, D²u)`:** for `s > 2`, `r > 0` (`r ∉ ℕ`),
`u ∈ B^s_{p, q}(𝕋ⁿ) ∩ B^{2 + r}_{∞, ∞}(𝕋ⁿ)` real,
`F(x, u, ∇u, D²u) - T_a u ∈ B^{s - 2 + r}_{p, q}(𝕋ⁿ)`. -/
theorem nonlinearPDE2_sub_paraOp_memBesov {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
      packNonlinear2 F p.1 p.2))
    {s r : ℝ} (hs : 2 < s) (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u : PeriodicDist n} (hu_real : IsRealDist u)
    (hu_s : MemBesov s p q u) (hu_reg : MemBesov (2 + r) ∞ ∞ u) :
    MemBesov (s - 2 + r) p q
      (nonlinearPDE2 F hF hr hnot hu_real hu_reg -
        paraOp hr (linearizedSymbol2 F hF hr hnot hu_real hu_reg) u) := by
  have _ : Fact (1 ≤ p) := ⟨hp⟩
  have _ : Fact (1 ≤ q) := ⟨hq⟩
  let Flift := periodicLift (packNonlinear2 F)
  have hFlift := contDiff_periodicLift hF
  let F0 : (Fin (2 * n + jetDim n) → ℝ) → ℝ := fun z => Flift z - Flift 0
  have hF0 : ContDiff ℝ (⊤ : ℕ∞) F0 := hFlift.sub contDiff_const
  have hF0_zero : F0 0 = 0 := sub_self _
  let v := augJetLp hr hnot hu_real hu_reg
  have hv_top := augJetLp_memBesov_top hr hnot hu_real hu_reg
  have hv_s : ∀ idx : Fin (2 * n + jetDim n), MemBesov (s - 2) p q (realLpToDist (v idx)) := by
    intro idx
    by_cases h1 : idx.1 < 2 * n
    · by_cases h2 : idx.1 % 2 = 0
      · have hidx : v idx = continuousRealToLp (cosCont ⟨idx.1 / 2, by omega⟩) := by
          unfold v augJetLp; simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        rw [hidx, realLpToDist_continuousRealToLp]
        have hsm : ∀ i : Fin n, continuousToDist n ⟨fun t => (cosCont i t : ℂ),
            Complex.continuous_ofReal.comp (cosCont i).continuous⟩ =
            smoothToDist n (smoothCos i) := fun i => by
          apply (PeriodicDist.distFourierEquiv n).injective; ext m
          change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
            PeriodicDist.fourierCoeff n (smoothToDist n _) m
          rw [fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
          unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          obtain ⟨x, rfl⟩ := torusMk_surjective n t
          refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
          change ((cosCont i (torusMk x) : ℝ) : ℂ) = (smoothCos i).onTorus (torusMk x)
          rw [cosCont_torusMk, SmoothPeriodic.onTorus_torusMk]; rfl
        rw [hsm]; exact memBesov_smoothToDist _ (s - 2) hp hq
      · have hidx : v idx = continuousRealToLp (sinCont ⟨idx.1 / 2, by omega⟩) := by
          unfold v augJetLp; simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        rw [hidx, realLpToDist_continuousRealToLp]
        have hsm : ∀ i : Fin n, continuousToDist n ⟨fun t => (sinCont i t : ℂ),
            Complex.continuous_ofReal.comp (sinCont i).continuous⟩ =
            smoothToDist n (smoothSin i) := fun i => by
          apply (PeriodicDist.distFourierEquiv n).injective; ext m
          change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
            PeriodicDist.fourierCoeff n (smoothToDist n _) m
          rw [fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
          unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          obtain ⟨x, rfl⟩ := torusMk_surjective n t
          refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
          change ((sinCont i (torusMk x) : ℝ) : ℂ) = (smoothSin i).onTorus (torusMk x)
          rw [sinCont_torusMk, SmoothPeriodic.onTorus_torusMk]; rfl
        rw [hsm]; exact memBesov_smoothToDist _ (s - 2) hp hq
    · let ℓ : Fin (jetDim n) := ⟨idx.1 - 2 * n, by omega⟩
      have hidx : idx = idxFiber ℓ := Fin.ext (by dsimp only [idxFiber, ℓ]; omega)
      rw [hidx]
      by_cases h0 : ℓ.1 = 0
      · have hℓ : ℓ = idxVal n := Fin.ext h0
        rw [hℓ, show v (idxFiber (idxVal n)) = augJetLp hr hnot hu_real hu_reg (idxFiber (idxVal n))
          from rfl, realLpToDist_augJet_idxVal]
        exact (besovNorm_lt_s (by linarith : s - 2 < s) p hq hq u).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hu_s)
      · by_cases hlt : ℓ.1 < 1 + n
        · let j : Fin n := ⟨ℓ.1 - 1, by omega⟩
          have hℓ : ℓ = idxGrad j := Fin.ext (by dsimp only [idxGrad, j]; omega)
          rw [hℓ, show v (idxFiber (idxGrad j)) =
              augJetLp hr hnot hu_real hu_reg (idxFiber (idxGrad j)) from rfl,
            realLpToDist_augJet_idxGrad]
          exact (besovNorm_lt_s (by linarith : s - 2 < s - 1) p hq hq _).trans_lt
            (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top)
              (memBesov_distDeriv_one hp hq hu_s j))
        · have hn : 0 < n := by
            by_contra h0n; push Not at h0n
            have hn0 : n = 0 := by omega
            have hlt2 := ℓ.2; subst hn0; simp [jetDim] at hlt2; omega
          have hq_lt : ℓ.1 - (1 + n) < n * n := by have hlt2 := ℓ.2; unfold jetDim at hlt2; omega
          let j : Fin n := ⟨(ℓ.1 - (1 + n)) / n, Nat.div_lt_of_lt_mul hq_lt⟩
          let k : Fin n := ⟨(ℓ.1 - (1 + n)) % n, Nat.mod_lt _ hn⟩
          have hℓ : ℓ = idxHess j k := by
            apply Fin.ext; dsimp only [idxHess, j, k]
            have hdm := Nat.div_add_mod (ℓ.1 - (1 + n)) n
            rw [mul_comm] at hdm; omega
          rw [hℓ, show v (idxFiber (idxHess j k)) =
              augJetLp hr hnot hu_real hu_reg (idxFiber (idxHess j k)) from rfl,
            realLpToDist_augJet_idxHess]
          exact memBesov_distDeriv_two hp hq hu_s j k
  -- Apply Theorem 4.2 (`paralinearization_error_le`) to `F0` on `v`.
  obtain ⟨C, _, _, hC⟩ := paralinearization_error_le (n := n) hF0 hF0_zero
    (by linarith : 0 < s - 2) hr
  have herr_mem : MemBesov (s - 2 + r) p q (paralinearizationError F0 hF0 v) :=
    (hC v hv_top).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr fun idx _ => hv_s idx))
  -- Identify `∂_idx F0 = ∂_idx Flift`.
  have hpart_eq : ∀ idx : Fin (2 * n + jetDim n), partialCoord idx F0 = partialCoord idx Flift :=
    fun idx => funext fun z => by
      unfold partialCoord F0
      have hfd : fderiv ℝ (fun w => Flift w - Flift 0) z = fderiv ℝ Flift z := by
        simpa using (hFlift.differentiable (by simp)).differentiableAt.hasFDerivAt.sub_const
          (Flift 0) |>.fderiv
      rw [hfd]
  -- Constant shift `Flift 0` is smooth.
  have h1_smooth : (metivierOne n r).toDist =
      smoothToDist n ⟨fun _ => 1, contDiff_const, fun _ _ => rfl⟩ := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (metivierOne n r).toDist m =
      PeriodicDist.fourierCoeff n (smoothToDist n _) m
    rw [← continuousToDist_metivierToContinuous hr, metivierToContinuous_metivierOne hr,
      fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
    unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    obtain ⟨x, rfl⟩ := torusMk_surjective n t
    refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
    rw [SmoothPeriodic.onTorus_torusMk]; rfl
  have hconst_mem : MemBesov (s - 2 + r) p q ((Flift 0 : ℂ) • (metivierOne n r).toDist) := by
    unfold MemBesov
    rw [besovNorm_smul (hq := hq), h1_smooth]
    exact ENNReal.mul_lt_top eNorm_lt_top (memBesov_smoothToDist _ _ hp hq)
  -- Dummy `cos/sin` paraproduct terms (`idx < 2n`) lie in `B^{s - 2 + r}_{p, q}` by Theorem 4.1.
  have hcos_eq : ∀ i : Fin n, continuousToDist n ⟨fun t => (cosCont i t : ℂ),
      Complex.continuous_ofReal.comp (cosCont i).continuous⟩ = smoothToDist n (smoothCos i) :=
    fun i => by
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
        PeriodicDist.fourierCoeff n (smoothToDist n _) m
      rw [fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
      unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
      change ((cosCont i (torusMk x) : ℝ) : ℂ) = (smoothCos i).onTorus (torusMk x)
      rw [cosCont_torusMk, SmoothPeriodic.onTorus_torusMk]; rfl
  have hsin_eq : ∀ i : Fin n, continuousToDist n ⟨fun t => (sinCont i t : ℂ),
      Complex.continuous_ofReal.comp (sinCont i).continuous⟩ = smoothToDist n (smoothSin i) :=
    fun i => by
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
        PeriodicDist.fourierCoeff n (smoothToDist n _) m
      rw [fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
      unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
      change ((sinCont i (torusMk x) : ℝ) : ℂ) = (smoothSin i).onTorus (torusMk x)
      rw [sinCont_torusMk, SmoothPeriodic.onTorus_torusMk]; rfl
  let dummySum : PeriodicDist n :=
    ∑ i : Fin (2 * n),
      paraproduct
        (compDist (partialCoord ⟨i.1, by omega⟩ Flift)
          (contDiff_partialCoord ⟨i.1, by omega⟩ hFlift).continuous v)
        (realLpToDist (v ⟨i.1, by omega⟩))
  have hdummy_mem : MemBesov (s - 2 + r) p q dummySum := by
    have hsum_mem : ∀ (S : Finset (Fin (2 * n))) (g : Fin (2 * n) → PeriodicDist n),
        (∀ i ∈ S, MemBesov (s - 2 + r) p q (g i)) → MemBesov (s - 2 + r) p q (∑ i ∈ S, g i) := by
      intro S g hg; classical
      induction S using Finset.induction with
      | empty => simp [MemBesov, besovNorm_zero]
      | @insert x s' hx ih =>
        rw [Finset.sum_insert hx]
        exact (besovNorm_add_le _ hp hq _ _).trans_lt (ENNReal.add_lt_top.mpr
          ⟨hg x (Finset.mem_insert_self x s'), ih fun y hy => hg y (Finset.mem_insert_of_mem hy)⟩)
    refine hsum_mem Finset.univ _ fun i _ => ?_
    have hp_rel : p⁻¹ = (∞ : ℝ≥0∞)⁻¹ + p⁻¹ := by simp
    have hpara := besovNorm_paraproduct_lp_le (s - 2 + r) (p := p) (p₁ := ∞) (p₂ := p) (q := q)
      hp hq hp_rel
      (compLp (partialCoord ⟨i.1, by omega⟩ Flift)
        (contDiff_partialCoord ⟨i.1, by omega⟩ hFlift).continuous v)
      (realLpToDist (v ⟨i.1, by omega⟩))
    have hv_smooth : MemBesov (s - 2 + r) p q (realLpToDist (v ⟨i.1, by omega⟩)) := by
      by_cases h2 : i.1 % 2 = 0
      · have hidx : v ⟨i.1, by omega⟩ = continuousRealToLp (cosCont ⟨i.1 / 2, by omega⟩) := by
          unfold v augJetLp; simp only [i.2, h2, ↓reduceDIte, ↓reduceIte]
        rw [hidx, realLpToDist_continuousRealToLp, hcos_eq]
        exact memBesov_smoothToDist _ _ hp hq
      · have hidx : v ⟨i.1, by omega⟩ = continuousRealToLp (sinCont ⟨i.1 / 2, by omega⟩) := by
          unfold v augJetLp; simp only [i.2, h2, ↓reduceDIte, ↓reduceIte]
        rw [hidx, realLpToDist_continuousRealToLp, hsin_eq]
        exact memBesov_smoothToDist _ _ hp hq
    have hband_lt : besovBandedConst 2 (s - 2 + r) < ∞ := by
      unfold besovBandedConst; exact ENNReal.ofReal_lt_top
    exact hpara.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hband_lt) (Lp.eLpNorm_lt_top _)) hv_smooth)
  -- Exact decomposition `F(u) - T_a u = paralinearizationError F0 v + Flift 0 + dummySum`.
  have hdecomp : nonlinearPDE2 F hF hr hnot hu_real hu_reg -
      paraOp hr (linearizedSymbol2 F hF hr hnot hu_real hu_reg) u =
      paralinearizationError F0 hF0 v + ((Flift 0 : ℂ) • (metivierOne n r).toDist) + dummySum := by
    rw [paraOp_linearizedSymbol2_eq]
    unfold nonlinearPDE2 paralinearizationError
    have hcomp_split : compDist Flift hFlift.continuous v =
        compDist F0 hF0.continuous v + (Flift 0 : ℂ) • (metivierOne n r).toDist := by
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (compDist Flift hFlift.continuous v) m =
        PeriodicDist.fourierCoeff n (compDist F0 hF0.continuous v) m +
          (Flift 0 : ℂ) * PeriodicDist.fourierCoeff n (metivierOne n r).toDist m
      rw [compDist, compDist, fourierCoeff_lpToDist, fourierCoeff_lpToDist]
      have h1_fc : PeriodicDist.fourierCoeff n (metivierOne n r).toDist m =
          torusFourierCoeff n (1 : C(Torus n, ℂ)) m := by
        rw [← fourierCoeff_continuousToDist, ← metivierToContinuous_metivierOne hr,
          continuousToDist_metivierToContinuous hr]
      rw [h1_fc]; unfold torusFourierCoeff
      have hi1 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t •
          (compLp F0 hF0.continuous v : Torus n → ℂ) t) (torusMeasure n) :=
        ((Lp.memLp _).integrable le_top).bdd_mul (c := 1)
          (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
          (Eventually.of_forall fun t => le_of_eq (by
            simp [UnitAddTorus.mFourier, fourier_apply]))
      have hi2 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t •
          ((Flift 0 : ℂ) * (1 : C(Torus n, ℂ)) t)) (torusMeasure n) :=
        Continuous.integrable_of_hasCompactSupport
          (f := fun t : Torus n => UnitAddTorus.mFourier (-m) t •
            ((Flift 0 : ℂ) * (1 : C(Torus n, ℂ)) t))
          ((UnitAddTorus.mFourier (-m)).continuous.smul
            (continuous_const.mul (1 : C(Torus n, ℂ)).continuous))
          (HasCompactSupport.of_compactSpace _)
      have hsm : (Flift 0 : ℂ) * ∫ t : Torus n, UnitAddTorus.mFourier (-m) t •
            (1 : C(Torus n, ℂ)) t =
          ∫ t : Torus n,
            UnitAddTorus.mFourier (-m) t • ((Flift 0 : ℂ) * (1 : C(Torus n, ℂ)) t) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => by simp [smul_eq_mul]; ring)
      rw [hsm, ← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_compFun hFlift.continuous v),
        MemLp.coeFn_toLp (memLp_compFun hF0.continuous v)] with t h1 h2
      dsimp only [compLp]; rw [h1, h2]; dsimp only [compFun, F0]
      simp only [ContinuousMap.one_apply, mul_one, smul_eq_mul, Complex.ofReal_sub]; ring
    have hsum_split : ∑ idx : Fin (2 * n + jetDim n),
          paraproduct (compDist (partialCoord idx F0) (contDiff_partialCoord idx hF0).continuous v)
            (realLpToDist (v idx)) =
        dummySum + ∑ ℓ : Fin (jetDim n),
          paraproduct (compDist (partialCoord (idxFiber ℓ) Flift)
            (contDiff_partialCoord (idxFiber ℓ) hFlift).continuous v)
            (realLpToDist (v (idxFiber ℓ))) := by
      have hcongr : ∀ idx : Fin (2 * n + jetDim n),
          compDist (partialCoord idx F0) (contDiff_partialCoord idx hF0).continuous v =
            compDist (partialCoord idx Flift) (contDiff_partialCoord idx hFlift).continuous v :=
        fun idx => by
          have h := hpart_eq idx
          apply (PeriodicDist.distFourierEquiv n).injective; ext m
          change PeriodicDist.fourierCoeff n (compDist _ _ v) m =
            PeriodicDist.fourierCoeff n (compDist _ _ v) m
          rw [compDist, compDist, fourierCoeff_lpToDist, fourierCoeff_lpToDist]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_compFun (contDiff_partialCoord idx hF0).continuous
            v), MemLp.coeFn_toLp (memLp_compFun (contDiff_partialCoord idx hFlift).continuous v)]
            with t h1 h2
          dsimp only [compLp]; rw [h1, h2]; dsimp only [compFun]; rw [h]
      simp_rw [hcongr]
      rw [Fin.sum_univ_add]
      rfl
    rw [hcomp_split, hsum_split]; abel
  rw [hdecomp]
  exact (besovNorm_add_le _ hp hq _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨(besovNorm_add_le _ hp hq _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨herr_mem, hconst_mem⟩),
      hdummy_mem⟩)

/-! ### 4. Bony's Nonlinear Elliptic Bootstrap (Theorem 4.4 (2)) -/

/-- One-step elliptic regularity gain for non-integer `r > 0` (`s ≥ 2`). -/
private theorem bony_elliptic_one_step_not_nat {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
      packNonlinear2 F p.1 p.2))
    (hper : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin (jetDim n) → ℝ),
      packNonlinear2 F (fun i => x i + (m i : ℝ)) y = packNonlinear2 F x y)
    {s t r : ℝ} (_hs : 2 ≤ s) (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u f : PeriodicDist n} (hu_real : IsRealDist u)
    (hu_s : MemBesov s p q u) (hu_reg : MemBesov (2 + r) ∞ ∞ u)
    (hf : MemBesov t p q f) (heq : nonlinearPDE2 F hF hr hnot hu_real hu_reg = f)
    (hell : IsEllipticNonlinearPDE2 F hr hnot hu_real hu_reg) :
    MemBesov (min (t + 2) (s + r)) p q u := by
  -- Reduce `s = 2` to `s' := max s (2 + r / 2) > 2` via `B^{2+r}_{∞,∞} ↪ B^{2+r/2}_{p,q}`.
  set s' : ℝ := max s (2 + r / 2)
  have hs'_gt : 2 < s' := lt_of_lt_of_le (by linarith) (le_max_right s _)
  have hu_s' : MemBesov s' p q u := by
    by_cases hle : s ≤ 2 + r / 2
    · rw [show s' = 2 + r / 2 from max_eq_right hle]
      have htop : MemBesov (2 + r / 2) ∞ q u :=
        (besovNorm_lt_s (by linarith : 2 + r / 2 < 2 + r) ∞ le_top hq u).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hu_reg)
      exact (besovNorm_mono_p (2 + r / 2) (le_top : p ≤ ∞) q u).trans_lt htop
    · rw [show s' = s from max_eq_left (le_of_not_ge hle)]; exact hu_s
  have hg_mem := nonlinearPDE2_sub_paraOp_memBesov F hF hs'_gt hr hnot hp hq hu_real hu_s' hu_reg
  obtain ⟨c', R₀, ha_ell⟩ :=
    isEllipticSymbol_linearizedSymbol2 F hF hper hr hnot hu_real hu_reg hell
  let a := linearizedSymbol2 F hF hr hnot hu_real hu_reg
  set σ : ℝ := min t (s' - 2 + r)
  have hTau_eq : paraOp hr a u =
      f - (nonlinearPDE2 F hF hr hnot hu_real hu_reg - paraOp hr a u) := by
    rw [heq]; abel
  have hTau_mem : MemBesov σ p q (paraOp hr a u) := by
    rw [hTau_eq]
    have hf_σ : MemBesov σ p q f := by
      rcases eq_or_lt_of_le (min_le_left t (s' - 2 + r)) with hEq | hlt
      · dsimp only [σ]; rw [hEq]; exact hf
      · exact (besovNorm_lt_s hlt p hq hq f).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hf)
    have hg_σ : MemBesov σ p q (nonlinearPDE2 F hF hr hnot hu_real hu_reg - paraOp hr a u) := by
      rcases eq_or_lt_of_le (min_le_right t (s' - 2 + r)) with hEq | hlt
      · dsimp only [σ]; rw [hEq]; exact hg_mem
      · exact (besovNorm_lt_s hlt p hq hq _).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hg_mem)
    rw [sub_eq_add_neg]
    exact (besovNorm_add_le σ hp hq _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf_σ, by rwa [besovNorm_neg]⟩)
  have hu_low : MemBesov (σ + 2 - r) p q u := by
    have hle : σ + 2 - r ≤ s' := by
      have : σ ≤ s' - 2 + r := min_le_right _ _
      linarith
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [hEq]; exact hu_s'
    · exact (besovNorm_lt_s hlt p hq hq u).trans_lt
        (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hu_s')
  have hgain : MemBesov (σ + 2) p q u := memBesov_of_paraOp_elliptic hr ha_ell hp hq hu_low hTau_mem
  have hmin_le : min (t + 2) (s + r) ≤ σ + 2 := by
    have hs_le : s ≤ s' := le_max_left _ _
    dsimp only [σ]
    rcases le_total t (s' - 2 + r) with h | h
    · rw [min_eq_left h]; linarith [min_le_left (t + 2) (s + r)]
    · rw [min_eq_right h]; linarith [min_le_right (t + 2) (s + r)]
  rcases eq_or_lt_of_le hmin_le with hEq | hlt
  · rw [hEq]; exact hgain
  · exact (besovNorm_lt_s hlt p hq hq u).trans_lt
      (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hgain)

open Classical in
/-- Auxiliary non-integer positive regularity `r' ≤ r` with `2 r' > r` (equals `r` when `r ∉ ℕ`,
and `r - 1/4` when `r ∈ ℕ`). -/
def nonNatSubReg (r : ℝ) : ℝ :=
  if ∃ k : ℕ, r = (k : ℝ) then r - 1 / 4 else r

theorem nonNatSubReg_pos {r : ℝ} (hr : 0 < r) : 0 < nonNatSubReg r := by
  unfold nonNatSubReg
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    have hk : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      subst hk0; simp at hr
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  · exact hr

theorem nonNatSubReg_not_nat {r : ℝ} : ∀ m : ℕ, nonNatSubReg r ≠ (m : ℝ) := by
  intro m; unfold nonNatSubReg
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    intro hEq
    have h4 : (4 * k : ℝ) - 1 = (4 * m : ℝ) := by linarith
    have h4_nat : (4 * k : ℕ) = 4 * m + 1 := by
      have : ((4 * k : ℕ) : ℝ) = ((4 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · push Not at h; exact h m

theorem nonNatSubReg_le (r : ℝ) : nonNatSubReg r ≤ r := by
  unfold nonNatSubReg; split_ifs <;> linarith

theorem two_mul_nonNatSubReg_ge {r : ℝ} (hr : 0 < r) : r ≤ 2 * nonNatSubReg r := by
  unfold nonNatSubReg
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    have hk : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      subst hk0; simp at hr
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  · linarith

/-- **Theorem 4.4 (2a) — Bony's One-Step Nonlinear Elliptic Gain (ALL `r > 0`, `s ≥ 2`):**
If `u ∈ B^s_{p, q}(𝕋ⁿ) ∩ B^{2 + r}_{∞, ∞}(𝕋ⁿ)` solves the uniformly elliptic nonlinear PDE
`F(x, u, ∇u, D²u) = f ∈ B^t_{p, q}(𝕋ⁿ)`, then `u ∈ B^{\min(t + 2, s + r)}_{p, q}(𝕋ⁿ)`. -/
theorem bony_elliptic_one_step {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
      packNonlinear2 F p.1 p.2))
    (hper : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin (jetDim n) → ℝ),
      packNonlinear2 F (fun i => x i + (m i : ℝ)) y = packNonlinear2 F x y)
    {s t r : ℝ} (hs : 2 ≤ s) (hr : 0 < r)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u f : PeriodicDist n} (hu_real : IsRealDist u)
    (hu_s : MemBesov s p q u) (_hu_reg : MemBesov (2 + r) ∞ ∞ u)
    (hf : MemBesov t p q f)
    (hu_reg' : MemBesov (2 + nonNatSubReg r) ∞ ∞ u := by
      rcases eq_or_lt_of_le (nonNatSubReg_le r) with hEq | hlt
      · rw [hEq]; exact _hu_reg
      · exact (besovNorm_lt_s (by linarith) ∞ le_top le_top u).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) _hu_reg))
    (heq : nonlinearPDE2 F hF (nonNatSubReg_pos hr) nonNatSubReg_not_nat hu_real hu_reg' = f)
    (hell : IsEllipticNonlinearPDE2 F (nonNatSubReg_pos hr) nonNatSubReg_not_nat hu_real hu_reg') :
    MemBesov (min (t + 2) (s + r)) p q u := by
  set r' : ℝ := nonNatSubReg r
  have hr' : 0 < r' := nonNatSubReg_pos hr
  have h1 : MemBesov (min (t + 2) (s + r')) p q u :=
    bony_elliptic_one_step_not_nat F hF hper hs hr' nonNatSubReg_not_nat hp hq hu_real hu_s
      hu_reg' hf heq hell
  by_cases ht_low : t + 2 ≤ s + r'
  · have hmin1 : min (t + 2) (s + r') = t + 2 := min_eq_left ht_low
    have hmin2 : min (t + 2) (s + r) = t + 2 :=
      min_eq_left (ht_low.trans (by linarith [nonNatSubReg_le r]))
    rw [hmin2]; rwa [hmin1] at h1
  · push Not at ht_low
    have hmin1 : min (t + 2) (s + r') = s + r' := min_eq_right ht_low.le
    rw [hmin1] at h1
    have h2 : MemBesov (min (t + 2) (s + r' + r')) p q u :=
      bony_elliptic_one_step_not_nat F hF hper (by linarith) hr' nonNatSubReg_not_nat hp hq
        hu_real h1 hu_reg' hf heq hell
    have hle : min (t + 2) (s + r) ≤ min (t + 2) (s + r' + r') :=
      min_le_min le_rfl (by linarith [two_mul_nonNatSubReg_ge hr])
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [hEq]; exact h2
    · exact (besovNorm_lt_s hlt p hq hq u).trans_lt
        (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) h2)

/-- **Theorem 4.4 (2b) — Iterated Bony Elliptic Bootstrap:**
Iterating the one-step gain yields `u ∈ B^{t + 2}_{p, q}(𝕋ⁿ)` for ALL `t ∈ ℝ`. -/
theorem bony_elliptic_bootstrap {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
      packNonlinear2 F p.1 p.2))
    (hper : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin (jetDim n) → ℝ),
      packNonlinear2 F (fun i => x i + (m i : ℝ)) y = packNonlinear2 F x y)
    {s t r : ℝ} (hs : 2 ≤ s) (hr : 0 < r)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u f : PeriodicDist n} (hu_real : IsRealDist u)
    (hu_s : MemBesov s p q u) (hu_reg : MemBesov (2 + r) ∞ ∞ u)
    (hf : MemBesov t p q f)
    (hu_reg' : MemBesov (2 + nonNatSubReg r) ∞ ∞ u := by
      rcases eq_or_lt_of_le (nonNatSubReg_le r) with hEq | hlt
      · rw [hEq]; exact hu_reg
      · exact (besovNorm_lt_s (by linarith) ∞ le_top le_top u).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hu_reg))
    (heq : nonlinearPDE2 F hF (nonNatSubReg_pos hr) nonNatSubReg_not_nat hu_real hu_reg' = f)
    (hell : IsEllipticNonlinearPDE2 F (nonNatSubReg_pos hr) nonNatSubReg_not_nat hu_real hu_reg') :
    MemBesov (t + 2) p q u := by
  by_cases hts : t + 2 ≤ s
  · rcases eq_or_lt_of_le hts with hEq | hlt
    · rw [hEq]; exact hu_s
    · exact (besovNorm_lt_s hlt p hq hq u).trans_lt
        (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hu_s)
  · push Not at hts
    have hind : ∀ N : ℕ, MemBesov (min (t + 2) (s + (N : ℝ) * r)) p q u := by
      intro N
      induction N with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hts.le]; exact hu_s
      | succ N ih =>
        by_cases hdone : t + 2 ≤ s + (N : ℝ) * r
        · have h1 : min (t + 2) (s + (N : ℝ) * r) = t + 2 := min_eq_left hdone
          have h2 : min (t + 2) (s + ((N + 1 : ℕ) : ℝ) * r) = t + 2 :=
            min_eq_left (by push_cast; linarith)
          rw [h2]; rwa [h1] at ih
        · push Not at hdone
          rw [min_eq_right hdone.le] at ih
          have hstep := bony_elliptic_one_step F hF hper
            (by have : 0 ≤ (N : ℝ) * r := mul_nonneg (Nat.cast_nonneg N) hr.le; linarith) hr
            hp hq hu_real ih hu_reg hf hu_reg' heq hell
          rwa [show s + (N : ℝ) * r + r = s + ((N + 1 : ℕ) : ℝ) * r by push_cast; ring] at hstep
    set N : ℕ := Nat.ceil ((t + 2 - s) / r)
    have hN : t + 2 ≤ s + (N : ℝ) * r := by
      have h1 : (t + 2 - s) / r ≤ (N : ℝ) := Nat.le_ceil _
      have h2 := (div_le_iff₀ hr).mp h1
      linarith
    have hres := hind N
    rwa [min_eq_left hN] at hres

/-- **Theorem 4.4 (2c) — `C^∞` Smoothness Bootstrap:**
If `f ∈ C^∞(𝕋ⁿ)`, then every `B^s_{p, q} ∩ B^{2 + r}_{∞, ∞}` (`s ≥ 2`, `r > 0`) uniformly
elliptic solution `u` is `C^∞(𝕋ⁿ)`. -/
theorem bony_elliptic_smooth {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
      packNonlinear2 F p.1 p.2))
    (hper : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin (jetDim n) → ℝ),
      packNonlinear2 F (fun i => x i + (m i : ℝ)) y = packNonlinear2 F x y)
    {s r : ℝ} (hs : 2 ≤ s) (hr : 0 < r)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u : PeriodicDist n} (φ_f : SmoothPeriodic n) (hu_real : IsRealDist u)
    (hu_s : MemBesov s p q u) (hu_reg : MemBesov (2 + r) ∞ ∞ u)
    (hu_reg' : MemBesov (2 + nonNatSubReg r) ∞ ∞ u := by
      rcases eq_or_lt_of_le (nonNatSubReg_le r) with hEq | hlt
      · rw [hEq]; exact hu_reg
      · exact (besovNorm_lt_s (by linarith) ∞ le_top le_top u).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hu_reg))
    (heq : nonlinearPDE2 F hF (nonNatSubReg_pos hr) nonNatSubReg_not_nat hu_real hu_reg' =
      smoothToDist n φ_f)
    (hell : IsEllipticNonlinearPDE2 F (nonNatSubReg_pos hr) nonNatSubReg_not_nat hu_real hu_reg') :
    ∃ φ_u : SmoothPeriodic n, smoothToDist n φ_u = u := by
  refine exists_smoothPeriodic_of_forall_memBesov hp hq fun t => ?_
  have h := bony_elliptic_bootstrap F hF hper hs hr hp hq hu_real hu_s hu_reg
    (memBesov_smoothToDist φ_f (t - 2) hp hq) hu_reg' heq hell
  rwa [show t - 2 + 2 = t by ring] at h

/-- **Critical-threshold Sobolev/Besov corollary (`s > 2 + n / p`):**
When `u ∈ B^s_{p, q}(𝕋ⁿ)` with `s > 2 + n · p⁻¹`, Sobolev–Besov embedding automatically supplies
`u ∈ B^{2 + r}_{∞, ∞}(𝕋ⁿ)` for `r := s - 2 - n · p⁻¹ > 0`, triggering full Bony bootstrap. -/
theorem bony_elliptic_critical_threshold {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
      packNonlinear2 F p.1 p.2))
    (hper : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin (jetDim n) → ℝ),
      packNonlinear2 F (fun i => x i + (m i : ℝ)) y = packNonlinear2 F x y)
    {s t : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hs_crit : 2 + (n : ℝ) * p⁻¹.toReal < s)
    {u f : PeriodicDist n} (hu_real : IsRealDist u) (hu_s : MemBesov s p q u)
    (hf : MemBesov t p q f)
    (hr_pos : 0 < s - 2 - (n : ℝ) * p⁻¹.toReal := sub_pos.mpr (by linarith))
    (hu_reg' : MemBesov (2 + nonNatSubReg (s - 2 - (n : ℝ) * p⁻¹.toReal)) ∞ ∞ u := by
      have hsob := besovNorm_sobolev_le s (p₁ := p) (p₂ := ∞) hp le_top hq u
      simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero] at hsob
      have h2r : MemBesov (2 + (s - 2 - (n : ℝ) * p⁻¹.toReal)) ∞ ∞ u := by
        have hq' := (besovNorm_mono_q _ ∞ hq le_top u).trans hsob
        rw [show s - (n : ℝ) * p⁻¹.toReal = 2 + (s - 2 - (n : ℝ) * p⁻¹.toReal) by ring] at hq'
        exact hq'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_s)
      rcases eq_or_lt_of_le (nonNatSubReg_le (s - 2 - (n : ℝ) * p⁻¹.toReal)) with hEq | hlt
      · rw [hEq]; exact h2r
      · exact (besovNorm_lt_s (by linarith) ∞ le_top le_top u).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) h2r))
    (heq : nonlinearPDE2 F hF (nonNatSubReg_pos hr_pos) nonNatSubReg_not_nat hu_real hu_reg' = f)
    (hell : IsEllipticNonlinearPDE2 F (nonNatSubReg_pos hr_pos) nonNatSubReg_not_nat
      hu_real hu_reg') :
    MemBesov (min (t + 2) (s + (s - 2 - (n : ℝ) * p⁻¹.toReal))) p q u ∧
      MemBesov (t + 2) p q u := by
  have hs2 : 2 ≤ s := by
    have hnn : 0 ≤ (n : ℝ) * p⁻¹.toReal := mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg
    linarith
  have hu_reg : MemBesov (2 + (s - 2 - (n : ℝ) * p⁻¹.toReal)) ∞ ∞ u := by
    have hsob := besovNorm_sobolev_le s (p₁ := p) (p₂ := ∞) hp le_top hq u
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero] at hsob
    have hq' := (besovNorm_mono_q _ ∞ hq le_top u).trans hsob
    rw [show s - (n : ℝ) * p⁻¹.toReal = 2 + (s - 2 - (n : ℝ) * p⁻¹.toReal) by ring] at hq'
    exact hq'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_s)
  exact ⟨bony_elliptic_one_step F hF hper hs2 hr_pos hp hq hu_real hu_s hu_reg hf hu_reg' heq hell,
    bony_elliptic_bootstrap F hF hper hs2 hr_pos hp hq hu_real hu_s hu_reg hf hu_reg' heq hell⟩

/-! ### 5. Capstone Theorem 4.4 (`thm_paralinear_elliptic_regularity`) -/

/-- Derive `u ∈ B^{2 + nonNatSubReg r}_{∞, ∞}(𝕋ⁿ)` from `u ∈ B^{2 + r}_{∞, ∞}(𝕋ⁿ)`. -/
theorem memBesov_nonNatSubReg {n : ℕ} {r : ℝ} {u : PeriodicDist n}
    (hu_reg : MemBesov (2 + r) ∞ ∞ u) : MemBesov (2 + nonNatSubReg r) ∞ ∞ u := by
  rcases eq_or_lt_of_le (nonNatSubReg_le r) with hEq | hlt
  · rw [hEq]; exact hu_reg
  · exact (besovNorm_lt_s (by linarith) ∞ le_top le_top u).trans_lt
      (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hu_reg)

/-- **Theorem 4.4 (Paradifferential Parametrix and Bony's Nonlinear Elliptic Regularity)**
(`thm:book-elliptic-regularity` of Analysis Book Three):

1. **Elliptic parametrix & a priori estimate:** For every uniformly elliptic `a ∈ Γ^m_r(𝕋ⁿ)`
   (`r > 0`), the explicit symbol `b_r := ellipticParametrix hr ha ∈ Γ^{-m}_{symResidReg r}(𝕋ⁿ)`
   (living in `Γ^{-m}_r(𝕋ⁿ)` when `0 < r ≤ 1`) satisfies BOTH
   `T_{b_r} ∘ T_a - I : B^s_{p, q} → B^{s + r}_{p, q}` and
   `T_a ∘ T_{b_r} - I : B^s_{p, q} → B^{s + r}_{p, q}` for all `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`,
   yielding the a priori estimate
   `‖u‖_{B^{s + m}_{p, q}} ≤ C (‖T_a u‖_{B^s_{p, q}} + ‖u‖_{B^{s + m - r}_{p, q}})`.
2. **Bony's nonlinear elliptic regularity on `𝕋ⁿ`:** For any smooth `ℤⁿ`-periodic second-order
   nonlinearity `F(x, u, ∇u, D²u) = f ∈ B^t_{p, q}(𝕋ⁿ)` uniformly elliptic along a real solution
   `u ∈ B^s_{p, q}(𝕋ⁿ) ∩ B^{2 + r}_{∞, ∞}(𝕋ⁿ)` (`s ≥ 2`, `r > 0`, including the critical-threshold
   case `s > 2 + n / p`), one obtains:
   * One-step gain `u ∈ B^{\min(t + 2, s + r)}_{p, q}(𝕋ⁿ)`,
   * Iterated bootstrap `u ∈ B^{t + 2}_{p, q}(𝕋ⁿ)`, and
   * Smoothness `f ∈ C^∞(𝕋ⁿ) ⇒ u ∈ C^∞(𝕋ⁿ)`. -/
theorem thm_paralinear_elliptic_regularity (n : ℕ) :
    (∀ {m r c R₀ : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
      (ha : IsEllipticSymbol hr a c R₀) (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      (∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ u : PeriodicDist n,
        besovNorm (s + r) p q
          (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) (paraOp hr a u) - u) ≤
          ENNReal.ofReal C_L * besovNorm s p q u) ∧
      (∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ u : PeriodicDist n,
        besovNorm (s + r) p q
          (paraOp hr a (paraOp (symResidReg_pos hr) (ellipticParametrix hr ha) u) - u) ≤
          ENNReal.ofReal C_R * besovNorm s p q u) ∧
      (∃ C_ap : ℝ, 0 ≤ C_ap ∧ ∀ u : PeriodicDist n,
        besovNorm (s + m) p q u ≤
          ENNReal.ofReal C_ap *
            (besovNorm s p q (paraOp hr a u) + besovNorm (s + m - r) p q u))) ∧
    (∀ (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
      (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
        packNonlinear2 F p.1 p.2))
      (_hper : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin (jetDim n) → ℝ),
        packNonlinear2 F (fun i => x i + (m i : ℝ)) y = packNonlinear2 F x y)
      {s t r : ℝ} (_hs : 2 ≤ s) (hr : 0 < r)
      {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∀ {u f : PeriodicDist n} (hu_real : IsRealDist u)
        (_hu_s : MemBesov s p q u) (hu_reg : MemBesov (2 + r) ∞ ∞ u),
        MemBesov t p q f →
        nonlinearPDE2 F hF (nonNatSubReg_pos hr) nonNatSubReg_not_nat hu_real
          (memBesov_nonNatSubReg hu_reg) = f →
        IsEllipticNonlinearPDE2 F (nonNatSubReg_pos hr) nonNatSubReg_not_nat hu_real
          (memBesov_nonNatSubReg hu_reg) →
        MemBesov (min (t + 2) (s + r)) p q u ∧
          MemBesov (t + 2) p q u ∧
          (∀ φ_f : SmoothPeriodic n, smoothToDist n φ_f = f →
            ∃ φ_u : SmoothPeriodic n, smoothToDist n φ_u = u)) := by
  refine ⟨fun {m r c R₀} hr a ha s {p q} hp hq =>
      ⟨ellipticParametrix_left_remainder_le hr ha s hp hq,
        ellipticParametrix_right_remainder_le hr ha s hp hq,
        elliptic_apriori_estimate hr ha s hp hq⟩,
    fun F hF hper {s t r} hs hr {p q} hp hq {u f} hu_real hu_s hu_reg hf heq hell =>
      ⟨bony_elliptic_one_step F hF hper hs hr hp hq hu_real hu_s hu_reg hf
          (memBesov_nonNatSubReg hu_reg) heq hell,
        bony_elliptic_bootstrap F hF hper hs hr hp hq hu_real hu_s hu_reg hf
          (memBesov_nonNatSubReg hu_reg) heq hell,
        fun φ_f hφ =>
          bony_elliptic_smooth F hF hper hs hr hp hq φ_f hu_real hu_s hu_reg
            (memBesov_nonNatSubReg hu_reg) (heq.trans hφ.symm) hell⟩⟩

end BotgeAnalysis3Lean.Paradifferential
