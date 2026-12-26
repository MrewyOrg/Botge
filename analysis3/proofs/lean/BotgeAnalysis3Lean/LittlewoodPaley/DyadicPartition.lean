/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.LittlewoodPaley.PoissonSummation
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Dyadic Partition of Unity and Littlewood–Paley Operators on `𝕋ⁿ`

Formalizes Part (1) of Theorem 1.2 (`thm:book-dyadic-partition` in the monograph):

* Explicit radial smooth cutoffs `chi`, `phi` on `EuclideanSpace ℝ (Fin n)` built from
  `Real.smoothTransition`, with `supp χ ⊆ {|ξ| ≤ 4/3}`, `supp φ ⊆ {3/4 ≤ |ξ| ≤ 8/3}`, and
  exact telescoping partition of unity `χ(ξ) + ∑' j : ℕ, φ(2^{-j} ξ) = 1`.
* General helper `schwartzOfCompactSupport` lifting smooth compactly supported functions to
  `𝓢(EuclideanSpace ℝ (Fin n), ℂ)`, applied to `chiSchwartz n` and `phiSchwartz n`.
* Littlewood–Paley operators `lpBlock j` (`Δ_j`, `j : ℤ`) and `lpLow j` (`S_j = ∑_{k < j} Δ_k`)
  on `PeriodicDist n` (with smooth trigonometric-polynomial outputs `lpBlockSmooth j` and
  `lpLowSmooth j`).
* Resolution of identity `S_J u → u` in `𝒟'(𝕋ⁿ)`, almost-orthogonality `Δ_j Δ_k u = 0` for
  `|j - k| ≥ 2`, and product frequency localization `Δ_j (S_{k-1} u * Δ_k v) = 0` for
  `|j - k| ≥ 5`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal SchwartzMap
open Filter Topology MeasureTheory
open BotgeAnalysis3Lean.Core (torusMeasure)

namespace BotgeAnalysis3Lean.LittlewoodPaley

/-! ### Helper: lifting smooth compactly supported functions to `SchwartzMap` -/

/-- Lift a smooth function vanishing outside a ball `‖ξ‖ ≤ R` to a Schwartz function. -/
def schwartzOfCompactSupport {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : ContDiff ℝ ∞ f) (R : ℝ) (hsupp : ∀ ξ : EuclideanSpace ℝ (Fin n), R < ‖ξ‖ → f ξ = 0) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) where
  toFun := f
  smooth' := hf
  decay' k m := by
    have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin n) =>
        ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ m f ξ‖ :=
      (continuous_norm.pow k).mul
        ((hf.continuous_iteratedFDeriv (m := m)
          (by simp : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).norm)
    have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0 + 1)) :=
      isCompact_closedBall _ _
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, fun ξ => ?_⟩
    by_cases hξ : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0 + 1)
    · have hle := hC ξ hξ
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg ξ) k) (norm_nonneg _))] at hle
      exact hle.trans (le_max_left C 0)
    · have hopen : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0 + 1))ᶜ ∈ 𝓝 ξ :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds hξ
      have hzero : f =ᶠ[𝓝 ξ] (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℂ)) := by
        filter_upwards [hopen] with z hz
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
        exact hsupp z (lt_of_le_of_lt (le_trans (le_max_left R 0) (by linarith)) hz)
      have hder0 : ‖iteratedFDeriv ℝ m f ξ‖ = 0 := by
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hzero m).eq_of_nhds]
        rcases m with _ | m
        · simp
        · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]; simp
      rw [hder0, mul_zero]
      exact le_max_right C 0

@[simp] theorem schwartzOfCompactSupport_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : ContDiff ℝ ∞ f) (R : ℝ) (hsupp : ∀ ξ, R < ‖ξ‖ → f ξ = 0)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    schwartzOfCompactSupport f hf R hsupp ξ = f ξ := rfl

/-! ### Explicit radial smooth dyadic cutoffs `chi` and `phi` -/

/-- Smooth low-frequency radial cutoff `χ(ξ)` with `χ = 1` on `|ξ| ≤ 3/4` and `χ = 0` on
`|ξ| ≥ 4/3`. -/
def chi {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition (((16 / 9 : ℝ) - ‖ξ‖ ^ 2) / ((16 / 9 : ℝ) - (9 / 16 : ℝ)))

/-- Smooth dyadic annulus cutoff `φ(ξ) = χ(ξ/2) - χ(ξ)` supported in `{3/4 ≤ |ξ| ≤ 8/3}`. -/
def phi {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  chi ((2 : ℝ)⁻¹ • ξ) - chi ξ

theorem contDiff_chi (n : ℕ) : ContDiff ℝ ∞ (chi (n := n)) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem contDiff_phi (n : ℕ) : ContDiff ℝ ∞ (phi (n := n)) :=
  ((contDiff_chi n).comp
    (((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff)).sub
    (contDiff_chi n)

theorem chi_nonneg {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ chi ξ :=
  Real.smoothTransition.nonneg _

theorem chi_le_one {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : chi ξ ≤ 1 :=
  Real.smoothTransition.le_one _

theorem chi_eq_one_of_norm_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ ≤ 3 / 4) :
    chi ξ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hsq : ‖ξ‖ ^ 2 ≤ (9 / 16 : ℝ) := by nlinarith [norm_nonneg ξ]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (16 / 9 : ℝ) - (9 / 16 : ℝ))]
  linarith

theorem chi_eq_zero_of_norm_ge {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (h : 4 / 3 ≤ ‖ξ‖) :
    chi ξ = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hsq : (16 / 9 : ℝ) ≤ ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

theorem chi_antitone_norm {n : ℕ} {ξ η : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ ≤ ‖η‖) :
    chi η ≤ chi ξ := by
  refine Real.smoothTransition.monotone ?_
  have hsq : ‖ξ‖ ^ 2 ≤ ‖η‖ ^ 2 := by nlinarith [norm_nonneg ξ, norm_nonneg η]
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

theorem chi_radial {n : ℕ} {ξ η : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ = ‖η‖) :
    chi ξ = chi η := by
  simp only [chi, h]

theorem phi_nonneg {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ phi ξ := by
  rw [phi, sub_nonneg]
  refine chi_antitone_norm ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  linarith [norm_nonneg ξ]

theorem phi_le_one {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : phi ξ ≤ 1 := by
  rw [phi]; linarith [chi_le_one ((2 : ℝ)⁻¹ • ξ), chi_nonneg ξ]

theorem phi_eq_zero_of_norm_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ ≤ 3 / 4) :
    phi ξ = 0 := by
  have hhalf : ‖(2 : ℝ)⁻¹ • ξ‖ ≤ 3 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]; linarith
  rw [phi, chi_eq_one_of_norm_le hhalf, chi_eq_one_of_norm_le h, sub_self]

theorem phi_eq_zero_of_norm_ge {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (h : 8 / 3 ≤ ‖ξ‖) :
    phi ξ = 0 := by
  have hhalf : 4 / 3 ≤ ‖(2 : ℝ)⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]; linarith
  rw [phi, chi_eq_zero_of_norm_ge hhalf, chi_eq_zero_of_norm_ge (by linarith), sub_self]

theorem phi_radial {n : ℕ} {ξ η : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ = ‖η‖) :
    phi ξ = phi η := by
  rw [phi, phi, chi_radial (by rw [norm_smul, norm_smul, h] : ‖(2 : ℝ)⁻¹ • ξ‖ = ‖(2 : ℝ)⁻¹ • η‖),
    chi_radial h]

/-- `χ` packaged as a complex-valued Schwartz function `𝓢(ℝⁿ, ℂ)`. -/
def chiSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport (fun ξ => (chi ξ : ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_chi n)) (4 / 3)
    fun ξ hξ => by simp [chi_eq_zero_of_norm_ge hξ.le]

/-- `φ` packaged as a complex-valued Schwartz function `𝓢(ℝⁿ, ℂ)`. -/
def phiSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport (fun ξ => (phi ξ : ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_phi n)) (8 / 3)
    fun ξ hξ => by simp [phi_eq_zero_of_norm_ge hξ.le]

/-- Finite telescoping identity: `χ(ξ) + ∑_{j < J} φ(2^{-j} ξ) = χ(2^{-J} ξ)`. -/
theorem chi_add_sum_phi {n : ℕ} (J : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    chi ξ + ∑ j ∈ Finset.range J, phi ((2 : ℝ) ^ (-(j : ℤ)) • ξ) =
      chi ((2 : ℝ) ^ (-(J : ℤ)) • ξ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, phi, smul_smul,
      show (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(J : ℤ)) = (2 : ℝ) ^ (-((J + 1 : ℕ) : ℤ)) by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_neg_one, mul_comm]]
    ring

/-- Partition of unity on `ℝⁿ`: `χ(ξ) + ∑'_{j : ℕ} φ(2^{-j} ξ) = 1`. -/
theorem hasSum_phi_dyadic {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    HasSum (fun j : ℕ => phi ((2 : ℝ) ^ (-(j : ℤ)) • ξ)) (1 - chi ξ) := by
  obtain ⟨J₀, hJ₀'⟩ := exists_nat_gt ((4 / 3 : ℝ) * ‖ξ‖)
  have hJ₀ : (4 / 3 : ℝ) * ‖ξ‖ < (2 : ℝ) ^ J₀ :=
    hJ₀'.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := J₀)))
  have hvan : ∀ j : ℕ, J₀ ≤ j → phi ((2 : ℝ) ^ (-(j : ℤ)) • ξ) = 0 := fun j hj => by
    refine phi_eq_zero_of_norm_le ?_
    rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
      zpow_neg, zpow_natCast]
    have hpow : (2 : ℝ) ^ J₀ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [inv_mul_le_iff₀ hpos]
    linarith
  have hchi1 : chi ((2 : ℝ) ^ (-(J₀ : ℤ)) • ξ) = 1 := by
    refine chi_eq_one_of_norm_le ?_
    rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
      zpow_neg, zpow_natCast]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ J₀ := by positivity
    rw [inv_mul_le_iff₀ hpos]
    linarith
  have hsum : HasSum (fun j : ℕ => phi ((2 : ℝ) ^ (-(j : ℤ)) • ξ))
      (∑ j ∈ Finset.range J₀, phi ((2 : ℝ) ^ (-(j : ℤ)) • ξ)) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range J₀)
      (fun j hj => hvan j (by simpa [Finset.mem_range] using hj))
  have heq : ∑ j ∈ Finset.range J₀, phi ((2 : ℝ) ^ (-(j : ℤ)) • ξ) = 1 - chi ξ := by
    have htel := chi_add_sum_phi J₀ ξ
    rw [hchi1] at htel; linarith
  rwa [heq] at hsum

theorem chi_add_tsum_phi {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    chi ξ + ∑' j : ℕ, phi ((2 : ℝ) ^ (-(j : ℤ)) • ξ) = 1 := by
  rw [(hasSum_phi_dyadic ξ).tsum_eq]; ring

/-! ### Indexed dyadic multipliers and support arithmetic -/

/-- `j`-th dyadic multiplier (`j : ℤ`): `0` for `j < -1`, `χ(ξ)` for `j = -1`, `φ(2^{-j} ξ)`
for `j ≥ 0`. -/
def dyadicBump {n : ℕ} (j : ℤ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if j < -1 then 0 else if j = -1 then chi ξ else phi ((2 : ℝ) ^ (-j) • ξ)

/-- Low-frequency cutoff `S_j` multiplier: `0` for `j ≤ -1`, `χ(2^{-j} ξ)` for `j ≥ 0`. -/
def dyadicLowBump {n : ℕ} (j : ℤ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if j ≤ -1 then 0 else chi ((2 : ℝ) ^ (-j) • ξ)

theorem dyadicBump_nonneg {n : ℕ} (j : ℤ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dyadicBump j ξ := by
  unfold dyadicBump; split_ifs
  · exact le_rfl
  · exact chi_nonneg ξ
  · exact phi_nonneg _

theorem dyadicBump_le_one {n : ℕ} (j : ℤ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dyadicBump j ξ ≤ 1 := by
  unfold dyadicBump; split_ifs
  · exact zero_le_one
  · exact chi_le_one ξ
  · exact phi_le_one _

theorem dyadicLowBump_nonneg {n : ℕ} (j : ℤ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dyadicLowBump j ξ := by
  unfold dyadicLowBump; split_ifs
  · exact le_rfl
  · exact chi_nonneg _

theorem dyadicLowBump_le_one {n : ℕ} (j : ℤ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dyadicLowBump j ξ ≤ 1 := by
  unfold dyadicLowBump; split_ifs
  · exact zero_le_one
  · exact chi_le_one _

theorem dyadicLowBump_sub_eq_dyadicBump {n : ℕ} {j : ℤ} (hj : -1 ≤ j)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    dyadicLowBump (j + 1) ξ - dyadicLowBump j ξ = dyadicBump j ξ := by
  unfold dyadicLowBump dyadicBump
  by_cases hjm1 : j = -1
  · subst hjm1; simp
  · have hj0 : 0 ≤ j := by omega
    have h1 : ¬(j + 1 ≤ -1) := by omega
    have h2 : ¬(j ≤ -1) := by omega
    have h3 : ¬(j < -1) := by omega
    simp only [h1, h2, h3, hjm1, ↓reduceIte, phi, smul_smul]
    congr 2
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, mul_comm]

theorem sum_dyadicBump_Ico {n : ℕ} (J : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ), dyadicBump k ξ = dyadicLowBump (J : ℤ) ξ := by
  induction J with
  | zero =>
    rw [Nat.cast_zero, show Finset.Ico (-1 : ℤ) (0 : ℤ) = {-1} by decide, Finset.sum_singleton]
    simp [dyadicBump, dyadicLowBump]
  | succ J ih =>
    have hsub : Finset.Ico (-1 : ℤ) ((J + 1 : ℕ) : ℤ) =
        insert (J : ℤ) (Finset.Ico (-1 : ℤ) (J : ℤ)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsub, Finset.sum_insert (by simp), ih, Nat.cast_add, Nat.cast_one,
      ← dyadicLowBump_sub_eq_dyadicBump (by omega : (-1 : ℤ) ≤ (J : ℤ)) ξ]
    ring

theorem dyadicBump_eq_zero_of_norm_ge {n : ℕ} {j : ℤ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hj : 0 ≤ j) (h : (8 / 3 : ℝ) * (2 : ℝ) ^ j ≤ ‖ξ‖) : dyadicBump j ξ = 0 := by
  have h1 : ¬(j < -1) := by omega
  have h2 : j ≠ -1 := by omega
  simp only [dyadicBump, h1, h2, ↓reduceIte]
  refine phi_eq_zero_of_norm_ge ?_
  rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), zpow_neg]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  rw [le_inv_mul_iff₀ hpos]
  linarith

theorem dyadicBump_eq_zero_of_norm_le {n : ℕ} {j : ℤ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hj : 0 ≤ j) (h : ‖ξ‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ j) : dyadicBump j ξ = 0 := by
  have h1 : ¬(j < -1) := by omega
  have h2 : j ≠ -1 := by omega
  simp only [dyadicBump, h1, h2, ↓reduceIte]
  refine phi_eq_zero_of_norm_le ?_
  rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), zpow_neg]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  rw [inv_mul_le_iff₀ hpos]
  linarith

theorem dyadicLowBump_eq_zero_of_norm_ge {n : ℕ} {j : ℤ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hj : 0 ≤ j) (h : (4 / 3 : ℝ) * (2 : ℝ) ^ j ≤ ‖ξ‖) : dyadicLowBump j ξ = 0 := by
  have h1 : ¬(j ≤ -1) := by omega
  simp only [dyadicLowBump, h1, ↓reduceIte]
  refine chi_eq_zero_of_norm_ge ?_
  rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), zpow_neg]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  rw [le_inv_mul_iff₀ hpos]
  linarith

/-- Almost-orthogonality of dyadic multipliers: `|j - k| ≥ 2 ⇒ bump_j * bump_k = 0`. -/
theorem dyadicBump_mul_eq_zero {n : ℕ} {j k : ℤ} (hjk : 2 ≤ |j - k|)
    (ξ : EuclideanSpace ℝ (Fin n)) : dyadicBump j ξ * dyadicBump k ξ = 0 := by
  suffices hord : ∀ a b : ℤ, a + 2 ≤ b → dyadicBump a ξ * dyadicBump b ξ = 0 by
    rcases le_or_gt j k with hle | hgt
    · exact hord j k (by rw [abs_of_nonpos (by omega)] at hjk; omega)
    · rw [mul_comm]; exact hord k j (by rw [abs_of_pos (by omega)] at hjk; omega)
  intro a b hab
  by_cases ha_lt : a < -1
  · simp [dyadicBump, ha_lt]
  · by_cases ha_m1 : a = -1
    · subst ha_m1
      have hb : 1 ≤ b := by omega
      have hb_pow : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb
      by_cases hξ : 4 / 3 ≤ ‖ξ‖
      · simp [dyadicBump, chi_eq_zero_of_norm_ge hξ]
      · rw [dyadicBump_eq_zero_of_norm_le (j := b) (by omega) (by linarith), mul_zero]
    · have ha0 : 0 ≤ a := by omega
      have hb0 : 0 ≤ b := by omega
      have hpow : (4 : ℝ) * (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := by
        calc (4 : ℝ) * (2 : ℝ) ^ a = (2 : ℝ) ^ (a + 2) := by
              rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
          _ ≤ (2 : ℝ) ^ b := zpow_le_zpow_right₀ (by norm_num) hab
      by_cases hξ : (8 / 3 : ℝ) * (2 : ℝ) ^ a ≤ ‖ξ‖
      · rw [dyadicBump_eq_zero_of_norm_ge ha0 hξ, zero_mul]
      · have ha_pos : (0 : ℝ) < (2 : ℝ) ^ a := zpow_pos (by norm_num) a
        rw [dyadicBump_eq_zero_of_norm_le hb0 (by linarith), mul_zero]

/-- Product support separation for `|j - k| ≥ 5`: if `m₁ ∈ supp S_{k-1}` and `m₂ ∈ supp Δ_k`,
then `dyadicBump j (m₁ + m₂) = 0`. -/
theorem dyadicBump_add_eq_zero_of_five_le {n : ℕ} {j k : ℤ} (hjk : 5 ≤ |j - k|)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)} (h₁ : dyadicLowBump (k - 1) ξ₁ ≠ 0)
    (h₂ : dyadicBump k ξ₂ ≠ 0) : dyadicBump j (ξ₁ + ξ₂) = 0 := by
  have hk1 : 1 ≤ k := by
    by_contra hk; push Not at hk
    exact h₁ (by simp [dyadicLowBump, show k - 1 ≤ -1 by omega])
  have hξ₁ : ‖ξ₁‖ < (2 / 3 : ℝ) * (2 : ℝ) ^ k := by
    by_contra hge; push Not at hge
    have hpow : (4 / 3 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 / 3 : ℝ) * (2 : ℝ) ^ k := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    exact h₁ (dyadicLowBump_eq_zero_of_norm_ge (by omega) (by linarith))
  have hξ₂_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ k < ‖ξ₂‖ := by
    by_contra hle; push Not at hle
    exact h₂ (dyadicBump_eq_zero_of_norm_le (by omega) hle)
  have hξ₂_hi : ‖ξ₂‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ k := by
    by_contra hge; push Not at hge
    exact h₂ (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
  have hsum_lo : (1 / 12 : ℝ) * (2 : ℝ) ^ k < ‖ξ₁ + ξ₂‖ := by
    have htri : ‖ξ₂‖ ≤ ‖ξ₁ + ξ₂‖ + ‖ξ₁‖ := by
      calc ‖ξ₂‖ = ‖(ξ₁ + ξ₂) - ξ₁‖ := by abel_nf
        _ ≤ ‖ξ₁ + ξ₂‖ + ‖ξ₁‖ := norm_sub_le _ _
    linarith
  have hsum_hi : ‖ξ₁ + ξ₂‖ < (10 / 3 : ℝ) * (2 : ℝ) ^ k := by
    have htri : ‖ξ₁ + ξ₂‖ ≤ ‖ξ₁‖ + ‖ξ₂‖ := norm_add_le _ _
    linarith
  rcases le_or_gt j k with hle | hgt
  · have hjk' : j + 5 ≤ k := by rw [abs_of_nonpos (by omega)] at hjk; omega
    by_cases hj_lt : j < -1
    · simp [dyadicBump, hj_lt]
    · by_cases hj_m1 : j = -1
      · subst hj_m1
        have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
          calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
            _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
        simp [dyadicBump, chi_eq_zero_of_norm_ge (by linarith : 4 / 3 ≤ ‖ξ₁ + ξ₂‖)]
      · have hj0 : 0 ≤ j := by omega
        have hpow : (32 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := by
          calc (32 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 5) := by
                rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
            _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hjk'
        exact dyadicBump_eq_zero_of_norm_ge hj0 (by linarith)
  · have hkj' : k + 5 ≤ j := by rw [abs_of_pos (by omega)] at hjk; omega
    have hpow : (32 : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := by
      calc (32 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 5) := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
        _ ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) hkj'
    have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    exact dyadicBump_eq_zero_of_norm_le (by omega) (by linarith)

/-! ### Littlewood–Paley operators `Δ_j` and `S_j` on `PeriodicDist n` -/

/-- Radius bound `M(j)` so that `supp(dyadicBump j) ∩ ℤⁿ ⊆ freqBox n M(j)` and
`supp(dyadicLowBump j) ∩ ℤⁿ ⊆ freqBox n M(j)`. -/
def lpFreqBound (j : ℤ) : ℕ :=
  if j < 0 then 2 else 3 * 2 ^ j.toNat

theorem mem_freqBox_of_dyadicBump_ne_zero {n : ℕ} {j : ℤ} {m : Freq n}
    (hm : dyadicBump j (freqToEuc m) ≠ 0) : m ∈ freqBox n (lpFreqBound j) := by
  rw [mem_freqBox_iff]; intro i
  have hi_le : |(m i : ℝ)| ≤ ‖freqToEuc m‖ := by
    rw [← freqNorm_eq_norm_freqToEuc, freqNorm, freqNormSq]
    have hsq : |(m i : ℝ)| ^ 2 ≤ ∑ r : Fin n, (m r : ℝ) ^ 2 := by
      rw [sq_abs]
      exact Finset.single_le_sum (f := fun r => (m r : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    exact (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr hsq
  by_cases hj : j < 0
  · have hlt : ‖freqToEuc m‖ < 4 / 3 := by
      by_contra hge; push Not at hge
      by_cases hlt1 : j < -1
      · exact hm (by simp [dyadicBump, hlt1])
      · have hjm1 : j = -1 := by omega
        subst hjm1; exact hm (by simp [dyadicBump, chi_eq_zero_of_norm_ge hge])
    have h2 : |(m i : ℝ)| ≤ (2 : ℝ) := by linarith
    have : |m i| ≤ (2 : ℤ) := by exact_mod_cast h2
    simpa [lpFreqBound, hj] using this
  · have hj0 : 0 ≤ j := by omega
    have hlt : ‖freqToEuc m‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
      by_contra hge; push Not at hge
      exact hm (dyadicBump_eq_zero_of_norm_ge hj0 hge)
    have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ j.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hj0]
    have hle : |(m i : ℝ)| ≤ ((3 * 2 ^ j.toNat : ℕ) : ℝ) := by
      push_cast; rw [hpow] at hlt
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ j.toNat := by positivity
      linarith
    have : |m i| ≤ ((3 * 2 ^ j.toNat : ℕ) : ℤ) := by exact_mod_cast hle
    simpa [lpFreqBound, hj] using this

theorem mem_freqBox_of_dyadicLowBump_ne_zero {n : ℕ} {j : ℤ} {m : Freq n}
    (hm : dyadicLowBump j (freqToEuc m) ≠ 0) : m ∈ freqBox n (lpFreqBound j) := by
  rw [mem_freqBox_iff]; intro i
  have hj0 : 0 ≤ j := by
    by_contra hj; push Not at hj
    exact hm (by simp [dyadicLowBump, show j ≤ -1 by omega])
  have hi_le : |(m i : ℝ)| ≤ ‖freqToEuc m‖ := by
    rw [← freqNorm_eq_norm_freqToEuc, freqNorm, freqNormSq]
    refine (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr ?_
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun r => (m r : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hlt : ‖freqToEuc m‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ j := by
    by_contra hge; push Not at hge
    exact hm (dyadicLowBump_eq_zero_of_norm_ge hj0 hge)
  have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ j.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hj0]
  have hle : |(m i : ℝ)| ≤ ((3 * 2 ^ j.toNat : ℕ) : ℝ) := by
    push_cast; rw [hpow] at hlt
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ j.toNat := by positivity
    linarith
  have : |m i| ≤ ((3 * 2 ^ j.toNat : ℕ) : ℤ) := by exact_mod_cast hle
  simpa [lpFreqBound, show ¬(j < 0) by omega] using this

/-- Helper: Fourier coefficient of a finite trigonometric polynomial `∑_{k ∈ F} c_k e_k`. -/
theorem fourierCoeff_finset_sum_fourierChar {n : ℕ} (F : Finset (Freq n)) (c : Freq n → ℂ)
    (m : Freq n) :
    (∑ k ∈ F, c k • SmoothPeriodic.fourierChar k).fourierCoeff m = if m ∈ F then c m else 0 := by
  have hfin : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
      (∑ k ∈ S, g k).fourierCoeff m = ∑ k ∈ S, (g k).fourierCoeff m := fun S g => by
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
  simp_rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
  by_cases hm : m ∈ F
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m (fun k _ hkm => by simp [hkm]) (fun h => absurd hm h)]
    simp
  · simp only [hm, ↓reduceIte]
    exact Finset.sum_eq_zero fun k hk => by simp [show k ≠ m from fun h => hm (h ▸ hk)]

/-- Smooth Littlewood–Paley dyadic block `Δ_j u ∈ C^∞(𝕋ⁿ)` (finite trigonometric polynomial). -/
def lpBlockSmooth {n : ℕ} (j : ℤ) : PeriodicDist n →ₗ[ℂ] SmoothPeriodic n where
  toFun u := ∑ m ∈ freqBox n (lpFreqBound j),
    ((dyadicBump j (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m) •
      SmoothPeriodic.fourierChar m
  map_add' u v := by
    simp_rw [map_add, TempSeq.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [map_smul, TempSeq.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul]; congr 1; ring

/-- Smooth low-frequency cutoff `S_j u ∈ C^∞(𝕋ⁿ)` (finite trigonometric polynomial). -/
def lpLowSmooth {n : ℕ} (j : ℤ) : PeriodicDist n →ₗ[ℂ] SmoothPeriodic n where
  toFun u := ∑ m ∈ freqBox n (lpFreqBound j),
    ((dyadicLowBump j (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m) •
      SmoothPeriodic.fourierChar m
  map_add' u v := by
    simp_rw [map_add, TempSeq.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [map_smul, TempSeq.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul]; congr 1; ring

/-- Littlewood–Paley dyadic block `Δ_j : 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)`. -/
def lpBlock {n : ℕ} (j : ℤ) : PeriodicDist n →ₗ[ℂ] PeriodicDist n :=
  (smoothToDist n).comp (lpBlockSmooth j)

/-- Littlewood–Paley low-frequency operator `S_j : 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)`. -/
def lpLow {n : ℕ} (j : ℤ) : PeriodicDist n →ₗ[ℂ] PeriodicDist n :=
  (smoothToDist n).comp (lpLowSmooth j)

theorem fourierCoeff_lpBlockSmooth {n : ℕ} (j : ℤ) (u : PeriodicDist n) (m : Freq n) :
    (lpBlockSmooth j u).fourierCoeff m =
      (dyadicBump j (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m := by
  change (∑ k ∈ freqBox n (lpFreqBound j),
    ((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) •
      SmoothPeriodic.fourierChar k).fourierCoeff m = _
  rw [fourierCoeff_finset_sum_fourierChar]
  by_cases hm : m ∈ freqBox n (lpFreqBound j)
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have h0 : dyadicBump j (freqToEuc m) = 0 := by
      by_contra hne; exact hm (mem_freqBox_of_dyadicBump_ne_zero hne)
    simp [h0]

theorem fourierCoeff_lpLowSmooth {n : ℕ} (j : ℤ) (u : PeriodicDist n) (m : Freq n) :
    (lpLowSmooth j u).fourierCoeff m =
      (dyadicLowBump j (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m := by
  change (∑ k ∈ freqBox n (lpFreqBound j),
    ((dyadicLowBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n u k) •
      SmoothPeriodic.fourierChar k).fourierCoeff m = _
  rw [fourierCoeff_finset_sum_fourierChar]
  by_cases hm : m ∈ freqBox n (lpFreqBound j)
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have h0 : dyadicLowBump j (freqToEuc m) = 0 := by
      by_contra hne; exact hm (mem_freqBox_of_dyadicLowBump_ne_zero hne)
    simp [h0]

theorem fourierCoeff_lpBlock {n : ℕ} (j : ℤ) (u : PeriodicDist n) (m : Freq n) :
    PeriodicDist.fourierCoeff n (lpBlock j u) m =
      (dyadicBump j (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m := by
  rw [lpBlock, LinearMap.comp_apply, fourierCoeff_smoothToDist, fourierCoeff_lpBlockSmooth]

theorem fourierCoeff_lpLow {n : ℕ} (j : ℤ) (u : PeriodicDist n) (m : Freq n) :
    PeriodicDist.fourierCoeff n (lpLow j u) m =
      (dyadicLowBump j (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m := by
  rw [lpLow, LinearMap.comp_apply, fourierCoeff_smoothToDist, fourierCoeff_lpLowSmooth]

theorem lpLowSmooth_eq_sum {n : ℕ} (J : ℕ) (u : PeriodicDist n) :
    lpLowSmooth (J : ℤ) u = ∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ), lpBlockSmooth k u := by
  apply (smoothFourierEquiv n).injective; ext m
  change (lpLowSmooth (J : ℤ) u).fourierCoeff m =
    (∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ), lpBlockSmooth k u).fourierCoeff m
  have hfin : ∀ (S : Finset ℤ) (g : ℤ → SmoothPeriodic n),
      (∑ k ∈ S, g k).fourierCoeff m = ∑ k ∈ S, (g k).fourierCoeff m := fun S g => by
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
  rw [hfin, fourierCoeff_lpLowSmooth]
  simp_rw [fourierCoeff_lpBlockSmooth, ← Finset.sum_mul, ← Complex.ofReal_sum, sum_dyadicBump_Ico]

theorem lpLow_eq_sum {n : ℕ} (J : ℕ) (u : PeriodicDist n) :
    lpLow (J : ℤ) u = ∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ), lpBlock k u := by
  rw [lpLow, LinearMap.comp_apply, lpLowSmooth_eq_sum, map_sum]; rfl

/-! ### Resolution of identity, almost-orthogonality, and product localization -/

/-- Resolution of identity in `𝒟'(𝕋ⁿ)`: `S_J u → u` weakly as `J → ∞`. -/
theorem tendsto_lpLow_apply {n : ℕ} (u : PeriodicDist n) (φ : SmoothPeriodic n) :
    Tendsto (fun J : ℕ => lpLow (J : ℤ) u φ) atTop (𝓝 (u φ)) := by
  have heval : ∀ J : ℕ, lpLow (J : ℤ) u φ =
      ∑' m : Freq n, (dyadicLowBump (J : ℤ) (freqToEuc m) : ℂ) *
        (PeriodicDist.fourierCoeff n u m * φ.fourierCoeff (-m)) := fun J => by
    rw [PeriodicDist.apply_eq_tsum]
    exact tsum_congr fun m => by rw [fourierCoeff_lpLow, mul_assoc]
  simp_rw [heval]
  rw [PeriodicDist.apply_eq_tsum u φ]
  refine tendsto_tsum_of_dominated_convergence
    ((PeriodicDist.fourierCoeff n u).summable_mul_schw_neg (smoothToSchw n φ)).norm
    (fun m => ?_) (Eventually.of_forall fun J m => ?_)
  · obtain ⟨J₀, hJ₀'⟩ := exists_nat_gt ((4 / 3 : ℝ) * ‖freqToEuc m‖)
    have hJ₀ : (4 / 3 : ℝ) * ‖freqToEuc m‖ < (2 : ℝ) ^ J₀ :=
      hJ₀'.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := J₀)))
    refine tendsto_atTop_of_eventually_const (i₀ := J₀) fun J hJ => ?_
    have h1 : dyadicLowBump (J : ℤ) (freqToEuc m) = 1 := by
      have hnot : ¬((J : ℤ) ≤ -1) := by omega
      simp only [dyadicLowBump, hnot, ↓reduceIte]
      refine chi_eq_one_of_norm_le ?_
      rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
        zpow_neg, zpow_natCast]
      have hpow : (2 : ℝ) ^ J₀ ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hJ
      have hpos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      rw [inv_mul_le_iff₀ hpos]; linarith
    simp [h1]
  · rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (dyadicLowBump_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (dyadicLowBump_le_one _ _)

/-- Almost-orthogonality of Littlewood–Paley blocks: `Δ_j (Δ_k u) = 0` for `|j - k| ≥ 2`. -/
theorem lpBlock_lpBlock_eq_zero {n : ℕ} {j k : ℤ} (hjk : 2 ≤ |j - k|) (u : PeriodicDist n) :
    lpBlock j (lpBlock k u) = 0 := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (lpBlock j (lpBlock k u)) m = 0
  rw [fourierCoeff_lpBlock, fourierCoeff_lpBlock, ← mul_assoc, ← Complex.ofReal_mul,
    dyadicBump_mul_eq_zero hjk, Complex.ofReal_zero, zero_mul]

/-- Fourier coefficient of `e_k * ψ` is shifted by `k`: `(e_k * ψ)^(m) = ψ̂(m - k)`. -/
theorem fourierCoeff_fourierChar_mul {n : ℕ} (k : Freq n) (ψ : SmoothPeriodic n) (m : Freq n) :
    (SmoothPeriodic.fourierChar k * ψ).fourierCoeff m = ψ.fourierCoeff (m - k) := by
  rw [SmoothPeriodic.fourierCoeff, torusFourierCoeff, SmoothPeriodic.fourierCoeff,
    torusFourierCoeff, SmoothPeriodic.onTorus_mul, SmoothPeriodic.fourierChar_onTorus]
  congr 1; ext t
  simp only [ContinuousMap.mul_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  obtain ⟨x, rfl⟩ := torusMk_surjective n t
  simp only [mFourier_torusMk, ← Complex.exp_add]
  congr 1
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_neg, Int.cast_sub]; ring

/-- Convolution formula for products when the left factor has finite Fourier support `F`. -/
theorem fourierCoeff_mul_of_finset_sum {n : ℕ} (F : Finset (Freq n)) (c : Freq n → ℂ)
    (ψ : SmoothPeriodic n) (m : Freq n) :
    ((∑ k ∈ F, c k • SmoothPeriodic.fourierChar k) * ψ).fourierCoeff m =
      ∑ k ∈ F, c k * ψ.fourierCoeff (m - k) := by
  have hmul : (∑ k ∈ F, c k • SmoothPeriodic.fourierChar k) * ψ =
      ∑ k ∈ F, c k • (SmoothPeriodic.fourierChar k * ψ) := by
    ext x
    have hfin_eval : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
        (∑ k ∈ S, g k) x = ∑ k ∈ S, g k x := fun S g => by
      classical
      induction S using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.add_apply, ih]
    change ((∑ k ∈ F, c k • SmoothPeriodic.fourierChar k) * ψ) x =
      (∑ k ∈ F, c k • (SmoothPeriodic.fourierChar k * ψ)) x
    rw [SmoothPeriodic.mul_apply, hfin_eval, hfin_eval, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_assoc]
  rw [hmul]
  have hfin : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
      (∑ k ∈ S, g k).fourierCoeff m = ∑ k ∈ S, (g k).fourierCoeff m := fun S g => by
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
  exact Finset.sum_congr rfl fun k _ => by
    rw [SmoothPeriodic.fourierCoeff_smul, fourierCoeff_fourierChar_mul]

/-- Product frequency localization: `Δ_j (S_{k-1} u * Δ_k v) = 0` for `|j - k| ≥ 5`. -/
theorem lpBlock_mul_lpLow_lpBlock_eq_zero {n : ℕ} {j k : ℤ} (hjk : 5 ≤ |j - k|)
    (u v : PeriodicDist n) :
    lpBlock j (smoothToDist n (lpLowSmooth (k - 1) u * lpBlockSmooth k v)) = 0 := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n
      (lpBlock j (smoothToDist n (lpLowSmooth (k - 1) u * lpBlockSmooth k v))) m = 0
  rw [fourierCoeff_lpBlock, fourierCoeff_smoothToDist]
  change (dyadicBump j (freqToEuc m) : ℂ) *
      ((∑ m₁ ∈ freqBox n (lpFreqBound (k - 1)),
        ((dyadicLowBump (k - 1) (freqToEuc m₁) : ℂ) * PeriodicDist.fourierCoeff n u m₁) •
          SmoothPeriodic.fourierChar m₁) * lpBlockSmooth k v).fourierCoeff m = 0
  rw [fourierCoeff_mul_of_finset_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun m₁ _ => ?_
  rw [fourierCoeff_lpBlockSmooth]
  by_cases h1 : dyadicLowBump (k - 1) (freqToEuc m₁) = 0
  · simp [h1]
  · by_cases h2 : dyadicBump k (freqToEuc (m - m₁)) = 0
    · simp [h2]
    · have hm_eq : freqToEuc m = freqToEuc m₁ + freqToEuc (m - m₁) := by
        ext i; simp [freqToEuc, freqToReal]
      have h0 : dyadicBump j (freqToEuc m) = 0 := by
        rw [hm_eq]; exact dyadicBump_add_eq_zero_of_five_le hjk h1 h2
      simp [h0]

end BotgeAnalysis3Lean.LittlewoodPaley
