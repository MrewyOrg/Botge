/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.MatrixSquareRootCore
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Balakrishnan Resolvent Hermitian Matrix Square Root

Builds the positive-definite Hermitian matrix symbol square root for **Theorem 5.2**
(`thm:book-garding-coercivity`) of Analysis Book Three (valid for ALL spatial regularities
`r > 0`):

* `IsCoerciveHermitianSymbol`: coercive positive-definite Hermitian matrix symbol predicate.
* `exists_matSymSqrt`: constructs `B ∈ Γ^{m/2}_r(𝕋ⁿ; ℂ^{N × N})` satisfying pointwise Hermiticity
  and `B(x, ξ)² = A(x, ξ)` for all `‖ξ‖ ≥ 2 R₀` and `x : Torus n`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix ComplexConjugate
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 2. Coercive Hermitian symbols and scalar Balakrishnan integral -/

/-- Coercive Hermitian matrix symbol predicate on `Γ^m_r(𝕋ⁿ; ℂ^{N × N})`:
for `‖ξ‖ ≥ R₀ ≥ 1` and all `x : Torus n`, `A(x, ξ)` is Hermitian and satisfies
`c ‖ξ‖^m ‖v‖² ≤ Re ⟨v, A(x, ξ) v⟩`. -/
def IsCoerciveHermitianSymbol {n N : ℕ} {m r : ℝ} (hr : 0 < r)
    (A : MatrixSymbol n N m r) (c R₀ : ℝ) : Prop :=
  0 < c ∧ 1 ≤ R₀ ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ → ∀ x : Torus n,
    (matEvalAt hr (matSymVal A ξ) x).IsHermitian ∧
    ∀ v : EuclideanSpace ℂ (Fin N),
      c * ‖ξ‖ ^ m * ‖v‖ ^ 2 ≤
        (star (WithLp.ofLp v) ⬝ᵥ
          (matEvalAt hr (matSymVal A ξ) x).mulVec (WithLp.ofLp v)).re


/-! ### 3. Normalized Balakrishnan resolvent and modular square-root construction -/

/-- Normalized symbol `Q(ξ) = ⟨ξ⟩^{-m} A(ξ)` in `MatMetivier n N r`. -/
private def balakNormQ {n N : ℕ} {m r : ℝ} (A : MatrixSymbol n N m r)
    (ξ : EuclideanSpace ℝ (Fin n)) : MatMetivier n N r :=
  (((eucBracket ξ) ^ (-m) : ℝ) : ℂ) • matSymVal A ξ

/-- Resolvent family `A_t(ξ) = (t/(1+t)) I_N + (1/(1+t)) Q(ξ)`. -/
private def balakAt {n N : ℕ} {m r : ℝ} (A : MatrixSymbol n N m r) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : MatMetivier n N r :=
  ((t / (1 + t) : ℝ) : ℂ) • matMetivierOne n N r +
    (((1 + t)⁻¹ : ℝ) : ℂ) • balakNormQ A ξ

/-- Eigenvalue lower bound via the unitary columns of `hH.spectral_theorem`. -/
private theorem eigenvalues_ge_of_coercive {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hH : M.IsHermitian) {c : ℝ}
    (hco : ∀ v : EuclideanSpace ℂ (Fin N),
      c * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ M.mulVec (WithLp.ofLp v)).re)
    (k : Fin N) : c ≤ hH.eigenvalues k := by
  let V : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hVVs : star V * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : M = V * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * star V := by
    simpa [Unitary.conjStarAlgAut_apply, V, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hH.spectral_theorem
  let vk : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun i => V i k)
  have hnorm_sq : ‖vk‖ ^ 2 = 1 := by
    have hkk := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A k k) hVVs
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hkk
    have hre : (∑ i : Fin N, star (V i k) * V i k).re = 1 := by
      have := congrArg Complex.re hkk; simpa using this
    rw [EuclideanSpace.norm_sq_eq]
    rw [← hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show star (V i k) * V i k = ((‖V i k‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow], Complex.ofReal_re]
  have hdot : star (WithLp.ofLp vk) ⬝ᵥ M.mulVec (WithLp.ofLp vk) = (hH.eigenvalues k : ℂ) := by
    have hsvk : (star V).mulVec (WithLp.ofLp vk) = Pi.single k (1 : ℂ) := by
      ext j
      change ∑ i : Fin N, (star V) j i * V i k = (Pi.single k (1 : ℂ) : Fin N → ℂ) j
      rw [← Matrix.mul_apply, hVVs, Matrix.one_apply, Pi.single_apply]
    conv_lhs => rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsvk,
      show (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).mulVec (Pi.single k (1 : ℂ)) =
        fun j => (hH.eigenvalues j : ℂ) * if j = k then 1 else 0 from
          funext fun j => by rw [Matrix.mulVec_diagonal, Pi.single_apply]]
    have hmul : V.mulVec (fun j => (hH.eigenvalues j : ℂ) * if j = k then 1 else 0) =
        (hH.eigenvalues k : ℂ) • WithLp.ofLp vk := by
      ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, vk]
      rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hjk])
        (fun h => (h (Finset.mem_univ k)).elim)]
      simp [mul_comm]
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hkk := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A k k) hVVs
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hkk
    rw [show star (WithLp.ofLp vk) ⬝ᵥ WithLp.ofLp vk = 1 by
      simpa [dotProduct, vk] using hkk, mul_one]
  have h := hco vk
  rw [hnorm_sq, mul_one, hdot, Complex.ofReal_re] at h
  exact h

/-- Smoothness and order-0 symbol bounds for `balakNormQ A` on `{‖ξ‖ > R₀}`, plus pointwise
coercivity and determinant lower bounds for `balakAt A t ξ`. -/
private theorem balakNormQ_and_At_bounds {n N : ℕ} {m r c R₀ : ℝ} {hr : 0 < r}
    {A : MatrixSymbol n N m r} (hA : IsCoerciveHermitianSymbol hr A c R₀) :
    let c₀ : ℝ := c * min 1 ((2 : ℝ) ^ (-m / 2))
    let c₁ : ℝ := (min 1 c₀) ^ N
    let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
    0 < c₀ ∧ 0 < c₁ ∧ ContDiffOn ℝ (⊤ : ℕ∞) (balakNormQ A) U ∧
    (∀ k : ℕ, ∃ S : ℝ, 0 ≤ S ∧ ∀ ξ ∈ U,
      (eucBracket ξ) ^ (k : ℝ) * ‖iteratedFDeriv ℝ k (balakNormQ A) ξ‖ ≤ S) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ →
      ‖balakAt A t ξ‖ ≤ ‖matMetivierOne n N r‖ + matSymSeminorm 0 A) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ → ∀ x : Torus n,
      (matEvalAt hr (balakNormQ A ξ) x).IsHermitian ∧
      (∀ v : EuclideanSpace ℂ (Fin N), c₀ * ‖v‖ ^ 2 ≤
        (star (WithLp.ofLp v) ⬝ᵥ
          (matEvalAt hr (balakNormQ A ξ) x).mulVec (WithLp.ofLp v)).re)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ → ∀ x : Torus n,
      c₁ ≤ ‖(matEvalAt hr (balakAt A t ξ) x).det‖) := by
  set c₀ : ℝ := c * min 1 ((2 : ℝ) ^ (-m / 2))
  set c₁ : ℝ := (min 1 c₀) ^ N
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU_sub : U ⊆ {ξ | (1 / 4 : ℝ) < ‖ξ‖} := fun ξ (hξ : R₀ < ‖ξ‖) =>
    show (1 / 4 : ℝ) < ‖ξ‖ by linarith [hA.2.1]
  have hc₀ : 0 < c₀ := mul_pos hA.1 (lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _))
  have hc₁ : 0 < c₁ := pow_pos (lt_min zero_lt_one hc₀) N
  let phi : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => (eucBracket ξ) ^ (-m)
  have hphi_eq : phi = fun ξ => (1 + ‖ξ‖ ^ 2) ^ (-m / 2) := funext fun ξ => by
    unfold phi eucBracket; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hphi_cd : ContDiff ℝ (⊤ : ℕ∞) phi := by
    rw [hphi_eq]
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
      fun ξ => (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
  have hQ_eq : balakNormQ A = fun ζ => phi ζ • matSymVal A ζ := funext fun ζ => by
    funext i j; dsimp only [balakNormQ, phi, Pi.smul_apply]
    rw [← algebraMap_smul ℂ]; rfl
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (balakNormQ A) U := by
    rw [hQ_eq]; exact hphi_cd.contDiffOn.smul ((contDiffOn_matSymVal A).mono hU_sub)
  have hQ_bd : ∀ k : ℕ, ∃ S : ℝ, 0 ≤ S ∧ ∀ ξ ∈ U,
      (eucBracket ξ) ^ (k : ℝ) * ‖iteratedFDeriv ℝ k (balakNormQ A) ξ‖ ≤ S := fun k => by
    choose Cq hCq0 hCq using fun q => exists_norm_iteratedFDeriv_eucBracket_rpow n (-m) q
    set Cphi : ℝ := ∑ q ∈ Finset.range (k + 1), Cq q
    set Sa : ℝ := ∑ q ∈ Finset.range (k + 1), matSymSeminorm q A
    have hCphi0 : 0 ≤ Cphi := Finset.sum_nonneg fun q _ => hCq0 q
    have hSa0 : 0 ≤ Sa := Finset.sum_nonneg fun q _ => matSymSeminorm_nonneg q A
    refine ⟨(2 : ℝ) ^ k * Cphi * Sa, by positivity, fun ξ hξ => ?_⟩
    rw [hQ_eq]
    have hleib := norm_iteratedFDerivWithin_smul_le_leibniz hU_open hphi_cd.contDiffOn
      ((contDiffOn_matSymVal A).mono hU_sub) hξ (k := k) (by simp)
    refine (mul_le_mul_of_nonneg_left hleib (by positivity [eucBracket_pos ξ])).trans ?_
    rw [Finset.mul_sum]
    have hterm : ∀ q ∈ Finset.range (k + 1),
        (eucBracket ξ) ^ (k : ℝ) * ((k.choose q : ℝ) * ‖iteratedFDeriv ℝ q phi ξ‖ *
          ‖iteratedFDeriv ℝ (k - q) (matSymVal A) ξ‖) ≤ (k.choose q : ℝ) * (Cphi * Sa) :=
      fun q hq => by
        have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
        have h1 : ‖iteratedFDeriv ℝ q phi ξ‖ ≤ Cphi * (eucBracket ξ) ^ (-((q : ℝ) + m)) := by
          have h' := (hCq q ξ).trans (Finset.single_le_sum (fun j _ => hCq0 j) hq)
          rw [sub_neg_eq_add] at h'
          rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos _), mul_comm]; exact h'
        have h2 : ‖iteratedFDeriv ℝ (k - q) (matSymVal A) ξ‖ ≤
            Sa * (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) - m)) := by
          have hsm : (eucBracket ξ) ^ (((k - q : ℕ) : ℝ) - m) *
              ‖iteratedFDeriv ℝ (k - q) (matSymVal A) ξ‖ ≤ matSymSeminorm (k - q) A := by
            refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_matSymVal_le A (k - q)
              (hU_sub hξ)) (by positivity)).trans ?_
            rw [Finset.mul_sum]; unfold matSymSeminorm
            exact Finset.sum_le_sum fun i _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun j _ =>
                le_symbolSeminorm le_rfl (A i j) (by change R₀ < ‖ξ‖ at hξ; linarith [hA.2.1])
          have h' := hsm.trans (Finset.single_le_sum (f := fun j => matSymSeminorm j A)
            (fun j _ => matSymSeminorm_nonneg j A)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le k q))))
          rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos _), mul_comm]; exact h'
        have hpow : (eucBracket ξ) ^ (k : ℝ) *
            ((eucBracket ξ) ^ (-((q : ℝ) + m)) *
              (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) - m))) = 1 := by
          rw [← Real.rpow_add hbr_pos, ← Real.rpow_add hbr_pos,
            show (k : ℝ) + (-((q : ℝ) + m) + -(((k - q : ℕ) : ℝ) - m)) = 0 by
              rw [Nat.cast_sub hqk]; ring, Real.rpow_zero]
        calc _ ≤ (eucBracket ξ) ^ (k : ℝ) *
                ((k.choose q : ℝ) * (Cphi * (eucBracket ξ) ^ (-((q : ℝ) + m))) *
                  (Sa * (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) - m)))) := by gcongr
          _ = (k.choose q : ℝ) * (Cphi * Sa * ((eucBracket ξ) ^ (k : ℝ) *
                ((eucBracket ξ) ^ (-((q : ℝ) + m)) *
                  (eucBracket ξ) ^ (-(((k - q : ℕ) : ℝ) - m))))) := by ring
          _ = _ := by rw [hpow, mul_one]
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.sum_mul, show (∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ)) = (2 : ℝ) ^ k by
      exact_mod_cast Nat.sum_range_choose k]; ring
  have hAt_norm : ∀ t : ℝ, 0 ≤ t → ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ →
      ‖balakAt A t ξ‖ ≤ ‖matMetivierOne n N r‖ + matSymSeminorm 0 A := fun t ht ξ hξ => by
    have hQ : ‖balakNormQ A ξ‖ ≤ matSymSeminorm 0 A := by
      unfold matSymSeminorm
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => symbolSeminorm_nonneg 0 _)]; intro i
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => symbolSeminorm_nonneg 0 _)]; intro j
      change ‖(((eucBracket ξ) ^ (-m) : ℝ) : ℂ) • (A i j).val ξ‖ ≤ _
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos (eucBracket_pos ξ) (-m)).le]
      have h0 := le_symbolSeminorm (N := 0) (k := 0) le_rfl (A i j) (ξ := ξ)
        (by linarith [hA.2.1, hξ])
      rw [Nat.cast_zero, zero_sub, norm_iteratedFDeriv_zero] at h0
      exact h0.trans ((Finset.single_le_sum (f := fun j' : Fin N => symbolSeminorm 0 (A i j'))
        (fun _ _ => symbolSeminorm_nonneg 0 _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' : Fin N => ∑ j' : Fin N, symbolSeminorm 0 (A i' j'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => symbolSeminorm_nonneg 0 _)
          (Finset.mem_univ i)))
    have h1t : 0 < 1 + t := by linarith
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ht h1t.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one h1t).mpr (by linarith))
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans hQ
  have hQ_co : ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ → ∀ x : Torus n,
      (matEvalAt hr (balakNormQ A ξ) x).IsHermitian ∧
      (∀ v : EuclideanSpace ℂ (Fin N), c₀ * ‖v‖ ^ 2 ≤
        (star (WithLp.ofLp v) ⬝ᵥ
          (matEvalAt hr (balakNormQ A ξ) x).mulVec (WithLp.ofLp v)).re) := fun ξ hξ x => by
    have hξ_ge1 : (1 : ℝ) ≤ ‖ξ‖ := hA.2.1.trans hξ
    have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
    have hlam_pos : 0 < (eucBracket ξ) ^ (-m) := Real.rpow_pos_of_pos hbr_pos (-m)
    have hQev : matEvalAt hr (balakNormQ A ξ) x =
        (((eucBracket ξ) ^ (-m) : ℝ) : ℂ) • matEvalAt hr (matSymVal A ξ) x := by
      ext i j; exact congrArg (fun f : C(Torus n, ℂ) => f x)
        (map_smul (metivierToContinuous n hr) _ ((A i j).val ξ))
    have hbr_le : eucBracket ξ ≤ Real.sqrt 2 * ‖ξ‖ := by
      calc eucBracket ξ = Real.sqrt (1 + ‖ξ‖ ^ 2) := rfl
        _ ≤ Real.sqrt (2 * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hξ_ge1])
        _ = Real.sqrt 2 * ‖ξ‖ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg ξ)]
    have hbr_ge : ‖ξ‖ ≤ eucBracket ξ := by
      calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
        _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hratio : min 1 ((2 : ℝ) ^ (-m / 2)) ≤ (eucBracket ξ) ^ (-m) * ‖ξ‖ ^ m := by
      rw [show (eucBracket ξ) ^ (-m) * ‖ξ‖ ^ m = (‖ξ‖ / eucBracket ξ) ^ m by
        rw [Real.div_rpow (norm_nonneg ξ) hbr_pos.le, Real.rpow_neg hbr_pos.le, inv_mul_eq_div]]
      rcases le_or_gt 0 m with hm | hm
      · refine (min_le_right 1 _).trans ?_
        have hlo : (Real.sqrt 2)⁻¹ ≤ ‖ξ‖ / eucBracket ξ :=
          (le_div_iff₀ hbr_pos).mpr
            ((inv_mul_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr hbr_le)
        rw [show (2 : ℝ) ^ (-m / 2) = ((Real.sqrt 2)⁻¹) ^ m by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two]
          congr 1; ring]
        exact Real.rpow_le_rpow (by positivity) hlo hm
      · exact (min_le_left 1 _).trans (by
          simpa using Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) hbr_pos)
            ((div_le_one hbr_pos).mpr hbr_ge) hm.le)
    refine ⟨by rw [hQev]; exact isHermitian_smul_real (hA.2.2 ξ hξ x).1 _, fun v => ?_⟩
    rw [hQev, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    calc c₀ * ‖v‖ ^ 2 ≤ (c * ((eucBracket ξ) ^ (-m) * ‖ξ‖ ^ m)) * ‖v‖ ^ 2 := by
          dsimp only [c₀]; gcongr; exact hA.1.le
      _ = (eucBracket ξ) ^ (-m) * (c * ‖ξ‖ ^ m * ‖v‖ ^ 2) := by ring
      _ ≤ (eucBracket ξ) ^ (-m) * _ :=
          mul_le_mul_of_nonneg_left ((hA.2.2 ξ hξ x).2 v) hlam_pos.le
  have hAt_det : ∀ t : ℝ, 0 ≤ t → ∀ ξ : EuclideanSpace ℝ (Fin n), R₀ ≤ ‖ξ‖ → ∀ x : Torus n,
      c₁ ≤ ‖(matEvalAt hr (balakAt A t ξ) x).det‖ := fun t ht ξ hξ x => by
    have ⟨hQ_herm, hQ_c⟩ := hQ_co ξ hξ x
    have h1t : 0 < 1 + t := by linarith
    have hAt_ev : matEvalAt hr (balakAt A t ξ) x =
        ((t / (1 + t) : ℝ) : ℂ) • 1 +
          (((1 + t)⁻¹ : ℝ) : ℂ) • matEvalAt hr (balakNormQ A ξ) x := by
      ext i j
      simp only [matEvalAt, balakAt, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.smul_apply]
      have hI : metivierToContinuous n hr (matMetivierOne n N r i j) x =
          (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
        simp only [matMetivierOne, Matrix.one_apply]; split_ifs
        · exact congrArg (fun g : C(Torus n, ℂ) => g x) (metivierToContinuous_metivierOne hr)
        · simp
      rw [hI]
    let V : Matrix (Fin N) (Fin N) ℂ := (hQ_herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    have hVV : V * star V = 1 := Unitary.coe_mul_star_self hQ_herm.eigenvectorUnitary
    have hspec : matEvalAt hr (balakNormQ A ξ) x =
        V * Matrix.diagonal (fun k => (hQ_herm.eigenvalues k : ℂ)) * star V := by
      simpa [Unitary.conjStarAlgAut_apply, V, Function.comp_def, RCLike.ofReal_real_eq_id] using
        hQ_herm.spectral_theorem
    have hdiag_eq : matEvalAt hr (balakAt A t ξ) x = V * Matrix.diagonal (fun k =>
        ((t / (1 + t) + (1 + t)⁻¹ * hQ_herm.eigenvalues k : ℝ) : ℂ)) * star V := by
      calc matEvalAt hr (balakAt A t ξ) x
          = ((t / (1 + t) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
              (((1 + t)⁻¹ : ℝ) : ℂ) • matEvalAt hr (balakNormQ A ξ) x := hAt_ev
        _ = ((t / (1 + t) : ℝ) : ℂ) • (V * star V) +
              (((1 + t)⁻¹ : ℝ) : ℂ) •
                (V * Matrix.diagonal (fun k => (hQ_herm.eigenvalues k : ℂ)) * star V) := by
            rw [hVV]; congr 2
        _ = V * (((t / (1 + t) : ℝ) : ℂ) • 1 + (((1 + t)⁻¹ : ℝ) : ℂ) • Matrix.diagonal _) *
              star V := by
            rw [hVV, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← hVV]
        _ = _ := by
            congr 2; ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
              Matrix.diagonal_apply, smul_eq_mul]
            split_ifs <;> push_cast <;> ring
    rw [hdiag_eq, Matrix.det_mul, Matrix.det_mul,
      show V.det * (Matrix.diagonal _).det * (star V).det =
        (V.det * (star V).det) * (Matrix.diagonal _).det by ring,
      ← Matrix.det_mul, hVV, Matrix.det_one, one_mul, Matrix.det_diagonal, norm_prod]
    have hterm : ∀ k : Fin N,
        min 1 c₀ ≤ ‖((t / (1 + t) + (1 + t)⁻¹ * hQ_herm.eigenvalues k : ℝ) : ℂ)‖ := fun k => by
      have hlam := eigenvalues_ge_of_coercive hQ_herm hQ_c k
      have hlam_nn : 0 ≤ t / (1 + t) + (1 + t)⁻¹ * hQ_herm.eigenvalues k :=
        add_nonneg (div_nonneg ht h1t.le)
          (mul_nonneg (inv_nonneg.mpr h1t.le) (le_trans hc₀.le hlam))
      rw [Complex.norm_real, Real.norm_of_nonneg hlam_nn]
      have hsum : t / (1 + t) + (1 + t)⁻¹ = 1 := by field_simp [h1t.ne']; ring
      have hw1 : 0 ≤ t / (1 + t) := div_nonneg ht h1t.le
      have hw2 : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr h1t.le
      nlinarith [min_le_left 1 c₀, min_le_right 1 c₀]
    have hprod_le : ∀ S : Finset (Fin N), (min 1 c₀) ^ S.card ≤
        ∏ k ∈ S, ‖((t / (1 + t) + (1 + t)⁻¹ * hQ_herm.eigenvalues k : ℝ) : ℂ)‖ := fun S => by
      classical
      induction S using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact mul_le_mul (hterm a) ih (pow_nonneg (lt_min zero_lt_one hc₀).le _) (norm_nonneg _)
    simpa [Finset.card_univ, Fintype.card_fin] using hprod_le Finset.univ
  exact ⟨hc₀, hc₁, hQ_cd, hQ_bd, hAt_norm, hQ_co, hAt_det⟩

/-- Smoothness and uniform resolvent derivative bounds for `Zprod` and `Gprod`. -/
private theorem balakGprod_smooth_and_bounds {n N : ℕ} {m r c R₀ : ℝ} {hr : 0 < r}
    {A : MatrixSymbol n N m r} (hA : IsCoerciveHermitianSymbol hr A c R₀) :
    let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
    let Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {p | 0 < p.1 ∧ R₀ < ‖p.2‖}
    ∃ Zprod Gprod : ℝ × EuclideanSpace ℝ (Fin n) → MatMetivier n N r,
      ContDiffOn ℝ (⊤ : ℕ∞) Gprod Ω ∧
      (∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ t : ℝ, 0 < t → ∀ ξ ∈ U,
        ‖iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ‖ ≤
          C_k * (1 + t)⁻¹ * (eucBracket ξ) ^ (-(k : ℝ))) ∧
      (∀ t : ℝ, 0 < t → ∀ ξ ∈ U,
        (∃ c' : ℝ, 0 < c' ∧ ∀ y : Torus n, c' ≤ ‖(matEvalAt hr (balakAt A t ξ) y).det‖) ∧
        (∀ hex : ∃ c' : ℝ, 0 < c' ∧ ∀ y : Torus n,
            c' ≤ ‖(matEvalAt hr (balakAt A t ξ) y).det‖,
          Zprod (t, ξ) = matMetivierInv hr (balakAt A t ξ) hex) ∧
        Gprod (t, ξ) =
          (((1 + t)⁻¹ : ℝ) : ℂ) • matMetivierMul hr (Zprod (t, ξ)) (balakNormQ A ξ)) := by
  classical
  obtain ⟨hc₀, hc₁, hQ_cd, hQ_bd, hAt_norm, hQ_co, hAt_det⟩ := balakNormQ_and_At_bounds hA
  set B_at : ℝ := ‖matMetivierOne n N r‖ + matSymSeminorm 0 A
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  let Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {p | 0 < p.1 ∧ R₀ < ‖p.2‖}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
  choose S_Q hSQ0 hSQ using hQ_bd
  let Aprod : ℝ × EuclideanSpace ℝ (Fin n) → MatMetivier n N r := fun p => balakAt A p.1 p.2
  have hAprod_cd : ContDiffOn ℝ (⊤ : ℕ∞) Aprod Ω :=
    ((Complex.ofRealCLM.contDiff.contDiffOn.comp (contDiffOn_fst.div
      (contDiffOn_const.add contDiffOn_fst) fun p hp => by linarith [hp.1])
      (mapsTo_univ _ _)).smul contDiffOn_const).add
    ((Complex.ofRealCLM.contDiff.contDiffOn.comp ((contDiffOn_const.add contDiffOn_fst).inv
      fun p hp => by linarith [hp.1]) (mapsTo_univ _ _)).smul
      (hQ_cd.comp contDiffOn_snd fun _ hp => hp.2))
  let Zprod : ℝ × EuclideanSpace ℝ (Fin n) → MatMetivier n N r := fun p =>
    if h : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n, c' ≤ ‖(matEvalAt hr (Aprod p) x).det‖ then
      matMetivierInv hr (Aprod p) h
    else 0
  have hZprod_cd : ContDiffOn ℝ (⊤ : ℕ∞) Zprod Ω :=
    contDiffOn_matMetivierInv_comp hr hΩ_open hAprod_cd hc₁ fun p hp x =>
      hAt_det p.1 hp.1.le p.2 hp.2.le x
  let Gprod : ℝ × EuclideanSpace ℝ (Fin n) → MatMetivier n N r := fun p =>
    (((1 + p.1)⁻¹ : ℝ) : ℂ) • matMetivierMul hr (Zprod p) (balakNormQ A p.2)
  have hGprod_cd : ContDiffOn ℝ (⊤ : ℕ∞) Gprod Ω :=
    (Complex.ofRealCLM.contDiff.contDiffOn.comp ((contDiffOn_const.add contDiffOn_fst).inv
      fun p hp => by linarith [hp.1]) (mapsTo_univ _ _)).smul
    (((matMetivierMulRealCLM n N hr).contDiff.contDiffOn.comp hZprod_cd
      (mapsTo_univ _ _)).clm_apply (hQ_cd.comp contDiffOn_snd fun _ hp => hp.2))
  obtain ⟨K₀, hK₀, hinv_bd⟩ :=
    exists_matMetivierInv_bound n N hr hc₁ (by positivity [matSymSeminorm_nonneg 0 A] : 0 ≤ B_at)
  have hZ_bd : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ t : ℝ, 0 < t → ∀ ξ ∈ U,
      (eucBracket ξ) ^ (k : ℝ) * ‖iteratedFDeriv ℝ k (fun ζ => Zprod (t, ζ)) ξ‖ ≤ M_k :=
    fun k => by
      obtain ⟨Mk, hMk0, hMk⟩ := exists_norm_iteratedFDeriv_matInv_ode_uniform
        (I := {t : ℝ // 0 < t}) (matLeftMulCompCLM n N hr) (matRightMulCompCLM n N hr) hU_open
        (y := fun t ζ => Zprod (t.1, ζ)) (g := fun t ζ => Aprod (t.1, ζ))
        (fun t => hZprod_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hζ => ⟨t.2, hζ⟩)
        (fun t => hAprod_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hζ => ⟨t.2, hζ⟩)
        (fun t ξ hξ => by
          have hMd : HasFDerivAt (fun ζ => Aprod (t.1, ζ))
              (fderiv ℝ (fun ζ => Aprod (t.1, ζ)) ξ) ξ :=
            (((hAprod_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
              (fun _ hζ => ⟨t.2, hζ⟩)).contDiffAt (hU_open.mem_nhds hξ)).differentiableAt
              (by simp)).hasFDerivAt
          have hfd := hasFDerivAt_matMetivierInv_comp hr hMd hc₁
            (Filter.Eventually.mono (hU_open.mem_nhds hξ) fun ζ hζ =>
              hAt_det t.1 t.2.le ζ hζ.le)
          have heq : Zprod (t.1, ξ) = matMetivierInv hr (Aprod (t.1, ξ))
              ⟨(min 1 (c * min 1 ((2 : ℝ) ^ (-m / 2)))) ^ N, hc₁,
                fun x => hAt_det t.1 t.2.le ξ hξ.le x⟩ := by
            dsimp only [Zprod]; simp only [show ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n,
              c' ≤ ‖(matEvalAt hr (Aprod (t.1, ξ)) x).det‖ from
              ⟨_, hc₁, fun x => hAt_det t.1 t.2.le ξ hξ.le x⟩, ↓reduceDIte]
          rw [hfd.fderiv, ← heq]; rfl)
        hK₀ (fun t ξ hξ => by
          have hex : ∃ c' : ℝ, 0 < c' ∧ ∀ x : Torus n,
              c' ≤ ‖(matEvalAt hr (Aprod (t.1, ξ)) x).det‖ :=
            ⟨_, hc₁, fun x => hAt_det t.1 t.2.le ξ hξ.le x⟩
          dsimp only [Zprod]; simp only [hex, ↓reduceDIte]
          exact hinv_bd _ hex (hAt_norm t.1 t.2.le ξ hξ.le)
            (fun x => hAt_det t.1 t.2.le ξ hξ.le x))
        (S_g := fun j => if j = 0 then B_at else S_Q j)
        (fun j => by
          split_ifs
          · positivity [matSymSeminorm_nonneg 0 A]
          · exact hSQ0 j)
        (fun t j ξ hξ => by
          cases j with
          | zero =>
            simp only [↓reduceIte, Nat.cast_zero, Real.rpow_zero, one_mul,
              norm_iteratedFDeriv_zero]
            exact hAt_norm t.1 t.2.le ξ hξ.le
          | succ j' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            have hsc : (fun ζ => Aprod (t.1, ζ)) =
                (fun _ => ((t.1 / (1 + t.1) : ℝ) : ℂ) • matMetivierOne n N r) +
                ((1 + t.1)⁻¹ : ℝ) • balakNormQ A := funext fun ζ => by
              dsimp only [Aprod, balakAt, Pi.add_apply, Pi.smul_apply]
              rw [← algebraMap_smul ℂ ((1 + t.1)⁻¹ : ℝ)]; rfl
            have hQ_at : ContDiffAt ℝ (j' + 1 : ℕ) (balakNormQ A) ξ :=
              (hQ_cd.contDiffAt (hU_open.mem_nhds hξ)).of_le (by simp)
            rw [hsc,
              iteratedFDeriv_add_apply (f := fun _ => _) (g := ((1 + t.1)⁻¹ : ℝ) • balakNormQ A)
                contDiffAt_const (hQ_at.const_smul ((1 + t.1)⁻¹ : ℝ)),
              iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply, zero_add,
              iteratedFDeriv_const_smul_apply hQ_at,
              norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [t.2]))]
            calc (eucBracket ξ) ^ ((j' + 1 : ℕ) : ℝ) *
                    ((1 + t.1)⁻¹ * ‖iteratedFDeriv ℝ (j' + 1) (balakNormQ A) ξ‖)
                ≤ (eucBracket ξ) ^ ((j' + 1 : ℕ) : ℝ) *
                    (1 * ‖iteratedFDeriv ℝ (j' + 1) (balakNormQ A) ξ‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right
                      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (le_of_lt t.2)))
                      (norm_nonneg _))
                    (Real.rpow_nonneg (eucBracket_pos ξ).le _)
              _ ≤ S_Q (j' + 1) := by rw [one_mul]; exact hSQ (j' + 1) ξ hξ) k
      exact ⟨Mk, hMk0, fun t ht ξ hξ => hMk ⟨t, ht⟩ ξ hξ⟩
  choose MZ hMZ0 hMZ using hZ_bd
  have hG_bd : ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ t : ℝ, 0 < t → ∀ ξ ∈ U,
      ‖iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ‖ ≤
        C_k * (1 + t)⁻¹ * (eucBracket ξ) ^ (-(k : ℝ)) := fun k => by
    set S_z : ℝ := ∑ q ∈ Finset.range (k + 1), MZ q
    set S_q : ℝ := ∑ q ∈ Finset.range (k + 1), S_Q q
    have hSz0 : 0 ≤ S_z := Finset.sum_nonneg fun q _ => hMZ0 q
    have hSq0 : 0 ≤ S_q := Finset.sum_nonneg fun q _ => hSQ0 q
    refine ⟨‖matMetivierMulRealCLM n N hr‖ * (2 : ℝ) ^ k * S_z * S_q, by positivity,
      fun t ht ξ hξ => ?_⟩
    have hG_eq : (fun ζ => Gprod (t, ζ)) =
        (1 + t)⁻¹ • (fun ζ => matMetivierMulRealCLM n N hr (Zprod (t, ζ)) (balakNormQ A ζ)) :=
      funext fun ζ => by
        dsimp only [Gprod, Pi.smul_apply]
        rw [← algebraMap_smul ℂ ((1 + t)⁻¹ : ℝ)]; rfl
    have hZt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun ζ => Zprod (t, ζ)) U :=
      hZprod_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hζ => ⟨ht, hζ⟩
    have hprod_cd : ContDiffAt ℝ (k : ℕ∞)
        (fun ζ => matMetivierMulRealCLM n N hr (Zprod (t, ζ)) (balakNormQ A ζ)) ξ :=
      ((((matMetivierMulRealCLM n N hr).contDiff.contDiffOn.comp hZt_cd
        (mapsTo_univ _ _)).clm_apply hQ_cd).contDiffAt (hU_open.mem_nhds hξ)).of_le (by simp)
    rw [hG_eq, iteratedFDeriv_const_smul_apply hprod_cd, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    have hleib := (matMetivierMulRealCLM n N hr).norm_iteratedFDerivWithin_le_of_bilinear
      (hZt_cd.of_le (by simp)) (hQ_cd.of_le (by simp)) hU_open.uniqueDiffOn hξ (N := k) le_rfl
    rw [iteratedFDerivWithin_of_isOpen k hU_open hξ] at hleib
    have hsum_le : ∑ q ∈ Finset.range (k + 1),
        (k.choose q : ℝ) * ‖iteratedFDerivWithin ℝ q (fun ζ => Zprod (t, ζ)) U ξ‖ *
          ‖iteratedFDerivWithin ℝ (k - q) (balakNormQ A) U ξ‖ ≤
        (2 : ℝ) ^ k * S_z * S_q * (eucBracket ξ) ^ (-(k : ℝ)) := by
      have hterm : ∀ q ∈ Finset.range (k + 1),
          (k.choose q : ℝ) * ‖iteratedFDerivWithin ℝ q (fun ζ => Zprod (t, ζ)) U ξ‖ *
            ‖iteratedFDerivWithin ℝ (k - q) (balakNormQ A) U ξ‖ ≤
          (k.choose q : ℝ) * (S_z * S_q * (eucBracket ξ) ^ (-(k : ℝ))) := fun q hq => by
        rw [iteratedFDerivWithin_of_isOpen q hU_open hξ,
          iteratedFDerivWithin_of_isOpen (k - q) hU_open hξ]
        have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
        have h1 : ‖iteratedFDeriv ℝ q (fun ζ => Zprod (t, ζ)) ξ‖ ≤
            S_z * (eucBracket ξ) ^ (-(q : ℝ)) := by
          have h' := (hMZ q t ht ξ hξ).trans (Finset.single_le_sum (fun j _ => hMZ0 j) hq)
          rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos _), mul_comm]; exact h'
        have h2 : ‖iteratedFDeriv ℝ (k - q) (balakNormQ A) ξ‖ ≤
            S_q * (eucBracket ξ) ^ (-((k - q : ℕ) : ℝ)) := by
          have h' := (hSQ (k - q) ξ hξ).trans (Finset.single_le_sum (fun j _ => hSQ0 j)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le k q))))
          rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos _), mul_comm]; exact h'
        have hpow : (eucBracket ξ) ^ (-(q : ℝ)) * (eucBracket ξ) ^ (-((k - q : ℕ) : ℝ)) =
            (eucBracket ξ) ^ (-(k : ℝ)) := by
          rw [← Real.rpow_add hbr_pos]; congr 1; rw [Nat.cast_sub hqk]; ring
        calc _ ≤ (k.choose q : ℝ) * (S_z * (eucBracket ξ) ^ (-(q : ℝ))) *
              (S_q * (eucBracket ξ) ^ (-((k - q : ℕ) : ℝ))) := by gcongr
          _ = (k.choose q : ℝ) * (S_z * S_q * ((eucBracket ξ) ^ (-(q : ℝ)) *
                (eucBracket ξ) ^ (-((k - q : ℕ) : ℝ)))) := by ring
          _ = _ := by rw [hpow]
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [← Finset.sum_mul, show (∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ)) = (2 : ℝ) ^ k by
        exact_mod_cast Nat.sum_range_choose k]; ring
    exact (mul_le_mul_of_nonneg_left (hleib.trans (mul_le_mul_of_nonneg_left hsum_le
      (norm_nonneg _))) (inv_nonneg.mpr (by linarith))).trans_eq (by ring)
  exact ⟨Zprod, Gprod, hGprod_cd, hG_bd, fun t ht ξ hξ =>
    let hex : ∃ c' : ℝ, 0 < c' ∧ ∀ y : Torus n, c' ≤ ‖(matEvalAt hr (balakAt A t ξ) y).det‖ :=
      ⟨_, hc₁, fun y => hAt_det t ht.le ξ hξ.le y⟩
    ⟨hex, fun hex' => by dsimp only [Zprod, Aprod]; exact dite_eq_left hex', rfl⟩⟩

/-- The `k`-th parametric Fréchet derivative integral of `Gprod`. -/
private noncomputable def balakFk {n N : ℕ} {r : ℝ}
    (Gprod : ℝ × EuclideanSpace ℝ (Fin n) → MatMetivier n N r) (k : ℕ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) (MatMetivier n N r) :=
  (Real.pi)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) •
    iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ

/-- Continuity and Bochner integrability of the `t`-integrands of `balakFk`. -/
private theorem balakIntegral_cont_int {n N : ℕ} {r R₀ : ℝ}
    {Gprod : ℝ × EuclideanSpace ℝ (Fin n) → MatMetivier n N r}
    (hGprod_cd : ContDiffOn ℝ (⊤ : ℕ∞) Gprod {p | 0 < p.1 ∧ R₀ < ‖p.2‖})
    (CG : ℕ → ℝ) (hCG0 : ∀ k, 0 ≤ CG k)
    (hCG : ∀ k : ℕ, ∀ t : ℝ, 0 < t → ∀ ξ ∈ {ξ | R₀ < ‖ξ‖},
      ‖iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ‖ ≤
        CG k * (1 + t)⁻¹ * (eucBracket ξ) ^ (-(k : ℝ))) :
    let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
    (∀ (k : ℕ) {ξ : EuclideanSpace ℝ (Fin n)}, ξ ∈ U →
      ContinuousOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) •
        iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ) (Set.Ioi 0)) ∧
    (∀ (k : ℕ) {ξ : EuclideanSpace ℝ (Fin n)}, ξ ∈ U →
      IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) •
        iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ) (Set.Ioi 0) volume) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  let Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {p | 0 < p.1 ∧ R₀ < ‖p.2‖}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))
  have hcont_t : ∀ (k : ℕ) {ξ : EuclideanSpace ℝ (Fin n)}, ξ ∈ U →
      ContinuousOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) •
        iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ) (Set.Ioi 0) := fun k ξ hξ => by
    let compCLM :
        ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × EuclideanSpace ℝ (Fin n))
          (MatMetivier n N r) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n))
          (MatMetivier n N r) :=
      LinearMap.mkContinuous
        { toFun := fun L => L.compContinuousLinearMap (fun _ => ι)
          map_add' := fun L₁ L₂ => by ext v; rfl
          map_smul' := fun c L => by ext v; rfl }
        1 fun L => by
          rw [one_mul]
          refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun v => ?_
          change ‖L (fun i => ι (v i))‖ ≤ _
          exact (L.le_opNorm _).trans (by
            have hprod : ∏ i : Fin k, ‖ι (v i)‖ = ∏ i : Fin k, ‖v i‖ :=
              Finset.prod_congr rfl fun i _ => by simp [ι]
            rw [hprod])
    have h1 : ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ k Gprod (t, ξ)) (Set.Ioi 0) :=
      ((hGprod_cd.continuousOn_iteratedFDerivWithin (m := k) (by simp)
        hΩ_open.uniqueDiffOn).comp
        (continuousOn_id.prodMk continuousOn_const :
          ContinuousOn (fun t : ℝ => (t, ξ)) (Set.Ioi 0))
        (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => show (t, ξ) ∈ Ω from ⟨ht, hξ⟩)).congr
        fun t (ht : t ∈ Set.Ioi (0 : ℝ)) =>
          (iteratedFDerivWithin_of_isOpen k hΩ_open (show (t, ξ) ∈ Ω from ⟨ht, hξ⟩)).symm
    have hcont_rpow : ContinuousOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Set.Ioi 0) :=
      continuousOn_id.rpow continuousOn_const fun t (ht : t ∈ Set.Ioi (0 : ℝ)) =>
        Or.inl (ne_of_gt ht)
    have hcont_rhs : ContinuousOn (fun t : ℝ => compCLM (iteratedFDeriv ℝ k Gprod (t, ξ)))
        (Set.Ioi 0) := compCLM.continuous.comp_continuousOn h1
    refine (hcont_rpow.smul hcont_rhs).congr fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ?_
    congr 1
    have hcomp_k : ∀ (j : ℕ) (ζ : EuclideanSpace ℝ (Fin n)), ζ ∈ U →
        iteratedFDeriv ℝ j (fun w => Gprod (t, w)) ζ =
          (iteratedFDeriv ℝ j Gprod (t, ζ)).compContinuousLinearMap (fun _ => ι) := fun j => by
      induction j with
      | zero => intro ζ _; ext v; rfl
      | succ j ih =>
        intro ζ hζ
        let cCLM :
            ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × EuclideanSpace ℝ (Fin n))
              (MatMetivier n N r) →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin n))
              (MatMetivier n N r) :=
          LinearMap.mkContinuous
            { toFun := fun L => L.compContinuousLinearMap (fun _ => ι)
              map_add' := fun _ _ => by ext v; rfl
              map_smul' := fun _ _ => by ext v; rfl }
            1 fun L => by
              rw [one_mul]
              exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun v => by
                change ‖L (fun i => ι (v i))‖ ≤ _
                exact (L.le_opNorm _).trans (by
                  have hp : ∏ i : Fin j, ‖ι (v i)‖ = ∏ i : Fin j, ‖v i‖ :=
                    Finset.prod_congr rfl fun i _ => by simp [ι]
                  rw [hp])
        have hfeq : iteratedFDeriv ℝ j (fun w => Gprod (t, w)) =ᶠ[𝓝 ζ]
            fun w => cCLM (iteratedFDeriv ℝ j Gprod (t, w)) :=
          Filter.Eventually.mono (hU_open.mem_nhds hζ) fun w hw => ih w hw
        have hdiff_G : DifferentiableAt ℝ (iteratedFDeriv ℝ j Gprod) (t, ζ) :=
          ((hGprod_cd.differentiableOn_iteratedFDerivWithin (m := j)
            (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j)) hΩ_open.uniqueDiffOn).differentiableAt
            (hΩ_open.mem_nhds (show (t, ζ) ∈ Ω from ⟨ht, hζ⟩))).congr_of_eventuallyEq
            (Filter.Eventually.mono (hΩ_open.mem_nhds (show (t, ζ) ∈ Ω from ⟨ht, hζ⟩)) fun p hp =>
              (iteratedFDerivWithin_of_isOpen j hΩ_open hp).symm)
        have hfd_pair : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => (t, w)) ι ζ :=
          (hasFDerivAt_const t ζ).prodMk (hasFDerivAt_id ζ)
        have hfd_comp := cCLM.hasFDerivAt.comp ζ (hdiff_G.hasFDerivAt.comp ζ hfd_pair)
        apply (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (j + 1) => EuclideanSpace ℝ (Fin n)) (MatMetivier n N r)).injective
        have hl : (continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (j + 1) => EuclideanSpace ℝ (Fin n)) (MatMetivier n N r))
            (iteratedFDeriv ℝ (j + 1) (fun w => Gprod (t, w)) ζ) =
            fderiv ℝ (iteratedFDeriv ℝ j (fun w => Gprod (t, w))) ζ := by
          rw [iteratedFDeriv_succ_eq_comp_left]; rfl
        rw [hl, hfeq.fderiv_eq,
          show (fun w => cCLM (iteratedFDeriv ℝ j Gprod (t, w))) =
            cCLM ∘ iteratedFDeriv ℝ j Gprod ∘ Prod.mk t from rfl,
          hfd_comp.fderiv]
        apply ContinuousLinearMap.ext; intro v; apply ContinuousMultilinearMap.ext; intro w
        change (fderiv ℝ (iteratedFDeriv ℝ j Gprod) (t, ζ) (ι v)) (fun i => ι (w i)) =
          (iteratedFDeriv ℝ (j + 1) Gprod (t, ζ)) (Fin.cons (ι v) (fun i => ι (w i)))
        rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    exact hcomp_k k ξ hξ
  refine ⟨hcont_t, fun k ξ hξ => ?_⟩
  refine (integrableOn_balakrishnan_dom.const_mul (CG k)).mono'
    ((hcont_t k hξ).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _)]
  have hbr_le : (eucBracket ξ) ^ (-(k : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖ξ‖])) (neg_nonpos.mpr (Nat.cast_nonneg k))
  calc t ^ (-1 / 2 : ℝ) * ‖iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ‖
      ≤ t ^ (-1 / 2 : ℝ) * (CG k * (1 + t)⁻¹ * (eucBracket ξ) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left (hCG k t ht ξ hξ) (Real.rpow_nonneg (le_of_lt ht) _)
    _ ≤ t ^ (-1 / 2 : ℝ) * (CG k * (1 + t)⁻¹ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbr_le
            (mul_nonneg (hCG0 k) (inv_nonneg.mpr (add_nonneg zero_le_one (le_of_lt ht)))))
          (Real.rpow_nonneg (le_of_lt ht) _)
    _ = CG k * (t ^ (-1 / 2 : ℝ) * (1 + t)⁻¹) := by ring

/-- Differentiation under the integral sign for `balakFk`. -/
private theorem balakIntegral_Fk_fderiv {n N : ℕ} {r R₀ : ℝ}
    {Gprod : ℝ × EuclideanSpace ℝ (Fin n) → MatMetivier n N r}
    (hGprod_cd : ContDiffOn ℝ (⊤ : ℕ∞) Gprod {p | 0 < p.1 ∧ R₀ < ‖p.2‖})
    (CG : ℕ → ℝ) (hCG0 : ∀ k, 0 ≤ CG k)
    (hCG : ∀ k : ℕ, ∀ t : ℝ, 0 < t → ∀ ξ ∈ {ξ | R₀ < ‖ξ‖},
      ‖iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ‖ ≤
        CG k * (1 + t)⁻¹ * (eucBracket ξ) ^ (-(k : ℝ)))
    (hcont_t : ∀ (k : ℕ) {ξ : EuclideanSpace ℝ (Fin n)}, ξ ∈ {ξ | R₀ < ‖ξ‖} →
      ContinuousOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) •
        iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ) (Set.Ioi 0))
    (hint_t : ∀ (k : ℕ) {ξ : EuclideanSpace ℝ (Fin n)}, ξ ∈ {ξ | R₀ < ‖ξ‖} →
      IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) •
        iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ) (Set.Ioi 0) volume) :
    ∀ (k : ℕ) {ξ : EuclideanSpace ℝ (Fin n)}, ξ ∈ {ξ | R₀ < ‖ξ‖} →
      HasFDerivAt (balakFk Gprod k)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin n))
          (MatMetivier n N r) (balakFk Gprod (k + 1) ξ)) ξ := fun k ξ hξ => by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  let e := continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin n)) (MatMetivier n N r)
  set δ : ℝ := (‖ξ‖ - R₀) / 2
  have hδ : 0 < δ := by
    have hξ' : R₀ < ‖ξ‖ := hξ
    dsimp only [δ]; linarith
  have hball_sub : Metric.ball ξ δ ⊆ U := fun ζ hζ => by
    have hd : ‖ζ - ξ‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
    have ht : ‖ξ‖ - ‖ζ‖ ≤ ‖ζ - ξ‖ := by
      have := norm_sub_norm_le ξ ζ; rwa [norm_sub_rev] at this
    have hξ' : R₀ < ‖ξ‖ := hξ
    change R₀ < ‖ζ‖; dsimp only [δ] at hd; linarith
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ → _ := fun ζ t =>
    t ^ (-1 / 2 : ℝ) • iteratedFDeriv ℝ k (fun w => Gprod (t, w)) ζ
  let Φ' : EuclideanSpace ℝ (Fin n) → ℝ → _ := fun ζ t =>
    t ^ (-1 / 2 : ℝ) • e (iteratedFDeriv ℝ (k + 1) (fun w => Gprod (t, w)) ζ)
  have hdiff_t : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ ζ ∈ Metric.ball ξ δ,
      HasFDerivAt (fun w => Φ w t) (Φ' ζ t) ζ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht ζ hζ
    have hGt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Gprod (t, w)) U :=
      hGprod_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hw => ⟨ht, hw⟩
    have hdiff_w : DifferentiableAt ℝ (iteratedFDerivWithin ℝ k (fun w => Gprod (t, w)) U) ζ :=
      (hGt_cd.differentiableOn_iteratedFDerivWithin (m := k)
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))
        hU_open.uniqueDiffOn).differentiableAt (hU_open.mem_nhds (hball_sub hζ))
    have hdiff_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun w => Gprod (t, w))) ζ :=
      hdiff_w.congr_of_eventuallyEq
        (Filter.Eventually.mono (hU_open.mem_nhds (hball_sub hζ)) fun w hw =>
          (iteratedFDerivWithin_of_isOpen k hU_open hw).symm)
    have hfd_raw := hdiff_k.hasFDerivAt
    rw [show fderiv ℝ (iteratedFDeriv ℝ k (fun w => Gprod (t, w))) ζ =
      e (iteratedFDeriv ℝ (k + 1) (fun w => Gprod (t, w)) ζ) by
        rw [iteratedFDeriv_succ_eq_comp_left]; rfl] at hfd_raw
    exact hfd_raw.const_smul (t ^ (-1 / 2 : ℝ))
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ ζ ∈ Metric.ball ξ δ,
      ‖Φ' ζ t‖ ≤ CG (k + 1) * (t ^ (-1 / 2 : ℝ) * (1 + t)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht ζ hζ
    dsimp only [Φ']
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _), e.norm_map]
    have hbr_le : (eucBracket ζ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖ζ‖]))
        (neg_nonpos.mpr (Nat.cast_nonneg _))
    calc t ^ (-1 / 2 : ℝ) * ‖iteratedFDeriv ℝ (k + 1) (fun w => Gprod (t, w)) ζ‖
        ≤ t ^ (-1 / 2 : ℝ) * (CG (k + 1) * (1 + t)⁻¹ * (eucBracket ζ) ^ (-((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hCG (k + 1) t ht ζ (hball_sub hζ))
            (Real.rpow_nonneg (le_of_lt ht) _)
      _ ≤ t ^ (-1 / 2 : ℝ) * (CG (k + 1) * (1 + t)⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hbr_le
              (mul_nonneg (hCG0 (k + 1)) (inv_nonneg.mpr (add_nonneg zero_le_one (le_of_lt ht)))))
            (Real.rpow_nonneg (le_of_lt ht) _)
      _ = CG (k + 1) * (t ^ (-1 / 2 : ℝ) * (1 + t)⁻¹) := by ring
  have hΦ'_meas : AEStronglyMeasurable (Φ' ξ) (volume.restrict (Set.Ioi 0)) :=
    (e.toLinearIsometry.toContinuousLinearMap.continuous.comp_aestronglyMeasurable
      ((hcont_t (k + 1) hξ).aestronglyMeasurable measurableSet_Ioi)).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      simp [Φ', map_smul])
  have hres := (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds ξ hδ)
    (Filter.Eventually.mono (hU_open.mem_nhds hξ) fun ζ hζ =>
      (hcont_t k hζ).aestronglyMeasurable measurableSet_Ioi)
    (hint_t k hξ) hΦ'_meas hbound
    (integrableOn_balakrishnan_dom.const_mul (CG (k + 1))) hdiff_t).const_smul (Real.pi)⁻¹
  refine hres.congr_fderiv ?_
  have hcomm := e.toLinearIsometry.toContinuousLinearMap.integral_comp_comm (hint_t (k + 1) hξ)
  have hgoal : (∫ t in Set.Ioi (0 : ℝ), Φ' ξ t) =
      e (∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) •
        iteratedFDeriv ℝ (k + 1) (fun w => Gprod (t, w)) ξ) := by
    change _ = e.toLinearIsometry.toContinuousLinearMap _
    rw [← hcomm]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      simp [Φ', map_smul]
  dsimp only [balakFk]
  rw [map_smul, hgoal]

/-- Smoothness, order-0 symbol bounds, and `k = 0` integrability of the parametric Balakrishnan
integral `Sval(ξ) = π⁻¹ ∫₀^∞ t^{-1/2} Gprod(t, ξ) dt`. -/
private theorem balakIntegral_smooth_and_bounds {n N : ℕ} {r R₀ : ℝ}
    {Gprod : ℝ × EuclideanSpace ℝ (Fin n) → MatMetivier n N r}
    (hGprod_cd : ContDiffOn ℝ (⊤ : ℕ∞) Gprod {p | 0 < p.1 ∧ R₀ < ‖p.2‖})
    (hG_bd : ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ t : ℝ, 0 < t → ∀ ξ ∈ {ξ | R₀ < ‖ξ‖},
      ‖iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ‖ ≤
        C_k * (1 + t)⁻¹ * (eucBracket ξ) ^ (-(k : ℝ))) :
    let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
    let Sval : EuclideanSpace ℝ (Fin n) → MatMetivier n N r := fun ξ =>
      (Real.pi)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) • Gprod (t, ξ)
    ContDiffOn ℝ (⊤ : ℕ∞) Sval U ∧
    (∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ ξ ∈ U,
      (eucBracket ξ) ^ (k : ℝ) * ‖iteratedFDeriv ℝ k Sval ξ‖ ≤ Mk) ∧
    (∀ ξ ∈ U, IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) • Gprod (t, ξ))
      (Set.Ioi 0) volume) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  choose CG hCG0 hCG using hG_bd
  obtain ⟨hcont_t, hint_t⟩ := balakIntegral_cont_int hGprod_cd CG hCG0 hCG
  have hFk_fderiv := balakIntegral_Fk_fderiv hGprod_cd CG hCG0 hCG hcont_t hint_t
  let Sval : EuclideanSpace ℝ (Fin n) → MatMetivier n N r := fun ξ =>
    (Real.pi)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) • Gprod (t, ξ)
  have hcd_all : ∀ (d k : ℕ), ContDiffOn ℝ (d : ℕ∞) (balakFk Gprod k) U := fun d => by
    induction d with
    | zero =>
      intro k; rw [show (((0 : ℕ) : ℕ∞) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
      exact fun ξ hξ => (hFk_fderiv k hξ).continuousAt.continuousWithinAt
    | succ d ih =>
      intro k
      rw [show (((d + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((d : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
      refine ⟨fun ξ hξ => (hFk_fderiv k hξ).differentiableAt.differentiableWithinAt,
        fun htop => by simp at htop, ?_⟩
      exact ContDiffOn.congr ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin n)) (MatMetivier n N r)).contDiff
        |>.contDiffOn.comp (ih (k + 1)) (mapsTo_univ _ _))
        fun ξ hξ => (hFk_fderiv k hξ).fderiv
  have hSval_eq_F0 : ∀ ξ ∈ U, iteratedFDeriv ℝ 0 Sval ξ = balakFk Gprod 0 ξ := fun ξ hξ => by
    let e0 := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) (MatMetivier n N r)
    apply e0.injective
    have hrhs : e0 (balakFk Gprod 0 ξ) = Sval ξ := by
      dsimp only [balakFk, Sval]; rw [map_smul]; congr 1
      change e0.toLinearIsometry.toContinuousLinearMap
        (∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) •
          iteratedFDeriv ℝ 0 (fun ζ => Gprod (t, ζ)) ξ) = _
      rw [← e0.toLinearIsometry.toContinuousLinearMap.integral_comp_comm (hint_t 0 hξ)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [map_smul]; rfl
    rw [hrhs]; rfl
  have hSval_deriv : ∀ (k : ℕ) {ξ : EuclideanSpace ℝ (Fin n)}, ξ ∈ U →
      iteratedFDeriv ℝ k Sval ξ = balakFk Gprod k ξ := fun k => by
    induction k with
    | zero => exact fun hξ => hSval_eq_F0 _ hξ
    | succ k ih =>
      intro ξ hξ
      apply (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin n)) (MatMetivier n N r)).injective
      have hl : (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin n)) (MatMetivier n N r))
          (iteratedFDeriv ℝ (k + 1) Sval ξ) = fderiv ℝ (iteratedFDeriv ℝ k Sval) ξ := by
        rw [iteratedFDeriv_succ_eq_comp_left]; rfl
      have hfeq : iteratedFDeriv ℝ k Sval =ᶠ[𝓝 ξ] balakFk Gprod k :=
        Filter.Eventually.mono (hU_open.mem_nhds hξ) fun ζ hζ => ih hζ
      rw [hl, hfeq.fderiv_eq, (hFk_fderiv k hξ).fderiv]
  have hSval_cd : ContDiffOn ℝ (⊤ : ℕ∞) Sval U :=
    ContDiffOn.congr ((continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n))
      (MatMetivier n N r)).contDiff.contDiffOn.comp (contDiffOn_infty.mpr fun d => hcd_all d 0)
      (mapsTo_univ _ _)) fun ξ hξ => by
        change Sval ξ = continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n))
          (MatMetivier n N r) (balakFk Gprod 0 ξ)
        rw [← hSval_eq_F0 ξ hξ]; rfl
  refine ⟨hSval_cd, fun k => ?_, fun ξ hξ =>
    ((continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) (MatMetivier n N r)
      |>.toLinearIsometry.toContinuousLinearMap).integrable_comp (hint_t 0 hξ)).congr
      (Eventually.of_forall fun t => by simp [map_smul])⟩
  · set Idom : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * (1 + t)⁻¹
    have hIdom0 : 0 ≤ Idom := setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
        (inv_nonneg.mpr (by linarith [show 0 < t from ht]))
    refine ⟨(Real.pi)⁻¹ * (CG k * Idom),
      mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (mul_nonneg (hCG0 k) hIdom0), fun ξ hξ => ?_⟩
    rw [hSval_deriv k hξ]; dsimp only [balakFk]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    have hle_int : ∫ t in Set.Ioi (0 : ℝ),
        ‖t ^ (-1 / 2 : ℝ) • iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ‖ ≤
        CG k * (eucBracket ξ) ^ (-(k : ℝ)) * Idom := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_t k hξ).norm
        (integrableOn_balakrishnan_dom.const_mul _) measurableSet_Ioi fun t ht => ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _)]
      calc t ^ (-1 / 2 : ℝ) * ‖iteratedFDeriv ℝ k (fun ζ => Gprod (t, ζ)) ξ‖
          ≤ t ^ (-1 / 2 : ℝ) * (CG k * (1 + t)⁻¹ * (eucBracket ξ) ^ (-(k : ℝ))) :=
            mul_le_mul_of_nonneg_left (hCG k t ht ξ hξ) (Real.rpow_nonneg (le_of_lt ht) _)
        _ = _ := by ring
    have hcancel : (eucBracket ξ) ^ (k : ℝ) * (eucBracket ξ) ^ (-(k : ℝ)) = 1 := by
      rw [← Real.rpow_add (eucBracket_pos ξ), add_neg_cancel, Real.rpow_zero]
    calc (eucBracket ξ) ^ (k : ℝ) * ((Real.pi)⁻¹ * _)
        ≤ (eucBracket ξ) ^ (k : ℝ) * ((Real.pi)⁻¹ *
            (CG k * (eucBracket ξ) ^ (-(k : ℝ)) * Idom)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((norm_integral_le_integral_norm _).trans hle_int)
            (inv_nonneg.mpr Real.pi_pos.le)) (by positivity [eucBracket_pos ξ])
      _ = (Real.pi)⁻¹ * (CG k * Idom) *
            ((eucBracket ξ) ^ (k : ℝ) * (eucBracket ξ) ^ (-(k : ℝ))) := by ring
      _ = (Real.pi)⁻¹ * (CG k * Idom) := by rw [hcancel, mul_one]

/-- Pointwise spectral evaluation of the Balakrishnan integral `Sval(ξ)(x) = V diag(√λ) V^*`. -/
private theorem balakIntegral_spectral_sqrt {n N : ℕ} {m r c R₀ : ℝ} {hr : 0 < r}
    {A : MatrixSymbol n N m r} (hA : IsCoerciveHermitianSymbol hr A c R₀)
    {Zprod Gprod : ℝ × EuclideanSpace ℝ (Fin n) → MatMetivier n N r}
    (hZG : ∀ t : ℝ, 0 < t → ∀ ξ ∈ {ξ | R₀ < ‖ξ‖},
      (∃ c' : ℝ, 0 < c' ∧ ∀ y : Torus n, c' ≤ ‖(matEvalAt hr (balakAt A t ξ) y).det‖) ∧
      (∀ hex : ∃ c' : ℝ, 0 < c' ∧ ∀ y : Torus n,
          c' ≤ ‖(matEvalAt hr (balakAt A t ξ) y).det‖,
        Zprod (t, ξ) = matMetivierInv hr (balakAt A t ξ) hex) ∧
      Gprod (t, ξ) =
        (((1 + t)⁻¹ : ℝ) : ℂ) • matMetivierMul hr (Zprod (t, ξ)) (balakNormQ A ξ))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ {ξ | R₀ < ‖ξ‖})
    (hint0 : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) • Gprod (t, ξ)) (Set.Ioi 0) volume)
    (x : Torus n) :
    let Svalξ : MatMetivier n N r :=
      (Real.pi)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) • Gprod (t, ξ)
    (matEvalAt hr Svalξ x).IsHermitian ∧
      matEvalAt hr Svalξ x * matEvalAt hr Svalξ x = matEvalAt hr (balakNormQ A ξ) x := by
  obtain ⟨hc₀, hc₁, _, _, _, hQ_co, hAt_det⟩ := balakNormQ_and_At_bounds hA
  let Aprod : ℝ × EuclideanSpace ℝ (Fin n) → MatMetivier n N r := fun p => balakAt A p.1 p.2
  have ⟨hQ_herm, hQ_c⟩ := hQ_co ξ hξ.le x
  let Q := matEvalAt hr (balakNormQ A ξ) x
  let V : Matrix (Fin N) (Fin N) ℂ := (hQ_herm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hVV : V * star V = 1 := Unitary.coe_mul_star_self hQ_herm.eigenvectorUnitary
  have hVVs : star V * V = 1 := Unitary.coe_star_mul_self hQ_herm.eigenvectorUnitary
  have hspec : Q = V * Matrix.diagonal (fun k => (hQ_herm.eigenvalues k : ℂ)) * star V := by
    simpa [Unitary.conjStarAlgAut_apply, V, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hQ_herm.spectral_theorem
  have hlam_pos : ∀ k : Fin N, 0 < hQ_herm.eigenvalues k := fun k =>
    lt_of_lt_of_le hc₀ (eigenvalues_ge_of_coercive hQ_herm hQ_c k)
  have hG_eval : ∀ t : ℝ, 0 < t → matEvalAt hr (Gprod (t, ξ)) x =
      V * Matrix.diagonal (fun k =>
        ((hQ_herm.eigenvalues k / (t + hQ_herm.eigenvalues k) : ℝ) : ℂ)) *
        star V := fun t ht => by
    have ⟨hex, hZ_eq', hG_eq'⟩ := hZG t ht ξ hξ
    have hZ_eq : Zprod (t, ξ) = matMetivierInv hr (Aprod (t, ξ)) hex := hZ_eq' hex
    have hmul_id : matEvalAt hr (Aprod (t, ξ)) x * matEvalAt hr (Zprod (t, ξ)) x = 1 := by
      rw [hZ_eq]
      have h := congrArg (fun M : MatMetivier n N r => matEvalAt hr M x)
        (matMetivierMul_inv_right hr (Aprod (t, ξ)) hex)
      ext i j; have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) h
      dsimp only [matEvalAt, matMetivierMul, matMetivierOne] at hij ⊢
      rw [metivierToContinuous_finset_sum hr] at hij
      rw [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [matEvalAt]
      have hmt : ∑ k : Fin N, metivierToContinuous n hr (Aprod (t, ξ) i k) x *
          metivierToContinuous n hr (matMetivierInv hr (Aprod (t, ξ)) hex k j) x =
          ∑ k : Fin N, metivierToContinuous n hr (metivierMul n hr (Aprod (t, ξ) i k)
            (matMetivierInv hr (Aprod (t, ξ)) hex k j)) x :=
        Finset.sum_congr rfl fun k _ => by rw [metivierToContinuous_metivierMul hr]; rfl
      rw [hmt, hij]; split_ifs
      · exact congrArg (fun g : C(Torus n, ℂ) => g x) (metivierToContinuous_metivierOne hr)
      · simp
    have h1t : 0 < 1 + t := by linarith
    have hAt_ev : matEvalAt hr (Aprod (t, ξ)) x =
        V * Matrix.diagonal (fun k =>
          (((t + hQ_herm.eigenvalues k) / (1 + t) : ℝ) : ℂ)) * star V := by
      have hraw : matEvalAt hr (Aprod (t, ξ)) x =
          ((t / (1 + t) : ℝ) : ℂ) • 1 + (((1 + t)⁻¹ : ℝ) : ℂ) • Q := by
        ext i j
        simp only [matEvalAt, Aprod, balakAt, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
          ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
          Matrix.add_apply, Matrix.smul_apply, Q]
        have hI : metivierToContinuous n hr (matMetivierOne n N r i j) x =
            (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
          simp only [matMetivierOne, Matrix.one_apply]; split_ifs
          · exact congrArg (fun g : C(Torus n, ℂ) => g x) (metivierToContinuous_metivierOne hr)
          · simp
        rw [hI]
      rw [hraw, show Q = V * Matrix.diagonal (fun k => (hQ_herm.eigenvalues k : ℂ)) * star V
        from hspec]
      calc ((t / (1 + t) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
              (((1 + t)⁻¹ : ℝ) : ℂ) •
                (V * Matrix.diagonal (fun k => (hQ_herm.eigenvalues k : ℂ)) * star V)
          = ((t / (1 + t) : ℝ) : ℂ) • (V * star V) +
              (((1 + t)⁻¹ : ℝ) : ℂ) •
                (V * Matrix.diagonal (fun k => (hQ_herm.eigenvalues k : ℂ)) * star V) := by
            rw [hVV]
        _ = V * (((t / (1 + t) : ℝ) : ℂ) • 1 +
              (((1 + t)⁻¹ : ℝ) : ℂ) •
                Matrix.diagonal (fun k => (hQ_herm.eigenvalues k : ℂ))) * star V := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = V * Matrix.diagonal (fun k =>
              (((t + hQ_herm.eigenvalues k) / (1 + t) : ℝ) : ℂ)) * star V := by
            congr 2; ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
              Matrix.diagonal_apply, smul_eq_mul]
            split_ifs
            · push_cast; field_simp [h1t.ne']
            · simp
    have hZ_diag : matEvalAt hr (Zprod (t, ξ)) x =
        V * Matrix.diagonal (fun k =>
          (((1 + t) / (t + hQ_herm.eigenvalues k) : ℝ) : ℂ)) * star V := by
      let d1 : Fin N → ℂ := fun k => (((1 + t) / (t + hQ_herm.eigenvalues k) : ℝ) : ℂ)
      let d2 : Fin N → ℂ := fun k => (((t + hQ_herm.eigenvalues k) / (1 + t) : ℝ) : ℂ)
      let Dinv := V * Matrix.diagonal d1 * star V
      have hleft : Dinv * matEvalAt hr (Aprod (t, ξ)) x = 1 := by
        rw [hAt_ev]
        change (V * Matrix.diagonal d1 * star V) * (V * Matrix.diagonal d2 * star V) = 1
        calc (V * Matrix.diagonal d1 * star V) * (V * Matrix.diagonal d2 * star V)
            = V * (Matrix.diagonal d1 * ((star V * V) * Matrix.diagonal d2)) * star V := by
                simp only [Matrix.mul_assoc]
          _ = V * (Matrix.diagonal d1 * Matrix.diagonal d2) * star V := by
                rw [hVVs, Matrix.one_mul]
          _ = V * 1 * star V := by
                congr 2; rw [Matrix.diagonal_mul_diagonal]
                ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
                split_ifs with h
                · subst h; dsimp only [d1, d2]
                  rw [← Complex.ofReal_mul]
                  have hr1 : (1 + t) / (t + hQ_herm.eigenvalues i) *
                      ((t + hQ_herm.eigenvalues i) / (1 + t)) = 1 := by
                    field_simp [h1t.ne', (add_pos ht (hlam_pos i)).ne']
                  rw [hr1, Complex.ofReal_one]
                · rfl
          _ = 1 := by rw [Matrix.mul_one, hVV]
      calc matEvalAt hr (Zprod (t, ξ)) x = 1 * matEvalAt hr (Zprod (t, ξ)) x :=
            (Matrix.one_mul _).symm
        _ = (Dinv * matEvalAt hr (Aprod (t, ξ)) x) * matEvalAt hr (Zprod (t, ξ)) x := by
            rw [hleft]
        _ = Dinv * (matEvalAt hr (Aprod (t, ξ)) x * matEvalAt hr (Zprod (t, ξ)) x) :=
            Matrix.mul_assoc _ _ _
        _ = Dinv := by rw [hmul_id, Matrix.mul_one]
    have hGev : matEvalAt hr (Gprod (t, ξ)) x =
        (((1 + t)⁻¹ : ℝ) : ℂ) • (matEvalAt hr (Zprod (t, ξ)) x * Q) := by
      ext i j; change metivierToContinuous n hr (Gprod (t, ξ) i j) x = _
      rw [hG_eq']
      change metivierToContinuous n hr ((((1 + t)⁻¹ : ℝ) : ℂ) •
        ∑ k : Fin N, metivierMul n hr (Zprod (t, ξ) i k) (balakNormQ A ξ k j)) x = _
      rw [show metivierToContinuous n hr ((((1 + t)⁻¹ : ℝ) : ℂ) •
          ∑ k : Fin N, metivierMul n hr (Zprod (t, ξ) i k) (balakNormQ A ξ k j)) x =
        (((1 + t)⁻¹ : ℝ) : ℂ) * metivierToContinuous n hr
          (∑ k : Fin N, metivierMul n hr (Zprod (t, ξ) i k) (balakNormQ A ξ k j)) x from
        congrArg (fun g : C(Torus n, ℂ) => g x) (map_smul _ _ _),
        metivierToContinuous_finset_sum hr, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ => by
        rw [metivierToContinuous_metivierMul hr]; rfl
    rw [hGev, hZ_diag, hspec]
    let dz : Fin N → ℂ := fun k => (((1 + t) / (t + hQ_herm.eigenvalues k) : ℝ) : ℂ)
    let dq : Fin N → ℂ := fun k => (hQ_herm.eigenvalues k : ℂ)
    calc (((1 + t)⁻¹ : ℝ) : ℂ) •
            ((V * Matrix.diagonal dz * star V) * (V * Matrix.diagonal dq * star V))
        = V * ((((1 + t)⁻¹ : ℝ) : ℂ) • (Matrix.diagonal dz * Matrix.diagonal dq)) * star V := by
            have hmid : (V * Matrix.diagonal dz * star V) * (V * Matrix.diagonal dq * star V) =
                V * (Matrix.diagonal dz * Matrix.diagonal dq) * star V := by
              calc _ = V * (Matrix.diagonal dz * ((star V * V) * Matrix.diagonal dq)) * star V :=
                    by simp only [Matrix.mul_assoc]
                _ = _ := by rw [hVVs, Matrix.one_mul]
            rw [hmid]; simp only [Matrix.smul_mul, Matrix.mul_smul]
      _ = _ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
          split_ifs with h
          · subst h; dsimp only [dz, dq]
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
            congr 1; field_simp [h1t.ne', (add_pos ht (hlam_pos i)).ne']
          · simp
  have hS_diag : matEvalAt hr
        ((Real.pi)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) • Gprod (t, ξ)) x =
      V * Matrix.diagonal (fun k => (Real.sqrt (hQ_herm.eigenvalues k) : ℂ)) * star V := by
    ext i j
    let ev_ij : MatMetivier n N r →L[ℝ] ℂ :=
      ((ContinuousMap.evalCLM ℝ x).comp ((metivierToContinuous n hr).restrictScalars ℝ)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => MetivierSpace n r) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N =>
            Fin N → MetivierSpace n r) i))
    change ev_ij ((Real.pi)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) • Gprod (t, ξ)) = _
    rw [map_smul, ← ev_ij.integral_comp_comm hint0]
    have hfun_eq : Set.EqOn (fun t : ℝ => ev_ij (t ^ (-1 / 2 : ℝ) • Gprod (t, ξ)))
        (fun t : ℝ => ∑ k : Fin N, (V i k * (star V) k j) *
          ((t ^ (-1 / 2 : ℝ) * (hQ_herm.eigenvalues k / (t + hQ_herm.eigenvalues k)) : ℝ) : ℂ))
        (Set.Ioi 0) := fun t ht => by
      dsimp only; rw [map_smul]
      change ((t ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * matEvalAt hr (Gprod (t, ξ)) x i j = _
      rw [hG_eval t ht, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single k (fun l _ hlk => by
        rw [Matrix.diagonal_apply_ne _ hlk, mul_zero]) (fun h => (h (Finset.mem_univ k)).elim)]
      simp only [Matrix.diagonal_apply_eq]; push_cast; ring
    have hint_sum : ∀ (F : Finset (Fin N)) (g : Fin N → ℝ → ℂ),
        (∀ k ∈ F, Integrable (g k) (volume.restrict (Set.Ioi (0 : ℝ)))) →
        Integrable (fun t => ∑ k ∈ F, g k t) (volume.restrict (Set.Ioi (0 : ℝ))) ∧
        (∫ t in Set.Ioi (0 : ℝ), ∑ k ∈ F, g k t) =
          ∑ k ∈ F, ∫ t in Set.Ioi (0 : ℝ), g k t := fun F g h => by
      classical
      induction F using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        have ha_i := h a (Finset.mem_insert_self a s)
        have ⟨hs_i, hs_eq⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
        refine ⟨(ha_i.add hs_i).congr (Eventually.of_forall fun t =>
          (Finset.sum_insert (f := fun k => g k t) ha).symm), ?_⟩
        simp_rw [Finset.sum_insert ha]
        rw [integral_add ha_i hs_i, hs_eq]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun_eq, (hint_sum Finset.univ
      (fun k t => (V i k * (star V) k j) *
        ((t ^ (-1 / 2 : ℝ) * (hQ_herm.eigenvalues k / (t + hQ_herm.eigenvalues k)) : ℝ) : ℂ))
      fun k _ => (((balakrishnan_scalar_integral (hlam_pos k)).1).ofReal).const_mul _).2]
    have hterm_eq : ∀ k : Fin N,
        (∫ t in Set.Ioi (0 : ℝ), (V i k * (star V) k j) *
          ((t ^ (-1 / 2 : ℝ) * (hQ_herm.eigenvalues k /
            (t + hQ_herm.eigenvalues k)) : ℝ) : ℂ)) =
        (V i k * (star V) k j) * ((Real.pi * Real.sqrt (hQ_herm.eigenvalues k) : ℝ) : ℂ) :=
      fun k => by
        rw [integral_const_mul]
        congr 1
        exact (integral_ofReal (f := fun a : ℝ =>
          a ^ (-1 / 2 : ℝ) * (hQ_herm.eigenvalues k / (a + hQ_herm.eigenvalues k)))).trans
          (congrArg Complex.ofReal (balakrishnan_scalar_integral (hlam_pos k)).2)
    simp_rw [hterm_eq]
    rw [Complex.real_smul, Finset.mul_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun l _ hlk => by
      rw [Matrix.diagonal_apply_ne _ hlk, mul_zero]) (fun h => (h (Finset.mem_univ k)).elim)]
    simp only [Matrix.diagonal_apply_eq]; push_cast; field_simp [Real.pi_pos.ne']
  dsimp only; rw [hS_diag]
  let ds : Fin N → ℂ := fun k => (Real.sqrt (hQ_herm.eigenvalues k) : ℂ)
  change (V * Matrix.diagonal ds * star V).IsHermitian ∧
    (V * Matrix.diagonal ds * star V) * (V * Matrix.diagonal ds * star V) = Q
  refine ⟨?_, ?_⟩
  · change (V * Matrix.diagonal ds * star V)ᴴ = V * Matrix.diagonal ds * star V
    have hds : star ds = ds := by ext k; simp [ds]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    change V * (Matrix.diagonal (star ds) * Vᴴ) = V * (Matrix.diagonal ds * Vᴴ)
    rw [hds]
  · calc (V * Matrix.diagonal ds * star V) * (V * Matrix.diagonal ds * star V)
        = V * (Matrix.diagonal ds * ((star V * V) * Matrix.diagonal ds)) * star V := by
            simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal ds * Matrix.diagonal ds) * star V := by rw [hVVs, Matrix.one_mul]
      _ = V * Matrix.diagonal (fun k => (hQ_herm.eigenvalues k : ℂ)) * star V := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext i j; simp only [Matrix.diagonal_apply]; split_ifs with h
            · subst h; dsimp only [ds]
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_pos i).le]
            · simp
      _ = Q := hspec.symm

/-- Parametric Balakrishnan integral `Sval(ξ) = π⁻¹ ∫₀^∞ t^{-1/2} (t I + Q(ξ))⁻¹ Q(ξ) dt`:
constructs `Sval ∈ C^∞(U; M_N(MetivierSpace n r))` with order-0 symbol bounds and pointwise
Hermitian square-root identity `Sval(ξ)(x)² = Q(ξ)(x)`. -/
private theorem balakNormSqrt_exists {n N : ℕ} {m r c R₀ : ℝ} {hr : 0 < r}
    {A : MatrixSymbol n N m r} (hA : IsCoerciveHermitianSymbol hr A c R₀) :
    let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
    ∃ Sval : EuclideanSpace ℝ (Fin n) → MatMetivier n N r,
      ContDiffOn ℝ (⊤ : ℕ∞) Sval U ∧
      (∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ ξ ∈ U,
        (eucBracket ξ) ^ (k : ℝ) * ‖iteratedFDeriv ℝ k Sval ξ‖ ≤ Mk) ∧
      (∀ ξ ∈ U, ∀ x : Torus n,
        (matEvalAt hr (Sval ξ) x).IsHermitian ∧
        matEvalAt hr (Sval ξ) x * matEvalAt hr (Sval ξ) x =
          matEvalAt hr (balakNormQ A ξ) x) := by
  obtain ⟨Zprod, Gprod, hGprod_cd, hG_bd, hZG⟩ := balakGprod_smooth_and_bounds hA
  obtain ⟨hSval_cd, hSval_bd, hint0⟩ := balakIntegral_smooth_and_bounds hGprod_cd hG_bd
  exact ⟨_, hSval_cd, hSval_bd, fun ξ hξ x =>
    balakIntegral_spectral_sqrt hA hZG hξ (hint0 ξ hξ) x⟩

/-- **Balakrishnan resolvent Hermitian matrix square root** of a coercive Hermitian symbol
`A ∈ Γ^m_r(𝕋ⁿ; ℂ^{N × N})` (valid for ALL `r > 0`), satisfying pointwise Hermiticity and
`B(x, ξ)² = A(x, ξ)` on `{‖ξ‖ ≥ 2 R₀}`. -/
theorem exists_matSymSqrt {n N : ℕ} {m r c R₀ : ℝ} (hr : 0 < r)
    {A : MatrixSymbol n N m r} (hA : IsCoerciveHermitianSymbol hr A c R₀) :
    ∃ B : MatrixSymbol n N (m / 2) r,
      ∀ ξ : EuclideanSpace ℝ (Fin n), 2 * R₀ ≤ ‖ξ‖ → ∀ x : Torus n,
        (matEvalAt hr (matSymVal B ξ) x).IsHermitian ∧
        matEvalAt hr (matSymVal B ξ) x * matEvalAt hr (matSymVal B ξ) x =
          matEvalAt hr (matSymVal A ξ) x := by
  obtain ⟨Sval, hSval_cd, hSval_bd, hSval_pt⟩ := balakNormSqrt_exists hA
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hA.2.1
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R₀ < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  let χ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ξ => 1 - radialCutoff ((5 / 4 : ℝ) * R₀) (2 * R₀) ξ
  let phi : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => (eucBracket ξ) ^ (m / 2)
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.sub (contDiff_radialCutoff n _ _)
  have hphi_eq : phi = fun ξ => (1 + ‖ξ‖ ^ 2) ^ (m / 4) := funext fun ζ => by
    unfold phi eucBracket; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hphi_cd : ContDiff ℝ (⊤ : ℕ∞) phi := by
    rw [hphi_eq]
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
      fun ζ => (by positivity : (0 : ℝ) < 1 + ‖ζ‖ ^ 2).ne'
  let B : MatrixSymbol n N (m / 2) r := fun i j =>
    { val := fun ξ => χ ξ • (phi ξ • Sval ξ i j)
      smooth := fun ξ _ => by
        by_cases hξ : ‖ξ‖ < (5 / 4 : ℝ) * R₀
        · refine ((contDiffAt_const (c := (0 : MetivierSpace n r))).congr_of_eventuallyEq
            ?_).contDiffWithinAt
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with ζ hζ
          dsimp only [χ]
          rw [radialCutoff_eq_one_of_norm_le (by linarith) (by linarith) hζ.le, sub_self, zero_smul]
        · push Not at hξ
          exact (hχ_cd.contDiffAt.smul (hphi_cd.contDiffAt.smul
            ((contDiffOn_pi.mp (contDiffOn_pi.mp hSval_cd i) j).contDiffAt
              (hU_open.mem_nhds (show R₀ < ‖ξ‖ by linarith [hR₀_pos, hξ]))))).contDiffWithinAt
      deriv_bound := fun k => by
        have hχ_bd : ∀ q : ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ ξ, ‖iteratedFDeriv ℝ q χ ξ‖ ≤ Cq := fun q => by
          obtain ⟨Cq, hCq⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R₀ + 1))
            |>.image ((hχ_cd.continuous_iteratedFDeriv (by simp)).norm)).bddAbove
          refine ⟨max 1 Cq, le_trans zero_le_one (le_max_left _ _), fun ξ => ?_⟩
          by_cases hξ : ‖ξ‖ ≤ 2 * R₀ + 1
          · exact (hCq ⟨ξ, by simpa [Metric.mem_closedBall, dist_zero_right] using hξ, rfl⟩).trans
              (le_max_right 1 Cq)
          · push Not at hξ
            have h1 : χ =ᶠ[𝓝 ξ] fun _ => (1 : ℝ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
                (show 2 * R₀ < ‖ξ‖ by linarith)] with ζ hζ
              dsimp only [χ]
              rw [radialCutoff_eq_zero_of_norm_ge (by linarith) (by linarith) hζ.le, sub_zero]
            rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h1 q).eq_of_nhds]
            cases q with
            | zero => rw [norm_iteratedFDeriv_zero, norm_one]; exact le_max_left 1 Cq
            | succ q' =>
              rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero q'), Pi.zero_apply, norm_zero]
              exact le_trans zero_le_one (le_max_left _ _)
        choose Cχ hCχ0 hCχ using hχ_bd
        choose Cbr hCbr0 hCbr using fun q => exists_norm_iteratedFDeriv_eucBracket_rpow n (m / 2) q
        choose Ms hMs0 hMs using hSval_bd
        set Sχ : ℝ := ∑ q ∈ Finset.range (k + 1), Cχ q
        set Sbr : ℝ := ∑ q ∈ Finset.range (k + 1), Cbr q
        set Ss : ℝ := ∑ q ∈ Finset.range (k + 1), Ms q
        have hSχ0 : 0 ≤ Sχ := Finset.sum_nonneg fun q _ => hCχ0 q
        have hSbr0 : 0 ≤ Sbr := Finset.sum_nonneg fun q _ => hCbr0 q
        have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun q _ => hMs0 q
        set Cmid : ℝ := (1 + (2 * R₀ + 1) ^ 2) ^ ((k : ℝ) / 2)
        set Cprod : ℝ := (2 : ℝ) ^ k * Sbr * Ss
        refine ⟨max Cprod ((2 : ℝ) ^ k * Sχ * Cmid * Cprod),
          le_trans (by positivity) (le_max_left _ _), fun ξ _ => ?_⟩
        by_cases hlow : ‖ξ‖ < (5 / 4 : ℝ) * R₀
        · have heq0 : (fun ζ => χ ζ • (phi ζ • Sval ζ i j)) =ᶠ[𝓝 ξ] 0 := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlow] with ζ hζ
            dsimp only [χ, Pi.zero_apply]
            rw [radialCutoff_eq_one_of_norm_le (by linarith) (by linarith) hζ.le,
              sub_self, zero_smul]
          rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq0 k).eq_of_nhds]
          have hz :
              iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin n) → MetivierSpace n r) ξ = 0 := by
            cases k with
            | zero => ext; simp
            | succ k' =>
              change iteratedFDeriv ℝ (k' + 1)
                (fun _ : EuclideanSpace ℝ (Fin n) => (0 : MetivierSpace n r)) ξ = 0
              rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
          rw [hz, norm_zero, mul_zero]; exact le_trans (by positivity) (le_max_left _ _)
        · push Not at hlow
          have hξ_gt : R₀ < ‖ξ‖ := by linarith
          have hSij_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun ζ => Sval ζ i j) U :=
            contDiffOn_pi.mp (contDiffOn_pi.mp hSval_cd i) j
          have hprod_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun ζ => phi ζ • Sval ζ i j) U :=
            hphi_cd.contDiffOn.smul hSij_cd
          have hprod_bd : ∀ q ≤ k, (eucBracket ξ) ^ ((q : ℝ) - m / 2) *
              ‖iteratedFDeriv ℝ q (fun ζ => phi ζ • Sval ζ i j) ξ‖ ≤ Cprod := fun q hqk => by
            have hleib := norm_iteratedFDerivWithin_smul_le_leibniz hU_open hphi_cd.contDiffOn
              hSij_cd hξ_gt (k := q) (by simp)
            refine (mul_le_mul_of_nonneg_left hleib (by positivity [eucBracket_pos ξ])).trans ?_
            rw [Finset.mul_sum]
            have hterm : ∀ l ∈ Finset.range (q + 1),
                (eucBracket ξ) ^ ((q : ℝ) - m / 2) *
                  ((q.choose l : ℝ) * ‖iteratedFDeriv ℝ l phi ξ‖ *
                    ‖iteratedFDeriv ℝ (q - l) (fun ζ => Sval ζ i j) ξ‖) ≤
                (q.choose l : ℝ) * (Sbr * Ss) := fun l hl => by
              have hlq : l ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
              have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
              have h1 : ‖iteratedFDeriv ℝ l phi ξ‖ ≤
                  Sbr * (eucBracket ξ) ^ (-((l : ℝ) - m / 2)) := by
                have h' := (hCbr l ξ).trans (Finset.single_le_sum (fun a _ => hCbr0 a)
                  (Finset.mem_range.mpr (by omega : l < k + 1)))
                rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
                  le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos _), mul_comm]; exact h'
              let ev_ij : MatMetivier n N r →L[ℝ] MetivierSpace n r :=
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => MetivierSpace n r) j).comp
                  (ContinuousLinearMap.proj (R := ℝ)
                    (φ := fun _ : Fin N => Fin N → MetivierSpace n r) i)
              have h2 : ‖iteratedFDeriv ℝ (q - l) (fun ζ => Sval ζ i j) ξ‖ ≤
                  Ss * (eucBracket ξ) ^ (-((q - l : ℕ) : ℝ)) := by
                have hcomp := ev_ij.iteratedFDeriv_comp_left (x := ξ) (f := Sval) (i := q - l)
                  (hSval_cd.contDiffAt (hU_open.mem_nhds hξ_gt))
                  (WithTop.coe_le_coe.mpr (le_top : ((q - l : ℕ) : ℕ∞) ≤ ⊤))
                have hle_S : ‖iteratedFDeriv ℝ (q - l) (fun ζ => Sval ζ i j) ξ‖ ≤
                    ‖iteratedFDeriv ℝ (q - l) Sval ξ‖ :=
                  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => by
                    change ‖(iteratedFDeriv ℝ (q - l) (ev_ij ∘ Sval) ξ) v‖ ≤ _
                    rw [congrArg (fun L => L v) hcomp]
                    exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans
                      (ContinuousMultilinearMap.le_opNorm _ v)
                have h' := (mul_le_mul_of_nonneg_left hle_S (by positivity)).trans
                  ((hMs (q - l) ξ hξ_gt).trans (Finset.single_le_sum (fun a _ => hMs0 a)
                    (Finset.mem_range.mpr (by omega : q - l < k + 1))))
                rw [Real.rpow_neg hbr_pos.le, ← div_eq_mul_inv,
                  le_div_iff₀ (Real.rpow_pos_of_pos hbr_pos _), mul_comm]; exact h'
              have hpow : (eucBracket ξ) ^ ((q : ℝ) - m / 2) *
                  ((eucBracket ξ) ^ (-((l : ℝ) - m / 2)) *
                    (eucBracket ξ) ^ (-((q - l : ℕ) : ℝ))) = 1 := by
                rw [← Real.rpow_add hbr_pos, ← Real.rpow_add hbr_pos,
                  show ((q : ℝ) - m / 2) + (-((l : ℝ) - m / 2) + -((q - l : ℕ) : ℝ)) = 0 by
                    rw [Nat.cast_sub hlq]; ring, Real.rpow_zero]
              calc _ ≤ (eucBracket ξ) ^ ((q : ℝ) - m / 2) *
                      ((q.choose l : ℝ) * (Sbr * (eucBracket ξ) ^ (-((l : ℝ) - m / 2))) *
                        (Ss * (eucBracket ξ) ^ (-((q - l : ℕ) : ℝ)))) := by gcongr
                _ = (q.choose l : ℝ) * (Sbr * Ss * ((eucBracket ξ) ^ ((q : ℝ) - m / 2) *
                      ((eucBracket ξ) ^ (-((l : ℝ) - m / 2)) *
                        (eucBracket ξ) ^ (-((q - l : ℕ) : ℝ))))) := by ring
                _ = _ := by rw [hpow, mul_one]
            refine (Finset.sum_le_sum hterm).trans ?_
            rw [← Finset.sum_mul, show (∑ l ∈ Finset.range (q + 1), (q.choose l : ℝ)) =
              (2 : ℝ) ^ q by exact_mod_cast Nat.sum_range_choose q]
            have h2q : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hqk
            calc (2 : ℝ) ^ q * (Sbr * Ss) ≤ (2 : ℝ) ^ k * (Sbr * Ss) := by gcongr
              _ = Cprod := by dsimp only [Cprod]; ring
          by_cases hhi : 2 * R₀ < ‖ξ‖
          · have heq1 : (fun ζ => χ ζ • (phi ζ • Sval ζ i j)) =ᶠ[𝓝 ξ]
                fun ζ => phi ζ • Sval ζ i j := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hhi] with ζ hζ
              dsimp only [χ]
              rw [radialCutoff_eq_zero_of_norm_ge (by linarith) (by linarith) hζ.le,
                sub_zero, one_smul]
            rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq1 k).eq_of_nhds]
            exact (hprod_bd k le_rfl).trans (le_max_left _ _)
          · push Not at hhi
            refine le_trans ?_ (le_max_right Cprod _)
            have hleib := norm_iteratedFDerivWithin_smul_le_leibniz hU_open hχ_cd.contDiffOn
              hprod_cd hξ_gt (k := k) (by simp)
            refine (mul_le_mul_of_nonneg_left hleib (by positivity [eucBracket_pos ξ])).trans ?_
            rw [Finset.mul_sum]
            have hterm : ∀ q ∈ Finset.range (k + 1),
                (eucBracket ξ) ^ ((k : ℝ) - m / 2) * ((k.choose q : ℝ) * ‖iteratedFDeriv ℝ q χ ξ‖ *
                  ‖iteratedFDeriv ℝ (k - q) (fun ζ => phi ζ • Sval ζ i j) ξ‖) ≤
                (k.choose q : ℝ) * (Sχ * Cmid * Cprod) := fun q hq => by
              have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
              have hbr_pos : 0 < eucBracket ξ := eucBracket_pos ξ
              have hge1 : 1 ≤ eucBracket ξ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖ξ‖])
              have hbr_q : (eucBracket ξ) ^ (q : ℝ) ≤ Cmid := by
                have hle : eucBracket ξ ≤ (1 + (2 * R₀ + 1) ^ 2) ^ (1 / 2 : ℝ) := by
                  unfold eucBracket; rw [Real.sqrt_eq_rpow]
                  exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ξ])
                    (by norm_num)
                calc (eucBracket ξ) ^ (q : ℝ) ≤ (eucBracket ξ) ^ (k : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hge1 (Nat.cast_le.mpr hqk)
                  _ ≤ ((1 + (2 * R₀ + 1) ^ 2) ^ (1 / 2 : ℝ)) ^ (k : ℝ) :=
                      Real.rpow_le_rpow hbr_pos.le hle (Nat.cast_nonneg k)
                  _ = Cmid := by
                      rw [← Real.rpow_mul (by positivity)]; dsimp only [Cmid]; congr 1; ring
              have hpow : (eucBracket ξ) ^ ((k : ℝ) - m / 2) =
                  (eucBracket ξ) ^ (q : ℝ) * (eucBracket ξ) ^ (((k - q : ℕ) : ℝ) - m / 2) := by
                rw [← Real.rpow_add hbr_pos]; congr 1; rw [Nat.cast_sub hqk]; ring
              have hχq : ‖iteratedFDeriv ℝ q χ ξ‖ ≤ Sχ :=
                (hCχ q ξ).trans (Finset.single_le_sum (fun a _ => hCχ0 a) hq)
              rw [hpow]
              calc _ = (k.choose q : ℝ) * (‖iteratedFDeriv ℝ q χ ξ‖ * (eucBracket ξ) ^ (q : ℝ) *
                      ((eucBracket ξ) ^ (((k - q : ℕ) : ℝ) - m / 2) *
                        ‖iteratedFDeriv ℝ (k - q) (fun ζ => phi ζ • Sval ζ i j) ξ‖)) := by ring
                _ ≤ (k.choose q : ℝ) * (Sχ * Cmid * Cprod) := by
                    gcongr; exact hprod_bd (k - q) (Nat.sub_le k q)
            refine (Finset.sum_le_sum hterm).trans_eq ?_
            rw [← Finset.sum_mul, show (∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ)) =
              (2 : ℝ) ^ k by exact_mod_cast Nat.sum_range_choose k]; ring }
  refine ⟨B, fun ξ hξ x => ?_⟩
  have hBev : matEvalAt hr (matSymVal B ξ) x =
      (((eucBracket ξ) ^ (m / 2) : ℝ) : ℂ) • matEvalAt hr (Sval ξ) x := by
    ext i j; change metivierToContinuous n hr (χ ξ • (phi ξ • Sval ξ i j)) x = _
    have hχ1 : χ ξ = 1 := by
      dsimp only [χ]
      rw [radialCutoff_eq_zero_of_norm_ge (by linarith) (by linarith) hξ, sub_zero]
    rw [hχ1, one_smul,
      show phi ξ • Sval ξ i j = (((eucBracket ξ) ^ (m / 2) : ℝ) : ℂ) • Sval ξ i j from
        (algebraMap_smul ℂ _ _).symm]
    exact congrArg (fun g : C(Torus n, ℂ) => g x) (map_smul (metivierToContinuous n hr) _ _)
  have ⟨hSh, hSsq⟩ := hSval_pt ξ (show R₀ < ‖ξ‖ by linarith) x
  rw [hBev]
  refine ⟨isHermitian_smul_real hSh _, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSsq]
  have hQev : matEvalAt hr (balakNormQ A ξ) x =
      (((eucBracket ξ) ^ (-m) : ℝ) : ℂ) • matEvalAt hr (matSymVal A ξ) x := by
    ext i j; exact congrArg (fun g : C(Torus n, ℂ) => g x)
      (map_smul (metivierToContinuous n hr) _ ((A i j).val ξ))
  rw [hQev, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Real.rpow_add (eucBracket_pos ξ), ← Real.rpow_add (eucBracket_pos ξ),
    show m / 2 + m / 2 + -m = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul]


end BotgeAnalysis3Lean.Frontiers
