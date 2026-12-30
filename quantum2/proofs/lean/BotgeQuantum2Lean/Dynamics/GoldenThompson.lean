/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Golden–Thompson Trace Inequality via Compound Matrices and Log-Majorization

Proves the Golden–Thompson inequality for Hermitian matrices `A, B : Matrix (Fin m) (Fin m) ℂ`:
`Re Tr(e^{A + B}) ≤ Re Tr(e^A e^B)` (with both traces purely real), via:

* `Matrix.Norms.L2Operator`: Mathlib's `CStarAlgebra` Euclidean `ℓ²` operator norm on matrices.
* `matrix_lie_trotter_sym`: `(e^{A/(2k)} e^{B/k} e^{A/(2k)})^k → e^{A+B}`.
* `opNorm_sq_le_sq`: `‖X Y X‖² ≤ ‖X² Y² X²‖` for Hermitian positive semidefinite `X, Y`, iterated
  to `‖e^{A+B}‖ ≤ ‖e^{A/2} e^B e^{A/2}‖`.
* `compound r M`: `r`-th exterior power (compound matrix) indexed by `Fin r ↪o Fin m`, with
  Cauchy–Binet `compound r (A * B) = compound r A * compound r B`, `compound_conjTranspose`,
  `compound_diagonal`, and `compound_continuous`.
* `golden_thompson_log_majorization`: Weyl multiplicative majorization
  `∏_{j < r} λ↓(e^{A+B})_j ≤ ∏_{j < r} λ↓(e^{A/2} e^B e^{A/2})_j`.
* `weyl_log_majorization_sum_le`: Abel-summation lemma converting log-majorization to
  `∑ e^{x_j} ≤ ∑ e^{y_j}`.
* `thm_golden_thompson`: Lecture 9 capstone (`thm:q2-golden-thompson`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder BigOperators Topology Matrix.Norms.L2Operator
open scoped InnerProductSpace
open Filter Matrix NormedSpace

/-- Constructive decidable equality on order embeddings `Fin r ↪o Fin m`. -/
instance instDecidableEqOrderEmbFin {r m : ℕ} : DecidableEq (Fin r ↪o Fin m) :=
  fun a b => decidable_of_iff (∀ i : Fin r, a i = b i)
    ⟨fun h => RelEmbedding.ext h, fun h i => by rw [h]⟩

namespace BotgeQuantum2Lean.Dynamics

/-! ### Operator norm, unitary invariance, and Hermitian exponentials -/

section OpNorm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Operator norm is invariant under conjugation by a unitary matrix. -/
theorem opNorm_unitary_conj (U : Matrix.unitaryGroup α ℂ) (M : Matrix α α ℂ) :
    ‖U.1 * M * U.1ᴴ‖ = ‖M‖ := by
  have hnorm1 : ‖(1 : Matrix α α ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      have hx : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
          (1 : Matrix α α ℂ)) x = x := by ext i; simp
      rw [hx, one_mul]
  have hU_le : ‖U.1‖ ≤ 1 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self U.1
    have hu : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [hu] at h1
    nlinarith [norm_nonneg U.1]
  have hUh_le : ‖U.1ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hsub : ∀ (A : Matrix α α ℂ) (V : Matrix α α ℂ), ‖V‖ ≤ 1 → ‖V * A * Vᴴ‖ ≤ ‖A‖ := by
    intro A V hV
    have hVh : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
    calc ‖V * A * Vᴴ‖ ≤ ‖V * A‖ * ‖Vᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖V‖ * ‖A‖) * ‖Vᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hV (norm_nonneg _)) hVh
            (norm_nonneg _) (by positivity)
      _ = ‖A‖ := by ring
  refine le_antisymm (hsub M U.1 hU_le) ?_
  have hback : U.1ᴴ * (U.1 * M * U.1ᴴ) * (U.1ᴴ)ᴴ = M := by
    rw [Matrix.conjTranspose_conjTranspose]
    have hu : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    calc U.1ᴴ * (U.1 * M * U.1ᴴ) * U.1
        = (U.1ᴴ * U.1) * M * (U.1ᴴ * U.1) := by simp [Matrix.mul_assoc]
      _ = M := by rw [hu, Matrix.one_mul, Matrix.mul_one]
  exact (hsub (U.1 * M * U.1ᴴ) U.1ᴴ hUh_le).trans_eq' (by rw [hback])

/-- Helper unpacking `IsHermitian.spectral_theorem` into explicit `U * diag * Uᴴ` form. -/
private lemma spectral_eq_conj {M : Matrix α α ℂ} (hM : M.IsHermitian) :
    M = hM.eigenvectorUnitary.1 *
      Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * hM.eigenvectorUnitary.1ᴴ := by
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- Operator norm of a Hermitian positive semidefinite matrix equals its largest eigenvalue. -/
theorem opNorm_eq_sup_eigenvalues {S : Matrix α α ℂ} (hS : S.PosSemidef)
    (hne : (Finset.univ : Finset α).Nonempty) :
    ‖S‖ = Finset.univ.sup' hne hS.1.eigenvalues := by
  have hnorm : ‖S‖ = ‖Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hS.1.eigenvalues)‖ := by
    conv_lhs => rw [spectral_eq_conj hS.1]
    exact opNorm_unitary_conj hS.1.eigenvectorUnitary _
  rw [hnorm, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by
      obtain ⟨i, hi⟩ := hne
      exact (hS.eigenvalues_nonneg i).trans (Finset.le_sup' _ hi))).mpr fun i => ?_
    change ‖(hS.1.eigenvalues i : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (hS.eigenvalues_nonneg i)]
    exact Finset.le_sup' hS.1.eigenvalues (Finset.mem_univ i)
  · refine Finset.sup'_le hne _ fun i _ => ?_
    have := norm_le_pi_norm (RCLike.ofReal (K := ℂ) ∘ hS.1.eigenvalues) i
    simpa [Complex.norm_real, Real.norm_of_nonneg (hS.eigenvalues_nonneg i)] using this

/-- Unitary matrix expressed as a unit of `Matrix α α ℂ`. -/
private def unitaryToUnits (U : Matrix.unitaryGroup α ℂ) : (Matrix α α ℂ)ˣ :=
  ⟨U.1, U.1ᴴ, Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.mem_unitaryGroup_iff'.mp U.2⟩

/-- For a Hermitian matrix `M`, `exp M` is positive definite. -/
theorem posDef_exp_of_isHermitian {M : Matrix α α ℂ} (hM : M.IsHermitian) :
    (NormedSpace.exp M).PosDef := by
  set U := hM.eigenvectorUnitary
  have hexp_eq : NormedSpace.exp M =
      U.1 * Matrix.diagonal (fun i => ((Real.exp (hM.eigenvalues i) : ℝ) : ℂ)) * U.1ᴴ := by
    have hconj : M = (unitaryToUnits U : Matrix α α ℂ) *
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hM.eigenvalues) *
        ((unitaryToUnits U)⁻¹ : (Matrix α α ℂ)ˣ) := spectral_eq_conj hM
    conv_lhs => rw [hconj]
    rw [Matrix.exp_units_conj (unitaryToUnits U)]
    change U.1 * NormedSpace.exp (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hM.eigenvalues)) *
        U.1ᴴ = _
    congr 2
    rw [Matrix.exp_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, RCLike.ofReal_eq_complex_ofReal]
      have he : NormedSpace.exp (Complex.ofReal ∘ hM.eigenvalues) i =
          NormedSpace.exp (hM.eigenvalues i : ℂ) := by
        have hsum := Pi.hasSum.mp
          (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (Complex.ofReal ∘ hM.eigenvalues)) i
        have hsum' : HasSum (fun k : ℕ => ((hM.eigenvalues i : ℂ) ^ k) / (k.factorial : ℂ))
            (NormedSpace.exp (Complex.ofReal ∘ hM.eigenvalues) i) :=
          hsum.congr_fun fun k => by
            rw [NormedSpace.expSeries_apply_eq, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
              inv_mul_eq_div]; rfl
        have hsum2 : HasSum (fun k : ℕ => ((hM.eigenvalues i : ℂ) ^ k) / (k.factorial : ℂ))
            (NormedSpace.exp (hM.eigenvalues i : ℂ)) :=
          (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (hM.eigenvalues i : ℂ)).congr_fun fun k => by
            rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, inv_mul_eq_div]
        exact hsum'.unique hsum2
      rw [he, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
    · simp [h]
  rw [hexp_eq]
  have hdiag_pd : (Matrix.diagonal (fun i => ((Real.exp (hM.eigenvalues i) : ℝ) : ℂ))).PosDef :=
    Matrix.PosDef.diagonal fun i => by
      exact_mod_cast Real.exp_pos (hM.eigenvalues i)
  have hinj : Function.Injective U.1ᴴ.mulVec := by
    have hunit : IsUnit U.1ᴴ := (unitaryToUnits U)⁻¹.isUnit
    exact Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hconj := hdiag_pd.conjTranspose_mul_mul_same hinj
  simpa [Matrix.conjTranspose_conjTranspose] using hconj

/-- Natural-number scaling identity `exp (k • X) = (exp X) ^ k` for matrices. -/
private lemma exp_nsmul_matrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    ∀ k : ℕ, NormedSpace.exp (k • X) = (NormedSpace.exp X) ^ k
  | 0 => by simp [NormedSpace.exp_zero]
  | k + 1 => by
    rw [add_smul, one_smul, pow_succ,
      Matrix.exp_add_of_commute (k • X) X (Commute.smul_left (Commute.refl X) k),
      exp_nsmul_matrix X k]

/-- Symmetric **Lie–Trotter product formula** for complex matrices. -/
theorem matrix_lie_trotter_sym {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    Tendsto (fun k : ℕ =>
      (NormedSpace.exp (((2 * (k + 1 : ℕ) : ℂ)⁻¹) • A) *
       NormedSpace.exp (((k + 1 : ℕ) : ℂ)⁻¹ • B) *
       NormedSpace.exp (((2 * (k + 1 : ℕ) : ℂ)⁻¹) • A)) ^ (k + 1))
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  have hnorm1 : ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      have : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
          (1 : Matrix (Fin m) (Fin m) ℂ)) x = x := by
        ext i; simp
      rw [this, one_mul]
  let M : ℝ := ‖A‖ + ‖B‖
  have hM_nn : 0 ≤ M := by positivity
  -- Elementary bound: `‖e^X - (1 + X)‖ ≤ ‖X‖² e^{‖X‖}`.
  have hre_hasSum : ∀ r : ℝ, HasSum (fun k : ℕ => r ^ k / (k.factorial : ℝ)) (Real.exp r) := by
    intro r
    rw [Real.exp_eq_exp_ℝ]
    refine (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) r).congr_fun fun k => ?_
    rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, inv_mul_eq_div]
  have hexp_rem : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      ‖NormedSpace.exp X - (1 + X)‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
    intro X
    have hsum := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) X
    have hsub : HasSum (fun k : ℕ => ((k + 2).factorial : ℂ)⁻¹ • X ^ (k + 2))
        (NormedSpace.exp X - (1 + X)) := by
      have h01 := (hasSum_nat_add_iff' 2).mpr hsum
      have hsimp : ∀ k : ℕ,
          (NormedSpace.expSeries ℂ (Matrix (Fin m) (Fin m) ℂ) k) (fun _ => X) =
          (k.factorial : ℂ)⁻¹ • X ^ k := fun k => by
        simp [NormedSpace.expSeries_apply_eq]
      simp_rw [hsimp, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero,
        pow_one] at h01
      exact h01
    have hnorm : HasSum (fun k : ℕ => ‖X‖ ^ (k + 2) / (k.factorial : ℝ))
        (‖X‖ ^ 2 * Real.exp ‖X‖) := by
      refine ((hre_hasSum ‖X‖).mul_left (‖X‖ ^ 2)).congr_fun fun k => ?_
      rw [pow_add]; ring
    refine le_of_tendsto_of_tendsto (continuous_norm.tendsto _ |>.comp hsub.tendsto_sum_nat)
      hnorm.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
    calc ‖∑ k ∈ Finset.range N, ((k + 2).factorial : ℂ)⁻¹ • X ^ (k + 2)‖
        ≤ ∑ k ∈ Finset.range N, ‖((k + 2).factorial : ℂ)⁻¹ • X ^ (k + 2)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, ‖X‖ ^ (k + 2) / (k.factorial : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
          have hf : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          exact div_le_div₀ (by positivity) (norm_pow_le' X (by omega)) (by positivity) hf
  have hnorm_exp : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
    intro X
    have hsum := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) X
    refine le_of_tendsto_of_tendsto (continuous_norm.tendsto _ |>.comp hsum.tendsto_sum_nat)
      (hre_hasSum ‖X‖).tendsto_sum_nat (Eventually.of_forall fun N => ?_)
    calc ‖∑ k ∈ Finset.range N, (NormedSpace.expSeries ℂ _ k) (fun _ => X)‖
        ≤ ∑ k ∈ Finset.range N, ‖(NormedSpace.expSeries ℂ _ k) (fun _ => X)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, ‖X‖ ^ k / (k.factorial : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [NormedSpace.expSeries_apply_eq, norm_smul, norm_inv, Complex.norm_natCast,
            inv_mul_eq_div]
          cases k with
          | zero => simpa using hnorm1
          | succ k =>
            exact div_le_div_of_nonneg_right (norm_pow_le' X (Nat.succ_pos k)) (by positivity)
  -- Telescoping bound: `‖S^k - T^k‖ ≤ k · R^{k-1} · ‖S - T‖`.
  have htel : ∀ (S T : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) (R : ℝ),
      ‖S‖ ≤ R → ‖T‖ ≤ R → 0 ≤ R →
      ‖S ^ k - T ^ k‖ ≤ (k : ℝ) * R ^ (k - 1) * ‖S - T‖ := by
    intro S T k R hS hT hR
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ S k, pow_succ T k,
        show S ^ k * S - T ^ k * T = S ^ k * (S - T) + (S ^ k - T ^ k) * T by noncomm_ring]
      calc ‖S ^ k * (S - T) + (S ^ k - T ^ k) * T‖
          ≤ ‖S ^ k‖ * ‖S - T‖ + ‖S ^ k - T ^ k‖ * ‖T‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ R ^ k * ‖S - T‖ + ((k : ℝ) * R ^ (k - 1) * ‖S - T‖) * R := by
            gcongr
            cases k with
            | zero => simpa using hnorm1
            | succ k =>
              exact (norm_pow_le' S (Nat.succ_pos k)).trans
                (pow_le_pow_left₀ (norm_nonneg _) hS _)
        _ ≤ ((k + 1 : ℕ) : ℝ) * R ^ k * ‖S - T‖ := by
            cases k with
            | zero => simp
            | succ k =>
              push_cast
              have hpow : R ^ k * R = R ^ (k + 1) := (pow_succ R k).symm
              calc R ^ (k + 1) * ‖S - T‖ + (↑k + 1) * R ^ k * ‖S - T‖ * R
                  = R ^ (k + 1) * ‖S - T‖ + (↑k + 1) * (R ^ k * R) * ‖S - T‖ := by ring
                _ = (↑k + 1 + 1) * R ^ (k + 1) * ‖S - T‖ := by rw [hpow]; ring
                _ ≤ (↑k + 1 + 1) * R ^ (k + 1) * ‖S - T‖ := le_rfl
  -- Per-step error: `‖S_k^{k+1} - T_k^{k+1}‖ ≤ 3 M² e^{2M} / (k+1)`.
  have hbound : ∀ k : ℕ,
      let n : ℝ := ((k + 1 : ℕ) : ℝ)
      let Sk := NormedSpace.exp (((2 * (n : ℂ))⁻¹) • A) *
        NormedSpace.exp ((n : ℂ)⁻¹ • B) *
        NormedSpace.exp (((2 * (n : ℂ))⁻¹) • A)
      let Tk := NormedSpace.exp ((n : ℂ)⁻¹ • (A + B))
      ‖Sk ^ (k + 1) - Tk ^ (k + 1)‖ ≤ (3 * M ^ 2 * Real.exp (2 * M)) / n := by
    intro k
    dsimp only
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hn_pos : 0 < n := by positivity
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.succ_pos k)
    set X := (2 * (n : ℂ))⁻¹ • A
    set Y := (n : ℂ)⁻¹ • B
    set Z := (n : ℂ)⁻¹ • (A + B)
    have hX_norm : ‖X‖ = ‖A‖ / (2 * n) := by
      simp [X, norm_smul, abs_of_pos hn_pos, div_eq_inv_mul]
    have hY_norm : ‖Y‖ = ‖B‖ / n := by
      simp [Y, norm_smul, abs_of_pos hn_pos, div_eq_inv_mul]
    have hsum_XY : 2 * ‖X‖ + ‖Y‖ = M / n := by
      rw [hX_norm, hY_norm]; dsimp only [M]; field_simp [hn_pos.ne']
    have hZ_norm : ‖Z‖ ≤ M / n := by
      rw [show Z = (n : ℂ)⁻¹ • (A + B) from rfl, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hn_pos.le, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_add_le A B) (by positivity)
    set R : ℝ := Real.exp (M / n)
    have hSk_norm : ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp X‖ ≤ R := by
      calc _ ≤ ‖NormedSpace.exp X‖ * ‖NormedSpace.exp Y‖ * ‖NormedSpace.exp X‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ Real.exp ‖X‖ * Real.exp ‖Y‖ * Real.exp ‖X‖ := by gcongr <;> exact hnorm_exp _
        _ = Real.exp (2 * ‖X‖ + ‖Y‖) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ = R := by rw [hsum_XY]
    have hTk_norm : ‖NormedSpace.exp Z‖ ≤ R :=
      (hnorm_exp Z).trans (Real.exp_le_exp.mpr hZ_norm)
    have hdiff_le : ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp X -
        NormedSpace.exp Z‖ ≤ 3 * M ^ 2 * Real.exp M / n ^ 2 := by
      set eX := NormedSpace.exp X - (1 + X)
      set eY := NormedSpace.exp Y - (1 + Y)
      have hZ_eq : X + X + Y = Z := by
        dsimp only [X, Y, Z]
        rw [← add_smul, smul_add, show (2 * (n : ℂ))⁻¹ + (2 * (n : ℂ))⁻¹ = (n : ℂ)⁻¹ by
          have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
          field_simp [hnc]; ring]
      have hdecomp : NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp X - (1 + Z) =
          eX * NormedSpace.exp Y * NormedSpace.exp X +
          (1 + X) * eY * NormedSpace.exp X +
          (1 + X) * (1 + Y) * eX +
          (X * Y + Y * X + X * X + X * Y * X) := by
        dsimp only [eX, eY]; rw [← hZ_eq]; noncomm_ring
      have h1X : ‖1 + X‖ ≤ Real.exp ‖X‖ :=
        (norm_add_le _ _).trans (by linarith [Real.add_one_le_exp ‖X‖, hnorm1])
      have h1Y : ‖1 + Y‖ ≤ Real.exp ‖Y‖ :=
        (norm_add_le _ _).trans (by linarith [Real.add_one_le_exp ‖Y‖, hnorm1])
      have hexp_le_M : Real.exp (2 * ‖X‖ + ‖Y‖) ≤ Real.exp M := by
        rw [hsum_XY]; exact Real.exp_le_exp.mpr (div_le_self hM_nn hn_ge1)
      have hprod_e : Real.exp ‖X‖ * Real.exp ‖Y‖ * Real.exp ‖X‖ ≤ Real.exp M := by
        rwa [← Real.exp_add, ← Real.exp_add,
          show ‖X‖ + ‖Y‖ + ‖X‖ = 2 * ‖X‖ + ‖Y‖ by ring]
      have h1_le : ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp X - (1 + Z)‖ ≤
          2 * M ^ 2 * Real.exp M / n ^ 2 := by
        rw [hdecomp]
        have ht1 : ‖eX * NormedSpace.exp Y * NormedSpace.exp X‖ ≤
            ‖X‖ ^ 2 * Real.exp M := by
          calc _ ≤ ‖eX‖ * ‖NormedSpace.exp Y‖ * ‖NormedSpace.exp X‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ (‖X‖ ^ 2 * Real.exp ‖X‖) * Real.exp ‖Y‖ * Real.exp ‖X‖ := by
                gcongr <;> [exact hexp_rem X; exact hnorm_exp Y; exact hnorm_exp X]
            _ = ‖X‖ ^ 2 * (Real.exp ‖X‖ * Real.exp ‖Y‖ * Real.exp ‖X‖) := by ring
            _ ≤ ‖X‖ ^ 2 * Real.exp M := mul_le_mul_of_nonneg_left hprod_e (sq_nonneg _)
        have ht2 : ‖(1 + X) * eY * NormedSpace.exp X‖ ≤ ‖Y‖ ^ 2 * Real.exp M := by
          calc _ ≤ ‖1 + X‖ * ‖eY‖ * ‖NormedSpace.exp X‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ Real.exp ‖X‖ * (‖Y‖ ^ 2 * Real.exp ‖Y‖) * Real.exp ‖X‖ := by
                gcongr <;> [exact hexp_rem Y; exact hnorm_exp X]
            _ = ‖Y‖ ^ 2 * (Real.exp ‖X‖ * Real.exp ‖Y‖ * Real.exp ‖X‖) := by ring
            _ ≤ ‖Y‖ ^ 2 * Real.exp M := mul_le_mul_of_nonneg_left hprod_e (sq_nonneg _)
        have ht3 : ‖(1 + X) * (1 + Y) * eX‖ ≤ ‖X‖ ^ 2 * Real.exp M := by
          calc _ ≤ ‖1 + X‖ * ‖1 + Y‖ * ‖eX‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ Real.exp ‖X‖ * Real.exp ‖Y‖ * (‖X‖ ^ 2 * Real.exp ‖X‖) := by
                gcongr; exact hexp_rem X
            _ = ‖X‖ ^ 2 * (Real.exp ‖X‖ * Real.exp ‖Y‖ * Real.exp ‖X‖) := by ring
            _ ≤ ‖X‖ ^ 2 * Real.exp M := mul_le_mul_of_nonneg_left hprod_e (sq_nonneg _)
        have ht4 : ‖X * Y + Y * X + X * X + X * Y * X‖ ≤
            (2 * ‖X‖ * ‖Y‖ + ‖X‖ ^ 2) * (1 + M) := by
          have htri : ‖X * Y + Y * X + X * X + X * Y * X‖ ≤
              ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ + ‖X‖ * ‖X‖ + ‖X‖ * ‖Y‖ * ‖X‖ := by
            calc _ ≤ ‖X * Y + Y * X + X * X‖ + ‖X * Y * X‖ := norm_add_le _ _
              _ ≤ ‖X * Y + Y * X‖ + ‖X * X‖ + ‖X * Y‖ * ‖X‖ := by
                  gcongr
                  · exact norm_add_le _ _
                  · exact norm_mul_le _ _
              _ ≤ ‖X * Y‖ + ‖Y * X‖ + ‖X‖ * ‖X‖ + ‖X * Y‖ * ‖X‖ := by
                  have h1 := norm_add_le (X * Y) (Y * X)
                  have h2 := norm_mul_le X X
                  have h3 := norm_mul_le (X * Y) X
                  linarith
              _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ + ‖X‖ * ‖X‖ + ‖X‖ * ‖Y‖ * ‖X‖ := by
                  have h1 := norm_mul_le X Y
                  have h2 := norm_mul_le Y X
                  have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg X)
                  linarith
          have hXM : ‖X‖ ≤ M := by
            linarith [show 0 ≤ ‖X‖ by positivity, show 0 ≤ ‖Y‖ by positivity,
              show 2 * ‖X‖ + ‖Y‖ ≤ M by rw [hsum_XY]; exact div_le_self hM_nn hn_ge1]
          have hxyx : ‖X‖ * ‖Y‖ * ‖X‖ ≤ (2 * ‖X‖ * ‖Y‖ + ‖X‖ ^ 2) * M := by
            have hle1 : ‖X‖ * ‖Y‖ ≤ 2 * ‖X‖ * ‖Y‖ + ‖X‖ ^ 2 := by
              nlinarith [mul_nonneg (norm_nonneg X) (norm_nonneg Y), sq_nonneg ‖X‖]
            exact (mul_le_mul_of_nonneg_left hXM (by positivity)).trans
              (mul_le_mul_of_nonneg_right hle1 hM_nn)
          linarith
        have hquad : 2 * ‖X‖ ^ 2 + ‖Y‖ ^ 2 + (2 * ‖X‖ * ‖Y‖ + ‖X‖ ^ 2) ≤ (M / n) ^ 2 := by
          rw [← hsum_XY]
          have hsq : (2 * ‖X‖ + ‖Y‖) ^ 2 =
              4 * ‖X‖ ^ 2 + 4 * ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 := by ring
          linarith [sq_nonneg ‖X‖, mul_nonneg (norm_nonneg X) (norm_nonneg Y)]
        have h1M : 1 + M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
        have htot := norm_add_le (eX * NormedSpace.exp Y * NormedSpace.exp X +
          (1 + X) * eY * NormedSpace.exp X + (1 + X) * (1 + Y) * eX)
          (X * Y + Y * X + X * X + X * Y * X)
        have htot2 := norm_add_le (eX * NormedSpace.exp Y * NormedSpace.exp X +
          (1 + X) * eY * NormedSpace.exp X) ((1 + X) * (1 + Y) * eX)
        have htot3 := norm_add_le (eX * NormedSpace.exp Y * NormedSpace.exp X)
          ((1 + X) * eY * NormedSpace.exp X)
        have hmid : (2 * ‖X‖ ^ 2 + ‖Y‖ ^ 2) * Real.exp M +
            (2 * ‖X‖ * ‖Y‖ + ‖X‖ ^ 2) * (1 + M) ≤
            2 * M ^ 2 * Real.exp M / n ^ 2 := by
          have hA : (2 * ‖X‖ ^ 2 + ‖Y‖ ^ 2) * Real.exp M ≤ (M / n) ^ 2 * Real.exp M :=
            mul_le_mul_of_nonneg_right
              (by linarith [hquad, show 0 ≤ 2 * ‖X‖ * ‖Y‖ + ‖X‖ ^ 2 by positivity])
              (Real.exp_pos M).le
          have hB : (2 * ‖X‖ * ‖Y‖ + ‖X‖ ^ 2) * (1 + M) ≤ (M / n) ^ 2 * Real.exp M :=
            mul_le_mul
              (by linarith [hquad, show 0 ≤ 2 * ‖X‖ ^ 2 + ‖Y‖ ^ 2 by positivity])
              h1M (by positivity) (by positivity)
          have hdiv : 2 * (M / n) ^ 2 * Real.exp M = 2 * M ^ 2 * Real.exp M / n ^ 2 := by ring
          linarith
        linarith
      have h2_le : ‖NormedSpace.exp Z - (1 + Z)‖ ≤ M ^ 2 * Real.exp M / n ^ 2 := by
        have hZ_M : ‖Z‖ ≤ M := hZ_norm.trans (div_le_self hM_nn hn_ge1)
        calc ‖NormedSpace.exp Z - (1 + Z)‖
            ≤ ‖Z‖ ^ 2 * Real.exp ‖Z‖ := hexp_rem Z
          _ ≤ (M / n) ^ 2 * Real.exp M :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hZ_norm 2)
                (Real.exp_le_exp.mpr hZ_M) (Real.exp_pos _).le (by positivity)
          _ = M ^ 2 * Real.exp M / n ^ 2 := by ring
      calc _ = ‖(NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp X - (1 + Z)) -
              (NormedSpace.exp Z - (1 + Z))‖ := by congr 1; abel
        _ ≤ ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp X - (1 + Z)‖ +
            ‖NormedSpace.exp Z - (1 + Z)‖ := norm_sub_le _ _
        _ ≤ 2 * M ^ 2 * Real.exp M / n ^ 2 + M ^ 2 * Real.exp M / n ^ 2 := add_le_add h1_le h2_le
        _ = 3 * M ^ 2 * Real.exp M / n ^ 2 := by ring
    have hRk : R ^ (k + 1 - 1) ≤ Real.exp M := by
      rw [Nat.add_sub_cancel, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by
        calc (k : ℝ) * (M / n) ≤ n * (M / n) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (by positivity)
          _ = M := mul_div_cancel₀ M hn_pos.ne')
    calc _ ≤ n * R ^ (k + 1 - 1) * ‖_ - _‖ :=
            htel _ _ (k + 1) R hSk_norm hTk_norm (Real.exp_pos _).le
      _ ≤ n * Real.exp M * (3 * M ^ 2 * Real.exp M / n ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRk hn_pos.le) hdiff_le
            (norm_nonneg _) (by positivity)
      _ = 3 * M ^ 2 * Real.exp (2 * M) / n := by
          have hexp2 : Real.exp M * Real.exp M = Real.exp (2 * M) := by
            rw [← Real.exp_add]; congr 1; ring
          field_simp [hn_pos.ne']
          rw [sq, hexp2, mul_comm 2 M]; ring
  have hpow_T : ∀ k : ℕ, (NormedSpace.exp (((k + 1 : ℕ) : ℂ)⁻¹ • (A + B))) ^ (k + 1) =
      NormedSpace.exp (A + B) := fun k => by
    rw [← exp_nsmul_matrix]
    congr 1
    have hnc : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hnc, one_smul]
  have hzero : Tendsto (fun k : ℕ => (3 * M ^ 2 * Real.exp (2 * M)) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 * M ^ 2 * Real.exp (2 * M))
    simpa [div_eq_mul_inv] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hzero
  rw [← hpow_T k]
  exact hbound k

/-! ### Operator-norm squaring inequality for positive semidefinite matrices -/

/-- For Hermitian positive semidefinite `X, Y`, `‖X Y X‖² ≤ ‖X² Y² X²‖`. -/
theorem opNorm_sq_le_sq {X Y : Matrix α α ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ‖X * Y * X‖ ^ 2 ≤ ‖X ^ 2 * Y ^ 2 * X ^ 2‖ := by
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · have hS_psd : (X * Y * X).PosSemidef := by
      have := hY.conjTranspose_mul_mul_same X
      rwa [hX.1.eq] at this
    rw [opNorm_eq_sup_eigenvalues hS_psd hne]
    have hle_X2Y : Finset.univ.sup' hne hS_psd.1.eigenvalues ≤ ‖X ^ 2 * Y‖ := by
      let clm (N : Matrix α α ℂ) : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α :=
        Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) N
      refine Finset.sup'_le hne _ fun i _ => ?_
      set lam : ℝ := hS_psd.1.eigenvalues i
      have hlam_nn : 0 ≤ lam := hS_psd.eigenvalues_nonneg i
      by_cases hlam0 : lam = 0
      · rw [hlam0]; exact norm_nonneg _
      set v : EuclideanSpace ℂ α := hS_psd.1.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hS_psd.1.eigenvectorBasis.orthonormal.1 i
      have hv_eig : clm (X * Y * X) v = (lam : ℂ) • v := by
        ext j
        have := congrFun (hS_psd.1.mulVec_eigenvectorBasis i) j
        simpa [clm, Matrix.ofLp_toEuclideanCLM, v, lam, Complex.real_smul,
          Matrix.mul_assoc] using this
      set w : EuclideanSpace ℂ α := clm X v
      have hw_eig : clm (X ^ 2 * Y) w = (lam : ℂ) • w := by
        have hmul : X ^ 2 * Y * X = X * (X * Y * X) := by rw [sq]; simp [Matrix.mul_assoc]
        have h1 : clm (X ^ 2 * Y) w = clm X (clm (X * Y * X) v) := by
          ext k
          simp only [clm, Matrix.ofLp_toEuclideanCLM, w, Matrix.mulVec_mulVec]
          exact congrFun (congrArg (fun N => N *ᵥ v.ofLp) hmul) k
        rw [h1, hv_eig, map_smul]
      have hw_ne : w ≠ 0 := fun h0 => by
        have hv0 : (lam : ℂ) • v = 0 := by
          rw [← hv_eig]
          have : clm (X * Y) w = clm (X * Y * X) v := by
            ext k; simp [clm, Matrix.ofLp_toEuclideanCLM, w, Matrix.mulVec_mulVec]
          rw [← this, h0, map_zero]
        have := norm_eq_zero.mpr hv0
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_nn, hv_norm, mul_one] at this
        exact hlam0 this
      have hbd : lam * ‖w‖ ≤ ‖X ^ 2 * Y‖ * ‖w‖ := by
        calc lam * ‖w‖ = ‖(lam : ℂ) • w‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_nn]
          _ = ‖clm (X ^ 2 * Y) w‖ := by rw [← hw_eig]
          _ ≤ ‖clm (X ^ 2 * Y)‖ * ‖w‖ := (clm _).le_opNorm w
          _ = ‖X ^ 2 * Y‖ * ‖w‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact le_of_mul_le_mul_right hbd (norm_pos_iff.mpr hw_ne)
    calc (Finset.univ.sup' hne hS_psd.1.eigenvalues) ^ 2
        ≤ ‖X ^ 2 * Y‖ ^ 2 :=
          pow_le_pow_left₀ (by
            obtain ⟨i, hi⟩ := hne
            exact (hS_psd.eigenvalues_nonneg i).trans (Finset.le_sup' _ hi)) hle_X2Y 2
      _ = ‖(X ^ 2 * Y) * (X ^ 2 * Y)ᴴ‖ := by
          have := Matrix.l2_opNorm_conjTranspose_mul_self (X ^ 2 * Y)ᴴ
          rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at this
          linarith [sq ‖X ^ 2 * Y‖]
      _ = ‖X ^ 2 * Y ^ 2 * X ^ 2‖ := by
          congr 1
          rw [Matrix.conjTranspose_mul, hY.1.eq, show (X ^ 2)ᴴ = X ^ 2 by
            rw [sq, Matrix.conjTranspose_mul, hX.1.eq]]
          simp [sq, Matrix.mul_assoc]
  · have : IsEmpty α := not_nonempty_iff.mp (by simpa [Finset.univ_nonempty_iff] using hne)
    have h0 : ∀ M : Matrix α α ℂ, ‖M‖ = 0 := fun M => by
      rw [Matrix.l2_opNorm_def]
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => ?_) (norm_nonneg _)
      simp [Subsingleton.elim x 0]
    simp [h0]

/-- Powers of a positive semidefinite matrix are positive semidefinite. -/
private lemma posSemidef_pow {S : Matrix α α ℂ} (hS : S.PosSemidef) :
    ∀ r : ℕ, (S ^ r).PosSemidef
  | 0 => by simpa using Matrix.PosSemidef.one
  | r + 1 => by
    set U := hS.1.eigenvectorUnitary
    have hpr : ∀ k : ℕ, S ^ k =
        U.1 * Matrix.diagonal (fun i => ((hS.1.eigenvalues i ^ k : ℝ) : ℂ)) * U.1ᴴ := by
      intro k; induction k with
      | zero =>
        rw [pow_zero]
        have hd : Matrix.diagonal (fun i : α => ((hS.1.eigenvalues i ^ 0 : ℝ) : ℂ)) = 1 := by
          ext i j; by_cases h : i = j
          · subst h; simp
          · simp [h]
        rw [hd, Matrix.mul_one]
        exact (Matrix.mem_unitaryGroup_iff.mp U.2).symm
      | succ k ih =>
        rw [pow_succ, ih]
        have hspecS : S = U.1 * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hS.1.eigenvalues) *
            U.1ᴴ := spectral_eq_conj hS.1
        calc U.1 * Matrix.diagonal (fun i => ((hS.1.eigenvalues i ^ k : ℝ) : ℂ)) * U.1ᴴ * S
            = U.1 * Matrix.diagonal (fun i => ((hS.1.eigenvalues i ^ k : ℝ) : ℂ)) *
                (U.1ᴴ * U.1) * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hS.1.eigenvalues) *
                U.1ᴴ := by
              conv_lhs => rhs; rw [hspecS]
              simp only [Matrix.mul_assoc]
          _ = U.1 * Matrix.diagonal (fun i => ((hS.1.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) *
                U.1ᴴ := by
              rw [show U.1ᴴ * U.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.mul_one,
                Matrix.mul_assoc U.1, Matrix.diagonal_mul_diagonal]
              congr 2; ext i j; by_cases h : i = j <;> simp [h, pow_succ]
    rw [hpr (r + 1)]
    have hdiag : (Matrix.diagonal
        (fun i => ((hS.1.eigenvalues i ^ (r + 1) : ℝ) : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i =>
        show (0 : ℂ) ≤ ((hS.1.eigenvalues i ^ (r + 1) : ℝ) : ℂ) by
          exact_mod_cast pow_nonneg (hS.eigenvalues_nonneg i) (r + 1)
    simpa [Matrix.conjTranspose_conjTranspose] using hdiag.conjTranspose_mul_mul_same U.1ᴴ

/-- Iterated operator-norm bound: `‖X Y X‖^{2^k} ≤ ‖X^{2^k} Y^{2^k} X^{2^k}‖`. -/
theorem opNorm_pow_two_le {X Y : Matrix α α ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ∀ k : ℕ, ‖X * Y * X‖ ^ (2 ^ k) ≤ ‖X ^ (2 ^ k) * Y ^ (2 ^ k) * X ^ (2 ^ k)‖
  | 0 => by simp
  | k + 1 => by
    have ih := opNorm_pow_two_le hX hY k
    calc ‖X * Y * X‖ ^ (2 ^ (k + 1))
        = (‖X * Y * X‖ ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ ‖X ^ (2 ^ k) * Y ^ (2 ^ k) * X ^ (2 ^ k)‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih 2
      _ ≤ ‖(X ^ (2 ^ k)) ^ 2 * (Y ^ (2 ^ k)) ^ 2 * (X ^ (2 ^ k)) ^ 2‖ :=
          opNorm_sq_le_sq (posSemidef_pow hX _) (posSemidef_pow hY _)
      _ = ‖X ^ (2 ^ (k + 1)) * Y ^ (2 ^ (k + 1)) * X ^ (2 ^ (k + 1))‖ := by
          simp only [← pow_mul, ← pow_succ]

end OpNorm

/-! ### `r`-th compound matrix and Cauchy–Binet -/

section Compound

variable {m r : ℕ}

/-- The `r`-th compound (exterior power) matrix of `M`, indexed by strictly increasing maps
`Fin r ↪o Fin m`. -/
def compound (r : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin r ↪o Fin m) (Fin r ↪o Fin m) ℂ :=
  fun I J => (M.submatrix I J).det

private lemma orderEmb_eq_of_subset_range {I J : Fin r ↪o Fin m}
    (hsub : ∀ a : Fin r, I a ∈ Set.range J) : I = J := by
  have hcard : (Finset.univ.image I).card = (Finset.univ.image J).card := by
    rw [Finset.card_image_of_injective _ I.injective, Finset.card_image_of_injective _ J.injective]
  have hfin : Finset.univ.image I = Finset.univ.image J :=
    Finset.eq_of_subset_of_card_le (by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨a, rfl⟩ := hx
      exact hsub a) (by rw [hcard])
  have heq : (I : Fin r → Fin m) = (J : Fin r → Fin m) :=
    StrictMono.eq_of_range_eq I.strictMono J.strictMono (by
      ext x; simpa [Finset.mem_image] using Finset.ext_iff.mp hfin x)
  exact RelEmbedding.ext fun a => congrFun heq a

theorem compound_one : compound r (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext I J
  by_cases h : I = J
  · subst h
    simp only [compound, Matrix.one_apply_eq]
    have : (1 : Matrix (Fin m) (Fin m) ℂ).submatrix I I = 1 := by
      ext a b; simp [Matrix.submatrix_apply, Matrix.one_apply, I.injective.eq_iff]
    rw [this, Matrix.det_one]
  · simp only [compound, Matrix.one_apply_ne h]
    have hne : ∃ a : Fin r, I a ∉ Set.range J := by
      by_contra hall; push Not at hall; exact h (orderEmb_eq_of_subset_range hall)
    obtain ⟨a, ha⟩ := hne
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    exact ite_eq_right fun heq => ha ⟨b, heq.symm⟩

theorem compound_conjTranspose (M : Matrix (Fin m) (Fin m) ℂ) :
    compound r Mᴴ = (compound r M)ᴴ := by
  ext I J
  simp only [compound, Matrix.conjTranspose_apply]
  rw [show Mᴴ.submatrix I J = (M.submatrix J I)ᴴ by
    ext a b; simp [Matrix.submatrix_apply, Matrix.conjTranspose_apply]]
  exact Matrix.det_conjTranspose _

/-- **Cauchy–Binet identity**: `compound r (A * B) = compound r A * compound r B`. -/
theorem compound_mul (A B : Matrix (Fin m) (Fin m) ℂ) :
    compound r (A * B) = compound r A * compound r B := by
  ext I J
  simp only [compound, Matrix.mul_apply]
  rw [Matrix.det_apply]
  have hrow : ∀ σ : Equiv.Perm (Fin r),
      ∏ a : Fin r, (A * B).submatrix I J (σ a) a =
        ∑ f : Fin r → Fin m,
          (∏ a : Fin r, A (I (σ a)) (f a)) * (∏ a : Fin r, B (f a) (J a)) := by
    intro σ
    calc ∏ a : Fin r, (A * B).submatrix I J (σ a) a
        = ∏ a : Fin r, ∑ x : Fin m, A (I (σ a)) x * B x (J a) :=
          Finset.prod_congr rfl fun a _ => by
            simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      _ = ∑ f : Fin r → Fin m, ∏ a : Fin r, (A (I (σ a)) (f a) * B (f a) (J a)) :=
          Fintype.prod_sum fun a x => A (I (σ a)) x * B x (J a)
      _ = ∑ f : Fin r → Fin m,
            (∏ a : Fin r, A (I (σ a)) (f a)) * (∏ a : Fin r, B (f a) (J a)) :=
          Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
  calc ∑ σ : Equiv.Perm (Fin r),
          (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin r, (A * B).submatrix I J (σ a) a
      = ∑ σ : Equiv.Perm (Fin r),
          (Equiv.Perm.sign σ : ℤ) •
            ∑ f : Fin r → Fin m,
              (∏ a : Fin r, A (I (σ a)) (f a)) * (∏ a : Fin r, B (f a) (J a)) :=
        Finset.sum_congr rfl fun σ _ => by rw [hrow σ]
    _ = ∑ σ : Equiv.Perm (Fin r), ∑ f : Fin r → Fin m,
          (Equiv.Perm.sign σ : ℤ) •
            ((∏ a : Fin r, A (I (σ a)) (f a)) * (∏ a : Fin r, B (f a) (J a))) :=
        Finset.sum_congr rfl fun σ _ => Finset.smul_sum
    _ = _ := by
        rw [Finset.sum_comm]
        have hgroup : ∀ f : Fin r → Fin m,
            ∑ σ : Equiv.Perm (Fin r),
                (Equiv.Perm.sign σ : ℤ) •
                  ((∏ a : Fin r, A (I (σ a)) (f a)) * (∏ a : Fin r, B (f a) (J a))) =
              (A.submatrix I f).det * (∏ a : Fin r, B (f a) (J a)) := by
          intro f
          rw [Matrix.det_apply, Finset.sum_mul]
          congr 1 with σ
          simp only [Matrix.submatrix_apply, zsmul_eq_mul, Units.smul_def]
          ring
        simp_rw [hgroup]
        have hnoninj : ∀ f : Fin r → Fin m, ¬ Function.Injective f → (A.submatrix I f).det = 0 := by
          intro f hni
          rw [Function.Injective] at hni; push Not at hni
          obtain ⟨a, b, hab, hne⟩ := hni
          exact Matrix.det_zero_of_column_eq hne fun i => by simp [Matrix.submatrix_apply, hab]
        let φ : (Fin r ↪o Fin m) × Equiv.Perm (Fin r) → (Fin r → Fin m) :=
          fun p a => p.1 (p.2 a)
        have hφ_inj : Function.Injective φ := by
          rintro ⟨K1, τ1⟩ ⟨K2, τ2⟩ h
          have hK_range : Set.range K1 = Set.range K2 := by
            ext x; constructor
            · rintro ⟨a, rfl⟩; refine ⟨τ2 (τ1⁻¹ a), ?_⟩
              simpa [φ] using (congrFun h (τ1⁻¹ a)).symm
            · rintro ⟨a, rfl⟩; refine ⟨τ1 (τ2⁻¹ a), ?_⟩
              simpa [φ] using congrFun h (τ2⁻¹ a)
          have hK : K1 = K2 := RelEmbedding.ext fun a =>
            congrFun (StrictMono.eq_of_range_eq K1.strictMono K2.strictMono hK_range) a
          subst hK
          exact Prod.ext rfl (Equiv.ext fun a => K1.injective (congrFun h a))
        have hsum_eq : ∑ f : Fin r → Fin m,
              (A.submatrix I f).det * (∏ a : Fin r, B (f a) (J a)) =
            ∑ p : (Fin r ↪o Fin m) × Equiv.Perm (Fin r),
              (A.submatrix I (φ p)).det * (∏ a : Fin r, B (φ p a) (J a)) := by
          refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ)) ?_).symm.trans ?_
          · intro f _ hf
            have hni : ¬ Function.Injective f := fun hinj => hf <| by
              let s : Finset (Fin m) := Finset.univ.image f
              have hcard : s.card = r := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
              let K : Fin r ↪o Fin m := s.orderEmbOfFin hcard
              have hrange : Set.range f = Set.range K := by
                ext x
                have hK_r : x ∈ Set.range K ↔ x ∈ s := by
                  rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
                rw [hK_r]; simp [s]
              let τ : Equiv.Perm (Fin r) :=
                Equiv.ofBijective
                  (fun a => (Equiv.ofInjective K K.injective).symm ⟨f a, hrange ▸ ⟨a, rfl⟩⟩)
                  (Finite.injective_iff_bijective.mp fun a b hab => by
                    have := congrArg (fun x => (Equiv.ofInjective K K.injective x).val) hab
                    simp only [Equiv.apply_symm_apply] at this
                    exact hinj this)
              refine Finset.mem_image.mpr ⟨(K, τ), Finset.mem_univ _, funext fun a => ?_⟩
              dsimp only [φ, τ, Equiv.ofBijective_apply]
              exact congrArg Subtype.val
                ((Equiv.ofInjective K K.injective).apply_symm_apply ⟨f a, hrange ▸ ⟨a, rfl⟩⟩)
            simp [hnoninj f hni]
          · rw [Finset.sum_image fun _ _ _ _ h => hφ_inj h]
        rw [hsum_eq, Fintype.sum_prod_type]
        congr 1 with K
        have hdet_perm : ∀ τ : Equiv.Perm (Fin r),
            (A.submatrix I (fun a => K (τ a))).det =
              (Equiv.Perm.sign τ : ℤ) • (A.submatrix I K).det := by
          intro τ
          have h : ((A.submatrix I K).submatrix id τ).det =
              (Equiv.Perm.sign τ : ℤ) • (A.submatrix I K).det := by
            rw [Matrix.det_permute', zsmul_eq_mul]
          exact h
        have hsumK : ∑ τ : Equiv.Perm (Fin r),
              (A.submatrix I (φ (K, τ))).det * (∏ a : Fin r, B (φ (K, τ) a) (J a)) =
            (A.submatrix I K).det *
              ∑ τ : Equiv.Perm (Fin r),
                (Equiv.Perm.sign τ : ℤ) • ∏ a : Fin r, B (K (τ a)) (J a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          change (A.submatrix I (fun a => K (τ a))).det * (∏ a : Fin r, B (K (τ a)) (J a)) = _
          rw [hdet_perm τ, zsmul_eq_mul, zsmul_eq_mul]; ring
        rw [hsumK]
        congr 1
        rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun τ _ => by
          rw [Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; rfl

theorem compound_diagonal (d : Fin m → ℂ) :
    compound r (Matrix.diagonal d) =
      Matrix.diagonal (fun I : Fin r ↪o Fin m => ∏ a : Fin r, d (I a)) := by
  ext I J
  by_cases h : I = J
  · subst h
    simp only [compound, Matrix.diagonal_apply_eq]
    have : (Matrix.diagonal d).submatrix I I = Matrix.diagonal (fun a => d (I a)) := by
      ext a b; simp [Matrix.submatrix_apply, Matrix.diagonal_apply, I.injective.eq_iff]
    rw [this, Matrix.det_diagonal]
  · simp only [compound, Matrix.diagonal_apply, ite_eq_right h]
    have hne : ∃ a : Fin r, I a ∉ Set.range J := by
      by_contra hall; push Not at hall; exact h (orderEmb_eq_of_subset_range hall)
    obtain ⟨a, ha⟩ := hne
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
    exact ite_eq_right fun heq => ha ⟨b, heq.symm⟩

theorem compound_pow (M : Matrix (Fin m) (Fin m) ℂ) :
    ∀ k : ℕ, compound r (M ^ k) = (compound r M) ^ k
  | 0 => by rw [pow_zero, pow_zero, compound_one]
  | k + 1 => by rw [pow_succ, pow_succ, compound_mul, compound_pow M k]

theorem compound_continuous (r : ℕ) : Continuous (compound (m := m) r) := by
  refine continuous_matrix fun I J => ?_
  unfold compound
  simp_rw [Matrix.det_apply]
  have hsum : ∀ s : Finset (Equiv.Perm (Fin r)),
      Continuous (fun M : Matrix (Fin m) (Fin m) ℂ =>
        ∑ σ ∈ s, (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin r, M (I (σ a)) (J a)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert σ s hnot ih =>
      simp_rw [Finset.sum_insert hnot]
      have hprod_cont : ∀ t : Finset (Fin r),
          Continuous (fun M : Matrix (Fin m) (Fin m) ℂ =>
            ∏ a ∈ t, M (I (σ a)) (J a)) := fun t => by
        induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a t hna iht =>
          simp_rw [Finset.prod_insert hna]
          have hcur : Continuous (fun M : Matrix (Fin m) (Fin m) ℂ => M (I (σ a)) (J a)) :=
            (continuous_apply (J a)).comp (continuous_apply (I (σ a)))
          exact hcur.mul iht
      have hterm : Continuous (fun M : Matrix (Fin m) (Fin m) ℂ =>
          (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin r, M (I (σ a)) (J a)) :=
        (hprod_cont Finset.univ).zsmul _
      exact hterm.add ih
  exact hsum Finset.univ

/-- Compound of a positive semidefinite matrix is positive semidefinite. -/
theorem compound_posSemidef {S : Matrix (Fin m) (Fin m) ℂ} (hS : S.PosSemidef) :
    (compound r S).PosSemidef := by
  set U := hS.1.eigenvectorUnitary
  have heq : compound r S =
      compound r U.1 *
        Matrix.diagonal (fun I : Fin r ↪o Fin m => ∏ a : Fin r, (hS.1.eigenvalues (I a) : ℂ)) *
        (compound r U.1)ᴴ := by
    have hmul : compound r S =
        compound r U.1 * compound r (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hS.1.eigenvalues)) *
          compound r U.1ᴴ := by
      conv_lhs => rw [spectral_eq_conj hS.1]
      rw [compound_mul, compound_mul]
    rw [hmul, compound_diagonal, compound_conjTranspose]
    rfl
  rw [heq]
  have hdiag : (Matrix.diagonal
      (fun I : Fin r ↪o Fin m => ∏ a : Fin r, (hS.1.eigenvalues (I a) : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun I => by
      have : ∏ a : Fin r, (hS.1.eigenvalues (I a) : ℂ) =
          ((∏ a : Fin r, hS.1.eigenvalues (I a) : ℝ) : ℂ) := by push_cast; rfl
      rw [this]
      change (0 : ℂ) ≤ ((∏ a : Fin r, hS.1.eigenvalues (I a) : ℝ) : ℂ)
      exact_mod_cast Finset.prod_nonneg fun a _ => hS.eigenvalues_nonneg (I a)
  simpa [Matrix.conjTranspose_conjTranspose] using
    hdiag.conjTranspose_mul_mul_same (compound r U.1)ᴴ

/-- Eigenvalues of a Hermitian `m × m` matrix indexed directly by `Fin m` in antitone order. -/
def eigFin {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) (j : Fin m) : ℝ :=
  hM.eigenvalues₀ (j.cast (Fintype.card_fin m).symm)

theorem eigFin_antitone {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) :
    Antitone (eigFin hM) := fun _ _ hij =>
  hM.eigenvalues₀_antitone hij

/-- Permutation matching `eigFin hM` to `hM.eigenvalues`. -/
def eigPerm (m : ℕ) : Equiv.Perm (Fin m) :=
  (finCongr (Fintype.card_fin m).symm).trans
    (Fintype.equivOfCardEq (by simp :
      Fintype.card (Fin (Fintype.card (Fin m))) = Fintype.card (Fin m)))

theorem eigFin_eq_eigenvalues_perm {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian)
    (j : Fin m) : hM.eigenvalues (eigPerm m j) = eigFin hM j := by
  dsimp only [eigFin, eigPerm, Matrix.IsHermitian.eigenvalues, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Operator norm of `compound r S` for Hermitian PSD `S` equals the product of its `r` largest
eigenvalues (`r ≤ m`). -/
theorem opNorm_compound_eq_prod_eigenvalues {S : Matrix (Fin m) (Fin m) ℂ} (hS : S.PosSemidef)
    (hr : r ≤ m) :
    ‖compound r S‖ =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), eigFin hS.1 j := by
  set U := hS.1.eigenvectorUnitary
  have hU_unit : compound r U.1 ∈ Matrix.unitaryGroup (Fin r ↪o Fin m) ℂ := by
    constructor
    · change (compound r U.1)ᴴ * compound r U.1 = 1
      rw [← compound_conjTranspose, ← compound_mul]
      have h1 : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [h1, compound_one]
    · change compound r U.1 * (compound r U.1)ᴴ = 1
      rw [← compound_conjTranspose, ← compound_mul]
      have h1 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
      rw [h1, compound_one]
  have hcomp_eq : compound r S =
      compound r U.1 *
        Matrix.diagonal (fun I : Fin r ↪o Fin m =>
          ((∏ a : Fin r, hS.1.eigenvalues (I a) : ℝ) : ℂ)) *
        (compound r U.1)ᴴ := by
    have hmul : compound r S =
        compound r U.1 * compound r (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hS.1.eigenvalues)) *
          compound r U.1ᴴ := by
      conv_lhs => rw [spectral_eq_conj hS.1]
      rw [compound_mul, compound_mul]
    rw [hmul, compound_diagonal, compound_conjTranspose]
    congr 2; congr 1; funext I; push_cast; rfl
  rw [hcomp_eq, opNorm_unitary_conj ⟨compound r U.1, hU_unit⟩, Matrix.l2_opNorm_diagonal]
  let I0 : Fin r ↪o Fin m :=
    OrderEmbedding.ofStrictMono (fun a : Fin r => ⟨a.val, lt_of_lt_of_le a.isLt hr⟩)
      (fun _ _ h => h)
  have hprod_I0 : ∏ a : Fin r, eigFin hS.1 (I0 a) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), eigFin hS.1 j := by
    refine Finset.prod_bij (fun (a : Fin r) _ => I0 a) (fun a _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact a.isLt)
      (fun _ _ _ _ h => I0.injective h) (fun j hj => ?_) (fun _ _ => rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hI0_le : ∀ J : Fin r ↪o Fin m, ∀ a : Fin r, I0 a ≤ J a := fun J a => by
    have : ∀ k : ℕ, ∀ hk : k < r, k ≤ (J ⟨k, hk⟩).val := fun k => by
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : J ⟨k, by omega⟩ < J ⟨k + 1, hk⟩ := J.strictMono (Nat.lt_succ_self k)
        have := ih (by omega)
        omega
    exact this a.val a.isLt
  have hnn : ∀ i : Fin m, 0 ≤ eigFin hS.1 i := fun i => by
    rw [← eigFin_eq_eigenvalues_perm]; exact hS.eigenvalues_nonneg _
  have hsort : ∀ (f : Fin r → Fin m), Function.Injective f →
      ∃ J : Fin r ↪o Fin m, ∏ a : Fin r, eigFin hS.1 (f a) = ∏ a : Fin r, eigFin hS.1 (J a) := by
    intro f hinj
    let s : Finset (Fin m) := Finset.univ.image f
    have hcard : s.card = r := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let J : Fin r ↪o Fin m := s.orderEmbOfFin hcard
    have hrange : Set.range f = Set.range J := by
      ext x; rw [Finset.range_orderEmbOfFin]; simp [s]
    let τ : Equiv.Perm (Fin r) :=
      Equiv.ofBijective (fun a => (Equiv.ofInjective J J.injective).symm ⟨f a, hrange ▸ ⟨a, rfl⟩⟩)
        (by
          refine (Finite.injective_iff_bijective).mp fun a b hab => ?_
          have := congrArg (fun x => (Equiv.ofInjective J J.injective x).val) hab
          simp only [Equiv.apply_symm_apply] at this
          exact hinj this)
    refine ⟨J, Fintype.prod_equiv τ _ _ fun a => ?_⟩
    congr 1
    exact congrArg Subtype.val
      ((Equiv.ofInjective J J.injective).apply_symm_apply ⟨f a, hrange ▸ ⟨a, rfl⟩⟩) |>.symm
  have hmax : ∀ I : Fin r ↪o Fin m,
      ∏ a : Fin r, hS.1.eigenvalues (I a) ≤ ∏ a : Fin r, eigFin hS.1 (I0 a) := fun I => by
    let f : Fin r → Fin m := fun a => (eigPerm m).symm (I a)
    have hf_eq : ∏ a : Fin r, hS.1.eigenvalues (I a) = ∏ a : Fin r, eigFin hS.1 (f a) :=
      Finset.prod_congr rfl fun a _ => by
        dsimp only [f]
        have := eigFin_eq_eigenvalues_perm hS.1 ((eigPerm m).symm (I a))
        rwa [Equiv.apply_symm_apply] at this
    rw [hf_eq]
    obtain ⟨J, hJ⟩ := hsort f ((eigPerm m).symm.injective.comp I.injective)
    rw [hJ]
    have hprod_mono : ∀ (t : Finset (Fin r)),
        ∏ a ∈ t, eigFin hS.1 (J a) ≤ ∏ a ∈ t, eigFin hS.1 (I0 a) := fun t => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t hna iht =>
        rw [Finset.prod_insert hna, Finset.prod_insert hna]
        exact mul_le_mul (eigFin_antitone hS.1 (hI0_le J a)) iht
          (Finset.prod_nonneg fun b _ => hnn (J b)) (hnn (I0 a))
    exact hprod_mono Finset.univ
  obtain ⟨K0, hK0_eq⟩ : ∃ K0 : Fin r ↪o Fin m,
      ∏ a : Fin r, hS.1.eigenvalues (K0 a) = ∏ a : Fin r, eigFin hS.1 (I0 a) := by
    let f : Fin r → Fin m := fun a => eigPerm m (I0 a)
    have hf_inj : Function.Injective f := (eigPerm m).injective.comp I0.injective
    let s : Finset (Fin m) := Finset.univ.image f
    have hcard : s.card = r := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    let K0 : Fin r ↪o Fin m := s.orderEmbOfFin hcard
    have hrange : Set.range f = Set.range K0 := by
      ext x; rw [Finset.range_orderEmbOfFin]; simp [s]
    let τ : Equiv.Perm (Fin r) :=
      Equiv.ofBijective (fun a => (Equiv.ofInjective K0 K0.injective).symm ⟨f a, hrange ▸ ⟨a, rfl⟩⟩)
        (by
          refine (Finite.injective_iff_bijective).mp fun a b hab => ?_
          have := congrArg (fun x => (Equiv.ofInjective K0 K0.injective x).val) hab
          simp only [Equiv.apply_symm_apply] at this
          exact hf_inj this)
    refine ⟨K0, ?_⟩
    have hperm : ∏ a : Fin r, hS.1.eigenvalues (f a) =
        ∏ a : Fin r, hS.1.eigenvalues (K0 a) :=
      Fintype.prod_equiv τ _ _ fun a => by
        congr 1
        exact congrArg Subtype.val
          ((Equiv.ofInjective K0 K0.injective).apply_symm_apply ⟨f a, hrange ▸ ⟨a, rfl⟩⟩) |>.symm
    rw [← hperm]
    exact Finset.prod_congr rfl fun a _ => eigFin_eq_eigenvalues_perm hS.1 (I0 a)
  rw [← hprod_I0]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun a _ => hnn (I0 a))).mpr fun I => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun a _ =>
      hS.eigenvalues_nonneg (I a))]
    exact hmax I
  · have := norm_le_pi_norm
      (fun I : Fin r ↪o Fin m => ((∏ a : Fin r, hS.1.eigenvalues (I a) : ℝ) : ℂ)) K0
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun a _ =>
      hS.eigenvalues_nonneg (K0 a)), hK0_eq] at this
    exact this

end Compound

/-! ### Abel summation lemma and Golden–Thompson trace inequality -/

section GoldenThompson

/-- **Weyl log-majorization to exponential sum** (Abel summation): if `x : Fin m → ℝ` is antitone
and all prefix sums satisfy `∑_{j < r} x_j ≤ ∑_{j < r} y_j`, then `∑ e^{x_j} ≤ ∑ e^{y_j}`. -/
theorem weyl_log_majorization_sum_le {m : ℕ} {x y : Fin m → ℝ}
    (hx : Antitone x)
    (hpref : ∀ r : ℕ, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), x j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), y j) :
    ∑ j : Fin m, Real.exp (x j) ≤ ∑ j : Fin m, Real.exp (y j) := by
  have hconv : ∀ j : Fin m, Real.exp (x j) * (y j - x j) ≤ Real.exp (y j) - Real.exp (x j) := by
    intro j
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y j - x j))
      (Real.exp_pos (x j)).le
    rw [← Real.exp_add, show x j + (y j - x j) = y j by ring] at hmul
    linarith
  suffices h0 : 0 ≤ ∑ j : Fin m, Real.exp (x j) * (y j - x j) by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hconv j
    rw [Finset.sum_sub_distrib] at this
    linarith
  let d : Fin m → ℝ := fun j => y j - x j
  let w : Fin m → ℝ := fun j => Real.exp (x j)
  have hw_nn : ∀ j : Fin m, 0 ≤ w j := fun j => (Real.exp_pos _).le
  have hw_anti : Antitone w := fun _ _ hij => Real.exp_le_exp.mpr (hx hij)
  let D : ℕ → ℝ := fun r => ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), d j
  have hD_nn : ∀ r : ℕ, 0 ≤ D r := fun r => by
    dsimp only [D, d]; rw [Finset.sum_sub_distrib]; linarith [hpref r]
  have hsbp : ∀ r : ℕ, (hr : r ≤ m) →
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), w j * d j =
        (if hr0 : r = 0 then 0 else w ⟨r - 1, by omega⟩ * D r) +
        ∑ k : Fin (r - 1),
          (w ⟨k.val, by omega⟩ - w ⟨k.val + 1, by omega⟩) * D (k.val + 1) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hsplit : Finset.univ.filter (fun j : Fin m => j.val < r + 1) =
          insert ⟨r, hr⟩ (Finset.univ.filter (fun j : Fin m => j.val < r)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnot : (⟨r, hr⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => j.val < r) := by simp
      rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
      have hDr : D (r + 1) = d ⟨r, hr⟩ + D r := by
        dsimp only [D]; rw [hsplit, Finset.sum_insert hnot]
      cases r with
      | zero =>
        simp only [dite_eq_right (Nat.succ_ne_zero 0), zero_add]
        have hD0 : D 0 = 0 := by simp [D]
        rw [hDr, hD0, add_zero]
        simp
      | succ r =>
        rw [dite_eq_right (Nat.succ_ne_zero r), dite_eq_right (Nat.succ_ne_zero (r + 1))]
        have hsum_step :
            (∑ k : Fin (r + 1 + 1 - 1),
              (w ⟨k.val, by omega⟩ - w ⟨k.val + 1, by omega⟩) * D (k.val + 1)) =
            (∑ k : Fin r,
              (w ⟨k.val, by omega⟩ - w ⟨k.val + 1, by omega⟩) * D (k.val + 1)) +
              (w ⟨r, by omega⟩ - w ⟨r + 1, hr⟩) * D (r + 1) := by
          have h := Fin.sum_univ_castSucc (n := r)
            (fun k : Fin (r + 1) =>
              (w ⟨k.val, by omega⟩ - w ⟨k.val + 1, by omega⟩) * D (k.val + 1))
          simp only [Fin.val_castSucc, Fin.val_last] at h
          exact h
        rw [hsum_step]
        have hw1 : w ⟨r + 1 + 1 - 1, by omega⟩ = w ⟨r + 1, hr⟩ := rfl
        have hw2 : w ⟨r + 1 - 1, by omega⟩ = w ⟨r, by omega⟩ := rfl
        rw [hw1, hw2, hDr]
        change w ⟨r + 1, hr⟩ * d ⟨r + 1, hr⟩ +
            (w ⟨r, by omega⟩ * D (r + 1) +
              ∑ k : Fin r,
                (w ⟨k.val, by omega⟩ - w ⟨k.val + 1, by omega⟩) * D (k.val + 1)) =
          w ⟨r + 1, hr⟩ * (d ⟨r + 1, hr⟩ + D (r + 1)) +
            ((∑ k : Fin r,
                (w ⟨k.val, by omega⟩ - w ⟨k.val + 1, by omega⟩) * D (k.val + 1)) +
              (w ⟨r, by omega⟩ - w ⟨r + 1, hr⟩) * D (r + 1))
        ring
  have htot := hsbp m le_rfl
  rw [show Finset.univ.filter (fun j : Fin m => j.val < m) = Finset.univ by
    ext j; simp] at htot
  rw [htot]
  refine add_nonneg ?_ (Finset.sum_nonneg fun k _ => ?_)
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw_nn _) (hD_nn m)
  · have hsub_nn : 0 ≤ w ⟨k.val, by omega⟩ - w ⟨k.val + 1, by omega⟩ := by
      have := hw_anti (show (⟨k.val, by omega⟩ : Fin m) ≤
        ⟨k.val + 1, by omega⟩ from Nat.le_succ k.val)
      linarith
    exact mul_nonneg hsub_nn (hD_nn (k.val + 1))

/-- **Golden–Thompson trace inequality** (capstone, `thm:q2-golden-thompson`):
for all Hermitian matrices `A, B : Matrix (Fin m) (Fin m) ℂ`, both traces are real,
and `Re Tr(e^{A + B}) ≤ Re Tr(e^A e^B)`. -/
theorem thm_golden_thompson {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (NormedSpace.exp (A + B))).im = 0 ∧
    (Matrix.trace (NormedSpace.exp A * NormedSpace.exp B)).im = 0 ∧
    (Matrix.trace (NormedSpace.exp (A + B))).re ≤
      (Matrix.trace (NormedSpace.exp A * NormedSpace.exp B)).re := by
  have hAB : (A + B).IsHermitian := hA.add hB
  have hA2 : (((1 / 2 : ℂ) • A)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]; simp
  set P := NormedSpace.exp (A + B)
  set Q := NormedSpace.exp ((1 / 2 : ℂ) • A) * NormedSpace.exp B *
    NormedSpace.exp ((1 / 2 : ℂ) • A)
  have hP : P.PosDef := posDef_exp_of_isHermitian hAB
  have hQ : Q.PosDef := by
    have heA : (NormedSpace.exp ((1 / 2 : ℂ) • A)).PosDef := posDef_exp_of_isHermitian hA2
    have heB : (NormedSpace.exp B).PosDef := posDef_exp_of_isHermitian hB
    have hinj : Function.Injective (NormedSpace.exp ((1 / 2 : ℂ) • A)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        (by
          refine isUnit_iff_exists_inv.mpr ⟨NormedSpace.exp ((-1 / 2 : ℂ) • A), ?_⟩
          rw [← Matrix.exp_add_of_commute _ _ (by
                exact (Commute.refl A).smul_left _ |>.smul_right _),
            ← add_smul, show (1 / 2 : ℂ) + (-1 / 2 : ℂ) = 0 by norm_num, zero_smul,
            NormedSpace.exp_zero])
    have hconj := heB.conjTranspose_mul_mul_same hinj
    rwa [heA.1.eq] at hconj
  have htr_cyc : Matrix.trace Q = Matrix.trace (NormedSpace.exp A * NormedSpace.exp B) := by
    dsimp only [Q]
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have hAA : NormedSpace.exp ((1 / 2 : ℂ) • A) * NormedSpace.exp ((1 / 2 : ℂ) • A) =
        NormedSpace.exp A := by
      rw [← Matrix.exp_add_of_commute ((1 / 2 : ℂ) • A) ((1 / 2 : ℂ) • A) (Commute.refl _),
        ← add_smul]
      norm_num
    rw [← Matrix.mul_assoc, hAA]
  have hP_im : (Matrix.trace P).im = 0 := by
    rw [hP.1.trace_eq_sum_eigenvalues]; simp
  have hQ_im : (Matrix.trace (NormedSpace.exp A * NormedSpace.exp B)).im = 0 := by
    rw [← htr_cyc, hQ.1.trace_eq_sum_eigenvalues]; simp
  refine ⟨hP_im, hQ_im, ?_⟩
  rw [← htr_cyc]
  -- Weyl multiplicative majorization for all `r ≤ m` via compound matrices & Lie–Trotter.
  have hpow_exp : ∀ (M : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (k : ℕ),
      (NormedSpace.exp (((2 ^ k : ℕ) : ℂ)⁻¹ • c • M)) ^ (2 ^ k) = NormedSpace.exp (c • M) := by
    intro M c k
    rw [← exp_nsmul_matrix]
    congr 1
    have hne : ((2 ^ k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero k (by norm_num)
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hprod_le : ∀ r : ℕ, r ≤ m →
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), eigFin hP.1 j ≤
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), eigFin hQ.1 j := by
    intro r hr
    rw [← opNorm_compound_eq_prod_eigenvalues hP.posSemidef hr,
      ← opNorm_compound_eq_prod_eigenvalues hQ.posSemidef hr]
    let seq : ℕ → Matrix (Fin m) (Fin m) ℂ := fun k =>
      (NormedSpace.exp (((2 * (k + 1 : ℕ) : ℂ)⁻¹) • A) *
       NormedSpace.exp (((k + 1 : ℕ) : ℂ)⁻¹ • B) *
       NormedSpace.exp (((2 * (k + 1 : ℕ) : ℂ)⁻¹) • A)) ^ (k + 1)
    have hsub : Tendsto (fun k : ℕ => seq (2 ^ k - 1)) atTop (𝓝 P) :=
      (matrix_lie_trotter_sym A B).comp
        (tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.sub_le_sub_right
          (Nat.pow_le_pow_right (by norm_num) h) 1) fun b => ⟨b, by
            have := Nat.lt_two_pow_self (n := b); omega⟩)
    have hnorm_lim : Tendsto (fun k : ℕ => ‖compound r (seq (2 ^ k - 1))‖)
        atTop (𝓝 ‖compound r P‖) :=
      (continuous_norm.comp (compound_continuous (m := m) r)).tendsto P |>.comp hsub
    refine le_of_tendsto hnorm_lim (Eventually.of_forall fun k => ?_)
    have h2k_eq : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel (Nat.one_le_two_pow)
    set Xk := NormedSpace.exp (((2 ^ k : ℕ) : ℂ)⁻¹ • ((1 / 2 : ℂ) • A))
    set Yk := NormedSpace.exp (((2 ^ k : ℕ) : ℂ)⁻¹ • B)
    have hXk_psd : Xk.PosSemidef := (posDef_exp_of_isHermitian (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hA.eq]
      simp)).posSemidef
    have hYk_psd : Yk.PosSemidef := (posDef_exp_of_isHermitian (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hB.eq]; simp)).posSemidef
    have hseq_eq : seq (2 ^ k - 1) = (Xk * Yk * Xk) ^ (2 ^ k) := by
      have hXeq : NormedSpace.exp (((2 * ((2 ^ k : ℕ) : ℂ))⁻¹) • A) = Xk := by
        dsimp only [Xk]
        congr 1
        rw [smul_smul]; congr 1; push_cast; ring
      dsimp only [seq]; rw [h2k_eq, hXeq]
    rw [hseq_eq, compound_pow,
      show compound r (Xk * Yk * Xk) = compound r Xk * compound r Yk * compound r Xk by
        rw [compound_mul, compound_mul]]
    calc ‖(compound r Xk * compound r Yk * compound r Xk) ^ (2 ^ k)‖
        ≤ ‖compound r Xk * compound r Yk * compound r Xk‖ ^ (2 ^ k) :=
          norm_pow_le' _ (Nat.pos_of_ne_zero (pow_ne_zero k (by norm_num)))
      _ ≤ ‖(compound r Xk) ^ (2 ^ k) * (compound r Yk) ^ (2 ^ k) *
            (compound r Xk) ^ (2 ^ k)‖ :=
          opNorm_pow_two_le (compound_posSemidef hXk_psd) (compound_posSemidef hYk_psd) k
      _ = ‖compound r Q‖ := by
          have hYpow : Yk ^ (2 ^ k) = NormedSpace.exp B := by
            have := hpow_exp B 1 k
            simpa only [one_smul] using this
          rw [← compound_pow, ← compound_pow, hpow_exp A (1 / 2) k, hYpow,
            ← compound_mul, ← compound_mul]
  -- Convert multiplicative majorization to additive log-majorization and apply Abel summation.
  have hP_pos : ∀ j : Fin m, 0 < eigFin hP.1 j := fun j => by
    rw [← eigFin_eq_eigenvalues_perm]; exact hP.eigenvalues_pos _
  have hQ_pos : ∀ j : Fin m, 0 < eigFin hQ.1 j := fun j => by
    rw [← eigFin_eq_eigenvalues_perm]; exact hQ.eigenvalues_pos _
  let x : Fin m → ℝ := fun j => Real.log (eigFin hP.1 j)
  let y : Fin m → ℝ := fun j => Real.log (eigFin hQ.1 j)
  have hx_anti : Antitone x := fun _ _ hij =>
    Real.log_le_log (hP_pos _) (eigFin_antitone hP.1 hij)
  have hpref : ∀ r : ℕ,
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), x j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), y j := by
    intro r
    have hrm : min r m ≤ m := Nat.min_le_right r m
    have hfilt : Finset.univ.filter (fun j : Fin m => j.val < r) =
        Finset.univ.filter (fun j : Fin m => j.val < min r m) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff, j.isLt, and_true]
    rw [hfilt]
    dsimp only [x, y]
    rw [← Real.log_prod (fun j _ => (hP_pos j).ne'),
      ← Real.log_prod (fun j _ => (hQ_pos j).ne')]
    exact Real.log_le_log
      (Finset.prod_pos fun j _ => hP_pos j) (hprod_le (min r m) hrm)
  have hsum_le := weyl_log_majorization_sum_le hx_anti hpref
  have htr_re : ∀ {S : Matrix (Fin m) (Fin m) ℂ} (hS : S.IsHermitian),
      (Matrix.trace S).re = ∑ j : Fin m, eigFin hS j := fun hS => by
    rw [hS.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum]
    exact (Fintype.sum_equiv (eigPerm m)
      (fun j => eigFin hS j) (fun j => hS.eigenvalues j)
      (fun j => (eigFin_eq_eigenvalues_perm hS j).symm)).symm
  rw [htr_re hP.1, htr_re hQ.1]
  simpa [x, y, Real.exp_log (hP_pos _), Real.exp_log (hQ_pos _)] using hsum_le

end GoldenThompson

end BotgeQuantum2Lean.Dynamics
