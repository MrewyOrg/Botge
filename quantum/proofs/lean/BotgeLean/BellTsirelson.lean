/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Sampling
public import BotgeLean.WeylHeisenberg
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Bell–CHSH nonlocality, finite-dimensional Tsirelson SOS, and dephased separation

Proves over arbitrary finite-dimensional complex matrix algebras `Matrix ι ι ℂ`:

1. Classical local-hidden-variable bound `|𝔼[a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁]| ≤ 2`
   (`chsh_classical_lhv_le_two`).
2. Denominator-free 2-term linear SOS identity
   `8 I ∓ 2 √2 ℬ = (Q₀∓)ᴴ Q₀∓ + (Q₁∓)ᴴ Q₁∓` (`chsh_sos_identity_denom_free`)
   and the finite-dimensional Tsirelson bound `|⟨ψ | ℬ | ψ⟩| ≤ 2 √2`
   (`tsirelson_bound_finite_dim`).
3. Landau's commutator square identity `ℬ² = 4 I - [A₀, A₁][B₀, B₁]` and integer SOS
   `8 I - ℬ² = U₁ᴴ U₁ + U₂ᴴ U₂` (`landau_identity_and_int_sos`), proving that local
   commutativity forces `|⟨ψ | ℬ | ψ⟩| ≤ 2` (`chsh_commuting_le_two`).
4. Exact saturation `⟨Ψ_s | ℬ(s) | Ψ_s⟩ = 2 √2` (`spectralBell_saturates_tsirelson`) and
   exact no-signaling (`spectralBell_chsh_no_signaling`) on Part I's `preparedState`.
5. Separable `Z`-dephased CHSH bound `|Tr(ρ_diag ℬ)| ≤ 2` (`dephased_chsh_le_two`), formally
   separating `|Ψ_s⟩` from its classically correlated computational-basis twin.
-/

namespace BotgeLean

open scoped Matrix ComplexOrder

@[expose] public section

/-! ### Classical local-hidden-variable bound -/

/-- Pointwise CHSH bound `|a₀ (b₀ + b₁) + a₁ (b₀ - b₁)| ≤ 2` for `aᵢ, bⱼ ∈ [-1, 1]`. -/
private lemma chsh_pointwise_le_two {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    |a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁| ≤ 2 := by
  have h1 : a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁ = a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁) := by ring
  rw [h1]
  have hsum : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
    rw [abs_le] at hb₀ hb₁
    rcases le_total 0 (b₀ + b₁) with hp | hp <;>
      rcases le_total 0 (b₀ - b₁) with hm | hm <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hp, hm] <;> linarith
  calc
    |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| ≤ |a₀ * (b₀ + b₁)| + |a₁ * (b₀ - b₁)| := abs_add_le _ _
    _ = |a₀| * |b₀ + b₁| + |a₁| * |b₀ - b₁| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |b₀ + b₁| + 1 * |b₀ - b₁| :=
      add_le_add (mul_le_mul_of_nonneg_right ha₀ (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _))
    _ = |b₀ + b₁| + |b₀ - b₁| := by ring
    _ ≤ 2 := hsum

/-- Classical local-hidden-variable Bell–CHSH bound over any finite probability space. -/
theorem chsh_classical_lhv_le_two {Λ : Type*} [Fintype Λ] (μ : Λ → ℝ)
    (hμ0 : ∀ l, 0 ≤ μ l) (hμ1 : ∑ l, μ l = 1)
    (a₀ a₁ b₀ b₁ : Λ → ℝ)
    (ha₀ : ∀ l, |a₀ l| ≤ 1) (ha₁ : ∀ l, |a₁ l| ≤ 1)
    (hb₀ : ∀ l, |b₀ l| ≤ 1) (hb₁ : ∀ l, |b₁ l| ≤ 1) :
    |∑ l, μ l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)| ≤ 2 := by
  calc
    |∑ l, μ l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)| ≤
        ∑ l, |μ l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l, μ l * |a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l| :=
      Finset.sum_congr rfl fun l _ => by rw [abs_mul, abs_of_nonneg (hμ0 l)]
    _ ≤ ∑ l, μ l * 2 :=
      Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (chsh_pointwise_le_two (ha₀ l) (ha₁ l) (hb₀ l) (hb₁ l)) (hμ0 l)
    _ = (∑ l, μ l) * 2 := (Finset.sum_mul _ _ _).symm
    _ = 2 := by rw [hμ1, one_mul]

/-! ### Finite-dimensional CHSH operator, SOS identity, and Tsirelson bound -/

/-- Bell–CHSH operator `ℬ = A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁`. -/
def chshOp {ι : Type*} [Fintype ι]
    (A₀ A₁ B₀ B₁ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁

/-- `chshOp` is Hermitian whenever local Hermitian observables commute across parties. -/
theorem chshOp_isHermitian {ι : Type*} [Fintype ι]
    {A₀ A₁ B₀ B₁ : Matrix ι ι ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (h00 : A₀ * B₀ = B₀ * A₀) (h01 : A₀ * B₁ = B₁ * A₀)
    (h10 : A₁ * B₀ = B₀ * A₁) (h11 : A₁ * B₁ = B₁ * A₁) :
    (chshOp A₀ A₁ B₀ B₁).IsHermitian := by
  rw [Matrix.IsHermitian]
  unfold chshOp
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    hA₀.eq, hA₁.eq, hB₀.eq, hB₁.eq, h00, h01, h10, h11]

/-- Real-valued expectation `Re⟨v | M | v⟩` of a matrix in a vector `v`. -/
def expectHermInv {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (M *ᵥ v)).re

/-- Expectation of any Hermitian matrix has zero imaginary part. -/
theorem hermitian_expect_im_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
  have hst : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, star_star, Pi.star_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (M j i) = M i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq i) j
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hst)

/-- Nonnegativity of `Re⟨v | Qᴴ Q | v⟩`. -/
private lemma re_dotProduct_conjTranspose_mul_self_nonneg {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ ((Qᴴ * Q) *ᵥ v)).re := by
  have hrew : star v ⬝ᵥ ((Qᴴ * Q) *ᵥ v) = star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [hrew, dotProduct, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h := Complex.mul_conj ((Q *ᵥ v) i)
  have h' : star ((Q *ᵥ v) i) * (Q *ᵥ v) i = ((Complex.normSq ((Q *ᵥ v) i) : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, h]
  rw [Pi.star_apply, h', Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- Denominator-free 2-term linear SOS identities for the CHSH operator:
`8 I ∓ 2 √2 ℬ = (Q₀∓)ᴴ Q₀∓ + (Q₁∓)ᴴ Q₁∓`. -/
theorem chsh_sos_identity_denom_free {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₀ A₁ B₀ B₁ : Matrix ι ι ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1)
    (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1)
    (h00 : A₀ * B₀ = B₀ * A₀) (h01 : A₀ * B₁ = B₁ * A₀)
    (h10 : A₁ * B₀ = B₀ * A₁) (h11 : A₁ * B₁ = B₁ * A₁) :
    let r : ℂ := (Real.sqrt 2 : ℂ)
    let B := chshOp A₀ A₁ B₀ B₁
    let Q₀m := A₀ + A₁ - r • B₀
    let Q₁m := A₀ - A₁ - r • B₁
    let Q₀p := A₀ + A₁ + r • B₀
    let Q₁p := A₀ - A₁ + r • B₁
    (8 : ℂ) • 1 - (2 * r) • B = Q₀mᴴ * Q₀m + Q₁mᴴ * Q₁m ∧
    (8 : ℂ) • 1 + (2 * r) • B = Q₀pᴴ * Q₀p + Q₁pᴴ * Q₁p := by
  intro r B Q₀m Q₁m Q₀p Q₁p
  have hr_star : star r = r := by simp [r, Complex.conj_ofReal]
  have hr_sq : r * r = (2 : ℂ) := by
    unfold r
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hQ₀mH : Q₀mᴴ = Q₀m := by
    simp only [Q₀m, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hA₀.eq, hA₁.eq, hB₀.eq, hr_star]
  have hQ₁mH : Q₁mᴴ = Q₁m := by
    simp only [Q₁m, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      hA₀.eq, hA₁.eq, hB₁.eq, hr_star]
  have hQ₀pH : Q₀pᴴ = Q₀p := by
    simp only [Q₀p, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hA₀.eq, hA₁.eq, hB₀.eq, hr_star]
  have hQ₁pH : Q₁pᴴ = Q₁p := by
    simp only [Q₁p, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      hA₀.eq, hA₁.eq, hB₁.eq, hr_star]
  have hB0s : B₀ * A₀ = A₀ * B₀ := h00.symm
  have hB01s : B₀ * A₁ = A₁ * B₀ := h10.symm
  have hB10s : B₁ * A₀ = A₀ * B₁ := h01.symm
  have hB11s : B₁ * A₁ = A₁ * B₁ := h11.symm
  constructor
  · rw [hQ₀mH, hQ₁mH]
    simp only [Q₀m, Q₁m, B, chshOp, sub_mul, mul_sub, add_mul, mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr_sq,
      hA₀sq, hA₁sq, hB₀sq, hB₁sq, hB0s, hB01s, hB10s, hB11s]
    module
  · rw [hQ₀pH, hQ₁pH]
    simp only [Q₀p, Q₁p, B, chshOp, sub_mul, mul_sub, add_mul, mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr_sq,
      hA₀sq, hA₁sq, hB₀sq, hB₁sq, hB0s, hB01s, hB10s, hB11s]
    module

/-- Finite-dimensional algebraic Tsirelson bound: `2 √2 I ∓ ℬ ⪰ 0` and
`|⟨ψ | ℬ | ψ⟩| ≤ 2 √2` for every unit vector `ψ`. -/
theorem tsirelson_bound_finite_dim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₀ A₁ B₀ B₁ : Matrix ι ι ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1)
    (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1)
    (h00 : A₀ * B₀ = B₀ * A₀) (h01 : A₀ * B₁ = B₁ * A₀)
    (h10 : A₁ * B₀ = B₀ * A₁) (h11 : A₁ * B₁ = B₁ * A₁) :
    let B := chshOp A₀ A₁ B₀ B₁
    (((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - B).PosSemidef ∧
    (((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + B).PosSemidef ∧
    (∀ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 →
      |(star ψ ⬝ᵥ (B *ᵥ ψ)).re| ≤ 2 * Real.sqrt 2 ∧ (star ψ ⬝ᵥ (B *ᵥ ψ)).im = 0) := by
  intro B
  have hsos := chsh_sos_identity_denom_free hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq
    h00 h01 h10 h11
  set r : ℂ := (Real.sqrt 2 : ℂ)
  set Q₀m := A₀ + A₁ - r • B₀
  set Q₁m := A₀ - A₁ - r • B₁
  set Q₀p := A₀ + A₁ + r • B₀
  set Q₁p := A₀ - A₁ + r • B₁
  have h2r_pos : 0 < (2 * Real.sqrt 2 : ℝ) := by positivity
  have hinv_pos : 0 ≤ ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) := inv_nonneg.mpr h2r_pos.le
  have h2r_eq : 2 * r = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
    dsimp [r]; push_cast; rfl
  have h2r_ne : (2 * r) ≠ 0 := by
    rw [h2r_eq]
    exact_mod_cast h2r_pos.ne'
  have h8 : (8 : ℂ) / (2 * r) = (2 * r) := by
    have hr_sq : r * r = 2 := by
      unfold r
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [div_eq_iff h2r_ne]
    calc
      (8 : ℂ) = 4 * (r * r) := by rw [hr_sq]; norm_num
      _ = 2 * r * (2 * r) := by ring
  have hsub_eq : (((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - B) =
      ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) • (Q₀mᴴ * Q₀m + Q₁mᴴ * Q₁m) := by
    have hsm : ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) • ((8 : ℂ) • (1 : Matrix ι ι ℂ) - (2 * r) • B) =
        ((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 - B := by
      rw [← Complex.coe_smul, smul_sub, smul_smul, smul_smul]
      have h1 : (((2 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * 8 = 2 * r := by
        rw [Complex.ofReal_inv, ← div_eq_inv_mul, ← h2r_eq]
        exact h8
      have h2 : (((2 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (2 * r) = 1 := by
        rw [h2r_eq, Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast h2r_pos.ne')]
      rw [h1, h2, one_smul, h2r_eq]
    rw [← hsos.1, hsm]
  have hadd_eq : (((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + B) =
      ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) • (Q₀pᴴ * Q₀p + Q₁pᴴ * Q₁p) := by
    have hsm : ((2 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) • ((8 : ℂ) • (1 : Matrix ι ι ℂ) + (2 * r) • B) =
        ((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 + B := by
      rw [← Complex.coe_smul, smul_add, smul_smul, smul_smul]
      have h1 : (((2 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * 8 = 2 * r := by
        rw [Complex.ofReal_inv, ← div_eq_inv_mul, ← h2r_eq]
        exact h8
      have h2 : (((2 * Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (2 * r) = 1 := by
        rw [h2r_eq, Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast h2r_pos.ne')]
      rw [h1, h2, one_smul, h2r_eq]
    rw [← hsos.2, hsm]
  have hpsd_m : (((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - B).PosSemidef := by
    rw [hsub_eq]
    exact ((Matrix.posSemidef_conjTranspose_mul_self Q₀m).add
      (Matrix.posSemidef_conjTranspose_mul_self Q₁m)).smul hinv_pos
  have hpsd_p : (((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + B).PosSemidef := by
    rw [hadd_eq]
    exact ((Matrix.posSemidef_conjTranspose_mul_self Q₀p).add
      (Matrix.posSemidef_conjTranspose_mul_self Q₁p)).smul hinv_pos
  have hBh := chshOp_isHermitian hA₀ hA₁ hB₀ hB₁ h00 h01 h10 h11
  refine ⟨hpsd_m, hpsd_p, fun ψ hψ => ?_⟩
  have hlo : 0 ≤ (star ψ ⬝ᵥ ((((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 - B) *ᵥ ψ)).re := by
    rw [hsub_eq, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    exact mul_nonneg hinv_pos (add_nonneg
      (re_dotProduct_conjTranspose_mul_self_nonneg Q₀m ψ)
      (re_dotProduct_conjTranspose_mul_self_nonneg Q₁m ψ))
  have hhi : 0 ≤ (star ψ ⬝ᵥ ((((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 + B) *ᵥ ψ)).re := by
    rw [hadd_eq, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    exact mul_nonneg hinv_pos (add_nonneg
      (re_dotProduct_conjTranspose_mul_self_nonneg Q₀p ψ)
      (re_dotProduct_conjTranspose_mul_self_nonneg Q₁p ψ))
  have hsimp_m : (star ψ ⬝ᵥ ((((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 - B) *ᵥ ψ)).re =
      2 * Real.sqrt 2 - (star ψ ⬝ᵥ (B *ᵥ ψ)).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, hψ, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hsimp_p : (star ψ ⬝ᵥ ((((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 + B) *ᵥ ψ)).re =
      2 * Real.sqrt 2 + (star ψ ⬝ᵥ (B *ᵥ ψ)).re := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, hψ, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [hsimp_m] at hlo
  rw [hsimp_p] at hhi
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hermitian_expect_im_zero hBh ψ⟩

/-! ### Landau commutator square identity and integer SOS -/

/-- Landau's commutator square identity `ℬ² = 4 I - [A₀, A₁][B₀, B₁]` and integer SOS
`8 I - ℬ² = U₁ᴴ U₁ + U₂ᴴ U₂` with `U₁ = A₀ A₁ + B₁ B₀`, `U₂ = A₀ A₁ - B₀ B₁`. -/
theorem landau_identity_and_int_sos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₀ A₁ B₀ B₁ : Matrix ι ι ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1)
    (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1)
    (h00 : A₀ * B₀ = B₀ * A₀) (h01 : A₀ * B₁ = B₁ * A₀)
    (h10 : A₁ * B₀ = B₀ * A₁) (h11 : A₁ * B₁ = B₁ * A₁) :
    let B := chshOp A₀ A₁ B₀ B₁
    let U₁ := A₀ * A₁ + B₁ * B₀
    let U₂ := A₀ * A₁ - B₀ * B₁
    B * B = (4 : ℂ) • 1 - (A₀ * A₁ - A₁ * A₀) * (B₀ * B₁ - B₁ * B₀) ∧
    (8 : ℂ) • 1 - B * B = U₁ᴴ * U₁ + U₂ᴴ * U₂ ∧
    ((8 : ℂ) • 1 - B * B).PosSemidef := by
  intro B U₁ U₂
  have hlandau : B * B = (4 : ℂ) • 1 - (A₀ * A₁ - A₁ * A₀) * (B₀ * B₁ - B₁ * B₀) := by
    have hswap : ∀ (X Y : Matrix ι ι ℂ) (Z W : Matrix ι ι ℂ),
        Y * Z = Z * Y → (X * Y) * (Z * W) = (X * Z) * (Y * W) := fun X Y Z W h => by
      calc (X * Y) * (Z * W) = X * (Y * Z) * W := by simp only [Matrix.mul_assoc]
        _ = X * (Z * Y) * W := by rw [h]
        _ = (X * Z) * (Y * W) := by simp only [Matrix.mul_assoc]
    simp only [B, chshOp, sub_mul, mul_sub, add_mul, mul_add]
    rw [hswap A₀ B₀ A₀ B₀ h00.symm, hswap A₀ B₀ A₀ B₁ h00.symm,
      hswap A₀ B₀ A₁ B₀ h10.symm, hswap A₀ B₀ A₁ B₁ h10.symm,
      hswap A₀ B₁ A₀ B₀ h01.symm, hswap A₀ B₁ A₀ B₁ h01.symm,
      hswap A₀ B₁ A₁ B₀ h11.symm, hswap A₀ B₁ A₁ B₁ h11.symm,
      hswap A₁ B₀ A₀ B₀ h00.symm, hswap A₁ B₀ A₀ B₁ h00.symm,
      hswap A₁ B₀ A₁ B₀ h10.symm, hswap A₁ B₀ A₁ B₁ h10.symm,
      hswap A₁ B₁ A₀ B₀ h01.symm, hswap A₁ B₁ A₀ B₁ h01.symm,
      hswap A₁ B₁ A₁ B₀ h11.symm, hswap A₁ B₁ A₁ B₁ h11.symm]
    simp only [hA₀sq, hA₁sq, hB₀sq, hB₁sq, Matrix.one_mul, Matrix.mul_one]
    module
  have hsos : (8 : ℂ) • 1 - B * B = U₁ᴴ * U₁ + U₂ᴴ * U₂ := by
    rw [hlandau]
    have hU₁H : U₁ᴴ = A₁ * A₀ + B₀ * B₁ := by
      simp only [U₁, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hA₀.eq, hA₁.eq,
        hB₀.eq, hB₁.eq]
    have hU₂H : U₂ᴴ = A₁ * A₀ - B₁ * B₀ := by
      simp only [U₂, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA₀.eq, hA₁.eq,
        hB₀.eq, hB₁.eq]
    rw [hU₁H, hU₂H]
    have hAinv1 : A₁ * (A₀ * (A₀ * A₁)) = 1 := by
      rw [← Matrix.mul_assoc A₀ A₀ A₁, hA₀sq, Matrix.one_mul, hA₁sq]
    have hBinv1 : B₀ * (B₁ * (B₁ * B₀)) = 1 := by
      rw [← Matrix.mul_assoc B₁ B₁ B₀, hB₁sq, Matrix.one_mul, hB₀sq]
    have hBinv2 : B₁ * (B₀ * (B₀ * B₁)) = 1 := by
      rw [← Matrix.mul_assoc B₀ B₀ B₁, hB₀sq, Matrix.one_mul, hB₁sq]
    have hcomm_A10_B01 : (A₁ * A₀) * (B₀ * B₁) = (B₀ * B₁) * (A₁ * A₀) := by
      calc (A₁ * A₀) * (B₀ * B₁) = A₁ * (A₀ * B₀) * B₁ := by simp only [Matrix.mul_assoc]
        _ = A₁ * (B₀ * A₀) * B₁ := by rw [h00]
        _ = (A₁ * B₀) * (A₀ * B₁) := by simp only [Matrix.mul_assoc]
        _ = (B₀ * A₁) * (B₁ * A₀) := by rw [h10, h01]
        _ = B₀ * (A₁ * B₁) * A₀ := by simp only [Matrix.mul_assoc]
        _ = B₀ * (B₁ * A₁) * A₀ := by rw [h11]
        _ = (B₀ * B₁) * (A₁ * A₀) := by simp only [Matrix.mul_assoc]
    have hcomm_A10_B10 : (A₁ * A₀) * (B₁ * B₀) = (B₁ * B₀) * (A₁ * A₀) := by
      calc (A₁ * A₀) * (B₁ * B₀) = A₁ * (A₀ * B₁) * B₀ := by simp only [Matrix.mul_assoc]
        _ = A₁ * (B₁ * A₀) * B₀ := by rw [h01]
        _ = (A₁ * B₁) * (A₀ * B₀) := by simp only [Matrix.mul_assoc]
        _ = (B₁ * A₁) * (B₀ * A₀) := by rw [h11, h00]
        _ = B₁ * (A₁ * B₀) * A₀ := by simp only [Matrix.mul_assoc]
        _ = B₁ * (B₀ * A₁) * A₀ := by rw [h10]
        _ = (B₁ * B₀) * (A₁ * A₀) := by simp only [Matrix.mul_assoc]
    have hcomm_A01_B01 : (A₀ * A₁) * (B₀ * B₁) = (B₀ * B₁) * (A₀ * A₁) := by
      calc (A₀ * A₁) * (B₀ * B₁) = A₀ * (A₁ * B₀) * B₁ := by simp only [Matrix.mul_assoc]
        _ = A₀ * (B₀ * A₁) * B₁ := by rw [h10]
        _ = (A₀ * B₀) * (A₁ * B₁) := by simp only [Matrix.mul_assoc]
        _ = (B₀ * A₀) * (B₁ * A₁) := by rw [h00, h11]
        _ = B₀ * (A₀ * B₁) * A₁ := by simp only [Matrix.mul_assoc]
        _ = B₀ * (B₁ * A₀) * A₁ := by rw [h01]
        _ = (B₀ * B₁) * (A₀ * A₁) := by simp only [Matrix.mul_assoc]
    have hcomm_A01_B10 : (A₀ * A₁) * (B₁ * B₀) = (B₁ * B₀) * (A₀ * A₁) := by
      calc (A₀ * A₁) * (B₁ * B₀) = A₀ * (A₁ * B₁) * B₀ := by simp only [Matrix.mul_assoc]
        _ = A₀ * (B₁ * A₁) * B₀ := by rw [h11]
        _ = (A₀ * B₁) * (A₁ * B₀) := by simp only [Matrix.mul_assoc]
        _ = (B₁ * A₀) * (B₀ * A₁) := by rw [h01, h10]
        _ = B₁ * (A₀ * B₀) * A₁ := by simp only [Matrix.mul_assoc]
        _ = B₁ * (B₀ * A₀) * A₁ := by rw [h00]
        _ = (B₁ * B₀) * (A₀ * A₁) := by simp only [Matrix.mul_assoc]
    simp only [U₁, U₂, sub_mul, mul_sub, add_mul, mul_add]
    rw [show (A₁ * A₀) * (A₀ * A₁) = 1 by rw [Matrix.mul_assoc, hAinv1],
      show (B₀ * B₁) * (B₁ * B₀) = 1 by rw [Matrix.mul_assoc, hBinv1],
      show (B₁ * B₀) * (B₀ * B₁) = 1 by rw [Matrix.mul_assoc, hBinv2],
      hcomm_A10_B01, hcomm_A10_B10, hcomm_A01_B01, hcomm_A01_B10]
    module
  have hpsd : ((8 : ℂ) • 1 - B * B).PosSemidef := by
    rw [hsos]
    exact (Matrix.posSemidef_conjTranspose_mul_self U₁).add
      (Matrix.posSemidef_conjTranspose_mul_self U₂)
  exact ⟨hlandau, hsos, hpsd⟩

/-- If `M` is a Hermitian involution (`M² = 1`), then `|Re⟨v | M | v⟩| ≤ 1` for every unit `v`. -/
theorem expectHermInv_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hMsq : M * M = 1)
    {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) :
    |expectHermInv M v| ≤ 1 := by
  have hm : (1 : Matrix ι ι ℂ) - M = (2 : ℂ)⁻¹ • ((1 - M)ᴴ * (1 - M)) := by
    have hH : (1 - M)ᴴ = 1 - M := by simp [hM.eq]
    rw [hH]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hMsq]
    module
  have hp : (1 : Matrix ι ι ℂ) + M = (2 : ℂ)⁻¹ • ((1 + M)ᴴ * (1 + M)) := by
    have hH : (1 + M)ᴴ = 1 + M := by simp [hM.eq]
    rw [hH]
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hMsq]
    module
  have hlo : 0 ≤ (star v ⬝ᵥ (((1 : Matrix ι ι ℂ) - M) *ᵥ v)).re := by
    rw [hm, Matrix.smul_mulVec, dotProduct_smul,
      show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_nonneg (by norm_num) (re_dotProduct_conjTranspose_mul_self_nonneg (1 - M) v)
  have hhi : 0 ≤ (star v ⬝ᵥ (((1 : Matrix ι ι ℂ) + M) *ᵥ v)).re := by
    rw [hp, Matrix.smul_mulVec, dotProduct_smul,
      show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_nonneg (by norm_num) (re_dotProduct_conjTranspose_mul_self_nonneg (1 + M) v)
  have hs1 : (star v ⬝ᵥ (((1 : Matrix ι ι ℂ) - M) *ᵥ v)).re = 1 - expectHermInv M v := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.one_mulVec, hv, Complex.one_re]
    rfl
  have hs2 : (star v ⬝ᵥ (((1 : Matrix ι ι ℂ) + M) *ᵥ v)).re = 1 + expectHermInv M v := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.one_mulVec, hv, Complex.one_re]
    rfl
  rw [hs1] at hlo
  rw [hs2] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Local commutativity forces the classical CHSH bound: if `[A₀, A₁] = 0` or `[B₀, B₁] = 0`,
then `|⟨ψ | ℬ | ψ⟩| ≤ 2` for every unit vector `ψ`. -/
theorem chsh_commuting_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₀ A₁ B₀ B₁ : Matrix ι ι ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1)
    (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1)
    (h00 : A₀ * B₀ = B₀ * A₀) (h01 : A₀ * B₁ = B₁ * A₀)
    (h10 : A₁ * B₀ = B₀ * A₁) (h11 : A₁ * B₁ = B₁ * A₁)
    (hcomm : A₀ * A₁ = A₁ * A₀ ∨ B₀ * B₁ = B₁ * B₀)
    {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    |(star ψ ⬝ᵥ (chshOp A₀ A₁ B₀ B₁ *ᵥ ψ)).re| ≤ 2 := by
  set B := chshOp A₀ A₁ B₀ B₁
  have hBh := chshOp_isHermitian hA₀ hA₁ hB₀ hB₁ h00 h01 h10 h11
  have hBsq4 : B * B = (4 : ℂ) • 1 := by
    have hL := (landau_identity_and_int_sos hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq
      h00 h01 h10 h11).1
    rcases hcomm with hA | hB
    · simp [B, hL, hA]
    · simp [B, hL, hB]
  let M : Matrix ι ι ℂ := (2 : ℂ)⁻¹ • B
  have hMh : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [M, Matrix.conjTranspose_smul]
    rw [hBh.eq]
    congr 1; norm_num
  have hMsq : M * M = 1 := by
    simp only [M, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hBsq4]
    norm_num
  have hbound := expectHermInv_abs_le_one hMh hMsq hψ
  have hexp : expectHermInv M ψ = (star ψ ⬝ᵥ (B *ᵥ ψ)).re / 2 := by
    unfold expectHermInv M
    rw [Matrix.smul_mulVec, dotProduct_smul,
      show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      smul_eq_mul, Complex.re_ofReal_mul]
    ring
  rw [hexp, abs_div, show |(2 : ℝ)| = 2 by norm_num] at hbound
  linarith

/-! ### Exact saturation, no-signaling, and Z-dephased separation on `|Ψ_s⟩` -/

/-- LSB Pauli-`Z` observable on `Fin (2 ^ n)`. -/
def lsbZ (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun k => if k.1 % 2 = 0 then (1 : ℂ) else -1

/-- Parity flip on `Fin (2 ^ n)` (`0 ↔ 1, 2 ↔ 3, …`) for `1 ≤ n`. -/
def lsbFlip {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨if x.1 % 2 = 0 then x.1 + 1 else x.1 - 1, by
    have heven : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    have hx := x.isLt
    split_ifs <;> omega⟩

/-- LSB Pauli-`X` observable on `Fin (2 ^ n)` for `1 ≤ n`. -/
def lsbX (n : ℕ) (hn : 1 ≤ n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun y x => if y = lsbFlip hn x then 1 else 0

private lemma lsbFlip_involutive {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 ^ n)) :
    lsbFlip hn (lsbFlip hn x) = x := by
  ext
  unfold lsbFlip
  dsimp only
  split_ifs <;> omega

private lemma lsbZ_hermitian (n : ℕ) : (lsbZ n).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext y x
  unfold lsbZ
  by_cases h : y = x
  · subst h
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

private lemma lsbZ_sq (n : ℕ) : lsbZ n * lsbZ n = 1 := by
  ext y x
  unfold lsbZ
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : y = x
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

private lemma lsbX_hermitian {n : ℕ} (hn : 1 ≤ n) : (lsbX n hn).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext y x
  simp only [Matrix.conjTranspose_apply, lsbX]
  have hiff : x = lsbFlip hn y ↔ y = lsbFlip hn x := by
    constructor <;> intro h
    · rw [h, lsbFlip_involutive]
    · rw [h, lsbFlip_involutive]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

private lemma lsbX_sq {n : ℕ} (hn : 1 ≤ n) : lsbX n hn * lsbX n hn = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (lsbFlip hn y)]
  · have h1 : y = lsbFlip hn (lsbFlip hn y) := (lsbFlip_involutive hn y).symm
    have h2 : lsbFlip hn y = lsbFlip hn x ↔ y = x :=
      ⟨fun h => by rw [← lsbFlip_involutive hn y, h, lsbFlip_involutive], fun h => by rw [h]⟩
    simp only [lsbX, ← h1, ↓reduceIte, one_mul, h2]
  · intro k _ hk
    have hne : y ≠ lsbFlip hn k := fun h => hk (by rw [h, lsbFlip_involutive])
    simp [lsbX, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma lsbZ_anticomm_lsbX {n : ℕ} (hn : 1 ≤ n) :
    lsbZ n * lsbX n hn = -(lsbX n hn * lsbZ n) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
  · simp only [lsbZ, Matrix.diagonal_apply_eq, lsbX]
    by_cases hy : y = lsbFlip hn x
    · subst hy
      have hpar : (lsbFlip hn x).1 % 2 = 0 ↔ ¬ x.1 % 2 = 0 := by
        unfold lsbFlip; dsimp only; split_ifs <;> omega
      split_ifs with h1 h2 <;> simp_all
    · simp [hy]
  · intro k _ hk; simp [lsbZ, Matrix.diagonal_apply_ne _ hk]
  · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro k _ hk; simp [lsbZ, Matrix.diagonal_apply_ne _ hk.symm]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Bob's first `U_s`-conjugated CHSH observable `U_s ((Z + X)/√2) U_sᴴ`. -/
noncomputable def bobB₀ (n : ℕ) (hn : 1 ≤ n) (s : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  translationMatrix n s * (((Real.sqrt 2 : ℂ)⁻¹) • (lsbZ n + lsbX n hn)) *
    (translationMatrix n s)ᴴ

/-- Bob's second `U_s`-conjugated CHSH observable `U_s ((Z - X)/√2) U_sᴴ`. -/
noncomputable def bobB₁ (n : ℕ) (hn : 1 ≤ n) (s : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  translationMatrix n s * (((Real.sqrt 2 : ℂ)⁻¹) • (lsbZ n - lsbX n hn)) *
    (translationMatrix n s)ᴴ

/-- Lift an operator on the high wide register to `(low, high, narrow)` as `I ⊗ M ⊗ I`. -/
def aliceOp (nmax nmin : ℕ) (M : Matrix (Fin (2 ^ nmin)) (Fin (2 ^ nmin)) ℂ) :
    Matrix ((Fin (2 ^ (nmax - nmin)) × Fin (2 ^ nmin)) × Fin (2 ^ nmin))
      ((Fin (2 ^ (nmax - nmin)) × Fin (2 ^ nmin)) × Fin (2 ^ nmin)) ℂ :=
  fun p q => if p.1.1 = q.1.1 ∧ p.2 = q.2 then M p.1.2 q.1.2 else 0

/-- Lift an operator on the narrow register to `(low, high, narrow)` as `I ⊗ I ⊗ M`. -/
def bobOp (nmax nmin : ℕ) (M : Matrix (Fin (2 ^ nmin)) (Fin (2 ^ nmin)) ℂ) :
    Matrix ((Fin (2 ^ (nmax - nmin)) × Fin (2 ^ nmin)) × Fin (2 ^ nmin))
      ((Fin (2 ^ (nmax - nmin)) × Fin (2 ^ nmin)) × Fin (2 ^ nmin)) ℂ :=
  fun p q => if p.1 = q.1 then M p.2 q.2 else 0

/-- Flattened statevector of `preparedState nmax nmin s`. -/
noncomputable def preparedVec (nmax nmin : ℕ) (s : ℝ) :
    ((Fin (2 ^ (nmax - nmin)) × Fin (2 ^ nmin)) × Fin (2 ^ nmin)) → ℂ :=
  fun p => preparedState nmax nmin s p.1.1 p.1.2 p.2

/-- Expectation of `aliceOp M * bobOp N` in `|Ψ_s⟩` equals `N⁻¹ Tr(Mᵀ U_sᴴ N U_s)`. -/
private lemma preparedVec_expect_alice_bob (nmax nmin : ℕ) (s : ℝ)
    (M N : Matrix (Fin (2 ^ nmin)) (Fin (2 ^ nmin)) ℂ) :
    star (preparedVec nmax nmin s) ⬝ᵥ ((aliceOp nmax nmin M * bobOp nmax nmin N) *ᵥ
        preparedVec nmax nmin s) =
      ((2 ^ nmin : ℕ) : ℂ)⁻¹ *
        Matrix.trace (Mᵀ * ((translationMatrix nmin s)ᴴ * N * translationMatrix nmin s)) := by
  have hS0 : ((2 ^ (nmax - nmin) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.two_pow_pos (nmax - nmin)).ne'
  have h1 : ∀ p, ((aliceOp nmax nmin M * bobOp nmax nmin N) *ᵥ preparedVec nmax nmin s) p =
      ∑ k' : Fin (2 ^ nmin), ∑ y' : Fin (2 ^ nmin),
        M p.1.2 k' * N p.2 y' * preparedState nmax nmin s p.1.1 k' y' := by
    intro ⟨⟨l, k⟩, y⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hmul : ∀ l' k' y',
        (aliceOp nmax nmin M * bobOp nmax nmin N) ((l, k), y) ((l', k'), y') =
          if l = l' then M k k' * N y y' else 0 := by
      intro l' k' y'
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single l]
      · simp only [aliceOp, bobOp, true_and]
        rw [Finset.sum_eq_single k']
        · rw [Finset.sum_eq_single y]
          · by_cases hl : l = l' <;> simp [hl]
          · intro z _ hz; simp [hz.symm]
          · intro h; exact absurd (Finset.mem_univ y) h
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ k') h
      · intro l'' _ hl; simp [aliceOp, bobOp, hl.symm]
      · intro h; exact absurd (Finset.mem_univ l) h
    simp_rw [hmul]
    rw [Finset.sum_eq_single l]
    · simp [preparedVec]
    · intro l' _ hl; simp [hl.symm]
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [dotProduct]
  simp_rw [h1, Pi.star_apply, preparedVec, preparedState, spectralAmplitude]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hscale :
      ((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) * star ((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) =
        ((2 ^ (nmax - nmin) : ℕ) : ℂ)⁻¹ := by
    have hst : star ((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) =
        ((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) := by simp [Complex.conj_ofReal]
    rw [hst, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
    push_cast; rfl
  have hscaleN :
      (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * star (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) =
        ((2 ^ nmin : ℕ) : ℂ)⁻¹ := by
    have hst : star (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) =
        (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) := by simp [Complex.conj_ofReal]
    rw [hst, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have hlow : ∀ _l : Fin (2 ^ (nmax - nmin)),
      (∑ k : Fin (2 ^ nmin), ∑ y : Fin (2 ^ nmin),
        star (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
            ((((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * translationMatrix nmin s y k)) *
          ∑ k' : Fin (2 ^ nmin), ∑ y' : Fin (2 ^ nmin),
            M k k' * N y y' *
              (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
                ((((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * translationMatrix nmin s y' k'))) =
      ((2 ^ (nmax - nmin) : ℕ) : ℂ)⁻¹ * ((2 ^ nmin : ℕ) : ℂ)⁻¹ *
        Matrix.trace (Mᵀ * ((translationMatrix nmin s)ᴴ * N * translationMatrix nmin s)) := by
    intro _l
    simp_rw [Finset.mul_sum, star_mul]
    rw [Matrix.trace, Finset.mul_sum]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    trans (∑ k : Fin (2 ^ nmin), ∑ k' : Fin (2 ^ nmin), ∑ y' : Fin (2 ^ nmin),
        ∑ y : Fin (2 ^ nmin),
          ((2 ^ (nmax - nmin) : ℕ) : ℂ)⁻¹ * ((2 ^ nmin : ℕ) : ℂ)⁻¹ *
            (M k k' * (star (translationMatrix nmin s y k) * N y y' *
              translationMatrix nmin s y' k')))
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← hscale, ← hscaleN]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun y' _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
  have hcast :
      (∑ l : Fin (2 ^ (nmax - nmin)), ∑ k : Fin (2 ^ nmin), ∑ y : Fin (2 ^ nmin),
        star (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
            ((((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * translationMatrix nmin s y k)) *
          ∑ k' : Fin (2 ^ nmin), ∑ y' : Fin (2 ^ nmin),
            M k k' * N y y' *
              (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
                ((((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * translationMatrix nmin s y' k'))) =
      ∑ _l : Fin (2 ^ (nmax - nmin)),
        ((2 ^ (nmax - nmin) : ℕ) : ℂ)⁻¹ * ((2 ^ nmin : ℕ) : ℂ)⁻¹ *
          Matrix.trace (Mᵀ * ((translationMatrix nmin s)ᴴ * N * translationMatrix nmin s)) :=
    Finset.sum_congr rfl fun l _ => hlow l
  rw [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hS0]

/-- Exact Bell–CHSH Tsirelson saturation on Part I's state `|Ψ_s⟩`:
`⟨Ψ_s | ℬ(s) | Ψ_s⟩ = 2 √2` for every `1 ≤ nmin ≤ nmax` and every real shift `s`. -/
theorem spectralBell_saturates_tsirelson (nmax nmin : ℕ) (hn : 1 ≤ nmin) (s : ℝ) :
    let A₀ := aliceOp nmax nmin (lsbZ nmin)
    let A₁ := aliceOp nmax nmin (lsbX nmin hn)
    let B₀ := bobOp nmax nmin (bobB₀ nmin hn s)
    let B₁ := bobOp nmax nmin (bobB₁ nmin hn s)
    star (preparedVec nmax nmin s) ⬝ᵥ (chshOp A₀ A₁ B₀ B₁ *ᵥ preparedVec nmax nmin s) =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
  intro A₀ A₁ B₀ B₁
  have hN0 : ((2 ^ nmin : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos nmin).ne'
  have hU_left : (translationMatrix nmin s)ᴴ * translationMatrix nmin s = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (translationMatrix_unitary nmin s)
  have hconj : ∀ X : Matrix (Fin (2 ^ nmin)) (Fin (2 ^ nmin)) ℂ,
      (translationMatrix nmin s)ᴴ *
          (translationMatrix nmin s * X * (translationMatrix nmin s)ᴴ) *
        translationMatrix nmin s = X := by
    intro X
    calc
      (translationMatrix nmin s)ᴴ *
          (translationMatrix nmin s * X * (translationMatrix nmin s)ᴴ) *
        translationMatrix nmin s =
          ((translationMatrix nmin s)ᴴ * translationMatrix nmin s) * X *
            ((translationMatrix nmin s)ᴴ * translationMatrix nmin s) := by
        simp only [Matrix.mul_assoc]
      _ = X := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  have hZT : (lsbZ nmin)ᵀ = lsbZ nmin := by
    ext y x; unfold lsbZ
    by_cases h : y = x
    · subst h; simp
    · simp [Matrix.transpose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hXT : (lsbX nmin hn)ᵀ = lsbX nmin hn := by
    ext y x
    have hiff : x = lsbFlip hn y ↔ y = lsbFlip hn x := by
      constructor <;> intro h <;> rw [h, lsbFlip_involutive]
    simp only [Matrix.transpose_apply, lsbX]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl
  have htrZX : Matrix.trace (lsbZ nmin * lsbX nmin hn) = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single k]
    · have hne : k ≠ lsbFlip hn k := by
        intro h; have := congrArg Fin.val h; unfold lsbFlip at this; dsimp only at this
        split_ifs at this <;> omega
      simp [lsbX, hne]
    · intro j _ hj; simp [lsbZ, Matrix.diagonal_apply_ne _ hj.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have htrXZ : Matrix.trace (lsbX nmin hn * lsbZ nmin) = 0 := by
    rw [Matrix.trace_mul_comm, htrZX]
  have htr1 : Matrix.trace (1 : Matrix (Fin (2 ^ nmin)) (Fin (2 ^ nmin)) ℂ) =
      ((2 ^ nmin : ℕ) : ℂ) := by simp [Matrix.trace_one]
  have hinv_r : ((2 ^ nmin : ℕ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ((2 ^ nmin : ℕ) : ℂ)) =
      (Real.sqrt 2 : ℂ)⁻¹ := by
    field_simp [hN0]
  have e00 : star (preparedVec nmax nmin s) ⬝ᵥ ((A₀ * B₀) *ᵥ preparedVec nmax nmin s) =
      (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [preparedVec_expect_alice_bob, bobB₀, hconj, hZT, Matrix.mul_smul, Matrix.mul_add,
      lsbZ_sq, Matrix.trace_smul, Matrix.trace_add, htr1, htrZX, add_zero, smul_eq_mul, hinv_r]
  have e01 : star (preparedVec nmax nmin s) ⬝ᵥ ((A₀ * B₁) *ᵥ preparedVec nmax nmin s) =
      (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [preparedVec_expect_alice_bob, bobB₁, hconj, hZT, Matrix.mul_smul, Matrix.mul_sub,
      lsbZ_sq, Matrix.trace_smul, Matrix.trace_sub, htr1, htrZX, sub_zero, smul_eq_mul, hinv_r]
  have e10 : star (preparedVec nmax nmin s) ⬝ᵥ ((A₁ * B₀) *ᵥ preparedVec nmax nmin s) =
      (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [preparedVec_expect_alice_bob, bobB₀, hconj, hXT, Matrix.mul_smul, Matrix.mul_add,
      lsbX_sq, Matrix.trace_smul, Matrix.trace_add, htrXZ, zero_add, htr1, smul_eq_mul, hinv_r]
  have e11 : star (preparedVec nmax nmin s) ⬝ᵥ ((A₁ * B₁) *ᵥ preparedVec nmax nmin s) =
      -(Real.sqrt 2 : ℂ)⁻¹ := by
    rw [preparedVec_expect_alice_bob, bobB₁, hconj, hXT, Matrix.mul_smul, Matrix.mul_sub,
      lsbX_sq, Matrix.trace_smul, Matrix.trace_sub, htrXZ, zero_sub, htr1, smul_eq_mul, mul_neg,
      mul_neg, hinv_r]
  unfold chshOp
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
    e00, e01, e10, e11]
  have hr_ne : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr_sq : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hreal : (Real.sqrt 2 : ℝ)⁻¹ + (Real.sqrt 2 : ℝ)⁻¹ + (Real.sqrt 2 : ℝ)⁻¹ -
      -(Real.sqrt 2 : ℝ)⁻¹ = 2 * Real.sqrt 2 := by
    field_simp [hr_ne]
    linarith [hr_sq]
  exact_mod_cast hreal

/-- Exact no-signaling on `|Ψ_s⟩`: local expectations `⟨Ψ_s | (A ⊗ I) | Ψ_s⟩ = N⁻¹ Tr(A)`
and `⟨Ψ_s | (I ⊗ B) | Ψ_s⟩ = N⁻¹ Tr(B)` are independent of the partner's observable, and
both vanish identically for the CHSH observables `lsbZ`, `lsbX`, `bobB₀`, `bobB₁`
(giving uniform `1/2` local outcome marginals regardless of the partner's setting). -/
theorem spectralBell_chsh_no_signaling (nmax nmin : ℕ) (hn : 1 ≤ nmin) (s : ℝ)
    (A B : Matrix (Fin (2 ^ nmin)) (Fin (2 ^ nmin)) ℂ) :
    star (preparedVec nmax nmin s) ⬝ᵥ
        ((aliceOp nmax nmin A * bobOp nmax nmin 1) *ᵥ preparedVec nmax nmin s) =
      ((2 ^ nmin : ℕ) : ℂ)⁻¹ * Matrix.trace A ∧
    star (preparedVec nmax nmin s) ⬝ᵥ
        ((aliceOp nmax nmin 1 * bobOp nmax nmin B) *ᵥ preparedVec nmax nmin s) =
      ((2 ^ nmin : ℕ) : ℂ)⁻¹ * Matrix.trace B ∧
    Matrix.trace (lsbZ nmin) = 0 ∧
    Matrix.trace (lsbX nmin hn) = 0 ∧
    Matrix.trace (bobB₀ nmin hn s) = 0 ∧
    Matrix.trace (bobB₁ nmin hn s) = 0 := by
  have hU_left : (translationMatrix nmin s)ᴴ * translationMatrix nmin s = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (translationMatrix_unitary nmin s)
  have hU_right : translationMatrix nmin s * (translationMatrix nmin s)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (translationMatrix_unitary nmin s)
  have hA : star (preparedVec nmax nmin s) ⬝ᵥ
      ((aliceOp nmax nmin A * bobOp nmax nmin 1) *ᵥ preparedVec nmax nmin s) =
      ((2 ^ nmin : ℕ) : ℂ)⁻¹ * Matrix.trace A := by
    rw [preparedVec_expect_alice_bob, Matrix.mul_one, hU_left, Matrix.mul_one,
      Matrix.trace_transpose]
  have hB : star (preparedVec nmax nmin s) ⬝ᵥ
      ((aliceOp nmax nmin 1 * bobOp nmax nmin B) *ᵥ preparedVec nmax nmin s) =
      ((2 ^ nmin : ℕ) : ℂ)⁻¹ * Matrix.trace B := by
    rw [preparedVec_expect_alice_bob, Matrix.transpose_one, Matrix.one_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_right, Matrix.one_mul]
  have htrZ : Matrix.trace (lsbZ nmin) = 0 := by
    rw [Matrix.trace]
    have hsum : ∑ k : Fin (2 ^ nmin), (if k.1 % 2 = 0 then (1 : ℂ) else -1) = 0 := by
      have h2 : 2 ∣ 2 ^ nmin := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨q, hq⟩
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k % 2 = 0 then (1 : ℂ) else -1), hq]
      clear hq
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]
        simp [show (2 * q) % 2 = 0 by omega]
    simpa [lsbZ, Matrix.diag_apply] using hsum
  have htrX : Matrix.trace (lsbX nmin hn) = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k ≠ lsbFlip hn k := by
      intro h; have := congrArg Fin.val h; unfold lsbFlip at this; dsimp only at this
      split_ifs at this <;> omega
    simp [Matrix.diag_apply, lsbX, hne]
  have htrB₀ : Matrix.trace (bobB₀ nmin hn s) = 0 := by
    unfold bobB₀
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_add, htrZ, htrX, add_zero, smul_zero]
  have htrB₁ : Matrix.trace (bobB₁ nmin hn s) = 0 := by
    unfold bobB₁
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_sub, htrZ, htrX, sub_zero, smul_zero]
  exact ⟨hA, hB, htrZ, htrX, htrB₀, htrB₁⟩

/-- Separable `Z`-dephased CHSH bound: `ρ_diag = ∑_{b,o} P(b,o) |b,o⟩⟨b,o|` reproduces the
exact computational-basis Born probabilities `bornProb nb no s b o` of `|Ψ_s⟩`, yet obeys
`|Tr(ρ_diag ℬ)| ≤ 2` for every choice of local Hermitian involutions `A₀, A₁, B₀, B₁`. -/
theorem dephased_chsh_le_two {nb no : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k)
    {A₀ A₁ : Matrix (Fin (2 ^ nb)) (Fin (2 ^ nb)) ℂ}
    {B₀ B₁ : Matrix (Fin (2 ^ no)) (Fin (2 ^ no)) ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1)
    (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no),
      bornProb nb no s b o *
        (expectHermInv A₀ (Pi.single b 1) * expectHermInv B₀ (Pi.single o 1) +
         expectHermInv A₀ (Pi.single b 1) * expectHermInv B₁ (Pi.single o 1) +
         expectHermInv A₁ (Pi.single b 1) * expectHermInv B₀ (Pi.single o 1) -
         expectHermInv A₁ (Pi.single b 1) * expectHermInv B₁ (Pi.single o 1))| ≤ 2 := by
  have hunit_b : ∀ b : Fin (2 ^ nb),
      star (Pi.single b (1 : ℂ)) ⬝ᵥ Pi.single b (1 : ℂ) = 1 := fun b => by
    simp [dotProduct, Pi.single_apply]
  have hunit_o : ∀ o : Fin (2 ^ no),
      star (Pi.single o (1 : ℂ)) ⬝ᵥ Pi.single o (1 : ℂ) = 1 := fun o => by
    simp [dotProduct, Pi.single_apply]
  have hsum := chsh_classical_lhv_le_two
    (fun p : Fin (2 ^ nb) × Fin (2 ^ no) => bornProb nb no s p.1 p.2)
    (fun p => sq_nonneg _)
    (by rw [Fintype.sum_prod_type]; exact bornProb_sum_eq_one hs)
    (fun p => expectHermInv A₀ (Pi.single p.1 1))
    (fun p => expectHermInv A₁ (Pi.single p.1 1))
    (fun p => expectHermInv B₀ (Pi.single p.2 1))
    (fun p => expectHermInv B₁ (Pi.single p.2 1))
    (fun p => expectHermInv_abs_le_one hA₀ hA₀sq (hunit_b p.1))
    (fun p => expectHermInv_abs_le_one hA₁ hA₁sq (hunit_b p.1))
    (fun p => expectHermInv_abs_le_one hB₀ hB₀sq (hunit_o p.2))
    (fun p => expectHermInv_abs_le_one hB₁ hB₁sq (hunit_o p.2))
  simpa [Fintype.sum_prod_type] using hsum

end

end BotgeLean
