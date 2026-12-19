/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3PolyIrrep
public import BotgeAnalysisLean.SU3Weingarten
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Harish-Chandra–Itzykson–Zuber (HCIZ) Integral on `SU(3)`

Proves the exact complex HCIZ determinant formula on `SU(3)` without axioms or approximations:
`t ^ 3 * su3Vandermonde a * su3Vandermonde b * su3HCIZ t a b = 2 * su3HCIZDet t a b`
for all `t : ℂ` and `a b : Fin 3 → ℂ`, using `SU3PolyIrrep`:
1. Vandermonde determinant, HCIZ integral, and 6-orbit partition of `ℕ³`.
2. Direct `ℕ × ℕ × ℕ`-indexed 3×3 Schur expansion of `exp(x₀ + x₁ + x₂)`.
3. Schur-orthogonality Haar averaging via `intertwineProj_eq_smul_one`.
4. Positive-shift Hermitian diagonalization (`b' = b + c > 0`) and 3×3 Cauchy–Binet collapse.
5. One-variable-at-a-time holomorphic continuation from `ℝ` to `ℂ`.
6. Conjugation invariance, `t = 0` value and first/second derivatives matching Weingarten moments,
   and the Row 8 closed form at `t = 1, a = ![2, 0, -2], b = ![1, 0, -1]`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter Matrix MeasureTheory Topology
open scoped Matrix

/-! ### Part 1: Vandermonde Determinant, HCIZ Integral, and 6-Orbit Partition -/

/-- Three-variable Vandermonde polynomial `Δ(a) = (a₀ - a₁)(a₀ - a₂)(a₁ - a₂)`. -/
def su3Vandermonde (a : Fin 3 → ℂ) : ℂ :=
  (a 0 - a 1) * (a 0 - a 2) * (a 1 - a 2)

/-- HCIZ matrix integral `∫_{SU(3)} exp(t Tr(U diag(a) U⁻¹ diag(b))) dU`. -/
noncomputable def su3HCIZ (t : ℂ) (a b : Fin 3 → ℂ) : ℂ :=
  ∫ U : SU3,
    Complex.exp (t * (U.mat * Matrix.diagonal a * U⁻¹.mat * Matrix.diagonal b).trace) ∂su3Haar

/-- Determinant `det [exp(t a_j b_k)]_{0 ≤ j, k < 3}` in the HCIZ formula. -/
noncomputable def su3HCIZDet (t : ℂ) (a b : Fin 3 → ℂ) : ℂ :=
  Matrix.det (Matrix.of fun j k : Fin 3 => Complex.exp (t * a j * b k))

theorem su3Vandermonde_eq_altPolyRing (a : Fin 3 → ℂ) :
    su3Vandermonde a = altPolyRing 2 1 0 (a 0) (a 1) (a 2) := by
  unfold su3Vandermonde altPolyRing
  ring

private theorem su3HCIZ_trace_eq (U : SU3) (a b : Fin 3 → ℂ) :
    (U.mat * Matrix.diagonal a * U⁻¹.mat * Matrix.diagonal b).trace =
      ∑ i : Fin 3, ∑ j : Fin 3, U.mat i j * star (U.mat i j) * a j * b i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, SU3.mat_inv,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]; ring
    · intro k _ hk; simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro l _ hl
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hl]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem norm_su3_entry_le_one (U : SU3) (i j : Fin 3) : ‖U.mat i j‖ ≤ 1 := by
  have h := congrArg Complex.re (congrFun (congrFun U.conjTranspose_mul_self j) j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.re_sum, Complex.one_re] at h
  have hsq : ∑ k : Fin 3, ‖U.mat k j‖ ^ 2 = 1 := by
    convert h using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ‖U.mat i j‖ ^ 2 ≤ ∑ k : Fin 3, ‖U.mat k j‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖U.mat k j‖) (Finset.mem_univ i)
  rw [hsq] at hle
  nlinarith [norm_nonneg (U.mat i j)]

private theorem continuous_su3HCIZ_trace (a b : Fin 3 → ℂ) :
    Continuous fun U : SU3 => (U.mat * Matrix.diagonal a * U⁻¹.mat * Matrix.diagonal b).trace := by
  simp_rw [su3HCIZ_trace_eq]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have he : Continuous fun U : SU3 => U.mat i j :=
    (continuous_apply j).comp ((continuous_apply i).comp SU3.continuous_mat)
  exact ((he.mul (continuous_star.comp he)).mul continuous_const).mul continuous_const

private theorem continuous_su3HCIZ_integrand (t : ℂ) (a b : Fin 3 → ℂ) :
    Continuous fun U : SU3 =>
      Complex.exp (t * (U.mat * Matrix.diagonal a * U⁻¹.mat * Matrix.diagonal b).trace) :=
  Complex.continuous_exp.comp (continuous_const.mul (continuous_su3HCIZ_trace a b))

private theorem integrable_su3_cont (f : SU3 → ℂ) (hf : Continuous f) : Integrable f su3Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private def domTriple (pqr : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (pqr.1 + pqr.2.1 + pqr.2.2 + 2, pqr.2.1 + pqr.2.2 + 1, pqr.2.2)

private theorem domTriple_strict (pqr : ℕ × ℕ × ℕ) :
    (domTriple pqr).2.2 < (domTriple pqr).2.1 ∧ (domTriple pqr).2.1 < (domTriple pqr).1 := by
  dsimp [domTriple]; omega

private def strictEquivDom : {l : ℕ × ℕ × ℕ // l.2.2 < l.2.1 ∧ l.2.1 < l.1} ≃ ℕ × ℕ × ℕ where
  toFun s := (s.1.1 - s.1.2.1 - 1, s.1.2.1 - s.1.2.2 - 1, s.1.2.2)
  invFun pqr := ⟨domTriple pqr, domTriple_strict pqr⟩
  left_inv s := by
    rcases s with ⟨⟨l0, l1, l2⟩, h21, h10⟩
    apply Subtype.ext
    simp only [domTriple, Prod.mk.injEq] at h21 h10 ⊢
    exact ⟨by omega, by omega, trivial⟩
  right_inv pqr := by
    rcases pqr with ⟨p, q, r⟩; dsimp [domTriple]; ext <;> dsimp <;> omega

private abbrev distinctNat3 : Type :=
  {l : ℕ × ℕ × ℕ // l.1 ≠ l.2.1 ∧ l.1 ≠ l.2.2 ∧ l.2.1 ≠ l.2.2}

private def perm6 (σ : Fin 6) (l : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match σ with
  | 0 => (l.1, l.2.1, l.2.2)
  | 1 => (l.1, l.2.2, l.2.1)
  | 2 => (l.2.1, l.1, l.2.2)
  | 3 => (l.2.1, l.2.2, l.1)
  | 4 => (l.2.2, l.1, l.2.1)
  | 5 => (l.2.2, l.2.1, l.1)

private noncomputable def orbitEquivDistinct : (ℕ × ℕ × ℕ) × Fin 6 ≃ distinctNat3 :=
  Equiv.ofBijective
    (fun ⟨p, σ⟩ => ⟨perm6 σ (domTriple p), by
      have ⟨h21, h10⟩ := domTriple_strict p
      fin_cases σ <;> dsimp [perm6] <;> exact ⟨by omega, by omega, by omega⟩⟩)
    ⟨by
      rintro ⟨⟨x1, y1, z1⟩, σ1⟩ ⟨⟨x2, y2, z2⟩, σ2⟩ h
      have heq := congrArg Subtype.val h
      have hdom : domTriple (x1, y1, z1) = domTriple (x2, y2, z2) := by
        fin_cases σ1 <;> fin_cases σ2 <;>
          simp only [perm6, domTriple, Prod.mk.injEq] at heq ⊢ <;>
          exact ⟨by omega, by omega, by omega⟩
      have hp : (x1, y1, z1) = (x2, y2, z2) := by
        simp only [domTriple, Prod.mk.injEq] at hdom ⊢
        exact ⟨by omega, by omega, by omega⟩
      cases hp
      have hσ : σ1 = σ2 := by
        fin_cases σ1 <;> fin_cases σ2 <;>
          simp only [perm6, domTriple, Prod.mk.injEq] at heq <;> first | rfl | omega
      exact Prod.ext rfl hσ,
    by
      rintro ⟨⟨a, b, c⟩, hab, hac, hbc⟩
      dsimp only at hab hac hbc
      by_cases h1 : a > b
      · by_cases h2 : b > c
        · refine ⟨(strictEquivDom ⟨(a, b, c), h2, h1⟩, 0), ?_⟩
          have hinv := congrArg Subtype.val (strictEquivDom.left_inv ⟨(a, b, c), h2, h1⟩)
          apply Subtype.ext; dsimp only [perm6]; exact congrArg (perm6 0) hinv
        · by_cases h3 : a > c
          · refine ⟨(strictEquivDom ⟨(a, c, b), by dsimp; omega, h3⟩, 1), ?_⟩
            have hinv := congrArg Subtype.val
              (strictEquivDom.left_inv ⟨(a, c, b), by dsimp; omega, h3⟩)
            apply Subtype.ext; dsimp only [perm6]; exact congrArg (perm6 1) hinv
          · refine ⟨(strictEquivDom ⟨(c, a, b), h1, by dsimp; omega⟩, 3), ?_⟩
            have hinv := congrArg Subtype.val
              (strictEquivDom.left_inv ⟨(c, a, b), h1, by dsimp; omega⟩)
            apply Subtype.ext; dsimp only [perm6]; exact congrArg (perm6 3) hinv
      · by_cases h2 : a > c
        · refine ⟨(strictEquivDom ⟨(b, a, c), h2, by dsimp; omega⟩, 2), ?_⟩
          have hinv := congrArg Subtype.val
            (strictEquivDom.left_inv ⟨(b, a, c), h2, by dsimp; omega⟩)
          apply Subtype.ext; dsimp only [perm6]; exact congrArg (perm6 2) hinv
        · by_cases h3 : b > c
          · refine ⟨(strictEquivDom ⟨(b, c, a), by dsimp; omega, h3⟩, 4), ?_⟩
            have hinv := congrArg Subtype.val
              (strictEquivDom.left_inv ⟨(b, c, a), by dsimp; omega, h3⟩)
            apply Subtype.ext; dsimp only [perm6]; exact congrArg (perm6 4) hinv
          · refine ⟨(strictEquivDom ⟨(c, b, a), by dsimp; omega, by dsimp; omega⟩, 5), ?_⟩
            have hinv := congrArg Subtype.val
              (strictEquivDom.left_inv ⟨(c, b, a), by dsimp; omega, by dsimp; omega⟩)
            apply Subtype.ext; dsimp only [perm6]; exact congrArg (perm6 5) hinv⟩

private theorem tsum_nat3_eq_tsum_orbit {F : ℕ × ℕ × ℕ → ℂ} (hF : Summable F)
    (htie : ∀ l : ℕ × ℕ × ℕ, l.1 = l.2.1 ∨ l.1 = l.2.2 ∨ l.2.1 = l.2.2 → F l = 0) :
    ∑' l : ℕ × ℕ × ℕ, F l =
      ∑' pqr : ℕ × ℕ × ℕ, ∑ σ : Fin 6, F (perm6 σ (domTriple pqr)) := by
  have hsub : ∑' l : ℕ × ℕ × ℕ, F l = ∑' d : distinctNat3, F d.1 := by
    let S : Set (ℕ × ℕ × ℕ) := {l | l.1 ≠ l.2.1 ∧ l.1 ≠ l.2.2 ∧ l.2.1 ≠ l.2.2}
    have hcomp := hF.tsum_subtype_add_tsum_subtype_compl (s := S)
    have hzero : ∑' d : ↑(Sᶜ), F d.1 = 0 := by
      have hz : (fun d : ↑(Sᶜ) => F d.1) = 0 := funext fun ⟨l, hl⟩ => htie l (by
        simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq] at hl; tauto)
      rw [hz]; exact tsum_zero
    rw [hzero, add_zero] at hcomp; exact hcomp.symm
  rw [hsub, ← orbitEquivDistinct.tsum_eq (fun d => F d.1)]
  have hprod : Summable (fun p : (ℕ × ℕ × ℕ) × Fin 6 => F (perm6 p.2 (domTriple p.1))) :=
    (hF.subtype _).comp_injective orbitEquivDistinct.injective
  change ∑' p : (ℕ × ℕ × ℕ) × Fin 6, F (perm6 p.2 (domTriple p.1)) = _
  rw [hprod.tsum_prod' (fun pqr => hasSum_fintype _ |>.summable)]
  exact tsum_congr fun pqr => tsum_fintype _

/-! ### Part 2: Direct 3×3 Schur Expansion of `exp(x₀ + x₁ + x₂)` -/

/-- Schur weight `2 d_{p,q} / ((p+q+r+2)! (q+r+1)! r!)` for the `ℕ × ℕ × ℕ`-indexed expansion. -/
noncomputable def schurWeight (p q r : ℕ) : ℂ :=
  (2 * (irrepDim p q : ℂ)) /
    (((p + q + r + 2).factorial : ℂ) * ((q + r + 1).factorial : ℂ) * (r.factorial : ℂ))

private theorem two_mul_irrepDim_eq_vand (p q r : ℕ) :
    (2 * (irrepDim p q : ℂ)) =
      (((p + q + r + 2 : ℕ) : ℂ) - ((q + r + 1 : ℕ) : ℂ)) *
        (((p + q + r + 2 : ℕ) : ℂ) - (r : ℂ)) *
        (((q + r + 1 : ℕ) : ℂ) - (r : ℂ)) := by
  have hcast : (2 * (irrepDim p q : ℂ)) =
      ((p + 1 : ℕ) : ℂ) * ((q + 1 : ℕ) : ℂ) * ((p + q + 2 : ℕ) : ℂ) := by
    exact_mod_cast two_mul_irrepDim p q
  rw [hcast]; push_cast; ring

private theorem norm_gtChar_le (p q : ℕ) (x : Fin 3 → ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hx : ∀ i : Fin 3, ‖x i‖ ≤ R) :
    ‖gtChar p q (x 0) (x 1) (x 2)‖ ≤ (irrepDim p q : ℝ) * R ^ (p + 2 * q) := by
  unfold gtChar
  calc ‖∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a,
          x 0 ^ c * x 1 ^ (a + b - c) * x 2 ^ (p + 2 * q - a - b)‖
      ≤ ∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ c ∈ Finset.Icc b a,
          ‖x 0 ^ c * x 1 ^ (a + b - c) * x 2 ^ (p + 2 * q - a - b)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q, ∑ _c ∈ Finset.Icc b a,
          R ^ (p + 2 * q) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          Finset.sum_le_sum fun c hc => ?_
        have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
        have hc' := Finset.mem_Icc.mp hc
        simp only [norm_mul, norm_pow]
        calc ‖x 0‖ ^ c * ‖x 1‖ ^ (a + b - c) * ‖x 2‖ ^ (p + 2 * q - a - b)
            ≤ R ^ c * R ^ (a + b - c) * R ^ (p + 2 * q - a - b) :=
              mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hx 0) _)
                (pow_le_pow_left₀ (norm_nonneg _) (hx 1) _) (by positivity) (by positivity))
                (pow_le_pow_left₀ (norm_nonneg _) (hx 2) _) (by positivity) (by positivity)
          _ = R ^ (c + (a + b - c) + (p + 2 * q - a - b)) := by rw [← pow_add, ← pow_add]
          _ = R ^ (p + 2 * q) := by congr 1; omega
    _ = ((∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q,
          (Finset.Icc b a).card : ℕ) : ℝ) * R ^ (p + 2 * q) := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
    _ = (irrepDim p q : ℝ) * R ^ (p + 2 * q) := by
        congr 1
        have hc := su3Char_zero p q
        unfold su3Char gtChar at hc
        simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.exp_zero, one_pow, mul_one,
          Finset.sum_const, nsmul_eq_mul] at hc
        exact_mod_cast hc

private theorem summable_pow_div_factorial_pow (R : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * R ^ n / (n.factorial : ℝ)) := by
  have h1 := Real.summable_pow_div_factorial (R + 1)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ k * (R / (R + 1)) ^ n) atTop (nhds 0) := by
    rcases eq_or_lt_of_le hR with rfl | hpos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [zero_pow (by omega : n ≠ 0)]
    · have hlog : 0 < Real.log ((R + 1) / R) := Real.log_pos ((one_lt_div hpos).mpr (by linarith))
      have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (Filter.Tendsto.const_mul_atTop hlog tendsto_natCast_atTop_atTop)
      have ht' := ht.const_mul ((Real.log ((R + 1) / R)) ^ k)⁻¹
      rw [mul_zero] at ht'
      refine ht'.congr fun n => ?_
      dsimp only [Function.comp_def]
      rw [mul_pow]; field_simp [hlog.ne']
      congr 1
      rw [show -(Real.log ((R + 1) / R) * (n : ℝ)) = (n : ℝ) * Real.log (R / (R + 1)) by
        rw [show R / (R + 1) = ((R + 1) / R)⁻¹ by field_simp, Real.log_inv]; ring,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
  obtain ⟨M, hM⟩ := hlim.bddAbove_range
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h1.mul_left (max M 1))
  have hbd : (n : ℝ) ^ k * (R / (R + 1)) ^ n ≤ max M 1 := (hM ⟨n, rfl⟩).trans (le_max_left _ _)
  have hfac : (R + 1) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  calc (n : ℝ) ^ k * R ^ n / (n.factorial : ℝ)
      = ((n : ℝ) ^ k * (R / (R + 1)) ^ n) * ((R + 1) ^ n / (n.factorial : ℝ)) := by
          rw [div_pow]; field_simp [hfac]
    _ ≤ max M 1 * ((R + 1) ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hbd (by positivity)

private theorem hasSum_pow_div_factorial_c (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z

private theorem hasSum_nat_mul_pow_div_factorial (z : ℂ) :
    HasSum (fun n : ℕ => (n : ℂ) * z ^ n / (n.factorial : ℂ)) (z * Complex.exp z) := by
  have hs := (hasSum_pow_div_factorial_c z).mul_left z
  have hsh : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * z ^ (n + 1) / ((n + 1).factorial : ℂ))
      (z * Complex.exp z) := hs.congr_fun fun n => by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn1]
  exact (hasSum_nat_add_iff' 1).mp (by simpa using hsh)

private theorem hasSum_nat_sq_mul_pow_div_factorial (z : ℂ) :
    HasSum (fun n : ℕ => (n : ℂ) ^ 2 * z ^ n / (n.factorial : ℂ))
      ((z ^ 2 + z) * Complex.exp z) := by
  have hsum : HasSum (fun n : ℕ => ((n : ℂ) + 1) * (z ^ n / (n.factorial : ℂ)))
      ((z + 1) * Complex.exp z) := by
    simpa [add_mul, mul_div_assoc, one_mul] using
      (hasSum_nat_mul_pow_div_factorial z).add (hasSum_pow_div_factorial_c z)
  have hsh : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ 2 * z ^ (n + 1) / ((n + 1).factorial : ℂ))
      ((z ^ 2 + z) * Complex.exp z) := by
    have hm := hsum.mul_left z
    rw [show z * ((z + 1) * Complex.exp z) = (z ^ 2 + z) * Complex.exp z by ring] at hm
    refine hm.congr_fun fun n => ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ' z n]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    push_cast; field_simp [hn1]
  exact (hasSum_nat_add_iff' 1).mp (by simpa using hsh)

private theorem summable_nat3_prod {a b c : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (hc : Summable c) (han : ∀ n, 0 ≤ a n) (hbn : ∀ n, 0 ≤ b n) (hcn : ∀ n, 0 ≤ c n) :
    Summable (fun l : ℕ × ℕ × ℕ => a l.1 * b l.2.1 * c l.2.2) := by
  have h12 := ha.mul_of_nonneg hb han hbn
  have h123 := h12.mul_of_nonneg hc (fun p => mul_nonneg (han p.1) (hbn p.2)) hcn
  have hinj : Function.Injective (fun l : ℕ × ℕ × ℕ => ((l.1, l.2.1), l.2.2)) :=
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
  exact h123.comp_injective hinj

private theorem tsum_schur_norm_summable (R : ℝ) (hR : 1 ≤ R) :
    Summable (fun pqr : ℕ × ℕ × ℕ =>
      ‖schurWeight pqr.1 pqr.2.1 pqr.2.2‖ * (irrepDim pqr.1 pqr.2.1 : ℝ) *
        R ^ (pqr.1 + 2 * pqr.2.1 + 3 * pqr.2.2)) := by
  have hR0 : 0 ≤ R := by linarith
  have hprod := summable_nat3_prod
    (summable_pow_div_factorial_pow R hR0 6)
    (Real.summable_pow_div_factorial R) (Real.summable_pow_div_factorial R)
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
  have hdom_inj : Function.Injective domTriple := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    simp only [domTriple, Prod.mk.injEq] at h ⊢
    exact ⟨by omega, by omega, by omega⟩
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ⟨p, q, r⟩ => ?_)
    (hprod.comp_injective hdom_inj)
  set l0 : ℕ := p + q + r + 2
  set l1 : ℕ := q + r + 1
  set l2 : ℕ := r
  have h2d : 2 * irrepDim p q ≤ l0 ^ 3 := by
    have h := two_mul_irrepDim p q
    have hm : (p + 1) * (q + 1) * (p + q + 2) ≤ l0 * l0 * l0 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    calc 2 * irrepDim p q = (p + 1) * (q + 1) * (p + q + 2) := h
      _ ≤ l0 * l0 * l0 := hm
      _ = l0 ^ 3 := by ring
  have hd_sq : (2 * (irrepDim p q : ℝ)) * (irrepDim p q : ℝ) ≤ (l0 : ℝ) ^ 6 := by
    have hnat : 2 * irrepDim p q * irrepDim p q ≤ (l0 ^ 3) ^ 2 := by
      have : irrepDim p q ≤ l0 ^ 3 := by omega
      nlinarith
    have hr : ((2 * irrepDim p q * irrepDim p q : ℕ) : ℝ) ≤ (((l0 ^ 3) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr; linarith
  have hdeg : R ^ (p + 2 * q + 3 * r) ≤ R ^ l0 * R ^ l1 * R ^ l2 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hR (by omega)
  have hnorm_w : ‖schurWeight p q r‖ =
      (2 * (irrepDim p q : ℝ)) /
        ((l0.factorial : ℝ) * (l1.factorial : ℝ) * (l2.factorial : ℝ)) := by
    unfold schurWeight
    rw [norm_div, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  rw [hnorm_w]
  have hfpos : (0 : ℝ) < (l0.factorial : ℝ) * (l1.factorial : ℝ) * (l2.factorial : ℝ) := by
    positivity
  calc _ = ((2 * (irrepDim p q : ℝ)) * (irrepDim p q : ℝ) * R ^ (p + 2 * q + 3 * r)) /
          ((l0.factorial : ℝ) * (l1.factorial : ℝ) * (l2.factorial : ℝ)) := by ring
    _ ≤ ((l0 : ℝ) ^ 6 * (R ^ l0 * R ^ l1 * R ^ l2)) /
          ((l0.factorial : ℝ) * (l1.factorial : ℝ) * (l2.factorial : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul hd_sq hdeg (by positivity) (by positivity))
            hfpos.le
    _ = ((l0 : ℝ) ^ 6 * R ^ l0 / (l0.factorial : ℝ)) *
          (R ^ l1 / (l1.factorial : ℝ)) * (R ^ l2 / (l2.factorial : ℝ)) := by ring

private theorem hasSum_nat3_factor {a b c : ℕ → ℂ} {sa sb sc : ℂ}
    (ha : HasSum a sa) (hb : HasSum b sb) (hc : HasSum c sc)
    (has : Summable (fun n => ‖a n‖)) (hbs : Summable (fun n => ‖b n‖))
    (hcs : Summable (fun n => ‖c n‖)) :
    HasSum (fun l : ℕ × ℕ × ℕ => a l.1 * b l.2.1 * c l.2.2) (sa * sb * sc) := by
  have hs_abc : Summable (fun l : ℕ × ℕ × ℕ => a l.1 * b l.2.1 * c l.2.2) :=
    Summable.of_norm (by
      simpa [norm_mul] using summable_nat3_prod has hbs hcs
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  have hs_bc : ∀ i : ℕ, Summable (fun p : ℕ × ℕ => a i * b p.1 * c p.2) := fun i =>
    Summable.of_norm (by
      have h := hbs.mul_of_nonneg hcs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      exact (h.mul_left ‖a i‖).congr fun p => by simp [mul_assoc])
  have heq : ∑' l : ℕ × ℕ × ℕ, a l.1 * b l.2.1 * c l.2.2 = sa * sb * sc := by
    rw [hs_abc.tsum_prod' hs_bc]
    have hinner : ∀ i : ℕ, ∑' p : ℕ × ℕ, a i * b p.1 * c p.2 = a i * (sb * sc) := fun i => by
      have hsb_c : ∀ j : ℕ, Summable (fun k : ℕ => a i * b j * c k) := fun j =>
        hc.summable.mul_left (a i * b j)
      rw [(hs_bc i).tsum_prod' hsb_c]
      simp_rw [tsum_mul_left, hc.tsum_eq, show ∀ j, a i * b j * sc = (a i * sc) * b j by
        intro j; ring, tsum_mul_left, hb.tsum_eq]
      ring
    simp_rw [hinner, tsum_mul_right, ha.tsum_eq]
    ring
  rw [← heq]; exact hs_abc.hasSum

private theorem summable_norm_pow_k_div_fac (z : ℂ) (k : ℕ) :
    Summable (fun n : ℕ => ‖(n : ℂ) ^ k * z ^ n / (n.factorial : ℂ)‖) := by
  have h := summable_pow_div_factorial_pow ‖z‖ (norm_nonneg z) k
  exact h.congr fun n => by simp [norm_pow]

private theorem exp_sum_eq_tsum_gtChar_mul_vand (x : Fin 3 → ℂ) :
    Complex.exp (x 0 + x 1 + x 2) * su3Vandermonde x =
      ∑' pqr : ℕ × ℕ × ℕ,
        schurWeight pqr.1 pqr.2.1 pqr.2.2 * (x 0 * x 1 * x 2) ^ pqr.2.2 *
          gtChar pqr.1 pqr.2.1 (x 0) (x 1) (x 2) * su3Vandermonde x := by
  have hs0 := fun z => hasSum_pow_div_factorial_c z
  have hs1 : ∀ z, HasSum (fun n : ℕ => (n : ℂ) ^ 1 * z ^ n / (n.factorial : ℂ))
      (z * Complex.exp z) := fun z => by simpa [pow_one] using hasSum_nat_mul_pow_div_factorial z
  have hs2 := fun z => hasSum_nat_sq_mul_pow_div_factorial z
  have hterm : ∀ k0 k1 k2 : ℕ, ∀ s0 s1 s2 : ℂ,
      HasSum (fun n : ℕ => (n : ℂ) ^ k0 * x 0 ^ n / (n.factorial : ℂ)) s0 →
      HasSum (fun n : ℕ => (n : ℂ) ^ k1 * x 1 ^ n / (n.factorial : ℂ)) s1 →
      HasSum (fun n : ℕ => (n : ℂ) ^ k2 * x 2 ^ n / (n.factorial : ℂ)) s2 →
      HasSum (fun l : ℕ × ℕ × ℕ =>
        (l.1 : ℂ) ^ k0 * (l.2.1 : ℂ) ^ k1 * (l.2.2 : ℂ) ^ k2 *
          (x 0 ^ l.1 * x 1 ^ l.2.1 * x 2 ^ l.2.2) /
          ((l.1.factorial : ℂ) * (l.2.1.factorial : ℂ) * (l.2.2.factorial : ℂ)))
        (s0 * s1 * s2) := fun k0 k1 k2 s0 s1 s2 h0 h1 h2 => by
    refine (hasSum_nat3_factor h0 h1 h2
      (summable_norm_pow_k_div_fac (x 0) k0)
      (summable_norm_pow_k_div_fac (x 1) k1)
      (summable_norm_pow_k_div_fac (x 2) k2)).congr_fun fun l => by ring
  let F : ℕ × ℕ × ℕ → ℂ := fun l =>
    (((l.1 : ℂ) - (l.2.1 : ℂ)) * ((l.1 : ℂ) - (l.2.2 : ℂ)) * ((l.2.1 : ℂ) - (l.2.2 : ℂ))) *
      (x 0 ^ l.1 * x 1 ^ l.2.1 * x 2 ^ l.2.2) /
      ((l.1.factorial : ℂ) * (l.2.1.factorial : ℂ) * (l.2.2.factorial : ℂ))
  have hF_sum : HasSum F (Complex.exp (x 0 + x 1 + x 2) * su3Vandermonde x) := by
    have t1 := hterm 2 1 0 _ _ _ (hs2 (x 0)) (hs1 (x 1)) (by simpa using hs0 (x 2))
    have t2 := hterm 2 0 1 _ _ _ (hs2 (x 0)) (by simpa using hs0 (x 1)) (hs1 (x 2))
    have t3 := hterm 1 2 0 _ _ _ (hs1 (x 0)) (hs2 (x 1)) (by simpa using hs0 (x 2))
    have t4 := hterm 0 2 1 _ _ _ (by simpa using hs0 (x 0)) (hs2 (x 1)) (hs1 (x 2))
    have t5 := hterm 1 0 2 _ _ _ (hs1 (x 0)) (by simpa using hs0 (x 1)) (hs2 (x 2))
    have t6 := hterm 0 1 2 _ _ _ (by simpa using hs0 (x 0)) (hs1 (x 1)) (hs2 (x 2))
    have hcomb := (((((t1.sub t2).sub t3).add t4).add t5).sub t6)
    have hsum_eq :
        ((x 0 ^ 2 + x 0) * Complex.exp (x 0) * (x 1 * Complex.exp (x 1)) * Complex.exp (x 2) -
          (x 0 ^ 2 + x 0) * Complex.exp (x 0) * Complex.exp (x 1) * (x 2 * Complex.exp (x 2)) -
          x 0 * Complex.exp (x 0) * ((x 1 ^ 2 + x 1) * Complex.exp (x 1)) * Complex.exp (x 2) +
          Complex.exp (x 0) * ((x 1 ^ 2 + x 1) * Complex.exp (x 1)) * (x 2 * Complex.exp (x 2)) +
          x 0 * Complex.exp (x 0) * Complex.exp (x 1) * ((x 2 ^ 2 + x 2) * Complex.exp (x 2)) -
          Complex.exp (x 0) * (x 1 * Complex.exp (x 1)) * ((x 2 ^ 2 + x 2) * Complex.exp (x 2))) =
        Complex.exp (x 0 + x 1 + x 2) * su3Vandermonde x := by
      rw [Complex.exp_add, Complex.exp_add]; unfold su3Vandermonde; ring
    rw [← hsum_eq]
    exact hcomb.congr_fun fun l => by dsimp [F]; ring
  have horb := tsum_nat3_eq_tsum_orbit hF_sum.summable (fun l hl => by
    dsimp [F]; rcases hl with h | h | h <;> simp [h])
  rw [← hF_sum.tsum_eq, horb]
  refine tsum_congr fun ⟨p, q, r⟩ => ?_
  have hrhs : (x 0 * x 1 * x 2) ^ r * gtChar p q (x 0) (x 1) (x 2) * su3Vandermonde x =
      altPolyRing (p + q + r + 2) (q + r + 1) r (x 0) (x 1) (x 2) := by
    rw [su3Vandermonde_eq_altPolyRing, mul_assoc, gtChar_mul_altPolyRing]
    unfold altPolyRing
    simp only [pow_zero, mul_one,
      show p + q + r + 2 = (p + q + 2) + r by omega,
      show q + r + 1 = (q + 1) + r by omega, pow_add]
    ring
  rw [show schurWeight p q r * (x 0 * x 1 * x 2) ^ r * gtChar p q (x 0) (x 1) (x 2) *
        su3Vandermonde x =
      schurWeight p q r * ((x 0 * x 1 * x 2) ^ r * gtChar p q (x 0) (x 1) (x 2) *
        su3Vandermonde x) by ring, hrhs]
  unfold schurWeight
  rw [two_mul_irrepDim_eq_vand p q r]
  simp only [Fin.sum_univ_six, perm6, domTriple, F, altPolyRing]
  push_cast; ring

private theorem eventually_sub_ne_zero' (w : ℂ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, w - ((c / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
  by_cases hw : w = 0
  · refine Filter.Eventually.of_forall fun n => ?_
    rw [hw, zero_sub, neg_ne_zero]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hlim : Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with n hn heq
    have hweq : w = ((c / ((n : ℝ) + 1) : ℝ) : ℂ) := sub_eq_zero.mp heq
    have hnorm : ‖w‖ = c / ((n : ℝ) + 1) := by
      rw [hweq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

/-- Exact 3×3 Schur expansion of `exp(x₀ + x₁ + x₂)` valid for all `x : Fin 3 → ℂ`. -/
theorem exp_sum_eq_tsum_gtChar (x : Fin 3 → ℂ) :
    Complex.exp (x 0 + x 1 + x 2) =
      ∑' pqr : ℕ × ℕ × ℕ,
        schurWeight pqr.1 pqr.2.1 pqr.2.2 * (x 0 * x 1 * x 2) ^ pqr.2.2 *
          gtChar pqr.1 pqr.2.1 (x 0) (x 1) (x 2) := by
  let R : ℝ := max 1 (max (‖x 0‖) (max (‖x 1‖) (‖x 2‖)) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  let U : Set (Fin 3 → ℂ) := ⋂ i : Fin 3, {y | ‖y i‖ < R}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt (continuous_norm.comp
    (continuous_apply i)) continuous_const
  have hxU : x ∈ U := Set.mem_iInter.mpr fun i => by
    have hi : ‖x i‖ ≤ max (‖x 0‖) (max (‖x 1‖) (‖x 2‖)) := by
      fin_cases i
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hR_ge : max (‖x 0‖) (max (‖x 1‖) (‖x 2‖)) + 1 ≤ R := le_max_right _ _
    change ‖x i‖ < R
    linarith
  let rhs : (Fin 3 → ℂ) → ℂ := fun y =>
    ∑' pqr : ℕ × ℕ × ℕ,
      schurWeight pqr.1 pqr.2.1 pqr.2.2 * (y 0 * y 1 * y 2) ^ pqr.2.2 *
        gtChar pqr.1 pqr.2.1 (y 0) (y 1) (y 2)
  have hcontU : ContinuousOn rhs U := by
    refine continuousOn_tsum (fun pqr => ?_) (tsum_schur_norm_summable R hR1)
      (fun pqr y hy => ?_)
    · refine Continuous.continuousOn ?_
      have hg : Continuous (fun y : Fin 3 → ℂ => gtChar pqr.1 pqr.2.1 (y 0) (y 1) (y 2)) := by
        unfold gtChar
        refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
          continuous_finsetSum _ fun _ _ => ?_
        exact (((continuous_apply 0).pow _).mul ((continuous_apply 1).pow _)).mul
          ((continuous_apply 2).pow _)
      exact (continuous_const.mul
        ((((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2)).pow _)).mul hg
    · have hyl : ∀ i : Fin 3, ‖y i‖ ≤ R := fun i => (Set.mem_iInter.mp hy i).le
      have hgt := norm_gtChar_le pqr.1 pqr.2.1 y (by linarith) hyl
      have hp3 : ‖(y 0 * y 1 * y 2) ^ pqr.2.2‖ ≤ R ^ (3 * pqr.2.2) := by
        rw [norm_pow, norm_mul, norm_mul]
        calc (‖y 0‖ * ‖y 1‖ * ‖y 2‖) ^ pqr.2.2
            ≤ (R * R * R) ^ pqr.2.2 := pow_le_pow_left₀ (by positivity)
              (mul_le_mul (mul_le_mul (hyl 0) (hyl 1) (norm_nonneg _) (by linarith))
                (hyl 2) (norm_nonneg _) (by positivity)) _
          _ = R ^ (3 * pqr.2.2) := by rw [show R * R * R = R ^ 3 by ring, ← pow_mul]
      rw [norm_mul, norm_mul]
      calc ‖schurWeight pqr.1 pqr.2.1 pqr.2.2‖ * ‖(y 0 * y 1 * y 2) ^ pqr.2.2‖ *
            ‖gtChar pqr.1 pqr.2.1 (y 0) (y 1) (y 2)‖
          ≤ ‖schurWeight pqr.1 pqr.2.1 pqr.2.2‖ * R ^ (3 * pqr.2.2) *
            ((irrepDim pqr.1 pqr.2.1 : ℝ) * R ^ (pqr.1 + 2 * pqr.2.1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp3 (norm_nonneg _)) hgt
              (norm_nonneg _) (by positivity)
        _ = ‖schurWeight pqr.1 pqr.2.1 pqr.2.2‖ * (irrepDim pqr.1 pqr.2.1 : ℝ) *
            R ^ (pqr.1 + 2 * pqr.2.1 + 3 * pqr.2.2) := by rw [pow_add]; ring
  let seq : ℕ → Fin 3 → ℂ := fun n =>
    let ε : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    ![x 0 + ε, x 1 + 2 * ε, x 2 + 3 * ε]
  have hε_lim : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hseq_lim : Tendsto seq atTop (nhds x) := by
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · simpa [seq] using hε_lim.const_add (x 0)
    · simpa [seq] using (hε_lim.const_mul 2).const_add (x 1)
    · simpa [seq] using (hε_lim.const_mul 3).const_add (x 2)
  have hev : ∀ᶠ n : ℕ in atTop,
      Complex.exp (seq n 0 + seq n 1 + seq n 2) = rhs (seq n) := by
    filter_upwards [eventually_sub_ne_zero' (x 0 - x 1) 1 one_pos,
      eventually_sub_ne_zero' (x 0 - x 2) 2 (by norm_num),
      eventually_sub_ne_zero' (x 1 - x 2) 1 one_pos] with n h01 h02 h12
    have hVne : su3Vandermonde (seq n) ≠ 0 := by
      have hV : su3Vandermonde (seq n) =
          ((x 0 - x 1) - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) *
            ((x 0 - x 2) - ((2 / ((n : ℝ) + 1) : ℝ) : ℂ)) *
            ((x 1 - x 2) - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by
        unfold su3Vandermonde; dsimp [seq]; push_cast; ring
      rw [hV]; exact mul_ne_zero (mul_ne_zero h01 h02) h12
    have hm := exp_sum_eq_tsum_gtChar_mul_vand (seq n)
    rw [tsum_mul_right] at hm
    exact mul_right_cancel₀ hVne hm
  have hcontL : Continuous (fun y : Fin 3 → ℂ => Complex.exp (y 0 + y 1 + y 2)) :=
    Complex.continuous_exp.comp
      (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
  have hLlim : Tendsto (fun n => Complex.exp (seq n 0 + seq n 1 + seq n 2)) atTop
      (nhds (Complex.exp (x 0 + x 1 + x 2))) := (hcontL.tendsto x).comp hseq_lim
  have hRlim : Tendsto (fun n => rhs (seq n)) atTop (nhds (rhs x)) :=
    (hcontU.continuousAt (hU.mem_nhds hxU)).tendsto.comp hseq_lim
  exact tendsto_nhds_unique hLlim (hRlim.congr' (hev.mono fun _ h => h.symm))

/-! ### Part 3: Schur Averaging, Positive-Shift Hermitian Proof, and Cauchy–Binet -/

/-- Exact Schur-orthogonality averaging of `polyIrrepMat p q` over `(SU(3), su3Haar)`. -/
theorem integral_polyIrrepMat_trace (p q : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ∫ U : SU3, (polyIrrepMat p q (U.mat * A * U⁻¹.mat * B)).trace ∂su3Haar =
      (irrepDim p q : ℂ)⁻¹ * (polyIrrepMat p q A).trace * (polyIrrepMat p q B).trace := by
  let M : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ := polyIrrepMat p q A
  let N : Matrix (Fin (irrepDim p q)) (Fin (irrepDim p q)) ℂ := polyIrrepMat p q B
  have hrew : ∀ U : SU3,
      (polyIrrepMat p q (U.mat * A * U⁻¹.mat * B)).trace =
        ∑ i, ∑ k, (su3IrrepMat p q U * M * (su3IrrepMat p q U)ᴴ) i k * N k i := fun U => by
    rw [polyIrrepMat_mul, polyIrrepMat_mul, polyIrrepMat_mul, polyIrrepMat_su3, polyIrrepMat_su3,
      su3IrrepMat_inv]
    simp [M, N, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [hrew]
  have hcont : ∀ i k : Fin (irrepDim p q),
      Continuous fun U : SU3 => (su3IrrepMat p q U * M * (su3IrrepMat p q U)ᴴ) i k * N k i :=
    fun i k => by
      have hm : ∀ U : SU3, (su3IrrepMat p q U * M * (su3IrrepMat p q U)ᴴ) i k =
          ∑ a, ∑ b, su3IrrepMat p q U i a * M a b * star (su3IrrepMat p q U k b) := fun U => by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        exact Finset.sum_comm
      simp_rw [hm]
      refine (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_).mul
        continuous_const
      exact ((continuous_su3IrrepMat_entry p q i a).mul continuous_const).mul
        (continuous_star.comp (continuous_su3IrrepMat_entry p q k b))
  rw [integral_finsetSum _ fun i _ => integrable_su3_cont _ (continuous_finsetSum _ fun k _ =>
    hcont i k)]
  have hswap : (∑ i, ∫ U : SU3, ∑ k,
        (su3IrrepMat p q U * M * (su3IrrepMat p q U)ᴴ) i k * N k i ∂su3Haar) =
      ∑ i, ∑ k, (intertwineProj p q p q M i k) * N k i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_su3_cont _ (hcont i k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const]; rfl
  rw [hswap, intertwineProj_eq_smul_one p q M]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  have hdiag : (∑ i, ∑ k, if i = k then M.trace / (irrepDim p q : ℂ) * N k i else 0) =
      M.trace / (irrepDim p q : ℂ) * N.trace := by
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag]; ring

private theorem cauchyBinet_exp_det3 (x y : Fin 3 → ℂ) :
    ∑' pqr : ℕ × ℕ × ℕ,
        altPolyRing (pqr.1 + pqr.2.1 + pqr.2.2 + 2) (pqr.2.1 + pqr.2.2 + 1) pqr.2.2
            (x 0) (x 1) (x 2) *
          altPolyRing (pqr.1 + pqr.2.1 + pqr.2.2 + 2) (pqr.2.1 + pqr.2.2 + 1) pqr.2.2
            (y 0) (y 1) (y 2) /
          (((pqr.1 + pqr.2.1 + pqr.2.2 + 2).factorial : ℂ) *
            ((pqr.2.1 + pqr.2.2 + 1).factorial : ℂ) * (pqr.2.2.factorial : ℂ)) =
      Matrix.det (Matrix.of fun j k : Fin 3 => Complex.exp (x j * y k)) := by
  let F : ℕ × ℕ × ℕ → ℂ := fun l =>
    altPolyRing l.1 l.2.1 l.2.2 (x 0) (x 1) (x 2) *
      (y 0 ^ l.1 * y 1 ^ l.2.1 * y 2 ^ l.2.2) /
      ((l.1.factorial : ℂ) * (l.2.1.factorial : ℂ) * (l.2.2.factorial : ℂ))
  have hterm : ∀ j0 j1 j2 : Fin 3,
      HasSum (fun l : ℕ × ℕ × ℕ =>
        (x j0 ^ l.1 * x j1 ^ l.2.1 * x j2 ^ l.2.2) *
          (y 0 ^ l.1 * y 1 ^ l.2.1 * y 2 ^ l.2.2) /
          ((l.1.factorial : ℂ) * (l.2.1.factorial : ℂ) * (l.2.2.factorial : ℂ)))
        (Complex.exp (x j0 * y 0) * Complex.exp (x j1 * y 1) * Complex.exp (x j2 * y 2)) :=
    fun j0 j1 j2 =>
      (hasSum_nat3_factor
        (hasSum_pow_div_factorial_c (x j0 * y 0))
        (hasSum_pow_div_factorial_c (x j1 * y 1))
        (hasSum_pow_div_factorial_c (x j2 * y 2))
        (by simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖x j0 * y 0‖)
        (by simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖x j1 * y 1‖)
        (by simpa [norm_div, norm_pow] using
          Real.summable_pow_div_factorial ‖x j2 * y 2‖)).congr_fun
        fun l => by rw [mul_pow, mul_pow, mul_pow]; ring
  have hF_sum : HasSum F (Matrix.det (Matrix.of fun j k : Fin 3 => Complex.exp (x j * y k))) := by
    have hcomb := ((((((hterm 0 1 2).sub (hterm 0 2 1)).sub (hterm 1 0 2)).add
      (hterm 1 2 0)).add (hterm 2 0 1)).sub (hterm 2 1 0))
    have hsum_eq :
        (Complex.exp (x 0 * y 0) * Complex.exp (x 1 * y 1) * Complex.exp (x 2 * y 2) -
          Complex.exp (x 0 * y 0) * Complex.exp (x 2 * y 1) * Complex.exp (x 1 * y 2) -
          Complex.exp (x 1 * y 0) * Complex.exp (x 0 * y 1) * Complex.exp (x 2 * y 2) +
          Complex.exp (x 1 * y 0) * Complex.exp (x 2 * y 1) * Complex.exp (x 0 * y 2) +
          Complex.exp (x 2 * y 0) * Complex.exp (x 0 * y 1) * Complex.exp (x 1 * y 2) -
          Complex.exp (x 2 * y 0) * Complex.exp (x 1 * y 1) * Complex.exp (x 0 * y 2)) =
        Matrix.det (Matrix.of fun j k : Fin 3 => Complex.exp (x j * y k)) := by
      rw [Matrix.det_fin_three]; simp [Matrix.of_apply]; ring
    rw [← hsum_eq]
    exact hcomb.congr_fun fun l => by dsimp [F]; unfold altPolyRing; ring
  have horb := tsum_nat3_eq_tsum_orbit hF_sum.summable (fun l hl => by
    have h0 : altPolyRing l.1 l.2.1 l.2.2 (x 0) (x 1) (x 2) = 0 := by
      unfold altPolyRing; rcases hl with h | h | h <;> rw [h] <;> ring
    dsimp [F]; rw [h0, zero_mul, zero_div])
  rw [← hF_sum.tsum_eq, horb]
  refine tsum_congr fun ⟨p, q, r⟩ => ?_
  simp only [Fin.sum_univ_six, perm6, domTriple, F, altPolyRing]
  ring

private theorem su3HCIZ_formula_real (t : ℝ) (a b : Fin 3 → ℝ) :
    ((t : ℂ) ^ 3 * su3Vandermonde (fun i => (a i : ℂ)) * su3Vandermonde (fun i => (b i : ℂ)) *
        su3HCIZ (t : ℂ) (fun i => (a i : ℂ)) (fun i => (b i : ℂ))) =
      2 * su3HCIZDet (t : ℂ) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) := by
  have hpos_case : ∀ b' : Fin 3 → ℝ, (∀ i : Fin 3, 0 < b' i) →
      (t : ℂ) ^ 3 * su3Vandermonde (fun i => (a i : ℂ)) * su3Vandermonde (fun i => (b' i : ℂ)) *
          su3HCIZ (t : ℂ) (fun i => (a i : ℂ)) (fun i => (b' i : ℂ)) =
        2 * su3HCIZDet (t : ℂ) (fun i => (a i : ℂ)) (fun i => (b' i : ℂ)) := by
    intro b' hb'
    let S : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i => (Real.sqrt (b' i) : ℂ)
    let Da : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i => ((t * a i : ℝ) : ℂ)
    let Db : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i => (b' i : ℂ)
    have hSS : S * S = Db := by
      ext i j; simp only [S, Db, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs
      · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hb' i).le]
      · rfl
    have hSherm : Sᴴ = S := by
      ext i j; simp only [S, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    let H : SU3 → Matrix (Fin 3) (Fin 3) ℂ := fun U => S * U.mat * Da * U.matᴴ * S
    have hH_herm : ∀ U : SU3, (H U).IsHermitian := fun U => by
      rw [Matrix.IsHermitian]
      dsimp [H]
      have hDaH : Daᴴ = Da := by
        ext i j; simp only [Da, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp only [Matrix.conjTranspose_mul, hSherm, hDaH, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hH_tr : ∀ U : SU3, (H U).trace =
        (t : ℂ) * (U.mat * Matrix.diagonal (fun i => (a i : ℂ)) * U⁻¹.mat * Db).trace :=
      fun U => by
        dsimp [H]
        have hcyc : (S * U.mat * Da * U.matᴴ * S).trace =
            (U.mat * Da * U.matᴴ * (S * S)).trace := by
          rw [show S * U.mat * Da * U.matᴴ * S = S * (U.mat * Da * U.matᴴ * S) by
            simp [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
        rw [hcyc, hSS, SU3.mat_inv]
        have hDa_smul : Da = (t : ℂ) • Matrix.diagonal (fun i => (a i : ℂ)) := by
          ext i j; simp [Da, Matrix.diagonal_apply]
        rw [hDa_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul]
    have hH_det : ∀ U : SU3, (H U).det =
        (t : ℂ) ^ 3 * ((a 0 : ℂ) * a 1 * a 2) * ((b' 0 : ℂ) * b' 1 * b' 2) := fun U => by
      dsimp [H]
      simp only [Matrix.det_mul, Matrix.det_conjTranspose, U.det_eq_one, star_one, mul_one]
      have hSd : S.det * S.det = Db.det := by rw [← Matrix.det_mul, hSS]
      rw [show S.det * Da.det * S.det = Da.det * (S.det * S.det) by ring, hSd]
      simp only [Da, Db, Matrix.det_diagonal, Fin.prod_univ_three, Complex.ofReal_mul]; ring
    let R3 : ℝ := max 1 (3 * (∑ i : Fin 3, b' i) * (∑ j : Fin 3, |t * a j|))
    have hR3_1 : 1 ≤ R3 := le_max_left _ _
    have heig_le : ∀ (U : SU3) (i : Fin 3), ‖((hH_herm U).eigenvalues i : ℂ)‖ ≤ R3 := by
      intro U i
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hval := (hH_herm U).eigenvalues_eq i
      let v := (hH_herm U).eigenvectorBasis i
      have hv_norm : ∑ k : Fin 3, ‖v k‖ ^ 2 = 1 := by
        have ho := (hH_herm U).eigenvectorBasis.orthonormal.1 i
        have h := congrArg (fun x : ℝ => x ^ 2) ho
        rw [one_pow, EuclideanSpace.norm_sq_eq] at h
        exact h
      have hv_le : ∀ k : Fin 3, ‖v k‖ ≤ 1 := fun k => by
        have hle := Finset.single_le_sum (fun m _ => sq_nonneg ‖v m‖) (Finset.mem_univ k)
        rw [hv_norm] at hle; nlinarith [norm_nonneg (v k)]
      have hH_bd : ∀ k l : Fin 3, ‖H U k l‖ ≤
          Real.sqrt (b' k) * Real.sqrt (b' l) * (∑ j : Fin 3, |t * a j|) := fun k l => by
        have hent : H U k l = (Real.sqrt (b' k) : ℂ) * (Real.sqrt (b' l) : ℂ) *
            ∑ j : Fin 3, U.mat k j * ((t * a j : ℝ) : ℂ) * star (U.mat l j) := by
          simp only [H, S, Da, Matrix.mul_apply, Matrix.diagonal_apply,
            Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_eq_single l]
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte]
              rw [Finset.sum_eq_single k]
              · simp only [↓reduceIte]; ring
              · intro m _ hm; simp [hm.symm]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            · intro m _ hm; exact Finset.sum_eq_zero fun _ _ => by simp [hm]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro m _ hm; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hm]
          · intro hl; exact absurd (Finset.mem_univ l) hl
        rw [hent, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (abs_nonneg _) (norm_su3_entry_le_one U k j))
          (norm_nonneg _)).trans
          (mul_le_of_le_one_right (abs_nonneg _) (norm_su3_entry_le_one U l j))
      have hre_bd : |(hH_herm U).eigenvalues i| ≤
          ∑ k : Fin 3, ∑ l : Fin 3, ‖H U k l‖ := by
        rw [hval]
        calc |RCLike.re (dotProduct (star ⇑v) (H U *ᵥ ⇑v))|
            ≤ ‖dotProduct (star ⇑v) (H U *ᵥ ⇑v)‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ k : Fin 3, ∑ l : Fin 3, ‖star (v k) * H U k l * v l‖ := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
          _ ≤ ∑ k : Fin 3, ∑ l : Fin 3, ‖H U k l‖ := by
              refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
              rw [norm_mul, norm_mul, norm_star]
              exact (mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_left (norm_nonneg _) (hv_le k)) (norm_nonneg _)).trans
                (mul_le_of_le_one_right (norm_nonneg _) (hv_le l))
      have hsq_sum : (∑ k : Fin 3, Real.sqrt (b' k)) ^ 2 ≤ 3 * ∑ k : Fin 3, b' k := by
        have hb0 := (hb' 0).le; have hb1 := (hb' 1).le; have hb2 := (hb' 2).le
        have h0 := Real.sq_sqrt hb0; have h1 := Real.sq_sqrt hb1; have h2 := Real.sq_sqrt hb2
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (Real.sqrt (b' 0) - Real.sqrt (b' 1)),
          sq_nonneg (Real.sqrt (b' 0) - Real.sqrt (b' 2)),
          sq_nonneg (Real.sqrt (b' 1) - Real.sqrt (b' 2))]
      calc |(hH_herm U).eigenvalues i|
          ≤ ∑ k : Fin 3, ∑ l : Fin 3,
              Real.sqrt (b' k) * Real.sqrt (b' l) * (∑ j : Fin 3, |t * a j|) :=
            hre_bd.trans (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hH_bd k l)
        _ = (∑ k : Fin 3, Real.sqrt (b' k)) ^ 2 * (∑ j : Fin 3, |t * a j|) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul, ← sq]
        _ ≤ (3 * ∑ k : Fin 3, b' k) * (∑ j : Fin 3, |t * a j|) :=
            mul_le_mul_of_nonneg_right hsq_sum (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ ≤ R3 := le_max_right _ _
    have hterm_eq : ∀ (U : SU3) (pqr : ℕ × ℕ × ℕ),
        schurWeight pqr.1 pqr.2.1 pqr.2.2 *
            (((hH_herm U).eigenvalues 0 : ℂ) * (hH_herm U).eigenvalues 1 *
              (hH_herm U).eigenvalues 2) ^ pqr.2.2 *
            gtChar pqr.1 pqr.2.1 (((hH_herm U).eigenvalues 0 : ℝ) : ℂ)
              (((hH_herm U).eigenvalues 1 : ℝ) : ℂ) (((hH_herm U).eigenvalues 2 : ℝ) : ℂ) =
          schurWeight pqr.1 pqr.2.1 pqr.2.2 *
            ((t : ℂ) ^ 3 * ((a 0 : ℂ) * a 1 * a 2) * ((b' 0 : ℂ) * b' 1 * b' 2)) ^ pqr.2.2 *
            (polyIrrepMat pqr.1 pqr.2.1 (U.mat * Da * U⁻¹.mat * Db)).trace := fun U pqr => by
      have hd : ((hH_herm U).eigenvalues 0 : ℂ) * (hH_herm U).eigenvalues 1 *
            (hH_herm U).eigenvalues 2 = (H U).det := by
        have hds := congrArg Matrix.det (hH_herm U).spectral_theorem
        simp only [Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_diagonal,
          Fin.prod_univ_three, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] at hds
        have hu := Matrix.mem_unitaryGroup_iff.mp (hH_herm U).eigenvectorUnitary.2
        have hdetu : ((hH_herm U).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ).det *
            (star (hH_herm U).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := by
          rw [← Matrix.det_mul, hu, Matrix.det_one]
        rw [hds]
        linear_combination -(((hH_herm U).eigenvalues 0 : ℂ) * (hH_herm U).eigenvalues 1 *
          (hH_herm U).eigenvalues 2) * hdetu
      have hcyc_tr : (polyIrrepMat pqr.1 pqr.2.1 (H U)).trace =
          (polyIrrepMat pqr.1 pqr.2.1 (U.mat * Da * U⁻¹.mat * Db)).trace := by
        dsimp [H]
        have hcyc : polyIrrepMat pqr.1 pqr.2.1 (S * U.mat * Da * U.matᴴ * S) =
            polyIrrepMat pqr.1 pqr.2.1 S *
              polyIrrepMat pqr.1 pqr.2.1 (U.mat * Da * U.matᴴ * S) := by
          rw [← polyIrrepMat_mul]; congr 1; simp [Matrix.mul_assoc]
        rw [hcyc, Matrix.trace_mul_comm, ← polyIrrepMat_mul]
        congr 2
        calc U.mat * Da * U.matᴴ * S * S = U.mat * Da * U.matᴴ * (S * S) := by
              simp [Matrix.mul_assoc]
          _ = U.mat * Da * U⁻¹.mat * Db := by rw [hSS, SU3.mat_inv]
      have hspec_tr : (polyIrrepMat pqr.1 pqr.2.1 (H U)).trace =
          gtChar pqr.1 pqr.2.1 (((hH_herm U).eigenvalues 0 : ℝ) : ℂ)
            (((hH_herm U).eigenvalues 1 : ℝ) : ℂ) (((hH_herm U).eigenvalues 2 : ℝ) : ℂ) :=
        polyIrrepMat_trace_of_isHermitian pqr.1 pqr.2.1 (hH_herm U)
      rw [hd, hH_det U, ← hcyc_tr, hspec_tr]
    have hcont_term : ∀ pqr : ℕ × ℕ × ℕ, Continuous fun U : SU3 =>
        schurWeight pqr.1 pqr.2.1 pqr.2.2 *
          ((t : ℂ) ^ 3 * ((a 0 : ℂ) * a 1 * a 2) * ((b' 0 : ℂ) * b' 1 * b' 2)) ^ pqr.2.2 *
          (polyIrrepMat pqr.1 pqr.2.1 (U.mat * Da * U⁻¹.mat * Db)).trace := fun pqr => by
      refine continuous_const.mul ?_
      have hr : (fun U : SU3 => (polyIrrepMat pqr.1 pqr.2.1 (U.mat * Da * U⁻¹.mat * Db)).trace) =
          fun U => ∑ i, ∑ k,
            (su3IrrepMat pqr.1 pqr.2.1 U * polyIrrepMat pqr.1 pqr.2.1 Da *
              (su3IrrepMat pqr.1 pqr.2.1 U)ᴴ) i k * polyIrrepMat pqr.1 pqr.2.1 Db k i := by
        ext U
        rw [polyIrrepMat_mul, polyIrrepMat_mul, polyIrrepMat_mul, polyIrrepMat_su3,
          polyIrrepMat_su3, su3IrrepMat_inv]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [hr]
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
      have hm : ∀ U : SU3,
            (su3IrrepMat pqr.1 pqr.2.1 U * polyIrrepMat pqr.1 pqr.2.1 Da *
              (su3IrrepMat pqr.1 pqr.2.1 U)ᴴ) i k =
          ∑ m, ∑ n, su3IrrepMat pqr.1 pqr.2.1 U i m *
            polyIrrepMat pqr.1 pqr.2.1 Da m n * star (su3IrrepMat pqr.1 pqr.2.1 U k n) :=
        fun U => by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
          exact Finset.sum_comm
      simp_rw [hm]
      exact (continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ =>
        ((continuous_su3IrrepMat_entry pqr.1 pqr.2.1 i m).mul continuous_const).mul
          (continuous_star.comp (continuous_su3IrrepMat_entry pqr.1 pqr.2.1 k n))).mul
        continuous_const
    have hbd_term : ∀ (pqr : ℕ × ℕ × ℕ) (U : SU3),
        ‖schurWeight pqr.1 pqr.2.1 pqr.2.2 *
          ((t : ℂ) ^ 3 * ((a 0 : ℂ) * a 1 * a 2) * ((b' 0 : ℂ) * b' 1 * b' 2)) ^ pqr.2.2 *
          (polyIrrepMat pqr.1 pqr.2.1 (U.mat * Da * U⁻¹.mat * Db)).trace‖ ≤
        ‖schurWeight pqr.1 pqr.2.1 pqr.2.2‖ * (irrepDim pqr.1 pqr.2.1 : ℝ) *
          R3 ^ (pqr.1 + 2 * pqr.2.1 + 3 * pqr.2.2) := fun pqr U => by
      rw [← hterm_eq U pqr]
      have hgt := norm_gtChar_le pqr.1 pqr.2.1 (fun i => ((hH_herm U).eigenvalues i : ℂ))
        (by linarith) (heig_le U)
      have hp3 : ‖(((hH_herm U).eigenvalues 0 : ℂ) * (hH_herm U).eigenvalues 1 *
          (hH_herm U).eigenvalues 2) ^ pqr.2.2‖ ≤ R3 ^ (3 * pqr.2.2) := by
        calc ‖(((hH_herm U).eigenvalues 0 : ℂ) * (hH_herm U).eigenvalues 1 *
                (hH_herm U).eigenvalues 2) ^ pqr.2.2‖
            = (‖((hH_herm U).eigenvalues 0 : ℂ)‖ * ‖((hH_herm U).eigenvalues 1 : ℂ)‖ *
                ‖((hH_herm U).eigenvalues 2 : ℂ)‖) ^ pqr.2.2 := by rw [norm_pow, norm_mul, norm_mul]
          _ ≤ (R3 * R3 * R3) ^ pqr.2.2 := pow_le_pow_left₀ (by positivity)
              (mul_le_mul (mul_le_mul (heig_le U 0) (heig_le U 1) (norm_nonneg _) (by linarith))
                (heig_le U 2) (norm_nonneg _) (by positivity)) _
          _ = R3 ^ (3 * pqr.2.2) := by rw [show R3 * R3 * R3 = R3 ^ 3 by ring, ← pow_mul]
      rw [norm_mul, norm_mul]
      calc ‖schurWeight pqr.1 pqr.2.1 pqr.2.2‖ *
              ‖(((hH_herm U).eigenvalues 0 : ℂ) * (hH_herm U).eigenvalues 1 *
                (hH_herm U).eigenvalues 2) ^ pqr.2.2‖ *
              ‖gtChar pqr.1 pqr.2.1 (((hH_herm U).eigenvalues 0 : ℝ) : ℂ)
                (((hH_herm U).eigenvalues 1 : ℝ) : ℂ) (((hH_herm U).eigenvalues 2 : ℝ) : ℂ)‖
          ≤ ‖schurWeight pqr.1 pqr.2.1 pqr.2.2‖ * R3 ^ (3 * pqr.2.2) *
            ((irrepDim pqr.1 pqr.2.1 : ℝ) * R3 ^ (pqr.1 + 2 * pqr.2.1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp3 (norm_nonneg _)) hgt
              (norm_nonneg _) (by positivity)
        _ = ‖schurWeight pqr.1 pqr.2.1 pqr.2.2‖ * (irrepDim pqr.1 pqr.2.1 : ℝ) *
            R3 ^ (pqr.1 + 2 * pqr.2.1 + 3 * pqr.2.2) := by rw [pow_add]; ring
    have hHCIZ_tsum : su3HCIZ (t : ℂ) (fun i => (a i : ℂ)) (fun i => (b' i : ℂ)) =
        ∑' pqr : ℕ × ℕ × ℕ,
          schurWeight pqr.1 pqr.2.1 pqr.2.2 * (irrepDim pqr.1 pqr.2.1 : ℂ)⁻¹ *
            ((t : ℂ) ^ 3 * ((a 0 : ℂ) * a 1 * a 2) * ((b' 0 : ℂ) * b' 1 * b' 2)) ^ pqr.2.2 *
            gtChar pqr.1 pqr.2.1 ((t * a 0 : ℝ) : ℂ) ((t * a 1 : ℝ) : ℂ) ((t * a 2 : ℝ) : ℂ) *
            gtChar pqr.1 pqr.2.1 (b' 0 : ℂ) (b' 1 : ℂ) (b' 2 : ℂ) := by
      have hexp : ∀ U : SU3,
          Complex.exp ((t : ℂ) * (U.mat * Matrix.diagonal (fun i => (a i : ℂ)) * U⁻¹.mat *
            Matrix.diagonal (fun i => (b' i : ℂ))).trace) =
          ∑' pqr : ℕ × ℕ × ℕ,
            schurWeight pqr.1 pqr.2.1 pqr.2.2 *
              ((t : ℂ) ^ 3 * ((a 0 : ℂ) * a 1 * a 2) * ((b' 0 : ℂ) * b' 1 * b' 2)) ^ pqr.2.2 *
              (polyIrrepMat pqr.1 pqr.2.1 (U.mat * Da * U⁻¹.mat * Db)).trace := fun U => by
        rw [← hH_tr U]
        have htr_eig : (H U).trace = ((hH_herm U).eigenvalues 0 : ℂ) +
            (hH_herm U).eigenvalues 1 + (hH_herm U).eigenvalues 2 := by
          have hs := congrArg Matrix.trace (hH_herm U).spectral_theorem
          simp only [Unitary.conjStarAlgAut_apply, Function.comp_def,
            RCLike.ofReal_eq_complex_ofReal] at hs
          rw [hs, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
            show star ((hH_herm U).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) *
              ((hH_herm U).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ) = 1 from
              Matrix.mem_unitaryGroup_iff'.mp (hH_herm U).eigenvectorUnitary.2,
            Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_three]
        rw [htr_eig, exp_sum_eq_tsum_gtChar (fun i => (((hH_herm U).eigenvalues i : ℝ) : ℂ))]
        exact tsum_congr fun pqr => hterm_eq U pqr
      let dom : ℕ × ℕ × ℕ → ℝ := fun pqr =>
        ‖schurWeight pqr.1 pqr.2.1 pqr.2.2‖ * (irrepDim pqr.1 pqr.2.1 : ℝ) *
          R3 ^ (pqr.1 + 2 * pqr.2.1 + 3 * pqr.2.2)
      have hdom_sum : Summable dom := tsum_schur_norm_summable R3 hR3_1
      unfold su3HCIZ
      simp_rw [hexp]
      rw [integral_tsum (fun pqr => (hcont_term pqr).aestronglyMeasurable)
        (by
          refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' pqr, dom pqr))
            ENNReal.ofReal_ne_top ?_
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp [dom]; positivity) hdom_sum]
          refine tsum_le_tsum fun pqr => ?_
          calc ∫⁻ U : SU3, ‖schurWeight pqr.1 pqr.2.1 pqr.2.2 *
                  ((t : ℂ) ^ 3 * ((a 0 : ℂ) * a 1 * a 2) * ((b' 0 : ℂ) * b' 1 * b' 2)) ^ pqr.2.2 *
                  (polyIrrepMat pqr.1 pqr.2.1 (U.mat * Da * U⁻¹.mat * Db)).trace‖ₑ ∂su3Haar
              ≤ ∫⁻ _U : SU3, ENNReal.ofReal (dom pqr) ∂su3Haar :=
                lintegral_mono fun U => by
                  rw [← ofReal_norm]
                  exact ENNReal.ofReal_le_ofReal (hbd_term pqr U)
            _ = ENNReal.ofReal (dom pqr) := by simp)]
      refine tsum_congr fun pqr => ?_
      rw [integral_const_mul, integral_polyIrrepMat_trace, polyIrrepMat_diagonal_trace,
        polyIrrepMat_diagonal_trace]
      ring
    have hdet_eq : su3HCIZDet (t : ℂ) (fun i => (a i : ℂ)) (fun i => (b' i : ℂ)) =
        Matrix.det (Matrix.of fun j k : Fin 3 =>
          Complex.exp (((t * a j : ℝ) : ℂ) * (b' k : ℂ))) := by
      unfold su3HCIZDet; congr 1; ext j k; simp [mul_assoc]
    rw [hHCIZ_tsum, ← tsum_mul_left, hdet_eq]
    rw [← cauchyBinet_exp_det3 (fun i => ((t * a i : ℝ) : ℂ)) (fun i => (b' i : ℂ))]
    rw [← tsum_mul_left]
    refine tsum_congr fun ⟨p, q, r⟩ => ?_
    have hd_ne : (irrepDim p q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos p q).ne'
    have hV_ta : su3Vandermonde (fun i => ((t * a i : ℝ) : ℂ)) =
        (t : ℂ) ^ 3 * su3Vandermonde (fun i => (a i : ℂ)) := by
      unfold su3Vandermonde; push_cast; ring
    have hgt1 : gtChar p q ((t * a 0 : ℝ) : ℂ) ((t * a 1 : ℝ) : ℂ) ((t * a 2 : ℝ) : ℂ) *
          su3Vandermonde (fun i => ((t * a i : ℝ) : ℂ)) *
          (((t * a 0 : ℝ) : ℂ) * ((t * a 1 : ℝ) : ℂ) * ((t * a 2 : ℝ) : ℂ)) ^ r =
        altPolyRing (p + q + r + 2) (q + r + 1) r ((t * a 0 : ℝ) : ℂ) ((t * a 1 : ℝ) : ℂ)
          ((t * a 2 : ℝ) : ℂ) := by
      rw [su3Vandermonde_eq_altPolyRing, gtChar_mul_altPolyRing]
      unfold altPolyRing
      simp only [pow_zero, mul_one, show p + q + r + 2 = (p + q + 2) + r by omega,
        show q + r + 1 = (q + 1) + r by omega, pow_add]; ring
    have hgt2 : gtChar p q (b' 0 : ℂ) (b' 1 : ℂ) (b' 2 : ℂ) *
          su3Vandermonde (fun i => (b' i : ℂ)) * ((b' 0 : ℂ) * b' 1 * b' 2) ^ r =
        altPolyRing (p + q + r + 2) (q + r + 1) r (b' 0 : ℂ) (b' 1 : ℂ) (b' 2 : ℂ) := by
      rw [su3Vandermonde_eq_altPolyRing, gtChar_mul_altPolyRing]
      unfold altPolyRing
      simp only [pow_zero, mul_one, show p + q + r + 2 = (p + q + 2) + r by omega,
        show q + r + 1 = (q + 1) + r by omega, pow_add]; ring
    rw [← hgt1, ← hgt2, hV_ta]; unfold schurWeight
    push_cast; field_simp [hd_ne]; ring
  let c : ℝ := 1 + |b 0| + |b 1| + |b 2|
  let b' : Fin 3 → ℝ := fun i => b i + c
  have hb'_pos : ∀ i : Fin 3, 0 < b' i := fun i => by
    dsimp [b', c]
    fin_cases i
    · change 0 < b 0 + (1 + |b 0| + |b 1| + |b 2|)
      linarith [neg_abs_le (b 0), abs_nonneg (b 1), abs_nonneg (b 2)]
    · change 0 < b 1 + (1 + |b 0| + |b 1| + |b 2|)
      linarith [neg_abs_le (b 1), abs_nonneg (b 0), abs_nonneg (b 2)]
    · change 0 < b 2 + (1 + |b 0| + |b 1| + |b 2|)
      linarith [neg_abs_le (b 2), abs_nonneg (b 0), abs_nonneg (b 1)]
  have hshift := hpos_case b' hb'_pos
  have hVb : su3Vandermonde (fun i => (b' i : ℂ)) = su3Vandermonde (fun i => (b i : ℂ)) := by
    unfold su3Vandermonde; dsimp [b']; push_cast; ring
  let fac : ℂ := Complex.exp ((t : ℂ) * (c : ℂ) * ((a 0 : ℂ) + a 1 + a 2))
  have hfac_ne : fac ≠ 0 := Complex.exp_ne_zero _
  have hHCIZ_shift : su3HCIZ (t : ℂ) (fun i => (a i : ℂ)) (fun i => (b' i : ℂ)) =
      fac * su3HCIZ (t : ℂ) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) := by
    unfold su3HCIZ; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have htr : (U.mat * Matrix.diagonal (fun i => (a i : ℂ)) * U⁻¹.mat *
          Matrix.diagonal (fun i => (b' i : ℂ))).trace =
        (U.mat * Matrix.diagonal (fun i => (a i : ℂ)) * U⁻¹.mat *
          Matrix.diagonal (fun i => (b i : ℂ))).trace + (c : ℂ) * ((a 0 : ℂ) + a 1 + a 2) := by
      have hd : Matrix.diagonal (fun i => (b' i : ℂ)) =
          Matrix.diagonal (fun i => (b i : ℂ)) + (c : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        ext i j; simp only [b', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.diagonal_apply, Matrix.one_apply, Complex.ofReal_add]
        split_ifs <;> ring
      rw [hd, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        smul_eq_mul]
      congr 2
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, SU3.mat_inv,
        show U.matᴴ * U.mat = 1 from U.conjTranspose_mul_self, Matrix.one_mul,
        Matrix.trace_diagonal, Fin.sum_univ_three]
    change Complex.exp ((t : ℂ) * (U.mat * Matrix.diagonal (fun i => (a i : ℂ)) * U⁻¹.mat *
          Matrix.diagonal (fun i => (b' i : ℂ))).trace) =
      fac * Complex.exp ((t : ℂ) * (U.mat * Matrix.diagonal (fun i => (a i : ℂ)) * U⁻¹.mat *
          Matrix.diagonal (fun i => (b i : ℂ))).trace)
    rw [htr, mul_add, Complex.exp_add, mul_comm]; congr 2; ring
  have hdet_shift : su3HCIZDet (t : ℂ) (fun i => (a i : ℂ)) (fun i => (b' i : ℂ)) =
      fac * su3HCIZDet (t : ℂ) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) := by
    unfold su3HCIZDet; rw [Matrix.det_fin_three, Matrix.det_fin_three]
    have he : ∀ j k : Fin 3, Complex.exp ((t : ℂ) * (a j : ℂ) * (b' k : ℂ)) =
        Complex.exp ((t : ℂ) * (c : ℂ) * (a j : ℂ)) *
          Complex.exp ((t : ℂ) * (a j : ℂ) * (b k : ℂ)) := fun j k => by
      rw [← Complex.exp_add]; congr 1; dsimp [b']; push_cast; ring
    have hf : Complex.exp ((t : ℂ) * (c : ℂ) * (a 0 : ℂ)) *
        Complex.exp ((t : ℂ) * (c : ℂ) * (a 1 : ℂ)) *
        Complex.exp ((t : ℂ) * (c : ℂ) * (a 2 : ℂ)) = fac := by
      rw [← Complex.exp_add, ← Complex.exp_add]; dsimp [fac]; congr 1; ring
    simp only [Matrix.of_apply, he]; linear_combination
      (Complex.exp ((t : ℂ) * (a 0 : ℂ) * (b 0 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 1 : ℂ) * (b 1 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 2 : ℂ) * (b 2 : ℂ)) -
        Complex.exp ((t : ℂ) * (a 0 : ℂ) * (b 0 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 1 : ℂ) * (b 2 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 2 : ℂ) * (b 1 : ℂ)) -
        Complex.exp ((t : ℂ) * (a 0 : ℂ) * (b 1 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 1 : ℂ) * (b 0 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 2 : ℂ) * (b 2 : ℂ)) +
        Complex.exp ((t : ℂ) * (a 0 : ℂ) * (b 1 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 1 : ℂ) * (b 2 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 2 : ℂ) * (b 0 : ℂ)) +
        Complex.exp ((t : ℂ) * (a 0 : ℂ) * (b 2 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 1 : ℂ) * (b 0 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 2 : ℂ) * (b 1 : ℂ)) -
        Complex.exp ((t : ℂ) * (a 0 : ℂ) * (b 2 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 1 : ℂ) * (b 1 : ℂ)) *
          Complex.exp ((t : ℂ) * (a 2 : ℂ) * (b 0 : ℂ))) * hf
  rw [hVb, hHCIZ_shift, hdet_shift] at hshift
  exact mul_left_cancel₀ hfac_ne (by linear_combination hshift)

/-! ### Part 4: Holomorphic Continuation to All Complex Parameters -/

private theorem entire_eq_zero_of_eq_zero_on_real {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hR : ∀ x : ℝ, f (x : ℂ) = 0) : ∀ z : ℂ, f z = 0 := by
  have hanal : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    rcases hV with ⟨W, hW_open, h0W, hWV⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
    refine ⟨((ε / 2 : ℝ) : ℂ), hWV ⟨hball ?_, ?_⟩, hR (ε / 2)⟩
    · rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]; linarith
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith
  intro z
  exact hanal.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ z)

private theorem hasDerivAt_integral_exp_linear {c d : SU3 → ℂ}
    (hc : Continuous c) (hd : Continuous d) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ U : SU3, Complex.exp (c U * z + d U) ∂su3Haar)
      (∫ U : SU3, c U * Complex.exp (c U * z₀ + d U) ∂su3Haar) z₀ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  let M : ℝ := max C 0
  let B : ℝ := max C 0 * Real.exp (max C 0 * (‖z₀‖ + 1) + max D 0)
  have hF_cont : ∀ z : ℂ, Continuous fun U : SU3 => Complex.exp (c U * z + d U) :=
    fun z => Complex.continuous_exp.comp ((hc.mul continuous_const).add hd)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
    (F' := fun z U => c U * Complex.exp (c U * z + d U))
    (Filter.Eventually.of_forall fun z => (hF_cont z).aestronglyMeasurable)
    (integrable_su3_cont _ (hF_cont z₀))
    (hc.mul (hF_cont z₀)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U z hz => ?_)
    (integrable_const B)
    (Filter.Eventually.of_forall fun U z _ => ?_)).2
  · have hcU : ‖c U‖ ≤ M := (hC U (Set.mem_univ U)).trans (le_max_left _ _)
    have hdU : ‖d U‖ ≤ max D 0 := (hD U (Set.mem_univ U)).trans (le_max_left _ _)
    have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hd1 : dist z z₀ < 1 := Metric.mem_ball.mp hz
      rw [dist_eq_norm] at hd1; linarith [norm_sub_norm_le z z₀]
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul hcU (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (le_max_right _ _)
    calc (c U * z + d U).re ≤ ‖c U * z + d U‖ := Complex.re_le_norm _
      _ ≤ ‖c U‖ * ‖z‖ + ‖d U‖ := by
          simpa [norm_mul] using norm_add_le (c U * z) (d U)
      _ ≤ M * (‖z₀‖ + 1) + max D 0 :=
          add_le_add (mul_le_mul hcU hz_le (norm_nonneg _) (le_max_right _ _)) hdU
  · have hlin : HasDerivAt (fun w : ℂ => c U * w + d U) (c U) z := by
      simpa using ((hasDerivAt_id z).const_mul (c U)).add_const (d U)
    simpa [mul_comm] using hlin.cexp

private theorem differentiable_integral_exp_linear {c d : SU3 → ℂ}
    (hc : Continuous c) (hd : Continuous d) :
    Differentiable ℂ fun z : ℂ => ∫ U : SU3, Complex.exp (c U * z + d U) ∂su3Haar :=
  fun z₀ => (hasDerivAt_integral_exp_linear hc hd z₀).differentiableAt

private theorem differentiable_su3HCIZ_t (a b : Fin 3 → ℂ) :
    Differentiable ℂ fun t : ℂ => su3HCIZ t a b := by
  have heq : (fun t : ℂ => su3HCIZ t a b) = fun t => ∫ U : SU3,
      Complex.exp ((U.mat * Matrix.diagonal a * U⁻¹.mat * Matrix.diagonal b).trace * t + 0)
        ∂su3Haar := by
    ext t; unfold su3HCIZ; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; congr 1; ring
  rw [heq]
  exact differentiable_integral_exp_linear (continuous_su3HCIZ_trace a b) continuous_const

private theorem differentiable_su3HCIZ_a (t : ℂ) (a b : Fin 3 → ℂ) (k : Fin 3) :
    Differentiable ℂ fun z : ℂ => su3HCIZ t (Function.update a k z) b := by
  let c : SU3 → ℂ := fun U => t * ∑ i : Fin 3, U.mat i k * star (U.mat i k) * b i
  let d : SU3 → ℂ := fun U =>
    t * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase k, U.mat i j * star (U.mat i j) * a j * b i
  have he : ∀ i j : Fin 3, Continuous fun U : SU3 => U.mat i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp SU3.continuous_mat)
  have hc : Continuous c := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    ((he i k).mul (continuous_star.comp (he i k))).mul continuous_const)
  have hd : Continuous d := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      (((he i j).mul (continuous_star.comp (he i j))).mul continuous_const).mul continuous_const)
  have heq : (fun z : ℂ => su3HCIZ t (Function.update a k z) b) =
      fun z => ∫ U : SU3, Complex.exp (c U * z + d U) ∂su3Haar := by
    ext z; unfold su3HCIZ; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; congr 1; rw [su3HCIZ_trace_eq]
    have hsp : (∑ i : Fin 3, ∑ j : Fin 3,
          U.mat i j * star (U.mat i j) * Function.update a k z j * b i) =
        (∑ i : Fin 3, U.mat i k * star (U.mat i k) * b i) * z +
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase k,
          U.mat i j * star (U.mat i j) * a j * b i := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      have hrest : ∑ j ∈ Finset.univ.erase k,
          U.mat i j * star (U.mat i j) * Function.update a k z j * b i =
        ∑ j ∈ Finset.univ.erase k, U.mat i j * star (U.mat i j) * a j * b i :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest]; ring
    rw [hsp]; dsimp [c, d]; ring
  rw [heq]; exact differentiable_integral_exp_linear hc hd

private theorem differentiable_su3HCIZ_b (t : ℂ) (a b : Fin 3 → ℂ) (k : Fin 3) :
    Differentiable ℂ fun z : ℂ => su3HCIZ t a (Function.update b k z) := by
  let c : SU3 → ℂ := fun U => t * ∑ j : Fin 3, U.mat k j * star (U.mat k j) * a j
  let d : SU3 → ℂ := fun U =>
    t * ∑ i ∈ Finset.univ.erase k, ∑ j : Fin 3, U.mat i j * star (U.mat i j) * a j * b i
  have he : ∀ i j : Fin 3, Continuous fun U : SU3 => U.mat i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp SU3.continuous_mat)
  have hc : Continuous c := continuous_const.mul (continuous_finsetSum _ fun j _ =>
    ((he k j).mul (continuous_star.comp (he k j))).mul continuous_const)
  have hd : Continuous d := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      (((he i j).mul (continuous_star.comp (he i j))).mul continuous_const).mul continuous_const)
  have heq : (fun z : ℂ => su3HCIZ t a (Function.update b k z)) =
      fun z => ∫ U : SU3, Complex.exp (c U * z + d U) ∂su3Haar := by
    ext z; unfold su3HCIZ; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; congr 1; rw [su3HCIZ_trace_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrest : ∑ i ∈ Finset.univ.erase k, ∑ j : Fin 3,
          U.mat i j * star (U.mat i j) * a j * Function.update b k z i =
        ∑ i ∈ Finset.univ.erase k, ∑ j : Fin 3, U.mat i j * star (U.mat i j) * a j * b i :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Function.update_self, hrest]; dsimp [c, d]
    rw [← Finset.sum_mul]; ring
  rw [heq]; exact differentiable_integral_exp_linear hc hd

private theorem diff_hciz_det (f : ℂ → Fin 3 → ℂ) (g : ℂ → Fin 3 → ℂ) (ht : ℂ → ℂ)
    (hht : Differentiable ℂ ht) (hf : ∀ i : Fin 3, Differentiable ℂ fun z => f z i)
    (hg : ∀ i : Fin 3, Differentiable ℂ fun z => g z i) :
    Differentiable ℂ fun z => su3HCIZDet (ht z) (f z) (g z) := by
  have he : ∀ j k : Fin 3, Differentiable ℂ fun z => Complex.exp (ht z * f z j * g z k) :=
    fun j k => ((hht.mul (hf j)).mul (hg k)).cexp
  have hrew : (fun z => su3HCIZDet (ht z) (f z) (g z)) = fun z =>
      Complex.exp (ht z * f z 0 * g z 0) * Complex.exp (ht z * f z 1 * g z 1) *
        Complex.exp (ht z * f z 2 * g z 2) -
      Complex.exp (ht z * f z 0 * g z 0) * Complex.exp (ht z * f z 1 * g z 2) *
        Complex.exp (ht z * f z 2 * g z 1) -
      Complex.exp (ht z * f z 0 * g z 1) * Complex.exp (ht z * f z 1 * g z 0) *
        Complex.exp (ht z * f z 2 * g z 2) +
      Complex.exp (ht z * f z 0 * g z 1) * Complex.exp (ht z * f z 1 * g z 2) *
        Complex.exp (ht z * f z 2 * g z 0) +
      Complex.exp (ht z * f z 0 * g z 2) * Complex.exp (ht z * f z 1 * g z 0) *
        Complex.exp (ht z * f z 2 * g z 1) -
      Complex.exp (ht z * f z 0 * g z 2) * Complex.exp (ht z * f z 1 * g z 1) *
        Complex.exp (ht z * f z 2 * g z 0) := by
    ext z; unfold su3HCIZDet; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
  rw [hrew]
  exact ((((((he 0 0).mul (he 1 1)).mul (he 2 2)).sub (((he 0 0).mul (he 1 2)).mul (he 2 1))).sub
    (((he 0 1).mul (he 1 0)).mul (he 2 2))).add (((he 0 1).mul (he 1 2)).mul (he 2 0))).add
    (((he 0 2).mul (he 1 0)).mul (he 2 1)) |>.sub (((he 0 2).mul (he 1 1)).mul (he 2 0))

private theorem diff_vand_upd (a : Fin 3 → ℂ) (k : Fin 3) :
    Differentiable ℂ fun z : ℂ => su3Vandermonde (Function.update a k z) := by
  have hu : ∀ i : Fin 3, Differentiable ℂ fun z : ℂ => Function.update a k z i := fun i => by
    by_cases h : i = k
    · subst h; simp
    · simp [Function.update_of_ne h]
  unfold su3Vandermonde
  exact ((hu 0).sub (hu 1)).mul ((hu 0).sub (hu 2)) |>.mul ((hu 1).sub (hu 2))

private theorem diff_hciz_upd_a (t : ℂ) (a b : Fin 3 → ℂ) (k : Fin 3) :
    Differentiable ℂ fun z : ℂ =>
      t ^ 3 * su3Vandermonde (Function.update a k z) * su3Vandermonde b *
          su3HCIZ t (Function.update a k z) b -
        2 * su3HCIZDet t (Function.update a k z) b := by
  have hu : ∀ i : Fin 3, Differentiable ℂ fun z : ℂ => Function.update a k z i := fun i => by
    by_cases h : i = k
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hd1 := (((diff_vand_upd a k).const_mul (t ^ 3)).mul_const (su3Vandermonde b)).mul
    (differentiable_su3HCIZ_a t a b k)
  have hd2 := (diff_hciz_det (fun z => Function.update a k z) (fun _ => b) (fun _ => t)
    (differentiable_const t) hu (fun i => differentiable_const (b i))).const_mul 2
  exact hd1.sub hd2

private theorem diff_hciz_upd_b (t : ℂ) (a b : Fin 3 → ℂ) (k : Fin 3) :
    Differentiable ℂ fun z : ℂ =>
      t ^ 3 * su3Vandermonde a * su3Vandermonde (Function.update b k z) *
          su3HCIZ t a (Function.update b k z) -
        2 * su3HCIZDet t a (Function.update b k z) := by
  have hu : ∀ i : Fin 3, Differentiable ℂ fun z : ℂ => Function.update b k z i := fun i => by
    by_cases h : i = k
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hd1 := ((diff_vand_upd b k).const_mul (t ^ 3 * su3Vandermonde a)).mul
    (differentiable_su3HCIZ_b t a b k)
  have hd2 := (diff_hciz_det (fun _ => a) (fun z => Function.update b k z) (fun _ => t)
    (differentiable_const t) (fun i => differentiable_const (a i)) hu).const_mul 2
  exact hd1.sub hd2

private theorem lift_hciz_diff_eq_zero (t : ℂ) (a b : Fin 3 → ℂ) :
    t ^ 3 * su3Vandermonde a * su3Vandermonde b * su3HCIZ t a b - 2 * su3HCIZDet t a b = 0 := by
  have hlift_a : ∀ (t' : ℂ) (a' b' : Fin 3 → ℂ) (k : Fin 3),
      (∀ r : ℝ, t' ^ 3 * su3Vandermonde (Function.update a' k r) * su3Vandermonde b' *
          su3HCIZ t' (Function.update a' k r) b' -
        2 * su3HCIZDet t' (Function.update a' k r) b' = 0) →
      t' ^ 3 * su3Vandermonde a' * su3Vandermonde b' * su3HCIZ t' a' b' -
        2 * su3HCIZDet t' a' b' = 0 := fun t' a' b' k hR => by
    have h := entire_eq_zero_of_eq_zero_on_real (diff_hciz_upd_a t' a' b' k) hR (a' k)
    rwa [Function.update_eq_self] at h
  have hlift_b : ∀ (t' : ℂ) (a' b' : Fin 3 → ℂ) (k : Fin 3),
      (∀ r : ℝ, t' ^ 3 * su3Vandermonde a' * su3Vandermonde (Function.update b' k r) *
          su3HCIZ t' a' (Function.update b' k r) -
        2 * su3HCIZDet t' a' (Function.update b' k r) = 0) →
      t' ^ 3 * su3Vandermonde a' * su3Vandermonde b' * su3HCIZ t' a' b' -
        2 * su3HCIZDet t' a' b' = 0 := fun t' a' b' k hR => by
    have h := entire_eq_zero_of_eq_zero_on_real (diff_hciz_upd_b t' a' b' k) hR (b' k)
    rwa [Function.update_eq_self] at h
  have h2 : ∀ (t' : ℂ) (a' b' : Fin 3 → ℝ),
      t' ^ 3 * su3Vandermonde (fun i => (a' i : ℂ)) * su3Vandermonde (fun i => (b' i : ℂ)) *
          su3HCIZ t' (fun i => (a' i : ℂ)) (fun i => (b' i : ℂ)) -
        2 * su3HCIZDet t' (fun i => (a' i : ℂ)) (fun i => (b' i : ℂ)) = 0 := fun t' a' b' => by
    have hd1 := (((differentiable_id.pow 3).mul_const
        (su3Vandermonde (fun i => (a' i : ℂ)))).mul_const
        (su3Vandermonde (fun i => (b' i : ℂ)))).mul
        (differentiable_su3HCIZ_t (fun i => (a' i : ℂ)) (fun i => (b' i : ℂ)))
    have hd2 := (diff_hciz_det (fun _ i => (a' i : ℂ)) (fun _ i => (b' i : ℂ)) id
      differentiable_id (fun i => differentiable_const (a' i : ℂ))
      (fun i => differentiable_const (b' i : ℂ))).const_mul 2
    exact entire_eq_zero_of_eq_zero_on_real (hd1.sub hd2)
      (fun r => sub_eq_zero.mpr (su3HCIZ_formula_real r a' b')) t'
  refine hlift_b _ _ _ 2 fun b2 => hlift_b _ _ _ 1 fun b1 => hlift_b _ _ _ 0 fun b0 => ?_
  refine hlift_a _ _ _ 2 fun a2 => hlift_a _ _ _ 1 fun a1 => hlift_a _ _ _ 0 fun a0 => ?_
  have hA : Function.update (Function.update (Function.update a 2 (a2 : ℂ)) 1 (a1 : ℂ)) 0
      (a0 : ℂ) = fun i : Fin 3 => (![a0, a1, a2] i : ℂ) := by funext i; fin_cases i <;> rfl
  have hB : Function.update (Function.update (Function.update b 2 (b2 : ℂ)) 1 (b1 : ℂ)) 0
      (b0 : ℂ) = fun i : Fin 3 => (![b0, b1, b2] i : ℂ) := by funext i; fin_cases i <;> rfl
  rw [hA, hB]
  exact h2 t ![a0, a1, a2] ![b0, b1, b2]

/-- Exact complex Harish-Chandra–Itzykson–Zuber determinant identity on `SU(3)` for all
`t : ℂ` and `a b : Fin 3 → ℂ`. -/
theorem su3HCIZ_formula (t : ℂ) (a b : Fin 3 → ℂ) :
    t ^ 3 * su3Vandermonde a * su3Vandermonde b * su3HCIZ t a b = 2 * su3HCIZDet t a b :=
  sub_eq_zero.mp (lift_hciz_diff_eq_zero t a b)

/-! ### Part 5: Conjugation Invariance, Weingarten Small-`t` Moments, and Row 8 -/

theorem su3HCIZ_conj_inv (t : ℂ) (a b : Fin 3 → ℂ) (V₁ V₂ : SU3) :
    ∫ U : SU3,
      Complex.exp (t * (U.mat * (V₁.mat * Matrix.diagonal a * V₁⁻¹.mat) * U⁻¹.mat *
        (V₂.mat * Matrix.diagonal b * V₂⁻¹.mat)).trace) ∂su3Haar =
      su3HCIZ t a b := by
  have htr : ∀ U : SU3,
      (U.mat * (V₁.mat * Matrix.diagonal a * V₁⁻¹.mat) * U⁻¹.mat *
        (V₂.mat * Matrix.diagonal b * V₂⁻¹.mat)).trace =
      ((V₂⁻¹ * U * V₁).mat * Matrix.diagonal a * (V₂⁻¹ * U * V₁)⁻¹.mat *
        Matrix.diagonal b).trace := fun U => by
    have hmul : (V₂⁻¹ * U * V₁).mat = V₂⁻¹.mat * U.mat * V₁.mat := by simp [SU3.mat_mul]
    have hinv : (V₂⁻¹ * U * V₁)⁻¹.mat = V₁⁻¹.mat * U⁻¹.mat * V₂.mat := by
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]; simp [SU3.mat_mul, Matrix.mul_assoc]
    rw [hmul, hinv]
    calc (U.mat * (V₁.mat * Matrix.diagonal a * V₁⁻¹.mat) * U⁻¹.mat *
            (V₂.mat * Matrix.diagonal b * V₂⁻¹.mat)).trace
        = (V₂⁻¹.mat * (U.mat * (V₁.mat * Matrix.diagonal a * V₁⁻¹.mat) * U⁻¹.mat *
            V₂.mat * Matrix.diagonal b)).trace := by
          rw [show (U.mat * (V₁.mat * Matrix.diagonal a * V₁⁻¹.mat) * U⁻¹.mat *
              (V₂.mat * Matrix.diagonal b * V₂⁻¹.mat)) =
            (U.mat * (V₁.mat * Matrix.diagonal a * V₁⁻¹.mat) * U⁻¹.mat *
              V₂.mat * Matrix.diagonal b) * V₂⁻¹.mat by simp [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
      _ = _ := by simp [Matrix.mul_assoc]
  simp_rw [htr, mul_assoc V₂⁻¹]
  have hR := (measurePreserving_su3Haar_mul_right V₁).integral_comp
    (Homeomorph.mulRight V₁).measurableEmbedding
    (fun W => Complex.exp (t * ((V₂⁻¹ * W).mat * Matrix.diagonal a * (V₂⁻¹ * W)⁻¹.mat *
      Matrix.diagonal b).trace))
  rw [hR]
  exact (measurePreserving_su3Haar_mul_left V₂⁻¹).integral_comp
    (Homeomorph.mulLeft V₂⁻¹).measurableEmbedding
    (fun W => Complex.exp (t * (W.mat * Matrix.diagonal a * W⁻¹.mat * Matrix.diagonal b).trace))

theorem su3HCIZ_zero (a b : Fin 3 → ℂ) : su3HCIZ 0 a b = 1 := by
  unfold su3HCIZ; simp

theorem hasDerivAt_su3HCIZ_zero (a b : Fin 3 → ℂ) :
    HasDerivAt (fun t : ℂ => su3HCIZ t a b)
      ((1 / 3 : ℂ) * (a 0 + a 1 + a 2) * (b 0 + b 1 + b 2)) 0 := by
  have hd := hasDerivAt_integral_exp_linear (continuous_su3HCIZ_trace a b)
    (continuous_const : Continuous fun _ : SU3 => (0 : ℂ)) 0
  have heq : (fun t : ℂ => ∫ U : SU3,
      Complex.exp ((U.mat * Matrix.diagonal a * U⁻¹.mat * Matrix.diagonal b).trace * t + 0)
        ∂su3Haar) = fun t => su3HCIZ t a b := by
    ext t; unfold su3HCIZ; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; congr 1; ring
  rw [heq] at hd
  have hval : (∫ U : SU3,
      (U.mat * Matrix.diagonal a * U⁻¹.mat * Matrix.diagonal b).trace *
        Complex.exp ((U.mat * Matrix.diagonal a * U⁻¹.mat * Matrix.diagonal b).trace * 0 + 0)
        ∂su3Haar) = (1 / 3 : ℂ) * (a 0 + a 1 + a 2) * (b 0 + b 1 + b 2) := by
    simp only [mul_zero, add_zero, Complex.exp_zero, mul_one]
    rw [su3_weingarten_2_trace]
    simp [Matrix.trace_diagonal, Fin.sum_univ_three]
  rwa [hval] at hd

theorem su3HCIZ_second_deriv_zero (a b : Fin 3 → ℂ) :
    deriv (deriv (fun t : ℂ => su3HCIZ t a b)) 0 =
      (1 / 8 : ℂ) * ((a 0 + a 1 + a 2) ^ 2 * (b 0 + b 1 + b 2) ^ 2 +
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) -
        (1 / 24 : ℂ) * ((a 0 + a 1 + a 2) ^ 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) +
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 + b 1 + b 2) ^ 2) := by
  let c : SU3 → ℂ := fun U => (U.mat * Matrix.diagonal a * U⁻¹.mat * Matrix.diagonal b).trace
  have hc : Continuous c := continuous_su3HCIZ_trace a b
  have hderiv1 : deriv (fun t : ℂ => su3HCIZ t a b) =
      fun t => ∫ U : SU3, c U * Complex.exp (c U * t) ∂su3Haar := by
    ext t
    have hd := hasDerivAt_integral_exp_linear hc (continuous_const : Continuous fun _ => (0 : ℂ)) t
    have heq : (fun z : ℂ => ∫ U : SU3, Complex.exp (c U * z + 0) ∂su3Haar) =
        fun z => su3HCIZ z a b := by
      ext z; unfold su3HCIZ; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only; congr 1; ring
    rw [heq] at hd; simpa using hd.deriv
  rw [hderiv1]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let M : ℝ := max C 0
  let B : ℝ := M ^ 2 * Real.exp M
  have hF_cont : ∀ z : ℂ, Continuous fun U : SU3 => c U * Complex.exp (c U * z) :=
    fun z => hc.mul (Complex.continuous_exp.comp (hc.mul continuous_const))
  have hd2 : HasDerivAt (fun t : ℂ => ∫ U : SU3, c U * Complex.exp (c U * t) ∂su3Haar)
      (∫ U : SU3, c U * (c U * Complex.exp (c U * 0)) ∂su3Haar) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℂ) one_pos)
      (F' := fun z U => c U * (c U * Complex.exp (c U * z)))
      (Filter.Eventually.of_forall fun z => (hF_cont z).aestronglyMeasurable)
      (integrable_su3_cont _ (hF_cont 0))
      (hc.mul (hF_cont 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U z hz => by
        have hcU : ‖c U‖ ≤ M := (hC U (Set.mem_univ U)).trans (le_max_left _ _)
        have hz1 : ‖z‖ ≤ 1 := by
          have := Metric.mem_ball.mp hz; rw [dist_zero_right] at this; exact this.le
        rw [norm_mul, norm_mul, Complex.norm_exp, ← mul_assoc, ← sq]
        refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcU 2) (Real.exp_le_exp.mpr ?_)
          (Real.exp_pos _).le (sq_nonneg M)
        calc (c U * z).re ≤ ‖c U * z‖ := Complex.re_le_norm _
          _ = ‖c U‖ * ‖z‖ := norm_mul _ _
          _ ≤ M * 1 := mul_le_mul hcU hz1 (norm_nonneg _) (le_max_right _ _)
          _ = M := mul_one M)
      (integrable_const B)
      (Filter.Eventually.of_forall fun U z _ => by
        have h1 : HasDerivAt (fun w : ℂ => c U * w) (c U) z := by
          simpa using (hasDerivAt_id z).const_mul (c U)
        simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp.const_mul (c U))).2
  rw [hd2.deriv]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  have hexp : ∀ U : SU3, c U * c U =
      ∑ i₁ : Fin 3, ∑ j₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j₂ : Fin 3,
        (a j₁ * b i₁ * a j₂ * b i₂) *
          (U.mat i₁ j₁ * U.mat i₂ j₂ * star (U.mat i₁ j₁) * star (U.mat i₂ j₂)) := fun U => by
    dsimp [c]; simp_rw [su3HCIZ_trace_eq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        simp only [Complex.star_def]; ring
  have hce : ∀ i j : Fin 3, Continuous fun U : SU3 => U.mat i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp SU3.continuous_mat)
  have hci : ∀ i₁ j₁ i₂ j₂ : Fin 3, Continuous fun U : SU3 =>
      (a j₁ * b i₁ * a j₂ * b i₂) *
        (U.mat i₁ j₁ * U.mat i₂ j₂ * star (U.mat i₁ j₁) * star (U.mat i₂ j₂)) :=
    fun i₁ j₁ i₂ j₂ => continuous_const.mul
      ((((hce i₁ j₁).mul (hce i₂ j₂)).mul (continuous_star.comp (hce i₁ j₁))).mul
        (continuous_star.comp (hce i₂ j₂)))
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i₁ _ => integrable_su3_cont _ (continuous_finsetSum _ fun j₁ _ =>
    continuous_finsetSum _ fun i₂ _ => continuous_finsetSum _ fun j₂ _ => hci i₁ j₁ i₂ j₂)]
  have hstep : (∑ i₁ : Fin 3, ∫ U : SU3, ∑ j₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j₂ : Fin 3,
        (a j₁ * b i₁ * a j₂ * b i₂) *
          (U.mat i₁ j₁ * U.mat i₂ j₂ * star (U.mat i₁ j₁) * star (U.mat i₂ j₂)) ∂su3Haar) =
      ∑ i₁ : Fin 3, ∑ j₁ : Fin 3, ∑ i₂ : Fin 3, ∑ j₂ : Fin 3,
        (a j₁ * b i₁ * a j₂ * b i₂) *
          ((1 / 8 : ℂ) * (1 + (if i₁ = i₂ then 1 else 0) * (if j₁ = j₂ then 1 else 0)) -
            (1 / 24 : ℂ) * ((if j₁ = j₂ then 1 else 0) + (if i₁ = i₂ then 1 else 0))) := by
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [integral_finsetSum _ fun j₁ _ => integrable_su3_cont _
      (continuous_finsetSum _ fun i₂ _ => continuous_finsetSum _ fun j₂ _ => hci i₁ j₁ i₂ j₂)]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [integral_finsetSum _ fun i₂ _ => integrable_su3_cont _
      (continuous_finsetSum _ fun j₂ _ => hci i₁ j₁ i₂ j₂)]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [integral_finsetSum _ fun j₂ _ => integrable_su3_cont _ (hci i₁ j₁ i₂ j₂)]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [integral_const_mul, su3_weingarten_4]
    have hsym : ∀ x y : Fin 3, (x = y ∧ y = x) ↔ x = y :=
      fun _ _ => ⟨And.left, fun h => ⟨h, h.symm⟩⟩
    simp only [hsym, and_self, ↓reduceIte, one_mul, mul_one]
  rw [hstep]
  simp only [Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add]
  ring

/-- Row 8 closed form: `su3HCIZ 1 ![2, 0, -2] ![1, 0, -1] = (e⁴ - 2e² + 2e⁻² - e⁻⁴) / 16`. -/
theorem su3HCIZ_eval_row8 :
    su3HCIZ 1 ![2, 0, -2] ![1, 0, -1] =
      (((Real.exp 4 - 2 * Real.exp 2 + 2 * Real.exp (-2) - Real.exp (-4)) / 16 : ℝ) : ℂ) := by
  have h := su3HCIZ_formula 1 ![2, 0, -2] ![1, 0, -1]
  have hL : (1 : ℂ) ^ 3 * su3Vandermonde ![2, 0, -2] * su3Vandermonde ![1, 0, -1] = 32 := by
    unfold su3Vandermonde; norm_num
  have hR : su3HCIZDet 1 ![2, 0, -2] ![1, 0, -1] =
      Complex.exp 4 - 2 * Complex.exp 2 + 2 * Complex.exp (-2) - Complex.exp (-4) := by
    unfold su3HCIZDet; rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_mul, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have h4 : Complex.exp 2 * Complex.exp 2 = Complex.exp 4 := by
      rw [← Complex.exp_add]; congr 1; norm_num
    have hn4 : Complex.exp (-2) * Complex.exp (-2) = Complex.exp (-4) := by
      rw [← Complex.exp_add]; congr 1; norm_num
    have h0 : Complex.exp 2 * Complex.exp (-2) = 1 := by
      rw [← Complex.exp_add]; simp
    simp only [mul_neg, mul_one, neg_neg]
    linear_combination h4 - hn4
  rw [hL, hR] at h
  have hcast : (((Real.exp 4 - 2 * Real.exp 2 + 2 * Real.exp (-2) - Real.exp (-4)) / 16 : ℝ) : ℂ) =
      (Complex.exp 4 - 2 * Complex.exp 2 + 2 * Complex.exp (-2) - Complex.exp (-4)) / 16 := by
    push_cast; simp
  rw [hcast]
  linear_combination h / 32

end
end BotgeAnalysisLean
