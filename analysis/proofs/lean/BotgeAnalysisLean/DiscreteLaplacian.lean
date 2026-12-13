/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Discrete Dirichlet Laplacian and Precision Operator (`thm:laplacian-spectrum`)

Defines the `N × N` discrete negative Dirichlet Laplacian `-Δ_N` on spacing `a > 0`, the
harmonic precision matrix `A_N = a (-Δ_N + ω² I_N)`, and the discrete sine eigenmodes.
Proves symmetry, the summation-by-parts quadratic form identity, strict positive-definiteness
`vᵀ A_N v > 0` for `v ≠ 0`, and positive Dirichlet Laplacian and precision eigenvalues
`μ_{N,r} = (4 / a²) sin²(π r / (2 (N + 1)))`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Matrix Finset

/-- Entries of the `n × n` discrete negative Dirichlet Laplacian `-Δ_n` with spacing `a`. -/
noncomputable def laplacianMat (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k =>
    if j.1 = k.1 then 2 / a ^ 2
    else if j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 then -(1 / a ^ 2)
    else 0

/-- Entries of the `n × n` harmonic precision matrix `A_n = a (-Δ_n + ω² I_n)`. -/
noncomputable def precisionMat (n : ℕ) (a ω : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k =>
    if j.1 = k.1 then 2 / a + a * ω ^ 2
    else if j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 then -(1 / a)
    else 0

/-- Discrete sine eigenmode `r` evaluated at interior site `k` (`0`-indexed). -/
noncomputable def sineMode (n : ℕ) (r k : Fin n) : ℝ :=
  Real.sqrt (2 / ((n : ℝ) + 1)) *
    Real.sin (Real.pi * ((r.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1))

/-- Exact eigenvalue `μ_{n,r} = (4 / a²) sin²(π (r + 1) / (2 (n + 1)))` of `-Δ_n`. -/
noncomputable def laplacianEig (n : ℕ) (a : ℝ) (r : Fin n) : ℝ :=
  (4 / a ^ 2) * Real.sin (Real.pi * ((r.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2

/-- Precision eigenvalue `λ_{n,r} = a (μ_{n,r} + ω²)`. -/
noncomputable def precisionEig (n : ℕ) (a ω : ℝ) (r : Fin n) : ℝ :=
  a * (laplacianEig n a r + ω ^ 2)

/-- Zero-extended grid function indexed on `ℕ` (`0` outside `1..n`, `v(i-1)` on `1..n`). -/
def zeroPad (n : ℕ) (v : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ n then v ⟨i - 1, by omega⟩ else 0

theorem zeroPad_zero (n : ℕ) (v : Fin n → ℝ) : zeroPad n v 0 = 0 := by
  simp [zeroPad]

theorem zeroPad_last (n : ℕ) (v : Fin n → ℝ) : zeroPad n v (n + 1) = 0 := by
  simp [zeroPad]

theorem zeroPad_succ (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    zeroPad n v (i.1 + 1) = v i := by
  have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, i.2⟩
  simp [zeroPad, hi]

theorem laplacianMat_isSymm (n : ℕ) (a : ℝ) : (laplacianMat n a).IsSymm := by
  ext j k
  simp only [transpose_apply, laplacianMat, of_apply]
  split_ifs <;> first | rfl | omega

theorem precisionMat_isSymm (n : ℕ) (a ω : ℝ) : (precisionMat n a ω).IsSymm := by
  ext j k
  simp only [transpose_apply, precisionMat, of_apply]
  split_ifs <;> first | rfl | omega

theorem precisionMat_eq_smul (n : ℕ) {a : ℝ} (ha : a ≠ 0) (ω : ℝ) :
    precisionMat n a ω = a • (laplacianMat n a + (ω ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  ext j k
  change precisionMat n a ω j k =
    a * (laplacianMat n a j k + ω ^ 2 * (if j = k then (1 : ℝ) else 0))
  unfold precisionMat laplacianMat
  simp only [of_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    field_simp [ha]
  · have hval : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    simp only [hval, ↓reduceIte, hjk, mul_zero, add_zero]
    split_ifs
    · field_simp [ha]
    · ring

private theorem tridiag_entry_split (n : ℕ) (d s : ℝ) (j k : Fin n) :
    (if j.1 = k.1 then d else if j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 then s else 0) =
      (if k = j then d else 0) +
        (if h0 : 0 < j.1 then if k = ⟨j.1 - 1, by omega⟩ then s else 0 else 0) +
        (if hn : j.1 + 1 < n then if k = ⟨j.1 + 1, hn⟩ then s else 0 else 0) := by
  have hc0 : (if k = j then d else 0) = if j.1 = k.1 then d else 0 := by
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (congrArg Fin.val h1).symm
    · exfalso; exact h1 (Fin.ext h2.symm)
    · rfl
  have hc1 : (if h0 : 0 < j.1 then if k = ⟨j.1 - 1, by omega⟩ then s else 0 else 0) =
      if k.1 + 1 = j.1 then s else 0 := by
    split_ifs with h0 hk h h
    · rfl
    · exfalso; have hv := congrArg Fin.val hk; dsimp at hv; omega
    · exfalso; exact hk (Fin.ext (show k.1 = j.1 - 1 by omega))
    · rfl
    · exfalso; omega
    · rfl
  have hc2 : (if hn : j.1 + 1 < n then if k = ⟨j.1 + 1, hn⟩ then s else 0 else 0) =
      if j.1 + 1 = k.1 then s else 0 := by
    split_ifs with hn hk h h
    · rfl
    · exfalso; have hv := congrArg Fin.val hk; dsimp at hv; omega
    · exfalso; exact hk (Fin.ext (show k.1 = j.1 + 1 by omega))
    · rfl
    · exfalso; omega
    · rfl
  rw [hc0, hc1, hc2]
  by_cases h1 : j.1 = k.1
  · have hkk : ¬ k.1 + 1 = k.1 := by omega
    simp only [h1, hkk, ↓reduceIte, add_zero]
  · by_cases h2 : j.1 + 1 = k.1
    · have h3 : ¬ k.1 + 1 = j.1 := by omega
      simp only [h1, h2, h3, true_or, ↓reduceIte, zero_add, add_zero]
    · by_cases h3 : k.1 + 1 = j.1
      · simp only [h1, h2, h3, false_or, ↓reduceIte, zero_add, add_zero]
      · simp only [h1, h2, h3, or_self, ↓reduceIte, add_zero]

theorem fin_mulVec_tridiag (n : ℕ) (d s : ℝ) (v : Fin n → ℝ) (j : Fin n) :
    ((Matrix.of fun r c : Fin n =>
        if r.1 = c.1 then d
        else if r.1 + 1 = c.1 ∨ c.1 + 1 = r.1 then s else 0) *ᵥ v) j =
      d * v j +
        (if h0 : 0 < j.1 then s * v ⟨j.1 - 1, by omega⟩ else 0) +
        (if hn : j.1 + 1 < n then s * v ⟨j.1 + 1, hn⟩ else 0) := by
  classical
  simp only [mulVec, dotProduct, of_apply]
  have hterm : ∀ k : Fin n,
      (if j.1 = k.1 then d
        else if j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 then s else 0) * v k =
      (if k = j then d * v k else 0) +
        (if h0 : 0 < j.1 then if k = ⟨j.1 - 1, by omega⟩ then s * v k else 0 else 0) +
        (if hn : j.1 + 1 < n then if k = ⟨j.1 + 1, hn⟩ then s * v k else 0 else 0) := by
    intro k
    rw [tridiag_entry_split]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have s1 : (∑ k : Fin n, if k = j then d * v k else 0) = d * v j := by simp
  have s2 : (∑ k : Fin n,
      if h0 : 0 < j.1 then if k = ⟨j.1 - 1, by omega⟩ then s * v k else 0 else 0) =
      if h0 : 0 < j.1 then s * v ⟨j.1 - 1, by omega⟩ else 0 := by
    split_ifs <;> simp
  have s3 : (∑ k : Fin n,
      if hn : j.1 + 1 < n then if k = ⟨j.1 + 1, hn⟩ then s * v k else 0 else 0) =
      if hn : j.1 + 1 < n then s * v ⟨j.1 + 1, hn⟩ else 0 := by
    split_ifs <;> simp
  rw [s1, s2, s3]

theorem laplacianMat_mulVec_zeroPad (n : ℕ) (a : ℝ) (v : Fin n → ℝ) (j : Fin n) :
    (laplacianMat n a *ᵥ v) j =
      (2 * zeroPad n v (j.1 + 1) - zeroPad n v j.1 - zeroPad n v (j.1 + 2)) / a ^ 2 := by
  have h := fin_mulVec_tridiag n (2 / a ^ 2) (-(1 / a ^ 2)) v j
  unfold laplacianMat
  rw [h, zeroPad_succ]
  have hprev : (if h0 : 0 < j.1 then -(1 / a ^ 2) * v ⟨j.1 - 1, by omega⟩ else 0) =
      -(1 / a ^ 2) * zeroPad n v j.1 := by
    split_ifs with h0
    · have hmem : 1 ≤ j.1 ∧ j.1 ≤ n := ⟨h0, by omega⟩
      simp [zeroPad, hmem]
    · have hj0 : j.1 = 0 := by omega
      simp [hj0, zeroPad_zero]
  have hnext : (if hn : j.1 + 1 < n then -(1 / a ^ 2) * v ⟨j.1 + 1, hn⟩ else 0) =
      -(1 / a ^ 2) * zeroPad n v (j.1 + 2) := by
    split_ifs with hn
    · have hmem : 1 ≤ j.1 + 2 ∧ j.1 + 2 ≤ n := ⟨by omega, by omega⟩
      simp [zeroPad, hmem]
    · have hnot : ¬ (1 ≤ j.1 + 2 ∧ j.1 + 2 ≤ n) := by omega
      simp only [zeroPad, hnot, ↓reduceDIte, mul_zero]
  rw [hprev, hnext]
  ring

theorem summation_by_parts (n : ℕ) (a : ℝ) (v : Fin n → ℝ) :
    dotProduct v (laplacianMat n a *ᵥ v) =
      ∑ k : Fin (n + 1), (zeroPad n v (k.1 + 1) - zeroPad n v k.1) ^ 2 / a ^ 2 := by
  have hleft : dotProduct v (laplacianMat n a *ᵥ v) =
      ∑ j : Fin n, (2 * zeroPad n v (j.1 + 1) ^ 2 -
        zeroPad n v (j.1 + 1) * zeroPad n v j.1 -
        zeroPad n v (j.1 + 1) * zeroPad n v (j.1 + 2)) / a ^ 2 := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [laplacianMat_mulVec_zeroPad, zeroPad_succ]
    ring
  rw [hleft]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  have htele : ∀ m : ℕ,
      ∑ j ∈ Finset.range m,
        (2 * zeroPad n v (j + 1) ^ 2 -
          zeroPad n v (j + 1) * zeroPad n v j -
          zeroPad n v (j + 1) * zeroPad n v (j + 2)) =
      (∑ k ∈ Finset.range (m + 1), (zeroPad n v (k + 1) - zeroPad n v k) ^ 2) -
        zeroPad n v (m + 1) * (zeroPad n v (m + 1) - zeroPad n v m) := by
    intro m
    induction m with
    | zero =>
      simp [zeroPad_zero]
      ring
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have hmain := htele n
  rw [zeroPad_last, zero_mul, sub_zero] at hmain
  rw [Fin.sum_univ_eq_sum_range (f := fun j =>
    2 * zeroPad n v (j + 1) ^ 2 -
      zeroPad n v (j + 1) * zeroPad n v j -
      zeroPad n v (j + 1) * zeroPad n v (j + 2))]
  rw [Fin.sum_univ_eq_sum_range (f := fun k => (zeroPad n v (k + 1) - zeroPad n v k) ^ 2)]
  exact hmain

theorem precisionMat_quadForm (n : ℕ) {a : ℝ} (ha : a ≠ 0) (ω : ℝ) (v : Fin n → ℝ) :
    dotProduct v (precisionMat n a ω *ᵥ v) =
      ∑ k : Fin (n + 1), (zeroPad n v (k.1 + 1) - zeroPad n v k.1) ^ 2 / a +
      a * ω ^ 2 * ∑ k : Fin n, v k ^ 2 := by
  rw [precisionMat_eq_smul n ha ω]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul, summation_by_parts]
  have hv : dotProduct v v = ∑ k : Fin n, v k ^ 2 := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hv, mul_add, Finset.mul_sum]
  have hsum : ∑ x : Fin (n + 1),
      a * ((zeroPad n v (x.1 + 1) - zeroPad n v x.1) ^ 2 / a ^ 2) =
      ∑ x : Fin (n + 1), (zeroPad n v (x.1 + 1) - zeroPad n v x.1) ^ 2 / a := by
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp [ha]
  rw [hsum]
  ring

theorem precisionMat_posDef (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) (v : Fin n → ℝ)
    (hv : v ≠ 0) : 0 < dotProduct v (precisionMat n a ω *ᵥ v) := by
  rw [precisionMat_quadForm n ha.ne' ω v]
  have h1 : 0 ≤ ∑ k : Fin (n + 1), (zeroPad n v (k.1 + 1) - zeroPad n v k.1) ^ 2 / a :=
    Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) ha.le
  have h2 : 0 ≤ a * ω ^ 2 * ∑ k : Fin n, v k ^ 2 :=
    mul_nonneg (mul_nonneg ha.le (sq_nonneg _)) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hv
  have hstrict : ∃ m : Fin (n + 1), zeroPad n v (m.1 + 1) - zeroPad n v m.1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∀ m : ℕ, m ≤ n + 1 → zeroPad n v m = 0 := by
      intro m hm
      induction m with
      | zero => exact zeroPad_zero n v
      | succ m ih =>
        have hstep := hall ⟨m, by omega⟩
        have hprev := ih (by omega)
        linarith
    have hcontra := hz (k0.1 + 1) (by omega)
    rw [zeroPad_succ] at hcontra
    exact hk0 hcontra
  obtain ⟨m, hm⟩ := hstrict
  have hterm : 0 < (zeroPad n v (m.1 + 1) - zeroPad n v m.1) ^ 2 / a :=
    div_pos (sq_pos_iff.mpr hm) ha
  have hsum_pos : 0 < ∑ k : Fin (n + 1), (zeroPad n v (k.1 + 1) - zeroPad n v k.1) ^ 2 / a :=
    Finset.sum_pos' (fun k _ => div_nonneg (sq_nonneg _) ha.le) ⟨m, Finset.mem_univ m, hterm⟩
  linarith

theorem laplacianEig_pos (n : ℕ) {a : ℝ} (ha : 0 < a) (r : Fin n) :
    0 < laplacianEig n a r := by
  unfold laplacianEig
  have harg0 : 0 < Real.pi * ((r.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1)) := by positivity
  have hargπ : Real.pi * ((r.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1)) < Real.pi := by
    have hr : (r.1 : ℝ) + 1 ≤ n := by exact_mod_cast r.2
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (Real.pi * ((r.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1))) :=
    Real.sin_pos_of_pos_of_lt_pi harg0 hargπ
  positivity

theorem precisionEig_pos (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) (r : Fin n) :
    0 < precisionEig n a ω r := by
  unfold precisionEig
  have h1 := laplacianEig_pos n ha r
  have h2 : 0 ≤ ω ^ 2 := sq_nonneg ω
  positivity

private theorem sin_sum_adj (θ : ℝ) (m : ℕ) :
    2 * Real.sin (θ * ((m : ℝ) + 1)) - Real.sin (θ * (m : ℝ)) -
        Real.sin (θ * ((m : ℝ) + 2)) =
      4 * Real.sin (θ / 2) ^ 2 * Real.sin (θ * ((m : ℝ) + 1)) := by
  have h1 : Real.sin (θ * ((m : ℝ) + 2)) + Real.sin (θ * (m : ℝ)) =
      2 * Real.cos θ * Real.sin (θ * ((m : ℝ) + 1)) := by
    have ha : θ * ((m : ℝ) + 2) = θ * ((m : ℝ) + 1) + θ := by ring
    have hb : θ * (m : ℝ) = θ * ((m : ℝ) + 1) - θ := by ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    ring
  have h2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have hcos : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    rw [hcos, Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (θ / 2)]
    ring
  calc
    2 * Real.sin (θ * ((m : ℝ) + 1)) - Real.sin (θ * (m : ℝ)) -
        Real.sin (θ * ((m : ℝ) + 2)) =
      2 * (1 - Real.cos θ) * Real.sin (θ * ((m : ℝ) + 1)) := by linarith
    _ = 4 * Real.sin (θ / 2) ^ 2 * Real.sin (θ * ((m : ℝ) + 1)) := by rw [h2]; ring

private theorem zeroPad_sineMode (n : ℕ) (r : Fin n) (i : ℕ) (hi : i ≤ n + 1) :
    zeroPad n (sineMode n r) i =
      Real.sqrt (2 / ((n : ℝ) + 1)) *
        Real.sin (Real.pi * ((r.1 : ℝ) + 1) * (i : ℝ) / ((n : ℝ) + 1)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · simp [zeroPad_zero]
  · by_cases hin : i ≤ n
    · have hmem : 1 ≤ i ∧ i ≤ n := ⟨hi1, hin⟩
      simp [zeroPad, hmem.1, hmem.2, sineMode]
    · have heq : i = n + 1 := by omega
      subst heq
      rw [zeroPad_last]
      have hpi : Real.pi * ((r.1 : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) =
          ((r.1 + 1 : ℕ) : ℝ) * Real.pi := by
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hn]
      rw [hpi, Real.sin_nat_mul_pi, mul_zero]

theorem laplacian_eigenvector (n : ℕ) {a : ℝ} (ha : a ≠ 0) (r : Fin n) :
    laplacianMat n a *ᵥ sineMode n r = laplacianEig n a r • sineMode n r := by
  ext j
  rw [laplacianMat_mulVec_zeroPad, Pi.smul_apply, smul_eq_mul]
  rw [zeroPad_sineMode n r (j.1 + 1) (by omega), zeroPad_sineMode n r j.1 (by omega),
    zeroPad_sineMode n r (j.1 + 2) (by omega)]
  set θ : ℝ := Real.pi * ((r.1 : ℝ) + 1) / ((n : ℝ) + 1)
  have heq : ∀ m : ℝ,
      Real.pi * ((r.1 : ℝ) + 1) * m / ((n : ℝ) + 1) = θ * m := by
    intro m
    dsimp [θ]
    ring
  push_cast
  rw [heq ((j.1 : ℝ) + 1), heq (j.1 : ℝ), heq ((j.1 : ℝ) + 2)]
  have hsin := sin_sum_adj θ j.1
  unfold laplacianEig sineMode
  rw [heq ((j.1 : ℝ) + 1)]
  have hhalf : Real.pi * ((r.1 : ℝ) + 1) / (2 * ((n : ℝ) + 1)) = θ / 2 := by
    dsimp [θ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
  rw [hhalf]
  have hfactor :
      (2 * (Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sin (θ * ((j.1 : ℝ) + 1))) -
        Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sin (θ * (j.1 : ℝ)) -
        Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sin (θ * ((j.1 : ℝ) + 2))) / a ^ 2 =
      Real.sqrt (2 / ((n : ℝ) + 1)) *
        (2 * Real.sin (θ * ((j.1 : ℝ) + 1)) - Real.sin (θ * (j.1 : ℝ)) -
          Real.sin (θ * ((j.1 : ℝ) + 2))) / a ^ 2 := by
    ring
  rw [hfactor, hsin]
  field_simp [ha]

private theorem cos_int_half_eq {M : ℕ} (hM : 0 < M) (c : ℤ) (hc : (c : ℝ) ≠ 0)
    (hcb : |c| < 2 * (M : ℤ)) :
    ∑ k ∈ Finset.range M,
      Real.cos (Real.pi * (c : ℝ) * ((k : ℝ) + 1) / (M : ℝ)) =
      if c % 2 = 0 then 0 else -1 := by
  set δ : ℝ := Real.pi * (c : ℝ) / (M : ℝ)
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hsin_ne : Real.sin (δ / 2) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨t, ht⟩ := h0
    have hmul : (c : ℝ) = (2 * t) * (M : ℝ) := by
      dsimp [δ] at ht
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hM0, hpi] at ht ⊢
      linarith
    have hZ : c = 2 * t * (M : ℤ) := by exact_mod_cast hmul
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [mul_zero, zero_mul] at hZ
      exact hc (by rw [hZ]; simp)
    · have habs : 2 * (M : ℤ) ≤ |c| := by
        rw [hZ, abs_mul, abs_mul]
        have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs ht0
        have h2 : |(M : ℤ)| = (M : ℤ) := abs_of_nonneg (Int.natCast_nonneg M)
        have h3 : |(2 : ℤ)| = 2 := by norm_num
        rw [h2, h3]
        nlinarith [Int.natCast_nonneg M]
      omega
  have hsum_eq : ∑ k ∈ Finset.range M, Real.cos (Real.pi * (c : ℝ) * ((k : ℝ) + 1) / (M : ℝ)) =
      ∑ k ∈ Finset.range M, Real.cos (((k : ℝ) + 1) * δ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    dsimp [δ]
    ring
  rw [hsum_eq]
  have htele : 2 * Real.sin (δ / 2) *
      ∑ k ∈ Finset.range M, Real.cos (((k : ℝ) + 1) * δ) =
      Real.sin (((M : ℝ) + 1 / 2) * δ) - Real.sin (δ / 2) := by
    induction M with
    | zero => omega
    | succ m _ =>
      have hind : ∀ p : ℕ, 2 * Real.sin (δ / 2) *
          ∑ k ∈ Finset.range p, Real.cos (((k : ℝ) + 1) * δ) =
          Real.sin (((p : ℝ) + 1 / 2) * δ) - Real.sin (δ / 2) := by
        intro p
        induction p with
        | zero => simp [div_eq_mul_inv, mul_comm]
        | succ p ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          have hprod : 2 * Real.sin (δ / 2) * Real.cos (((p : ℝ) + 1) * δ) =
              Real.sin (((p : ℝ) + 1 + 1 / 2) * δ) - Real.sin (((p : ℝ) + 1 / 2) * δ) := by
            have h1 : ((p : ℝ) + 1 + 1 / 2) * δ = ((p : ℝ) + 1) * δ + δ / 2 := by ring
            have h2 : ((p : ℝ) + 1 / 2) * δ = ((p : ℝ) + 1) * δ - δ / 2 := by ring
            rw [h1, h2, Real.sin_add, Real.sin_sub]
            ring
          push_cast
          linarith
      exact hind (m + 1)
  have hMδ : (M : ℝ) * δ = (c : ℝ) * Real.pi := by
    dsimp [δ]
    field_simp [hM0]
  have hshift : ((M : ℝ) + 1 / 2) * δ = δ / 2 + (c : ℤ) * Real.pi := by
    linarith [hMδ]
  rw [hshift, Real.sin_add_int_mul_pi] at htele
  split_ifs with heven
  · have hpow : (-1 : ℝ) ^ c = 1 := by
      obtain ⟨q, rfl⟩ := Int.even_iff.mpr heven
      rw [show q + q = 2 * q by ring]
      exact Even.neg_one_zpow (even_two_mul q)
    rw [hpow, one_mul, sub_self] at htele
    rcases mul_eq_zero.mp htele with hz | hres
    · exfalso; exact hsin_ne (by linarith)
    · exact hres
  · have hodd : Odd c := Int.not_even_iff_odd.mp (fun hv => heven (Int.even_iff.mp hv))
    have hpow : (-1 : ℝ) ^ c = -1 := hodd.neg_one_zpow
    rw [hpow, neg_one_mul] at htele
    have hlin : 2 * Real.sin (δ / 2) *
        (∑ k ∈ Finset.range M, Real.cos (((k : ℝ) + 1) * δ)) =
        2 * Real.sin (δ / 2) * (-1) := by linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_ne) hlin

theorem sineMode_orthonormal (n : ℕ) (r s : Fin n) :
    dotProduct (sineMode n r) (sineMode n s) = if r = s then 1 else 0 := by
  unfold dotProduct sineMode
  have hfactor : ∀ k : Fin n,
      (Real.sqrt (2 / ((n : ℝ) + 1)) *
        Real.sin (Real.pi * ((r.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1))) *
      (Real.sqrt (2 / ((n : ℝ) + 1)) *
        Real.sin (Real.pi * ((s.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1))) =
      (1 / ((n : ℝ) + 1)) *
        (Real.cos (Real.pi * (((r.1 : ℤ) - (s.1 : ℤ) : ℤ) : ℝ) *
            ((k.1 : ℝ) + 1) / ((n : ℝ) + 1)) -
          Real.cos (Real.pi * (((r.1 : ℤ) + (s.1 : ℤ) + 2 : ℤ) : ℝ) *
            ((k.1 : ℝ) + 1) / ((n : ℝ) + 1))) := by
    intro k
    have hn : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
    have hsq : Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1)) =
        2 / ((n : ℝ) + 1) := Real.mul_self_sqrt hn
    have hprod : 2 * Real.sin (Real.pi * ((r.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1)) *
        Real.sin (Real.pi * ((s.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1)) =
        Real.cos (Real.pi * (((r.1 : ℤ) - (s.1 : ℤ) : ℤ) : ℝ) *
            ((k.1 : ℝ) + 1) / ((n : ℝ) + 1)) -
          Real.cos (Real.pi * (((r.1 : ℤ) + (s.1 : ℤ) + 2 : ℤ) : ℝ) *
            ((k.1 : ℝ) + 1) / ((n : ℝ) + 1)) := by
      have ha : Real.pi * (((r.1 : ℤ) - (s.1 : ℤ) : ℤ) : ℝ) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1) =
          Real.pi * ((r.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1) -
          Real.pi * ((s.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1) := by
        push_cast; ring
      have hb : Real.pi * (((r.1 : ℤ) + (s.1 : ℤ) + 2 : ℤ) : ℝ) *
            ((k.1 : ℝ) + 1) / ((n : ℝ) + 1) =
          Real.pi * ((r.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1) +
          Real.pi * ((s.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1) := by
        push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    calc
      _ = (Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1))) *
            (Real.sin (Real.pi * ((r.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1)) *
              Real.sin (Real.pi * ((s.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1))) := by ring
      _ = (1 / ((n : ℝ) + 1)) *
            (2 * Real.sin (Real.pi * ((r.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1)) *
              Real.sin (Real.pi * ((s.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1))) := by
          rw [hsq]; ring
      _ = _ := by rw [hprod]
  simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsum_range : ∀ c : ℤ,
      ∑ k : Fin n, Real.cos (Real.pi * (c : ℝ) * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1)) =
      (∑ k ∈ Finset.range (n + 1),
        Real.cos (Real.pi * (c : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) + 1))) - (-1) ^ c := by
    intro c
    rw [Fin.sum_univ_eq_sum_range (f := fun k =>
      Real.cos (Real.pi * (c : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) + 1)))]
    rw [Finset.sum_range_succ]
    have hlast : Real.cos (Real.pi * (c : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 1)) = (-1) ^ c := by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have harg : Real.pi * (c : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 1) = (c : ℤ) * Real.pi := by
        field_simp [hn]
      rw [harg, Real.cos_int_mul_pi]
    rw [hlast]
    ring
  rw [hsum_range, hsum_range]
  have hplus_ne : (((r.1 : ℤ) + (s.1 : ℤ) + 2 : ℤ) : ℝ) ≠ 0 := by positivity
  have hplus_bd : |(r.1 : ℤ) + (s.1 : ℤ) + 2| < 2 * ((n + 1 : ℕ) : ℤ) := by
    have hr := r.2
    have hs := s.2
    rw [abs_of_nonneg (by omega)]
    omega
  have hplus := cos_int_half_eq (M := n + 1) (by omega)
    ((r.1 : ℤ) + (s.1 : ℤ) + 2) hplus_ne hplus_bd
  push_cast at hplus ⊢
  rw [hplus]
  by_cases hrs : r = s
  · subst hrs
    have hsum0 : ∑ x ∈ Finset.range (n + 1),
        Real.cos (Real.pi * (((r.1 : ℤ) - (r.1 : ℤ) : ℤ) : ℝ) * ((x : ℝ) + 1) / ((n : ℝ) + 1)) =
        (n : ℝ) + 1 := by
      have h0 : ∀ x : ℕ,
          Real.cos (Real.pi * (((r.1 : ℤ) - (r.1 : ℤ) : ℤ) : ℝ) * ((x : ℝ) + 1) /
            ((n : ℝ) + 1)) = 1 := fun x => by
        simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero]
      simp only [h0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      rfl
    have h2r : (((r.1 : ℤ) + (r.1 : ℤ) + 2) : ℤ) % 2 = 0 := by omega
    have heven : Even ((r.1 : ℤ) + (r.1 : ℤ) + 2) := Int.even_iff.mpr h2r
    have hpow0 : ((-1 : ℝ) ^ ((r.1 : ℤ) - (r.1 : ℤ))) = 1 := by simp
    have hpow2 : ((-1 : ℝ) ^ ((r.1 : ℤ) + (r.1 : ℤ) + 2)) = 1 := heven.neg_one_zpow
    push_cast at hsum0 h2r hpow0 hpow2 ⊢
    rw [hsum0, hpow0]
    simp only [h2r, hpow2, ↓reduceIte]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
    ring
  · have hneZ : ((r.1 : ℤ) - (s.1 : ℤ) : ℤ) ≠ 0 := by
      intro hc
      apply hrs
      ext
      omega
    have hneR : (((r.1 : ℤ) - (s.1 : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hneZ
    have hbd : |(r.1 : ℤ) - (s.1 : ℤ)| < 2 * ((n + 1 : ℕ) : ℤ) := by
      have hr := r.2
      have hs := s.2
      rw [abs_lt]
      omega
    have hminus := cos_int_half_eq (M := n + 1) (by omega) ((r.1 : ℤ) - (s.1 : ℤ)) hneR hbd
    push_cast at hminus
    rw [hminus]
    simp only [hrs, ↓reduceIte]
    by_cases hev : ((r.1 : ℤ) - (s.1 : ℤ)) % 2 = 0
    · have hev2 : ((r.1 : ℤ) + (s.1 : ℤ) + 2) % 2 = 0 := by omega
      have h1 : Even ((r.1 : ℤ) - (s.1 : ℤ)) := Int.even_iff.mpr hev
      have h2 : Even ((r.1 : ℤ) + (s.1 : ℤ) + 2) := Int.even_iff.mpr hev2
      have hp1 : (-1 : ℝ) ^ ((r.1 : ℤ) - (s.1 : ℤ)) = 1 := h1.neg_one_zpow
      have hp2 : (-1 : ℝ) ^ ((r.1 : ℤ) + (s.1 : ℤ) + 2) = 1 := h2.neg_one_zpow
      simp only [hev, hev2, hp1, hp2, ↓reduceIte]
      ring
    · have hodd2 : ((r.1 : ℤ) + (s.1 : ℤ) + 2) % 2 ≠ 0 := by omega
      have h1 : Odd ((r.1 : ℤ) - (s.1 : ℤ)) :=
        Int.not_even_iff_odd.mp (fun hv => hev (Int.even_iff.mp hv))
      have h2 : Odd ((r.1 : ℤ) + (s.1 : ℤ) + 2) :=
        Int.not_even_iff_odd.mp (fun hv => hodd2 (Int.even_iff.mp hv))
      have hp1 : (-1 : ℝ) ^ ((r.1 : ℤ) - (s.1 : ℤ)) = -1 := h1.neg_one_zpow
      have hp2 : (-1 : ℝ) ^ ((r.1 : ℤ) + (s.1 : ℤ) + 2) = -1 := h2.neg_one_zpow
      simp only [hev, hodd2, hp1, hp2, ↓reduceIte]
      ring

/-- Combined `thm:laplacian-spectrum` statement. -/
theorem thm_laplacian_spectrum (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    (laplacianMat n a).IsSymm ∧
      (precisionMat n a ω).IsSymm ∧
      (∀ r s : Fin n, dotProduct (sineMode n r) (sineMode n s) = if r = s then 1 else 0) ∧
      (∀ r : Fin n, laplacianMat n a *ᵥ sineMode n r = laplacianEig n a r • sineMode n r) ∧
      (∀ r : Fin n, 0 < laplacianEig n a r) ∧
      (∀ r : Fin n, 0 < precisionEig n a ω r) ∧
      (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (precisionMat n a ω *ᵥ v)) :=
  ⟨laplacianMat_isSymm n a, precisionMat_isSymm n a ω, sineMode_orthonormal n,
    fun r => laplacian_eigenvector n ha.ne' r, laplacianEig_pos n ha,
    precisionEig_pos n ha ω, precisionMat_posDef n ha ω⟩

end

end BotgeAnalysisLean
