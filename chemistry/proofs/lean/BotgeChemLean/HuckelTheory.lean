/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Algebraic Hückel Molecular Orbital Theory (`thm:coulson-rushbrooke`, `thm:polyene-spectrum`,
`thm:huckel-4n2`, `thm:fock16-conservation`, `thm:gershgorin-trotter`)

Proves the Coulson-Rushbrooke pairing theorem for bipartite Hückel matrices, the exact open polyene
`P_N` standing-wave spectrum (with 1,3-butadiene gap and delocalization energy), the Frost-Musulin
cycle spectrum and Hückel `4n+2` closed-shell aromaticity rule, full `16 × 16` Fock-space particle-
number conservation `[N, H(α, β)] = 0`, Gershgorin eigenvalue bounds, and the exact Lie-Trotter
commutator Frobenius norm for the 4-site Hückel Hamiltonian.
-/

namespace BotgeChemLean

@[expose] public section

open Matrix

/-- Coulson-Rushbrooke bipartite sign involution `S = diag(±1)`. -/
def signMatrix {ι : Type*} [DecidableEq ι] (color : ι → Bool) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i => if color i then (1 : ℝ) else -1

/-- Theorem (`thm:coulson-rushbrooke`): for any 2-colored matrix `A` with zero monochromatic
entries, `S A S = -A`, so every eigenpair `(λ, v)` pairs with `(-λ, S v)` having identical site
densities `(S v)_i^2 = v_i^2`. -/
theorem thm_coulson_rushbrooke {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (color : ι → Bool)
    (hbip : ∀ i j : ι, color i = color j → A i j = 0) :
    signMatrix color * signMatrix color = 1 ∧
      signMatrix color * A * signMatrix color = -A ∧
      (∀ (lam : ℝ) (v : ι → ℝ),
        A.mulVec v = lam • v → A.mulVec ((signMatrix color).mulVec v) = (-lam) •
          ((signMatrix color).mulVec v)) ∧
      (∀ (v : ι → ℝ) (i : ι), ((signMatrix color).mulVec v i) ^ 2 = (v i) ^ 2) := by
  have hSS : signMatrix color * signMatrix color = 1 := by
    ext i j
    simp only [signMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij <;> simp_all
  have hSAS : signMatrix color * A * signMatrix color = -A := by
    ext i j
    simp only [signMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
    cases hci : color i <;> cases hcj : color j
    · simp [hbip i j (hci.trans hcj.symm)]
    · simp
    · simp
    · simp [hbip i j (hci.trans hcj.symm)]
  have hAS : A * signMatrix color = -(signMatrix color * A) := by
    have h1 := congrArg (fun M => signMatrix color * M) hSAS
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS, Matrix.one_mul, Matrix.mul_neg] at h1
    exact h1
  refine ⟨hSS, hSAS, ?_, ?_⟩
  · intro lam v hv
    calc
      A.mulVec ((signMatrix color).mulVec v)
          = (A * signMatrix color).mulVec v := Matrix.mulVec_mulVec v A (signMatrix color)
      _ = (-(signMatrix color * A)).mulVec v := by rw [hAS]
      _ = -((signMatrix color * A).mulVec v) := Matrix.neg_mulVec _ _
      _ = -((signMatrix color).mulVec (A.mulVec v)) := by rw [Matrix.mulVec_mulVec]
      _ = -((signMatrix color).mulVec (lam • v)) := by rw [hv]
      _ = -(lam • (signMatrix color).mulVec v) := by rw [Matrix.mulVec_smul]
      _ = (-lam) • (signMatrix color).mulVec v := by rw [neg_smul]
  · intro v i
    simp only [signMatrix, Matrix.mulVec_diagonal]
    cases color i <;> simp

/-- Path adjacency matrix `P_N` for an open conjugated polyene of length `N`. -/
def pathAdj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0

/-- Standing-wave molecular orbital vector for open polyene `P_N` at mode `k`. -/
noncomputable def polyeneVec (N k : ℕ) (j : Fin N) : ℝ :=
  Real.sin (Real.pi * (k : ℝ) * ((j.1 : ℝ) + 1) / ((N : ℝ) + 1))

private lemma sin_sub_add_sin_add (x θ : ℝ) :
    Real.sin (x - θ) + Real.sin (x + θ) = 2 * Real.cos θ * Real.sin x := by
  rw [Real.sin_sub, Real.sin_add]
  ring

/-- Theorem (`thm:polyene-spectrum`): exact open polyene eigenvalues `2 cos(π k / (N + 1))` and
1,3-butadiene (`N = 4`) HOMO-LUMO gap `√5 - 1 > 6/5` and delocalization energy `2√5 - 4 > 47/100`.
-/
theorem thm_polyene_spectrum (N k : ℕ) (hN : 1 ≤ N) :
    (pathAdj N).mulVec (polyeneVec N k) =
      (2 * Real.cos (Real.pi * (k : ℝ) / ((N : ℝ) + 1))) • polyeneVec N k ∧
    (let r1 : ℝ := (1 + Real.sqrt 5) / 2
     let r2 : ℝ := (-1 + Real.sqrt 5) / 2
     (r1 ^ 4 - 3 * r1 ^ 2 + 1 = 0 ∧ r2 ^ 4 - 3 * r2 ^ 2 + 1 = 0) ∧
     (r2 - (-r2) = Real.sqrt 5 - 1 ∧ (6 : ℝ) / 5 < Real.sqrt 5 - 1) ∧
     (2 * (r1 + r2) - 4 = 2 * Real.sqrt 5 - 4 ∧ (47 : ℝ) / 100 < 2 * Real.sqrt 5 - 4)) := by
  refine ⟨?_, ?_⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, pathAdj, polyeneVec]
    set θ : ℝ := Real.pi * (k : ℝ) / ((N : ℝ) + 1)
    have hdenom : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hsin0 : Real.sin (0 : ℝ) = 0 := Real.sin_zero
    have hsinN : Real.sin (((N : ℝ) + 1) * θ) = 0 := by
      have harg : ((N : ℝ) + 1) * θ = (k : ℝ) * Real.pi := by
        dsimp only [θ]
        field_simp [hdenom]
      rw [harg]
      exact Real.sin_nat_mul_pi k
    have hterm : ∀ j : Fin N,
        (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1 : ℝ) else 0) *
          Real.sin (Real.pi * (k : ℝ) * ((j.1 : ℝ) + 1) / ((N : ℝ) + 1)) =
        (if j.1 + 1 = i.1 then Real.sin ((i.1 : ℝ) * θ) else 0) +
        (if i.1 + 1 = j.1 then Real.sin (((i.1 : ℝ) + 2) * θ) else 0) := by
      intro j
      by_cases h1 : i.1 + 1 = j.1
      · have h2 : ¬(j.1 + 1 = i.1) := by omega
        have hj : Real.pi * (k : ℝ) * ((j.1 : ℝ) + 1) / ((N : ℝ) + 1) =
            ((i.1 : ℝ) + 2) * θ := by
          have : (j.1 : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast h1.symm
          rw [this]
          dsimp only [θ]
          ring
        simp [h1, h2, hj]
      · by_cases h2 : j.1 + 1 = i.1
        · have hj : Real.pi * (k : ℝ) * ((j.1 : ℝ) + 1) / ((N : ℝ) + 1) =
              (i.1 : ℝ) * θ := by
            have : (j.1 : ℝ) + 1 = (i.1 : ℝ) := by exact_mod_cast h2
            rw [this]
            dsimp only [θ]
            ring
          simp [h1, h2, hj]
        · simp [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hleft :
        ∑ j : Fin N, (if j.1 + 1 = i.1 then Real.sin ((i.1 : ℝ) * θ) else 0) =
          Real.sin ((i.1 : ℝ) * θ) := by
      by_cases hi0 : i.1 = 0
      · simp [hi0, hsin0]
      · let jL : Fin N := ⟨i.1 - 1, by omega⟩
        have hsum :
            ∑ j : Fin N, (if j.1 + 1 = i.1 then Real.sin ((i.1 : ℝ) * θ) else 0) =
              ∑ j : Fin N, (if j = jL then Real.sin ((i.1 : ℝ) * θ) else 0) := by
          congr 1; ext j
          by_cases h : j.1 + 1 = i.1
          · have heq : j = jL := by ext; dsimp only [jL]; omega
            rw [ite_eq_left h, ite_eq_left heq]
          · have hne : j ≠ jL := by intro heq; subst heq; dsimp only [jL] at h; omega
            rw [ite_eq_right h, ite_eq_right hne]
        rw [hsum]
        simp
    have hright :
        ∑ j : Fin N, (if i.1 + 1 = j.1 then Real.sin (((i.1 : ℝ) + 2) * θ) else 0) =
          Real.sin (((i.1 : ℝ) + 2) * θ) := by
      by_cases hiN : i.1 + 1 < N
      · let jR : Fin N := ⟨i.1 + 1, hiN⟩
        have hsum :
            ∑ j : Fin N, (if i.1 + 1 = j.1 then Real.sin (((i.1 : ℝ) + 2) * θ) else 0) =
              ∑ j : Fin N, (if j = jR then Real.sin (((i.1 : ℝ) + 2) * θ) else 0) := by
          congr 1; ext j
          by_cases h : i.1 + 1 = j.1
          · have heq : j = jR := by ext; dsimp only [jR]; omega
            simp [h, heq]
          · have hne : j ≠ jR := by intro heq; subst heq; dsimp only [jR] at h; omega
            simp [h, hne]
        rw [hsum]
        simp
      · have : ∀ j : Fin N, ¬(i.1 + 1 = j.1) := by intro j; omega
        have hi_eq : (i.1 : ℝ) + 2 = (N : ℝ) + 1 := by
          have : i.1 + 1 = N := by omega
          exact_mod_cast congrArg (· + 1) this
        simp [this, hi_eq, hsinN]
    rw [hleft, hright]
    have hx : Real.pi * (k : ℝ) * ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) = ((i.1 : ℝ) + 1) * θ := by
      dsimp only [θ]; ring
    rw [hx]
    have hm1 : (i.1 : ℝ) * θ = ((i.1 : ℝ) + 1) * θ - θ := by ring
    have hp1 : ((i.1 : ℝ) + 2) * θ = ((i.1 : ℝ) + 1) * θ + θ := by ring
    rw [hm1, hp1]
    exact sin_sub_add_sin_add (((i.1 : ℝ) + 1) * θ) θ
  · have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hgt : (2235 : ℝ) / 1000 < Real.sqrt 5 := by
      have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith [hsq, hpos]
    refine ⟨⟨by nlinarith [hsq], by nlinarith [hsq]⟩, ⟨by ring, by linarith⟩,
      ⟨by ring, by linarith⟩⟩

/-- Cycle adjacency matrix `C_N` over `ZMod N` for an annulene ring. -/
def cycleAdj (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  fun i j => if j = i + 1 ∨ j = i - 1 then 1 else 0

/-- Discrete Fourier mode on the annulene cycle `ZMod N`. -/
noncomputable def cycleVec (N : ℕ) (k : ℕ) (j : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (N : ℂ))

private lemma exp_zmod_shift (N : ℕ) [NeZero N] (k : ℕ) (j : ZMod N) (d : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((j + (d : ZMod N)).val : ℕ) : ℂ) /
      (N : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) * cycleVec N k j := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [cycleVec, ← Complex.exp_add]
  have hmod : (((j + (d : ZMod N)).val : ℤ) - (j.val : ℤ) - d) % (N : ℤ) = 0 := by
    have hz : (((((j + (d : ZMod N)).val : ℤ) - (j.val : ℤ) - d) : ℤ) : ZMod N) = 0 := by
      push_cast
      simp
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hz)
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have hqC : (((j + (d : ZMod N)).val : ℕ) : ℂ) = (j.val : ℂ) + (d : ℂ) + (q : ℂ) * (N : ℂ) := by
    have hZ : ((j + (d : ZMod N)).val : ℤ) = (j.val : ℤ) + d + (N : ℤ) * q := by linarith
    have hC := congrArg (fun x : ℤ => (x : ℂ)) hZ
    push_cast at hC
    rw [hC]
    ring
  rw [hqC]
  have hsplit :
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((j.val : ℂ) + (d : ℂ) + (q : ℂ) * (N : ℂ)) /
        (N : ℂ) =
      (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ) +
        2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (N : ℂ)) +
      ((k : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by
    field_simp [hN0]
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Theorem (`thm:huckel-4n2`): Frost-Musulin cycle spectrum `2 cos(2πk/N)` for all `N ≥ 3`,
conjugate pair degeneracy, Hückel `4n+2` closed-shell aromatic gap (modes `1..n` strictly bonding
and `n+1` strictly antibonding), and antiaromatic `4n` non-bonding degeneracy (`k = n`). -/
theorem thm_huckel_4n_plus_2 (N : ℕ) [NeZero N] (hN : 3 ≤ N) (k : ℕ) :
    (cycleAdj N).mulVec (cycleVec N k) =
      ((2 * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) • cycleVec N k ∧
    (k ≤ N →
      Real.cos (2 * Real.pi * ((N - k : ℕ) : ℝ) / (N : ℝ)) =
        Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ m : ℕ, 1 ≤ m → m ≤ n →
        0 < 2 * Real.cos (2 * Real.pi * (m : ℝ) / ((4 * n + 2 : ℕ) : ℝ))) ∧
      2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((4 * n + 2 : ℕ) : ℝ)) < 0 ∧
      2 * Real.cos (2 * Real.pi * (n : ℝ) / ((4 * n : ℕ) : ℝ)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, cycleAdj]
    have hne : i + 1 ≠ i - 1 := by
      intro heq
      have h2 : (2 : ZMod N) = 0 := by
        have := congrArg (fun x => x - (i - 1)) heq
        have h1 : (1 : ZMod N) + 1 = 0 := by
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        rw [show (2 : ZMod N) = 1 + 1 by norm_num]
        exact h1
      have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hsum :
        ∑ j : ZMod N, (if j = i + 1 ∨ j = i - 1 then (1 : ℂ) else 0) * cycleVec N k j =
          cycleVec N k (i + 1) + cycleVec N k (i - 1) := by
      have hsplit : ∀ j : ZMod N,
          (if j = i + 1 ∨ j = i - 1 then (1 : ℂ) else 0) * cycleVec N k j =
            (if j = i + 1 then cycleVec N k j else 0) +
            (if j = i - 1 then cycleVec N k j else 0) := by
        intro j
        by_cases h1 : j = i + 1
        · subst h1; simp [hne]
        · by_cases h2 : j = i - 1
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp
    rw [hsum]
    have hp := exp_zmod_shift N k i 1
    have hm := exp_zmod_shift N k i (-1)
    have harg_p : (i + ((1 : ℤ) : ZMod N)) = i + 1 := by simp
    have harg_m : (i + ((-1 : ℤ) : ZMod N)) = i - 1 := by push_cast; ring
    rw [harg_p] at hp
    rw [harg_m] at hm
    change Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((i + 1).val : ℂ) / (N : ℂ)) +
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((i - 1).val : ℂ) / (N : ℂ)) = _
    rw [hp, hm, ← add_mul]
    congr 1
    set θ : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
    have hθp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((1 : ℤ) : ℂ) / (N : ℂ) =
        (θ : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    have hθm : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((-1 : ℤ) : ℂ) / (N : ℂ) =
        -((θ : ℂ) * Complex.I) := by
      dsimp only [θ]; push_cast; ring
    rw [hθp, hθm, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
      neg_mul]
    ring
  · intro hk
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have harg : 2 * Real.pi * ((N - k : ℕ) : ℝ) / (N : ℝ) =
        2 * Real.pi - 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hk]
      field_simp [hN0]
    rw [harg, Real.cos_two_pi_sub]
  · intro n hn
    have hden1 : (0 : ℝ) < (4 * n + 2 : ℕ) := by positivity
    have hden2 : (0 : ℝ) < (4 * n : ℕ) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · intro m hm1 hmn
      have harg_pos : 0 < 2 * Real.pi * (m : ℝ) / ((4 * n + 2 : ℕ) : ℝ) := by positivity
      have harg_lt : 2 * Real.pi * (m : ℝ) / ((4 * n + 2 : ℕ) : ℝ) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hden1 (by positivity)]
        have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        have hcast : ((4 * n + 2 : ℕ) : ℝ) = 4 * (n : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        nlinarith [Real.pi_pos]
      have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
      linarith
    · have harg_gt : Real.pi / 2 < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((4 * n + 2 : ℕ) : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hden1]
        have h1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        have h2 : ((4 * n + 2 : ℕ) : ℝ) = 4 * (n : ℝ) + 2 := by push_cast; ring
        rw [h1, h2]
        nlinarith [Real.pi_pos]
      have harg_lt : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((4 * n + 2 : ℕ) : ℝ) < 3 * Real.pi / 2 := by
        rw [div_lt_div_iff₀ hden1 (by positivity)]
        have h1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        have h2 : ((4 * n + 2 : ℕ) : ℝ) = 4 * (n : ℝ) + 2 := by push_cast; ring
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [h1, h2]
        nlinarith [Real.pi_pos]
      have hcos : Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((4 * n + 2 : ℕ) : ℝ)) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt harg_gt (by linarith)
      linarith
    · have hn0 : (n : ℝ) ≠ 0 := by positivity
      have harg : 2 * Real.pi * (n : ℝ) / ((4 * n : ℕ) : ℝ) = Real.pi / 2 := by
        have hcast : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
        rw [hcast]
        field_simp [hn0]
        ring
      rw [harg, Real.cos_pi_div_two, mul_zero]

/-- Occupation bit of site `s` in 4-qubit Fock basis state `b`. -/
def occBit (b : Fin 16) (s : Fin 4) : ℕ :=
  (b.1 >>> s.1) &&& 1

/-- Total π-electron particle number in 4-qubit Fock basis state `b`. -/
def fockWeight (b : Fin 16) : ℕ :=
  occBit b 0 + occBit b 1 + occBit b 2 + occBit b 3

/-- Whether two 4-qubit basis states differ by a single nearest-neighbor hop on bond `(e, e+1)`. -/
def isFockHop (e : Fin 3) (i j : Fin 16) : Bool :=
  (occBit i ⟨e.1, by omega⟩ != occBit i ⟨e.1 + 1, by omega⟩) &&
    (j.1 == ((i.1 ^^^ (1 <<< e.1)) ^^^ (1 <<< (e.1 + 1))))

/-- Explicit `16 × 16` Fock-space particle-number operator `N`. -/
def fockNum : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.diagonal fun b => (fockWeight b : ℝ)

/-- Parametric `16 × 16` second-quantized 4-site Hückel Hamiltonian `H(α, β)`. -/
def fockHuckel (α : Fin 4 → ℝ) (β : Fin 3 → ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  fun i j =>
    (if i = j then ∑ s : Fin 4, if occBit i s = 1 then α s else 0 else 0) +
    (∑ e : Fin 3, if isFockHop e i j then -β e else 0)

private lemma isFockHop_symm (e : Fin 3) (i j : Fin 16) :
    isFockHop e i j = isFockHop e j i := by
  fin_cases e <;> fin_cases i <;> fin_cases j <;> decide

private lemma isFockHop_weight (e : Fin 3) (i j : Fin 16) (h : isFockHop e i j = true) :
    fockWeight i = fockWeight j := by
  fin_cases e <;> fin_cases i <;> fin_cases j <;> simp_all [fockWeight, occBit, isFockHop]

/-- Theorem (`thm:fock16-conservation`): for all site energies `α` and hopping integrals `β`,
the `16 × 16` Fock Hamiltonian `H(α, β)` is real symmetric and strictly commutes with total
particle number `N`. -/
theorem thm_fock16_conservation (α : Fin 4 → ℝ) (β : Fin 3 → ℝ) :
    (fockHuckel α β)ᵀ = fockHuckel α β ∧
      fockNum * fockHuckel α β = fockHuckel α β * fockNum := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, fockHuckel, eq_comm, isFockHop_symm]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij]
  · ext i j
    simp only [fockNum, Matrix.diagonal_mul, Matrix.mul_diagonal, fockHuckel]
    by_cases hij : i = j
    · subst hij; ring
    · simp only [hij, ↓reduceIte, zero_add]
      rw [Finset.mul_sum, Finset.sum_mul]
      congr 1; ext e
      by_cases hh : isFockHop e i j = true
      · simp [hh, isFockHop_weight e i j hh]; ring
      · simp [hh]

/-- Single-particle 4-site Hückel matrix `H_4(α, β)`. -/
def huckel4Mat (α : Fin 4 → ℝ) (β : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    match i.1, j.1 with
    | 0, 0 => α 0 | 1, 1 => α 1 | 2, 2 => α 2 | 3, 3 => α 3
    | 0, 1 | 1, 0 => -β 0
    | 1, 2 | 2, 1 => -β 1
    | 2, 3 | 3, 2 => -β 2
    | _, _ => 0

/-- Even-bond hopping part of `H_4`: bonds `(0, 1)` and `(2, 3)`. -/
def hEven (β : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    match i.1, j.1 with
    | 0, 1 | 1, 0 => -β 0
    | 2, 3 | 3, 2 => -β 2
    | _, _ => 0

/-- Odd-bond hopping part of `H_4`: bond `(1, 2)`. -/
def hOdd (β : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    match i.1, j.1 with
    | 1, 2 | 2, 1 => -β 1
    | _, _ => 0

/-- Theorem (`thm:gershgorin-trotter`): every eigenvalue of `H_4(α, β)` obeys the Gershgorin bound
`|λ| ≤ A + 2B` whenever `|α_i| ≤ A` and `|β_e| ≤ B`, and the even/odd Trotter commutator
`C = [H_even, H_odd]` is skew-symmetric with exact Frobenius norm squared `2 β₁² (β₀² + β₂²)`. -/
theorem thm_gershgorin_and_trotter (α : Fin 4 → ℝ) (β : Fin 3 → ℝ) (A B : ℝ)
    (hA : ∀ i : Fin 4, |α i| ≤ A) (hB : ∀ e : Fin 3, |β e| ≤ B) :
    (∀ (lam : ℝ) (v : Fin 4 → ℝ),
      v ≠ 0 → (huckel4Mat α β).mulVec v = lam • v → |lam| ≤ A + 2 * B) ∧
    (let C := hEven β * hOdd β - hOdd β * hEven β
     Cᵀ = -C ∧
     (∑ i : Fin 4, ∑ j : Fin 4, (C i j) ^ 2) = 2 * (β 1) ^ 2 * ((β 0) ^ 2 + (β 2) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro lam v hv heig
    obtain ⟨i, -, hmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun j => |v j|)
        Finset.univ_nonempty
    have hvi_pos : 0 < |v i| := by
      by_contra hle
      have hzero : |v i| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      apply hv
      ext j
      have := hmax j (Finset.mem_univ j)
      exact abs_eq_zero.mp (le_antisymm (this.trans_eq hzero) (abs_nonneg _))
    have hrow := congrFun heig i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four] at hrow
    have habs : |lam| * |v i| ≤ (∑ j : Fin 4, |huckel4Mat α β i j|) * |v i| := by
      rw [← abs_mul, ← hrow]
      calc
        |huckel4Mat α β i 0 * v 0 + huckel4Mat α β i 1 * v 1 +
            huckel4Mat α β i 2 * v 2 + huckel4Mat α β i 3 * v 3|
            ≤ |huckel4Mat α β i 0| * |v 0| + |huckel4Mat α β i 1| * |v 1| +
              |huckel4Mat α β i 2| * |v 2| + |huckel4Mat α β i 3| * |v 3| := by
              have h1 := abs_add_le (huckel4Mat α β i 0 * v 0 + huckel4Mat α β i 1 * v 1 +
                huckel4Mat α β i 2 * v 2) (huckel4Mat α β i 3 * v 3)
              have h2 := abs_add_le (huckel4Mat α β i 0 * v 0 + huckel4Mat α β i 1 * v 1)
                (huckel4Mat α β i 2 * v 2)
              have h3 := abs_add_le (huckel4Mat α β i 0 * v 0) (huckel4Mat α β i 1 * v 1)
              simp_rw [abs_mul] at h1 h2 h3
              linarith
        _ ≤ |huckel4Mat α β i 0| * |v i| + |huckel4Mat α β i 1| * |v i| +
              |huckel4Mat α β i 2| * |v i| + |huckel4Mat α β i 3| * |v i| := by
              have h0 := mul_le_mul_of_nonneg_left (hmax 0 (Finset.mem_univ _))
                (abs_nonneg (huckel4Mat α β i 0))
              have h1 := mul_le_mul_of_nonneg_left (hmax 1 (Finset.mem_univ _))
                (abs_nonneg (huckel4Mat α β i 1))
              have h2 := mul_le_mul_of_nonneg_left (hmax 2 (Finset.mem_univ _))
                (abs_nonneg (huckel4Mat α β i 2))
              have h3 := mul_le_mul_of_nonneg_left (hmax 3 (Finset.mem_univ _))
                (abs_nonneg (huckel4Mat α β i 3))
              linarith
        _ = (∑ j : Fin 4, |huckel4Mat α β i j|) * |v i| := by
              simp only [Fin.sum_univ_four]; ring
    have hlam_le : |lam| ≤ ∑ j : Fin 4, |huckel4Mat α β i j| :=
      le_of_mul_le_mul_right habs hvi_pos
    have hrow_bd : ∑ j : Fin 4, |huckel4Mat α β i j| ≤ A + 2 * B := by
      have hB0 : 0 ≤ B := (abs_nonneg (β 0)).trans (hB 0)
      fin_cases i <;>
        simp [Fin.sum_univ_four, huckel4Mat] <;>
        linarith [hA 0, hA 1, hA 2, hA 3, hB 0, hB 1, hB 2]
    exact hlam_le.trans hrow_bd
  · refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.transpose_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
          hEven, hOdd] <;> ring
    · simp [Fin.sum_univ_four, Matrix.sub_apply, Matrix.mul_apply, hEven, hOdd]
      ring

end

end BotgeChemLean
