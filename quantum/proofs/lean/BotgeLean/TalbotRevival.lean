/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.BellTsirelson
public import BotgeLean.FejerAnalysis
public import BotgeLean.QuadraticGauss

/-!
# Fractional Talbot revivals, Talbot–Bell zero-MI bridge, and Faulhaber speed limit

Develops the quantum-mechanical consequences of `U_quad(τ) = Fᴴ diag(e^{-2π i τ m²}) F` on
`Fin (2 ^ n)` (`N = 2 ^ n`):

1. Born probabilities `talbotProb1D` / `talbotProb2D`, normalization, universal time-reversal
   symmetry `P₁(1 - τ; -y mod N) = P₁(τ; y)`, Loschmidt echo symmetry `P₁(1 - τ; 0) = P₁(τ; 0)`,
   and `PR_{2D}(1 - τ) = PR_{2D}(τ)` / `H₂(1 - τ) = H₂(τ)`.
2. Exact dyadic fractional revivals: for `1 ≤ r ≤ n`, odd `p`, and `τ = p / 2^{r+1}`,
   zero leakage off `2^{n-r} ℤ/Nℤ` and uniform weight `2^{-r}` on all `2^r` revival sites
   (2D `PR_{2D} = 4^r`, flat Rényi-`α` entropy `H_α = 2r`, and `r = n` MUB chirp).
3. Talbot–Bell zero-MI bridge: `|Ψ_quad(τ)⟩ = (I ⊗ U_quad(τ))|Φ⁺⟩` has maximal entanglement
   entropy `n`, saturates Tsirelson `2√2` with no-signaling for all `τ`, yet computational-basis
   mutual information `I(B;O) = n - r` hits `0` bits at the MUB chirp `τ = 1 / (2N)`.
4. Flat momentum entropy `H_p(τ) = n`, Maassen–Uffink range `H_x + H_p ∈ [n, 2n]`, exact
   Faulhaber variance `Var(m²) = (N - 1)(N + 1)(2N - 1)(8N - 11) / 180`, and discrete
   Mandelstam–Tamm speed limit.
-/

namespace BotgeLean

open scoped Matrix

@[expose] public section

/-! ### Born probabilities, normalization, and time-reversal / echo symmetry -/

/-- 1D Talbot Born probability `P₁(τ; y) = |⟨y | U_quad(τ) | 0⟩|²`. -/
noncomputable def talbotProb1D (n : ℕ) (τ : ℝ) (y : Fin (2 ^ n)) : ℝ :=
  ‖quadProp n τ y ⟨0, Nat.two_pow_pos n⟩‖ ^ 2

/-- 2D separable Talbot Born probability `P₂(τ; x, y) = P₁(τ; x) · P₁(τ; y)`. -/
noncomputable def talbotProb2D (n : ℕ) (τ : ℝ) (x y : Fin (2 ^ n)) : ℝ :=
  talbotProb1D n τ x * talbotProb1D n τ y

/-- 2D participation ratio `PR_{2D}(τ) = (∑_{x,y} P₂(τ; x, y)²)⁻¹`. -/
noncomputable def talbotPR2D (n : ℕ) (τ : ℝ) : ℝ :=
  (∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), talbotProb2D n τ x y ^ 2)⁻¹

/-- 1D Shannon entropy `H₁(τ) = ∑_y (-P₁ log₂ P₁)` (skipping zero-probability sites). -/
noncomputable def talbotEntropy1D (n : ℕ) (τ : ℝ) : ℝ :=
  ∑ y : Fin (2 ^ n),
    if talbotProb1D n τ y = 0 then 0 else negMulLogReal (talbotProb1D n τ y)

/-- 2D separable Shannon entropy `H₂(τ) = 2 H₁(τ)`. -/
noncomputable def talbotEntropy2D (n : ℕ) (τ : ℝ) : ℝ :=
  2 * talbotEntropy1D n τ

/-- Nonnegativity of `talbotProb1D`. -/
theorem talbotProb1D_nonneg (n : ℕ) (τ : ℝ) (y : Fin (2 ^ n)) :
    0 ≤ talbotProb1D n τ y := sq_nonneg _

/-- Upper bound `talbotProb1D ≤ 1`. -/
theorem talbotProb1D_le_one (n : ℕ) (τ : ℝ) (y : Fin (2 ^ n)) :
    talbotProb1D n τ y ≤ 1 := by
  have hsum : ∑ k : Fin (2 ^ n), talbotProb1D n τ k = 1 := by
    have hL : (quadProp n τ)ᴴ * quadProp n τ = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (quadProp_unitary n τ)
    have h00 := congrFun (congrFun hL ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
    have hsumC : ∑ k : Fin (2 ^ n), ((talbotProb1D n τ k : ℝ) : ℂ) = 1 := by
      rw [← h00]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, talbotProb1D, Complex.star_def]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast hsumC
  rw [← hsum]
  exact Finset.single_le_sum (fun k _ => talbotProb1D_nonneg n τ k) (Finset.mem_univ y)

/-- Normalization `∑_y P₁(τ; y) = 1` from unitarity of `quadProp n τ`. -/
theorem talbotProb1D_sum_eq_one (n : ℕ) (τ : ℝ) :
    ∑ y : Fin (2 ^ n), talbotProb1D n τ y = 1 := by
  have hL : (quadProp n τ)ᴴ * quadProp n τ = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (quadProp_unitary n τ)
  have h00 := congrFun (congrFun hL ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
  have hsumC : ∑ y : Fin (2 ^ n), ((talbotProb1D n τ y : ℝ) : ℂ) = 1 := by
    rw [← h00]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.conjTranspose_apply, talbotProb1D, Complex.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast hsumC

/-- Normalization `∑_{x,y} P₂(τ; x, y) = 1`. -/
theorem talbotProb2D_sum_eq_one (n : ℕ) (τ : ℝ) :
    ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), talbotProb2D n τ x y = 1 := by
  unfold talbotProb2D
  simp_rw [← Finset.mul_sum, talbotProb1D_sum_eq_one, mul_one]
  exact talbotProb1D_sum_eq_one n τ

/-- 2D participation ratio factors as the square of the 1D participation ratio. -/
theorem talbotPR2D_eq_sq (n : ℕ) (τ : ℝ) :
    talbotPR2D n τ = ((∑ y : Fin (2 ^ n), talbotProb1D n τ y ^ 2)⁻¹) ^ 2 := by
  unfold talbotPR2D talbotProb2D
  have hsum :
      ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), (talbotProb1D n τ x * talbotProb1D n τ y) ^ 2 =
        (∑ y : Fin (2 ^ n), talbotProb1D n τ y ^ 2) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hsum, inv_pow]

/-- Universal time-reversal symmetry: `P₁(1 - τ; -y mod N) = P₁(τ; y)` for all real `τ`. -/
theorem talbotProb1D_one_sub_reflect (n : ℕ) (τ : ℝ) (y : Fin (2 ^ n)) :
    talbotProb1D n (1 - τ) ⟨(2 ^ n - y.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ =
      talbotProb1D n τ y := by
  unfold talbotProb1D
  have hstep :
      quadProp n (1 - τ) ⟨(2 ^ n - y.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
          ⟨0, Nat.two_pow_pos n⟩ =
        star (quadProp n τ y ⟨0, Nat.two_pow_pos n⟩) := by
    rw [show 1 - τ = -τ + 1 by ring, quadProp_periodic, ← quadProp_conjTranspose]
    have h1 : (quadProp n τ)ᴴ
        ⟨(2 ^ n - y.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ ⟨0, Nat.two_pow_pos n⟩ =
      star (quadProp n τ ⟨0, Nat.two_pow_pos n⟩
        ⟨(2 ^ n - y.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩) := rfl
    rw [h1, quadProp_circulant]
    congr 2
    have hmod : (0 + (2 ^ n - (2 ^ n - y.1) % 2 ^ n)) % 2 ^ n = y.1 := by
      by_cases hy0 : y.1 = 0
      · simp [hy0]
      · have hlt : 2 ^ n - y.1 < 2 ^ n := by omega
        rw [Nat.mod_eq_of_lt hlt, zero_add, show 2 ^ n - (2 ^ n - y.1) = y.1 by omega,
          Nat.mod_eq_of_lt y.isLt]
    exact Fin.ext hmod
  rw [hstep, norm_star]

/-- Exact Loschmidt echo symmetry: `P₁(1 - τ; 0) = P₁(τ; 0)` for all real `τ`. -/
theorem talbotProb1D_echo_sym (n : ℕ) (τ : ℝ) :
    talbotProb1D n (1 - τ) ⟨0, Nat.two_pow_pos n⟩ =
      talbotProb1D n τ ⟨0, Nat.two_pow_pos n⟩ := by
  have h := talbotProb1D_one_sub_reflect n τ ⟨0, Nat.two_pow_pos n⟩
  simpa [Nat.mod_self] using h

/-- Reflection permutation equivalence on `Fin (2 ^ n)`. -/
def reflectEquiv (n : ℕ) : Fin (2 ^ n) ≃ Fin (2 ^ n) where
  toFun y := ⟨(2 ^ n - y.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  invFun y := ⟨(2 ^ n - y.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  left_inv y := by
    apply Fin.ext
    dsimp only
    by_cases hy0 : y.1 = 0
    · simp [hy0]
    · have hlt : 2 ^ n - y.1 < 2 ^ n := by omega
      rw [Nat.mod_eq_of_lt hlt, show 2 ^ n - (2 ^ n - y.1) = y.1 by omega,
        Nat.mod_eq_of_lt y.isLt]
  right_inv y := by
    apply Fin.ext
    dsimp only
    by_cases hy0 : y.1 = 0
    · simp [hy0]
    · have hlt : 2 ^ n - y.1 < 2 ^ n := by omega
      rw [Nat.mod_eq_of_lt hlt, show 2 ^ n - (2 ^ n - y.1) = y.1 by omega,
        Nat.mod_eq_of_lt y.isLt]

/-- `PR_{2D}(1 - τ) = PR_{2D}(τ)` for all real `τ`. -/
theorem talbotPR2D_one_sub (n : ℕ) (τ : ℝ) :
    talbotPR2D n (1 - τ) = talbotPR2D n τ := by
  rw [talbotPR2D_eq_sq, talbotPR2D_eq_sq]
  congr 2
  refine Equiv.sum_comp (reflectEquiv n) (fun y => talbotProb1D n (1 - τ) y ^ 2) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  change talbotProb1D n (1 - τ) ⟨(2 ^ n - y.1) % 2 ^ n, _⟩ ^ 2 = _
  rw [talbotProb1D_one_sub_reflect]

/-- `H₂(1 - τ) = H₂(τ)` for all real `τ`. -/
theorem talbotEntropy2D_one_sub (n : ℕ) (τ : ℝ) :
    talbotEntropy2D n (1 - τ) = talbotEntropy2D n τ := by
  unfold talbotEntropy2D talbotEntropy1D
  congr 1
  refine (Equiv.sum_comp (reflectEquiv n)
    (fun y => if talbotProb1D n (1 - τ) y = 0 then 0
      else negMulLogReal (talbotProb1D n (1 - τ) y))).symm.trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  change (if talbotProb1D n (1 - τ) ⟨(2 ^ n - y.1) % 2 ^ n, _⟩ = 0 then 0
    else negMulLogReal (talbotProb1D n (1 - τ) ⟨(2 ^ n - y.1) % 2 ^ n, _⟩)) = _
  rw [talbotProb1D_one_sub_reflect]

/-! ### Exact dyadic fractional Talbot revivals -/

/-- Entry formula for `U_quad(p / 2^{r+1})_{y, 0}` as a normalized sum of period `2^{r+1}`. -/
private lemma quadProp_dyadic_col0 (n r : ℕ) (p : ℤ) (y : Fin (2 ^ n)) :
    quadProp n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y ⟨0, Nat.two_pow_pos n⟩ =
      ((2 ^ n : ℕ) : ℂ)⁻¹ *
        ∑ m ∈ Finset.range (2 ^ n),
          Complex.exp (2 * Real.pi * Complex.I *
            (-((y.1 : ℂ) * (m : ℂ)) / ((2 ^ n : ℕ) : ℂ) -
              (p : ℂ) * (m : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ))) := by
  rw [quadProp_entry_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have h1 : ((0 : ℕ) : ℂ) - (y.1 : ℂ) = -(y.1 : ℂ) := by simp
  rw [h1]
  push_cast
  ring

/-- Helper: splitting `∑_{m < A * B} f(m)` into `∑_{q < A} ∑_{t < B} f(q * B + t)`. -/
private lemma sum_range_mul_eq_double (A B : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.range (A * B), f m =
      ∑ q ∈ Finset.range A, ∑ t ∈ Finset.range B, f (q * B + t) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [show (A + 1) * B = A * B + B by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Exact zero leakage at dyadic fractional revivals:
for `1 ≤ r ≤ n` and odd `p`, `⟨y | U_quad(p / 2^{r+1}) | 0⟩ = 0` whenever `2^{n-r} ∤ y`. -/
theorem talbot_dyadic_zero_leakage (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (p : ℤ)
    (y : Fin (2 ^ n)) (hndvd : ¬ (2 ^ (n - r) ∣ y.1)) :
    quadProp n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y ⟨0, Nat.two_pow_pos n⟩ = 0 ∧
      talbotProb1D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y = 0 := by
  have hamp : quadProp n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y ⟨0, Nat.two_pow_pos n⟩ = 0 := by
    rw [quadProp_dyadic_col0 n r p y]
    set B : ℕ := 2 ^ r
    set A : ℕ := 2 ^ (n - r)
    have hAB : A * B = 2 ^ n := by
      dsimp [A, B]; rw [← pow_add, show n - r + r = n by omega]
    have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne'
    have hA0 : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos (n - r)).ne'
    have hsum0 :
        ∑ m ∈ Finset.range (2 ^ n),
          Complex.exp (2 * Real.pi * Complex.I *
            (-((y.1 : ℂ) * (m : ℂ)) / ((2 ^ n : ℕ) : ℂ) -
              (p : ℂ) * (m : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ))) = 0 := by
      rw [show Finset.range (2 ^ n) = Finset.range (A * B) by rw [hAB],
        sum_range_mul_eq_double, Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hfactor : ∀ q : ℕ,
          Complex.exp (2 * Real.pi * Complex.I *
            (-((y.1 : ℂ) * ((q * B + t : ℕ) : ℂ)) / ((2 ^ n : ℕ) : ℂ) -
              (p : ℂ) * ((q * B + t : ℕ) : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I *
            (-((y.1 : ℂ) * (t : ℂ)) / ((2 ^ n : ℕ) : ℂ) -
              (p : ℂ) * (t : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (-((y.1 : ℂ) / (A : ℂ))) * (q : ℂ)) := by
        intro q
        have h2r1 : (2 ^ (r + 1) : ℕ) = 2 * B := by dsimp [B]; rw [pow_succ]; ring
        have hN_eq : ((2 ^ n : ℕ) : ℂ) = (A : ℂ) * (B : ℂ) := by exact_mod_cast hAB.symm
        have hq2 : 2 ∣ B := by dsimp [B]; exact dvd_pow_self 2 (by omega)
        rcases hq2 with ⟨c, hc⟩
        have harg :
            2 * Real.pi * Complex.I *
              (-((y.1 : ℂ) * ((q * B + t : ℕ) : ℂ)) / ((2 ^ n : ℕ) : ℂ) -
                (p : ℂ) * ((q * B + t : ℕ) : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ)) =
              2 * Real.pi * Complex.I *
                (-((y.1 : ℂ) * (t : ℂ)) / ((2 ^ n : ℕ) : ℂ) -
                  (p : ℂ) * (t : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ)) +
              2 * Real.pi * Complex.I * (-((y.1 : ℂ) / (A : ℂ))) * (q : ℂ) +
              ((-p * ((q : ℤ) ^ 2 * (c : ℤ) + (q : ℤ) * (t : ℤ)) : ℤ) : ℂ) *
                (2 * Real.pi * Complex.I) := by
          rw [h2r1, hN_eq]
          have hcC : (B : ℂ) = 2 * (c : ℂ) := by exact_mod_cast hc
          push_cast; field_simp [hA0, hB0]; rw [hcC]; ring
        rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp_rw [hfactor, ← Finset.mul_sum]
      set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (-((y.1 : ℂ) / (A : ℂ))))
      have hz_pow : ∀ q : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * (-((y.1 : ℂ) / (A : ℂ))) * (q : ℂ)) = z ^ q :=
        fun q => by
          dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
      simp_rw [hz_pow]
      have hz_ne1 : z ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiv : -((y.1 : ℂ) / (A : ℂ)) = (k : ℂ) := by
          apply mul_left_cancel₀ h2piI
          calc
            2 * Real.pi * Complex.I * -((y.1 : ℂ) / (A : ℂ)) =
                (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
        have hmul : -(y.1 : ℂ) = (k : ℂ) * (A : ℂ) := by
          have := congrArg (· * (A : ℂ)) hdiv
          field_simp [hA0] at this; rw [this]; ring
        have hint : -(y.1 : ℤ) = k * (A : ℤ) := by exact_mod_cast hmul
        have hdvdZ : (A : ℤ) ∣ (y.1 : ℤ) := ⟨-k, by linarith⟩
        exact hndvd (Int.ofNat_dvd.mp hdvdZ)
      have hz_A : z ^ A = 1 := by
        dsimp [z]; rw [← Complex.exp_nat_mul]
        have harg : (A : ℂ) * (2 * Real.pi * Complex.I * -((y.1 : ℂ) / (A : ℂ))) =
            ((-(y.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hA0]; push_cast; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hz_ne1, hz_A, sub_self, zero_div, mul_zero]
    rw [hsum0, mul_zero]
  exact ⟨hamp, by unfold talbotProb1D; rw [hamp, norm_zero, zero_pow (by decide)]⟩

/-- Helper: every odd integer `p` has an integer inverse `u` modulo `2 ^ k`. -/
private lemma exists_odd_inv_mod_pow_two (p : ℤ) (hp : Odd p) (k : ℕ) :
    ∃ u : ℤ, (2 ^ k : ℤ) ∣ (p * u - 1) := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    rcases ih with ⟨u, h⟩
    rcases h with ⟨q, hq⟩
    by_cases hev : Even q
    · rcases hev with ⟨c, hc⟩
      refine ⟨u, ⟨c, ?_⟩⟩
      rw [pow_succ, hq, hc]; ring
    · have hodd : Odd q := Int.not_even_iff_odd.mp hev
      rcases hodd with ⟨c, hc⟩
      rcases hp with ⟨j, rfl⟩
      refine ⟨u + 2 ^ k, ⟨c + j + 1, ?_⟩⟩
      rw [pow_succ]
      have h1 : (2 * j + 1) * (u + 2 ^ k) - 1 =
          ((2 * j + 1) * u - 1) + (2 * j + 1) * 2 ^ k := by ring
      rw [h1, hq, hc]
      ring

/-- Exact uniform revival weight at dyadic points:
for `1 ≤ r ≤ n`, odd `p`, and `2^{n-r} ∣ y`, `P₁(p / 2^{r+1}; y) = 2^{-r}`. -/
theorem talbot_dyadic_uniform (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (p : ℤ) (hp : Odd p)
    (y : Fin (2 ^ n)) (hdvd : 2 ^ (n - r) ∣ y.1) :
    talbotProb1D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y = ((2 ^ r : ℕ) : ℝ)⁻¹ := by
  rcases hdvd with ⟨s, hs⟩
  set B : ℕ := 2 ^ r
  set A : ℕ := 2 ^ (n - r)
  have hAB : A * B = 2 ^ n := by dsimp [A, B]; rw [← pow_add, show n - r + r = n by omega]
  have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne'
  have hA0 : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos (n - r)).ne'
  have h2r1_ne : ((2 ^ (r + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos (r + 1)).ne'
  -- Step 1: reduce sum over 2^n to A times a sum over B = 2^r
  have hcol :
      quadProp n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y ⟨0, Nat.two_pow_pos n⟩ =
        (B : ℂ)⁻¹ *
          ∑ t ∈ Finset.range B,
            Complex.exp (2 * Real.pi * Complex.I *
              (-(s : ℂ) * (t : ℂ) / (B : ℂ) -
                (p : ℂ) * (t : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ))) := by
    rw [quadProp_dyadic_col0 n r p y,
      show Finset.range (2 ^ n) = Finset.range (A * B) by rw [hAB], sum_range_mul_eq_double]
    have hconst : ∀ q ∈ Finset.range A,
        ∑ t ∈ Finset.range B,
          Complex.exp (2 * Real.pi * Complex.I *
            (-((y.1 : ℂ) * ((q * B + t : ℕ) : ℂ)) / ((2 ^ n : ℕ) : ℂ) -
              (p : ℂ) * ((q * B + t : ℕ) : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ))) =
        ∑ t ∈ Finset.range B,
          Complex.exp (2 * Real.pi * Complex.I *
            (-(s : ℂ) * (t : ℂ) / (B : ℂ) -
              (p : ℂ) * (t : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ))) := by
      intro q _
      refine Finset.sum_congr rfl fun t _ => ?_
      have h2r1 : (2 ^ (r + 1) : ℕ) = 2 * B := by dsimp [B]; rw [pow_succ]; ring
      have hN_eq : ((2 ^ n : ℕ) : ℂ) = (A : ℂ) * (B : ℂ) := by exact_mod_cast hAB.symm
      have hq2 : 2 ∣ B := by dsimp [B]; exact dvd_pow_self 2 (by omega)
      rcases hq2 with ⟨c, hc⟩
      have harg :
          2 * Real.pi * Complex.I *
            (-((y.1 : ℂ) * ((q * B + t : ℕ) : ℂ)) / ((2 ^ n : ℕ) : ℂ) -
              (p : ℂ) * ((q * B + t : ℕ) : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ)) =
            2 * Real.pi * Complex.I *
              (-(s : ℂ) * (t : ℂ) / (B : ℂ) -
                (p : ℂ) * (t : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ)) +
            ((-(s : ℤ) * (q : ℤ) - p * ((q : ℤ) ^ 2 * (c : ℤ) + (q : ℤ) * (t : ℤ)) : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I) := by
        rw [hs, h2r1, hN_eq]
        have hcC : (B : ℂ) = 2 * (c : ℂ) := by exact_mod_cast hc
        push_cast; field_simp [hA0, hB0]; rw [hcC]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hAB_C : ((A : ℂ) * (B : ℂ)) = ((2 ^ n : ℕ) : ℂ) := by exact_mod_cast hAB
    rw [← hAB_C]; push_cast; field_simp [hA0, hB0]
    congr 1; funext x; congr 1; ring
  -- Step 2: double the sum to modulus 2^{r+1} (period B = 2^r) and complete the square
  have hper_B : ∀ t : ℕ,
      Complex.exp (2 * Real.pi * Complex.I *
        (-(s : ℂ) * ((B + t : ℕ) : ℂ) / (B : ℂ) -
          (p : ℂ) * ((B + t : ℕ) : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (-(s : ℂ) * (t : ℂ) / (B : ℂ) -
          (p : ℂ) * (t : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ))) := by
    intro t
    have h2r1 : (2 ^ (r + 1) : ℕ) = 2 * B := by dsimp [B]; rw [pow_succ]; ring
    have hq2 : 2 ∣ B := by dsimp [B]; exact dvd_pow_self 2 (by omega)
    rcases hq2 with ⟨c, hc⟩
    have harg :
        2 * Real.pi * Complex.I *
          (-(s : ℂ) * ((B + t : ℕ) : ℂ) / (B : ℂ) -
            (p : ℂ) * ((B + t : ℕ) : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ)) =
          2 * Real.pi * Complex.I *
            (-(s : ℂ) * (t : ℂ) / (B : ℂ) -
              (p : ℂ) * (t : ℂ) ^ 2 / ((2 ^ (r + 1) : ℕ) : ℂ)) +
          ((-(s : ℤ) - p * ((c : ℤ) + (t : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [h2r1]
      have hcC : (B : ℂ) = 2 * (c : ℂ) := by exact_mod_cast hc
      push_cast; field_simp [hB0]; rw [hcC]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rcases exists_odd_inv_mod_pow_two p hp (r + 1) with ⟨u, hu⟩
  rcases hu with ⟨k, hk⟩
  -- Multiply by 2: 2 * ∑_{t < B} = ∑_{t < 2^{r+1}}
  set M : ℕ := 2 ^ (r + 1)
  have hM : M = B + B := by dsimp [M, B]; rw [pow_succ]; ring
  set shiftZ : ℤ := (s : ℤ) * u
  have hnorm_sum :
      ‖∑ t ∈ Finset.range B,
          Complex.exp (2 * Real.pi * Complex.I *
            (-(s : ℂ) * (t : ℂ) / (B : ℂ) -
              (p : ℂ) * (t : ℂ) ^ 2 / (M : ℂ)))‖ =
        ‖quadGaussSum (-p) M‖ / 2 := by
    have hdbl :
        (2 : ℂ) * ∑ t ∈ Finset.range B,
            Complex.exp (2 * Real.pi * Complex.I *
              (-(s : ℂ) * (t : ℂ) / (B : ℂ) - (p : ℂ) * (t : ℂ) ^ 2 / (M : ℂ))) =
          ∑ t ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I *
              (-(s : ℂ) * (t : ℂ) / (B : ℂ) - (p : ℂ) * (t : ℂ) ^ 2 / (M : ℂ))) := by
      rw [hM, Finset.sum_range_add]
      have hsh : ∑ t ∈ Finset.range B,
          Complex.exp (2 * Real.pi * Complex.I *
            (-(s : ℂ) * ((B + t : ℕ) : ℂ) / (B : ℂ) -
              (p : ℂ) * ((B + t : ℕ) : ℂ) ^ 2 / (((B + B : ℕ) : ℂ)))) =
          ∑ t ∈ Finset.range B,
            Complex.exp (2 * Real.pi * Complex.I *
              (-(s : ℂ) * (t : ℂ) / (B : ℂ) - (p : ℂ) * (t : ℂ) ^ 2 / (((B + B : ℕ) : ℂ)))) :=
        Finset.sum_congr rfl fun t _ => by rw [← hM]; exact hper_B t
      rw [hsh, two_mul]
    -- Factor out completing-the-square phase
    set cNat : ℕ := (shiftZ % (M : ℤ)).toNat
    have hc_mod : (cNat : ℤ) ≡ shiftZ [ZMOD (M : ℤ)] := by
      have hnn : 0 ≤ shiftZ % (M : ℤ) := Int.emod_nonneg _ (by positivity)
      rw [Int.ModEq, show (cNat : ℤ) = shiftZ % (M : ℤ) from Int.toNat_of_nonneg hnn,
        Int.emod_emod]
    have hcomp :
        ∑ t ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I *
              (-(s : ℂ) * (t : ℂ) / (B : ℂ) - (p : ℂ) * (t : ℂ) ^ 2 / (M : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (cNat : ℂ) ^ 2 / (M : ℂ)) *
            ∑ t ∈ Finset.range M,
              Complex.exp (2 * Real.pi * Complex.I * ((-p : ℤ) : ℂ) *
                (((t + cNat : ℕ) : ℂ) ^ 2) / (M : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Complex.exp_add]
      have h2s : (M : ℤ) ∣ (p * (cNat : ℤ) - (s : ℤ)) := by
        have h1 : (M : ℤ) ∣ (p * ((cNat : ℤ) - shiftZ)) :=
          dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hc_mod.symm) p
        have h2 : (M : ℤ) ∣ ((s : ℤ) * (p * u - 1)) :=
          dvd_mul_of_dvd_right ⟨k, hk⟩ (s : ℤ)
        have hsum : p * (cNat : ℤ) - (s : ℤ) =
            p * ((cNat : ℤ) - shiftZ) + (s : ℤ) * (p * u - 1) := by
          dsimp [shiftZ]; ring
        rw [hsum]; exact dvd_add h1 h2
      rcases h2s with ⟨w, hw⟩
      have harg :
          2 * Real.pi * Complex.I *
              (-(s : ℂ) * (t : ℂ) / (B : ℂ) - (p : ℂ) * (t : ℂ) ^ 2 / (M : ℂ)) =
            2 * Real.pi * Complex.I * (p : ℂ) * (cNat : ℂ) ^ 2 / (M : ℂ) +
              2 * Real.pi * Complex.I * ((-p : ℤ) : ℂ) * (((t + cNat : ℕ) : ℂ) ^ 2) / (M : ℂ) +
              ((2 * w * (t : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hwC : (p : ℂ) * (cNat : ℂ) - (s : ℂ) = (M : ℂ) * (w : ℂ) := by exact_mod_cast hw
        have hM2B : (M : ℂ) = 2 * (B : ℂ) := by dsimp [M, B]; rw [pow_succ]; push_cast; ring
        have hsC : (s : ℂ) = (p : ℂ) * (cNat : ℂ) - 2 * (B : ℂ) * (w : ℂ) := by
          rw [hM2B] at hwC; linear_combination -hwC
        rw [hM2B, hsC]
        push_cast; field_simp [hB0]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    -- Reindex (t + cNat) % M on Finset.range M
    have hreindex :
        ∑ t ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * ((-p : ℤ) : ℂ) *
              (((t + cNat : ℕ) : ℂ) ^ 2) / (M : ℂ)) =
          quadGaussSum (-p) M := by
      unfold quadGaussSum
      have hper_M : ∀ a : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * ((-p : ℤ) : ℂ) * ((a : ℂ) ^ 2) / (M : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ((-p : ℤ) : ℂ) *
              (((a % M : ℕ) : ℂ) ^ 2) / (M : ℂ)) := by
        intro a
        have hsplit : a = a % M + (a / M) * M := by rw [Nat.mul_comm, Nat.mod_add_div]
        set q := a / M; set rem := a % M
        have ha :
            2 * Real.pi * Complex.I * ((-p : ℤ) : ℂ) * (((rem + q * M : ℕ) : ℂ) ^ 2) / (M : ℂ) =
              2 * Real.pi * Complex.I * ((-p : ℤ) : ℂ) * ((rem : ℂ) ^ 2) / (M : ℂ) +
              (((-p) * (2 * (rem : ℤ) * (q : ℤ) + (q : ℤ) ^ 2 * (M : ℤ)) : ℤ) : ℂ) *
                (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [h2r1_ne]; ring
        conv_lhs => rw [hsplit]
        rw [ha, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have h1 :
          ∑ t ∈ Finset.range M,
              Complex.exp (2 * Real.pi * Complex.I * ((-p : ℤ) : ℂ) *
                (((t + cNat : ℕ) : ℂ) ^ 2) / (M : ℂ)) =
            ∑ t ∈ Finset.range M,
              Complex.exp (2 * Real.pi * Complex.I * ((-p : ℤ) : ℂ) *
                ((((t + cNat) % M : ℕ) : ℂ) ^ 2) / (M : ℂ)) :=
        Finset.sum_congr rfl fun t _ => hper_M (t + cNat)
      rw [h1]
      have hMpos : 0 < M := Nat.two_pow_pos (r + 1)
      refine Finset.sum_bij (fun t _ => (t + cNat) % M) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_range.mpr (Nat.mod_lt _ hMpos)
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_range] at ht₁ ht₂
        have hz : ((t₁ + cNat : ℕ) : ZMod M) = ((t₂ + cNat : ℕ) : ZMod M) := by
          rw [ZMod.natCast_eq_natCast_iff]; exact heq
        have hz' : (t₁ : ZMod M) = (t₂ : ZMod M) := by push_cast at hz; exact add_right_cancel hz
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt ht₁,
          Nat.mod_eq_of_lt ht₂] at hz'
        exact hz'
      · intro b hb
        rw [Finset.mem_range] at hb
        refine ⟨(b + (M - cNat % M)) % M, Finset.mem_range.mpr (Nat.mod_lt _ hMpos), ?_⟩
        have hc_lt : cNat % M < M := Nat.mod_lt cNat hMpos
        have hz : (((b + (M - cNat % M)) % M + cNat : ℕ) : ZMod M) = (b : ZMod M) := by
          rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hc_lt.le,
            ZMod.natCast_self, ZMod.natCast_mod]; ring
        rw [ZMod.natCast_eq_natCast_iff] at hz
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hb] using hz
      · intro _ _; rfl
    have hphase_norm :
        ‖Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (cNat : ℂ) ^ 2 / (M : ℂ))‖ = 1 := by
      have ha : 2 * Real.pi * Complex.I * (p : ℂ) * (cNat : ℂ) ^ 2 / (M : ℂ) =
          (((2 * Real.pi * (p : ℝ) * (cNat : ℝ) ^ 2 / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [ha, Complex.norm_exp_ofReal_mul_I]
    have hnorm2 := congrArg norm hdbl
    rw [norm_mul, Complex.norm_ofNat, hcomp, hreindex, norm_mul, hphase_norm, one_mul] at hnorm2
    linarith
  -- Step 3: square modulus using `quadGaussSum_pow_two_normSq`
  unfold talbotProb1D
  rw [hcol, norm_mul, norm_inv, Complex.norm_natCast, hnorm_sum, mul_pow, inv_pow, div_pow]
  have hodd_neg : Odd (-p) := by rcases hp with ⟨j, rfl⟩; exact ⟨-j - 1, by ring⟩
  have hgs := quadGaussSum_pow_two_normSq (-p) (r + 1) hodd_neg (by omega)
  rw [show M = 2 ^ (r + 1) from rfl, hgs]
  have hM_eq : ((2 ^ (r + 1) : ℕ) : ℝ) = 2 * (B : ℝ) := by
    dsimp [B]; rw [pow_succ]; push_cast; ring
  have hBpos : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne'
  rw [hM_eq]
  field_simp [hBpos]

/-! ### 2D separable revivals, `PR_{2D}`, flat Rényi entropy, and MUB chirp -/

/-- Exact 2D dyadic revival grid at `τ = p / 2^{r+1}`. -/
theorem talbotProb2D_dyadic (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (p : ℤ) (hp : Odd p)
    (x y : Fin (2 ^ n)) :
    talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) x y =
      if 2 ^ (n - r) ∣ x.1 ∧ 2 ^ (n - r) ∣ y.1 then ((4 ^ r : ℕ) : ℝ)⁻¹ else 0 := by
  unfold talbotProb2D
  by_cases hx : 2 ^ (n - r) ∣ x.1
  · by_cases hy : 2 ^ (n - r) ∣ y.1
    · rw [talbot_dyadic_uniform n r hr1 hrn p hp x hx,
        talbot_dyadic_uniform n r hr1 hrn p hp y hy, ite_eq_left ⟨hx, hy⟩, ← mul_inv]
      congr 1; exact_mod_cast (by rw [← mul_pow]; norm_num : 2 ^ r * 2 ^ r = 4 ^ r)
    · rw [(talbot_dyadic_zero_leakage n r hr1 hrn p y hy).2, mul_zero,
        ite_eq_right (fun h => hy h.2)]
  · rw [(talbot_dyadic_zero_leakage n r hr1 hrn p x hx).2, zero_mul,
      ite_eq_right (fun h => hx h.1)]

/-- Cardinality of the dyadic revival subgroup `{y < 2^n : 2^{n-r} ∣ y}` is `2^r`. -/
private lemma card_dyadic_subgroup (n r : ℕ) (hrn : r ≤ n) :
    (Finset.univ.filter fun y : Fin (2 ^ n) => 2 ^ (n - r) ∣ y.1).card = 2 ^ r := by
  have hbij : (Finset.univ.filter fun y : Fin (2 ^ n) => 2 ^ (n - r) ∣ y.1).card =
      (Finset.univ : Finset (Fin (2 ^ r))).card := by
    refine Finset.card_bij (fun y _ => (⟨y.1 / 2 ^ (n - r), by
      apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ (n - r) * 2 ^ r = 2 ^ n := by rw [← pow_add, show n - r + r = n by omega]
      rw [hpow]; exact y.isLt⟩ : Fin (2 ^ r))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ hy₁ y₂ hy₂ heq
      rw [Finset.mem_filter] at hy₁ hy₂
      have hv := congrArg Fin.val heq
      rcases hy₁.2 with ⟨s₁, hs₁⟩
      rcases hy₂.2 with ⟨s₂, hs₂⟩
      have hpos : 0 < 2 ^ (n - r) := Nat.two_pow_pos (n - r)
      have hv' : y₁.1 / 2 ^ (n - r) = y₂.1 / 2 ^ (n - r) := hv
      rw [hs₁, hs₂, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos] at hv'
      exact Fin.ext (by rw [hs₁, hs₂, hv'])
    · intro s _
      have hlt : 2 ^ (n - r) * s.1 < 2 ^ n := by
        calc
          2 ^ (n - r) * s.1 < 2 ^ (n - r) * 2 ^ r :=
            Nat.mul_lt_mul_of_pos_left s.isLt (Nat.two_pow_pos _)
          _ = 2 ^ n := by rw [← pow_add, show n - r + r = n by omega]
      refine ⟨⟨2 ^ (n - r) * s.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s.1, rfl⟩⟩, ?_⟩
      exact Fin.ext (Nat.mul_div_cancel_left _ (Nat.two_pow_pos _))
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Exact 2D participation ratio `PR_{2D}(p / 2^{r+1}) = 4^r`. -/
theorem talbotPR2D_dyadic (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (p : ℤ) (hp : Odd p) :
    talbotPR2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) = ((4 ^ r : ℕ) : ℝ) := by
  rw [talbotPR2D_eq_sq]
  have h1 : ∑ y : Fin (2 ^ n), talbotProb1D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y ^ 2 =
      ((2 ^ r : ℕ) : ℝ)⁻¹ := by
    have hrewrite :
        ∑ y : Fin (2 ^ n), talbotProb1D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y ^ 2 =
        ∑ y : Fin (2 ^ n), if 2 ^ (n - r) ∣ y.1 then (((2 ^ r : ℕ) : ℝ)⁻¹) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hd : 2 ^ (n - r) ∣ y.1
      · rw [talbot_dyadic_uniform n r hr1 hrn p hp y hd, ite_eq_left hd]
      · rw [(talbot_dyadic_zero_leakage n r hr1 hrn p y hd).2, ite_eq_right hd,
          zero_pow (by decide)]
    rw [hrewrite, ← Finset.sum_filter, Finset.sum_const, card_dyadic_subgroup n r hrn,
      nsmul_eq_mul]
    have hpos : ((2 ^ r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne'
    field_simp [hpos]
  rw [h1, inv_inv]
  exact_mod_cast (by rw [sq, ← mul_pow]; norm_num : (2 ^ r) ^ 2 = 4 ^ r)

/-- Exact 1D Shannon entropy at dyadic revivals: `H₁(p / 2^{r+1}) = r` bits. -/
theorem talbotEntropy1D_dyadic (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (p : ℤ) (hp : Odd p) :
    talbotEntropy1D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) = (r : ℝ) := by
  unfold talbotEntropy1D
  have hpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos r)
  have hval : negMulLogReal (((2 ^ r : ℕ) : ℝ)⁻¹) = (r : ℝ) / ((2 ^ r : ℕ) : ℝ) := by
    unfold negMulLogReal
    rw [Real.log_inv, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hpos.ne', hl2]
  have hrewrite :
      ∑ y : Fin (2 ^ n),
        (if talbotProb1D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y = 0 then 0
          else negMulLogReal (talbotProb1D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) y)) =
      ∑ y : Fin (2 ^ n),
        if 2 ^ (n - r) ∣ y.1 then (r : ℝ) / ((2 ^ r : ℕ) : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hd : 2 ^ (n - r) ∣ y.1
    · rw [talbot_dyadic_uniform n r hr1 hrn p hp y hd,
        ite_eq_right (inv_ne_zero hpos.ne'), hval, ite_eq_left hd]
    · rw [(talbot_dyadic_zero_leakage n r hr1 hrn p y hd).2, ite_eq_left rfl, ite_eq_right hd]
  rw [hrewrite, ← Finset.sum_filter, Finset.sum_const, card_dyadic_subgroup n r hrn, nsmul_eq_mul]
  field_simp [hpos.ne']

/-- Exact 2D Shannon entropy at dyadic revivals: `H₂(p / 2^{r+1}) = 2r` bits. -/
theorem talbotEntropy2D_dyadic (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (p : ℤ) (hp : Odd p) :
    talbotEntropy2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) = 2 * (r : ℝ) := by
  unfold talbotEntropy2D
  rw [talbotEntropy1D_dyadic n r hr1 hrn p hp]

/-- Flat 2D Rényi-`α` entropy equals `2r` bits for every `α > 0, α ≠ 1` at dyadic revivals. -/
theorem talbotRenyi2D_dyadic (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (p : ℤ) (hp : Odd p)
    (α : ℝ) (hα1 : α ≠ 1) :
    Real.log (∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
        if talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) x y = 0 then 0
        else talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) x y ^ α) /
      ((1 - α) * Real.log 2) = 2 * (r : ℝ) := by
  have h4pos : (0 : ℝ) < ((4 ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hsum :
      ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
        (if talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) x y = 0 then 0
          else talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) x y ^ α) =
      (((2 : ℝ) ^ (2 * r)) ^ (1 - α)) := by
    have h4eq : ((4 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ (2 * r) := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      push_cast; rw [this, ← pow_mul]
    have hterm :
        ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
          (if talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) x y = 0 then 0
            else talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) x y ^ α) =
        ∑ x : Fin (2 ^ n),
          (if 2 ^ (n - r) ∣ x.1 then (2 ^ r : ℕ) else 0 : ℕ) * (((4 ^ r : ℕ) : ℝ)⁻¹ ^ α) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : 2 ^ (n - r) ∣ x.1
      · rw [ite_eq_left hx]
        have hin :
            ∑ y : Fin (2 ^ n),
              (if talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) x y = 0 then 0
                else talbotProb2D n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) x y ^ α) =
            ∑ y : Fin (2 ^ n), if 2 ^ (n - r) ∣ y.1 then ((4 ^ r : ℕ) : ℝ)⁻¹ ^ α else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [talbotProb2D_dyadic n r hr1 hrn p hp x y]
          by_cases hy : 2 ^ (n - r) ∣ y.1
          · simp [hx, hy]
          · simp [hx, hy]
        rw [hin, ← Finset.sum_filter, Finset.sum_const, card_dyadic_subgroup n r hrn, nsmul_eq_mul]
      · rw [ite_eq_right hx, Nat.cast_zero, zero_mul]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [talbotProb2D_dyadic n r hr1 hrn p hp x y]
        simp [hx]
    rw [hterm, ← Finset.sum_mul]
    have hcnt : (∑ x : Fin (2 ^ n),
        ((if 2 ^ (n - r) ∣ x.1 then (2 ^ r : ℕ) else 0 : ℕ) : ℝ)) = ((4 ^ r : ℕ) : ℝ) := by
      have : (∑ x : Fin (2 ^ n), if 2 ^ (n - r) ∣ x.1 then (2 ^ r : ℕ) else 0) = 4 ^ r := by
        rw [← Finset.sum_filter, Finset.sum_const, card_dyadic_subgroup n r hrn, smul_eq_mul]
        rw [← mul_pow]; norm_num
      exact_mod_cast this
    rw [hcnt, h4eq]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * r) := by positivity
    rw [Real.inv_rpow h2pos.le, ← Real.rpow_neg h2pos.le]
    have hmul : (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r)) ^ (-α) =
        ((2 : ℝ) ^ (2 * r)) ^ (1 - α) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ((2 : ℝ) ^ (2 * r))]
      rw [← Real.rpow_add h2pos, ← sub_eq_add_neg]
    exact hmul
  rw [hsum, Real.log_rpow (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * r)), Real.log_pow]
  have h1a : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  push_cast
  field_simp [h1a, hl2]

/-- MUB chirp corollary (`r = n`, `τ = 1 / (2N)`): completely flat distribution `1 / N`. -/
theorem talbot_mub_chirp (n : ℕ) (hn : 1 ≤ n) (y : Fin (2 ^ n)) :
    talbotProb1D n ((1 : ℝ) / (2 * ((2 ^ n : ℕ) : ℝ))) y = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  have heq : (1 : ℝ) / (2 * ((2 ^ n : ℕ) : ℝ)) = ((1 : ℤ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; ring
  rw [heq]
  exact talbot_dyadic_uniform n n hn le_rfl 1 (by decide) y (by simp)

/-! ### Talbot–Bell zero-MI entanglement bridge -/

/-- Bipartite Talbot–Bell state `|Ψ_quad(τ)⟩ = (I ⊗ U_quad(τ))|Φ⁺⟩`. -/
noncomputable def talbotBellVec (n : ℕ) (τ : ℝ) : Fin (2 ^ n) × Fin (2 ^ n) → ℂ :=
  fun p => spectralAmplitude (quadProp n τ) p.1 p.2

/-- Computational-basis mutual information `I(B; O) = n - H₁(τ)` of `|Ψ_quad(τ)⟩`. -/
noncomputable def talbotBellMI (n : ℕ) (τ : ℝ) : ℝ :=
  (n : ℝ) - talbotEntropy1D n τ

/-- Narrow reduction of `|Ψ_quad(τ)⟩` is `I / N`, Schmidt rank `2^n`, and entropy `n` bits. -/
theorem talbotBell_maximal_entanglement (n : ℕ) (hn : 0 < n) (τ : ℝ) :
    narrowReduction (quadProp n τ) =
      (((2 ^ n : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∧
    (∀ k : Fin (2 ^ n), schmidtCoefficient (quadProp n τ) k = (((2 ^ n : ℕ) : ℝ)⁻¹).sqrt) ∧
    Real.log ((2 : ℝ) ^ n) / Real.log 2 = n := by
  have h := cor_entanglement n hn (quadProp n τ) (quadProp_unitary n τ)
  exact ⟨h.1, h.2.1, cor_entanglement_entropy n⟩

/-- Left-register local operator `M ⊗ I` on `Fin (2 ^ n) × Fin (2 ^ n)`. -/
def leftOp (n : ℕ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
  fun p q => if p.2 = q.2 then M p.1 q.1 else 0

/-- Right-register local operator `I ⊗ N` on `Fin (2 ^ n) × Fin (2 ^ n)`. -/
def rightOp (n : ℕ) (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
  fun p q => if p.1 = q.1 then N p.2 q.2 else 0

/-- General bilinear expectation helper for `spectralAmplitude U`. -/
private lemma spectralAmplitude_expect (n : ℕ) (U M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    star (fun p : Fin (2 ^ n) × Fin (2 ^ n) => spectralAmplitude U p.1 p.2) ⬝ᵥ
      ((leftOp n M * rightOp n N) *ᵥ
        (fun p : Fin (2 ^ n) × Fin (2 ^ n) => spectralAmplitude U p.1 p.2)) =
      ((2 ^ n : ℕ) : ℂ)⁻¹ * Matrix.trace (Mᵀ * (Uᴴ * N * U)) := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hnorm : ∀ (k y : Fin (2 ^ n)),
      spectralAmplitude U k y = (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) * U y k := fun _ _ => rfl
  have hst : star (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) = (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) := by
    simp [Complex.conj_ofReal]
  have hsq : (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) * (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) =
      ((2 ^ n : ℕ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hentry : ∀ (p q : Fin (2 ^ n) × Fin (2 ^ n)),
      (leftOp n M * rightOp n N) p q = M p.1 q.1 * N p.2 q.2 := by
    intro ⟨k, y⟩ ⟨k', y'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k']
    · rw [Finset.sum_eq_single y]
      · simp [leftOp, rightOp]
      · intro l _ hl; simp [leftOp, hl.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro j _ hj; refine Finset.sum_eq_zero fun l _ => by simp [rightOp, hj]
    · intro hk; exact absurd (Finset.mem_univ k') hk
  have hlhs :
      (∑ k : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
        star (fun p : Fin (2 ^ n) × Fin (2 ^ n) => spectralAmplitude U p.1 p.2) (k, y) *
          ((leftOp n M * rightOp n N) *ᵥ
            fun p : Fin (2 ^ n) × Fin (2 ^ n) => spectralAmplitude U p.1 p.2) (k, y)) =
      ((2 ^ n : ℕ) : ℂ)⁻¹ *
        ∑ k : Fin (2 ^ n), ∑ y : Fin (2 ^ n), ∑ k' : Fin (2 ^ n), ∑ y' : Fin (2 ^ n),
          M k k' * N y y' * (star (U y k) * U y' k') := by
    simp_rw [Pi.star_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hentry, hnorm,
      star_mul, hst]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun y' _ => ?_
    calc
      star (U y k) * (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) *
          (M k k' * N y y' * ((((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) * U y' k')) =
        ((((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) * (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ)) *
          (M k k' * N y y' * (star (U y k) * U y' k')) := by ring
      _ = _ := by rw [hsq]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hlhs, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hswap1 :
      ∑ k : Fin (2 ^ n), ∑ y : Fin (2 ^ n), ∑ k' : Fin (2 ^ n), ∑ y' : Fin (2 ^ n),
          ((2 ^ n : ℕ) : ℂ)⁻¹ * (M k k' * N y y' * (star (U y k) * U y' k')) =
      ∑ k : Fin (2 ^ n), ∑ k' : Fin (2 ^ n), ∑ y : Fin (2 ^ n), ∑ y' : Fin (2 ^ n),
          ((2 ^ n : ℕ) : ℂ)⁻¹ * (M k k' * N y y' * (star (U y k) * U y' k')) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap1]
  trans ∑ k' : Fin (2 ^ n), ∑ k : Fin (2 ^ n), ∑ y : Fin (2 ^ n), ∑ y' : Fin (2 ^ n),
      ((2 ^ n : ℕ) : ℂ)⁻¹ * (M k k' * N y y' * (star (U y k) * U y' k'))
  · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun k' _ => ?_
    trans ∑ k : Fin (2 ^ n), ∑ y' : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
        ((2 ^ n : ℕ) : ℂ)⁻¹ * (M k k' * N y y' * (star (U y k) * U y' k'))
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun y' _ =>
          Finset.sum_congr rfl fun y _ => by ring

/-- Exact Bell–CHSH Tsirelson saturation and no-signaling for `|Ψ_quad(τ)⟩` at every `τ : ℝ`. -/
theorem talbotBell_tsirelson_and_nosignaling (n : ℕ) (hn : 1 ≤ n) (τ : ℝ) :
    let U := quadProp n τ
    let B₀ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (U * (lsbZ n + lsbX n hn) * Uᴴ)
    let B₁ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (U * (lsbZ n - lsbX n hn) * Uᴴ)
    star (talbotBellVec n τ) ⬝ᵥ
        (chshOp (leftOp n (lsbZ n)) (leftOp n (lsbX n hn))
          (rightOp n B₀) (rightOp n B₁) *ᵥ talbotBellVec n τ) =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) ∧
    (∀ A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      star (talbotBellVec n τ) ⬝ᵥ
        ((leftOp n A * rightOp n 1) *ᵥ talbotBellVec n τ) =
      ((2 ^ n : ℕ) : ℂ)⁻¹ * Matrix.trace A) ∧
    (∀ B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      star (talbotBellVec n τ) ⬝ᵥ
        ((leftOp n 1 * rightOp n B) *ᵥ talbotBellVec n τ) =
      ((2 ^ n : ℕ) : ℂ)⁻¹ * Matrix.trace B) ∧
    talbotBellVec n τ = fun p => spectralAmplitude (quadProp n τ) p.1 p.2 := by
  intro U B₀ B₁
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  have hUL : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp (quadProp_unitary n τ)
  have hUR : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp (quadProp_unitary n τ)
  have hconj : ∀ X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ, Uᴴ * (U * X * Uᴴ) * U = X := fun X => by
    calc
      Uᴴ * (U * X * Uᴴ) * U = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hUL, Matrix.one_mul, Matrix.mul_one]
  have hZT : (lsbZ n)ᵀ = lsbZ n := by
    ext y x; unfold lsbZ
    by_cases h : y = x
    · subst h; simp
    · simp [Matrix.transpose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hXT : (lsbX n hn)ᵀ = lsbX n hn := by
    ext y x
    have hiff : x = lsbFlip hn y ↔ y = lsbFlip hn x := by
      constructor <;> intro h <;> rw [h] <;> apply Fin.ext <;> unfold lsbFlip <;>
        dsimp only <;> split_ifs <;> omega
    simp only [Matrix.transpose_apply, lsbX]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl
  have htrZX : Matrix.trace (lsbZ n * lsbX n hn) = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single k]
    · have hne : k ≠ lsbFlip hn k := by
        intro h; have := congrArg Fin.val h; unfold lsbFlip at this; dsimp only at this
        split_ifs at this <;> omega
      simp [lsbX, hne]
    · intro j _ hj; simp [lsbZ, Matrix.diagonal_apply_ne _ hj.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have htrXZ : Matrix.trace (lsbX n hn * lsbZ n) = 0 := by rw [Matrix.trace_mul_comm, htrZX]
  have htr1 : Matrix.trace (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = ((2 ^ n : ℕ) : ℂ) := by
    simp [Matrix.trace_one]
  have hinv_r : ((2 ^ n : ℕ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ((2 ^ n : ℕ) : ℂ)) =
      (Real.sqrt 2 : ℂ)⁻¹ := by field_simp [hN0]
  have hB0_conj : Uᴴ * B₀ * U = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (lsbZ n + lsbX n hn) := by
    dsimp [B₀]; simp only [Matrix.mul_smul, Matrix.smul_mul, hconj]
  have hB1_conj : Uᴴ * B₁ * U = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (lsbZ n - lsbX n hn) := by
    dsimp [B₁]; simp only [Matrix.mul_smul, Matrix.smul_mul, hconj]
  have hZsq : lsbZ n * lsbZ n = 1 := by
    ext y x; unfold lsbZ; rw [Matrix.diagonal_mul_diagonal]
    by_cases h : y = x
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> norm_num
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hflip_inv : ∀ k : Fin (2 ^ n), lsbFlip hn (lsbFlip hn k) = k := fun k => by
    apply Fin.ext; unfold lsbFlip; dsimp only; split_ifs <;> omega
  have hXsq : lsbX n hn * lsbX n hn = 1 := by
    ext y x; rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (lsbFlip hn y)]
    · have h1 : y = lsbFlip hn (lsbFlip hn y) := (hflip_inv y).symm
      have h2 : lsbFlip hn y = lsbFlip hn x ↔ y = x :=
        ⟨fun h => by rw [← hflip_inv y, h, hflip_inv], fun h => by rw [h]⟩
      simp only [lsbX, ← h1, ↓reduceIte, one_mul, h2]
    · intro k _ hk
      have hne : y ≠ lsbFlip hn k := fun h => hk (by rw [h, hflip_inv])
      simp [lsbX, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hvec : talbotBellVec n τ = fun p => spectralAmplitude U p.1 p.2 := rfl
  have e00 : star (talbotBellVec n τ) ⬝ᵥ
      ((leftOp n (lsbZ n) * rightOp n B₀) *ᵥ talbotBellVec n τ) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [hvec, spectralAmplitude_expect, hB0_conj, hZT, Matrix.mul_smul, Matrix.mul_add,
      hZsq, Matrix.trace_smul, Matrix.trace_add, htr1, htrZX, add_zero, smul_eq_mul, hinv_r]
  have e01 : star (talbotBellVec n τ) ⬝ᵥ
      ((leftOp n (lsbZ n) * rightOp n B₁) *ᵥ talbotBellVec n τ) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [hvec, spectralAmplitude_expect, hB1_conj, hZT, Matrix.mul_smul, Matrix.mul_sub,
      hZsq, Matrix.trace_smul, Matrix.trace_sub, htr1, htrZX, sub_zero, smul_eq_mul, hinv_r]
  have e10 : star (talbotBellVec n τ) ⬝ᵥ
      ((leftOp n (lsbX n hn) * rightOp n B₀) *ᵥ talbotBellVec n τ) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [hvec, spectralAmplitude_expect, hB0_conj, hXT, Matrix.mul_smul, Matrix.mul_add,
      hXsq, Matrix.trace_smul, Matrix.trace_add, htrXZ, zero_add, htr1, smul_eq_mul, hinv_r]
  have e11 : star (talbotBellVec n τ) ⬝ᵥ
      ((leftOp n (lsbX n hn) * rightOp n B₁) *ᵥ talbotBellVec n τ) = -(Real.sqrt 2 : ℂ)⁻¹ := by
    rw [hvec, spectralAmplitude_expect, hB1_conj, hXT, Matrix.mul_smul, Matrix.mul_sub,
      hXsq, Matrix.trace_smul, Matrix.trace_sub, htrXZ, zero_sub, htr1, smul_eq_mul, mul_neg,
      mul_neg, hinv_r]
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold chshOp
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      e00, e01, e10, e11]
    have hr_ne : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hr_sq : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hreal : (Real.sqrt 2 : ℝ)⁻¹ + (Real.sqrt 2 : ℝ)⁻¹ + (Real.sqrt 2 : ℝ)⁻¹ -
        -(Real.sqrt 2 : ℝ)⁻¹ = 2 * Real.sqrt 2 := by
      field_simp [hr_ne]; linarith [hr_sq]
    exact_mod_cast hreal
  · intro A
    rw [hvec, spectralAmplitude_expect, Matrix.mul_one, hUL, Matrix.mul_one,
      Matrix.trace_transpose]
  · intro B
    rw [hvec, spectralAmplitude_expect, Matrix.transpose_one, Matrix.one_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUR, Matrix.one_mul]

/-- Exact Talbot–Bell computational-basis mutual information `I(B; O) = n - r` at dyadic `τ`. -/
theorem talbotBellMI_dyadic (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) (p : ℤ) (hp : Odd p) :
    talbotBellMI n ((p : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) = ((n - r : ℕ) : ℝ) := by
  unfold talbotBellMI
  rw [talbotEntropy1D_dyadic n r hr1 hrn p hp, Nat.cast_sub hrn]

/-- Zero mutual information at the MUB chirp `τ = 1 / (2N)` despite maximal entanglement. -/
theorem talbotBellMI_mub_zero (n : ℕ) (hn : 1 ≤ n) :
    talbotBellMI n ((1 : ℝ) / (2 * ((2 ^ n : ℕ) : ℝ))) = 0 := by
  have heq : (1 : ℝ) / (2 * ((2 ^ n : ℕ) : ℝ)) = ((1 : ℤ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; ring
  rw [heq, talbotBellMI_dyadic n n hn le_rfl 1 (by decide)]
  simp

/-! ### Momentum flatness, Maassen–Uffink range, Faulhaber variance, and speed limit -/

/-- Momentum distribution `|⟨m | F U_quad(τ) | 0⟩|² = 1 / N` is flat for all `τ`. -/
theorem talbot_momentum_flat (n : ℕ) (τ : ℝ) (m : Fin (2 ^ n)) :
    ‖(fourierMatrix n * quadProp n τ) m ⟨0, Nat.two_pow_pos n⟩‖ ^ 2 = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  have hL : fourierMatrix n * quadProp n τ = diagQuad n τ * fourierMatrix n := by
    unfold quadProp
    calc
      fourierMatrix n * ((fourierMatrix n)ᴴ * diagQuad n τ * fourierMatrix n) =
          (fourierMatrix n * (fourierMatrix n)ᴴ) * diagQuad n τ * fourierMatrix n := by
        simp only [Matrix.mul_assoc]
      _ = diagQuad n τ * fourierMatrix n := by
        rw [(fourierMatrix_unitary n).2, Matrix.one_mul]
  rw [hL, Matrix.mul_apply, diagQuad, Finset.sum_eq_single m]
  · simp only [Matrix.diagonal_apply_eq, fourierMatrix, qftEntry, Nat.cast_zero, zero_mul,
      AddChar.map_zero_eq_one, mul_one, norm_mul]
    have hphase :
        ‖Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * ((m.1 : ℂ) ^ 2))‖ = 1 := by
      have ha : -2 * Real.pi * Complex.I * (τ : ℂ) * ((m.1 : ℂ) ^ 2) =
          (((-2 * Real.pi * τ * (m.1 : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [ha, Complex.norm_exp_ofReal_mul_I]
    rw [hphase, one_mul]
    have hamp : amplitudeScale (2 ^ n) = (((2 ^ n : ℕ) : ℝ).sqrt : ℂ)⁻¹ := by
      unfold amplitudeScale
      have hreal : (((2 ^ n : ℕ) : ℂ)⁻¹) = ((((2 ^ n : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Real.sqrt_eq_rpow,
        Real.sqrt_inv, Complex.ofReal_inv]
    rw [hamp, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Maassen–Uffink entropic uncertainty range: `n ≤ H_x(τ) + H_p(τ) ≤ 2n` with `H_p(τ) = n`. -/
theorem talbot_entropic_uncertainty_range (n : ℕ) (τ : ℝ) :
    (n : ℝ) ≤ talbotEntropy1D n τ + (n : ℝ) ∧ talbotEntropy1D n τ + (n : ℝ) ≤ 2 * (n : ℝ) := by
  have hnn : 0 ≤ talbotEntropy1D n τ := by
    unfold talbotEntropy1D
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs with h0
    · exact le_rfl
    · have hp_pos : 0 < talbotProb1D n τ y :=
        lt_of_le_of_ne (talbotProb1D_nonneg n τ y) (Ne.symm h0)
      have hp_le1 : talbotProb1D n τ y ≤ 1 := talbotProb1D_le_one n τ y
      unfold negMulLogReal
      exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp_pos.le
        (Real.log_nonpos hp_pos.le hp_le1))) (Real.log_pos (by norm_num)).le
  have hle : talbotEntropy1D n τ ≤ (n : ℝ) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hN : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos n)
    have hdiff : talbotEntropy1D n τ - (n : ℝ) ≤ 0 := by
      have hsum1 := talbotProb1D_sum_eq_one n τ
      have hkl :
          talbotEntropy1D n τ - (n : ℝ) =
            (∑ y : Fin (2 ^ n),
              if talbotProb1D n τ y = 0 then 0
              else talbotProb1D n τ y *
                Real.log ((((2 ^ n : ℕ) : ℝ)⁻¹) / talbotProb1D n τ y)) / Real.log 2 := by
        have hn_eq : (n : ℝ) = Real.log ((2 ^ n : ℕ) : ℝ) / Real.log 2 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          field_simp [hl2.ne']
        have hmul : (n : ℝ) =
            ∑ y : Fin (2 ^ n),
              talbotProb1D n τ y * (Real.log ((2 ^ n : ℕ) : ℝ) / Real.log 2) := by
          rw [← Finset.sum_mul, hsum1, one_mul, hn_eq]
        rw [hmul, talbotEntropy1D, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h0 : talbotProb1D n τ y = 0
        · simp [h0]
        · rw [ite_eq_right h0, ite_eq_right h0, negMulLogReal]
          have hlog : Real.log ((((2 ^ n : ℕ) : ℝ)⁻¹) / talbotProb1D n τ y) =
              -Real.log ((2 ^ n : ℕ) : ℝ) - Real.log (talbotProb1D n τ y) := by
            rw [Real.log_div (inv_ne_zero hN.ne') h0, Real.log_inv]
          rw [hlog]; ring
      rw [hkl]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hl2.le
      calc
        ∑ y : Fin (2 ^ n),
            (if talbotProb1D n τ y = 0 then 0
              else talbotProb1D n τ y *
                Real.log ((((2 ^ n : ℕ) : ℝ)⁻¹) / talbotProb1D n τ y)) ≤
          ∑ y : Fin (2 ^ n),
            ((((2 ^ n : ℕ) : ℝ)⁻¹) - talbotProb1D n τ y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases h0 : talbotProb1D n τ y = 0
          · simp [h0]
          · rw [ite_eq_right h0]
            have hp_pos : 0 < talbotProb1D n τ y :=
              lt_of_le_of_ne (talbotProb1D_nonneg n τ y) (Ne.symm h0)
            have hgb := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hN) hp_pos)
            have hmul := mul_le_mul_of_nonneg_left hgb hp_pos.le
            have hsimp : talbotProb1D n τ y * ((((2 ^ n : ℕ) : ℝ)⁻¹) / talbotProb1D n τ y - 1) =
                (((2 ^ n : ℕ) : ℝ)⁻¹) - talbotProb1D n τ y := by
              field_simp [hp_pos.ne']
            linarith
        _ = 1 - 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_inv_cancel₀ hN.ne', hsum1]
        _ = 0 := sub_self 1
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Faulhaber sum `6 ∑_{m < N} m² = (N - 1) N (2N - 1)`. -/
theorem faulhaber_sum_sq (N : ℕ) :
    6 * ∑ m ∈ Finset.range N, (m : ℝ) ^ 2 = ((N : ℝ) - 1) * (N : ℝ) * (2 * (N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

/-- Faulhaber sum `30 ∑_{m < N} m⁴ = (N - 1) N (2N - 1) (3N² - 3N - 1)`. -/
theorem faulhaber_sum_fourth (N : ℕ) :
    30 * ∑ m ∈ Finset.range N, (m : ℝ) ^ 4 =
      ((N : ℝ) - 1) * (N : ℝ) * (2 * (N : ℝ) - 1) * (3 * (N : ℝ) ^ 2 - 3 * (N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

/-- Exact mean of `m²` under the uniform momentum law on `{0, ..., N - 1}`. -/
noncomputable def quadEnergyMean (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6

/-- Exact variance of `m²` under the uniform momentum law on `{0, ..., N - 1}`. -/
noncomputable def quadEnergyVar (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) * ((N : ℝ) + 1) * (2 * (N : ℝ) - 1) * (8 * (N : ℝ) - 11) / 180

/-- Exact Faulhaber mean and variance of `m²` for all `N ≥ 1`. -/
theorem quad_energy_mean_var (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, (m : ℝ) ^ 2 = quadEnergyMean N ∧
    (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, ((m : ℝ) ^ 2 - quadEnergyMean N) ^ 2 = quadEnergyVar N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean : (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, (m : ℝ) ^ 2 = quadEnergyMean N := by
    unfold quadEnergyMean
    have h2 := faulhaber_sum_sq N
    field_simp [hN0]; linarith
  refine ⟨hmean, ?_⟩
  have hvar_exp :
      (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, ((m : ℝ) ^ 2 - quadEnergyMean N) ^ 2 =
        (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, (m : ℝ) ^ 4 - quadEnergyMean N ^ 2 := by
    have hsum :
        ∑ m ∈ Finset.range N, ((m : ℝ) ^ 2 - quadEnergyMean N) ^ 2 =
          (∑ m ∈ Finset.range N, (m : ℝ) ^ 4) -
            2 * quadEnergyMean N * (∑ m ∈ Finset.range N, (m : ℝ) ^ 2) +
            (N : ℝ) * quadEnergyMean N ^ 2 := by
      have : ∀ m : ℕ, ((m : ℝ) ^ 2 - quadEnergyMean N) ^ 2 =
          (m : ℝ) ^ 4 - 2 * quadEnergyMean N * (m : ℝ) ^ 2 + quadEnergyMean N ^ 2 :=
        fun m => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    have hsq_eq : (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, (m : ℝ) ^ 2 = quadEnergyMean N := hmean
    field_simp [hN0] at hsq_eq ⊢
    rw [hsq_eq]; ring
  rw [hvar_exp]
  have h4 := faulhaber_sum_fourth N
  unfold quadEnergyMean quadEnergyVar
  field_simp [hN0]
  linarith [h4]

/-- Discrete Mandelstam–Tamm speed limit:
`1 - P₁(τ; 0) ≤ (2π τ)² · Var(m²)`. -/
theorem talbot_mandelstam_tamm (n : ℕ) (τ : ℝ) :
    1 - talbotProb1D n τ ⟨0, Nat.two_pow_pos n⟩ ≤
      (2 * Real.pi * τ) ^ 2 * quadEnergyVar (2 ^ n) := by
  set N : ℕ := 2 ^ n
  have hNpos : 0 < N := Nat.two_pow_pos n
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  -- Express P₁(τ; 0) as N⁻² ∑_{m, m'} cos(2π τ (m² - m'²))
  have hp0 :
      talbotProb1D n τ ⟨0, hNpos⟩ =
        ((N : ℝ) ^ 2)⁻¹ *
          ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
            Real.cos (2 * Real.pi * τ * ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2)) := by
    unfold talbotProb1D
    rw [quadProp_entry_sum, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    congr 1
    set S : ℂ := ∑ m ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I *
        ((0 - 0) * (m : ℂ) / (N : ℂ) - (τ : ℂ) * (m : ℂ) ^ 2))
    have hns : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hprod :
        S * star S =
          ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
            Complex.exp (((-2 * Real.pi * τ * ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2)) : ℝ) * Complex.I) := by
      dsimp [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_ofNat, map_neg, map_pow, map_natCast, Complex.conj_ofReal,
        Complex.conj_I, sub_self, zero_mul, zero_div, zero_sub]
      push_cast; ring
    have hre := congrArg Complex.re (hns.trans hprod)
    simp only [Complex.ofReal_re, Complex.re_sum, Complex.exp_ofReal_mul_I_re] at hre
    have hS_eq :
        ∑ m ∈ Finset.range (2 ^ n),
            Complex.exp (-(2 * Real.pi * Complex.I * ((τ : ℂ) * (m : ℂ) ^ 2))) = S := by
      dsimp [S]
      refine Finset.sum_congr rfl fun m _ => by congr 1; ring
    simpa [sub_self, zero_mul, zero_div, zero_sub, hN0C, hS_eq] using hre
  -- Bound 1 - cos θ ≤ θ² / 2
  have hdiff :
      1 - talbotProb1D n τ ⟨0, hNpos⟩ =
        ((N : ℝ) ^ 2)⁻¹ *
          ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
            (1 - Real.cos (2 * Real.pi * τ * ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2))) := by
    rw [hp0]
    have h1 : (1 : ℝ) = ((N : ℝ) ^ 2)⁻¹ *
        ∑ m ∈ Finset.range N, ∑ _m' ∈ Finset.range N, (1 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← sq]
      field_simp [hN0]
    conv_lhs => rw [h1]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by rw [← Finset.sum_sub_distrib]
  have hcos_le : ∀ θ : ℝ, 1 - Real.cos θ ≤ θ ^ 2 / 2 := fun θ => by
    have h := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have hbd :
      1 - talbotProb1D n τ ⟨0, hNpos⟩ ≤
        ((N : ℝ) ^ 2)⁻¹ *
          ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
            (2 * Real.pi * τ * ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2)) ^ 2 / 2 := by
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun m' _ => hcos_le _)
      (inv_nonneg.mpr (sq_nonneg _))
  -- Identify N⁻² ∑_{m,m'} (m² - m'²)² / 2 = Var(m²)
  have hvar_pair :
      ((N : ℝ) ^ 2)⁻¹ *
          ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
            ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2) ^ 2 / 2 =
        quadEnergyVar N := by
    set μ := quadEnergyMean N
    have hmv := quad_energy_mean_var N hNpos
    have hsplit : ∀ m m' : ℕ,
        ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2) ^ 2 =
          ((m : ℝ) ^ 2 - μ) ^ 2 + ((m' : ℝ) ^ 2 - μ) ^ 2 -
            2 * ((m : ℝ) ^ 2 - μ) * ((m' : ℝ) ^ 2 - μ) := fun m m' => by ring
    have hzero : ∑ m ∈ Finset.range N, ((m : ℝ) ^ 2 - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hm := hmv.1
      field_simp [hN0] at hm
      linarith
    have hsum :
        ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N, ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2) ^ 2 =
          2 * (N : ℝ) * ∑ m ∈ Finset.range N, ((m : ℝ) ^ 2 - μ) ^ 2 := by
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, hzero, mul_zero, Finset.sum_const_zero,
        sub_zero]
      rw [← Finset.mul_sum]
      ring
    have hdiv2 :
        ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N, ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2) ^ 2 / 2 =
          (∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N, ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2) ^ 2) / 2 := by
      simp_rw [← Finset.sum_div]
    rw [hdiv2, hsum]
    have hv := hmv.2
    field_simp [hN0] at hv ⊢
    linarith [hv]
  calc
    1 - talbotProb1D n τ ⟨0, hNpos⟩ ≤
        ((N : ℝ) ^ 2)⁻¹ *
          ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
            (2 * Real.pi * τ * ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2)) ^ 2 / 2 := hbd
    _ = (2 * Real.pi * τ) ^ 2 *
          (((N : ℝ) ^ 2)⁻¹ *
            ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
              ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2) ^ 2 / 2) := by
      simp_rw [mul_pow, mul_div_assoc, ← Finset.mul_sum]; ring
    _ = (2 * Real.pi * τ) ^ 2 * quadEnergyVar N := by rw [hvar_pair]

end

end BotgeLean
