/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.KernelEval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Acceptance on the smallest retained rectangle

`Mmin(n) = 2^{n-1}+1`. With the wide register at least as wide as the narrow one, the high
buckets below `2^{n-1}` are complete blocks and the next bucket is a single index. Shifting a
Fejer weight by one full cycle does not change it.
-/

namespace BotgeLean

@[expose] public section

/-- Smallest retained catalog at width `n ≥ 1`: one past the lower half. -/
def mmin (n : ℕ) : ℕ :=
  2 ^ (n - 1) + 1

/-- How many base indices below `mmin wide` share high part `h`. -/
def highCopies (wide narrow h : ℕ) : ℕ :=
  ((Finset.range (mmin wide)).filter fun b => b / 2 ^ (wide - narrow) = h).card

theorem mul_succ_split (h B : ℕ) : (h + 1) * B = h * B + B := by
  rw [Nat.add_mul]
  omega

theorem div_block (B h b : ℕ) (hB : 0 < B) :
    b / B = h ↔ h * B ≤ b ∧ b < (h + 1) * B := by
  rw [mul_succ_split]
  constructor
  · intro hb
    have hsplit : b = B * (b / B) + b % B := (Nat.div_add_mod b B).symm
    have hmod : b % B < B := Nat.mod_lt _ hB
    rw [hb, Nat.mul_comm] at hsplit
    omega
  · intro hb
    have hsplit : b = B * (b / B) + b % B := (Nat.div_add_mod b B).symm
    have hmod : b % B < B := Nat.mod_lt _ hB
    have hq : b / B = h := by
      have hle : h * B ≤ B * (b / B) + b % B := by rw [← hsplit]; exact hb.1
      have hlt : B * (b / B) + b % B < h * B + B := by rw [← hsplit]; exact hb.2
      have hdivle : h ≤ b / B := by
        by_contra hlt'
        have : b / B + 1 ≤ h := by omega
        have : B * (b / B) + B ≤ h * B := by
          have := Nat.mul_le_mul_left B this
          simpa [Nat.mul_add, Nat.mul_comm] using this
        omega
      have hdivge : b / B ≤ h := by
        by_contra hgt
        have hstep : h + 1 ≤ b / B := by omega
        have hmul : (h + 1) * B ≤ B * (b / B) := by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_right B hstep
        rw [mul_succ_split] at hmul
        have hle' : h * B + B ≤ B * (b / B) + b % B := by omega
        omega
      omega
    exact hq

theorem highCopies_bulk {wide narrow h : ℕ} (hge : narrow ≤ wide) (hn : 1 ≤ narrow)
    (hh : h < 2 ^ (narrow - 1)) :
    highCopies wide narrow h = 2 ^ (wide - narrow) := by
  let B := 2 ^ (wide - narrow)
  have hB : 0 < B := Nat.two_pow_pos _
  have hend : (h + 1) * B ≤ 2 ^ (wide - 1) := by
    have hpow : 2 ^ (narrow - 1) * B = 2 ^ (wide - 1) := by
      have hsum : narrow - 1 + (wide - narrow) = wide - 1 := by omega
      calc
        2 ^ (narrow - 1) * B = 2 ^ (narrow - 1) * 2 ^ (wide - narrow) := rfl
        _ = 2 ^ (narrow - 1 + (wide - narrow)) := (Nat.pow_add 2 (narrow - 1) (wide - narrow)).symm
        _ = 2 ^ (wide - 1) := by rw [hsum]
    have hlt : (h + 1) ≤ 2 ^ (narrow - 1) := by omega
    have : (h + 1) * B ≤ 2 ^ (narrow - 1) * B := Nat.mul_le_mul_right _ hlt
    simpa [hpow] using this
  have hinside : (h + 1) * B ≤ mmin wide := by
    unfold mmin
    omega
  have himage :
      (Finset.range (mmin wide)).filter (fun b => b / B = h) =
        (Finset.range B).image (fun r => h * B + r) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hb
      have hdiv := (div_block B h b hB).1 hb.2
      rw [mul_succ_split] at hdiv
      refine ⟨b - h * B, ?_, ?_⟩
      · have : b - h * B < B := by omega
        exact this
      · omega
    · intro hb
      rcases hb with ⟨r, hr, rfl⟩
      have hlo : h * B ≤ h * B + r := by omega
      have hhi : h * B + r < (h + 1) * B := by
        rw [mul_succ_split]
        omega
      have hdiv := (div_block B h (h * B + r) hB).2 ⟨hlo, hhi⟩
      refine ⟨?_, hdiv⟩
      have hlt : h * B + r < mmin wide := by
        have : h * B + r < (h + 1) * B := hhi
        rw [mul_succ_split] at this
        have hend' : h * B + B ≤ mmin wide := by
          rw [← mul_succ_split]
          exact hinside
        omega
      exact hlt
  have hinj : Function.Injective fun r : ℕ => h * B + r := by
    intro r1 r2 hEq
    have : h * B + r1 = h * B + r2 := by simpa using hEq
    omega
  rw [show highCopies wide narrow h =
      ((Finset.range (mmin wide)).filter (fun b => b / B = h)).card by rfl]
  rw [himage, Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem highCopies_edge {wide narrow : ℕ} (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    highCopies wide narrow (2 ^ (narrow - 1)) = 1 := by
  let B := 2 ^ (wide - narrow)
  let h := 2 ^ (narrow - 1)
  have hB : 0 < B := Nat.two_pow_pos _
  have hstart : h * B = 2 ^ (wide - 1) := by
    have hsum : narrow - 1 + (wide - narrow) = wide - 1 := by omega
    calc
      h * B = 2 ^ (narrow - 1) * 2 ^ (wide - narrow) := rfl
      _ = 2 ^ (narrow - 1 + (wide - narrow)) := (Nat.pow_add 2 (narrow - 1) (wide - narrow)).symm
      _ = 2 ^ (wide - 1) := by rw [hsum]
  have honly : (Finset.range (mmin wide)).filter (fun b => b / B = h) = {2 ^ (wide - 1)} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, mmin]
    constructor
    · intro hb
      have hdiv := (div_block B h b hB).1 hb.2
      rw [mul_succ_split, hstart] at hdiv
      have : b = 2 ^ (wide - 1) := by omega
      exact this
    · intro hb
      rw [hb]
      have hlo : h * B ≤ 2 ^ (wide - 1) := by rw [hstart]
      have hhi : 2 ^ (wide - 1) < (h + 1) * B := by
        rw [mul_succ_split, hstart]
        omega
      have hdiv := (div_block B h (2 ^ (wide - 1)) hB).2 ⟨by rw [hstart], hhi⟩
      have : 2 ^ (wide - 1) < 2 ^ (wide - 1) + 1 := by omega
      exact ⟨this, hdiv⟩
  rw [show highCopies wide narrow h =
      ((Finset.range (mmin wide)).filter (fun b => b / B = h)).card by rfl]
  rw [honly]
  simp

theorem highCopies_zero {wide narrow h : ℕ} (hge : narrow ≤ wide) (hn : 1 ≤ narrow)
    (hh : 2 ^ (narrow - 1) < h) :
    highCopies wide narrow h = 0 := by
  let B := 2 ^ (wide - narrow)
  have hB : 0 < B := Nat.two_pow_pos _
  have hempty : (Finset.range (mmin wide)).filter (fun b => b / B = h) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, mmin, iff_false]
    intro hb
    have hdiv := (div_block B h b hB).1 hb.2
    have hpow : 2 ^ (narrow - 1) * B = 2 ^ (wide - 1) := by
      have hsum : narrow - 1 + (wide - narrow) = wide - 1 := by omega
      calc
        2 ^ (narrow - 1) * B = 2 ^ (narrow - 1) * 2 ^ (wide - narrow) := rfl
        _ = 2 ^ (narrow - 1 + (wide - narrow)) := (Nat.pow_add 2 (narrow - 1) (wide - narrow)).symm
        _ = 2 ^ (wide - 1) := by rw [hsum]
    have hmul : (2 ^ (narrow - 1) + 1) * B ≤ h * B := Nat.mul_le_mul_right _ (by omega)
    have hexp : (2 ^ (narrow - 1) + 1) * B = 2 ^ (narrow - 1) * B + B := by
      rw [Nat.add_mul]
      omega
    have hlow : 2 ^ (wide - 1) + B ≤ h * B := by
      rw [← hpow, ← hexp]
      exact hmul
    rw [mul_succ_split] at hdiv
    have : b < 2 ^ (wide - 1) + 1 := hb.1
    omega
  rw [show highCopies wide narrow h =
      ((Finset.range (mmin wide)).filter (fun b => b / B = h)).card by rfl]
  rw [hempty]
  simp

/-- Shifting the numerator and the denominator by one full cycle preserves the weight. -/
theorem fejer_sub_size (N : ℕ) (delta : ℝ) :
    fejer N (delta - (N : ℝ)) = fejer N delta := by
  unfold fejer
  have hpi : Real.sin (Real.pi * (delta - (N : ℝ))) =
      ((-1 : ℝ) ^ N) * Real.sin (Real.pi * delta) := by
    have harg : Real.pi * (delta - (N : ℝ)) = Real.pi * delta - (N : ℤ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_sub, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
    simp [sub_zero, zpow_natCast, mul_comm]
  have hden : Real.sin (Real.pi * (delta - (N : ℝ)) / (N : ℝ)) =
      -Real.sin (Real.pi * delta / (N : ℝ)) := by
    by_cases hN : N = 0
    · simp [hN]
    · have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have harg : Real.pi * (delta - (N : ℝ)) / (N : ℝ) =
          Real.pi * delta / (N : ℝ) - Real.pi := by
        field_simp [hne]
      rw [harg, Real.sin_sub, Real.sin_pi, Real.cos_pi]
      simp [mul_zero, sub_zero]
  rw [hpi, hden]
  have hone : ((-1 : ℝ) ^ N) ^ 2 = 1 := by
    rw [← pow_mul, show N * 2 = 2 * N by omega, pow_mul, pow_two]
    simp
  have hneg : (-Real.sin (Real.pi * delta / (N : ℝ))) ^ 2 =
      Real.sin (Real.pi * delta / (N : ℝ)) ^ 2 := by
    rw [neg_sq]
  calc
    ( ((-1 : ℝ) ^ N) * Real.sin (Real.pi * delta) /
        ((N : ℝ) * -Real.sin (Real.pi * delta / (N : ℝ))) ) ^ 2 =
      (((-1 : ℝ) ^ N) * Real.sin (Real.pi * delta)) ^ 2 /
        (((N : ℝ) * -Real.sin (Real.pi * delta / (N : ℝ))) ^ 2) := by
      rw [div_pow]
    _ = (Real.sin (Real.pi * delta) /
        ((N : ℝ) * Real.sin (Real.pi * delta / (N : ℝ)))) ^ 2 := by
      rw [mul_pow, hone, one_mul, mul_pow, hneg, ← mul_pow, ← div_pow]

/-- Symmetry `fejer N (-delta) = fejer N delta`. -/
theorem fejer_neg (N : ℕ) (delta : ℝ) : fejer N (-delta) = fejer N delta := by
  unfold fejer
  rw [mul_neg, neg_div, Real.sin_neg, Real.sin_neg, mul_neg, neg_div, div_neg, neg_neg]

/-- Shifting a non-integer shift by an integer preserves non-integrality. -/
theorem nonint_sub_int {shift : ℝ} (hs : ∀ k : ℤ, shift ≠ k) (z : ℤ) :
    ∀ k : ℤ, (z : ℝ) - shift ≠ k := by
  intro k hk
  apply hs (z - k)
  push_cast
  linarith

theorem nonint_add_int {shift : ℝ} (hs : ∀ k : ℤ, shift ≠ k) (z : ℤ) :
    ∀ k : ℤ, shift + (z : ℝ) ≠ k := by
  intro k hk
  apply hs (k - z)
  push_cast
  linarith

private theorem complex_geom_sum_zero {N d : ℕ} (hN : 0 < N) (hd0 : d ≠ 0) (hdN : d < N) :
    ∑ k ∈ Finset.range N,
      Complex.exp (2 * ↑Real.pi * ((d : ℂ) / (N : ℂ)) * (k : ℂ) * Complex.I) = 0 := by
  let z : ℂ := Complex.exp (2 * ↑Real.pi * ((d : ℂ) / (N : ℂ)) * Complex.I)
  have hterm : ∀ k : ℕ,
      Complex.exp (2 * ↑Real.pi * ((d : ℂ) / (N : ℂ)) * (k : ℂ) * Complex.I) = z ^ k := by
    intro k
    unfold z
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hz1 : z ≠ 1 := by
    intro hz
    rw [show z = Complex.exp (↑(2 * Real.pi * ((d : ℝ) / (N : ℝ))) * Complex.I) from by
      unfold z; congr 1; push_cast; ring] at hz
    rw [Complex.exp_eq_one_iff] at hz
    obtain ⟨m, hm⟩ := hz
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hre := congrArg (fun c : ℂ => c.re) (mul_right_cancel₀ hI (by
      calc
        ↑(2 * Real.pi * ((d : ℝ) / (N : ℝ))) * Complex.I =
            (m : ℂ) * (2 * ↑Real.pi * Complex.I) := hm
        _ = ↑((m : ℝ) * (2 * Real.pi)) * Complex.I := by push_cast; ring))
    simp only [Complex.ofReal_re] at hre
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hdm : (d : ℝ) = (m : ℝ) * (N : ℝ) := by
      have h1 : 2 * Real.pi * ((d : ℝ) / (N : ℝ)) = (m : ℝ) * (2 * Real.pi) := hre
      field_simp [hN0, hpi] at h1 ⊢
      linarith
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hmle : m ≤ 0 := by omega
      have : (m : ℝ) * (N : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hmle) (Nat.cast_nonneg N)
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      linarith
    have hge : (N : ℝ) ≤ (m : ℝ) * (N : ℝ) := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith [hNnonneg]
    have hdlt : (d : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hdN
    linarith
  have hgeom := thm_spectral_form N z hz1
  have hzN : z ^ N = 1 := by
    unfold z
    rw [← Complex.exp_nat_mul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [show (N : ℂ) * (2 * ↑Real.pi * ((d : ℂ) / (N : ℂ)) * Complex.I) =
        ((d : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp [hN0]]
    exact Complex.exp_nat_mul_two_pi_mul_I d
  rw [thm_spectral_geom N z hz1, hgeom, hzN, sub_self, zero_div]

/-- Sum of Fejér weights over all `N` residues equals `1` for any non-integer shift. -/
theorem fejer_sum_eq_one {N : ℕ} (hN : 0 < N) {shift : ℝ} (hs : ∀ k : ℤ, shift ≠ k) :
    ∑ d ∈ Finset.range N, fejer N ((d : ℝ) - shift) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsin_ne : ∀ d : ℕ, Real.sin (Real.pi * (((d : ℝ) - shift) / N)) ≠ 0 := by
    intro d hsin
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨m, hm⟩ := hsin
    have hdiv : ((d : ℝ) - shift) / (N : ℝ) = (m : ℝ) := by
      have := mul_right_cancel₀ Real.pi_ne_zero
        (by linarith : ((d : ℝ) - shift) / N * Real.pi = m * Real.pi)
      exact this
    apply hs ((d : ℤ) - m * (N : ℤ))
    push_cast
    field_simp [hN0] at hdiv
    linarith
  have hterm : ∀ d : ℕ,
      (((N : ℝ) ^ 2) * fejer N ((d : ℝ) - shift) : ℂ) =
        ‖∑ m ∈ Finset.range N,
          Complex.exp
            (2 * ↑Real.pi * ((((d : ℝ) - shift) / N : ℝ) : ℂ) * (m : ℂ) * Complex.I)‖ ^ 2 := by
    intro d
    let θ : ℝ := ((d : ℝ) - shift) / N
    have hds := dirichlet_sine N θ (hsin_ne d)
    have hnorm :
        ‖∑ m ∈ Finset.range N, Complex.exp (2 * ↑Real.pi * (θ : ℂ) * (m : ℂ) * Complex.I)‖ =
          |Real.sin (Real.pi * (N : ℝ) * θ) / Real.sin (Real.pi * θ)| := by
      rw [hds, norm_mul]
      have hexp : ‖Complex.exp (↑Real.pi * ((N : ℂ) - 1) * ↑θ * Complex.I)‖ = 1 := by
        rw [show ↑Real.pi * ((N : ℂ) - 1) * ↑θ * Complex.I =
            (↑(Real.pi * ((N : ℝ) - 1) * θ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp, one_mul]
      rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    have hNθ : Real.pi * (N : ℝ) * θ = Real.pi * ((d : ℝ) - shift) := by
      unfold θ
      field_simp [hN0]
    have hfejer : (N : ℝ) ^ 2 * fejer N ((d : ℝ) - shift) =
        (Real.sin (Real.pi * (N : ℝ) * θ) / Real.sin (Real.pi * θ)) ^ 2 := by
      unfold fejer
      rw [hNθ]
      simp only [θ]
      field_simp [hN0]
    calc
      (((N : ℕ) : ℂ) ^ 2 * ((fejer N ((d : ℝ) - shift) : ℝ) : ℂ)) =
          (((N : ℝ) ^ 2 * fejer N ((d : ℝ) - shift) : ℝ) : ℂ) := by push_cast; rfl
      _ = (((Real.sin (Real.pi * (N : ℝ) * θ) / Real.sin (Real.pi * θ)) ^ 2 : ℝ) : ℂ) := by
        rw [hfejer]
      _ = ((|Real.sin (Real.pi * (N : ℝ) * θ) / Real.sin (Real.pi * θ)| ^ 2 : ℝ) : ℂ) := by
        rw [sq_abs]
      _ = (↑‖∑ m ∈ Finset.range N,
          Complex.exp (2 * ↑Real.pi * ↑θ * ↑m * Complex.I)‖ : ℂ) ^ 2 := by
        rw [← hnorm, Complex.ofReal_pow]
  have hsum_normSq :
      ∑ d ∈ Finset.range N, ((N : ℝ) ^ 2 * fejer N ((d : ℝ) - shift) : ℂ) =
        ∑ d ∈ Finset.range N,
          ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
            Complex.exp (2 * ↑Real.pi * ((((d : ℝ) - shift) / N : ℝ) : ℂ) *
              ((m : ℂ) - (m' : ℂ)) * Complex.I) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hterm d, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self, mul_comm]
    let S : ℂ := ∑ m ∈ Finset.range N,
      Complex.exp (2 * ↑Real.pi * ((((d : ℝ) - shift) / N : ℝ) : ℂ) * (m : ℂ) * Complex.I)
    change S * star S = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hstar : star S = ∑ m' ∈ Finset.range N,
        Complex.exp
          (-(2 * ↑Real.pi * ((((d : ℝ) - shift) / N : ℝ) : ℂ) * (m' : ℂ) * Complex.I)) := by
      unfold S
      rw [star_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.conj_natCast]
      ring
    rw [hstar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [← Complex.exp_add]
    congr 1
    ring
  have hswap :
      (∑ d ∈ Finset.range N,
        ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
          Complex.exp (2 * ↑Real.pi * ((((d : ℝ) - shift) / N : ℝ) : ℂ) *
            ((m : ℂ) - (m' : ℂ)) * Complex.I)) =
      ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
        Complex.exp
            (-(2 * ↑Real.pi * (shift : ℂ) / (N : ℂ) * ((m : ℂ) - (m' : ℂ)) * Complex.I)) *
          ∑ d ∈ Finset.range N,
            Complex.exp
              (2 * ↑Real.pi * (((m : ℂ) - (m' : ℂ)) / (N : ℂ)) * (d : ℂ) * Complex.I) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have heval :
      (∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
        Complex.exp (-(2 * ↑Real.pi * (shift : ℂ) / (N : ℂ) * ((m : ℂ) - (m' : ℂ)) * Complex.I)) *
          ∑ d ∈ Finset.range N,
            Complex.exp (2 * ↑Real.pi * (((m : ℂ) - (m' : ℂ)) / (N : ℂ)) * (d : ℂ) * Complex.I)) =
      (N : ℂ) ^ 2 := by
    have hinner : ∀ m ∈ Finset.range N, ∀ m' ∈ Finset.range N,
        Complex.exp (-(2 * ↑Real.pi * (shift : ℂ) / (N : ℂ) * ((m : ℂ) - (m' : ℂ)) * Complex.I)) *
          ∑ d ∈ Finset.range N,
            Complex.exp (2 * ↑Real.pi * (((m : ℂ) - (m' : ℂ)) / (N : ℂ)) * (d : ℂ) * Complex.I) =
        if m = m' then (N : ℂ) else 0 := by
      intro m hm m' hm'
      have hmlt := Finset.mem_range.mp hm
      have hm'lt := Finset.mem_range.mp hm'
      split_ifs with heq
      · subst heq
        simp
      · suffices hs0 : ∑ d ∈ Finset.range N,
            Complex.exp
              (2 * ↑Real.pi * (((m : ℂ) - (m' : ℂ)) / (N : ℂ)) * (d : ℂ) * Complex.I) = 0 by
          rw [hs0, mul_zero]
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · let delta := m' - m
          have h0 : delta ≠ 0 := by omega
          have hN' : delta < N := by omega
          have hconj := complex_geom_sum_zero hN h0 hN'
          have heqconj :
              (∑ d ∈ Finset.range N,
                Complex.exp
                  (2 * ↑Real.pi * (((m : ℂ) - (m' : ℂ)) / (N : ℂ)) * (d : ℂ) * Complex.I)) =
              star (∑ d ∈ Finset.range N,
                Complex.exp (2 * ↑Real.pi * ((delta : ℂ) / (N : ℂ)) * (d : ℂ) * Complex.I)) := by
            rw [star_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Complex.star_def, ← Complex.exp_conj]
            congr 1
            have hdelta : (delta : ℂ) = (m' : ℂ) - (m : ℂ) := by
              unfold delta; rw [Nat.cast_sub hlt.le]
            have hreal : (2 * ↑Real.pi * ((delta : ℂ) / (N : ℂ)) * (d : ℂ)) =
                ((2 * Real.pi * ((delta : ℝ) / (N : ℝ)) * (d : ℝ) : ℝ) : ℂ) := by push_cast; ring
            rw [mul_assoc _ _ Complex.I, hreal, map_mul, Complex.conj_ofReal, Complex.conj_I,
              ← hreal, hdelta]
            ring
          rw [heqconj, hconj, star_zero]
        · let delta := m - m'
          have h0 : delta ≠ 0 := by omega
          have hN' : delta < N := by omega
          have hsum := complex_geom_sum_zero hN h0 hN'
          refine (Eq.trans (Finset.sum_congr rfl fun d _ => ?_) hsum)
          have hdelta : (delta : ℂ) = (m : ℂ) - (m' : ℂ) := by
            unfold delta; rw [Nat.cast_sub hgt.le]
          rw [hdelta]
    calc
      ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N, _ =
          ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N, if m = m' then (N : ℂ) else 0 :=
        Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun m' hm' => hinner m hm m' hm'
      _ = ∑ m ∈ Finset.range N, (N : ℂ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp [Finset.mem_range.mp hm]
      _ = (N : ℂ) ^ 2 := by simp [sq]
  have heqC : (((N : ℝ) ^ 2 * ∑ d ∈ Finset.range N, fejer N ((d : ℝ) - shift) : ℝ) : ℂ) =
      (((N : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast [Finset.mul_sum]
    exact hsum_normSq.trans (hswap.trans heval)
  exact mul_left_cancel₀ (pow_ne_zero 2 hN0)
    (by simpa [mul_one] using Complex.ofReal_injective heqC)

/-- Summing `fejer N (o - h - shift)` over all `h < N` equals `1`. -/
theorem fejer_sum_sub_left_eq_one {N : ℕ} (hN : 0 < N) (o : ℕ) {shift : ℝ}
    (hs : ∀ k : ℤ, shift ≠ k) :
    ∑ h ∈ Finset.range N, fejer N ((o : ℝ) - (h : ℝ) - shift) = 1 := by
  have hrew : ∀ h : ℕ, fejer N ((o : ℝ) - (h : ℝ) - shift) =
      fejer N ((h : ℝ) - ((o : ℝ) - shift)) := by
    intro h
    rw [← fejer_neg]
    congr 1
    ring
  simp_rw [hrew]
  exact fejer_sum_eq_one hN (nonint_sub_int hs o)

/-- Summing `fejer N (o - h - shift)` over all `o < N` equals `1`. -/
theorem fejer_sum_sub_right_eq_one {N : ℕ} (hN : 0 < N) (h : ℕ) {shift : ℝ}
    (hs : ∀ k : ℤ, shift ≠ k) :
    ∑ o ∈ Finset.range N, fejer N ((o : ℝ) - (h : ℝ) - shift) = 1 := by
  have hrew : ∀ o : ℕ, fejer N ((o : ℝ) - (h : ℝ) - shift) =
      fejer N ((o : ℝ) - (shift + (h : ℝ))) := fun o => by ring_nf
  simp_rw [hrew]
  exact fejer_sum_eq_one hN (nonint_add_int hs h)

/-- Joint mass on `b < Mmin(wide)`, `o < Mmin(narrow)`, before dividing by the wide size. -/
noncomputable def rectangleMass (wide narrow : ℕ) (shift : ℝ) : ℝ :=
  ∑ o ∈ Finset.range (mmin narrow),
    ∑ h ∈ Finset.range (2 ^ narrow),
      (highCopies wide narrow h : ℝ) *
        fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)

/-- Copy count in `[0, Mb)` with high bits `b / 2^(wide - narrow) = h`. -/
def generalCopies (wide narrow Mb h : ℕ) : ℕ :=
  ((Finset.range Mb).filter fun b => b / 2 ^ (wide - narrow) = h).card

/-- Joint mass on `b < Mb`, `o < Mo`, before dividing by `2^wide`. -/
noncomputable def generalRectMass (wide narrow Mb Mo : ℕ) (shift : ℝ) : ℝ :=
  ∑ o ∈ Finset.range Mo,
    ∑ h ∈ Finset.range (2 ^ narrow),
      (generalCopies wide narrow Mb h : ℝ) *
        fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)

theorem generalRectMass_mmin (wide narrow : ℕ) (shift : ℝ) :
    generalRectMass wide narrow (mmin wide) (mmin narrow) shift =
      rectangleMass wide narrow shift := rfl

theorem generalCopies_mono {wide narrow Mb₁ Mb₂ : ℕ} (hM : Mb₁ ≤ Mb₂) (h : ℕ) :
    generalCopies wide narrow Mb₁ h ≤ generalCopies wide narrow Mb₂ h := by
  unfold generalCopies
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hM))

theorem generalRectMass_mono_left {wide narrow Mb₁ Mb₂ Mo : ℕ} (hM : Mb₁ ≤ Mb₂) (shift : ℝ) :
    generalRectMass wide narrow Mb₁ Mo shift ≤ generalRectMass wide narrow Mb₂ Mo shift := by
  unfold generalRectMass
  refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun h _ => ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (generalCopies_mono hM h)) (cor_sampling _ _)

theorem generalRectMass_mono_right {wide narrow Mb Mo₁ Mo₂ : ℕ} (hM : Mo₁ ≤ Mo₂) (shift : ℝ) :
    generalRectMass wide narrow Mb Mo₁ shift ≤ generalRectMass wide narrow Mb Mo₂ shift := by
  unfold generalRectMass
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) ?_
  intro o _ _
  refine Finset.sum_nonneg fun h _ => ?_
  exact mul_nonneg (Nat.cast_nonneg _) (cor_sampling _ _)

theorem generalRectMass_mono {wide narrow Mb₁ Mb₂ Mo₁ Mo₂ : ℕ}
    (hb : Mb₁ ≤ Mb₂) (ho : Mo₁ ≤ Mo₂) (shift : ℝ) :
    generalRectMass wide narrow Mb₁ Mo₁ shift ≤ generalRectMass wide narrow Mb₂ Mo₂ shift :=
  le_trans (generalRectMass_mono_left hb shift) (generalRectMass_mono_right ho shift)

theorem generalCopies_full {wide narrow h : ℕ} (hge : narrow ≤ wide) (hh : h < 2 ^ narrow) :
    generalCopies wide narrow (2 ^ wide) h = 2 ^ (wide - narrow) := by
  let B := 2 ^ (wide - narrow)
  have hB : 0 < B := Nat.two_pow_pos _
  have hpow : 2 ^ narrow * B = 2 ^ wide := by
    have hsum : narrow + (wide - narrow) = wide := by omega
    calc
      2 ^ narrow * B = 2 ^ narrow * 2 ^ (wide - narrow) := rfl
      _ = 2 ^ (narrow + (wide - narrow)) := (Nat.pow_add 2 narrow (wide - narrow)).symm
      _ = 2 ^ wide := by rw [hsum]
  have himage :
      (Finset.range (2 ^ wide)).filter (fun b => b / B = h) =
        (Finset.range B).image (fun r => h * B + r) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hb
      have hdiv := (div_block B h b hB).1 hb.2
      rw [mul_succ_split] at hdiv
      exact ⟨b - h * B, by omega, by omega⟩
    · intro hb
      rcases hb with ⟨r, hr, rfl⟩
      have hlt : h * B + r < 2 ^ wide := by
        have h1 : (h + 1) * B ≤ 2 ^ narrow * B := Nat.mul_le_mul_right B (by omega)
        rw [mul_succ_split, hpow] at h1
        omega
      refine ⟨hlt, (div_block B h (h * B + r) hB).2 ?_⟩
      rw [mul_succ_split]
      exact ⟨Nat.le_add_right _ _, by omega⟩
  unfold generalCopies
  rw [show 2 ^ (wide - narrow) = B from rfl, himage, Finset.card_image_of_injective]
  · simp [B]
  · intro r₁ r₂ hEq
    exact Nat.add_left_cancel hEq

theorem generalCopies_sum_eq {wide narrow Mb : ℕ} (hge : narrow ≤ wide) (hMb : Mb ≤ 2 ^ wide) :
    ∑ h ∈ Finset.range (2 ^ narrow), generalCopies wide narrow Mb h = Mb := by
  let B := 2 ^ (wide - narrow)
  have hB : 0 < B := Nat.two_pow_pos _
  have hpow : 2 ^ narrow * B = 2 ^ wide := by
    have hsum : narrow + (wide - narrow) = wide := by omega
    calc
      2 ^ narrow * B = 2 ^ narrow * 2 ^ (wide - narrow) := rfl
      _ = 2 ^ (narrow + (wide - narrow)) := (Nat.pow_add 2 narrow (wide - narrow)).symm
      _ = 2 ^ wide := by rw [hsum]
  unfold generalCopies
  rw [← Finset.card_biUnion]
  · have hunion :
        (Finset.range (2 ^ narrow)).biUnion
          (fun h => (Finset.range Mb).filter fun b => b / B = h) = Finset.range Mb := by
      ext b
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hb, _⟩
        exact hb
      · intro hb
        refine ⟨b / B, ?_, hb, rfl⟩
        exact (Nat.div_lt_iff_lt_mul hB).mpr (lt_of_lt_of_le hb (hMb.trans_eq hpow.symm))
    rw [hunion, Finset.card_range]
  · intro h₁ _ h₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [Finset.mem_filter] at hb₁ hb₂
    exact hne (hb₁.2.symm.trans hb₂.2)

/-- Full wide register gives acceptance `Mo / 2^narrow`. -/
theorem generalRectMass_full_wide {wide narrow Mo : ℕ} (hge : narrow ≤ wide) {shift : ℝ}
    (hs : ∀ k : ℤ, shift ≠ k) :
    generalRectMass wide narrow (2 ^ wide) Mo shift / ((2 ^ wide : ℕ) : ℝ) =
      (Mo : ℝ) / ((2 ^ narrow : ℕ) : ℝ) := by
  have hsum :
      generalRectMass wide narrow (2 ^ wide) Mo shift =
        ((Mo : ℝ) * ((2 ^ (wide - narrow) : ℕ) : ℝ)) := by
    unfold generalRectMass
    have hrow : ∀ o ∈ Finset.range Mo,
        ∑ h ∈ Finset.range (2 ^ narrow),
          (generalCopies wide narrow (2 ^ wide) h : ℝ) *
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
          ((2 ^ (wide - narrow) : ℕ) : ℝ) := by
      intro o _
      calc
        ∑ h ∈ Finset.range (2 ^ narrow),
            (generalCopies wide narrow (2 ^ wide) h : ℝ) *
              fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
          ∑ h ∈ Finset.range (2 ^ narrow),
            ((2 ^ (wide - narrow) : ℕ) : ℝ) *
              fejer (2 ^ narrow) ((o : ℝ) - (h : ℝ) - shift) := by
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [generalCopies_full hge (Finset.mem_range.mp hh)]
        _ = ((2 ^ (wide - narrow) : ℕ) : ℝ) *
            ∑ h ∈ Finset.range (2 ^ narrow),
              fejer (2 ^ narrow) ((o : ℝ) - (h : ℝ) - shift) := by rw [← Finset.mul_sum]
        _ = ((2 ^ (wide - narrow) : ℕ) : ℝ) := by
          rw [fejer_sum_sub_left_eq_one (Nat.two_pow_pos narrow) o hs, mul_one]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  have hpow : ((2 ^ wide : ℕ) : ℝ) = ((2 ^ narrow : ℕ) : ℝ) * ((2 ^ (wide - narrow) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.pow_add, show narrow + (wide - narrow) = wide by omega]
  rw [hpow]
  have hB0 : ((2 ^ (wide - narrow) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hB0]

/-- Full narrow register gives acceptance `Mb / 2^wide`. -/
theorem generalRectMass_full_narrow {wide narrow Mb : ℕ} (hge : narrow ≤ wide) (hMb : Mb ≤ 2 ^ wide)
    {shift : ℝ} (hs : ∀ k : ℤ, shift ≠ k) :
    generalRectMass wide narrow Mb (2 ^ narrow) shift / ((2 ^ wide : ℕ) : ℝ) =
      (Mb : ℝ) / ((2 ^ wide : ℕ) : ℝ) := by
  have hsum : generalRectMass wide narrow Mb (2 ^ narrow) shift = (Mb : ℝ) := by
    unfold generalRectMass
    rw [Finset.sum_comm]
    have hcol : ∀ h ∈ Finset.range (2 ^ narrow),
        ∑ o ∈ Finset.range (2 ^ narrow),
          (generalCopies wide narrow Mb h : ℝ) *
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
          (generalCopies wide narrow Mb h : ℝ) := by
      intro h _
      rw [← Finset.mul_sum]
      have h1 := fejer_sum_sub_right_eq_one (Nat.two_pow_pos narrow) h hs
      simpa [sub_eq_add_neg, add_assoc] using
        congrArg (fun t => (generalCopies wide narrow Mb h : ℝ) * t) h1
    rw [Finset.sum_congr rfl hcol, ← Nat.cast_sum, generalCopies_sum_eq hge hMb]
  rw [hsum]

/-- On the retained domain, a full register guarantees acceptance at least `1/2`. -/
theorem generalRectMass_full_half_le {wide narrow Mb Mo : ℕ} (hge : narrow ≤ wide)
    (hMb_le : Mb ≤ 2 ^ wide) (hMo_le : Mo ≤ 2 ^ narrow)
    (hMb_lo : 2 ^ (wide - 1) ≤ Mb) (hMo_lo : 2 ^ (narrow - 1) ≤ Mo)
    (hfull : Mb = 2 ^ wide ∨ Mo = 2 ^ narrow)
    {shift : ℝ} (hs : ∀ k : ℤ, shift ≠ k)
    (hw : 1 ≤ wide) (hn : 1 ≤ narrow) :
    (1 / 2 : ℝ) ≤ generalRectMass wide narrow Mb Mo shift / ((2 ^ wide : ℕ) : ℝ) := by
  rcases hfull with rfl | rfl
  · rw [generalRectMass_full_wide hge hs]
    have hN0 : (0 : ℝ) < ((2 ^ narrow : ℕ) : ℝ) := by positivity
    have hhalf : ((2 ^ narrow : ℕ) : ℝ) = 2 * ((2 ^ (narrow - 1) : ℕ) : ℝ) := by
      have : 2 ^ narrow = 2 * 2 ^ (narrow - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one,
          show narrow - 1 + 1 = narrow by omega]
      exact_mod_cast this
    rw [le_div_iff₀ hN0, hhalf]
    have hMoR : ((2 ^ (narrow - 1) : ℕ) : ℝ) ≤ (Mo : ℝ) := by exact_mod_cast hMo_lo
    linarith
  · rw [generalRectMass_full_narrow hge hMb_le hs]
    have hW0 : (0 : ℝ) < ((2 ^ wide : ℕ) : ℝ) := by positivity
    have hhalf : ((2 ^ wide : ℕ) : ℝ) = 2 * ((2 ^ (wide - 1) : ℕ) : ℝ) := by
      have : 2 ^ wide = 2 * 2 ^ (wide - 1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, show wide - 1 + 1 = wide by omega]
      exact_mod_cast this
    rw [le_div_iff₀ hW0, hhalf]
    have hMbR : ((2 ^ (wide - 1) : ℕ) : ℝ) ≤ (Mb : ℝ) := by exact_mod_cast hMb_lo
    linarith

/-- Both registers full yields acceptance probability `1`. -/
theorem generalRectMass_full_eq_one {wide narrow : ℕ} (hge : narrow ≤ wide)
    {shift : ℝ} (hs : ∀ k : ℤ, shift ≠ k) :
    generalRectMass wide narrow (2 ^ wide) (2 ^ narrow) shift / ((2 ^ wide : ℕ) : ℝ) = 1 := by
  rw [generalRectMass_full_wide hge hs]
  have hN0 : ((2 ^ narrow : ℕ) : ℝ) ≠ 0 := by positivity
  exact div_self hN0

theorem rectangle_nonneg (wide narrow : ℕ) (shift : ℝ) :
    0 ≤ rectangleMass wide narrow shift := by
  unfold rectangleMass
  refine Finset.sum_nonneg fun o _ => Finset.sum_nonneg fun h _ => ?_
  exact mul_nonneg (Nat.cast_nonneg _) (cor_sampling _ _)

theorem two_pow_double (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
  have hsum : (n - 1) + 1 = n := by omega
  calc
    2 ^ (n - 1) + 2 ^ (n - 1) = 2 * 2 ^ (n - 1) := by omega
    _ = 2 ^ (1 + (n - 1)) := (Nat.pow_add 2 1 (n - 1)).symm
    _ = 2 ^ n := by rw [Nat.add_comm, hsum]

/-- One narrow row is a complete block below the midpoint plus the single edge index. -/
theorem row_mass (wide narrow : ℕ) (shift : ℝ) (o : ℕ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    ∑ h ∈ Finset.range (2 ^ narrow),
        (highCopies wide narrow h : ℝ) *
          fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
      (((2 ^ (wide - narrow) : ℕ) : ℝ)) *
          ∑ h ∈ Finset.range (2 ^ (narrow - 1)),
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) +
        fejer (2 ^ narrow)
          (((o : ℝ) - ((2 ^ (narrow - 1) : ℕ) : ℝ)) - shift) := by
  let half := 2 ^ (narrow - 1)
  let B := 2 ^ (wide - narrow)
  let f : ℕ → ℝ := fun h =>
    (highCopies wide narrow h : ℝ) *
      fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)
  have htwo : half + half = 2 ^ narrow := two_pow_double narrow hn
  have hsum : ∑ h ∈ Finset.range (2 ^ narrow), f h =
      ∑ h ∈ Finset.range half, f h + ∑ h ∈ Finset.range half, f (half + h) := by
    rw [← htwo, Finset.sum_range_add]
  have hleft : ∑ h ∈ Finset.range half, f h =
      (B : ℝ) * ∑ h ∈ Finset.range half,
        fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hlt : h < half := Finset.mem_range.mp hh
    unfold f
    rw [show highCopies wide narrow h = B from highCopies_bulk hge hn hlt]
  have htail : ∑ h ∈ Finset.range (half - 1), f (half + (h + 1)) = 0 := by
    refine Finset.sum_eq_zero fun h _ => ?_
    have hgt : half < half + (h + 1) := by omega
    unfold f
    rw [highCopies_zero hge hn hgt]
    simp
  have hsucc : half = Nat.succ (half - 1) := by
    have := Nat.two_pow_pos (narrow - 1)
    omega
  have hedge : f half =
      fejer (2 ^ narrow) (((o : ℝ) - ((half : ℕ) : ℝ)) - shift) := by
    have hcopy : highCopies wide narrow half = 1 := highCopies_edge hge hn
    simp [f, hcopy]
  have hright : ∑ h ∈ Finset.range half, f (half + h) = f half := by
    rw [hsucc, Finset.sum_range_succ', Nat.succ_eq_add_one]
    have hidx : half - 1 + 1 = half := by omega
    rw [hidx, htail, zero_add]
  rw [hsum, hleft, hright, hedge]

/-- One more wide qubit doubles the complete blocks and keeps the same edge index. -/
theorem acceptance_wide_monotone (wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    rectangleMass (wide + 1) narrow shift / ((2 ^ (wide + 1) : ℕ) : ℝ) ≤
      rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ) := by
  let half : ℕ := 2 ^ (narrow - 1)
  let B : ℕ := 2 ^ (wide - narrow)
  let edge (o : ℕ) : ℝ :=
    fejer (2 ^ narrow) (((o : ℝ) - ((half : ℕ) : ℝ)) - shift)
  let block (o : ℕ) : ℝ :=
    ∑ h ∈ Finset.range half, fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)
  have hge' : narrow ≤ wide + 1 := by omega
  have hrow (o : ℕ) :
      ∑ h ∈ Finset.range (2 ^ narrow),
          (highCopies wide narrow h : ℝ) *
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
        (B : ℝ) * block o + edge o := by
    simpa [edge, block, half, B] using row_mass wide narrow shift o hge hn
  have hdouble : ((2 ^ (wide + 1 - narrow) : ℕ) : ℝ) = 2 * (B : ℝ) := by
    have hidx : wide + 1 - narrow = (wide - narrow) + 1 := by omega
    rw [hidx, Nat.pow_succ]
    simp [B, Nat.cast_mul, mul_comm]
  have hrow' (o : ℕ) :
      ∑ h ∈ Finset.range (2 ^ narrow),
          (highCopies (wide + 1) narrow h : ℝ) *
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
        2 * ((B : ℝ) * block o + edge o) - edge o := by
    have hmass := row_mass (wide + 1) narrow shift o hge' hn
    simp only [half, B, edge, block] at hmass ⊢
    rw [hdouble] at hmass
    rw [hmass]
    ring
  have hmass : rectangleMass wide narrow shift =
      ∑ o ∈ Finset.range (mmin narrow), ((B : ℝ) * block o + edge o) := by
    unfold rectangleMass
    exact Finset.sum_congr rfl fun o _ => hrow o
  have hmass' : rectangleMass (wide + 1) narrow shift =
      ∑ o ∈ Finset.range (mmin narrow),
        (2 * ((B : ℝ) * block o + edge o) - edge o) := by
    unfold rectangleMass
    exact Finset.sum_congr rfl fun o _ => hrow' o
  have hrel : rectangleMass (wide + 1) narrow shift =
      2 * rectangleMass wide narrow shift -
        ∑ o ∈ Finset.range (mmin narrow), edge o := by
    rw [hmass, hmass', Finset.sum_sub_distrib]
    have hscale :
        ∑ o ∈ Finset.range (mmin narrow), (2 * ((B : ℝ) * block o + edge o)) =
          2 * ∑ o ∈ Finset.range (mmin narrow), ((B : ℝ) * block o + edge o) := by
      rw [Finset.mul_sum]
    rw [hscale]
  set mass := rectangleMass wide narrow shift
  set edgeSum := ∑ o ∈ Finset.range (mmin narrow), edge o
  have hT : 0 ≤ edgeSum := by
    refine Finset.sum_nonneg fun o _ => ?_
    simpa [edge] using cor_sampling (2 ^ narrow)
      (((o : ℝ) - ((half : ℕ) : ℝ)) - shift)
  have hD : (0 : ℝ) < ((2 ^ wide : ℕ) : ℝ) := by positivity
  have htwo : ((2 ^ (wide + 1) : ℕ) : ℝ) = 2 * ((2 ^ wide : ℕ) : ℝ) := by
    have : 2 ^ (wide + 1) = 2 * 2 ^ wide := by rw [Nat.pow_succ, Nat.mul_comm]
    simp [this, Nat.cast_mul]
  rw [hrel, htwo]
  have hsplit : (2 * mass - edgeSum) / (2 * ((2 ^ wide : ℕ) : ℝ)) =
      mass / ((2 ^ wide : ℕ) : ℝ) - edgeSum / (2 * ((2 ^ wide : ℕ) : ℝ)) := by
    rw [sub_div]
    congr 1
    exact mul_div_mul_left mass ((2 ^ wide : ℕ) : ℝ) (by norm_num)
  rw [hsplit]
  have hdrop : 0 ≤ edgeSum / (2 * ((2 ^ wide : ℕ) : ℝ)) :=
    div_nonneg hT (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hD))
  linarith

theorem sum_range_three (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by
  simp [Finset.sum_range_succ]

theorem sum_range_four (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 4, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Finset.sum_range_succ]

/-- `(10, 2)` puts 513, 512, 257 and 257 copies on the four width-2 residues. -/
theorem rectangle_10_2 (shift : ℝ) :
    rectangleMass 10 2 shift =
      (513 : ℝ) * fejer 4 ((0 : ℝ) - shift) +
        (512 : ℝ) * fejer 4 ((1 : ℝ) - shift) +
        (257 : ℝ) * fejer 4 ((2 : ℝ) - shift) +
        (257 : ℝ) * fejer 4 ((3 : ℝ) - shift) := by
  have h0 : highCopies 10 2 0 = 256 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 2) (h := 0)
      (by omega) (by omega) (by decide)
  have h1 : highCopies 10 2 1 = 256 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 2) (h := 1)
      (by omega) (by omega) (by decide)
  have h2 : highCopies 10 2 2 = 1 := by
    simpa using highCopies_edge (wide := 10) (narrow := 2) (by omega) (by omega)
  have h3 : highCopies 10 2 3 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 2) (h := 3)
      (by omega) (by omega) (by decide)
  have hthree : 2 ^ (2 - 1) + 1 = 3 := by norm_num
  have hfour : 2 ^ 2 = 4 := by norm_num
  unfold rectangleMass mmin
  rw [hthree, hfour]
  simp only [sum_range_three, sum_range_four, h0, h1, h2, h3]
  -- Twelve weights. A negative difference is one full cycle below its residue.
  have hd01 : fejer 4 ((0 : ℝ) - 1 - shift) = fejer 4 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((3 : ℝ) - shift)
    have harg : (0 : ℝ) - 1 - shift = ((3 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd02 : fejer 4 ((0 : ℝ) - 2 - shift) = fejer 4 ((2 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((2 : ℝ) - shift)
    have harg : (0 : ℝ) - 2 - shift = ((2 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd03 : fejer 4 ((0 : ℝ) - 3 - shift) = fejer 4 ((1 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((1 : ℝ) - shift)
    have harg : (0 : ℝ) - 3 - shift = ((1 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd12 : fejer 4 ((1 : ℝ) - 2 - shift) = fejer 4 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((3 : ℝ) - shift)
    have harg : (1 : ℝ) - 2 - shift = ((3 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd13 : fejer 4 ((1 : ℝ) - 3 - shift) = fejer 4 ((2 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((2 : ℝ) - shift)
    have harg : (1 : ℝ) - 3 - shift = ((2 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd23 : fejer 4 ((2 : ℝ) - 3 - shift) = fejer 4 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((3 : ℝ) - shift)
    have harg : (2 : ℝ) - 3 - shift = ((3 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, sub_zero]
  simp only [hd01, hd02, hd03, hd12, hd13, hd23, zero_mul, add_zero]
  ring_nf

private theorem accept_10_2_6_cert :
    (rectAcceptWs 10 2 (fejerWeights 2 3 8)).inStrictWindow
      4690309921 4690309924 10000000000 = true ∧
      kernelWeightsValid 2 3 8 = true := by
  decide +kernel

/-- The grouped window at shift `3/8` is the retained mass at `(10, 2)`. -/
theorem accept_10_2_6_rectangle :
    (4690309921 / 10000000000 : ℝ) ≤ rectangleMass 10 2 (3 / 8) / 1024 ∧
      rectangleMass 10 2 (3 / 8) / 1024 ≤ (4690309924 / 10000000000 : ℝ) := by
  have hcert := accept_10_2_6_cert
  have hsound := rectAcceptWs_sound (wide := 10) (narrow := 2) (num := 3) (den := 8)
    (by decide) (by decide) (by decide) hcert.2
  have hwin := Fiv.inStrictWindow_sound hsound (by decide : 0 < 10000000000) hcert.1
  have hsum :
      (∑ d ∈ Finset.range (2 ^ 2),
          (rectCoeff 10 2 d : ℝ) * fejer (2 ^ 2) ((d : ℝ) - (3 : ℝ) / 8)) /
        ((2 ^ 10 : ℕ) : ℝ) =
      rectangleMass 10 2 (3 / 8) / 1024 := by
    rw [rectangle_10_2]
    norm_num [sum_range_four, rectCoeff]
  rw [show ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = (3 : ℝ) / 8 by norm_num] at hwin
  rw [hsum] at hwin
  have hlo : (4690309921 / 10000000000 : ℝ) = ((4690309921 : ℤ) : ℝ) / ((10000000000 : ℕ) : ℝ) := by
    push_cast
    rfl
  have hhi : (4690309924 / 10000000000 : ℝ) = ((4690309924 : ℤ) : ℝ) / ((10000000000 : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hlo, hhi]
  exact ⟨hwin.1.le, hwin.2.le⟩

/-- The drop from one more wide qubit is exactly the narrow edge, spread over both copies. -/
theorem acceptance_wide_gap (wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ) =
      rectangleMass (wide + 1) narrow shift / ((2 ^ (wide + 1) : ℕ) : ℝ) +
        (∑ o ∈ Finset.range (mmin narrow),
            fejer (2 ^ narrow)
              (((o : ℝ) - ((2 ^ (narrow - 1) : ℕ) : ℝ)) - shift)) /
          (2 * ((2 ^ wide : ℕ) : ℝ)) := by
  let half : ℕ := 2 ^ (narrow - 1)
  let B : ℕ := 2 ^ (wide - narrow)
  let edge (o : ℕ) : ℝ :=
    fejer (2 ^ narrow) (((o : ℝ) - ((half : ℕ) : ℝ)) - shift)
  let block (o : ℕ) : ℝ :=
    ∑ h ∈ Finset.range half, fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)
  have hge' : narrow ≤ wide + 1 := by omega
  have hrow (o : ℕ) :
      ∑ h ∈ Finset.range (2 ^ narrow),
          (highCopies wide narrow h : ℝ) *
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
        (B : ℝ) * block o + edge o := by
    simpa [edge, block, half, B] using row_mass wide narrow shift o hge hn
  have hdouble : ((2 ^ (wide + 1 - narrow) : ℕ) : ℝ) = 2 * (B : ℝ) := by
    have hidx : wide + 1 - narrow = (wide - narrow) + 1 := by omega
    rw [hidx, Nat.pow_succ]
    simp [B, Nat.cast_mul, mul_comm]
  have hrow' (o : ℕ) :
      ∑ h ∈ Finset.range (2 ^ narrow),
          (highCopies (wide + 1) narrow h : ℝ) *
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
        2 * ((B : ℝ) * block o + edge o) - edge o := by
    have hmass := row_mass (wide + 1) narrow shift o hge' hn
    simp only [half, B, edge, block] at hmass ⊢
    rw [hdouble] at hmass
    rw [hmass]
    ring
  have hmass : rectangleMass wide narrow shift =
      ∑ o ∈ Finset.range (mmin narrow), ((B : ℝ) * block o + edge o) := by
    unfold rectangleMass
    exact Finset.sum_congr rfl fun o _ => hrow o
  have hmass' : rectangleMass (wide + 1) narrow shift =
      ∑ o ∈ Finset.range (mmin narrow),
        (2 * ((B : ℝ) * block o + edge o) - edge o) := by
    unfold rectangleMass
    exact Finset.sum_congr rfl fun o _ => hrow' o
  have hrel : rectangleMass (wide + 1) narrow shift =
      2 * rectangleMass wide narrow shift -
        ∑ o ∈ Finset.range (mmin narrow), edge o := by
    rw [hmass, hmass', Finset.sum_sub_distrib]
    have hscale :
        ∑ o ∈ Finset.range (mmin narrow), (2 * ((B : ℝ) * block o + edge o)) =
          2 * ∑ o ∈ Finset.range (mmin narrow), ((B : ℝ) * block o + edge o) := by
      rw [Finset.mul_sum]
    rw [hscale]
  set mass := rectangleMass wide narrow shift
  set edgeSum := ∑ o ∈ Finset.range (mmin narrow), edge o
  have hD : (0 : ℝ) < ((2 ^ wide : ℕ) : ℝ) := by positivity
  have htwo : ((2 ^ (wide + 1) : ℕ) : ℝ) = 2 * ((2 ^ wide : ℕ) : ℝ) := by
    have : 2 ^ (wide + 1) = 2 * 2 ^ wide := by rw [Nat.pow_succ, Nat.mul_comm]
    simp [this, Nat.cast_mul]
  have hsplit : (2 * mass - edgeSum) / (2 * ((2 ^ wide : ℕ) : ℝ)) =
      mass / ((2 ^ wide : ℕ) : ℝ) - edgeSum / (2 * ((2 ^ wide : ℕ) : ℝ)) := by
    rw [sub_div]
    congr 1
    exact mul_div_mul_left mass ((2 ^ wide : ℕ) : ℝ) (by norm_num)
  have hedge : edgeSum =
      ∑ o ∈ Finset.range (mmin narrow),
        fejer (2 ^ narrow) (((o : ℝ) - ((2 ^ (narrow - 1) : ℕ) : ℝ)) - shift) := by
    simp [edgeSum, edge, half]
  rw [hrel, htwo, hsplit, hedge]
  have hpos : (0 : ℝ) < 2 * ((2 ^ wide : ℕ) : ℝ) := mul_pos (by norm_num) hD
  field_simp [hpos.ne']
  ring

/-- Growing the wide register any number of steps does not raise acceptance. -/
theorem acceptance_wide_le (k wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    rectangleMass (wide + k) narrow shift / ((2 ^ (wide + k) : ℕ) : ℝ) ≤
      rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep := acceptance_wide_monotone (wide + k) narrow shift (by omega) hn
    exact le_trans hstep ih

end

end BotgeLean
