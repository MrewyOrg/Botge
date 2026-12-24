/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.FixedInterval
public import BotgeLean.TalbotRevival

/-!
# Certified non-dyadic fractional Talbot invariants and exact zero sites at `N = 16`

Proves kernel-checked `2⁻⁸⁰` fixed-point interval enclosures for the 2D participation ratio
`talbotPR2D 4 τ` and Shannon entropy `talbotEntropy2D 4 τ` at the four non-dyadic times
`τ ∈ {1/3, 1/5, 1/7, 1/10}`, together with the three exact zero-probability sites proved by
antipodal cancellation of the quadratic Gauss sum:

- `τ = 1/3`: `P₁(1/3; 8) = 0`, `PR₂ ∈ (18.7472515, 18.7472525)`, `H₂ ∈ (5.041651, 5.041652)`.
- `τ = 1/5`: `P₁(1/5; 8) = 0`, `PR₂ ∈ (45.9437555, 45.9437565)`, `H₂ ∈ (6.092864, 6.092865)`.
- `τ = 1/7`: zero-free, `PR₂ ∈ (82.8973715, 82.8973725)`, `H₂ ∈ (6.835764, 6.835765)`.
- `τ = 1/10`: `P₁(1/10; 0) = 0`, `PR₂ ∈ (43.9696645, 43.9696655)`, `H₂ ∈ (6.143570, 6.143571)`.
-/

namespace BotgeLean

@[expose] public section

/-! ### Cosine wrapper over `sinPiIv` -/

/-- Enclose `Real.cos (Real.pi * (p / q))` using `cos θ = sin(θ + π/2)`. -/
def cosPiIv (p q : ℕ) : Fiv :=
  sinPiIv (2 * p + q) (2 * q)

theorem cosPiIv_sound (p : ℕ) {q : ℕ} (hq : 0 < q) :
    (cosPiIv p q).contains (Real.cos (Real.pi * ((p : ℝ) / (q : ℝ)))) := by
  have h2q : 0 < 2 * q := by omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have heq : Real.cos (Real.pi * ((p : ℝ) / (q : ℝ))) =
      Real.sin (Real.pi * (((2 * p + q : ℕ) : ℝ) / ((2 * q : ℕ) : ℝ))) := by
    have harg : Real.pi * (((2 * p + q : ℕ) : ℝ) / ((2 * q : ℕ) : ℝ)) =
        Real.pi * ((p : ℝ) / (q : ℝ)) + Real.pi / 2 := by
      push_cast; field_simp [hqR]
    rw [harg, Real.sin_add_pi_div_two]
  rw [heq]
  exact sinPiIv_sound (2 * p + q) h2q

/-! ### Exact zero-site cancellation via antipodal pairings -/

/-- Rewrite `quadProp 4 (1 / q) y 0` as `(1 / 16) * ∑_{m < 16} exp(-iπ (q y m + 16 m²) / (8 q))`. -/
private lemma talbot_amp_angle (q : ℕ) (hq : 0 < q) (y : Fin 16) (m : ℕ) :
    2 * Real.pi * Complex.I *
        ((((0 : ℂ) - (y.1 : ℂ)) * (m : ℂ)) / ((2 ^ 4 : ℕ) : ℂ) -
          ((1 / (q : ℝ) : ℝ) : ℂ) * (m : ℂ) ^ 2) =
      -(Real.pi * ((((q * y.1 * m + 16 * m * m : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ))) * Complex.I) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast
  field_simp [hqR, hqC]
  ring

/-- `exp(-iπ r / (8q))` depends only on `r mod (16q)`. -/
private lemma exp_neg_pi_mod (q : ℕ) (hq : 0 < q) (r : ℕ) :
    Complex.exp (-(Real.pi * ((r : ℝ) / ((8 * q : ℕ) : ℝ)) * Complex.I)) =
      Complex.exp (-(Real.pi * (((r % (16 * q) : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ)) * Complex.I)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  set d := r / (16 * q)
  set m := r % (16 * q)
  have hdm : r = m + 16 * q * d := (Nat.mod_add_div r (16 * q)).symm
  have harg :
      -(Real.pi * ((r : ℝ) / ((8 * q : ℕ) : ℝ)) * Complex.I) =
      -(Real.pi * ((m : ℝ) / ((8 * q : ℕ) : ℝ)) * Complex.I) +
        ((-d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdm]
    push_cast
    field_simp [hqC]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Reusable exact-zero lemma: if `Range 16` partitions into 8 pairs `(m₁, m₂)` whose phase
numerators `q y m + 16 m²` differ by `8q mod (16q)`, then `P₁(1/q; y) = 0`. -/
private theorem talbotProb1D_zero_of_pairing (q : ℕ) (hq : 0 < q) (y : Fin 16)
    (pairs : List (ℕ × ℕ))
    (hperm : (pairs.flatMap fun p => [p.1, p.2]).Perm (List.range 16))
    (hanti : ∀ p ∈ pairs,
      (((q * y.1 * p.2 + 16 * p.2 * p.2 : ℕ) : ℤ) -
        ((q * y.1 * p.1 + 16 * p.1 * p.1 : ℕ) : ℤ)) % (16 * q : ℤ) = (8 * q : ℤ)) :
    talbotProb1D 4 (1 / (q : ℝ)) y = 0 := by
  let f : ℕ → ℂ := fun m =>
    Complex.exp (-(Real.pi * ((((q * y.1 * m + 16 * m * m : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ))) *
      Complex.I))
  have hpair_zero : ∀ p ∈ pairs, f p.1 + f p.2 = 0 := by
    intro p hp
    have hmod := hanti p hp
    set a1 : ℤ := ((q * y.1 * p.1 + 16 * p.1 * p.1 : ℕ) : ℤ)
    set a2 : ℤ := ((q * y.1 * p.2 + 16 * p.2 * p.2 : ℕ) : ℤ)
    set k : ℤ := (a2 - a1) / (16 * q : ℤ)
    have hdiff : a2 - a1 = 16 * q * k + 8 * q := by
      have hdm := Int.mul_ediv_add_emod (a2 - a1) (16 * q : ℤ)
      rw [hmod] at hdm; exact hdm.symm
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have harg :
        -(Real.pi * ((((q * y.1 * p.2 + 16 * p.2 * p.2 : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ))) *
          Complex.I) =
        -(Real.pi * ((((q * y.1 * p.1 + 16 * p.1 * p.1 : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ))) *
          Complex.I) - Real.pi * Complex.I +
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hdC : (a2 : ℂ) = (a1 : ℂ) + 16 * (q : ℂ) * (k : ℂ) + 8 * (q : ℂ) := by
        have : a2 = a1 + 16 * q * k + 8 * q := by omega
        exact_mod_cast this
      have h1 : (((q * y.1 * p.1 + 16 * p.1 * p.1 : ℕ) : ℝ) : ℂ) = (a1 : ℂ) := by
        dsimp [a1]; push_cast; rfl
      have h2 : (((q * y.1 * p.2 + 16 * p.2 * p.2 : ℕ) : ℝ) : ℂ) = (a2 : ℂ) := by
        dsimp [a2]; push_cast; rfl
      rw [h1, h2, hdC]
      push_cast
      field_simp [hqC]
      ring
    have hfp2 : f p.2 = -f p.1 := by
      change Complex.exp (-(Real.pi * ((((q * y.1 * p.2 + 16 * p.2 * p.2 : ℕ) : ℝ) /
          ((8 * q : ℕ) : ℝ))) * Complex.I)) =
        -Complex.exp (-(Real.pi * ((((q * y.1 * p.1 + 16 * p.1 * p.1 : ℕ) : ℝ) /
          ((8 * q : ℕ) : ℝ))) * Complex.I))
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    rw [hfp2, add_neg_cancel]
  have hsum_pairs : ∀ ps : List (ℕ × ℕ),
      (∀ p ∈ ps, f p.1 + f p.2 = 0) →
      ((ps.flatMap fun p => [p.1, p.2]).map f).sum = 0 := by
    intro ps
    induction ps with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hps
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [hps p List.mem_cons_self, zero_add]
      exact ih (fun x hx => hps x (List.mem_cons_of_mem p hx))
  have hsum_list : ((pairs.flatMap fun p => [p.1, p.2]).map f).sum = 0 :=
    hsum_pairs pairs hpair_zero
  have hsum_fin : ∑ m ∈ Finset.range 16, f m = 0 := by
    have hlist : ((List.range 16).map f).sum = ∑ m ∈ Finset.range 16, f m := by
      change ∑ m ∈ (List.range 16).toFinset, f m = ∑ m ∈ Finset.range 16, f m
      rw [List.toFinset_range]
    rw [← hlist, ← (hperm.map f).sum_eq, hsum_list]
  have hamp : quadProp 4 (1 / (q : ℝ)) y ⟨0, by decide⟩ = 0 := by
    rw [quadProp_entry_sum]
    have h16_eq :
        ((2 ^ 4 : ℕ) : ℂ)⁻¹ *
          ∑ m ∈ Finset.range (2 ^ 4),
            Complex.exp (2 * Real.pi * Complex.I *
              ((((⟨0, Nat.two_pow_pos 4⟩ : Fin (2 ^ 4)).1 : ℂ) - (y.1 : ℂ)) * (m : ℂ) /
                  ((2 ^ 4 : ℕ) : ℂ) -
                ((1 / (q : ℝ) : ℝ) : ℂ) * (m : ℂ) ^ 2)) =
        (16 : ℂ)⁻¹ * ∑ m ∈ Finset.range 16, f m := by
      have hcongr : ∀ m ∈ Finset.range 16,
          Complex.exp (2 * Real.pi * Complex.I *
            ((((0 : ℂ) - (y.1 : ℂ)) * (m : ℂ)) / ((2 ^ 4 : ℕ) : ℂ) -
              ((1 / (q : ℝ) : ℝ) : ℂ) * (m : ℂ) ^ 2)) = f m := fun m _ => by
        dsimp [f]; congr 1
        simpa using talbot_amp_angle q hq y m
      norm_num
      exact Finset.sum_congr rfl fun m hm => by
        have h := hcongr m hm
        norm_num at h
        exact h
    rw [h16_eq, hsum_fin, mul_zero]
  unfold talbotProb1D
  rw [show (⟨0, Nat.two_pow_pos 4⟩ : Fin (2 ^ 4)) = ⟨0, by decide⟩ from rfl, hamp]
  simp

/-- Exact zero site at `τ = 1/3, N = 16, y = 8`. -/
theorem talbotProb1D_16_third_zero8 :
    talbotProb1D 4 (1 / 3 : ℝ) ⟨8, by decide⟩ = 0 :=
  talbotProb1D_zero_of_pairing 3 (by decide) ⟨8, by decide⟩
    [(0, 3), (1, 2), (4, 5), (6, 9), (7, 8), (10, 11), (12, 15), (13, 14)]
    (by decide) (by decide)

/-- Exact zero site at `τ = 1/5, N = 16, y = 8`. -/
theorem talbotProb1D_16_fifth_zero8 :
    talbotProb1D 4 (1 / 5 : ℝ) ⟨8, by decide⟩ = 0 :=
  talbotProb1D_zero_of_pairing 5 (by decide) ⟨8, by decide⟩
    [(0, 5), (1, 4), (2, 3), (6, 9), (7, 8), (10, 15), (11, 14), (12, 13)]
    (by decide) (by decide)

/-- Exact zero site at `τ = 1/10, N = 16, y = 0`. -/
theorem talbotProb1D_16_tenth_zero0 :
    talbotProb1D 4 (1 / 10 : ℝ) ⟨0, by decide⟩ = 0 :=
  talbotProb1D_zero_of_pairing 10 (by decide) ⟨0, by decide⟩
    [(0, 5), (1, 4), (2, 3), (6, 9), (7, 8), (10, 15), (11, 14), (12, 13)]
    (by decide) (by decide)

/-! ### Exact trigonometric formula for `talbotProb1D 4 (1 / q)` -/

theorem talbotProb1D_eq_cos_sin_sum (q : ℕ) (hq : 0 < q) (y : Fin 16) :
    talbotProb1D 4 (1 / (q : ℝ)) y =
      ((∑ m ∈ Finset.range 16,
          Real.cos (Real.pi * (((q * y.1 * m + 16 * m * m) % (16 * q) : ℕ) : ℝ) /
            ((8 * q : ℕ) : ℝ))) ^ 2 +
       (∑ m ∈ Finset.range 16,
          Real.sin (Real.pi * (((q * y.1 * m + 16 * m * m) % (16 * q) : ℕ) : ℝ) /
            ((8 * q : ℕ) : ℝ))) ^ 2) / 256 := by
  let ang : ℕ → ℝ := fun m =>
    Real.pi * ((((q * y.1 * m + 16 * m * m) % (16 * q) : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ))
  have hsum :
      ∑ m ∈ Finset.range 16,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((0 : ℂ) - (y.1 : ℂ)) * (m : ℂ)) / ((2 ^ 4 : ℕ) : ℂ) -
            ((1 / (q : ℝ) : ℝ) : ℂ) * (m : ℂ) ^ 2)) =
      ((∑ m ∈ Finset.range 16, Real.cos (ang m) : ℝ) : ℂ) -
        ((∑ m ∈ Finset.range 16, Real.sin (ang m) : ℝ) : ℂ) * Complex.I := by
    have hterm : ∀ m ∈ Finset.range 16,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((0 : ℂ) - (y.1 : ℂ)) * (m : ℂ)) / ((2 ^ 4 : ℕ) : ℂ) -
            ((1 / (q : ℝ) : ℝ) : ℂ) * (m : ℂ) ^ 2)) =
        (Real.cos (ang m) : ℂ) - (Real.sin (ang m) : ℂ) * Complex.I := fun m _ => by
      rw [talbot_amp_angle q hq y m, exp_neg_pi_mod q hq]
      set r := (q * y.1 * m + 16 * m * m) % (16 * q)
      have harg :
          -(Real.pi * ((r : ℝ) / ((8 * q : ℕ) : ℝ)) * Complex.I) =
          ((-ang m : ℝ) : ℂ) * Complex.I := by
        dsimp [ang, r]; push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    push_cast; rfl
  unfold talbotProb1D
  rw [quadProp_entry_sum]
  have h16_eq :
      ((2 ^ 4 : ℕ) : ℂ)⁻¹ *
        ∑ m ∈ Finset.range (2 ^ 4),
          Complex.exp (2 * Real.pi * Complex.I *
            ((((⟨0, Nat.two_pow_pos 4⟩ : Fin (2 ^ 4)).1 : ℂ) - (y.1 : ℂ)) * (m : ℂ) /
                ((2 ^ 4 : ℕ) : ℂ) -
              ((1 / (q : ℝ) : ℝ) : ℂ) * (m : ℂ) ^ 2)) =
      (16 : ℂ)⁻¹ *
        ∑ m ∈ Finset.range 16,
          Complex.exp (2 * Real.pi * Complex.I *
            ((((0 : ℂ) - (y.1 : ℂ)) * (m : ℂ)) / ((2 ^ 4 : ℕ) : ℂ) -
              ((1 / (q : ℝ) : ℝ) : ℂ) * (m : ℂ) ^ 2)) := by
    norm_num
  rw [h16_eq, hsum, norm_mul, mul_pow,
    norm_inv, show ‖(16 : ℂ)‖ = (16 : ℝ) by norm_num, inv_pow,
    show ((16 : ℝ) ^ 2)⁻¹ = (256 : ℝ)⁻¹ by norm_num]
  have hns :
      ‖((∑ m ∈ Finset.range 16, Real.cos (ang m) : ℝ) : ℂ) -
        ((∑ m ∈ Finset.range 16, Real.sin (ang m) : ℝ) : ℂ) * Complex.I‖ ^ 2 =
      (∑ m ∈ Finset.range 16, Real.cos (ang m)) ^ 2 +
        (∑ m ∈ Finset.range 16, Real.sin (ang m)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [hns]
  have heq_ang : ∀ m : ℕ,
      Real.pi * (((q * y.1 * m + 16 * m * m) % (16 * q) : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ) = ang m :=
    fun m => by dsimp [ang]; ring
  simp_rw [heq_ang]
  ring

/-! ### Quadrant-folded sine table and witness-backed interval checkers -/

/-- Validate that `tbl` encloses `sin(π r / (8q))` for all `0 ≤ r ≤ 4q`. -/
def checkSinTblAux (q : ℕ) : ℕ → List Fiv → Bool
  | _, [] => true
  | r, w :: ws =>
    let ref :=
      if r = 0 then Fiv.zero
      else if r = 4 * q then Fiv.ofNat 1
      else sinPiIv r (8 * q)
    w.encloses ref && checkSinTblAux q (r + 1) ws

/-- Top-level checker for a sine table of length `4q + 1`. -/
def checkSinTbl (q : ℕ) (tbl : List Fiv) : Bool :=
  decide (tbl.length = 4 * q + 1) && checkSinTblAux q 0 tbl

/-- Soundness predicate for a quadrant-folded sine table at denominator `8q`. -/
def SinTblValid (q : ℕ) (tbl : List Fiv) : Prop :=
  tbl.length = 4 * q + 1 ∧
    ∀ r ≤ 4 * q, (tbl.getD r Fiv.zero).contains (Real.sin (Real.pi * ((r : ℝ) / ((8 * q : ℕ) : ℝ))))

private lemma checkSinTblAux_sound (q : ℕ) (hq : 0 < q) :
    ∀ (k : ℕ) (ws : List Fiv), checkSinTblAux q k ws = true →
      ∀ i < ws.length,
        (ws.getD i Fiv.zero).contains
          (Real.sin (Real.pi * (((k + i : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ))))
  | _, [], _, _, hi => absurd hi (by simp)
  | k, w :: ws, hok, 0, _ => by
    simp only [checkSinTblAux, Bool.and_eq_true] at hok
    simp only [List.getD_cons_zero, add_zero]
    split_ifs at hok with h0 h4
    · subst h0
      simp only [Nat.cast_zero, zero_div, mul_zero, Real.sin_zero]
      exact Fiv.encloses_sound Fiv.zero_contains hok.1
    · rw [h4]
      have harg : Real.pi * (((4 * q : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ)) = Real.pi / 2 := by
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        push_cast; field_simp [hqR]; norm_num
      rw [harg, Real.sin_pi_div_two]
      exact Fiv.encloses_sound (by simpa using Fiv.ofNat_sound 1) hok.1
    · exact Fiv.encloses_sound (sinPiIv_sound k (by omega)) hok.1
  | k, _ :: ws, hok, i + 1, hi => by
    simp only [checkSinTblAux, Bool.and_eq_true] at hok
    simp only [List.length_cons] at hi
    have h := checkSinTblAux_sound q hq (k + 1) ws hok.2 i (by omega)
    simpa [List.getD_cons_succ, show k + 1 + i = k + (i + 1) by omega] using h

theorem checkSinTbl_sound {q : ℕ} (hq : 0 < q) {tbl : List Fiv}
    (hok : checkSinTbl q tbl = true) : SinTblValid q tbl := by
  simp only [checkSinTbl, Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨hok.1, fun r hr => ?_⟩
  have h := checkSinTblAux_sound q hq 0 tbl hok.2 r (by omega)
  simpa using h

/-- Quadrant-folded lookup of `sin(π r / (8q))` from a validated table. -/
def sinFromTbl (tbl : List Fiv) (q r : ℕ) : Fiv :=
  let m := r % (16 * q)
  if m ≤ 4 * q then tbl.getD m Fiv.zero
  else if m ≤ 8 * q then tbl.getD (8 * q - m) Fiv.zero
  else if m ≤ 12 * q then (tbl.getD (m - 8 * q) Fiv.zero).neg
  else (tbl.getD (16 * q - m) Fiv.zero).neg

/-- Quadrant-folded lookup of `cos(π r / (8q)) = sin(π (r + 4q) / (8q))`. -/
def cosFromTbl (tbl : List Fiv) (q r : ℕ) : Fiv :=
  sinFromTbl tbl q (r + 4 * q)

theorem sinFromTbl_sound {q : ℕ} (hq : 0 < q) {tbl : List Fiv}
    (hvalid : SinTblValid q tbl) (r : ℕ) :
    (sinFromTbl tbl q r).contains (Real.sin (Real.pi * ((r : ℝ) / ((8 * q : ℕ) : ℝ)))) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  set m := r % (16 * q)
  have hm_lt : m < 16 * q := Nat.mod_lt r (by omega)
  have hdm : r = m + 16 * q * (r / (16 * q)) := by
    have := Nat.div_add_mod r (16 * q); omega
  have hper : Real.sin (Real.pi * ((r : ℝ) / ((8 * q : ℕ) : ℝ))) =
      Real.sin (Real.pi * ((m : ℝ) / ((8 * q : ℕ) : ℝ))) := by
    have harg : Real.pi * ((r : ℝ) / ((8 * q : ℕ) : ℝ)) =
        Real.pi * ((m : ℝ) / ((8 * q : ℕ) : ℝ)) +
          ((r / (16 * q) : ℕ) : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [hdm]
      push_cast; field_simp [hqR]; ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  rw [hper]
  unfold sinFromTbl
  dsimp only
  split_ifs with h1 h2 h3
  · exact hvalid.2 m h1
  · have harg : Real.pi * ((m : ℝ) / ((8 * q : ℕ) : ℝ)) =
        Real.pi - Real.pi * (((8 * q - m : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ)) := by
      rw [Nat.cast_sub h2]; push_cast; field_simp [hqR]; ring
    rw [harg, Real.sin_pi_sub]
    exact hvalid.2 (8 * q - m) (by omega)
  · have harg : Real.pi * ((m : ℝ) / ((8 * q : ℕ) : ℝ)) =
        Real.pi * (((m - 8 * q : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ)) + Real.pi := by
      rw [Nat.cast_sub (by omega : 8 * q ≤ m)]; push_cast; field_simp [hqR]; ring
    rw [harg, Real.sin_add_pi]
    exact Fiv.neg_sound (hvalid.2 (m - 8 * q) (by omega))
  · have harg : Real.pi * ((m : ℝ) / ((8 * q : ℕ) : ℝ)) =
        2 * Real.pi - Real.pi * (((16 * q - m : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hm_lt.le]; push_cast; field_simp [hqR]; ring
    rw [harg, Real.sin_two_pi_sub]
    exact Fiv.neg_sound (hvalid.2 (16 * q - m) (by omega))

theorem cosFromTbl_sound {q : ℕ} (hq : 0 < q) {tbl : List Fiv}
    (hvalid : SinTblValid q tbl) (r : ℕ) :
    (cosFromTbl tbl q r).contains (Real.cos (Real.pi * ((r : ℝ) / ((8 * q : ℕ) : ℝ)))) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have heq : Real.cos (Real.pi * ((r : ℝ) / ((8 * q : ℕ) : ℝ))) =
      Real.sin (Real.pi * (((r + 4 * q : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ))) := by
    have harg : Real.pi * (((r + 4 * q : ℕ) : ℝ) / ((8 * q : ℕ) : ℝ)) =
        Real.pi * ((r : ℝ) / ((8 * q : ℕ) : ℝ)) + Real.pi / 2 := by
      push_cast; field_simp [hqR]; ring
    rw [harg, Real.sin_add_pi_div_two]
  rw [heq]
  exact sinFromTbl_sound hq hvalid (r + 4 * q)

/-- Sum of `cos` and `sin` interval lookups over `m = 0 .. k - 1`. -/
def sumCosSin (tbl : List Fiv) (q y : ℕ) : ℕ → Fiv × Fiv
  | 0 => (Fiv.zero, Fiv.zero)
  | k + 1 =>
    let (re, im) := sumCosSin tbl q y k
    let ang := (q * y * k + 16 * k * k) % (16 * q)
    (re.add (cosFromTbl tbl q ang), im.add (sinFromTbl tbl q ang))

/-- Interval enclosure for `talbotProb1D 4 (1 / q) y`. -/
def talbotProb1DIv (tbl : List Fiv) (q y : ℕ) : Fiv :=
  let (re, im) := sumCosSin tbl q y 16
  (re.sq.add im.sq).divNat 256

theorem talbotProb1DIv_sound {q : ℕ} (hq : 0 < q) {tbl : List Fiv}
    (hvalid : SinTblValid q tbl) (y : Fin 16) :
    (talbotProb1DIv tbl q y.1).contains (talbotProb1D 4 (1 / (q : ℝ)) y) := by
  have hsum : ∀ k : ℕ,
      (sumCosSin tbl q y.1 k).1.contains
        (∑ m ∈ Finset.range k,
          Real.cos (Real.pi * (((q * y.1 * m + 16 * m * m) % (16 * q) : ℕ) : ℝ) /
            ((8 * q : ℕ) : ℝ))) ∧
      (sumCosSin tbl q y.1 k).2.contains
        (∑ m ∈ Finset.range k,
          Real.sin (Real.pi * (((q * y.1 * m + 16 * m * m) % (16 * q) : ℕ) : ℝ) /
            ((8 * q : ℕ) : ℝ))) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa [sumCosSin] using Fiv.zero_contains,
        by simpa [sumCosSin] using Fiv.zero_contains⟩
    | succ k ih =>
      simp only [sumCosSin, Finset.sum_range_succ]
      set ang := (q * y.1 * k + 16 * k * k) % (16 * q)
      have hc := cosFromTbl_sound hq hvalid ang
      have hs := sinFromTbl_sound hq hvalid ang
      have heq : Real.pi * ((ang : ℝ) / ((8 * q : ℕ) : ℝ)) =
          Real.pi * (ang : ℝ) / ((8 * q : ℕ) : ℝ) := by ring
      rw [heq] at hc hs
      exact ⟨Fiv.add_sound ih.1 hc, Fiv.add_sound ih.2 hs⟩
  have h16 := hsum 16
  have hsq := Fiv.add_sound (Fiv.sq_sound h16.1) (Fiv.sq_sound h16.2)
  have hdiv := Fiv.divNat_sound hsq (by decide : 0 < 256)
  rw [talbotProb1D_eq_cos_sin_sum q hq y]
  exact hdiv

/-- Check a precomputed list of 16 probability witnesses against `talbotProb1DIv`. -/
def checkProbTblAux (tbl : List Fiv) (q : ℕ) : ℕ → List Fiv → Bool
  | _, [] => true
  | y, w :: ws => w.encloses (talbotProb1DIv tbl q y) && checkProbTblAux tbl q (y + 1) ws

/-- Top-level checker verifying length 16 and interval enclosure for each probability witness. -/
def checkProbTbl (tbl : List Fiv) (q : ℕ) (pws : List Fiv) : Bool :=
  decide (pws.length = 16) && checkProbTblAux tbl q 0 pws

/-- Soundness predicate stating `pws` encloses `talbotProb1D 4 (1 / q) y` for all `y : Fin 16`. -/
def ProbTblValid (q : ℕ) (pws : List Fiv) : Prop :=
  pws.length = 16 ∧
    ∀ y : Fin 16, (pws.getD y.1 Fiv.zero).contains (talbotProb1D 4 (1 / (q : ℝ)) y)

private lemma checkProbTblAux_sound {q : ℕ} (hq : 0 < q) {tbl : List Fiv}
    (hvalid : SinTblValid q tbl) :
    ∀ (k : ℕ) (ws : List Fiv), checkProbTblAux tbl q k ws = true →
      ∀ (i : ℕ) (_hi : i < ws.length) (hbound : k + i < 16),
        (ws.getD i Fiv.zero).contains
          (talbotProb1D 4 (1 / (q : ℝ)) ⟨k + i, hbound⟩)
  | _, [], _, _, hi, _ => absurd hi (by simp)
  | k, w :: ws, hok, 0, _, hbound => by
    simp only [checkProbTblAux, Bool.and_eq_true] at hok
    simp only [List.getD_cons_zero]
    exact Fiv.encloses_sound (talbotProb1DIv_sound hq hvalid ⟨k, hbound⟩) hok.1
  | k, _ :: ws, hok, i + 1, hi, hbound => by
    simp only [checkProbTblAux, Bool.and_eq_true] at hok
    simp only [List.length_cons] at hi
    have h := checkProbTblAux_sound hq hvalid (k + 1) ws hok.2 i (by omega) (by omega)
    simpa [List.getD_cons_succ, show k + 1 + i = k + (i + 1) by omega] using h

theorem checkProbTbl_sound {q : ℕ} (hq : 0 < q) {tbl pws : List Fiv}
    (hsin : SinTblValid q tbl) (hok : checkProbTbl tbl q pws = true) : ProbTblValid q pws := by
  simp only [checkProbTbl, Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨hok.1, fun y => ?_⟩
  have h := checkProbTblAux_sound hq hsin 0 pws hok.2 y.1 (by omega) (by omega)
  simpa using h

/-- Sum of squared probabilities over `pws`. -/
def sumSqList : List Fiv → Fiv
  | [] => Fiv.zero
  | w :: ws => w.sq.add (sumSqList ws)

private lemma sumSqList_sound {q : ℕ} {ws : List Fiv} (k : ℕ)
    (h : ∀ (i : ℕ), i < ws.length → ∀ (hb : k + i < 16),
      (ws.getD i Fiv.zero).contains (talbotProb1D 4 (1 / (q : ℝ)) ⟨k + i, hb⟩))
    (hlen : k + ws.length ≤ 16) :
    (sumSqList ws).contains
      (∑ i ∈ Finset.range ws.length,
        if hb : k + i < 16 then talbotProb1D 4 (1 / (q : ℝ)) ⟨k + i, hb⟩ ^ 2 else 0) := by
  induction ws generalizing k with
  | nil => simpa [sumSqList] using Fiv.zero_contains
  | cons w ws ih =>
    simp only [sumSqList, List.length_cons] at hlen ⊢
    rw [Finset.sum_range_succ']
    have hk16 : k < 16 := by omega
    have h0 := h 0 (by simp) (by omega)
    simp only [List.getD_cons_zero, add_zero] at h0
    have htail := ih (k + 1) (fun i hi hb => by
      have := h (i + 1) (by simp [List.length_cons]; omega) (by omega)
      simpa [List.getD_cons_succ, show k + 1 + i = k + (i + 1) by omega] using this) (by omega)
    have hsum := Fiv.add_sound (Fiv.sq_sound h0) htail
    have hcongr :
        (∑ i ∈ Finset.range ws.length,
          if hb : k + 1 + i < 16 then talbotProb1D 4 (1 / (q : ℝ)) ⟨k + 1 + i, hb⟩ ^ 2 else 0) =
        ∑ i ∈ Finset.range ws.length,
          if hb : k + (i + 1) < 16 then
            talbotProb1D 4 (1 / (q : ℝ)) ⟨k + (i + 1), hb⟩ ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ => by
        simp [show k + 1 + i = k + (i + 1) by omega]
    rw [hcongr] at hsum
    have hswap :
        (∑ x ∈ Finset.range ws.length,
          if hb : k + (x + 1) < 16 then
            talbotProb1D 4 (1 / (q : ℝ)) ⟨k + (x + 1), hb⟩ ^ 2 else 0) +
          (if hb : k < 16 then talbotProb1D 4 (1 / (q : ℝ)) ⟨k, hb⟩ ^ 2 else 0) =
        talbotProb1D 4 (1 / (q : ℝ)) ⟨k, hk16⟩ ^ 2 +
          ∑ x ∈ Finset.range ws.length,
            if hb : k + (x + 1) < 16 then
              talbotProb1D 4 (1 / (q : ℝ)) ⟨k + (x + 1), hb⟩ ^ 2 else 0 := by
      simp [hk16, add_comm]
    simp only [add_zero]
    rw [hswap]
    exact hsum

/-- Sum of `-p log₂ p` over `pws`, skipping exact zero site `skipIdx` (if any). -/
def sumEntList (skipIdx : ℕ) : ℕ → List Fiv → Fiv
  | _, [] => Fiv.zero
  | i, w :: ws =>
    let term := if i = skipIdx then Fiv.zero else w.negMulLog
    term.add (sumEntList skipIdx (i + 1) ws)

/-- Boolean precondition that every non-skipped site in `pws` has strictly positive lower bound. -/
def entPosOk (skipIdx : ℕ) : ℕ → List Fiv → Bool
  | _, [] => true
  | i, w :: ws =>
    (if i = skipIdx then true else decide (0 < w.lo)) && entPosOk skipIdx (i + 1) ws

private lemma entPosOk_sound {q skipIdx : ℕ} (ws : List Fiv) :
    ∀ (k : ℕ), entPosOk skipIdx k ws = true →
      (∀ (i : ℕ), i < ws.length → ∀ (hb : k + i < 16),
        (ws.getD i Fiv.zero).contains (talbotProb1D 4 (1 / (q : ℝ)) ⟨k + i, hb⟩)) →
      ∀ (i : ℕ), i < ws.length → ∀ (hb : k + i < 16), k + i ≠ skipIdx →
        0 < talbotProb1D 4 (1 / (q : ℝ)) ⟨k + i, hb⟩ := by
  induction ws with
  | nil => intro _ _ _ _ hi; simp at hi
  | cons w ws ih =>
    intro k hpos h i hi hb hne
    simp only [entPosOk, Bool.and_eq_true] at hpos
    cases i with
    | zero =>
      have hk_ne : k ≠ skipIdx := by simpa using hne
      simp only [hk_ne, ↓reduceIte, decide_eq_true_eq] at hpos
      have h0 := h 0 (by simp) (by omega)
      simp only [List.getD_cons_zero] at h0
      exact lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hpos.1) scaleR_pos) h0.1
    | succ i' =>
      have htail := ih (k + 1) hpos.2 (fun j hj hbj => by
        have := h (j + 1) (by simp [List.length_cons]; omega) (by omega)
        simpa [List.getD_cons_succ, show k + 1 + j = k + (j + 1) by omega] using this)
        i' (by simp [List.length_cons] at hi; omega) (by omega) (by omega)
      simpa [show k + 1 + i' = k + (i' + 1) by omega] using htail

private lemma sumEntList_sound {q skipIdx : ℕ}
    (hskip : ∀ h : skipIdx < 16, talbotProb1D 4 (1 / (q : ℝ)) ⟨skipIdx, h⟩ = 0)
    (ws : List Fiv) :
    ∀ (k : ℕ), entPosOk skipIdx k ws = true →
      (∀ (i : ℕ), i < ws.length → ∀ (hb : k + i < 16),
        (ws.getD i Fiv.zero).contains (talbotProb1D 4 (1 / (q : ℝ)) ⟨k + i, hb⟩)) →
      k + ws.length ≤ 16 →
      (sumEntList skipIdx k ws).contains
        (∑ i ∈ Finset.range ws.length,
          if hb : k + i < 16 then
            if talbotProb1D 4 (1 / (q : ℝ)) ⟨k + i, hb⟩ = 0 then 0
            else negMulLogReal (talbotProb1D 4 (1 / (q : ℝ)) ⟨k + i, hb⟩)
          else 0) := by
  induction ws with
  | nil => intro k _ _ _; simpa [sumEntList] using Fiv.zero_contains
  | cons w ws ih =>
    intro k hpos h hlen
    simp only [entPosOk, Bool.and_eq_true] at hpos
    simp only [sumEntList, List.length_cons] at hlen ⊢
    rw [Finset.sum_range_succ']
    have hk16 : k < 16 := by omega
    have h0 := h 0 (by simp) (by omega)
    simp only [List.getD_cons_zero, add_zero] at h0
    have hterm :
        (if k = skipIdx then Fiv.zero else w.negMulLog).contains
          (if talbotProb1D 4 (1 / (q : ℝ)) ⟨k, hk16⟩ = 0 then 0
           else negMulLogReal (talbotProb1D 4 (1 / (q : ℝ)) ⟨k, hk16⟩)) := by
      by_cases heq : k = skipIdx
      · simp only [heq, ↓reduceIte]
        have hz : talbotProb1D 4 (1 / (q : ℝ)) ⟨skipIdx, heq ▸ hk16⟩ = 0 := hskip (heq ▸ hk16)
        rw [hz, ite_eq_left rfl]
        exact Fiv.zero_contains
      · simp only [heq, ↓reduceIte] at hpos ⊢
        have hw_pos : 0 < w.lo := by simpa using hpos.1
        have hp_pos : (0 : ℝ) < talbotProb1D 4 (1 / (q : ℝ)) ⟨k, hk16⟩ :=
          lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hw_pos) scaleR_pos) h0.1
        simp only [hp_pos.ne', ↓reduceIte]
        exact Fiv.negMulLog_sound h0 hw_pos
    have htail := ih (k + 1) hpos.2 (fun i hi hb => by
      have := h (i + 1) (by simp [List.length_cons]; omega) (by omega)
      simpa [List.getD_cons_succ, show k + 1 + i = k + (i + 1) by omega] using this) (by omega)
    have hsum := Fiv.add_sound hterm htail
    have hcongr :
        (∑ i ∈ Finset.range ws.length,
          if hb : k + 1 + i < 16 then
            if talbotProb1D 4 (1 / (q : ℝ)) ⟨k + 1 + i, hb⟩ = 0 then 0
            else negMulLogReal (talbotProb1D 4 (1 / (q : ℝ)) ⟨k + 1 + i, hb⟩)
          else 0) =
        ∑ i ∈ Finset.range ws.length,
          if hb : k + (i + 1) < 16 then
            if talbotProb1D 4 (1 / (q : ℝ)) ⟨k + (i + 1), hb⟩ = 0 then 0
            else negMulLogReal (talbotProb1D 4 (1 / (q : ℝ)) ⟨k + (i + 1), hb⟩)
          else 0 :=
      Finset.sum_congr rfl fun i _ => by
        simp [show k + 1 + i = k + (i + 1) by omega]
    rw [hcongr] at hsum
    have hswap :
        (∑ x ∈ Finset.range ws.length,
          if hb : k + (x + 1) < 16 then
            if talbotProb1D 4 (1 / (q : ℝ)) ⟨k + (x + 1), hb⟩ = 0 then 0
            else negMulLogReal (talbotProb1D 4 (1 / (q : ℝ)) ⟨k + (x + 1), hb⟩)
          else 0) +
          (if hb : k < 16 then
            if talbotProb1D 4 (1 / (q : ℝ)) ⟨k, hb⟩ = 0 then 0
            else negMulLogReal (talbotProb1D 4 (1 / (q : ℝ)) ⟨k, hb⟩)
          else 0) =
        (if talbotProb1D 4 (1 / (q : ℝ)) ⟨k, hk16⟩ = 0 then 0
         else negMulLogReal (talbotProb1D 4 (1 / (q : ℝ)) ⟨k, hk16⟩)) +
          ∑ x ∈ Finset.range ws.length,
            if hb : k + (x + 1) < 16 then
              if talbotProb1D 4 (1 / (q : ℝ)) ⟨k + (x + 1), hb⟩ = 0 then 0
              else negMulLogReal (talbotProb1D 4 (1 / (q : ℝ)) ⟨k + (x + 1), hb⟩)
            else 0 := by
      simp [hk16, add_comm]
    simp only [add_zero]
    rw [hswap]
    exact hsum

/-- Combined strict-window check for `PR_2D` and `H_2D` from a validated `pws` table. -/
def checkTalbotMetrics (pws : List Fiv) (skipIdx : ℕ)
    (prLo prHi : ℤ) (prDen : ℕ) (hLo hHi : ℤ) (hDen : ℕ) : Bool :=
  let s2 := sumSqList pws
  let pr1 := (Fiv.ofNat 1).div s2
  let pr2 := pr1.sq
  let h2 := (sumEntList skipIdx 0 pws).mulNat 2
  decide (0 < s2.lo) &&
    entPosOk skipIdx 0 pws &&
    pr2.inStrictWindow prLo prHi prDen &&
    h2.inStrictWindow hLo hHi hDen

theorem checkTalbotMetrics_sound {q : ℕ} (skipIdx : ℕ) {pws : List Fiv}
    {prLo prHi : ℤ} {prDen : ℕ} {hLo hHi : ℤ} {hDen : ℕ}
    (hprDen : 0 < prDen) (hhDen : 0 < hDen)
    (hvalid : ProbTblValid q pws)
    (hskip : ∀ h : skipIdx < 16, talbotProb1D 4 (1 / (q : ℝ)) ⟨skipIdx, h⟩ = 0)
    (hok : checkTalbotMetrics pws skipIdx prLo prHi prDen hLo hHi hDen = true) :
    ((prLo : ℝ) / (prDen : ℝ) < talbotPR2D 4 (1 / (q : ℝ)) ∧
      talbotPR2D 4 (1 / (q : ℝ)) < (prHi : ℝ) / (prDen : ℝ)) ∧
    ((hLo : ℝ) / (hDen : ℝ) < talbotEntropy2D 4 (1 / (q : ℝ)) ∧
      talbotEntropy2D 4 (1 / (q : ℝ)) < (hHi : ℝ) / (hDen : ℝ)) := by
  simp only [checkTalbotMetrics, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hs2_pos, hent_pos⟩, hpr_ok⟩, hh_ok⟩
  have hlen : pws.length = 16 := hvalid.1
  have hs2 := sumSqList_sound 0 (fun i _ hb => by
    have hb' : i < 16 := by omega
    simpa using hvalid.2 ⟨i, hb'⟩) (by omega)
  have hs2_eq :
      (∑ i ∈ Finset.range pws.length,
        if hb : 0 + i < 16 then talbotProb1D 4 (1 / (q : ℝ)) ⟨0 + i, hb⟩ ^ 2 else 0) =
      ∑ y : Fin (2 ^ 4), talbotProb1D 4 (1 / (q : ℝ)) y ^ 2 := by
    rw [hlen, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun y _ => by simp
  rw [hs2_eq] at hs2
  have hpr1 : ((Fiv.ofNat 1).div (sumSqList pws)).contains
      ((∑ y : Fin (2 ^ 4), talbotProb1D 4 (1 / (q : ℝ)) y ^ 2)⁻¹) := by
    have h := Fiv.div_sound (by simpa using Fiv.ofNat_sound 1) hs2 hs2_pos
    rwa [one_div] at h
  have hpr2 : (((Fiv.ofNat 1).div (sumSqList pws)).sq).contains (talbotPR2D 4 (1 / (q : ℝ))) := by
    rw [talbotPR2D_eq_sq]
    exact Fiv.sq_sound hpr1
  have hh1 := sumEntList_sound hskip pws 0 hent_pos
    (fun i _ hb => by
      have hb' : i < 16 := by omega
      simpa using hvalid.2 ⟨i, hb'⟩) (by omega)
  have hh1_eq :
      (∑ i ∈ Finset.range pws.length,
        if hb : 0 + i < 16 then
          if talbotProb1D 4 (1 / (q : ℝ)) ⟨0 + i, hb⟩ = 0 then 0
          else negMulLogReal (talbotProb1D 4 (1 / (q : ℝ)) ⟨0 + i, hb⟩)
        else 0) =
      talbotEntropy1D 4 (1 / (q : ℝ)) := by
    unfold talbotEntropy1D
    rw [hlen, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun y _ => by simp
  rw [hh1_eq] at hh1
  have hh2 : ((sumEntList skipIdx 0 pws).mulNat 2).contains (talbotEntropy2D 4 (1 / (q : ℝ))) := by
    unfold talbotEntropy2D
    exact Fiv.mulNat_sound hh1 2
  exact ⟨Fiv.inStrictWindow_sound hpr2 hprDen hpr_ok, Fiv.inStrictWindow_sound hh2 hhDen hh_ok⟩

/-! ### Precomputed `2⁻⁸⁰` witness tables for `τ ∈ {1/3, 1/5, 1/7, 1/10}` -/

/-- Precomputed `2⁻⁸⁰` sine witness table for `τ = 1/3` (`sin(π r / 24)`, `0 ≤ r ≤ 12`). -/
def sinTbl3 : List Fiv := [
  ⟨0, 0⟩,
  ⟨157796483910782504336660, 157796483910822504336661⟩,
  ⟨312893026232420587676749, 312893026232460587676750⟩,
  ⟨462635882124885661503633, 462635882124925661503634⟩,
  ⟨604462909807294587353087, 604462909807334587353088⟩,
  ⟨735947409514120491852891, 735947409514160491852892⟩,
  ⟨854839645000989215068541, 854839645001029215068542⟩,
  ⟨959105337155565278654796, 959105337155605278654797⟩,
  ⟨1046960471077172669696698, 1046960471077212669696699⟩,
  ⟨1116901821066367782991457, 1116901821066407782991458⟩,
  ⟨1167732671233429802745291, 1167732671233469802745292⟩,
  ⟨1198583291639026153356525, 1198583291639066153356526⟩,
  ⟨1208925819614629174706176, 1208925819614629174706176⟩
]

/-- Precomputed `2⁻⁸⁰` 1D Talbot probability witnesses for `τ = 1/3`, `N = 16`. -/
def probTbl3 : List Fiv := [
  ⟨358899852698077942093961, 358899852698108130387831⟩,
  ⟨6721749546830771883077, 6721749546838137744092⟩,
  ⟨8298894717502942280088, 8298894717510493327926⟩,
  ⟨12570824279671177050716, 12570824279680736063103⟩,
  ⟨28334198897213183782175, 28334198897222558782177⟩,
  ⟨317716802541301421146908, 317716802541339576776088⟩,
  ⟨48369503076921731008223, 48369503076936318512467⟩,
  ⟨3001010398781333244255, 3001010398785756863984⟩,
  ⟨0, 1⟩,
  ⟨3001010398781084198630, 3001010398786005909610⟩,
  ⟨48369503076919909839295, 48369503076938139681395⟩,
  ⟨317716802541296470761261, 317716802541344527161735⟩,
  ⟨28334198897213183782175, 28334198897222558782177⟩,
  ⟨12570824279672161743645, 12570824279679751370174⟩,
  ⟨8298894717503696632957, 8298894717509738975057⟩,
  ⟨6721749546831144606196, 6721749546837765020974⟩
]

/-- Precomputed `2⁻⁸⁰` sine witness table for `τ = 1/5` (`sin(π r / 40)`, `0 ≤ r ≤ 20`). -/
def sinTbl5 : List Fiv := [
  ⟨0, 0⟩,
  ⟨94851226608987600534379, 94851226609027600534380⟩,
  ⟨189117663864717157410402, 189117663864757157410403⟩,
  ⟨282218127834715779233590, 282218127834755779233591⟩,
  ⟨373578623199562567987662, 373578623199602567987663⟩,
  ⟨462635882124885661503633, 462635882124925661503634⟩,
  ⟨548840836994866697855351, 548840836994906697855352⟩,
  ⟨631662005596675845584140, 631662005596715845584141⟩,
  ⟨710588767885049669736754, 710588767885089669736755⟩,
  ⟨785134514124668576379073, 785134514124708576379074⟩,
  ⟨854839645000989215068541, 854839645001029215068542⟩,
  ⟨919274405202850919436459, 919274405202890919436460⟩,
  ⟨978041533006877155340750, 978041533006917155340751⟩,
  ⟨1030778709528103065440144, 1030778709528143065440145⟩,
  ⟨1077160792536384532896206, 1077160792536424532896207⟩,
  ⟨1116901821066367782991457, 1116901821066407782991458⟩,
  ⟨1149756778461932459611063, 1149756778461972459611064⟩,
  ⟨1175523102985352913252011, 1175523102985392913252012⟩,
  ⟨1194041936677769892698994, 1194041936677809892698995⟩,
  ⟨1205199104771332544139379, 1205199104771372544139380⟩,
  ⟨1208925819614629174706176, 1208925819614629174706176⟩
]

/-- Precomputed `2⁻⁸⁰` 1D Talbot probability witnesses for `τ = 1/5`, `N = 16`. -/
def probTbl5 : List Fiv := [
  ⟨280586053034167963978661, 280586053034196869743410⟩,
  ⟨1651662078651622774294, 1651662078654616327899⟩,
  ⟨3500178559307693659960, 3500178559311901904569⟩,
  ⟨175638890075107206344466, 175638890075146599139048⟩,
  ⟨34171364884704215983110, 34171364884718481830856⟩,
  ⟨30156126336876998783290, 30156126336893750652159⟩,
  ⟨185394480755456724858473, 185394480755495296672678⟩,
  ⟨33657180600052258121656, 33657180600069390792682⟩,
  ⟨0, 1⟩,
  ⟨33657180600053758984153, 33657180600067889930184⟩,
  ⟨185394480755461000097702, 185394480755491021433449⟩,
  ⟨30156126336877643057034, 30156126336893106378415⟩,
  ⟨34171364884704215983110, 34171364884718481830856⟩,
  ⟨175638890075110445327305, 175638890075143360156209⟩,
  ⟨3500178559307155364198, 3500178559312440200331⟩,
  ⟨1651662078651377345059, 1651662078654861757134⟩
]

/-- Precomputed `2⁻⁸⁰` sine witness table for `τ = 1/7` (`sin(π r / 56)`, `0 ≤ r ≤ 28`). -/
def sinTbl7 : List Fiv := [
  ⟨0, 0⟩,
  ⟨67785011382360902509341, 67785011382400902509342⟩,
  ⟨135356746040894014952201, 135356746040934014952202⟩,
  ⟨202502598299209560517327, 202502598299249560517328⟩,
  ⟨269011302464530159418875, 269011302464570159418876⟩,
  ⟨334673597547701084804163, 334673597547741084804164⟩,
  ⟨399282885675681252888768, 399282885675721252888769⟩,
  ⟨462635882124885661503633, 462635882124925661503634⟩,
  ⟨524533254930133892568523, 524533254930173892568524⟩,
  ⟨584780252056758293983376, 584780252056798293983377⟩,
  ⟨643187314162556357265388, 643187314162596357265389⟩,
  ⟨699570671021611488664035, 699570671021651488664036⟩,
  ⟨753752919733412178046853, 753752919733452178046854⟩,
  ⟨805563582898009759879978, 805563582898049759879979⟩,
  ⟨854839645000989215068541, 854839645001029215068542⟩,
  ⟨901426065320587452188221, 901426065320627452188222⟩,
  ⟨945176265743163516637900, 945176265743203516637901⟩,
  ⟨985952591952172784093860, 985952591952212784093861⟩,
  ⟨1023626746539574001966041, 1023626746539614001966042⟩,
  ⟨1058080192676940456516479, 1058080192676980456516480⟩,
  ⟨1089204527076176605981065, 1089204527076216605981066⟩,
  ⟨1116901821066367782991457, 1116901821066407782991458⟩,
  ⟨1141084928713609010852539, 1141084928713649010852540⟩,
  ⟨1161677761014353958862064, 1161677761014393958862065⟩,
  ⟨1178615525299570319090258, 1178615525299610319090259⟩,
  ⟨1191844929096447560797301, 1191844929096487560797302⟩,
  ⟨1201324347806232708325621, 1201324347806272708325622⟩,
  ⟨1207023955670617636285413, 1207023955670657636285414⟩,
  ⟨1208925819614629174706176, 1208925819614629174706176⟩
]

/-- Precomputed `2⁻⁸⁰` 1D Talbot probability witnesses for `τ = 1/7`, `N = 16`. -/
def probTbl7 : List Fiv := [
  ⟨186633147675821812246916, 186633147675853080594038⟩,
  ⟨18066728819863472664502, 18066728819875506481144⟩,
  ⟨170605415235929020169428, 170605415235965854627706⟩,
  ⟨10013868671769047388919, 10013868671778097247001⟩,
  ⟨33760882373445075521700, 33760882373460387888114⟩,
  ⟨119266474280507898233330, 119266474280536253469466⟩,
  ⟨26325343057841612316201, 26325343057852850000990⟩,
  ⟨131329604389809048813535, 131329604389835751927263⟩,
  ⟨3556038280319498654862, 3556038280324204417940⟩,
  ⟨131329604389804982330227, 131329604389839818410572⟩,
  ⟨26325343057841612316201, 26325343057852850000990⟩,
  ⟨119266474280505867635487, 119266474280538284067308⟩,
  ⟨33760882373445075521700, 33760882373460387888114⟩,
  ⟨10013868671769184910174, 10013868671777959725745⟩,
  ⟨170605415235929020169428, 170605415235965854627706⟩,
  ⟨18066728819863527921119, 18066728819875451224526⟩
]

/-- Precomputed `2⁻⁸⁰` sine witness table for `τ = 1/10` (`sin(π r / 80)`, `0 ≤ r ≤ 40`). -/
def sinTbl10 : List Fiv := [
  ⟨0, 0⟩,
  ⟨47462204944431352996778, 47462204944471352996779⟩,
  ⟨94851226608987600534379, 94851226609027600534380⟩,
  ⟨142093994557066805465977, 142093994557106805465978⟩,
  ⟨189117663864717157410402, 189117663864757157410403⟩,
  ⟨235849727442209801031474, 235849727442249801031475⟩,
  ⟨282218127834715779233590, 282218127834755779233591⟩,
  ⟨328151368329678550901895, 328151368329718550901896⟩,
  ⟨373578623199562567987662, 373578623199602567987663⟩,
  ⟨418429846909991584186854, 418429846910031584186855⟩,
  ⟨462635882124885661503633, 462635882124925661503634⟩,
  ⟨506128566342060781803194, 506128566342100781803195⟩,
  ⟨548840836994866697855351, 548840836994906697855352⟩,
  ⟨590706834857803916221236, 590706834857843916221237⟩,
  ⟨631662005596675845584140, 631662005596715845584141⟩,
  ⟨671643199306693136413604, 671643199306733136413605⟩,
  ⟨710588767885049669736754, 710588767885089669736755⟩,
  ⟨748438660087828740547252, 748438660087868740547253⟩,
  ⟨785134514124668576379073, 785134514124708576379074⟩,
  ⟨820619747648412928210701, 820619747648452928210702⟩,
  ⟨854839645000989215068541, 854839645001029215068542⟩,
  ⟨887741441580987401937981, 887741441581027401937982⟩,
  ⟨919274405202850919436459, 919274405202890919436460⟩,
  ⟨949389914322229649882196, 949389914322269649882197⟩,
  ⟨978041533006877155340750, 978041533006917155340751⟩,
  ⟨1005185082537492458122800, 1005185082537532458122801⟩,
  ⟨1030778709528103065440144, 1030778709528143065440145⟩,
  ⟨1054782950460952545059754, 1054782950460992545059755⟩,
  ⟨1077160792536384532896206, 1077160792536424532896207⟩,
  ⟨1097877730743897061890322, 1097877730743937061890323⟩,
  ⟨1116901821066367782991457, 1116901821066407782991458⟩,
  ⟨1134203729735413019271822, 1134203729735453019271823⟩,
  ⟨1149756778461932459611063, 1149756778461972459611064⟩,
  ⟨1163536985572097270408691, 1163536985572137270408692⟩,
  ⟨1175523102985352913252011, 1175523102985392913252012⟩,
  ⟨1185696648977419268413810, 1185696648977459268413811⟩,
  ⟨1194041936677769892698994, 1194041936677809892698995⟩,
  ⟨1200546098257649364163066, 1200546098257689364163067⟩,
  ⟨1205199104771332544139379, 1205199104771372544139380⟩,
  ⟨1207993781620031972916247, 1207993781620071972916248⟩,
  ⟨1208925819614629174706176, 1208925819614629174706176⟩
]

/-- Precomputed `2⁻⁸⁰` 1D Talbot probability witnesses for `τ = 1/10`, `N = 16`. -/
def probTbl10 : List Fiv := [
  ⟨0, 1⟩,
  ⟨36495172184074968130360, 36495172184092034669051⟩,
  ⟨170461046723553215515017, 170461046723585604685661⟩,
  ⟨19103765360626709703186, 19103765360638351475012⟩,
  ⟨13052299943980694840584, 13052299943989511619370⟩,
  ⟨258796248996626346497962, 258796248996664532611775⟩,
  ⟨18433612591211114069296, 18433612591221682825706⟩,
  ⟨11184932312265568590323, 11184932312273896673877⟩,
  ⟨153871663389814239916623, 153871663389835645681371⟩,
  ⟨11184932312265416906714, 11184932312274048357486⟩,
  ⟨18433612591210490104095, 18433612591222306790907⟩,
  ⟨258796248996621901943439, 258796248996668977166298⟩,
  ⟨13052299943980694840584, 13052299943989511619370⟩,
  ⟨19103765360627300615105, 19103765360637760563093⟩,
  ⟨170461046723551509361851, 170461046723587310838827⟩,
  ⟨36495172184074287216853, 36495172184092715582558⟩
]

/-! ### Kernel-checked enclosures at `τ ∈ {1/3, 1/5, 1/7, 1/10}` -/

private theorem talbot_cert_third :
    ((187472515 / 10000000 : ℝ) < talbotPR2D 4 (1 / 3 : ℝ) ∧
      talbotPR2D 4 (1 / 3 : ℝ) < 187472525 / 10000000) ∧
    ((5041651 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 3 : ℝ) ∧
      talbotEntropy2D 4 (1 / 3 : ℝ) < 5041652 / 1000000) := by
  have hsin : SinTblValid 3 sinTbl3 := checkSinTbl_sound (by decide) (by decide +kernel)
  have hprob : ProbTblValid 3 probTbl3 := checkProbTbl_sound (by decide) hsin (by decide +kernel)
  exact checkTalbotMetrics_sound 8 (by decide) (by decide) hprob
    (fun _ => talbotProb1D_16_third_zero8) (by decide +kernel)

private theorem talbot_cert_fifth :
    ((459437555 / 10000000 : ℝ) < talbotPR2D 4 (1 / 5 : ℝ) ∧
      talbotPR2D 4 (1 / 5 : ℝ) < 459437565 / 10000000) ∧
    ((6092864 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 5 : ℝ) ∧
      talbotEntropy2D 4 (1 / 5 : ℝ) < 6092865 / 1000000) := by
  have hsin : SinTblValid 5 sinTbl5 := checkSinTbl_sound (by decide) (by decide +kernel)
  have hprob : ProbTblValid 5 probTbl5 := checkProbTbl_sound (by decide) hsin (by decide +kernel)
  exact checkTalbotMetrics_sound 8 (by decide) (by decide) hprob
    (fun _ => talbotProb1D_16_fifth_zero8) (by decide +kernel)

private theorem talbot_cert_seventh :
    ((828973715 / 10000000 : ℝ) < talbotPR2D 4 (1 / 7 : ℝ) ∧
      talbotPR2D 4 (1 / 7 : ℝ) < 828973725 / 10000000) ∧
    ((6835764 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 7 : ℝ) ∧
      talbotEntropy2D 4 (1 / 7 : ℝ) < 6835765 / 1000000) := by
  have hsin : SinTblValid 7 sinTbl7 := checkSinTbl_sound (by decide) (by decide +kernel)
  have hprob : ProbTblValid 7 probTbl7 := checkProbTbl_sound (by decide) hsin (by decide +kernel)
  exact checkTalbotMetrics_sound 16 (by decide) (by decide) hprob
    (fun h => absurd h (by decide)) (by decide +kernel)

private theorem talbot_cert_tenth :
    ((439696645 / 10000000 : ℝ) < talbotPR2D 4 (1 / 10 : ℝ) ∧
      talbotPR2D 4 (1 / 10 : ℝ) < 439696655 / 10000000) ∧
    ((6143570 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 10 : ℝ) ∧
      talbotEntropy2D 4 (1 / 10 : ℝ) < 6143571 / 1000000) := by
  have hsin : SinTblValid 10 sinTbl10 := checkSinTbl_sound (by decide) (by decide +kernel)
  have hprob : ProbTblValid 10 probTbl10 := checkProbTbl_sound (by decide) hsin (by decide +kernel)
  exact checkTalbotMetrics_sound 0 (by decide) (by decide) hprob
    (fun _ => talbotProb1D_16_tenth_zero0) (by decide +kernel)

/-- Every site at `τ = 1/7`, `N = 16` has strictly positive probability (zero-free). -/
theorem talbotProb1D_16_seventh_pos :
    ∀ y : Fin 16, 0 < talbotProb1D 4 (1 / 7 : ℝ) y := by
  have hsin : SinTblValid 7 sinTbl7 := checkSinTbl_sound (by decide) (by decide +kernel)
  have hprob : ProbTblValid 7 probTbl7 := checkProbTbl_sound (by decide) hsin (by decide +kernel)
  have hpos : entPosOk 16 0 probTbl7 = true := by decide +kernel
  intro y
  have h := entPosOk_sound (q := 7) probTbl7 0 hpos
    (fun i _ hb => by
      have := hprob.2 ⟨i, by omega⟩
      simpa [Nat.cast_ofNat] using this)
    y.1 (by rw [hprob.1]; exact y.isLt) (by omega) (by omega)
  simpa [Nat.cast_ofNat] using h

/-- Bundled non-dyadic Talbot certificate at `N = 16` (`n = 4`): three exact zero sites,
strict positivity at `τ = 1/7`, and kernel-checked `PR₂` / `H₂` enclosures at
`τ ∈ {1/3, 1/5, 1/7, 1/10}`. -/
theorem prop_talbot_certificate :
    talbotProb1D 4 (1 / 3 : ℝ) ⟨8, by decide⟩ = 0 ∧
    talbotProb1D 4 (1 / 5 : ℝ) ⟨8, by decide⟩ = 0 ∧
    talbotProb1D 4 (1 / 10 : ℝ) ⟨0, by decide⟩ = 0 ∧
    (∀ y : Fin 16, 0 < talbotProb1D 4 (1 / 7 : ℝ) y) ∧
    (((187472515 / 10000000 : ℝ) < talbotPR2D 4 (1 / 3 : ℝ) ∧
        talbotPR2D 4 (1 / 3 : ℝ) < 187472525 / 10000000) ∧
      ((5041651 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 3 : ℝ) ∧
        talbotEntropy2D 4 (1 / 3 : ℝ) < 5041652 / 1000000)) ∧
    (((459437555 / 10000000 : ℝ) < talbotPR2D 4 (1 / 5 : ℝ) ∧
        talbotPR2D 4 (1 / 5 : ℝ) < 459437565 / 10000000) ∧
      ((6092864 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 5 : ℝ) ∧
        talbotEntropy2D 4 (1 / 5 : ℝ) < 6092865 / 1000000)) ∧
    (((828973715 / 10000000 : ℝ) < talbotPR2D 4 (1 / 7 : ℝ) ∧
        talbotPR2D 4 (1 / 7 : ℝ) < 828973725 / 10000000) ∧
      ((6835764 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 7 : ℝ) ∧
        talbotEntropy2D 4 (1 / 7 : ℝ) < 6835765 / 1000000)) ∧
    (((439696645 / 10000000 : ℝ) < talbotPR2D 4 (1 / 10 : ℝ) ∧
        talbotPR2D 4 (1 / 10 : ℝ) < 439696655 / 10000000) ∧
      ((6143570 / 1000000 : ℝ) < talbotEntropy2D 4 (1 / 10 : ℝ) ∧
        talbotEntropy2D 4 (1 / 10 : ℝ) < 6143571 / 1000000)) :=
  ⟨talbotProb1D_16_third_zero8,
   talbotProb1D_16_fifth_zero8,
   talbotProb1D_16_tenth_zero0,
   talbotProb1D_16_seventh_pos,
   talbot_cert_third,
   talbot_cert_fifth,
   talbot_cert_seventh,
   talbot_cert_tenth⟩

end

end BotgeLean
