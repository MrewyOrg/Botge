/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.FixedInterval
public import BotgeLean.Spectral

/-!
# Kernel, entropy, quadrant, and rectangle evaluators

Pure structurally-recursive `Fiv` evaluators over `List Fiv` for the Fejér kernel
`q_{num/den}(d)` on `Fin (2^n)`, kernel entropy `H(q_s)`, quadrant acceptance `P(Q)`,
smallest-rectangle acceptance `p_A`, and minimum point mass `min P`, with soundness proofs
against `fejer` and `negMulLogReal`.
-/

namespace BotgeLean

@[expose] public section

/-- Unsigned numerator `|d - num/den| * den` for the Fejér denominator angle. -/
def fejerArgNum (d num den : ℕ) : ℕ :=
  if d == 0 then num else d * den - num

/-- Interval enclosure of `N² * sin²(π (d - num/den) / N)`. -/
def fejerDenIv (N num den d : ℕ) : Fiv :=
  (sinPiIv (fejerArgNum d num den) (N * den)).sq.mulNat (N * N)

theorem fejerDenIv_sound {N num den : ℕ} (hN : 0 < N) (hden : 0 < den)
    (_hnum0 : 0 < num) (hnum1 : num < den) (d : ℕ) :
    (fejerDenIv N num den d).contains
      (((N : ℝ) * Real.sin (Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ)) / (N : ℝ))) ^ 2) := by
  have hNden : 0 < N * den := Nat.mul_pos hN hden
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hsin := sinPiIv_sound (fejerArgNum d num den) hNden
  have hsq : ((sinPiIv (fejerArgNum d num den) (N * den)).sq).contains
      (Real.sin (Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ)) / (N : ℝ)) ^ 2) := by
    by_cases hd : d = 0
    · have harg : fejerArgNum d num den = num := by simp [fejerArgNum, hd]
      rw [harg] at hsin ⊢
      have hsin2 := Fiv.sq_sound hsin
      have heq : Real.sin (Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ)) / (N : ℝ)) ^ 2 =
          Real.sin (Real.pi * ((num : ℝ) / ((N * den : ℕ) : ℝ))) ^ 2 := by
        rw [hd, Nat.cast_zero]
        have hneg : Real.pi * ((0 : ℝ) - (num : ℝ) / (den : ℝ)) / (N : ℝ) =
            -(Real.pi * ((num : ℝ) / ((N * den : ℕ) : ℝ))) := by
          push_cast
          ring
        rw [hneg, Real.sin_neg, neg_sq]
      rwa [heq]
    · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
      have hle : num ≤ d * den := by
        calc
          num ≤ den := hnum1.le
          _ = 1 * den := (Nat.one_mul den).symm
          _ ≤ d * den := Nat.mul_le_mul_right den hd1
      have harg : fejerArgNum d num den = d * den - num := by
        simp [fejerArgNum, hd]
      rw [harg] at hsin ⊢
      have hsin2 := Fiv.sq_sound hsin
      have heq : Real.sin (Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ)) / (N : ℝ)) ^ 2 =
          Real.sin (Real.pi * (((d * den - num : ℕ) : ℝ) / ((N * den : ℕ) : ℝ))) ^ 2 := by
        rw [Nat.cast_sub hle]
        push_cast
        have hsub : Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ)) / (N : ℝ) =
            Real.pi * (((d : ℝ) * (den : ℝ) - (num : ℝ)) / ((N : ℝ) * (den : ℝ))) := by
          field_simp [hdenR.ne', hNpos.ne']
        rw [hsub]
      rwa [heq]
  have hmul := Fiv.mulNat_sound hsq (N * N)
  have heq : ((N * N : ℕ) : ℝ) *
        Real.sin (Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ)) / (N : ℝ)) ^ 2 =
      ((N : ℝ) * Real.sin (Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ)) / (N : ℝ))) ^ 2 := by
    push_cast
    ring
  rwa [← heq]

/-- Enclosure of `fejer N (d - num/den)` given precomputed `numSq ≈ sin²(π num/den)`. -/
def fejerWithNumSqIv (N num den : ℕ) (numSq : Fiv) (d : ℕ) : Fiv :=
  numSq.div (fejerDenIv N num den d)

theorem fejerWithNumSqIv_sound {N num den : ℕ} (hN : 0 < N) (hden : 0 < den)
    (hnum0 : 0 < num) (hnum1 : num < den) {numSq : Fiv}
    (hnumSq : numSq.contains (Real.sin (Real.pi * ((num : ℝ) / (den : ℝ))) ^ 2))
    (d : ℕ) (hd_pos : 0 < (fejerDenIv N num den d).lo) :
    (fejerWithNumSqIv N num den numSq d).contains
      (fejer N ((d : ℝ) - (num : ℝ) / (den : ℝ))) := by
  have hden_iv := fejerDenIv_sound hN hden hnum0 hnum1 d
  have hdiv := Fiv.div_sound hnumSq hden_iv hd_pos
  have hnum_eq : Real.sin (Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ))) ^ 2 =
      Real.sin (Real.pi * ((num : ℝ) / (den : ℝ))) ^ 2 :=
    sin_sq_sub_nat d ((num : ℝ) / (den : ℝ))
  have hfejer : fejer N ((d : ℝ) - (num : ℝ) / (den : ℝ)) =
      Real.sin (Real.pi * ((num : ℝ) / (den : ℝ))) ^ 2 /
        (((N : ℝ) * Real.sin (Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ)) / (N : ℝ))) ^ 2) := by
    unfold fejer
    rw [div_pow, hnum_eq]
  rwa [hfejer]

theorem Fiv.div_pos_imp_den_pos {a b : Fiv} (h : 0 < (a.div b).lo) : 0 < b.lo := by
  by_contra hnb
  have hz : a.div b = Fiv.zero := by
    unfold Fiv.div
    simp [hnb]
  rw [hz, Fiv.zero] at h
  exact lt_irrefl 0 h

/-- Shift numerator `L + 9` for level `L` (`s_L = (L + 9) / 40`). -/
def shiftNum (L : ℕ) : ℕ := L + 9

/-- Shift denominator `40` for all schedule levels. -/
def shiftDen : ℕ := 40

/-- Reversed list of `m` Fejér weights `[w_{m-1}, ..., w_0]`. -/
def fejerWeightsRev (N num den : ℕ) (numSq : Fiv) : ℕ → List Fiv
  | 0 => []
  | m + 1 => fejerWithNumSqIv N num den numSq m :: fejerWeightsRev N num den numSq m

/-- Compute all `2^n` Fejér weights in reverse order `[w_{2^n - 1}, ..., w_0]`. -/
def fejerWeights (n num den : ℕ) : List Fiv :=
  fejerWeightsRev (2 ^ n) num den (sinPiIv num den).sq (2 ^ n)

/-- Structural check that every weight interval in `ws` has strictly positive lower bound. -/
def allPos : List Fiv → Bool
  | [] => true
  | w :: ws => decide (0 < w.lo) && allPos ws

/-- Kernel validity predicate: every weight in `fejerWeights n num den` has `0 < w.lo`. -/
def kernelWeightsValid (n num den : ℕ) : Bool :=
  allPos (fejerWeights n num den)

/-- Exact correspondence between a reversed `List Fiv` of length `m` and real values `f 0..m-1`. -/
def ListContainsRev (f : ℕ → ℝ) : ℕ → List Fiv → Prop
  | 0, [] => True
  | _ + 1, [] => False
  | 0, _ :: _ => False
  | m + 1, w :: ws => w.contains (f m) ∧ 0 < w.lo ∧ ListContainsRev f m ws

theorem fejerWeightsRev_contains {N num den : ℕ} (hN : 0 < N) (hden : 0 < den)
    (hnum0 : 0 < num) (hnum1 : num < den) {numSq : Fiv}
    (hnumSq : numSq.contains (Real.sin (Real.pi * ((num : ℝ) / (den : ℝ))) ^ 2)) :
    ∀ m, allPos (fejerWeightsRev N num den numSq m) = true →
      ListContainsRev (fun d => fejer N ((d : ℝ) - (num : ℝ) / den)) m
        (fejerWeightsRev N num den numSq m)
  | 0, _ => trivial
  | m + 1, hok => by
    simp only [fejerWeightsRev, allPos, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    have hden_pos := Fiv.div_pos_imp_den_pos hok.1
    refine ⟨fejerWithNumSqIv_sound hN hden hnum0 hnum1 hnumSq m hden_pos, hok.1, ?_⟩
    exact fejerWeightsRev_contains hN hden hnum0 hnum1 hnumSq m hok.2

theorem fejerWeights_contains {n num den : ℕ} (hden : 0 < den)
    (hnum0 : 0 < num) (hnum1 : num < den) (hok : kernelWeightsValid n num den = true) :
    ListContainsRev (fun d => fejer (2 ^ n) ((d : ℝ) - (num : ℝ) / den)) (2 ^ n)
      (fejerWeights n num den) :=
  fejerWeightsRev_contains (Nat.two_pow_pos n) hden hnum0 hnum1
    (Fiv.sq_sound (sinPiIv_sound num hden)) (2 ^ n) hok

/-- Check a precomputed witness interval `w` against `numSq / fejerDenIv N num den d` without
calling `Fiv.div`. -/
def fejerWeightCheck (N num den : ℕ) (numSq w : Fiv) (d : ℕ) : Bool :=
  let denIv := fejerDenIv N num den d
  decide (0 < w.lo) && decide (0 < denIv.lo) &&
    decide (w.lo * denIv.hi ≤ numSq.lo * scaleInt) &&
    decide (numSq.hi * scaleInt ≤ w.hi * denIv.lo)

theorem fejerWeightCheck_sound {N num den : ℕ} (hN : 0 < N) (hden : 0 < den)
    (hnum0 : 0 < num) (hnum1 : num < den) {numSq w : Fiv}
    (hnumSq : numSq.contains (Real.sin (Real.pi * ((num : ℝ) / (den : ℝ))) ^ 2))
    (d : ℕ) (hok : fejerWeightCheck N num den numSq w d = true) :
    w.contains (fejer N ((d : ℝ) - (num : ℝ) / (den : ℝ))) ∧ 0 < w.lo := by
  simp only [fejerWeightCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hwpos, hdpos⟩, hlo⟩, hhi⟩
  have hden_iv := fejerDenIv_sound hN hden hnum0 hnum1 d
  have hnum_eq : Real.sin (Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ))) ^ 2 =
      Real.sin (Real.pi * ((num : ℝ) / (den : ℝ))) ^ 2 :=
    sin_sq_sub_nat d ((num : ℝ) / (den : ℝ))
  have hfejer : fejer N ((d : ℝ) - (num : ℝ) / (den : ℝ)) =
      Real.sin (Real.pi * ((num : ℝ) / (den : ℝ))) ^ 2 /
        (((N : ℝ) * Real.sin (Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ)) / (N : ℝ))) ^ 2) := by
    unfold fejer
    rw [div_pow, hnum_eq]
  rw [hfejer]
  set s := Real.sin (Real.pi * ((num : ℝ) / (den : ℝ))) ^ 2
  set D := ((N : ℝ) * Real.sin (Real.pi * ((d : ℝ) - (num : ℝ) / (den : ℝ)) / (N : ℝ))) ^ 2
  rw [Fiv.contains_iff_mul] at hnumSq hden_iv ⊢
  have hwloR : (0 : ℝ) < (w.lo : ℝ) := Int.cast_pos.mpr hwpos
  have hdloR : (0 : ℝ) < (fejerDenIv N num den d).lo := Int.cast_pos.mpr hdpos
  have hDR : 0 < D * scaleR := lt_of_lt_of_le hdloR hden_iv.1
  have hs0 : 0 ≤ s := sq_nonneg _
  have hnumSqHi0 : (0 : ℝ) ≤ numSq.hi := le_trans (mul_nonneg hs0 scaleR_pos.le) hnumSq.2
  have hwhi0 : (0 : ℝ) ≤ w.hi := by
    have hhiR : (numSq.hi : ℝ) * scaleR ≤ (w.hi : ℝ) * (fejerDenIv N num den d).lo := by
      have h' : ((numSq.hi * scaleInt : ℤ) : ℝ) ≤ ((w.hi * (fejerDenIv N num den d).lo : ℤ) : ℝ) :=
        Int.cast_le.mpr hhi
      simpa [scaleInt_cast_real] using h'
    have hprod0 : 0 ≤ (w.hi : ℝ) * (fejerDenIv N num den d).lo :=
      le_trans (mul_nonneg hnumSqHi0 scaleR_pos.le) hhiR
    exact nonneg_of_mul_nonneg_left hprod0 hdloR
  have hquot : (s / D) * scaleR = (s * scaleR * scaleR) / (D * scaleR) := by
    have hDne : D ≠ 0 := fun hD => by rw [hD, zero_mul] at hDR; exact lt_irrefl 0 hDR
    field_simp [scaleR_pos.ne', hDne]
  rw [hquot]
  refine ⟨⟨?_, ?_⟩, hwpos⟩
  · rw [le_div_iff₀ hDR]
    have h1 : (w.lo : ℝ) * (D * scaleR) ≤ (w.lo : ℝ) * (fejerDenIv N num den d).hi :=
      mul_le_mul_of_nonneg_left hden_iv.2 hwloR.le
    have h2 : (w.lo : ℝ) * (fejerDenIv N num den d).hi ≤ (numSq.lo : ℝ) * scaleR := by
      have h' : ((w.lo * (fejerDenIv N num den d).hi : ℤ) : ℝ) ≤ ((numSq.lo * scaleInt : ℤ) : ℝ) :=
        Int.cast_le.mpr hlo
      simpa [scaleInt_cast_real] using h'
    have h3 : (numSq.lo : ℝ) * scaleR ≤ (s * scaleR) * scaleR :=
      mul_le_mul_of_nonneg_right hnumSq.1 scaleR_pos.le
    exact le_trans h1 (le_trans h2 h3)
  · rw [div_le_iff₀ hDR]
    have h1 : (s * scaleR) * scaleR ≤ (numSq.hi : ℝ) * scaleR :=
      mul_le_mul_of_nonneg_right hnumSq.2 scaleR_pos.le
    have h2 : (numSq.hi : ℝ) * scaleR ≤ (w.hi : ℝ) * (fejerDenIv N num den d).lo := by
      have h' : ((numSq.hi * scaleInt : ℤ) : ℝ) ≤ ((w.hi * (fejerDenIv N num den d).lo : ℤ) : ℝ) :=
        Int.cast_le.mpr hhi
      simpa [scaleInt_cast_real] using h'
    have h3 : (w.hi : ℝ) * (fejerDenIv N num den d).lo ≤ (w.hi : ℝ) * (D * scaleR) :=
      mul_le_mul_of_nonneg_left hden_iv.1 hwhi0
    exact le_trans h1 (le_trans h2 h3)

/-- Check a reversed list `[w_{m-1}, ..., w_0]` of Fejér weight witnesses. -/
def fejerWeightsRevCheck (N num den : ℕ) (numSq : Fiv) : ℕ → List Fiv → Bool
  | 0, [] => true
  | _ + 1, [] => false
  | 0, _ :: _ => false
  | m + 1, w :: ws =>
    fejerWeightCheck N num den numSq w m && fejerWeightsRevCheck N num den numSq m ws

theorem fejerWeightsRevCheck_sound {N num den : ℕ} (hN : 0 < N) (hden : 0 < den)
    (hnum0 : 0 < num) (hnum1 : num < den) {numSq : Fiv}
    (hnumSq : numSq.contains (Real.sin (Real.pi * ((num : ℝ) / (den : ℝ))) ^ 2)) :
    ∀ m ws, fejerWeightsRevCheck N num den numSq m ws = true →
      ListContainsRev (fun d => fejer N ((d : ℝ) - (num : ℝ) / den)) m ws
  | 0, [], _ => trivial
  | _ + 1, [], h => by simp [fejerWeightsRevCheck] at h
  | 0, _ :: _, h => by simp [fejerWeightsRevCheck] at h
  | m + 1, w :: ws, hok => by
    simp only [fejerWeightsRevCheck, Bool.and_eq_true] at hok
    have hw := fejerWeightCheck_sound hN hden hnum0 hnum1 hnumSq m hok.1
    exact ⟨hw.1, hw.2, fejerWeightsRevCheck_sound hN hden hnum0 hnum1 hnumSq m ws hok.2⟩

/-- Sum of `negMulLog` over a reversed list of positive weights. -/
def entropyRev : List Fiv → Fiv
  | [] => Fiv.zero
  | w :: ws => (entropyRev ws).add w.negMulLog

/-- Kernel entropy `H(q_s)` from precomputed reversed weight list `ws`. -/
def kernelEntropyWs (ws : List Fiv) : Fiv :=
  entropyRev ws

/-- Kernel entropy `H(q_{num/den})` on `2^n` residues. -/
def kernelEntropyIv (n num den : ℕ) : Fiv :=
  kernelEntropyWs (fejerWeights n num den)

theorem entropyRev_sound {f : ℕ → ℝ} : ∀ {m : ℕ} {ws : List Fiv},
    ListContainsRev f m ws →
    (entropyRev ws).contains (∑ d ∈ Finset.range m, negMulLogReal (f d))
  | 0, [], _ => by
    simp only [entropyRev, Finset.range_zero, Finset.sum_empty]
    exact Fiv.zero_contains
  | _ + 1, [], h => False.elim h
  | 0, _ :: _, h => False.elim h
  | m + 1, w :: ws, ⟨hwc, hwpos, hrest⟩ => by
    rw [entropyRev, Finset.sum_range_succ]
    exact Fiv.add_sound (entropyRev_sound hrest) (Fiv.negMulLog_sound hwc hwpos)

theorem kernelEntropyWs_sound {n num den : ℕ} (hden : 0 < den) (hnum0 : 0 < num) (hnum1 : num < den)
    (hok : kernelWeightsValid n num den = true) :
    (kernelEntropyWs (fejerWeights n num den)).contains
      (∑ d ∈ Finset.range (2 ^ n), negMulLogReal (fejer (2 ^ n) ((d : ℝ) - (num : ℝ) / den))) :=
  entropyRev_sound (fejerWeights_contains hden hnum0 hnum1 hok)

theorem kernelEntropyIv_sound {n num den : ℕ} (hden : 0 < den) (hnum0 : 0 < num) (hnum1 : num < den)
    (hok : kernelWeightsValid n num den = true) :
    (kernelEntropyIv n num den).contains
      (∑ d ∈ Finset.range (2 ^ n), negMulLogReal (fejer (2 ^ n) ((d : ℝ) - (num : ℝ) / den))) :=
  kernelEntropyWs_sound hden hnum0 hnum1 hok

/-- Residue copy count on the smallest retained rectangle `mmin wide × mmin narrow`. -/
def rectCoeff (wide narrow r : ℕ) : ℕ :=
  let h := 2 ^ (narrow - 1)
  let b := 2 ^ (wide - narrow)
  if r == 0 then b * h + 1
  else if r < h then b * (h + 1 - r)
  else if r == h then b + 1
  else if r < 2 * h then b * (r - h) + 1
  else 0

/-- Residue copy count on the lower-half quadrant at narrow width `narrow`. -/
def quadCoeff (narrow r : ℕ) : ℕ :=
  let h := 2 ^ (narrow - 1)
  if r == 0 then h
  else if r < h then h - r
  else if r == h then 0
  else if r < 2 * h then r - h
  else 0

/-- Weighted sum over a reversed list `[w_{m-1}, ..., w_0]` with coefficient `coeff d`. -/
def weightedSumRev (coeff : ℕ → ℕ) : ℕ → List Fiv → Fiv
  | _, [] => Fiv.zero
  | 0, _ :: _ => Fiv.zero
  | m + 1, w :: ws => (weightedSumRev coeff m ws).add (w.mulNat (coeff m))

theorem weightedSumRev_sound {coeff : ℕ → ℕ} {f : ℕ → ℝ} : ∀ {m : ℕ} {ws : List Fiv},
    ListContainsRev f m ws →
    (weightedSumRev coeff m ws).contains (∑ d ∈ Finset.range m, (coeff d : ℝ) * f d)
  | 0, [], _ => by
    simp only [weightedSumRev, Finset.range_zero, Finset.sum_empty]
    exact Fiv.zero_contains
  | _ + 1, [], h => False.elim h
  | 0, _ :: _, h => False.elim h
  | m + 1, w :: ws, ⟨hwc, _, hrest⟩ => by
    rw [weightedSumRev, Finset.sum_range_succ]
    exact Fiv.add_sound (weightedSumRev_sound hrest) (Fiv.mulNat_sound hwc (coeff m))

/-- Enclosure of `(∑ d < 2^narrow, rectCoeff wide narrow d * q(d)) / 2^wide`. -/
def rectAcceptWs (wide narrow : ℕ) (ws : List Fiv) : Fiv :=
  (weightedSumRev (rectCoeff wide narrow) (2 ^ narrow) ws).divNat (2 ^ wide)

theorem rectAcceptWs_sound_of_contains {wide narrow num den : ℕ} {ws : List Fiv}
    (hws : ListContainsRev (fun d => fejer (2 ^ narrow) ((d : ℝ) - (num : ℝ) / den))
      (2 ^ narrow) ws) :
    (rectAcceptWs wide narrow ws).contains
      ((∑ d ∈ Finset.range (2 ^ narrow),
          (rectCoeff wide narrow d : ℝ) * fejer (2 ^ narrow) ((d : ℝ) - (num : ℝ) / den)) /
        ((2 ^ wide : ℕ) : ℝ)) :=
  Fiv.divNat_sound (weightedSumRev_sound hws) (Nat.two_pow_pos wide)

theorem rectAcceptWs_sound {wide narrow num den : ℕ} (hden : 0 < den)
    (hnum0 : 0 < num) (hnum1 : num < den)
    (hok : kernelWeightsValid narrow num den = true) :
    (rectAcceptWs wide narrow (fejerWeights narrow num den)).contains
      ((∑ d ∈ Finset.range (2 ^ narrow),
          (rectCoeff wide narrow d : ℝ) * fejer (2 ^ narrow) ((d : ℝ) - (num : ℝ) / den)) /
        ((2 ^ wide : ℕ) : ℝ)) :=
  rectAcceptWs_sound_of_contains (fejerWeights_contains hden hnum0 hnum1 hok)

/-- Enclosure of `(∑ d < 2^narrow, quadCoeff narrow d * q(d)) / 2^narrow`. -/
def quadAcceptWs (narrow : ℕ) (ws : List Fiv) : Fiv :=
  (weightedSumRev (quadCoeff narrow) (2 ^ narrow) ws).divNat (2 ^ narrow)

theorem quadAcceptWs_sound_of_contains {narrow num den : ℕ} {ws : List Fiv}
    (hws : ListContainsRev (fun d => fejer (2 ^ narrow) ((d : ℝ) - (num : ℝ) / den))
      (2 ^ narrow) ws) :
    (quadAcceptWs narrow ws).contains
      ((∑ d ∈ Finset.range (2 ^ narrow),
          (quadCoeff narrow d : ℝ) * fejer (2 ^ narrow) ((d : ℝ) - (num : ℝ) / den)) /
        ((2 ^ narrow : ℕ) : ℝ)) :=
  Fiv.divNat_sound (weightedSumRev_sound hws) (Nat.two_pow_pos narrow)

theorem quadAcceptWs_sound {narrow num den : ℕ} (hden : 0 < den)
    (hnum0 : 0 < num) (hnum1 : num < den)
    (hok : kernelWeightsValid narrow num den = true) :
    (quadAcceptWs narrow (fejerWeights narrow num den)).contains
      ((∑ d ∈ Finset.range (2 ^ narrow),
          (quadCoeff narrow d : ℝ) * fejer (2 ^ narrow) ((d : ℝ) - (num : ℝ) / den)) /
        ((2 ^ narrow : ℕ) : ℝ)) :=
  quadAcceptWs_sound_of_contains (fejerWeights_contains hden hnum0 hnum1 hok)

/-- Real-valued minimum over `f 0, ..., f (m - 1)` for `m ≥ 1`. -/
noncomputable def minPrefix (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => f 0
  | m + 2 => min (minPrefix f (m + 1)) (f (m + 1))

theorem minPrefix_le (f : ℕ → ℝ) {m : ℕ} (hm : 0 < m) {d : ℕ} (hd : d < m) :
    minPrefix f m ≤ f d := by
  induction m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ m ih =>
    rcases m with _ | m
    · have hd0 : d = 0 := by omega
      subst hd0
      rfl
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hlt | rfl
      · exact le_trans (min_le_left _ _) (ih (Nat.succ_pos m) hlt)
      · exact min_le_right _ _

theorem minPrefix_exists (f : ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    ∃ d < m, minPrefix f m = f d := by
  induction m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ m ih =>
    rcases m with _ | m
    · exact ⟨0, by decide, rfl⟩
    · obtain ⟨d, hd, hdeq⟩ := ih (Nat.succ_pos m)
      rcases le_total (minPrefix f (m + 1)) (f (m + 1)) with hle | hle
      · refine ⟨d, Nat.lt_succ_of_lt hd, ?_⟩
        rw [minPrefix, min_eq_left hle, hdeq]
      · refine ⟨m + 1, Nat.lt_succ_self (m + 1), ?_⟩
        rw [minPrefix, min_eq_right hle]

/-- Minimum interval over a non-empty reversed weight list `[w_{m-1}, ..., w_0]`. -/
def minWeightRev : List Fiv → Fiv
  | [] => Fiv.zero
  | w :: ws =>
    match ws with
    | [] => w
    | _ :: _ =>
      let p := minWeightRev ws
      ⟨min p.lo w.lo, min p.hi w.hi⟩

theorem minWeightRev_sound {f : ℕ → ℝ} : ∀ {m : ℕ} {ws : List Fiv},
    0 < m → ListContainsRev f m ws →
    (minWeightRev ws).contains (minPrefix f m)
  | 0, _, hm0, _ => absurd hm0 (Nat.lt_irrefl 0)
  | _ + 1, [], _, h => False.elim h
  | 1, [w], _, ⟨hwc, _, _⟩ => by
    simpa [minWeightRev, minPrefix] using hwc
  | 1, _ :: _ :: _, _, ⟨_, _, h⟩ => False.elim h
  | m + 2, _ :: _ :: _, _, ⟨hwc, _, hrest⟩ => by
    have hprev := minWeightRev_sound (Nat.succ_pos m) hrest
    rw [minPrefix, minWeightRev]
    rw [Fiv.contains_iff_mul] at hprev hwc ⊢
    push_cast
    rw [min_mul_of_nonneg _ _ scaleR_pos.le]
    exact ⟨min_le_min hprev.1 hwc.1, min_le_min hprev.2 hwc.2⟩

/-- Enclosure of `(min_{d < 2^narrow} q_{num/den}(d)) / 2^wide`. -/
def minPointMassWs (wide : ℕ) (ws : List Fiv) : Fiv :=
  (minWeightRev ws).divNat (2 ^ wide)

theorem minPointMassWs_sound_of_contains {wide narrow num den : ℕ} {ws : List Fiv}
    (hws : ListContainsRev (fun d => fejer (2 ^ narrow) ((d : ℝ) - (num : ℝ) / den))
      (2 ^ narrow) ws) :
    (minPointMassWs wide ws).contains
      (minPrefix (fun d => fejer (2 ^ narrow) ((d : ℝ) - (num : ℝ) / den)) (2 ^ narrow) /
        ((2 ^ wide : ℕ) : ℝ)) :=
  Fiv.divNat_sound (minWeightRev_sound (Nat.two_pow_pos narrow) hws) (Nat.two_pow_pos wide)

theorem minPointMassWs_sound {wide narrow num den : ℕ} (hden : 0 < den)
    (hnum0 : 0 < num) (hnum1 : num < den)
    (hok : kernelWeightsValid narrow num den = true) :
    (minPointMassWs wide (fejerWeights narrow num den)).contains
      (minPrefix (fun d => fejer (2 ^ narrow) ((d : ℝ) - (num : ℝ) / den)) (2 ^ narrow) /
        ((2 ^ wide : ℕ) : ℝ)) :=
  minPointMassWs_sound_of_contains (fejerWeights_contains hden hnum0 hnum1 hok)

end

end BotgeLean
