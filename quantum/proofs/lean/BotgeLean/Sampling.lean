/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertKernel

/-!
# Fejér sampling law (`cor:sampling`) and Born probability bridge

Derives the joint Born distribution `P(b, o) = q_s(d) / N_max` directly from `preparedState`,
proves normalization (`∑ P = 1`), uniform marginals (`ratio = 1`), cyclic shift invariance,
conditional entropy `H(O | B = b)` (independent of `b`, equal to `H(q_s)` or `H(q_s) + Δ`),
mutual information `I(B;O) = n_min - H(q_s)`, and exact equality with `generalRectMass`,
`pairAcceptProb`, and `pairMinProb`.
-/

namespace BotgeLean

@[expose] public section

/-- Wide index chosen from `(b, o)`: `b` when `no ≤ nb`, else `o`. -/
def wideIdx (nb no : ℕ) (b : Fin (2 ^ nb)) (o : Fin (2 ^ no)) : ℕ :=
  if no ≤ nb then b.1 else o.1

/-- Narrow index chosen from `(b, o)`: `o` when `no ≤ nb`, else `b`. -/
def narrowIdx (nb no : ℕ) (b : Fin (2 ^ nb)) (o : Fin (2 ^ no)) : ℕ :=
  if no ≤ nb then o.1 else b.1

theorem wideIdx_lt {nb no : ℕ} (b : Fin (2 ^ nb)) (o : Fin (2 ^ no)) :
    wideIdx nb no b o < 2 ^ max nb no := by
  unfold wideIdx
  split_ifs with h
  · rw [max_eq_left h]; exact b.isLt
  · rw [max_eq_right (le_of_not_ge h)]; exact o.isLt

theorem narrowIdx_lt {nb no : ℕ} (b : Fin (2 ^ nb)) (o : Fin (2 ^ no)) :
    narrowIdx nb no b o < 2 ^ min nb no := by
  unfold narrowIdx
  split_ifs with h
  · rw [min_eq_right h]; exact o.isLt
  · rw [min_eq_left (le_of_not_ge h)]; exact b.isLt

private theorem pow_split_max (nb no : ℕ) :
    2 ^ max nb no = 2 ^ min nb no * 2 ^ (max nb no - min nb no) := by
  rw [← Nat.pow_add]
  congr 1
  omega

theorem wideHigh_lt {nb no : ℕ} (b : Fin (2 ^ nb)) (o : Fin (2 ^ no)) :
    wideIdx nb no b o / 2 ^ (max nb no - min nb no) < 2 ^ min nb no := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact lt_of_lt_of_eq (wideIdx_lt b o) (pow_split_max nb no)

theorem wideLow_lt {nb no : ℕ} (b : Fin (2 ^ nb)) (o : Fin (2 ^ no)) :
    wideIdx nb no b o % 2 ^ (max nb no - min nb no) < 2 ^ (max nb no - min nb no) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Born probability `‖⟨low, high, narrow | Ψ⟩‖²` of outcome `(b, o)` under `preparedState`. -/
noncomputable def bornProb (nb no : ℕ) (s : ℝ) (b : Fin (2 ^ nb)) (o : Fin (2 ^ no)) : ℝ :=
  ‖preparedState (max nb no) (min nb no) s
      ⟨wideIdx nb no b o % 2 ^ (max nb no - min nb no), wideLow_lt b o⟩
      ⟨wideIdx nb no b o / 2 ^ (max nb no - min nb no), wideHigh_lt b o⟩
      ⟨narrowIdx nb no b o, narrowIdx_lt b o⟩‖ ^ 2

/-- `eq:born`: for non-integer shift `s`, `bornProb = q_s(narrow - high) / N_max`. -/
theorem bornProb_eq_fejer {nb no : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k)
    (b : Fin (2 ^ nb)) (o : Fin (2 ^ no)) :
    bornProb nb no s b o =
      fejer (2 ^ min nb no)
          (((narrowIdx nb no b o : ℝ) -
            ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s) /
        ((2 ^ max nb no : ℕ) : ℝ) := by
  unfold bornProb preparedState spectralAmplitude
  rw [norm_mul, norm_mul, mul_pow, mul_pow]
  have h1 : ‖(((2 ^ (max nb no - min nb no) : ℝ)⁻¹.sqrt : ℂ))‖ ^ 2 =
      ((2 ^ (max nb no - min nb no) : ℕ) : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have h2 : ‖((((2 ^ min nb no : ℕ) : ℝ)⁻¹.sqrt : ℂ))‖ ^ 2 = ((2 ^ min nb no : ℕ) : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have h3 : ‖translationMatrix (min nb no) s
      ⟨narrowIdx nb no b o, narrowIdx_lt b o⟩
      ⟨wideIdx nb no b o / 2 ^ (max nb no - min nb no), wideHigh_lt b o⟩‖ ^ 2 =
      fejer (2 ^ min nb no)
        (((narrowIdx nb no b o : ℝ) -
          ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s) := by
    simpa using normSq_translationMatrix_eq_fejer (n := min nb no) hs
      ⟨narrowIdx nb no b o, narrowIdx_lt b o⟩
      ⟨wideIdx nb no b o / 2 ^ (max nb no - min nb no), wideHigh_lt b o⟩
  rw [h1, h2, h3, div_eq_mul_inv, pow_split_max nb no, Nat.cast_mul, mul_inv]
  ring

theorem fejer_mod_diff (N y h : ℕ) (s : ℝ) (_hN : 0 < N) (hy : y < N) (hh : h < N) :
    fejer N (((y : ℝ) - (h : ℝ)) - s) = fejer N ((((y + (N - h)) % N : ℕ) : ℝ) - s) := by
  by_cases hle : h ≤ y
  · have hmod : (y + (N - h)) % N = y - h := by
      rw [show y + (N - h) = (y - h) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : y - h < N)]
    rw [hmod, Nat.cast_sub hle]
  · have hmod : (y + (N - h)) % N = y + N - h := by
      rw [show y + (N - h) = y + N - h by omega, Nat.mod_eq_of_lt (by omega)]
    have hshift := fejer_sub_size N (((y + N - h : ℕ) : ℝ) - s)
    have harg : ((((y + N - h : ℕ) : ℝ) - s) - (N : ℝ)) = ((y : ℝ) - (h : ℝ)) - s := by
      have hle' : h ≤ y + N := by omega
      rw [Nat.cast_sub hle', Nat.cast_add]
      ring
    rw [hmod, ← hshift, harg]

/-- Shift invariance (`cor:sampling`): outcomes with congruent residue difference have equal `P`. -/
theorem bornProb_shift_invariant {nb no : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k)
    (b₁ b₂ : Fin (2 ^ nb)) (o₁ o₂ : Fin (2 ^ no))
    (hdiff :
      (narrowIdx nb no b₁ o₁ +
          (2 ^ min nb no - wideIdx nb no b₁ o₁ / 2 ^ (max nb no - min nb no))) %
          2 ^ min nb no =
        (narrowIdx nb no b₂ o₂ +
          (2 ^ min nb no - wideIdx nb no b₂ o₂ / 2 ^ (max nb no - min nb no))) %
          2 ^ min nb no) :
    bornProb nb no s b₁ o₁ = bornProb nb no s b₂ o₂ := by
  rw [bornProb_eq_fejer hs, bornProb_eq_fejer hs,
    fejer_mod_diff (2 ^ min nb no) _ _ s (Nat.two_pow_pos _) (narrowIdx_lt _ _) (wideHigh_lt _ _),
    fejer_mod_diff (2 ^ min nb no) _ _ s (Nat.two_pow_pos _) (narrowIdx_lt _ _) (wideHigh_lt _ _),
    hdiff]

/-- Equivalence splitting a wide index in `Fin (2 ^ nmin * 2 ^ delta)` into `(high, low)`. -/
noncomputable def splitWideEquiv (nmin delta : ℕ) :
    Fin (2 ^ nmin * 2 ^ delta) ≃ Fin (2 ^ nmin) × Fin (2 ^ delta) where
  toFun w :=
    (⟨w.1 / 2 ^ delta, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos delta)).mpr w.isLt⟩,
     ⟨w.1 % 2 ^ delta, Nat.mod_lt _ (Nat.two_pow_pos delta)⟩)
  invFun p :=
    ⟨p.1.1 * 2 ^ delta + p.2.1, by
      have h1 : (p.1.1 + 1) * 2 ^ delta ≤ 2 ^ nmin * 2 ^ delta :=
        Nat.mul_le_mul_right _ p.1.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega⟩
  left_inv w := Fin.ext (by
    dsimp only
    rw [Nat.div_add_mod'])
  right_inv p := by
    ext <;> dsimp only
    · rw [Nat.mul_comm p.1.1, Nat.mul_add_div (Nat.two_pow_pos delta),
        Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · rw [Nat.mul_comm p.1.1, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

private theorem sum_wide_fejer {nb no : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k)
    (hswap : nb < no) (y : Fin (2 ^ nb)) :
    (∑ o : Fin (2 ^ no),
      fejer (2 ^ min nb no)
        (((narrowIdx nb no y o : ℝ) -
          ((wideIdx nb no y o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s)) =
      ((2 ^ (no - nb) : ℕ) : ℝ) := by
  have hmax : max nb no = no := max_eq_right hswap.le
  have hmin : min nb no = nb := min_eq_left hswap.le
  have heqN : 2 ^ no = 2 ^ nb * 2 ^ (no - nb) := by
    rw [← Nat.pow_add, show nb + (no - nb) = no by omega]
  let e1 : Fin (2 ^ no) ≃ Fin (2 ^ nb * 2 ^ (no - nb)) := Fin.castOrderIso heqN |>.toEquiv
  let e : Fin (2 ^ no) ≃ Fin (2 ^ nb) × Fin (2 ^ (no - nb)) :=
    e1.trans (splitWideEquiv nb (no - nb))
  have hsum : (∑ o : Fin (2 ^ no),
      fejer (2 ^ min nb no)
        (((narrowIdx nb no y o : ℝ) -
          ((wideIdx nb no y o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s)) =
      ∑ p : Fin (2 ^ nb) × Fin (2 ^ (no - nb)),
        fejer (2 ^ nb) (((y.1 : ℝ) - (p.1.1 : ℝ)) - s) := by
    refine Fintype.sum_equiv e _ _ fun o => ?_
    have hnot : ¬ no ≤ nb := not_le.mpr hswap
    have hn : narrowIdx nb no y o = y.1 := by simp [narrowIdx, hnot]
    have hw : wideIdx nb no y o = o.1 := by simp [wideIdx, hnot]
    have hp : (e o).1.1 = o.1 / 2 ^ (no - nb) := rfl
    simp only [hmin, hmax, hn, hw, hp]
  rw [hsum, Fintype.sum_prod_type_right]
  have hinner : ∀ l : Fin (2 ^ (no - nb)),
      ∑ h : Fin (2 ^ nb), fejer (2 ^ nb) (((y.1 : ℝ) - (h.1 : ℝ)) - s) = 1 := by
    intro _
    rw [Fin.sum_univ_eq_sum_range (fun h : ℕ => fejer (2 ^ nb) (((y.1 : ℝ) - (h : ℝ)) - s))]
    exact fejer_sum_sub_left_eq_one (Nat.two_pow_pos nb) y.1 hs
  rw [Finset.sum_congr rfl fun l _ => hinner l]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Base register marginal is uniform `1 / N_b` (`cor:sampling`). -/
theorem marginal_base_uniform {nb no : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) (b : Fin (2 ^ nb)) :
    (∑ o : Fin (2 ^ no), bornProb nb no s b o) = ((2 ^ nb : ℕ) : ℝ)⁻¹ := by
  simp_rw [bornProb_eq_fejer hs, ← Finset.sum_div]
  by_cases h : no ≤ nb
  · have hmax : max nb no = nb := max_eq_left h
    have hmin : min nb no = no := min_eq_right h
    have hsum : (∑ o : Fin (2 ^ no), fejer (2 ^ min nb no)
        (((narrowIdx nb no b o : ℝ) -
          ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s)) = 1 := by
      have hterm : ∀ o : Fin (2 ^ no), fejer (2 ^ min nb no)
          (((narrowIdx nb no b o : ℝ) -
            ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s) =
          fejer (2 ^ no) ((o.1 : ℝ) - ((b.1 / 2 ^ (nb - no) : ℕ) : ℝ) - s) := by
        intro o
        simp only [narrowIdx, wideIdx, h, hmax, hmin, ↓reduceIte]
      simp_rw [hterm, Fin.sum_univ_eq_sum_range
        (fun o : ℕ => fejer (2 ^ no) ((o : ℝ) - ((b.1 / 2 ^ (nb - no) : ℕ) : ℝ) - s))]
      exact fejer_sum_sub_right_eq_one (Nat.two_pow_pos no) _ hs
    rw [hsum, hmax, one_div]
  · have hlt : nb < no := lt_of_not_ge h
    rw [sum_wide_fejer hs hlt b, max_eq_right hlt.le]
    have hpow : ((2 ^ no : ℕ) : ℝ) = ((2 ^ nb : ℕ) : ℝ) * ((2 ^ (no - nb) : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.pow_add, show nb + (no - nb) = no by omega]
    rw [hpow]
    have hb0 : ((2 ^ nb : ℕ) : ℝ) ≠ 0 := by positivity
    have hd0 : ((2 ^ (no - nb) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hb0, hd0]

/-- Second register marginal is uniform `1 / N_o` (`cor:sampling`). -/
theorem marginal_overlay_uniform {nb no : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) (o : Fin (2 ^ no)) :
    (∑ b : Fin (2 ^ nb), bornProb nb no s b o) = ((2 ^ no : ℕ) : ℝ)⁻¹ := by
  simp_rw [bornProb_eq_fejer hs, ← Finset.sum_div]
  by_cases h : no ≤ nb
  · have hmax : max nb no = nb := max_eq_left h
    have hmin : min nb no = no := min_eq_right h
    have heqN : 2 ^ nb = 2 ^ no * 2 ^ (nb - no) := by
      rw [← Nat.pow_add, show no + (nb - no) = nb by omega]
    let e1 : Fin (2 ^ nb) ≃ Fin (2 ^ no * 2 ^ (nb - no)) := Fin.castOrderIso heqN |>.toEquiv
    let e : Fin (2 ^ nb) ≃ Fin (2 ^ no) × Fin (2 ^ (nb - no)) :=
      e1.trans (splitWideEquiv no (nb - no))
    have hsum : (∑ b : Fin (2 ^ nb),
        fejer (2 ^ min nb no)
          (((narrowIdx nb no b o : ℝ) -
            ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s)) =
        ∑ p : Fin (2 ^ no) × Fin (2 ^ (nb - no)),
          fejer (2 ^ no) (((o.1 : ℝ) - (p.1.1 : ℝ)) - s) := by
      refine Fintype.sum_equiv e _ _ fun b => ?_
      have hp : (e b).1.1 = b.1 / 2 ^ (nb - no) := rfl
      simp only [hmin, hmax, narrowIdx, wideIdx, h, ↓reduceIte, hp]
    rw [hsum, Fintype.sum_prod_type_right]
    have hinner : ∀ l : Fin (2 ^ (nb - no)),
        ∑ h : Fin (2 ^ no), fejer (2 ^ no) (((o.1 : ℝ) - (h.1 : ℝ)) - s) = 1 := by
      intro _
      rw [Fin.sum_univ_eq_sum_range (fun h : ℕ => fejer (2 ^ no) (((o.1 : ℝ) - (h : ℝ)) - s))]
      exact fejer_sum_sub_left_eq_one (Nat.two_pow_pos no) o.1 hs
    rw [Finset.sum_congr rfl fun l _ => hinner l]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hmax]
    rw [show ((2 ^ nb : ℕ) : ℝ) = ((2 ^ no : ℕ) : ℝ) * ((2 ^ (nb - no) : ℕ) : ℝ) from by
      exact_mod_cast heqN]
    have h1 : ((2 ^ no : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((2 ^ (nb - no) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  · have hlt : nb < no := lt_of_not_ge h
    have hmax : max nb no = no := max_eq_right hlt.le
    have hmin : min nb no = nb := min_eq_left hlt.le
    have hterm : ∀ b : Fin (2 ^ nb), fejer (2 ^ min nb no)
        (((narrowIdx nb no b o : ℝ) -
          ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s) =
        fejer (2 ^ nb) ((b.1 : ℝ) - ((o.1 / 2 ^ (no - nb) : ℕ) : ℝ) - s) := by
      intro b
      simp only [narrowIdx, wideIdx, h, hmax, hmin, ↓reduceIte]
    simp_rw [hterm, Fin.sum_univ_eq_sum_range
      (fun b : ℕ => fejer (2 ^ nb) ((b : ℝ) - ((o.1 / 2 ^ (no - nb) : ℕ) : ℝ) - s)),
      fejer_sum_sub_right_eq_one (Nat.two_pow_pos nb) _ hs, hmax, one_div]

/-- Both marginals have max/min ratio `1`, and total Born mass sums to `1`. -/
theorem bornProb_sum_eq_one {nb no : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) :
    (∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no), bornProb nb no s b o) = 1 := by
  simp_rw [marginal_base_uniform hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.two_pow_pos nb).ne')

theorem marginal_ratio_one {nb no : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) :
    (∀ b₁ b₂ : Fin (2 ^ nb),
      (∑ o : Fin (2 ^ no), bornProb nb no s b₁ o) /
        (∑ o : Fin (2 ^ no), bornProb nb no s b₂ o) = 1) ∧
    (∀ o₁ o₂ : Fin (2 ^ no),
      (∑ b : Fin (2 ^ nb), bornProb nb no s b o₁) /
        (∑ b : Fin (2 ^ nb), bornProb nb no s b o₂) = 1) := by
  refine ⟨fun b₁ b₂ => ?_, fun o₁ o₂ => ?_⟩
  · rw [marginal_base_uniform hs b₁, marginal_base_uniform hs b₂, div_self]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.two_pow_pos nb).ne')
  · rw [marginal_overlay_uniform hs o₁, marginal_overlay_uniform hs o₂, div_self]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.two_pow_pos no).ne')

/-- Shannon entropy `-∑ p(a) log₂ p(a)` on a finite type. -/
noncomputable def shannonEnt {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, negMulLogReal (p a)

/-- Conditional entropy `H(O | B = b)` for fixed base outcome `b`. -/
noncomputable def condEntGivenB (nb no : ℕ) (s : ℝ) (b : Fin (2 ^ nb)) : ℝ :=
  ∑ o : Fin (2 ^ no), negMulLogReal (bornProb nb no s b o * ((2 ^ nb : ℕ) : ℝ))

/-- Joint mutual information `I(B;O) = H(B) + H(O) - H(B,O) = n_b + n_o - H(P)`. -/
noncomputable def mutualInfo (nb no : ℕ) (s : ℝ) : ℝ :=
  (nb : ℝ) + (no : ℝ) -
    shannonEnt (fun p : Fin (2 ^ nb) × Fin (2 ^ no) => bornProb nb no s p.1 p.2)

private theorem negMulLog_scale_pow {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    negMulLogReal (q / ((2 ^ k : ℕ) : ℝ)) =
      (negMulLogReal q + (k : ℝ) * q) / ((2 ^ k : ℕ) : ℝ) := by
  have hk0 : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  by_cases hq0 : q = 0
  · subst hq0
    simp [negMulLogReal]
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    unfold negMulLogReal
    have hlogq : Real.log (q / ((2 ^ k : ℕ) : ℝ)) = Real.log q - (k : ℝ) * Real.log 2 := by
      rw [Real.log_div hqpos.ne' hk0, show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k by push_cast; rfl,
        Real.log_pow]
    rw [hlogq]
    field_simp [hk0, hlog2]
    ring

private theorem sum_range_fejer_shift_ent (N h : ℕ) (s : ℝ) (hN : 0 < N) (hh : h < N) :
    ∑ d ∈ Finset.range N, negMulLogReal (fejer N (((d : ℝ) - (h : ℝ)) - s)) =
      ∑ r ∈ Finset.range N, negMulLogReal (fejer N ((r : ℝ) - s)) := by
  refine Finset.sum_bij' (fun d _ => (d + (N - h)) % N) (fun r _ => (r + h) % N)
    ?_ ?_ ?_ ?_ ?_
  · intro d _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · intro d hd
    have hdN : d < N := Finset.mem_range.mp hd
    rw [Nat.mod_add_mod, show d + (N - h) + h = d + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hdN]
  · intro r hr
    have hrN : r < N := Finset.mem_range.mp hr
    rw [Nat.mod_add_mod, show r + h + (N - h) = r + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hrN]
  · intro d hd
    have hdN : d < N := Finset.mem_range.mp hd
    rw [fejer_mod_diff N d h s hN hdN hh]

private theorem sum_range_fejer_sub_left_ent (N y : ℕ) (s : ℝ) (hN : 0 < N) (hy : y < N) :
    ∑ h ∈ Finset.range N, negMulLogReal (fejer N (((y : ℝ) - (h : ℝ)) - s)) =
      ∑ r ∈ Finset.range N, negMulLogReal (fejer N ((r : ℝ) - s)) := by
  have hneg : ∀ h : ℕ, fejer N (((y : ℝ) - (h : ℝ)) - s) = fejer N (((h : ℝ) - (y : ℝ)) + s) := by
    intro h
    rw [← fejer_neg]
    congr 1
    ring
  refine Finset.sum_bij' (fun h _ => (y + (N - h)) % N) (fun r _ => (y + (N - r)) % N)
    ?_ ?_ ?_ ?_ ?_
  · intro h _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · intro h hh
    have hhN : h < N := Finset.mem_range.mp hh
    by_cases h1 : y + (N - h) < N
    · rw [Nat.mod_eq_of_lt h1]
      have : y + (N - (y + (N - h))) = h := by omega
      rw [this, Nat.mod_eq_of_lt hhN]
    · have hmod : (y + (N - h)) % N = y - h := by
        rw [show y + (N - h) = (y - h) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : y - h < N)]
      rw [hmod]
      have : y + (N - (y - h)) = h + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hhN]
  · intro r hr
    have hrN : r < N := Finset.mem_range.mp hr
    by_cases h1 : y + (N - r) < N
    · rw [Nat.mod_eq_of_lt h1]
      have : y + (N - (y + (N - r))) = r := by omega
      rw [this, Nat.mod_eq_of_lt hrN]
    · have hmod : (y + (N - r)) % N = y - r := by
        rw [show y + (N - r) = (y - r) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : y - r < N)]
      rw [hmod]
      have : y + (N - (y - r)) = r + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hrN]
  · intro h hh
    have hhN : h < N := Finset.mem_range.mp hh
    rw [fejer_mod_diff N y h s hN hy hhN]

/-- Conditional entropy `H(O | B = b)` is independent of `b` and matches `pairCondEnt`. -/
theorem condEntGivenB_eq {nb no : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) (b : Fin (2 ^ nb)) :
    condEntGivenB nb no s b =
      ((no - min nb no : ℕ) : ℝ) +
        ∑ d ∈ Finset.range (2 ^ min nb no),
          negMulLogReal (fejer (2 ^ min nb no) ((d : ℝ) - s)) := by
  unfold condEntGivenB
  simp_rw [bornProb_eq_fejer hs]
  by_cases h : no ≤ nb
  · have hmax : max nb no = nb := max_eq_left h
    have hmin : min nb no = no := min_eq_right h
    have hno : no - min nb no = 0 := by omega
    rw [hno, Nat.cast_zero, zero_add]
    have hb0 : ((2 ^ nb : ℕ) : ℝ) ≠ 0 := by positivity
    have hterm : ∀ o : Fin (2 ^ no),
        negMulLogReal (fejer (2 ^ min nb no)
            (((narrowIdx nb no b o : ℝ) -
              ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s) /
          ((2 ^ max nb no : ℕ) : ℝ) * ((2 ^ nb : ℕ) : ℝ)) =
          negMulLogReal (fejer (2 ^ no) (((o.1 : ℝ) - ((b.1 / 2 ^ (nb - no) : ℕ) : ℝ)) - s)) := by
      intro o
      simp only [hmax, hmin, narrowIdx, wideIdx, h, ↓reduceIte, div_mul_cancel₀ _ hb0]
    simp_rw [hterm, hmin, Fin.sum_univ_eq_sum_range
      (fun o : ℕ => negMulLogReal (fejer (2 ^ no) ((o : ℝ) - ((b.1 / 2 ^ (nb - no) : ℕ) : ℝ) - s)))]
    exact sum_range_fejer_shift_ent (2 ^ no) (b.1 / 2 ^ (nb - no)) s (Nat.two_pow_pos no)
      ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
        calc
          b.1 < 2 ^ nb := b.isLt
          _ = 2 ^ no * 2 ^ (nb - no) := by rw [← Nat.pow_add, show no + (nb - no) = nb by omega]))
  · have hlt : nb < no := lt_of_not_ge h
    have hmax : max nb no = no := max_eq_right hlt.le
    have hmin : min nb no = nb := min_eq_left hlt.le
    have heqN : 2 ^ no = 2 ^ nb * 2 ^ (no - nb) := by
      rw [← Nat.pow_add, show nb + (no - nb) = no by omega]
    let e1 : Fin (2 ^ no) ≃ Fin (2 ^ nb * 2 ^ (no - nb)) := Fin.castOrderIso heqN |>.toEquiv
    let e : Fin (2 ^ no) ≃ Fin (2 ^ nb) × Fin (2 ^ (no - nb)) :=
    e1.trans (splitWideEquiv nb (no - nb))
    have hsum : (∑ o : Fin (2 ^ no),
        negMulLogReal (fejer (2 ^ min nb no)
            (((narrowIdx nb no b o : ℝ) -
              ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s) /
          ((2 ^ max nb no : ℕ) : ℝ) * ((2 ^ nb : ℕ) : ℝ))) =
        ∑ p : Fin (2 ^ nb) × Fin (2 ^ (no - nb)),
          negMulLogReal (fejer (2 ^ nb) (((b.1 : ℝ) - (p.1.1 : ℝ)) - s) /
            ((2 ^ (no - nb) : ℕ) : ℝ)) := by
      refine Fintype.sum_equiv e _ _ fun o => ?_
      have hn : narrowIdx nb no b o = b.1 := by simp [narrowIdx, h]
      have hw : wideIdx nb no b o = o.1 := by simp [wideIdx, h]
      have hp : (e o).1.1 = o.1 / 2 ^ (no - nb) := rfl
      simp only [hmax, hmin, hn, hw, hp]
      congr 1
      have hnb0 : ((2 ^ nb : ℕ) : ℝ) ≠ 0 := by positivity
      have hd0 : ((2 ^ (no - nb) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show ((2 ^ no : ℕ) : ℝ) = ((2 ^ nb : ℕ) : ℝ) * ((2 ^ (no - nb) : ℕ) : ℝ) from by
        exact_mod_cast heqN]
      field_simp [hnb0, hd0]
    rw [hsum, Fintype.sum_prod_type_right]
    have hscale : ∀ p1 : Fin (2 ^ nb),
        negMulLogReal (fejer (2 ^ nb) (((b.1 : ℝ) - (p1.1 : ℝ)) - s) /
            ((2 ^ (no - nb) : ℕ) : ℝ)) =
          (negMulLogReal (fejer (2 ^ nb) (((b.1 : ℝ) - (p1.1 : ℝ)) - s)) +
            ((no - nb : ℕ) : ℝ) * fejer (2 ^ nb) (((b.1 : ℝ) - (p1.1 : ℝ)) - s)) /
          ((2 ^ (no - nb) : ℕ) : ℝ) := by
      intro p1
      exact negMulLog_scale_pow (cor_sampling _ _) (no - nb)
    simp_rw [hscale, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfsum : ∑ p1 : Fin (2 ^ nb), fejer (2 ^ nb) (((b.1 : ℝ) - (p1.1 : ℝ)) - s) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun h1 : ℕ => fejer (2 ^ nb) (((b.1 : ℝ) - (h1 : ℝ)) - s))]
      exact fejer_sum_sub_left_eq_one (Nat.two_pow_pos nb) b.1 hs
    have hesum : ∑ p1 : Fin (2 ^ nb),
        negMulLogReal (fejer (2 ^ nb) (((b.1 : ℝ) - (p1.1 : ℝ)) - s)) =
        ∑ d ∈ Finset.range (2 ^ nb), negMulLogReal (fejer (2 ^ nb) ((d : ℝ) - s)) := by
      rw [Fin.sum_univ_eq_sum_range (fun h1 : ℕ =>
        negMulLogReal (fejer (2 ^ nb) (((b.1 : ℝ) - (h1 : ℝ)) - s)))]
      exact sum_range_fejer_sub_left_ent (2 ^ nb) b.1 s (Nat.two_pow_pos nb) b.isLt
    simp_rw [hfsum, hesum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hd0 : ((2 ^ (no - nb) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hmin]
    field_simp [hd0]
    ring

/-- Mutual information equals `n_min - H(q_s)` (`eq:information`) when `no ≤ nb` or `nb < no`. -/
theorem mutualInfo_eq {nb no : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) :
    mutualInfo nb no s =
      ((min nb no : ℕ) : ℝ) -
        ∑ d ∈ Finset.range (2 ^ min nb no),
          negMulLogReal (fejer (2 ^ min nb no) ((d : ℝ) - s)) := by
  unfold mutualInfo shannonEnt
  rw [Fintype.sum_prod_type]
  have hterm : ∀ b : Fin (2 ^ nb),
      (∑ o : Fin (2 ^ no), negMulLogReal (bornProb nb no s b o)) =
        (condEntGivenB nb no s b + (nb : ℝ)) / ((2 ^ nb : ℕ) : ℝ) := by
    intro b
    have hb0 : ((2 ^ nb : ℕ) : ℝ) ≠ 0 := by positivity
    have hsplit : ∀ o : Fin (2 ^ no),
        negMulLogReal (bornProb nb no s b o) =
          (negMulLogReal (bornProb nb no s b o * ((2 ^ nb : ℕ) : ℝ)) +
            (nb : ℝ) * (bornProb nb no s b o * ((2 ^ nb : ℕ) : ℝ))) /
          ((2 ^ nb : ℕ) : ℝ) := by
      intro o
      have hnonneg : 0 ≤ bornProb nb no s b o * ((2 ^ nb : ℕ) : ℝ) :=
        mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      have hsc := negMulLog_scale_pow hnonneg nb
      rwa [mul_div_cancel_right₀ _ hb0] at hsc
    simp_rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmarg : ∑ o : Fin (2 ^ no), bornProb nb no s b o = ((2 ^ nb : ℕ) : ℝ)⁻¹ :=
      marginal_base_uniform hs b
    have hones : ∑ o : Fin (2 ^ no), bornProb nb no s b o * ((2 ^ nb : ℕ) : ℝ) = 1 := by
      rw [← Finset.sum_mul, hmarg, inv_mul_cancel₀ hb0]
    rw [hones, mul_one]
    rfl
  simp_rw [hterm, condEntGivenB_eq hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hb0 : ((2 ^ nb : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hb0]
  have hsub : ((no : ℝ) - ((no - min nb no : ℕ) : ℝ)) = ((min nb no : ℕ) : ℝ) := by
    have hle : min nb no ≤ no := min_le_right nb no
    rw [Nat.cast_sub hle]
    ring
  linarith [hsub]

/-- `shiftVal L` is non-integer whenever `1 ≤ L ≤ 6`. -/
theorem shiftVal_nonint {L : ℕ} (hL1 : 1 ≤ L) (hL6 : L ≤ 6) : ∀ k : ℤ, shiftVal L ≠ k := by
  intro k hk
  have hlt0 : (0 : ℝ) < shiftVal L := by unfold shiftVal shiftNum shiftDen; positivity
  have hlt1 : shiftVal L < 1 := by
    unfold shiftVal shiftNum shiftDen
    norm_num
    linarith [show (L : ℝ) ≤ 6 by exact_mod_cast hL6]
  have hk0 : 0 < k := Int.cast_pos.mp (hk.symm ▸ hlt0)
  have hk1 : k < 1 := by
    have : (k : ℝ) < 1 := hk.symm ▸ hlt1
    exact_mod_cast this
  omega

/-- Joint Born probability summed over `b < Mb, o < Mo` equals normalized `generalRectMass`. -/
theorem bornProb_rect_sum {nb no Mb Mo : ℕ} {s : ℝ} (hs : ∀ k : ℤ, s ≠ k)
    (hMb : Mb ≤ 2 ^ nb) (hMo : Mo ≤ 2 ^ no) :
    (∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no),
        if b.1 < Mb ∧ o.1 < Mo then bornProb nb no s b o else 0) =
      generalRectMass (max nb no) (min nb no)
          (if no ≤ nb then Mb else Mo) (if no ≤ nb then Mo else Mb) s /
        ((2 ^ max nb no : ℕ) : ℝ) := by
  let wide := max nb no
  let narrow := min nb no
  let B := 2 ^ (wide - narrow)
  have hge : narrow ≤ wide := min_le_max
  have hsum_wide_group : ∀ (Mw : ℕ) (_ : Mw ≤ 2 ^ wide) (y : ℕ),
      (∑ w : Fin (2 ^ wide),
          (if w.1 < Mw then fejer (2 ^ narrow) (((y : ℝ) - ((w.1 / B : ℕ) : ℝ)) - s) else 0)) =
        ∑ h ∈ Finset.range (2 ^ narrow),
          (generalCopies wide narrow Mw h : ℝ) *
            fejer (2 ^ narrow) (((y : ℝ) - (h : ℝ)) - s) := by
    intro Mw hMw y
    let S : Finset (Fin (2 ^ wide)) := Finset.univ.filter fun w : Fin (2 ^ wide) => w.1 < Mw
    rw [← Finset.sum_filter (p := fun w : Fin (2 ^ wide) => w.1 < Mw)]
    change ∑ w ∈ S, fejer (2 ^ narrow) (((y : ℝ) - ((w.1 / B : ℕ) : ℝ)) - s) = _
    have hfiber :
        ∑ w ∈ S, fejer (2 ^ narrow) (((y : ℝ) - ((w.1 / B : ℕ) : ℝ)) - s) =
          ∑ h ∈ Finset.range (2 ^ narrow),
            ∑ _w ∈ S.filter (fun w => w.1 / B = h),
              fejer (2 ^ narrow) (((y : ℝ) - (h : ℝ)) - s) := by
      have hrhs :
          (∑ h ∈ Finset.range (2 ^ narrow),
            ∑ _w ∈ S.filter (fun w => w.1 / B = h),
              fejer (2 ^ narrow) (((y : ℝ) - (h : ℝ)) - s)) =
          ∑ h ∈ Finset.range (2 ^ narrow),
            ∑ w ∈ S.filter (fun w => w.1 / B = h),
              fejer (2 ^ narrow) (((y : ℝ) - ((w.1 / B : ℕ) : ℝ)) - s) := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun w hw => ?_
        rw [(Finset.mem_filter.mp hw).2]
      rw [hrhs, ← Finset.sum_biUnion]
      · have hunion :
            (Finset.range (2 ^ narrow)).biUnion (fun h => S.filter (fun w => w.1 / B = h)) = S := by
          ext w
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, S, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨_, _, hw, _⟩; exact hw
          · intro hw
            refine ⟨w.1 / B, ?_, hw, rfl⟩
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
            have : 2 ^ wide = 2 ^ narrow * B := by
              rw [← Nat.pow_add, show narrow + (wide - narrow) = wide by omega]
            exact lt_of_lt_of_eq w.isLt this
        rw [hunion]
      · intro h₁ _ h₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        simp only [Finset.mem_filter] at hw₁ hw₂
        exact hne (hw₁.2.symm.trans hw₂.2)
    rw [hfiber]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hcongr : ∑ _w ∈ S.filter (fun w => w.1 / B = h),
        fejer (2 ^ narrow) (((y : ℝ) - (h : ℝ)) - s) =
        ((S.filter (fun w => w.1 / B = h)).card : ℝ) *
          fejer (2 ^ narrow) (((y : ℝ) - (h : ℝ)) - s) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    congr 1
    have hcard : (S.filter (fun w => w.1 / B = h)).card = generalCopies wide narrow Mw h := by
      unfold generalCopies
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw.1, hw.2⟩
      · intro w₁ _ w₂ _ hEq
        exact Fin.ext hEq
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_range] at hb
        refine ⟨⟨b, lt_of_lt_of_le hb.1 hMw⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, B]
        exact hb
    rw [hcard]
  have hdiv : ∀ b o, (if b.1 < Mb ∧ o.1 < Mo then bornProb nb no s b o else 0) =
      (if b.1 < Mb ∧ o.1 < Mo then fejer (2 ^ narrow)
        (((narrowIdx nb no b o : ℝ) - ((wideIdx nb no b o / B : ℕ) : ℝ)) - s) else 0) /
        ((2 ^ wide : ℕ) : ℝ) := by
    intro b o
    split_ifs <;> simp [bornProb_eq_fejer hs, narrow, wide, B]
  simp_rw [hdiv]
  by_cases h : no ≤ nb
  · have hmax : wide = nb := max_eq_left h
    have hmin : narrow = no := min_eq_right h
    simp only [h, ↓reduceIte]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_div]
    congr 1
    have hcastO : ∀ o : Fin (2 ^ no),
        (∑ b : Fin (2 ^ nb), if b.1 < Mb ∧ o.1 < Mo then
          fejer (2 ^ narrow)
            (((narrowIdx nb no b o : ℝ) - ((wideIdx nb no b o / B : ℕ) : ℝ)) - s) else 0) =
        if o.1 < Mo then
          ∑ h1 ∈ Finset.range (2 ^ narrow),
            (generalCopies wide narrow Mb h1 : ℝ) *
              fejer (2 ^ narrow) (((o.1 : ℝ) - (h1 : ℝ)) - s) else 0 := by
      intro o
      by_cases ho : o.1 < Mo
      · simp only [ho, and_true, ↓reduceIte]
        have hstep : (∑ b : Fin (2 ^ nb), if b.1 < Mb then
            fejer (2 ^ narrow)
              (((narrowIdx nb no b o : ℝ) - ((wideIdx nb no b o / B : ℕ) : ℝ)) - s) else 0) =
          ∑ w : Fin (2 ^ wide), if w.1 < Mb then
            fejer (2 ^ narrow) (((o.1 : ℝ) - ((w.1 / B : ℕ) : ℝ)) - s) else 0 := by
          refine Fintype.sum_equiv (Fin.castOrderIso (by rw [hmax])).toEquiv _ _ fun b => ?_
          simp only [narrowIdx, wideIdx, h, ↓reduceIte]
          rfl
        rw [hstep]
        exact hsum_wide_group Mb (by rwa [hmax]) o.1
      · simp [ho]
    simp_rw [hcastO]
    rw [Fin.sum_univ_eq_sum_range (fun o : ℕ =>
      if o < Mo then
        ∑ h1 ∈ Finset.range (2 ^ narrow),
          (generalCopies wide narrow Mb h1 : ℝ) * fejer (2 ^ narrow) (((o : ℝ) - (h1 : ℝ)) - s)
      else 0), ← Finset.sum_filter]
    have hfilt : (Finset.range (2 ^ no)).filter (· < Mo) = Finset.range Mo := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h1 => h1.2, fun h1 => ⟨lt_of_lt_of_le h1 hMo, h1⟩⟩
    rw [hfilt]
    rfl
  · have hlt : nb < no := lt_of_not_ge h
    have hmax : wide = no := max_eq_right hlt.le
    have hmin : narrow = nb := min_eq_left hlt.le
    simp only [h, ↓reduceIte]
    simp_rw [← Finset.sum_div]
    congr 1
    have hcastB : ∀ b : Fin (2 ^ nb),
        (∑ o : Fin (2 ^ no), if b.1 < Mb ∧ o.1 < Mo then
          fejer (2 ^ narrow)
            (((narrowIdx nb no b o : ℝ) - ((wideIdx nb no b o / B : ℕ) : ℝ)) - s) else 0) =
        if b.1 < Mb then
          ∑ h1 ∈ Finset.range (2 ^ narrow),
            (generalCopies wide narrow Mo h1 : ℝ) *
              fejer (2 ^ narrow) (((b.1 : ℝ) - (h1 : ℝ)) - s) else 0 := by
      intro b
      by_cases hb : b.1 < Mb
      · simp only [hb, true_and, ↓reduceIte]
        have hstep : (∑ o : Fin (2 ^ no), if o.1 < Mo then
            fejer (2 ^ narrow)
              (((narrowIdx nb no b o : ℝ) - ((wideIdx nb no b o / B : ℕ) : ℝ)) - s) else 0) =
          ∑ w : Fin (2 ^ wide), if w.1 < Mo then
            fejer (2 ^ narrow) (((b.1 : ℝ) - ((w.1 / B : ℕ) : ℝ)) - s) else 0 := by
          refine Fintype.sum_equiv (Fin.castOrderIso (by rw [hmax])).toEquiv _ _ fun o => ?_
          simp only [narrowIdx, wideIdx, h, ↓reduceIte]
          rfl
        rw [hstep]
        exact hsum_wide_group Mo (by rwa [hmax]) b.1
      · simp [hb]
    simp_rw [hcastB]
    rw [Fin.sum_univ_eq_sum_range (fun b : ℕ =>
      if b < Mb then
        ∑ h1 ∈ Finset.range (2 ^ narrow),
          (generalCopies wide narrow Mo h1 : ℝ) * fejer (2 ^ narrow) (((b : ℝ) - (h1 : ℝ)) - s)
      else 0), ← Finset.sum_filter]
    have hfilt : (Finset.range (2 ^ nb)).filter (· < Mb) = Finset.range Mb := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h1 => h1.2, fun h1 => ⟨lt_of_lt_of_le h1 hMb, h1⟩⟩
    rw [hfilt]
    rfl

/-- Acceptance probability on the smallest retained rectangle equals `pairAcceptProb`. -/
theorem bornProb_mmin_eq_pairAcceptProb {nb no L : ℕ}
    (hnb : 1 ≤ nb) (hno : 1 ≤ no) (hL1 : 1 ≤ L) (hL6 : L ≤ 6) :
    (∑ b : Fin (2 ^ nb), ∑ o : Fin (2 ^ no),
        if b.1 < mmin nb ∧ o.1 < mmin no then bornProb nb no (shiftVal L) b o else 0) =
      pairAcceptProb nb no L := by
  have hmnb : mmin nb ≤ 2 ^ nb := by
    unfold mmin
    have h1 : 1 ≤ 2 ^ (nb - 1) := Nat.two_pow_pos _
    have h2 : 2 ^ nb = 2 * 2 ^ (nb - 1) := by
      rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, show nb - 1 + 1 = nb by omega]
    omega
  have hmno : mmin no ≤ 2 ^ no := by
    unfold mmin
    have h1 : 1 ≤ 2 ^ (no - 1) := Nat.two_pow_pos _
    have h2 : 2 ^ no = 2 * 2 ^ (no - 1) := by
      rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, show no - 1 + 1 = no by omega]
    omega
  rw [bornProb_rect_sum (shiftVal_nonint hL1 hL6) hmnb hmno]
  by_cases h : no ≤ nb
  · simp only [h, ↓reduceIte, max_eq_left h, min_eq_right h, pairAcceptProb]
    rw [generalRectMass_mmin]
  · have hlt : nb ≤ no := le_of_not_ge h
    simp only [h, ↓reduceIte, max_eq_right hlt, min_eq_left hlt, pairAcceptProb]
    rw [generalRectMass_mmin]

/-- Every outcome has Born probability at least `pairMinProb nb no L`. -/
theorem bornProb_min_le {nb no L : ℕ} (hL1 : 1 ≤ L) (hL6 : L ≤ 6)
    (b : Fin (2 ^ nb)) (o : Fin (2 ^ no)) :
    pairMinProb nb no L ≤ bornProb nb no (shiftVal L) b o := by
  rw [bornProb_eq_fejer (shiftVal_nonint hL1 hL6),
    fejer_mod_diff (2 ^ min nb no) _ _ (shiftVal L) (Nat.two_pow_pos _)
      (narrowIdx_lt b o) (wideHigh_lt b o)]
  unfold pairMinProb kernelMinWeight
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact minPrefix_le _ (Nat.two_pow_pos _) (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- `pairMinProb nb no L` is attained by an outcome `(b, o)`. -/
theorem bornProb_min_exists {nb no L : ℕ} (hL1 : 1 ≤ L) (hL6 : L ≤ 6) :
    ∃ (b : Fin (2 ^ nb)) (o : Fin (2 ^ no)),
      bornProb nb no (shiftVal L) b o = pairMinProb nb no L := by
  obtain ⟨d, hd, hdeq⟩ := minPrefix_exists
    (fun r => fejer (2 ^ min nb no) ((r : ℝ) - shiftVal L)) (Nat.two_pow_pos (min nb no))
  by_cases h : no ≤ nb
  · have hdno : d < 2 ^ no := by rwa [min_eq_right h] at hd
    refine ⟨⟨0, Nat.two_pow_pos nb⟩, ⟨d, hdno⟩, ?_⟩
    rw [bornProb_eq_fejer (shiftVal_nonint hL1 hL6)]
    simp only [narrowIdx, wideIdx, h, ↓reduceIte, Nat.zero_div, Nat.cast_zero, sub_zero,
      pairMinProb, kernelMinWeight, ← hdeq]
  · have hdnb : d < 2 ^ nb := by rwa [min_eq_left (le_of_not_ge h)] at hd
    refine ⟨⟨d, hdnb⟩, ⟨0, Nat.two_pow_pos no⟩, ?_⟩
    rw [bornProb_eq_fejer (shiftVal_nonint hL1 hL6)]
    simp only [narrowIdx, wideIdx, h, ↓reduceIte, Nat.zero_div, Nat.cast_zero, sub_zero,
      pairMinProb, kernelMinWeight, ← hdeq]

end

end BotgeLean

