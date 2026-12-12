/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3CertData
public import BotgeAnalysisLean.SU3Gauge
public import BotgeAnalysisLean.SU3MigdalTorus

/-!
# Kernel-Checked 2D SU(3) Numerical Certificates (`prop:su3-certificate`)

Certifies concrete `10⁻⁶` rational enclosures across all 9 admissible `SU(3)` couplings
`β ∈ {1/2, 1, 2, 3, 4, 6, 9, 12, 18}` for `z₁(β)`, fundamental `(u_{1,0}(β), σ_{1,0}(β))`,
adjoint `(u_{1,1}(β), σ_{1,1}(β))`, and genus-1 `4 × 4` torus ratio `su3TorusRatio 16 β` via
`decide +kernel` against precomputed `2⁻⁸⁰` witness enclosures (`SU3CertData.lean`), avoiding
call-by-name thunk duplication while verifying every Bessel order, cofactor Bars–Creutz sum,
tail envelope, and spectral remainder (`su3Torus_tail_bound`) strictly from first principles.
-/

namespace BotgeAnalysisLean

@[expose] public section

/-! ### Interval Helpers and Fixed-Point Bessel Evaluator -/

/-- Clamp a fixed-point interval below at `0`. -/
def Fiv.clampNonneg (a : Fiv) : Fiv :=
  ⟨max 0 a.lo, max 0 a.hi⟩

theorem Fiv.clampNonneg_sound {a : Fiv} {x : ℝ} (ha : a.contains x) (hx : 0 ≤ x) :
    a.clampNonneg.contains x := by
  unfold Fiv.clampNonneg Fiv.contains
  simp only [Int.cast_max, Int.cast_zero]
  constructor
  · rw [div_le_iff₀ scaleR_pos]
    exact max_le (mul_nonneg hx scaleR_pos.le) ((div_le_iff₀ scaleR_pos).mp ha.1)
  · rw [le_div_iff₀ scaleR_pos]
    exact le_max_of_le_right ((le_div_iff₀ scaleR_pos).mp ha.2)

/-- Raise a fixed-point interval to the 8th power via three squarings. -/
def Fiv.pow8 (a : Fiv) : Fiv := a.sq.sq.sq

theorem Fiv.pow8_sound {a : Fiv} {x : ℝ} (ha : a.contains x) : a.pow8.contains (x ^ 8) := by
  have h := Fiv.sq_sound (Fiv.sq_sound (Fiv.sq_sound ha))
  have h8 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  rwa [h8] at h

theorem Fiv.zero_hi_contains {a : Fiv} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ (a.hi : ℝ) / scaleR) : (⟨0, a.hi⟩ : Fiv).contains x := by
  refine ⟨?_, hx⟩
  rw [Int.cast_zero, zero_div]
  exact hx0

/-- Witness enclosure check: `w.lo ≤ iv.lo` and `iv.hi ≤ w.hi`. -/
def Fiv.encloses (w iv : Fiv) : Bool :=
  decide (w.lo ≤ iv.lo) && decide (iv.hi ≤ w.hi)

theorem Fiv.encloses_sound {w iv : Fiv} {x : ℝ} (hiv : iv.contains x)
    (hok : w.encloses iv = true) : w.contains x := by
  simp only [Fiv.encloses, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hlo : (w.lo : ℝ) / scaleR ≤ (iv.lo : ℝ) / scaleR :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hok.1) scaleR_pos.le
  have hhi : (iv.hi : ℝ) / scaleR ≤ (w.hi : ℝ) / scaleR :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hok.2) scaleR_pos.le
  exact ⟨hlo.trans hiv.1, hiv.2.trans hhi⟩

/-- Enclose the leading `k = 0` Bessel term `(x / 2)^m / m!`. -/
def besselTerm0Iv : ℕ → Fiv → Fiv
  | 0, _ => Fiv.ofNat 1
  | m + 1, x => ((besselTerm0Iv m x).mul (x.divNat 2)).divNat (m + 1)

theorem besselTerm0Iv_sound (m : ℕ) {x : Fiv} {xr : ℝ} (hx : x.contains xr) :
    (besselTerm0Iv m x).contains ((xr / 2) ^ m / (m.factorial : ℝ)) := by
  induction m with
  | zero => simpa [besselTerm0Iv] using Fiv.ofNat_sound 1
  | succ m ih =>
    have hhalf : (x.divNat 2).contains (xr / 2) := Fiv.divNat_sound hx (by decide : 0 < 2)
    have hmul := Fiv.mul_sound ih hhalf
    have hdiv := Fiv.divNat_sound hmul (Nat.succ_pos m)
    have heq : ((xr / 2) ^ m / (m.factorial : ℝ)) * (xr / 2) / ((m + 1 : ℕ) : ℝ) =
        (xr / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfac_ne, hm1_ne]
    rw [heq] at hdiv
    exact hdiv

/-- Accumulate `remain` series terms starting at index `k`, adding geometric tail `[0, 2 cur]`. -/
def besselSumAux (m : ℕ) (x2sq : Fiv) : ℕ → ℕ → Fiv → Fiv → Fiv
  | 0, _, cur, acc => acc.add ⟨0, 2 * cur.hi⟩
  | remain + 1, k, cur, acc =>
    let next := (cur.mul x2sq).divNat ((k + 1) * (k + m + 1))
    besselSumAux m x2sq remain (k + 1) next (acc.add cur)

private theorem besselSumAux_sound (m : ℕ) {x2sq : Fiv} {xr : ℝ}
    (hx2 : x2sq.contains ((xr / 2) ^ 2)) (remain k : ℕ) {cur acc : Fiv} {A s : ℝ}
    (hcur : cur.contains (besselTerm m xr k)) (hacc : acc.contains A)
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2 * besselTerm m xr (k + remain)) :
    (besselSumAux m x2sq remain k cur acc).contains
      (A + (∑ j ∈ Finset.range remain, besselTerm m xr (k + j)) + s) := by
  induction remain generalizing k cur acc A with
  | zero =>
    simp only [besselSumAux, Finset.range_zero, Finset.sum_empty, add_zero] at hs2 ⊢
    have hrem : (⟨0, 2 * cur.hi⟩ : Fiv).contains s := by
      refine ⟨le_trans (by simp) hs0, ?_⟩
      have hhi : besselTerm m xr k ≤ (cur.hi : ℝ) / scaleR := hcur.2
      calc
        s ≤ 2 * besselTerm m xr k := hs2
        _ ≤ 2 * ((cur.hi : ℝ) / scaleR) := by linarith
        _ = ((2 * cur.hi : ℤ) : ℝ) / scaleR := by push_cast; ring
    exact Fiv.add_sound hacc hrem
  | succ remain ih =>
    simp only [besselSumAux]
    have hstep_eq : besselTerm m xr k * (xr / 2) ^ 2 / (((k + 1) * (k + m + 1) : ℕ) : ℝ) =
        besselTerm m xr (k + 1) := by
      unfold besselTerm
      have hpow : (xr / 2) ^ (2 * (k + 1) + m) = (xr / 2) ^ (2 * k + m) * (xr / 2) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, Nat.factorial_succ k, show k + 1 + m = (k + m) + 1 by omega,
        Nat.factorial_succ (k + m)]
      push_cast
      have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h2 : ((k + m).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m))
      have h3 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h4 : (k : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]
    have hnext : ((cur.mul x2sq).divNat ((k + 1) * (k + m + 1))).contains
        (besselTerm m xr (k + 1)) := by
      rw [← hstep_eq]
      exact Fiv.divNat_sound (Fiv.mul_sound hcur hx2) (Nat.mul_pos (Nat.succ_pos k) (by omega))
    have hacc' := Fiv.add_sound hacc hcur
    have hs2' : s ≤ 2 * besselTerm m xr (k + 1 + remain) := by
      simpa [show k + 1 + remain = k + (remain + 1) by omega] using hs2
    have hih := ih (k + 1) hnext hacc' hs2'
    have hsum :
        A + (∑ j ∈ Finset.range (remain + 1), besselTerm m xr (k + j)) + s =
          (A + besselTerm m xr k) +
            (∑ j ∈ Finset.range remain, besselTerm m xr (k + 1 + j)) + s := by
      rw [Finset.sum_range_succ', Nat.add_zero]
      have hsub :
          (∑ j ∈ Finset.range remain, besselTerm m xr (k + (j + 1))) =
            ∑ j ∈ Finset.range remain, besselTerm m xr (k + 1 + j) :=
        Finset.sum_congr rfl fun j _ => by rw [show k + (j + 1) = k + 1 + j by omega]
      rw [hsub]
      ring
    rwa [hsum]

/-- Certified `Fiv` enclosure of `I_m(x)` truncated at order `K`. -/
def besselIIv (m K : ℕ) (x : Fiv) : Fiv :=
  let x2sq := (x.divNat 2).sq
  besselSumAux m x2sq K 0 (besselTerm0Iv m x) Fiv.zero

theorem besselIIv_sound (m K : ℕ) {x : Fiv} {xr : ℝ} (hx : x.contains xr) (hxr : 0 ≤ xr)
    (hK : (xr / 2) ^ 2 ≤ ((K + 1) * (K + m + 1) : ℝ) / 2) :
    (besselIIv m K x).contains (besselI (m : ℤ) xr) := by
  obtain ⟨hs0, hs2⟩ := besselI_trunc_bounds m K hxr hK
  have hx2 : ((x.divNat 2).sq).contains ((xr / 2) ^ 2) :=
    Fiv.sq_sound (Fiv.divNat_sound hx (by decide : 0 < 2))
  have hcur : (besselTerm0Iv m x).contains (besselTerm m xr 0) := by
    simpa [besselTerm] using besselTerm0Iv_sound m hx
  have haux := besselSumAux_sound m hx2 K 0 hcur Fiv.zero_contains hs0
    (by simpa [Nat.zero_add] using hs2)
  have heq : 0 + (∑ j ∈ Finset.range K, besselTerm m xr (0 + j)) +
      (besselI (m : ℤ) xr - ∑ j ∈ Finset.range K, besselTerm m xr j) =
      besselI (m : ℤ) xr := by
    simp only [zero_add, add_sub_cancel]
  simpa [besselIIv, heq] using haux

/-! ### Exponential Order Decay and Asymmetric 3-Factor Bars–Creutz Bound -/

/-- Upper envelope `((x/2)^M / M!) * exp((x/2)^2 / (M + 1))` for orders `n ≥ M`. -/
noncomputable def besselTailEnv (M : ℕ) (x : ℝ) : ℝ :=
  (x / 2) ^ M / (M.factorial : ℝ) * Real.exp ((x / 2) ^ 2 / ((M : ℝ) + 1))

private theorem besselTailEnv_nonneg (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ besselTailEnv M x := by
  unfold besselTailEnv
  positivity

private theorem pow_div_factorial_decay {x : ℝ} (hx : 0 ≤ x) (M : ℕ) (hxM : x ≤ (M : ℝ) + 1) :
    ∀ j : ℕ, (x / 2) ^ (M + j) / ((M + j).factorial : ℝ) ≤
      (1 / 2 : ℝ) ^ j * ((x / 2) ^ M / (M.factorial : ℝ)) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hratio : (x / 2) / (((M + j : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have hm1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hmj : (M : ℝ) + 1 ≤ ((M + j : ℕ) : ℝ) + 1 := by push_cast; linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrec : (x / 2) ^ (M + (j + 1)) / ((M + (j + 1)).factorial : ℝ) =
        ((x / 2) / (((M + j : ℕ) : ℝ) + 1)) *
          ((x / 2) ^ (M + j) / ((M + j).factorial : ℝ)) := by
      rw [show M + (j + 1) = (M + j) + 1 by omega, pow_succ, Nat.factorial_succ]
      push_cast
      have hfac : ((M + j).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M + j))
      have hm1 : ((M + j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfac, hm1]
    rw [hrec]
    calc
      ((x / 2) / (((M + j : ℕ) : ℝ) + 1)) * ((x / 2) ^ (M + j) / ((M + j).factorial : ℝ))
          ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * ((x / 2) ^ M / (M.factorial : ℝ))) :=
            mul_le_mul hratio ih (by positivity) (by norm_num)
      _ = (1 / 2 : ℝ) ^ (j + 1) * ((x / 2) ^ M / (M.factorial : ℝ)) := by
            rw [pow_succ']; ring

theorem besselI_ge_tail_bound {M n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hxM : x ≤ (M : ℝ) + 1)
    (hMn : M ≤ n) :
    besselI (n : ℤ) x ≤ (1 / 2 : ℝ) ^ (n - M) * besselTailEnv M x := by
  have h1 := besselI_le_exp_bound n hx
  have hexp : Real.exp ((x / 2) ^ 2 / ((n : ℝ) + 1)) ≤
      Real.exp ((x / 2) ^ 2 / ((M : ℝ) + 1)) := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
    exact_mod_cast Nat.succ_le_succ hMn
  have hpow : (x / 2) ^ n / (n.factorial : ℝ) ≤
      (1 / 2 : ℝ) ^ (n - M) * ((x / 2) ^ M / (M.factorial : ℝ)) := by
    have hsplit : n = M + (n - M) := by omega
    conv_lhs => rw [hsplit]
    exact pow_div_factorial_decay hx M hxM (n - M)
  calc
    besselI (n : ℤ) x
        ≤ (x / 2) ^ n / (n.factorial : ℝ) * Real.exp ((x / 2) ^ 2 / ((n : ℝ) + 1)) := h1
    _ ≤ ((1 / 2 : ℝ) ^ (n - M) * ((x / 2) ^ M / (M.factorial : ℝ))) *
          Real.exp ((x / 2) ^ 2 / ((M : ℝ) + 1)) :=
          mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = (1 / 2 : ℝ) ^ (n - M) * besselTailEnv M x := by unfold besselTailEnv; ring

private theorem besselI_int_ge_tail_bound {M j : ℕ} (n : ℤ) {x : ℝ} (hx : 0 ≤ x)
    (hxM : x ≤ (M : ℝ) + 1) (hn : M + j ≤ n.natAbs) :
    0 ≤ besselI n x ∧ besselI n x ≤ (1 / 2 : ℝ) ^ j * besselTailEnv M x := by
  have hnn : 0 ≤ besselI n x := besselI_nonneg n hx
  refine ⟨hnn, ?_⟩
  have hnat : besselI n x = besselI (n.natAbs : ℤ) x := by
    rcases Int.natAbs_eq n with hm | hm
    · conv_lhs => rw [hm]
    · conv_lhs => rw [hm, besselI_neg]
  rw [hnat]
  have hpow : (1 / 2 : ℝ) ^ (n.natAbs - M) ≤ (1 / 2 : ℝ) ^ j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    besselI (n.natAbs : ℤ) x
        ≤ (1 / 2 : ℝ) ^ (n.natAbs - M) * besselTailEnv M x :=
          besselI_ge_tail_bound hx hxM (by omega)
    _ ≤ (1 / 2 : ℝ) ^ j * besselTailEnv M x :=
          mul_le_mul_of_nonneg_right hpow (besselTailEnv_nonneg M hx)

private theorem s3Perm_irrepShift_bounds (p q : ℕ) (i : Fin 6) :
    0 ≤ (s3Perm i (irrepShift p q)).1 ∧ (s3Perm i (irrepShift p q)).1 ≤ (p + q + 2 : ℤ) ∧
    0 ≤ (s3Perm i (irrepShift p q)).2.1 ∧ (s3Perm i (irrepShift p q)).2.1 ≤ (p + q + 2 : ℤ) ∧
    0 ≤ (s3Perm i (irrepShift p q)).2.2 ∧ (s3Perm i (irrepShift p q)).2.2 ≤ (p + q + 2 : ℤ) := by
  fin_cases i <;> simp [s3Perm, irrepShift] <;> omega

private theorem abs_barsCreutzDet_tail_term (p q M j : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hxM : x ≤ (M : ℝ) + 1) (sgn : Bool) :
    let k : ℤ := if sgn then ((M + 2 + j : ℕ) : ℤ) else -((M + p + q + 2 + j : ℕ) : ℤ)
    |barsCreutzDet p q x k| ≤ 6 * ((1 / 8 : ℝ) ^ j * besselTailEnv M x ^ 3) := by
  intro k
  have hterm : ∀ i : Fin 6,
      |(s3Sign i : ℝ) *
        (besselI ((s3Perm i (irrepShift p q)).1 - 2 + k) x *
          besselI ((s3Perm i (irrepShift p q)).2.1 - 1 + k) x *
          besselI ((s3Perm i (irrepShift p q)).2.2 + k) x)| ≤
        (1 / 8 : ℝ) ^ j * besselTailEnv M x ^ 3 := by
    intro i
    have hsgn_abs : |(s3Sign i : ℝ)| = 1 := by
      have h1 : s3Sign i = 1 ∨ s3Sign i = -1 := by fin_cases i <;> simp [s3Sign]
      rcases h1 with h | h <;> simp [h]
    rw [abs_mul, hsgn_abs, one_mul]
    rcases s3Perm_irrepShift_bounds p q i with ⟨ha0, haM, hb0, hbM, hc0, hcM⟩
    have hidx : ∀ a : ℤ, 0 ≤ a → a ≤ (p + q + 2 : ℤ) → ∀ c : ℤ, 0 ≤ c → c ≤ 2 →
        M + j ≤ (a - c + k).natAbs := by
      intro a ha0' haM' c hc0' hc2'
      dsimp only [k]
      cases sgn <;> simp <;> omega
    obtain ⟨h10, h1⟩ := besselI_int_ge_tail_bound ((s3Perm i (irrepShift p q)).1 - 2 + k) hx hxM
      (hidx _ ha0 haM 2 (by omega) (by omega))
    obtain ⟨h20, h2⟩ := besselI_int_ge_tail_bound ((s3Perm i (irrepShift p q)).2.1 - 1 + k) hx hxM
      (hidx _ hb0 hbM 1 (by omega) (by omega))
    obtain ⟨h30, h3⟩ := besselI_int_ge_tail_bound ((s3Perm i (irrepShift p q)).2.2 + k) hx hxM
      (by simpa using hidx _ hc0 hcM 0 (by omega) (by omega))
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg h10 h20) h30)]
    have hbd_nn : 0 ≤ (1 / 2 : ℝ) ^ j * besselTailEnv M x :=
      mul_nonneg (by positivity) (besselTailEnv_nonneg M hx)
    have hmul12 := mul_le_mul h1 h2 h20 hbd_nn
    have hmul123 := mul_le_mul hmul12 h3 h30 (mul_nonneg hbd_nn hbd_nn)
    refine hmul123.trans_eq ?_
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) by norm_num, mul_pow, mul_pow]
    ring
  unfold barsCreutzDet
  calc
    |∑ i : Fin 6, (s3Sign i : ℝ) *
        (besselI ((s3Perm i (irrepShift p q)).1 - 2 + k) x *
          besselI ((s3Perm i (irrepShift p q)).2.1 - 1 + k) x *
          besselI ((s3Perm i (irrepShift p q)).2.2 + k) x)|
        ≤ ∑ i : Fin 6, |(s3Sign i : ℝ) *
            (besselI ((s3Perm i (irrepShift p q)).1 - 2 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.1 - 1 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.2 + k) x)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 6, (1 / 8 : ℝ) ^ j * besselTailEnv M x ^ 3 :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = 6 * ((1 / 8 : ℝ) ^ j * besselTailEnv M x ^ 3) := by simp

private def asymComplEquiv (p q M : ℕ) :
    ℕ ⊕ ℕ ≃ {k : ℤ // k ∉ Finset.Icc (-((M + p + q + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)} where
  toFun
    | Sum.inl j => ⟨((M + 2 + j : ℕ) : ℤ), by simp; omega⟩
    | Sum.inr j => ⟨-((M + p + q + 2 + j : ℕ) : ℤ), by simp; omega⟩
  invFun k :=
    if (0 : ℤ) ≤ k.1 then Sum.inl ((k.1 - ((M + 2 : ℕ) : ℤ)).toNat)
    else Sum.inr (((-k.1) - ((M + p + q + 2 : ℕ) : ℤ)).toNat)
  left_inv s := by
    cases s with
    | inl j =>
      have h0 : (0 : ℤ) ≤ ((M + 2 + j : ℕ) : ℤ) := by omega
      simp only [h0, ↓reduceIte, Sum.inl.injEq]
      omega
    | inr j =>
      have h0 : ¬((0 : ℤ) ≤ -((M + p + q + 2 + j : ℕ) : ℤ)) := by omega
      simp only [h0, ↓reduceIte, Sum.inr.injEq]
      omega
  right_inv k := by
    rcases k with ⟨k, hk⟩
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    by_cases hk0 : (0 : ℤ) ≤ k
    · have hkgt : ((M + 1 : ℕ) : ℤ) < k := by
        rcases hk with h | h
        · omega
        · exact h
      simp only [hk0, ↓reduceIte, Subtype.mk.injEq]
      omega
    · have hklt : k < -((M + p + q + 1 : ℕ) : ℤ) := by
        rcases hk with h | h
        · exact h
        · omega
      simp only [hk0, ↓reduceIte, Subtype.mk.injEq]
      omega

theorem su3CharCoeff_asym_trunc_bound (p q M : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hxM : β / 3 ≤ (M : ℝ) + 1) :
    |su3CharCoeff p q β -
        ∑ k ∈ Finset.Icc (-((M + p + q + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
          barsCreutzDet p q (β / 3) k| ≤
      (96 / 7 : ℝ) * besselTailEnv M (β / 3) ^ 3 := by
  set x := β / 3
  have hx : 0 ≤ x := div_nonneg hβ (by norm_num)
  have hs := summable_barsCreutzDet p q x
  let box := Finset.Icc (-((M + p + q + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)
  have hsplit : ∑ k ∈ box, barsCreutzDet p q x k +
      ∑' k : {k : ℤ // k ∉ box}, barsCreutzDet p q x k.1 =
      ∑' k : ℤ, barsCreutzDet p q x k := hs.sum_add_tsum_compl
  have hdiff : su3CharCoeff p q β - ∑ k ∈ box, barsCreutzDet p q x k =
      ∑' k : {k : ℤ // k ∉ box}, barsCreutzDet p q x k.1 := by
    unfold su3CharCoeff
    linarith
  rw [hdiff]
  have hs_sub : Summable (fun k : {k : ℤ // k ∉ box} => barsCreutzDet p q x k.1) :=
    hs.subtype _
  have hnorm_le :
      ‖∑' k : {k : ℤ // k ∉ box}, barsCreutzDet p q x k.1‖ ≤
        ∑' k : {k : ℤ // k ∉ box}, |barsCreutzDet p q x k.1| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_sub.norm
  have heq_sum :
      (∑' k : {k : ℤ // k ∉ box}, |barsCreutzDet p q x k.1|) =
        ∑' s : ℕ ⊕ ℕ, |barsCreutzDet p q x (asymComplEquiv p q M s).1| :=
    ((asymComplEquiv p q M).tsum_eq
      (fun k : {k : ℤ // k ∉ box} => |barsCreutzDet p q x k.1|)).symm
  have hpos_geom : Summable (fun j : ℕ => 6 * ((1 / 8 : ℝ) ^ j * besselTailEnv M x ^ 3)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _).mul_left 6
  have hsum_pos : Summable (fun j : ℕ => |barsCreutzDet p q x ((M + 2 + j : ℕ) : ℤ)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun j => by simpa using abs_barsCreutzDet_tail_term p q M j hx hxM true) hpos_geom
  have hsum_neg : Summable (fun j : ℕ =>
      |barsCreutzDet p q x (-((M + p + q + 2 + j : ℕ) : ℤ))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun j => by simpa using abs_barsCreutzDet_tail_term p q M j hx hxM false) hpos_geom
  have hsum_split :
      (∑' s : ℕ ⊕ ℕ, |barsCreutzDet p q x (asymComplEquiv p q M s).1|) =
        (∑' j : ℕ, |barsCreutzDet p q x ((M + 2 + j : ℕ) : ℤ)|) +
          ∑' j : ℕ, |barsCreutzDet p q x (-((M + p + q + 2 + j : ℕ) : ℤ))| := by
    have helim : (fun s : ℕ ⊕ ℕ => |barsCreutzDet p q x (asymComplEquiv p q M s).1|) =
        Sum.elim (fun j : ℕ => |barsCreutzDet p q x ((M + 2 + j : ℕ) : ℤ)|)
          (fun j : ℕ => |barsCreutzDet p q x (-((M + p + q + 2 + j : ℕ) : ℤ))|) := by
      ext s
      cases s <;> rfl
    rw [helim, hsum_pos.tsum_sum hsum_neg]
    simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 : (∑' j : ℕ, |barsCreutzDet p q x ((M + 2 + j : ℕ) : ℤ)|) ≤
      (48 / 7 : ℝ) * besselTailEnv M x ^ 3 := by
    calc
      ∑' j : ℕ, |barsCreutzDet p q x ((M + 2 + j : ℕ) : ℤ)|
          ≤ ∑' j : ℕ, 6 * ((1 / 8 : ℝ) ^ j * besselTailEnv M x ^ 3) :=
            hsum_pos.tsum_le_tsum
              (fun j => by simpa using abs_barsCreutzDet_tail_term p q M j hx hxM true)
              hpos_geom
      _ = 6 * ((∑' j : ℕ, (1 / 8 : ℝ) ^ j) * besselTailEnv M x ^ 3) := by
            rw [tsum_mul_left, tsum_mul_right]
      _ = 6 * ((1 - (1 / 8 : ℝ))⁻¹ * besselTailEnv M x ^ 3) := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (48 / 7 : ℝ) * besselTailEnv M x ^ 3 := by norm_num; ring
  have h2 : (∑' j : ℕ, |barsCreutzDet p q x (-((M + p + q + 2 + j : ℕ) : ℤ))|) ≤
      (48 / 7 : ℝ) * besselTailEnv M x ^ 3 := by
    calc
      ∑' j : ℕ, |barsCreutzDet p q x (-((M + p + q + 2 + j : ℕ) : ℤ))|
          ≤ ∑' j : ℕ, 6 * ((1 / 8 : ℝ) ^ j * besselTailEnv M x ^ 3) :=
            hsum_neg.tsum_le_tsum
              (fun j => by simpa using abs_barsCreutzDet_tail_term p q M j hx hxM false)
              hpos_geom
      _ = 6 * ((∑' j : ℕ, (1 / 8 : ℝ) ^ j) * besselTailEnv M x ^ 3) := by
            rw [tsum_mul_left, tsum_mul_right]
      _ = 6 * ((1 - (1 / 8 : ℝ))⁻¹ * besselTailEnv M x ^ 3) := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (48 / 7 : ℝ) * besselTailEnv M x ^ 3 := by norm_num; ring
  calc
    |∑' k : {k : ℤ // k ∉ box}, barsCreutzDet p q x k.1|
        ≤ ∑' k : {k : ℤ // k ∉ box}, |barsCreutzDet p q x k.1| :=
          by simpa [Real.norm_eq_abs] using hnorm_le
    _ = (∑' j : ℕ, |barsCreutzDet p q x ((M + 2 + j : ℕ) : ℤ)|) +
          ∑' j : ℕ, |barsCreutzDet p q x (-((M + p + q + 2 + j : ℕ) : ℤ))| :=
          heq_sum.trans hsum_split
    _ ≤ (48 / 7 : ℝ) * besselTailEnv M x ^ 3 + (48 / 7 : ℝ) * besselTailEnv M x ^ 3 :=
          add_le_add h1 h2
    _ = (96 / 7 : ℝ) * besselTailEnv M x ^ 3 := by ring

/-! ### Witness-Verified Bessel and Bars–Creutz Evaluation -/

/-- Enclose `besselTailEnv M x` using `expPow8`. -/
def besselTailEnvIv (M : ℕ) (x : Fiv) : Fiv :=
  let arg := ((x.divNat 2).sq).divNat (M + 1)
  (besselTerm0Iv M x).mul arg.expPow8

theorem besselTailEnvIv_sound (M : ℕ) {x : Fiv} {xr : ℝ} (hx : x.contains xr)
    (harg : |(xr / 2) ^ 2 / ((M : ℝ) + 1)| ≤ 8) :
    (besselTailEnvIv M x).contains (besselTailEnv M xr) := by
  have hx2 : (((x.divNat 2).sq).divNat (M + 1)).contains ((xr / 2) ^ 2 / ((M : ℝ) + 1)) := by
    simpa [Nat.cast_succ] using
      Fiv.divNat_sound (Fiv.sq_sound (Fiv.divNat_sound hx (by decide : 0 < 2))) (Nat.succ_pos M)
  have hexp := Fiv.expPow8_sound hx2 harg
  exact Fiv.mul_sound (besselTerm0Iv_sound M hx) hexp

/-- Full certified interval upper bound on `(96 / 7) * besselTailEnv M x ^ 3`. -/
def barsCreutzErrIv (M : ℕ) (x : Fiv) : Fiv :=
  let env := besselTailEnvIv M x
  (Fiv.ofRat 96 7).mul ((env.sq).mul env)

theorem barsCreutzErrIv_sound (M : ℕ) {x : Fiv} {xr : ℝ} (hx : x.contains xr)
    (harg : |(xr / 2) ^ 2 / ((M : ℝ) + 1)| ≤ 8) :
    (barsCreutzErrIv M x).contains ((96 / 7 : ℝ) * besselTailEnv M xr ^ 3) := by
  have h96 : (Fiv.ofRat 96 7).contains ((96 : ℝ) / (7 : ℝ)) :=
    Fiv.ofRat_sound 96 (by decide : 0 < 7)
  have henv := besselTailEnvIv_sound M hx harg
  have hpow3 : ((besselTailEnvIv M x).sq.mul (besselTailEnvIv M x)).contains
      (besselTailEnv M xr ^ 3) := by
    simpa [pow_succ, pow_two] using Fiv.mul_sound (Fiv.sq_sound henv) henv
  exact Fiv.mul_sound h96 hpow3

/-- Check a precomputed list of `(w, kBes)` Bessel witnesses starting at index `m`. -/
def besselListCheck (bN bD scaleMul : ℕ) (x : Fiv) : ℕ → List (Fiv × ℕ) → Bool
  | _, [] => true
  | m, (w, kBes) :: rest =>
    decide ((scaleMul * bN) ^ 2 ≤ 18 * bD ^ 2 * (kBes + 1) * (kBes + m + 1)) &&
    w.encloses (besselIIv m kBes x) &&
    besselListCheck bN bD scaleMul x (m + 1) rest

theorem besselListCheck_sound {bN bD scaleMul : ℕ} (hbD : 0 < bD) {x : Fiv}
    (hx : x.contains (((scaleMul * bN : ℕ) : ℝ) / (3 * (bD : ℝ)))) :
    ∀ (m : ℕ) (ws : List (Fiv × ℕ)),
      besselListCheck bN bD scaleMul x m ws = true →
      ∀ j : ℕ, j < ws.length →
        ((ws[j]?.getD (Fiv.zero, 0)).1).contains
          (besselI ((m + j : ℕ) : ℤ) (((scaleMul * bN : ℕ) : ℝ) / (3 * (bD : ℝ)))) := by
  intro m ws hok j hj
  induction ws generalizing m j with
  | nil => simp at hj
  | cons hd tl ih =>
    rcases hd with ⟨w, kBes⟩
    simp only [besselListCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hk, hencl⟩, hrest⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
      have hxr : 0 ≤ ((scaleMul * bN : ℕ) : ℝ) / (3 * (bD : ℝ)) := by positivity
      have hK : ((((scaleMul * bN : ℕ) : ℝ) / (3 * (bD : ℝ))) / 2) ^ 2 ≤
          ((kBes + 1) * (kBes + m + 1) : ℝ) / 2 := by
        have hd : (0 : ℝ) < (bD : ℝ) := Nat.cast_pos.mpr hbD
        have hsq : ((((scaleMul * bN : ℕ) : ℝ) / (3 * (bD : ℝ))) / 2) ^ 2 =
            (((scaleMul * bN : ℕ) : ℝ) ^ 2) / (36 * (bD : ℝ) ^ 2) := by ring
        rw [hsq, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hk' : ((scaleMul * bN : ℕ) : ℝ) ^ 2 ≤
            18 * (bD : ℝ) ^ 2 * ((kBes : ℝ) + 1) * ((kBes : ℝ) + (m : ℝ) + 1) := by
          exact_mod_cast hk
        nlinarith
      exact Fiv.encloses_sound (besselIIv_sound m kBes hx hxr hK) hencl
    | succ j =>
      simp only [List.length_cons] at hj
      have hrec := ih (m + 1) hrest j (by omega)
      have hm : m + 1 + j = m + (j + 1) := by omega
      simpa [hm] using hrec

/-- Cofactor `3 × 3` Bars–Creutz determinant using literal Bessel interval list `ws`. -/
def barsCreutzDetIv (ws : List Fiv) (p q : ℕ) (k : ℤ) : Fiv :=
  let l0 : ℤ := p + q + 2
  let l1 : ℤ := q + 1
  let b00 := ws[(l0 - 2 + k).natAbs]?.getD Fiv.zero
  let b01 := ws[(l0 - 1 + k).natAbs]?.getD Fiv.zero
  let b02 := ws[(l0 + k).natAbs]?.getD Fiv.zero
  let b10 := ws[(l1 - 2 + k).natAbs]?.getD Fiv.zero
  let b11 := ws[(l1 - 1 + k).natAbs]?.getD Fiv.zero
  let b12 := ws[(l1 + k).natAbs]?.getD Fiv.zero
  let b20 := ws[(-2 + k).natAbs]?.getD Fiv.zero
  let b21 := ws[(-1 + k).natAbs]?.getD Fiv.zero
  let b22 := ws[k.natAbs]?.getD Fiv.zero
  let t0 := b00.mul ((b11.mul b22).sub (b12.mul b21))
  let t1 := b01.mul ((b10.mul b22).sub (b12.mul b20))
  let t2 := b02.mul ((b10.mul b21).sub (b11.mul b20))
  (t0.sub t1).add t2

private theorem barsCreutzDetIv_sound {ws : List Fiv} {nLen p q M : ℕ} {x : ℝ}
    (hws : ∀ n : ℤ, n.natAbs < nLen → (ws[n.natAbs]?.getD Fiv.zero).contains (besselI n x))
    (hkMax : M + p + q + 3 < nLen) {k : ℤ}
    (hk : k ∈ Finset.Icc (-((M + p + q + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)) :
    (barsCreutzDetIv ws p q k).contains (barsCreutzDet p q x k) := by
  simp only [Finset.mem_Icc] at hk
  have hb00 := hws (p + q + 2 - 2 + k) (by omega)
  have hb01 := hws (p + q + 2 - 1 + k) (by omega)
  have hb02 := hws (p + q + 2 + k) (by omega)
  have hb10 := hws (q + 1 - 2 + k) (by omega)
  have hb11 := hws (q + 1 - 1 + k) (by omega)
  have hb12 := hws (q + 1 + k) (by omega)
  have hb20 := hws (-2 + k) (by omega)
  have hb21 := hws (-1 + k) (by omega)
  have hb22 := hws k (by omega)
  have hiv := Fiv.add_sound
    (Fiv.sub_sound
      (Fiv.mul_sound hb00 (Fiv.sub_sound (Fiv.mul_sound hb11 hb22) (Fiv.mul_sound hb12 hb21)))
      (Fiv.mul_sound hb01 (Fiv.sub_sound (Fiv.mul_sound hb10 hb22) (Fiv.mul_sound hb12 hb20))))
    (Fiv.mul_sound hb02 (Fiv.sub_sound (Fiv.mul_sound hb10 hb21) (Fiv.mul_sound hb11 hb20)))
  have hcof :
      (besselI ((p + q + 2 : ℤ) - 2 + k) x *
          (besselI ((q + 1 : ℤ) - 1 + k) x * besselI k x -
            besselI ((q + 1 : ℤ) + k) x * besselI (-1 + k) x) -
        besselI ((p + q + 2 : ℤ) - 1 + k) x *
          (besselI ((q + 1 : ℤ) - 2 + k) x * besselI k x -
            besselI ((q + 1 : ℤ) + k) x * besselI (-2 + k) x)) +
        besselI ((p + q + 2 : ℤ) + k) x *
          (besselI ((q + 1 : ℤ) - 2 + k) x * besselI (-1 + k) x -
            besselI ((q + 1 : ℤ) - 1 + k) x * besselI (-2 + k) x) =
        barsCreutzDet p q x k := by
    unfold barsCreutzDet
    rw [Fin.sum_univ_six]
    simp [s3Perm, s3Sign, irrepShift]
    ring
  rw [hcof] at hiv
  exact hiv

/-- Accumulate asymmetric Bars–Creutz sum over `k ∈ [-(M + p + q + 1), M + 1]`. -/
def barsCreutzAsymSum (ws : List Fiv) (p q M : ℕ) : ℕ → Fiv → Fiv
  | 0, acc => acc
  | n + 1, acc =>
    let k : ℤ := (n : ℤ) - ((M + p + q + 1 : ℕ) : ℤ)
    barsCreutzAsymSum ws p q M n (acc.add (barsCreutzDetIv ws p q k))

private theorem barsCreutzAsymSum_sound {ws : List Fiv} {nLen p q M : ℕ} {x : ℝ}
    (hws : ∀ n : ℤ, n.natAbs < nLen → (ws[n.natAbs]?.getD Fiv.zero).contains (besselI n x))
    (hkMax : M + p + q + 3 < nLen) :
    ∀ m : ℕ, m ≤ 2 * M + p + q + 3 → ∀ acc : Fiv, ∀ A : ℝ, acc.contains A →
      (barsCreutzAsymSum ws p q M m acc).contains
        (A + ∑ idx ∈ Finset.range m,
          barsCreutzDet p q x ((idx : ℤ) - ((M + p + q + 1 : ℕ) : ℤ))) := by
  intro m hm
  induction m with
  | zero =>
    intro acc A hacc
    simpa [barsCreutzAsymSum] using hacc
  | succ m ih =>
    intro acc A hacc
    simp only [barsCreutzAsymSum]
    have hk : (m : ℤ) - ((M + p + q + 1 : ℕ) : ℤ) ∈
        Finset.Icc (-((M + p + q + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hdet := barsCreutzDetIv_sound hws hkMax hk
    have hih := ih (by omega) _ _ (Fiv.add_sound hacc hdet)
    have hsum :
        A + ∑ idx ∈ Finset.range (m + 1),
            barsCreutzDet p q x ((idx : ℤ) - ((M + p + q + 1 : ℕ) : ℤ)) =
          A + barsCreutzDet p q x ((m : ℤ) - ((M + p + q + 1 : ℕ) : ℤ)) +
            ∑ idx ∈ Finset.range m,
              barsCreutzDet p q x ((idx : ℤ) - ((M + p + q + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_range_succ]; ring
    rwa [hsum]

/-- Enclose `su3CharCoeff p q β` using cached Bessel witness list `ws` and tail error `err`. -/
def su3CharCoeffIv (ws : List Fiv) (p q M : ℕ) (err : Fiv) : Fiv :=
  let sumIv := barsCreutzAsymSum ws p q M (2 * M + p + q + 3) Fiv.zero
  ⟨sumIv.lo - err.hi, sumIv.hi + err.hi⟩

theorem su3CharCoeffIv_sound {ws : List Fiv} {nLen p q M : ℕ} {err : Fiv} {β : ℝ}
    (hws : ∀ n : ℤ, n.natAbs < nLen →
      (ws[n.natAbs]?.getD Fiv.zero).contains (besselI n (β / 3)))
    (hkMax : M + p + q + 3 < nLen)
    (hβ : 0 ≤ β) (hxM : β / 3 ≤ (M : ℝ) + 1)
    (herr : err.contains ((96 / 7 : ℝ) * besselTailEnv M (β / 3) ^ 3)) :
    (su3CharCoeffIv ws p q M err).contains (su3CharCoeff p q β) := by
  have hsum := barsCreutzAsymSum_sound hws hkMax (2 * M + p + q + 3) le_rfl Fiv.zero 0
    Fiv.zero_contains
  have hsum_eq :
      (0 + ∑ idx ∈ Finset.range (2 * M + p + q + 3),
          barsCreutzDet p q (β / 3) ((idx : ℤ) - ((M + p + q + 1 : ℕ) : ℤ))) =
        ∑ k ∈ Finset.Icc (-((M + p + q + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
          barsCreutzDet p q (β / 3) k := by
    rw [zero_add]
    refine Finset.sum_bij (fun idx _ => (idx : ℤ) - ((M + p + q + 1 : ℕ) : ℤ))
      (fun idx hidx => by simp only [Finset.mem_range] at hidx; simp only [Finset.mem_Icc]; omega)
      (fun a₁ _ a₂ _ h => by omega)
      (fun k hk => by
        simp only [Finset.mem_Icc] at hk
        refine ⟨(k + ((M + p + q + 1 : ℕ) : ℤ)).toNat, ?_, ?_⟩
        · simp only [Finset.mem_range]; omega
        · omega)
      (fun _ _ => rfl)
  rw [hsum_eq] at hsum
  have htrunc := su3CharCoeff_asym_trunc_bound p q M hβ hxM
  have htail :
      (⟨-err.hi, err.hi⟩ : Fiv).contains
        (su3CharCoeff p q β -
          ∑ k ∈ Finset.Icc (-((M + p + q + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
            barsCreutzDet p q (β / 3) k) := by
    have hle := htrunc.trans herr.2
    rw [abs_le] at hle
    exact ⟨by simpa [Int.cast_neg, neg_div] using hle.1, hle.2⟩
  have hadd := Fiv.add_sound hsum htail
  have heq :
      (∑ k ∈ Finset.Icc (-((M + p + q + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
          barsCreutzDet p q (β / 3) k) +
          (su3CharCoeff p q β -
            ∑ k ∈ Finset.Icc (-((M + p + q + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
              barsCreutzDet p q (β / 3) k) = su3CharCoeff p q β := by ring
  simpa [su3CharCoeffIv, Fiv.add, sub_eq_add_neg, heq] using hadd

/-- Check a list of `(p, q, w)` coefficient witnesses against `ws`, `M`, and `err`. -/
def coeffListCheck (ws : List Fiv) (M : ℕ) (err : Fiv) : List (ℕ × ℕ × Fiv) → Bool
  | [] => true
  | (p, q, w) :: rest =>
    decide (M + p + q + 3 < ws.length) &&
    w.encloses (su3CharCoeffIv ws p q M err) &&
    coeffListCheck ws M err rest

/-- Lookup interval for symmetric key `(min p q, max p q)`. -/
def lookupCoeff : ℕ → ℕ → List (ℕ × ℕ × Fiv) → Option Fiv
  | _, _, [] => none
  | p, q, (p', q', w) :: rest =>
    if p == p' && q == q' then some w else lookupCoeff p q rest

theorem coeffListCheck_sound {ws : List Fiv} {M : ℕ} {err : Fiv} {β : ℝ}
    (hws : ∀ n : ℤ, n.natAbs < ws.length →
      (ws[n.natAbs]?.getD Fiv.zero).contains (besselI n (β / 3)))
    (hβ : 0 ≤ β) (hxM : β / 3 ≤ (M : ℝ) + 1)
    (herr : err.contains ((96 / 7 : ℝ) * besselTailEnv M (β / 3) ^ 3)) :
    ∀ cs : List (ℕ × ℕ × Fiv), coeffListCheck ws M err cs = true →
      ∀ p q w, lookupCoeff p q cs = some w → w.contains (su3CharCoeff p q β) := by
  intro cs hok p q w hlu
  induction cs with
  | nil => simp [lookupCoeff] at hlu
  | cons hd tl ih =>
    rcases hd with ⟨p', q', w'⟩
    simp only [coeffListCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hlen, hencl⟩, hrest⟩
    simp only [lookupCoeff] at hlu
    by_cases heq : p = p' ∧ q = q'
    · have hcond : (p == p' && q == q') = true := by simp [heq]
      rw [hcond] at hlu
      simp only [↓reduceIte, Option.some.injEq] at hlu
      rcases heq with ⟨rfl, rfl⟩
      subst hlu
      exact Fiv.encloses_sound
        (su3CharCoeffIv_sound hws hlen hβ hxM herr) hencl
    · have hcond : (p == p' && q == q') = false := by
        simp only [Bool.and_eq_false_eq_eq_false_or_eq_false, beq_eq_false_iff_ne]
        exact not_and_or.mp heq
      rw [hcond] at hlu
      exact ih hrest hlu

/-! ### Triangle Torus Fold over Symmetrized Witness List -/

private theorem ofNat_mul_pos {d : ℕ} (hd : 0 < d) {z : Fiv} {zr : ℝ} (hz : z.contains zr)
    (hz0 : 0 < z.lo) : 0 < ((Fiv.ofNat d).mul z).lo := by
  have hzlo : z.lo ≤ z.hi := by
    have h : (z.lo : ℝ) / scaleR ≤ (z.hi : ℝ) / scaleR := hz.1.trans hz.2
    exact_mod_cast (div_le_div_iff_of_pos_right scaleR_pos).mp h
  have hd1 : scaleInt ≤ (d : ℤ) * scaleInt := by
    have h1 : (1 : ℤ) ≤ (d : ℤ) := by omega
    nlinarith [scaleInt_pos]
  have hp1 : scaleInt ≤ ((d : ℤ) * scaleInt) * z.lo := by nlinarith [scaleInt_pos]
  have hp2 : scaleInt ≤ ((d : ℤ) * scaleInt) * z.hi := by nlinarith [scaleInt_pos]
  have hpmin : scaleInt ≤ min (min (((d : ℤ) * scaleInt) * z.lo)
      (((d : ℤ) * scaleInt) * z.hi))
      (min (((d : ℤ) * scaleInt) * z.lo) (((d : ℤ) * scaleInt) * z.hi)) := by
    simp [hp1, hp2]
  have hdiv : scaleInt / scaleInt ≤ (min (min (((d : ℤ) * scaleInt) * z.lo)
      (((d : ℤ) * scaleInt) * z.hi))
      (min (((d : ℤ) * scaleInt) * z.lo) (((d : ℤ) * scaleInt) * z.hi))) / scaleInt :=
    Int.ediv_le_ediv scaleInt_pos hpmin
  have h1 : (0 : ℤ) < scaleInt / scaleInt := by
    rw [Int.ediv_self scaleInt_pos.ne']; decide
  exact lt_of_lt_of_le h1 hdiv

/-- Accumulate `∑_{p + q ≤ P} ((c_{p,q}/z₁)², u_{p,q}^{16})` from witness table `cs`. -/
def torusTriAcc (cs : List (ℕ × ℕ × Fiv)) (z1 : Fiv) (P : ℕ) : Fiv × Fiv :=
  (List.range (P + 1)).foldl (fun acc p =>
    (List.range (P + 1 - p)).foldl (fun acc' q =>
      let c := (lookupCoeff (min p q) (max p q) cs).getD Fiv.zero
      let rf := (c.div z1).sq
      let u16 := (c.div ((Fiv.ofNat (irrepDim p q)).mul z1)).pow16
      (acc'.1.add rf, acc'.2.add u16)) acc) (Fiv.zero, Fiv.zero)

private theorem foldl_range_add {f g : ℕ → Fiv} {fg fr : ℕ → ℝ} (n : ℕ)
    (hf : ∀ i < n, (f i).contains (fg i)) (hg : ∀ i < n, (g i).contains (fr i))
    (a0 : Fiv × Fiv) (r0 s0 : ℝ) (ha0 : a0.1.contains r0 ∧ a0.2.contains s0) :
    let res := (List.range n).foldl (fun acc i => (acc.1.add (f i), acc.2.add (g i))) a0
    res.1.contains (r0 + ∑ i ∈ Finset.range n, fg i) ∧
      res.2.contains (s0 + ∑ i ∈ Finset.range n, fr i) := by
  induction n generalizing a0 r0 s0 with
  | zero => simpa using ha0
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)) a0 r0 s0 ha0
    have h1 := Fiv.add_sound hprev.1 (hf n (Nat.lt_succ_self n))
    have h2 := Fiv.add_sound hprev.2 (hg n (Nat.lt_succ_self n))
    rw [Finset.sum_range_succ, ← add_assoc, Finset.sum_range_succ, ← add_assoc]
    exact ⟨h1, h2⟩

private theorem torusTriAcc_sound {cs : List (ℕ × ℕ × Fiv)} (z1 : Fiv) {β : ℝ}
    (hz1 : z1.contains (su3PlaqZ β)) (hz1_pos : 0 < z1.lo) (P : ℕ)
    (hcs : ∀ p q : ℕ, p + q ≤ P → p ≤ q →
      ((lookupCoeff p q cs).getD Fiv.zero).contains (su3CharCoeff p q β)) :
    let F := (Finset.range (P + 1) ×ˢ Finset.range (P + 1)).filter (fun r => r.1 + r.2 ≤ P)
    (torusTriAcc cs z1 P).1.contains
        (∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) ∧
      (torusTriAcc cs z1 P).2.contains (∑ r ∈ F, su3CharRatio r.1 r.2 β ^ 16) := by
  intro F
  have hsymm : ∀ p q : ℕ, p + q ≤ P →
      ((lookupCoeff (min p q) (max p q) cs).getD Fiv.zero).contains (su3CharCoeff p q β) := by
    intro p q hpq
    by_cases hp : p ≤ q
    · simpa [min_eq_left hp, max_eq_right hp] using hcs p q hpq hp
    · have hq : q ≤ p := by omega
      rw [su3CharCoeff_conj p q β]
      simpa [min_eq_right hq, max_eq_left hq] using hcs q p (by omega) hq
  have houter : ∀ n : ℕ, n ≤ P + 1 → ∀ acc : Fiv × Fiv, ∀ r0 s0 : ℝ,
      acc.1.contains r0 ∧ acc.2.contains s0 →
      let out := (List.range n).foldl (fun acc p =>
        (List.range (P + 1 - p)).foldl (fun acc' q =>
          let c := (lookupCoeff (min p q) (max p q) cs).getD Fiv.zero
          let rf := (c.div z1).sq
          let u16 := (c.div ((Fiv.ofNat (irrepDim p q)).mul z1)).pow16
          (acc'.1.add rf, acc'.2.add u16)) acc) acc
      out.1.contains (r0 + ∑ p ∈ Finset.range n,
          ∑ q ∈ Finset.range (P + 1 - p), (su3CharCoeff p q β / su3PlaqZ β) ^ 2) ∧
        out.2.contains (s0 + ∑ p ∈ Finset.range n,
          ∑ q ∈ Finset.range (P + 1 - p), su3CharRatio p q β ^ 16) := by
    intro n hn
    induction n with
    | zero => intro acc r0 s0 hacc; simpa using hacc
    | succ n ih =>
      intro acc r0 s0 hacc
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega) acc r0 s0 hacc
      have hinner := foldl_range_add (P + 1 - n)
        (f := fun q => (((lookupCoeff (min n q) (max n q) cs).getD Fiv.zero).div z1).sq)
        (g := fun q => (((lookupCoeff (min n q) (max n q) cs).getD Fiv.zero).div
          ((Fiv.ofNat (irrepDim n q)).mul z1)).pow16)
        (fg := fun q => (su3CharCoeff n q β / su3PlaqZ β) ^ 2)
        (fr := fun q => su3CharRatio n q β ^ 16)
        (fun q hq => Fiv.sq_sound (Fiv.div_sound (hsymm n q (by omega)) hz1 hz1_pos))
        (fun q hq => by
          have hd_pos := irrepDim_pos n q
          have hm := Fiv.mul_sound (Fiv.ofNat_sound (irrepDim n q)) hz1
          have hmlo := ofNat_mul_pos hd_pos hz1 hz1_pos
          have hrat := Fiv.div_sound (hsymm n q (by omega)) hm hmlo
          simpa [su3CharRatio] using Fiv.pow16_sound hrat)
        _ _ _ hprev
      rw [Finset.sum_range_succ, ← add_assoc, Finset.sum_range_succ, ← add_assoc]
      exact hinner
  have hmain := houter (P + 1) le_rfl (Fiv.zero, Fiv.zero) 0 0
    ⟨Fiv.zero_contains, Fiv.zero_contains⟩
  have hsum_F1 :
      (∑ r ∈ F, (su3CharCoeff r.1 r.2 β / su3PlaqZ β) ^ 2) =
        ∑ p ∈ Finset.range (P + 1), ∑ q ∈ Finset.range (P + 1 - p),
          (su3CharCoeff p q β / su3PlaqZ β) ^ 2 := by
    dsimp [F]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_range] at hp
    rw [← Finset.sum_filter]
    congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hsum_F2 :
      (∑ r ∈ F, su3CharRatio r.1 r.2 β ^ 16) =
        ∑ p ∈ Finset.range (P + 1), ∑ q ∈ Finset.range (P + 1 - p), su3CharRatio p q β ^ 16 := by
    dsimp [F]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_range] at hp
    rw [← Finset.sum_filter]
    congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simpa [torusTriAcc, hsum_F1, hsum_F2] using hmain

theorem irrepDim_ge_outside_triangle {P p q : ℕ} (h : ¬ (p + q ≤ P)) :
    (P + 2) * (P + 3) / 2 ≤ irrepDim p q := by
  have hpq : P + 1 ≤ p + q := by omega
  have hmul := two_mul_irrepDim p q
  have h1 : P + 2 ≤ (p + 1) * (q + 1) := by nlinarith
  have h2 : P + 3 ≤ p + q + 2 := by omega
  have h2m : (P + 2) * (P + 3) ≤ 2 * irrepDim p q := by nlinarith
  omega

/-! ### Witness Checker and Certified 9-Row Proposition (`prop:su3-certificate`) -/

/-- Check coupling positivity, parameter envelopes, and `ws2` length bound. -/
def su3BasicCheck (w : SU3RowWitness) : Bool :=
  let r := w.row
  decide (0 < r.betaNum) &&
  decide (0 < r.betaDen) &&
  decide (r.betaNum ≤ 3 * r.betaDen * (w.m1 + 1)) &&
  decide (2 * r.betaNum ≤ 3 * r.betaDen * (w.m2 + 1)) &&
  decide (r.betaNum ^ 2 ≤ 288 * r.betaDen ^ 2 * (w.m1 + 1)) &&
  decide ((2 * r.betaNum) ^ 2 ≤ 288 * r.betaDen ^ 2 * (w.m2 + 1)) &&
  decide (w.m2 + 3 < w.ws2.length)

/-- Check that every symmetric key `(p, q)` with `p ≤ q` and `p + q ≤ P` is present in `cs`. -/
def su3TriCovered (cs : List (ℕ × ℕ × Fiv)) (P : ℕ) : Bool :=
  (List.range (P + 1)).all (fun p =>
    (List.range (P + 1 - p)).all fun q =>
      if p ≤ q then (lookupCoeff p q cs).isSome else true)

/-- Verify Bessel lists, Bars–Creutz tail bounds, character witness table, and `z₂`. -/
def su3TableCheck (w : SU3RowWitness) (x1 x2 : Fiv) (ws1Iv ws2Iv : List Fiv) : Bool :=
  let r := w.row
  besselListCheck r.betaNum r.betaDen 1 x1 0 w.ws1 &&
  besselListCheck r.betaNum r.betaDen 2 x2 0 w.ws2 &&
  w.err1.encloses (barsCreutzErrIv w.m1 x1) &&
  w.err2.encloses (barsCreutzErrIv w.m2 x2) &&
  coeffListCheck ws1Iv w.m1 w.err1 w.cs1 &&
  w.z2W.encloses (su3CharCoeffIv ws2Iv 0 0 w.m2 w.err2) &&
  (lookupCoeff 0 0 w.cs1).isSome &&
  (lookupCoeff 0 1 w.cs1).isSome &&
  (lookupCoeff 1 1 w.cs1).isSome &&
  su3TriCovered w.cs1 w.pMax

/-- Check positivity and strict `10⁻⁶` windows for ratio `uIv` and string tension `-log uIv`. -/
def su3RatioTensionAux (uIv : Fiv) (uLo uHi sLo sHi : ℤ) : Bool :=
  decide (0 < uIv.lo) &&
  uIv.inStrictWindow uLo uHi 1000000 &&
  uIv.log.neg.inStrictWindow sLo sHi 1000000

/-- Check positivity of `d * z₁` and verify ratio/tension strict windows. -/
def su3RatioTensionCheck (cIv z1Iv : Fiv) (d : ℕ) (uLo uHi sLo sHi : ℤ) : Bool :=
  let denom := (Fiv.ofNat d).mul z1Iv
  decide (0 < denom.lo) &&
  su3RatioTensionAux (cIv.div denom) uLo uHi sLo sHi

/-- Check positivity and strict `10⁻⁶` enclosure of the `4 × 4` genus-1 torus ratio. -/
def su3TorusCheck (r : SU3EvalRow) (z1Iv z2W : Fiv) (P : ℕ) (acc : Fiv × Fiv) : Bool :=
  let dMin := (P + 2) * (P + 3) / 2
  let z1Sq := z1Iv.sq
  let dSq := Fiv.ofNat (dMin ^ 2)
  let tailIv := ((((z2W.div z1Sq).sub acc.1).clampNonneg).div dSq).pow8
  let torusIv := acc.2.add ⟨0, tailIv.hi⟩
  decide (0 < z1Sq.lo) &&
  decide (0 < dSq.lo) &&
  (if r.torusRatio4x4Lo == 1000000 then torusIv.ltRat r.torusRatio4x4Hi 1000000
    else torusIv.inStrictWindow r.torusRatio4x4Lo r.torusRatio4x4Hi 1000000)

/-- Complete boolean witness checker for one `SU(3)` coupling row. -/
def su3WitnessCheck (w : SU3RowWitness) : Bool :=
  let r := w.row
  let x1 := Fiv.ofRat (r.betaNum : ℤ) (3 * r.betaDen)
  let x2 := Fiv.ofRat ((2 * r.betaNum : ℕ) : ℤ) (3 * r.betaDen)
  let ws1Iv := w.ws1.map (·.1)
  let ws2Iv := w.ws2.map (·.1)
  let z1Iv := (lookupCoeff 0 0 w.cs1).getD Fiv.zero
  let c10Iv := (lookupCoeff 0 1 w.cs1).getD Fiv.zero
  let c11Iv := (lookupCoeff 1 1 w.cs1).getD Fiv.zero
  su3BasicCheck w &&
  su3TableCheck w x1 x2 ws1Iv ws2Iv &&
  decide (0 < z1Iv.lo) &&
  z1Iv.inStrictWindow r.plaqZLo r.plaqZHi 1000000 &&
  su3RatioTensionCheck c10Iv z1Iv 3 r.fundRatioLo r.fundRatioHi
    r.fundTensionLo r.fundTensionHi &&
  su3RatioTensionCheck c11Iv z1Iv 8 r.adjRatioLo r.adjRatioHi
    r.adjTensionLo r.adjTensionHi &&
  su3TorusCheck r z1Iv w.z2W w.pMax (torusTriAcc w.cs1 z1Iv w.pMax)

private theorem nat_div_sq_le_eight {num den M : ℕ} (hden : 0 < den)
    (h : num ^ 2 ≤ 288 * den ^ 2 * (M + 1)) :
    |(((num : ℝ) / (3 * (den : ℝ))) / 2) ^ 2 / ((M : ℝ) + 1)| ≤ 8 := by
  have hd : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hm : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hnn : 0 ≤ (((num : ℝ) / (3 * (den : ℝ))) / 2) ^ 2 / ((M : ℝ) + 1) := by positivity
  rw [abs_of_nonneg hnn, div_le_iff₀ hm]
  have hr : ((num : ℝ) ^ 2) ≤ 288 * (den : ℝ) ^ 2 * ((M : ℝ) + 1) := by exact_mod_cast h
  have hsq : (((num : ℝ) / (3 * (den : ℝ))) / 2) ^ 2 =
      (num : ℝ) ^ 2 / (36 * (den : ℝ) ^ 2) := by
    ring
  rw [hsq, div_le_iff₀ (by positivity)]
  linarith

private theorem besselList_map_sound {bN bD scaleMul : ℕ} (hbD : 0 < bD) {x : Fiv}
    (hx : x.contains (((scaleMul * bN : ℕ) : ℝ) / (3 * (bD : ℝ))))
    (ws : List (Fiv × ℕ)) (hok : besselListCheck bN bD scaleMul x 0 ws = true) :
    ∀ n : ℤ, n.natAbs < (ws.map (·.1)).length →
      ((ws.map (·.1))[n.natAbs]?.getD Fiv.zero).contains
        (besselI n (((scaleMul * bN : ℕ) : ℝ) / (3 * (bD : ℝ)))) := by
  intro n hn
  rw [List.length_map] at hn
  have hnat : besselI n (((scaleMul * bN : ℕ) : ℝ) / (3 * (bD : ℝ))) =
      besselI (n.natAbs : ℤ) (((scaleMul * bN : ℕ) : ℝ) / (3 * (bD : ℝ))) := by
    rcases Int.natAbs_eq n with hm | hm
    · conv_lhs => rw [hm]
    · conv_lhs => rw [hm, besselI_neg]
  rw [hnat]
  have h0 := besselListCheck_sound hbD hx 0 ws hok n.natAbs hn
  have hget : (ws.map (·.1))[n.natAbs]?.getD Fiv.zero =
      (ws[n.natAbs]?.getD (Fiv.zero, 0)).1 := by
    rw [List.getElem?_map]
    cases ws[n.natAbs]? <;> rfl
  rw [hget]
  simpa using h0

private theorem su3RatioTensionAux_sound {uIv : Fiv} {uLo uHi sLo sHi : ℤ} {u : ℝ}
    (hu : uIv.contains u) (hok : su3RatioTensionAux uIv uLo uHi sLo sHi = true) :
    ((uLo : ℝ) / 1000000 < u ∧ u < (uHi : ℝ) / 1000000) ∧
      ((sLo : ℝ) / 1000000 < -Real.log u ∧ -Real.log u < (sHi : ℝ) / 1000000) := by
  simp only [su3RatioTensionAux, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hlo, hwu⟩, hws⟩
  have hden : 0 < 1000000 := by decide
  have hs := Fiv.neg_sound (Fiv.log_sound hu hlo)
  exact ⟨Fiv.inStrictWindow_sound hu hden hwu, Fiv.inStrictWindow_sound hs hden hws⟩

private theorem su3RatioTensionCheck_sound {cIv z1Iv : Fiv} {d : ℕ}
    {uLo uHi sLo sHi : ℤ} {p q : ℕ} {β : ℝ} (hd : irrepDim p q = d)
    (hc : cIv.contains (su3CharCoeff p q β)) (hz1 : z1Iv.contains (su3PlaqZ β))
    (hok : su3RatioTensionCheck cIv z1Iv d uLo uHi sLo sHi = true) :
    ((uLo : ℝ) / 1000000 < su3CharRatio p q β ∧
        su3CharRatio p q β < (uHi : ℝ) / 1000000) ∧
      ((sLo : ℝ) / 1000000 < su3StringTension p q β ∧
        su3StringTension p q β < (sHi : ℝ) / 1000000) := by
  simp only [su3RatioTensionCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hden_lo, haux⟩
  have hu := Fiv.div_sound hc (Fiv.mul_sound (Fiv.ofNat_sound d) hz1) hden_lo
  have hres := su3RatioTensionAux_sound hu haux
  simpa [su3StringTension, su3CharRatio, hd] using hres

private theorem su3TorusCheck_sound {r : SU3EvalRow} {z1Iv z2W : Fiv} {P : ℕ}
    {acc : Fiv × Fiv} {β : ℝ} (hβ_pos : 0 < β)
    (hz1 : z1Iv.contains (su3PlaqZ β)) (hz2 : z2W.contains (su3PlaqZ (2 * β)))
    (hacc1 : acc.1.contains (∑ q ∈ (Finset.range (P + 1) ×ˢ Finset.range (P + 1)).filter
      (fun q => q.1 + q.2 ≤ P), (su3CharCoeff q.1 q.2 β / su3PlaqZ β) ^ 2))
    (hacc2 : acc.2.contains (∑ q ∈ (Finset.range (P + 1) ×ˢ Finset.range (P + 1)).filter
      (fun q => q.1 + q.2 ≤ P), su3CharRatio q.1 q.2 β ^ 16))
    (hok : su3TorusCheck r z1Iv z2W P acc = true) :
    (r.torusRatio4x4Lo : ℝ) / 1000000 < su3TorusRatio 16 β ∧
      su3TorusRatio 16 β < (r.torusRatio4x4Hi : ℝ) / 1000000 := by
  simp only [su3TorusCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hz1sq, hdSqPos⟩, hwTor⟩
  set F := (Finset.range (P + 1) ×ˢ Finset.range (P + 1)).filter (fun q => q.1 + q.2 ≤ P)
  set dMin := (P + 2) * (P + 3) / 2
  have hdMin_pos : 0 < dMin := Nat.div_pos (by nlinarith) (by decide)
  have hdMin_mem : ∀ q : ℕ × ℕ, q ∉ F → dMin ≤ irrepDim q.1 q.2 := fun q hq => by
    have hnot : ¬ (q.1 + q.2 ≤ P) := fun hle => hq (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, hle⟩)
    exact irrepDim_ge_outside_triangle hnot
  have hsplit := su3TorusRatio_split (by decide : 2 ≤ 16) hβ_pos F
  have htail_bd := su3Torus_tail_bound (m := 8) (by decide : 1 ≤ 8) hβ_pos F dMin hdMin_pos
    hdMin_mem
  have h16 : (2 * 8 : ℕ) = 16 := rfl
  simp only [h16] at htail_bd
  have hRF_nn : 0 ≤ su3PlaqZ (2 * β) / su3PlaqZ β ^ 2 -
      ∑ q ∈ F, (su3CharCoeff q.1 q.2 β / su3PlaqZ β) ^ 2 :=
    (su3_bessel_complement_bound F β).1
  have hRF_iv := Fiv.clampNonneg_sound
    (Fiv.sub_sound (Fiv.div_sound hz2 (Fiv.sq_sound hz1) hz1sq) hacc1) hRF_nn
  have htail_iv := Fiv.pow8_sound (Fiv.div_sound hRF_iv (Fiv.ofNat_sound (dMin ^ 2)) hdSqPos)
  have hcast : ((dMin ^ 2 : ℕ) : ℝ) = (dMin : ℝ) ^ 2 := by push_cast; rfl
  rw [hcast] at htail_iv
  have htail_real := htail_bd.trans htail_iv.2
  have htail_nonneg : 0 ≤ ∑' q : {q : ℕ × ℕ // q ∉ F}, su3CharRatio q.1.1 q.1.2 β ^ 16 :=
    tsum_nonneg fun q => pow_nonneg (su3CharRatio_pos hβ_pos).le 16
  have h0tail := Fiv.zero_hi_contains htail_nonneg htail_real
  have htor_iv := Fiv.add_sound hacc2 h0tail
  rw [← hsplit] at htor_iv
  have hden_pos : 0 < 1000000 := by decide
  by_cases h1e6 : r.torusRatio4x4Lo = 1000000
  · simp only [h1e6, beq_self_eq_true, ↓reduceIte] at hwTor
    refine ⟨?_, Fiv.ltRat_sound htor_iv hden_pos hwTor⟩
    have h1lt := one_lt_su3TorusRatio (by decide : 2 ≤ 16) hβ_pos
    have h1eq : ((1000000 : ℤ) : ℝ) / 1000000 = 1 := by norm_num
    simpa [h1e6, h1eq] using h1lt
  · have hne : (r.torusRatio4x4Lo == 1000000) = false := beq_false_of_ne h1e6
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hwTor
    exact Fiv.inStrictWindow_sound htor_iv hden_pos hwTor

theorem su3WitnessCheck_enclosures (w : SU3RowWitness) (hok : su3WitnessCheck w = true) :
    0 < w.row.betaNum ∧ 0 < w.row.betaDen ∧
      let β : ℝ := (w.row.betaNum : ℝ) / (w.row.betaDen : ℝ)
      ((lookupCoeff 0 0 w.cs1).getD Fiv.zero).contains (su3PlaqZ β) ∧
      0 < ((lookupCoeff 0 0 w.cs1).getD Fiv.zero).lo ∧
      ((lookupCoeff 0 1 w.cs1).getD Fiv.zero).contains (su3CharCoeff 1 0 β) ∧
      ((lookupCoeff 1 1 w.cs1).getD Fiv.zero).contains (su3CharCoeff 1 1 β) ∧
      w.z2W.contains (su3PlaqZ (2 * β)) ∧
      (∀ p q : ℕ, p + q ≤ max 1 w.pMax → p ≤ q →
        ((lookupCoeff p q w.cs1).getD Fiv.zero).contains (su3CharCoeff p q β)) := by
  unfold su3WitnessCheck at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hbasic, htable⟩, hz1lo⟩, _⟩, _⟩, _⟩, _⟩
  simp only [su3BasicCheck, Bool.and_eq_true, decide_eq_true_eq] at hbasic
  rcases hbasic with ⟨⟨⟨⟨⟨⟨hbN, hbD⟩, hx1M⟩, hx2M⟩, ha1⟩, ha2⟩, hlen2⟩
  simp only [su3TableCheck, Bool.and_eq_true] at htable
  rcases htable with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hws1, hws2⟩, herr1⟩, herr2⟩, hcs1⟩, hz2W⟩, hs00⟩, hs01⟩, hs11⟩, htri⟩
  set r := w.row
  set P := w.pMax
  set M1 := w.m1
  set M2 := w.m2
  set β : ℝ := (r.betaNum : ℝ) / (r.betaDen : ℝ)
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr hbN) (Nat.cast_pos.mpr hbD)
  have hβ_nn : 0 ≤ β := hβ_pos.le
  have hx1_eq : ((1 * r.betaNum : ℕ) : ℝ) / (3 * (r.betaDen : ℝ)) = β / 3 := by
    push_cast; dsimp [β]; ring
  have hx2_eq : ((2 * r.betaNum : ℕ) : ℝ) / (3 * (r.betaDen : ℝ)) = (2 * β) / 3 := by
    push_cast; dsimp [β]; ring
  have hx1 : (Fiv.ofRat (r.betaNum : ℤ) (3 * r.betaDen)).contains (β / 3) := by
    have heq : (r.betaNum : ℝ) / ((3 * r.betaDen : ℕ) : ℝ) = β / 3 := by
      push_cast; dsimp [β]; ring
    rw [← heq]; exact Fiv.ofRat_sound (r.betaNum : ℤ) (by omega)
  have hx2 :
      (Fiv.ofRat ((2 * r.betaNum : ℕ) : ℤ) (3 * r.betaDen)).contains ((2 * β) / 3) := by
    have heq : ((2 * r.betaNum : ℕ) : ℝ) / ((3 * r.betaDen : ℕ) : ℝ) = (2 * β) / 3 := by
      push_cast; dsimp [β]; ring
    rw [← heq]; exact Fiv.ofRat_sound _ (by omega)
  have hws1_s : ∀ n : ℤ, n.natAbs < (w.ws1.map (·.1)).length →
      ((w.ws1.map (·.1))[n.natAbs]?.getD Fiv.zero).contains (besselI n (β / 3)) := by
    have hx1' := hx1
    rw [← hx1_eq] at hx1'
    rw [← hx1_eq]
    exact besselList_map_sound hbD hx1' w.ws1 hws1
  have hws2_s : ∀ n : ℤ, n.natAbs < (w.ws2.map (·.1)).length →
      ((w.ws2.map (·.1))[n.natAbs]?.getD Fiv.zero).contains (besselI n ((2 * β) / 3)) := by
    have hx2' := hx2
    rw [← hx2_eq] at hx2'
    rw [← hx2_eq]
    exact besselList_map_sound hbD hx2' w.ws2 hws2
  have hx1M_real : β / 3 ≤ (M1 : ℝ) + 1 := by
    have hr : (r.betaNum : ℝ) ≤ 3 * (r.betaDen : ℝ) * ((M1 : ℝ) + 1) := by exact_mod_cast hx1M
    have hr' : (r.betaNum : ℝ) / (r.betaDen : ℝ) / 3 = (r.betaNum : ℝ) / (3 * (r.betaDen : ℝ)) := by
      ring
    dsimp [β]; rw [hr', div_le_iff₀ (by positivity)]; linarith
  have hx2M_real : (2 * β) / 3 ≤ (M2 : ℝ) + 1 := by
    have hr : 2 * (r.betaNum : ℝ) ≤ 3 * (r.betaDen : ℝ) * ((M2 : ℝ) + 1) := by exact_mod_cast hx2M
    have hr' : 2 * ((r.betaNum : ℝ) / (r.betaDen : ℝ)) / 3 =
        (2 * (r.betaNum : ℝ)) / (3 * (r.betaDen : ℝ)) := by ring
    dsimp [β]; rw [hr', div_le_iff₀ (by positivity)]; linarith
  have ha1_real : |((β / 3) / 2) ^ 2 / ((M1 : ℝ) + 1)| ≤ 8 := by
    have h1 := nat_div_sq_le_eight hbD ha1
    have hr' : (r.betaNum : ℝ) / (r.betaDen : ℝ) / 3 / 2 =
        (r.betaNum : ℝ) / (3 * (r.betaDen : ℝ)) / 2 := by ring
    dsimp [β]; rwa [hr']
  have ha2_real : |(((2 * β) / 3) / 2) ^ 2 / ((M2 : ℝ) + 1)| ≤ 8 := by
    have h2' := nat_div_sq_le_eight hbD ha2
    have hr' : 2 * ((r.betaNum : ℝ) / (r.betaDen : ℝ)) / 3 / 2 =
        (((2 * r.betaNum : ℕ) : ℝ) / (3 * (r.betaDen : ℝ))) / 2 := by push_cast; ring
    dsimp [β]; rwa [hr']
  have herr1_s : w.err1.contains ((96 / 7 : ℝ) * besselTailEnv M1 (β / 3) ^ 3) :=
    Fiv.encloses_sound (barsCreutzErrIv_sound M1 hx1 ha1_real) herr1
  have herr2_s : w.err2.contains ((96 / 7 : ℝ) * besselTailEnv M2 ((2 * β) / 3) ^ 3) :=
    Fiv.encloses_sound (barsCreutzErrIv_sound M2 hx2 ha2_real) herr2
  have hcs1_s := coeffListCheck_sound hws1_s hβ_nn hx1M_real herr1_s w.cs1 hcs1
  have hget_some : ∀ p q : ℕ, (lookupCoeff p q w.cs1).isSome = true →
      ((lookupCoeff p q w.cs1).getD Fiv.zero).contains (su3CharCoeff p q β) := by
    intro p q hs
    cases hlu : lookupCoeff p q w.cs1 with
    | none => simp [hlu] at hs
    | some v => simpa using hcs1_s p q v hlu
  have hz1 : ((lookupCoeff 0 0 w.cs1).getD Fiv.zero).contains (su3PlaqZ β) := by
    simpa [su3PlaqZ] using hget_some 0 0 hs00
  have hc10 : ((lookupCoeff 0 1 w.cs1).getD Fiv.zero).contains (su3CharCoeff 1 0 β) := by
    rw [su3CharCoeff_conj 1 0 β]
    exact hget_some 0 1 hs01
  have hc11 : ((lookupCoeff 1 1 w.cs1).getD Fiv.zero).contains (su3CharCoeff 1 1 β) :=
    hget_some 1 1 hs11
  have hz2 : w.z2W.contains (su3PlaqZ (2 * β)) := by
    have h2 : su3CharCoeff 0 0 (2 * β) = su3PlaqZ (2 * β) := rfl
    rw [← h2]
    have hlen2' : M2 + 0 + 0 + 3 < (w.ws2.map (·.1)).length := by
      rw [List.length_map]; omega
    exact Fiv.encloses_sound
      (su3CharCoeffIv_sound hws2_s hlen2' (by linarith) hx2M_real herr2_s) hz2W
  have htri_s : ∀ p q : ℕ, p + q ≤ max 1 P → p ≤ q →
      ((lookupCoeff p q w.cs1).getD Fiv.zero).contains (su3CharCoeff p q β) := by
    intro p q hpq hle
    by_cases hP0 : P = 0
    · have hp0 : p = 0 := by omega
      subst hp0
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl
      · simpa [su3PlaqZ] using hz1
      · rw [su3CharCoeff_conj 0 1 β]; exact hc10
    · have hpq' : p + q ≤ P := by omega
      have htri' : su3TriCovered w.cs1 P = true := htri
      unfold su3TriCovered at htri'
      have hall := List.all_eq_true.mp htri' p (List.mem_range.mpr (by omega))
      have hall2 := List.all_eq_true.mp hall q (List.mem_range.mpr (by omega))
      simp only [hle, ↓reduceIte] at hall2
      exact hget_some p q hall2
  exact ⟨hbN, hbD, hz1, hz1lo, hc10, hc11, hz2, htri_s⟩

theorem su3WitnessCheck_sound (w : SU3RowWitness) (hok : su3WitnessCheck w = true) :
    let r := w.row
    0 < r.betaNum ∧ 0 < r.betaDen ∧
      let β := (r.betaNum : ℝ) / (r.betaDen : ℝ)
      ((r.plaqZLo : ℝ) / 1000000 < su3PlaqZ β ∧ su3PlaqZ β < (r.plaqZHi : ℝ) / 1000000) ∧
      ((r.fundRatioLo : ℝ) / 1000000 < su3CharRatio 1 0 β ∧
        su3CharRatio 1 0 β < (r.fundRatioHi : ℝ) / 1000000) ∧
      ((r.fundTensionLo : ℝ) / 1000000 < su3StringTension 1 0 β ∧
        su3StringTension 1 0 β < (r.fundTensionHi : ℝ) / 1000000) ∧
      ((r.adjRatioLo : ℝ) / 1000000 < su3CharRatio 1 1 β ∧
        su3CharRatio 1 1 β < (r.adjRatioHi : ℝ) / 1000000) ∧
      ((r.adjTensionLo : ℝ) / 1000000 < su3StringTension 1 1 β ∧
        su3StringTension 1 1 β < (r.adjTensionHi : ℝ) / 1000000) ∧
      ((r.torusRatio4x4Lo : ℝ) / 1000000 < su3TorusRatio 16 β ∧
        su3TorusRatio 16 β < (r.torusRatio4x4Hi : ℝ) / 1000000) := by
  have henc := su3WitnessCheck_enclosures w hok
  rcases henc with ⟨hbN, hbD, hz1, hz1lo, hc10, hc11, hz2, htri_s⟩
  unfold su3WitnessCheck at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hwZ1⟩, hw10⟩, hw11⟩, hwTor⟩
  set r := w.row
  set P := w.pMax
  set β : ℝ := (r.betaNum : ℝ) / (r.betaDen : ℝ)
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr hbN) (Nat.cast_pos.mpr hbD)
  have hwZ1' := Fiv.inStrictWindow_sound hz1 (by decide : 0 < 1000000) hwZ1
  have h10 := su3RatioTensionCheck_sound irrepDim_one_zero hc10 hz1 hw10
  have h11 := su3RatioTensionCheck_sound irrepDim_one_one hc11 hz1 hw11
  have hpair := torusTriAcc_sound _ hz1 hz1lo P fun p q hpq hle =>
    htri_s p q (hpq.trans (le_max_right _ _)) hle
  have htor := su3TorusCheck_sound hβ_pos hz1 hz2 hpair.1 hpair.2 hwTor
  exact ⟨hbN, hbD, hwZ1', h10.1, h10.2, h11.1, h11.2, htor⟩

private theorem su3RowCheck_0 : su3WitnessCheck su3Witness0 = true := by decide +kernel
private theorem su3RowCheck_1 : su3WitnessCheck su3Witness1 = true := by decide +kernel
private theorem su3RowCheck_2 : su3WitnessCheck su3Witness2 = true := by decide +kernel
private theorem su3RowCheck_3 : su3WitnessCheck su3Witness3 = true := by decide +kernel
private theorem su3RowCheck_4 : su3WitnessCheck su3Witness4 = true := by decide +kernel
private theorem su3RowCheck_5 : su3WitnessCheck su3Witness5 = true := by decide +kernel
private theorem su3RowCheck_6 : su3WitnessCheck su3Witness6 = true := by decide +kernel
private theorem su3RowCheck_7 : su3WitnessCheck su3Witness7 = true := by decide +kernel
private theorem su3RowCheck_8 : su3WitnessCheck su3Witness8 = true := by decide +kernel

theorem su3Witnesses_check : su3Witnesses.all su3WitnessCheck = true := by
  simp [su3Witnesses, su3RowCheck_0, su3RowCheck_1, su3RowCheck_2, su3RowCheck_3,
    su3RowCheck_4, su3RowCheck_5, su3RowCheck_6, su3RowCheck_7, su3RowCheck_8]

/-- Kernel-checked numerical certificate proposition (`prop:su3-certificate`). -/
theorem prop_su3_certificate :
    su3EvaluatedRows.map (fun r => (r.betaNum, r.betaDen)) = su3AllowedCouplings ∧
      (su3DefaultCouplingNum, su3DefaultCouplingDen) ∈ su3AllowedCouplings ∧
      ∀ r ∈ su3EvaluatedRows,
        0 < r.betaNum ∧ 0 < r.betaDen ∧
          let β := (r.betaNum : ℝ) / (r.betaDen : ℝ)
          ((r.plaqZLo : ℝ) / 1000000 < su3PlaqZ β ∧ su3PlaqZ β < (r.plaqZHi : ℝ) / 1000000) ∧
          ((r.fundRatioLo : ℝ) / 1000000 < su3CharRatio 1 0 β ∧
            su3CharRatio 1 0 β < (r.fundRatioHi : ℝ) / 1000000) ∧
          ((r.fundTensionLo : ℝ) / 1000000 < su3StringTension 1 0 β ∧
            su3StringTension 1 0 β < (r.fundTensionHi : ℝ) / 1000000) ∧
          ((r.adjRatioLo : ℝ) / 1000000 < su3CharRatio 1 1 β ∧
            su3CharRatio 1 1 β < (r.adjRatioHi : ℝ) / 1000000) ∧
          ((r.adjTensionLo : ℝ) / 1000000 < su3StringTension 1 1 β ∧
            su3StringTension 1 1 β < (r.adjTensionHi : ℝ) / 1000000) ∧
          ((r.torusRatio4x4Lo : ℝ) / 1000000 < su3TorusRatio 16 β ∧
            su3TorusRatio 16 β < (r.torusRatio4x4Hi : ℝ) / 1000000) := by
  refine ⟨by decide, by decide, ?_⟩
  intro r hr
  unfold su3EvaluatedRows at hr
  rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
  exact su3WitnessCheck_sound w (List.all_eq_true.mp su3Witnesses_check w hw)

end

end BotgeAnalysisLean
