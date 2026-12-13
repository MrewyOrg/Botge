/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Continuum
public import BotgeAnalysisLean.SU3MigdalTorus
public import BotgeAnalysisLean.SU3Parseval

/-!
# Gelfand-Tsetlin Weight Bounds and Uniform Rescaled Weyl Box Estimates

Supports `BotgeAnalysisLean.SU3ContinuumTorus` with:
1. Summability of `exp (-t * C₂(p, q))` and `d_{p,q}⁻²` over `ℕ × ℕ`.
2. GT weight expansion `d_{p,q} - Re χ_{p,q}(θ) = ∑_{w ∈ gtFinset} (1 - cos(μ_w · θ))`,
   the Casimir second-moment identity `gt_second_moment_eq_casimir`, and Paley-Zygmund GT
   multiplicity lower bound `gtGood_card_ge`.
3. Uniform rescaled plaquette partition bounds `plaqz_rescaled_bounds` and uniform sub-box
   Weyl-Boltzmann lower bound `one_sub_su3CharRatio_box_lb`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

/-! ### Part A: Summability Helpers (`exp (-t C₂)` and `d_{p,q}⁻²`) -/

theorem irrepCasimir_ge_nat_sum (p q : ℕ) : (p : ℝ) + (q : ℝ) ≤ irrepCasimir p q := by
  unfold irrepCasimir
  have h1 : 0 ≤ (p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2 := by positivity
  push_cast
  linarith

theorem summable_ym2_torus_term {t : ℝ} (ht : 0 < t) :
    Summable (fun r : ℕ × ℕ => Real.exp (-t * irrepCasimir r.1 r.2)) := by
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => Real.exp (-t) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt
  have hprod : Summable (fun r : ℕ × ℕ => Real.exp (-t) ^ r.1 * Real.exp (-t) ^ r.2) :=
    hgeom.mul_of_nonneg hgeom (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun r => ?_) hprod
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hc := irrepCasimir_ge_nat_sum r.1 r.2
  nlinarith

theorem summable_inv_irrepDim_sq :
    Summable (fun r : ℕ × ℕ => ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹) := by
  have h1d : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    refine summable_of_sum_range_le (c := (2 : ℝ)) (fun _ => inv_nonneg.mpr (sq_nonneg _))
      fun N => ?_
    let t : ℕ → ℝ := fun k => (((k + 1 : ℕ) : ℝ))⁻¹
    have hpt : ∀ k : ℕ,
        (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 * (t k - t (k + 1)) := fun k => by
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      dsimp [t]
      rw [show k + 1 + 1 = k + 2 by omega]
      rw [show (((k + 1 : ℕ) : ℝ))⁻¹ - (((k + 2 : ℕ) : ℝ))⁻¹ =
          1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) by
        field_simp [hk1.ne', hk2.ne']; linarith]
      rw [mul_one_div, le_div_iff₀ (mul_pos hk1 hk2), inv_mul_le_iff₀ (pow_pos hk1 2)]
      rw [hcast]
      nlinarith [show (1 : ℝ) ≤ (k + 1 : ℕ) by exact_mod_cast (by omega : 1 ≤ k + 1)]
    have hsum_le : ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        ∑ k ∈ Finset.range N, 2 * (t k - t (k + 1)) :=
      Finset.sum_le_sum fun k _ => hpt k
    rw [← Finset.mul_sum, Finset.sum_range_sub' t N] at hsum_le
    have ht0 : t 0 = 1 := by simp [t]
    have htN : 0 ≤ t N := by positivity
    rw [ht0] at hsum_le
    linarith
  have hprod : Summable (fun r : ℕ × ℕ =>
      (((r.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (((r.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) hprod
  have h2 := two_mul_irrepDim r.1 r.2
  have hle_nat : (r.1 + 1) * (r.2 + 1) ≤ irrepDim r.1 r.2 := by
    have h2ge : 2 ≤ r.1 + r.2 + 2 := by omega
    have hmul := Nat.mul_le_mul_left ((r.1 + 1) * (r.2 + 1)) h2ge
    omega
  have hle_real : ((r.1 + 1 : ℕ) : ℝ) * ((r.2 + 1 : ℕ) : ℝ) ≤
      (irrepDim r.1 r.2 : ℝ) := by
    exact_mod_cast hle_nat
  have hpos : (0 : ℝ) < ((r.1 + 1 : ℕ) : ℝ) * ((r.2 + 1 : ℕ) : ℝ) := by positivity
  have hsq : (((r.1 + 1 : ℕ) : ℝ) * ((r.2 + 1 : ℕ) : ℝ)) ^ 2 ≤
      (irrepDim r.1 r.2 : ℝ) ^ 2 := by nlinarith
  have hinv := inv_anti₀ (pow_pos hpos 2) hsq
  calc
    ((irrepDim r.1 r.2 : ℝ) ^ 2)⁻¹
        ≤ ((((r.1 + 1 : ℕ) : ℝ) * ((r.2 + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := hinv
    _ = (((r.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (((r.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [mul_pow, mul_inv]

/-! ### Part B: Gelfand-Tsetlin Weight Identity, Casimir Second Moment, Multiplicity Bound -/

/-- Explicit finite set of Gelfand-Tsetlin index triples `(a, b, c)` for irrep `(p, q)`. -/
def gtFinset (p q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc q (p + q)).biUnion fun a =>
    (Finset.Icc 0 q).biUnion fun b =>
      (Finset.Icc b a).image (fun c => (a, b, c))

theorem mem_gtFinset {p q : ℕ} {w : ℕ × ℕ × ℕ} :
    w ∈ gtFinset p q ↔
      q ≤ w.1 ∧ w.1 ≤ p + q ∧ w.2.1 ≤ q ∧ w.2.1 ≤ w.2.2 ∧ w.2.2 ≤ w.1 := by
  simp only [gtFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    exact ⟨ha.1, ha.2, hb.2, hc.1, hc.2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨w.1, ⟨h1, h2⟩, w.2.1, ⟨Nat.zero_le _, h3⟩, w.2.2, ⟨h4, h5⟩, rfl⟩

theorem sum_gtFinset {α : Type*} [AddCommMonoid α] (p q : ℕ) (f : ℕ × ℕ × ℕ → α) :
    ∑ w ∈ gtFinset p q, f w =
      ∑ a ∈ Finset.Icc q (p + q), ∑ b ∈ Finset.Icc 0 q,
        ∑ c ∈ Finset.Icc b a, f (a, b, c) := by
  unfold gtFinset
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      exact Finset.sum_image fun _ _ _ _ h => by simpa using h
    · intro b₁ _ b₂ _ hb
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨c₁, _, rfl⟩
      rcases hx₂ with ⟨c₂, _, h⟩
      exact hb (congrArg (fun x => x.2.1) h).symm
  · intro a₁ _ a₂ _ ha
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨b₁, _, c₁, _, rfl⟩
    rcases hx₂ with ⟨b₂, _, c₂, _, h⟩
    exact ha (congrArg Prod.fst h).symm

/-- First Cartan weight component of GT triple `(a, b, c)`. -/
def gtMu1 (p q : ℕ) (w : ℕ × ℕ × ℕ) : ℝ :=
  (w.2.2 : ℝ) - ((p + 2 * q - w.1 - w.2.1 : ℕ) : ℝ)

/-- Second Cartan weight component of GT triple `(a, b, c)`. -/
def gtMu2 (p q : ℕ) (w : ℕ × ℕ × ℕ) : ℝ :=
  ((w.1 + w.2.1 - w.2.2 : ℕ) : ℝ) - ((p + 2 * q - w.1 - w.2.1 : ℕ) : ℝ)

/-- Weight phase `μ₁ θ₁ + μ₂ θ₂` on `T²`. -/
def gtPhase (p q : ℕ) (w : ℕ × ℕ × ℕ) (θ₁ θ₂ : ℝ) : ℝ :=
  gtMu1 p q w * θ₁ + gtMu2 p q w * θ₂

theorem abs_gtMu1_le (p q : ℕ) {w : ℕ × ℕ × ℕ} (hw : w ∈ gtFinset p q) :
    |gtMu1 p q w| ≤ (p + q : ℝ) := by
  rcases mem_gtFinset.mp hw with ⟨hq1, ha, hb, hbc, hca⟩
  unfold gtMu1
  have h1 : (w.2.2 : ℝ) ≤ (p + q : ℝ) := by exact_mod_cast (by omega : w.2.2 ≤ p + q)
  have h2 : ((p + 2 * q - w.1 - w.2.1 : ℕ) : ℝ) ≤ (p + q : ℝ) := by
    exact_mod_cast (by omega : p + 2 * q - w.1 - w.2.1 ≤ p + q)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) w.2.2,
    Nat.cast_nonneg (α := ℝ) (p + 2 * q - w.1 - w.2.1)]

theorem abs_gtMu2_le (p q : ℕ) {w : ℕ × ℕ × ℕ} (hw : w ∈ gtFinset p q) :
    |gtMu2 p q w| ≤ (p + q : ℝ) := by
  rcases mem_gtFinset.mp hw with ⟨hq1, ha, hb, hbc, hca⟩
  unfold gtMu2
  have h1 : ((w.1 + w.2.1 - w.2.2 : ℕ) : ℝ) ≤ (p + q : ℝ) := by
    exact_mod_cast (by omega : w.1 + w.2.1 - w.2.2 ≤ p + q)
  have h2 : ((p + 2 * q - w.1 - w.2.1 : ℕ) : ℝ) ≤ (p + q : ℝ) := by
    exact_mod_cast (by omega : p + 2 * q - w.1 - w.2.1 ≤ p + q)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (w.1 + w.2.1 - w.2.2),
    Nat.cast_nonneg (α := ℝ) (p + 2 * q - w.1 - w.2.1)]

theorem abs_gtPhase_le (p q : ℕ) {w : ℕ × ℕ × ℕ}
    (hw : w ∈ gtFinset p q) (θ₁ θ₂ : ℝ) :
    |gtPhase p q w θ₁ θ₂| ≤ (p + q : ℝ) * (|θ₁| + |θ₂|) := by
  unfold gtPhase
  have h1 := abs_gtMu1_le p q hw
  have h2 := abs_gtMu2_le p q hw
  calc
    |gtMu1 p q w * θ₁ + gtMu2 p q w * θ₂|
        ≤ |gtMu1 p q w * θ₁| + |gtMu2 p q w * θ₂| := abs_add_le _ _
    _ = |gtMu1 p q w| * |θ₁| + |gtMu2 p q w| * |θ₂| := by rw [abs_mul, abs_mul]
    _ ≤ (p + q : ℝ) * |θ₁| + (p + q : ℝ) * |θ₂| :=
        add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    _ = (p + q : ℝ) * (|θ₁| + |θ₂|) := by ring

private theorem su3Char_term_eq_exp {p q a b c : ℕ}
    (_ha₁ : q ≤ a) (ha₂ : a ≤ p + q) (hb : b ≤ q) (_hbc : b ≤ c)
    (hca : c ≤ a) (θ₁ θ₂ : ℝ) :
    Complex.exp (Complex.I * θ₁) ^ c *
        Complex.exp (Complex.I * θ₂) ^ (a + b - c) *
        Complex.exp (-Complex.I * (θ₁ + θ₂)) ^ (p + 2 * q - a - b) =
      Complex.exp (((gtPhase p q (a, b, c) θ₁ θ₂ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold gtPhase gtMu1 gtMu2
  have h_abc : ((a + b - c : ℕ) : ℂ) = (a : ℂ) + (b : ℂ) - (c : ℂ) := by
    have hle : c ≤ a + b := by omega
    exact_mod_cast (Nat.cast_sub hle : ((a + b - c : ℕ) : ℝ) = (a + b : ℕ) - c)
  have h_pq : ((p + 2 * q - a - b : ℕ) : ℂ) =
      (p : ℂ) + 2 * (q : ℂ) - (a : ℂ) - (b : ℂ) := by
    have h1 : a + b ≤ p + 2 * q := by omega
    have h2 : p + 2 * q - a - b = p + 2 * q - (a + b) := by omega
    rw [h2, Nat.cast_sub h1]
    push_cast
    ring
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast]
  rw [h_abc, h_pq]
  ring

theorem su3Char_eq_sum_gtFinset (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3Char p q θ₁ θ₂ =
      ∑ w ∈ gtFinset p q,
        Complex.exp (((gtPhase p q w θ₁ θ₂ : ℝ) : ℂ) * Complex.I) := by
  unfold su3Char gtChar
  rw [sum_gtFinset]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_Icc] at ha hb hc
  exact su3Char_term_eq_exp ha.1 ha.2 hb.2 hc.1 hc.2 θ₁ θ₂

theorem card_gtFinset (p q : ℕ) : (gtFinset p q).card = irrepDim p q := by
  have h0 := congrArg Complex.re (su3Char_eq_sum_gtFinset p q 0 0)
  rw [su3Char_zero p q, Complex.natCast_re, Complex.re_sum] at h0
  have hones : ∀ w ∈ gtFinset p q,
      (Complex.exp (((gtPhase p q w 0 0 : ℝ) : ℂ) * Complex.I)).re = 1 := fun w _ => by
    unfold gtPhase
    simp
  rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one] at h0
  exact_mod_cast h0.symm

theorem irrepDim_sub_su3Char_re_eq_gt_sum (p q : ℕ) (θ₁ θ₂ : ℝ) :
    (irrepDim p q : ℝ) - (su3Char p q θ₁ θ₂).re =
      ∑ w ∈ gtFinset p q, (1 - Real.cos (gtPhase p q w θ₁ θ₂)) := by
  have hre := congrArg Complex.re (su3Char_eq_sum_gtFinset p q θ₁ θ₂)
  rw [Complex.re_sum] at hre
  have hcard : (irrepDim p q : ℝ) = ∑ _w ∈ gtFinset p q, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_gtFinset]
  rw [hre, hcard, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Complex.exp_ofReal_mul_I_re]

theorem gt_second_moment_eq_casimir (p q : ℕ) (θ₁ θ₂ : ℝ) :
    ∑ w ∈ gtFinset p q, gtPhase p q w θ₁ θ₂ ^ 2 =
      ((irrepDim p q : ℝ) * irrepCasimir p q / 2) * su3QuadForm θ₁ θ₂ := by
  let f : ℝ → ℝ := fun s =>
    ((irrepDim p q : ℝ) - (su3Char p q (s * θ₁) (s * θ₂)).re) / s ^ 2
  have hf_chi : Filter.Tendsto f (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (nhds (((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂)) := by
    rcases su3Char_small_angle p q with ⟨M, _, hM⟩
    let C : ℝ := M * (|θ₁| + |θ₂|) ^ 3
    have hzero : Filter.Tendsto (fun s : ℝ => C * |s|)
        (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds 0) := by
      have hc : Filter.Tendsto (fun s : ℝ => C * |s|) (nhds (0 : ℝ)) (nhds (C * |(0 : ℝ)|)) :=
        tendsto_const_nhds.mul continuous_abs.continuousAt
      rw [abs_zero, mul_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    refine eventually_nhdsWithin_of_forall fun s hs => ?_
    have hs_ne : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
    have hs2_pos : 0 < s ^ 2 := sq_pos_iff.mpr hs_ne
    have hm := hM (s * θ₁) (s * θ₂)
    have hm_re : |(su3Char p q (s * θ₁) (s * θ₂)).re - ((irrepDim p q : ℝ) -
        ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm (s * θ₁) (s * θ₂))| ≤
        M * (|s * θ₁| + |s * θ₂|) ^ 3 := by
      have h1 := Complex.abs_re_le_norm (su3Char p q (s * θ₁) (s * θ₂) -
        (((irrepDim p q : ℝ) - ((irrepDim p q : ℝ) * irrepCasimir p q / 4) *
          su3QuadForm (s * θ₁) (s * θ₂) : ℝ) : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at h1
      exact h1.trans hm
    have hid : f s - ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂ =
        -(((su3Char p q (s * θ₁) (s * θ₂)).re - ((irrepDim p q : ℝ) -
          ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm (s * θ₁) (s * θ₂))) /
          s ^ 2) := by
      dsimp [f]
      rw [su3QuadForm_scale]
      field_simp [hs_ne]
      ring
    rw [Real.norm_eq_abs, hid, abs_neg, abs_div, abs_of_pos hs2_pos]
    have hcube : (|s * θ₁| + |s * θ₂|) ^ 3 = |s| ^ 3 * (|θ₁| + |θ₂|) ^ 3 := by
      rw [abs_mul, abs_mul,
        show |s| * |θ₁| + |s| * |θ₂| = |s| * (|θ₁| + |θ₂|) by ring, mul_pow]
    calc
      |(su3Char p q (s * θ₁) (s * θ₂)).re - ((irrepDim p q : ℝ) -
          ((irrepDim p q : ℝ) * irrepCasimir p q / 4) *
            su3QuadForm (s * θ₁) (s * θ₂))| / s ^ 2
          ≤ (M * (|s * θ₁| + |s * θ₂|) ^ 3) / s ^ 2 :=
            div_le_div_of_nonneg_right hm_re hs2_pos.le
      _ = C * |s| := by
            rw [hcube, ← sq_abs s]
            dsimp [C]
            have has_ne : |s| ≠ 0 := abs_ne_zero.mpr hs_ne
            field_simp [has_ne]
  have hf_gt : Filter.Tendsto f (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (nhds ((1 / 2 : ℝ) * ∑ w ∈ gtFinset p q, gtPhase p q w θ₁ θ₂ ^ 2)) := by
    let D : ℝ := ∑ w ∈ gtFinset p q, 3 * |gtPhase p q w θ₁ θ₂| ^ 3
    have hzero : Filter.Tendsto (fun s : ℝ => D * |s|)
        (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds 0) := by
      have hc : Filter.Tendsto (fun s : ℝ => D * |s|) (nhds (0 : ℝ)) (nhds (D * |(0 : ℝ)|)) :=
        tendsto_const_nhds.mul continuous_abs.continuousAt
      rw [abs_zero, mul_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    refine eventually_nhdsWithin_of_forall fun s hs => ?_
    have hs_ne : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
    have hs2_pos : 0 < s ^ 2 := sq_pos_iff.mpr hs_ne
    have hphase : ∀ w, gtPhase p q w (s * θ₁) (s * θ₂) =
        s * gtPhase p q w θ₁ θ₂ := fun w => by
      unfold gtPhase; ring
    have hdiff : f s - (1 / 2 : ℝ) * ∑ w ∈ gtFinset p q, gtPhase p q w θ₁ θ₂ ^ 2 =
        ∑ w ∈ gtFinset p q,
          (1 - Real.cos (s * gtPhase p q w θ₁ θ₂) - (s * gtPhase p q w θ₁ θ₂) ^ 2 / 2) /
            s ^ 2 := by
      dsimp [f]
      rw [irrepDim_sub_su3Char_re_eq_gt_sum, Finset.sum_div, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hphase]
      field_simp [hs_ne]
    rw [Real.norm_eq_abs, hdiff]
    calc
      |∑ w ∈ gtFinset p q,
          (1 - Real.cos (s * gtPhase p q w θ₁ θ₂) - (s * gtPhase p q w θ₁ θ₂) ^ 2 / 2) /
            s ^ 2|
          ≤ ∑ w ∈ gtFinset p q,
              |(1 - Real.cos (s * gtPhase p q w θ₁ θ₂) -
                  (s * gtPhase p q w θ₁ θ₂) ^ 2 / 2) /
                s ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ gtFinset p q, (3 * |gtPhase p q w θ₁ θ₂| ^ 3) * |s| := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [abs_div, abs_of_pos hs2_pos, show 1 - Real.cos (s * gtPhase p q w θ₁ θ₂) -
              (s * gtPhase p q w θ₁ θ₂) ^ 2 / 2 =
              -(Real.cos (s * gtPhase p q w θ₁ θ₂) -
                  (1 - (s * gtPhase p q w θ₁ θ₂) ^ 2 / 2))
              by ring, abs_neg]
            have hb := abs_cos_sub_quad_le (s * gtPhase p q w θ₁ θ₂)
            have has_ne : |s| ≠ 0 := abs_ne_zero.mpr hs_ne
            calc
              |Real.cos (s * gtPhase p q w θ₁ θ₂) -
                  (1 - (s * gtPhase p q w θ₁ θ₂) ^ 2 / 2)| /
                  s ^ 2
                  ≤ (3 * |s * gtPhase p q w θ₁ θ₂| ^ 3) / s ^ 2 :=
                    div_le_div_of_nonneg_right hb hs2_pos.le
              _ = (3 * |gtPhase p q w θ₁ θ₂| ^ 3) * |s| := by
                    rw [abs_mul, mul_pow, ← sq_abs s]
                    field_simp [has_ne]
      _ = D * |s| := (Finset.sum_mul _ _ _).symm
  have heq := tendsto_nhds_unique hf_gt hf_chi
  linarith

theorem irrepCasimir_ge_sq_div_four (p q : ℕ) :
    ((p + q : ℝ) ^ 2) / 4 ≤ irrepCasimir p q := by
  unfold irrepCasimir
  push_cast
  nlinarith [sq_nonneg ((p : ℝ) - (q : ℝ)),
    Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]

/-- GT weights whose `μ₂` magnitude is at least `(p + q) / 4`. -/
noncomputable def gtGood (p q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (gtFinset p q).filter fun w => ((p + q : ℕ) : ℝ) / 4 ≤ |gtMu2 p q w|

theorem gtGood_card_ge (p q : ℕ) (hpq : 1 ≤ p + q) :
    (irrepDim p q : ℝ) / 16 ≤ ((gtGood p q).card : ℝ) := by
  have hmom := gt_second_moment_eq_casimir p q 0 1
  have hq : su3QuadForm 0 1 = 1 := by unfold su3QuadForm; ring
  have hph : ∀ w, gtPhase p q w 0 1 = gtMu2 p q w := fun w => by unfold gtPhase; ring
  simp_rw [hph, hq, mul_one] at hmom
  have hN_ge : (irrepDim p q : ℝ) * ((p + q : ℕ) : ℝ) ^ 2 / 8 ≤
      ∑ w ∈ gtFinset p q, gtMu2 p q w ^ 2 := by
    rw [hmom]
    have hcas := irrepCasimir_ge_sq_div_four p q
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (irrepDim p q)]
  let bad := (gtFinset p q).filter fun w => ¬(((p + q : ℕ) : ℝ) / 4 ≤ |gtMu2 p q w|)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (gtFinset p q)
    (fun w => ((p + q : ℕ) : ℝ) / 4 ≤ |gtMu2 p q w|) (fun w => gtMu2 p q w ^ 2)).symm
  have hgood_ub : ∑ w ∈ gtGood p q, gtMu2 p q w ^ 2 ≤
      ((gtGood p q).card : ℝ) * ((p + q : ℕ) : ℝ) ^ 2 := by
    calc
      ∑ w ∈ gtGood p q, gtMu2 p q w ^ 2
          ≤ ∑ _w ∈ gtGood p q, ((p + q : ℕ) : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hw0 := (Finset.mem_filter.mp hw).1
            rw [← sq_abs (gtMu2 p q w)]
            have habs : |gtMu2 p q w| ≤ ((p + q : ℕ) : ℝ) := by
              simpa using abs_gtMu2_le p q hw0
            exact sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg (gtMu2 p q w)),
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (p + q))]; exact habs)
      _ = ((gtGood p q).card : ℝ) * ((p + q : ℕ) : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hbad_ub : ∑ w ∈ bad, gtMu2 p q w ^ 2 ≤
      (irrepDim p q : ℝ) * (((p + q : ℕ) : ℝ) ^ 2 / 16) := by
    have hbad_card : (bad.card : ℝ) ≤ (irrepDim p q : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_gtFinset p q)
    calc
      ∑ w ∈ bad, gtMu2 p q w ^ 2
          ≤ ∑ _w ∈ bad, (((p + q : ℕ) : ℝ) ^ 2 / 16) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hnot : |gtMu2 p q w| < ((p + q : ℕ) : ℝ) / 4 :=
              not_le.mp (Finset.mem_filter.mp hw).2
            rw [← sq_abs (gtMu2 p q w)]
            nlinarith [abs_nonneg (gtMu2 p q w)]
      _ = (bad.card : ℝ) * (((p + q : ℕ) : ℝ) ^ 2 / 16) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (irrepDim p q : ℝ) * (((p + q : ℕ) : ℝ) ^ 2 / 16) :=
            mul_le_mul_of_nonneg_right hbad_card (by positivity)
  have hN2_pos : (0 : ℝ) < ((p + q : ℕ) : ℝ) ^ 2 := by
    have hpq_pos : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast hpq
    positivity
  have hcomb : (irrepDim p q : ℝ) * ((p + q : ℕ) : ℝ) ^ 2 / 16 ≤
      ((gtGood p q).card : ℝ) * ((p + q : ℕ) : ℝ) ^ 2 := by
    dsimp [gtGood, bad] at hsplit hgood_ub hbad_ub ⊢
    linarith
  nlinarith

/-! ### Part C: Uniform Rescaled Plaquette Bounds & Box Integral Lower Bound -/

theorem one_sub_su3CharRatio_eq_real (p q : ℕ) (β : ℝ) :
    1 - su3CharRatio p q β =
      (su3PlaqZ β)⁻¹ * (6 * (2 * Real.pi) ^ 2)⁻¹ *
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) *
            (1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ)) := by
  have hz_ne : su3PlaqZ β ≠ 0 := (su3PlaqZ_pos β).ne'
  have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  have hc0 : su3PlaqZ β = (6 * (2 * Real.pi) ^ 2)⁻¹ *
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) := by
    have h := su3CharCoeff_eq_real_weyl 0 0 β
    simp only [su3Char_zero_zero, Complex.one_re, mul_one] at h
    exact h
  let g0 : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
    su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)
  have hg0_u : Continuous (Function.uncurry g0) :=
    continuous_su3VandermondeSq.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace))
  have hc1_u : Continuous (Function.uncurry fun θ₁ θ₂ =>
      g0 θ₁ θ₂ * (su3Char p q θ₁ θ₂).re) :=
    hg0_u.mul (Complex.continuous_re.comp (continuous_su3Char p q))
  have hsub : su3PlaqZ β - su3CharCoeff p q β / (irrepDim p q : ℝ) =
      (6 * (2 * Real.pi) ^ 2)⁻¹ *
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          g0 θ₁ θ₂ * (1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ)) := by
    rw [hc0, su3CharCoeff_eq_real_weyl p q β,
      show ∀ A B : ℝ, (6 * (2 * Real.pi) ^ 2)⁻¹ * A -
        ((6 * (2 * Real.pi) ^ 2)⁻¹ * B) / (irrepDim p q : ℝ) =
        (6 * (2 * Real.pi) ^ 2)⁻¹ * (A - (irrepDim p q : ℝ)⁻¹ * B) by intro A B; ring]
    congr 1
    have hi0 : Continuous (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi, g0 θ₁ θ₂) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hg0_u (-Real.pi) Real.pi
    have hi1 : Continuous (fun θ₁ : ℝ =>
        ∫ θ₂ in (-Real.pi)..Real.pi, g0 θ₁ θ₂ * (su3Char p q θ₁ θ₂).re) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc1_u (-Real.pi) Real.pi
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun θ₁ _ => ?_
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun θ₂ _ => ?_
        dsimp [g0]; ring
      · exact (hg0_u.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      · exact ((hc1_u.comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable _ _).const_mul _
    · exact hi0.intervalIntegrable _ _
    · exact (hi1.intervalIntegrable _ _).const_mul _
  have hratio : 1 - su3CharRatio p q β =
      (su3PlaqZ β)⁻¹ * (su3PlaqZ β - su3CharCoeff p q β / (irrepDim p q : ℝ)) := by
    unfold su3CharRatio
    field_simp [hz_ne, hd_pos.ne']
  rw [hratio, hsub, mul_assoc]

theorem three_sub_su3CosTrace_le_su3QuadForm (θ₁ θ₂ : ℝ) :
    3 - su3CosTrace θ₁ θ₂ ≤ su3QuadForm θ₁ θ₂ := by
  have h1c : ∀ x : ℝ, 1 - Real.cos x ≤ x ^ 2 / 2 := fun x => by
    have h2m := Real.cos_two_mul (x / 2)
    have hsq := Real.cos_sq' (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h2m
    have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    have hsq_s : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
      exact sq_le_sq.mpr (by simpa [abs_abs] using hs)
    linarith
  unfold su3CosTrace su3QuadForm
  have h1 := h1c θ₁
  have h2 := h1c θ₂
  have h3 := h1c (θ₁ + θ₂)
  linarith

private theorem abs_sin_ge_two_div_pi {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    (2 / Real.pi) * |x| ≤ |Real.sin x| := by
  have hj := Real.mul_le_sin (abs_nonneg x) hx
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0] at hj ⊢
    exact hj.trans (le_abs_self _)
  · have hn : x ≤ 0 := (not_le.mp hx0).le
    rw [abs_of_nonpos hn] at hj ⊢
    rw [Real.sin_neg] at hj
    exact hj.trans (neg_le_abs _)

private theorem rescaled_density_lower_bound {β u₁ u₂ : ℝ} (hβ : 1 ≤ β)
    (hu₁ : |u₁| ≤ 1) (hu₂ : |u₂| ≤ 1) :
    (2 / Real.pi) ^ 6 * su3Sextic u₁ u₂ ≤
        β ^ 3 * su3VandermondeSq (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) ∧
      Real.exp (-1) ≤
        Real.exp ((β / 3) * (su3CosTrace (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) - 3)) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hrt_ge1 : 1 ≤ Real.sqrt β := by simpa using Real.sqrt_le_sqrt hβ
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ_pos.le
  have hsin_sq_lb : ∀ k : ℝ, |k| ≤ 3 / 2 →
      (2 / Real.pi) ^ 2 * k ^ 2 / β ≤ Real.sin (k / Real.sqrt β) ^ 2 := fun k hk => by
    have hkr : |k / Real.sqrt β| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos hrt_pos]
      have hdiv : |k| / Real.sqrt β ≤ |k| := div_le_self (abs_nonneg k) hrt_ge1
      have hpi : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
      linarith
    have hsin := abs_sin_ge_two_div_pi hkr
    have hnn : 0 ≤ (2 / Real.pi) * |k / Real.sqrt β| := by positivity
    have hsq_le : ((2 / Real.pi) * |k / Real.sqrt β|) ^ 2 ≤ Real.sin (k / Real.sqrt β) ^ 2 := by
      rw [← sq_abs (Real.sin (k / Real.sqrt β))]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn, abs_abs]; exact hsin)
    have heq : ((2 / Real.pi) * |k / Real.sqrt β|) ^ 2 = (2 / Real.pi) ^ 2 * k ^ 2 / β := by
      rw [mul_pow, sq_abs, div_pow k (Real.sqrt β) 2, hsq]
      ring
    linarith
  have h1 : (2 / Real.pi) ^ 2 * ((u₁ - u₂) / 2) ^ 2 / β ≤
      Real.sin ((u₁ / Real.sqrt β - u₂ / Real.sqrt β) / 2) ^ 2 := by
    rw [show (u₁ / Real.sqrt β - u₂ / Real.sqrt β) / 2 =
        ((u₁ - u₂) / 2) / Real.sqrt β by ring]
    exact hsin_sq_lb ((u₁ - u₂) / 2) (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub u₁ u₂])
  have h2 : (2 / Real.pi) ^ 2 * ((2 * u₂ + u₁) / 2) ^ 2 / β ≤
      Real.sin ((2 * (u₂ / Real.sqrt β) + u₁ / Real.sqrt β) / 2) ^ 2 := by
    rw [show (2 * (u₂ / Real.sqrt β) + u₁ / Real.sqrt β) / 2 =
      ((2 * u₂ + u₁) / 2) / Real.sqrt β by ring]
    exact hsin_sq_lb ((2 * u₂ + u₁) / 2) (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri : |2 * u₂ + u₁| ≤ 2 * |u₂| + |u₁| := by
        calc
          |2 * u₂ + u₁| ≤ |2 * u₂| + |u₁| := abs_add_le _ _
          _ = 2 * |u₂| + |u₁| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith)
  have h3 : (2 / Real.pi) ^ 2 * ((2 * u₁ + u₂) / 2) ^ 2 / β ≤
      Real.sin ((2 * (u₁ / Real.sqrt β) + u₂ / Real.sqrt β) / 2) ^ 2 := by
    rw [show (2 * (u₁ / Real.sqrt β) + u₂ / Real.sqrt β) / 2 =
      ((2 * u₁ + u₂) / 2) / Real.sqrt β by ring]
    exact hsin_sq_lb ((2 * u₁ + u₂) / 2) (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri : |2 * u₁ + u₂| ≤ 2 * |u₁| + |u₂| := by
        calc
          |2 * u₁ + u₂| ≤ |2 * u₁| + |u₂| := abs_add_le _ _
          _ = 2 * |u₁| + |u₂| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith)
  have hmul12 :
      ((2 / Real.pi) ^ 2 * ((u₁ - u₂) / 2) ^ 2 / β) *
        ((2 / Real.pi) ^ 2 * ((2 * u₂ + u₁) / 2) ^ 2 / β) ≤
      Real.sin ((u₁ / Real.sqrt β - u₂ / Real.sqrt β) / 2) ^ 2 *
        Real.sin ((2 * (u₂ / Real.sqrt β) + u₁ / Real.sqrt β) / 2) ^ 2 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have hmul123 :
      ((2 / Real.pi) ^ 2 * ((u₁ - u₂) / 2) ^ 2 / β) *
        ((2 / Real.pi) ^ 2 * ((2 * u₂ + u₁) / 2) ^ 2 / β) *
        ((2 / Real.pi) ^ 2 * ((2 * u₁ + u₂) / 2) ^ 2 / β) ≤
      Real.sin ((u₁ / Real.sqrt β - u₂ / Real.sqrt β) / 2) ^ 2 *
        Real.sin ((2 * (u₂ / Real.sqrt β) + u₁ / Real.sqrt β) / 2) ^ 2 *
        Real.sin ((2 * (u₁ / Real.sqrt β) + u₂ / Real.sqrt β) / 2) ^ 2 :=
    mul_le_mul hmul12 h3 (by positivity) (by positivity)
  have hV_lb : (2 / Real.pi) ^ 6 * su3Sextic u₁ u₂ ≤
      β ^ 3 * su3VandermondeSq (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) := by
    have hmul64 := mul_le_mul_of_nonneg_left hmul123 (by positivity : (0 : ℝ) ≤ 64 * β ^ 3)
    have h64_lhs : (64 * β ^ 3) * (((2 / Real.pi) ^ 2 * ((u₁ - u₂) / 2) ^ 2 / β) *
        ((2 / Real.pi) ^ 2 * ((2 * u₂ + u₁) / 2) ^ 2 / β) *
        ((2 / Real.pi) ^ 2 * ((2 * u₁ + u₂) / 2) ^ 2 / β)) =
        (2 / Real.pi) ^ 6 * su3Sextic u₁ u₂ := by
      unfold su3Sextic
      field_simp [hβ_pos.ne']
      ring
    have h64_rhs : (64 * β ^ 3) *
        (Real.sin ((u₁ / Real.sqrt β - u₂ / Real.sqrt β) / 2) ^ 2 *
          Real.sin ((2 * (u₂ / Real.sqrt β) + u₁ / Real.sqrt β) / 2) ^ 2 *
          Real.sin ((2 * (u₁ / Real.sqrt β) + u₂ / Real.sqrt β) / 2) ^ 2) =
        β ^ 3 * su3VandermondeSq (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) := by
      unfold su3VandermondeSq
      ring
    linarith
  refine ⟨hV_lb, Real.exp_le_exp.mpr ?_⟩
  have htr := three_sub_su3CosTrace_le_su3QuadForm (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)
  have hq_sc : β * su3QuadForm (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) =
      su3QuadForm u₁ u₂ := by
    rw [show u₁ / Real.sqrt β = (Real.sqrt β)⁻¹ * u₁ by ring,
      show u₂ / Real.sqrt β = (Real.sqrt β)⁻¹ * u₂ by ring,
      su3QuadForm_scale, inv_pow, hsq]
    field_simp [hβ_pos.ne']
  have hq_le3 : su3QuadForm u₁ u₂ ≤ 3 := by
    unfold su3QuadForm
    have hu1_sq : u₁ ^ 2 ≤ 1 := by rw [← sq_abs u₁]; nlinarith [abs_nonneg u₁]
    have hu2_sq : u₂ ^ 2 ≤ 1 := by rw [← sq_abs u₂]; nlinarith [abs_nonneg u₂]
    have hu12 : |u₁ * u₂| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg u₁, abs_nonneg u₂]
    linarith [(abs_le.mp hu12).2]
  have hmul : (β / 3) * (3 - su3CosTrace (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)) ≤ 1 := by
    calc
      (β / 3) * (3 - su3CosTrace (u₁ / Real.sqrt β) (u₂ / Real.sqrt β))
          ≤ (β / 3) * su3QuadForm (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) :=
            mul_le_mul_of_nonneg_left htr (by positivity)
      _ = su3QuadForm u₁ u₂ / 3 := by rw [← hq_sc]; ring
      _ ≤ 1 := by linarith
  linarith

theorem plaqz_rescaled_bounds :
    ∃ β₀ mZ MZ : ℝ, 1 ≤ β₀ ∧ 0 < mZ ∧ 0 < MZ ∧ ∀ {β : ℝ}, β₀ ≤ β →
      mZ ≤ β ^ 4 * (Real.exp (-β) * su3PlaqZ β) ∧
      β ^ 4 * (Real.exp (-β) * su3PlaqZ β) ≤ MZ := by
  let L0 : ℝ := (6 * (2 * Real.pi) ^ 2)⁻¹ * su3GaussI0 (1 / 3)
  have hL0 : 0 < L0 := mul_pos (by positivity) (su3GaussI0_pos (by norm_num))
  have hball := Metric.tendsto_atTop.mp tendsto_su3PlaqZ_rescaled (L0 / 2) (half_pos hL0)
  rcases hball with ⟨β₁, hβ₁⟩
  refine ⟨max 1 β₁, L0 / 2, 3 * L0 / 2, le_max_left _ _, by linarith, by linarith,
    fun hβ => ?_⟩
  have hd := hβ₁ _ (le_trans (le_max_right _ _) hβ)
  rw [Real.dist_eq, abs_lt] at hd
  exact ⟨by linarith, by linarith⟩

theorem one_sub_su3CharRatio_box_lb
    {β M : ℝ} (hβ1 : 1 ≤ β)
    (hM : β ^ 4 * (Real.exp (-β) * su3PlaqZ β) ≤ M) (hMp : 0 < M)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : -1 ≤ a) (hb : b ≤ 1) (hc : -1 ≤ c) (hd : d ≤ 1) (p q : ℕ) :
    ((6 * (2 * Real.pi) ^ 2)⁻¹ * (2 / Real.pi) ^ 6 * Real.exp (-1) / M) *
        ∫ u₁ in a..b, ∫ u₂ in c..d, su3Sextic u₁ u₂ *
          (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
            (irrepDim p q : ℝ)) ≤
      1 - su3CharRatio p q β := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hrt_ge1 : 1 ≤ Real.sqrt β := by simpa using Real.sqrt_le_sqrt hβ1
  have hpi3 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  have hexp_pos : 0 < Real.exp (-β) := Real.exp_pos _
  have hz_pos : 0 < su3PlaqZ β := su3PlaqZ_pos β
  let g : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
    su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) *
      (1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ))
  have hg_u : Continuous (Function.uncurry g) :=
    (continuous_su3VandermondeSq.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_su3CosTrace))).mul
      (continuous_const.sub ((Complex.continuous_re.comp (continuous_su3Char p q)).div_const _))
  have hg_nn : ∀ θ₁ θ₂ : ℝ, 0 ≤ g θ₁ θ₂ := fun θ₁ θ₂ => by
    dsimp [g]
    have hre : (su3Char p q θ₁ θ₂).re ≤ (irrepDim p q : ℝ) :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_su3Char_le p q θ₁ θ₂))
    have h1 : 0 ≤ 1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ) := by
      have hdiv : (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ) ≤ 1 := by
        rw [div_le_one hd_pos]; exact hre
      linarith
    exact mul_nonneg (mul_nonneg (su3VandermondeSq_nonneg _ _) (Real.exp_pos _).le) h1
  have hdiv_neg1 : (-1 : ℝ) ≤ -1 / Real.sqrt β := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_self zero_le_one hrt_ge1
  have hdiv_pos1 : 1 / Real.sqrt β ≤ 1 := div_le_self zero_le_one hrt_ge1
  have hlo₁ : -Real.pi ≤ a / Real.sqrt β := by
    have := div_le_div_of_nonneg_right ha hrt_pos.le
    linarith
  have hhi₁ : b / Real.sqrt β ≤ Real.pi := by
    have := div_le_div_of_nonneg_right hb hrt_pos.le
    linarith
  have hlo₂ : -Real.pi ≤ c / Real.sqrt β := by
    have := div_le_div_of_nonneg_right hc hrt_pos.le
    linarith
  have hhi₂ : d / Real.sqrt β ≤ Real.pi := by
    have := div_le_div_of_nonneg_right hd hrt_pos.le
    linarith
  have hab_s : a / Real.sqrt β ≤ b / Real.sqrt β := div_le_div_of_nonneg_right hab hrt_pos.le
  have hcd_s : c / Real.sqrt β ≤ d / Real.sqrt β := div_le_div_of_nonneg_right hcd hrt_pos.le
  have hmono :
      ∫ θ₁ in (a / Real.sqrt β)..(b / Real.sqrt β),
        ∫ θ₂ in (c / Real.sqrt β)..(d / Real.sqrt β), g θ₁ θ₂ ≤
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, g θ₁ θ₂ := by
    have hinner : ∀ θ₁ : ℝ,
        ∫ θ₂ in (c / Real.sqrt β)..(d / Real.sqrt β), g θ₁ θ₂ ≤
          ∫ θ₂ in (-Real.pi)..Real.pi, g θ₁ θ₂ := fun θ₁ => by
      rw [intervalIntegral.integral_of_le hcd_s,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      exact integral_mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc hlo₂ hhi₂) le_rfl)
        (Filter.Eventually.of_forall fun θ₂ => hg_nn θ₁ θ₂)
        ((hg_u.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc)
    have hcont_sub : Continuous (fun θ₁ : ℝ =>
        ∫ θ₂ in (c / Real.sqrt β)..(d / Real.sqrt β), g θ₁ θ₂) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hg_u (c / Real.sqrt β) (d / Real.sqrt β)
    have hcont_full : Continuous
        (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi, g θ₁ θ₂) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hg_u (-Real.pi) Real.pi
    have hmono1 :
        ∫ θ₁ in (a / Real.sqrt β)..(b / Real.sqrt β),
          ∫ θ₂ in (c / Real.sqrt β)..(d / Real.sqrt β), g θ₁ θ₂ ≤
        ∫ θ₁ in (-Real.pi)..Real.pi,
          ∫ θ₂ in (c / Real.sqrt β)..(d / Real.sqrt β), g θ₁ θ₂ := by
      rw [intervalIntegral.integral_of_le hab_s,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      exact integral_mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc hlo₁ hhi₁) le_rfl)
        (Filter.Eventually.of_forall fun θ₁ =>
          intervalIntegral.integral_nonneg hcd_s fun θ₂ _ => hg_nn θ₁ θ₂)
        hcont_sub.integrableOn_Ioc
    have hmono2 :
        ∫ θ₁ in (-Real.pi)..Real.pi,
          ∫ θ₂ in (c / Real.sqrt β)..(d / Real.sqrt β), g θ₁ θ₂ ≤
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, g θ₁ θ₂ :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hcont_sub.intervalIntegrable _ _) (hcont_full.intervalIntegrable _ _)
        fun θ₁ _ => hinner θ₁
    exact hmono1.trans hmono2
  have hcomp :
      ∫ θ₁ in (a / Real.sqrt β)..(b / Real.sqrt β),
        ∫ θ₂ in (c / Real.sqrt β)..(d / Real.sqrt β), g θ₁ θ₂ =
      β⁻¹ * ∫ u₁ in a..b, ∫ u₂ in c..d,
        g (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) := by
    have hin : ∀ θ₁ : ℝ,
        ∫ θ₂ in (c / Real.sqrt β)..(d / Real.sqrt β), g θ₁ θ₂ =
          (Real.sqrt β)⁻¹ * ∫ u₂ in c..d, g θ₁ (u₂ / Real.sqrt β) := fun θ₁ => by
      have hc := intervalIntegral.integral_comp_div (g θ₁) hrt_pos.ne' (a := c) (b := d)
      rw [smul_eq_mul] at hc
      rw [hc]
      field_simp [hrt_pos.ne']
    simp_rw [hin, intervalIntegral.integral_const_mul]
    have hout :
        ∫ θ₁ in (a / Real.sqrt β)..(b / Real.sqrt β),
          ∫ u₂ in c..d, g θ₁ (u₂ / Real.sqrt β) =
        (Real.sqrt β)⁻¹ * ∫ u₁ in a..b, ∫ u₂ in c..d,
          g (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) := by
      have hc := intervalIntegral.integral_comp_div
        (fun θ₁ => ∫ u₂ in c..d, g θ₁ (u₂ / Real.sqrt β)) hrt_pos.ne' (a := a) (b := b)
      rw [smul_eq_mul] at hc
      rw [hc]
      field_simp [hrt_pos.ne']
    rw [hout, ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hβ_pos.le]
  let h : ℝ → ℝ → ℝ := fun u₁ u₂ =>
    su3Sextic u₁ u₂ * (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
      (irrepDim p q : ℝ))
  have hh_u : Continuous (Function.uncurry h) := by
    have hsc : Continuous (fun r : ℝ × ℝ => (r.1 / Real.sqrt β, r.2 / Real.sqrt β)) :=
      (continuous_fst.div_const _).prodMk (continuous_snd.div_const _)
    exact continuous_su3Sextic.mul (continuous_const.sub
      ((Complex.continuous_re.comp ((continuous_su3Char p q).comp hsc)).div_const _))
  have hpt : ∀ u₁ ∈ Set.Icc a b, ∀ u₂ ∈ Set.Icc c d,
      ((2 / Real.pi) ^ 6 * Real.exp (β - 1) / β ^ 3) * h u₁ u₂ ≤
        g (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) := by
    intro u₁ hu₁ u₂ hu₂
    have hu1_abs : |u₁| ≤ 1 := abs_le.mpr ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
    have hu2_abs : |u₂| ≤ 1 := abs_le.mpr ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
    rcases rescaled_density_lower_bound hβ1 hu1_abs hu2_abs with ⟨hV, hE⟩
    have hV' : (2 / Real.pi) ^ 6 * su3Sextic u₁ u₂ / β ^ 3 ≤
        su3VandermondeSq (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) :=
      (div_le_iff₀ (pow_pos hβ_pos 3)).mpr (by linarith)
    have hE' : Real.exp (β - 1) ≤
        Real.exp ((β / 3) * su3CosTrace (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)) := by
      have heq : Real.exp ((β / 3) * su3CosTrace (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)) =
          Real.exp β *
            Real.exp ((β / 3) *
              (su3CosTrace (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) - 3)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq, show β - 1 = β + (-1 : ℝ) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    have hre :
        (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re ≤ (irrepDim p q : ℝ) :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_su3Char_le p q _ _))
    have h1r : 0 ≤ 1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
        (irrepDim p q : ℝ) := by
      have : (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
          (irrepDim p q : ℝ) ≤ 1 :=
        (div_le_one hd_pos).mpr hre
      linarith
    have hVE : ((2 / Real.pi) ^ 6 * su3Sextic u₁ u₂ / β ^ 3) * Real.exp (β - 1) ≤
        su3VandermondeSq (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) *
          Real.exp ((β / 3) * su3CosTrace (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)) :=
      mul_le_mul hV' hE' (Real.exp_pos _).le (su3VandermondeSq_nonneg _ _)
    have hVE' := mul_le_mul_of_nonneg_right hVE h1r
    dsimp [g, h]
    calc
      (2 / Real.pi) ^ 6 * Real.exp (β - 1) / β ^ 3 *
          (su3Sextic u₁ u₂ *
            (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
              (irrepDim p q : ℝ)))
          = ((2 / Real.pi) ^ 6 * su3Sextic u₁ u₂ / β ^ 3) * Real.exp (β - 1) *
              (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
                (irrepDim p q : ℝ)) := by ring
      _ ≤ su3VandermondeSq (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) *
            Real.exp ((β / 3) * su3CosTrace (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)) *
            (1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
              (irrepDim p q : ℝ)) := hVE'
  have hint_mono :
      ((2 / Real.pi) ^ 6 * Real.exp (β - 1) / β ^ 3) *
        ∫ u₁ in a..b, ∫ u₂ in c..d, h u₁ u₂ ≤
        ∫ u₁ in a..b, ∫ u₂ in c..d, g (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) := by
    let C : ℝ := (2 / Real.pi) ^ 6 * Real.exp (β - 1) / β ^ 3
    have hC : C * ∫ u₁ in a..b, ∫ u₂ in c..d, h u₁ u₂ =
        ∫ u₁ in a..b, ∫ u₂ in c..d, C * h u₁ u₂ := by
      simp_rw [← intervalIntegral.integral_const_mul]
    rw [hC]
    have hsc : Continuous (fun r : ℝ × ℝ => (r.1 / Real.sqrt β, r.2 / Real.sqrt β)) :=
      (continuous_fst.div_const (Real.sqrt β)).prodMk (continuous_snd.div_const (Real.sqrt β))
    have hg_sc' : Continuous
        (fun r : ℝ × ℝ => g (r.1 / Real.sqrt β) (r.2 / Real.sqrt β)) := by
      dsimp [g]
      exact ((continuous_su3VandermondeSq.comp hsc).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_su3CosTrace.comp hsc)))).mul
        (continuous_const.sub
          ((Complex.continuous_re.comp ((continuous_su3Char p q).comp hsc)).div_const _))
    have hCh' : Continuous (fun r : ℝ × ℝ => C * h r.1 r.2) := by
      dsimp [h]
      exact continuous_const.mul (continuous_su3Sextic.mul (continuous_const.sub
        ((Complex.continuous_re.comp ((continuous_su3Char p q).comp hsc)).div_const _)))
    have hc1 : Continuous (fun u₁ : ℝ => ∫ u₂ in c..d, C * h u₁ u₂) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hCh' c d
    have hc2 : Continuous (fun u₁ : ℝ =>
        ∫ u₂ in c..d, g (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_sc' c d
    refine intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable a b)
      (hc2.intervalIntegrable a b) fun u₁ hu₁ => ?_
    refine intervalIntegral.integral_mono_on hcd
      ((hCh'.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d)
      ((hg_sc'.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d)
      fun u₂ hu₂ => hpt u₁ hu₁ u₂ hu₂
  have h1_sub_eq := one_sub_su3CharRatio_eq_real p q β
  have hcomb : (su3PlaqZ β)⁻¹ * (6 * (2 * Real.pi) ^ 2)⁻¹ *
      (β⁻¹ * (((2 / Real.pi) ^ 6 * Real.exp (β - 1) / β ^ 3) *
        ∫ u₁ in a..b, ∫ u₂ in c..d, h u₁ u₂)) ≤
      1 - su3CharRatio p q β := by
    rw [h1_sub_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      β⁻¹ * (((2 / Real.pi) ^ 6 * Real.exp (β - 1) / β ^ 3) *
          ∫ u₁ in a..b, ∫ u₂ in c..d, h u₁ u₂)
          ≤ β⁻¹ * ∫ u₁ in a..b, ∫ u₂ in c..d,
              g (u₁ / Real.sqrt β) (u₂ / Real.sqrt β) :=
            mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = ∫ θ₁ in (a / Real.sqrt β)..(b / Real.sqrt β),
            ∫ θ₂ in (c / Real.sqrt β)..(d / Real.sqrt β), g θ₁ θ₂ := hcomp.symm
      _ ≤ ∫ θ₁ in (-Real.pi)..Real.pi,
            ∫ θ₂ in (-Real.pi)..Real.pi, g θ₁ θ₂ := hmono
  have hh_nn : 0 ≤ ∫ u₁ in a..b, ∫ u₂ in c..d, h u₁ u₂ := by
    refine intervalIntegral.integral_nonneg hab fun u₁ _ => ?_
    refine intervalIntegral.integral_nonneg hcd fun u₂ _ => ?_
    dsimp [h]
    have hre :
        (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re ≤ (irrepDim p q : ℝ) :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_su3Char_le p q _ _))
    have h1r : 0 ≤ 1 - (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
        (irrepDim p q : ℝ) := by
      have : (su3Char p q (u₁ / Real.sqrt β) (u₂ / Real.sqrt β)).re /
          (irrepDim p q : ℝ) ≤ 1 :=
        (div_le_one hd_pos).mpr hre
      linarith
    exact mul_nonneg (su3Sextic_nonneg _ _) h1r
  have hexp_split : Real.exp (β - 1) = Real.exp β * Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1
  have hz_ub : M⁻¹ * (β ^ 4 * Real.exp (-β)) ≤ (su3PlaqZ β)⁻¹ := by
    have h2 : su3PlaqZ β ≤ M / (β ^ 4 * Real.exp (-β)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hM]
    calc
      M⁻¹ * (β ^ 4 * Real.exp (-β)) = (M / (β ^ 4 * Real.exp (-β)))⁻¹ := by
        field_simp [hMp.ne', hβ_pos.ne', hexp_pos.ne']
      _ ≤ (su3PlaqZ β)⁻¹ := inv_anti₀ hz_pos h2
  have hcoef_eq : (M⁻¹ * (β ^ 4 * Real.exp (-β))) * (6 * (2 * Real.pi) ^ 2)⁻¹ *
      (β⁻¹ * ((2 / Real.pi) ^ 6 * Real.exp (β - 1) / β ^ 3)) =
      ((6 * (2 * Real.pi) ^ 2)⁻¹ * (2 / Real.pi) ^ 6 * Real.exp (-1) / M) := by
    rw [hexp_split]
    have hexp_cancel : Real.exp (-β) * Real.exp β = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hMp.ne', hβ_pos.ne']
    exact hexp_cancel
  have hcoef : ((6 * (2 * Real.pi) ^ 2)⁻¹ * (2 / Real.pi) ^ 6 * Real.exp (-1) / M) ≤
      (su3PlaqZ β)⁻¹ * (6 * (2 * Real.pi) ^ 2)⁻¹ *
        (β⁻¹ * ((2 / Real.pi) ^ 6 * Real.exp (β - 1) / β ^ 3)) := by
    rw [← hcoef_eq]
    have hc1 : 0 ≤ (6 * (2 * Real.pi) ^ 2)⁻¹ := by positivity
    have hc2 : 0 ≤ β⁻¹ * ((2 / Real.pi) ^ 6 * Real.exp (β - 1) / β ^ 3) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz_ub hc1) hc2
  have hfinal := mul_le_mul_of_nonneg_right hcoef hh_nn
  exact hfinal.trans (by
    calc
      (su3PlaqZ β)⁻¹ * (6 * (2 * Real.pi) ^ 2)⁻¹ *
          (β⁻¹ * ((2 / Real.pi) ^ 6 * Real.exp (β - 1) / β ^ 3)) *
          ∫ u₁ in a..b, ∫ u₂ in c..d, h u₁ u₂
          = (su3PlaqZ β)⁻¹ * (6 * (2 * Real.pi) ^ 2)⁻¹ *
              (β⁻¹ * (((2 / Real.pi) ^ 6 * Real.exp (β - 1) / β ^ 3) *
                ∫ u₁ in a..b, ∫ u₂ in c..d, h u₁ u₂)) := by ring
      _ ≤ 1 - su3CharRatio p q β := hcomb)

end

end BotgeAnalysisLean
