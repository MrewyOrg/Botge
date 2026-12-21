/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-!
# Depth-1 Grover-mixer QAOA for schedule selection

Exact Born distribution, normalization, universal expected-cost improvement at `γ = 3/4, β = -π/2`,
and zero-ancilla Gray-code gate counts.
-/

namespace BotgeLean

@[expose] public section

/-- Mean phase `μ = (1/N) ∑ y exp(-i γ c_y)`. -/
noncomputable def qaoaMean {N : ℕ} (c : Fin N → ℝ) (γ : ℝ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ y : Fin N, Complex.exp (-Complex.I * (γ * c y : ℝ))

/-- Depth-1 Grover-mixer QAOA Born probability at index `x`. -/
noncomputable def qaoaProb {N : ℕ} (c : Fin N → ℝ) (γ β : ℝ) (x : Fin N) : ℝ :=
  ((N : ℝ)⁻¹) *
    ‖Complex.exp (-Complex.I * (γ * c x : ℝ)) +
      (Complex.exp (-Complex.I * (β : ℂ)) - 1) * qaoaMean c γ‖ ^ 2

/-- Uniform mean cost across `Fin N`. -/
noncomputable def uniformMean {N : ℕ} (c : Fin N → ℝ) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ x : Fin N, c x

/-- Population variance of `c` on `Fin N`. -/
noncomputable def costVariance {N : ℕ} (c : Fin N → ℝ) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ x : Fin N, (c x - uniformMean c) ^ 2

/-- Zero-ancilla Gray-code GM-QAOA-1 Hadamard count. -/
def qaoaHadamards (n : ℕ) : ℕ := 3 * n
/-- Zero-ancilla Gray-code GM-QAOA-1 RZ count. -/
def qaoaRZ (n : ℕ) : ℕ := 2 * (2 ^ n - 1)
/-- Zero-ancilla Gray-code GM-QAOA-1 CNOT count. -/
def qaoaCX (n : ℕ) : ℕ := 2 * (2 ^ n - 2)
/-- Zero-ancilla Gray-code GM-QAOA-1 measurement count. -/
def qaoaM (n : ℕ) : ℕ := n

private lemma cnorm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma exp_neg_I_real_norm (θ : ℝ) : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  have h : -Complex.I * (θ : ℂ) = (-(θ) : ℝ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Every GM-QAOA-1 probability is non-negative. -/
lemma qaoaProb_nonneg {N : ℕ} (c : Fin N → ℝ) (γ β : ℝ) (x : Fin N) :
    0 ≤ qaoaProb c γ β x := by
  unfold qaoaProb
  positivity

/-- The GM-QAOA-1 probabilities sum to `1` for every `N > 0`, cost vector `c`, and angles. -/
lemma qaoaProb_sum_one {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) (γ β : ℝ) :
    ∑ x : Fin N, qaoaProb c γ β x = 1 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNCne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set w : ℂ := Complex.exp (-Complex.I * (β : ℂ)) - 1
  set μ : ℂ := qaoaMean c γ
  have hw_id : ‖w‖ ^ 2 + 2 * w.re = 0 := by
    have he : ‖Complex.exp (-Complex.I * (β : ℂ))‖ ^ 2 = 1 := by
      rw [exp_neg_I_real_norm]; norm_num
    rw [cnorm_sq] at he ⊢
    simp only [w, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at *
    linarith
  have hpoint : ∀ x : Fin N,
      ‖Complex.exp (-Complex.I * (γ * c x : ℝ)) + w * μ‖ ^ 2 =
        1 + ‖w‖ ^ 2 * ‖μ‖ ^ 2 +
          2 * (w * μ * star (Complex.exp (-Complex.I * (γ * c x : ℝ)))).re := by
    intro x
    set p := Complex.exp (-Complex.I * (γ * c x : ℝ))
    have hp : p.re ^ 2 + p.im ^ 2 = 1 := by
      rw [← cnorm_sq, exp_neg_I_real_norm]; norm_num
    rw [cnorm_sq, cnorm_sq, cnorm_sq]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith
  unfold qaoaProb
  rw [← Finset.mul_sum, Finset.sum_congr rfl fun x _ => hpoint x]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hsum_star :
      ∑ x : Fin N, (w * μ * star (Complex.exp (-Complex.I * (γ * c x : ℝ)))).re =
        (N : ℝ) * (w.re * ‖μ‖ ^ 2) := by
    have h1 : (∑ x : Fin N, (w * μ * star (Complex.exp (-Complex.I * (γ * c x : ℝ)))).re) =
        (w * μ * (starRingEnd ℂ) (∑ x : Fin N, Complex.exp (-Complex.I * (γ * c x : ℝ)))).re := by
      rw [← Complex.re_sum, ← Finset.mul_sum]
      simp only [Complex.star_def, ← map_sum]
    have h2 : ∑ x : Fin N, Complex.exp (-Complex.I * (γ * c x : ℝ)) = (N : ℂ) * μ := by
      simp only [μ, qaoaMean]
      field_simp [hNCne]
    rw [h1, h2, map_mul, show (starRingEnd ℂ) (N : ℂ) = (N : ℂ) by simp]
    have h3 : w * μ * ((N : ℂ) * (starRingEnd ℂ) μ) = (N : ℂ) * (w * (‖μ‖ ^ 2 : ℂ)) := by
      rw [show w * μ * ((N : ℂ) * (starRingEnd ℂ) μ) =
            (N : ℂ) * (w * (μ * (starRingEnd ℂ) μ)) by ring,
        Complex.mul_conj']
    rw [h3, show (N : ℂ) * (w * (‖μ‖ ^ 2 : ℂ)) =
          ((N : ℝ) : ℂ) * (w * ((‖μ‖ ^ 2 : ℝ) : ℂ)) by push_cast; rfl]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    ring
  rw [hsum_star]
  field_simp [hNne]
  linear_combination ‖μ‖ ^ 2 * hw_id

private lemma pair_cos_sin_identity {N : ℕ} (c : Fin N → ℝ) (γ : ℝ) (x : Fin N) :
    (qaoaMean c γ * star (Complex.exp (-Complex.I * (γ * c x : ℝ)))).re =
        (N : ℝ)⁻¹ * ∑ y : Fin N, Real.cos (γ * (c x - c y)) ∧
      (qaoaMean c γ * star (Complex.exp (-Complex.I * (γ * c x : ℝ)))).im =
        (N : ℝ)⁻¹ * ∑ y : Fin N, Real.sin (γ * (c x - c y)) := by
  have heq :
      qaoaMean c γ * star (Complex.exp (-Complex.I * (γ * c x : ℝ))) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ y : Fin N, Complex.exp (((γ * (c x - c y) : ℝ) : ℂ) * Complex.I) := by
    simp only [qaoaMean, Finset.sum_mul, mul_assoc]
    have hinv : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    have hstar :
        star (Complex.exp (-Complex.I * (γ * c x : ℝ))) =
          Complex.exp (Complex.I * (γ * c x : ℝ)) := by
      simp only [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal]
      ring_nf
    rw [hstar, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [heq]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, and_self]

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    rw [h2, Real.cos_two_mul]
    have hsin : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    linarith
  have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  linarith

private lemma d_sin_lower_bound {d : ℝ} (hlo : -1 ≤ d) (hhi : d ≤ 1) :
    (87 / 128 : ℝ) * d ^ 2 ≤ d * Real.sin ((3 / 4 : ℝ) * d) := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (87 / 128 : ℝ) * t ^ 2 ≤ t * Real.sin ((3 / 4 : ℝ) * t) := by
    intro t ht0 ht1
    by_cases ht : t = 0
    · simp [ht]
    · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have harg : 0 < (3 / 4 : ℝ) * t := by linarith
      have hcube : (3 / 4 : ℝ) * t - ((3 / 4 : ℝ) * t) ^ 3 / 6 < Real.sin ((3 / 4 : ℝ) * t) :=
        Real.sin_gt_sub_cube harg
      have ht3 : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg t]
  by_cases hd : 0 ≤ d
  · exact hpos d hd hhi
  · have := hpos (-d) (by linarith) (by linarith)
    rw [show (3 / 4 : ℝ) * -d = -((3 / 4 : ℝ) * d) by ring, Real.sin_neg] at this
    nlinarith

private lemma double_sq_eq_two_var {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) :
    ∑ x : Fin N, ∑ y : Fin N, (c x - c y) ^ 2 =
      2 * (N : ℝ) * ∑ x : Fin N, (c x - uniformMean c) ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set m := uniformMean c
  have hzero : ∑ x : Fin N, (c x - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp only [m, uniformMean]
    field_simp [hNne]
    ring
  have hsplit : ∀ x y : Fin N,
      (c x - c y) ^ 2 = (c x - m) ^ 2 + (c y - m) ^ 2 - 2 * (c x - m) * (c y - m) := by
    intro x y; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hzero, mul_zero, Finset.sum_const_zero]
  ring

/-- Universal depth-1 GM-QAOA-1 expected-cost advantage at `γ = 3/4, β = -π/2` for every `N ≥ 2`
and every normalized cost vector `c : Fin N → [0, 1]`. -/
theorem qaoa_expected_cost_bound {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ)
    (hc : ∀ x : Fin N, 0 ≤ c x ∧ c x ≤ 1) :
    ∑ x : Fin N, c x * qaoaProb c (3 / 4) (-(Real.pi / 2)) x ≤
      uniformMean c - (15 / 64 : ℝ) * costVariance c := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set m := uniformMean c
  have hsum_zero : ∑ x : Fin N, (c x - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp only [m, uniformMean]
    field_simp [hNne]
    ring
  have hm_bounds : 0 ≤ m ∧ m ≤ 1 := by
    have hlo : 0 ≤ ∑ x : Fin N, c x := Finset.sum_nonneg fun x _ => (hc x).1
    have hhi : ∑ x : Fin N, c x ≤ (N : ℝ) := by
      calc ∑ x : Fin N, c x ≤ ∑ _x : Fin N, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hc x).2
        _ = (N : ℝ) := by simp
    simp only [m, uniformMean]
    exact ⟨by positivity, by field_simp [hNne]; linarith⟩
  have hw : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) - 1 = -1 + Complex.I := by
    have harg : -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    ring
  set μ := qaoaMean c (3 / 4)
  have hprob_eq : ∀ x : Fin N,
      qaoaProb c (3 / 4) (-(Real.pi / 2)) x =
        (N : ℝ)⁻¹ * (1 + 2 * ‖μ‖ ^ 2) +
          (2 / (N : ℝ) ^ 2) *
            ∑ y : Fin N,
              ((1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
                Real.sin ((3 / 4 : ℝ) * (c x - c y))) -
          (2 / (N : ℝ)) := by
    intro x
    unfold qaoaProb
    rw [hw]
    set p := Complex.exp (-Complex.I * ((3 / 4 : ℝ) * c x : ℝ))
    have hp : p.re ^ 2 + p.im ^ 2 = 1 := by rw [← cnorm_sq, exp_neg_I_real_norm]; norm_num
    have hexp :
        ‖p + (-1 + Complex.I) * μ‖ ^ 2 =
          1 + 2 * ‖μ‖ ^ 2 - 2 * (μ * star p).re - 2 * (μ * star p).im := by
      rw [cnorm_sq, cnorm_sq]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      nlinarith
    have ⟨hre, him⟩ := pair_cos_sin_identity c (3 / 4) x
    rw [hexp, hre, him]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    field_simp [hNne]
    ring
  have hshift :
      ∑ x : Fin N, c x * qaoaProb c (3 / 4) (-(Real.pi / 2)) x - m =
        ∑ x : Fin N, (c x - m) * qaoaProb c (3 / 4) (-(Real.pi / 2)) x := by
    calc ∑ x : Fin N, c x * qaoaProb c (3 / 4) (-(Real.pi / 2)) x - m
        = ∑ x : Fin N, c x * qaoaProb c (3 / 4) (-(Real.pi / 2)) x -
            m * ∑ x : Fin N, qaoaProb c (3 / 4) (-(Real.pi / 2)) x := by
            rw [qaoaProb_sum_one hN c (3 / 4) (-(Real.pi / 2)), mul_one]
      _ = ∑ x : Fin N, (c x - m) * qaoaProb c (3 / 4) (-(Real.pi / 2)) x := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
  have hdouble :
      ∑ x : Fin N, (c x - m) * qaoaProb c (3 / 4) (-(Real.pi / 2)) x =
        ((N : ℝ) ^ 2)⁻¹ *
          ∑ x : Fin N, ∑ y : Fin N,
            ((c x + c y - 2 * m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
              (c x - c y) * Real.sin ((3 / 4 : ℝ) * (c x - c y))) := by
    simp_rw [hprob_eq]
    have hconst_zero : ∀ k : ℝ, ∑ x : Fin N, (c x - m) * k = 0 := fun k => by
      rw [← Finset.sum_mul, hsum_zero, zero_mul]
    have hsplit_x :
        ∑ x : Fin N, (c x - m) *
          ((N : ℝ)⁻¹ * (1 + 2 * ‖μ‖ ^ 2) +
            (2 / (N : ℝ) ^ 2) *
              ∑ y : Fin N,
                ((1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
                  Real.sin ((3 / 4 : ℝ) * (c x - c y))) -
            (2 / (N : ℝ))) =
          (2 / (N : ℝ) ^ 2) *
            ∑ x : Fin N, ∑ y : Fin N,
              (c x - m) *
                ((1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
                  Real.sin ((3 / 4 : ℝ) * (c x - c y))) := by
      have : ∀ x : Fin N,
          (c x - m) *
            ((N : ℝ)⁻¹ * (1 + 2 * ‖μ‖ ^ 2) +
              (2 / (N : ℝ) ^ 2) *
                ∑ y : Fin N,
                  ((1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
                    Real.sin ((3 / 4 : ℝ) * (c x - c y))) -
              (2 / (N : ℝ))) =
            (c x - m) * ((N : ℝ)⁻¹ * (1 + 2 * ‖μ‖ ^ 2) - 2 / (N : ℝ)) +
              (2 / (N : ℝ) ^ 2) *
                ∑ y : Fin N,
                  (c x - m) *
                    ((1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
                      Real.sin ((3 / 4 : ℝ) * (c x - c y))) := by
        intro x; rw [← Finset.mul_sum]; ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, hconst_zero, zero_add, ← Finset.mul_sum]
    rw [hsplit_x]
    have hcos_sym :
        2 * ∑ x : Fin N, ∑ y : Fin N,
          (c x - m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) =
          ∑ x : Fin N, ∑ y : Fin N,
            (c x + c y - 2 * m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) := by
      have hswap :
          ∑ x : Fin N, ∑ y : Fin N,
            (c y - m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) =
            ∑ x : Fin N, ∑ y : Fin N,
              (c x - m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [show (3 / 4 : ℝ) * (c y - c x) = -((3 / 4 : ℝ) * (c x - c y)) by ring, Real.cos_neg]
      calc 2 * ∑ x : Fin N, ∑ y : Fin N,
              (c x - m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y)))
          = ∑ x : Fin N, ∑ y : Fin N,
                (c x - m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) +
              ∑ x : Fin N, ∑ y : Fin N,
                (c y - m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) := by linarith
        _ = ∑ x : Fin N, ∑ y : Fin N,
              (c x + c y - 2 * m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => by ring
    have hsin_sym :
        2 * ∑ x : Fin N, ∑ y : Fin N,
          (c x - m) * Real.sin ((3 / 4 : ℝ) * (c x - c y)) =
          ∑ x : Fin N, ∑ y : Fin N,
            (c x - c y) * Real.sin ((3 / 4 : ℝ) * (c x - c y)) := by
      have hswap :
          ∑ x : Fin N, ∑ y : Fin N,
            (-(c y - m)) * Real.sin ((3 / 4 : ℝ) * (c x - c y)) =
            ∑ x : Fin N, ∑ y : Fin N,
              (c x - m) * Real.sin ((3 / 4 : ℝ) * (c x - c y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [show (3 / 4 : ℝ) * (c y - c x) = -((3 / 4 : ℝ) * (c x - c y)) by ring, Real.sin_neg]
        ring
      calc 2 * ∑ x : Fin N, ∑ y : Fin N,
              (c x - m) * Real.sin ((3 / 4 : ℝ) * (c x - c y))
          = ∑ x : Fin N, ∑ y : Fin N,
                (c x - m) * Real.sin ((3 / 4 : ℝ) * (c x - c y)) +
              ∑ x : Fin N, ∑ y : Fin N,
                (-(c y - m)) * Real.sin ((3 / 4 : ℝ) * (c x - c y)) := by linarith
        _ = ∑ x : Fin N, ∑ y : Fin N,
              (c x - c y) * Real.sin ((3 / 4 : ℝ) * (c x - c y)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => by ring
    have hsub : ∀ x y : Fin N,
        (c x - m) *
          ((1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
            Real.sin ((3 / 4 : ℝ) * (c x - c y))) =
          (c x - m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
            (c x - m) * Real.sin ((3 / 4 : ℝ) * (c x - c y)) := fun _ _ => by ring
    simp_rw [hsub, Finset.sum_sub_distrib]
    rw [← hcos_sym, ← hsin_sym]
    field_simp [hNne]
  have hpoint_le : ∀ x y : Fin N,
      (c x + c y - 2 * m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
          (c x - c y) * Real.sin ((3 / 4 : ℝ) * (c x - c y)) ≤
        -(15 / 128 : ℝ) * (c x - c y) ^ 2 := by
    intro x y
    have hcoeff : c x + c y - 2 * m ≤ 2 := by linarith [(hc x).2, (hc y).2, hm_bounds.1]
    have hcos_nn : 0 ≤ 1 - Real.cos ((3 / 4 : ℝ) * (c x - c y)) := by
      linarith [Real.cos_le_one ((3 / 4 : ℝ) * (c x - c y))]
    have hcos_ub : 1 - Real.cos ((3 / 4 : ℝ) * (c x - c y)) ≤
        (9 / 32 : ℝ) * (c x - c y) ^ 2 := by
      have := one_sub_cos_le_half_sq ((3 / 4 : ℝ) * (c x - c y))
      linarith
    have hsin_lb := d_sin_lower_bound
      (by linarith [(hc x).1, (hc y).2] : -1 ≤ c x - c y)
      (by linarith [(hc x).2, (hc y).1] : c x - c y ≤ 1)
    nlinarith
  have hsum_le :
      ((N : ℝ) ^ 2)⁻¹ *
          ∑ x : Fin N, ∑ y : Fin N,
            ((c x + c y - 2 * m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
              (c x - c y) * Real.sin ((3 / 4 : ℝ) * (c x - c y))) ≤
        -(15 / 64 : ℝ) * costVariance c := by
    have h1 :
        ∑ x : Fin N, ∑ y : Fin N,
            ((c x + c y - 2 * m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
              (c x - c y) * Real.sin ((3 / 4 : ℝ) * (c x - c y))) ≤
          -(15 / 128 : ℝ) * ∑ x : Fin N, ∑ y : Fin N, (c x - c y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => hpoint_le x y
    calc ((N : ℝ) ^ 2)⁻¹ *
            ∑ x : Fin N, ∑ y : Fin N,
              ((c x + c y - 2 * m) * (1 - Real.cos ((3 / 4 : ℝ) * (c x - c y))) -
                (c x - c y) * Real.sin ((3 / 4 : ℝ) * (c x - c y)))
        ≤ ((N : ℝ) ^ 2)⁻¹ * (-(15 / 128 : ℝ) * ∑ x : Fin N, ∑ y : Fin N, (c x - c y) ^ 2) := by
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = -(15 / 64 : ℝ) * costVariance c := by
            rw [double_sq_eq_two_var hN c]
            unfold costVariance
            field_simp [hNne]
            ring
  linarith [hshift, hdouble, hsum_le]

/-- Consolidated GM-QAOA-1 theorem: probability normalization, universal expected-cost advantage
at `γ = 3/4, β = -π/2`, and zero-ancilla Gray-code gate counts. -/
theorem thm_qaoa_schedule_proof {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ)
    (hc : ∀ x : Fin N, 0 ≤ c x ∧ c x ≤ 1) :
    (∀ γ β : ℝ, (∀ x : Fin N, 0 ≤ qaoaProb c γ β x) ∧ ∑ x : Fin N, qaoaProb c γ β x = 1) ∧
      ∑ x : Fin N, c x * qaoaProb c (3 / 4) (-(Real.pi / 2)) x ≤
        uniformMean c - (15 / 64 : ℝ) * costVariance c ∧
      (qaoaHadamards 3 = 9 ∧ qaoaRZ 3 = 14 ∧ qaoaCX 3 = 12 ∧ qaoaM 3 = 3) :=
  ⟨fun γ β => ⟨qaoaProb_nonneg c γ β, qaoaProb_sum_one hN c γ β⟩,
   qaoa_expected_cost_bound hN c hc,
   by decide⟩

end

end BotgeLean
