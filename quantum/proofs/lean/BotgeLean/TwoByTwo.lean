/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Rejection
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# One qubit against a register (Corollary 3.2, `cor:two-by-two`)

With one qubit against a register of size `M = 2^k`, the reduced state is the `2 × 2` Toeplitz
matrix with off-diagonal `D_M(u / M) / 2` (`gL_one_eq_dirichlet`), whose eigenvalues are
`(1 ± D) / 2` (`cor_3_2_eigen`); `D` lies in `(0, 1)` and decreases strictly in `u`
(`cor_3_2_kernel_strictAnti`), so the entropy `h((1 + D) / 2)` increases strictly
(`cor_3_2_entropy_strictMono`). For `M = 2`, with `ϑ = u / 2`, the closed-form state
`e^{iπ/4}(cos(ϑ/2)|++⟩ + sin(ϑ/2)|--⟩)` has Born probabilities `(1 ± sin ϑ) / 4`
(`cor_3_2_two_by_two`, `cor_3_2_born`), correlation `sin ϑ` and
`I(B; O) = log 2 - h((1 + sin ϑ) / 2) > 0` nats. The printed decimals are proved by interval
arithmetic in `scripts/botge_dev/proofs/quantum_tex.py`. `TwoByTwoCircuit` proves that the
general circuit `psi` prepares the closed form and computes `S(ρ_B)` for its output.
-/

open Complex Finset

namespace BotgeLean

@[expose] public section

/-- 2-by-2 closed-form state `e^{i Real.pi / 4}(cos(ϑ / 2)|++⟩ + sin(ϑ / 2)|--⟩)`. -/
noncomputable def psiTwoByTwoClosed (ϑ : ℝ) : Fin 4 → ℂ :=
  fun i =>
    let sg : ℂ := match i with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1
    Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
      ((Complex.cos (ϑ / 2 : ℝ) / 2) + sg * (Complex.sin (ϑ / 2 : ℝ) / 2))

/-- The global phase of the `2 × 2` state: `e^{iπ/4} = (√2/2)(1 + i)`. -/
theorem exp_I_pi_div_four :
    Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- Corollary 3.2: the Born probabilities `(1 ± sin ϑ) / 4`, uniform marginals and correlation
`sin ϑ` of the closed-form `2 × 2` state; `cor_3_2_psi` shows the circuit prepares it. -/
theorem cor_3_2_two_by_two (ϑ : ℝ) :
    Complex.normSq (psiTwoByTwoClosed ϑ 0) = (1 + Real.sin ϑ) / 4 ∧
      Complex.normSq (psiTwoByTwoClosed ϑ 1) = (1 - Real.sin ϑ) / 4 ∧
      Complex.normSq (psiTwoByTwoClosed ϑ 2) = (1 - Real.sin ϑ) / 4 ∧
      Complex.normSq (psiTwoByTwoClosed ϑ 3) = (1 + Real.sin ϑ) / 4 ∧
      Complex.normSq (psiTwoByTwoClosed ϑ 0) + Complex.normSq (psiTwoByTwoClosed ϑ 1) = 1 / 2 ∧
      Complex.normSq (psiTwoByTwoClosed ϑ 0) + Complex.normSq (psiTwoByTwoClosed ϑ 2) = 1 / 2 ∧
      Complex.normSq (psiTwoByTwoClosed ϑ 0) - Complex.normSq (psiTwoByTwoClosed ϑ 1) -
        Complex.normSq (psiTwoByTwoClosed ϑ 2) + Complex.normSq (psiTwoByTwoClosed ϑ 3) =
          Real.sin ϑ := by
  have hexp := exp_I_pi_div_four
  have hn_phase : Complex.normSq (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = 1 := by
    rw [hexp, Complex.normSq_apply]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp
    linarith
  have hcos_sq_sin_sq : Real.cos (ϑ / 2) ^ 2 + Real.sin (ϑ / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (ϑ / 2)
  have hsin_double : Real.sin ϑ = 2 * Real.sin (ϑ / 2) * Real.cos (ϑ / 2) := by
    have : ϑ = 2 * (ϑ / 2) := by ring
    conv_lhs => rw [this, Real.sin_two_mul]
  have hp0 : Complex.normSq (psiTwoByTwoClosed ϑ 0) = (1 + Real.sin ϑ) / 4 := by
    dsimp only [psiTwoByTwoClosed]
    change Complex.normSq (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Complex.cos (ϑ / 2 : ℝ) / 2) + 1 * (Complex.sin (ϑ / 2 : ℝ) / 2))) =
      (1 + Real.sin ϑ) / 4
    rw [one_mul, Complex.normSq_mul, hn_phase, one_mul]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_cast
    rw [Complex.normSq_ofReal]
    nlinarith
  have hp1 : Complex.normSq (psiTwoByTwoClosed ϑ 1) = (1 - Real.sin ϑ) / 4 := by
    dsimp only [psiTwoByTwoClosed]
    change Complex.normSq (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Complex.cos (ϑ / 2 : ℝ) / 2) + -1 * (Complex.sin (ϑ / 2 : ℝ) / 2))) =
      (1 - Real.sin ϑ) / 4
    rw [neg_one_mul, Complex.normSq_mul, hn_phase, one_mul]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_cast
    rw [Complex.normSq_ofReal]
    nlinarith
  have hp2 : Complex.normSq (psiTwoByTwoClosed ϑ 2) = (1 - Real.sin ϑ) / 4 := by
    dsimp only [psiTwoByTwoClosed]
    change Complex.normSq (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Complex.cos (ϑ / 2 : ℝ) / 2) + -1 * (Complex.sin (ϑ / 2 : ℝ) / 2))) =
      (1 - Real.sin ϑ) / 4
    rw [neg_one_mul, Complex.normSq_mul, hn_phase, one_mul]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_cast
    rw [Complex.normSq_ofReal]
    nlinarith
  have hp3 : Complex.normSq (psiTwoByTwoClosed ϑ 3) = (1 + Real.sin ϑ) / 4 := by
    dsimp only [psiTwoByTwoClosed]
    change Complex.normSq (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Complex.cos (ϑ / 2 : ℝ) / 2) + 1 * (Complex.sin (ϑ / 2 : ℝ) / 2))) =
      (1 + Real.sin ϑ) / 4
    rw [one_mul, Complex.normSq_mul, hn_phase, one_mul]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_cast
    rw [Complex.normSq_ofReal]
    nlinarith
  refine ⟨hp0, hp1, hp2, hp3, ?_, ?_, ?_⟩ <;> linarith


/-- Corollary 3.2 (`M = 2`): `Corr(s_b, s_o) = sin ϑ` with `ϑ = u / 2`. -/
theorem cor_3_2_corr (u : ℝ) (hu : 0 < u) (hupi : u < Real.pi / 2) :
    msbCorr 0 0 u = Real.sin (u / 2) := by
  have hs : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hη : msbPhase 0 0 u = u / 2 := by
    unfold msbPhase
    norm_num
    ring
  rw [thm_3_3_msb_corr 0 0 u hu hupi]
  simp only [hη]
  rw [show 2 * (u / 2) / 2 ^ (0 + 1) = u / 2 by ring]
  field_simp
  ring

private theorem pushPair_msb_zero (φ : ℝ) (J : Fin 1 ⊕ Fin 1 → Fin 1 ⊕ Fin 1 → ℝ)
    (y : Fin 1 ⊕ Fin 1 → Fin 2) :
    pushPair (msb 0) (msb 0) (jointLaw 1 1 φ J) (y (.inl 0), y (.inr 0)) = born φ J y := by
  rw [pushPair, Finset.sum_eq_single (y ∘ .inl, y ∘ .inr)]
  · rw [jointLaw]
    congr 1
    funext r
    rcases r with j | l <;> simp [Fin.fin_one_eq_zero]
  · intro x hx hne
    rw [Finset.mem_filter] at hx
    simp only [Prod.mk.injEq, msb] at hx
    exact absurd (Prod.ext (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hx.2.1)
      (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hx.2.2)) hne
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩

/-- Corollary 3.2 (`M = 2`): the Born law at `n_b = n_o = 1` is
`P(a, b) = (1 + s_a s_b sin ϑ) / 4`, matching `cor_3_2_two_by_two`. -/
theorem cor_3_2_born (u : ℝ) (hu : 0 < u) (hupi : u < Real.pi / 2)
    (y : Fin 1 ⊕ Fin 1 → Fin 2) :
    born (-(Real.pi / 4)) (coupling 1 1 u) y =
      (1 + spin (y (.inl 0)) * spin (y (.inr 0)) * Real.sin (u / 2)) / 4 := by
  rw [← pushPair_msb_zero, thm_3_3_msb_law 0 0, ← cor_3_2_corr u hu hupi, msbCorr]

/-- Corollary 3.2: the `2 × 2` Toeplitz state with off-diagonal `D / 2` has eigenvalues
`(1 ± D) / 2` with eigenvectors `|+⟩ = (1, 1)` and `|-⟩ = (1, -1)`. -/
theorem cor_3_2_eigen (D : ℝ) :
    let ρ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, D / 2; D / 2, 1 / 2]
    ρ.mulVec ![1, 1] = ((1 + D) / 2) • ![1, 1] ∧
      ρ.mulVec ![1, -1] = ((1 - D) / 2) • ![1, -1] := by
  intro ρ
  constructor <;> ext i <;> fin_cases i <;>
    simp [ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem kernel_arg_le (k : ℕ) (j : Fin k) (u : ℝ) (hu : 0 ≤ u) :
    (2 : ℝ) ^ (j : ℕ) * (u / 2 ^ k) ≤ u / 2 := by
  have hpow : (2 : ℝ) ^ (j : ℕ) * 2 ≤ 2 ^ k := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (j : ℕ)]

/-- Corollary 3.2: for `M = 2^k ≥ 2`, the kernel `D_M(u / M)` lies in `(0, 1)` and decreases
strictly in `u ∈ (0, π/2)`. -/
theorem cor_3_2_kernel_strictAnti (k : ℕ) (hk : 1 ≤ k) :
    StrictAntiOn (fun u : ℝ ↦ dirichlet (2 ^ k) (u / 2 ^ k)) (Set.Ioo 0 (Real.pi / 2)) ∧
      ∀ u ∈ Set.Ioo 0 (Real.pi / 2),
        0 < dirichlet (2 ^ k) (u / 2 ^ k) ∧ dirichlet (2 ^ k) (u / 2 ^ k) < 1 := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have harg (u : ℝ) (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) (j : Fin k) :
      0 < (2 : ℝ) ^ (j : ℕ) * (u / 2 ^ k) ∧ (2 : ℝ) ^ (j : ℕ) * (u / 2 ^ k) < Real.pi / 4 := by
    obtain ⟨h0, h1⟩ := hu
    exact ⟨by positivity, (kernel_arg_le k j u h0.le).trans_lt (by linarith)⟩
  have hcos (u : ℝ) (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) (j : Fin k) :
      0 < Real.cos ((2 : ℝ) ^ (j : ℕ) * (u / 2 ^ k)) := by
    obtain ⟨h0, h1⟩ := harg u hu j
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  refine ⟨fun a ha b hb hab ↦ ?_, fun u hu ↦ ⟨?_, ?_⟩⟩
  · simp only [dirichlet_two_pow]
    refine Finset.prod_lt_prod_of_nonempty₀ (fun j _ ↦ hcos b hb j) (fun j _ ↦ ?_) hne
    obtain ⟨-, hb1⟩ := harg b hb j
    obtain ⟨ha0, -⟩ := harg a ha j
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ha0.le (by linarith [Real.pi_pos])
      (by gcongr)
  · simp only [dirichlet_two_pow]
    exact Finset.prod_pos fun j _ ↦ hcos u hu j
  · simp only [dirichlet_two_pow]
    calc ∏ j : Fin k, Real.cos ((2 : ℝ) ^ (j : ℕ) * (u / 2 ^ k)) < ∏ _j : Fin k, (1 : ℝ) :=
          Finset.prod_lt_prod_of_nonempty₀ (fun j _ ↦ hcos u hu j) (fun j _ ↦ by
            obtain ⟨h0, h1⟩ := harg u hu j
            rw [← Real.cos_zero]
            exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) h0) hne
      _ = 1 := Finset.prod_const_one

/-- Corollary 3.2: with one qubit against a register of size `M = 2^k`, the entanglement entropy
`h((1 + D_M(u / M)) / 2)` increases strictly with `u ∈ (0, π/2)`. -/
theorem cor_3_2_entropy_strictMono (k : ℕ) (hk : 1 ≤ k) :
    StrictMonoOn (fun u : ℝ ↦ Real.binEntropy ((1 + dirichlet (2 ^ k) (u / 2 ^ k)) / 2))
      (Set.Ioo 0 (Real.pi / 2)) := by
  obtain ⟨hanti, hrange⟩ := cor_3_2_kernel_strictAnti k hk
  intro a ha b hb hab
  have hD := hanti ha hb hab
  obtain ⟨ha0, ha1⟩ := hrange a ha
  obtain ⟨hb0, hb1⟩ := hrange b hb
  refine Real.binEntropy_strictAntiOn ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> norm_num <;> linarith

/-- Corollary 3.2 (`M = 2`): `S(ρ_B) = h((1 + cos ϑ) / 2) > 0`. -/
theorem cor_3_2_entropy_pos (u : ℝ) (hu : 0 < u) (hupi : u < Real.pi / 2) :
    0 < Real.binEntropy ((1 + Real.cos (u / 2)) / 2) := by
  have hc0 : 0 < Real.cos (u / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc1 : Real.cos (u / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith) (by linarith)
  exact Real.binEntropy_pos (by linarith) (by linarith)

/-- Corollary 3.2 (`M = 2`): the scheduled correlation `sin(u_L / 2)` is strictly increasing in
`L`. -/
theorem cor_3_2_sin_strictMono (L L' : ℕ) (hL1 : 1 ≤ L) (hLL : L < L') (hL6 : L' ≤ 6) :
    Real.sin (uL L / 2) < Real.sin (uL L' / 2) := by
  obtain ⟨hu0, -⟩ := uL_bounds L hL1 (by omega)
  obtain ⟨-, hupi'⟩ := uL_bounds L' (by omega) hL6
  have hlt : uL L < uL L' := uL_strictMono hLL
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
    (by linarith)

/-- Corollary 3.2 (`M = 2`): `I(B; O) = log 2 - h((1 + sin ϑ) / 2) > 0` nats. -/
theorem cor_3_2_mutualInfo (u : ℝ) (hu : 0 < u) (hupi : u < Real.pi / 2) :
    mutualInfo (jointLaw 1 1 (-(Real.pi / 4)) (coupling 1 1 u)) =
        Real.log 2 - Real.binEntropy ((1 + Real.sin (u / 2)) / 2) ∧
      0 < Real.log 2 - Real.binEntropy ((1 + Real.sin (u / 2)) / 2) := by
  have hs : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hpush : pushPair (msb 0) (msb 0) (jointLaw 1 1 (-(Real.pi / 4)) (coupling 1 1 u)) =
      pushPair (Equiv.funUnique (Fin 1) (Fin 2)) (Equiv.funUnique (Fin 1) (Fin 2))
        (jointLaw 1 1 (-(Real.pi / 4)) (coupling 1 1 u)) := rfl
  have hne : (1 + Real.sin (u / 2)) / 2 ≠ 2⁻¹ := by
    intro h
    linarith
  refine ⟨?_, sub_pos.mpr (Real.binEntropy_lt_log_two.mpr hne)⟩
  rw [← mutualInfo_pushPair_equiv (Equiv.funUnique (Fin 1) (Fin 2))
    (Equiv.funUnique (Fin 1) (Fin 2)), ← hpush, ← cor_3_2_corr u hu hupi]
  exact thm_3_3_bit_mutualInfo (Fin.last 0) (Fin.last 0) _ _

end

end BotgeLean
