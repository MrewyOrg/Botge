/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3WeylIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact 2D SU(3) Weyl Integral and Bars–Creutz Bessel Series (`thm:su3-weyl-bessel`)

Proves the exact equality between the 2D `SU(3)` Weyl character-expansion integral of
`exp((β / 3) Re Tr U)` and the Bars–Creutz `3 × 3` determinant series
`∑_{k ∈ ℤ} det [I_{(l_i - ρ_j + k)}(β / 3)]`. Derives charge conjugation symmetry
`c_{p,q} = c_{q,p}`, Gibbs normalization `z₁(0) = 1`, strict positivity `z₁(β) > 0`, and
strict character-ratio contraction `u_{p,q}(β) < 1` for `(p, q) ≠ (0, 0)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

/-- Nonnegativity of `su3VandermondeSq`. -/
theorem su3VandermondeSq_nonneg (θ₁ θ₂ : ℝ) : 0 ≤ su3VandermondeSq θ₁ θ₂ := by
  unfold su3VandermondeSq
  positivity

/-- Continuity of `su3VandermondeSq`. -/
theorem continuous_su3VandermondeSq :
    Continuous (fun p : ℝ × ℝ => su3VandermondeSq p.1 p.2) := by
  unfold su3VandermondeSq
  fun_prop

/-- Continuity of a parametric interval integral over `[-π, π]`. -/
theorem continuous_intervalIntegral_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) :
    Continuous fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi, f θ₁ θ₂ := by
  rw [continuous_iff_continuousAt]
  intro θ₁₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hpi : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
  let K : Set (ℝ × ℝ) := Set.Icc (θ₁₀ - 1) (θ₁₀ + 1) ×ˢ Set.Icc (-Real.pi) Real.pi
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) K :=
    hK.uniformContinuousOn_of_continuous hf.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / (4 * Real.pi)) (by positivity) with
    ⟨δ, hδ, hdist⟩
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun {θ₁} hθ₁ => ?_⟩
  have hθ₁_mem : θ₁ ∈ Set.Icc (θ₁₀ - 1) (θ₁₀ + 1) := by
    rw [Real.dist_eq, abs_sub_lt_iff] at hθ₁
    have hlt : min 1 δ ≤ 1 := min_le_left 1 δ
    exact ⟨by linarith, by linarith⟩
  have hθ₁₀_mem : θ₁₀ ∈ Set.Icc (θ₁₀ - 1) (θ₁₀ + 1) := ⟨by linarith, by linarith⟩
  have hc1 : Continuous (f θ₁) := hf.comp (continuous_const.prodMk continuous_id)
  have hc0 : Continuous (f θ₁₀) := hf.comp (continuous_const.prodMk continuous_id)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    (hc0.intervalIntegrable _ _)]
  have hle : ∀ θ₂ ∈ Set.Ioc (-Real.pi) Real.pi, ‖f θ₁ θ₂ - f θ₁₀ θ₂‖ ≤ ε / (4 * Real.pi) := by
    intro θ₂ hθ₂
    have hθ₂_mem : θ₂ ∈ Set.Icc (-Real.pi) Real.pi := ⟨hθ₂.1.le, hθ₂.2⟩
    have hpd : dist (θ₁, θ₂) (θ₁₀, θ₂) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hθ₁ (min_le_right 1 δ)
    exact by simpa [dist_eq_norm] using
      (hdist (θ₁, θ₂) ⟨hθ₁_mem, hθ₂_mem⟩ (θ₁₀, θ₂) ⟨hθ₁₀_mem, hθ₂_mem⟩ hpd).le
  rw [intervalIntegral.integral_of_le hpi]
  calc
    ‖∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, (f θ₁ θ₂ - f θ₁₀ θ₂)‖
        ≤ ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, ‖f θ₁ θ₂ - f θ₁₀ θ₂‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _θ₂ in Set.Ioc (-Real.pi) Real.pi, ε / (4 * Real.pi) :=
          setIntegral_mono_on (hc1.sub hc0).integrableOn_Ioc.norm continuous_const.integrableOn_Ioc
            measurableSet_Ioc hle
    _ = (2 * Real.pi) * (ε / (4 * Real.pi)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
    _ = ε / 2 := by
          have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi_ne]; ring
    _ < ε := half_lt_self hε

private theorem continuous_snd_apply {α : Type*} [TopologicalSpace α] {f : ℝ → ℝ → α}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (x : ℝ) :
    Continuous (fun y : ℝ => f x y) :=
  hf.comp (Continuous.prodMk continuous_const continuous_id)

private theorem continuous_fst_apply {α : Type*} [TopologicalSpace α] {f : ℝ → ℝ → α}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (y : ℝ) :
    Continuous (fun x : ℝ => f x y) :=
  hf.comp (Continuous.prodMk continuous_id continuous_const)

/-! ### Bars–Creutz Determinant and Character Coefficients -/

/-- The `3 × 3` Bars–Creutz Bessel determinant `det [I_{(l_i - ρ_j + k)}(x)]_{1 ≤ i,j ≤ 3}`
expanded over `S₃`, with `l = (p + q + 2, q + 1, 0)` and `ρ = (2, 1, 0)`. -/
noncomputable def barsCreutzDet (p q : ℕ) (x : ℝ) (k : ℤ) : ℝ :=
  ∑ i : Fin 6, (s3Sign i : ℝ) *
    (besselI ((s3Perm i (irrepShift p q)).1 - 2 + k) x *
      besselI ((s3Perm i (irrepShift p q)).2.1 - 1 + k) x *
      besselI ((s3Perm i (irrepShift p q)).2.2 + k) x)

/-- Raw `SU(3)` character coefficient `c_{p,q}(β) = ∑' k : ℤ, barsCreutzDet p q (β / 3) k`. -/
noncomputable def su3CharCoeff (p q : ℕ) (β : ℝ) : ℝ :=
  ∑' k : ℤ, barsCreutzDet p q (β / 3) k

/-- Single-plaquette partition function `z₁(β) = c_{0,0}(β)`. -/
noncomputable def su3PlaqZ (β : ℝ) : ℝ :=
  su3CharCoeff 0 0 β

/-- Normalized character ratio (transfer eigenvalue) `u_{p,q}(β) = c_{p,q}(β) / (d_{p,q} z₁(β))`. -/
noncomputable def su3CharRatio (p q : ℕ) (β : ℝ) : ℝ :=
  su3CharCoeff p q β / ((irrepDim p q : ℝ) * su3PlaqZ β)

/-- Exact lattice string tension `σ_{p,q}(β) = -log u_{p,q}(β)` in irrep `(p, q)`. -/
noncomputable def su3StringTension (p q : ℕ) (β : ℝ) : ℝ :=
  -Real.log (su3CharRatio p q β)

theorem abs_besselI_le_exp_bound (m : ℤ) (x : ℝ) :
    |besselI m x| ≤ Real.exp (|x| / 2 + (|x| / 2) ^ 2) := by
  have hle : |besselI m x| ≤ besselI (m.natAbs : ℤ) |x| := by
    have hnat : besselI m x = besselI (m.natAbs : ℤ) x := by
      rcases Int.natAbs_eq m with hm | hm
      · conv_lhs => rw [hm]
      · conv_lhs => rw [hm, besselI_neg]
    rw [hnat, besselI_eq_nat, besselI_eq_nat]
    calc
      |∑' k : ℕ, besselTerm m.natAbs x k|
          = ‖∑' k : ℕ, besselTerm m.natAbs x k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖besselTerm m.natAbs x k‖ :=
          norm_tsum_le_tsum_norm (summable_besselTerm _ _).norm
      _ = ∑' k : ℕ, besselTerm m.natAbs |x| k := tsum_congr fun k => by
          rw [Real.norm_eq_abs, besselTerm_abs_eq]
  have hbound := besselI_le_exp_bound m.natAbs (abs_nonneg x)
  have hpow : (|x| / 2) ^ m.natAbs / (m.natAbs.factorial : ℝ) ≤ Real.exp (|x| / 2) := by
    have hnn : 0 ≤ (|x| / 2) := by positivity
    simpa [Real.exp_eq_exp_ℝ] using
      Real.pow_div_factorial_le_exp (|x| / 2) hnn m.natAbs
  have hden : (1 : ℝ) ≤ (m.natAbs : ℝ) + 1 := by linarith
  have hexp : Real.exp ((|x| / 2) ^ 2 / ((m.natAbs : ℝ) + 1)) ≤ Real.exp ((|x| / 2) ^ 2) :=
    Real.exp_le_exp.mpr (div_le_self (sq_nonneg _) hden)
  have hfac_nn : 0 ≤ (|x| / 2) ^ m.natAbs / (m.natAbs.factorial : ℝ) := by positivity
  have hexp_nn : 0 ≤ Real.exp ((|x| / 2) ^ 2) := by positivity
  calc
    |besselI m x| ≤ besselI (m.natAbs : ℤ) |x| := hle
    _ ≤ (|x| / 2) ^ m.natAbs / (m.natAbs.factorial : ℝ) *
          Real.exp ((|x| / 2) ^ 2 / ((m.natAbs : ℝ) + 1)) := hbound
    _ ≤ Real.exp (|x| / 2) * Real.exp ((|x| / 2) ^ 2) :=
          mul_le_mul hpow hexp (by positivity) (by positivity)
    _ = Real.exp (|x| / 2 + (|x| / 2) ^ 2) := (Real.exp_add _ _).symm

theorem summable_besselI_triple (a b c : ℤ) (x : ℝ) :
    Summable (fun k : ℤ => |besselI (a + k) x * besselI (b + k) x * besselI (c + k) x|) := by
  let C : ℝ := Real.exp (|x| / 2 + (|x| / 2) ^ 2)
  have hC : 0 ≤ C := by positivity
  have hsum_c : Summable (fun k : ℤ => C ^ 2 * |besselI (c + k) x|) :=
    ((Equiv.addLeft c).summable_iff.mpr (summable_besselI_int x)).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hsum_c
  simp only [abs_mul]
  have ha := abs_besselI_le_exp_bound (a + k) x
  have hb := abs_besselI_le_exp_bound (b + k) x
  have hc : 0 ≤ |besselI (c + k) x| := abs_nonneg _
  have hab : |besselI (a + k) x| * |besselI (b + k) x| ≤ C * C :=
    mul_le_mul ha hb (abs_nonneg _) hC
  calc
    |besselI (a + k) x| * |besselI (b + k) x| * |besselI (c + k) x|
        ≤ (C * C) * |besselI (c + k) x| := mul_le_mul_of_nonneg_right hab hc
    _ = C ^ 2 * |besselI (c + k) x| := by ring

theorem summable_barsCreutzDet (p q : ℕ) (x : ℝ) :
    Summable (fun k : ℤ => barsCreutzDet p q x k) := by
  unfold barsCreutzDet
  refine summable_sum fun i _ => ?_
  exact ((summable_besselI_triple _ _ _ x).of_abs).mul_left (s3Sign i : ℝ)

/-! ### Exact 2D Weyl Integral → Bars–Creutz Identity -/

/-- Exact real normalized Wilson trace `cos θ₁ + cos θ₂ + cos(θ₁ + θ₂)`. -/
noncomputable def su3CosTrace (θ₁ θ₂ : ℝ) : ℝ :=
  Real.cos θ₁ + Real.cos θ₂ + Real.cos (θ₁ + θ₂)

theorem su3CosTrace_eq_three_re (θ₁ θ₂ : ℝ) :
    su3CosTrace θ₁ θ₂ = 3 * (su3CharTrace θ₁ θ₂).re := by
  rw [su3CharTrace_re]
  unfold su3Trace su3CosTrace
  ring

theorem su3CosTrace_le_three (θ₁ θ₂ : ℝ) : su3CosTrace θ₁ θ₂ ≤ 3 := by
  have hb := su3Trace_bounds θ₁ θ₂
  simpa [su3CosTrace, su3Trace] using hb.2

theorem su3CosTrace_ge_neg_three_halves (θ₁ θ₂ : ℝ) : -(3 / 2 : ℝ) ≤ su3CosTrace θ₁ θ₂ := by
  have hb := su3Trace_bounds θ₁ θ₂
  simpa [su3CosTrace, su3Trace] using hb.1

theorem continuous_su3CosTrace : Continuous (fun p : ℝ × ℝ => su3CosTrace p.1 p.2) := by
  unfold su3CosTrace
  fun_prop

theorem su3CosTrace_eq_sum_chars (θ₁ θ₂ : ℝ) :
    (su3CosTrace θ₁ θ₂ : ℂ) = (1 / 2 : ℂ) * (su3Char 1 0 θ₁ θ₂ + su3Char 0 1 θ₁ θ₂) := by
  rw [su3Char_one_zero, su3Char_zero_one]
  have h1 : su3CharTrace θ₁ θ₂ + star (su3CharTrace θ₁ θ₂) =
      ((2 * (su3CharTrace θ₁ θ₂).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  calc
    (su3CosTrace θ₁ θ₂ : ℂ)
        = ((3 * (su3CharTrace θ₁ θ₂).re : ℝ) : ℂ) := by rw [su3CosTrace_eq_three_re]
    _ = (1 / 2 : ℂ) * (3 * ((2 * (su3CharTrace θ₁ θ₂).re : ℝ) : ℂ)) := by push_cast; ring
    _ = (1 / 2 : ℂ) * (3 * su3CharTrace θ₁ θ₂ + 3 * star (su3CharTrace θ₁ θ₂)) := by
          rw [← h1]; ring

private theorem s3_bessel_collapse (p q : ℕ) (x : ℝ) (k : ℤ) :
    (∑ j : Fin 6, ∑ i : Fin 6, ((s3Sign i * s3Sign j : ℤ) : ℝ) *
        (besselI ((s3Perm i (irrepShift p q)).1 - (s3Perm j (2, 1, 0)).1 + k) x *
          besselI ((s3Perm i (irrepShift p q)).2.1 - (s3Perm j (2, 1, 0)).2.1 + k) x *
          besselI ((s3Perm i (irrepShift p q)).2.2 - (s3Perm j (2, 1, 0)).2.2 + k) x)) =
      6 * barsCreutzDet p q x k := by
  have hfix : ∀ j : Fin 6,
      (∑ i : Fin 6, ((s3Sign i * s3Sign j : ℤ) : ℝ) *
        (besselI ((s3Perm i (irrepShift p q)).1 - (s3Perm j (2, 1, 0)).1 + k) x *
          besselI ((s3Perm i (irrepShift p q)).2.1 - (s3Perm j (2, 1, 0)).2.1 + k) x *
          besselI ((s3Perm i (irrepShift p q)).2.2 - (s3Perm j (2, 1, 0)).2.2 + k) x)) =
        barsCreutzDet p q x k := by
    intro j
    unfold barsCreutzDet
    rcases (irrepShift p q) with ⟨l₁, l₂, l₃⟩
    fin_cases j <;> simp only [Fin.sum_univ_six, s3Sign, s3Perm, Int.cast_mul, Int.cast_one,
      Int.cast_neg, sub_zero] <;> ring
  simp_rw [hfix, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_cast

private theorem weyl_single_term_integral (a₁ a₂ a₃ b₁ b₂ b₃ : ℤ) (x : ℝ) :
    ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
          weylWeight (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) θ₁ θ₂ =
      ((2 * Real.pi) ^ 2 : ℝ) *
        ∑' k : ℤ,
          ((besselI (a₁ - b₁ + k) x * besselI (a₂ - b₂ + k) x * besselI (a₃ - b₃ + k) x : ℝ) :
            ℂ) := by
  have hpi : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
  let C : ℝ := Real.exp (2 * |x|)
  have hcos_le : ∀ θ : ℝ, Real.exp (x * Real.cos θ) ≤ Real.exp |x| := fun θ => by
    refine Real.exp_le_exp.mpr ?_
    have h1 : x * Real.cos θ ≤ |x * Real.cos θ| := le_abs_self _
    have h2 : |x * Real.cos θ| ≤ |x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one θ)
    linarith
  let G : ℤ → ℝ → ℝ → ℂ := fun n θ₁ θ₂ =>
    ((besselI n x : ℝ) : ℂ) *
      (Complex.exp ((x * Real.cos θ₁ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((b₁ - a₁ - b₃ + a₃ + n : ℤ) : ℝ) : ℂ) * (θ₁ : ℂ))) *
      (Complex.exp ((x * Real.cos θ₂ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((b₂ - a₂ - b₃ + a₃ + n : ℤ) : ℝ) : ℂ) * (θ₂ : ℂ)))
  have hexpand : ∀ θ₁ θ₂ : ℝ,
      Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
          weylWeight (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) θ₁ θ₂ =
        ∑' n : ℤ, G n θ₁ θ₂ := by
    intro θ₁ θ₂
    have h1 : Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) =
        Complex.exp ((x * Real.cos θ₁ : ℝ) : ℂ) * Complex.exp ((x * Real.cos θ₂ : ℝ) : ℂ) *
          Complex.exp ((x * Real.cos (θ₁ + θ₂) : ℝ) : ℂ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      unfold su3CosTrace
      push_cast
      ring
    rw [h1, jacobi_anger x (θ₁ + θ₂), mul_assoc, mul_assoc, ← tsum_mul_right, ← tsum_mul_left,
      ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [G]
    have hexp_w :
        Complex.exp (Complex.I * (n : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ)) *
            weylWeight (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) θ₁ θ₂ =
          Complex.exp (Complex.I * (((b₁ - a₁ - b₃ + a₃ + n : ℤ) : ℝ) : ℂ) * (θ₁ : ℂ)) *
            Complex.exp (Complex.I * (((b₂ - a₂ - b₃ + a₃ + n : ℤ) : ℝ) : ℂ) * (θ₂ : ℂ)) := by
      unfold weylWeight
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      Complex.exp ((x * Real.cos θ₁ : ℝ) : ℂ) *
          (Complex.exp ((x * Real.cos θ₂ : ℝ) : ℂ) *
            (((besselI n x : ℝ) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ)) *
              weylWeight (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) θ₁ θ₂))
          = ((besselI n x : ℝ) : ℂ) *
              (Complex.exp ((x * Real.cos θ₁ : ℝ) : ℂ) * Complex.exp ((x * Real.cos θ₂ : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * (n : ℂ) * ((θ₁ + θ₂ : ℝ) : ℂ)) *
                weylWeight (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) θ₁ θ₂) := by ring
      _ = G n θ₁ θ₂ := by rw [hexp_w]; dsimp [G]; ring
  have hG_norm : ∀ n : ℤ, ∀ θ₁ θ₂ : ℝ, ‖G n θ₁ θ₂‖ ≤ C * |besselI n x| := by
    intro n θ₁ θ₂
    dsimp [G]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnorm₁ : ‖Complex.exp ((x * Real.cos θ₁ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((b₁ - a₁ - b₃ + a₃ + n : ℤ) : ℝ) : ℂ) * (θ₁ : ℂ))‖ ≤
        Real.exp |x| := by
      rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have harg : Complex.I * (((b₁ - a₁ - b₃ + a₃ + n : ℤ) : ℝ) : ℂ) * (θ₁ : ℂ) =
          ((((b₁ - a₁ - b₃ + a₃ + n : ℤ) : ℝ) * θ₁ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hcos_le θ₁
    have hnorm₂ : ‖Complex.exp ((x * Real.cos θ₂ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((b₂ - a₂ - b₃ + a₃ + n : ℤ) : ℝ) : ℂ) * (θ₂ : ℂ))‖ ≤
        Real.exp |x| := by
      rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have harg : Complex.I * (((b₂ - a₂ - b₃ + a₃ + n : ℤ) : ℝ) : ℂ) * (θ₂ : ℂ) =
          ((((b₂ - a₂ - b₃ + a₃ + n : ℤ) : ℝ) * θ₂ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hcos_le θ₂
    have hmul := mul_le_mul hnorm₁ hnorm₂ (norm_nonneg _) (by positivity)
    have hC_eq : Real.exp |x| * Real.exp |x| = C := by
      dsimp [C]; rw [← Real.exp_add, two_mul]
    rw [hC_eq] at hmul
    rw [mul_assoc, mul_comm |besselI n x|]
    exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
  have hinner_swap : ∀ θ₁ : ℝ,
      (∫ θ₂ in (-Real.pi)..Real.pi, ∑' n : ℤ, G n θ₁ θ₂) =
        ∑' n : ℤ, ∫ θ₂ in (-Real.pi)..Real.pi, G n θ₁ θ₂ := by
    intro θ₁
    rw [intervalIntegral.integral_of_le hpi]
    have hG_int : ∀ n : ℤ, Integrable (G n θ₁) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      fun n => Continuous.integrableOn_Ioc (by unfold G; fun_prop)
    have hG_sum : Summable fun n : ℤ => ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, ‖G n θ₁ θ₂‖ := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) ((summable_besselI_int x).mul_left (2 * Real.pi * C))
      calc
        ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, ‖G n θ₁ θ₂‖
            ≤ ∫ _θ₂ in Set.Ioc (-Real.pi) Real.pi, C * |besselI n x| :=
              setIntegral_mono_on (hG_int n).norm continuous_const.integrableOn_Ioc
                measurableSet_Ioc fun θ₂ _ => hG_norm n θ₁ θ₂
        _ = (2 * Real.pi) * (C * |besselI n x|) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
        _ = (2 * Real.pi * C) * |besselI n x| := by ring
    rw [← integral_tsum_of_summable_integral_norm hG_int hG_sum]
    exact tsum_congr fun n => (intervalIntegral.integral_of_le hpi).symm
  have hterm_inner : ∀ n : ℤ, ∀ θ₁ : ℝ,
      (∫ θ₂ in (-Real.pi)..Real.pi, G n θ₁ θ₂) =
        ((2 * Real.pi : ℝ) : ℂ) * ((besselI n x : ℝ) : ℂ) *
          ((besselI (b₂ - a₂ - b₃ + a₃ + n) x : ℝ) : ℂ) *
          (Complex.exp ((x * Real.cos θ₁ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((b₁ - a₁ - b₃ + a₃ + n : ℤ) : ℝ) : ℂ) * (θ₁ : ℂ))) := by
    intro n θ₁
    have hpull : (fun θ₂ : ℝ => G n θ₁ θ₂) =
        fun θ₂ : ℝ =>
          (((besselI n x : ℝ) : ℂ) *
            (Complex.exp ((x * Real.cos θ₁ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((b₁ - a₁ - b₃ + a₃ + n : ℤ) : ℝ) : ℂ) * (θ₁ : ℂ)))) *
            (Complex.exp ((x * Real.cos θ₂ : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((b₂ - a₂ - b₃ + a₃ + n : ℤ) : ℂ) * (θ₂ : ℂ))) := by
      ext θ₂; simp only [G]; push_cast; rfl
    rw [hpull, intervalIntegral.integral_const_mul]
    have hf := besselI_eq_fourier_complex (b₂ - a₂ - b₃ + a₃ + n) x
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
    have hint2 :
        ∫ θ₂ in (-Real.pi)..Real.pi,
          Complex.exp ((x * Real.cos θ₂ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((b₂ - a₂ - b₃ + a₃ + n : ℤ) : ℂ) * (θ₂ : ℂ)) =
          (2 * Real.pi : ℂ) * ((besselI (b₂ - a₂ - b₃ + a₃ + n) x : ℝ) : ℂ) := by
      rw [← hf, ← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]
    rw [hint2]
    push_cast
    ring
  let H : ℤ → ℝ → ℂ := fun n θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi, G n θ₁ θ₂
  have hH_cont : ∀ n : ℤ, Continuous (H n) := by
    intro n
    have heq : H n = fun θ₁ : ℝ =>
        ((2 * Real.pi : ℝ) : ℂ) * ((besselI n x : ℝ) : ℂ) *
          ((besselI (b₂ - a₂ - b₃ + a₃ + n) x : ℝ) : ℂ) *
          (Complex.exp ((x * Real.cos θ₁ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((b₁ - a₁ - b₃ + a₃ + n : ℤ) : ℝ) : ℂ) * (θ₁ : ℂ))) := by
      ext θ₁; exact hterm_inner n θ₁
    rw [heq]
    fun_prop
  have hH_norm : ∀ n : ℤ, ∀ θ₁ : ℝ, ‖H n θ₁‖ ≤ (2 * Real.pi * C) * |besselI n x| := by
    intro n θ₁
    dsimp [H]
    rw [intervalIntegral.integral_of_le hpi]
    calc
      ‖∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, G n θ₁ θ₂‖
          ≤ ∫ θ₂ in Set.Ioc (-Real.pi) Real.pi, ‖G n θ₁ θ₂‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _θ₂ in Set.Ioc (-Real.pi) Real.pi, C * |besselI n x| :=
            setIntegral_mono_on (Continuous.integrableOn_Ioc (by unfold G; fun_prop)).norm
              continuous_const.integrableOn_Ioc measurableSet_Ioc fun θ₂ _ => hG_norm n θ₁ θ₂
      _ = (2 * Real.pi * C) * |besselI n x| := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
  have houter_swap :
      (∫ θ₁ in (-Real.pi)..Real.pi, ∑' n : ℤ, H n θ₁) =
        ∑' n : ℤ, ∫ θ₁ in (-Real.pi)..Real.pi, H n θ₁ := by
    rw [intervalIntegral.integral_of_le hpi]
    have hH_int : ∀ n : ℤ, Integrable (H n) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      fun n => (hH_cont n).integrableOn_Ioc
    have hH_sum : Summable fun n : ℤ => ∫ θ₁ in Set.Ioc (-Real.pi) Real.pi, ‖H n θ₁‖ := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) ((summable_besselI_int x).mul_left ((2 * Real.pi) ^ 2 * C))
      calc
        ∫ θ₁ in Set.Ioc (-Real.pi) Real.pi, ‖H n θ₁‖
            ≤ ∫ _θ₁ in Set.Ioc (-Real.pi) Real.pi, (2 * Real.pi * C) * |besselI n x| :=
              setIntegral_mono_on (hH_int n).norm continuous_const.integrableOn_Ioc
                measurableSet_Ioc fun θ₁ _ => hH_norm n θ₁
        _ = ((2 * Real.pi) ^ 2 * C) * |besselI n x| := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hpi]; ring
    rw [← integral_tsum_of_summable_integral_norm hH_int hH_sum]
    exact tsum_congr fun n => (intervalIntegral.integral_of_le hpi).symm
  have hterm_outer : ∀ n : ℤ,
      (∫ θ₁ in (-Real.pi)..Real.pi, H n θ₁) =
        ((2 * Real.pi) ^ 2 : ℝ) *
          ((besselI (b₁ - a₁ - b₃ + a₃ + n) x * besselI (b₂ - a₂ - b₃ + a₃ + n) x *
            besselI n x : ℝ) : ℂ) := by
    intro n
    have heq : H n = fun θ₁ : ℝ =>
        (((2 * Real.pi : ℝ) : ℂ) * ((besselI n x : ℝ) : ℂ) *
          ((besselI (b₂ - a₂ - b₃ + a₃ + n) x : ℝ) : ℂ)) *
          (Complex.exp ((x * Real.cos θ₁ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((b₁ - a₁ - b₃ + a₃ + n : ℤ) : ℂ) * (θ₁ : ℂ))) := by
      ext θ₁; dsimp [H]; rw [hterm_inner]; push_cast; rfl
    rw [heq, intervalIntegral.integral_const_mul]
    have hf := besselI_eq_fourier_complex (b₁ - a₁ - b₃ + a₃ + n) x
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
    have hint1 :
        ∫ θ₁ in (-Real.pi)..Real.pi,
          Complex.exp ((x * Real.cos θ₁ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((b₁ - a₁ - b₃ + a₃ + n : ℤ) : ℂ) * (θ₁ : ℂ)) =
          (2 * Real.pi : ℂ) * ((besselI (b₁ - a₁ - b₃ + a₃ + n) x : ℝ) : ℂ) := by
      rw [← hf, ← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]
    rw [hint1]
    push_cast
    ring
  have hstep :
      (∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
            weylWeight (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) θ₁ θ₂) =
        ((2 * Real.pi) ^ 2 : ℝ) *
          ∑' n : ℤ,
            ((besselI (b₁ - a₁ - b₃ + a₃ + n) x * besselI (b₂ - a₂ - b₃ + a₃ + n) x *
              besselI n x : ℝ) : ℂ) := by
    simp_rw [hexpand, hinner_swap]
    change (∫ θ₁ in (-Real.pi)..Real.pi, ∑' n : ℤ, H n θ₁) = _
    rw [houter_swap]
    simp_rw [hterm_outer, tsum_mul_left]
  rw [hstep]
  congr 1
  rw [← Equiv.tsum_eq (Equiv.subLeft (b₃ - a₃))]
  refine tsum_congr fun k => ?_
  dsimp [Equiv.subLeft]
  have h1 : b₁ - a₁ - b₃ + a₃ + (b₃ - a₃ - k) = -(a₁ - b₁ + k) := by omega
  have h2 : b₂ - a₂ - b₃ + a₃ + (b₃ - a₃ - k) = -(a₂ - b₂ + k) := by omega
  have h3 : b₃ - a₃ - k = -(a₃ - b₃ + k) := by omega
  rw [h1, h2, h3, besselI_neg, besselI_neg, besselI_neg]

theorem su3Weyl_boltzmann_eq_barsCreutz (p q : ℕ) (β : ℝ) :
    su3WeylIntegral (fun θ₁ θ₂ =>
        Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂)) =
      (su3CharCoeff p q β : ℂ) := by
  let x : ℝ := β / 3
  let F : Fin 6 → Fin 6 → ℝ → ℝ → ℂ := fun i j θ₁ θ₂ =>
    ((s3Sign i * s3Sign j : ℤ) : ℂ) *
      (Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
        weylWeight
          ((s3Perm j (2, 1, 0)).1 - (s3Perm i (irrepShift p q)).1)
          ((s3Perm j (2, 1, 0)).2.1 - (s3Perm i (irrepShift p q)).2.1)
          ((s3Perm j (2, 1, 0)).2.2 - (s3Perm i (irrepShift p q)).2.2) θ₁ θ₂)
  have hintegrand : ∀ θ₁ θ₂ : ℝ,
      (su3VandermondeSq θ₁ θ₂ : ℂ) *
          (Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂)) =
        ∑ i : Fin 6, ∑ j : Fin 6, F i j θ₁ θ₂ := by
    intro θ₁ θ₂
    have hmul :
        (su3VandermondeSq θ₁ θ₂ : ℂ) *
            (Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂)) =
          Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
            (star (su3Char p q θ₁ θ₂ * altPoly 2 1 0 θ₁ θ₂) * altPoly 2 1 0 θ₁ θ₂) := by
      rw [su3VandermondeSq_eq_altPoly, star_mul]
      ring
    have h210 : (2, 1, 0) = irrepShift 0 0 := rfl
    rw [hmul, su3Char_mul_altPoly, altPoly_eq_sum_s3 (irrepShift p q), altPoly_eq_sum_s3 (2, 1, 0),
      star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsgn : star (s3Sign i : ℂ) = (s3Sign i : ℂ) := by simp
    rw [star_mul, hsgn, weylWeight_star]
    have hadd := weylWeight_add
      (-(s3Perm i (irrepShift p q)).1) (-(s3Perm i (irrepShift p q)).2.1)
      (-(s3Perm i (irrepShift p q)).2.2)
      (s3Perm j (2, 1, 0)).1 (s3Perm j (2, 1, 0)).2.1 (s3Perm j (2, 1, 0)).2.2 θ₁ θ₂
    dsimp [F]
    calc
      Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
          (weylWeight (-(s3Perm i (irrepShift p q)).1) (-(s3Perm i (irrepShift p q)).2.1)
              (-(s3Perm i (irrepShift p q)).2.2) θ₁ θ₂ * (s3Sign i : ℂ) *
            ((s3Sign j : ℂ) * weylWeight (s3Perm j (2, 1, 0)).1 (s3Perm j (2, 1, 0)).2.1
              (s3Perm j (2, 1, 0)).2.2 θ₁ θ₂))
          = ((s3Sign i : ℂ) * (s3Sign j : ℂ)) *
              (Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
                (weylWeight (-(s3Perm i (irrepShift p q)).1) (-(s3Perm i (irrepShift p q)).2.1)
                    (-(s3Perm i (irrepShift p q)).2.2) θ₁ θ₂ *
                  weylWeight (s3Perm j (2, 1, 0)).1 (s3Perm j (2, 1, 0)).2.1
                    (s3Perm j (2, 1, 0)).2.2 θ₁ θ₂)) := by ring
      _ = ((s3Sign i * s3Sign j : ℤ) : ℂ) *
            (Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
              weylWeight
                ((s3Perm j (2, 1, 0)).1 - (s3Perm i (irrepShift p q)).1)
                ((s3Perm j (2, 1, 0)).2.1 - (s3Perm i (irrepShift p q)).2.1)
                ((s3Perm j (2, 1, 0)).2.2 - (s3Perm i (irrepShift p q)).2.2) θ₁ θ₂) := by
            rw [hadd, Int.cast_mul]
            congr 2
            simp [sub_eq_add_neg, add_comm]
  have hF_cont : ∀ i j : Fin 6, Continuous (fun p : ℝ × ℝ => F i j p.1 p.2) := fun i j => by
    dsimp [F]
    exact continuous_const.mul ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_su3CosTrace))).mul (continuous_weylWeight _ _ _))
  have hinner : ∀ θ₁ : ℝ,
      (∫ θ₂ in (-Real.pi)..Real.pi, ∑ i : Fin 6, ∑ j : Fin 6, F i j θ₁ θ₂) =
        ∑ i : Fin 6, ∑ j : Fin 6, ∫ θ₂ in (-Real.pi)..Real.pi, F i j θ₁ θ₂ := by
    intro θ₁
    have hc : ∀ i j : Fin 6, Continuous (fun θ₂ : ℝ => F i j θ₁ θ₂) := fun i j =>
      (hF_cont i j).comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_finsetSum fun i _ =>
        (continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun i _ =>
      intervalIntegral.integral_finsetSum fun j _ => (hc i j).intervalIntegrable _ _
  have hcont_inner : ∀ i j : Fin 6,
      Continuous (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi, F i j θ₁ θ₂) := fun i j =>
    continuous_intervalIntegral_pi (hF_cont i j)
  have houter :
      (∫ θ₁ in (-Real.pi)..Real.pi,
          ∑ i : Fin 6, ∑ j : Fin 6, ∫ θ₂ in (-Real.pi)..Real.pi, F i j θ₁ θ₂) =
        ∑ i : Fin 6, ∑ j : Fin 6, ((s3Sign i * s3Sign j : ℤ) : ℂ) *
          (∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
            Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
              weylWeight
                ((s3Perm j (2, 1, 0)).1 - (s3Perm i (irrepShift p q)).1)
                ((s3Perm j (2, 1, 0)).2.1 - (s3Perm i (irrepShift p q)).2.1)
                ((s3Perm j (2, 1, 0)).2.2 - (s3Perm i (irrepShift p q)).2.2) θ₁ θ₂) := by
    rw [intervalIntegral.integral_finsetSum fun i _ =>
        (continuous_finsetSum _ fun j _ => hcont_inner i j).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (hcont_inner i j).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpul : (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi, F i j θ₁ θ₂) =
        fun θ₁ : ℝ => ((s3Sign i * s3Sign j : ℤ) : ℂ) *
          ∫ θ₂ in (-Real.pi)..Real.pi,
            Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) *
              weylWeight
                ((s3Perm j (2, 1, 0)).1 - (s3Perm i (irrepShift p q)).1)
                ((s3Perm j (2, 1, 0)).2.1 - (s3Perm i (irrepShift p q)).2.1)
                ((s3Perm j (2, 1, 0)).2.2 - (s3Perm i (irrepShift p q)).2.2) θ₁ θ₂ := by
      ext θ₁
      dsimp [F]
      exact intervalIntegral.integral_const_mul _ _
    rw [hpul, intervalIntegral.integral_const_mul]
  unfold su3WeylIntegral
  change ((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ *
      ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
        (su3VandermondeSq θ₁ θ₂ : ℂ) *
          (Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂)) =
    (su3CharCoeff p q β : ℂ)
  have hint_fn :
      (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi,
          (su3VandermondeSq θ₁ θ₂ : ℂ) *
            (Complex.exp ((x * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂))) =
        fun θ₁ : ℝ => ∑ i : Fin 6, ∑ j : Fin 6, ∫ θ₂ in (-Real.pi)..Real.pi, F i j θ₁ θ₂ := by
    ext θ₁
    simp_rw [hintegrand, hinner]
  rw [hint_fn, houter]
  simp_rw [weyl_single_term_integral]
  have hsum_real :
      (∑ i : Fin 6, ∑ j : Fin 6, ((s3Sign i * s3Sign j : ℤ) : ℝ) *
          ∑' k : ℤ,
            besselI ((s3Perm i (irrepShift p q)).1 - (s3Perm j (2, 1, 0)).1 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.1 - (s3Perm j (2, 1, 0)).2.1 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.2 - (s3Perm j (2, 1, 0)).2.2 + k) x) =
        ∑' k : ℤ,
          ∑ j : Fin 6, ∑ i : Fin 6, ((s3Sign i * s3Sign j : ℤ) : ℝ) *
            (besselI ((s3Perm i (irrepShift p q)).1 - (s3Perm j (2, 1, 0)).1 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.1 - (s3Perm j (2, 1, 0)).2.1 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.2 - (s3Perm j (2, 1, 0)).2.2 + k) x) := by
    have hs_ij : ∀ i j : Fin 6, Summable fun k : ℤ =>
        ((s3Sign i * s3Sign j : ℤ) : ℝ) *
          (besselI ((s3Perm i (irrepShift p q)).1 - (s3Perm j (2, 1, 0)).1 + k) x *
            besselI ((s3Perm i (irrepShift p q)).2.1 - (s3Perm j (2, 1, 0)).2.1 + k) x *
            besselI ((s3Perm i (irrepShift p q)).2.2 - (s3Perm j (2, 1, 0)).2.2 + k) x) :=
      fun i j => ((summable_besselI_triple _ _ _ x).of_abs).mul_left _
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin 6,
        (∑ i : Fin 6, ((s3Sign i * s3Sign j : ℤ) : ℝ) *
            ∑' k : ℤ,
              besselI ((s3Perm i (irrepShift p q)).1 - (s3Perm j (2, 1, 0)).1 + k) x *
                besselI ((s3Perm i (irrepShift p q)).2.1 - (s3Perm j (2, 1, 0)).2.1 + k) x *
                besselI ((s3Perm i (irrepShift p q)).2.2 - (s3Perm j (2, 1, 0)).2.2 + k) x) =
          ∑' k : ℤ, ∑ i : Fin 6, ((s3Sign i * s3Sign j : ℤ) : ℝ) *
            (besselI ((s3Perm i (irrepShift p q)).1 - (s3Perm j (2, 1, 0)).1 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.1 - (s3Perm j (2, 1, 0)).2.1 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.2 - (s3Perm j (2, 1, 0)).2.2 + k) x) := by
      intro j
      simp_rw [← tsum_mul_left]
      exact (Summable.tsum_finsetSum fun i _ => hs_ij i j).symm
    simp_rw [h1]
    exact (Summable.tsum_finsetSum fun j _ =>
      summable_sum fun i _ => hs_ij i j).symm
  have hsum_real_2 :
      (∑ i : Fin 6, ∑ j : Fin 6, ((s3Sign i * s3Sign j : ℤ) : ℝ) *
          ∑' k : ℤ,
            besselI ((s3Perm i (irrepShift p q)).1 - (s3Perm j (2, 1, 0)).1 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.1 - (s3Perm j (2, 1, 0)).2.1 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.2 - (s3Perm j (2, 1, 0)).2.2 + k) x) =
        6 * su3CharCoeff p q β := by
    rw [hsum_real]
    simp_rw [s3_bessel_collapse, tsum_mul_left]
    rfl
  have hcast := congrArg (fun r : ℝ => (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * (r : ℂ)) hsum_real_2
  have hlhs :
      (∑ i : Fin 6, ∑ j : Fin 6, ((s3Sign i * s3Sign j : ℤ) : ℂ) *
          ((((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∑' k : ℤ,
            ((besselI ((s3Perm i (irrepShift p q)).1 - (s3Perm j (2, 1, 0)).1 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.1 - (s3Perm j (2, 1, 0)).2.1 + k) x *
              besselI ((s3Perm i (irrepShift p q)).2.2 - (s3Perm j (2, 1, 0)).2.2 + k) x :
                ℝ) : ℂ))) =
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) *
          (((∑ i : Fin 6, ∑ j : Fin 6, ((s3Sign i * s3Sign j : ℤ) : ℝ) *
              ∑' k : ℤ,
                besselI ((s3Perm i (irrepShift p q)).1 - (s3Perm j (2, 1, 0)).1 + k) x *
                  besselI ((s3Perm i (irrepShift p q)).2.1 - (s3Perm j (2, 1, 0)).2.1 + k) x *
                  besselI ((s3Perm i (irrepShift p q)).2.2 - (s3Perm j (2, 1, 0)).2.2 + k) x :
                ℝ) : ℂ)) := by
    push_cast [Complex.ofReal_tsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs, hcast]
  have hden : (6 * (2 * Real.pi) ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 6 * (2 * Real.pi) ^ 2).ne'
  calc
    ((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ *
        ((((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((6 * su3CharCoeff p q β : ℝ) : ℂ))
        = (((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)) *
            (su3CharCoeff p q β : ℂ) := by
          have h1 : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((6 * su3CharCoeff p q β : ℝ) : ℂ) =
              ((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ) * (su3CharCoeff p q β : ℂ) := by
            push_cast; ring
          rw [h1, mul_assoc]
    _ = (su3CharCoeff p q β : ℂ) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (by positivity : (6 * (2 * Real.pi) ^ 2 : ℝ) ≠ 0),
            Complex.ofReal_one, one_mul]

/-- Real integral form of `su3CharCoeff`. -/
theorem su3CharCoeff_eq_real_weyl (p q : ℕ) (β : ℝ) :
    su3CharCoeff p q β =
      (6 * (2 * Real.pi) ^ 2)⁻¹ *
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) *
            (su3Char p q θ₁ θ₂).re := by
  have hc := congrArg Complex.re (su3Weyl_boltzmann_eq_barsCreutz p q β)
  rw [Complex.ofReal_re] at hc
  rw [← hc]
  unfold su3WeylIntegral
  have hinv : (((6 * (2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹) =
      (((6 * (2 * Real.pi) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.re_ofReal_mul]
  congr 1
  let K : ℝ → ℝ → ℂ := fun θ₁ θ₂ =>
    (su3VandermondeSq θ₁ θ₂ : ℂ) *
      (Complex.exp ((β / 3 * su3CosTrace θ₁ θ₂ : ℝ) : ℂ) * star (su3Char p q θ₁ θ₂))
  have hK_cont : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by
    dsimp [K]
    exact (Complex.continuous_ofReal.comp continuous_su3VandermondeSq).mul
      ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_su3CosTrace))).mul
        (Complex.continuous_conj.comp (continuous_su3Char p q)))
  have houter_int : IntervalIntegrable
      (fun θ₁ : ℝ => ∫ θ₂ in (-Real.pi)..Real.pi, K θ₁ θ₂) volume (-Real.pi) Real.pi :=
    (continuous_intervalIntegral_pi hK_cont).intervalIntegrable _ _
  have hinner_int : ∀ θ₁ : ℝ, IntervalIntegrable (K θ₁) volume (-Real.pi) Real.pi := fun θ₁ =>
    (continuous_snd_apply hK_cont θ₁).intervalIntegrable _ _
  rw [← Complex.reCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM houter_int]
  refine intervalIntegral.integral_congr fun θ₁ _ => ?_
  rw [Complex.reCLM_apply, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM (hinner_int θ₁)]
  refine intervalIntegral.integral_congr fun θ₂ _ => ?_
  dsimp [K]
  rw [← Complex.ofReal_exp, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    Complex.conj_re]

/-! ### Gibbs Normalization, Conjugate Symmetry, and Contraction Bound -/

theorem su3CharCoeff_conj (p q : ℕ) (β : ℝ) : su3CharCoeff p q β = su3CharCoeff q p β := by
  rw [su3CharCoeff_eq_real_weyl p q β, su3CharCoeff_eq_real_weyl q p β]
  congr 1
  refine intervalIntegral.integral_congr fun θ₁ _ => ?_
  refine intervalIntegral.integral_congr fun θ₂ _ => ?_
  have hre : (su3Char p q θ₁ θ₂).re = (su3Char q p θ₁ θ₂).re := by
    rw [← su3Char_conj_symm q p θ₁ θ₂, Complex.star_def, Complex.conj_re]
  rw [hre]

theorem su3CharCoeff_zero (p q : ℕ) :
    su3CharCoeff p q 0 = if p = 0 ∧ q = 0 then 1 else 0 := by
  have h := su3Weyl_boltzmann_eq_barsCreutz p q 0
  simp only [zero_div, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] at h
  have h1 : su3WeylIntegral (fun θ₁ θ₂ => star (su3Char p q θ₁ θ₂)) =
      su3WeylIntegral (fun θ₁ θ₂ => star (su3Char p q θ₁ θ₂) * su3Char 0 0 θ₁ θ₂) := by
    simp [su3Char_zero_zero]
  rw [h1, su3Weyl_orthonormal] at h
  by_cases hpq : p = 0 ∧ q = 0
  · simp only [hpq, and_self, ↓reduceIte] at h ⊢
    exact_mod_cast h.symm
  · simp only [hpq, ↓reduceIte] at h ⊢
    exact_mod_cast h.symm

@[simp]
theorem su3PlaqZ_zero : su3PlaqZ 0 = 1 := by
  unfold su3PlaqZ
  simp [su3CharCoeff_zero]

private theorem intervalIntegral_pos_of_nonneg_of_pos_at {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f θ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (-Real.pi) Real.pi) (hpos : 0 < f θ₀) :
    0 < ∫ θ in (-Real.pi)..Real.pi, f θ := by
  rcases Metric.continuousAt_iff.mp hf.continuousAt (f θ₀ / 2) (half_pos hpos) with
    ⟨δ, hδ, hball⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let d : ℝ := min δ Real.pi / 2
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hd_lt_delta : d < δ := by
    have h1 : min δ Real.pi / 2 ≤ δ / 2 :=
      div_le_div_of_nonneg_right (min_le_left δ Real.pi) (by norm_num)
    exact lt_of_le_of_lt h1 (half_lt_self hδ)
  have hd_le_half_pi : d ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_right (min_le_right δ Real.pi) (by norm_num)
  have hsub_len : ∃ a b : ℝ, -Real.pi ≤ a ∧ a < b ∧ b ≤ Real.pi ∧
      ∀ θ ∈ Set.Icc a b, f θ₀ / 2 ≤ f θ := by
    by_cases hright : θ₀ + d ≤ Real.pi
    · refine ⟨θ₀, θ₀ + d, hθ₀.1, by linarith, hright, fun θ hθ => ?_⟩
      have hdist : dist θ θ₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hθ.1])]
        linarith [hθ.2]
      have hd' := hball hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hd'
      linarith
    · refine ⟨θ₀ - d, θ₀, by linarith [hright, hd_le_half_pi, Real.pi_pos], by linarith,
        hθ₀.2, fun θ hθ => ?_⟩
      have hdist : dist θ θ₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hθ.2])]
        linarith [hθ.1]
      have hd' := hball hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hd'
      linarith
  rcases hsub_len with ⟨a, b, ha, hab, hb, hbound⟩
  have hi₁ : IntervalIntegrable f volume (-Real.pi) a := hf.intervalIntegrable _ _
  have hi₂ : IntervalIntegrable f volume a b := hf.intervalIntegrable _ _
  have hi₃ : IntervalIntegrable f volume b Real.pi := hf.intervalIntegrable _ _
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, f θ =
      (∫ θ in (-Real.pi)..a, f θ) + (∫ θ in a..b, f θ) + ∫ θ in b..Real.pi, f θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi₁.trans hi₂) hi₃,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  have h1 : 0 ≤ ∫ θ in (-Real.pi)..a, f θ :=
    intervalIntegral.integral_nonneg ha fun θ hθ => hnn θ ⟨hθ.1, hθ.2.trans (hab.le.trans hb)⟩
  have h3 : 0 ≤ ∫ θ in b..Real.pi, f θ :=
    intervalIntegral.integral_nonneg hb fun θ hθ => hnn θ ⟨(ha.trans hab.le).trans hθ.1, hθ.2⟩
  have h2 : (f θ₀ / 2) * (b - a) ≤ ∫ θ in a..b, f θ := by
    have hconst : (∫ _θ in a..b, f θ₀ / 2) = (f θ₀ / 2) * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab.le (continuous_const.intervalIntegrable _ _) hi₂
      hbound
  have hpos_mid : 0 < (f θ₀ / 2) * (b - a) := mul_pos (half_pos hpos) (sub_pos.mpr hab)
  linarith

private theorem double_integral_pos_of_nonneg_of_pos_at {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hnn : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f θ₁ θ₂)
    {θ₁₀ θ₂₀ : ℝ} (h1 : θ₁₀ ∈ Set.Icc (-Real.pi) Real.pi)
    (h2 : θ₂₀ ∈ Set.Icc (-Real.pi) Real.pi) (hpos : 0 < f θ₁₀ θ₂₀) :
    0 < ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi, f θ₁ θ₂ := by
  let g : ℝ → ℝ := fun θ₁ => ∫ θ₂ in (-Real.pi)..Real.pi, f θ₁ θ₂
  have hg_cont : Continuous g := continuous_intervalIntegral_pi hf
  have hg_nn : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ g θ₁ := fun θ₁ hθ₁ =>
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ₂ hθ₂ => hnn θ₁ hθ₁ θ₂ hθ₂
  have hg_pos : 0 < g θ₁₀ :=
    intervalIntegral_pos_of_nonneg_of_pos_at (hf.comp (continuous_const.prodMk continuous_id))
      (fun θ₂ hθ₂ => hnn θ₁₀ h1 θ₂ hθ₂) h2 hpos
  exact intervalIntegral_pos_of_nonneg_of_pos_at hg_cont hg_nn h1 hg_pos

private theorem vandermonde_pos_near_pi_zero :
    ∀ δ : ℝ, 0 < δ → ∃ θ₁ ∈ Set.Icc (-Real.pi) Real.pi,
      |θ₁ - Real.pi| < δ ∧ 0 < su3VandermondeSq θ₁ 0 := by
  intro δ hδ
  have hpi : 0 < Real.pi := Real.pi_pos
  let r : ℝ := min (δ / 2) (Real.pi / 2)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt_delta : r < δ := by
    dsimp [r]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hr_le_pi2 : r ≤ Real.pi / 2 := min_le_right _ _
  refine ⟨Real.pi - r, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [abs_of_nonpos (by linarith)]; linarith
  · have hpos_sq : su3VandermondeSq (Real.pi - r) 0 ≠ 0 := by
      intro h0
      have halt : altPoly 2 1 0 (Real.pi - r) 0 = 0 := by
        have hsq := su3VandermondeSq_eq_altPoly (Real.pi - r) 0
        rw [h0, Complex.ofReal_zero] at hsq
        have hn := congrArg norm hsq.symm
        simpa [norm_mul] using hn
      have hcases : Complex.exp (Complex.I * ((Real.pi - r : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) ∨
          Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (((Real.pi - r : ℝ) : ℂ) + ((0 : ℝ) : ℂ))) ∨
          Complex.exp (-Complex.I * (((Real.pi - r : ℝ) : ℂ) + ((0 : ℝ) : ℂ))) =
            Complex.exp (Complex.I * ((Real.pi - r : ℝ) : ℂ)) := by
        change altPoly (2 : ℕ) (1 : ℕ) (0 : ℕ) (Real.pi - r) 0 = 0 at halt
        rw [altPoly_eq_nat_ring] at halt
        have hfac : altPolyRing 2 1 0
            (Complex.exp (Complex.I * ((Real.pi - r : ℝ) : ℂ)))
            (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))
            (Complex.exp (-Complex.I * (((Real.pi - r : ℝ) : ℂ) + ((0 : ℝ) : ℂ)))) =
          -((Complex.exp (Complex.I * ((Real.pi - r : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) -
              Complex.exp (-Complex.I * (((Real.pi - r : ℝ) : ℂ) + ((0 : ℝ) : ℂ)))) *
            (Complex.exp (-Complex.I * (((Real.pi - r : ℝ) : ℂ) + ((0 : ℝ) : ℂ))) -
              Complex.exp (Complex.I * ((Real.pi - r : ℝ) : ℂ)))) := by
          unfold altPolyRing; ring
        rw [halt, eq_comm, neg_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
          sub_eq_zero] at hfac
        tauto
      have no_2pi : ∀ k : ℤ, ¬(Real.pi - r = (k : ℝ) * (2 * Real.pi)) := by
        intro k hk
        have hk_lt1 : (k : ℝ) < 1 := by nlinarith
        have hk_gt0 : 0 < (k : ℝ) := by nlinarith
        have : (0 : ℤ) < k := Int.cast_pos.mp hk_gt0
        have : k < 1 := by exact_mod_cast hk_lt1
        omega
      rcases hcases with h | h | h
      · rw [Complex.exp_eq_exp_iff_exists_int] at h
        rcases h with ⟨k, hk⟩
        have him := congrArg Complex.im hk
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          zero_mul, add_zero, one_mul, mul_zero, zero_add] at him
        exact no_2pi k (by simpa using him)
      · rw [Complex.exp_eq_exp_iff_exists_int] at h
        rcases h with ⟨k, hk⟩
        have him := congrArg Complex.im hk
        simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          zero_mul, add_zero, mul_zero, zero_add] at him
        have him' : (0 : ℝ) = -(Real.pi - r) + (k : ℝ) * (2 * Real.pi) := by simpa using him
        exact no_2pi k (by linarith)
      · rw [Complex.exp_eq_exp_iff_exists_int] at h
        rcases h with ⟨k, hk⟩
        have him := congrArg Complex.im hk
        simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          zero_mul, add_zero, one_mul, mul_zero, zero_add] at him
        have him' : -(Real.pi - r) = (Real.pi - r) + (k : ℝ) * (2 * Real.pi) := by simpa using him
        have h2 : Real.pi - r = (-k : ℤ) * Real.pi := by push_cast; linarith
        have hk1 : (-k : ℤ) ≤ 0 ∨ 1 ≤ (-k : ℤ) := by omega
        rcases hk1 with hle | hge
        · have : ((-k : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
          nlinarith
        · have : (1 : ℝ) ≤ ((-k : ℤ) : ℝ) := by exact_mod_cast hge
          nlinarith
    exact lt_of_le_of_ne (su3VandermondeSq_nonneg _ _) hpos_sq.symm

theorem su3PlaqZ_pos (β : ℝ) : 0 < su3PlaqZ β := by
  unfold su3PlaqZ
  rw [su3CharCoeff_eq_real_weyl]
  refine mul_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 6 * (2 * Real.pi) ^ 2)) ?_
  have hint_pos : 0 < ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
      su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂) *
        (su3Char 0 0 θ₁ θ₂).re := by
    rcases vandermonde_pos_near_pi_zero 1 zero_lt_one with ⟨θ₁₀, hθ₁₀, _, hvpos⟩
    refine double_integral_pos_of_nonneg_of_pos_at ?_ ?_ hθ₁₀
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩ ?_
    · exact ((continuous_su3VandermondeSq.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_su3CosTrace))).mul
        (Complex.continuous_re.comp (continuous_su3Char 0 0)))
    · intro θ₁ _ θ₂ _
      simp only [su3Char_zero_zero, Complex.one_re, mul_one]
      exact mul_nonneg (su3VandermondeSq_nonneg θ₁ θ₂) (Real.exp_nonneg _)
    · simp only [su3Char_zero_zero, Complex.one_re, mul_one]
      exact mul_pos hvpos (Real.exp_pos _)
  exact hint_pos

theorem su3CharCoeff_lt_dim_mul_plaqZ {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) (β : ℝ) :
    su3CharCoeff p q β < (irrepDim p q : ℝ) * su3PlaqZ β := by
  let f₀ : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
    su3VandermondeSq θ₁ θ₂ * Real.exp ((β / 3) * su3CosTrace θ₁ θ₂)
  let rhs : ℝ := (6 * (2 * Real.pi) ^ 2)⁻¹ *
    ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
      f₀ θ₁ θ₂ * ((irrepDim p q : ℝ) - (su3Char p q θ₁ θ₂).re)
  have hf₀_cont : Continuous (fun x : ℝ × ℝ => f₀ x.1 x.2) :=
    continuous_su3VandermondeSq.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_su3CosTrace))
  have hf₀_in : ∀ θ₁ : ℝ, Continuous (fun θ₂ : ℝ => f₀ θ₁ θ₂) := fun θ₁ =>
    continuous_snd_apply (f := f₀) hf₀_cont θ₁
  have hf₀_re_cont : Continuous (fun x : ℝ × ℝ => f₀ x.1 x.2 * (su3Char p q x.1 x.2).re) :=
    hf₀_cont.mul (Complex.continuous_re.comp (continuous_su3Char p q))
  have hf₀_re_in : ∀ θ₁ : ℝ, Continuous (fun θ₂ : ℝ => f₀ θ₁ θ₂ * (su3Char p q θ₁ θ₂).re) :=
    fun θ₁ => continuous_snd_apply (f := fun a b => f₀ a b * (su3Char p q a b).re) hf₀_re_cont θ₁
  have hdiff : (irrepDim p q : ℝ) * su3PlaqZ β - su3CharCoeff p q β = rhs := by
    unfold su3PlaqZ
    rw [su3CharCoeff_eq_real_weyl 0 0 β, su3CharCoeff_eq_real_weyl p q β]
    have hmul_out :
        (irrepDim p q : ℝ) *
            ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
              f₀ θ₁ θ₂ * (su3Char 0 0 θ₁ θ₂).re =
          ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
            f₀ θ₁ θ₂ * (irrepDim p q : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ₁ _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ₂ _ => ?_
      simp [su3Char_zero_zero]; ring
    have hmul_d : (irrepDim p q : ℝ) * ((6 * (2 * Real.pi) ^ 2)⁻¹ *
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          f₀ θ₁ θ₂ * (su3Char 0 0 θ₁ θ₂).re) =
        (6 * (2 * Real.pi) ^ 2)⁻¹ *
          ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
            f₀ θ₁ θ₂ * (irrepDim p q : ℝ) := by
      rw [mul_left_comm, hmul_out]
    change (irrepDim p q : ℝ) * ((6 * (2 * Real.pi) ^ 2)⁻¹ *
        ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
          f₀ θ₁ θ₂ * (su3Char 0 0 θ₁ θ₂).re) -
        (6 * (2 * Real.pi) ^ 2)⁻¹ *
          ∫ θ₁ in (-Real.pi)..Real.pi, ∫ θ₂ in (-Real.pi)..Real.pi,
            f₀ θ₁ θ₂ * (su3Char p q θ₁ θ₂).re = rhs
    rw [hmul_d, ← mul_sub]
    dsimp [rhs]
    congr 1
    rw [← intervalIntegral.integral_sub
      ((continuous_intervalIntegral_pi (f := fun a b => f₀ a b * (irrepDim p q : ℝ))
        (hf₀_cont.mul continuous_const)).intervalIntegrable _ _)
      ((continuous_intervalIntegral_pi
        (f := fun a b => f₀ a b * (su3Char p q a b).re) hf₀_re_cont).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ₁ _ => ?_
    have hi1 : IntervalIntegrable (fun θ₂ : ℝ => f₀ θ₁ θ₂ * (irrepDim p q : ℝ))
        volume (-Real.pi) Real.pi :=
      ((hf₀_in θ₁).mul continuous_const).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ₂ : ℝ => f₀ θ₁ θ₂ * (su3Char p q θ₁ θ₂).re)
        volume (-Real.pi) Real.pi :=
      (hf₀_re_in θ₁).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun θ₂ _ => ?_
    ring
  have hpos_rhs : 0 < rhs := by
    dsimp [rhs, f₀]
    refine mul_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 6 * (2 * Real.pi) ^ 2)) ?_
    have hlt_pi0 : (su3Char p q Real.pi 0).re < (irrepDim p q : ℝ) :=
      lt_of_le_of_lt (Complex.re_le_norm _) (norm_su3Char_pi_zero_lt hpq)
    have hcont_th : Continuous (fun θ : ℝ => (su3Char p q θ 0).re) :=
      Complex.continuous_re.comp
        (continuous_fst_apply (f := su3Char p q) (continuous_su3Char p q) 0)
    rcases Metric.continuousAt_iff.mp hcont_th.continuousAt
        (((irrepDim p q : ℝ) - (su3Char p q Real.pi 0).re) / 2)
        (half_pos (sub_pos.mpr hlt_pi0)) with ⟨δ, hδ, hball⟩
    rcases vandermonde_pos_near_pi_zero δ hδ with ⟨θ₁₀, hθ₁₀, hdist, hvpos⟩
    have hgap : (su3Char p q θ₁₀ 0).re < (irrepDim p q : ℝ) := by
      have hd := hball (by simpa [Real.dist_eq] using hdist)
      rw [Real.dist_eq, abs_sub_lt_iff] at hd
      linarith
    refine double_integral_pos_of_nonneg_of_pos_at ?_ ?_ hθ₁₀
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩ ?_
    · exact ((continuous_su3VandermondeSq.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_su3CosTrace))).mul
        (continuous_const.sub (Complex.continuous_re.comp (continuous_su3Char p q))))
    · intro θ₁ _ θ₂ _
      have hre : (su3Char p q θ₁ θ₂).re ≤ (irrepDim p q : ℝ) :=
        (Complex.re_le_norm _).trans (norm_su3Char_le p q θ₁ θ₂)
      exact mul_nonneg (mul_nonneg (su3VandermondeSq_nonneg θ₁ θ₂) (Real.exp_nonneg _))
        (sub_nonneg.mpr hre)
    · exact mul_pos (mul_pos hvpos (Real.exp_pos _)) (sub_pos.mpr hgap)
  linarith [hdiff, hpos_rhs]

theorem su3CharRatio_lt_one {p q : ℕ} (hpq : p ≠ 0 ∨ q ≠ 0) (β : ℝ) :
    su3CharRatio p q β < 1 := by
  unfold su3CharRatio
  have hz := su3PlaqZ_pos β
  have hd : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  rw [div_lt_one (mul_pos hd hz)]
  exact su3CharCoeff_lt_dim_mul_plaqZ hpq β

theorem su3CharRatio_conj (p q : ℕ) (β : ℝ) :
    su3CharRatio p q β = su3CharRatio q p β := by
  unfold su3CharRatio
  rw [su3CharCoeff_conj p q β, irrepDim_symm p q]

@[simp]
theorem su3CharRatio_zero_zero (β : ℝ) : su3CharRatio 0 0 β = 1 := by
  unfold su3CharRatio
  change su3PlaqZ β / ((irrepDim 0 0 : ℝ) * su3PlaqZ β) = 1
  rw [irrepDim_zero_zero, Nat.cast_one, one_mul, div_self (su3PlaqZ_pos β).ne']

end

end BotgeAnalysisLean
