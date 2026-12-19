/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3AlcoveFlag
public import BotgeAnalysisLean.SU3BernoulliVolumes

/-!
# Parabolic 1-Puncture Moduli Volumes, Degree-9 Chamber Polynomial, and Wall Crossing

Develops the odd-`k = 2g - 1` specialization of `integral_triple_periodizedBernoulli`:
1. Weyl sine denominator `su3WeylJ` with `(su3WeylJ θ₁ θ₂ : ℂ) = Complex.I * altPoly 2 1 0 θ₁ θ₂`.
2. Parabolic 1-puncture volume `su3ParabolicVol g θ₁ θ₂` (`g ≥ 2`), reality, and topological limit
   `lim_{t → 0⁺} Z_{Σ_{g,1}}^{(0)}(t; diag(e^{iθ₁}, e^{iθ₂}, e^{-i(θ₁+θ₂)})) = V_{g,1}(θ₁, θ₂)`.
3. Odd-`k = 2g - 1` triple-Bernoulli formula for `J(θ₁, θ₂) · V_{g,1}(θ₁, θ₂)` for all `g ≥ 2`.
4. Explicit degree-9 `g = 2` chamber polynomials `su3ParabolicChamber1` (`0 < u₁ < u₂ < 1`) and
   `su3ParabolicChamber2` (`0 < u₂ < u₁ < 1`), 5th-order Jeffrey–Kirwan wall jump across `u₁ = u₂`,
   and the `(+1, +1)` Weyl-alcove shift into `(0, 1)²` bisected by `θ₂ = 0`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter MeasureTheory Topology

open scoped Nat

/-! ### Weyl Denominator and Parabolic 1-Puncture Volume -/

/-- Real Weyl sine denominator
`J(θ₁, θ₂) = 8 sin((θ₁ - θ₂)/2) sin((θ₁ + 2θ₂)/2) sin((2θ₁ + θ₂)/2)`. -/
noncomputable def su3WeylJ (θ₁ θ₂ : ℝ) : ℝ :=
  8 * Real.sin ((θ₁ - θ₂) / 2) * Real.sin ((θ₁ + 2 * θ₂) / 2) * Real.sin ((2 * θ₁ + θ₂) / 2)

theorem su3WeylJ_ofReal_eq (θ₁ θ₂ : ℝ) :
    (su3WeylJ θ₁ θ₂ : ℂ) = Complex.I * altPoly 2 1 0 θ₁ θ₂ := by
  have hsin : ∀ a : ℂ, Complex.sin a =
      (Complex.exp (Complex.I * a) - Complex.exp (-Complex.I * a)) /
        (2 * Complex.I) := fun a => by
    rw [Complex.sin]
    have hi : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [show -a * Complex.I = -Complex.I * a by ring,
      show a * Complex.I = Complex.I * a by ring]
    field_simp [hi]
    ring_nf
    rw [Complex.I_sq]
    ring
  unfold su3WeylJ altPoly
  push_cast
  rw [hsin, hsin, hsin]
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  let α : ℂ := ((θ₁ : ℂ) - (θ₂ : ℂ)) / 2
  let β : ℂ := ((θ₁ : ℂ) + 2 * (θ₂ : ℂ)) / 2
  let γ : ℂ := (2 * (θ₁ : ℂ) + (θ₂ : ℂ)) / 2
  have heq : 8 * ((Complex.exp (Complex.I * α) - Complex.exp (-Complex.I * α)) / (2 * Complex.I)) *
      ((Complex.exp (Complex.I * β) - Complex.exp (-Complex.I * β)) / (2 * Complex.I)) *
      ((Complex.exp (Complex.I * γ) - Complex.exp (-Complex.I * γ)) / (2 * Complex.I)) =
      Complex.I *
        ((Complex.exp (Complex.I * α) - Complex.exp (-Complex.I * α)) *
          (Complex.exp (Complex.I * β) - Complex.exp (-Complex.I * β)) *
          (Complex.exp (Complex.I * γ) - Complex.exp (-Complex.I * γ))) := by
    field_simp [hi]
    rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
    norm_num
    left; left; ring
  change 8 * ((Complex.exp (Complex.I * α) - Complex.exp (-Complex.I * α)) / (2 * Complex.I)) *
      ((Complex.exp (Complex.I * β) - Complex.exp (-Complex.I * β)) / (2 * Complex.I)) *
      ((Complex.exp (Complex.I * γ) - Complex.exp (-Complex.I * γ)) / (2 * Complex.I)) = _
  rw [heq]
  congr 1
  have hexp_mul : ∀ x y : ℂ, Complex.exp x * Complex.exp y = Complex.exp (x + y) :=
    fun x y => (Complex.exp_add x y).symm
  have hprod :
      (Complex.exp (Complex.I * α) - Complex.exp (-Complex.I * α)) *
        (Complex.exp (Complex.I * β) - Complex.exp (-Complex.I * β)) *
        (Complex.exp (Complex.I * γ) - Complex.exp (-Complex.I * γ)) =
      Complex.exp (Complex.I * (α + β + γ)) - Complex.exp (Complex.I * (α + β - γ)) -
        Complex.exp (Complex.I * (α - β + γ)) + Complex.exp (Complex.I * (α - β - γ)) -
        Complex.exp (Complex.I * (-α + β + γ)) + Complex.exp (Complex.I * (-α + β - γ)) +
        Complex.exp (Complex.I * (-α - β + γ)) - Complex.exp (Complex.I * (-α - β - γ)) := by
    simp only [sub_mul, mul_sub, hexp_mul]
    ring_nf
  rw [hprod]
  have h1 : Complex.exp (Complex.I * (α + β - γ)) = 1 := by
    rw [show α + β - γ = 0 by dsimp [α, β, γ]; ring, mul_zero, Complex.exp_zero]
  have h2 : Complex.exp (Complex.I * (-α - β + γ)) = 1 := by
    rw [show -α - β + γ = 0 by dsimp [α, β, γ]; ring, mul_zero, Complex.exp_zero]
  rw [h1, h2]
  unfold weylWeight
  have ha1 : Complex.I * (α + β + γ) =
      Complex.I * (((((2 : ℤ) - 0 : ℤ) : ℝ) * θ₁ + (((1 : ℤ) - 0 : ℤ) : ℝ) * θ₂ : ℝ) : ℂ) := by
    dsimp [α, β, γ]; push_cast; ring
  have ha2 : Complex.I * (α - β + γ) =
      Complex.I * (((((2 : ℤ) - 1 : ℤ) : ℝ) * θ₁ + (((0 : ℤ) - 1 : ℤ) : ℝ) * θ₂ : ℝ) : ℂ) := by
    dsimp [α, β, γ]; push_cast; ring
  have ha3 : Complex.I * (-α + β + γ) =
      Complex.I * (((((1 : ℤ) - 0 : ℤ) : ℝ) * θ₁ + (((2 : ℤ) - 0 : ℤ) : ℝ) * θ₂ : ℝ) : ℂ) := by
    dsimp [α, β, γ]; push_cast; ring
  have ha4 : Complex.I * (α - β - γ) =
      Complex.I * (((((1 : ℤ) - 2 : ℤ) : ℝ) * θ₁ + (((0 : ℤ) - 2 : ℤ) : ℝ) * θ₂ : ℝ) : ℂ) := by
    dsimp [α, β, γ]; push_cast; ring
  have ha5 : Complex.I * (-α + β - γ) =
      Complex.I * (((((0 : ℤ) - 1 : ℤ) : ℝ) * θ₁ + (((2 : ℤ) - 1 : ℤ) : ℝ) * θ₂ : ℝ) : ℂ) := by
    dsimp [α, β, γ]; push_cast; ring
  have ha6 : Complex.I * (-α - β - γ) =
      Complex.I * (((((0 : ℤ) - 2 : ℤ) : ℝ) * θ₁ + (((1 : ℤ) - 2 : ℤ) : ℝ) * θ₂ : ℝ) : ℂ) := by
    dsimp [α, β, γ]; push_cast; ring
  rw [ha1, ha2, ha3, ha4, ha5, ha6]
  ring

/-- Complex parabolic 1-puncture volume series `∑_{p,q ≥ 0} d_{p,q}^{1-2g} χ_{p,q}(θ₁, θ₂)`. -/
noncomputable def su3ParabolicVolC (g : ℕ) (θ₁ θ₂ : ℝ) : ℂ :=
  ∑' r : ℕ × ℕ, (irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.1 r.2 θ₁ θ₂

/-- Real parabolic 1-puncture volume `V_{g,1}(θ₁, θ₂)` (`g ≥ 2`). -/
noncomputable def su3ParabolicVol (g : ℕ) (θ₁ θ₂ : ℝ) : ℝ :=
  (su3ParabolicVolC g θ₁ θ₂).re

private theorem norm_su3Char_le' (p q : ℕ) (θ₁ θ₂ : ℝ) :
    ‖su3Char p q θ₁ θ₂‖ ≤ (irrepDim p q : ℝ) := by
  rw [← su3MatChar_su3Diag p q θ₁ θ₂]
  exact norm_su3MatChar_le p q (su3Diag θ₁ θ₂)

theorem summable_su3ParabolicVolC {g : ℕ} (hg : 2 ≤ g) (θ₁ θ₂ : ℝ) :
    Summable (fun r : ℕ × ℕ =>
      (irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.1 r.2 θ₁ θ₂) := by
  refine Summable.of_norm_bounded (summable_inv_irrepDim_pow (s := 2 * g - 2) (by omega))
    fun r => ?_
  have hd_pos : (0 : ℝ) < (irrepDim r.1 r.2 : ℝ) := Nat.cast_pos.mpr (irrepDim_pos r.1 r.2)
  rw [norm_mul, norm_zpow, Complex.norm_natCast]
  calc (irrepDim r.1 r.2 : ℝ) ^ (1 - 2 * (g : ℤ)) * ‖su3Char r.1 r.2 θ₁ θ₂‖
      ≤ (irrepDim r.1 r.2 : ℝ) ^ (1 - 2 * (g : ℤ)) * (irrepDim r.1 r.2 : ℝ) :=
        mul_le_mul_of_nonneg_left (norm_su3Char_le' r.1 r.2 θ₁ θ₂) (zpow_nonneg hd_pos.le _)
    _ = (irrepDim r.1 r.2 : ℝ) ^ (1 - 2 * (g : ℤ) + 1) := by
        rw [← zpow_add_one₀ hd_pos.ne']
    _ = ((irrepDim r.1 r.2 : ℝ) ^ (2 * g - 2))⁻¹ := by
        rw [show 1 - 2 * (g : ℤ) + 1 = -(((2 * g - 2 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast]

private theorem star_su3Char_eq (p q : ℕ) (θ₁ θ₂ : ℝ) :
    star (su3Char p q θ₁ θ₂) = su3Char q p θ₁ θ₂ :=
  su3Char_conj_symm p q θ₁ θ₂

theorem su3ParabolicVolC_im_eq_zero (g : ℕ) (θ₁ θ₂ : ℝ) :
    (su3ParabolicVolC g θ₁ θ₂).im = 0 := by
  let e : ℕ × ℕ ≃ ℕ × ℕ := Equiv.prodComm ℕ ℕ
  have hconj : star (su3ParabolicVolC g θ₁ θ₂) = su3ParabolicVolC g θ₁ θ₂ := by
    rw [su3ParabolicVolC, Complex.star_def, Complex.conj_tsum]
    calc ∑' r : ℕ × ℕ, starRingEnd ℂ
            ((irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.1 r.2 θ₁ θ₂)
        = ∑' r : ℕ × ℕ,
            (irrepDim r.2 r.1 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.2 r.1 θ₁ θ₂ := by
          refine tsum_congr fun r => ?_
          rw [map_mul, map_zpow₀, Complex.conj_natCast, irrepDim_symm r.2 r.1,
            ← Complex.star_def, star_su3Char_eq]
      _ = _ := e.tsum_eq (fun r : ℕ × ℕ =>
          (irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.1 r.2 θ₁ θ₂)
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem su3ParabolicVol_ofReal_eq (g : ℕ) (θ₁ θ₂ : ℝ) :
    (su3ParabolicVol g θ₁ θ₂ : ℂ) = su3ParabolicVolC g θ₁ θ₂ :=
  Complex.ext rfl (su3ParabolicVolC_im_eq_zero g θ₁ θ₂).symm

theorem tendsto_su3GenusBorderZ_one_zero {g : ℕ} (hg : 2 ≤ g) (θ₁ θ₂ : ℝ) :
    Tendsto (fun t : ℝ => su3GenusBorderZ g 0 t (fun _ : Fin 1 => su3Diag θ₁ θ₂))
      (𝓝[>] 0) (nhds (su3ParabolicVol g θ₁ θ₂ : ℂ)) := by
  rw [su3ParabolicVol_ofReal_eq]
  unfold su3ParabolicVolC
  have hbound : Summable (fun r : ℕ × ℕ => ((irrepDim r.1 r.2 : ℝ) ^ (2 * g - 2))⁻¹) :=
    summable_inv_irrepDim_pow (by omega)
  let F : ℝ → ℕ × ℕ → ℂ := fun t r =>
    (irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.1 r.2 θ₁ θ₂ *
      Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))
  have hlim : Tendsto (fun t : ℝ => ∑' r : ℕ × ℕ, F t r) (𝓝[>] 0)
      (nhds (∑' r : ℕ × ℕ,
        (irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.1 r.2 θ₁ θ₂)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun r => ?_) ?_
    · have hexp_lim : Tendsto (fun t : ℝ =>
          Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) (𝓝[>] 0) (nhds 1) := by
        have hc : Continuous (fun t : ℝ =>
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) :=
          Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.div_const 2).neg).mul continuous_const)
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hterm := hexp_lim.const_mul
        ((irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.1 r.2 θ₁ θ₂)
      rw [mul_one] at hterm
      exact hterm.congr fun t => by dsimp only [F]
    · filter_upwards [self_mem_nhdsWithin] with t ht r
      dsimp only [F]
      have hd_pos : (0 : ℝ) < (irrepDim r.1 r.2 : ℝ) := Nat.cast_pos.mpr (irrepDim_pos r.1 r.2)
      rw [norm_mul, norm_mul, norm_zpow, Complex.norm_natCast, Complex.norm_exp]
      have hre : (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)).re =
          -(t / 2) * irrepCasimir r.1 r.2 := by simp [Complex.mul_re, Complex.div_ofNat_re]
      rw [hre]
      have hexp_le : Real.exp (-(t / 2) * irrepCasimir r.1 r.2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hc := irrepCasimir_nonneg r.1 r.2
        have ht0 : 0 < t := ht
        nlinarith
      calc (irrepDim r.1 r.2 : ℝ) ^ (1 - 2 * (g : ℤ)) * ‖su3Char r.1 r.2 θ₁ θ₂‖ *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2)
          ≤ (irrepDim r.1 r.2 : ℝ) ^ (1 - 2 * (g : ℤ)) * (irrepDim r.1 r.2 : ℝ) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (norm_su3Char_le' r.1 r.2 θ₁ θ₂)
              (zpow_nonneg hd_pos.le _)) hexp_le (Real.exp_pos _).le (by positivity)
        _ = ((irrepDim r.1 r.2 : ℝ) ^ (2 * g - 2))⁻¹ := by
            rw [mul_one, ← zpow_add_one₀ hd_pos.ne',
              show 1 - 2 * (g : ℤ) + 1 = -(((2 * g - 2 : ℕ) : ℤ)) by omega,
              zpow_neg, zpow_natCast]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [su3GenusBorderZ_eq_tsum g 0 ht (fun _ : Fin 1 => su3Diag θ₁ θ₂)]
  refine tsum_congr fun r => ?_
  dsimp only [F]
  rw [zero_mul, pow_zero, one_mul, Fin.prod_univ_one, su3MatChar_su3Diag,
    show 2 - 2 * (g : ℤ) - ((1 : ℕ) : ℤ) = 1 - 2 * (g : ℤ) by omega]

/-! ### Odd-`k = 2g - 1` Triple-Bernoulli Specialization -/

/-- Exact odd-`k = 2g - 1` triple-Bernoulli representation of `J(θ₁, θ₂) · V_{g,1}(θ₁, θ₂)`
for all `g ≥ 2`. -/
theorem su3WeylJ_mul_su3ParabolicVol_eq_bernoulli {g : ℕ} (hg : 2 ≤ g) (θ₁ θ₂ : ℝ) :
    su3WeylJ θ₁ θ₂ * su3ParabolicVol g θ₁ θ₂ =
      (-1 : ℝ) ^ (g + 1) * 2 ^ (2 * g - 1) * (2 * Real.pi) ^ (3 * (2 * g - 1)) /
          (((2 * g - 1)! : ℝ) ^ 3) *
        ∫ x in (0 : ℝ)..1,
          periodizedBernoulli (2 * g - 1) (x : UnitAddCircle) *
            periodizedBernoulli (2 * g - 1) (((x + θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle)) *
            periodizedBernoulli (2 * g - 1)
              (((x + (θ₁ + θ₂) / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
  let k : ℕ := 2 * g - 1
  have hk : 2 ≤ k := by omega
  have hkodd : Odd k := ⟨g - 1, by omega⟩
  let u₁ : ℝ := θ₁ / (2 * Real.pi)
  let u₂ : ℝ := (θ₁ + θ₂) / (2 * Real.pi)
  have hmaster := integral_triple_periodizedBernoulli hk u₁ u₂
  have hsum := tsum_int_pair_eq_six_chambers
    (summable_triple_bernoulli_rhs hk u₁ u₂)
    (fun n hn => by
      have h0 : (-(n.1 + n.2) * n.1 * n.2 : ℤ) = 0 := by rcases hn with h | h | h <;> simp [h]
      rw [h0, Int.cast_zero, zero_pow (by omega), div_zero])
  have h6 : ∀ r : ℕ × ℕ,
      ∑ i : Fin 6,
        Complex.exp (2 * Real.pi * Complex.I *
          (((su3ChamberEmb (i, r)).1 : ℂ) * u₁ + ((su3ChamberEmb (i, r)).2 : ℂ) * u₂)) /
          ((-((su3ChamberEmb (i, r)).1 + (su3ChamberEmb (i, r)).2) *
            (su3ChamberEmb (i, r)).1 * (su3ChamberEmb (i, r)).2 : ℤ) : ℂ) ^ k =
        -(1 / ((2 : ℂ) ^ k * (irrepDim r.1 r.2 : ℂ) ^ k)) *
          altPoly (irrepShift r.1 r.2).1 (irrepShift r.1 r.2).2.1
            (irrepShift r.1 r.2).2.2 θ₁ θ₂ := fun r => by
    rcases r with ⟨p, q⟩
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    have hphase : ∀ n : ℤ × ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((n.1 : ℂ) * u₁ + (n.2 : ℂ) * u₂)) =
          weylWeight (n.1 + n.2) n.2 0 θ₁ θ₂ := fun n => by
      unfold weylWeight
      dsimp only [u₁, u₂]
      congr 1
      push_cast
      field_simp [hpi]
      ring
    have hden : ∀ i : Fin 6,
        ((-((su3ChamberEmb (i, (p, q))).1 + (su3ChamberEmb (i, (p, q))).2) *
          (su3ChamberEmb (i, (p, q))).1 * (su3ChamberEmb (i, (p, q))).2 : ℤ) : ℂ) ^ k =
        (if i.val < 3 then (-1 : ℂ) else (1 : ℂ)) *
          ((2 : ℂ) ^ k * (irrepDim p q : ℂ) ^ k) := fun i => by
      rw [su3ChamberEmb_prod i p q]
      push_cast
      split_ifs
      · rw [mul_pow, show (-2 : ℂ) = (-1 : ℂ) * 2 by ring, mul_pow, hkodd.neg_pow]; ring
      · rw [mul_pow]; ring
    simp_rw [hphase, hden]
    rw [Fin.sum_univ_six]
    simp only [su3ChamberEmb, show ((0 : Fin 6) : ℕ) < 3 by decide,
      show ((1 : Fin 6) : ℕ) < 3 by decide, show ((2 : Fin 6) : ℕ) < 3 by decide,
      show ¬ ((3 : Fin 6) : ℕ) < 3 by decide, show ¬ ((4 : Fin 6) : ℕ) < 3 by decide,
      show ¬ ((5 : Fin 6) : ℕ) < 3 by decide, ↓reduceIte]
    have hw1 : weylWeight (-(p + q + 2 : ℤ) + (p + 1 : ℤ)) (p + 1 : ℤ) 0 θ₁ θ₂ =
        weylWeight 0 (p + q + 2 : ℕ) (q + 1 : ℕ) θ₁ θ₂ := by
      rw [← weylWeight_shift _ _ _ (q + 1 : ℤ)]; congr 1 <;> omega
    have hw2 : weylWeight ((q + 1 : ℤ) + -(p + q + 2 : ℤ)) (-(p + q + 2 : ℤ)) 0 θ₁ θ₂ =
        weylWeight (q + 1 : ℕ) 0 (p + q + 2 : ℕ) θ₁ θ₂ := by
      rw [← weylWeight_shift _ _ _ (p + q + 2 : ℤ)]; congr 1 <;> omega
    have hw3 : weylWeight (-(q + 1 : ℤ) + -(p + 1 : ℤ)) (-(p + 1 : ℤ)) 0 θ₁ θ₂ =
        weylWeight 0 (q + 1 : ℕ) (p + q + 2 : ℕ) θ₁ θ₂ := by
      rw [← weylWeight_shift _ _ _ (p + q + 2 : ℤ)]; congr 1 <;> omega
    have hw4 : weylWeight ((p + q + 2 : ℤ) + -(q + 1 : ℤ)) (-(q + 1 : ℤ)) 0 θ₁ θ₂ =
        weylWeight (p + q + 2 : ℕ) 0 (q + 1 : ℕ) θ₁ θ₂ := by
      rw [← weylWeight_shift _ _ _ (q + 1 : ℤ)]; congr 1 <;> omega
    have hw0 : weylWeight ((p + 1 : ℤ) + (q + 1 : ℤ)) (q + 1 : ℤ) 0 θ₁ θ₂ =
        weylWeight (p + q + 2 : ℕ) (q + 1 : ℕ) 0 θ₁ θ₂ := by congr 1; omega
    have hw5 : weylWeight (-(p + 1 : ℤ) + (p + q + 2 : ℤ)) (p + q + 2 : ℤ) 0 θ₁ θ₂ =
        weylWeight (q + 1 : ℕ) (p + q + 2 : ℕ) 0 θ₁ θ₂ := by congr 1; omega
    rw [hw0, hw1, hw2, hw3, hw4, hw5]
    unfold irrepShift altPoly
    ring
  rw [hsum, tsum_congr h6] at hmaster
  have hmul : ∀ r : ℕ × ℕ,
      -(1 / ((2 : ℂ) ^ k * (irrepDim r.1 r.2 : ℂ) ^ k)) *
        altPoly (irrepShift r.1 r.2).1 (irrepShift r.1 r.2).2.1
          (irrepShift r.1 r.2).2.2 θ₁ θ₂ =
      (Complex.I / (2 : ℂ) ^ k * (su3WeylJ θ₁ θ₂ : ℂ)) *
        ((irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.1 r.2 θ₁ θ₂) := fun r => by
    rw [← su3Char_mul_altPoly r.1 r.2 θ₁ θ₂, su3WeylJ_ofReal_eq]
    have hd_ne : (irrepDim r.1 r.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos r.1 r.2).ne'
    have hpow : ((irrepDim r.1 r.2 : ℂ) ^ k)⁻¹ =
        (irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) := by
      rw [show 1 - 2 * (g : ℤ) = -((k : ℤ)) by omega, zpow_neg, zpow_natCast]
    calc -(1 / ((2 : ℂ) ^ k * (irrepDim r.1 r.2 : ℂ) ^ k)) *
            (su3Char r.1 r.2 θ₁ θ₂ * altPoly 2 1 0 θ₁ θ₂)
        = (-(1 : ℂ) / (2 : ℂ) ^ k * altPoly 2 1 0 θ₁ θ₂) *
            (((irrepDim r.1 r.2 : ℂ) ^ k)⁻¹ * su3Char r.1 r.2 θ₁ θ₂) := by ring
      _ = (Complex.I / (2 : ℂ) ^ k * (Complex.I * altPoly 2 1 0 θ₁ θ₂)) *
            ((irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.1 r.2 θ₁ θ₂) := by
          rw [hpow]
          have hI : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
          linear_combination -(1 / (2 : ℂ) ^ k * altPoly 2 1 0 θ₁ θ₂ *
            ((irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.1 r.2 θ₁ θ₂)) * hI
  rw [tsum_congr hmul, tsum_mul_left,
    show (∑' r : ℕ × ℕ, (irrepDim r.1 r.2 : ℂ) ^ (1 - 2 * (g : ℤ)) * su3Char r.1 r.2 θ₁ θ₂) =
      su3ParabolicVolC g θ₁ θ₂ from rfl, ← su3ParabolicVol_ofReal_eq] at hmaster
  have hi_pow : Complex.I ^ (3 * k) = (-1 : ℂ) ^ g * Complex.I := by
    rw [show 3 * k = 2 * (3 * g - 2) + 1 by omega, pow_succ, pow_mul, Complex.I_sq,
      show 3 * g - 2 = 2 * (g - 1) + g by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hsign : -((k ! : ℂ) ^ 3) / (2 * Real.pi * Complex.I) ^ (3 * k) *
      (Complex.I / (2 : ℂ) ^ k) =
      (((-1 : ℝ) ^ (g + 1) * (k ! : ℝ) ^ 3 /
        ((2 : ℝ) ^ k * (2 * Real.pi) ^ (3 * k)) : ℝ) : ℂ) := by
    rw [mul_pow, hi_pow]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (2 * (Real.pi : ℂ)) ^ (3 * k) ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero])
    have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hs1 : (-1 : ℂ) ^ g ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsg : (-1 : ℂ) ^ g * (-1 : ℂ) ^ g = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    push_cast
    rw [pow_succ]
    field_simp [hI, hpi, h2k, hs1]
    rw [pow_succ (-1 : ℂ) g]
    have hsq : ((-1 : ℂ) ^ g) ^ 2 = 1 := by rw [sq, hsg]
    linear_combination (k ! : ℂ) ^ 3 * hsq
  have hmaster' : ((∫ x in (0 : ℝ)..1,
      periodizedBernoulli k (x : UnitAddCircle) *
        periodizedBernoulli k (((x + u₁ : ℝ) : UnitAddCircle)) *
        periodizedBernoulli k (((x + u₂ : ℝ) : UnitAddCircle)) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ (g + 1) * (k ! : ℝ) ^ 3 /
        ((2 : ℝ) ^ k * (2 * Real.pi) ^ (3 * k)) : ℝ) : ℂ) *
        ((su3WeylJ θ₁ θ₂ : ℂ) * (su3ParabolicVol g θ₁ θ₂ : ℂ)) := by
    rw [hmaster, ← mul_assoc, ← mul_assoc, hsign]; ring
  have hreal : ∫ x in (0 : ℝ)..1,
      periodizedBernoulli k (x : UnitAddCircle) *
        periodizedBernoulli k (((x + u₁ : ℝ) : UnitAddCircle)) *
        periodizedBernoulli k (((x + u₂ : ℝ) : UnitAddCircle)) =
      ((-1 : ℝ) ^ (g + 1) * (k ! : ℝ) ^ 3 /
        ((2 : ℝ) ^ k * (2 * Real.pi) ^ (3 * k))) * (su3WeylJ θ₁ θ₂ * su3ParabolicVol g θ₁ θ₂) := by
    exact_mod_cast hmaster'
  change su3WeylJ θ₁ θ₂ * su3ParabolicVol g θ₁ θ₂ =
    (-1 : ℝ) ^ (g + 1) * 2 ^ k * (2 * Real.pi) ^ (3 * k) / ((k ! : ℝ) ^ 3) * _
  rw [hreal]
  have hpi : (2 * Real.pi) ^ (3 * k) ≠ 0 := pow_ne_zero _ (by positivity)
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf : (k ! : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ (by positivity)
  have hsg : (-1 : ℝ) ^ (g + 1) * (-1 : ℝ) ^ (g + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  field_simp [hpi, h2k, hf]
  rw [show ((-1 : ℝ) ^ (g + 1)) ^ 2 = (-1 : ℝ) ^ (g + 1) * (-1 : ℝ) ^ (g + 1) by ring,
    hsg, mul_one]

/-! ### Explicit Degree-9 `g = 2` Chamber Polynomials and 5th-Order Wall Jump -/

private theorem deriv_term (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => c * x ^ (n + 1)) (c * ((n + 1 : ℕ) : ℝ) * x ^ n) x := by
  convert (hasDerivAt_pow (n + 1) x).const_mul c using 1
  simp only [Nat.add_sub_cancel]; ring

private noncomputable def b3TripleAntideriv (s₁ s₂ x : ℝ) : ℝ :=
  (1 / 10 : ℝ) * x ^ 10 +
    ((3 * (2 * s₁ + 2 * s₂ - 3) / 2) / 9) * x ^ 9 +
    ((3 * (4 * s₁ ^ 2 + 12 * s₁ * s₂ - 16 * s₁ + 4 * s₂ ^ 2 - 16 * s₂ + 11) / 4) / 8) * x ^ 8 +
    (((8 * s₁ ^ 3 + 72 * s₁ ^ 2 * s₂ - 84 * s₁ ^ 2 + 72 * s₁ * s₂ ^ 2 - 252 * s₁ * s₂ +
        154 * s₁ + 8 * s₂ ^ 3 - 84 * s₂ ^ 2 + 154 * s₂ - 63) / 8) / 7) * x ^ 7 +
    ((3 * (8 * s₁ ^ 3 * s₂ - 8 * s₁ ^ 3 + 24 * s₁ ^ 2 * s₂ ^ 2 - 72 * s₁ ^ 2 * s₂ +
        38 * s₁ ^ 2 + 8 * s₁ * s₂ ^ 3 - 72 * s₁ * s₂ ^ 2 + 116 * s₁ * s₂ - 42 * s₁ -
        8 * s₂ ^ 3 + 38 * s₂ ^ 2 - 42 * s₂ + 11) / 8) / 6) * x ^ 6 +
    (((24 * s₁ ^ 3 * s₂ ^ 2 - 60 * s₁ ^ 3 * s₂ + 26 * s₁ ^ 3 + 24 * s₁ ^ 2 * s₂ ^ 3 -
        180 * s₁ ^ 2 * s₂ ^ 2 + 246 * s₁ ^ 2 * s₂ - 75 * s₁ ^ 2 - 60 * s₁ * s₂ ^ 3 +
        246 * s₁ * s₂ ^ 2 - 240 * s₁ * s₂ + 55 * s₁ + 26 * s₂ ^ 3 - 75 * s₂ ^ 2 +
        55 * s₂ - 9) / 8) / 5) * x ^ 5 +
    (((8 * s₁ ^ 3 * s₂ ^ 3 - 48 * s₁ ^ 3 * s₂ ^ 2 + 52 * s₁ ^ 3 * s₂ - 12 * s₁ ^ 3 -
        48 * s₁ ^ 2 * s₂ ^ 3 + 162 * s₁ ^ 2 * s₂ ^ 2 - 132 * s₁ ^ 2 * s₂ + 24 * s₁ ^ 2 +
        52 * s₁ * s₂ ^ 3 - 132 * s₁ * s₂ ^ 2 + 86 * s₁ * s₂ - 12 * s₁ - 12 * s₂ ^ 3 +
        24 * s₂ ^ 2 - 12 * s₂ + 1) / 8) / 4) * x ^ 4 +
    ((-(12 * s₁ ^ 3 * s₂ ^ 3 - 30 * s₁ ^ 3 * s₂ ^ 2 + 18 * s₁ ^ 3 * s₂ - 2 * s₁ ^ 3 -
        30 * s₁ ^ 2 * s₂ ^ 3 + 63 * s₁ ^ 2 * s₂ ^ 2 - 33 * s₁ ^ 2 * s₂ + 3 * s₁ ^ 2 +
        18 * s₁ * s₂ ^ 3 - 33 * s₁ * s₂ ^ 2 + 15 * s₁ * s₂ - s₁ - 2 * s₂ ^ 3 +
        3 * s₂ ^ 2 - s₂) / 8) / 3) * x ^ 3 +
    ((s₁ * s₂ * (s₁ - 1) * (2 * s₁ - 1) * (s₂ - 1) * (2 * s₂ - 1) / 8) / 2) * x ^ 2

private theorem integral_B3_triple (a b s₁ s₂ : ℝ) :
    ∫ x in a..b, bernoulliFun 3 x * bernoulliFun 3 (x + s₁) * bernoulliFun 3 (x + s₂) =
      b3TripleAntideriv s₁ s₂ b - b3TripleAntideriv s₁ s₂ a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := b3TripleAntideriv s₁ s₂)
    (fun x _ => ?_) (by
      have hc : Continuous (fun x : ℝ =>
          bernoulliFun 3 x * bernoulliFun 3 (x + s₁) * bernoulliFun 3 (x + s₂)) := by
        simp_rw [bernoulliFun_three]; fun_prop
      exact hc.intervalIntegrable a b)
  have hd := ((((((((deriv_term (1 / 10) 9 x).add
      (deriv_term ((3 * (2 * s₁ + 2 * s₂ - 3) / 2) / 9) 8 x)).add
      (deriv_term ((3 * (4 * s₁ ^ 2 + 12 * s₁ * s₂ - 16 * s₁ + 4 * s₂ ^ 2 - 16 * s₂ + 11) / 4) /
        8) 7 x)).add
      (deriv_term (((8 * s₁ ^ 3 + 72 * s₁ ^ 2 * s₂ - 84 * s₁ ^ 2 + 72 * s₁ * s₂ ^ 2 -
        252 * s₁ * s₂ + 154 * s₁ + 8 * s₂ ^ 3 - 84 * s₂ ^ 2 + 154 * s₂ - 63) / 8) / 7) 6 x)).add
      (deriv_term ((3 * (8 * s₁ ^ 3 * s₂ - 8 * s₁ ^ 3 + 24 * s₁ ^ 2 * s₂ ^ 2 -
        72 * s₁ ^ 2 * s₂ + 38 * s₁ ^ 2 + 8 * s₁ * s₂ ^ 3 - 72 * s₁ * s₂ ^ 2 + 116 * s₁ * s₂ -
        42 * s₁ - 8 * s₂ ^ 3 + 38 * s₂ ^ 2 - 42 * s₂ + 11) / 8) / 6) 5 x)).add
      (deriv_term (((24 * s₁ ^ 3 * s₂ ^ 2 - 60 * s₁ ^ 3 * s₂ + 26 * s₁ ^ 3 +
        24 * s₁ ^ 2 * s₂ ^ 3 - 180 * s₁ ^ 2 * s₂ ^ 2 + 246 * s₁ ^ 2 * s₂ - 75 * s₁ ^ 2 -
        60 * s₁ * s₂ ^ 3 + 246 * s₁ * s₂ ^ 2 - 240 * s₁ * s₂ + 55 * s₁ + 26 * s₂ ^ 3 -
        75 * s₂ ^ 2 + 55 * s₂ - 9) / 8) / 5) 4 x)).add
      (deriv_term (((8 * s₁ ^ 3 * s₂ ^ 3 - 48 * s₁ ^ 3 * s₂ ^ 2 + 52 * s₁ ^ 3 * s₂ -
        12 * s₁ ^ 3 - 48 * s₁ ^ 2 * s₂ ^ 3 + 162 * s₁ ^ 2 * s₂ ^ 2 - 132 * s₁ ^ 2 * s₂ +
        24 * s₁ ^ 2 + 52 * s₁ * s₂ ^ 3 - 132 * s₁ * s₂ ^ 2 + 86 * s₁ * s₂ - 12 * s₁ -
        12 * s₂ ^ 3 + 24 * s₂ ^ 2 - 12 * s₂ + 1) / 8) / 4) 3 x)).add
      (deriv_term ((-(12 * s₁ ^ 3 * s₂ ^ 3 - 30 * s₁ ^ 3 * s₂ ^ 2 + 18 * s₁ ^ 3 * s₂ -
        2 * s₁ ^ 3 - 30 * s₁ ^ 2 * s₂ ^ 3 + 63 * s₁ ^ 2 * s₂ ^ 2 - 33 * s₁ ^ 2 * s₂ +
        3 * s₁ ^ 2 + 18 * s₁ * s₂ ^ 3 - 33 * s₁ * s₂ ^ 2 + 15 * s₁ * s₂ - s₁ - 2 * s₂ ^ 3 +
        3 * s₂ ^ 2 - s₂) / 8) / 3) 2 x)).add
      (deriv_term ((s₁ * s₂ * (s₁ - 1) * (2 * s₁ - 1) * (s₂ - 1) * (2 * s₂ - 1) / 8) / 2) 1 x)
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp only [b3TripleAntideriv, Pi.add_apply])).congr_deriv (by
      simp only [bernoulliFun_three]; push_cast; ring)

/-- Unscaled degree-9 `g = 2` triple-`B̃₃` convolution polynomial on chamber `0 < u₁ < u₂ < 1`. -/
noncomputable def su3ParabolicChamber1 (u₁ u₂ : ℝ) : ℝ :=
  -((2 * u₁ - u₂) * (u₁ - 2 * u₂ + 1) * (u₁ + u₂ - 1) *
    (10 * u₁ ^ 6 - 30 * u₁ ^ 5 * u₂ + 42 * u₁ ^ 4 * u₂ ^ 2 + 6 * u₁ ^ 4 * u₂ - 20 * u₁ ^ 4 -
      34 * u₁ ^ 3 * u₂ ^ 3 - 12 * u₁ ^ 3 * u₂ ^ 2 + 40 * u₁ ^ 3 * u₂ + 42 * u₁ ^ 2 * u₂ ^ 4 -
      54 * u₁ ^ 2 * u₂ ^ 3 + 6 * u₁ ^ 2 * u₂ ^ 2 + 3 * u₁ ^ 2 * u₂ + u₁ ^ 2 -
      30 * u₁ * u₂ ^ 5 + 60 * u₁ * u₂ ^ 4 - 26 * u₁ * u₂ ^ 3 - 3 * u₁ * u₂ ^ 2 - u₁ * u₂ +
      10 * u₂ ^ 6 - 30 * u₂ ^ 5 + 28 * u₂ ^ 4 - 6 * u₂ ^ 3 - 2 * u₂ ^ 2)) / 1680

/-- Unscaled degree-9 `g = 2` triple-`B̃₃` convolution polynomial on chamber `0 < u₂ < u₁ < 1`. -/
noncomputable def su3ParabolicChamber2 (u₁ u₂ : ℝ) : ℝ :=
  su3ParabolicChamber1 u₂ u₁

private theorem periodizedBernoulli3_eq_shift {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    periodizedBernoulli 3 (x : UnitAddCircle) = bernoulliFun 3 x := by
  rw [periodizedBernoulli, AddCircle.liftIco_coe_apply (by rw [zero_add]; exact ⟨h0, h1⟩)]

theorem integral_triple_bernoulli3_chamber1 {u₁ u₂ : ℝ}
    (h0 : 0 < u₁) (h12 : u₁ < u₂) (h1 : u₂ < 1) :
    ∫ x in (0 : ℝ)..1,
      periodizedBernoulli 3 (x : UnitAddCircle) *
        periodizedBernoulli 3 (((x + u₁ : ℝ) : UnitAddCircle)) *
        periodizedBernoulli 3 (((x + u₂ : ℝ) : UnitAddCircle)) =
      su3ParabolicChamber1 u₁ u₂ := by
  let f : ℝ → ℝ := fun x =>
    periodizedBernoulli 3 (x : UnitAddCircle) *
      periodizedBernoulli 3 (((x + u₁ : ℝ) : UnitAddCircle)) *
      periodizedBernoulli 3 (((x + u₂ : ℝ) : UnitAddCircle))
  have hf_cont : Continuous f := by
    have hc := periodizedBernoulli.continuous (k := 3) (by decide)
    exact ((hc.comp continuous_quot_mk).mul
      (hc.comp (continuous_quot_mk.comp (continuous_id.add continuous_const)))).mul
      (hc.comp (continuous_quot_mk.comp (continuous_id.add continuous_const)))
  have hA : ∫ x in (0 : ℝ)..(1 - u₂), f x =
      b3TripleAntideriv u₁ u₂ (1 - u₂) - b3TripleAntideriv u₁ u₂ 0 := by
    rw [← integral_B3_triple 0 (1 - u₂) u₁ u₂]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hx
    by_cases hlt : x < 1 - u₂
    · dsimp only [f]
      rw [periodizedBernoulli3_eq_shift hx.1.le (by linarith [hx.2]),
        periodizedBernoulli3_eq_shift (by linarith [hx.1]) (by linarith [hx.2]),
        periodizedBernoulli3_eq_shift (by linarith [hx.1]) (by linarith [hx.2])]
    · have hxe : x = 1 - u₂ := by linarith [hx.2]
      subst hxe; dsimp only [f]
      rw [periodizedBernoulli3_eq_shift (by linarith) (by linarith),
        periodizedBernoulli3_eq_shift (by linarith) (by linarith),
        show (1 - u₂) + u₂ = 0 + ((1 : ℤ) : ℝ) by norm_num,
        periodizedBernoulli_coe_add_int, periodizedBernoulli3_eq_shift le_rfl zero_lt_one,
        show (0 : ℝ) + ((1 : ℤ) : ℝ) = 1 by norm_num,
        bernoulliFun_endpoints_eq_of_ne_one (by decide : 3 ≠ 1)]
  have hB : ∫ x in (1 - u₂)..(1 - u₁), f x =
      b3TripleAntideriv u₁ (u₂ - 1) (1 - u₁) - b3TripleAntideriv u₁ (u₂ - 1) (1 - u₂) := by
    rw [← integral_B3_triple (1 - u₂) (1 - u₁) u₁ (u₂ - 1)]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hx
    by_cases hlt : x < 1 - u₁
    · dsimp only [f]
      rw [periodizedBernoulli3_eq_shift (by linarith [hx.1]) (by linarith [hx.2]),
        periodizedBernoulli3_eq_shift (by linarith [hx.1]) (by linarith [hx.2]),
        show x + u₂ = (x + (u₂ - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring,
        periodizedBernoulli_coe_add_int,
        periodizedBernoulli3_eq_shift (by linarith [hx.1]) (by linarith [hx.2])]
    · have hxe : x = 1 - u₁ := by linarith [hx.2]
      subst hxe; dsimp only [f]
      rw [periodizedBernoulli3_eq_shift (by linarith) (by linarith),
        show (1 - u₁) + u₁ = 0 + ((1 : ℤ) : ℝ) by norm_num,
        periodizedBernoulli_coe_add_int, periodizedBernoulli3_eq_shift le_rfl zero_lt_one,
        show (0 : ℝ) + ((1 : ℤ) : ℝ) = 1 by norm_num,
        show (1 - u₁) + u₂ = ((1 - u₁) + (u₂ - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring,
        periodizedBernoulli_coe_add_int,
        periodizedBernoulli3_eq_shift (by linarith) (by linarith),
        bernoulliFun_endpoints_eq_of_ne_one (by decide : 3 ≠ 1)]
  have hC : ∫ x in (1 - u₁)..1, f x =
      b3TripleAntideriv (u₁ - 1) (u₂ - 1) 1 - b3TripleAntideriv (u₁ - 1) (u₂ - 1) (1 - u₁) := by
    rw [← integral_B3_triple (1 - u₁) 1 (u₁ - 1) (u₂ - 1)]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hx
    by_cases hlt : x < 1
    · dsimp only [f]
      rw [periodizedBernoulli3_eq_shift (by linarith [hx.1]) hlt,
        show x + u₁ = (x + (u₁ - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring,
        periodizedBernoulli_coe_add_int,
        periodizedBernoulli3_eq_shift (by linarith [hx.1]) (by linarith [hx.2]),
        show x + u₂ = (x + (u₂ - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring,
        periodizedBernoulli_coe_add_int,
        periodizedBernoulli3_eq_shift (by linarith [hx.1]) (by linarith [hx.2])]
    · have hxe : x = 1 := by linarith [hx.2]
      subst hxe; dsimp only [f]
      rw [show ((1 : ℝ) : UnitAddCircle) = ((0 + ((1 : ℤ) : ℝ) : ℝ) : UnitAddCircle) by
          norm_num,
        periodizedBernoulli_coe_add_int, periodizedBernoulli3_eq_shift le_rfl zero_lt_one,
        show (1 : ℝ) + u₁ = (1 + (u₁ - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring,
        periodizedBernoulli_coe_add_int,
        periodizedBernoulli3_eq_shift (by linarith) (by linarith),
        show (1 : ℝ) + u₂ = (1 + (u₂ - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring,
        periodizedBernoulli_coe_add_int,
        periodizedBernoulli3_eq_shift (by linarith) (by linarith),
        bernoulliFun_endpoints_eq_of_ne_one (by decide : 3 ≠ 1)]
  change ∫ x in (0 : ℝ)..1, f x = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 (1 - u₂))
      (hf_cont.intervalIntegrable (1 - u₂) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (1 - u₂) (1 - u₁))
      (hf_cont.intervalIntegrable (1 - u₁) 1), hA, hB, hC]
  unfold b3TripleAntideriv su3ParabolicChamber1
  ring

theorem integral_triple_bernoulli3_chamber2 {u₁ u₂ : ℝ}
    (h0 : 0 < u₂) (h21 : u₂ < u₁) (h1 : u₁ < 1) :
    ∫ x in (0 : ℝ)..1,
      periodizedBernoulli 3 (x : UnitAddCircle) *
        periodizedBernoulli 3 (((x + u₁ : ℝ) : UnitAddCircle)) *
        periodizedBernoulli 3 (((x + u₂ : ℝ) : UnitAddCircle)) =
      su3ParabolicChamber2 u₁ u₂ := by
  unfold su3ParabolicChamber2
  rw [← integral_triple_bernoulli3_chamber1 h0 h21 h1]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- Exact 5th-order Jeffrey–Kirwan wall jump across `u₁ = u₂`. -/
theorem su3ParabolicChamber_wall_jump (u₁ u₂ : ℝ) :
    su3ParabolicChamber1 u₁ u₂ - su3ParabolicChamber2 u₁ u₂ =
      -(3 / 280 : ℝ) * (u₁ - u₂) ^ 5 * (u₁ + u₂ - 1) *
        (5 * u₁ ^ 2 + 4 * u₁ * u₂ - 7 * u₁ + 5 * u₂ ^ 2 - 7 * u₂) := by
  unfold su3ParabolicChamber2 su3ParabolicChamber1
  ring

/-- `g = 2` specialization of `J(θ₁, θ₂) · V_{2,1}(θ₁, θ₂)` and physical wall-jump prefactor. -/
theorem su3WeylJ_mul_su3ParabolicVol_two_eq (θ₁ θ₂ : ℝ) :
    su3WeylJ θ₁ θ₂ * su3ParabolicVol 2 θ₁ θ₂ =
      -(512 / 27 : ℝ) * Real.pi ^ 9 *
        ∫ x in (0 : ℝ)..1,
          periodizedBernoulli 3 (x : UnitAddCircle) *
            periodizedBernoulli 3 (((x + θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle)) *
            periodizedBernoulli 3 (((x + (θ₁ + θ₂) / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
  have h := su3WeylJ_mul_su3ParabolicVol_eq_bernoulli (g := 2) (by decide) θ₁ θ₂
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.factorial] at h
  rw [h]; norm_num; ring

/-- Physical 5th-order Jeffrey–Kirwan wall jump `64/315 · π⁹ · (...)` at `g = 2`. -/
theorem su3ParabolicChamber_physical_wall_jump (u₁ u₂ : ℝ) :
    -(512 / 27 : ℝ) * Real.pi ^ 9 * (su3ParabolicChamber1 u₁ u₂ - su3ParabolicChamber2 u₁ u₂) =
      (64 / 315 : ℝ) * Real.pi ^ 9 * (u₁ - u₂) ^ 5 * (u₁ + u₂ - 1) *
        (5 * u₁ ^ 2 + 4 * u₁ * u₂ - 7 * u₁ + 5 * u₂ ^ 2 - 7 * u₂) := by
  rw [su3ParabolicChamber_wall_jump]
  ring

/-- Under the `(+1, +1)` shift, `su3WeylAlcove` embeds inside `(1/3, 1)² ⊂ (0, 1)²`, bisected by
the single interior wall `u₁' = u₂' ↔ θ₂ = 0`, evaluating `J · V_{2,1}` to the two degree-9
chamber polynomials. -/
theorem su3WeylAlcove_shift_chambers {θ₁ θ₂ : ℝ} (h : (θ₁, θ₂) ∈ su3WeylAlcove) :
    let u₁' : ℝ := θ₁ / (2 * Real.pi) + 1
    let u₂' : ℝ := (θ₁ + θ₂) / (2 * Real.pi) + 1
    (1 / 3 : ℝ) < u₁' ∧ u₁' < 1 ∧ (1 / 3 : ℝ) < u₂' ∧ u₂' < 1 ∧
      2 * u₁' - u₂' < 1 ∧ 2 * u₂' - u₁' < 1 ∧ 1 < u₁' + u₂' ∧
      (u₁' < u₂' ↔ 0 < θ₂) ∧ (u₂' < u₁' ↔ θ₂ < 0) ∧
      (0 < θ₂ → su3WeylJ θ₁ θ₂ * su3ParabolicVol 2 θ₁ θ₂ =
        -(512 / 27 : ℝ) * Real.pi ^ 9 * su3ParabolicChamber1 u₁' u₂') ∧
      (θ₂ < 0 → su3WeylJ θ₁ θ₂ * su3ParabolicVol 2 θ₁ θ₂ =
        -(512 / 27 : ℝ) * Real.pi ^ 9 * su3ParabolicChamber2 u₁' u₂') := by
  rcases h with ⟨h1, h2, h3⟩
  have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let u₁' : ℝ := θ₁ / (2 * Real.pi) + 1
  let u₂' : ℝ := (θ₁ + θ₂) / (2 * Real.pi) + 1
  have hc1 : 2 * u₁' - u₂' < 1 := by
    dsimp only [u₁', u₂']
    have : 2 * (θ₁ / (2 * Real.pi) + 1) - ((θ₁ + θ₂) / (2 * Real.pi) + 1) - 1 =
        (θ₁ - θ₂) / (2 * Real.pi) := by field_simp [hpi.ne']; ring
    linarith [div_neg_of_neg_of_pos (show θ₁ - θ₂ < 0 by linarith) hpi]
  have hc2 : 2 * u₂' - u₁' < 1 := by
    dsimp only [u₁', u₂']
    have : 2 * ((θ₁ + θ₂) / (2 * Real.pi) + 1) - (θ₁ / (2 * Real.pi) + 1) - 1 =
        (θ₁ + 2 * θ₂) / (2 * Real.pi) := by field_simp [hpi.ne']; ring
    linarith [div_neg_of_neg_of_pos h2 hpi]
  have hc3 : 1 < u₁' + u₂' := by
    dsimp only [u₁', u₂']
    have : (θ₁ / (2 * Real.pi) + 1) + ((θ₁ + θ₂) / (2 * Real.pi) + 1) - 1 =
        (2 * θ₁ + θ₂ + 2 * Real.pi) / (2 * Real.pi) := by field_simp [hpi.ne']; ring
    linarith [div_pos (show 0 < 2 * θ₁ + θ₂ + 2 * Real.pi by linarith) hpi]
  have hu1_lo : (1 / 3 : ℝ) < u₁' := by linarith
  have hu1_hi : u₁' < 1 := by linarith
  have hu2_lo : (1 / 3 : ℝ) < u₂' := by linarith
  have hu2_hi : u₂' < 1 := by linarith
  have hdiff : u₂' - u₁' = θ₂ / (2 * Real.pi) := by
    dsimp only [u₁', u₂']; field_simp [hpi.ne']; ring
  have hlt1 : u₁' < u₂' ↔ 0 < θ₂ := by
    rw [show u₁' < u₂' ↔ 0 < u₂' - u₁' by constructor <;> intro hh <;> linarith,
      hdiff, div_pos_iff_of_pos_right hpi]
  have hlt2 : u₂' < u₁' ↔ θ₂ < 0 := by
    rw [show u₂' < u₁' ↔ u₂' - u₁' < 0 by constructor <;> intro hh <;> linarith,
      hdiff, div_neg_iff]
    exact ⟨fun hh => (hh.resolve_left (fun h => by linarith [h.2])).1,
      fun hh => Or.inr ⟨hh, hpi⟩⟩
  have hint_eq :
      ∫ x in (0 : ℝ)..1,
        periodizedBernoulli 3 (x : UnitAddCircle) *
          periodizedBernoulli 3 (((x + θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle)) *
          periodizedBernoulli 3 (((x + (θ₁ + θ₂) / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
      ∫ x in (0 : ℝ)..1,
        periodizedBernoulli 3 (x : UnitAddCircle) *
          periodizedBernoulli 3 (((x + u₁' : ℝ) : UnitAddCircle)) *
          periodizedBernoulli 3 (((x + u₂' : ℝ) : UnitAddCircle)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hs1 : x + u₁' = (x + θ₁ / (2 * Real.pi)) + ((1 : ℤ) : ℝ) := by
      dsimp only [u₁']; push_cast; ring
    have hs2 : x + u₂' = (x + (θ₁ + θ₂) / (2 * Real.pi)) + ((1 : ℤ) : ℝ) := by
      dsimp only [u₂']; push_cast; ring
    rw [hs1, hs2, periodizedBernoulli_coe_add_int, periodizedBernoulli_coe_add_int]
  refine ⟨hu1_lo, hu1_hi, hu2_lo, hu2_hi, hc1, hc2, hc3, hlt1, hlt2, ?_, ?_⟩
  · intro hθ
    rw [su3WeylJ_mul_su3ParabolicVol_two_eq, hint_eq,
      integral_triple_bernoulli3_chamber1 (by linarith) (hlt1.mpr hθ) hu2_hi]
  · intro hθ
    rw [su3WeylJ_mul_su3ParabolicVol_two_eq, hint_eq,
      integral_triple_bernoulli3_chamber2 (by linarith) (hlt2.mpr hθ) hu1_hi]

end

end BotgeAnalysisLean
