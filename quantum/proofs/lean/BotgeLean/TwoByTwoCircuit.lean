/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Entanglement
public import BotgeLean.TwoByTwo

/-!
# The general circuit at `n_b = n_o = 1` (Corollary 3.2, `cor:two-by-two`)

This module proves that the general circuit `psi` at `n_b = n_o = 1` prepares the closed form
`e^{iπ/4}(cos(ϑ/2)|++⟩ + sin(ϑ/2)|--⟩)` of `TwoByTwo` (`cor_3_2_psi`), computes the reduced
state of the actual output, `ρ_B = ½ I + ½ cos ϑ X` (`cor_3_2_rhoB`), and proves its von Neumann
entropy is `S(ρ_B) = h((1 + cos ϑ) / 2)` nats (`cor_3_2_entropy`).
-/

open Complex Finset Matrix Polynomial
open scoped ComplexOrder

namespace BotgeLean

@[expose] public section

/-- Index of a `2 × 2` outcome in `psiTwoByTwoClosed`: the base bit is high, the overlay bit low. -/
def twoByTwoEquiv : (Fin 1 ⊕ Fin 1 → Fin 2) ≃ Fin 4 where
  toFun y := ⟨2 * (y (.inl 0) : ℕ) + y (.inr 0), by
    have := (y (.inl 0)).isLt
    have := (y (.inr 0)).isLt
    omega⟩
  invFun i := Sum.elim (fun _ ↦ ⟨i / 2, by have := i.isLt; omega⟩)
    (fun _ ↦ ⟨i % 2, by have := i.isLt; omega⟩)
  left_inv y := by
    have h0 := (y (.inl 0)).isLt
    have h1 := (y (.inr 0)).isLt
    funext q
    rcases q with q | q <;> rw [Fin.fin_one_eq_zero q] <;> ext <;> simp <;> omega
  right_inv i := by
    have := i.isLt
    ext
    simp
    omega

/-- The Ising phase state at `n_b = n_o = 1` is `e^{i (u_L / 4) s_b s_o} / 2`. -/
theorem isingState_one_one (u : ℝ) (a b : Fin 2) :
    isingState (coupling 1 1 u) (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) =
      exp (((u / 4 * spin a * spin b : ℝ) : ℂ) * I) / 2 := by
  rw [isingState, energy_coupling]
  simp only [Fintype.card_sum, Fintype.card_fin, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr,
    theta, Fin.val_zero, pow_zero, mul_one, max_self, pow_one]
  have hsqrt : ((Real.sqrt 2 : ℂ)⁻¹) ^ (1 + 1) = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsqrt, one_div, mul_comm, div_eq_mul_inv]
  congr 2
  push_cast
  ring

/-- Corollary 3.2, `eq:two-by-two-state`, for the general circuit: at `n_b = n_o = 1` the output
amplitudes are `e^{iπ/4}(cos(ϑ/2)|++⟩ + sin(ϑ/2)|--⟩)`. -/
theorem cor_3_2_psi (u : ℝ) (y : Fin 1 ⊕ Fin 1 → Fin 2) :
    psi (-(Real.pi / 4)) (coupling 1 1 u) y =
      psiTwoByTwoClosed ((u / 2)) (twoByTwoEquiv y) := by
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = u / 2 := ⟨_, rfl⟩
  rw [← hϑ]
  set α : ℝ := Real.pi / 8
  have h2α : 2 * α = Real.pi / 4 := by simp only [α]; ring
  have hcos : (Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    have h2 := Real.cos_two_mul α
    rw [h2α, Real.cos_pi_div_four] at h2
    have h1 := Real.cos_sq_add_sin_sq α
    exact_mod_cast (by linarith : Real.cos α ^ 2 - Real.sin α ^ 2 = Real.sqrt 2 / 2)
  have hsin : 2 * (Real.sin α : ℂ) * (Real.cos α : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    have h2 := Real.sin_two_mul α
    rw [h2α, Real.sin_pi_div_four] at h2
    exact_mod_cast h2.symm
  have hi2 : I ^ 2 = -1 := I_sq
  have hrx : ∀ a b : Fin 2, rx (-(Real.pi / 4)) a b =
      if a = b then (Real.cos α : ℂ) else I * (Real.sin α : ℂ) := by
    have h : -(Real.pi / 4) / 2 = -α := by simp only [α]; ring
    intro a b
    fin_cases a <;> fin_cases b <;> simp [rx, h, Real.cos_neg, Real.sin_neg]
  have hphase : ∀ a b : Fin 2, isingState (coupling 1 1 u) (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) =
      ((Real.cos (ϑ / 2) : ℂ) +
        I * (spin a * spin b : ℝ) * (Real.sin (ϑ / 2) : ℂ)) / 2 := by
    have hu : u / 4 = ϑ / 2 := by rw [hϑ]; ring
    intro a b
    rw [isingState_one_one, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    fin_cases a <;> fin_cases b <;> simp [spin, hu, Real.cos_neg, Real.sin_neg] <;> ring
  obtain ⟨i, rfl⟩ := twoByTwoEquiv.symm.surjective y
  rw [Equiv.apply_symm_apply, psi_apply, ← twoByTwoEquiv.symm.sum_comp, Fin.sum_univ_four]
  simp only [twoByTwoEquiv, Equiv.coe_fn_symm_mk, Fintype.prod_sum_type, Fin.prod_univ_one,
    Sum.elim_inl, Sum.elim_inr, hrx, hphase]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    rcases i with ⟨v, hv⟩
    interval_cases v <;> simp [Fin.ext_iff]
  rcases hcases with rfl | rfl | rfl | rfl <;> dsimp only [psiTwoByTwoClosed] <;>
    rw [exp_I_pi_div_four] <;> norm_num [Fin.ext_iff, spin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] <;> push_cast at hcos hsin ⊢
  · set c := Complex.cos ((ϑ : ℂ) / 2)
    set s := Complex.sin ((ϑ : ℂ) / 2)
    set C := Complex.cos (α : ℂ)
    set S := Complex.sin (α : ℂ)
    linear_combination (c + I * s) / 2 * hcos + (I * c + s) / 2 * hsin +
      (S ^ 2 * (c + I * s) - 2 * S * C * s) / 2 * hi2
  · set c := Complex.cos ((ϑ : ℂ) / 2)
    set s := Complex.sin ((ϑ : ℂ) / 2)
    set C := Complex.cos (α : ℂ)
    set S := Complex.sin (α : ℂ)
    linear_combination (c - I * s) / 2 * hcos + (I * c - s) / 2 * hsin +
      (S ^ 2 * (c - I * s) + 2 * S * C * s) / 2 * hi2
  · set c := Complex.cos ((ϑ : ℂ) / 2)
    set s := Complex.sin ((ϑ : ℂ) / 2)
    set C := Complex.cos (α : ℂ)
    set S := Complex.sin (α : ℂ)
    linear_combination (c - I * s) / 2 * hcos + (I * c - s) / 2 * hsin +
      (S ^ 2 * (c - I * s) + 2 * S * C * s) / 2 * hi2
  · set c := Complex.cos ((ϑ : ℂ) / 2)
    set s := Complex.sin ((ϑ : ℂ) / 2)
    set C := Complex.cos (α : ℂ)
    set S := Complex.sin (α : ℂ)
    linear_combination (c + I * s) / 2 * hcos + (I * c + s) / 2 * hsin +
      (S ^ 2 * (c + I * s) - 2 * S * C * s) / 2 * hi2

/-- The real amplitude factor `cos(ϑ/2)/2 + s_a s_c sin(ϑ/2)/2` of the `2 × 2` output. -/
noncomputable def twoByTwoAmp (u : ℝ) (a c : Fin 2) : ℝ :=
  Real.cos ((u / 2) / 2) / 2 + spin a * spin c * Real.sin ((u / 2) / 2) / 2

/-- Every `2 × 2` amplitude is the global phase `e^{iπ/4}` times a real factor. -/
theorem ampMat_one_one (u : ℝ) (a c : Fin 2) :
    ampMat 1 1 (-(Real.pi / 4)) (coupling 1 1 u) (fun _ ↦ a) (fun _ ↦ c) =
      exp (I * ((Real.pi / 4 : ℝ) : ℂ)) * (twoByTwoAmp u a c : ℂ) := by
  rw [ampMat, of_apply, cor_3_2_psi]
  fin_cases a <;> fin_cases c <;>
    simp [psiTwoByTwoClosed, twoByTwoEquiv, twoByTwoAmp, spin] <;> ring

/-- `Σ_c r(a, c) r(a', c)` is `1/2` on the diagonal and `cos ϑ / 2` off it. -/
theorem twoByTwoAmp_gram (u : ℝ) (a a' : Fin 2) :
    ∑ c : Fin 2, twoByTwoAmp u a c * twoByTwoAmp u a' c =
      if a = a' then 1 / 2 else Real.cos ((u / 2)) / 2 := by
  have hcs := Real.cos_sq_add_sin_sq ((u / 2) / 2)
  have hcos : Real.cos ((u / 2)) =
      Real.cos ((u / 2) / 2) ^ 2 - Real.sin ((u / 2) / 2) ^ 2 := by
    have h2 := Real.cos_two_mul ((u / 2) / 2)
    rw [show 2 * ((u / 2) / 2) = (u / 2) by ring] at h2
    linarith
  fin_cases a <;> fin_cases a' <;> simp [Fin.sum_univ_two, twoByTwoAmp, spin, hcos] <;>
    nlinarith [hcs]

/-- Corollary 3.2 (1) for the general circuit: `ρ_B = ½ I + ½ cos ϑ X` at `n_b = n_o = 1`. -/
theorem cor_3_2_rhoB (u : ℝ) (a a' : Fin 2) :
    rhoB (ampMat 1 1 (-(Real.pi / 4)) (coupling 1 1 u)) (fun _ ↦ a) (fun _ ↦ a') =
      ((if a = a' then 1 / 2 else Real.cos ((u / 2)) / 2 : ℝ) : ℂ) := by
  have hphase : exp (I * ((Real.pi / 4 : ℝ) : ℂ)) *
      (starRingEnd ℂ) (exp (I * ((Real.pi / 4 : ℝ) : ℂ))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [rhoB, Matrix.mul_apply, ← twoByTwoAmp_gram u a a', Complex.ofReal_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun o ↦ ?_
  have ho : o = fun _ ↦ o 0 := funext fun q ↦ by rw [Fin.fin_one_eq_zero q]
  rw [conjTranspose_apply, ho, ampMat_one_one, ampMat_one_one]
  simp only [Equiv.funUnique_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_mul]
  linear_combination (twoByTwoAmp u a (o 0) * twoByTwoAmp u a' (o 0) : ℂ) * hphase

/-- Corollary 3.2 (1) for the general circuit: `S(ρ_B) = h((1 + cos ϑ) / 2)` nats at
`n_b = n_o = 1`, the binary entropy of the eigenvalues `(1 ± cos ϑ) / 2`. -/
theorem cor_3_2_entropy (u : ℝ) :
    vonNeumann (rhoB (ampMat 1 1 (-(Real.pi / 4)) (coupling 1 1 u)))
        (rhoB_posSemidef _).isHermitian =
      Real.binEntropy ((1 + Real.cos ((u / 2))) / 2) := by
  set ρ := rhoB (ampMat 1 1 (-(Real.pi / 4)) (coupling 1 1 u))
  set k : ℂ := ((Real.cos ((u / 2)) / 2 : ℝ) : ℂ)
  set l₁ : ℝ := (1 + Real.cos ((u / 2))) / 2
  set l₂ : ℝ := (1 - Real.cos ((u / 2))) / 2
  set e := Equiv.funUnique (Fin 1) (Fin 2)
  have hM : reindex e e ρ = !![1 / 2, k; k, 1 / 2] := by
    ext i j
    have hsymm : ∀ t : Fin 2, e.symm t = fun _ ↦ t := fun t ↦ rfl
    fin_cases i <;> fin_cases j <;>
      simp [reindex_apply, submatrix_apply, hsymm, ρ, cor_3_2_rhoB, k]
  have hchar : ρ.charpoly = (X - C (l₁ : ℂ)) * (X - C (l₂ : ℂ)) := by
    rw [← charpoly_reindex e, hM, charpoly_fin_two, trace_fin_two, det_fin_two]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    have hsum : (1 / 2 + 1 / 2 : ℂ) = (l₁ : ℂ) + l₂ := by
      simp only [l₁, l₂]
      push_cast
      ring
    have hprod : (1 / 2 * (1 / 2) - k * k : ℂ) = (l₁ : ℂ) * l₂ := by
      simp only [k, l₁, l₂]
      push_cast
      ring
    rw [hsum, hprod, C_add, C_mul]
    ring
  rw [vonNeumann_eq_sum_roots, hchar,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1 - l₁ = l₂ by simp only [l₁, l₂]; ring]
  simp


/-- Corollary 3.2: with one qubit against a register of `M = 2^nb ≥ 2` states, the qubit's reduced
state before readout is the `2 × 2` Toeplitz matrix with diagonal `1/2` and off-diagonal
`D_M(u / M) / 2`, so its eigenvalues are `(1 ± D_M(u / M)) / 2` (`cor_3_2_eigen`). -/
theorem cor_3_2_rhoO_family (nb : ℕ) (hnb : 1 ≤ nb) (u : ℝ) (hu0 : 0 < u)
    (hupi : u < Real.pi / 2) (o o' : Fin 1 → Fin 2) :
    rhoO (ampMat0 nb 1 (coupling nb 1 u)) o o' =
      ((if o = o' then 1 / 2 else dirichlet (2 ^ nb) (u / 2 ^ nb) / 2 : ℝ) : ℂ) := by
  have hval (x : Fin 1 → Fin 2) : ((finFunctionFinEquiv x : ℕ) : ℝ) = ((x 0 : ℕ) : ℝ) := by
    congr 1
    rw [finFunctionFinEquiv_apply, Fin.sum_univ_one]
    simp
  have h2 : 2 ≤ 2 ^ nb := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ nb := Nat.pow_le_pow_right (by norm_num) hnb
  have hg : gL (2 ^ nb) u 1 = dirichlet (2 ^ nb) (u / 2 ^ nb) := by
    have h := gL_one_eq_dirichlet (2 ^ nb) h2 u hu0 hupi
    push_cast at h
    exact h
  rw [thm_3_1_toeplitz nb 1 u hnb hu0 hupi o o', hval, hval]
  by_cases h : o = o'
  · subst h
    simp [gL]
  · have h1 : (o 0 : ℕ) ≠ (o' 0 : ℕ) := fun h' ↦
      h (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact Fin.ext h')
    have ha := (o 0).isLt
    have hb := (o' 0).isLt
    have hcase : ((o 0 : ℕ) = 1 ∧ (o' 0 : ℕ) = 0) ∨ ((o 0 : ℕ) = 0 ∧ (o' 0 : ℕ) = 1) := by
      omega
    simp only [h, ↓reduceIte]
    rcases hcase with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [ha', hb', hg.symm]
      push_cast
      ring_nf
    · rw [ha', hb']
      push_cast
      rw [show (0 : ℝ) - 1 = -1 by norm_num, gL_neg, hg]
      ring_nf

end

end BotgeLean
