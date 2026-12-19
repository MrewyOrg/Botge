/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3ParabolicChambers

/-!
# Part IV Paper-Facing Theorem Interface

Exports the Part IV theorems in `namespace BotgeAnalysisLean.Paper` so `Paper.lean` stays well
below the 1,500-line module limit while keeping `BotgeAnalysisLean.Paper.*` identifiers uniform
across `AuditAxioms.lean`, `ExportSpec.lean`, `spec.json`, and `botge-analysis.tex`.

Commit 1 exports:
- `thm_su3_heat_kernel` (`thm:su3-heat-kernel`)
- `thm_su3_genus_holonomy` (`thm:su3-genus-holonomy`)
- `thm_su3_witten_volumes` (`thm:su3-witten-volumes`)
- `thm_su3_parabolic_chambers` (`thm:su3-parabolic-chambers`)
-/

namespace BotgeAnalysisLean.Paper

@[expose] public section

open Complex Filter MeasureTheory Topology

open scoped Nat

/-- Label `thm:su3-heat-kernel`: continuum Peter–Weyl heat kernel `K_t(U)` on `SU(3)` — reality,
conjugation/inversion invariance, normalization, `K_t(1) ≥ 1`, `K_t(U) → 1` as `t → ∞`, exact RG
semigroup law, continuum `t = 6τ` torus bridge, and strict pointwise positivity `0 < K_t(U)`. -/
theorem thm_su3_heat_kernel :
    (∀ (t : ℝ) (U : SU3), (su3HeatKernel t U : ℂ) = su3HeatKernelC (t : ℂ) U) ∧
      (∀ (t : ℝ) (Q U : SU3), su3HeatKernel t (Q * U * Q⁻¹) = su3HeatKernel t U) ∧
      (∀ (t : ℝ) (U : SU3), su3HeatKernel t U⁻¹ = su3HeatKernel t U) ∧
      (∀ {t : ℝ}, 0 < t → ∫ U : SU3, su3HeatKernel t U ∂su3Haar = 1) ∧
      (∀ {t : ℝ}, 0 < t → 1 ≤ su3HeatKernel t 1) ∧
      (∀ U : SU3, Tendsto (fun t : ℝ => su3HeatKernel t U) atTop (nhds 1)) ∧
      (∀ {t₁ t₂ : ℝ}, 0 < t₁ → 0 < t₂ → ∀ U : SU3,
        ∫ V : SU3, su3HeatKernel t₁ (U * V⁻¹) * su3HeatKernel t₂ V ∂su3Haar =
          su3HeatKernel (t₁ + t₂) U) ∧
      (∀ {τ : ℝ}, 0 < τ →
        Tendsto (fun A : ℕ => su3TorusRatio A ((A : ℝ) / τ)) atTop
          (nhds (∑' r : ℕ × ℕ, Real.exp (-((6 * τ) / 2) * irrepCasimir r.1 r.2)))) ∧
      (∀ {t : ℝ}, 0 < t → ∀ U : SU3, 0 < su3HeatKernel t U) :=
  ⟨BotgeAnalysisLean.su3HeatKernelC_ofReal_eq,
    BotgeAnalysisLean.su3HeatKernel_conj,
    BotgeAnalysisLean.su3HeatKernel_inv,
    fun ht => BotgeAnalysisLean.integral_su3HeatKernel_eq_one ht,
    fun ht => BotgeAnalysisLean.one_le_su3HeatKernel_one ht,
    BotgeAnalysisLean.tendsto_su3HeatKernel_atTop,
    fun ht₁ ht₂ U => BotgeAnalysisLean.su3HeatKernel_semigroup ht₁ ht₂ U,
    fun hτ => BotgeAnalysisLean.su3HeatKernel_torus_bridge hτ,
    fun ht U => BotgeAnalysisLean.su3HeatKernel_pos ht U⟩

/-- Label `thm:su3-genus-holonomy`: single-handle commutator integral, `Measure.pi` Fubini
equivalence and exact Peter–Weyl factorization of `Z_{Σ_{g,b}}^{(m)}(t; C)`, reality of closed
`Z_{Σ_g}^{(m)}(t)`, genus-1 torus match, `ℤ₃`-graded separating pair-of-pants sewing,
non-separating handle gluing, and `ℤ₃` discrete `θ`-projection onto `PSU(3)`. -/
theorem thm_su3_genus_holonomy :
    (∀ (p q : ℕ) (X : SU3),
      ∫ U : SU3, ∫ V : SU3, su3MatChar p q (X * U * V * U⁻¹ * V⁻¹) ∂su3Haar ∂su3Haar =
        ((irrepDim p q : ℂ) ^ 2)⁻¹ * su3MatChar p q X) ∧
      (∀ (g : ℕ) {b : ℕ} (m : ℕ) {t : ℝ}, 0 < t → ∀ C : Fin b → SU3,
        su3GenusBorderZ g m t C =
          ∫ p : (Fin b → SU3) × (Fin g → SU3 × SU3),
            su3HeatKernelC (t : ℂ) (su3CenterPow m * su3WhiskerProd p.1 C * su3HandleProd p.2)
            ∂((Measure.pi fun _ : Fin b => su3Haar).prod
              (Measure.pi fun _ : Fin g => su3Haar.prod su3Haar))) ∧
      (∀ (g : ℕ) {b : ℕ} (m : ℕ) {t : ℝ}, 0 < t → ∀ C : Fin b → SU3,
        su3GenusBorderZ g m t C =
          ∑' r : ℕ × ℕ,
            su3Zeta ^ (m * irrepTriality r.1 r.2) *
              (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - (b : ℤ)) *
              (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
              Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) ∧
      (∀ (g m : ℕ) {t : ℝ}, 0 < t → (su3GenusZ g m t).im = 0) ∧
      (∀ {t : ℝ}, 0 < t →
        su3GenusZ 1 0 t =
          ∑' r : ℕ × ℕ, Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) ∧
      (∀ (g₁ g₂ : ℕ) {b₁ b₂ : ℕ} (m₁ m₂ : ℕ) {t₁ t₂ : ℝ}, 0 < t₁ → 0 < t₂ →
        ∀ (C₁ : Fin b₁ → SU3) (C₂ : Fin b₂ → SU3),
          ∫ U : SU3,
              su3GenusBorderZ g₁ m₁ t₁ (Fin.snoc C₁ U) *
                su3GenusBorderZ g₂ m₂ t₂ (Fin.snoc C₂ U⁻¹) ∂su3Haar =
            su3GenusBorderZ (g₁ + g₂) ((m₁ + m₂) % 3) (t₁ + t₂) (Fin.append C₁ C₂)) ∧
      (∀ (g : ℕ) {b : ℕ} (m : ℕ) {t : ℝ}, 0 < t → ∀ C : Fin b → SU3,
        ∫ U : SU3, su3GenusBorderZ g m t (Fin.snoc (Fin.snoc C U) U⁻¹) ∂su3Haar =
          su3GenusBorderZ (g + 1) m t C) ∧
      (∀ (g : ℕ) {b : ℕ} {t : ℝ}, 0 < t → ∀ C : Fin b → SU3,
        (1 / 3 : ℂ) * ∑ m ∈ Finset.range 3, su3GenusBorderZ g m t C =
          ∑' r : ℕ × ℕ,
            if irrepTriality r.1 r.2 = 0 then
              (irrepDim r.1 r.2 : ℂ) ^ (2 - 2 * (g : ℤ) - (b : ℤ)) *
                (∏ j : Fin b, su3MatChar r.1 r.2 (C j)) *
                Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))
            else 0) :=
  ⟨BotgeAnalysisLean.su3_char_handle_integral,
    fun g _ m _ ht C => BotgeAnalysisLean.su3GenusBorderZ_eq_pi g m ht C,
    fun g _ m _ ht C => BotgeAnalysisLean.su3GenusBorderZ_eq_tsum g m ht C,
    fun g m _ ht => BotgeAnalysisLean.su3GenusZ_im_eq_zero g m ht,
    fun ht => BotgeAnalysisLean.su3GenusZ_torus_eq _ ht,
    fun g₁ g₂ _ _ m₁ m₂ _ _ ht₁ ht₂ C₁ C₂ =>
      BotgeAnalysisLean.su3GenusBorderZ_pants_sewing g₁ g₂ m₁ m₂ ht₁ ht₂ C₁ C₂,
    fun g _ m _ ht C => BotgeAnalysisLean.su3GenusBorderZ_handle_gluing g m ht C,
    fun g _ _ ht C => BotgeAnalysisLean.su3GenusBorderZ_z3_projection g ht C⟩

/-- Label `thm:su3-witten-volumes`: unified triple-Bernoulli Parseval master lemma (`k ≥ 2`),
even-`k = 2g - 2` representation of twisted `SU(3)` Witten zetas, exact `g ∈ {2, 3, 4}` closed
forms, rational Atiyah–Bott–Goldman symplectic volumes (`1/20160`, `53/1632960`, `53/132269760`),
topological limit `t → 0⁺`, universal twisting inequality, and large-genus asymptotics. -/
theorem thm_su3_witten_volumes :
    (∀ {k : ℕ}, 2 ≤ k → ∀ (u₁ u₂ : ℝ),
      ((∫ x in (0 : ℝ)..1,
          periodizedBernoulli k (x : UnitAddCircle) *
            periodizedBernoulli k (((x + u₁ : ℝ) : UnitAddCircle)) *
            periodizedBernoulli k (((x + u₂ : ℝ) : UnitAddCircle)) : ℝ) : ℂ) =
        -((k ! : ℂ) ^ 3) / (2 * Real.pi * Complex.I) ^ (3 * k) *
          ∑' n : ℤ × ℤ,
            Complex.exp (2 * Real.pi * Complex.I * ((n.1 : ℂ) * u₁ + (n.2 : ℂ) * u₂)) /
              ((-(n.1 + n.2) * n.1 * n.2 : ℤ) : ℂ) ^ k) ∧
      (∀ {g : ℕ}, 2 ≤ g → ∀ m : ℕ,
        su3WittenZeta m (2 * g - 2) =
          (-1 : ℝ) ^ g * 2 ^ (2 * g - 2) * (2 * Real.pi) ^ (6 * g - 6) /
              (6 * (((2 * g - 2)! : ℝ) ^ 3)) *
            ∫ x in (0 : ℝ)..1,
              periodizedBernoulli (2 * g - 2) (x : UnitAddCircle) *
                periodizedBernoulli (2 * g - 2) (((x + (m : ℝ) / 3 : ℝ) : UnitAddCircle)) *
                periodizedBernoulli (2 * g - 2) (((x + 2 * (m : ℝ) / 3 : ℝ) : UnitAddCircle))) ∧
      (∀ m s : ℕ, su3WittenZeta (m % 3) s = su3WittenZeta m s) ∧
      (∀ s : ℕ, su3WittenZeta 2 s = su3WittenZeta 1 s) ∧
      su3WittenZeta 0 2 = 4 / 2835 * Real.pi ^ 6 ∧
      su3WittenZeta 1 2 = 212 / 229635 * Real.pi ^ 6 ∧
      su3WittenZeta 0 4 = 304 / 273648375 * Real.pi ^ 12 ∧
      su3WittenZeta 1 4 = 17260336 / 16158662895375 * Real.pi ^ 12 ∧
      su3WittenZeta 0 6 = 131968 / 116937886440375 * Real.pi ^ 18 ∧
      su3WittenZeta 1 6 = 5657109497216 / 5033792571928505760375 * Real.pi ^ 18 ∧
      su3ModuliVol 2 0 = 1 / 20160 ∧
      su3ModuliVol 2 1 = 53 / 1632960 ∧
      psu3ModuliVol 2 1 = 53 / 132269760 ∧
      (∀ {g : ℕ}, 2 ≤ g → ∀ m : ℕ,
        Tendsto (su3GenusZ g m) (𝓝[>] 0) (nhds (su3WittenZeta m (2 * g - 2) : ℂ))) ∧
      (∀ {g : ℕ}, 2 ≤ g →
        su3WittenZeta 1 (2 * g - 2) < 1 ∧ 1 < su3WittenZeta 0 (2 * g - 2)) ∧
      (∀ {g : ℕ}, 2 ≤ g → ∀ m : ℕ,
        |su3WittenZeta m (2 * g - 2) -
            (1 + 2 * Real.cos (2 * Real.pi * (m : ℝ) / 3) / (3 : ℝ) ^ (2 * g - 2))| ≤
          6 / (6 : ℝ) ^ (2 * g - 2)) :=
  ⟨fun hk => BotgeAnalysisLean.integral_triple_periodizedBernoulli hk,
    fun hg => BotgeAnalysisLean.su3WittenZeta_eq_bernoulli hg,
    BotgeAnalysisLean.su3WittenZeta_mod_three,
    BotgeAnalysisLean.su3WittenZeta_two_eq_one,
    BotgeAnalysisLean.su3WittenZeta_zero_two,
    BotgeAnalysisLean.su3WittenZeta_one_two,
    BotgeAnalysisLean.su3WittenZeta_zero_four,
    BotgeAnalysisLean.su3WittenZeta_one_four,
    BotgeAnalysisLean.su3WittenZeta_zero_six,
    BotgeAnalysisLean.su3WittenZeta_one_six,
    BotgeAnalysisLean.su3ModuliVol_two_zero,
    BotgeAnalysisLean.su3ModuliVol_two_one,
    BotgeAnalysisLean.psu3ModuliVol_two_one,
    fun hg => BotgeAnalysisLean.tendsto_su3GenusZ_zero hg,
    fun hg => BotgeAnalysisLean.su3WittenZeta_twisted_lt_one_lt_untwisted hg,
    fun hg => BotgeAnalysisLean.su3WittenZeta_large_genus_bound hg⟩

/-- Label `thm:su3-parabolic-chambers`: Weyl sine denominator `J = i A_{(2,1,0)}`, topological
limit of the 1-puncture bordered partition function, odd-`k = 2g - 1` triple-Bernoulli formula for
`J · V_{g,1}`, explicit `g = 2` degree-9 chamber polynomials, 5th-order Jeffrey–Kirwan wall jump,
and `(+1, +1)` Weyl-alcove shift bisected at `θ₂ = 0`. -/
theorem thm_su3_parabolic_chambers :
    (∀ θ₁ θ₂ : ℝ, (su3WeylJ θ₁ θ₂ : ℂ) = Complex.I * altPoly 2 1 0 θ₁ θ₂) ∧
      (∀ {g : ℕ}, 2 ≤ g → ∀ θ₁ θ₂ : ℝ,
        Tendsto (fun t : ℝ => su3GenusBorderZ g 0 t (fun _ : Fin 1 => su3Diag θ₁ θ₂))
          (𝓝[>] 0) (nhds (su3ParabolicVol g θ₁ θ₂ : ℂ))) ∧
      (∀ {g : ℕ}, 2 ≤ g → ∀ θ₁ θ₂ : ℝ,
        su3WeylJ θ₁ θ₂ * su3ParabolicVol g θ₁ θ₂ =
          (-1 : ℝ) ^ (g + 1) * 2 ^ (2 * g - 1) * (2 * Real.pi) ^ (3 * (2 * g - 1)) /
              (((2 * g - 1)! : ℝ) ^ 3) *
            ∫ x in (0 : ℝ)..1,
              periodizedBernoulli (2 * g - 1) (x : UnitAddCircle) *
                periodizedBernoulli (2 * g - 1)
                  (((x + θ₁ / (2 * Real.pi) : ℝ) : UnitAddCircle)) *
                periodizedBernoulli (2 * g - 1)
                  (((x + (θ₁ + θ₂) / (2 * Real.pi) : ℝ) : UnitAddCircle))) ∧
      (∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ < u₂ → u₂ < 1 →
        ∫ x in (0 : ℝ)..1,
          periodizedBernoulli 3 (x : UnitAddCircle) *
            periodizedBernoulli 3 (((x + u₁ : ℝ) : UnitAddCircle)) *
            periodizedBernoulli 3 (((x + u₂ : ℝ) : UnitAddCircle)) =
          su3ParabolicChamber1 u₁ u₂) ∧
      (∀ {u₁ u₂ : ℝ}, 0 < u₂ → u₂ < u₁ → u₁ < 1 →
        ∫ x in (0 : ℝ)..1,
          periodizedBernoulli 3 (x : UnitAddCircle) *
            periodizedBernoulli 3 (((x + u₁ : ℝ) : UnitAddCircle)) *
            periodizedBernoulli 3 (((x + u₂ : ℝ) : UnitAddCircle)) =
          su3ParabolicChamber2 u₁ u₂) ∧
      (∀ u₁ u₂ : ℝ,
        su3ParabolicChamber1 u₁ u₂ - su3ParabolicChamber2 u₁ u₂ =
          -(3 / 280 : ℝ) * (u₁ - u₂) ^ 5 * (u₁ + u₂ - 1) *
            (5 * u₁ ^ 2 + 4 * u₁ * u₂ - 7 * u₁ + 5 * u₂ ^ 2 - 7 * u₂)) ∧
      (∀ u₁ u₂ : ℝ,
        -(512 / 27 : ℝ) * Real.pi ^ 9 * (su3ParabolicChamber1 u₁ u₂ - su3ParabolicChamber2 u₁ u₂) =
          (64 / 315 : ℝ) * Real.pi ^ 9 * (u₁ - u₂) ^ 5 * (u₁ + u₂ - 1) *
            (5 * u₁ ^ 2 + 4 * u₁ * u₂ - 7 * u₁ + 5 * u₂ ^ 2 - 7 * u₂)) ∧
      (∀ {θ₁ θ₂ : ℝ}, (θ₁, θ₂) ∈ su3WeylAlcove →
        let u₁' : ℝ := θ₁ / (2 * Real.pi) + 1
        let u₂' : ℝ := (θ₁ + θ₂) / (2 * Real.pi) + 1
        (1 / 3 : ℝ) < u₁' ∧ u₁' < 1 ∧ (1 / 3 : ℝ) < u₂' ∧ u₂' < 1 ∧
          2 * u₁' - u₂' < 1 ∧ 2 * u₂' - u₁' < 1 ∧ 1 < u₁' + u₂' ∧
          (u₁' < u₂' ↔ 0 < θ₂) ∧ (u₂' < u₁' ↔ θ₂ < 0) ∧
          (0 < θ₂ → su3WeylJ θ₁ θ₂ * su3ParabolicVol 2 θ₁ θ₂ =
            -(512 / 27 : ℝ) * Real.pi ^ 9 * su3ParabolicChamber1 u₁' u₂') ∧
          (θ₂ < 0 → su3WeylJ θ₁ θ₂ * su3ParabolicVol 2 θ₁ θ₂ =
            -(512 / 27 : ℝ) * Real.pi ^ 9 * su3ParabolicChamber2 u₁' u₂')) :=
  ⟨BotgeAnalysisLean.su3WeylJ_ofReal_eq,
    fun hg => BotgeAnalysisLean.tendsto_su3GenusBorderZ_one_zero hg,
    fun hg => BotgeAnalysisLean.su3WeylJ_mul_su3ParabolicVol_eq_bernoulli hg,
    fun h0 h12 h1 => BotgeAnalysisLean.integral_triple_bernoulli3_chamber1 h0 h12 h1,
    fun h0 h21 h1 => BotgeAnalysisLean.integral_triple_bernoulli3_chamber2 h0 h21 h1,
    BotgeAnalysisLean.su3ParabolicChamber_wall_jump,
    BotgeAnalysisLean.su3ParabolicChamber_physical_wall_jump,
    fun h => BotgeAnalysisLean.su3WeylAlcove_shift_chambers h⟩

end

end BotgeAnalysisLean.Paper
