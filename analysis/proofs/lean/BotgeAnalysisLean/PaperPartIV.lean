/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3IVCertBounds
public import BotgeAnalysisLean.SU3LoopObservables
public import BotgeAnalysisLean.SU3ParabolicChambers
public import BotgeAnalysisLean.SU3TorusPoisson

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
Commit 2 exports:
- `thm_su3_weingarten` (`thm:su3-weingarten`)
- `thm_su3_makeenko_migdal` (`thm:su3-makeenko-migdal`)
Commit 3 exports:
- `thm_su3_hciz` (`thm:su3-hciz`)
- `thm_su3_poisson_instanton` (`thm:su3-poisson-instanton`)
- `prop_su3iv_certificate` (`prop:su3iv-certificate`)
-/

namespace BotgeAnalysisLean.Paper

@[expose] public section

open Complex Filter MeasureTheory Topology

open scoped Nat Matrix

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

/-- Label `thm:su3-weingarten`: exact `SU(3)` Weingarten Haar calculus — Levi-Civita determinant
and cofactor identities, vanishing first moment, quadratic (`1/3`), quartic (`1/8, -1/24`), and
cubic (`1/6 εε`) Weingarten formulas, norm-squared trace moments (`1, 2`), and gauge-invariant
3-quark baryon tensor with `∫ (Tr U)³ = 1`. -/
theorem thm_su3_weingarten :
    (∀ (U : SU3) (i₁ i₂ i₃ : Fin 3),
      ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
        leviCivita3 j₁ j₂ j₃ * U.mat i₁ j₁ * U.mat i₂ j₂ * U.mat i₃ j₃ =
        leviCivita3 i₁ i₂ i₃) ∧
      (∀ (U : SU3) (i₁ i₂ b : Fin 3),
        ∑ k₁ : Fin 3, ∑ k₂ : Fin 3, U.mat i₁ k₁ * U.mat i₂ k₂ * leviCivita3 k₁ k₂ b =
          ∑ a : Fin 3, leviCivita3 i₁ i₂ a * star (U.mat a b)) ∧
      (∀ i j : Fin 3, ∫ U : SU3, U.mat i j ∂su3Haar = 0) ∧
      (∀ i j k l : Fin 3,
        ∫ U : SU3, U.mat i j * star (U.mat k l) ∂su3Haar =
          if i = k ∧ j = l then (1 : ℂ) / 3 else 0) ∧
      (∀ A B : Matrix (Fin 3) (Fin 3) ℂ,
        ∫ U : SU3, (U.mat * A * U⁻¹.mat * B).trace ∂su3Haar =
          (1 / 3 : ℂ) * A.trace * B.trace) ∧
      (∀ i₁ j₁ i₂ j₂ k₁ l₁ k₂ l₂ : Fin 3,
        ∫ U : SU3,
          U.mat i₁ j₁ * U.mat i₂ j₂ * star (U.mat k₁ l₁) * star (U.mat k₂ l₂) ∂su3Haar =
          (1 / 8 : ℂ) *
              ((if i₁ = k₁ ∧ i₂ = k₂ then 1 else 0) * (if j₁ = l₁ ∧ j₂ = l₂ then 1 else 0) +
                (if i₁ = k₂ ∧ i₂ = k₁ then 1 else 0) * (if j₁ = l₂ ∧ j₂ = l₁ then 1 else 0)) -
            (1 / 24 : ℂ) *
              ((if i₁ = k₁ ∧ i₂ = k₂ then 1 else 0) * (if j₁ = l₂ ∧ j₂ = l₁ then 1 else 0) +
                (if i₁ = k₂ ∧ i₂ = k₁ then 1 else 0) * (if j₁ = l₁ ∧ j₂ = l₂ then 1 else 0))) ∧
      (∫ U : SU3, ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ) ∂su3Haar = 1) ∧
      (∫ U : SU3, ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) ∂su3Haar = 2) ∧
      (∀ i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3,
        ∫ U : SU3, U.mat i₁ j₁ * U.mat i₂ j₂ * U.mat i₃ j₃ ∂su3Haar =
          (1 / 6 : ℂ) * leviCivita3 i₁ i₂ i₃ * leviCivita3 j₁ j₂ j₃) ∧
      (∀ U₁ U₂ U₃ : SU3,
        su3Baryon U₁ U₂ U₃ =
          ∫ W : SU3, (U₁.mat * W.mat).trace * (U₂.mat * W.mat).trace *
            (U₃.mat * W.mat).trace ∂su3Haar) ∧
      (∀ g₁ g₂ U₁ U₂ U₃ : SU3,
        su3Baryon (g₁ * U₁ * g₂⁻¹) (g₁ * U₂ * g₂⁻¹) (g₁ * U₃ * g₂⁻¹) = su3Baryon U₁ U₂ U₃) ∧
      su3Baryon 1 1 1 = 1 ∧
      (∫ U : SU3, U.mat.trace ^ 3 ∂su3Haar = 1) :=
  ⟨BotgeAnalysisLean.su3_det_leviCivita,
    BotgeAnalysisLean.su3_cofactor_leviCivita,
    BotgeAnalysisLean.integral_su3_mat_entry,
    BotgeAnalysisLean.su3_weingarten_2,
    BotgeAnalysisLean.su3_weingarten_2_trace,
    BotgeAnalysisLean.su3_weingarten_4,
    BotgeAnalysisLean.integral_normSq_trace_sq,
    BotgeAnalysisLean.integral_normSq_trace_pow_four,
    BotgeAnalysisLean.su3_weingarten_cubic,
    BotgeAnalysisLean.su3Baryon_eq_integral,
    BotgeAnalysisLean.su3Baryon_gauge_inv,
    BotgeAnalysisLean.su3Baryon_one,
    BotgeAnalysisLean.integral_trace_cube⟩

/-- Label `thm:su3-makeenko-migdal`: `su(3)` Lie-algebra Fierz identity and Casimir Laplacian,
heat-kernel matrix-entry moments, four-face Makeenko–Migdal loop PDE, figure-eight loop and
fourth-moment limit, Newton identity and interior-lobe Limaçon loop (with sign reversal for
`A₂ > log 2`), planar baryonic `θ`-graph area law, and intersecting torus cycle correlators. -/
theorem thm_su3_makeenko_migdal :
    (∀ a : Fin 8, (gellMannT a)ᴴ = -gellMannT a) ∧
      (∀ a : Fin 8, (gellMannT a).trace = 0) ∧
      (∀ a b : Fin 8, (gellMannT a * gellMannT b).trace = if a = b then -(1 / 2 : ℂ) else 0) ∧
      (∀ M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ,
        ∑ a : Fin 8, (M₁ * gellMannT a * M₂ * gellMannT a).trace =
          -(1 / 2 : ℂ) * M₁.trace * M₂.trace + (1 / 6 : ℂ) * (M₁ * M₂).trace) ∧
      (∀ (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) (X₁ X₂ X₃ X₄ : SU3),
        (1 / 2 : ℂ) *
            (su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ Y X₂ X₃ X₄) X₁ -
              su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ X₁ Y X₃ X₄) X₂ +
              su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ X₁ X₂ Y X₄) X₃ -
              su3Laplacian (fun Y => su3FourFaceObs M₁ M₂ X₁ X₂ X₃ Y) X₄) =
          (1 / 2 : ℂ) * (X₄⁻¹.mat * M₁ * X₂.mat).trace * M₂.trace -
            (1 / 6 : ℂ) * su3FourFaceObs M₁ M₂ X₁ X₂ X₃ X₄) ∧
      (∀ {t : ℝ}, 0 < t → ∀ p q : ℕ,
        ∫ U : SU3, su3HeatKernelC (t : ℂ) U * su3MatChar p q U ∂su3Haar =
          (irrepDim p q : ℂ) * Complex.exp (-((t : ℂ) / 2) * (irrepCasimir p q : ℂ))) ∧
      (∀ {t : ℝ}, 0 < t → ∀ i j : Fin 3,
        ∫ U : SU3, su3HeatKernelC (t : ℂ) U * U.mat i j ∂su3Haar =
          if i = j then Complex.exp (-(2 / 3 : ℂ) * (t : ℂ)) else 0) ∧
      (∀ {t : ℝ}, 0 < t → ∀ a b c d : Fin 3,
        ∫ U : SU3, su3HeatKernelC (t : ℂ) U * U.mat a b * star (U.mat c d) ∂su3Haar =
          (if a = c ∧ b = d then (1 / 3 : ℂ) else 0) +
            Complex.exp (-(3 / 2 : ℂ) * (t : ℂ)) *
              ((if a = b ∧ c = d then (1 : ℂ) else 0) -
                (if a = c ∧ b = d then (1 / 3 : ℂ) else 0))) ∧
      (∀ {t₁ t₂ t₃ t₄ : ℝ}, 0 < t₁ → 0 < t₂ → 0 < t₃ → 0 < t₄ →
        ∀ M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ,
          su3FourFaceExp t₁ t₂ t₃ t₄ M₁ M₂ =
            Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) *
              ((1 / 3 : ℂ) * M₁.trace * M₂.trace +
                Complex.exp (-(3 / 2 : ℂ) * (t₃ : ℂ)) *
                  ((M₁ * M₂).trace - (1 / 3 : ℂ) * M₁.trace * M₂.trace))) ∧
      (∀ {t₁ t₂ t₃ t₄ : ℝ}, 0 < t₁ → 0 < t₂ → 0 < t₃ → 0 < t₄ →
        ∀ M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ,
          su3FourFaceSplitExp t₁ t₂ t₃ t₄ M₁ M₂ =
            Complex.exp (-(2 / 3 : ℂ) * ((t₂ : ℂ) + (t₄ : ℂ))) * M₁.trace * M₂.trace) ∧
      (∀ {t₁ t₂ t₃ t₄ : ℝ}, 0 < t₁ → 0 < t₂ → 0 < t₃ → 0 < t₄ →
        ∀ M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ,
          deriv (fun s => su3FourFaceExp s t₂ t₃ t₄ M₁ M₂) t₁ -
              deriv (fun s => su3FourFaceExp t₁ s t₃ t₄ M₁ M₂) t₂ +
              deriv (fun s => su3FourFaceExp t₁ t₂ s t₄ M₁ M₂) t₃ -
              deriv (fun s => su3FourFaceExp t₁ t₂ t₃ s M₁ M₂) t₄ =
            (1 / 2 : ℂ) * su3FourFaceSplitExp t₁ t₂ t₃ t₄ M₁ M₂ -
              (1 / 6 : ℂ) * su3FourFaceExp t₁ t₂ t₃ t₄ M₁ M₂) ∧
      (∀ {A₁ A₂ : ℝ}, 0 < A₁ → 0 < A₂ →
        su3FigureEightTr A₁ A₂ = 3 * Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ)))) ∧
      (∀ {A₁ A₂ : ℝ}, 0 < A₁ → 0 < A₂ →
        su3FigureEightNormTrSq A₁ A₂ =
          1 + 8 * Complex.exp (-(3 / 2 : ℂ) * ((A₁ + A₂ : ℝ) : ℂ))) ∧
      (∀ {A₁ A₂ : ℝ}, 0 < A₁ → 0 < A₂ →
        -deriv (fun a => su3FigureEightTr a A₂) A₁ - deriv (fun b => su3FigureEightTr A₁ b) A₂ =
          (1 / 2 : ℂ) * (∫ V₁ : SU3, su3HeatKernelC (A₁ : ℂ) V₁ * V₁.mat.trace ∂su3Haar) *
              (∫ V₂ : SU3, su3HeatKernelC (A₂ : ℂ) V₂ * V₂⁻¹.mat.trace ∂su3Haar) -
            (1 / 6 : ℂ) * su3FigureEightTr A₁ A₂ ∧
          -deriv (fun a => su3FigureEightTr a A₂) A₁ - deriv (fun b => su3FigureEightTr A₁ b) A₂ =
            4 * Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ)))) ∧
      Tendsto (fun t : ℝ => su3FigureEightFourthMoment (t / 2) (t / 2)) atTop (nhds 2) ∧
      (∀ U : SU3,
        (U * U).mat.trace = su3MatChar 2 0 U - su3MatChar 0 1 U ∧
          U.mat.trace ^ 2 = su3MatChar 2 0 U + su3MatChar 0 1 U) ∧
      (∀ {A₁ A₂ : ℝ}, 0 < A₁ → 0 < A₂ →
        su3LimaconTr A₁ A₂ =
          Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) *
            (6 * Complex.exp (-(5 / 3 : ℂ) * (A₂ : ℂ)) -
              3 * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)))) ∧
      (∀ {A₁ A₂ : ℝ}, 0 < A₁ → Real.log 2 < A₂ →
        (((1 / 3 : ℂ) * su3LimaconTr A₁ A₂).im = 0) ∧
          ((1 / 3 : ℂ) * su3LimaconTr A₁ A₂).re < 0) ∧
      (∀ {A₁ A₂ : ℝ}, 0 < A₁ → 0 < A₂ →
        2 * deriv (fun a => su3LimaconTr a A₂) A₁ - deriv (fun b => su3LimaconTr A₁ b) A₂ =
          (1 / 2 : ℂ) * su3LimaconSplit A₁ A₂ - (1 / 6 : ℂ) * su3LimaconTr A₁ A₂ ∧
          (1 / 3 : ℂ) *
              (2 * deriv (fun a => su3LimaconTr a A₂) A₁ -
                deriv (fun b => su3LimaconTr A₁ b) A₂) =
            (2 / 3 : ℂ) * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) *
              (Complex.exp (-(5 / 3 : ℂ) * (A₂ : ℂ)) +
                Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)))) ∧
      (∀ {A₁ A₂ : ℝ}, 0 < A₁ → 0 < A₂ →
        su3BaryonThetaExp A₁ A₂ = Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ)))) ∧
      (∀ {t : ℝ}, 0 < t → su3TorusExp t (fun U _ => U.mat.trace) = 0) ∧
      (∀ {t : ℝ}, 0 < t → su3TorusExp t (fun U V => U.mat.trace * V.mat.trace) = 0) ∧
      (∀ {t : ℝ}, 0 < t →
        su3TorusExp t (fun U _ => ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ)) =
          (su3GenusZ 1 0 t)⁻¹ *
            ∑' r : ℕ × ℕ,
              ((1 : ℂ) + (if 0 < r.1 then 1 else 0) + (if 0 < r.2 then 1 else 0)) *
                Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) ∧
      (∀ {t : ℝ}, 0 < t →
        su3TorusExp t (fun U V => (U * V * U⁻¹ * V⁻¹).mat.trace) =
          (su3GenusZ 1 0 t)⁻¹ *
            ∑' r : ℕ × ℕ,
              (irrepDim r.1 r.2 : ℂ) *
                Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) *
                (((irrepDim (r.1 + 1) r.2 : ℂ))⁻¹ +
                  (if 0 < r.1 then ((irrepDim (r.1 - 1) (r.2 + 1) : ℂ))⁻¹ else 0) +
                  (if 0 < r.2 then ((irrepDim r.1 (r.2 - 1) : ℂ))⁻¹ else 0))) :=
  ⟨BotgeAnalysisLean.gellMannT_skewHerm,
    BotgeAnalysisLean.gellMannT_trace,
    BotgeAnalysisLean.gellMannT_ortho,
    BotgeAnalysisLean.sum_gellMannT_trace_fierz,
    BotgeAnalysisLean.su3_four_face_fierz_laplacian,
    fun ht => BotgeAnalysisLean.integral_su3HeatKernel_mul_char ht,
    fun ht => BotgeAnalysisLean.integral_su3HeatKernel_mat_entry ht,
    fun ht => BotgeAnalysisLean.integral_su3HeatKernel_mat_mul_star ht,
    fun h1 h2 h3 h4 => BotgeAnalysisLean.su3FourFaceExp_eq h1 h2 h3 h4,
    fun h1 h2 h3 h4 => BotgeAnalysisLean.su3FourFaceSplitExp_eq h1 h2 h3 h4,
    fun h1 h2 h3 h4 => BotgeAnalysisLean.su3_makeenko_migdal_four_face h1 h2 h3 h4,
    fun h1 h2 => BotgeAnalysisLean.su3FigureEightTr_eq h1 h2,
    fun h1 h2 => BotgeAnalysisLean.su3FigureEightNormTrSq_eq h1 h2,
    fun h1 h2 => BotgeAnalysisLean.su3FigureEight_mm_pde h1 h2,
    BotgeAnalysisLean.tendsto_su3FigureEightFourthMoment,
    BotgeAnalysisLean.su3_trace_sq_eq_chars,
    fun h1 h2 => BotgeAnalysisLean.su3LimaconTr_eq h1 h2,
    fun h1 h2 => BotgeAnalysisLean.su3LimaconNormTr_neg_of_gt_log_two h1 h2,
    fun h1 h2 => BotgeAnalysisLean.su3Limacon_mm_pde h1 h2,
    fun h1 h2 => BotgeAnalysisLean.su3BaryonThetaExp_eq h1 h2,
    fun ht => BotgeAnalysisLean.su3TorusExp_trace_eq_zero ht,
    fun ht => BotgeAnalysisLean.su3TorusExp_trace_mul_trace_eq_zero ht,
    fun ht => BotgeAnalysisLean.su3TorusExp_normSq_trace ht,
    fun ht => BotgeAnalysisLean.su3TorusExp_comm_trace ht⟩

/-- Label `thm:su3-hciz`: algebraic `SU(3)` Harish-Chandra–Itzykson–Zuber formula — Vandermonde
determinant identity, exact complex determinant formula for all `t, a, b`, unitary conjugation
invariance, `t = 0` value and Weingarten first/second derivatives, and Row 8 closed form. -/
theorem thm_su3_hciz :
    (∀ a : Fin 3 → ℂ, su3Vandermonde a = altPolyRing 2 1 0 (a 0) (a 1) (a 2)) ∧
      (∀ (t : ℂ) (a b : Fin 3 → ℂ),
        t ^ 3 * su3Vandermonde a * su3Vandermonde b * su3HCIZ t a b = 2 * su3HCIZDet t a b) ∧
      (∀ (t : ℂ) (a b : Fin 3 → ℂ) (V₁ V₂ : SU3),
        ∫ U : SU3,
          Complex.exp (t * (U.mat * (V₁.mat * Matrix.diagonal a * V₁⁻¹.mat) * U⁻¹.mat *
            (V₂.mat * Matrix.diagonal b * V₂⁻¹.mat)).trace) ∂su3Haar = su3HCIZ t a b) ∧
      (∀ a b : Fin 3 → ℂ, su3HCIZ 0 a b = 1) ∧
      (∀ a b : Fin 3 → ℂ,
        HasDerivAt (fun t : ℂ => su3HCIZ t a b)
          ((1 / 3 : ℂ) * (a 0 + a 1 + a 2) * (b 0 + b 1 + b 2)) 0) ∧
      (∀ a b : Fin 3 → ℂ,
        deriv (deriv (fun t : ℂ => su3HCIZ t a b)) 0 =
          (1 / 8 : ℂ) * ((a 0 + a 1 + a 2) ^ 2 * (b 0 + b 1 + b 2) ^ 2 +
              (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) -
            (1 / 24 : ℂ) * ((a 0 + a 1 + a 2) ^ 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) +
              (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 + b 1 + b 2) ^ 2)) ∧
      su3HCIZ 1 ![2, 0, -2] ![1, 0, -1] =
        (((Real.exp 4 - 2 * Real.exp 2 + 2 * Real.exp (-2) - Real.exp (-4)) / 16 : ℝ) : ℂ) :=
  ⟨BotgeAnalysisLean.su3Vandermonde_eq_altPolyRing,
    BotgeAnalysisLean.su3HCIZ_formula,
    BotgeAnalysisLean.su3HCIZ_conj_inv,
    BotgeAnalysisLean.su3HCIZ_zero,
    BotgeAnalysisLean.hasDerivAt_su3HCIZ_zero,
    BotgeAnalysisLean.su3HCIZ_second_deriv_zero,
    BotgeAnalysisLean.su3HCIZ_eval_row8⟩

/-- Label `thm:su3-poisson-instanton`: `A₂` Poisson instanton duality — Weyl-regularized heat
kernel, center-twisted sphere instanton expansion and `S²` match, Row 9 `s = 1` shell tail bound
`< 10⁻¹⁸`, small-`t` sphere limits, 1D wall Poisson dual, torus theta decomposition, torus
Poisson dual, and small-`t` untwisted torus limit. -/
theorem thm_su3_poisson_instanton :
    (∀ {t : ℝ}, 0 < t → ∀ φ₁ φ₂ : ℝ,
      su3WeylJ φ₁ φ₂ * su3HeatKernel t (su3Diag φ₁ φ₂) =
        (16 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / t ^ 4) *
          ∑' k : ℤ × ℤ,
            a2RootProd (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) *
              Real.exp (-a2NormSq (φ₁ + 2 * Real.pi * k.1) (φ₂ + 2 * Real.pi * k.2) / t)) ∧
      (∀ (m : ℕ) {t : ℝ}, 0 < t →
        su3HeatKernel t (su3CenterPow m) =
          (8 * Real.sqrt 3 * Real.pi * Real.exp (t / 2) / (3 * t ^ 7)) *
            ∑' k : ℤ × ℤ,
              a2Poly t ((m : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi * k.1)
                  ((m : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi * k.2) *
                Real.exp (-a2NormSq ((m : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi * k.1)
                  ((m : ℝ) * (2 * Real.pi / 3) + 2 * Real.pi * k.2) / t)) ∧
      (∀ (m : ℕ) {t : ℝ}, 0 < t →
        su3GenusZ 0 m t = (su3HeatKernel t (su3CenterPow m) : ℂ)) ∧
      |1000 * su3HeatKernel (3 / 2) (su3CenterPow 1) - su3TwistedSphereLead32| <
        (1 : ℝ) / 10 ^ 18 ∧
      Tendsto (fun t : ℝ => t ^ 4 * su3HeatKernel t 1) (𝓝[>] 0)
        (nhds (16 * Real.sqrt 3 * Real.pi)) ∧
      Tendsto (fun t : ℝ => t ^ 6 * Real.exp (8 * Real.pi ^ 2 / (3 * t)) *
          su3HeatKernel t (su3CenterPow 1))
        (𝓝[>] 0) (nhds (512 * Real.sqrt 3 * Real.pi ^ 5)) ∧
      (∀ (m : ℕ) {t : ℝ}, 0 < t →
        a2ThetaWall m t =
          ((Real.sqrt (6 * Real.pi / t) : ℝ) : ℂ) *
            ∑' k : ℤ, Complex.exp (-(6 * Real.pi ^ 2 * ((k : ℝ) + (m : ℝ) / 3) ^ 2 / t : ℝ))) ∧
      (∀ (m : ℕ) {t : ℝ}, 0 < t →
        su3GenusZ 1 m t =
          (1 / 6 : ℂ) * Complex.exp ((t : ℂ) / 2) *
            (a2Theta t ((m : ℝ) * (2 * Real.pi / 3)) ((m : ℝ) * (2 * Real.pi / 3)) -
              3 * a2ThetaWall m t + 2)) ∧
      (∀ (m : ℕ) {t : ℝ}, 0 < t →
        su3GenusZ 1 m t =
          (1 / 6 : ℂ) * Complex.exp ((t : ℂ) / 2) *
            (((4 * Real.sqrt 3 * Real.pi / t : ℝ) : ℂ) *
                ∑' k : ℤ × ℤ, a2DualTerm t ((m : ℝ) * (2 * Real.pi / 3))
                  ((m : ℝ) * (2 * Real.pi / 3)) k -
              3 * ((Real.sqrt (6 * Real.pi / t) : ℝ) : ℂ) *
                ∑' k : ℤ,
                  Complex.exp (-(6 * Real.pi ^ 2 * ((k : ℝ) + (m : ℝ) / 3) ^ 2 / t : ℝ)) +
              2)) ∧
      Tendsto (fun t : ℝ => t * (su3GenusZ 1 0 t).re) (𝓝[>] 0)
        (nhds (2 * Real.sqrt 3 * Real.pi / 3)) :=
  ⟨fun ht => BotgeAnalysisLean.su3HeatKernel_weyl_poisson ht,
    fun m _ ht => BotgeAnalysisLean.su3Sphere_instanton_expansion m ht,
    fun m _ ht => BotgeAnalysisLean.su3GenusZ_zero_eq_heatKernel m ht,
    BotgeAnalysisLean.su3TwistedSphere_32_tail_bound,
    BotgeAnalysisLean.tendsto_su3Sphere_untwisted_small_t,
    BotgeAnalysisLean.tendsto_su3Sphere_twisted_small_t,
    fun m _ ht => BotgeAnalysisLean.a2ThetaWall_poisson m ht,
    fun m _ ht => BotgeAnalysisLean.su3Torus_theta_decomp m ht,
    fun m _ ht => BotgeAnalysisLean.su3Torus_poisson_dual m ht,
    BotgeAnalysisLean.tendsto_su3Torus_untwisted_small_t⟩

/-- Label `prop:su3iv-certificate`: kernel-checked signed `10⁻⁶` rational enclosures across all
nine Part IV certified rows (`SU3IVCertData` / `SU3IVCertBounds`). -/
theorem prop_su3iv_certificate :
    su3ivEvaluatedRows.length = 9 ∧
      ((su3ivRow1.valLo : ℝ) / 1000000 < su3WittenZeta 0 2 ∧
        su3WittenZeta 0 2 < (su3ivRow1.valHi : ℝ) / 1000000) ∧
      ((su3ivRow2.valLo : ℝ) / 1000000 < su3WittenZeta 1 2 ∧
        su3WittenZeta 1 2 < (su3ivRow2.valHi : ℝ) / 1000000) ∧
      ((su3ivRow3.valLo : ℝ) / 1000000 < su3WittenZeta 0 4 ∧
        su3WittenZeta 0 4 < (su3ivRow3.valHi : ℝ) / 1000000) ∧
      ((su3ivRow4.valLo : ℝ) / 1000000 < su3WittenZeta 1 4 ∧
        su3WittenZeta 1 4 < (su3ivRow4.valHi : ℝ) / 1000000) ∧
      ((su3ivRow5.valLo : ℝ) / 1000000 < su3WittenZeta 0 6 ∧
        su3WittenZeta 0 6 < (su3ivRow5.valHi : ℝ) / 1000000) ∧
      ((su3ivRow6.valLo : ℝ) / 1000000 < su3WittenZeta 1 6 ∧
        su3WittenZeta 1 6 < (su3ivRow6.valHi : ℝ) / 1000000) ∧
      ((su3ivRow7.valLo : ℝ) / 1000000 < ((1 / 3 : ℂ) * su3LimaconTr 1 1).re ∧
        ((1 / 3 : ℂ) * su3LimaconTr 1 1).re < (su3ivRow7.valHi : ℝ) / 1000000 ∧
        ((1 / 3 : ℂ) * su3LimaconTr 1 1).re < 0) ∧
      ((su3ivRow8.valLo : ℝ) / 1000000 < (su3HCIZ 1 ![2, 0, -2] ![1, 0, -1]).re ∧
        (su3HCIZ 1 ![2, 0, -2] ![1, 0, -1]).re < (su3ivRow8.valHi : ℝ) / 1000000) ∧
      ((su3ivRow9.valLo : ℝ) / 1000000 < 1000 * su3HeatKernel (3 / 2) (su3CenterPow 1) ∧
        1000 * su3HeatKernel (3 / 2) (su3CenterPow 1) < (su3ivRow9.valHi : ℝ) / 1000000) :=
  BotgeAnalysisLean.prop_su3iv_certificate

end

end BotgeAnalysisLean.Paper
