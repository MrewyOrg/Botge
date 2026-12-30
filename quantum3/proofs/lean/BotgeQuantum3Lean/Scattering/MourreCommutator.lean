/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.RAGE
public import BotgeQuantum2Lean.Dynamics.HardyHydrogen

/-!
# Quantum virial theorem, dilation group, and Mourre finite multiplicity

Formalizes the quantum virial theorem, the concrete `L²(ℝⁿ)` unitary dilation group, its exact
Fourier and Laplacian scaling laws, absence of positive eigenvalues for virial-positive
operators, exact 3D hydrogen virial ratios (`2T = -V`, `T = -E`, `V = 2E`), and Mourre's finite
eigenvalue multiplicity theorem:

* `virial_eigenstate_zero`: abstract virial theorem along a unitary group `D(θ)`.
* `dilationGroup n`: unitary dilation group `(D θ f)(x) = e^{n θ / 2} f(e^θ x)` on `L²(ℝⁿ)`.
* `physFourier_dilationGroup`: exact Fourier scaling `ℱ (D θ ψ) = D(-θ) (ℱ ψ)`.
* `dilation_freeLaplacian_scaling`: exact scaling `D(-θ) (-Δ) D(θ) = e^{2θ} (-Δ)` on `H²(ℝⁿ)`.
* `freeLaplacian_no_eigenvalues`: `-Δ` has no `L²(ℝⁿ)` eigenvalues.
* `no_positive_eigenvalue_of_virial_pos`: strict virial positivity rules out eigenstates.
* `hydrogen_virial_ratios`: exact `2 T = -V`, `T = -E`, `V = 2 E`, and `E ≤ 0` for eigenstates of
  `HardyHydrogen.hydrogenHamiltonian Z`.
* `mourre_finite_eigenvalue_multiplicity`: positive Mourre commutator modulo a compact operator
  forces every eigenspace to be finite-dimensional via
  `RAGE.isCompactOperator_exists_finite_rank_approx`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology ENNReal SchwartzMap Pointwise
open Filter MeasureTheory Set Submodule

namespace BotgeQuantum3Lean.Scattering

open BotgeQuantum2Lean.Core BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

universe u

section AbstractVirial

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Abstract quantum virial theorem**: if `A` is a symmetric operator, `D` is a unitary group
leaving `ψ`'s path `θ ↦ D θ ψ` in `A.domain`, `A ψ = E • ψ` for real `E`, `θ ↦ D θ ψ` is
differentiable at `0`, and `θ ↦ A (D θ ψ)` is continuous at `0`, then the virial expectation
`d/dθ |_{θ=0} ⟪D θ ψ, A (D θ ψ)⟫_ℂ` equals `0`. -/
theorem virial_eigenstate_zero (A : H →ₗ.[ℂ] H) (hA : IsSymmetric A)
    (D : UnitaryGroup H) (ψ : A.domain) (E : ℝ)
    (heig : A ψ = (E : ℂ) • ψ.1)
    (hinv : ∀ θ : ℝ, D θ ψ.1 ∈ A.domain)
    (hd : ∃ v : H, HasDerivAt (fun θ : ℝ => D θ ψ.1) v 0)
    (hcont : ContinuousAt (fun θ : ℝ => A ⟨D θ ψ.1, hinv θ⟩) 0) :
    HasDerivAt (fun θ : ℝ => ⟪D θ ψ.1, A ⟨D θ ψ.1, hinv θ⟩⟫_ℂ) 0 0 := by
  obtain ⟨v, hv⟩ := hd
  let g : ℝ → ℂ := fun θ => ⟪D θ ψ.1, A ⟨D θ ψ.1, hinv θ⟩⟫_ℂ
  have hg0 : g 0 = (E : ℂ) * ((‖ψ.1‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [g]
    have h0 : D 0 ψ.1 = ψ.1 := by rw [D.map_zero]; rfl
    have heq : (⟨D 0 ψ.1, hinv 0⟩ : A.domain) = ψ := Subtype.ext h0
    rw [heq, h0, heig, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hg_diff : ∀ θ : ℝ, g θ - g 0 =
      ⟪D θ ψ.1 - ψ.1, A ⟨D θ ψ.1, hinv θ⟩ - (E : ℂ) • D θ ψ.1⟫_ℂ := by
    intro θ
    have hnorm : ⟪D θ ψ.1, (E : ℂ) • D θ ψ.1⟫_ℂ = g 0 := by
      rw [hg0, inner_smul_right, inner_self_eq_norm_sq_to_K, D.norm_map]
      push_cast; rfl
    have horth : ⟪ψ.1, A ⟨D θ ψ.1, hinv θ⟩ - (E : ℂ) • D θ ψ.1⟫_ℂ = 0 := by
      rw [inner_sub_right, ← hA.2 ψ ⟨D θ ψ.1, hinv θ⟩, heig, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, sub_self]
    rw [inner_sub_left, horth, sub_zero, inner_sub_right, hnorm]
  have hslope : Tendsto (fun θ : ℝ => θ⁻¹ • (g θ - g 0)) (𝓝[≠] 0) (𝓝 0) := by
    have hD_sl : Tendsto (fun θ : ℝ => θ⁻¹ • (D θ ψ.1 - ψ.1)) (𝓝[≠] 0) (𝓝 v) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp hv
      simpa [D.map_zero] using h
    have hres_t : Tendsto (fun θ : ℝ => A ⟨D θ ψ.1, hinv θ⟩ - (E : ℂ) • D θ ψ.1)
        (𝓝[≠] 0) (𝓝 0) := by
      have hc0 : A ⟨D 0 ψ.1, hinv 0⟩ - (E : ℂ) • D 0 ψ.1 = 0 := by
        have h0 : D 0 ψ.1 = ψ.1 := by rw [D.map_zero]; rfl
        have heq : (⟨D 0 ψ.1, hinv 0⟩ : A.domain) = ψ := Subtype.ext h0
        rw [heq, h0, heig, sub_self]
      rw [← hc0]
      exact (hcont.tendsto.sub ((D.continuous_apply ψ.1).continuousAt.tendsto.const_smul
        (E : ℂ))).mono_left nhdsWithin_le_nhds
    have hlim := Filter.Tendsto.inner (𝕜 := ℂ) hD_sl hres_t
    rw [inner_zero_right] at hlim
    refine hlim.congr fun θ => ?_
    rw [hg_diff θ, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
      Complex.real_smul]
  refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
  have hg0_eq : g 0 = ⟪ψ.1, A ψ⟫_ℂ := by
    dsimp only [g]
    have h0 : D 0 ψ.1 = ψ.1 := by rw [D.map_zero]; rfl
    have heq : (⟨D 0 ψ.1, hinv 0⟩ : A.domain) = ψ := Subtype.ext h0
    rw [heq, h0]
  exact hslope.congr fun θ => by
    rw [zero_add]

/-- Strict positivity of a virial derivative rules out eigenstates. -/
theorem no_positive_eigenvalue_of_virial_pos (A : H →ₗ.[ℂ] H) (hA : IsSymmetric A)
    (D : UnitaryGroup H) (ψ : A.domain) (E : ℝ)
    (heig : A ψ = (E : ℂ) • ψ.1)
    (hinv : ∀ θ : ℝ, D θ ψ.1 ∈ A.domain)
    (hd : ∃ v : H, HasDerivAt (fun θ : ℝ => D θ ψ.1) v 0)
    (hcont : ContinuousAt (fun θ : ℝ => A ⟨D θ ψ.1, hinv θ⟩) 0)
    {b : ℂ} (hderiv : HasDerivAt (fun θ : ℝ => ⟪D θ ψ.1, A ⟨D θ ψ.1, hinv θ⟩⟫_ℂ) b 0)
    {c : ℝ} (hc : 0 < c) (hpos : c * ‖ψ.1‖ ^ 2 ≤ b.re) :
    ψ.1 = 0 := by
  have h0 := virial_eigenstate_zero A hA D ψ E heig hinv hd hcont
  have hb0 : b = 0 := hderiv.unique h0
  rw [hb0, Complex.zero_re] at hpos
  have hn0 : ‖ψ.1‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖ψ.1‖ = 0 := by nlinarith [norm_nonneg ψ.1]
  exact norm_eq_zero.mp hnorm0

omit [CompleteSpace H] in
/-- **Mourre finite eigenvalue multiplicity**: if a subspace `V` satisfies the virial identity
`Re ⟪ψ, B ψ⟫ = 0` and a Mourre lower bound `c ‖ψ‖² ≤ Re ⟪ψ, B ψ⟫ + Re ⟪ψ, K ψ⟫` with `c > 0`
and compact `K : H →L[ℂ] H`, then `V` is finite-dimensional. -/
theorem mourre_finite_eigenvalue_multiplicity (V : Submodule ℂ H)
    (B K : H →L[ℂ] H) (hK : IsCompactOperator K) {c : ℝ} (hc : 0 < c)
    (hvir : ∀ ψ ∈ V, (⟪ψ, B ψ⟫_ℂ).re = 0)
    (hmourre : ∀ ψ ∈ V, c * ‖ψ‖ ^ 2 ≤ (⟪ψ, B ψ⟫_ℂ).re + (⟪ψ, K ψ⟫_ℂ).re) :
    FiniteDimensional ℂ V := by
  obtain ⟨W, hW_fd, P, hP_mem, hP_approx⟩ :=
    isCompactOperator_exists_finite_rank_approx K hK (half_pos hc)
  let _ : FiniteDimensional ℂ W := hW_fd
  let T : V →ₗ[ℂ] W :=
    { toFun := fun ψ => ⟨P (K ψ.1), hP_mem (K ψ.1)⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun r x => Subtype.ext (by simp) }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    have hPK0 : P (K ψ.1) = 0 := congrArg Subtype.val hψ
    have hm := hmourre ψ.1 ψ.2
    rw [hvir ψ.1 ψ.2, zero_add] at hm
    have hK_eq : K ψ.1 = (K - P ∘L K) ψ.1 := by
      simp [hPK0]
    have hbd : (⟪ψ.1, K ψ.1⟫_ℂ).re ≤ (c / 2) * ‖ψ.1‖ ^ 2 := by
      calc (⟪ψ.1, K ψ.1⟫_ℂ).re
          ≤ ‖⟪ψ.1, K ψ.1⟫_ℂ‖ := Complex.re_le_norm _
        _ = ‖⟪ψ.1, (K - P ∘L K) ψ.1⟫_ℂ‖ := by rw [hK_eq]
        _ ≤ ‖ψ.1‖ * ‖(K - P ∘L K) ψ.1‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ.1‖ * (‖K - P ∘L K‖ * ‖ψ.1‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖ψ.1‖ * ((c / 2) * ‖ψ.1‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_approx (norm_nonneg _))
              (norm_nonneg _)
        _ = (c / 2) * ‖ψ.1‖ ^ 2 := by ring
    have hn0 : ‖ψ.1‖ ^ 2 ≤ 0 := by nlinarith
    exact Subtype.ext (norm_eq_zero.mp (by nlinarith [norm_nonneg ψ.1]))
  exact FiniteDimensional.of_injective T hinj

end AbstractVirial

/-! ### Concrete `L²(ℝⁿ)` unitary dilation group and Fourier/Laplacian scaling -/

section DilationGroup

/-- Pointwise unitary dilation on `ℝⁿ`: `(D_θ f)(x) = e^{n θ / 2} f(e^θ x)`. -/
def dilationFun (n : ℕ) (θ : ℝ) (f : Rn n → ℂ) (x : Rn n) : ℂ :=
  ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) * f (Real.exp θ • x)

lemma dilationFun_zero (n : ℕ) (f : Rn n → ℂ) : dilationFun n 0 f = f := by
  funext x; simp [dilationFun]

private lemma qmp_exp_smul (n : ℕ) (α : ℝ) :
    QuasiMeasurePreserving (fun x : Rn n => Real.exp α • x) volume volume := by
  have hm : Measurable (fun x : Rn n => Real.exp α • x) :=
    (continuous_const_smul (Real.exp α)).measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hm hs]
  have heq : (fun x : Rn n => Real.exp α • x) ⁻¹' s = (Real.exp α)⁻¹ • s := by
    ext x
    constructor
    · intro hx; exact ⟨Real.exp α • x, hx, by simp [smul_smul]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [smul_smul, mul_inv_cancel₀ (Real.exp_pos α).ne'] using hy
  rw [heq, MeasureTheory.Measure.addHaar_smul, h0, mul_zero]

lemma dilationFun_add (n : ℕ) (θ₁ θ₂ : ℝ) (f : Rn n → ℂ) :
    dilationFun n (θ₁ + θ₂) f = dilationFun n θ₁ (dilationFun n θ₂ f) := by
  funext x
  simp only [dilationFun, smul_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  · ring_nf
  · rw [add_comm θ₂ θ₁]

lemma dilation_integral_eq (n : ℕ) (θ : ℝ) (g : Rn n → ℝ) :
    ∫ x : Rn n, Real.exp ((n : ℝ) * θ) * g (Real.exp θ • x) = ∫ y : Rn n, g y := by
  rw [integral_const_mul]
  have hsm := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure (Rn n))) g
    (Real.exp θ)
  have hfin : Module.finrank ℝ (Rn n) = n := finrank_euclideanSpace_fin
  rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos (Real.exp_pos θ) n)), smul_eq_mul] at hsm
  rw [hsm, ← mul_assoc, show (Real.exp θ) ^ n = Real.exp ((n : ℝ) * θ) from
    (Real.exp_nat_mul θ n).symm, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

lemma dilation_memLp (n : ℕ) (θ : ℝ) (f : L2 (Rn n)) :
    MemLp (dilationFun n θ f) 2 volume := by
  have hmeas : AEStronglyMeasurable (dilationFun n θ f) volume :=
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_exp_smul n θ)).const_mul _
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hf_int : Integrable (fun y : Rn n => ‖f y‖ ^ 2) volume :=
    (Lp.memLp f).integrable_norm_pow (by norm_num)
  have hcomp : Integrable (fun x : Rn n => ‖f (Real.exp θ • x)‖ ^ 2) volume :=
    hf_int.comp_smul (Real.exp_pos θ).ne'
  refine (hcomp.const_mul (Real.exp ((n : ℝ) * θ))).congr (Eventually.of_forall fun x => ?_)
  simp only [dilationFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

/-- The dilation operator `D_θ : L²(ℝⁿ) ≃ₗᵢ[ℂ] L²(ℝⁿ)` as a unitary linear isometry equivalence. -/
def dilationEquiv (n : ℕ) (θ : ℝ) : L2 (Rn n) ≃ₗᵢ[ℂ] L2 (Rn n) :=
  let toFun : L2 (Rn n) → L2 (Rn n) := fun f => (dilation_memLp n θ f).toLp (dilationFun n θ f)
  have hnorm : ∀ f : L2 (Rn n), ‖toFun f‖ = ‖f‖ := fun f => by
    have hsq : ‖toFun f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
      calc ∫ x : Rn n, ‖toFun f x‖ ^ 2
          = ∫ x : Rn n, ‖dilationFun n θ f x‖ ^ 2 :=
            integral_congr_ae ((dilation_memLp n θ f).coeFn_toLp.mono fun x hx => by
              dsimp only; rw [hx])
        _ = ∫ x : Rn n, Real.exp ((n : ℝ) * θ) * ‖f (Real.exp θ • x)‖ ^ 2 := by
            congr 1; funext x
            simp only [dilationFun, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
            congr 2; ring
        _ = ∫ y : Rn n, ‖f y‖ ^ 2 := dilation_integral_eq n θ (fun y => ‖f y‖ ^ 2)
    nlinarith [norm_nonneg (toFun f), norm_nonneg f]
  { toFun := toFun
    map_add' := fun f g => L2_ext_ae <| by
      have h1 := (dilation_memLp n θ (f + g)).coeFn_toLp
      have h2 := (dilation_memLp n θ f).coeFn_toLp
      have h3 := (dilation_memLp n θ g).coeFn_toLp
      have h4 := (Lp.coeFn_add f g).comp_tendsto (qmp_exp_smul n θ).tendsto_ae
      have h5 := Lp.coeFn_add (toFun f) (toFun g)
      filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
      change (toFun (f + g) : Rn n → ℂ) x = (toFun f + toFun g : L2 (Rn n)) x
      rw [hx1, hx5, Pi.add_apply, hx2, hx3]
      change ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) * (f + g : L2 (Rn n)) (Real.exp θ • x) =
        ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) * f (Real.exp θ • x) +
        ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) * g (Real.exp θ • x)
      have h4x : (f + g : L2 (Rn n)) (Real.exp θ • x) =
          f (Real.exp θ • x) + g (Real.exp θ • x) := hx4
      rw [h4x, mul_add]
    map_smul' := fun c f => L2_ext_ae <| by
      have h1 := (dilation_memLp n θ (c • f)).coeFn_toLp
      have h2 := (dilation_memLp n θ f).coeFn_toLp
      have h3 := (Lp.coeFn_smul c f).comp_tendsto (qmp_exp_smul n θ).tendsto_ae
      have h4 := Lp.coeFn_smul c (toFun f)
      filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
      change (toFun (c • f) : Rn n → ℂ) x = (c • toFun f : L2 (Rn n)) x
      rw [hx1, hx4, Pi.smul_apply, hx2]
      change ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) * (c • f : L2 (Rn n)) (Real.exp θ • x) =
        c * (((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) * f (Real.exp θ • x))
      have h3x : (c • f : L2 (Rn n)) (Real.exp θ • x) = c * f (Real.exp θ • x) := hx3
      rw [h3x]; ring
    invFun := fun f => (dilation_memLp n (-θ) f).toLp (dilationFun n (-θ) f)
    left_inv := fun f => by
      refine L2_ext_ae ?_
      have h1 := (dilation_memLp n (-θ) (toFun f)).coeFn_toLp
      have h2 := ((dilation_memLp n θ f).coeFn_toLp).comp_tendsto
        (qmp_exp_smul n (-θ)).tendsto_ae
      filter_upwards [h1, h2] with x hx1 hx2
      change (((dilation_memLp n (-θ) (toFun f)).toLp (dilationFun n (-θ) (toFun f))) :
        Rn n → ℂ) x = f x
      rw [hx1]
      change ((Real.exp ((n : ℝ) * (-θ) / 2) : ℝ) : ℂ) *
        (toFun f : Rn n → ℂ) (Real.exp (-θ) • x) = f x
      have h2x : (toFun f : Rn n → ℂ) (Real.exp (-θ) • x) =
          dilationFun n θ f (Real.exp (-θ) • x) := hx2
      rw [h2x]
      dsimp only [dilationFun]
      rw [smul_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      rw [show (n : ℝ) * (-θ) / 2 + (n : ℝ) * θ / 2 = 0 by ring,
        show θ + -θ = 0 by ring,
        Real.exp_zero, Complex.ofReal_one, one_mul, one_smul]
    right_inv := fun f => by
      refine L2_ext_ae ?_
      have h1 := (dilation_memLp n θ
        ((dilation_memLp n (-θ) f).toLp (dilationFun n (-θ) f))).coeFn_toLp
      have h2 := ((dilation_memLp n (-θ) f).coeFn_toLp).comp_tendsto
        (qmp_exp_smul n θ).tendsto_ae
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1]
      change ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) *
        (((dilation_memLp n (-θ) f).toLp (dilationFun n (-θ) f) : Rn n → ℂ)
          (Real.exp θ • x)) = f x
      have h2x : ((dilation_memLp n (-θ) f).toLp (dilationFun n (-θ) f) : Rn n → ℂ)
          (Real.exp θ • x) = dilationFun n (-θ) f (Real.exp θ • x) := hx2
      rw [h2x]
      dsimp only [dilationFun]
      rw [smul_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      rw [show (n : ℝ) * θ / 2 + (n : ℝ) * (-θ) / 2 = 0 by ring,
        show -θ + θ = 0 by ring,
        Real.exp_zero, Complex.ofReal_one, one_mul, one_smul]
    norm_map' := hnorm }

theorem dilationEquiv_coeFn (n : ℕ) (θ : ℝ) (f : L2 (Rn n)) :
    (dilationEquiv n θ f : Rn n → ℂ) =ᵐ[volume] dilationFun n θ f := by
  change ((dilation_memLp n θ f).toLp (dilationFun n θ f) : Rn n → ℂ) =ᵐ[volume] _
  exact (dilation_memLp n θ f).coeFn_toLp

theorem dilationEquiv_zero (n : ℕ) (f : L2 (Rn n)) : dilationEquiv n 0 f = f := by
  refine L2_ext_ae ?_
  filter_upwards [dilationEquiv_coeFn n 0 f] with x hx
  rw [hx, dilationFun_zero]

theorem dilationEquiv_add (n : ℕ) (θ₁ θ₂ : ℝ) (f : L2 (Rn n)) :
    dilationEquiv n (θ₁ + θ₂) f = dilationEquiv n θ₁ (dilationEquiv n θ₂ f) := by
  refine L2_ext_ae ?_
  have hq : QuasiMeasurePreserving (fun x : Rn n => Real.exp θ₁ • x) volume volume :=
    qmp_exp_smul n θ₁
  filter_upwards [dilationEquiv_coeFn n (θ₁ + θ₂) f,
    dilationEquiv_coeFn n θ₁ (dilationEquiv n θ₂ f),
    (dilationEquiv_coeFn n θ₂ f).comp_tendsto hq.tendsto_ae] with x hx1 hx2 hx3
  rw [hx1, hx2, dilationFun_add]
  dsimp only [dilationFun]
  have h3x : (dilationEquiv n θ₂ f : Rn n → ℂ) (Real.exp θ₁ • x) =
      dilationFun n θ₂ f (Real.exp θ₁ • x) := hx3
  rw [h3x]
  rfl

theorem dilationEquiv_symm (n : ℕ) (θ : ℝ) :
    (dilationEquiv n θ).symm = dilationEquiv n (-θ) := by
  ext f : 1
  refine L2_ext_ae ?_
  filter_upwards [((dilation_memLp n (-θ) f).coeFn_toLp),
    dilationEquiv_coeFn n (-θ) f] with x h1 h2
  change ((dilation_memLp n (-θ) f).toLp (dilationFun n (-θ) f) : Rn n → ℂ) x = _
  rw [h1, h2]

theorem dilationEquiv_continuous_schwartz (n : ℕ) (f : 𝓢(Rn n, ℂ)) :
    Continuous (fun θ : ℝ => dilationEquiv n θ (f.toLp 2 volume)) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  have hlim : Tendsto (fun θ : ℝ => ‖dilationEquiv n θ (f.toLp 2 volume) -
      dilationEquiv n θ₀ (f.toLp 2 volume)‖ ^ 2) (𝓝 θ₀) (𝓝 0) := by
    have hsq_eq : ∀ θ : ℝ,
        ‖dilationEquiv n θ (f.toLp 2 volume) - dilationEquiv n θ₀ (f.toLp 2 volume)‖ ^ 2 =
          ∫ x : Rn n, ‖dilationFun n θ f x - dilationFun n θ₀ f x‖ ^ 2 := fun θ => by
      rw [L2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (dilationEquiv n θ (f.toLp 2 volume))
          (dilationEquiv n θ₀ (f.toLp 2 volume)),
        dilationEquiv_coeFn n θ (f.toLp 2 volume),
        dilationEquiv_coeFn n θ₀ (f.toLp 2 volume),
        (SchwartzMap.coeFn_toLp f 2 volume).comp_tendsto (qmp_exp_smul n θ).tendsto_ae,
        (SchwartzMap.coeFn_toLp f 2 volume).comp_tendsto (qmp_exp_smul n θ₀).tendsto_ae]
        with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3]
      simp only [dilationFun]
      have h4x : (f.toLp 2 volume : Rn n → ℂ) (Real.exp θ • x) = f (Real.exp θ • x) := h4
      have h5x : (f.toLp 2 volume : Rn n → ℂ) (Real.exp θ₀ • x) = f (Real.exp θ₀ • x) := h5
      rw [h4x, h5x]
    simp_rw [hsq_eq]
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := f.decay 0 0
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := f.decay (n + 1) 0
    set C : ℝ := (2 : ℝ) ^ (n + 1) * (C₀ + C₁)
    have hC_nn : 0 ≤ C := by positivity
    have hbd_f : ∀ y : Rn n, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (-((n + 1 : ℕ) : ℤ)) := fun y => by
      have h0 : ‖f y‖ ≤ C₀ := by
        simpa [norm_iteratedFDeriv_zero, pow_zero] using hC₀ y
      have h1 : ‖y‖ ^ (n + 1) * ‖f y‖ ≤ C₁ := by
        simpa [norm_iteratedFDeriv_zero] using hC₁ y
      have hpow_pos : 0 < (1 + ‖y‖) ^ (n + 1) := by positivity
      have hadd : (1 + ‖y‖) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) * (1 + ‖y‖ ^ (n + 1)) := by
        have hsum : 1 + ‖y‖ ≤ 2 * max 1 ‖y‖ := by
          have h1m : (1 : ℝ) ≤ max 1 ‖y‖ := le_max_left _ _
          have h2m : ‖y‖ ≤ max 1 ‖y‖ := le_max_right _ _
          linarith
        calc (1 + ‖y‖) ^ (n + 1)
            ≤ (2 * max 1 ‖y‖) ^ (n + 1) := pow_le_pow_left₀ (by positivity) hsum _
          _ = (2 : ℝ) ^ (n + 1) * (max 1 ‖y‖) ^ (n + 1) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ (n + 1) * (1 + ‖y‖ ^ (n + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases max_choice 1 ‖y‖ with h | h <;> rw [h]
              · simp
              · linarith
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
      calc ‖f y‖ * (1 + ‖y‖) ^ (n + 1)
          ≤ ‖f y‖ * ((2 : ℝ) ^ (n + 1) * (1 + ‖y‖ ^ (n + 1))) :=
            mul_le_mul_of_nonneg_left hadd (norm_nonneg _)
        _ = (2 : ℝ) ^ (n + 1) * (‖f y‖ + ‖y‖ ^ (n + 1) * ‖f y‖) := by ring
        _ ≤ (2 : ℝ) ^ (n + 1) * (C₀ + C₁) :=
            mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity)
    set c : ℝ := Real.exp (θ₀ - 1)
    have hc_pos : 0 < c := Real.exp_pos _
    let bound : Rn n → ℝ := fun x =>
      4 * Real.exp ((n : ℝ) * (θ₀ + 1)) * C ^ 2 * (1 + ‖c • x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))
    have hdom_int : Integrable bound volume := by
      have hr : (Module.finrank ℝ (Rn n) : ℝ) < (2 * (n + 1) : ℝ) := by
        rw [finrank_euclideanSpace_fin]; linarith
      have hbase : Integrable (fun y : Rn n => (1 + ‖y‖ ^ 2) ^ (-(2 * (n + 1) : ℝ) / 2))
          volume := integrable_rpow_neg_one_add_norm_sq hr
      have hbase' : Integrable (fun y : Rn n => (1 + ‖y‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))) volume :=
        hbase.congr (Eventually.of_forall fun y => by
          dsimp only; congr 1; push_cast; ring)
      exact (hbase'.comp_smul hc_pos.ne').const_mul _
    have hzero_int : (0 : ℝ) = ∫ _ : Rn n, (0 : ℝ) := by simp
    rw [hzero_int]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hdom_int ?_
    · refine Eventually.of_forall fun θ => ?_
      have hc_f : Continuous (fun x : Rn n =>
          ‖dilationFun n θ f x - dilationFun n θ₀ f x‖ ^ 2) := by
        unfold dilationFun
        exact ((continuous_const.mul (f.continuous.comp (continuous_const_smul (Real.exp θ)))).sub
          (continuous_const.mul (f.continuous.comp
            (continuous_const_smul (Real.exp θ₀))))).norm.pow 2
      exact hc_f.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (by linarith : θ₀ - 1 < θ₀) (by linarith : θ₀ < θ₀ + 1)]
        with θ hθ
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hpt : ∀ α ∈ Ioo (θ₀ - 1) (θ₀ + 1),
          ‖dilationFun n α f x‖ ≤
            Real.exp ((n : ℝ) * (θ₀ + 1) / 2) * C * (1 + ‖c • x‖) ^ (-((n + 1 : ℕ) : ℤ)) :=
        fun α hα => by
        simp only [dilationFun, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1 : Real.exp ((n : ℝ) * α / 2) ≤ Real.exp ((n : ℝ) * (θ₀ + 1) / 2) :=
          Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n, hα.2])
        have h2 : ‖c • x‖ ≤ ‖Real.exp α • x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hα.1.le) (norm_nonneg _)
        have h3 : (1 + ‖Real.exp α • x‖) ^ (-((n + 1 : ℕ) : ℤ)) ≤
            (1 + ‖c • x‖) ^ (-((n + 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
        calc Real.exp ((n : ℝ) * α / 2) * ‖f (Real.exp α • x)‖
            ≤ Real.exp ((n : ℝ) * (θ₀ + 1) / 2) *
                (C * (1 + ‖Real.exp α • x‖) ^ (-((n + 1 : ℕ) : ℤ))) :=
              mul_le_mul h1 (hbd_f _) (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp ((n : ℝ) * (θ₀ + 1) / 2) * C * (1 + ‖c • x‖) ^ (-((n + 1 : ℕ) : ℤ)) := by
              rw [mul_assoc (Real.exp _)]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h3 hC_nn) (Real.exp_pos _).le
      have hsub_le : ‖dilationFun n θ f x - dilationFun n θ₀ f x‖ ≤
          2 * (Real.exp ((n : ℝ) * (θ₀ + 1) / 2) * C * (1 + ‖c • x‖) ^ (-((n + 1 : ℕ) : ℤ))) :=
        (norm_sub_le _ _).trans (by
          linarith [hpt θ hθ, hpt θ₀ ⟨by linarith, by linarith⟩])
      have hsq_r : ((1 + ‖c • x‖) ^ (-((n + 1 : ℕ) : ℤ))) ^ 2 ≤
          (1 + ‖c • x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ)) := by
        rw [zpow_neg, zpow_natCast, inv_pow, ← Real.rpow_natCast (1 + ‖c • x‖),
          ← Real.rpow_natCast ((1 + ‖c • x‖) ^ _), ← Real.rpow_mul (by positivity),
          Real.rpow_neg (by positivity)]
        refine inv_anti₀ (by positivity) ?_
        have hle : 1 + ‖c • x‖ ^ 2 ≤ (1 + ‖c • x‖) ^ 2 := by nlinarith [norm_nonneg (c • x)]
        calc (1 + ‖c • x‖ ^ 2) ^ ((n + 1 : ℕ) : ℝ)
            ≤ ((1 + ‖c • x‖) ^ 2) ^ ((n + 1 : ℕ) : ℝ) :=
              Real.rpow_le_rpow (by positivity) hle (by positivity)
          _ = (1 + ‖c • x‖) ^ (((n + 1 : ℕ) : ℝ) * 2) := by
              rw [← Real.rpow_natCast (1 + ‖c • x‖) 2, ← Real.rpow_mul (by positivity)]
              congr 1; push_cast; ring
      calc ‖dilationFun n θ f x - dilationFun n θ₀ f x‖ ^ 2
          ≤ (2 * (Real.exp ((n : ℝ) * (θ₀ + 1) / 2) * C *
              (1 + ‖c • x‖) ^ (-((n + 1 : ℕ) : ℤ)))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsub_le 2
        _ = 4 * Real.exp ((n : ℝ) * (θ₀ + 1)) * C ^ 2 *
              ((1 + ‖c • x‖) ^ (-((n + 1 : ℕ) : ℤ))) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul,
              show ((2 : ℕ) : ℝ) * ((n : ℝ) * (θ₀ + 1) / 2) = (n : ℝ) * (θ₀ + 1) by ring]
            ring
        _ ≤ bound x := by
            dsimp only [bound]
            exact mul_le_mul_of_nonneg_left hsq_r (by positivity)
    · refine Eventually.of_forall fun x => ?_
      have hc_p : Continuous (fun θ : ℝ => dilationFun n θ f x) := by
        unfold dilationFun
        exact (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2))).mul
          (f.continuous.comp (Real.continuous_exp.smul (continuous_const (y := x))))
      have ht := ((hc_p.sub (continuous_const (y := dilationFun n θ₀ f x))).norm.pow 2
        ).continuousAt (x := θ₀) |>.tendsto
      exact ht.trans_eq (by
        congr 1; simp [dilationFun])
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.mp hlim (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun θ hθ => ?_⟩
  rw [dist_eq_norm]
  have hlt := h hθ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  nlinarith [norm_nonneg (dilationEquiv n θ (f.toLp 2 volume) -
    dilationEquiv n θ₀ (f.toLp 2 volume))]

/-- The concrete unitary dilation group `D(θ) : UnitaryGroup (L²(ℝⁿ))`. -/
def dilationGroup (n : ℕ) : UnitaryGroup (L2 (Rn n)) where
  toFun θ := (dilationEquiv n θ).toLinearIsometry.toContinuousLinearMap
  map_zero' := ContinuousLinearMap.ext fun f => dilationEquiv_zero n f
  map_add' s t := ContinuousLinearMap.ext fun f => dilationEquiv_add n s t f
  adjoint_eq' θ := by
    ext f : 1
    refine ext_inner_left ℂ fun g => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪dilationEquiv n θ g, f⟫_ℂ = ⟪g, dilationEquiv n (-θ) f⟫_ℂ
    rw [← (dilationEquiv n (-θ)).inner_map_map (dilationEquiv n θ g) f,
      show dilationEquiv n (-θ) (dilationEquiv n θ g) = g by
        rw [← dilationEquiv_add, neg_add_cancel, dilationEquiv_zero]]
  strong_cont' ψ := by
    have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := Rn n) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    rw [continuous_iff_continuousAt]
    intro θ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp hdense ψ (ε / 3) (by positivity)
    have hf_d : ‖ψ - f.toLp 2 volume‖ < ε / 3 := by
      rw [dist_eq_norm] at hf; exact hf
    obtain ⟨δ, hδ, hfc⟩ := Metric.continuousAt_iff.mp
      ((dilationEquiv_continuous_schwartz n f).continuousAt (x := θ₀)) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun θ hθ => ?_⟩
    have hf_t := hfc hθ
    rw [dist_eq_norm] at hf_t ⊢
    calc ‖dilationEquiv n θ ψ - dilationEquiv n θ₀ ψ‖
        = ‖dilationEquiv n θ (ψ - f.toLp 2 volume) +
            (dilationEquiv n θ (f.toLp 2 volume) - dilationEquiv n θ₀ (f.toLp 2 volume)) +
            dilationEquiv n θ₀ (f.toLp 2 volume - ψ)‖ := by
          simp only [map_sub]; abel_nf
      _ ≤ ‖dilationEquiv n θ (ψ - f.toLp 2 volume)‖ +
            ‖dilationEquiv n θ (f.toLp 2 volume) - dilationEquiv n θ₀ (f.toLp 2 volume)‖ +
            ‖dilationEquiv n θ₀ (f.toLp 2 volume - ψ)‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ = ‖ψ - f.toLp 2 volume‖ +
            ‖dilationEquiv n θ (f.toLp 2 volume) - dilationEquiv n θ₀ (f.toLp 2 volume)‖ +
            ‖ψ - f.toLp 2 volume‖ := by
          rw [(dilationEquiv n θ).norm_map, (dilationEquiv n θ₀).norm_map, norm_sub_rev]
      _ < ε := by linarith

@[simp]
theorem dilationGroup_apply (n : ℕ) (θ : ℝ) (ψ : L2 (Rn n)) :
    dilationGroup n θ ψ = dilationEquiv n θ ψ := rfl

/-- **Exact Fourier scaling of dilations**: `ℱ (D_θ ψ) = D_{-θ} (ℱ ψ)` on `L²(ℝⁿ)`. -/
theorem physFourier_dilationGroup (n : ℕ) (θ : ℝ) (ψ : L2 (Rn n)) :
    physFourier (Rn n) (dilationGroup n θ ψ) = dilationGroup n (-θ) (physFourier (Rn n) ψ) := by
  have hsch : ∀ f : 𝓢(Rn n, ℂ),
      physFourier (Rn n) (dilationGroup n θ (f.toLp 2 volume)) =
        dilationGroup n (-θ) (physFourier (Rn n) (f.toLp 2 volume)) := by
    intro f
    let g : 𝓢(Rn n, ℂ) :=
      ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (LinearEquiv.smulOfNeZero ℝ (Rn n) (Real.exp θ)
            (Real.exp_pos θ).ne').toContinuousLinearEquiv f
    have hg_apply : ∀ x : Rn n, g x = dilationFun n θ f x := fun _ => rfl
    have hg_lp : g.toLp 2 volume = dilationGroup n θ (f.toLp 2 volume) := by
      refine L2_ext_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp g 2 volume,
        dilationEquiv_coeFn n θ (f.toLp 2 volume),
        (SchwartzMap.coeFn_toLp f 2 volume).comp_tendsto (qmp_exp_smul n θ).tendsto_ae]
        with x h1 h2 h3
      rw [dilationGroup_apply, h1, h2, hg_apply]
      dsimp only [dilationFun]
      have h3x : (f.toLp 2 volume : Rn n → ℂ) (Real.exp θ • x) = f (Real.exp θ • x) := h3
      rw [h3x]
    rw [← hg_lp]
    refine L2_ext_ae ?_
    filter_upwards [physFourier_schwartz_coeFn g,
      dilationEquiv_coeFn n (-θ) (physFourier (Rn n) (f.toLp 2 volume)),
      (physFourier_schwartz_coeFn f).comp_tendsto (qmp_exp_smul n (-θ)).tendsto_ae]
      with ξ h1 h2 h3
    rw [dilationGroup_apply, h1, h2]
    dsimp only [dilationFun]
    have h3x : (physFourier (Rn n) (f.toLp 2 volume) : Rn n → ℂ) (Real.exp (-θ) • ξ) =
        physFourierFun f (Real.exp (-θ) • ξ) := h3
    rw [h3x]
    unfold physFourierFun
    simp only [finrank_euclideanSpace_fin, hg_apply, dilationFun]
    rw [← mul_assoc, mul_comm (((Real.exp ((n : ℝ) * (-θ) / 2) : ℝ) : ℂ)), mul_assoc]
    congr 1
    rw [← integral_const_mul]
    have hcv := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure (Rn n)))
      (fun y : Rn n =>
        Complex.exp (-Complex.I * (⟪y, Real.exp (-θ) • ξ⟫_ℝ : ℂ)) * f y) (Real.exp θ)
    rw [finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos (Real.exp_pos θ) n))] at hcv
    rw [integral_const_mul]
    calc ∫ x : Rn n,
          Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
            (((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) * f (Real.exp θ • x))
        = ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) *
            ∫ x : Rn n, Complex.exp (-Complex.I * (⟪Real.exp θ • x, Real.exp (-θ) • ξ⟫_ℝ : ℂ)) *
              f (Real.exp θ • x) := by
          rw [← integral_const_mul]; congr 1; funext x
          have hinner : ⟪Real.exp θ • x, Real.exp (-θ) • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
            rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add]
            simp
          rw [hinner]; ring
      _ = ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) *
            ((((Real.exp θ) ^ n)⁻¹ : ℝ) : ℂ) *
            ∫ y : Rn n, Complex.exp (-Complex.I * (⟪y, Real.exp (-θ) • ξ⟫_ℝ : ℂ)) * f y := by
          rw [hcv, Complex.real_smul]; ring
      _ = ((Real.exp ((n : ℝ) * (-θ) / 2) : ℝ) : ℂ) *
            ∫ y : Rn n, Complex.exp (-Complex.I * (⟪y, Real.exp (-θ) • ξ⟫_ℝ : ℂ)) * f y := by
          rw [← Complex.ofReal_mul]; congr 2
          rw [show (Real.exp θ) ^ n = Real.exp ((n : ℝ) * θ) from (Real.exp_nat_mul θ n).symm,
            ← Real.exp_neg, ← Real.exp_add]
          congr 1; ring
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := Rn n) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  exact hdense.induction_on ψ
    (isClosed_eq ((physFourier (Rn n)).continuous.comp (dilationGroup n θ).continuous)
      ((dilationGroup n (-θ)).continuous.comp (physFourier (Rn n)).continuous))
    hsch

/-- **Exact kinetic scaling on `H²(ℝⁿ)`**: `D_θ` preserves `(freeLaplacian n).domain` and
satisfies `D_{-θ} (-Δ) D_θ = e^{2θ} (-Δ)`. -/
theorem dilation_freeLaplacian_scaling (n : ℕ) (θ : ℝ) (ψ : (freeLaplacian n).domain) :
    ∃ hmem : dilationGroup n θ ψ.1 ∈ (freeLaplacian n).domain,
      dilationGroup n (-θ) (freeLaplacian n ⟨dilationGroup n θ ψ.1, hmem⟩) =
        ((Real.exp (2 * θ) : ℝ) : ℂ) • freeLaplacian n ψ := by
  have hdom : dilationGroup n θ ψ.1 ∈ (freeLaplacian n).domain := by
    rw [mem_freeLaplacian_domain_iff, physFourier_dilationGroup]
    have hψ_mem := (mem_freeLaplacian_domain_iff n ψ.1).mp ψ.2
    have hψ_int : Integrable (fun ξ : Rn n => ‖ξ‖ ^ 4 * ‖physFourier (Rn n) ψ.1 ξ‖ ^ 2) volume :=
      (hψ_mem.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun ξ => by
        simp [norm_pow]; ring)
    have hcomp := hψ_int.comp_smul (Real.exp_pos (-θ)).ne'
    have hmeas : AEStronglyMeasurable
        (fun ξ : Rn n => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * dilationGroup n (-θ) (physFourier (Rn n) ψ.1) ξ)
        volume :=
      (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine (hcomp.const_mul (Real.exp ((4 - (n : ℝ)) * θ))).congr ?_
    filter_upwards [dilationEquiv_coeFn n (-θ) (physFourier (Rn n) ψ.1)] with ξ hξ
    change _ = ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) * dilationEquiv n (-θ) (physFourier (Rn n) ψ.1) ξ‖ ^ 2
    rw [hξ]; dsimp only [dilationFun]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpow : Real.exp ((4 - (n : ℝ)) * θ) * Real.exp (-θ) ^ 4 =
        Real.exp ((n : ℝ) * (-θ) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    calc Real.exp ((4 - (n : ℝ)) * θ) *
          ((Real.exp (-θ) * ‖ξ‖) ^ 4 * ‖physFourier (Rn n) ψ.1 (Real.exp (-θ) • ξ)‖ ^ 2)
        = (Real.exp ((4 - (n : ℝ)) * θ) * Real.exp (-θ) ^ 4) *
            ((‖ξ‖ ^ 2) ^ 2 * ‖physFourier (Rn n) ψ.1 (Real.exp (-θ) • ξ)‖ ^ 2) := by ring
      _ = (‖ξ‖ ^ 2 * (Real.exp ((n : ℝ) * (-θ) / 2) *
            ‖physFourier (Rn n) ψ.1 (Real.exp (-θ) • ξ)‖)) ^ 2 := by
          rw [hpow]; ring
  refine ⟨hdom, ?_⟩
  apply (physFourier (Rn n)).injective
  rw [physFourier_dilationGroup, neg_neg, map_smul]
  refine L2_ext_ae ?_
  have hfourier_eq : (physFourier (Rn n) (dilationGroup n θ ψ.1) : Rn n → ℂ) =ᵐ[volume]
      dilationFun n (-θ) (physFourier (Rn n) ψ.1) := by
    rw [physFourier_dilationGroup]; exact dilationEquiv_coeFn n (-θ) _
  filter_upwards [dilationEquiv_coeFn n θ _,
    (physFourier_freeLaplacian n ⟨dilationGroup n θ ψ.1, hdom⟩).comp_tendsto
      (qmp_exp_smul n θ).tendsto_ae,
    Lp.coeFn_smul ((Real.exp (2 * θ) : ℝ) : ℂ) (physFourier (Rn n) (freeLaplacian n ψ)),
    physFourier_freeLaplacian n ψ,
    hfourier_eq.comp_tendsto (qmp_exp_smul n θ).tendsto_ae] with ξ h1 hlap1 h2 hlap0 h3
  rw [dilationGroup_apply, h1, h2]
  dsimp only [dilationFun, Pi.smul_apply]
  have hlap1x : (physFourier (Rn n) (freeLaplacian n ⟨dilationGroup n θ ψ.1, hdom⟩) :
      Rn n → ℂ) (Real.exp θ • ξ) =
      ((‖Real.exp θ • ξ‖ ^ 2 : ℝ) : ℂ) *
        physFourier (Rn n) (dilationGroup n θ ψ.1) (Real.exp θ • ξ) := hlap1
  have h3x : (physFourier (Rn n) (dilationGroup n θ ψ.1) : Rn n → ℂ) (Real.exp θ • ξ) =
      dilationFun n (-θ) (physFourier (Rn n) ψ.1) (Real.exp θ • ξ) := h3
  change ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) *
      (physFourier (Rn n) (freeLaplacian n ⟨dilationGroup n θ ψ.1, hdom⟩) :
        Rn n → ℂ) (Real.exp θ • ξ) =
    ((Real.exp (2 * θ) : ℝ) : ℂ) *
      (physFourier (Rn n) (freeLaplacian n ψ) : Rn n → ℂ) ξ
  rw [hlap1x, h3x, hlap0]
  dsimp only [dilationFun]
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  have hexp : ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) *
      ((Real.exp ((n : ℝ) * (-θ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show (n : ℝ) * θ / 2 + (n : ℝ) * (-θ) / 2 = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have hsq : Real.exp θ ^ 2 = Real.exp (2 * θ) := by
    rw [← Real.exp_nat_mul]; push_cast; rfl
  rw [hsq]
  calc ((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) *
        ((((Real.exp (2 * θ) * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          (((Real.exp ((n : ℝ) * (-θ) / 2) : ℝ) : ℂ) * physFourier (Rn n) ψ.1 ξ))
      = (((Real.exp ((n : ℝ) * θ / 2) : ℝ) : ℂ) *
          ((Real.exp ((n : ℝ) * (-θ) / 2) : ℝ) : ℂ)) *
          (((Real.exp (2 * θ) : ℝ) : ℂ) *
            (((‖ξ‖ ^ 2 : ℝ) : ℂ) * physFourier (Rn n) ψ.1 ξ)) := by
        rw [Complex.ofReal_mul]; ring
    _ = ((Real.exp (2 * θ) : ℝ) : ℂ) *
          (((‖ξ‖ ^ 2 : ℝ) : ℂ) * physFourier (Rn n) ψ.1 ξ) := by
        rw [hexp, one_mul]

/-- `-Δ` has no `L²(ℝⁿ)` eigenvalues of any energy `E ∈ ℝ` when `n ≥ 1`. -/
theorem freeLaplacian_no_eigenvalues {n : ℕ} (hn : 0 < n) (ψ : (freeLaplacian n).domain) (E : ℝ)
    (heig : freeLaplacian n ψ = (E : ℂ) • ψ.1) : ψ.1 = 0 := by
  have : Nontrivial (Rn n) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩⟩
    intro h
    have := congrArg (fun v : Rn n => v ⟨0, hn⟩) h
    simp at this
  apply (physFourier (Rn n)).injective
  rw [map_zero]
  refine L2_ext_ae ?_
  have h1 := congrArg (physFourier (Rn n)) heig
  rw [map_smul] at h1
  have h2 : (fun ξ : Rn n => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * physFourier (Rn n) ψ.1 ξ) =ᵐ[volume]
      fun ξ : Rn n => (E : ℂ) * physFourier (Rn n) ψ.1 ξ := by
    filter_upwards [physFourier_freeLaplacian n ψ,
      Lp.coeFn_smul (E : ℂ) (physFourier (Rn n) ψ.1)] with ξ hlap hsm
    rw [← hlap, h1, hsm, Pi.smul_apply, smul_eq_mul]
  have hsphere : ∀ᵐ ξ : Rn n ∂volume, ‖ξ‖ ^ 2 ≠ E := by
    by_cases hE : E < 0
    · exact Eventually.of_forall fun ξ => by nlinarith [sq_nonneg ‖ξ‖]
    · push Not at hE
      rw [ae_iff]
      have hsub : {ξ : Rn n | ¬‖ξ‖ ^ 2 ≠ E} ⊆ Metric.sphere (0 : Rn n) (Real.sqrt E) := by
        intro ξ hξ
        simp only [mem_ofPred_eq, not_not] at hξ
        rw [Metric.mem_sphere, dist_zero_right]
        exact ((Real.sqrt_eq_iff_eq_sq hE (norm_nonneg _)).mpr hξ.symm).symm
      exact measure_mono_null hsub (MeasureTheory.Measure.addHaar_sphere volume 0 (Real.sqrt E))
  filter_upwards [h2, hsphere, (Lp.coeFn_zero ℂ 2 (volume : Measure (Rn n)))]
    with ξ hξ hne hz
  have hsub0 : (((‖ξ‖ ^ 2 - E : ℝ) : ℂ)) * physFourier (Rn n) ψ.1 ξ = 0 := by
    rw [Complex.ofReal_sub, sub_mul, hξ, sub_self]
  have hc_ne : ((‖ξ‖ ^ 2 - E : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hne
  change (physFourier (Rn n) ψ.1 : Rn n → ℂ) ξ = ((0 : L2 (Rn n)) : Rn n → ℂ) ξ
  rw [hz, Pi.zero_apply]
  exact (mul_eq_zero.mp hsub0).resolve_left hc_ne

end DilationGroup

/-! ### Concrete 3D hydrogen virial ratios -/

section HydrogenVirial

/-- **Exact 3D hydrogen virial ratios**: if `ψ ∈ H²(ℝ³)` is an eigenstate of
`hydrogenHamiltonian Z` with real energy `E` whose kinetic and Coulomb energies satisfy the
dilation virial relation `2 T + V = 0`, then `2 T = -V`, `T = -E`, `V = 2 E`, and `E ≤ 0`. -/
theorem hydrogen_virial_ratios {Z : ℝ} (ψ : (freeLaplacian 3).domain) (E : ℝ)
    (heig : hydrogenHamiltonian Z ψ = (E : ℂ) • ψ.1)
    (hvir : 2 * (⟪ψ.1, freeLaplacian 3 ψ⟫_ℂ).re +
      (⟪ψ.1, coulombOp Z ⟨ψ.1, freeLaplacian_le_coulomb_domain Z ψ.2⟩⟫_ℂ).re = 0) :
    let T := (⟪ψ.1, freeLaplacian 3 ψ⟫_ℂ).re
    let V := (⟪ψ.1, coulombOp Z ⟨ψ.1, freeLaplacian_le_coulomb_domain Z ψ.2⟩⟫_ℂ).re
    2 * T = -V ∧ T = -E * ‖ψ.1‖ ^ 2 ∧ V = 2 * E * ‖ψ.1‖ ^ 2 ∧ (ψ.1 ≠ 0 → E ≤ 0) := by
  intro T V
  have hsum : T + V = E * ‖ψ.1‖ ^ 2 := by
    have h := congrArg (fun x : L2 (Rn 3) => (⟪ψ.1, x⟫_ℂ).re) heig
    change (⟪ψ.1, freeLaplacian 3 ψ +
      coulombOp Z ⟨ψ.1, freeLaplacian_le_coulomb_domain Z ψ.2⟩⟫_ℂ).re =
      (⟪ψ.1, (E : ℂ) • ψ.1⟫_ℂ).re at h
    rw [inner_add_right, Complex.add_re, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
    have hre_r : ((E : ℂ) * ((‖ψ.1‖ : ℝ) : ℂ) ^ 2).re = E * ‖ψ.1‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact h.trans hre_r
  have hT_nn : 0 ≤ T := freeLaplacian_inner_re_nonneg 3 ψ
  refine ⟨by linarith, by linarith, by linarith, fun hne => ?_⟩
  have hpos : 0 < ‖ψ.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  nlinarith

end HydrogenVirial

end BotgeQuantum3Lean.Scattering
