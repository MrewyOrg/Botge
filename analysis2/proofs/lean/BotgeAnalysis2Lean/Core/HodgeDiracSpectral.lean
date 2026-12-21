/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.HodgeDirac
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Compact-resolvent spectral decomposition and functional calculus (Theorem 0.3b)

Under compactness of `GraphSpace (diracOp T) ↪ E`, the real resolvent
`R := resolventSq T 1 = (I + D²)⁻¹` is compact, symmetric, positive, and injective. Diagonalizing
`D = diracOp T` on each finite-dimensional eigenspace of `R` yields:

* a countable orthonormal `HilbertBasis ι ℝ E` of eigenvectors `e j ∈ dom(D)` with real eigenvalues
  `μ j` such that `{j | |μ j| ≤ M}` is finite for every `M : ℝ`;
* the explicit bounded functional calculus `funcCalc b μ f : E →L[ℝ] E` via `ℓ²(ι, ℝ)`
  multipliers, obeying operator-norm bound `‖funcCalc b μ f‖ ≤ B`, multiplicativity, and
  `funcCalc b μ (fun x => (1 + t² * x²)⁻¹) = resolventSq T t`;
* characterization of `dom(D) = dom(|D|)` via `∑' j, (μ j * ⟪e j, u⟫)² < ∞` and
  `‖D u‖² = ∑' j, (μ j * ⟪e j, u⟫)²`;
* the exact quadratic estimate
  `∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖t • D (resolventSq T t u)‖² / t) =
    ENNReal.ofReal ((1 / 2) * ‖u‖²)` for every `u ∈ (kerSub (diracOp T))ᗮ`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap ENNReal
open Filter Topology Submodule MeasureTheory

namespace BotgeAnalysis2Lean.Core

/-! ### Bounded diagonal multiplier functional calculus on `HilbertBasis` -/

section FunctionalCalculus

variable {ι E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Membership of `fun j => f (μ j) * b.repr u j` in `ℓ²(ι, ℝ)` for bounded `f`. -/
theorem memℓp_mul_bounded (b : HilbertBasis ι ℝ E) (μ : ι → ℝ) {f : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (u : E) :
    Memℓp (fun j => f (μ j) * b.repr u j) 2 := by
  have hsum : Summable (fun j => ‖b.repr u j‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (b.repr u).2
    simpa [Real.rpow_two] using h
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [h2, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) (hsum.mul_left (B ^ 2))
  rw [norm_mul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [hf (μ j), abs_nonneg (f (μ j)), hB]) (sq_nonneg _)

/-- Explicit bounded functional calculus `f(D) : E →L[ℝ] E` via a `HilbertBasis`. -/
def funcCalc (b : HilbertBasis ι ℝ E) (μ : ι → ℝ) (f : ℝ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u => b.repr.symm ⟨fun j => f (μ j) * b.repr u j,
        memℓp_mul_bounded b μ hB hf u⟩
      map_add' := fun u v => by
        rw [← map_add]
        congr 1; apply Subtype.ext; funext j
        simp only [lp.coeFn_add, Pi.add_apply, map_add, mul_add]
      map_smul' := fun r u => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1; apply Subtype.ext; funext j
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm] }
    B (fun u => by
      have hnorm_in : ‖b.repr u‖ ^ 2 = ∑' j, ‖b.repr u j‖ ^ 2 := by
        simpa [Real.rpow_two] using
          lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr u)
      let w : lp (fun _ : ι => ℝ) 2 := ⟨fun j => f (μ j) * b.repr u j,
        memℓp_mul_bounded b μ hB hf u⟩
      have hnorm_out : ‖w‖ ^ 2 = ∑' j, ‖w j‖ ^ 2 := by
        simpa [Real.rpow_two] using
          lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w
      have hs1 : Summable (fun j => ‖w j‖ ^ 2) := by
        have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp w.2
        simpa [Real.rpow_two] using h
      have hs2 : Summable (fun j => ‖b.repr u j‖ ^ 2) := by
        have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (b.repr u).2
        simpa [Real.rpow_two] using h
      have hle_sum : ∑' j, ‖w j‖ ^ 2 ≤ B ^ 2 * ∑' j, ‖b.repr u j‖ ^ 2 := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun j => ?_) hs1 (hs2.mul_left (B ^ 2))
        change ‖f (μ j) * b.repr u j‖ ^ 2 ≤ B ^ 2 * ‖b.repr u j‖ ^ 2
        rw [norm_mul, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [hf (μ j), abs_nonneg (f (μ j)), hB]) (sq_nonneg _)
      change ‖b.repr.symm w‖ ≤ B * ‖u‖
      rw [LinearIsometryEquiv.norm_map]
      have hru : ‖b.repr u‖ = ‖u‖ := b.repr.norm_map u
      rw [← hru]
      have hsq_le : ‖w‖ ^ 2 ≤ (B * ‖b.repr u‖) ^ 2 := by
        rw [hnorm_out, mul_pow, hnorm_in]
        exact hle_sum
      by_contra hgt; push Not at hgt
      have hlt : (B * ‖b.repr u‖) ^ 2 < ‖w‖ ^ 2 :=
        pow_lt_pow_left₀ hgt (mul_nonneg hB (norm_nonneg _)) (by norm_num : 2 ≠ 0)
      linarith)

/-- Action of `funcCalc` on basis coordinates. -/
@[simp]
theorem funcCalc_repr (b : HilbertBasis ι ℝ E) (μ : ι → ℝ) (f : ℝ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (u : E) (j : ι) :
    b.repr (funcCalc b μ f B hB hf u) j = f (μ j) * b.repr u j := by
  change b.repr (b.repr.symm ⟨fun i => f (μ i) * b.repr u i,
    memℓp_mul_bounded b μ hB hf u⟩) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- Operator-norm bound `‖funcCalc b μ f‖ ≤ B`. -/
theorem funcCalc_norm_le (b : HilbertBasis ι ℝ E) (μ : ι → ℝ) (f : ℝ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    ‖funcCalc b μ f B hB hf‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

/-- Multiplicativity of `funcCalc`: `(f * g)(D) = f(D) ∘ g(D)`. -/
theorem funcCalc_mul (b : HilbertBasis ι ℝ E) (μ : ι → ℝ) (f g : ℝ → ℝ) (Bf Bg : ℝ)
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg) :
    funcCalc b μ (fun x => f x * g x) (Bf * Bg) (mul_nonneg hBf hBg)
      (fun x => by
        rw [abs_mul]
        exact mul_le_mul (hf x) (hg x) (abs_nonneg _) hBf) =
    (funcCalc b μ f Bf hBf hf).comp (funcCalc b μ g Bg hBg hg) := by
  ext u
  apply b.repr.injective
  ext j
  simp [funcCalc_repr, mul_assoc]

/-- Action of `funcCalc` on a single basis vector `b j`. -/
theorem funcCalc_apply_basis (b : HilbertBasis ι ℝ E) (μ : ι → ℝ) (f : ℝ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (j : ι) :
    funcCalc b μ f B hB hf (b j) = f (μ j) • b j := by
  classical
  apply b.repr.injective
  ext i
  rw [funcCalc_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self]
  by_cases h : i = j
  · subst h; simp
  · simp [lp.single_apply, h]

end FunctionalCalculus

/-! ### Elementary 1D integral `∫_0^∞ t μ² / (1 + t² μ²)² dt = 1/2` -/

/-- Exact 1D scaling integral underlying the quadratic estimate:
`∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((t * μ) ^ 2 / (1 + (t * μ) ^ 2) ^ 2 / t) = 1 / 2`
for every `μ ≠ 0`. -/
theorem lintegral_quadratic_kernel {μ : ℝ} (hμ : μ ≠ 0) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((t * μ) ^ 2 / (1 + (t * μ) ^ 2) ^ 2 / t) =
    ENNReal.ofReal (1 / 2 : ℝ) := by
  have hhas : ∀ t : ℝ, HasDerivAt (fun x : ℝ => -(1 / (2 * (1 + (x * μ) ^ 2))))
      ((t * μ) ^ 2 / (1 + (t * μ) ^ 2) ^ 2 / t) t := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [one_div, mul_inv_rev, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, one_pow, div_one, div_zero]
      have h1 : HasDerivAt (fun x : ℝ => 1 + (x * μ) ^ 2) 0 0 := by
        have hp : HasDerivAt (fun x : ℝ => (x * μ) ^ 2) (2 * ((0 : ℝ) * μ) ^ 1 * μ) 0 := by
          have h := (hasDerivAt_pow 2 ((0 : ℝ) * μ)).comp (0 : ℝ)
            ((hasDerivAt_id (0 : ℝ)).mul_const μ)
          simpa [Function.comp_def, mul_assoc] using h
        convert hp.const_add 1 using 1; ring
      have h2 := (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).div (h1.const_mul 2) (by norm_num)
      convert h2 using 1
      · ext x; simp only [Pi.div_apply]; field_simp
      · norm_num
    · have hpos : 0 < 1 + (t * μ) ^ 2 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => 2 * (1 + (x * μ) ^ 2)) (4 * t * μ ^ 2) t := by
        have hp : HasDerivAt (fun x : ℝ => (x * μ) ^ 2) (2 * (t * μ) * μ) t := by
          have h := (hasDerivAt_pow 2 (t * μ)).comp t ((hasDerivAt_id t).mul_const μ)
          simpa [Function.comp_def, mul_assoc] using h
        convert (hp.const_add 1).const_mul 2 using 1; ring
      have h2 := (hasDerivAt_const t (-1 : ℝ)).div h1 (by positivity)
      convert h2 using 1
      · ext x; simp only [Pi.div_apply]; field_simp
      · field_simp; ring
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(1 / (2 * (1 + (x * μ) ^ 2))))
        ((t * μ) ^ 2 / (1 + (t * μ) ^ 2) ^ 2 / t) t := fun t _ => hhas t
  have htend : Tendsto (fun x : ℝ => -(1 / (2 * (1 + (x * μ) ^ 2)))) atTop (𝓝 0) := by
    have hμ2 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
    have hinf : Tendsto (fun x : ℝ => 2 * (1 + (x * μ) ^ 2)) atTop atTop := by
      have hx : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := by
        simpa [pow_two] using tendsto_id.atTop_mul_atTop₀ tendsto_id
      have hxm : Tendsto (fun x : ℝ => x ^ 2 * μ ^ 2) atTop atTop :=
        hx.atTop_mul_const hμ2
      have h1 : Tendsto (fun x : ℝ => 1 + (x * μ) ^ 2) atTop atTop := by
        refine (tendsto_atTop_add_const_left _ 1 hxm).congr fun x => by ring
      exact h1.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    simpa using (tendsto_inv_atTop_zero.comp hinf).neg
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ (t * μ) ^ 2 / (1 + (t * μ) ^ 2) ^ 2 / t := by
    intro t ht
    exact div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (le_of_lt ht)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  have heq : ∫ t in Set.Ioi (0 : ℝ), (t * μ) ^ 2 / (1 + (t * μ) ^ 2) ^ 2 / t = 1 / 2 := by
    rw [hint]; norm_num
  have hint_able : IntegrableOn (fun t : ℝ => (t * μ) ^ 2 / (1 + (t * μ) ^ 2) ^ 2 / t)
      (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint_able
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnonneg)), heq]

/-! ### Theorem 0.3b: Compact-resolvent eigenbasis and explicit functional calculus for `D` -/

section DiracSpectral

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Helper: every eigenvalue of `R := (I + D²)⁻¹` lies in `(0, 1]`. -/
theorem resolventSq_one_eigenvalue_bounds {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {r : ℝ} (hr : Module.End.HasEigenvalue
      (resolventSq T hT_dense hT_closed hT_nil 1).toLinearMap r) :
    0 < r ∧ r ≤ 1 := by
  let R := resolventSq T hT_dense hT_closed hT_nil 1
  obtain ⟨f, hf_mem, hf_ne⟩ := hr.exists_hasEigenvector
  have hRf : R f = r • f := Module.End.mem_eigenspace_iff.mp hf_mem
  have hpos : 0 < ⟪f, R f⟫ := by
    have hRf_def : R f = (resolventSqDom T hT_dense hT_closed hT_nil 1 one_ne_zero f).val := by
      simp [R, resolventSq]
    rw [hRf_def]
    let u := resolventSqDom T hT_dense hT_closed hT_nil 1 one_ne_zero f
    have hvar := resolventSqDom_inner hT_dense hT_closed hT_nil one_ne_zero f u
    simp only [one_pow, one_mul] at hvar
    change 0 < ⟪f, u.val⟫
    rw [← hvar, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hu_ne : u.val ≠ 0 := by
      intro h0
      have hRf0 : R f = 0 := by rw [hRf_def]; exact h0
      exact hf_ne (resolventSq_injective hT_dense hT_closed hT_nil 1 (hRf0.trans (map_zero R).symm))
    have : 0 < ‖u.val‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu_ne)
    linarith [sq_nonneg ‖u.apply‖]
  have hnorm_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf_ne)
  have hinner_eq : ⟪f, R f⟫ = r * ‖f‖ ^ 2 := by
    rw [hRf, inner_smul_right, real_inner_self_eq_norm_sq]
  have hle : ⟪f, R f⟫ ≤ ‖f‖ ^ 2 := by
    calc ⟪f, R f⟫
        ≤ ‖f‖ * ‖R f‖ := real_inner_le_norm f (R f)
      _ ≤ ‖f‖ * (1 * ‖f‖) := mul_le_mul_of_nonneg_left
            ((R.le_opNorm f).trans (mul_le_mul_of_nonneg_right
              (resolventSq_norm_le_one hT_dense hT_closed hT_nil 1) (norm_nonneg f)))
            (norm_nonneg f)
      _ = ‖f‖ ^ 2 := by ring
  constructor <;> nlinarith

/-- Helper: every eigenvector `f` of `R := (I + D²)⁻¹` with eigenvalue `r > 0` lies in `dom(D)`
and satisfies `D f ∈ eigenspace R r`. -/
theorem diracOp_maps_resolvent_eigenspace {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {r : ℝ} (hr : 0 < r) {f : E}
    (hf : resolventSq T hT_dense hT_closed hT_nil 1 f = r • f) :
    ∃ hfD : f ∈ (diracOp T).domain,
      resolventSq T hT_dense hT_closed hT_nil 1 (diracOp T ⟨f, hfD⟩) = r • diracOp T ⟨f, hfD⟩ := by
  let R := resolventSq T hT_dense hT_closed hT_nil 1
  obtain ⟨hΔ_dom, hsol⟩ := resolventSqDom_solves_laplacian hT_dense hT_closed hT_nil f
  have hRf_eq : (resolventSqDom T hT_dense hT_closed hT_nil 1 one_ne_zero f).val = r • f := by
    simpa [R, resolventSq, dite_eq_left one_ne_zero] using hf
  have hrf_dom : r • f ∈ (laplacianOp T).domain := hRf_eq ▸ hΔ_dom
  have hf_Δ : f ∈ (laplacianOp T).domain := by
    have := (laplacianOp T).domain.smul_mem r⁻¹ hrf_dom
    rwa [inv_smul_smul₀ hr.ne'] at this
  have hfD : f ∈ (diracOp T).domain := hf_Δ.1
  refine ⟨hfD, ?_⟩
  have hΔ_eq : r • (f + laplacianOp T ⟨f, hf_Δ⟩) = f := by
    have hsm : (⟨r • f, hrf_dom⟩ : (laplacianOp T).domain) = r • ⟨f, hf_Δ⟩ := rfl
    have hsub : (⟨(resolventSqDom T hT_dense hT_closed hT_nil 1 one_ne_zero f).val, hΔ_dom⟩ :
        (laplacianOp T).domain) = r • ⟨f, hf_Δ⟩ := Subtype.ext hRf_eq
    have hL : laplacianOp T ⟨(resolventSqDom T hT_dense hT_closed hT_nil 1 one_ne_zero f).val,
        hΔ_dom⟩ = r • laplacianOp T ⟨f, hf_Δ⟩ := by
      rw [hsub]; exact (laplacianOp T).toFun.map_smul r ⟨f, hf_Δ⟩
    rw [hL] at hsol
    rw [hRf_eq] at hsol
    rw [smul_add]; exact hsol
  have hDf_in_Δ : diracOp T ⟨f, hfD⟩ ∈ (diracOp T).domain := hf_Δ.2
  have hD2f_eq : diracOp T ⟨diracOp T ⟨f, hfD⟩, hDf_in_Δ⟩ = (r⁻¹ - 1) • f := by
    change laplacianOp T ⟨f, hf_Δ⟩ = (r⁻¹ - 1) • f
    have h1 : f + laplacianOp T ⟨f, hf_Δ⟩ = r⁻¹ • f := by
      have := congrArg (fun x : E => r⁻¹ • x) hΔ_eq
      rwa [inv_smul_smul₀ hr.ne'] at this
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq' h1
  have hD2f_dom : diracOp T ⟨diracOp T ⟨f, hfD⟩, hDf_in_Δ⟩ ∈ (diracOp T).domain := by
    rw [hD2f_eq]; exact (diracOp T).domain.smul_mem (r⁻¹ - 1) hfD
  have hDf_Δ : diracOp T ⟨f, hfD⟩ ∈ (laplacianOp T).domain := ⟨hDf_in_Δ, hD2f_dom⟩
  have hsolve_Df : r • diracOp T ⟨f, hfD⟩ +
      laplacianOp T ⟨r • diracOp T ⟨f, hfD⟩, (laplacianOp T).domain.smul_mem r hDf_Δ⟩ =
      diracOp T ⟨f, hfD⟩ := by
    have hL : laplacianOp T ⟨diracOp T ⟨f, hfD⟩, hDf_Δ⟩ = (r⁻¹ - 1) • diracOp T ⟨f, hfD⟩ := by
      change diracOp T ⟨diracOp T ⟨diracOp T ⟨f, hfD⟩, hDf_in_Δ⟩, hD2f_dom⟩ = _
      have heq : (⟨diracOp T ⟨diracOp T ⟨f, hfD⟩, hDf_in_Δ⟩, hD2f_dom⟩ : (diracOp T).domain) =
          (r⁻¹ - 1) • ⟨f, hfD⟩ := Subtype.ext hD2f_eq
      rw [heq]; exact (diracOp T).toFun.map_smul (r⁻¹ - 1) ⟨f, hfD⟩
    have hsm : (⟨r • diracOp T ⟨f, hfD⟩, (laplacianOp T).domain.smul_mem r hDf_Δ⟩ :
        (laplacianOp T).domain) = r • ⟨diracOp T ⟨f, hfD⟩, hDf_Δ⟩ := rfl
    rw [hsm]
    have hLs : laplacianOp T (r • ⟨diracOp T ⟨f, hfD⟩, hDf_Δ⟩) =
        r • laplacianOp T ⟨diracOp T ⟨f, hfD⟩, hDf_Δ⟩ :=
      (laplacianOp T).toFun.map_smul r ⟨diracOp T ⟨f, hfD⟩, hDf_Δ⟩
    rw [hLs, hL, ← smul_add]
    have h1 : (1 + (r⁻¹ - 1)) • diracOp T ⟨f, hfD⟩ = r⁻¹ • diracOp T ⟨f, hfD⟩ := by
      congr 1; ring
    have h2 : diracOp T ⟨f, hfD⟩ + (r⁻¹ - 1) • diracOp T ⟨f, hfD⟩ =
        (1 + (r⁻¹ - 1)) • diracOp T ⟨f, hfD⟩ := by rw [add_smul, one_smul]
    rw [h2, h1, smul_inv_smul₀ hr.ne']
  have hvar_eq : ∀ v : GraphSpace (diracOp T),
      ⟪r • diracOp T ⟨f, hfD⟩, v.val⟫ +
        1 ^ 2 * ⟪diracOp T ⟨r • diracOp T ⟨f, hfD⟩,
          (diracOp T).domain.smul_mem r hDf_in_Δ⟩, v.apply⟫ =
        ⟪diracOp T ⟨f, hfD⟩, v.val⟫ := by
    intro v
    have hsm_app : diracOp T ⟨r • diracOp T ⟨f, hfD⟩, (diracOp T).domain.smul_mem r hDf_in_Δ⟩ =
        r • diracOp T ⟨diracOp T ⟨f, hfD⟩, hDf_in_Δ⟩ :=
      LinearMap.map_smul (diracOp T).toFun r ⟨diracOp T ⟨f, hfD⟩, hDf_in_Δ⟩
    have hsm_dom : diracOp T ⟨r • diracOp T ⟨f, hfD⟩, (diracOp T).domain.smul_mem r hDf_in_Δ⟩ ∈
        (diracOp T).domain := by
      rw [hsm_app]; exact (diracOp T).domain.smul_mem r hD2f_dom
    have hfa := diracOp_isFormalAdjoint_self hT_dense
      ⟨v.1, v.2⟩
      ⟨diracOp T ⟨r • diracOp T ⟨f, hfD⟩, (diracOp T).domain.smul_mem r hDf_in_Δ⟩, hsm_dom⟩
    have hfa' : ⟪diracOp T ⟨r • diracOp T ⟨f, hfD⟩, (diracOp T).domain.smul_mem r hDf_in_Δ⟩,
        v.apply⟫ =
        ⟪diracOp T ⟨diracOp T ⟨r • diracOp T ⟨f, hfD⟩, (diracOp T).domain.smul_mem r hDf_in_Δ⟩,
          hsm_dom⟩, v.val⟫ :=
      calc ⟪diracOp T ⟨r • diracOp T ⟨f, hfD⟩, (diracOp T).domain.smul_mem r hDf_in_Δ⟩, v.apply⟫
          = ⟪v.apply,
              diracOp T ⟨r • diracOp T ⟨f, hfD⟩, (diracOp T).domain.smul_mem r hDf_in_Δ⟩⟫ :=
            real_inner_comm _ _
        _ = ⟪v.val,
              diracOp T ⟨diracOp T ⟨r • diracOp T ⟨f, hfD⟩, (diracOp T).domain.smul_mem r hDf_in_Δ⟩,
                hsm_dom⟩⟫ := hfa
        _ = ⟪diracOp T ⟨diracOp T ⟨r • diracOp T ⟨f, hfD⟩, (diracOp T).domain.smul_mem r hDf_in_Δ⟩,
              hsm_dom⟩, v.val⟫ := real_inner_comm _ _
    simp only [one_pow, one_mul]
    rw [hfa']
    change ⟪r • diracOp T ⟨f, hfD⟩, v.val⟫ +
      ⟪laplacianOp T ⟨r • diracOp T ⟨f, hfD⟩, (laplacianOp T).domain.smul_mem r hDf_Δ⟩, v.val⟫ = _
    rw [← inner_add_left, hsolve_Df]
  let u1 : GraphSpace (diracOp T) :=
    ⟨r • diracOp T ⟨f, hfD⟩, (diracOp T).domain.smul_mem r hDf_in_Δ⟩
  let u2 : GraphSpace (diracOp T) :=
    resolventSqDom T hT_dense hT_closed hT_nil 1 one_ne_zero (diracOp T ⟨f, hfD⟩)
  have hdiff : u1 = u2 := by
    have hz : ‖(u1 - u2).val‖ ^ 2 + ‖(u1 - u2).apply‖ ^ 2 = 0 := by
      have h1 : ⟪u1.val, (u1 - u2).val⟫ + ⟪u1.apply, (u1 - u2).apply⟫ =
          ⟪diracOp T ⟨f, hfD⟩, (u1 - u2).val⟫ := by
        have hv := hvar_eq (u1 - u2)
        simp only [one_pow, one_mul] at hv
        exact hv
      have h2 : ⟪u2.val, (u1 - u2).val⟫ + ⟪u2.apply, (u1 - u2).apply⟫ =
          ⟪diracOp T ⟨f, hfD⟩, (u1 - u2).val⟫ := by
        simpa only [one_pow, one_mul] using
          resolventSqDom_inner hT_dense hT_closed hT_nil one_ne_zero
            (diracOp T ⟨f, hfD⟩) (u1 - u2)
      have hsub : ⟪(u1 - u2).val, (u1 - u2).val⟫ + ⟪(u1 - u2).apply, (u1 - u2).apply⟫ = 0 := by
        have ha : ⟪(u1 - u2).val, (u1 - u2).val⟫ =
            ⟪u1.val, (u1 - u2).val⟫ - ⟪u2.val, (u1 - u2).val⟫ := by
          rw [GraphSpace.val_sub, inner_sub_left]
        have hb : ⟪(u1 - u2).apply, (u1 - u2).apply⟫ =
            ⟪u1.apply, (u1 - u2).apply⟫ - ⟪u2.apply, (u1 - u2).apply⟫ := by
          rw [GraphSpace.apply_sub, inner_sub_left]
        linarith
      rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsub
    have hv0 : ‖(u1 - u2).val‖ = 0 :=
      eq_zero_of_pow_eq_zero (n := 2)
        (by linarith only [hz, sq_nonneg ‖(u1 - u2).val‖, sq_nonneg ‖(u1 - u2).apply‖])
    exact GraphSpace.ext (sub_eq_zero.mp (norm_eq_zero.mp (by rwa [GraphSpace.val_sub] at hv0)))
  have := congrArg GraphSpace.val hdiff
  simpa [R, resolventSq, u1, u2] using this.symm

/-- For compact `R := (I + D²)⁻¹`, only finitely many eigenvalues lie in `[δ, ∞)`
for any `δ > 0`. -/
theorem finite_eigenvalues_ge {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (hcomp : IsCompactOperator (GraphSpace.incl (diracOp T))) {δ : ℝ} (hδ : 0 < δ) :
    Set.Finite {r : ℝ |
      Module.End.HasEigenvalue (resolventSq T hT_dense hT_closed hT_nil 1).toLinearMap r ∧
      δ ≤ r} := by
  let R := resolventSq T hT_dense hT_closed hT_nil 1
  have hR_comp : IsCompactOperator R := by
    have hR_eq : (R : E → E) = (GraphSpace.incl (diracOp T)) ∘
        (resolventSqDom T hT_dense hT_closed hT_nil 1 one_ne_zero) := by
      ext x; simp [R, resolventSq]
    rw [hR_eq]
    exact hcomp.comp_clm _
  have hR_symm := resolventSq_isSymmetric hT_dense hT_closed hT_nil 1
  by_contra hinf
  have hinf' : Set.Infinite {r : ℝ | Module.End.HasEigenvalue R.toLinearMap r ∧ δ ≤ r} := hinf
  let seq := hinf'.natEmbedding
  have hvec : ∀ m : ℕ, ∃ v : E, R v = (seq m).1 • v ∧ ‖v‖ = 1 := fun m => by
    obtain ⟨w, hw, hne⟩ := (seq m).2.1.exists_hasEigenvector
    have hw' : R w = (seq m).1 • w := Module.End.mem_eigenspace_iff.mp hw
    refine ⟨(‖w‖⁻¹ : ℝ) • w, ?_, ?_⟩
    · rw [map_smul, hw', smul_comm]
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  choose v hv_eig hv_norm using hvec
  have hbdd : Bornology.IsBounded (Set.range v) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨1, by rintro _ ⟨m, rfl⟩; simp [hv_norm m]⟩
  have hK : IsCompact (closure (R '' Set.range v)) :=
    hR_comp.isCompact_closure_image_of_bounded hbdd
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq fun m =>
    subset_closure ⟨v m, ⟨m, rfl⟩, rfl⟩
  have hcauchy : CauchySeq (fun m => R (v (φ m))) := hφ_tend.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy δ hδ
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm, hv_eig (φ N), hv_eig (φ (N + 1))] at hlt
  have hne_eig : (seq (φ N)).1 ≠ (seq (φ (N + 1))).1 := by
    intro heq
    have : φ N = φ (N + 1) := seq.injective (Subtype.ext heq)
    have : N = N + 1 := hφ_mono.injective this
    omega
  have horth : ⟪v (φ N), v (φ (N + 1))⟫ = 0 := by
    have h1 : ⟪R (v (φ N)), v (φ (N + 1))⟫ = ⟪v (φ N), R (v (φ (N + 1)))⟫ :=
      hR_symm (v (φ N)) (v (φ (N + 1)))
    rw [hv_eig (φ N), hv_eig (φ (N + 1)), inner_smul_left, inner_smul_right, conj_trivial] at h1
    have hsub : ((seq (φ N)).1 - (seq (φ (N + 1))).1) * ⟪v (φ N), v (φ (N + 1))⟫ = 0 := by
      linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne_eig)
  have hsq : ‖(seq (φ N)).1 • v (φ N) - (seq (φ (N + 1))).1 • v (φ (N + 1))‖ ^ 2 =
      (seq (φ N)).1 ^ 2 + (seq (φ (N + 1))).1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv_norm, hv_norm, horth,
      show ⟪v (φ (N + 1)), v (φ N)⟫ = 0 from by rw [real_inner_comm]; exact horth,
      conj_trivial, conj_trivial]
    ring
  have hge1 : δ ≤ (seq (φ N)).1 := (seq (φ N)).2.2
  have hge2 : δ ≤ (seq (φ (N + 1))).1 := (seq (φ (N + 1))).2.2
  nlinarith [norm_nonneg ((seq (φ N)).1 • v (φ N) - (seq (φ (N + 1))).1 • v (φ (N + 1)))]

/-- Total derivative-resolvent operator `t D (I + t² D²)⁻¹ : E →L[ℝ] E` (set to `0` at `t = 0`). -/
def diracResDeriv (T : E →ₗ.[ℝ] E) (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (t : ℝ) : E →L[ℝ] E :=
  if ht : t ≠ 0 then
    letI : CompleteSpace (GraphSpace (diracOp T)) :=
      GraphSpace.completeSpace_of_isClosed (diracOp_isClosed hT_dense hT_closed hT_nil)
    t • ((GraphSpace.opCLM (diracOp T)).comp
      (resolventSqDom T hT_dense hT_closed hT_nil t ht))
  else
    0

/-- For any eigenvector `e ∈ dom(D)` with `D e = μ • e`, `resolventSq T t e = (1 + t² μ²)⁻¹ • e`
and `diracResDeriv T t e = (t * μ / (1 + t² μ²)) • e`. -/
theorem resolventSq_apply_eigenvector {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {e : E} (he : e ∈ (diracOp T).domain) {μ : ℝ} (hDe : diracOp T ⟨e, he⟩ = μ • e) (t : ℝ) :
    resolventSq T hT_dense hT_closed hT_nil t e = (1 + t ^ 2 * μ ^ 2)⁻¹ • e ∧
    diracResDeriv T hT_dense hT_closed hT_nil t e = (t * μ / (1 + t ^ 2 * μ ^ 2)) • e := by
  by_cases ht : t ≠ 0
  · let c : ℝ := (1 + t ^ 2 * μ ^ 2)⁻¹
    have hpos : 0 < 1 + t ^ 2 * μ ^ 2 := by positivity
    let u1 : GraphSpace (diracOp T) := c • ⟨e, he⟩
    let u2 : GraphSpace (diracOp T) := resolventSqDom T hT_dense hT_closed hT_nil t ht e
    have hu1_app : u1.apply = (c * μ) • e := by
      change (c • (⟨e, he⟩ : GraphSpace (diracOp T))).apply = _
      rw [GraphSpace.apply_smul]
      change c • diracOp T ⟨e, he⟩ = _
      rw [hDe, smul_smul]
    have hvar1 : ∀ v : GraphSpace (diracOp T),
        ⟪u1.val, v.val⟫ + t ^ 2 * ⟪u1.apply, v.apply⟫ = ⟪e, v.val⟫ := fun v => by
      have hfa : ⟪e, v.apply⟫ = μ * ⟪e, v.val⟫ := by
        have h := diracOp_isFormalAdjoint_self hT_dense ⟨e, he⟩ v.toDom
        change ⟪diracOp T ⟨e, he⟩, v.val⟫ = ⟪e, v.apply⟫ at h
        rw [hDe, inner_smul_left, conj_trivial] at h
        exact h.symm
      change ⟪(c • (⟨e, he⟩ : GraphSpace (diracOp T))).val, v.val⟫ + _ = _
      rw [GraphSpace.val_smul, hu1_app, inner_smul_left, inner_smul_left,
        conj_trivial, conj_trivial, hfa]
      have h1 : c * (1 + t ^ 2 * μ ^ 2) = 1 := inv_mul_cancel₀ hpos.ne'
      linear_combination h1 * ⟪e, v.val⟫
    have hdiff : u1 = u2 := by
      have h1 := hvar1 (u1 - u2)
      have h2 : ⟪u2.val, (u1 - u2).val⟫ + t ^ 2 * ⟪u2.apply, (u1 - u2).apply⟫ =
          ⟪e, (u1 - u2).val⟫ :=
        resolventSqDom_inner hT_dense hT_closed hT_nil ht e (u1 - u2)
      have hz : ‖(u1 - u2).val‖ ^ 2 + t ^ 2 * ‖(u1 - u2).apply‖ ^ 2 = 0 := by
        have ha : ⟪(u1 - u2).val, (u1 - u2).val⟫ =
            ⟪u1.val, (u1 - u2).val⟫ - ⟪u2.val, (u1 - u2).val⟫ := by
          rw [GraphSpace.val_sub, inner_sub_left]
        have hb : ⟪(u1 - u2).apply, (u1 - u2).apply⟫ =
            ⟪u1.apply, (u1 - u2).apply⟫ - ⟪u2.apply, (u1 - u2).apply⟫ := by
          rw [GraphSpace.apply_sub, inner_sub_left]
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ha, hb]
        linarith only [h1, h2]
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have hval0 : (u1 - u2).val = 0 := norm_eq_zero.mp (by
        nlinarith [norm_nonneg (u1 - u2).val, norm_nonneg (u1 - u2).apply])
      exact GraphSpace.ext (sub_eq_zero.mp hval0)
    constructor
    · rw [resolventSq, dite_eq_left ht]
      change u2.val = c • e
      rw [← hdiff, GraphSpace.val_smul]
    · rw [diracResDeriv, dite_eq_left ht]
      change t • u2.apply = _
      rw [← hdiff, hu1_app, smul_smul]
      congr 1; ring
  · push Not at ht
    subst ht
    simp [resolventSq, diracResDeriv]

/-- **Theorem 0.3b** (Compact-resolvent eigenbasis, explicit functional calculus,
and exact quadratic estimate):
when `GraphSpace (diracOp T) ↪ E` is compact, `D = diracOp T` admits a countable orthonormal
`HilbertBasis` of eigenvectors with real eigenvalues having finite multiplicity below every bound,
yielding an explicit bounded functional calculus reproducing `resolventSq T t` and
`diracResDeriv T t`, identifying `dom(|D|) = dom(D)`, and establishing the exact quadratic estimate
`∫₀^∞ ‖t D (I + t² D²)⁻¹ u‖² dt/t = (1/2) ‖u‖²` on `(ker D)ᗮ`. -/
theorem thm_hodge_dirac_spectral_functional_calculus
    {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (hcomp : IsCompactOperator (GraphSpace.incl (diracOp T))) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℝ E) (μ : ι → ℝ),
      (∀ j, ∃ hj : b j ∈ (diracOp T).domain, diracOp T ⟨b j, hj⟩ = μ j • b j) ∧
      (∀ M : ℝ, Set.Finite {j : ι | |μ j| ≤ M}) ∧
      (∀ (t : ℝ), funcCalc b μ (fun x => (1 + t ^ 2 * x ^ 2)⁻¹) 1 zero_le_one
        (fun x => by
          rw [abs_of_pos (by positivity : (0 : ℝ) < (1 + t ^ 2 * x ^ 2)⁻¹)]
          exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg (sq_nonneg t) (sq_nonneg x)])) =
        resolventSq T hT_dense hT_closed hT_nil t) ∧
      (∀ (t : ℝ), funcCalc b μ (fun x => (t * x) / (1 + t ^ 2 * x ^ 2)) (1 / 2)
        (by norm_num)
        (fun x => by
          have hpos : 0 < 1 + t ^ 2 * x ^ 2 := by positivity
          rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
          nlinarith [sq_nonneg (|t * x| - 1), sq_abs (t * x)]) =
        diracResDeriv T hT_dense hT_closed hT_nil t) ∧
      (∀ u : E, u ∈ (diracOp T).domain ↔ Summable (fun j => (μ j * b.repr u j) ^ 2)) ∧
      (∀ (u : (diracOp T).domain),
        ‖diracOp T u‖ ^ 2 = ∑' j, (μ j * b.repr u.1 j) ^ 2) ∧
      (∀ u : E, u ∈ (kerSub (diracOp T))ᗮ →
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 / t) =
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖u‖ ^ 2)) := by
  let R := resolventSq T hT_dense hT_closed hT_nil 1
  have hR_comp : IsCompactOperator R := by
    have hR_eq : (R : E → E) = (GraphSpace.incl (diracOp T)) ∘
        (resolventSqDom T hT_dense hT_closed hT_nil 1 one_ne_zero) := by
      ext x; simp [R, resolventSq]
    rw [hR_eq]
    exact hcomp.comp_clm _
  have hR_symm : R.IsSymmetric := resolventSq_isSymmetric hT_dense hT_closed hT_nil 1
  have hR_inj : Function.Injective R := resolventSq_injective hT_dense hT_closed hT_nil 1
  let Eig := {r : ℝ // Module.End.HasEigenvalue R.toLinearMap r}
  have hEig_pos : ∀ r : Eig, 0 < r.1 ∧ r.1 ≤ 1 := fun r =>
    resolventSq_one_eigenvalue_bounds hT_dense hT_closed hT_nil r.2
  have hEig_count : Countable Eig := by
    have hsub : {r : ℝ | Module.End.HasEigenvalue R.toLinearMap r} ⊆
        ⋃ m : ℕ, {r : ℝ | Module.End.HasEigenvalue R.toLinearMap r ∧ ((m : ℝ) + 1)⁻¹ ≤ r} := by
      intro r hr
      have hrpos : 0 < r := (resolventSq_one_eigenvalue_bounds hT_dense hT_closed hT_nil hr).1
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hrpos
      refine Set.mem_iUnion.mpr ⟨m, hr, ?_⟩
      simpa [one_div] using hm.le
    have hset_count : Set.Countable {r : ℝ | Module.End.HasEigenvalue R.toLinearMap r} :=
      (Set.countable_iUnion fun m : ℕ =>
        (finite_eigenvalues_ge hT_dense hT_closed hT_nil hcomp
          (inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))).countable).mono hsub
    exact hset_count.to_subtype
  have hfin_eig : ∀ r : Eig, FiniteDimensional ℝ (Module.End.eigenspace R.toLinearMap r.1) :=
    fun r => ContinuousLinearMap.finite_dimensional_eigenspace hR_comp r.1 (hEig_pos r).1.ne'
  let D_eig : ∀ r : Eig, Module.End.eigenspace R.toLinearMap r.1 →ₗ[ℝ]
      Module.End.eigenspace R.toLinearMap r.1 := fun r =>
    { toFun := fun v =>
        let h := diracOp_maps_resolvent_eigenspace hT_dense hT_closed hT_nil (hEig_pos r).1
          (Module.End.mem_eigenspace_iff.mp v.2)
        ⟨diracOp T ⟨v.1, h.1⟩, Module.End.mem_eigenspace_iff.mpr h.2⟩
      map_add' := fun u v => by
        apply Subtype.ext
        have hu := (diracOp_maps_resolvent_eigenspace hT_dense hT_closed hT_nil (hEig_pos r).1
          (Module.End.mem_eigenspace_iff.mp u.2)).1
        have hv := (diracOp_maps_resolvent_eigenspace hT_dense hT_closed hT_nil (hEig_pos r).1
          (Module.End.mem_eigenspace_iff.mp v.2)).1
        exact LinearMap.map_add (diracOp T).toFun ⟨u.1, hu⟩ ⟨v.1, hv⟩
      map_smul' := fun c u => by
        apply Subtype.ext
        have hu := (diracOp_maps_resolvent_eigenspace hT_dense hT_closed hT_nil (hEig_pos r).1
          (Module.End.mem_eigenspace_iff.mp u.2)).1
        exact LinearMap.map_smul (diracOp T).toFun c ⟨u.1, hu⟩ }
  have hD_eig_symm : ∀ r : Eig, (D_eig r).IsSymmetric := fun r u v => by
    have hu := (diracOp_maps_resolvent_eigenspace hT_dense hT_closed hT_nil (hEig_pos r).1
      (Module.End.mem_eigenspace_iff.mp u.2)).1
    have hv := (diracOp_maps_resolvent_eigenspace hT_dense hT_closed hT_nil (hEig_pos r).1
      (Module.End.mem_eigenspace_iff.mp v.2)).1
    exact diracOp_isFormalAdjoint_self hT_dense ⟨u.1, hu⟩ ⟨v.1, hv⟩
  let e_eig : ∀ r : Eig, OrthonormalBasis
      (Fin (Module.finrank ℝ (Module.End.eigenspace R.toLinearMap r.1))) ℝ
      (Module.End.eigenspace R.toLinearMap r.1) := fun r =>
    haveI : FiniteDimensional ℝ (Module.End.eigenspace R.toLinearMap r.1) := hfin_eig r
    (hD_eig_symm r).eigenvectorBasis rfl
  let μ_eig : ∀ r : Eig,
      Fin (Module.finrank ℝ (Module.End.eigenspace R.toLinearMap r.1)) → ℝ := fun r =>
    haveI : FiniteDimensional ℝ (Module.End.eigenspace R.toLinearMap r.1) := hfin_eig r
    (hD_eig_symm r).eigenvalues rfl
  let ι : Type := Σ r : Eig, Fin (Module.finrank ℝ (Module.End.eigenspace R.toLinearMap r.1))
  have : Countable Eig := hEig_count
  have hι_count : Countable ι := inferInstance
  let v : ι → E := fun j => (e_eig j.1 j.2).1
  let μ : ι → ℝ := fun j => μ_eig j.1 j.2
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j1 j2
    rcases j1 with ⟨r1, i1⟩
    rcases j2 with ⟨r2, i2⟩
    by_cases hr : r1 = r2
    · subst hr
      have h := (orthonormal_iff_ite.mp (e_eig r1).orthonormal) i1 i2
      change ⟪(e_eig r1 i1).1, (e_eig r1 i2).1⟫ = if (⟨r1, i1⟩ : ι) = ⟨r1, i2⟩ then 1 else 0
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact h
    · have hne : r1.1 ≠ r2.1 := fun heq => hr (Subtype.ext heq)
      have h1 : R (e_eig r1 i1).1 = r1.1 • (e_eig r1 i1).1 :=
        Module.End.mem_eigenspace_iff.mp (e_eig r1 i1).2
      have h2 : R (e_eig r2 i2).1 = r2.1 • (e_eig r2 i2).1 :=
        Module.End.mem_eigenspace_iff.mp (e_eig r2 i2).2
      have hs : ⟪R (e_eig r1 i1).1, (e_eig r2 i2).1⟫ =
          ⟪(e_eig r1 i1).1, R (e_eig r2 i2).1⟫ :=
        hR_symm (e_eig r1 i1).1 (e_eig r2 i2).1
      rw [h1, h2, inner_smul_left, inner_smul_right, conj_trivial] at hs
      have hzero : ⟪(e_eig r1 i1).1, (e_eig r2 i2).1⟫ = 0 := by
        have hsub : (r1.1 - r2.1) * ⟪(e_eig r1 i1).1, (e_eig r2 i2).1⟫ = 0 := by linarith
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
      have hij : (⟨r1, i1⟩ : ι) ≠ ⟨r2, i2⟩ := fun h => hr (congrArg Sigma.fst h)
      simpa [v, hij] using hzero
  have hv_span : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    have hsup : ⨆ r : ℝ, Module.End.eigenspace R.toLinearMap r ≤
        Submodule.span ℝ (Set.range v) := by
      refine iSup_le fun r x hx => ?_
      by_cases hx0 : x = 0
      · subst hx0; exact Submodule.zero_mem _
      · have hev : Module.End.HasEigenvalue R.toLinearMap r :=
          Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩
        let re : Eig := ⟨r, hev⟩
        have : FiniteDimensional ℝ (Module.End.eigenspace R.toLinearMap re.1) := hfin_eig re
        have hrepr := (e_eig re).sum_repr ⟨x, hx⟩
        have hval := congrArg Subtype.val hrepr
        simp only [Submodule.coe_sum] at hval
        rw [← hval]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨⟨re, i⟩, rfl⟩))
    have hbot := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hR_comp hR_symm
    exact le_antisymm ((Submodule.orthogonal_le hsup).trans hbot.le) bot_le
  let b : HilbertBasis ι ℝ E := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_span
  have hb_coe : ∀ j : ι, b j = v j := fun j =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_span) j
  have hb_eig : ∀ j : ι, ∃ hj : b j ∈ (diracOp T).domain, diracOp T ⟨b j, hj⟩ = μ j • b j := by
    intro j
    rw [hb_coe j]
    have hj := (diracOp_maps_resolvent_eigenspace hT_dense hT_closed hT_nil (hEig_pos j.1).1
      (Module.End.mem_eigenspace_iff.mp (e_eig j.1 j.2).2)).1
    refine ⟨hj, ?_⟩
    have : FiniteDimensional ℝ (Module.End.eigenspace R.toLinearMap j.1.1) := hfin_eig j.1
    have happ := (hD_eig_symm j.1).apply_eigenvectorBasis rfl j.2
    exact congrArg Subtype.val happ
  have hfin_bound : ∀ M : ℝ, Set.Finite {j : ι | |μ j| ≤ M} := by
    intro M
    let δ : ℝ := (1 + M ^ 2)⁻¹
    have hδ : 0 < δ := by positivity
    have hR_fin : Set.Finite {r : ℝ | Module.End.HasEigenvalue R.toLinearMap r ∧ δ ≤ r} :=
      finite_eigenvalues_ge hT_dense hT_closed hT_nil hcomp hδ
    have hsub_r : ∀ j : ι, |μ j| ≤ M → δ ≤ j.1.1 := fun j hM => by
      rcases hb_eig j with ⟨hj, hDj⟩
      have hres : R (b j) = (1 + 1 ^ 2 * (μ j) ^ 2)⁻¹ • b j :=
        (resolventSq_apply_eigenvector hT_dense hT_closed hT_nil hj hDj 1).1
      have hRv : R (b j) = j.1.1 • b j := by
        rw [hb_coe j]; exact Module.End.mem_eigenspace_iff.mp (e_eig j.1 j.2).2
      have hreq : j.1.1 = (1 + (μ j) ^ 2)⁻¹ := by
        have h1 : j.1.1 • b j = (1 + (μ j) ^ 2)⁻¹ • b j := by
          rw [hRv, one_pow, one_mul] at hres
          exact hres
        have hne : b j ≠ 0 := by
          intro h0; have := b.orthonormal.1 j; rw [h0, norm_zero] at this; norm_num at this
        exact smul_left_injective ℝ hne h1
      rw [hreq]
      have hsq : (μ j) ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs (μ j), abs_nonneg (μ j)]
      exact inv_anti₀ (by positivity : (0 : ℝ) < 1 + (μ j) ^ 2) (by linarith)
    let S_eig : Set Eig := {r : Eig | δ ≤ r.1}
    have hS_fin : S_eig.Finite := by
      refine hR_fin.preimage (Subtype.val_injective.injOn) |>.subset ?_
      intro r hr; exact ⟨r.2, hr⟩
    have hU_fin : (⋃ r ∈ S_eig, (Set.univ.image fun i => (⟨r, i⟩ : ι))).Finite :=
      hS_fin.biUnion fun r _ => Set.toFinite _
    refine hU_fin.subset fun j hj => ?_
    exact Set.mem_iUnion₂.mpr ⟨j.1, hsub_r j hj, j.2, Set.mem_univ _, rfl⟩
  have hclm_eq : ∀ (A B : E →L[ℝ] E), (∀ j, A (b j) = B (b j)) → A = B := fun A B hAB => by
    ext u
    have hsum := b.hasSum_repr u
    have hA : HasSum (fun j => b.repr u j • A (b j)) (A u) := by
      simpa [Function.comp_def, map_smul] using hsum.map A.toLinearMap A.continuous
    have hB : HasSum (fun j => b.repr u j • B (b j)) (B u) := by
      simpa [Function.comp_def, map_smul] using hsum.map B.toLinearMap B.continuous
    exact hA.unique (by simpa [hAB] using hB)
  have hfc_res : ∀ (t : ℝ), funcCalc b μ (fun x => (1 + t ^ 2 * x ^ 2)⁻¹) 1 zero_le_one
      (fun x => by
        rw [abs_of_pos (by positivity : (0 : ℝ) < (1 + t ^ 2 * x ^ 2)⁻¹)]
        exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg (sq_nonneg t) (sq_nonneg x)])) =
      resolventSq T hT_dense hT_closed hT_nil t := fun t =>
    hclm_eq _ _ fun j => by
      rcases hb_eig j with ⟨hj, hDj⟩
      rw [funcCalc_apply_basis,
        (resolventSq_apply_eigenvector hT_dense hT_closed hT_nil hj hDj t).1]
  have hfc_deriv : ∀ (t : ℝ), funcCalc b μ (fun x => (t * x) / (1 + t ^ 2 * x ^ 2)) (1 / 2)
      (by norm_num)
      (fun x => by
        have hpos : 0 < 1 + t ^ 2 * x ^ 2 := by positivity
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        nlinarith [sq_nonneg (|t * x| - 1), sq_abs (t * x)]) =
      diracResDeriv T hT_dense hT_closed hT_nil t := fun t =>
    hclm_eq _ _ fun j => by
      rcases hb_eig j with ⟨hj, hDj⟩
      rw [funcCalc_apply_basis,
        (resolventSq_apply_eigenvector hT_dense hT_closed hT_nil hj hDj t).2]
  have hrepr_D : ∀ (u : (diracOp T).domain) (j : ι),
      b.repr (diracOp T u) j = μ j * b.repr u.1 j := fun u j => by
    rcases hb_eig j with ⟨hj, hDj⟩
    rw [b.repr_apply_apply, b.repr_apply_apply]
    have hfa := diracOp_isFormalAdjoint_self hT_dense ⟨b j, hj⟩ u
    rw [← hfa, hDj, inner_smul_left, conj_trivial]
  have hdom_iff : ∀ u : E, u ∈ (diracOp T).domain ↔ Summable (fun j => (μ j * b.repr u j) ^ 2) := by
    intro u
    constructor
    · intro hu
      have hs : Summable (fun j => ‖b.repr (diracOp T ⟨u, hu⟩) j‖ ^ 2) := by
        have h := (lp.memℓp (b.repr (diracOp T ⟨u, hu⟩))).summable
          (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        simpa [Real.rpow_two] using h
      refine hs.congr fun j => ?_
      rw [hrepr_D ⟨u, hu⟩ j, Real.norm_eq_abs, sq_abs]
    · intro hsum
      have hmem : Memℓp (fun j => μ j * b.repr u j) 2 := by
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        simp_rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        exact hsum
      let w : E := b.repr.symm ⟨fun j => μ j * b.repr u j, hmem⟩
      have hfa : ∀ x : (diracOp T).domain, ⟪w, x.1⟫ = ⟪u, diracOp T x⟫ := fun x => by
        rw [← b.repr.inner_map_map w x.1, ← b.repr.inner_map_map u (diracOp T x)]
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
        congr 1; ext j
        have hwj : b.repr w j = μ j * b.repr u j := by
          change b.repr (b.repr.symm ⟨fun i => μ i * b.repr u i, hmem⟩) j = _
          rw [LinearIsometryEquiv.apply_symm_apply]
        rw [hwj, hrepr_D x j]
        change b.repr x.1 j * (μ j * b.repr u j) = (μ j * b.repr x.1 j) * b.repr u j
        ring
      have hmem_adj : u ∈ (diracOp T)†.domain :=
        LinearPMap.mem_adjoint_domain_of_exists u ⟨w, hfa⟩
      have hdom_eq := congrArg LinearPMap.domain
        (LinearPMap.isSelfAdjoint_def.mp (diracOp_isSelfAdjoint hT_dense hT_closed hT_nil))
      exact hdom_eq ▸ hmem_adj
  have hnorm_D : ∀ u : (diracOp T).domain, ‖diracOp T u‖ ^ 2 = ∑' j, (μ j * b.repr u.1 j) ^ 2 := by
    intro u
    rw [← b.repr.norm_map (diracOp T u)]
    have hparseval : ‖b.repr (diracOp T u)‖ ^ 2 = ∑' j, ‖b.repr (diracOp T u) j‖ ^ 2 := by
      simpa [Real.rpow_two] using
        lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr (diracOp T u))
    rw [hparseval]
    congr 1; ext j
    rw [hrepr_D u j, Real.norm_eq_abs, sq_abs]
  have hquad : ∀ u : E, u ∈ (kerSub (diracOp T))ᗮ →
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 / t) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ‖u‖ ^ 2) := by
    intro u hu
    have hzero_coord : ∀ j : ι, μ j = 0 → b.repr u j = 0 := fun j hμ0 => by
      rcases hb_eig j with ⟨hj, hDj⟩
      have hker : b j ∈ kerSub (diracOp T) :=
        mem_kerSub_iff.mpr ⟨hj, by rw [hDj, hμ0, zero_smul]⟩
      rw [b.repr_apply_apply]
      exact hu (b j) hker
    have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 / t) =
        ∑' j : ι, ENNReal.ofReal ((b.repr u j) ^ 2) *
          ENNReal.ofReal ((t * μ j) ^ 2 / (1 + (t * μ j) ^ 2) ^ 2 / t) := fun t ht => by
      have hnorm_sq : ‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 =
          ∑' j : ι, ((t * μ j) ^ 2 / (1 + (t * μ j) ^ 2) ^ 2) * (b.repr u j) ^ 2 := by
        rw [← hfc_deriv t, ← b.repr.norm_map]
        have hbf : ∀ x : ℝ, |t * x / (1 + t ^ 2 * x ^ 2)| ≤ 1 / 2 := fun x => by
          have hpos : 0 < 1 + t ^ 2 * x ^ 2 := by positivity
          rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
          nlinarith [sq_nonneg (|t * x| - 1), sq_abs (t * x)]
        have hp : ‖b.repr (funcCalc b μ (fun x => (t * x) / (1 + t ^ 2 * x ^ 2)) (1 / 2)
            (by norm_num) hbf u)‖ ^ 2 =
            ∑' j, ‖b.repr (funcCalc b μ (fun x => (t * x) / (1 + t ^ 2 * x ^ 2)) (1 / 2)
              (by norm_num) hbf u) j‖ ^ 2 := by
          simpa [Real.rpow_two] using
            lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
              (b.repr (funcCalc b μ (fun x => (t * x) / (1 + t ^ 2 * x ^ 2)) (1 / 2)
                (by norm_num) hbf u))
        rw [hp]
        congr 1; ext j
        rw [funcCalc_repr, Real.norm_eq_abs, sq_abs, mul_pow, div_pow]
        ring
      have hsum_t : Summable (fun j : ι =>
          ((t * μ j) ^ 2 / (1 + (t * μ j) ^ 2) ^ 2 / t) * (b.repr u j) ^ 2) := by
        have hbase : Summable (fun j : ι => ‖b.repr u j‖ ^ 2) := by
          have h := (lp.memℓp (b.repr u)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          simpa [Real.rpow_two] using h
        refine Summable.of_nonneg_of_le
          (fun j => mul_nonneg (div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) ht.le)
            (sq_nonneg _))
          (fun j => ?_) (hbase.mul_left (1 / (4 * t)))
        rw [Real.norm_eq_abs, sq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hpos : 0 < 1 + (t * μ j) ^ 2 := by positivity
        have hq : (t * μ j) ^ 2 / (1 + (t * μ j) ^ 2) ^ 2 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hpos) (by norm_num : (0 : ℝ) < 4)]
          nlinarith [sq_nonneg (1 - (t * μ j) ^ 2)]
        have : (t * μ j) ^ 2 / (1 + (t * μ j) ^ 2) ^ 2 / t ≤ (1 / 4) / t :=
          div_le_div_of_nonneg_right hq ht.le
        linarith [show (1 / 4 : ℝ) / t = 1 / (4 * t) by ring]
      rw [hnorm_sq, ← tsum_div_const]
      have heq_s : (fun j : ι =>
          (((t * μ j) ^ 2 / (1 + (t * μ j) ^ 2) ^ 2) * (b.repr u j) ^ 2) / t) =
          (fun j : ι =>
            ((t * μ j) ^ 2 / (1 + (t * μ j) ^ 2) ^ 2 / t) * (b.repr u j) ^ 2) := by
        ext j; ring
      rw [heq_s, ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) ht.le)
          (sq_nonneg _)) hsum_t]
      congr 1; ext j
      rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
    have hae : ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖diracResDeriv T hT_dense hT_closed hT_nil t u‖ ^ 2 / t) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ∑' j : ι, ENNReal.ofReal ((b.repr u j) ^ 2) *
            ENNReal.ofReal ((t * μ j) ^ 2 / (1 + (t * μ j) ^ 2) ^ 2 / t) :=
      setLIntegral_congr_fun measurableSet_Ioi hpoint
    rw [hae, lintegral_tsum fun j => by
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).const_mul _ |>.aemeasurable]
    have hterm : ∀ j : ι,
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((b.repr u j) ^ 2) *
          ENNReal.ofReal ((t * μ j) ^ 2 / (1 + (t * μ j) ^ 2) ^ 2 / t) =
        ENNReal.ofReal ((1 / 2 : ℝ) * (b.repr u j) ^ 2) := fun j => by
      rw [lintegral_const_mul (ENNReal.ofReal ((b.repr u j) ^ 2))
        (f := fun t : ℝ => ENNReal.ofReal ((t * μ j) ^ 2 / (1 + (t * μ j) ^ 2) ^ 2 / t))
        (ENNReal.measurable_ofReal.comp (by fun_prop))]
      by_cases hμ0 : μ j = 0
      · rw [hzero_coord j hμ0]; simp
      · rw [lintegral_quadratic_kernel hμ0, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    simp_rw [hterm]
    have hu_sum : Summable (fun j : ι => (1 / 2 : ℝ) * (b.repr u j) ^ 2) := by
      have hbase : Summable (fun j : ι => ‖b.repr u j‖ ^ 2) := by
        have h := (lp.memℓp (b.repr u)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        simpa [Real.rpow_two] using h
      exact (hbase.congr fun j => by rw [Real.norm_eq_abs, sq_abs]).mul_left (1 / 2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hu_sum, tsum_mul_left]
    have hu_norm : ∑' j : ι, (b.repr u j) ^ 2 = ‖u‖ ^ 2 := by
      rw [← b.repr.norm_map u]
      have hp : ‖b.repr u‖ ^ 2 = ∑' j, ‖b.repr u j‖ ^ 2 := by
        simpa [Real.rpow_two] using
          lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr u)
      rw [hp]; congr 1; ext j; rw [Real.norm_eq_abs, sq_abs]
    rw [hu_norm]
  exact ⟨ι, hι_count, b, μ, hb_eig, hfin_bound, hfc_res, hfc_deriv, hdom_iff, hnorm_D, hquad⟩

end DiracSpectral

end BotgeAnalysis2Lean.Core
