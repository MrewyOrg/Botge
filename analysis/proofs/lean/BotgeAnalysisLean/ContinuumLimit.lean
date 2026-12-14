/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.Gibbs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Dispersion Error Bound and Continuum Limit (`thm:continuum-limit`)

Proves the global lattice dispersion bound `0 < ω - κ(a) ≤ ω^3 * a^2 / 24` for all `a, ω > 0`,
derives the exact Gaussian second-moment formula `𝔼[φ_j^2] = φ_{cl,j}^2 + G_N(j, j)` via
integration by parts and `O D⁻¹ Oᵀ = G_N`, and proves convergence as `N → ∞` (`a = T / (N + 1)`)
of `κ`, the prefactor `discretePrefactor`, the midpoint covariance `G_{2m+1}(m, m)`, and the
canonical functional expectation `⟨φ(T/2)^2⟩_{2m+1}`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Filter Matrix MeasureTheory Topology

private theorem one_lt_cosh_of_pos {u : ℝ} (hu : 0 < u) : 1 < Real.cosh u := by
  have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hgt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hepos : 0 < Real.exp u := Real.exp_pos u
  have hsq : 0 < (Real.exp u - 1) ^ 2 := sq_pos_of_pos (by linarith)
  rw [Real.cosh_eq, Real.exp_neg]
  have hid : (Real.exp u + (Real.exp u)⁻¹) / 2 - 1 =
      (Real.exp u - 1) ^ 2 / (2 * Real.exp u) := by
    field_simp [hepos.ne']
    ring
  linarith [div_pos hsq (mul_pos (by norm_num : (0 : ℝ) < 2) hepos)]

theorem lt_sinh_of_pos {u : ℝ} (hu : 0 < u) : u < Real.sinh u := by
  let f : ℝ → ℝ := fun t => Real.sinh t - t
  have hcont : ContinuousOn f (Set.Ici 0) :=
    (Real.continuous_sinh.sub continuous_id).continuousOn
  have hfmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx => ?_
    rw [interior_Ici] at hx
    have hdx : HasDerivAt f (Real.cosh x - 1) x :=
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    rw [hdx.deriv]
    exact sub_pos.mpr (one_lt_cosh_of_pos hx)
  have h0lt : f 0 < f u := hfmono (by simp) hu.le hu
  simp only [f, Real.sinh_zero, sub_zero] at h0lt
  linarith

theorem sinh_sub_le_sinh_cube_div_six {u : ℝ} (hu : 0 ≤ u) :
    Real.sinh u - u ≤ Real.sinh u ^ 3 / 6 := by
  let g : ℝ → ℝ := fun t => Real.sinh t ^ 3 / 6 - (Real.sinh t - t)
  have hderiv : ∀ t : ℝ, HasDerivAt g
      ((Real.cosh t - 1) ^ 2 * (Real.cosh t + 2) / 2) t := by
    intro t
    have hg := ((((Real.hasDerivAt_sinh t).pow 3).div_const 6).sub
      ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)))
    refine hg.congr_deriv ?_
    have hsq : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    calc
      3 * Real.sinh t ^ 2 * Real.cosh t / 6 - (Real.cosh t - 1)
          = ((Real.cosh t ^ 2 - 1) * Real.cosh t) / 2 - (Real.cosh t - 1) := by
            rw [hsq]; ring
      _ = (Real.cosh t - 1) ^ 2 * (Real.cosh t + 2) / 2 := by ring
  have hgmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ fun x _ => ?_
    · exact (((Real.continuous_sinh.pow 3).div_const 6).sub
        (Real.continuous_sinh.sub continuous_id)).continuousOn
    · intro x _
      exact (hderiv x).differentiableAt.differentiableWithinAt
    · rw [(hderiv x).deriv]
      have hc : 1 ≤ Real.cosh x := Real.one_le_cosh x
      have hsq : 0 ≤ (Real.cosh x - 1) ^ 2 := sq_nonneg _
      have hc2 : 0 ≤ Real.cosh x + 2 := by linarith
      positivity
  have h0le : g 0 ≤ g u := hgmono (by simp) hu hu
  simp only [g, Real.sinh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at h0le
  linarith

/-- Global dispersion error bound `0 < ω - κ(a) ≤ ω^3 * a^2 / 24` for all `a, ω > 0`. -/
theorem thm_dispersion_bound {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    0 < ω - latticeDispersion a ω ∧ ω - latticeDispersion a ω ≤ ω ^ 3 * a ^ 2 / 24 := by
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  set u := κ * a / 2
  have hu : 0 < u := by positivity
  have hsinh : Real.sinh u = a * ω / 2 := sinh_half_latticeDispersion ha.ne' ω
  have hlt : u < Real.sinh u := lt_sinh_of_pos hu
  have hcube : Real.sinh u - u ≤ Real.sinh u ^ 3 / 6 :=
    sinh_sub_le_sinh_cube_div_six hu.le
  have hω_κ : ω - κ = (2 / a) * (Real.sinh u - u) := by
    rw [hsinh]
    simp only [u]
    field_simp [ha.ne']
  refine ⟨?_, ?_⟩
  · rw [hω_κ]
    exact mul_pos (div_pos two_pos ha) (sub_pos.mpr hlt)
  · rw [hω_κ]
    have hmul : (2 / a) * (Real.sinh u - u) ≤ (2 / a) * ((a * ω / 2) ^ 3 / 6) := by
      have hsub : Real.sinh u - u ≤ (a * ω / 2) ^ 3 / 6 := by
        simpa [hsinh] using hcube
      exact mul_le_mul_of_nonneg_left hsub (div_nonneg zero_le_two ha.le)
    have hrhs : (2 / a) * ((a * ω / 2) ^ 3 / 6) = ω ^ 3 * a ^ 2 / 24 := by
      field_simp [ha.ne']
      norm_num
    linarith

theorem tendsto_latticeDispersion {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) :
    Tendsto (fun N : ℕ => latticeDispersion (T / ((N : ℝ) + 1)) ω) atTop (𝓝 ω) := by
  have hlow : Tendsto (fun N : ℕ => ω - ω ^ 3 * (T / ((N : ℝ) + 1)) ^ 2 / 24)
      atTop (𝓝 ω) := by
    have hinv : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun N : ℕ => T / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hinv
    have hsub : Tendsto (fun N : ℕ => ω - ω ^ 3 * (T / ((N : ℝ) + 1)) ^ 2 / 24)
        atTop (𝓝 (ω - ω ^ 3 * 0 ^ 2 / 24)) :=
      tendsto_const_nhds.sub (((tendsto_const_nhds.mul (hdiv.pow 2)).div_const 24))
    simpa using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun N => ?_)
    (fun N => ?_)
  · have ha : 0 < T / ((N : ℝ) + 1) := by positivity
    linarith [(thm_dispersion_bound ha hω).2]
  · have ha : 0 < T / ((N : ℝ) + 1) := by positivity
    linarith [(thm_dispersion_bound ha hω).1]

private theorem sinh_lattice_mul_a {a ω : ℝ} (ha : 0 < a) :
    Real.sinh (latticeDispersion a ω * a) =
      a * ω * Real.cosh (latticeDispersion a ω * a / 2) := by
  have h2 : latticeDispersion a ω * a = 2 * (latticeDispersion a ω * a / 2) := by ring
  conv_lhs => rw [h2, Real.sinh_two_mul, sinh_half_latticeDispersion ha.ne' ω]
  ring

theorem tendsto_discretePrefactor {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) :
    Tendsto (fun N : ℕ => discretePrefactor N (T / ((N : ℝ) + 1)) ω) atTop
      (𝓝 (Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * T))))) := by
  have hκ : Tendsto (fun N : ℕ => latticeDispersion (T / ((N : ℝ) + 1)) ω) atTop (𝓝 ω) :=
    tendsto_latticeDispersion hT hω
  have ha0 : Tendsto (fun N : ℕ => T / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hhalf : Tendsto (fun N : ℕ => latticeDispersion (T / ((N : ℝ) + 1)) ω *
      (T / ((N : ℝ) + 1)) / 2) atTop (𝓝 0) := by
    have h := (hκ.mul ha0).div_const 2
    simpa using h
  have hcosh : Tendsto (fun N : ℕ => Real.cosh (latticeDispersion (T / ((N : ℝ) + 1)) ω *
      (T / ((N : ℝ) + 1)) / 2)) atTop (𝓝 1) := by
    have h := Real.continuous_cosh.continuousAt.tendsto.comp hhalf
    change Tendsto (fun N : ℕ => Real.cosh (latticeDispersion (T / ((N : ℝ) + 1)) ω *
        (T / ((N : ℝ) + 1)) / 2)) atTop (𝓝 (Real.cosh 0)) at h
    simpa [Real.cosh_zero] using h
  have hκT : Tendsto (fun N : ℕ => latticeDispersion (T / ((N : ℝ) + 1)) ω * T)
      atTop (𝓝 (ω * T)) := hκ.mul_const T
  have hsinhT : Tendsto (fun N : ℕ => Real.sinh (latticeDispersion (T / ((N : ℝ) + 1)) ω * T))
      atTop (𝓝 (Real.sinh (ω * T))) :=
    Real.continuous_sinh.continuousAt.tendsto.comp hκT
  have hωT_pos : 0 < Real.sinh (ω * T) := sinh_pos_of_pos (mul_pos hω hT)
  have hquot : Tendsto (fun N : ℕ =>
      ω * Real.cosh (latticeDispersion (T / ((N : ℝ) + 1)) ω *
          (T / ((N : ℝ) + 1)) / 2) /
        (2 * Real.pi * Real.sinh (latticeDispersion (T / ((N : ℝ) + 1)) ω * T)))
      atTop (𝓝 (ω * 1 / (2 * Real.pi * Real.sinh (ω * T)))) :=
    (tendsto_const_nhds.mul hcosh).div (tendsto_const_nhds.mul hsinhT) (by positivity)
  have hquot' : Tendsto (fun N : ℕ =>
      ω * Real.cosh (latticeDispersion (T / ((N : ℝ) + 1)) ω *
          (T / ((N : ℝ) + 1)) / 2) /
        (2 * Real.pi * Real.sinh (latticeDispersion (T / ((N : ℝ) + 1)) ω * T)))
      atTop (𝓝 (ω / (2 * Real.pi * Real.sinh (ω * T)))) := by
    simpa using hquot
  have hratio := Real.continuous_sqrt.continuousAt.tendsto.comp hquot'
  refine hratio.congr fun N => ?_
  set a := T / ((N : ℝ) + 1)
  have ha : 0 < a := by positivity
  have hN1 : ((N : ℝ) + 1) * a = T := by
    simp only [a]
    field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
  unfold discretePrefactor
  rw [sinh_lattice_mul_a ha, mul_assoc (latticeDispersion a ω), hN1]
  apply congrArg Real.sqrt
  rw [show 2 * Real.pi * a * Real.sinh (latticeDispersion a ω * T) =
        a * (2 * Real.pi * Real.sinh (latticeDispersion a ω * T)) from by ring,
    mul_assoc a ω _, mul_div_mul_left _ _ ha.ne']

private theorem tendsto_two_mul_add_one :
    Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_trans (Nat.le_mul_of_pos_left m two_pos)
    (Nat.le_succ (2 * m))) tendsto_id

theorem tendsto_midpoint_discreteGreen {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) :
    Tendsto (fun m : ℕ =>
        discreteGreen (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω
          ⟨m, by omega⟩ ⟨m, by omega⟩) atTop
      (𝓝 (Real.sinh (ω * T / 2) ^ 2 / (ω * Real.sinh (ω * T)))) := by
  let k : ℕ → ℕ := fun m => 2 * m + 1
  have hk : Tendsto k atTop atTop := tendsto_two_mul_add_one
  have hκ : Tendsto (fun m : ℕ => latticeDispersion (T / ((k m : ℝ) + 1)) ω) atTop (𝓝 ω) :=
    (tendsto_latticeDispersion hT hω).comp hk
  have ha0 : Tendsto (fun m : ℕ => T / ((k m : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hk
  have hhalf : Tendsto (fun m : ℕ => latticeDispersion (T / ((k m : ℝ) + 1)) ω *
      (T / ((k m : ℝ) + 1)) / 2) atTop (𝓝 0) := by
    simpa using (hκ.mul ha0).div_const 2
  have hcosh : Tendsto (fun m : ℕ => Real.cosh (latticeDispersion (T / ((k m : ℝ) + 1)) ω *
      (T / ((k m : ℝ) + 1)) / 2)) atTop (𝓝 1) := by
    have h := Real.continuous_cosh.continuousAt.tendsto.comp hhalf
    change Tendsto (fun m : ℕ => Real.cosh (latticeDispersion (T / ((k m : ℝ) + 1)) ω *
        (T / ((k m : ℝ) + 1)) / 2)) atTop (𝓝 (Real.cosh 0)) at h
    simpa [Real.cosh_zero] using h
  have hκT2 : Tendsto (fun m : ℕ => latticeDispersion (T / ((k m : ℝ) + 1)) ω * T / 2)
      atTop (𝓝 (ω * T / 2)) := (hκ.mul_const T).div_const 2
  have hκT : Tendsto (fun m : ℕ => latticeDispersion (T / ((k m : ℝ) + 1)) ω * T)
      atTop (𝓝 (ω * T)) := hκ.mul_const T
  have hsinhT2 : Tendsto (fun m : ℕ =>
      Real.sinh (latticeDispersion (T / ((k m : ℝ) + 1)) ω * T / 2))
      atTop (𝓝 (Real.sinh (ω * T / 2))) :=
    Real.continuous_sinh.continuousAt.tendsto.comp hκT2
  have hsinhT : Tendsto (fun m : ℕ =>
      Real.sinh (latticeDispersion (T / ((k m : ℝ) + 1)) ω * T))
      atTop (𝓝 (Real.sinh (ω * T))) :=
    Real.continuous_sinh.continuousAt.tendsto.comp hκT
  have hωT_pos : 0 < Real.sinh (ω * T) := sinh_pos_of_pos (mul_pos hω hT)
  have hlim : Tendsto (fun m : ℕ =>
      Real.sinh (latticeDispersion (T / ((k m : ℝ) + 1)) ω * T / 2) ^ 2 /
        (ω * Real.cosh (latticeDispersion (T / ((k m : ℝ) + 1)) ω *
            (T / ((k m : ℝ) + 1)) / 2) *
          Real.sinh (latticeDispersion (T / ((k m : ℝ) + 1)) ω * T)))
      atTop (𝓝 (Real.sinh (ω * T / 2) ^ 2 / (ω * 1 * Real.sinh (ω * T)))) :=
    (hsinhT2.pow 2).div ((tendsto_const_nhds.mul hcosh).mul hsinhT) (by positivity)
  have hlim' : Tendsto (fun m : ℕ =>
      Real.sinh (latticeDispersion (T / ((k m : ℝ) + 1)) ω * T / 2) ^ 2 /
        (ω * Real.cosh (latticeDispersion (T / ((k m : ℝ) + 1)) ω *
            (T / ((k m : ℝ) + 1)) / 2) *
          Real.sinh (latticeDispersion (T / ((k m : ℝ) + 1)) ω * T)))
      atTop (𝓝 (Real.sinh (ω * T / 2) ^ 2 / (ω * Real.sinh (ω * T)))) := by
    simpa using hlim
  refine hlim'.congr fun m => ?_
  set a := T / (((2 * m + 1 : ℕ) : ℝ) + 1)
  have ha : 0 < a := by positivity
  have hm1 : ((m : ℝ) + 1) * a = T / 2 := by
    simp only [a]
    push_cast
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    ring
  have hN1 : (((2 * m + 1 : ℕ) : ℝ) + 1) * a = T := by
    simp only [a]
    field_simp [show (((2 * m + 1 : ℕ) : ℝ) + 1) ≠ 0 by positivity]
  unfold discreteGreen
  dsimp only
  rw [min_self, max_self]
  have hsub : (((2 * m + 1 : ℕ) : ℝ) - (m : ℝ)) = (m : ℝ) + 1 := by
    push_cast
    ring
  rw [hsub]
  have harg1 : latticeDispersion a ω * a * ((m : ℝ) + 1) = latticeDispersion a ω * T / 2 := by
    rw [mul_assoc, mul_comm a, hm1]
    ring
  have hargN : latticeDispersion a ω * a * (((2 * m + 1 : ℕ) : ℝ) + 1) =
      latticeDispersion a ω * T := by
    rw [mul_assoc, mul_comm a, hN1]
  rw [harg1, hargN, sinh_lattice_mul_a ha]
  have hsinhT_ne : Real.sinh (latticeDispersion a ω * T) ≠ 0 :=
    (sinh_pos_of_pos (mul_pos (latticeDispersion_pos ha hω) hT)).ne'
  have hcosh_ne : Real.cosh (latticeDispersion a ω * a / 2) ≠ 0 := by
    linarith [Real.one_le_cosh (latticeDispersion a ω * a / 2)]
  field_simp [ha.ne', hω.ne', hcosh_ne, hsinhT_ne]

private theorem integral_comp_neg_vol {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [MeasurableNeg E] [Measure.IsNegInvariant (volume : Measure E)]
    (f : E → ℝ) :
    ∫ x : E, f (-x) = ∫ x : E, f x := by
  have hemb : MeasurableEmbedding (fun x : E => -x) := by
    refine ⟨neg_injective, measurable_neg, fun s hs => ?_⟩
    have himg : (fun x : E => -x) '' s = (fun x : E => -x) ⁻¹' s := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← hyx, neg_neg], fun hx => ⟨-x, hx, neg_neg x⟩⟩
    rw [himg]
    exact measurable_neg hs
  rw [← hemb.integral_map f, Measure.map_neg_eq_self]

private theorem integral_mul_exp_neg_mul_sq {b : ℝ} (_hb : 0 < b) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hneg : ∫ x : ℝ, (-x) * Real.exp (-b * (-x) ^ 2) =
      ∫ x : ℝ, x * Real.exp (-b * x ^ 2) :=
    integral_comp_neg_vol (fun x => x * Real.exp (-b * x ^ 2))
  have hneg' : ∫ x : ℝ, (-x) * Real.exp (-b * (-x) ^ 2) =
      -∫ x : ℝ, x * Real.exp (-b * x ^ 2) := by
    have hfn : (fun x : ℝ => (-x) * Real.exp (-b * (-x) ^ 2)) =
        fun x => -(x * Real.exp (-b * x ^ 2)) := by
      ext x; simp
    rw [hfn, integral_neg]
  linarith

private theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = √(Real.pi / b) / (2 * b) := by
  let u : ℝ → ℝ := fun x => x
  let u' : ℝ → ℝ := fun _ => 1
  let v : ℝ → ℝ := fun x => -Real.exp (-b * x ^ 2) / (2 * b)
  let v' : ℝ → ℝ := fun x => x * Real.exp (-b * x ^ 2)
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ => hasDerivAt_id x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := by
    intro x _
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x :=
      (((hasDerivAt_pow 2 x).const_mul (-b)).exp).congr_deriv (by ring)
    have hneg := hexp.neg.div_const (2 * b)
    refine hneg.congr_deriv ?_
    simp only [v']
    field_simp [hb.ne']
  have huv' : Integrable (u * v') := by
    have heq : u * v' = fun x => x ^ (2 : ℝ) * Real.exp (-b * x ^ 2) := by
      ext x
      simp only [Pi.mul_apply, u, v', Real.rpow_two]
      ring
    rw [heq]
    exact integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  have hu'v : Integrable (u' * v) := by
    have heq : u' * v = fun x => -(Real.exp (-b * x ^ 2)) / (2 * b) := by
      ext x; simp [u', v]
    rw [heq]
    exact (integrable_exp_neg_mul_sq hb).neg.div_const (2 * b)
  have huv : Integrable (u * v) := by
    have heq : u * v = fun x => (-(1 / (2 * b))) * (x * Real.exp (-b * x ^ 2)) := by
      ext x; simp only [Pi.mul_apply, u, v]; ring
    rw [heq]
    exact (integrable_mul_exp_neg_mul_sq hb).const_mul _
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hlhs : ∫ x : ℝ, u x * v' x = ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) :=
    integral_congr_ae (ae_of_all _ fun x => by simp [u, v']; ring)
  have hrhs : -∫ x : ℝ, u' x * v x =
      (1 / (2 * b)) * ∫ x : ℝ, Real.exp (-b * x ^ 2) := by
    have hfn : (fun x : ℝ => u' x * v x) =
        fun x => -(1 / (2 * b)) * Real.exp (-b * x ^ 2) := by
      ext x; simp only [u', v]; ring
    rw [hfn, integral_const_mul]
    ring
  rw [hlhs, hrhs, integral_gaussian] at hibp
  rw [hibp]
  ring

private theorem sineOrthMat_mul_transpose_self (n : ℕ) :
    sineOrthMat n * (sineOrthMat n)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mpr (sineOrthMat_transpose_mul_self n)

private theorem sineOrthMat_mul_invDiag_mul_transpose (n : ℕ) {a ω : ℝ}
    (ha : 0 < a) (hω : 0 < ω) :
    sineOrthMat n * Matrix.diagonal (fun r => (precisionEig n a ω r)⁻¹) *
        (sineOrthMat n)ᵀ =
      discreteGreenMat n a ω := by
  have hO : sineOrthMat n * (sineOrthMat n)ᵀ = 1 := sineOrthMat_mul_transpose_self n
  have hdiag : precisionMat n a ω =
      sineOrthMat n * Matrix.diagonal (precisionEig n a ω) * (sineOrthMat n)ᵀ := by
    calc
      precisionMat n a ω = 1 * precisionMat n a ω * 1 := by simp
      _ = (sineOrthMat n * (sineOrthMat n)ᵀ) * precisionMat n a ω *
          (sineOrthMat n * (sineOrthMat n)ᵀ) := by rw [hO]
      _ = sineOrthMat n * ((sineOrthMat n)ᵀ * precisionMat n a ω * sineOrthMat n) *
          (sineOrthMat n)ᵀ := by simp only [Matrix.mul_assoc]
      _ = sineOrthMat n * Matrix.diagonal (precisionEig n a ω) * (sineOrthMat n)ᵀ := by
          rw [precisionMat_eq_orth_diag n ha.ne' ω]
  let Dinv := Matrix.diagonal (fun r : Fin n => (precisionEig n a ω r)⁻¹)
  have hDinv_mul : Dinv * Matrix.diagonal (precisionEig n a ω) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext r s
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hrs
    · subst hrs
      exact inv_mul_cancel₀ (precisionEig_pos n ha ω r).ne'
    · rfl
  have hleft : (sineOrthMat n * Dinv * (sineOrthMat n)ᵀ) * precisionMat n a ω = 1 := by
    calc
      (sineOrthMat n * Dinv * (sineOrthMat n)ᵀ) * precisionMat n a ω
          = sineOrthMat n * Dinv * ((sineOrthMat n)ᵀ * sineOrthMat n) *
              Matrix.diagonal (precisionEig n a ω) * (sineOrthMat n)ᵀ := by
            rw [hdiag]; simp only [Matrix.mul_assoc]
      _ = sineOrthMat n * (Dinv * Matrix.diagonal (precisionEig n a ω)) *
            (sineOrthMat n)ᵀ := by
          rw [sineOrthMat_transpose_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = sineOrthMat n * (sineOrthMat n)ᵀ := by rw [hDinv_mul, Matrix.mul_one]
      _ = 1 := hO
  calc
    sineOrthMat n * Dinv * (sineOrthMat n)ᵀ
        = (sineOrthMat n * Dinv * (sineOrthMat n)ᵀ) *
            (precisionMat n a ω * discreteGreenMat n a ω) := by
          rw [precisionMat_mul_discreteGreen n ha hω, Matrix.mul_one]
    _ = ((sineOrthMat n * Dinv * (sineOrthMat n)ᵀ) * precisionMat n a ω) *
          discreteGreenMat n a ω := by simp only [Matrix.mul_assoc]
    _ = discreteGreenMat n a ω := by rw [hleft, Matrix.one_mul]

private theorem measurePreserving_sineOrthMat (n : ℕ) :
    MeasurePreserving (sineOrthMat n).mulVecLin (volume : Measure (Fin n → ℝ)) volume := by
  have hcont : Continuous (sineOrthMat n).mulVecLin :=
    LinearMap.continuous_of_finiteDimensional _
  refine ⟨hcont.measurable, ?_⟩
  have hdet_eq : LinearMap.det (sineOrthMat n).mulVecLin = (sineOrthMat n).det := by
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
  have hdet : LinearMap.det (sineOrthMat n).mulVecLin ≠ 0 := by
    rw [hdet_eq]; exact sineOrthMat_det_ne_zero n
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet, hdet_eq,
    abs_inv, sineOrthMat_abs_det, inv_one, ENNReal.ofReal_one, one_smul]

private theorem measurableEmbedding_sineOrthMat (n : ℕ) :
    MeasurableEmbedding (sineOrthMat n).mulVecLin := by
  have hcont : Continuous (sineOrthMat n).mulVecLin :=
    LinearMap.continuous_of_finiteDimensional _
  refine hcont.measurableEmbedding fun x y hxy => ?_
  have hmul : ((sineOrthMat n)ᵀ * sineOrthMat n) *ᵥ x =
      ((sineOrthMat n)ᵀ * sineOrthMat n) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg ((sineOrthMat n)ᵀ *ᵥ ·) hxy
  simpa [sineOrthMat_transpose_mul_self, Matrix.one_mulVec] using hmul

private theorem prod_single_weight_eq {n : ℕ} (w : Fin n → ℝ → ℝ) (y : Fin n → ℝ)
    (r : Fin n) (g : ℝ → ℝ) :
    g (y r) * ∏ k : Fin n, w k (y k) =
      ∏ k : Fin n, (if k = r then g (y k) * w k (y k) else w k (y k)) := by
  symm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  simp only [↓reduceIte]
  have htail : ∀ k ∈ Finset.univ.erase r,
      (if k = r then g (y k) * w k (y k) else w k (y k)) = w k (y k) := by
    intro k hk
    simp [Finset.ne_of_mem_erase hk]
  rw [Finset.prod_congr rfl htail]
  have hfull : ∏ k : Fin n, w k (y k) =
      w r (y r) * ∏ k ∈ Finset.univ.erase r, w k (y k) :=
    (Finset.mul_prod_erase Finset.univ (fun k => w k (y k)) (Finset.mem_univ r)).symm
  rw [hfull]
  ring

private theorem prod_pair_weight_eq {n : ℕ} (w : Fin n → ℝ → ℝ) (y : Fin n → ℝ)
    {r s : Fin n} (hrs : r ≠ s) :
    y r * y s * ∏ k : Fin n, w k (y k) =
      ∏ k : Fin n, (if k = r then y k * w k (y k)
        else if k = s then y k * w k (y k) else w k (y k)) := by
  symm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase (Finset.univ.erase r) _
      (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
  simp only [↓reduceIte, hrs.symm]
  have htail : ∀ k ∈ (Finset.univ.erase r).erase s,
      (if k = r then y k * w k (y k)
        else if k = s then y k * w k (y k) else w k (y k)) = w k (y k) := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    simp only [hk.2.1, hk.1, ↓reduceIte]
  rw [Finset.prod_congr rfl htail]
  have hfull : ∏ k : Fin n, w k (y k) =
      w r (y r) * (w s (y s) * ∏ k ∈ (Finset.univ.erase r).erase s, w k (y k)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase (Finset.univ.erase r) _
        (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
  rw [hfull]
  ring

private theorem eta_linear_gaussian_integrable (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) (j : Fin n) :
    Integrable (fun η : Fin n → ℝ =>
      η j * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η))) := by
  rw [← (measurePreserving_sineOrthMat n).integrable_comp_emb (measurableEmbedding_sineOrthMat n)]
  change Integrable (fun y : Fin n → ℝ =>
      (sineOrthMat n *ᵥ y) j *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))))
  have hfn : (fun y : Fin n → ℝ =>
      (sineOrthMat n *ᵥ y) j *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y)))) =
      fun y : Fin n → ℝ => ∑ r : Fin n,
        sineOrthMat n j r * (y r * ∏ k : Fin n,
          Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2)) := by
    ext y
    have hexp : Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))) =
        ∏ k : Fin n, Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2) := by
      rw [sineOrthMat_quadForm n ha.ne' ω y, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      ring_nf
    rw [hexp, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hfn]
  refine integrable_finsetSum Finset.univ fun r _ => Integrable.const_mul ?_ _
  let w : Fin n → ℝ → ℝ := fun k u => Real.exp (-(precisionEig n a ω k / 2) * u ^ 2)
  have hprod : (fun y : Fin n → ℝ => y r * ∏ k : Fin n, w k (y k)) =
      fun y : Fin n → ℝ => ∏ k : Fin n, (if k = r then y k * w k (y k) else w k (y k)) := by
    ext y
    exact prod_single_weight_eq w y r id
  rw [hprod]
  refine Integrable.fintype_prod (f := fun k u => if k = r then u * w k u else w k u) fun k => ?_
  split_ifs
  · exact integrable_mul_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])
  · exact integrable_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])

private theorem eta_linear_gaussian_integral (n : ℕ) {a : ℝ} (_ha : 0 < a) (ω : ℝ) (j : Fin n) :
    ∫ η : Fin n → ℝ,
      η j * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) = 0 := by
  let f : (Fin n → ℝ) → ℝ := fun η =>
    η j * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η))
  have hodd : ∀ η : Fin n → ℝ, f (-η) = -f η := by
    intro η
    simp only [f, Pi.neg_apply, dotProduct_neg, mulVec_neg, neg_dotProduct, neg_neg]
    ring
  have hneg : ∫ η : Fin n → ℝ, f (-η) = ∫ η : Fin n → ℝ, f η :=
    integral_comp_neg_vol f
  have hneg' : ∫ η : Fin n → ℝ, f (-η) = -∫ η : Fin n → ℝ, f η := by
    simp_rw [hodd, integral_neg]
  linarith

private theorem eta_sq_term_integrable (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ)
    (j r s : Fin n) :
    Integrable (fun y : Fin n → ℝ =>
      (sineOrthMat n j r * sineOrthMat n j s) * (y r * y s * ∏ k : Fin n,
        Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2))) := by
  refine Integrable.const_mul ?_ _
  let w : Fin n → ℝ → ℝ := fun k u => Real.exp (-(precisionEig n a ω k / 2) * u ^ 2)
  by_cases hrs : r = s
  · subst hrs
    have hprod : (fun y : Fin n → ℝ => y r * y r * ∏ k : Fin n, w k (y k)) =
        fun y : Fin n → ℝ =>
          ∏ k : Fin n, (if k = r then y k ^ 2 * w k (y k) else w k (y k)) := by
      ext y
      calc
        y r * y r * ∏ k, w k (y k) = y r ^ 2 * ∏ k, w k (y k) := by ring
        _ = _ := prod_single_weight_eq w y r (fun u => u ^ 2)
    rw [hprod]
    refine Integrable.fintype_prod
        (f := fun k u => if k = r then u ^ 2 * w k u else w k u) fun k => ?_
    split_ifs
    · have h2 := integrable_rpow_mul_exp_neg_mul_sq
        (show 0 < precisionEig n a ω k / 2 by linarith [precisionEig_pos n ha ω k])
        (by norm_num : (-1 : ℝ) < 2)
      simpa [Real.rpow_two, w] using h2
    · exact integrable_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])
  · have hprod : (fun y : Fin n → ℝ => y r * y s * ∏ k : Fin n, w k (y k)) =
        fun y : Fin n → ℝ => ∏ k : Fin n,
          (if k = r then y k * w k (y k) else if k = s then y k * w k (y k) else w k (y k)) := by
      ext y
      exact prod_pair_weight_eq w y hrs
    rw [hprod]
    refine Integrable.fintype_prod (f := fun k u =>
        if k = r then u * w k u else if k = s then u * w k u else w k u) fun k => ?_
    split_ifs
    · exact integrable_mul_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])
    · exact integrable_mul_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])
    · exact integrable_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])

private theorem integral_finsetSum_volume {n : ℕ} {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → (Fin n → ℝ) → E}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ y : Fin n → ℝ, ∑ i ∈ s, f i y = ∑ i ∈ s, ∫ y : Fin n → ℝ, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finsetSum s fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

private theorem integral_prod_diag_weight (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) (s : Fin n) :
    ∫ y : Fin n → ℝ, y s * y s *
        ∏ k : Fin n, Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2) =
      Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) * (precisionEig n a ω s)⁻¹ := by
  let w : Fin n → ℝ → ℝ := fun k u => Real.exp (-(precisionEig n a ω k / 2) * u ^ 2)
  have hprod : (fun y : Fin n → ℝ => y s * y s * ∏ k : Fin n, w k (y k)) =
      fun y : Fin n → ℝ => ∏ k : Fin n, (if k = s then y k ^ 2 * w k (y k) else w k (y k)) := by
    ext y
    calc
      y s * y s * ∏ k, w k (y k) = y s ^ 2 * ∏ k, w k (y k) := by ring
      _ = _ := prod_single_weight_eq w y s (fun u => u ^ 2)
  change ∫ y : Fin n → ℝ, y s * y s * ∏ k : Fin n, w k (y k) = _
  rw [hprod, integral_fin_nat_prod_volume_eq_prod (E := fun _ => ℝ)
    (f := fun k u => if k = s then u ^ 2 * w k u else w k u)]
  have hfac : ∀ k : Fin n,
      (∫ x : ℝ, if k = s then x ^ 2 * w k x else w k x) =
      (if k = s then (precisionEig n a ω k)⁻¹ else 1) *
        Real.sqrt (2 * Real.pi / precisionEig n a ω k) := by
    intro k
    have hkpos : 0 < precisionEig n a ω k / 2 := by linarith [precisionEig_pos n ha ω k]
    split_ifs
    · simp only [w]
      rw [integral_sq_mul_exp_neg_mul_sq hkpos]
      have hdiv : Real.pi / (precisionEig n a ω k / 2) = 2 * Real.pi / precisionEig n a ω k := by
        ring
      rw [hdiv]
      field_simp [(precisionEig_pos n ha ω k).ne']
    · simp only [w]
      rw [integral_gaussian, one_mul]
      congr 1
      ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsqrt : ∏ k : Fin n, Real.sqrt (2 * Real.pi / precisionEig n a ω k) =
      Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) := by
    have hnonneg : ∀ k : Fin n, 0 ≤ 2 * Real.pi / precisionEig n a ω k := fun k =>
      div_nonneg (by positivity) (precisionEig_pos n ha ω k).le
    rw [← Real.sqrt_prod _ fun k _ => hnonneg k, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_fin, ← precisionMat_det_eq_prod_eig n ha.ne' ω]
  rw [hsqrt, mul_comm]

private theorem integral_prod_offdiag_weight (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) {r s : Fin n}
    (hrs : r ≠ s) :
    ∫ y : Fin n → ℝ, y r * y s *
        ∏ k : Fin n, Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2) = 0 := by
  let w : Fin n → ℝ → ℝ := fun k u => Real.exp (-(precisionEig n a ω k / 2) * u ^ 2)
  have hprod : (fun y : Fin n → ℝ => y r * y s * ∏ k : Fin n, w k (y k)) =
      fun y : Fin n → ℝ => ∏ k : Fin n,
        (if k = r then y k * w k (y k) else if k = s then y k * w k (y k) else w k (y k)) := by
    ext y
    exact prod_pair_weight_eq w y hrs
  change ∫ y : Fin n → ℝ, y r * y s * ∏ k : Fin n, w k (y k) = 0
  rw [hprod, integral_fin_nat_prod_volume_eq_prod (E := fun _ => ℝ)
    (f := fun k u => if k = r then u * w k u else if k = s then u * w k u else w k u)]
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  simp only [↓reduceIte, w]
  exact integral_mul_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω r])

private theorem eta_sq_gaussian_integral (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (j : Fin n) :
    ∫ η : Fin n → ℝ,
      η j ^ 2 * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) =
      Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) *
        discreteGreen n a ω j j := by
  rw [← (measurePreserving_sineOrthMat n).integral_comp (measurableEmbedding_sineOrthMat n)]
  change ∫ y : Fin n → ℝ,
      (sineOrthMat n *ᵥ y) j ^ 2 *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))) = _
  have hfn : (fun y : Fin n → ℝ =>
      (sineOrthMat n *ᵥ y) j ^ 2 *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y)))) =
      fun y : Fin n → ℝ => ∑ r : Fin n, ∑ s : Fin n,
        (sineOrthMat n j r * sineOrthMat n j s) * (y r * y s * ∏ k : Fin n,
          Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2)) := by
    ext y
    have hexp : Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))) =
        ∏ k : Fin n, Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2) := by
      rw [sineOrthMat_quadForm n ha.ne' ω y, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      ring_nf
    rw [hexp, mulVec, dotProduct, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hfn, integral_finsetSum_volume _ fun r _ =>
    integrable_finsetSum _ fun s _ => eta_sq_term_integrable n ha ω j r s]
  have hinner : ∀ r : Fin n,
      (∫ y : Fin n → ℝ, ∑ s : Fin n,
        (sineOrthMat n j r * sineOrthMat n j s) * (y r * y s * ∏ k : Fin n,
          Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2))) =
      Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) *
        (sineOrthMat n j r ^ 2 * (precisionEig n a ω r)⁻¹) := by
    intro r
    rw [integral_finsetSum_volume _ fun s _ => eta_sq_term_integrable n ha ω j r s]
    have hdiag_only : ∀ s : Fin n,
        (∫ y : Fin n → ℝ,
          (sineOrthMat n j r * sineOrthMat n j s) * (y r * y s * ∏ k : Fin n,
            Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2))) =
        if s = r then Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) *
          (sineOrthMat n j r ^ 2 * (precisionEig n a ω r)⁻¹) else 0 := by
      intro s
      rw [integral_const_mul]
      by_cases hrs : s = r
      · subst hrs
        simp only [↓reduceIte]
        rw [integral_prod_diag_weight n ha ω s]
        ring
      · simp only [hrs, ↓reduceIte]
        rw [integral_prod_offdiag_weight n ha ω (Ne.symm hrs), mul_zero]
    simp_rw [hdiag_only, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, ← Finset.mul_sum]
  have hG : (∑ r : Fin n, sineOrthMat n j r ^ 2 * (precisionEig n a ω r)⁻¹) =
      discreteGreen n a ω j j := by
    have hmat := congrFun (congrFun (sineOrthMat_mul_invDiag_mul_transpose n ha hω) j) j
    have hentry : (sineOrthMat n * Matrix.diagonal (fun r => (precisionEig n a ω r)⁻¹) *
        (sineOrthMat n)ᵀ) j j =
        ∑ r : Fin n, sineOrthMat n j r ^ 2 * (precisionEig n a ω r)⁻¹ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp only [Matrix.diagonal_apply_eq, Matrix.transpose_apply]
        ring
      · intro k _ hkr
        simp [hkr]
      · intro hr
        exact False.elim (hr (Finset.mem_univ r))
    rw [← hentry, hmat]
    rfl
  rw [hG]

private theorem eta_sq_gaussian_integrable (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) (j : Fin n) :
    Integrable (fun η : Fin n → ℝ =>
      η j ^ 2 * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η))) := by
  rw [← (measurePreserving_sineOrthMat n).integrable_comp_emb (measurableEmbedding_sineOrthMat n)]
  change Integrable (fun y : Fin n → ℝ =>
      (sineOrthMat n *ᵥ y) j ^ 2 *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))))
  have hfn : (fun y : Fin n → ℝ =>
      (sineOrthMat n *ᵥ y) j ^ 2 *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y)))) =
      fun y : Fin n → ℝ => ∑ r : Fin n, ∑ s : Fin n,
        (sineOrthMat n j r * sineOrthMat n j s) * (y r * y s * ∏ k : Fin n,
          Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2)) := by
    ext y
    have hexp : Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))) =
        ∏ k : Fin n, Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2) := by
      rw [sineOrthMat_quadForm n ha.ne' ω y, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      ring_nf
    rw [hexp, mulVec, dotProduct, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hfn]
  exact integrable_finsetSum Finset.univ fun r _ =>
    integrable_finsetSum Finset.univ fun s _ => eta_sq_term_integrable n ha ω j r s

/-- Canonical functional `F[φ] = φ(T/2)^2` expectation on `N = 2m + 1` interior slices. -/
noncomputable def canonicalMidpointExpectation (m : ℕ) (T ω xa xb : ℝ) : ℝ :=
  ∫ φ : Fin (2 * m + 1) → ℝ,
    (φ ⟨m, by omega⟩) ^ 2 *
      gibbsDensity (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω xa xb φ

theorem canonicalMidpointExpectation_eq (m : ℕ) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω)
    (xa xb : ℝ) :
    canonicalMidpointExpectation m T ω xa xb =
      ((discreteGreenMat (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω *ᵥ
          boundaryRhs (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) xa xb)
          ⟨m, by omega⟩) ^ 2 +
        discreteGreen (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω
          ⟨m, by omega⟩ ⟨m, by omega⟩ := by
  set n := 2 * m + 1
  set a := T / ((n : ℝ) + 1)
  have ha : 0 < a := by positivity
  set φcl := discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb
  have hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb := by
    change precisionMat n a ω *ᵥ (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) = _
    rw [Matrix.mulVec_mulVec, precisionMat_mul_discreteGreen n ha hω, Matrix.one_mulVec]
  set j : Fin n := ⟨m, by omega⟩
  unfold canonicalMidpointExpectation
  change ∫ φ : Fin n → ℝ, φ j ^ 2 * gibbsDensity n a ω xa xb φ = φcl j ^ 2 + discreteGreen n a ω j j
  rw [← integral_add_left_eq_self (fun φ : Fin n → ℝ => φ j ^ 2 * gibbsDensity n a ω xa xb φ) φcl]
  set c := (partitionZ n a ω xa xb)⁻¹ * (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
    Real.exp (-harmonicAction n a ω xa xb φcl)
  have hc_mul : c * Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) = 1 := by
    have hz : partitionZ n a ω xa xb ≠ 0 := (partitionZ_pos n ha hω xa xb φcl hcl).ne'
    have hZ : partitionZ n a ω xa xb =
        (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
          Real.exp (-harmonicAction n a ω xa xb φcl) *
          Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) := by
      unfold partitionZ
      rw [← integral_add_left_eq_self (fun φ => Real.exp (-harmonicAction n a ω xa xb φ)) φcl]
      have hfn : (fun η : Fin n → ℝ => Real.exp (-harmonicAction n a ω xa xb (φcl + η))) =
          fun η => Real.exp (-harmonicAction n a ω xa xb φcl) *
            Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) := by
        ext η
        rw [thm_saddle_split n ha.ne' ω xa xb φcl η hcl, neg_add, Real.exp_add]
        ring_nf
      rw [hfn, integral_const_mul, gaussian_quadForm_integral n ha ω]
      ring
    calc
      c * Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det)
          = (partitionZ n a ω xa xb)⁻¹ * ((2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
              Real.exp (-harmonicAction n a ω xa xb φcl) *
              Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det)) := by
            simp only [c]; ring
      _ = (partitionZ n a ω xa xb)⁻¹ * partitionZ n a ω xa xb := by rw [← hZ]
      _ = 1 := inv_mul_cancel₀ hz
  let f0 : (Fin n → ℝ) → ℝ := fun η =>
    (c * φcl j ^ 2) * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η))
  let f1 : (Fin n → ℝ) → ℝ := fun η =>
    (2 * c * φcl j) * (η j * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)))
  let f2 : (Fin n → ℝ) → ℝ := fun η =>
    c * (η j ^ 2 * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)))
  have hfn : ∀ η : Fin n → ℝ,
      (φcl + η) j ^ 2 * gibbsDensity n a ω xa xb (φcl + η) = f0 η + (f1 η + f2 η) := by
    intro η
    have hact : gibbsDensity n a ω xa xb (φcl + η) =
        c * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) := by
      unfold gibbsDensity
      rw [thm_saddle_split n ha.ne' ω xa xb φcl η hcl, neg_add, Real.exp_add]
      simp only [c]
      ring_nf
    simp only [Pi.add_apply, f0, f1, f2]
    rw [hact]
    ring
  simp_rw [hfn]
  have hi0 : Integrable f0 := (gaussian_quadForm_integrable n ha ω).const_mul (c * φcl j ^ 2)
  have hi1 : Integrable f1 := (eta_linear_gaussian_integrable n ha ω j).const_mul (2 * c * φcl j)
  have hi2 : Integrable f2 := (eta_sq_gaussian_integrable n ha ω j).const_mul c
  have hi12 : Integrable (fun η => f1 η + f2 η) := hi1.add hi2
  rw [integral_add hi0 hi12, integral_add hi1 hi2]
  simp only [f0, f1, f2, integral_const_mul,
    gaussian_quadForm_integral n ha ω, eta_linear_gaussian_integral n ha ω j,
    eta_sq_gaussian_integral n ha hω j]
  calc
    (c * φcl j ^ 2) * Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) +
        ((2 * c * φcl j) * 0 + c * (Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) *
          discreteGreen n a ω j j))
        = (c * Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det)) * φcl j ^ 2 +
          (c * Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det)) *
            discreteGreen n a ω j j := by ring
    _ = φcl j ^ 2 + discreteGreen n a ω j j := by rw [hc_mul, one_mul, one_mul]

private theorem boundaryRhs_midpoint_cl (m : ℕ) {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω)
    (xa xb : ℝ) :
    (discreteGreenMat (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω *ᵥ
        boundaryRhs (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) xa xb)
        ⟨m, by omega⟩ =
      (xa + xb) *
        Real.sinh (latticeDispersion (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω * T / 2) /
        Real.sinh (latticeDispersion (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω * T) := by
  set n := 2 * m + 1
  set a := T / ((n : ℝ) + 1)
  have ha : 0 < a := by positivity
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  set j : Fin n := ⟨m, by omega⟩
  rw [mulVec, dotProduct]
  have hsum : ∑ k : Fin n, discreteGreenMat n a ω j k * boundaryRhs n a xa xb k =
      discreteGreen n a ω j ⟨0, by omega⟩ * (xa / a) +
        discreteGreen n a ω j ⟨2 * m, by omega⟩ * (xb / a) := by
    by_cases hm : m = 0
    · subst hm
      have hfin : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
      rw [hfin, Finset.sum_singleton]
      unfold boundaryRhs
      simp only [discreteGreenMat, Matrix.of_apply, n, j]
      norm_num
      ring
    · have h0ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨2 * m, by omega⟩ := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only at hval
        omega
      have hother : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ → k ≠ ⟨2 * m, by omega⟩ →
          discreteGreenMat n a ω j k * boundaryRhs n a xa xb k = 0 := by
        intro k hk0 hkn
        unfold boundaryRhs
        have hk0v : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        have hknv : k.1 + 1 ≠ n := by
          intro h
          apply hkn
          apply Fin.ext
          change k.1 = 2 * m
          have hn' : n = 2 * m + 1 := rfl
          omega
        simp [hk0v, hknv]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
        ← Finset.add_sum_erase (Finset.univ.erase (⟨0, by omega⟩ : Fin n)) _
          (Finset.mem_erase.mpr ⟨h0ne.symm, Finset.mem_univ (⟨2 * m, by omega⟩ : Fin n)⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase
            (⟨2 * m, by omega⟩ : Fin n),
          discreteGreenMat n a ω j k * boundaryRhs n a xa xb k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        exact hother k hk.2.1 hk.1
      rw [hrest, add_zero]
      unfold boundaryRhs discreteGreenMat
      simp only [Matrix.of_apply, n]
      have h0ne_last : (0 : ℕ) + 1 ≠ 2 * m + 1 := by omega
      have hlast_ne0 : (2 * m : ℕ) ≠ 0 := by omega
      simp only [↓reduceIte, h0ne_last, hlast_ne0]
      ring
  rw [hsum]
  have hm1 : ((m : ℝ) + 1) * a = T / 2 := by
    simp only [a, n]
    push_cast
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    ring
  have hN1 : ((n : ℝ) + 1) * a = T := by
    simp only [a]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hG0 : discreteGreen n a ω j ⟨0, by omega⟩ * (xa / a) =
      xa * Real.sinh (κ * T / 2) / Real.sinh (κ * T) := by
    unfold discreteGreen
    dsimp only [j]
    have h0v : ((⟨0, by omega⟩ : Fin n).1 : ℝ) = 0 := by simp
    rw [h0v, show min (m : ℝ) (0 : ℝ) = 0 from min_eq_right (Nat.cast_nonneg m),
      show max (m : ℝ) (0 : ℝ) = (m : ℝ) from max_eq_left (Nat.cast_nonneg m)]
    have hsub0 : (n : ℝ) - (m : ℝ) = (m : ℝ) + 1 := by
      simp only [n]
      push_cast
      ring
    rw [hsub0, zero_add, mul_one, mul_assoc κ a ((m : ℝ) + 1), mul_comm a, hm1, mul_assoc κ a,
      mul_comm a ((n : ℝ) + 1), hN1]
    have hsha : Real.sinh (latticeDispersion a ω * a) ≠ 0 :=
      (sinh_pos_of_pos (mul_pos hκ ha)).ne'
    have hshT : Real.sinh (latticeDispersion a ω * T) ≠ 0 :=
      (sinh_pos_of_pos (mul_pos hκ hT)).ne'
    field_simp [ha.ne', hsha, hshT]
  have hGn : discreteGreen n a ω j ⟨2 * m, by omega⟩ * (xb / a) =
      xb * Real.sinh (κ * T / 2) / Real.sinh (κ * T) := by
    unfold discreteGreen
    dsimp only [j]
    have hle : (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2 * m by omega)
    rw [min_eq_left hle, max_eq_right hle]
    have hsubn : (n : ℝ) - ((2 * m : ℕ) : ℝ) = 1 := by
      simp only [n]
      push_cast
      ring
    rw [hsubn, mul_one, mul_assoc κ a ((m : ℝ) + 1), mul_comm a, hm1, mul_assoc κ a,
      mul_comm a ((n : ℝ) + 1), hN1]
    have hsha : Real.sinh (latticeDispersion a ω * a) ≠ 0 :=
      (sinh_pos_of_pos (mul_pos hκ ha)).ne'
    have hshT : Real.sinh (latticeDispersion a ω * T) ≠ 0 :=
      (sinh_pos_of_pos (mul_pos hκ hT)).ne'
    field_simp [ha.ne', hsha, hshT]
  rw [hG0, hGn]
  ring

/-- Continuum limit theorem (`thm:continuum-limit`). -/
theorem thm_continuum_limit {T ω : ℝ} (hT : 0 < T) (hω : 0 < ω) (xa xb : ℝ) :
    (∀ N : ℕ, 0 < ω - latticeDispersion (T / ((N : ℝ) + 1)) ω ∧
      ω - latticeDispersion (T / ((N : ℝ) + 1)) ω ≤
        ω ^ 3 * (T / ((N : ℝ) + 1)) ^ 2 / 24) ∧
    Tendsto (fun N : ℕ => latticeDispersion (T / ((N : ℝ) + 1)) ω) atTop (𝓝 ω) ∧
    Tendsto (fun N : ℕ => discretePrefactor N (T / ((N : ℝ) + 1)) ω) atTop
      (𝓝 (Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * T))))) ∧
    Tendsto (fun m : ℕ =>
        discreteGreen (2 * m + 1) (T / (((2 * m + 1 : ℕ) : ℝ) + 1)) ω
          ⟨m, by omega⟩ ⟨m, by omega⟩) atTop
      (𝓝 (Real.sinh (ω * T / 2) ^ 2 / (ω * Real.sinh (ω * T)))) ∧
    Tendsto (fun m : ℕ => canonicalMidpointExpectation m T ω xa xb) atTop
      (𝓝 (((xa + xb) * Real.sinh (ω * T / 2) / Real.sinh (ω * T)) ^ 2 +
        Real.sinh (ω * T / 2) ^ 2 / (ω * Real.sinh (ω * T)))) := by
  refine ⟨fun N => thm_dispersion_bound (by positivity) hω,
    tendsto_latticeDispersion hT hω, tendsto_discretePrefactor hT hω,
    tendsto_midpoint_discreteGreen hT hω, ?_⟩
  let k : ℕ → ℕ := fun m => 2 * m + 1
  have hk : Tendsto k atTop atTop := tendsto_two_mul_add_one
  have hκ : Tendsto (fun m : ℕ => latticeDispersion (T / ((k m : ℝ) + 1)) ω) atTop (𝓝 ω) :=
    (tendsto_latticeDispersion hT hω).comp hk
  have hκT2 : Tendsto (fun m : ℕ => latticeDispersion (T / ((k m : ℝ) + 1)) ω * T / 2)
      atTop (𝓝 (ω * T / 2)) := (hκ.mul_const T).div_const 2
  have hκT : Tendsto (fun m : ℕ => latticeDispersion (T / ((k m : ℝ) + 1)) ω * T)
      atTop (𝓝 (ω * T)) := hκ.mul_const T
  have hsinhT2 : Tendsto (fun m : ℕ =>
      Real.sinh (latticeDispersion (T / ((k m : ℝ) + 1)) ω * T / 2))
      atTop (𝓝 (Real.sinh (ω * T / 2))) :=
    Real.continuous_sinh.continuousAt.tendsto.comp hκT2
  have hsinhT : Tendsto (fun m : ℕ =>
      Real.sinh (latticeDispersion (T / ((k m : ℝ) + 1)) ω * T))
      atTop (𝓝 (Real.sinh (ω * T))) :=
    Real.continuous_sinh.continuousAt.tendsto.comp hκT
  have hωT_pos : 0 < Real.sinh (ω * T) := sinh_pos_of_pos (mul_pos hω hT)
  have hcl : Tendsto (fun m : ℕ =>
      ((xa + xb) * Real.sinh (latticeDispersion (T / ((k m : ℝ) + 1)) ω * T / 2) /
        Real.sinh (latticeDispersion (T / ((k m : ℝ) + 1)) ω * T)) ^ 2)
      atTop (𝓝 (((xa + xb) * Real.sinh (ω * T / 2) / Real.sinh (ω * T)) ^ 2)) :=
    ((tendsto_const_nhds.mul hsinhT2).div hsinhT hωT_pos.ne').pow 2
  have htot := hcl.add (tendsto_midpoint_discreteGreen hT hω)
  refine htot.congr fun m => ?_
  rw [canonicalMidpointExpectation_eq m hT hω xa xb, boundaryRhs_midpoint_cl m hT hω xa xb]

end

end BotgeAnalysisLean
