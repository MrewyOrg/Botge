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
  have ha : 0 < T / (((2 * m + 1 : ℕ) : ℝ) + 1) := by positivity
  have h := gibbs_two_point_eq (2 * m + 1) ha hω xa xb ⟨m, by omega⟩ ⟨m, by omega⟩
  simpa only [canonicalMidpointExpectation, sq] using h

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
