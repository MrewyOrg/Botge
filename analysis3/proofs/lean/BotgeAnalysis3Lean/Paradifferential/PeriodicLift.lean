/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.EllipticParametrix

/-!
# Smooth Periodic Torus Lift, Smoothness Characterization, and Real 2-Jets

This module supplies the geometric and functional-analytic infrastructure for **Theorem 4.4 (2)**
(`EllipticRegularity.lean`) of Analysis Book Three:

1. **Smooth 4-chart `S¹` periodic torus lift (`periodicLift`):** lifts any smooth `ℤⁿ`-periodic
   nonlinearity `F(x, y) ∈ C^∞(𝕋ⁿ × ℝ^D, ℝ)` to a global `C^∞(ℝ^{2n + D}, ℝ)` map
   `F_lift(cos(2π x), sin(2π x), y) = F(x, y)` with identical `y`-partial derivatives.
2. **Smoothness characterization (`memBesov_smoothToDist`,
   `exists_smoothPeriodic_of_forall_memBesov`):** `u ∈ C^∞(𝕋ⁿ) ↔ ∀ t ∈ ℝ, u ∈ B^t_{p, q}(𝕋ⁿ)`.
3. **Real 2nd-order jets and nonlinear PDE operator (`IsRealDist`, `realC2JetCont`, `augJetLp`,
   `nonlinearPDE2`, `nonlinearPDE2_eq_continuousToDist`, `IsEllipticNonlinearPDE2`, and
   `metivierCompNotNat`).**
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 1. Smooth 4-chart `S¹` periodic torus lift -/

/-- Smooth ramp equal to `0` on `(-∞, 1/4]`, positive on `(1/4, ∞)`, and `1` on `[1/2, ∞)`. -/
def bumpPos (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 1)

private theorem contDiff_bumpPos : ContDiff ℝ (⊤ : ℕ∞) bumpPos :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem bumpPos_nonneg (t : ℝ) : 0 ≤ bumpPos t :=
  Real.smoothTransition.nonneg _

private theorem bumpPos_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : bumpPos t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem bumpPos_pos {t : ℝ} (ht : 1 / 4 < t) : 0 < bumpPos t :=
  Real.smoothTransition.pos_of_pos (by linarith)

private theorem bumpPos_eq_one {t : ℝ} (ht : 1 / 2 ≤ t) : bumpPos t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Signed active coordinate for the 4 charts covering `S¹ ⊂ ℝ²`. -/
def chartActive (a : Fin 4) (u v : ℝ) : ℝ :=
  match a with
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => v
  | ⟨2, _⟩ => -u
  | ⟨3, _⟩ => -v

private theorem continuous_chartActive (a : Fin 4) :
    Continuous (fun p : ℝ × ℝ => chartActive a p.1 p.2) := by
  fin_cases a
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_fst.neg
  · exact continuous_snd.neg

/-- Positive denominator `∑_{a=0}^3 bumpPos(chartActive a) + bumpPos(1 - 2(u²+v²))` on `ℝ²`. -/
def chartDenom (u v : ℝ) : ℝ :=
  bumpPos u + bumpPos v + bumpPos (-u) + bumpPos (-v) + bumpPos (1 - 2 * (u ^ 2 + v ^ 2))

private theorem chartDenom_pos (u v : ℝ) : 0 < chartDenom u v := by
  unfold chartDenom
  have hnn : ∀ t, 0 ≤ bumpPos t := bumpPos_nonneg
  by_cases h1 : u ^ 2 + v ^ 2 ≤ 1 / 4
  · have h5 : 0 < bumpPos (1 - 2 * (u ^ 2 + v ^ 2)) := by
      rw [bumpPos_eq_one (by linarith)]; exact zero_lt_one
    linarith [hnn u, hnn v, hnn (-u), hnn (-v)]
  · push Not at h1
    have hcases : (1 / 4 : ℝ) < u ∨ (1 / 4 : ℝ) < -u ∨ (1 / 4 : ℝ) < v ∨ (1 / 4 : ℝ) < -v := by
      by_contra hall; push Not at hall
      rcases hall with ⟨hu1, hu2, hv1, hv2⟩
      have hu_sq : u ^ 2 ≤ 1 / 16 := by nlinarith
      have hv_sq : v ^ 2 ≤ 1 / 16 := by nlinarith
      linarith
    rcases hcases with h | h | h | h
    · linarith [bumpPos_pos h, hnn v, hnn (-u), hnn (-v), hnn (1 - 2 * (u ^ 2 + v ^ 2))]
    · linarith [bumpPos_pos h, hnn u, hnn v, hnn (-v), hnn (1 - 2 * (u ^ 2 + v ^ 2))]
    · linarith [bumpPos_pos h, hnn u, hnn (-u), hnn (-v), hnn (1 - 2 * (u ^ 2 + v ^ 2))]
    · linarith [bumpPos_pos h, hnn u, hnn v, hnn (-u), hnn (1 - 2 * (u ^ 2 + v ^ 2))]

private theorem contDiff_chartDenom :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => chartDenom p.1 p.2) := by
  unfold chartDenom
  refine ((((contDiff_bumpPos.comp contDiff_fst).add (contDiff_bumpPos.comp contDiff_snd)).add
    (contDiff_bumpPos.comp contDiff_fst.neg)).add (contDiff_bumpPos.comp contDiff_snd.neg)).add ?_
  exact contDiff_bumpPos.comp (contDiff_const.sub
    (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))

/-- Smooth 4-chart partition weight on `ℝ²`, summing to `1` on `S¹ = {u² + v² = 1}`. -/
def chartWeight (a : Fin 4) (u v : ℝ) : ℝ :=
  bumpPos (chartActive a u v) / chartDenom u v

private theorem contDiff_chartWeight (a : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => chartWeight a p.1 p.2) := by
  unfold chartWeight
  refine ContDiff.div ?_ contDiff_chartDenom (fun p => (chartDenom_pos p.1 p.2).ne')
  fin_cases a
  · exact contDiff_bumpPos.comp contDiff_fst
  · exact contDiff_bumpPos.comp contDiff_snd
  · exact contDiff_bumpPos.comp contDiff_fst.neg
  · exact contDiff_bumpPos.comp contDiff_snd.neg

private theorem chartWeight_eq_zero {a : Fin 4} {u v : ℝ} (h : chartActive a u v ≤ 1 / 4) :
    chartWeight a u v = 0 := by
  unfold chartWeight; rw [bumpPos_eq_zero h, zero_div]

private theorem sum_chartWeight_unit {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∑ a : Fin 4, chartWeight a u v = 1 := by
  rw [Fin.sum_univ_four]
  unfold chartWeight chartDenom chartActive
  dsimp only
  have h5 : bumpPos (1 - 2 * (u ^ 2 + v ^ 2)) = 0 := by
    rw [h]; exact bumpPos_eq_zero (by norm_num)
  have hd_pos : 0 < bumpPos u + bumpPos v + bumpPos (-u) + bumpPos (-v) +
      bumpPos (1 - 2 * (u ^ 2 + v ^ 2)) := chartDenom_pos u v
  rw [h5, add_zero] at hd_pos ⊢
  field_simp [hd_pos.ne']

/-- Local chart angle inverting `(cos(2π x), sin(2π x))` on `{chartActive a > 1/8}`. -/
def chartAngle (a : Fin 4) (u v : ℝ) : ℝ :=
  if chartActive a u v ≤ 1 / 8 then 0
  else
    match a with
    | ⟨0, _⟩ => Real.arctan (v / u) / (2 * Real.pi)
    | ⟨1, _⟩ => 1 / 4 - Real.arctan (u / v) / (2 * Real.pi)
    | ⟨2, _⟩ => 1 / 2 + Real.arctan (v / u) / (2 * Real.pi)
    | ⟨3, _⟩ => 3 / 4 - Real.arctan (u / v) / (2 * Real.pi)

private theorem contDiffAt_chartAngle (a : Fin 4) {u v : ℝ} (h : 1 / 8 < chartActive a u v) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => chartAngle a p.1 p.2) (u, v) := by
  have hopen : IsOpen {p : ℝ × ℝ | (1 / 8 : ℝ) < chartActive a p.1 p.2} :=
    isOpen_lt continuous_const (continuous_chartActive a)
  fin_cases a
  · have hne : u ≠ 0 := by change (1 / 8 : ℝ) < u at h; linarith
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => Real.arctan (p.2 / p.1) / (2 * Real.pi)) (u, v) :=
      ((Real.contDiff_arctan.contDiffAt.comp (u, v)
        (contDiffAt_snd.div contDiffAt_fst hne)).div_const _)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds h] with p hp
    unfold chartAngle; rw [ite_eq_right (not_le.mpr hp)]
  · have hne : v ≠ 0 := by change (1 / 8 : ℝ) < v at h; linarith
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => 1 / 4 - Real.arctan (p.1 / p.2) / (2 * Real.pi)) (u, v) :=
      contDiffAt_const.sub ((Real.contDiff_arctan.contDiffAt.comp (u, v)
        (contDiffAt_fst.div contDiffAt_snd hne)).div_const _)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds h] with p hp
    unfold chartAngle; rw [ite_eq_right (not_le.mpr hp)]
  · have hne : u ≠ 0 := by change (1 / 8 : ℝ) < -u at h; linarith
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => 1 / 2 + Real.arctan (p.2 / p.1) / (2 * Real.pi)) (u, v) :=
      contDiffAt_const.add ((Real.contDiff_arctan.contDiffAt.comp (u, v)
        (contDiffAt_snd.div contDiffAt_fst hne)).div_const _)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds h] with p hp
    unfold chartAngle; rw [ite_eq_right (not_le.mpr hp)]
  · have hne : v ≠ 0 := by change (1 / 8 : ℝ) < -v at h; linarith
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => 3 / 4 - Real.arctan (p.1 / p.2) / (2 * Real.pi)) (u, v) :=
      contDiffAt_const.sub ((Real.contDiff_arctan.contDiffAt.comp (u, v)
        (contDiffAt_fst.div contDiffAt_snd hne)).div_const _)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds h] with p hp
    unfold chartAngle; rw [ite_eq_right (not_le.mpr hp)]

private theorem arctan_sin_div_cos_sub_int (y : ℝ) (hcos : 0 < Real.cos (2 * Real.pi * y)) :
    ∃ k : ℤ, Real.arctan (Real.sin (2 * Real.pi * y) / Real.cos (2 * Real.pi * y)) /
      (2 * Real.pi) = y + (k : ℝ) := by
  set m : ℤ := Int.floor (y + 1 / 2)
  set θ : ℝ := 2 * Real.pi * (y - (m : ℝ))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm_le : (m : ℝ) ≤ y + 1 / 2 := Int.floor_le _
  have hm_lt : y + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hθ_lo : -Real.pi ≤ θ := by dsimp only [θ]; nlinarith
  have hθ_hi : θ < Real.pi := by dsimp only [θ]; nlinarith
  have hcos_eq : Real.cos θ = Real.cos (2 * Real.pi * y) := by
    have hsh : 2 * Real.pi * y = θ + (m : ℤ) * (2 * Real.pi) := by dsimp only [θ]; ring
    rw [hsh, Real.cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin θ = Real.sin (2 * Real.pi * y) := by
    have hsh : 2 * Real.pi * y = θ + (m : ℤ) * (2 * Real.pi) := by dsimp only [θ]; ring
    rw [hsh, Real.sin_add_int_mul_two_pi]
  have hθ_pos : -(Real.pi / 2) < θ := by
    by_contra hle; push Not at hle
    have hnp : Real.cos θ ≤ 0 := by
      have h1 : Real.cos (-θ) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      rwa [Real.cos_neg] at h1
    linarith [hcos_eq]
  have hθ_neg : θ < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hnp : Real.cos θ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)
    linarith [hcos_eq]
  refine ⟨-m, ?_⟩
  rw [← hsin_eq, ← hcos_eq, ← Real.tan_eq_sin_div_cos, Real.arctan_tan hθ_pos hθ_neg]
  dsimp only [θ]
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [h2pi]; push_cast; ring

private theorem chartAngle_eq_add_int (a : Fin 4) (x : ℝ)
    (h : 1 / 8 < chartActive a (Real.cos (2 * Real.pi * x)) (Real.sin (2 * Real.pi * x))) :
    ∃ k : ℤ, chartAngle a (Real.cos (2 * Real.pi * x)) (Real.sin (2 * Real.pi * x)) =
      x + (k : ℝ) := by
  unfold chartAngle
  rw [ite_eq_right (not_le.mpr h)]
  fin_cases a
  · simp only [chartActive] at h
    exact arctan_sin_div_cos_sub_int x (by linarith)
  · simp only [chartActive] at h
    have hcos : Real.cos (2 * Real.pi * (1 / 4 - x)) = Real.sin (2 * Real.pi * x) := by
      rw [show 2 * Real.pi * (1 / 4 - x) = Real.pi / 2 - 2 * Real.pi * x by ring,
        Real.cos_pi_div_two_sub]
    have hsin : Real.sin (2 * Real.pi * (1 / 4 - x)) = Real.cos (2 * Real.pi * x) := by
      rw [show 2 * Real.pi * (1 / 4 - x) = Real.pi / 2 - 2 * Real.pi * x by ring,
        Real.sin_pi_div_two_sub]
    obtain ⟨k, hk⟩ := arctan_sin_div_cos_sub_int (1 / 4 - x) (by rw [hcos]; linarith)
    rw [hcos, hsin] at hk
    refine ⟨-k, ?_⟩; dsimp only; rw [hk]; push_cast; ring
  · simp only [chartActive] at h
    have hcos : Real.cos (2 * Real.pi * (x - 1 / 2)) = -Real.cos (2 * Real.pi * x) := by
      rw [show 2 * Real.pi * (x - 1 / 2) = 2 * Real.pi * x - Real.pi by ring, Real.cos_sub_pi]
    have hsin : Real.sin (2 * Real.pi * (x - 1 / 2)) = -Real.sin (2 * Real.pi * x) := by
      rw [show 2 * Real.pi * (x - 1 / 2) = 2 * Real.pi * x - Real.pi by ring, Real.sin_sub_pi]
    obtain ⟨k, hk⟩ := arctan_sin_div_cos_sub_int (x - 1 / 2) (by rw [hcos]; linarith)
    rw [hcos, hsin, neg_div_neg_eq] at hk
    refine ⟨k, ?_⟩; dsimp only; rw [hk]; ring
  · simp only [chartActive] at h
    have hcos : Real.cos (2 * Real.pi * (3 / 4 - x)) = -Real.sin (2 * Real.pi * x) := by
      rw [show 2 * Real.pi * (3 / 4 - x) = (Real.pi / 2 - 2 * Real.pi * x) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two_sub]
    have hsin : Real.sin (2 * Real.pi * (3 / 4 - x)) = -Real.cos (2 * Real.pi * x) := by
      rw [show 2 * Real.pi * (3 / 4 - x) = (Real.pi / 2 - 2 * Real.pi * x) + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two_sub]
    obtain ⟨k, hk⟩ := arctan_sin_div_cos_sub_int (3 / 4 - x) (by rw [hcos]; linarith)
    rw [hcos, hsin, neg_div_neg_eq] at hk
    refine ⟨-k, ?_⟩; dsimp only; rw [hk]; push_cast; ring

/-- Coordinate index of `cos(2π x_i)` inside `Fin (2 * n + D)`. -/
def idxCos {n D : ℕ} (i : Fin n) : Fin (2 * n + D) := ⟨2 * i.1, by omega⟩

/-- Coordinate index of `sin(2π x_i)` inside `Fin (2 * n + D)`. -/
def idxSin {n D : ℕ} (i : Fin n) : Fin (2 * n + D) := ⟨2 * i.1 + 1, by omega⟩

/-- Coordinate index of `y_ℓ` inside `Fin (2 * n + D)`. -/
def idxFiber {n D : ℕ} (ℓ : Fin D) : Fin (2 * n + D) := ⟨2 * n + ℓ.1, by omega⟩

/-- Augmented torus-plus-fiber evaluation vector `(cos(2π x), sin(2π x), y) ∈ ℝ^{2n + D}`. -/
def liftArg {n D : ℕ} (x : Fin n → ℝ) (y : Fin D → ℝ) : Fin (2 * n + D) → ℝ := fun idx =>
  if h : idx.1 < 2 * n then
    if idx.1 % 2 = 0 then Real.cos (2 * Real.pi * x ⟨idx.1 / 2, by omega⟩)
    else Real.sin (2 * Real.pi * x ⟨idx.1 / 2, by omega⟩)
  else y ⟨idx.1 - 2 * n, by omega⟩

theorem liftArg_idxCos {n D : ℕ} (x : Fin n → ℝ) (y : Fin D → ℝ) (i : Fin n) :
    liftArg x y (idxCos i) = Real.cos (2 * Real.pi * x i) := by
  unfold liftArg idxCos
  have h1 : 2 * i.1 < 2 * n := by omega
  have h2 : (2 * i.1) % 2 = 0 := by omega
  simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
  exact congrArg (fun t => Real.cos (2 * Real.pi * x t)) (Fin.ext (by simp))

theorem liftArg_idxSin {n D : ℕ} (x : Fin n → ℝ) (y : Fin D → ℝ) (i : Fin n) :
    liftArg x y (idxSin i) = Real.sin (2 * Real.pi * x i) := by
  unfold liftArg idxSin
  have h1 : 2 * i.1 + 1 < 2 * n := by omega
  have h2 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
  exact congrArg (fun t => Real.sin (2 * Real.pi * x t)) (Fin.ext (by dsimp only; omega))

theorem liftArg_idxFiber {n D : ℕ} (x : Fin n → ℝ) (y : Fin D → ℝ) (ℓ : Fin D) :
    liftArg x y (idxFiber ℓ) = y ℓ := by
  unfold liftArg idxFiber
  have h1 : ¬(2 * n + ℓ.1 < 2 * n) := by omega
  simp only [h1, ↓reduceDIte]
  congr 1; ext; simp

/-- Smooth global lift `F_lift : ℝ^{2n + D} → ℝ` of any `ℤⁿ`-periodic `f : ℝⁿ × ℝ^D → ℝ`. -/
def periodicLift {n D : ℕ} (f : (Fin n → ℝ) → (Fin D → ℝ) → ℝ) :
    (Fin (2 * n + D) → ℝ) → ℝ := fun z =>
  ∑ σ : Fin n → Fin 4,
    (∏ i : Fin n, chartWeight (σ i) (z (idxCos i)) (z (idxSin i))) *
      f (fun i => chartAngle (σ i) (z (idxCos i)) (z (idxSin i))) (fun ℓ => z (idxFiber ℓ))

theorem contDiff_periodicLift {n D : ℕ} {f : (Fin n → ℝ) → (Fin D → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin D → ℝ) => f p.1 p.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicLift f) := by
  unfold periodicLift
  refine ContDiff.sum fun σ _ => ?_
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hall : ∀ i : Fin n, 1 / 8 < chartActive (σ i) (z (idxCos i)) (z (idxSin i))
  · have hw : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : Fin (2 * n + D) → ℝ =>
          ∏ i : Fin n, chartWeight (σ i) (w (idxCos i)) (w (idxSin i))) z := by
      have hprod : (fun w : Fin (2 * n + D) → ℝ =>
          ∏ i : Fin n, chartWeight (σ i) (w (idxCos i)) (w (idxSin i))) =
          (∏ i : Fin n, fun w : Fin (2 * n + D) → ℝ =>
            chartWeight (σ i) (w (idxCos i)) (w (idxSin i))) := by
        ext w; simp [Finset.prod_apply]
      rw [hprod]
      refine Finset.prod_induction _ (fun g => ContDiffAt ℝ (⊤ : ℕ∞) g z)
        (fun _ _ ha hb => ha.mul hb) contDiffAt_const fun i _ => ?_
      exact (contDiff_chartWeight (σ i)).contDiffAt.comp z
        ((contDiff_apply ℝ (fun _ : Fin (2 * n + D) => ℝ) (idxCos i)).contDiffAt.prodMk
          (contDiff_apply ℝ (fun _ : Fin (2 * n + D) => ℝ) (idxSin i)).contDiffAt)
    have harg1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : Fin (2 * n + D) → ℝ =>
          fun i : Fin n => chartAngle (σ i) (w (idxCos i)) (w (idxSin i))) z :=
      contDiffAt_pi.mpr fun i =>
        (contDiffAt_chartAngle (σ i) (hall i)).comp z
          ((contDiff_apply ℝ (fun _ : Fin (2 * n + D) => ℝ) (idxCos i)).contDiffAt.prodMk
            (contDiff_apply ℝ (fun _ : Fin (2 * n + D) => ℝ) (idxSin i)).contDiffAt)
    have harg2 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : Fin (2 * n + D) → ℝ => fun ℓ : Fin D => w (idxFiber ℓ)) z :=
      contDiffAt_pi.mpr fun ℓ =>
        (contDiff_apply ℝ (fun _ : Fin (2 * n + D) => ℝ) (idxFiber ℓ)).contDiffAt
    exact hw.mul (hf.contDiffAt.comp z (harg1.prodMk harg2))
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hc : Continuous (fun w : Fin (2 * n + D) → ℝ => (w (idxCos i₀), w (idxSin i₀))) :=
      (continuous_apply (idxCos i₀)).prodMk (continuous_apply (idxSin i₀))
    have hopen : IsOpen {w : Fin (2 * n + D) → ℝ |
        chartActive (σ i₀) (w (idxCos i₀)) (w (idxSin i₀)) < 1 / 4} :=
      isOpen_lt ((continuous_chartActive (σ i₀)).comp hc) continuous_const
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by linarith : chartActive (σ i₀) (z (idxCos i₀))
      (z (idxSin i₀)) < 1 / 4)] with w hw
    have hw0 : chartWeight (σ i₀) (w (idxCos i₀)) (w (idxSin i₀)) = 0 :=
      chartWeight_eq_zero hw.le
    have hprod0 : (∏ i : Fin n, chartWeight (σ i) (w (idxCos i)) (w (idxSin i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hw0
    simp [hprod0]

theorem periodicLift_liftArg {n D : ℕ} {f : (Fin n → ℝ) → (Fin D → ℝ) → ℝ}
    (hper : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin D → ℝ),
      f (fun i => x i + (m i : ℝ)) y = f x y)
    (x : Fin n → ℝ) (y : Fin D → ℝ) :
    periodicLift f (liftArg x y) = f x y := by
  unfold periodicLift
  have hterm : ∀ σ : Fin n → Fin 4,
      (∏ i : Fin n, chartWeight (σ i) (liftArg x y (idxCos i)) (liftArg x y (idxSin i))) *
        f (fun i => chartAngle (σ i) (liftArg x y (idxCos i)) (liftArg x y (idxSin i)))
          (fun ℓ => liftArg x y (idxFiber ℓ)) =
      (∏ i : Fin n, chartWeight (σ i) (Real.cos (2 * Real.pi * x i))
        (Real.sin (2 * Real.pi * x i))) * f x y := fun σ => by
    simp_rw [liftArg_idxCos, liftArg_idxSin, liftArg_idxFiber]
    by_cases hall : ∀ i : Fin n, 1 / 4 < chartActive (σ i) (Real.cos (2 * Real.pi * x i))
        (Real.sin (2 * Real.pi * x i))
    · congr 1
      have hex : ∀ i : Fin n, ∃ k : ℤ,
          chartAngle (σ i) (Real.cos (2 * Real.pi * x i)) (Real.sin (2 * Real.pi * x i)) =
            x i + (k : ℝ) := fun i => chartAngle_eq_add_int (σ i) (x i) (by linarith [hall i])
      choose m hm using hex
      have heq : (fun i => chartAngle (σ i) (Real.cos (2 * Real.pi * x i))
          (Real.sin (2 * Real.pi * x i))) = fun i => x i + (m i : ℝ) := funext hm
      rw [heq, hper x m y]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hprod0 : (∏ i : Fin n, chartWeight (σ i) (Real.cos (2 * Real.pi * x i))
          (Real.sin (2 * Real.pi * x i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (chartWeight_eq_zero hi₀)
      simp [hprod0]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i a => chartWeight a (Real.cos (2 * Real.pi * x i))
    (Real.sin (2 * Real.pi * x i)))]
  have h1 : ∀ i : Fin n, ∑ a : Fin 4, chartWeight a (Real.cos (2 * Real.pi * x i))
      (Real.sin (2 * Real.pi * x i)) = 1 := fun i =>
    sum_chartWeight_unit (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _)
  simp [h1]

theorem partialCoord_periodicLift_eq {n D : ℕ} {f : (Fin n → ℝ) → (Fin D → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin D → ℝ) => f p.1 p.2))
    (hper : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin D → ℝ),
      f (fun i => x i + (m i : ℝ)) y = f x y)
    (x : Fin n → ℝ) (y : Fin D → ℝ) (ℓ : Fin D) :
    partialCoord (idxFiber ℓ) (periodicLift f) (liftArg x y) = partialCoord ℓ (f x) y := by
  have hcurve : (fun t : ℝ => periodicLift f (liftArg x y + t • Pi.single (idxFiber ℓ) (1 : ℝ))) =
      fun t : ℝ => f x (y + t • Pi.single ℓ (1 : ℝ)) := funext fun t => by
    have harg : liftArg x y + t • Pi.single (idxFiber ℓ) (1 : ℝ) =
        liftArg x (y + t • Pi.single ℓ (1 : ℝ)) := by
      ext idx
      by_cases h : idx.1 < 2 * n
      · have hne : idx ≠ idxFiber ℓ := fun hEq => by
          have : idx.1 = 2 * n + ℓ.1 := congrArg Fin.val hEq; omega
        simp [liftArg, h, Pi.single_eq_of_ne hne]
      · have hidx : idx = idxFiber ⟨idx.1 - 2 * n, by omega⟩ := by ext; simp [idxFiber]; omega
        rw [hidx, Pi.add_apply, Pi.smul_apply, liftArg_idxFiber, liftArg_idxFiber, Pi.add_apply,
          Pi.smul_apply]
        by_cases hEq : (⟨idx.1 - 2 * n, by omega⟩ : Fin D) = ℓ
        · subst hEq; simp
        · have hne : idxFiber (n := n) ⟨idx.1 - 2 * n, by omega⟩ ≠ idxFiber ℓ := fun hE =>
            hEq (by ext; have := congrArg Fin.val hE; simp [idxFiber] at this; omega)
          simp [Pi.single_eq_of_ne hEq, Pi.single_eq_of_ne hne]
    rw [harg, periodicLift_liftArg hper]
  have h1 : HasDerivAt
      (fun t : ℝ => periodicLift f (liftArg x y + t • Pi.single (idxFiber ℓ) (1 : ℝ)))
      (partialCoord (idxFiber ℓ) (periodicLift f) (liftArg x y)) 0 := by
    have hF : HasFDerivAt (periodicLift f) (fderiv ℝ (periodicLift f) (liftArg x y))
        (liftArg x y + (0 : ℝ) • Pi.single (idxFiber ℓ) (1 : ℝ)) := by
      simpa using (((contDiff_periodicLift hf).differentiable (by simp)).differentiableAt
        (x := liftArg x y)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => liftArg x y + t • Pi.single (idxFiber ℓ) (1 : ℝ))
        (Pi.single (idxFiber ℓ) (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (idxFiber ℓ) (1 : ℝ))
        |>.const_add (liftArg x y)
    have hcomp := hF.comp_hasDerivAt 0 hline
    exact hcomp
  have h2 : HasDerivAt (fun t : ℝ => f x (y + t • Pi.single ℓ (1 : ℝ)))
      (partialCoord ℓ (f x) y) 0 := by
    have hfx : ContDiff ℝ (⊤ : ℕ∞) (f x) := hf.comp (contDiff_const.prodMk contDiff_id)
    have hF : HasFDerivAt (f x) (fderiv ℝ (f x) y) (y + (0 : ℝ) • Pi.single ℓ (1 : ℝ)) := by
      simpa using ((hfx.differentiable (by simp)).differentiableAt (x := y)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => y + t • Pi.single ℓ (1 : ℝ))
        (Pi.single ℓ (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single ℓ (1 : ℝ)) |>.const_add y
    have hcomp := hF.comp_hasDerivAt 0 hline
    exact hcomp
  rw [hcurve] at h1
  exact h1.unique h2

/-! ### 2. Smoothness equivalence `SmoothPeriodic n ↔ ∀ t, MemBesov t p q` -/

/-- Every smooth periodic function belongs to `B^s_{p, q}(𝕋ⁿ)` for all `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`. -/
theorem memBesov_smoothToDist {n : ℕ} (φ : SmoothPeriodic n) (s : ℝ)
    {p q : ℝ≥0∞} (_hp : 1 ≤ p) (hq : 1 ≤ q) :
    MemBesov s p q (smoothToDist n φ) := by
  let k : ℕ := Nat.floor (max 0 s) + 1
  have hs_lt : s < (k : ℝ) := by
    have h1 := Nat.lt_floor_add_one (max 0 s)
    have h2 : s ≤ max 0 s := le_max_right 0 s
    push_cast [k]; linarith
  have htop : MemBesov (k : ℝ) ∞ ∞ (smoothToDist n φ) :=
    (besovNorm_le_sobolevInfNorm n k (smoothToDist n φ)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sobolevInfNorm_smoothToDist_lt_top k φ))
  have hs_top : MemBesov s ∞ q (smoothToDist n φ) :=
    (besovNorm_lt_s hs_lt ∞ le_top hq (smoothToDist n φ)).trans_lt
      (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) htop)
  exact (besovNorm_mono_p s (le_top : p ≤ ∞) q (smoothToDist n φ)).trans_lt hs_top

/-- **Sobolev/Besov smoothness criterion:** if `u ∈ B^t_{p, q}(𝕋ⁿ)` for every `t ∈ ℝ`, then `u`
is represented by a `C^∞` periodic function `φ : SmoothPeriodic n`. -/
theorem exists_smoothPeriodic_of_forall_memBesov {n : ℕ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u : PeriodicDist n} (hu : ∀ t : ℝ, MemBesov t p q u) :
    ∃ φ : SmoothPeriodic n, smoothToDist n φ = u := by
  have hdecay : ∀ N : ℕ, ∃ C : ℝ, ∀ m : Freq n,
      (freqBracket m) ^ N * ‖PeriodicDist.fourierCoeff n u m‖ ≤ C := fun N => by
    have h1inf : MemBesov ((N : ℝ) + 1) 1 ∞ u :=
      ((besovNorm_mono_q ((N : ℝ) + 1) 1 hq le_top u).trans
        (besovNorm_mono_p ((N : ℝ) + 1) hp q u)).trans_lt (hu ((N : ℝ) + 1))
    set B : ℝ := (besovNorm ((N : ℝ) + 1) 1 ∞ u).toReal
    have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
    refine ⟨3 * ((6 : ℝ) ^ N * 2) * B, fun m => ?_⟩
    set J : ℕ := Nat.ceil (2 * ‖freqToEuc m‖) + 3
    have hlow1 : (lpLowSmooth (J : ℤ) u).fourierCoeff m = PeriodicDist.fourierCoeff n u m := by
      rw [fourierCoeff_lpLowSmooth]
      have hdb : dyadicLowBump (J : ℤ) (freqToEuc m) = 1 := by
        unfold dyadicLowBump
        simp only [show ¬((J : ℤ) ≤ -1) by omega, ↓reduceIte]
        refine chi_eq_one_of_norm_le ?_
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, zpow_natCast,
          inv_mul_le_iff₀ (by positivity)]
        have hc : 2 * ‖freqToEuc m‖ ≤ (Nat.ceil (2 * ‖freqToEuc m‖) : ℝ) := Nat.le_ceil _
        have h2 : (J : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast Nat.lt_two_pow_self.le
        have hJ : (J : ℝ) = (Nat.ceil (2 * ‖freqToEuc m‖) : ℝ) + 3 := by push_cast [J]; rfl
        linarith
      rw [hdb, Complex.ofReal_one, one_mul]
    rw [← hlow1, lpLowSmooth_eq_sum J, finset_sum_fourierCoeff]
    -- Each nonzero shell `j` around `freqToEuc m` has `freqBracket m ≤ 6 * 2^j` and at most
    -- 3 shells can be nonzero.
    let S_m : Finset ℤ := (Finset.Ico (-1 : ℤ) (J : ℤ)).filter
      (fun j => dyadicBump j (freqToEuc m) ≠ 0)
    have hfilt : ∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ), (lpBlockSmooth j u).fourierCoeff m =
        ∑ j ∈ S_m, (lpBlockSmooth j u).fourierCoeff m :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => by
        simp only [Finset.mem_filter, hj, true_and, not_not] at hnot
        rw [fourierCoeff_lpBlockSmooth, hnot]; simp).symm
    rw [hfilt]
    have hterm : ∀ j ∈ S_m,
        (freqBracket m) ^ N * ‖(lpBlockSmooth j u).fourierCoeff m‖ ≤ ((6 : ℝ) ^ N * 2) * B := by
      intro j hj
      have hj1 : -1 ≤ j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
      have hne : dyadicBump j (freqToEuc m) ≠ 0 := (Finset.mem_filter.mp hj).2
      have hbr_le : freqBracket m ≤ 6 * (2 : ℝ) ^ j := by
        have hnorm_le : ‖freqToEuc m‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
          by_cases hj0 : j = -1
          · subst hj0
            by_contra hgt; push Not at hgt
            apply hne; unfold dyadicBump; simp only [show ¬((-1 : ℤ) < -1) by omega, ↓reduceIte]
            exact chi_eq_zero_of_norm_ge (by norm_num at hgt ⊢; linarith)
          · by_contra hgt; push Not at hgt
            exact hne (dyadicBump_eq_zero_of_norm_ge (by omega) (le_of_lt hgt))
        have h2j_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ j := by
          have : (2 : ℝ) ^ (-1 : ℤ) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two hj1
          norm_num at this; exact this
        have hbr : freqBracket m ≤ 1 + ‖freqToEuc m‖ := by
          unfold freqBracket
          have hfn : freqNormSq m = ‖freqToEuc m‖ ^ 2 := by
            rw [← freqNorm_eq_norm_freqToEuc, freqNorm, Real.sq_sqrt (freqNormSq_nonneg m)]
          rw [hfn]
          have hsq : 1 + ‖freqToEuc m‖ ^ 2 ≤ (1 + ‖freqToEuc m‖) ^ 2 := by
            nlinarith [norm_nonneg (freqToEuc m)]
          calc Real.sqrt (1 + ‖freqToEuc m‖ ^ 2)
              ≤ Real.sqrt ((1 + ‖freqToEuc m‖) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 1 + ‖freqToEuc m‖ := Real.sqrt_sq (by linarith [norm_nonneg (freqToEuc m)])
        linarith
      have hfc_le : ‖(lpBlockSmooth j u).fourierCoeff m‖ ≤
          (2 : ℝ) ^ (-(j : ℝ) * ((N : ℝ) + 1)) * B := by
        have hL1 : ‖(lpBlockSmooth j u).fourierCoeff m‖ ≤
            (eLpNorm (lpBlockFun j u) 1 (torusMeasure n)).toReal := by
          change ‖(lpBlockSmooth j u).fourierCoeff m‖ ≤
            (eLpNorm ((lpBlockSmooth j u).onTorus : Torus n → ℂ) 1 (torusMeasure n)).toReal
          rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm
            (lpBlockSmooth j u).onTorus.continuous.aestronglyMeasurable]
          exact norm_torusFourierCoeff_le_integral n _ m
        have hw := dyadicWeight_mul_le_besovSeqNorm (s := (N : ℝ) + 1) (q := ∞) le_top
          (fun i => eLpNorm (lpBlockFun i u) 1 (torusMeasure n)) j
        rw [dyadicWeight_of_ge hj1] at hw
        have htr := ENNReal.toReal_mono h1inf.ne hw
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
        have hpos : 0 < (2 : ℝ) ^ ((j : ℝ) * ((N : ℝ) + 1)) := by positivity
        have hinv : (2 : ℝ) ^ (-(j : ℝ) * ((N : ℝ) + 1)) =
            ((2 : ℝ) ^ ((j : ℝ) * ((N : ℝ) + 1)))⁻¹ := by
          rw [← Real.rpow_neg zero_le_two]; congr 1; ring
        refine hL1.trans ?_
        rw [hinv, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]; exact htr
      have hpow_le : (freqBracket m) ^ N * (2 : ℝ) ^ (-(j : ℝ) * ((N : ℝ) + 1)) ≤
          (6 : ℝ) ^ N * 2 := by
        have hbrN : (freqBracket m) ^ N ≤ (6 : ℝ) ^ N * ((2 : ℝ) ^ j) ^ N := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hbr_le N
        have h2jN : ((2 : ℝ) ^ j) ^ N * (2 : ℝ) ^ (-(j : ℝ) * ((N : ℝ) + 1)) =
            (2 : ℝ) ^ (-(j : ℝ)) := by
          rw [← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add two_pos]
          congr 1; ring
        have h2neg : (2 : ℝ) ^ (-(j : ℝ)) ≤ 2 := by
          have hj_le : -(j : ℝ) ≤ 1 := by
            have : (-1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
            linarith
          exact (Real.rpow_le_rpow_of_exponent_le one_le_two hj_le).trans_eq (Real.rpow_one 2)
        calc (freqBracket m) ^ N * (2 : ℝ) ^ (-(j : ℝ) * ((N : ℝ) + 1))
            ≤ ((6 : ℝ) ^ N * ((2 : ℝ) ^ j) ^ N) * (2 : ℝ) ^ (-(j : ℝ) * ((N : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hbrN (by positivity)
          _ = (6 : ℝ) ^ N * (((2 : ℝ) ^ j) ^ N * (2 : ℝ) ^ (-(j : ℝ) * ((N : ℝ) + 1))) := by ring
          _ = (6 : ℝ) ^ N * (2 : ℝ) ^ (-(j : ℝ)) := by rw [h2jN]
          _ ≤ (6 : ℝ) ^ N * 2 := mul_le_mul_of_nonneg_left h2neg (by positivity)
      calc (freqBracket m) ^ N * ‖(lpBlockSmooth j u).fourierCoeff m‖
          ≤ (freqBracket m) ^ N * ((2 : ℝ) ^ (-(j : ℝ) * ((N : ℝ) + 1)) * B) :=
            mul_le_mul_of_nonneg_left hfc_le (pow_nonneg (Real.sqrt_nonneg _) N)
        _ = ((freqBracket m) ^ N * (2 : ℝ) ^ (-(j : ℝ) * ((N : ℝ) + 1))) * B := by ring
        _ ≤ ((6 : ℝ) ^ N * 2) * B := mul_le_mul_of_nonneg_right hpow_le hB0
    have hcard : S_m.card ≤ 3 := by
      by_cases hemp : S_m.Nonempty
      · obtain ⟨j₀, hj₀, hmin⟩ := S_m.exists_min_image id hemp
        have hsub : S_m ⊆ Finset.Icc j₀ (j₀ + 2) := fun j hj => by
          rw [Finset.mem_Icc]
          refine ⟨hmin j hj, ?_⟩
          by_contra hgt; push Not at hgt
          have hj₀_ge : -1 ≤ j₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₀).1).1
          have hne₀ : dyadicBump j₀ (freqToEuc m) ≠ 0 := (Finset.mem_filter.mp hj₀).2
          have hne : dyadicBump j (freqToEuc m) ≠ 0 := (Finset.mem_filter.mp hj).2
          have hhi : ‖freqToEuc m‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j₀ := by
            by_cases h0 : j₀ = -1
            · subst h0; by_contra hlt; push Not at hlt
              apply hne₀; unfold dyadicBump; simp only [show ¬((-1 : ℤ) < -1) by omega, ↓reduceIte]
              exact chi_eq_zero_of_norm_ge (by norm_num at hlt ⊢; linarith)
            · by_contra hlt; push Not at hlt
              exact hne₀ (dyadicBump_eq_zero_of_norm_ge (by omega) (le_of_lt hlt))
          have hlo : (3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc m‖ := by
            by_contra hlt; push Not at hlt
            exact hne (dyadicBump_eq_zero_of_norm_le (by omega) (le_of_lt hlt))
          have h2le : (2 : ℝ) ^ (j₀ + 3) ≤ (2 : ℝ) ^ j :=
            zpow_le_zpow_right₀ one_le_two (by omega)
          have h2mul : (2 : ℝ) ^ (j₀ + 3) = 8 * (2 : ℝ) ^ j₀ := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ j₀ := zpow_pos two_pos j₀
          linarith
        calc S_m.card ≤ (Finset.Icc j₀ (j₀ + 2)).card := Finset.card_le_card hsub
          _ = 3 := by simp only [Int.card_Icc]; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
    calc (freqBracket m) ^ N * ‖∑ j ∈ S_m, (lpBlockSmooth j u).fourierCoeff m‖
        ≤ (freqBracket m) ^ N * ∑ j ∈ S_m, ‖(lpBlockSmooth j u).fourierCoeff m‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (Real.sqrt_nonneg _) N)
      _ = ∑ j ∈ S_m, (freqBracket m) ^ N * ‖(lpBlockSmooth j u).fourierCoeff m‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _ ∈ S_m, ((6 : ℝ) ^ N * 2) * B := Finset.sum_le_sum hterm
      _ = (S_m.card : ℝ) * (((6 : ℝ) ^ N * 2) * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (((6 : ℝ) ^ N * 2) * B) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by positivity) hB0)
      _ = 3 * ((6 : ℝ) ^ N * 2) * B := by ring
  let c : SchwSeq n := ⟨PeriodicDist.fourierCoeff n u, hdecay⟩
  refine ⟨schwToSmooth n c, ?_⟩
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (smoothToDist n (schwToSmooth n c)) m =
    PeriodicDist.fourierCoeff n u m
  rw [fourierCoeff_smoothToDist]
  exact congrArg (fun s : SchwSeq n => s.toFun m) (smoothToSchw_schwToSmooth n c)

/-! ### 3. Real 2nd-order jets, nonlinear PDE operator, and elliptic linearized symbol -/

/-- Reality predicate on periodic distributions (`ū = u`, equivalently `û(-m) = conj(û(m))`). -/
def IsRealDist {n : ℕ} (u : PeriodicDist n) : Prop :=
  distConj u = u

theorem isRealDist_distDeriv {n : ℕ} {u : PeriodicDist n} (hu : IsRealDist u)
    (α : MultiIndex n) : IsRealDist (PeriodicDist.distDeriv α u) := by
  unfold IsRealDist at hu ⊢
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (distConj (PeriodicDist.distDeriv α u)) m =
    PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv α u) m
  rw [fourierCoeff_distConj, PeriodicDist.fourierCoeff_distDeriv,
    PeriodicDist.fourierCoeff_distDeriv, Complex.star_def, map_mul]
  have hu_fc : (starRingEnd ℂ) (PeriodicDist.fourierCoeff n u (-m)) =
      PeriodicDist.fourierCoeff n u m := by
    have h := congrArg (fun d => PeriodicDist.fourierCoeff n d m) hu
    rwa [fourierCoeff_distConj, Complex.star_def] at h
  rw [hu_fc]
  congr 1
  unfold fourierDerivSymbol
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [Pi.neg_apply, Int.cast_neg, map_neg, map_intCast, map_ofNat]
  ring

/-- Dimension `1 + n + n * n` of the 2-jet `(u, ∇u, D²u)` in `n` spatial variables. -/
def jetDim (n : ℕ) : ℕ := 1 + n + n * n

/-- Index of `u` inside `Fin (jetDim n)`. -/
def idxVal (n : ℕ) : Fin (jetDim n) := ⟨0, by unfold jetDim; omega⟩

/-- Index of `∂_j u` inside `Fin (jetDim n)`. -/
def idxGrad {n : ℕ} (j : Fin n) : Fin (jetDim n) := ⟨1 + j.1, by unfold jetDim; omega⟩

/-- Index of `∂_j ∂_k u` inside `Fin (jetDim n)`. -/
def idxHess {n : ℕ} (j k : Fin n) : Fin (jetDim n) :=
  ⟨1 + n + j.1 * n + k.1, by
    unfold jetDim
    have h1 : j.1 * n + k.1 < n * n := by
      calc j.1 * n + k.1 < j.1 * n + n := Nat.add_lt_add_left k.2 _
        _ = (j.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n j.2
    omega⟩

/-- Pack `F(x, z, q, p)` into `(Fin n → ℝ) → (Fin (jetDim n) → ℝ) → ℝ`. -/
def packNonlinear2 {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → (Fin (jetDim n) → ℝ) → ℝ := fun x y =>
  F x (y (idxVal n)) (fun j => y (idxGrad j)) (fun j k => y (idxHess j k))

/-- Extract a real-valued `C(𝕋ⁿ, ℝ)` representative of any real distribution `v ∈ B^r_{∞, ∞}`
(`r > 0`, `r ∉ ℕ`). -/
def realContinuousOfMemBesov {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hnot : ∀ k : ℕ, r ≠ (k : ℝ)) {v : PeriodicDist n} (_hv_real : IsRealDist v)
    (hv_mem : MemBesov r ∞ ∞ v) : C(Torus n, ℝ) :=
  let vM : MetivierSpace n r := ⟨v, by rwa [metivierNorm_of_not_nat hnot]⟩
  let vC : C(Torus n, ℂ) := metivierToContinuous n hr vM
  ⟨fun t => (vC t).re, Complex.continuous_re.comp vC.continuous⟩

theorem continuousToDist_realContinuous {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hnot : ∀ k : ℕ, r ≠ (k : ℝ)) {v : PeriodicDist n} (hv_real : IsRealDist v)
    (hv_mem : MemBesov r ∞ ∞ v) :
    continuousToDist n ⟨fun t => (realContinuousOfMemBesov hr hnot hv_real hv_mem t : ℂ),
      Complex.continuous_ofReal.comp (realContinuousOfMemBesov hr hnot hv_real hv_mem).continuous⟩ =
      v := by
  let vM : MetivierSpace n r := ⟨v, by rwa [metivierNorm_of_not_nat hnot]⟩
  let vC : C(Torus n, ℂ) := metivierToContinuous n hr vM
  have hconj : (⟨fun t => (starRingEnd ℂ) (vC t), continuous_star.comp vC.continuous⟩ :
      C(Torus n, ℂ)) = vC := by
    apply continuousToDist_injective n
    rw [continuousToDist_metivierToContinuous hr vM]
    change _ = v
    rw [← hv_real]
    change _ = distConj vM.toDist
    rw [← continuousToDist_metivierToContinuous hr vM]
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
      PeriodicDist.fourierCoeff n (distConj (continuousToDist n vC)) m
    rw [fourierCoeff_distConj, fourierCoeff_continuousToDist, fourierCoeff_continuousToDist]
    unfold torusFourierCoeff
    change _ = (starRingEnd ℂ)
      (∫ t : Torus n, UnitAddTorus.mFourier (- -m) t • vC t ∂torusMeasure n)
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ContinuousMap.coe_mk, smul_eq_mul, map_mul, neg_neg]
    congr 1; simp [UnitAddTorus.mFourier, fourier_apply]
  have hre : ∀ t : Torus n, ((vC t).re : ℂ) = vC t := fun t => by
    have ht := congrArg (fun f : C(Torus n, ℂ) => f t) hconj
    change (starRingEnd ℂ) (vC t) = vC t at ht
    exact Complex.ext rfl (by
      have him := congrArg Complex.im ht
      simp only [Complex.conj_im] at him
      simp only [Complex.ofReal_im]; linarith)
  have hCeq : (⟨fun t => (realContinuousOfMemBesov hr hnot hv_real hv_mem t : ℂ),
      Complex.continuous_ofReal.comp (realContinuousOfMemBesov hr hnot hv_real hv_mem).continuous⟩ :
      C(Torus n, ℂ)) = vC := by
    ext t; exact hre t
  rw [hCeq, continuousToDist_metivierToContinuous hr vM]

/-- Helper: `u ∈ B^s_{p, q} ⇒ ∂_j u ∈ B^{s - 1}_{p, q}` and `∂_j ∂_k u ∈ B^{s - 2}_{p, q}`. -/
theorem memBesov_distDeriv_one {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u : PeriodicDist n} (hu : MemBesov s p q u) (j : Fin n) :
    MemBesov (s - 1) p q (PeriodicDist.distDeriv (Pi.single j 1) u) := by
  obtain ⟨_, C, _, _, hC⟩ := besovNorm_succ_equiv_deriv n s hp hq
  have h1 := (hC u).2
  have hle : besovNorm (s - 1) p q (PeriodicDist.distDeriv (Pi.single j 1) u) ≤
      besovNorm (s - 1) p q u +
        ∑ i : Fin n, besovNorm (s - 1) p q (PeriodicDist.distDeriv (Pi.single i 1) u) :=
    (Finset.single_le_sum
      (f := fun i => besovNorm (s - 1) p q (PeriodicDist.distDeriv (Pi.single i 1) u))
      (fun _ _ => bot_le) (Finset.mem_univ j)).trans (le_add_left le_rfl)
  exact (hle.trans h1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu)

theorem memBesov_distDeriv_two {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u : PeriodicDist n} (hu : MemBesov s p q u) (j k : Fin n) :
    MemBesov (s - 2) p q (PeriodicDist.distDeriv (Pi.single j 1 + Pi.single k 1) u) := by
  have h1 := memBesov_distDeriv_one hp hq hu k
  have h2 := memBesov_distDeriv_one hp hq h1 j
  have hcomp : PeriodicDist.distDeriv (Pi.single j 1) (PeriodicDist.distDeriv (Pi.single k 1) u) =
      PeriodicDist.distDeriv (Pi.single j 1 + Pi.single k 1) u := by
    rw [distDeriv_comp]
  rw [hcomp, show s - 1 - 1 = s - 2 by ring] at h2
  exact h2

/-- Real-valued `L^∞` function from a continuous real function on `𝕋ⁿ`. -/
def continuousRealToLp {n : ℕ} (f : C(Torus n, ℝ)) : Lp ℝ ∞ (torusMeasure n) :=
  (f.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).toLp (f : Torus n → ℝ)

theorem realLpToDist_continuousRealToLp {n : ℕ} (f : C(Torus n, ℝ)) :
    realLpToDist (continuousRealToLp f) =
      continuousToDist n ⟨fun t => (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (realLpToDist (continuousRealToLp f)) m =
    PeriodicDist.fourierCoeff n (continuousToDist n _) m
  rw [realLpToDist, fourierCoeff_lpToDist, fourierCoeff_continuousToDist]
  refine integral_congr_ae ?_
  filter_upwards [realLpToComplexLp_coeFn (continuousRealToLp f),
    MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))] with t h1 h2
  rw [h1]; unfold continuousRealToLp; rw [h2]; rfl

/-- Coordinate-wise `C(𝕋ⁿ, ℝ)` jet `(u, ∇u, D²u)` of a real `B^{2 + r}_{∞, ∞}(𝕋ⁿ)` distribution
(`r > 0`, `r ∉ ℕ`). -/
def realC2JetCont {n : ℕ} {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : PeriodicDist n} (hu_real : IsRealDist u) (hu_reg : MemBesov (2 + r) ∞ ∞ u) :
    Fin (jetDim n) → C(Torus n, ℝ) := fun idx =>
  if h0 : idx.1 = 0 then
    realContinuousOfMemBesov hr hnot hu_real
      (((besovNorm_lt_s (by linarith : r < 2 + r) ∞ le_top le_top u).trans_lt
        (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hu_reg) :
          MemBesov r ∞ ∞ u))
  else if h1 : idx.1 < 1 + n then
    let j : Fin n := ⟨idx.1 - 1, by omega⟩
    realContinuousOfMemBesov hr hnot (isRealDist_distDeriv hu_real (Pi.single j 1))
      ((by
        have hd := memBesov_distDeriv_one le_top le_top hu_reg j
        have hlt : r < 2 + r - 1 := by linarith
        exact (besovNorm_lt_s hlt ∞ le_top le_top _).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hd) :
        MemBesov r ∞ ∞ (PeriodicDist.distDeriv (Pi.single j 1) u)))
  else
    let q : ℕ := idx.1 - (1 + n)
    let j : Fin n := ⟨q / n, by
      have hq : q < n * n := by have := idx.2; unfold jetDim at this; omega
      exact Nat.div_lt_of_lt_mul hq⟩
    let k : Fin n := ⟨q % n, by
      have hn : 0 < n := by
        by_contra h0n; push Not at h0n
        have hn0 : n = 0 := by omega
        have hlt := idx.2; subst hn0; simp [jetDim] at hlt; omega
      exact Nat.mod_lt q hn⟩
    realContinuousOfMemBesov hr hnot
      (isRealDist_distDeriv hu_real (Pi.single j 1 + Pi.single k 1))
      ((by
        have hd := memBesov_distDeriv_two le_top le_top hu_reg j k
        rwa [show 2 + r - 2 = r by ring] at hd :
        MemBesov r ∞ ∞ (PeriodicDist.distDeriv (Pi.single j 1 + Pi.single k 1) u)))

/-- Smooth periodic cosine function `x ↦ cos(2π x_i)` on `𝕋ⁿ`. -/
def smoothCos {n : ℕ} (i : Fin n) : SmoothPeriodic n where
  toFun x := ((Real.cos (2 * Real.pi * x i) : ℝ) : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)))
  periodic' x m := by
    congr 1
    simp only [Pi.add_apply, freqToReal]
    rw [show 2 * Real.pi * (x i + (m i : ℝ)) = 2 * Real.pi * x i + (m i : ℤ) * (2 * Real.pi) by
      ring, Real.cos_add_int_mul_two_pi]

/-- Smooth periodic sine function `x ↦ sin(2π x_i)` on `𝕋ⁿ`. -/
def smoothSin {n : ℕ} (i : Fin n) : SmoothPeriodic n where
  toFun x := ((Real.sin (2 * Real.pi * x i) : ℝ) : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i |>.const_smul (2 * Real.pi)))
  periodic' x m := by
    congr 1
    simp only [Pi.add_apply, freqToReal]
    rw [show 2 * Real.pi * (x i + (m i : ℝ)) = 2 * Real.pi * x i + (m i : ℤ) * (2 * Real.pi) by
      ring, Real.sin_add_int_mul_two_pi]

/-- Continuous real representative of `cos(2π x_i)` on `𝕋ⁿ`. -/
def cosCont {n : ℕ} (i : Fin n) : C(Torus n, ℝ) :=
  ⟨fun t => ((smoothCos i).onTorus t).re,
    Complex.continuous_re.comp (smoothCos i).onTorus.continuous⟩

/-- Continuous real representative of `sin(2π x_i)` on `𝕋ⁿ`. -/
def sinCont {n : ℕ} (i : Fin n) : C(Torus n, ℝ) :=
  ⟨fun t => ((smoothSin i).onTorus t).re,
    Complex.continuous_re.comp (smoothSin i).onTorus.continuous⟩

theorem cosCont_torusMk {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    cosCont i (torusMk x) = Real.cos (2 * Real.pi * x i) := by
  change ((smoothCos i).onTorus (torusMk x)).re = _
  rw [SmoothPeriodic.onTorus_torusMk]
  exact Complex.ofReal_re _

theorem sinCont_torusMk {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    sinCont i (torusMk x) = Real.sin (2 * Real.pi * x i) := by
  change ((smoothSin i).onTorus (torusMk x)).re = _
  rw [SmoothPeriodic.onTorus_torusMk]
  exact Complex.ofReal_re _

/-- Augmented real `L^∞` vector `(cos(2π x), sin(2π x), u, ∇u, D²u)` in `(L^∞(𝕋ⁿ, ℝ))^{2n + D}`. -/
def augJetLp {n : ℕ} {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : PeriodicDist n} (hu_real : IsRealDist u) (hu_reg : MemBesov (2 + r) ∞ ∞ u) :
    Fin (2 * n + jetDim n) → Lp ℝ ∞ (torusMeasure n) := fun idx =>
  if h : idx.1 < 2 * n then
    if idx.1 % 2 = 0 then continuousRealToLp (cosCont ⟨idx.1 / 2, by omega⟩)
    else continuousRealToLp (sinCont ⟨idx.1 / 2, by omega⟩)
  else
    continuousRealToLp (realC2JetCont hr hnot hu_real hu_reg ⟨idx.1 - 2 * n, by omega⟩)

private theorem realLpToDist_augJet_idxFiber {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hnot : ∀ k : ℕ, r ≠ (k : ℝ)) {u : PeriodicDist n} (hu_real : IsRealDist u)
    (hu_reg : MemBesov (2 + r) ∞ ∞ u) (ℓ : Fin (jetDim n)) :
    realLpToDist (augJetLp hr hnot hu_real hu_reg (idxFiber ℓ)) =
      continuousToDist n ⟨fun t => (realC2JetCont hr hnot hu_real hu_reg ℓ t : ℂ),
        Complex.continuous_ofReal.comp (realC2JetCont hr hnot hu_real hu_reg ℓ).continuous⟩ := by
  unfold augJetLp idxFiber
  have hnot_lt : ¬(2 * n + ℓ.1 < 2 * n) := by omega
  simp only [hnot_lt, ↓reduceDIte, realLpToDist_continuousRealToLp]
  have hℓ : (⟨2 * n + ℓ.1 - 2 * n, by omega⟩ : Fin (jetDim n)) = ℓ :=
    Fin.ext (by dsimp only; omega)
  rw [hℓ]

theorem realLpToDist_augJet_idxVal {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hnot : ∀ k : ℕ, r ≠ (k : ℝ)) {u : PeriodicDist n} (hu_real : IsRealDist u)
    (hu_reg : MemBesov (2 + r) ∞ ∞ u) :
    realLpToDist (augJetLp hr hnot hu_real hu_reg (idxFiber (idxVal n))) = u := by
  rw [realLpToDist_augJet_idxFiber]
  have hcont : realC2JetCont hr hnot hu_real hu_reg (idxVal n) =
      realContinuousOfMemBesov hr hnot hu_real
        (((besovNorm_lt_s (by linarith : r < 2 + r) ∞ le_top le_top u).trans_lt
          (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hu_reg) :
            MemBesov r ∞ ∞ u)) := by
    unfold realC2JetCont idxVal; simp
  simp_rw [hcont]
  exact continuousToDist_realContinuous hr hnot hu_real _

private theorem realContinuousOfMemBesov_congr {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hnot : ∀ k : ℕ, r ≠ (k : ℝ)) {v₁ v₂ : PeriodicDist n} (hv : v₁ = v₂)
    {hr1 : IsRealDist v₁} {hm1 : MemBesov r ∞ ∞ v₁}
    {hr2 : IsRealDist v₂} {hm2 : MemBesov r ∞ ∞ v₂} :
    realContinuousOfMemBesov hr hnot hr1 hm1 = realContinuousOfMemBesov hr hnot hr2 hm2 := by
  subst hv; rfl

theorem realLpToDist_augJet_idxGrad {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hnot : ∀ k : ℕ, r ≠ (k : ℝ)) {u : PeriodicDist n} (hu_real : IsRealDist u)
    (hu_reg : MemBesov (2 + r) ∞ ∞ u) (j : Fin n) :
    realLpToDist (augJetLp hr hnot hu_real hu_reg (idxFiber (idxGrad j))) =
      PeriodicDist.distDeriv (Pi.single j 1) u := by
  rw [realLpToDist_augJet_idxFiber]
  have hmem : MemBesov r ∞ ∞ (PeriodicDist.distDeriv (Pi.single j 1) u) := by
    have hd := memBesov_distDeriv_one le_top le_top hu_reg j
    have hlt : r < 2 + r - 1 := by linarith
    exact (besovNorm_lt_s hlt ∞ le_top le_top _).trans_lt
      (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hd)
  have hcont : realC2JetCont hr hnot hu_real hu_reg (idxGrad j) =
      realContinuousOfMemBesov hr hnot (isRealDist_distDeriv hu_real (Pi.single j 1)) hmem := by
    unfold realC2JetCont idxGrad
    have h0 : ¬(1 + j.1 = 0) := by omega
    have h1 : 1 + j.1 < 1 + n := by omega
    simp only [h0, h1, ↓reduceDIte]
    have hj_eq : (⟨1 + j.1 - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
    exact realContinuousOfMemBesov_congr hr hnot (by rw [hj_eq])
  simp_rw [hcont]
  exact continuousToDist_realContinuous hr hnot _ hmem

theorem realLpToDist_augJet_idxHess {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hnot : ∀ k : ℕ, r ≠ (k : ℝ)) {u : PeriodicDist n} (hu_real : IsRealDist u)
    (hu_reg : MemBesov (2 + r) ∞ ∞ u) (j k : Fin n) :
    realLpToDist (augJetLp hr hnot hu_real hu_reg (idxFiber (idxHess j k))) =
      PeriodicDist.distDeriv (Pi.single j 1 + Pi.single k 1) u := by
  rw [realLpToDist_augJet_idxFiber]
  have hmem : MemBesov r ∞ ∞ (PeriodicDist.distDeriv (Pi.single j 1 + Pi.single k 1) u) := by
    have hd := memBesov_distDeriv_two le_top le_top hu_reg j k
    rwa [show 2 + r - 2 = r by ring] at hd
  have hcont : realC2JetCont hr hnot hu_real hu_reg (idxHess j k) =
      realContinuousOfMemBesov hr hnot
        (isRealDist_distDeriv hu_real (Pi.single j 1 + Pi.single k 1)) hmem := by
    unfold realC2JetCont idxHess
    have h0 : ¬(1 + n + j.1 * n + k.1 = 0) := by omega
    have h1 : ¬(1 + n + j.1 * n + k.1 < 1 + n) := by omega
    simp only [h0, h1, ↓reduceDIte]
    have hq : 1 + n + j.1 * n + k.1 - (1 + n) = j.1 * n + k.1 := by omega
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by have := j.2; omega)
    have hj_eq : (⟨(1 + n + j.1 * n + k.1 - (1 + n)) / n, by
        rw [hq]; exact Nat.div_lt_of_lt_mul (by
          calc j.1 * n + k.1 < j.1 * n + n := Nat.add_lt_add_left k.2 _
            _ = (j.1 + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n j.2)⟩ : Fin n) = j := by
      ext; dsimp only; rw [hq, mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt k.2, add_zero]
    have hk_eq : (⟨(1 + n + j.1 * n + k.1 - (1 + n)) % n, Nat.mod_lt _ hn⟩ : Fin n) = k := by
      ext; dsimp only; rw [hq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
    exact realContinuousOfMemBesov_congr hr hnot (by rw [hj_eq, hk_eq])
  simp_rw [hcont]
  exact continuousToDist_realContinuous hr hnot _ hmem

/-- **Nonlinear 2nd-order differential operator** `x ↦ F(x, u(x), ∇u(x), D²u(x))` on `𝕋ⁿ`
for any smooth `ℤⁿ`-periodic `F` and real `u ∈ B^{2 + r}_{∞, ∞}(𝕋ⁿ)` (`r > 0`, `r ∉ ℕ`). -/
def nonlinearPDE2 {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
      packNonlinear2 F p.1 p.2))
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : PeriodicDist n} (hu_real : IsRealDist u) (hu_reg : MemBesov (2 + r) ∞ ∞ u) :
    PeriodicDist n :=
  compDist (periodicLift (packNonlinear2 F)) (contDiff_periodicLift hF).continuous
    (augJetLp hr hnot hu_real hu_reg)

/-- Exact pointwise formula confirming `nonlinearPDE2` is independent of the 4-chart lift:
`nonlinearPDE2 F hF ... u = continuousToDist (torusMk x ↦ F(x, u(x), ∇u(x), D²u(x)))`. -/
theorem nonlinearPDE2_eq_continuousToDist {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin (jetDim n) → ℝ) =>
      packNonlinear2 F p.1 p.2))
    (hper : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ) (y : Fin (jetDim n) → ℝ),
      packNonlinear2 F (fun i => x i + (m i : ℝ)) y = packNonlinear2 F x y)
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : PeriodicDist n} (hu_real : IsRealDist u) (hu_reg : MemBesov (2 + r) ∞ ∞ u) :
    ∀ g : C(Torus n, ℂ),
      (∀ x : Fin n → ℝ, g (torusMk x) =
        ((packNonlinear2 F x (fun ℓ => realC2JetCont hr hnot hu_real hu_reg ℓ (torusMk x)) :
          ℝ) : ℂ)) →
      nonlinearPDE2 F hF hr hnot hu_real hu_reg = continuousToDist n g := by
  intro g hg
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (compDist (periodicLift (packNonlinear2 F)) _ _) m =
    PeriodicDist.fourierCoeff n (continuousToDist n g) m
  rw [compDist, fourierCoeff_lpToDist, fourierCoeff_continuousToDist]
  have hae_all : ∀ᵐ t ∂(torusMeasure n),
      ∀ idx : Fin (2 * n + jetDim n),
        (augJetLp hr hnot hu_real hu_reg idx : Torus n → ℝ) t =
          if h : idx.1 < 2 * n then
            if idx.1 % 2 = 0 then cosCont ⟨idx.1 / 2, by omega⟩ t
            else sinCont ⟨idx.1 / 2, by omega⟩ t
          else realC2JetCont hr hnot hu_real hu_reg ⟨idx.1 - 2 * n, by omega⟩ t := by
    rw [ae_all_iff]
    intro idx
    unfold augJetLp
    split_ifs with h1 h2
    · exact MemLp.coeFn_toLp _
    · exact MemLp.coeFn_toLp _
    · exact MemLp.coeFn_toLp _
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_compFun (contDiff_periodicLift hF).continuous
    (augJetLp hr hnot hu_real hu_reg)), hae_all] with t h1 h2
  dsimp only [compLp]
  rw [h1]; dsimp only [compFun]
  obtain ⟨x, rfl⟩ := torusMk_surjective n t
  congr 1
  have hvec : (fun idx => (augJetLp hr hnot hu_real hu_reg idx : Torus n → ℝ) (torusMk x)) =
      liftArg x (fun ℓ => realC2JetCont hr hnot hu_real hu_reg ℓ (torusMk x)) := by
    ext idx; rw [h2 idx]
    unfold liftArg
    split_ifs with h1 h2
    · exact cosCont_torusMk _ x
    · exact sinCont_torusMk _ x
    · rfl
  rw [hvec, periodicLift_liftArg hper, hg x]

/-- **Uniform ellipticity of `F(x, u, ∇u, D²u)` along a real `B^{2 + r}_{∞, ∞}` solution `u`:**
`∃ c > 0, ∀ x ∈ ℝⁿ, ξ ∈ ℝⁿ, ∑_{j, k} (∂_{p_{jk}} F)(x, u(x), ∇u(x), D²u(x)) ξ_j ξ_k ≥ c ‖ξ‖²`. -/
def IsEllipticNonlinearPDE2 {n : ℕ}
    (F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : PeriodicDist n} (hu_real : IsRealDist u) (hu_reg : MemBesov (2 + r) ∞ ∞ u) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (x : Fin n → ℝ) (ξ : EuclideanSpace ℝ (Fin n)),
    c * ‖ξ‖ ^ 2 ≤ ∑ j : Fin n, ∑ k : Fin n,
      partialCoord (idxHess j k) (packNonlinear2 F x)
        (fun ℓ => realC2JetCont hr hnot hu_real hu_reg ℓ (torusMk x)) * ξ j * ξ k

/-- Smooth composition in `MetivierSpace n r` for non-integer `r > 0` (via
`moser_composition_zygmund_le` + constant shift). -/
def metivierCompNotNat {n D : ℕ} {G : (Fin D → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    (v : Fin D → Lp ℝ ∞ (torusMeasure n))
    (hv : ∀ ℓ : Fin D, MemBesov r ∞ ∞ (realLpToDist (v ℓ))) : MetivierSpace n r where
  toDist := compDist G hG.continuous v
  mem := by
    rw [metivierNorm_of_not_nat hnot]
    let G0 : (Fin D → ℝ) → ℝ := fun y => G y - G 0
    have hG0_cd : ContDiff ℝ (⊤ : ℕ∞) G0 := hG.sub contDiff_const
    have hG0_zero : G0 0 = 0 := sub_self (G 0)
    obtain ⟨CG, _, _, hCG⟩ := moser_composition_zygmund_le (n := n) hG0_cd hG0_zero hr
    have hG0_mem : MemBesov r ∞ ∞ (compDist G0 hG0_cd.continuous v) :=
      (hCG v).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.sum_lt_top.mpr fun ℓ _ => hv ℓ))
    have hconst_mem : MemBesov r ∞ ∞ ((G 0 : ℂ) • (metivierOne n r).toDist) := by
      have h1 : MemBesov r ∞ ∞ (metivierOne n r).toDist := by
        have hm := (metivierOne n r).mem; rwa [metivierNorm_of_not_nat hnot] at hm
      unfold MemBesov
      rw [besovNorm_smul (hq := le_top)]
      exact ENNReal.mul_lt_top eNorm_lt_top h1
    have hsplit : compDist G hG.continuous v =
        compDist G0 hG0_cd.continuous v + (G 0 : ℂ) • (metivierOne n r).toDist := by
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (compDist G hG.continuous v) m =
        PeriodicDist.fourierCoeff n (compDist G0 hG0_cd.continuous v) m +
          (G 0 : ℂ) * PeriodicDist.fourierCoeff n (metivierOne n r).toDist m
      rw [compDist, compDist, fourierCoeff_lpToDist, fourierCoeff_lpToDist]
      have h1_fc : PeriodicDist.fourierCoeff n (metivierOne n r).toDist m =
          torusFourierCoeff n (1 : C(Torus n, ℂ)) m := by
        rw [← fourierCoeff_continuousToDist, ← metivierToContinuous_metivierOne hr,
          continuousToDist_metivierToContinuous hr]
      rw [h1_fc]
      unfold torusFourierCoeff
      have hi1 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t •
          (compLp G0 hG0_cd.continuous v : Torus n → ℂ) t) (torusMeasure n) :=
        ((Lp.memLp _).integrable le_top).bdd_mul (c := 1)
          (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
          (Eventually.of_forall fun t => le_of_eq (by
            simp [UnitAddTorus.mFourier, fourier_apply]))
      have hi2 : Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t •
          ((G 0 : ℂ) * (1 : C(Torus n, ℂ)) t)) (torusMeasure n) :=
        Continuous.integrable_of_hasCompactSupport
          (f := fun t : Torus n => UnitAddTorus.mFourier (-m) t •
            ((G 0 : ℂ) * (1 : C(Torus n, ℂ)) t))
          ((UnitAddTorus.mFourier (-m)).continuous.smul
            (continuous_const.mul (1 : C(Torus n, ℂ)).continuous))
          (HasCompactSupport.of_compactSpace _)
      have hsm : (G 0 : ℂ) * ∫ t : Torus n, UnitAddTorus.mFourier (-m) t • (1 : C(Torus n, ℂ)) t =
          ∫ t : Torus n, UnitAddTorus.mFourier (-m) t • ((G 0 : ℂ) * (1 : C(Torus n, ℂ)) t) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => by simp [smul_eq_mul]; ring)
      rw [hsm, ← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_compFun hG.continuous v),
        MemLp.coeFn_toLp (memLp_compFun hG0_cd.continuous v)] with t h1 h2
      dsimp only [compLp]
      rw [h1, h2]; dsimp only [compFun, G0]
      simp only [ContinuousMap.one_apply, mul_one, smul_eq_mul, Complex.ofReal_sub]; ring
    rw [hsplit]
    exact (besovNorm_add_le r le_top le_top _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hG0_mem, hconst_mem⟩)

private theorem continuousToDist_cosCont {n : ℕ} (i : Fin n) :
    continuousToDist n ⟨fun t => (cosCont i t : ℂ),
      Complex.continuous_ofReal.comp (cosCont i).continuous⟩ =
      smoothToDist n (smoothCos i) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
    PeriodicDist.fourierCoeff n (smoothToDist n _) m
  rw [fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
  unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  obtain ⟨x, rfl⟩ := torusMk_surjective n t
  refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
  change ((cosCont i (torusMk x) : ℝ) : ℂ) = (smoothCos i).onTorus (torusMk x)
  rw [cosCont_torusMk, SmoothPeriodic.onTorus_torusMk]; rfl

private theorem continuousToDist_sinCont {n : ℕ} (i : Fin n) :
    continuousToDist n ⟨fun t => (sinCont i t : ℂ),
      Complex.continuous_ofReal.comp (sinCont i).continuous⟩ =
      smoothToDist n (smoothSin i) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (continuousToDist n _) m =
    PeriodicDist.fourierCoeff n (smoothToDist n _) m
  rw [fourierCoeff_continuousToDist, fourierCoeff_smoothToDist]
  unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  obtain ⟨x, rfl⟩ := torusMk_surjective n t
  refine congrArg (UnitAddTorus.mFourier (-m) (torusMk x) • ·) ?_
  change ((sinCont i (torusMk x) : ℝ) : ℂ) = (smoothSin i).onTorus (torusMk x)
  rw [sinCont_torusMk, SmoothPeriodic.onTorus_torusMk]; rfl

private theorem continuousToDist_realC2JetCont_memBesov {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hnot : ∀ k : ℕ, r ≠ (k : ℝ)) {u : PeriodicDist n} (hu_real : IsRealDist u)
    (hu_reg : MemBesov (2 + r) ∞ ∞ u) (ℓ : Fin (jetDim n)) :
    MemBesov r ∞ ∞ (continuousToDist n ⟨fun t => (realC2JetCont hr hnot hu_real hu_reg ℓ t : ℂ),
      Complex.continuous_ofReal.comp (realC2JetCont hr hnot hu_real hu_reg ℓ).continuous⟩) := by
  by_cases h0 : ℓ.1 = 0
  · have hℓ : ℓ = idxVal n := Fin.ext h0
    rw [hℓ, ← realLpToDist_augJet_idxFiber, realLpToDist_augJet_idxVal]
    exact (besovNorm_lt_s (by linarith : r < 2 + r) ∞ le_top le_top u).trans_lt
      (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top) hu_reg)
  · by_cases h1 : ℓ.1 < 1 + n
    · let j : Fin n := ⟨ℓ.1 - 1, by omega⟩
      have hℓ : ℓ = idxGrad j := Fin.ext (by dsimp only [idxGrad, j]; omega)
      rw [hℓ, ← realLpToDist_augJet_idxFiber, realLpToDist_augJet_idxGrad]
      exact (besovNorm_lt_s (by linarith : r < 2 + r - 1) ∞ le_top le_top _).trans_lt
        (ENNReal.mul_lt_top (by unfold besovScaleConst; exact ENNReal.ofReal_lt_top)
          (memBesov_distDeriv_one le_top le_top hu_reg j))
    · have hn : 0 < n := by
        by_contra h0n; push Not at h0n
        have hn0 : n = 0 := by omega
        have hlt := ℓ.2; subst hn0; simp [jetDim] at hlt; omega
      have hq : ℓ.1 - (1 + n) < n * n := by have hlt := ℓ.2; unfold jetDim at hlt; omega
      let j : Fin n := ⟨(ℓ.1 - (1 + n)) / n, Nat.div_lt_of_lt_mul hq⟩
      let k : Fin n := ⟨(ℓ.1 - (1 + n)) % n, Nat.mod_lt _ hn⟩
      have hℓ : ℓ = idxHess j k := by
        apply Fin.ext; dsimp only [idxHess, j, k]
        have hdm := Nat.div_add_mod (ℓ.1 - (1 + n)) n
        rw [mul_comm] at hdm; omega
      rw [hℓ, ← realLpToDist_augJet_idxFiber, realLpToDist_augJet_idxHess]
      have hd := memBesov_distDeriv_two le_top le_top hu_reg j k
      rwa [show 2 + r - 2 = r by ring] at hd

/-- Helper: every entry of `augJetLp hr hnot hu_real hu_reg` belongs to `B^r_{∞, ∞}(𝕋ⁿ)`. -/
theorem augJetLp_memBesov_top {n : ℕ} {r : ℝ} (hr : 0 < r) (hnot : ∀ k : ℕ, r ≠ (k : ℝ))
    {u : PeriodicDist n} (hu_real : IsRealDist u) (hu_reg : MemBesov (2 + r) ∞ ∞ u)
    (idx : Fin (2 * n + jetDim n)) :
    MemBesov r ∞ ∞ (realLpToDist (augJetLp hr hnot hu_real hu_reg idx)) := by
  unfold augJetLp
  split_ifs with h1 h2
  · rw [realLpToDist_continuousRealToLp, continuousToDist_cosCont]
    exact memBesov_smoothToDist _ r le_top le_top
  · rw [realLpToDist_continuousRealToLp, continuousToDist_sinCont]
    exact memBesov_smoothToDist _ r le_top le_top
  · rw [realLpToDist_continuousRealToLp]
    exact continuousToDist_realC2JetCont_memBesov hr hnot hu_real hu_reg ⟨idx.1 - 2 * n, by omega⟩

end BotgeAnalysis3Lean.Paradifferential
