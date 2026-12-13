/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Lattice

/-!
# D-Dimensional `SU(3)` Torus Geometry, Wilson Action, Bianchi Identity, and Link Incidence

Lifts Part II's 2D lattice gauge geometry to arbitrary spacetime dimension `D ≥ 2`:
1. Periodic hypercubic torus `SiteD D L`, `LinkD D L`, `PlaqD D L`, `LinkConfigD D L`, and
   `GaugeTransformD D L`.
2. Wilson plaquette action `wilsonActionD β U = electricActionD β U + magneticActionD β U`
   splitting temporal-spatial (`μ = 0`) and purely spatial (`0 < μ`) plaquettes.
3. Exact local gauge covariance, planar Wilson loop `rectWilsonLoopD`, Polyakov loop
   `polyakovD`, and `ℤ₃` center-sheet transformations `centerSheetActDAt`.
4. Non-Abelian 3-cube lattice Bianchi identity `su3d_bianchi_cube` for `3 ≤ D`.
5. Link-plaquette incidence combinatorics and plaquette adjacency degree bound
   `plaqMaxDeg D = 4 * (2 * D - 3)`.
6. Part III admissible domain parameters `SU3DAdmissibleParams` (`D ∈ {3, 4}`, `4 ≤ L_μ ≤ 6`,
   and shared affine trace-grid embedding `su3TraceGrid` / `su3ProjectGrid`).
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix

/-! ### Part III Admissible Domain (`def:su3d-lattice`) -/

/-- Admissible Part III spacetime dimensions (`2+1`D and `3+1`D). -/
def su3dAllowedDims : List ℕ := [3, 4]

/-- Minimum torus extent per axis for Part III certified parameter domain. -/
def su3dMinExtent : ℕ := 4

/-- Maximum torus extent per axis for Part III certified parameter domain. -/
def su3dMaxExtent : ℕ := 6

/-- Default torus extent per axis for Part III evaluations. -/
def su3dDefaultExtent : ℕ := 4

/-- Allowed `(D, betaNum, betaDen)` strong-coupling triples certified in Part III. -/
def su3dAllowedCouplings : List (ℕ × ℕ × ℕ) :=
  [(3, 1, 1000), (3, 1, 500), (3, 1, 250), (4, 1, 1000), (4, 1, 500), (4, 1, 400)]

/-- Admissible `(M, D, L_ext, betaNum, betaDen)` tuple for Part III strong-coupling checks. -/
def SU3DAdmissibleParams (M D L_ext betaNum betaDen : ℕ) : Prop :=
  minPool ≤ M ∧ M ≤ maxPool ∧
    D ∈ su3dAllowedDims ∧
    su3dMinExtent ≤ L_ext ∧ L_ext ≤ su3dMaxExtent ∧
    (D, betaNum, betaDen) ∈ su3dAllowedCouplings

/-- Maximum plaquette degree in the link-adjacency graph: `Δ_D = 4 (2D - 3)`. -/
def plaqMaxDeg (D : ℕ) : ℕ := 4 * (2 * D - 3)

/-! ### D-Dimensional Periodic Torus Coordinates -/

/-- Site on a `D`-dimensional periodic hypercubic torus of extents `L : Fin D → ℕ`. -/
abbrev SiteD (D : ℕ) (L : Fin D → ℕ) : Type := (μ : Fin D) → Fin (L μ)

/-- Directed link `(x, μ)` starting at `x` in positive direction `μ`. -/
abbrev LinkD (D : ℕ) (L : Fin D → ℕ) : Type := SiteD D L × Fin D

/-- Oriented 2-plane index `μ < ν` in `D` dimensions. -/
abbrev PlaneIdx (D : ℕ) : Type := { p : Fin D × Fin D // p.1 < p.2 }

/-- Elementary plaquette `(x, (μ < ν))` rooted at `x`. -/
abbrev PlaqD (D : ℕ) (L : Fin D → ℕ) : Type := SiteD D L × PlaneIdx D

/-- Link configuration on a `D`-dimensional periodic torus. -/
abbrev LinkConfigD (D : ℕ) (L : Fin D → ℕ) : Type := LinkD D L → SU3

/-- Local site gauge transformation on a `D`-dimensional periodic torus. -/
abbrev GaugeTransformD (D : ℕ) (L : Fin D → ℕ) : Type := SiteD D L → SU3

/-- Step forward by one lattice unit in direction `μ` modulo `L μ`. -/
def stepSucc {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) : SiteD D L :=
  Function.update x μ (finWrapSucc (x μ))

/-- Step backward by one lattice unit in direction `μ` modulo `L μ`. -/
def stepPred {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) : SiteD D L :=
  Function.update x μ (finWrapPred (x μ))

@[simp]
theorem stepSucc_apply_same {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) :
    stepSucc x μ μ = finWrapSucc (x μ) := by
  unfold stepSucc; exact Function.update_self μ (finWrapSucc (x μ)) x

@[simp]
theorem stepSucc_apply_ne {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) {μ ν : Fin D}
    (h : ν ≠ μ) : stepSucc x μ ν = x ν := by
  unfold stepSucc; exact Function.update_of_ne h (finWrapSucc (x μ)) x

@[simp]
theorem stepPred_apply_same {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) :
    stepPred x μ μ = finWrapPred (x μ) := by
  unfold stepPred; exact Function.update_self μ (finWrapPred (x μ)) x

@[simp]
theorem stepPred_apply_ne {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) {μ ν : Fin D}
    (h : ν ≠ μ) : stepPred x μ ν = x ν := by
  unfold stepPred; exact Function.update_of_ne h (finWrapPred (x μ)) x

theorem stepSucc_stepPred {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) :
    stepSucc (stepPred x μ) μ = x := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [finWrapSucc_finWrapPred]
  · simp [h]

theorem stepPred_stepSucc {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) :
    stepPred (stepSucc x μ) μ = x := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [finWrapPred_finWrapSucc]
  · simp [h]

theorem stepSucc_inj {D : ℕ} {L : Fin D → ℕ} (μ : Fin D) :
    Function.Injective (fun x : SiteD D L => stepSucc x μ) := by
  intro x y h
  have := congrArg (fun z => stepPred z μ) h
  simpa [stepPred_stepSucc] using this

theorem stepSucc_comm {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ ν : Fin D) :
    stepSucc (stepSucc x μ) ν = stepSucc (stepSucc x ν) μ := by
  funext α
  by_cases h1 : α = μ <;> by_cases h2 : α = ν
  · subst h1; subst h2; rfl
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

theorem stepSucc_ne_self {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D)
    (hL : 2 ≤ L μ) : stepSucc x μ ≠ x := by
  intro h
  have hc := congrArg (fun z => (z μ).1) h
  simp only [stepSucc_apply_same, finWrapSucc] at hc
  have hx := (x μ).2
  by_cases htop : (x μ).1 + 1 < L μ
  · rw [Nat.mod_eq_of_lt htop] at hc; omega
  · have heq : (x μ).1 + 1 = L μ := by omega
    rw [heq, Nat.mod_self] at hc
    omega

theorem stepSucc_ne_stepPred {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D)
    (hL : 3 ≤ L μ) : stepSucc x μ ≠ stepPred x μ := by
  intro h
  have hc := congrArg (fun z => stepSucc z μ) h
  rw [stepSucc_stepPred] at hc
  have hcc := congrArg (fun z => (z μ).1) hc
  simp only [stepSucc_apply_same, finWrapSucc] at hcc
  have hx := (x μ).2
  rcases lt_trichotomy ((x μ).1 + 2) (L μ) with hlt | heq | hgt
  · have h1 : (x μ).1 + 1 < L μ := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hlt] at hcc
    omega
  · have h1 : (x μ).1 + 1 < L μ := by omega
    rw [Nat.mod_eq_of_lt h1, heq, Nat.mod_self] at hcc
    omega
  · have h1 : (x μ).1 + 1 = L μ := by omega
    rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hcc
    omega

/-- Shift site `x` by `k` steps along direction `μ` (`k = 0` gives `x`). -/
def shiftSite {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) : ℕ → SiteD D L
  | 0 => x
  | k + 1 => stepSucc (shiftSite x μ k) μ

@[simp]
theorem shiftSite_zero {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) :
    shiftSite x μ 0 = x := rfl

@[simp]
theorem shiftSite_succ {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) (k : ℕ) :
    shiftSite x μ (k + 1) = stepSucc (shiftSite x μ k) μ := rfl

theorem shiftSite_apply_same {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) (k : ℕ) :
    (shiftSite x μ k μ).1 = ((x μ).1 + k) % L μ := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt (x μ).2]
  | succ k ih =>
    simp only [shiftSite_succ, stepSucc_apply_same, finWrapSucc]
    rw [ih, Nat.mod_add_mod, add_assoc]

@[simp]
theorem shiftSite_apply_ne {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) {μ ν : Fin D}
    (h : ν ≠ μ) (k : ℕ) : shiftSite x μ k ν = x ν := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shiftSite_succ, h, ih]

theorem shiftSite_len {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) :
    shiftSite x μ (L μ) = x := by
  funext ν
  by_cases h : ν = μ
  · subst h
    apply Fin.ext
    rw [shiftSite_apply_same, Nat.add_mod_right, Nat.mod_eq_of_lt (x ν).2]
  · simp [h]

theorem shiftSite_comm {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ ν : Fin D) (j k : ℕ) :
    shiftSite (shiftSite x μ j) ν k = shiftSite (shiftSite x ν k) μ j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    simp only [shiftSite_succ, ih]
    clear ih
    induction j with
    | zero => simp
    | succ j ihj =>
      simp only [shiftSite_succ, ← ihj, stepSucc_comm]

theorem shiftSite_add {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D) (j k : ℕ) :
    shiftSite x μ (j + k) = shiftSite (shiftSite x μ j) μ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [← add_assoc, shiftSite_succ, ih]

/-! ### Plaquette Holonomy, Electric/Magnetic Wilson Action, and Gauge Covariance -/

/-- Plaquette holonomy `U_p` around `(x, μ < ν)`. -/
noncomputable def plaquetteD {D : ℕ} {L : Fin D → ℕ} (U : LinkConfigD D L)
    (p : PlaqD D L) : SU3 :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  U (x, μ) * U (stepSucc x μ, ν) * (U (stepSucc x ν, μ))⁻¹ * (U (x, ν))⁻¹

/-- Full `D`-dimensional Wilson plaquette action `S_W^{(D)}(β, U)`. -/
noncomputable def wilsonActionD {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (U : LinkConfigD D L) : ℝ :=
  β * ∑ p : PlaqD D L, (1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)

/-- Temporal-spatial (electric) Wilson plaquette action (`μ = 0`). -/
noncomputable def electricActionD {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (U : LinkConfigD D L) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (fun p : PlaqD D L => p.2.1.1.1 = 0),
    (1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)

/-- Purely spatial (magnetic) Wilson plaquette action (`0 < μ`). -/
noncomputable def magneticActionD {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (U : LinkConfigD D L) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (fun p : PlaqD D L => 0 < p.2.1.1.1),
    (1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)

theorem wilsonActionD_eq_electric_add_magnetic {D : ℕ} {L : Fin D → ℕ} (β : ℝ)
    (U : LinkConfigD D L) :
    wilsonActionD β U = electricActionD β U + magneticActionD β U := by
  unfold wilsonActionD electricActionD magneticActionD
  rw [← mul_add]
  congr 1
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (PlaqD D L))
    (fun p => p.2.1.1.1 = 0)
    (fun p => 1 - (1 / 3 : ℝ) * (plaquetteD U p).mat.trace.re)
  rw [← hsum]
  congr 1
  refine Finset.sum_congr (by ext p; simp [Nat.pos_iff_ne_zero]) fun _ _ => rfl

theorem electricActionD_nonneg {D : ℕ} {L : Fin D → ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (U : LinkConfigD D L) : 0 ≤ electricActionD β U := by
  refine mul_nonneg hβ (Finset.sum_nonneg fun p _ => ?_)
  linarith [(plaquetteD U p).trace_re_le_three]

theorem magneticActionD_nonneg {D : ℕ} {L : Fin D → ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (U : LinkConfigD D L) : 0 ≤ magneticActionD β U := by
  refine mul_nonneg hβ (Finset.sum_nonneg fun p _ => ?_)
  linarith [(plaquetteD U p).trace_re_le_three]

theorem wilsonActionD_nonneg {D : ℕ} {L : Fin D → ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (U : LinkConfigD D L) : 0 ≤ wilsonActionD β U := by
  rw [wilsonActionD_eq_electric_add_magnetic]
  exact add_nonneg (electricActionD_nonneg hβ U) (magneticActionD_nonneg hβ U)

/-- Local gauge transformation `(g · U)(x, μ) = g(x) U(x, μ) g(x + e_μ)⁻¹`. -/
noncomputable def gaugeActD {D : ℕ} {L : Fin D → ℕ} (g : GaugeTransformD D L)
    (U : LinkConfigD D L) : LinkConfigD D L :=
  fun e => g e.1 * U e * (g (stepSucc e.1 e.2))⁻¹

theorem gaugeActD_one {D : ℕ} {L : Fin D → ℕ} (U : LinkConfigD D L) :
    gaugeActD (fun _ => 1) U = U := by
  funext e; simp [gaugeActD]

theorem gaugeActD_comp {D : ℕ} {L : Fin D → ℕ} (g₁ g₂ : GaugeTransformD D L)
    (U : LinkConfigD D L) :
    gaugeActD g₁ (gaugeActD g₂ U) = gaugeActD (fun x => g₁ x * g₂ x) U := by
  funext e; simp [gaugeActD, _root_.mul_inv_rev, mul_assoc]

theorem plaquetteD_gaugeActD {D : ℕ} {L : Fin D → ℕ} (g : GaugeTransformD D L)
    (U : LinkConfigD D L) (p : PlaqD D L) :
    plaquetteD (gaugeActD g U) p = g p.1 * plaquetteD U p * (g p.1)⁻¹ := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, _⟩⟩
  unfold plaquetteD gaugeActD
  dsimp only
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [stepSucc_comm x μ ν]
  simp only [inv_mul_cancel_left]

theorem wilsonActionD_gaugeActD {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (g : GaugeTransformD D L)
    (U : LinkConfigD D L) :
    wilsonActionD β (gaugeActD g U) = wilsonActionD β U := by
  unfold wilsonActionD
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg (fun z : ℂ => 1 - (1 / 3 : ℝ) * z.re) ?_
  rw [plaquetteD_gaugeActD, SU3.trace_conj]

theorem magneticActionD_gaugeActD {D : ℕ} {L : Fin D → ℕ} (β : ℝ) (g : GaugeTransformD D L)
    (U : LinkConfigD D L) :
    magneticActionD β (gaugeActD g U) = magneticActionD β U := by
  unfold magneticActionD
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg (fun z : ℂ => 1 - (1 / 3 : ℝ) * z.re) ?_
  rw [plaquetteD_gaugeActD, SU3.trace_conj]

/-! ### Planar Wilson Loop, Polyakov Loop, and `ℤ₃` Center-Sheet Symmetries -/

/-- Ordered product of `k` links starting at `x` along direction `μ`. -/
noncomputable def lineHolonomyD {D : ℕ} {L : Fin D → ℕ} (U : LinkConfigD D L) (x : SiteD D L)
    (μ : Fin D) (k : ℕ) : SU3 :=
  (List.ofFn fun i : Fin k => U (shiftSite x μ i.1, μ)).prod

theorem lineHolonomyD_gaugeActD {D : ℕ} {L : Fin D → ℕ} (g : GaugeTransformD D L)
    (U : LinkConfigD D L) (x : SiteD D L) (μ : Fin D) (k : ℕ) :
    lineHolonomyD (gaugeActD g U) x μ k =
      g x * lineHolonomyD U x μ k * (g (shiftSite x μ k))⁻¹ := by
  unfold lineHolonomyD
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.ofFn_succ', List.prod_concat, List.prod_concat]
    have hleft :
        (List.ofFn fun i : Fin k => gaugeActD g U (shiftSite x μ i.castSucc.1, μ)).prod =
          g x * (List.ofFn fun i : Fin k => U (shiftSite x μ i.castSucc.1, μ)).prod *
            (g (shiftSite x μ k))⁻¹ := ih
    rw [hleft]
    change g x * _ * (g (shiftSite x μ k))⁻¹ *
        (g (shiftSite x μ k) * U (shiftSite x μ k, μ) *
          (g (stepSucc (shiftSite x μ k) μ))⁻¹) =
      g x * (_ * U (shiftSite x μ k, μ)) * (g (stepSucc (shiftSite x μ k) μ))⁻¹
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Planar rectangular `R × T` Wilson loop in the `(0, 1)` plane rooted at site `x₀`. -/
noncomputable def rectWilsonLoopD {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D) (x₀ : SiteD D L)
    (R T : ℕ) (U : LinkConfigD D L) : SU3 :=
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, by omega⟩
  lineHolonomyD U x₀ d1 R *
    lineHolonomyD U (shiftSite x₀ d1 R) d0 T *
    (lineHolonomyD U (shiftSite x₀ d0 T) d1 R)⁻¹ *
    (lineHolonomyD U x₀ d0 T)⁻¹

theorem rectWilsonLoopD_gaugeActD {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D) (x₀ : SiteD D L)
    (R T : ℕ) (g : GaugeTransformD D L) (U : LinkConfigD D L) :
    rectWilsonLoopD hD x₀ R T (gaugeActD g U) =
      g x₀ * rectWilsonLoopD hD x₀ R T U * (g x₀)⁻¹ := by
  unfold rectWilsonLoopD
  dsimp only
  rw [lineHolonomyD_gaugeActD, lineHolonomyD_gaugeActD, lineHolonomyD_gaugeActD,
    lineHolonomyD_gaugeActD]
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [shiftSite_comm]
  simp only [inv_mul_cancel_left]

/-- Polyakov loop wrapping around direction `μ` starting at `x`. -/
noncomputable def polyakovD {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D)
    (U : LinkConfigD D L) : SU3 :=
  lineHolonomyD U x μ (L μ)

theorem polyakovD_gaugeActD {D : ℕ} {L : Fin D → ℕ} (x : SiteD D L) (μ : Fin D)
    (g : GaugeTransformD D L) (U : LinkConfigD D L) :
    polyakovD x μ (gaugeActD g U) = g x * polyakovD x μ U * (g x)⁻¹ := by
  unfold polyakovD
  rw [lineHolonomyD_gaugeActD, shiftSite_len]

/-- `ℤ₃` center-sheet shift multiplying `μ`-links on the hyperplane `x_μ = s` by `ω I₃`. -/
noncomputable def centerSheetActDAt {D : ℕ} {L : Fin D → ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (μ : Fin D) (s : Fin (L μ)) (U : LinkConfigD D L) : LinkConfigD D L :=
  fun e => if e.2 = μ ∧ e.1 μ = s then su3CenterElem hω * U e else U e

theorem su3CenterElem_plaquette_mul_cancel_pair {ω : ℂ} (hω : ω ^ 3 = 1) (A B C D : SU3) :
    (su3CenterElem hω * A) * B * (su3CenterElem hω * C)⁻¹ * D⁻¹ = A * B * C⁻¹ * D⁻¹ :=
  su3CenterElem_plaquette_cancel hω A B C D

private theorem su3CenterElem_inv_comm {ω : ℂ} (hω : ω ^ 3 = 1) (U : SU3) :
    (su3CenterElem hω)⁻¹ * U = U * (su3CenterElem hω)⁻¹ := by
  have h := congrArg Inv.inv (su3CenterElem_comm hω U⁻¹)
  simpa [_root_.mul_inv_rev] using h.symm

private theorem su3CenterElem_plaquette_cancel_right {ω : ℂ} (hω : ω ^ 3 = 1)
    (A B C D : SU3) :
    A * (su3CenterElem hω * B) * C⁻¹ * (su3CenterElem hω * D)⁻¹ = A * B * C⁻¹ * D⁻¹ := by
  have h1 : A * (su3CenterElem hω * B) = su3CenterElem hω * (A * B) := by
    rw [← mul_assoc, ← su3CenterElem_comm hω A, mul_assoc]
  have h2 : (su3CenterElem hω * D)⁻¹ = (su3CenterElem hω)⁻¹ * D⁻¹ := by
    rw [_root_.mul_inv_rev, su3CenterElem_inv_comm hω]
  have h3 : C⁻¹ * ((su3CenterElem hω)⁻¹ * D⁻¹) = (su3CenterElem hω)⁻¹ * (C⁻¹ * D⁻¹) := by
    rw [← mul_assoc, ← su3CenterElem_inv_comm hω, mul_assoc]
  have h4 : (A * B) * (su3CenterElem hω)⁻¹ = (su3CenterElem hω)⁻¹ * (A * B) :=
    (su3CenterElem_inv_comm hω _).symm
  rw [h1, h2]
  calc
    su3CenterElem hω * (A * B) * C⁻¹ * ((su3CenterElem hω)⁻¹ * D⁻¹)
        = su3CenterElem hω * (A * B) * (C⁻¹ * ((su3CenterElem hω)⁻¹ * D⁻¹)) := by
          simp only [mul_assoc]
    _ = su3CenterElem hω * (A * B) * ((su3CenterElem hω)⁻¹ * (C⁻¹ * D⁻¹)) := by rw [h3]
    _ = su3CenterElem hω * ((A * B) * (su3CenterElem hω)⁻¹) * (C⁻¹ * D⁻¹) := by
          simp only [mul_assoc]
    _ = su3CenterElem hω * ((su3CenterElem hω)⁻¹ * (A * B)) * (C⁻¹ * D⁻¹) := by rw [h4]
    _ = A * B * C⁻¹ * D⁻¹ := by
          simp only [mul_assoc, mul_inv_cancel_left]

theorem plaquetteD_centerSheetActDAt {D : ℕ} {L : Fin D → ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (μ : Fin D) (s : Fin (L μ)) (U : LinkConfigD D L) (p : PlaqD D L) :
    plaquetteD (centerSheetActDAt hω μ s U) p = plaquetteD U p := by
  rcases p with ⟨x, ⟨⟨α, β⟩, hαβ⟩⟩
  unfold plaquetteD centerSheetActDAt
  dsimp only
  have hne : α ≠ β := Fin.ne_of_lt hαβ
  by_cases hα : α = μ
  · subst hα
    have h3 : (stepSucc x β) α = x α := stepSucc_apply_ne x hne
    simp only [hne.symm, false_and, ↓reduceIte, h3, true_and]
    split_ifs with hx
    · exact su3CenterElem_plaquette_cancel hω _ _ _ _
    · rfl
  · by_cases hβ : β = μ
    · subst hβ
      have h3 : (stepSucc x α) β = x β := stepSucc_apply_ne x hne.symm
      simp only [hα, false_and, ↓reduceIte, h3, true_and]
      split_ifs with hx
      · exact su3CenterElem_plaquette_cancel_right hω _ _ _ _
      · rfl
    · simp [hα, hβ]

theorem wilsonActionD_centerSheetActDAt {D : ℕ} {L : Fin D → ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (β : ℝ) (μ : Fin D) (s : Fin (L μ)) (U : LinkConfigD D L) :
    wilsonActionD β (centerSheetActDAt hω μ s U) = wilsonActionD β U := by
  unfold wilsonActionD
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg (fun W : SU3 => 1 - (1 / 3 : ℝ) * W.mat.trace.re) ?_
  exact plaquetteD_centerSheetActDAt hω μ s U p

theorem lineHolonomyD_centerSheet_eq_mul_of_mem {D : ℕ} {L : Fin D → ℕ} {ω : ℂ}
    (hω : ω ^ 3 = 1) (x : SiteD D L) (μ : Fin D) (s : Fin (L μ))
    (k : ℕ) (hk : k ≤ L μ) (U : LinkConfigD D L)
    (hs : ∃ i : Fin k, shiftSite x μ i.1 μ = s) :
    lineHolonomyD (centerSheetActDAt hω μ s U) x μ k =
      su3CenterElem hω * lineHolonomyD U x μ k := by
  have huniq : ∀ i j : Fin k, shiftSite x μ i.1 μ = shiftSite x μ j.1 μ → i = j := by
    intro i j hij
    have hmod := congrArg Fin.val hij
    simp only [shiftSite_apply_same] at hmod
    have hx := (x μ).2
    have hi : i.1 < L μ := lt_of_lt_of_le i.2 hk
    have hj : j.1 < L μ := lt_of_lt_of_le j.2 hk
    have hmod_val : ∀ m : ℕ, m < L μ →
        ((x μ).1 + m) % L μ =
          if (x μ).1 + m < L μ then (x μ).1 + m else (x μ).1 + m - L μ := fun m hm => by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega : L μ ≤ (x μ).1 + m)]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hmod_val i.1 hi, hmod_val j.1 hj] at hmod
    apply Fin.ext
    split_ifs at hmod <;> omega
  rcases hs with ⟨i₀, hi₀⟩
  have hprod : ∀ (m : ℕ) (hm : m ≤ k),
      (List.ofFn fun i : Fin m =>
        centerSheetActDAt hω μ s U (shiftSite x μ i.1, μ)).prod =
      (if i₀.1 < m then su3CenterElem hω else 1) *
        (List.ofFn fun i : Fin m => U (shiftSite x μ i.1, μ)).prod := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ', List.ofFn_succ', List.prod_concat, List.prod_concat]
      have ih' := ih (Nat.le_of_lt hm)
      simp only [Fin.val_castSucc, Fin.val_last] at ih' ⊢
      rw [ih']
      by_cases him : i₀.1 < m
      · have him1 : i₀.1 < m + 1 := by omega
        have hne_idx : (⟨m, hm⟩ : Fin k) ≠ i₀ := fun heq => by
          have := congrArg Fin.val heq; simp at this; omega
        have hne_s : shiftSite x μ m μ ≠ s := by
          intro heq
          apply hne_idx
          exact huniq ⟨m, hm⟩ i₀ (heq.trans hi₀.symm)
        simp only [him, ↓reduceIte, him1, centerSheetActDAt, true_and, hne_s]
        simp only [mul_assoc]
      · by_cases heq_m : i₀.1 = m
        · have him1 : i₀.1 < m + 1 := by omega
          have heq_s : shiftSite x μ m μ = s := by rw [← heq_m]; exact hi₀
          simp only [him, ↓reduceIte, one_mul, him1, centerSheetActDAt, true_and, heq_s]
          rw [← mul_assoc, ← su3CenterElem_comm hω (List.ofFn _).prod, mul_assoc]
        · have hnot1 : ¬(i₀.1 < m + 1) := by omega
          have hne_idx : (⟨m, hm⟩ : Fin k) ≠ i₀ := fun heq => by
            have := congrArg Fin.val heq; simp at this; exact heq_m this.symm
          have hne_s : shiftSite x μ m μ ≠ s := by
            intro heq
            apply hne_idx
            exact huniq ⟨m, hm⟩ i₀ (heq.trans hi₀.symm)
          simp only [him, ↓reduceIte, one_mul, hnot1, centerSheetActDAt, true_and, hne_s]
  have hfin := hprod k le_rfl
  simpa [lineHolonomyD, i₀.2] using hfin

theorem polyakovD_centerSheetActDAt {D : ℕ} {L : Fin D → ℕ} {ω : ℂ} (hω : ω ^ 3 = 1)
    (x : SiteD D L) (μ : Fin D) (s : Fin (L μ)) (U : LinkConfigD D L) :
    polyakovD x μ (centerSheetActDAt hω μ s U) = su3CenterElem hω * polyakovD x μ U := by
  have hs : ∃ i : Fin (L μ), shiftSite x μ i.1 μ = s := by
    have hL : 0 < L μ := lt_of_le_of_lt (Nat.zero_le _) (x μ).2
    let k : ℕ := (s.1 + L μ - (x μ).1) % L μ
    refine ⟨⟨k, Nat.mod_lt _ hL⟩, Fin.ext ?_⟩
    rw [shiftSite_apply_same, Nat.add_mod_mod]
    have hx := (x μ).2
    have hs_lt := s.2
    rw [show (x μ).1 + (s.1 + L μ - (x μ).1) = s.1 + L μ by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hs_lt]
  exact lineHolonomyD_centerSheet_eq_mul_of_mem hω x μ s (L μ) le_rfl U hs

/-! ### Non-Abelian 3-Cube Lattice Bianchi Identity (`thm:su3d-bianchi-elitzur`) -/

/-- Oriented plaquette holonomy along `(μ, ν)` without requiring `μ < ν`. -/
noncomputable def orientedPlaqD {D : ℕ} {L : Fin D → ℕ} (U : LinkConfigD D L)
    (x : SiteD D L) (μ ν : Fin D) : SU3 :=
  U (x, μ) * U (stepSucc x μ, ν) * (U (stepSucc x ν, μ))⁻¹ * (U (x, ν))⁻¹

theorem orientedPlaqD_eq_plaquetteD {D : ℕ} {L : Fin D → ℕ} (U : LinkConfigD D L)
    (x : SiteD D L) {μ ν : Fin D} (h : μ < ν) :
    orientedPlaqD U x μ ν = plaquetteD U (x, ⟨(μ, ν), h⟩) := rfl

/-- Non-Abelian 3-cube lattice Bianchi identity: the ordered product of the six parallel-transported
face plaquettes around the elementary 3-cube `(x; μ, ν, ρ)` equals `1`. -/
theorem su3d_bianchi_cube {D : ℕ} {L : Fin D → ℕ} (U : LinkConfigD D L)
    (x : SiteD D L) (μ ν ρ : Fin D) :
    orientedPlaqD U x μ ν *
      (U (x, ν) * orientedPlaqD U (stepSucc x ν) μ ρ * (U (x, ν))⁻¹) *
      orientedPlaqD U x ν ρ *
      (U (x, ρ) * (orientedPlaqD U (stepSucc x ρ) μ ν)⁻¹ * (U (x, ρ))⁻¹) *
      (orientedPlaqD U x μ ρ)⁻¹ *
      (U (x, μ) * (orientedPlaqD U (stepSucc x μ) ν ρ)⁻¹ * (U (x, μ))⁻¹) = 1 := by
  unfold orientedPlaqD
  rw [stepSucc_comm x ν μ, stepSucc_comm x ν ρ, stepSucc_comm x ρ μ]
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
    mul_inv_cancel]

/-! ### Link-Plaquette Incidence Combinatorics and Max Degree `Δ_D` -/

/-- Boundary links of plaquette `p`. -/
def plaqLinks {D : ℕ} {L : Fin D → ℕ} (p : PlaqD D L) : Finset (LinkD D L) :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  {(x, μ), (stepSucc x μ, ν), (stepSucc x ν, μ), (x, ν)}

theorem plaqLinks_card_le_four {D : ℕ} {L : Fin D → ℕ} (p : PlaqD D L) :
    (plaqLinks p).card ≤ 4 := by
  unfold plaqLinks
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

theorem plaqLinks_card_eq_four {D : ℕ} {L : Fin D → ℕ} (hL : ∀ α, 2 ≤ L α) (p : PlaqD D L) :
    (plaqLinks p).card = 4 := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  have hne : μ ≠ ν := Fin.ne_of_lt hμν
  have hs1 : stepSucc x ν ≠ x := stepSucc_ne_self x ν (hL ν)
  have hs2 : stepSucc x μ ≠ x := stepSucc_ne_self x μ (hL μ)
  unfold plaqLinks
  dsimp only
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton, Prod.mk.injEq]
    rintro ⟨h1, _⟩
    exact hs1 h1
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact hne h2.symm
    · exact hs2 h1
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
    · exact hne h2
    · exact hs1 h1.symm
    · exact hne h2

/-- Symmetric link-sharing adjacency on plaquettes. -/
def plaqSharesLink {D : ℕ} {L : Fin D → ℕ} (p q : PlaqD D L) : Prop :=
  Finset.Nonempty (plaqLinks p ∩ plaqLinks q)

instance {D : ℕ} {L : Fin D → ℕ} : DecidableRel (plaqSharesLink (D := D) (L := L)) :=
  fun p q => inferInstanceAs (Decidable (Finset.Nonempty (plaqLinks p ∩ plaqLinks q)))

theorem plaqSharesLink_refl {D : ℕ} {L : Fin D → ℕ} (p : PlaqD D L) :
    plaqSharesLink p p :=
  ⟨(p.1, p.2.1.1), Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩

theorem plaqSharesLink_symm {D : ℕ} {L : Fin D → ℕ} {p q : PlaqD D L}
    (h : plaqSharesLink p q) : plaqSharesLink q p := by
  rcases h with ⟨e, he⟩
  exact ⟨e, Finset.mem_inter.mpr (Finset.mem_inter.mp he).symm⟩

/-- Set of plaquettes containing link `e`. -/
def linkPlaqs {D : ℕ} {L : Fin D → ℕ} (e : LinkD D L) : Finset (PlaqD D L) :=
  Finset.univ.filter fun p => e ∈ plaqLinks p

private theorem mem_plaqLinks_iff_cases {D : ℕ} {L : Fin D → ℕ} (e : LinkD D L)
    (p : PlaqD D L) :
    e ∈ plaqLinks p ↔
      (∃ _h : e.2 < p.2.1.2, p.2.1.1 = e.2 ∧ (p.1 = e.1 ∨ p.1 = stepPred e.1 p.2.1.2)) ∨
      (∃ _h : p.2.1.1 < e.2, p.2.1.2 = e.2 ∧ (p.1 = e.1 ∨ p.1 = stepPred e.1 p.2.1.1)) := by
  rcases e with ⟨y, α⟩
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  unfold plaqLinks
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    rcases h with ⟨hx, hμ⟩ | ⟨hx, hν⟩ | ⟨hx, hμ⟩ | ⟨hx, hν⟩
    · subst hμ; subst hx; exact Or.inl ⟨hμν, rfl, Or.inl rfl⟩
    · subst hν; refine Or.inr ⟨hμν, rfl, Or.inr ?_⟩
      rw [hx, stepPred_stepSucc]
    · subst hμ; refine Or.inl ⟨hμν, rfl, Or.inr ?_⟩
      rw [hx, stepPred_stepSucc]
    · subst hν; subst hx; exact Or.inr ⟨hμν, rfl, Or.inl rfl⟩
  · rintro (⟨_h, hμ, h1 | h1⟩ | ⟨_h, hν, h1 | h1⟩)
    · left; exact ⟨h1.symm, hμ.symm⟩
    · right; right; left; exact ⟨by rw [h1, stepSucc_stepPred], hμ.symm⟩
    · right; right; right; exact ⟨h1.symm, hν.symm⟩
    · right; left; exact ⟨by rw [h1, stepSucc_stepPred], hν.symm⟩

private def incidPlane {D : ℕ} (α β : Fin D) (hβα : β ≠ α) : PlaneIdx D :=
  if hlt : α < β then ⟨(α, β), hlt⟩
  else ⟨(β, α), lt_of_le_of_ne (Fin.not_lt.mp hlt) hβα⟩

private theorem incidPlane_fst_lt {D : ℕ} {α β : Fin D} (hβα : β ≠ α) (hlt : α < β) :
    (incidPlane α β hβα).1 = (α, β) := by
  simp [incidPlane, hlt]

private theorem incidPlane_fst_gt {D : ℕ} {α β : Fin D} (hβα : β ≠ α) (hgt : β < α) :
    (incidPlane α β hβα).1 = (β, α) := by
  simp [incidPlane, Fin.not_lt.mpr hgt.le]

private def incidMap {D : ℕ} {L : Fin D → ℕ} (y : SiteD D L) (α : Fin D) :
    { β : Fin D // β ≠ α } × Bool → PlaqD D L :=
  fun ⟨⟨β, hβα⟩, b⟩ => (if b then y else stepPred y β, incidPlane α β hβα)

private theorem card_ne_dir {D : ℕ} (α : Fin D) :
    Fintype.card { β : Fin D // β ≠ α } = D - 1 := by
  have h := Fintype.card_subtype_compl (fun β : Fin D => β = α)
  simp only [Fintype.card_fin, Fintype.card_unique] at h
  exact h

/-- Upper bound `|linkPlaqs e| ≤ 2 (D - 1)` for every link `e` and any `L`. -/
theorem linkPlaqs_card_le {D : ℕ} {L : Fin D → ℕ} (e : LinkD D L) :
    (linkPlaqs e).card ≤ 2 * (D - 1) := by
  rcases e with ⟨y, α⟩
  have hsub : linkPlaqs (y, α) ⊆ Finset.univ.image (incidMap y α) := by
    intro p hp
    simp only [linkPlaqs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [mem_plaqLinks_iff_cases] at hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
    dsimp only at hp
    rcases hp with ⟨h1, rfl, hsite | hsite⟩ | ⟨h1, rfl, hsite | hsite⟩
    · refine ⟨⟨ν, (Fin.ne_of_lt h1).symm⟩, true, ?_⟩
      apply Prod.ext
      · exact hsite.symm
      · apply Subtype.ext; exact incidPlane_fst_lt (Fin.ne_of_lt h1).symm h1
    · refine ⟨⟨ν, (Fin.ne_of_lt h1).symm⟩, false, ?_⟩
      apply Prod.ext
      · exact hsite.symm
      · apply Subtype.ext; exact incidPlane_fst_lt (Fin.ne_of_lt h1).symm h1
    · refine ⟨⟨μ, Fin.ne_of_lt h1⟩, true, ?_⟩
      apply Prod.ext
      · exact hsite.symm
      · apply Subtype.ext; exact incidPlane_fst_gt (Fin.ne_of_lt h1) h1
    · refine ⟨⟨μ, Fin.ne_of_lt h1⟩, false, ?_⟩
      apply Prod.ext
      · exact hsite.symm
      · apply Subtype.ext; exact incidPlane_fst_gt (Fin.ne_of_lt h1) h1
  have hle1 : (linkPlaqs (y, α)).card ≤ (Finset.univ.image (incidMap y α)).card :=
    Finset.card_le_card hsub
  have hle2 : (Finset.univ.image (incidMap y α)).card ≤
      (Finset.univ : Finset ({ β : Fin D // β ≠ α } × Bool)).card := Finset.card_image_le
  have hcard : (Finset.univ : Finset ({ β : Fin D // β ≠ α } × Bool)).card = 2 * (D - 1) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, card_ne_dir α, mul_comm]
  exact hle1.trans (hle2.trans_eq hcard)

/-- Exact link incidence `|linkPlaqs e| = 2 (D - 1)` when `∀ α, 2 ≤ L α`. -/
theorem linkPlaqs_card_eq {D : ℕ} {L : Fin D → ℕ} (hL : ∀ α, 2 ≤ L α) (e : LinkD D L) :
    (linkPlaqs e).card = 2 * (D - 1) := by
  rcases e with ⟨y, α⟩
  have hf_mem : ∀ p_in, incidMap y α p_in ∈ linkPlaqs (y, α) := by
    rintro ⟨⟨β, hβα⟩, b⟩
    simp only [linkPlaqs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_plaqLinks_iff_cases]
    dsimp [incidMap]
    rcases lt_or_gt_of_ne hβα.symm with hlt | hgt
    · left
      have hp := incidPlane_fst_lt hβα hlt
      have hfst : (incidPlane α β hβα).1.1 = α := congrArg Prod.fst hp
      have hsnd : (incidPlane α β hβα).1.2 = β := congrArg Prod.snd hp
      refine ⟨?_, hfst, ?_⟩
      · rw [hsnd]; exact hlt
      · rw [hsnd]; cases b <;> simp
    · right
      have hp := incidPlane_fst_gt hβα hgt
      have hfst : (incidPlane α β hβα).1.1 = β := congrArg Prod.fst hp
      have hsnd : (incidPlane α β hβα).1.2 = α := congrArg Prod.snd hp
      refine ⟨?_, hsnd, ?_⟩
      · rw [hfst]; exact hgt
      · rw [hfst]; cases b <;> simp
  have hf_inj : Function.Injective (incidMap y α) := by
    rintro ⟨⟨β₁, h1⟩, b₁⟩ ⟨⟨β₂, h2⟩, b₂⟩ heq
    have hdir : β₁ = β₂ := by
      have hp := congrArg (fun p : PlaqD D L => p.2.1) heq
      dsimp [incidMap] at hp
      rcases lt_or_gt_of_ne h1.symm with hlt1 | hgt1 <;>
        rcases lt_or_gt_of_ne h2.symm with hlt2 | hgt2
      · rw [incidPlane_fst_lt h1 hlt1, incidPlane_fst_lt h2 hlt2] at hp
        exact (Prod.ext_iff.mp hp).2
      · rw [incidPlane_fst_lt h1 hlt1, incidPlane_fst_gt h2 hgt2] at hp
        exact absurd (Prod.ext_iff.mp hp).1.symm h2
      · rw [incidPlane_fst_gt h1 hgt1, incidPlane_fst_lt h2 hlt2] at hp
        exact absurd (Prod.ext_iff.mp hp).1 h1
      · rw [incidPlane_fst_gt h1 hgt1, incidPlane_fst_gt h2 hgt2] at hp
        exact (Prod.ext_iff.mp hp).1
    subst hdir
    have hsite := congrArg Prod.fst heq
    dsimp [incidMap] at hsite
    have hne_site : y ≠ stepPred y β₁ := by
      intro hys
      have hc := congrArg (fun z => stepSucc z β₁) hys
      rw [stepSucc_stepPred] at hc
      exact stepSucc_ne_self y β₁ (hL β₁) hc
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsite
        exact absurd hsite.symm hne_site
      · simp only [↓reduceIte, Bool.false_eq_true] at hsite
        exact absurd hsite hne_site
      · rfl
    subst hb
    rfl
  have hge : (Finset.univ : Finset ({ β : Fin D // β ≠ α } × Bool)).card ≤
      (linkPlaqs (y, α)).card :=
    Finset.card_le_card_of_injOn (incidMap y α) (fun a _ => hf_mem a) (fun a _ b _ h => hf_inj h)
  have hcard_dom : (Finset.univ : Finset ({ β : Fin D // β ≠ α } × Bool)).card = 2 * (D - 1) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, card_ne_dir α, mul_comm]
  exact le_antisymm (linkPlaqs_card_le (y, α)) (hcard_dom ▸ hge)

/-- Maximum number of distinct plaquettes sharing a link with `p` is `plaqMaxDeg D`. -/
theorem plaq_neighbors_card_le {D : ℕ} {L : Fin D → ℕ} (hD : 2 ≤ D) (p : PlaqD D L) :
    (Finset.univ.filter (fun q : PlaqD D L => q ≠ p ∧ plaqSharesLink p q)).card ≤
      plaqMaxDeg D := by
  let nbrs := (plaqLinks p).biUnion fun e => (linkPlaqs e).erase p
  have hsub : Finset.univ.filter (fun q : PlaqD D L => q ≠ p ∧ plaqSharesLink p q) ⊆ nbrs := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨hqp, ⟨e, he⟩⟩
    rw [Finset.mem_inter] at he
    simp only [nbrs, Finset.mem_biUnion, Finset.mem_erase, linkPlaqs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨e, he.1, hqp, he.2⟩
  have h1 : (Finset.univ.filter (fun q : PlaqD D L => q ≠ p ∧ plaqSharesLink p q)).card ≤
      nbrs.card := Finset.card_le_card hsub
  have h2 : nbrs.card ≤ ∑ e ∈ plaqLinks p, ((linkPlaqs e).erase p).card :=
    Finset.card_biUnion_le
  have h3 : ∑ e ∈ plaqLinks p, ((linkPlaqs e).erase p).card ≤
      ∑ _e ∈ plaqLinks p, (2 * D - 3) := by
    refine Finset.sum_le_sum fun e he => ?_
    have hp_mem : p ∈ linkPlaqs e := by
      simp only [linkPlaqs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact he
    rw [Finset.card_erase_of_mem hp_mem]
    have hle := linkPlaqs_card_le e
    omega
  have h4 : (∑ _e ∈ plaqLinks p, (2 * D - 3)) = (plaqLinks p).card * (2 * D - 3) := by
    simp
  have h5 : (plaqLinks p).card * (2 * D - 3) ≤ 4 * (2 * D - 3) :=
    Nat.mul_le_mul_right _ (plaqLinks_card_le_four p)
  exact h1.trans (h2.trans (h3.trans (h4.trans_le h5)))

end

end BotgeAnalysisLean
