/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeOrbitalLean.CertData
public import BotgeOrbitalLean.FixedInterval
public import BotgeOrbitalLean.GascheauRouthLinearization
public import BotgeOrbitalLean.GascheauRouthStability
public import BotgeOrbitalLean.JacobiInvariants
public import BotgeOrbitalLean.LeviCivita
public import BotgeOrbitalLean.LogHRegularization
public import BotgeOrbitalLean.Params
public import BotgeOrbitalLean.ShapeSphere
public import BotgeOrbitalLean.SundmanCollision
public import BotgeOrbitalLean.SundmanInequality
public import BotgeOrbitalLean.SymplecticForm
public import BotgeOrbitalLean.TangentFlow
public import BotgeOrbitalLean.YoshidaIntegrator

/-!
# Paper interface

Canonical theorem names, one per labeled environment of `botge-orbital.tex`.
-/

namespace BotgeOrbitalLean.Paper

open scoped Matrix

@[expose] public section

theorem def_three_body_system : scenariosValid :=
  _root_.BotgeOrbitalLean.scenarios_valid

theorem thm_conserved_invariants {m : Masses} {γ : ℝ → State3} {t : ℝ}
    (hode : IsThreeBodyDeriv m γ t) (hcf : CollisionFree (γ t)) :
    HasDerivAt (fun τ => linMomX (γ τ)) 0 t ∧
      HasDerivAt (fun τ => linMomY (γ τ)) 0 t ∧
      HasDerivAt (fun τ => angMom (γ τ)) 0 t ∧
      HasDerivAt (fun τ => hamiltonianH m (γ τ)) 0 t :=
  _root_.BotgeOrbitalLean.thm_conserved_invariants hode hcf

theorem thm_jacobi_reduction (m : Masses) (s : State3)
    (hcx : m.m1 * s.q1.x + m.m2 * s.q2.x + m.m3 * s.q3.x = 0)
    (hcy : m.m1 * s.q1.y + m.m2 * s.q2.y + m.m3 * s.q3.y = 0)
    (hpx : linMomX s = 0) (hpy : linMomY s = 0) :
    (jacobiU m s).normSq + (jacobiV m s).normSq = inertia m s ∧
      (jacobiPu m s).normSq + (jacobiPv m s).normSq = 2 * kineticE m s ∧
      (jacobiU m s).cross (jacobiPu m s) + (jacobiV m s).cross (jacobiPv m s) = angMom s ∧
      inertia m s = (m.m1 * m.m2 * distSq s.q1 s.q2 +
          m.m1 * m.m3 * distSq s.q1 s.q3 +
          m.m2 * m.m3 * distSq s.q2 s.q3) / m.M :=
  _root_.BotgeOrbitalLean.thm_jacobi_reduction m s hcx hcy hpx hpy

theorem thm_lagrange_jacobi {m : Masses} {γ : ℝ → State3} {t : ℝ}
    (hode : IsThreeBodyDeriv m γ t) (hcf : CollisionFree (γ t)) :
    HasDerivAt (fun τ => inertia m (γ τ)) (2 * virialG (γ t)) t ∧
      HasDerivAt (fun τ => 2 * virialG (γ τ)) (4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t))
        t ∧
      4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t) =
        2 * kineticE m (γ t) + 2 * hamiltonianH m (γ t) ∧
      2 * kineticE m (γ t) + 2 * hamiltonianH m (γ t) =
        4 * kineticE m (γ t) - 2 * potentialU m (γ t) ∧
      (γ t).q1.dot (force1 m (γ t)) + (γ t).q2.dot (force2 m (γ t)) +
        (γ t).q3.dot (force3 m (γ t)) = -potentialU m (γ t) :=
  _root_.BotgeOrbitalLean.thm_lagrange_jacobi hode hcf

theorem thm_sundman_inequality (m : Masses) (s : State3) :
    angMom s ^ 2 + (2 * virialG s) ^ 2 / 4 ≤ 2 * inertia m s * kineticE m s ∧
      (0 < inertia m s →
        (angMom s ^ 2 + (2 * virialG s) ^ 2 / 4 = 2 * inertia m s * kineticE m s ↔
          ∃ a b : ℝ, IsSimilarityField m s a b)) :=
  _root_.BotgeOrbitalLean.thm_sundman_inequality m s

theorem thm_sundman_no_triple_collision (m : Masses) (s : State3) {rho : ℝ}
    (hrho : 0 < rho) (hcf : CollisionFree s)
    (hcx : m.m1 * s.q1.x + m.m2 * s.q2.x + m.m3 * s.q3.x = 0)
    (hcy : m.m1 * s.q1.y + m.m2 * s.q2.y + m.m3 * s.q3.y = 0)
    (hL : angMom s ≠ 0)
    (h12 : rho * Real.sqrt (inertia m s) ≤ dist2 s.q1 s.q2)
    (h13 : rho * Real.sqrt (inertia m s) ≤ dist2 s.q1 s.q3)
    (h23 : rho * Real.sqrt (inertia m s) ≤ dist2 s.q2 s.q3) :
    let K := pairMassSum m / rho
    let I := inertia m s
    let H := hamiltonianH m s
    let L := angMom s
    L ^ 2 ≤ 2 * H * I + 2 * K * Real.sqrt I ∧
      (H ≤ 0 → (L ^ 2 / (2 * K)) ^ 2 ≤ I ∧ 0 < (L ^ 2 / (2 * K)) ^ 2) ∧
      (0 < H → (-K + Real.sqrt (K ^ 2 + 2 * H * L ^ 2)) / (2 * H) ≤ Real.sqrt I ∧
        0 < (-K + Real.sqrt (K ^ 2 + 2 * H * L ^ 2)) / (2 * H)) ∧
      sundmanC0 m / Real.sqrt I ≤ potentialU m s :=
  _root_.BotgeOrbitalLean.thm_sundman_no_triple_collision m s hrho hcf hcx hcy hL h12 h13 h23

theorem thm_positive_energy_dispersion {m : Masses} {γ : ℝ → State3}
    (hode : ∀ t, 0 ≤ t → IsThreeBodyDeriv m γ t)
    (hcf : ∀ t, 0 ≤ t → CollisionFree (γ t))
    (hcx : ∀ t, 0 ≤ t → m.m1 * (γ t).q1.x + m.m2 * (γ t).q2.x + m.m3 * (γ t).q3.x = 0)
    (hcy : ∀ t, 0 ≤ t → m.m1 * (γ t).q1.y + m.m2 * (γ t).q2.y + m.m3 * (γ t).q3.y = 0)
    (hH_const : ∀ t, 0 ≤ t → hamiltonianH m (γ t) = hamiltonianH m (γ 0))
    (hH_nn : 0 ≤ hamiltonianH m (γ 0)) :
    (∀ t, 0 ≤ t →
        2 * sundmanC0 m / Real.sqrt (inertia m (γ t)) ≤
          4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t) ∧
        0 < 4 * hamiltonianH m (γ t) + 2 * potentialU m (γ t)) ∧
      (∀ t, 0 ≤ t →
        inertia m (γ 0) + 2 * virialG (γ 0) * t + 2 * hamiltonianH m (γ 0) * t ^ 2 ≤
          inertia m (γ t)) :=
  _root_.BotgeOrbitalLean.thm_positive_energy_dispersion hode hcf hcx hcy hH_const hH_nn

theorem def_equilateral_lagrange (m : Masses) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    let st := equilateralState m s θ
    let pm := m.m1 * m.m2 + m.m1 * m.m3 + m.m2 * m.m3
    distSq st.q1 st.q2 = s ^ 2 ∧
      distSq st.q1 st.q3 = s ^ 2 ∧
      distSq st.q2 st.q3 = s ^ 2 ∧
      inertia m st = s ^ 2 * pm / m.M ∧
      2 * kineticE m st = potentialU m st ∧
      virialG st = 0 :=
  _root_.BotgeOrbitalLean.def_equilateral_lagrange m hs θ

theorem thm_gascheau_routh_quartic (m : Masses) (lam : ℝ) :
    let β := massBeta m
    let σ := Real.sqrt (1 - 3 * β)
    let α1 := 3 * (1 + σ) / 2
    let α2 := 3 * (1 - σ) / 2
    α1 + α2 = 3 ∧
      α1 * α2 = 27 / 4 * β ∧
      0 + 3 + α1 + α2 = 6 ∧
      (lam ^ 2 - α1) * (lam ^ 2 - α2) + 4 * lam ^ 2 = gascheauRouthPoly β lam ∧
      ((lam ^ 2 - 0) * (lam ^ 2 - 3) + 4 * lam ^ 2) *
        ((lam ^ 2 - α1) * (lam ^ 2 - α2) + 4 * lam ^ 2) =
        lam ^ 2 * (lam ^ 2 + 1) * gascheauRouthPoly β lam ∧
      0 < β ∧ β ≤ 1 / 3 ∧
      (β = 1 / 3 ↔ m.m1 = m.m2 ∧ m.m2 = m.m3) :=
  _root_.BotgeOrbitalLean.thm_gascheau_routh_quartic m lam

theorem thm_gascheau_routh_stability {β μ : ℝ} (hpos : 0 < β) (hlt : β < 1 / 27)
    (hβ_gt : 1 / 27 < β ∨ β ≤ 1 / 27) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) :
    (let d := Real.sqrt (1 - 27 * β)
     let wp := Real.sqrt ((1 + d) / 2)
     let wm := Real.sqrt ((1 - d) / 2)
     0 < wm ∧ wm < wp ∧ wp < 1 ∧
       gascheauRouthPolyC β (Complex.I * wp) = 0 ∧
       gascheauRouthPolyC β (-Complex.I * wp) = 0 ∧
       gascheauRouthPolyC β (Complex.I * wm) = 0 ∧
       gascheauRouthPolyC β (-Complex.I * wm) = 0) ∧
    (μ * (1 - μ) < 1 / 27 ↔ μ < routhCriticalMu) ∧
    (∀ β' : ℝ, 1 / 27 < β' → ∃ lam : ℂ, gascheauRouthPolyC β' lam = 0 ∧ 0 < lam.re) :=
  _root_.BotgeOrbitalLean.thm_gascheau_routh_stability hpos hlt hβ_gt hμ0 hμ1

theorem thm_equal_mass_instability (m : Masses) (h12 : m.m1 = m.m2) (h23 : m.m2 = m.m3) :
    massBeta m = 1 / 3 ∧
      1 / 27 < massBeta m ∧
      (∀ lam : ℝ, gascheauRouthPoly (massBeta m) lam =
        (lam ^ 2 - Real.sqrt 2 * lam + 3 / 2) * (lam ^ 2 + Real.sqrt 2 * lam + 3 / 2)) ∧
      gascheauRouthPolyC (massBeta m) ⟨1 / Real.sqrt 2, 1⟩ = 0 ∧
      gascheauRouthPolyC (massBeta m) ⟨1 / Real.sqrt 2, -1⟩ = 0 ∧
      gascheauRouthPolyC (massBeta m) ⟨-1 / Real.sqrt 2, 1⟩ = 0 ∧
      gascheauRouthPolyC (massBeta m) ⟨-1 / Real.sqrt 2, -1⟩ = 0 ∧
      0 < (1 / Real.sqrt 2 : ℝ) :=
  _root_.BotgeOrbitalLean.thm_equal_mass_instability m h12 h23

theorem thm_levi_civita_regularization {a b ap bp app bpp mu E : ℝ}
    (hw : 0 < a ^ 2 + b ^ 2)
    (henergy : (ap ^ 2 + bp ^ 2) / 2 - 4 * E * (a ^ 2 + b ^ 2) = 4 * mu)
    (hosc_a : app = 8 * E * a) (hosc_b : bpp = 8 * E * b) :
    let w2 := a ^ 2 + b ^ 2
    let zxdot := (2 * a * ap - 2 * b * bp) / (4 * w2)
    let zydot := (2 * a * bp + 2 * b * ap) / (4 * w2)
    let zxddot := ((2 * ap ^ 2 + 2 * a * app - 2 * bp ^ 2 - 2 * b * bpp) * (4 * w2) -
        (2 * a * ap - 2 * b * bp) * (8 * a * ap + 8 * b * bp)) / (4 * w2) ^ 3
    let zyddot := ((2 * ap * bp + 2 * a * bpp + 2 * bp * ap + 2 * b * app) * (4 * w2) -
        (2 * a * bp + 2 * b * ap) * (8 * a * ap + 8 * b * bp)) / (4 * w2) ^ 3
    4 * w2 * ((zxdot ^ 2 + zydot ^ 2) / 2 - mu / w2 - E) =
        (ap ^ 2 + bp ^ 2) / 2 - 4 * E * w2 - 4 * mu ∧
      (zxdot ^ 2 + zydot ^ 2) / 2 - mu / w2 = E ∧
      zxddot = -mu * (a ^ 2 - b ^ 2) / w2 ^ 3 ∧
      zyddot = -mu * (2 * a * b) / w2 ^ 3 :=
  _root_.BotgeOrbitalLean.thm_levi_civita_regularization hw henergy hosc_a hosc_b

theorem thm_logh_equivalence {m : Masses} {E0 : ℝ} {γ : ℝ → State3} {physT : ℝ → ℝ} {s : ℝ}
    (hlog : IsLogHDeriv m E0 γ physT s) (hcf : CollisionFree (γ s))
    (hT : 0 < kineticE m (γ s) - E0) (hU : 0 < potentialU m (γ s))
    (hzero : logH m E0 (γ s) = 0) :
    let dt := 1 / potentialU m (γ s)
    let f1 := force1 m (γ s)
    let f2 := force2 m (γ s)
    let f3 := force3 m (γ s)
    hamiltonianH m (γ s) = E0 ∧
      HasDerivAt physT dt s ∧
      HasDerivAt (fun τ => logH m E0 (γ τ)) 0 s ∧
      HasDerivAt (fun τ => linMomX (γ τ)) 0 s ∧
      HasDerivAt (fun τ => linMomY (γ τ)) 0 s ∧
      HasDerivAt (fun τ => angMom (γ τ)) 0 s ∧
      (((γ s).p1.x / m.m1 / (kineticE m (γ s) - E0)) / dt = (γ s).p1.x / m.m1) ∧
      ((f1.x / potentialU m (γ s)) / dt = f1.x) ∧
      ((f2.x / potentialU m (γ s)) / dt = f2.x) ∧
      ((f3.x / potentialU m (γ s)) / dt = f3.x) :=
  _root_.BotgeOrbitalLean.thm_logh_equivalence hlog hcf hT hU hzero

theorem thm_symplectic_flow {n : ℕ} (h : ℝ) {S K : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = S) (hK : Kᵀ = K) (m : Masses) (dt scale c12 c13 c23 : ℝ) (s : State3) :
    IsSymplectic (driftJac h S) ∧ (driftJac h S).det = 1 ∧
      IsSymplectic (kickJac h K) ∧ (kickJac h K).det = 1 ∧
      IsSymplectic (driftJac h S * kickJac h K) ∧
      (driftJac h S * kickJac h K).det = 1 ∧
      driftStep m (-dt) (driftStep m dt s) = s ∧
      kickStep (kickStep s scale c12 c13 c23) (-scale) c12 c13 c23 = s ∧
      angMom (driftStep m dt s) = angMom s ∧
      angMom (kickStep s scale c12 c13 c23) = angMom s ∧
      linMomX (kickStep s scale c12 c13 c23) = linMomX s ∧
      linMomY (kickStep s scale c12 c13 c23) = linMomY s :=
  _root_.BotgeOrbitalLean.thm_symplectic_flow h hS hK m dt scale c12 c13 c23 s

theorem thm_yoshida4_integrator :
    2 * yoshidaW1 + yoshidaW0 = 1 ∧
      2 * yoshidaW1 ^ 3 + yoshidaW0 ^ 3 = 0 ∧
      2 * yoshidaC1 + 2 * yoshidaC2 = 1 ∧
      2 * yoshidaD1 + yoshidaD2 = 1 ∧
      1 < yoshidaW1 ∧
      yoshidaW0 < -1 ∧
      [yoshidaC1, yoshidaD1, yoshidaC2, yoshidaD2, yoshidaC2, yoshidaD1, yoshidaC1].reverse =
        [yoshidaC1, yoshidaD1, yoshidaC2, yoshidaD2, yoshidaC2, yoshidaD1, yoshidaC1] :=
  _root_.BotgeOrbitalLean.thm_yoshida4_integrator

theorem thm_shape_sphere_saari (u v du dv : Vec2 ℝ) (hI : 0 < u.normSq + v.normSq) :
    shapeS1 u v ^ 2 + shapeS2 u v ^ 2 + shapeS3 u v ^ 2 = 1 ∧
      (shapeS3 u v = 0 ↔ u.cross v = 0) ∧
      (shapeS3 u v ^ 2 = 1 ↔ u.normSq = v.normSq ∧ u.dot v = 0) ∧
      (let I := u.normSq + v.normSq
       let Idot := 2 * (u.dot du + v.dot dv)
       let L := u.cross du + v.cross dv
       let ds1 := (2 * (u.dot du - v.dot dv) * I - (u.normSq - v.normSq) * Idot) / I ^ 2
       let ds2 := (2 * (du.dot v + u.dot dv) * I - 2 * (u.dot v) * Idot) / I ^ 2
       let ds3 := (2 * (du.cross v + u.cross dv) * I - 2 * (u.cross v) * Idot) / I ^ 2
       du.normSq + dv.normSq =
         Idot ^ 2 / (4 * I) + L ^ 2 / I + I * (ds1 ^ 2 + ds2 ^ 2 + ds3 ^ 2) / 4) :=
  _root_.BotgeOrbitalLean.thm_shape_sphere_saari u v du dv hI

theorem thm_tangent_liouville {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : Sᵀ = S) :
    (hamMatrix S)ᵀ * sympJ n + sympJ n * hamMatrix S = 0 ∧
      (hamMatrix S).trace = 0 ∧
      (∀ lam : ℝ, (hamMatrix S + lam • 1).det = (hamMatrix S - lam • 1).det) ∧
      (∀ lam : ℝ, (hamMatrix S - lam • 1).det = 0 → (hamMatrix S + lam • 1).det = 0) :=
  _root_.BotgeOrbitalLean.thm_tangent_liouville hS

theorem prop_orbital_certificate :
    cbrtTwoOk cbrt2Lo (cbrt2Lo + 1) ∧
      sqrtRatOk sqrt2Lo (sqrt2Lo + 1) 2 1 ∧
      sqrtRatOk sqrt2327Lo (sqrt2327Lo + 1) 23 27 ∧
      sqrtRatOk sqrt165Lo (sqrt165Lo + 1) 16 5 ∧
      sqrtRatOk sqrt135Lo (sqrt135Lo + 1) 13 5 ∧
      sqrtRatOk sqrtLagLo (sqrtLagLo + 1) 37633 12544 ∧
      pythagoreanU0 = 769 / 60 ∧
      pythagoreanH0 = -769 / 60 ∧
      0 < classicSpec.sundmanFloor ∧
      0 < unstableLagrangeSpec.sundmanFloor :=
  _root_.BotgeOrbitalLean.prop_orbital_certificate

end

end BotgeOrbitalLean.Paper
