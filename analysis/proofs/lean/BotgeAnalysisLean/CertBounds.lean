/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.FixedInterval
public import BotgeAnalysisLean.Gaussian

/-!
# Kernel-Checked Numerical Certificates (`prop:certificate`)

Certifies concrete rational enclosures at resolution `10⁻⁶` over representative
admissible configurations `(N, T, ω)` (including the canonical default `(7, 2, 1)`) using pure
kernel reduction (`decide +kernel`) over `2⁻⁸⁰` `Fiv` arithmetic (`FixedInterval.lean`), with zero
external evaluators or unverified oracles.
-/

namespace BotgeAnalysisLean

@[expose] public section

/-- Representative admissible parameter row with 6-decimal certified bounds (`× 10⁶`). -/
structure EvalRow where
  /-- Number of interior slices `N`. -/
  n : ℕ
  /-- Euclidean time horizon `T`. -/
  t : ℕ
  /-- Frequency numerator `ω = omegaNum / omegaDen`. -/
  omegaNum : ℕ
  /-- Frequency denominator. -/
  omegaDen : ℕ
  /-- Lower bound on `10⁶ * κ`. -/
  kappaLo : ℤ
  /-- Upper bound on `10⁶ * κ`. -/
  kappaHi : ℤ
  /-- Lower bound on `10⁶ * (D_N / D_∞)`. -/
  ratioLo : ℤ
  /-- Upper bound on `10⁶ * (D_N / D_∞)`. -/
  ratioHi : ℤ
  /-- Lower bound on `10⁶ * G_N(m, m)` at `m = ⌊(N - 1)/2⌋`. -/
  gMidLo : ℤ
  /-- Upper bound on `10⁶ * G_N(m, m)` at `m = ⌊(N - 1)/2⌋`. -/
  gMidHi : ℤ
  deriving DecidableEq

/-- Fixed-point enclosure of lattice spacing `a = T / (N + 1)`. -/
def aIv (n t : ℕ) : Fiv :=
  Fiv.ofRat (t : ℤ) (n + 1)

/-- Fixed-point enclosure of `y = a * ω / 2`. -/
def yIv (n t oNum oDen : ℕ) : Fiv :=
  ((aIv n t).mul (Fiv.ofRat (oNum : ℤ) oDen)).divNat 2

/-- Fixed-point enclosure of `r_+ = y + √(1 + y^2) = exp(κ a / 2)`. -/
def rPlusIv (n t oNum oDen : ℕ) : Fiv :=
  let y := yIv n t oNum oDen
  y.add ((Fiv.ofNat 1).add y.sq).sqrt

/-- Fixed-point enclosure of lattice dispersion `κ = (2 / a) * log(r_+)`. -/
def kappaIv (n t oNum oDen : ℕ) : Fiv :=
  ((Fiv.ofNat 2).div (aIv n t)).mul (rPlusIv n t oNum oDen).log

/-- Fixed-point enclosure of `sinh(k * κ * a) = (r_+^(2k) - r_+^(-2k)) / 2`. -/
def sinhKappaIv (n t oNum oDen k : ℕ) : Fiv :=
  let rp := (rPlusIv n t oNum oDen).pow (2 * k)
  (rp.sub ((Fiv.ofNat 1).div rp)).divNat 2

/-- Fixed-point enclosure of discrete prefactor `D_N`. -/
def discretePrefactorIv (n t oNum oDen : ℕ) : Fiv :=
  let s1 := sinhKappaIv n t oNum oDen 1
  let sN := sinhKappaIv n t oNum oDen (n + 1)
  let den := ((Fiv.ofNat 2).mul piIv).mul ((aIv n t).mul sN)
  (s1.div den).sqrt

/-- Fixed-point enclosure of continuum prefactor `D_∞ = √(ω / (2π sinh(ω T)))`. -/
def continuumPrefactorIv (t oNum oDen : ℕ) : Fiv :=
  let wIv := Fiv.ofRat (oNum : ℤ) oDen
  let sT := (wIv.mul (Fiv.ofNat t)).sinhPow8
  let den := ((Fiv.ofNat 2).mul piIv).mul sT
  (wIv.div den).sqrt

/-- Fixed-point enclosure of prefactor ratio `D_N / D_∞`. -/
def prefactorRatioIv (n t oNum oDen : ℕ) : Fiv :=
  (discretePrefactorIv n t oNum oDen).div (continuumPrefactorIv t oNum oDen)

/-- Fixed-point enclosure of midpoint Green's covariance `G_N(m, m)`. -/
def discreteGreenMidIv (n t oNum oDen : ℕ) : Fiv :=
  let m := (n - 1) / 2
  let sm1 := sinhKappaIv n t oNum oDen (m + 1)
  let sm2 := sinhKappaIv n t oNum oDen (n - m)
  let s1 := sinhKappaIv n t oNum oDen 1
  let sN := sinhKappaIv n t oNum oDen (n + 1)
  ((aIv n t).mul (sm1.mul sm2)).div (s1.mul sN)

/-- Fixed-point enclosure of continuum midpoint variance `G_∞(T/2, T/2)`. -/
def continuumGreenMidIv (t oNum oDen : ℕ) : Fiv :=
  let wIv := Fiv.ofRat (oNum : ℤ) oDen
  let wTIv := wIv.mul (Fiv.ofNat t)
  let wT2Iv := wTIv.divNat 2
  let sT := wTIv.sinhPow8
  let sT2 := wT2Iv.sinhPow8
  (sT2.sq).div (wIv.mul sT)

/-- Boolean certificate checking positivity preconditions and all 3 `10⁻⁶` windows. -/
def rowCheck (r : EvalRow) : Bool :=
  let a := aIv r.n r.t
  let y := yIv r.n r.t r.omegaNum r.omegaDen
  let sqrtArg := (Fiv.ofNat 1).add y.sq
  let rp := rPlusIv r.n r.t r.omegaNum r.omegaDen
  let m := (r.n - 1) / 2
  let rp1 := rp.pow (2 * 1)
  let rpN := rp.pow (2 * (r.n + 1))
  let rpm1 := rp.pow (2 * (m + 1))
  let rpm2 := rp.pow (2 * (r.n - m))
  let s1 := sinhKappaIv r.n r.t r.omegaNum r.omegaDen 1
  let sN := sinhKappaIv r.n r.t r.omegaNum r.omegaDen (r.n + 1)
  let denD := ((Fiv.ofNat 2).mul piIv).mul (a.mul sN)
  let argD := s1.div denD
  let wIv := Fiv.ofRat (r.omegaNum : ℤ) r.omegaDen
  let wTIv := wIv.mul (Fiv.ofNat r.t)
  let sT := wTIv.sinhPow8
  let denC := ((Fiv.ofNat 2).mul piIv).mul sT
  let argC := wIv.div denC
  let cPre := continuumPrefactorIv r.t r.omegaNum r.omegaDen
  let gMid := discreteGreenMidIv r.n r.t r.omegaNum r.omegaDen
  let denG := s1.mul sN
  decide (2 ≤ r.n) &&
  decide (0 < r.t) &&
  decide (0 < r.omegaNum) &&
  decide (0 < r.omegaDen) &&
  decide (r.omegaNum * r.t ≤ 8 * r.omegaDen) &&
  decide (0 < a.lo) &&
  decide (0 ≤ sqrtArg.lo) &&
  decide (0 < rp.lo) &&
  decide (0 < rp1.lo) &&
  decide (0 < rpN.lo) &&
  decide (0 < rpm1.lo) &&
  decide (0 < rpm2.lo) &&
  decide (0 < denD.lo) &&
  decide (0 ≤ argD.lo) &&
  decide (0 < wTIv.expPow8.lo) &&
  decide (0 < denC.lo) &&
  decide (0 ≤ argC.lo) &&
  decide (0 < cPre.lo) &&
  decide (0 < denG.lo) &&
  (kappaIv r.n r.t r.omegaNum r.omegaDen).inStrictWindow r.kappaLo r.kappaHi 1000000 &&
  (prefactorRatioIv r.n r.t r.omegaNum r.omegaDen).inStrictWindow r.ratioLo r.ratioHi 1000000 &&
  gMid.inStrictWindow r.gMidLo r.gMidHi 1000000

private theorem aIv_sound (n t : ℕ) :
    (aIv n t).contains ((t : ℝ) / ((n : ℝ) + 1)) := by
  have h := Fiv.ofRat_sound (t : ℤ) (Nat.succ_pos n)
  simpa [aIv, Nat.cast_succ] using h

private theorem yIv_sound (n t oNum oDen : ℕ) (hod : 0 < oDen) :
    (yIv n t oNum oDen).contains (((t : ℝ) / ((n : ℝ) + 1)) * ((oNum : ℝ) / (oDen : ℝ)) / 2) := by
  have ha := aIv_sound n t
  have ho : (Fiv.ofRat (oNum : ℤ) oDen).contains ((oNum : ℝ) / (oDen : ℝ)) := by
    simpa using Fiv.ofRat_sound (oNum : ℤ) hod
  exact Fiv.divNat_sound (Fiv.mul_sound ha ho) two_pos

private theorem rPlus_eq_exp_half {a ω : ℝ} (ha : 0 < a) :
    Real.exp (latticeDispersion a ω * a / 2) =
      a * ω / 2 + Real.sqrt (1 + (a * ω / 2) ^ 2) := by
  set u := latticeDispersion a ω * a / 2
  have hsinh : Real.sinh u = a * ω / 2 := sinh_half_latticeDispersion ha.ne' ω
  have hcosh_sq : Real.cosh u ^ 2 = 1 + Real.sinh u ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq u]
  have hcosh : Real.cosh u = Real.sqrt (1 + (a * ω / 2) ^ 2) := by
    rw [← hsinh, ← hcosh_sq, Real.sqrt_sq (Real.cosh_pos u).le]
  rw [← hcosh, ← hsinh, Real.sinh_add_cosh]

private theorem rPlusIv_sound (n t oNum oDen : ℕ) (hod : 0 < oDen) (ht : 0 < t)
    (hsqrt0 : 0 ≤ ((Fiv.ofNat 1).add (yIv n t oNum oDen).sq).lo) :
    let a := (t : ℝ) / ((n : ℝ) + 1)
    let ω := (oNum : ℝ) / (oDen : ℝ)
    (rPlusIv n t oNum oDen).contains (Real.exp (latticeDispersion a ω * a / 2)) := by
  intro a ω
  have ha : 0 < a := by positivity
  have hy := yIv_sound n t oNum oDen hod
  have hy' : (yIv n t oNum oDen).contains (a * ω / 2) := by simpa [a, ω] using hy
  have h1 : (Fiv.ofNat 1).contains (1 : ℝ) := by simpa using Fiv.ofNat_sound 1
  have harg := Fiv.add_sound h1 (Fiv.sq_sound hy')
  have hsq := Fiv.sqrt_sound harg hsqrt0
  have hadd := Fiv.add_sound hy' hsq
  simpa [rPlusIv, rPlus_eq_exp_half ha] using hadd

private theorem kappaIv_sound (n t oNum oDen : ℕ) (hod : 0 < oDen) (ht : 0 < t)
    (ha0 : 0 < (aIv n t).lo)
    (hsqrt0 : 0 ≤ ((Fiv.ofNat 1).add (yIv n t oNum oDen).sq).lo)
    (hrp0 : 0 < (rPlusIv n t oNum oDen).lo) :
    let a := (t : ℝ) / ((n : ℝ) + 1)
    let ω := (oNum : ℝ) / (oDen : ℝ)
    (kappaIv n t oNum oDen).contains (latticeDispersion a ω) := by
  intro a ω
  have ha : 0 < a := by positivity
  have hrp := rPlusIv_sound n t oNum oDen hod ht hsqrt0
  have hlog := Fiv.log_sound hrp hrp0
  rw [Real.log_exp] at hlog
  have h2 : (Fiv.ofNat 2).contains (2 : ℝ) := by simpa using Fiv.ofNat_sound 2
  have h2a := Fiv.div_sound h2 (aIv_sound n t) ha0
  have hmul := Fiv.mul_sound h2a hlog
  have heq : (2 : ℝ) / a * (latticeDispersion a ω * a / 2) = latticeDispersion a ω := by
    field_simp [ha.ne']
  simpa [kappaIv, a, ω, heq] using hmul

private theorem sinh_nat_mul_eq_exp_half (a ω : ℝ) (k : ℕ) :
    Real.sinh (latticeDispersion a ω * (k : ℝ) * a) =
      ((Real.exp (latticeDispersion a ω * a / 2)) ^ (2 * k) -
        1 / (Real.exp (latticeDispersion a ω * a / 2)) ^ (2 * k)) / 2 := by
  have hexp : Real.exp (latticeDispersion a ω * (k : ℝ) * a) =
      Real.exp (latticeDispersion a ω * a / 2) ^ (2 * k) := by
    have hmul : latticeDispersion a ω * (k : ℝ) * a =
        ((2 * k : ℕ) : ℝ) * (latticeDispersion a ω * a / 2) := by
      push_cast
      ring
    rw [hmul, Real.exp_nat_mul]
  rw [Real.sinh_eq, Real.exp_neg, one_div, hexp]

private theorem sinhKappaIv_sound (n t oNum oDen k : ℕ) (hod : 0 < oDen) (ht : 0 < t)
    (hsqrt0 : 0 ≤ ((Fiv.ofNat 1).add (yIv n t oNum oDen).sq).lo)
    (hrpk0 : 0 < ((rPlusIv n t oNum oDen).pow (2 * k)).lo) :
    let a := (t : ℝ) / ((n : ℝ) + 1)
    let ω := (oNum : ℝ) / (oDen : ℝ)
    (sinhKappaIv n t oNum oDen k).contains (Real.sinh (latticeDispersion a ω * (k : ℝ) * a)) := by
  intro a ω
  have hrp := rPlusIv_sound n t oNum oDen hod ht hsqrt0
  have hpow := Fiv.pow_sound hrp (2 * k)
  have h1 : (Fiv.ofNat 1).contains (1 : ℝ) := by simpa using Fiv.ofNat_sound 1
  have hinv := Fiv.div_sound h1 hpow hrpk0
  have hsub := Fiv.sub_sound hpow hinv
  have hdiv := Fiv.divNat_sound hsub two_pos
  simpa [sinhKappaIv, sinh_nat_mul_eq_exp_half, a, ω] using hdiv

private theorem discretePrefactorIv_sound (n t oNum oDen : ℕ) (hod : 0 < oDen) (ht : 0 < t)
    (hsqrt0 : 0 ≤ ((Fiv.ofNat 1).add (yIv n t oNum oDen).sq).lo)
    (hrp1 : 0 < ((rPlusIv n t oNum oDen).pow (2 * 1)).lo)
    (hrpN : 0 < ((rPlusIv n t oNum oDen).pow (2 * (n + 1))).lo)
    (hden : 0 < (((Fiv.ofNat 2).mul piIv).mul
      ((aIv n t).mul (sinhKappaIv n t oNum oDen (n + 1)))).lo)
    (harg : 0 ≤ ((sinhKappaIv n t oNum oDen 1).div (((Fiv.ofNat 2).mul piIv).mul
      ((aIv n t).mul (sinhKappaIv n t oNum oDen (n + 1))))).lo) :
    let a := (t : ℝ) / ((n : ℝ) + 1)
    let ω := (oNum : ℝ) / (oDen : ℝ)
    (discretePrefactorIv n t oNum oDen).contains (discretePrefactor n a ω) := by
  intro a ω
  have hs1 := sinhKappaIv_sound n t oNum oDen 1 hod ht hsqrt0 hrp1
  have hsN := sinhKappaIv_sound n t oNum oDen (n + 1) hod ht hsqrt0 hrpN
  have hs1' : (sinhKappaIv n t oNum oDen 1).contains
      (Real.sinh (latticeDispersion a ω * a)) := by simpa [a, ω] using hs1
  have hsN' : (sinhKappaIv n t oNum oDen (n + 1)).contains
      (Real.sinh (latticeDispersion a ω * ((n : ℝ) + 1) * a)) := by
    simpa [a, ω, Nat.cast_succ] using hsN
  have h2pi := Fiv.mul_sound (by simpa using Fiv.ofNat_sound 2 : (Fiv.ofNat 2).contains (2 : ℝ))
    piIv_sound
  have haN := Fiv.mul_sound (aIv_sound n t) hsN'
  have hden_iv := Fiv.mul_sound h2pi haN
  have hdiv := Fiv.div_sound hs1' hden_iv hden
  have hsq := Fiv.sqrt_sound hdiv harg
  simpa [discretePrefactorIv, discretePrefactor, a, ω, mul_assoc] using hsq

private theorem continuumPrefactorIv_sound (t oNum oDen : ℕ) (hod : 0 < oDen)
    (hoT : (oNum : ℝ) / (oDen : ℝ) * (t : ℝ) ≤ 8)
    (hexp : 0 < ((Fiv.ofRat (oNum : ℤ) oDen).mul (Fiv.ofNat t)).expPow8.lo)
    (hden : 0 < (((Fiv.ofNat 2).mul piIv).mul
      (((Fiv.ofRat (oNum : ℤ) oDen).mul (Fiv.ofNat t)).sinhPow8)).lo)
    (harg : 0 ≤ ((Fiv.ofRat (oNum : ℤ) oDen).div (((Fiv.ofNat 2).mul piIv).mul
      (((Fiv.ofRat (oNum : ℤ) oDen).mul (Fiv.ofNat t)).sinhPow8))).lo) :
    let ω := (oNum : ℝ) / (oDen : ℝ)
    (continuumPrefactorIv t oNum oDen).contains
      (Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * (t : ℝ))))) := by
  intro ω
  have ho : (Fiv.ofRat (oNum : ℤ) oDen).contains ω := by
    simpa [ω] using Fiv.ofRat_sound (oNum : ℤ) hod
  have ht_iv : (Fiv.ofNat t).contains (t : ℝ) := Fiv.ofNat_sound t
  have hwT := Fiv.mul_sound ho ht_iv
  have hwT_nn : 0 ≤ ω * (t : ℝ) := by positivity
  have hwT_abs : |ω * (t : ℝ)| ≤ 8 := by rwa [abs_of_nonneg hwT_nn]
  have hsT := Fiv.sinhPow8_sound hwT hwT_abs hexp
  have h2pi := Fiv.mul_sound (by simpa using Fiv.ofNat_sound 2 : (Fiv.ofNat 2).contains (2 : ℝ))
    piIv_sound
  have hden_iv := Fiv.mul_sound h2pi hsT
  have hdiv := Fiv.div_sound ho hden_iv hden
  simpa [continuumPrefactorIv, ω, mul_assoc] using Fiv.sqrt_sound hdiv harg

private theorem discreteGreenMidIv_sound (n t oNum oDen : ℕ) (hn : 2 ≤ n) (hod : 0 < oDen)
    (ht : 0 < t)
    (hsqrt0 : 0 ≤ ((Fiv.ofNat 1).add (yIv n t oNum oDen).sq).lo)
    (hrp1 : 0 < ((rPlusIv n t oNum oDen).pow (2 * 1)).lo)
    (hrpN : 0 < ((rPlusIv n t oNum oDen).pow (2 * (n + 1))).lo)
    (hrpm1 : 0 < ((rPlusIv n t oNum oDen).pow (2 * ((n - 1) / 2 + 1))).lo)
    (hrpm2 : 0 < ((rPlusIv n t oNum oDen).pow (2 * (n - (n - 1) / 2))).lo)
    (hdenG : 0 < ((sinhKappaIv n t oNum oDen 1).mul (sinhKappaIv n t oNum oDen (n + 1))).lo) :
    let a := (t : ℝ) / ((n : ℝ) + 1)
    let ω := (oNum : ℝ) / (oDen : ℝ)
    let m := (n - 1) / 2
    (discreteGreenMidIv n t oNum oDen).contains
      (discreteGreen n a ω ⟨m, by omega⟩ ⟨m, by omega⟩) := by
  intro a ω m
  have ha : 0 < a := by positivity
  have hs1 := sinhKappaIv_sound n t oNum oDen 1 hod ht hsqrt0 hrp1
  have hsN := sinhKappaIv_sound n t oNum oDen (n + 1) hod ht hsqrt0 hrpN
  have hsm1 := sinhKappaIv_sound n t oNum oDen (m + 1) hod ht hsqrt0 hrpm1
  have hsm2 := sinhKappaIv_sound n t oNum oDen (n - m) hod ht hsqrt0 hrpm2
  have hs1' : (sinhKappaIv n t oNum oDen 1).contains
      (Real.sinh (latticeDispersion a ω * a)) := by simpa [a, ω] using hs1
  have hsN' : (sinhKappaIv n t oNum oDen (n + 1)).contains
      (Real.sinh (latticeDispersion a ω * a * ((n : ℝ) + 1))) := by
    have heq : latticeDispersion a ω * ((n + 1 : ℕ) : ℝ) * a =
        latticeDispersion a ω * a * ((n : ℝ) + 1) := by
      rw [Nat.cast_succ]
      ring
    simpa [a, ω, ← heq] using hsN
  have hsm1' : (sinhKappaIv n t oNum oDen (m + 1)).contains
      (Real.sinh (latticeDispersion a ω * a * (min (m : ℝ) (m : ℝ) + 1))) := by
    have heq : latticeDispersion a ω * ((m + 1 : ℕ) : ℝ) * a =
        latticeDispersion a ω * a * (min (m : ℝ) (m : ℝ) + 1) := by
      rw [min_self, Nat.cast_succ]
      ring
    change (sinhKappaIv n t oNum oDen (m + 1)).contains
      (Real.sinh (latticeDispersion a ω * ((m + 1 : ℕ) : ℝ) * a)) at hsm1
    rwa [heq] at hsm1
  have hle : m ≤ n := Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have hsm2' : (sinhKappaIv n t oNum oDen (n - m)).contains
      (Real.sinh (latticeDispersion a ω * a * ((n : ℝ) - max (m : ℝ) (m : ℝ)))) := by
    have heq : latticeDispersion a ω * ((n - m : ℕ) : ℝ) * a =
        latticeDispersion a ω * a * ((n : ℝ) - max (m : ℝ) (m : ℝ)) := by
      rw [max_self, Nat.cast_sub hle]
      ring
    change (sinhKappaIv n t oNum oDen (n - m)).contains
      (Real.sinh (latticeDispersion a ω * ((n - m : ℕ) : ℝ) * a)) at hsm2
    rwa [heq] at hsm2
  have hnum := Fiv.mul_sound (aIv_sound n t) (Fiv.mul_sound hsm1' hsm2')
  have hden := Fiv.mul_sound hs1' hsN'
  have hdiv := Fiv.div_sound hnum hden hdenG
  have hG :
      a * (Real.sinh (latticeDispersion a ω * a * (min (m : ℝ) (m : ℝ) + 1)) *
          Real.sinh (latticeDispersion a ω * a * ((n : ℝ) - max (m : ℝ) (m : ℝ)))) /
        (Real.sinh (latticeDispersion a ω * a) *
          Real.sinh (latticeDispersion a ω * a * ((n : ℝ) + 1))) =
      discreteGreen n a ω ⟨m, by omega⟩ ⟨m, by omega⟩ := by
    unfold discreteGreen
    dsimp only
    field_simp [ha.ne']
  rwa [hG] at hdiv

private theorem evalRow_sound (r : EvalRow) (hok : rowCheck r = true) :
    2 ≤ r.n ∧ 0 < r.t ∧ 0 < r.omegaNum ∧ 0 < r.omegaDen ∧
    let a := (r.t : ℝ) / ((r.n : ℝ) + 1)
    let ω := (r.omegaNum : ℝ) / (r.omegaDen : ℝ)
    let m := (r.n - 1) / 2
    ((r.kappaLo : ℝ) / 1000000 < latticeDispersion a ω ∧
      latticeDispersion a ω < (r.kappaHi : ℝ) / 1000000) ∧
    ((r.ratioLo : ℝ) / 1000000 <
      discretePrefactor r.n a ω / Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * r.t))) ∧
      discretePrefactor r.n a ω / Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * r.t))) <
        (r.ratioHi : ℝ) / 1000000) ∧
    (∃ hm : m < r.n,
      (r.gMidLo : ℝ) / 1000000 < discreteGreen r.n a ω ⟨m, hm⟩ ⟨m, hm⟩ ∧
      discreteGreen r.n a ω ⟨m, hm⟩ ⟨m, hm⟩ < (r.gMidHi : ℝ) / 1000000) := by
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, ht⟩, ho⟩, hod⟩, hoT_int⟩, ha0⟩, hsqrt0⟩, hrp0⟩, hrp1⟩, hrpN⟩,
      hrpm1⟩, hrpm2⟩, hdenD⟩, hargD⟩, hexpC⟩, hdenC⟩, hargC⟩, hcPre⟩, hdenG⟩, hwinK⟩, hwinR⟩, hwinG⟩
  have hoT : (r.omegaNum : ℝ) / (r.omegaDen : ℝ) * (r.t : ℝ) ≤ 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hod)]
    exact_mod_cast hoT_int
  have hK := kappaIv_sound r.n r.t r.omegaNum r.omegaDen hod ht ha0 hsqrt0 hrp0
  have hD := discretePrefactorIv_sound r.n r.t r.omegaNum r.omegaDen hod ht hsqrt0 hrp1 hrpN
    hdenD hargD
  have hC := continuumPrefactorIv_sound r.t r.omegaNum r.omegaDen hod hoT hexpC hdenC hargC
  have hR : (prefactorRatioIv r.n r.t r.omegaNum r.omegaDen).contains
      (discretePrefactor r.n ((r.t : ℝ) / ((r.n : ℝ) + 1)) ((r.omegaNum : ℝ) / (r.omegaDen : ℝ)) /
        Real.sqrt (((r.omegaNum : ℝ) / (r.omegaDen : ℝ)) /
          (2 * Real.pi * Real.sinh (((r.omegaNum : ℝ) / (r.omegaDen : ℝ)) * (r.t : ℝ))))) :=
    Fiv.div_sound hD hC hcPre
  have hG := discreteGreenMidIv_sound r.n r.t r.omegaNum r.omegaDen hn hod ht hsqrt0 hrp1 hrpN
    hrpm1 hrpm2 hdenG
  have hden_pos : 0 < 1000000 := by decide
  have hm : (r.n - 1) / 2 < r.n := by omega
  have hK_win := Fiv.inStrictWindow_sound hK hden_pos hwinK
  have hR_win := Fiv.inStrictWindow_sound hR hden_pos hwinR
  have hG_win := Fiv.inStrictWindow_sound hG hden_pos hwinG
  refine ⟨hn, ht, ho, hod, ?_, ?_, hm, ?_⟩
  · simpa using hK_win
  · simpa using hR_win
  · simpa using hG_win

/-- Evaluated admissible parameter configurations covering `(N, T, ω)`. -/
def evaluatedRows : List EvalRow :=
  [ { n := 2,  t := 1, omegaNum := 1, omegaDen := 2,
      kappaLo := 499422,  kappaHi := 499424,
      ratioLo := 1002356, ratioHi := 1002358,
      gMidLo := 217207,   gMidHi := 217209 },
    { n := 4,  t := 2, omegaNum := 1, omegaDen := 1,
      kappaLo := 993450,  kappaHi := 993452,
      ratioLo := 1016740, ratioHi := 1016742,
      gMidLo := 361083,   gMidHi := 361085 },
    { n := 7,  t := 2, omegaNum := 1, omegaDen := 1,
      kappaLo := 997413,  kappaHi := 997415,
      ratioLo := 1006580, ratioHi := 1006582,
      gMidLo := 377316,   gMidHi := 377318 },
    { n := 11, t := 2, omegaNum := 1, omegaDen := 1,
      kappaLo := 998845,  kappaHi := 998847,
      ratioLo := 1002930, ratioHi := 1002932,
      gMidLo := 379239,   gMidHi := 379241 },
    { n := 14, t := 2, omegaNum := 1, omegaDen := 1,
      kappaLo := 999260,  kappaHi := 999262,
      ratioLo := 1001876, ratioHi := 1001878,
      gMidLo := 378573,   gMidHi := 378575 },
    { n := 7,  t := 4, omegaNum := 2, omegaDen := 1,
      kappaLo := 1924846, kappaHi := 1924848,
      ratioLo := 1228864, ratioHi := 1228866,
      gMidLo := 223403,   gMidHi := 223405 },
    { n := 14, t := 4, omegaNum := 2, omegaDen := 1,
      kappaLo := 1977023, kappaHi := 1977025,
      ratioLo := 1065160, ratioHi := 1065162,
      gMidLo := 241355,   gMidHi := 241357 } ]

private theorem evaluatedRows_check : evaluatedRows.all rowCheck = true := by
  decide +kernel

private theorem defaultContinuumGreenMid_check :
    let wIv := Fiv.ofRat (1 : ℤ) 1
    let wTIv := wIv.mul (Fiv.ofNat 2)
    let wT2Iv := wTIv.divNat 2
    (0 < wTIv.expPow8.lo) &&
    (0 < wT2Iv.expPow8.lo) &&
    (0 < (wIv.mul wTIv.sinhPow8).lo) &&
    (continuumGreenMidIv 2 1 1).inStrictWindow 380796 380798 1000000 = true := by
  decide +kernel

private theorem defaultDiscretePrefactor_check :
    let s1 := sinhKappaIv 7 2 1 1 1
    let sN := sinhKappaIv 7 2 1 1 8
    let den := ((Fiv.ofNat 2).mul piIv).mul ((aIv 7 2).mul sN)
    let arg := s1.div den
    (0 ≤ ((Fiv.ofNat 1).add (yIv 7 2 1 1).sq).lo) &&
    (0 < ((rPlusIv 7 2 1 1).pow 2).lo) &&
    (0 < ((rPlusIv 7 2 1 1).pow 16).lo) &&
    (0 < den.lo) &&
    (0 ≤ arg.lo) &&
    (discretePrefactorIv 7 2 1 1).inStrictWindow 210858 210861 1000000 = true := by
  decide +kernel

/-- Kernel-checked certificate proposition (`prop:certificate`). -/
theorem prop_certificate :
    (∀ r ∈ evaluatedRows,
      2 ≤ r.n ∧ 0 < r.t ∧ 0 < r.omegaNum ∧ 0 < r.omegaDen ∧
      let a := (r.t : ℝ) / ((r.n : ℝ) + 1)
      let ω := (r.omegaNum : ℝ) / (r.omegaDen : ℝ)
      let m := (r.n - 1) / 2
      ((r.kappaLo : ℝ) / 1000000 < latticeDispersion a ω ∧
        latticeDispersion a ω < (r.kappaHi : ℝ) / 1000000) ∧
      ((r.ratioLo : ℝ) / 1000000 <
        discretePrefactor r.n a ω / Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * r.t))) ∧
        discretePrefactor r.n a ω / Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * r.t))) <
          (r.ratioHi : ℝ) / 1000000) ∧
      (∃ hm : m < r.n,
        (r.gMidLo : ℝ) / 1000000 < discreteGreen r.n a ω ⟨m, hm⟩ ⟨m, hm⟩ ∧
        discreteGreen r.n a ω ⟨m, hm⟩ ⟨m, hm⟩ < (r.gMidHi : ℝ) / 1000000)) ∧
    ((380796 : ℝ) / 1000000 < Real.sinh 1 ^ 2 / (1 * Real.sinh 2) ∧
      Real.sinh 1 ^ 2 / (1 * Real.sinh 2) < (380798 : ℝ) / 1000000) ∧
    ((210858 : ℝ) / 1000000 < discretePrefactor 7 (2 / 8) 1 ∧
      discretePrefactor 7 (2 / 8) 1 < (210861 : ℝ) / 1000000) := by
  refine ⟨fun r hr => evalRow_sound r (List.all_eq_true.mp evaluatedRows_check r hr), ?_, ?_⟩
  · have hchk := defaultContinuumGreenMid_check
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hexp1, hexp2⟩, hden⟩, hwin⟩
    have h1 : (Fiv.ofRat (1 : ℤ) 1).contains (1 : ℝ) := by simpa using Fiv.ofRat_sound 1 one_pos
    have h2 : (Fiv.ofNat 2).contains (2 : ℝ) := Fiv.ofNat_sound 2
    have hwT := Fiv.mul_sound h1 h2
    have hsT := Fiv.sinhPow8_sound hwT (by norm_num : |(1 : ℝ) * 2| ≤ 8) (by simpa using hexp1)
    have hwT2 := Fiv.divNat_sound hwT two_pos
    have hsT2 := Fiv.sinhPow8_sound hwT2 (by norm_num : |(1 : ℝ) * 2 / 2| ≤ 8)
      (by simpa using hexp2)
    have hdiv := Fiv.div_sound (Fiv.sq_sound hsT2) (Fiv.mul_sound h1 hsT) (by simpa using hden)
    have hid : ((1 : ℝ) * 2 / 2) = 1 ∧ ((1 : ℝ) * 2) = 2 := by constructor <;> norm_num
    have hwin' := Fiv.inStrictWindow_sound hdiv (by decide : 0 < 1000000) hwin
    simpa [continuumGreenMidIv, hid] using hwin'
  · have hchk := defaultDiscretePrefactor_check
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hsq, hrp1⟩, hrp8⟩, hden⟩, harg⟩, hwin⟩
    have hD := discretePrefactorIv_sound 7 2 1 1 one_pos two_pos hsq hrp1 hrp8 hden harg
    have hwin' := Fiv.inStrictWindow_sound hD (by decide : 0 < 1000000) hwin
    have ha : ((2 : ℝ) / ((7 : ℝ) + 1)) = (2 / 8 : ℝ) := by norm_num
    have ho : ((1 : ℝ) / (1 : ℝ)) = (1 : ℝ) := by norm_num
    simpa [Nat.cast_ofNat, ha, ho] using hwin'

end

end BotgeAnalysisLean
