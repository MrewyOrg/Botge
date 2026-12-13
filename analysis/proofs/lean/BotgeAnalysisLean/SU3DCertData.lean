/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.FixedInterval

/-!
# Verified Fixed-Point Witness Data for D-Dimensional SU(3) Certificate (`prop:su3d-certificate`)

Precomputed `2⁻⁸⁰` fixed-point witness enclosures for the 6 strong-coupling `SU(3)` rows across
`D ∈ {3, 4}`, checked inside the Lean kernel (`SU3DCertBounds`).
-/

namespace BotgeAnalysisLean

@[expose] public section

/-- Certified 6-decimal `D`-dimensional `SU(3)` strong-coupling observables. -/
structure SU3DEvalRow where
  /-- Spacetime dimension `D ∈ {3, 4}`. -/
  dim : ℕ
  /-- Rational coupling numerator. -/
  betaNum : ℕ
  /-- Rational coupling denominator. -/
  betaDen : ℕ
  /-- Lower bound on `10⁶ * z₁(β)`. -/
  plaqZLo : ℤ
  /-- Upper bound on `10⁶ * z₁(β)`. -/
  plaqZHi : ℤ
  /-- Lower bound on `10⁶ * η(β)`. -/
  etaLo : ℤ
  /-- Upper bound on `10⁶ * η(β)`. -/
  etaHi : ℤ
  /-- Lower bound on `10⁶ * σ_sc(D, β)`. -/
  sigmaLBlo : ℤ
  /-- Upper bound on `10⁶ * σ_sc(D, β)`. -/
  sigmaLBhi : ℤ
  /-- Lower bound on `10⁶ * m_G(D, β)`. -/
  massGapLBlo : ℤ
  /-- Upper bound on `10⁶ * m_G(D, β)`. -/
  massGapLBhi : ℤ
  deriving DecidableEq

/-- Kernel-checked Bessel and Bars–Creutz witnesses for one `(D, β)` row. -/
structure SU3DRowWitness where
  /-- Target 6-decimal observable row. -/
  row : SU3DEvalRow
  /-- Minimum Bessel order on Bars–Creutz tails at `x₁ = β / 3`. -/
  m1 : ℕ
  /-- Certified `(interval, kBes)` witnesses for `I_0(x₁), ..., I_6(x₁)`. -/
  ws1 : List (Fiv × ℕ)
  /-- Upper bound enclosure on `(96 / 7) * besselTailEnv m1 x₁ ^ 3`. -/
  err1 : Fiv
  /-- Witness enclosure for `z₁(β)`. -/
  z1W : Fiv

/-- Certified Bessel interval list for `β = 1 / 1000`. -/
def wsBeta1000 : List (Fiv × ℕ) :=
  [ (⟨1208925853195902174982491, 1208925853195902174982498⟩, 6)
  , (⟨201487639400877605995, 201487639400877606003⟩, 6)
  , (⟨16790636539005371, 16790636539005379⟩, 6)
  , (⟨932813138895, 932813138903⟩, 6)
  , (⟨38867213, 38867221⟩, 6)
  , (⟨1295, 1303⟩, 6)
  , (⟨0, 8⟩, 6) ]

/-- Certified Bessel interval list for `β = 1 / 500`. -/
def wsBeta500 : List (Fiv × ℕ) :=
  [ (⟨1208925953939723974250881, 1208925953939723974250888⟩, 6)
  , (⟨402975295592391984199, 402975295592391984207⟩, 6)
  , (⟨67162548021647785, 67162548021647793⟩, 6)
  , (⟨7462505266640, 7462505266648⟩, 6)
  , (⟨621875434, 621875442⟩, 6)
  , (⟨41458, 41466⟩, 6)
  , (⟨2, 10⟩, 6) ]

/-- Certified Bessel interval list for `β = 1 / 250`. -/
def wsBeta250 : List (Fiv × ℕ) :=
  [ (⟨1208926356915053147918120, 1208926356915053147918127⟩, 6)
  , (⟨805950725509887474201, 805950725509887474209⟩, 6)
  , (⟨268650221936613455, 268650221936613463⟩, 6)
  , (⟨59700047108133, 59700047108141⟩, 6)
  , (⟨9950007629, 9950007637⟩, 6)
  , (⟨1326667, 1326675⟩, 6)
  , (⟨147, 155⟩, 6) ]

/-- Certified Bessel interval list for `β = 1 / 400`. -/
def wsBeta400 : List (Fiv × ℕ) :=
  [ (⟨1208926029497593078416050, 1208926029497593078416057⟩, 6)
  , (⟨503719135231712336794, 503719135231712336802⟩, 6)
  , (⟨104941483470105521, 104941483470105529⟩, 6)
  , (⟨14575205826646, 14575205826654⟩, 6)
  , (⟨1518250593, 1518250601⟩, 6)
  , (⟨126520, 126528⟩, 6)
  , (⟨8, 16⟩, 6) ]

/-- Uniform Bars–Creutz remainder interval for small strong-coupling `β`. -/
def errSmall : Fiv := ⟨0, 14⟩

/-- Certified `2⁻⁸⁰` enclosure of `z₁(1 / 1000)`. -/
def z1Beta1000 : Fiv := ⟨1208925853197768034489433, 1208925853197768034489558⟩
/-- Certified `2⁻⁸⁰` enclosure of `z₁(1 / 500)`. -/
def z1Beta500 : Fiv := ⟨1208925953954652716866067, 1208925953954652716866192⟩
/-- Certified `2⁻⁸⁰` enclosure of `z₁(1 / 250)`. -/
def z1Beta250 : Fiv := ⟨1208926357034512968724386, 1208926357034512968724511⟩
/-- Certified `2⁻⁸⁰` enclosure of `z₁(1 / 400)`. -/
def z1Beta400 : Fiv := ⟨1208926029526752602103924, 1208926029526752602104049⟩

/-- Witness data for `D = 3, β = 1 / 1000`. -/
def su3dWitness0 : SU3DRowWitness where
  row :=
    { dim := 3, betaNum := 1, betaDen := 1000,
      plaqZLo := 1000000, plaqZHi := 1000001,
      etaLo := 1000, etaHi := 1001,
      sigmaLBlo := 1842934, sigmaLBhi := 1842935,
      massGapLBlo := 9251753, massGapLBhi := 9251754 }
  m1 := 3
  ws1 := wsBeta1000
  err1 := errSmall
  z1W := z1Beta1000

/-- Witness data for `D = 3, β = 1 / 500`. -/
def su3dWitness1 : SU3DRowWitness where
  row :=
    { dim := 3, betaNum := 1, betaDen := 500,
      plaqZLo := 1000000, plaqZHi := 1000001,
      etaLo := 2001, etaHi := 2002,
      sigmaLBlo := 1149315, sigmaLBhi := 1149316,
      massGapLBlo := 6477275, massGapLBhi := 6477276 }
  m1 := 3
  ws1 := wsBeta500
  err1 := errSmall
  z1W := z1Beta500

/-- Witness data for `D = 3, β = 1 / 250`. -/
def su3dWitness2 : SU3DRowWitness where
  row :=
    { dim := 3, betaNum := 1, betaDen := 250,
      plaqZLo := 1000000, plaqZHi := 1000001,
      etaLo := 4007, etaHi := 4008,
      sigmaLBlo := 455223, sigmaLBhi := 455224,
      massGapLBlo := 3700908, massGapLBhi := 3700909 }
  m1 := 3
  ws1 := wsBeta250
  err1 := errSmall
  z1W := z1Beta250

/-- Witness data for `D = 4, β = 1 / 1000`. -/
def su3dWitness3 : SU3DRowWitness where
  row :=
    { dim := 4, betaNum := 1, betaDen := 1000,
      plaqZLo := 1000000, plaqZHi := 1000001,
      etaLo := 1000, etaHi := 1001,
      sigmaLBlo := 1332109, sigmaLBhi := 1332110,
      massGapLBlo := 7208451, massGapLBhi := 7208452 }
  m1 := 3
  ws1 := wsBeta1000
  err1 := errSmall
  z1W := z1Beta1000

/-- Witness data for `D = 4, β = 1 / 500`. -/
def su3dWitness4 : SU3DRowWitness where
  row :=
    { dim := 4, betaNum := 1, betaDen := 500,
      plaqZLo := 1000000, plaqZHi := 1000001,
      etaLo := 2001, etaHi := 2002,
      sigmaLBlo := 638489, sigmaLBhi := 638490,
      massGapLBlo := 4433973, massGapLBhi := 4433974 }
  m1 := 3
  ws1 := wsBeta500
  err1 := errSmall
  z1W := z1Beta500

/-- Witness data for `D = 4, β = 1 / 400`. -/
def su3dWitness5 : SU3DRowWitness where
  row :=
    { dim := 4, betaNum := 1, betaDen := 400,
      plaqZLo := 1000000, plaqZHi := 1000001,
      etaLo := 2502, etaHi := 2503,
      sigmaLBlo := 415110, sigmaLBhi := 415111,
      massGapLBlo := 3540454, massGapLBhi := 3540455 }
  m1 := 3
  ws1 := wsBeta400
  err1 := errSmall
  z1W := z1Beta400

/-- Ordered list of all 6 certified `D`-dimensional `SU(3)` witness rows. -/
def su3dWitnesses : List SU3DRowWitness :=
  [ su3dWitness0, su3dWitness1, su3dWitness2, su3dWitness3, su3dWitness4, su3dWitness5 ]

/-- Canonical list of certified `D`-dimensional `SU(3)` rows for `spec.json` export. -/
def su3dEvaluatedRows : List SU3DEvalRow :=
  su3dWitnesses.map (·.row)

end

end BotgeAnalysisLean
