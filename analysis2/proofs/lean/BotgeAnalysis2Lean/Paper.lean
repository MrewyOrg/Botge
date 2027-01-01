/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.HilbertComplex
public import BotgeAnalysis2Lean.Core.MixedHodge
public import BotgeAnalysis2Lean.Core.HodgeDirac
public import BotgeAnalysis2Lean.Core.HodgeDiracSpectral
public import BotgeAnalysis2Lean.Core.FEEC
public import BotgeAnalysis2Lean.Discrete.WeightedComplex
public import BotgeAnalysis2Lean.Discrete.InvarianceEuler
public import BotgeAnalysis2Lean.Discrete.DiscreteTorus
public import BotgeAnalysis2Lean.Flat.FlatCalculus
public import BotgeAnalysis2Lean.Flat.SobolevMultipliers
public import BotgeAnalysis2Lean.Flat.FlatHodge
public import BotgeAnalysis2Lean.Flat.TorusBridge
public import BotgeAnalysis2Lean.Curved.RoughMetric
public import BotgeAnalysis2Lean.Curved.LipschitzMetric
public import BotgeAnalysis2Lean.Curved.CurvedFEEC
public import BotgeAnalysis2Lean.Curved.SmoothMetric
public import BotgeAnalysis2Lean.Kahler.Dolbeault
public import BotgeAnalysis2Lean.Kahler.CurvedKahlerIdentities
public import BotgeAnalysis2Lean.Kahler.CurvedKahler
public import BotgeAnalysis2Lean.Kahler.HodgeRiemann
public import BotgeAnalysis2Lean.Frontiers.BochnerRigidity
public import BotgeAnalysis2Lean.Frontiers.McKeanSinger
public import BotgeAnalysis2Lean.Frontiers.TwistedHodge
public import BotgeAnalysis2Lean.Frontiers.PeriodicKatoSqrt

/-!
# Theorem-to-LaTeX Label Registry (`botge-analysis2.tex`)

Thin theorem aliases mapping each of the 26 capstone theorems in `BotgeAnalysis2Lean` to its
canonical `\label{...}` in `analysis2/docs/botge-analysis2.tex` (matching
`BotgeAnalysis2Lean.AuditAxioms.texLabels`).
-/

namespace BotgeAnalysis2Lean.Paper

@[expose] public section

/-- Label `thm:hilbert-complex-closed` (Theorem 0.1a). -/
alias thm_closed_range_hodge :=
  BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_closed_range_hodge

/-- Label `thm:hilbert-complex-compact` (Theorem 0.1b). -/
alias thm_compactness_fredholm_resolvent :=
  BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_compactness_fredholm_resolvent

/-- Label `thm:mixed-hodge` (Theorem 0.2). -/
alias thm_mixed_hodge_well_posed :=
  BotgeAnalysis2Lean.Core.HilbertComplexAt.thm_mixed_hodge_well_posed

/-- Label `thm:hodge-dirac-selfadjoint` (Theorem 0.3a). -/
alias thm_hodge_dirac_self_adjoint :=
  BotgeAnalysis2Lean.Core.thm_hodge_dirac_self_adjoint

/-- Label `thm:hodge-dirac-spectral` (Theorem 0.3b). -/
alias thm_hodge_dirac_spectral_functional_calculus :=
  BotgeAnalysis2Lean.Core.thm_hodge_dirac_spectral_functional_calculus

/-- Label `thm:feec-convergence` (Theorem 0.4, quasi-optimal mixed error). -/
alias quasi_optimal_mixed_error :=
  BotgeAnalysis2Lean.Core.quasi_optimal_mixed_error

/-- Label `thm:feec-convergence` (Theorem 0.4, uniform stability and spectral convergence). -/
alias thm_feec_convergence_and_spectral :=
  BotgeAnalysis2Lean.Core.thm_feec_convergence_and_spectral

/-- Label `thm:discrete-hodge` (Theorem 1.1). -/
alias thm_discrete_hodge_helmholtz :=
  BotgeAnalysis2Lean.Discrete.FiniteCochainComplex.thm_discrete_hodge_helmholtz

/-- Label `thm:discrete-invariance-euler` (Theorem 1.2). -/
alias thm_discrete_invariance_and_euler_poincare :=
  BotgeAnalysis2Lean.Discrete.thm_discrete_invariance_and_euler_poincare

/-- Label `thm:discrete-torus` (Theorem 1.3). -/
alias thm_discrete_torus_hodge_spectrum :=
  BotgeAnalysis2Lean.Discrete.thm_discrete_torus_hodge_spectrum

/-- Label `thm:flat-exterior-bochner` (Theorem 2.1). -/
alias thm_flat_exterior_bochner :=
  BotgeAnalysis2Lean.Flat.thm_flat_exterior_bochner

/-- Label `thm:sobolev-embedding-rellich-multiplier` (Theorem 2.2). -/
alias thm_sobolev_embedding_rellich_multiplier :=
  BotgeAnalysis2Lean.Flat.thm_sobolev_embedding_rellich_multiplier

/-- Label `thm:flat-hodge-dirac-cohomology` (Theorem 2.3). -/
alias thm_flat_hodge_dirac_cohomology :=
  BotgeAnalysis2Lean.Flat.thm_flat_hodge_dirac_cohomology

/-- Label `thm:flat-hodge-dirac-cohomology` (Theorem 2.3, smooth Hodge decomposition). -/
alias smoothHodge_decomp :=
  BotgeAnalysis2Lean.Flat.smoothHodge_decomp

/-- Label `thm:flat-hodge-dirac-cohomology` (Theorem 2.3, flat Dirac spectral calculus). -/
alias flatDirac_spectral_functional_calculus :=
  BotgeAnalysis2Lean.Flat.flatDirac_spectral_functional_calculus

/-- Label `thm:rescaled-dft-bridge` (Theorem 2.4). -/
alias thm_rescaled_dft_bridge :=
  BotgeAnalysis2Lean.Flat.thm_rescaled_dft_bridge

/-- Label `thm:rough-curved-hodge-dirac` (Theorem 3.1). -/
alias thm_rough_curved_hodge_dirac :=
  BotgeAnalysis2Lean.Curved.thm_rough_curved_hodge_dirac

/-- Label `thm:lipschitz-garding-gaffney-spectrum` (Theorem 3.2). -/
alias thm_lipschitz_garding_gaffney_spectrum :=
  BotgeAnalysis2Lean.Curved.thm_lipschitz_garding_gaffney_spectrum

/-- Label `thm:curved-feec-fourier-galerkin` (Theorem 3.3). -/
alias thm_curved_feec_fourier_galerkin :=
  BotgeAnalysis2Lean.Curved.thm_curved_feec_fourier_galerkin

/-- Label `thm:smooth-curved-hodge` (Theorem 3.4). -/
alias thm_smooth_curved_hodge :=
  BotgeAnalysis2Lean.Curved.thm_smooth_curved_hodge

/-- Label `thm:flat-dolbeault-hodge` (Theorem 4.1). -/
alias thm_flat_dolbeault_hodge :=
  BotgeAnalysis2Lean.Kahler.thm_flat_dolbeault_hodge

/-- Label `thm:flat-hard-lefschetz` (Theorem 4.2). -/
alias thm_flat_hard_lefschetz :=
  BotgeAnalysis2Lean.Kahler.thm_flat_hard_lefschetz

/-- Label `thm:curved-kahler-identities` (Theorem 4.3). -/
alias thm_curved_kahler_identities :=
  BotgeAnalysis2Lean.Kahler.thm_curved_kahler_identities

/-- Label `thm:curved-kahler-hodge` (Theorem 4.4). -/
alias thm_curved_kahler_hodge :=
  BotgeAnalysis2Lean.Kahler.thm_curved_kahler_hodge

/-- Label `thm:curved-hodge-riemann` (Theorem 4.5). -/
alias thm_curved_hodge_riemann :=
  BotgeAnalysis2Lean.Kahler.thm_curved_hodge_riemann

/-- Label `thm:curved-bochner-rigidity` (Theorem 5.1). -/
alias thm_curved_bochner_rigidity :=
  BotgeAnalysis2Lean.Frontiers.thm_curved_bochner_rigidity

/-- Label `thm:heat-mckean-singer` (Theorem 5.2). -/
alias thm_heat_mckean_singer :=
  BotgeAnalysis2Lean.Frontiers.thm_heat_mckean_singer

/-- Label `thm:witten-twisted-hodge` (Theorem 5.3). -/
alias thm_witten_twisted_hodge :=
  BotgeAnalysis2Lean.Frontiers.thm_witten_twisted_hodge

/-- Label `thm:akm-kato-dirac` (Theorem 5.4). -/
alias thm_akm_kato_dirac :=
  BotgeAnalysis2Lean.Frontiers.thm_akm_kato_dirac

end

end BotgeAnalysis2Lean.Paper
