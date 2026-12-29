/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.CayleyResolvent
public import BotgeQuantum2Lean.Core.StoneTheorem
public import BotgeQuantum2Lean.Core.StoneFormula
public import BotgeQuantum2Lean.Core.RAGE
public import BotgeQuantum2Lean.PhaseSpace.StoneVonNeumann
public import BotgeQuantum2Lean.PhaseSpace.WignerTransform
public import BotgeQuantum2Lean.PhaseSpace.BargmannHusimi
public import BotgeQuantum2Lean.PhaseSpace.Mehler
public import BotgeQuantum2Lean.Dynamics.DispersiveStrichartz
public import BotgeQuantum2Lean.Dynamics.HardyHydrogen
public import BotgeQuantum2Lean.Dynamics.TrotterHeatKernel
public import BotgeQuantum2Lean.Dynamics.GoldenThompson
public import BotgeQuantum2Lean.Semiclassical.WeylQuantization
public import BotgeQuantum2Lean.Semiclassical.CalderonVaillancourt
public import BotgeQuantum2Lean.Semiclassical.StationaryPhase
public import BotgeQuantum2Lean.Semiclassical.SharpGarding
public import BotgeQuantum2Lean.SpectralAsymptotics.IntegralOperators
public import BotgeQuantum2Lean.SpectralAsymptotics.LiebThirring
public import BotgeQuantum2Lean.SpectralAsymptotics.Egorov
public import BotgeQuantum2Lean.SpectralAsymptotics.WeylLaw

/-!
# Theorem-to-LaTeX Label Registry (`botge-quantum2.tex`)

Thin theorem aliases mapping each audited theorem in `BotgeQuantum2Lean` to its canonical
`\label{...}` in `quantum2/docs/botge-quantum2.tex` (matching
`BotgeQuantum2Lean.AuditAxioms.texLabels`).
-/

namespace BotgeQuantum2Lean.Paper

@[expose] public section

/-- Label `thm:q2-selfadjoint-resolvent` (Part 0, Theorem 0.1). -/
alias thm_selfadjoint_resolvent :=
  BotgeQuantum2Lean.Core.thm_selfadjoint_resolvent

/-- Label `thm:q2-stone-unitary-group` (Part 0, Theorem 0.2). -/
alias thm_stone_unitary_group :=
  BotgeQuantum2Lean.Core.thm_stone_unitary_group

/-- Label `thm:q2-spectral-stone-formula` (Part 0, Theorem 0.3). -/
alias thm_spectral_stone_formula :=
  BotgeQuantum2Lean.Core.thm_spectral_stone_formula

/-- Label `thm:q2-rage-theorem` (Part 0, Theorem 0.4). -/
alias thm_rage_theorem :=
  BotgeQuantum2Lean.Core.thm_rage_theorem

/-- Label `thm:q2-stone-von-neumann` (Part I, Theorem 1.1). -/
alias thm_stone_von_neumann :=
  BotgeQuantum2Lean.PhaseSpace.thm_stone_von_neumann

/-- Label `thm:q2-wigner-moyal` (Part I, Theorem 1.2). -/
alias thm_wigner_moyal :=
  BotgeQuantum2Lean.PhaseSpace.thm_wigner_moyal

/-- Label `thm:q2-bargmann-husimi` (Part I, Theorem 1.3). -/
alias thm_bargmann_husimi :=
  BotgeQuantum2Lean.PhaseSpace.thm_bargmann_husimi

/-- Label `thm:q2-metaplectic-mehler` (Part I, Theorem 1.4). -/
alias thm_metaplectic_mehler :=
  BotgeQuantum2Lean.PhaseSpace.thm_metaplectic_mehler

/-- Label `thm:q2-free-schrodinger-strichartz` (Part II, Theorem 2.1). -/
alias thm_free_schrodinger_strichartz :=
  BotgeQuantum2Lean.Dynamics.thm_free_schrodinger_strichartz

/-- Label `thm:q2-kato-rellich-hydrogen` (Part II, Theorem 2.2). -/
alias thm_kato_rellich_hydrogen :=
  BotgeQuantum2Lean.Dynamics.thm_kato_rellich_hydrogen

/-- Label `thm:q2-trotter-heat-kernel` (Part II, Theorem 2.3). -/
alias thm_trotter_heat_kernel :=
  BotgeQuantum2Lean.Dynamics.thm_trotter_heat_kernel

/-- Label `thm:q2-golden-thompson` (Part II, Theorem 2.4). -/
alias thm_golden_thompson :=
  BotgeQuantum2Lean.Dynamics.thm_golden_thompson

/-- Label `thm:q2-weyl-quantization` (Part III, Theorem 3.1). -/
alias thm_weyl_quantization :=
  BotgeQuantum2Lean.Semiclassical.thm_weyl_quantization

/-- Label `thm:q2-calderon-vaillancourt` (Part III, Theorem 3.2). -/
alias thm_calderon_vaillancourt :=
  BotgeQuantum2Lean.Semiclassical.thm_calderon_vaillancourt

/-- Label `thm:q2-moyal-stationary-phase` (Part III, Theorem 3.3). -/
alias thm_moyal_stationary_phase :=
  BotgeQuantum2Lean.Semiclassical.thm_moyal_stationary_phase

/-- Label `thm:q2-sharp-garding` (Part III, Theorem 3.4). -/
alias thm_sharp_garding :=
  BotgeQuantum2Lean.Semiclassical.thm_sharp_garding

/-- Label `thm:q2-schatten-integral` (Part IV, Theorem 4.1). -/
alias thm_schatten_integral :=
  BotgeQuantum2Lean.SpectralAsymptotics.thm_schatten_integral

/-- Label `thm:q2-birman-schwinger-lieb-thirring` (Part IV, Theorem 4.2). -/
alias thm_birman_schwinger_lieb_thirring :=
  BotgeQuantum2Lean.SpectralAsymptotics.thm_birman_schwinger_lieb_thirring

/-- Label `thm:q2-egorov-theorem` (Part IV, Theorem 4.3). -/
alias thm_egorov_theorem :=
  BotgeQuantum2Lean.SpectralAsymptotics.thm_egorov_theorem

/-- Label `thm:q2-semiclassical-weyl-law` (Part IV, Theorem 4.4). -/
alias thm_semiclassical_weyl_law :=
  BotgeQuantum2Lean.SpectralAsymptotics.thm_semiclassical_weyl_law

end

end BotgeQuantum2Lean.Paper
