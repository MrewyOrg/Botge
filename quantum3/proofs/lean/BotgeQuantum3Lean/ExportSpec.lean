/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeQuantum3Lean.Paper

/-!
# Deterministic JSON theorem-index exporter

Prints `quantum3/proofs/spec.json` directly from the theorem-to-label manifest. Contains zero
numerical certificates or runtime parameters.
-/

/-- Canonical JSON theorem-index manifest for `BotgeQuantum3Lean`. -/
def specJson : String :=
  "{\n" ++
  "  \"schema_version\": 1,\n" ++
  "  \"required_theorems\": [\n" ++
  "    \"BotgeQuantum3Lean.Scattering.thm_wave_operators_cook\",\n" ++
  "    \"BotgeQuantum3Lean.Scattering.thm_kato_rosenblum_pearson\",\n" ++
  "    \"BotgeQuantum3Lean.Scattering.thm_mourre_virial_lap\",\n" ++
  "    \"BotgeQuantum3Lean.Scattering.thm_enss_phase_space\",\n" ++
  "    \"BotgeQuantum3Lean.ManyBody.thm_fermionic_fock_lt\",\n" ++
  "    \"BotgeQuantum3Lean.ManyBody.thm_ims_hvz\",\n" ++
  "    \"BotgeQuantum3Lean.ManyBody.thm_thomas_fermi\",\n" ++
  "    \"BotgeQuantum3Lean.ManyBody.thm_stability_of_matter\",\n" ++
  "    \"BotgeQuantum3Lean.Magnetic.thm_magnetic_diamagnetic\",\n" ++
  "    \"BotgeQuantum3Lean.Magnetic.thm_landau_magnetic_translations\",\n" ++
  "    \"BotgeQuantum3Lean.Magnetic.thm_semiclassical_measures\",\n" ++
  "    \"BotgeQuantum3Lean.Magnetic.thm_defect_measure_invariance\",\n" ++
  "    \"BotgeQuantum3Lean.Nonlinear.thm_nls_wellposedness\",\n" ++
  "    \"BotgeQuantum3Lean.Nonlinear.thm_nls_conservation_virial\",\n" ++
  "    \"BotgeQuantum3Lean.Nonlinear.thm_hartree_mean_field\",\n" ++
  "    \"BotgeQuantum3Lean.Nonlinear.thm_quantum_ergodicity\"\n" ++
  "  ],\n" ++
  "  \"theorems\": [\n" ++
  "    {\"tex\": \"thm:q3-wave-operators-cook\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Scattering.thm_wave_operators_cook\"},\n" ++
  "    {\"tex\": \"thm:q3-kato-rosenblum-pearson\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Scattering.thm_kato_rosenblum_pearson\"},\n" ++
  "    {\"tex\": \"thm:q3-mourre-virial-lap\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Scattering.thm_mourre_virial_lap\"},\n" ++
  "    {\"tex\": \"thm:q3-enss-phase-space\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Scattering.thm_enss_phase_space\"},\n" ++
  "    {\"tex\": \"thm:q3-fermionic-fock-lt\", \"lean\": " ++
    "\"BotgeQuantum3Lean.ManyBody.thm_fermionic_fock_lt\"},\n" ++
  "    {\"tex\": \"thm:q3-ims-hvz\", \"lean\": " ++
    "\"BotgeQuantum3Lean.ManyBody.thm_ims_hvz\"},\n" ++
  "    {\"tex\": \"thm:q3-thomas-fermi\", \"lean\": " ++
    "\"BotgeQuantum3Lean.ManyBody.thm_thomas_fermi\"},\n" ++
  "    {\"tex\": \"thm:q3-stability-of-matter\", \"lean\": " ++
    "\"BotgeQuantum3Lean.ManyBody.thm_stability_of_matter\"},\n" ++
  "    {\"tex\": \"thm:q3-magnetic-diamagnetic\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Magnetic.thm_magnetic_diamagnetic\"},\n" ++
  "    {\"tex\": \"thm:q3-landau-magnetic-translations\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Magnetic.thm_landau_magnetic_translations\"},\n" ++
  "    {\"tex\": \"thm:q3-semiclassical-measures\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Magnetic.thm_semiclassical_measures\"},\n" ++
  "    {\"tex\": \"thm:q3-defect-measure-invariance\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Magnetic.thm_defect_measure_invariance\"},\n" ++
  "    {\"tex\": \"thm:q3-nls-wellposedness\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Nonlinear.thm_nls_wellposedness\"},\n" ++
  "    {\"tex\": \"thm:q3-nls-conservation-virial\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Nonlinear.thm_nls_conservation_virial\"},\n" ++
  "    {\"tex\": \"thm:q3-hartree-mean-field\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Nonlinear.thm_hartree_mean_field\"},\n" ++
  "    {\"tex\": \"thm:q3-quantum-ergodicity\", \"lean\": " ++
    "\"BotgeQuantum3Lean.Nonlinear.thm_quantum_ergodicity\"}\n" ++
  "  ]\n" ++
  "}\n"

/-- Entrypoint writing the JSON theorem-index manifest to stdout. -/
def main : IO Unit :=
  IO.print specJson
