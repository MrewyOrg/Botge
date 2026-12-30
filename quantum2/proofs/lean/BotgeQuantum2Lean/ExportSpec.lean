/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeQuantum2Lean.Paper

/-!
# Deterministic JSON theorem-index exporter

Prints `quantum2/proofs/spec.json` directly from the theorem-to-label manifest. Contains zero
numerical certificates or runtime parameters.
-/

/-- Canonical JSON theorem-index manifest for `BotgeQuantum2Lean`. -/
def specJson : String :=
  "{\n" ++
  "  \"schema_version\": 1,\n" ++
  "  \"required_theorems\": [\n" ++
  "    \"BotgeQuantum2Lean.Core.thm_selfadjoint_resolvent\",\n" ++
  "    \"BotgeQuantum2Lean.Core.thm_stone_unitary_group\",\n" ++
  "    \"BotgeQuantum2Lean.Core.thm_spectral_stone_formula\",\n" ++
  "    \"BotgeQuantum2Lean.Core.thm_rage_theorem\",\n" ++
  "    \"BotgeQuantum2Lean.PhaseSpace.thm_stone_von_neumann\",\n" ++
  "    \"BotgeQuantum2Lean.PhaseSpace.thm_wigner_moyal\",\n" ++
  "    \"BotgeQuantum2Lean.PhaseSpace.thm_bargmann_husimi\",\n" ++
  "    \"BotgeQuantum2Lean.PhaseSpace.thm_metaplectic_mehler\",\n" ++
  "    \"BotgeQuantum2Lean.Dynamics.thm_free_schrodinger_strichartz\",\n" ++
  "    \"BotgeQuantum2Lean.Dynamics.thm_kato_rellich_hydrogen\",\n" ++
  "    \"BotgeQuantum2Lean.Dynamics.thm_trotter_heat_kernel\",\n" ++
  "    \"BotgeQuantum2Lean.Dynamics.thm_golden_thompson\",\n" ++
  "    \"BotgeQuantum2Lean.Semiclassical.thm_weyl_quantization\",\n" ++
  "    \"BotgeQuantum2Lean.Semiclassical.thm_calderon_vaillancourt\",\n" ++
  "    \"BotgeQuantum2Lean.Semiclassical.thm_moyal_stationary_phase\",\n" ++
  "    \"BotgeQuantum2Lean.Semiclassical.thm_sharp_garding\",\n" ++
  "    \"BotgeQuantum2Lean.SpectralAsymptotics.thm_schatten_integral\",\n" ++
  "    \"BotgeQuantum2Lean.SpectralAsymptotics.thm_birman_schwinger_lieb_thirring\",\n" ++
  "    \"BotgeQuantum2Lean.SpectralAsymptotics.thm_egorov_theorem\",\n" ++
  "    \"BotgeQuantum2Lean.SpectralAsymptotics.thm_semiclassical_weyl_law\"\n" ++
  "  ],\n" ++
  "  \"theorems\": [\n" ++
  "    {\"tex\": \"thm:q2-selfadjoint-resolvent\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Core.thm_selfadjoint_resolvent\"},\n" ++
  "    {\"tex\": \"thm:q2-stone-unitary-group\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Core.thm_stone_unitary_group\"},\n" ++
  "    {\"tex\": \"thm:q2-spectral-stone-formula\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Core.thm_spectral_stone_formula\"},\n" ++
  "    {\"tex\": \"thm:q2-rage-theorem\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Core.thm_rage_theorem\"},\n" ++
  "    {\"tex\": \"thm:q2-stone-von-neumann\", \"lean\": " ++
    "\"BotgeQuantum2Lean.PhaseSpace.thm_stone_von_neumann\"},\n" ++
  "    {\"tex\": \"thm:q2-wigner-moyal\", \"lean\": " ++
    "\"BotgeQuantum2Lean.PhaseSpace.thm_wigner_moyal\"},\n" ++
  "    {\"tex\": \"thm:q2-bargmann-husimi\", \"lean\": " ++
    "\"BotgeQuantum2Lean.PhaseSpace.thm_bargmann_husimi\"},\n" ++
  "    {\"tex\": \"thm:q2-metaplectic-mehler\", \"lean\": " ++
    "\"BotgeQuantum2Lean.PhaseSpace.thm_metaplectic_mehler\"},\n" ++
  "    {\"tex\": \"thm:q2-free-schrodinger-strichartz\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Dynamics.thm_free_schrodinger_strichartz\"},\n" ++
  "    {\"tex\": \"thm:q2-kato-rellich-hydrogen\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Dynamics.thm_kato_rellich_hydrogen\"},\n" ++
  "    {\"tex\": \"thm:q2-trotter-heat-kernel\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Dynamics.thm_trotter_heat_kernel\"},\n" ++
  "    {\"tex\": \"thm:q2-golden-thompson\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Dynamics.thm_golden_thompson\"},\n" ++
  "    {\"tex\": \"thm:q2-weyl-quantization\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Semiclassical.thm_weyl_quantization\"},\n" ++
  "    {\"tex\": \"thm:q2-calderon-vaillancourt\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Semiclassical.thm_calderon_vaillancourt\"},\n" ++
  "    {\"tex\": \"thm:q2-moyal-stationary-phase\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Semiclassical.thm_moyal_stationary_phase\"},\n" ++
  "    {\"tex\": \"thm:q2-sharp-garding\", \"lean\": " ++
    "\"BotgeQuantum2Lean.Semiclassical.thm_sharp_garding\"},\n" ++
  "    {\"tex\": \"thm:q2-schatten-integral\", \"lean\": " ++
    "\"BotgeQuantum2Lean.SpectralAsymptotics.thm_schatten_integral\"},\n" ++
  "    {\"tex\": \"thm:q2-birman-schwinger-lieb-thirring\", \"lean\": " ++
    "\"BotgeQuantum2Lean.SpectralAsymptotics.thm_birman_schwinger_lieb_thirring\"},\n" ++
  "    {\"tex\": \"thm:q2-egorov-theorem\", \"lean\": " ++
    "\"BotgeQuantum2Lean.SpectralAsymptotics.thm_egorov_theorem\"},\n" ++
  "    {\"tex\": \"thm:q2-semiclassical-weyl-law\", \"lean\": " ++
    "\"BotgeQuantum2Lean.SpectralAsymptotics.thm_semiclassical_weyl_law\"}\n" ++
  "  ]\n" ++
  "}\n"

/-- Entrypoint writing the JSON theorem-index manifest to stdout. -/
def main : IO Unit :=
  IO.print specJson
