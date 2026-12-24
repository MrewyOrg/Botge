/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeOrbitalLean.Paper

/-!
# Deterministic JSON specification exporter

Prints `orbital/proofs/spec.json` directly from the verified Lean constants.
-/

open BotgeOrbitalLean

def specJson : String :=
  "{\n" ++
  "  \"schema_version\": 1,\n" ++
  "  \"constants\": {\n" ++
  "    \"gravity\": \"1\",\n" ++
  "    \"num_bodies\": 3,\n" ++
  "    \"max_tokens\": 6,\n" ++
  "    \"tolerance_pow2\": -80,\n" ++
  "    \"energy_drift_max\": \"1/1000\",\n" ++
  "    \"ang_mom_drift_max\": \"1/1000000000\"\n" ++
  "  },\n" ++
  "  \"scenarios\": [\n" ++
  "    {\n" ++
  "      \"name\": \"classic\",\n" ++
  "      \"masses\": [\"1\", \"1\", \"1\"],\n" ++
  "      \"positions\": [[\"-1\", \"0\"], [\"3/5\", \"-4/5\"], [\"2/5\", \"4/5\"]],\n" ++
  "      \"momenta\": [[\"1/4\", \"-1/4\"], [\"-1/2\", \"1/5\"], [\"1/4\", \"1/20\"]],\n" ++
  "      \"ds\": \"3/1000\",\n" ++
  "      \"horizon\": \"14\",\n" ++
  "      \"rho\": \"1/200\",\n" ++
  "      \"ang_mom\": \"-21/100\",\n" ++
  "      \"kinetic\": \"6/25\",\n" ++
  "      \"inertia\": \"14/5\",\n" ++
  "      \"inertia_dot\": \"-57/50\",\n" ++
  "      \"sundman_floor_num\": " ++ toString classicSpec.sundmanFloor.num ++ ",\n" ++
  "      \"sundman_floor_den\": " ++ toString classicSpec.sundmanFloor.den ++ "\n" ++
  "    },\n" ++
  "    {\n" ++
  "      \"name\": \"pythagorean\",\n" ++
  "      \"masses\": [\"3\", \"4\", \"5\"],\n" ++
  "      \"positions\": [[\"1\", \"3\"], [\"-2\", \"-1\"], [\"1\", \"-1\"]],\n" ++
  "      \"momenta\": [[\"0\", \"0\"], [\"0\", \"0\"], [\"0\", \"0\"]],\n" ++
  "      \"ds\": \"1/100\",\n" ++
  "      \"horizon\": \"14\",\n" ++
  "      \"rho\": \"1/200\",\n" ++
  "      \"ang_mom\": \"0\",\n" ++
  "      \"kinetic\": \"0\",\n" ++
  "      \"inertia\": \"60\",\n" ++
  "      \"inertia_dot\": \"0\",\n" ++
  "      \"exact_energy\": \"" ++ toString pythagoreanH0.num ++ "/" ++
    toString pythagoreanH0.den ++ "\",\n" ++
  "      \"sundman_floor_num\": " ++ toString pythagoreanSpec.sundmanFloor.num ++ ",\n" ++
  "      \"sundman_floor_den\": " ++ toString pythagoreanSpec.sundmanFloor.den ++ "\n" ++
  "    },\n" ++
  "    {\n" ++
  "      \"name\": \"unstable-lagrange\",\n" ++
  "      \"masses\": [\"1\", \"1\", \"1\"],\n" ++
  "      \"positions\": [[\"1\", \"0\"], [\"-1/2\", \"97/112\"], [\"-1/2\", \"-97/112\"]],\n" ++
  "      \"momenta\": [[\"1/25\", \"19/25\"], [\"-1899/2800\", \"-19/50\"], " ++
        "[\"1787/2800\", \"-19/50\"]],\n" ++
  "      \"ds\": \"2/250\",\n" ++
  "      \"horizon\": \"14\",\n" ++
  "      \"rho\": \"1/200\",\n" ++
  "      \"ang_mom\": \"357523/156800\",\n" ++
  "      \"kinetic\": \"1360469/1568000\",\n" ++
  "      \"inertia\": \"18817/6272\",\n" ++
  "      \"inertia_dot\": \"3/25\",\n" ++
  "      \"sundman_floor_num\": " ++ toString unstableLagrangeSpec.sundmanFloor.num ++ ",\n" ++
  "      \"sundman_floor_den\": " ++ toString unstableLagrangeSpec.sundmanFloor.den ++ "\n" ++
  "    }\n" ++
  "  ],\n" ++
  "  \"certificates\": {\n" ++
  "    \"tolerance_pow2\": -80,\n" ++
  "    \"cbrt2_lo\": \"" ++ toString cbrt2Lo ++ "\",\n" ++
  "    \"sqrt2_lo\": \"" ++ toString sqrt2Lo ++ "\",\n" ++
  "    \"sqrt23_27_lo\": \"" ++ toString sqrt2327Lo ++ "\",\n" ++
  "    \"sqrt16_5_lo\": \"" ++ toString sqrt165Lo ++ "\",\n" ++
  "    \"sqrt13_5_lo\": \"" ++ toString sqrt135Lo ++ "\",\n" ++
  "    \"sqrt_lag_lo\": \"" ++ toString sqrtLagLo ++ "\"\n" ++
  "  },\n" ++
  "  \"required_theorems\": [\n" ++
  "    \"BotgeOrbitalLean.Paper.def_three_body_system\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_conserved_invariants\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_jacobi_reduction\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_lagrange_jacobi\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_sundman_inequality\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_sundman_no_triple_collision\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_positive_energy_dispersion\",\n" ++
  "    \"BotgeOrbitalLean.Paper.def_equilateral_lagrange\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_gascheau_routh_quartic\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_gascheau_routh_stability\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_equal_mass_instability\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_levi_civita_regularization\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_logh_equivalence\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_symplectic_flow\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_yoshida4_integrator\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_shape_sphere_saari\",\n" ++
  "    \"BotgeOrbitalLean.Paper.thm_tangent_liouville\",\n" ++
  "    \"BotgeOrbitalLean.Paper.prop_orbital_certificate\"\n" ++
  "  ],\n" ++
  "  \"theorems\": [\n" ++
  "    {\"tex\": \"def:three-body-system\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.def_three_body_system\"},\n" ++
  "    {\"tex\": \"thm:conserved-invariants\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_conserved_invariants\"},\n" ++
  "    {\"tex\": \"thm:jacobi-reduction\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_jacobi_reduction\"},\n" ++
  "    {\"tex\": \"thm:lagrange-jacobi\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_lagrange_jacobi\"},\n" ++
  "    {\"tex\": \"thm:sundman-inequality\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_sundman_inequality\"},\n" ++
  "    {\"tex\": \"thm:sundman-no-triple-collision\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_sundman_no_triple_collision\"},\n" ++
  "    {\"tex\": \"thm:positive-energy-dispersion\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_positive_energy_dispersion\"},\n" ++
  "    {\"tex\": \"def:equilateral-lagrange\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.def_equilateral_lagrange\"},\n" ++
  "    {\"tex\": \"thm:gascheau-routh-quartic\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_gascheau_routh_quartic\"},\n" ++
  "    {\"tex\": \"thm:gascheau-routh-stability\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_gascheau_routh_stability\"},\n" ++
  "    {\"tex\": \"thm:equal-mass-instability\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_equal_mass_instability\"},\n" ++
  "    {\"tex\": \"thm:levi-civita-regularization\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_levi_civita_regularization\"},\n" ++
  "    {\"tex\": \"thm:logh-equivalence\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_logh_equivalence\"},\n" ++
  "    {\"tex\": \"thm:symplectic-flow\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_symplectic_flow\"},\n" ++
  "    {\"tex\": \"thm:yoshida4-integrator\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_yoshida4_integrator\"},\n" ++
  "    {\"tex\": \"thm:shape-sphere-saari\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_shape_sphere_saari\"},\n" ++
  "    {\"tex\": \"thm:tangent-liouville\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.thm_tangent_liouville\"},\n" ++
  "    {\"tex\": \"prop:orbital-certificate\", \"lean\": " ++
    "\"BotgeOrbitalLean.Paper.prop_orbital_certificate\"}\n" ++
  "  ]\n" ++
  "}\n"

def main : IO Unit :=
  IO.print specJson
