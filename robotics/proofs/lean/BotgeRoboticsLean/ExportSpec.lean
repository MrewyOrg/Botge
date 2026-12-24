/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeRoboticsLean.Paper

/-!
# Deterministic JSON specification exporter

Prints `robotics/proofs/spec.json`.
-/

def specJson : String :=
  "{\n" ++
  "  \"schema_version\": 1,\n" ++
  "  \"constants\": {\n" ++
  "    \"min_emotes\": 1,\n" ++
  "    \"max_emotes\": 4,\n" ++
  "    \"z_base\": \"1/5\",\n" ++
  "    \"l1\": \"9/20\",\n" ++
  "    \"l2\": \"2/5\",\n" ++
  "    \"d_grip\": \"3/50\",\n" ++
  "    \"rho_min\": \"1/5\",\n" ++
  "    \"rho_max\": \"4/5\",\n" ++
  "    \"tile_w\": \"1/10\",\n" ++
  "    \"tile_h\": \"1/10\",\n" ++
  "    \"tile_depth_base\": \"3/100\",\n" ++
  "    \"tile_depth_ov\": \"1/100\",\n" ++
  "    \"col_spacing\": \"13/100\",\n" ++
  "    \"layer_step_y\": \"-11/500\",\n" ++
  "    \"stage_y\": \"-21/50\",\n" ++
  "    \"rail_top_z\": \"1/50\",\n" ++
  "    \"place_z\": \"7/100\",\n" ++
  "    \"bag_x\": \"-2/5\",\n" ++
  "    \"bag_y\": \"-1/10\",\n" ++
  "    \"bag_half_x\": \"13/200\",\n" ++
  "    \"bag_half_y\": \"11/200\",\n" ++
  "    \"bag_rim_z\": \"7/50\",\n" ++
  "    \"clear_z\": \"9/25\",\n" ++
  "    \"m1\": \"4/5\",\n" ++
  "    \"c1\": \"9/40\",\n" ++
  "    \"i1_com\": \"27/2000\",\n" ++
  "    \"m2\": \"3/5\",\n" ++
  "    \"c2\": \"1/5\",\n" ++
  "    \"i2_com\": \"1/125\",\n" ++
  "    \"alpha\": \"83/400\",\n" ++
  "    \"beta\": \"4/125\",\n" ++
  "    \"gamma\": \"27/500\",\n" ++
  "    \"gravity\": \"981/100\",\n" ++
  "    \"max_column_nudge\": \"1/100\",\n" ++
  "    \"max_park_kick\": \"1/2\"\n" ++
  "  },\n" ++
  "  \"bounds\": {\n" ++
  "    \"col_gap_min\": \"3/100\",\n" ++
  "    \"overlay_gap_min\": \"3/250\",\n" ++
  "    \"c2_min\": \"-43/48\",\n" ++
  "    \"c2_max\": \"37/48\",\n" ++
  "    \"det_m_min\": \"27/10000\",\n" ++
  "    \"trace_m_max\": \"139/400\",\n" ++
  "    \"lambda_min_lower\": \"27/3475\",\n" ++
  "    \"quintic_ds_max\": \"15/8\",\n" ++
  "    \"rim_clearance_min\": \"17/100\"\n" ++
  "  },\n" ++
  "  \"certificates\": {\n" ++
  "    \"tolerance_pow2\": -80,\n" ++
  "    \"sin_q2_abs_min\": {\"num\": 25787269048613132034637711, " ++
    "\"den\": 58028439341502200385896448},\n" ++
  "    \"jacobian_det_min\": {\"num\": 696256264312554564935218197, " ++
    "\"den\": 48357032784585166988247040000},\n" ++
  "    \"lambda_min_decimal\": {\"num\": 27, \"den\": 3475}\n" ++
  "  },\n" ++
  "  \"required_theorems\": [\n" ++
  "    \"BotgeRoboticsLean.Paper.def_compose_layout\",\n" ++
  "    \"BotgeRoboticsLean.Paper.thm_layout_separation\",\n" ++
  "    \"BotgeRoboticsLean.Paper.thm_workspace_reachability\",\n" ++
  "    \"BotgeRoboticsLean.Paper.def_fk_ik_5r\",\n" ++
  "    \"BotgeRoboticsLean.Paper.thm_ik_soundness\",\n" ++
  "    \"BotgeRoboticsLean.Paper.thm_jacobian_nonsingular\",\n" ++
  "    \"BotgeRoboticsLean.Paper.def_pitch_dynamics\",\n" ++
  "    \"BotgeRoboticsLean.Paper.thm_inertia_spd\",\n" ++
  "    \"BotgeRoboticsLean.Paper.thm_coriolis_passivity\",\n" ++
  "    \"BotgeRoboticsLean.Paper.thm_lyapunov_stability\",\n" ++
  "    \"BotgeRoboticsLean.Paper.thm_quintic_clearance\",\n" ++
  "    \"BotgeRoboticsLean.Paper.prop_robotics_certificate\",\n" ++
  "    \"BotgeRoboticsLean.Paper.thm_nudged_envelope\",\n" ++
  "    \"BotgeRoboticsLean.Paper.thm_legal_pick_orders\"\n" ++
  "  ],\n" ++
  "  \"theorems\": [\n" ++
  "    {\"tex\": \"def:compose-layout\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.def_compose_layout\"},\n" ++
  "    {\"tex\": \"thm:layout-separation\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.thm_layout_separation\"},\n" ++
  "    {\"tex\": \"thm:workspace-reachability\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.thm_workspace_reachability\"},\n" ++
  "    {\"tex\": \"def:fk-ik-5r\", \"lean\": \"BotgeRoboticsLean.Paper.def_fk_ik_5r\"},\n" ++
  "    {\"tex\": \"thm:ik-soundness\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.thm_ik_soundness\"},\n" ++
  "    {\"tex\": \"thm:jacobian-nonsingular\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.thm_jacobian_nonsingular\"},\n" ++
  "    {\"tex\": \"def:pitch-dynamics\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.def_pitch_dynamics\"},\n" ++
  "    {\"tex\": \"thm:inertia-spd\", \"lean\": \"BotgeRoboticsLean.Paper.thm_inertia_spd\"},\n" ++
  "    {\"tex\": \"thm:coriolis-passivity\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.thm_coriolis_passivity\"},\n" ++
  "    {\"tex\": \"thm:lyapunov-stability\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.thm_lyapunov_stability\"},\n" ++
  "    {\"tex\": \"thm:quintic-clearance\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.thm_quintic_clearance\"},\n" ++
  "    {\"tex\": \"prop:robotics-certificate\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.prop_robotics_certificate\"},\n" ++
  "    {\"tex\": \"thm:nudged-envelope\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.thm_nudged_envelope\"},\n" ++
  "    {\"tex\": \"thm:legal-pick-orders\", \"lean\": " ++
    "\"BotgeRoboticsLean.Paper.thm_legal_pick_orders\"}\n" ++
  "  ]\n" ++
  "}\n"

def main : IO Unit :=
  IO.print specJson
