/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeTheoremLean.Paper

/-!
# Deterministic JSON theorem-index exporter

Prints `theorem/proofs/spec.json` directly from the theorem-to-label manifest. Contains zero
numerical certificates or runtime parameters.
-/

/-- Canonical JSON theorem-index manifest for `BotgeTheoremLean`. -/
def specJson : String :=
  "{\n" ++
  "  \"schema_version\": 1,\n" ++
  "  \"required_theorems\": [\n" ++
  "    \"BotgeTheoremLean.thm_botge_theorem\",\n" ++
  "    \"BotgeTheoremLean.thm_botge_wavelet_boost\",\n" ++
  "    \"BotgeTheoremLean.thm_botge_contrast_norm\",\n" ++
  "    \"BotgeTheoremLean.thm_botge_bony_compositing\",\n" ++
  "    \"BotgeTheoremLean.thm_botge_contrast_paralinearization\"\n" ++
  "  ],\n" ++
  "  \"theorems\": [\n" ++
  "    { \"tex\": \"thm:botge-theorem\", \"lean\": \"BotgeTheoremLean.thm_botge_theorem\" },\n" ++
  "    { \"tex\": \"thm:botge-wavelet-boost\", " ++
  "\"lean\": \"BotgeTheoremLean.thm_botge_wavelet_boost\" },\n" ++
  "    { \"tex\": \"thm:botge-contrast-norm\", " ++
  "\"lean\": \"BotgeTheoremLean.thm_botge_contrast_norm\" },\n" ++
  "    { \"tex\": \"thm:botge-bony-compositing\", " ++
  "\"lean\": \"BotgeTheoremLean.thm_botge_bony_compositing\" },\n" ++
  "    {\n" ++
  "      \"tex\": \"thm:botge-contrast-paralinearization\",\n" ++
  "      \"lean\": \"BotgeTheoremLean.thm_botge_contrast_paralinearization\"\n" ++
  "    }\n" ++
  "  ]\n" ++
  "}\n"

/-- Entrypoint writing the JSON theorem-index manifest to stdout. -/
def main : IO Unit :=
  IO.print specJson
