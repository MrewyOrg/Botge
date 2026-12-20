/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgePqcLean.Paper

/-!
# Deterministic JSON specification exporter

Prints `pqc/proofs/spec.json` directly from the verified Lean constants.
-/

open BotgePqcLean

/-- Canonical JSON specification emitted from `BotgePqcLean`. -/
def specJson : String :=
  "{\n" ++
  "  \"schema_version\": 1,\n" ++
  "  \"ml_kem\": {\n" ++
  "    \"q\": " ++ toString mlKemQ ++ ",\n" ++
  "    \"n\": " ++ toString mlKemN ++ ",\n" ++
  "    \"m\": " ++ toString mlKemM ++ ",\n" ++
  "    \"zeta\": " ++ toString mlKemZeta ++ ",\n" ++
  "    \"k\": " ++ toString mlKemK ++ ",\n" ++
  "    \"eta1\": " ++ toString mlKemEta1 ++ ",\n" ++
  "    \"eta2\": " ++ toString mlKemEta2 ++ ",\n" ++
  "    \"du\": " ++ toString mlKemDu ++ ",\n" ++
  "    \"dv\": " ++ toString mlKemDv ++ ",\n" ++
  "    \"mont_r\": " ++ toString mlKemMontR ++ ",\n" ++
  "    \"q_inv\": " ++ toString mlKemQInv ++ ",\n" ++
  "    \"q_inv_signed\": " ++ toString mlKemQInvSigned ++ ",\n" ++
  "    \"barrett_s\": " ++ toString mlKemBarrettS ++ ",\n" ++
  "    \"barrett_v\": " ++ toString mlKemBarrettV ++ ",\n" ++
  "    \"max_noise_bound\": " ++ toString mlKemMaxNoise ++ ",\n" ++
  "    \"compress_bounds\": [\n" ++
  "      {\"d\": 1, \"max_err\": " ++ toString (compressErrBound 1) ++ "},\n" ++
  "      {\"d\": 4, \"max_err\": " ++ toString (compressErrBound 4) ++ "},\n" ++
  "      {\"d\": 5, \"max_err\": " ++ toString (compressErrBound 5) ++ "},\n" ++
  "      {\"d\": 10, \"max_err\": " ++ toString (compressErrBound 10) ++ "},\n" ++
  "      {\"d\": 11, \"max_err\": " ++ toString (compressErrBound 11) ++ "}\n" ++
  "    ]\n" ++
  "  },\n" ++
  "  \"ml_dsa\": {\n" ++
  "    \"q\": " ++ toString mlDsaQ ++ ",\n" ++
  "    \"n\": " ++ toString mlDsaN ++ ",\n" ++
  "    \"zeta\": " ++ toString mlDsaZeta ++ ",\n" ++
  "    \"k\": " ++ toString mlDsaK ++ ",\n" ++
  "    \"l\": " ++ toString mlDsaL ++ ",\n" ++
  "    \"eta\": " ++ toString mlDsaEta ++ ",\n" ++
  "    \"d\": " ++ toString mlDsaD ++ ",\n" ++
  "    \"tau\": " ++ toString mlDsaTau ++ ",\n" ++
  "    \"beta\": " ++ toString mlDsaBeta ++ ",\n" ++
  "    \"gamma1\": " ++ toString mlDsaGamma1 ++ ",\n" ++
  "    \"gamma2\": " ++ toString mlDsaGamma2 ++ ",\n" ++
  "    \"mont_r\": " ++ toString mlDsaMontR ++ ",\n" ++
  "    \"q_inv\": " ++ toString mlDsaQInv ++ "\n" ++
  "  },\n" ++
  "  \"protocol\": {\n" ++
  "    \"chunk_size_bytes\": 65536,\n" ++
  "    \"envelope_version\": 1,\n" ++
  "    \"audit_chain_version\": 1,\n" ++
  "    \"kem_domain\": \"botge-pqc-kem-v1\",\n" ++
  "    \"sig_domain\": \"botge-pqc-sig-v1\",\n" ++
  "    \"merkle_leaf_prefix\": " ++ toString merkleLeafPrefix ++ ",\n" ++
  "    \"merkle_node_prefix\": " ++ toString merkleNodePrefix ++ ",\n" ++
  "    \"audit_domain\": \"botge-pqc-audit-v1\"\n" ++
  "  },\n" ++
  "  \"required_theorems\": [\n" ++
  "    \"BotgePqcLean.Paper.def_fips_parameters\",\n" ++
  "    \"BotgePqcLean.Paper.thm_fips_primality_and_roots\",\n" ++
  "    \"BotgePqcLean.Paper.thm_montgomery_reduction\",\n" ++
  "    \"BotgePqcLean.Paper.thm_barrett_reduction\",\n" ++
  "    \"BotgePqcLean.Paper.thm_butterfly_invertibility\",\n" ++
  "    \"BotgePqcLean.Paper.thm_mldsa_ntt_isomorphism\",\n" ++
  "    \"BotgePqcLean.Paper.thm_mlkem_incomplete_ntt\",\n" ++
  "    \"BotgePqcLean.Paper.thm_mlkem_compress_bound\",\n" ++
  "    \"BotgePqcLean.Paper.thm_mlkem_decryption_correctness\",\n" ++
  "    \"BotgePqcLean.Paper.thm_mldsa_round_and_decompose\",\n" ++
  "    \"BotgePqcLean.Paper.thm_transcript_injectivity\",\n" ++
  "    \"BotgePqcLean.Paper.thm_hybrid_kem_robustness\",\n" ++
  "    \"BotgePqcLean.Paper.thm_hybrid_sig_and_pinning\",\n" ++
  "    \"BotgePqcLean.Paper.thm_chunked_merkle_envelope\",\n" ++
  "    \"BotgePqcLean.Paper.thm_audit_chain_integrity\"\n" ++
  "  ],\n" ++
  "  \"theorems\": [\n" ++
  "    {\"tex\": \"def:fips-parameters\", \"lean\": " ++
    "\"BotgePqcLean.Paper.def_fips_parameters\"},\n" ++
  "    {\"tex\": \"thm:fips-primality-and-roots\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_fips_primality_and_roots\"},\n" ++
  "    {\"tex\": \"thm:montgomery-reduction\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_montgomery_reduction\"},\n" ++
  "    {\"tex\": \"thm:barrett-reduction\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_barrett_reduction\"},\n" ++
  "    {\"tex\": \"thm:butterfly-invertibility\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_butterfly_invertibility\"},\n" ++
  "    {\"tex\": \"thm:mldsa-ntt-isomorphism\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_mldsa_ntt_isomorphism\"},\n" ++
  "    {\"tex\": \"thm:mlkem-incomplete-ntt\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_mlkem_incomplete_ntt\"},\n" ++
  "    {\"tex\": \"thm:mlkem-compress-bound\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_mlkem_compress_bound\"},\n" ++
  "    {\"tex\": \"thm:mlkem-decryption-correctness\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_mlkem_decryption_correctness\"},\n" ++
  "    {\"tex\": \"thm:mldsa-round-and-decompose\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_mldsa_round_and_decompose\"},\n" ++
  "    {\"tex\": \"thm:transcript-injectivity\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_transcript_injectivity\"},\n" ++
  "    {\"tex\": \"thm:hybrid-kem-robustness\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_hybrid_kem_robustness\"},\n" ++
  "    {\"tex\": \"thm:hybrid-sig-and-pinning\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_hybrid_sig_and_pinning\"},\n" ++
  "    {\"tex\": \"thm:chunked-merkle-envelope\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_chunked_merkle_envelope\"},\n" ++
  "    {\"tex\": \"thm:audit-chain-integrity\", \"lean\": " ++
    "\"BotgePqcLean.Paper.thm_audit_chain_integrity\"}\n" ++
  "  ]\n" ++
  "}\n"

/-- Entrypoint writing the JSON specification to stdout. -/
def main : IO Unit :=
  IO.print specJson
