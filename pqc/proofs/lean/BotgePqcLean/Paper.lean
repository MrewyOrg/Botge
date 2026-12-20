/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgePqcLean.Combiner
public import BotgePqcLean.Compress
public import BotgePqcLean.Envelope
public import BotgePqcLean.Modular
public import BotgePqcLean.Params
public import BotgePqcLean.RingNtt

/-!
# Theorem-to-LaTeX Label Registry (`botge-pqc.tex`)

Thin theorem aliases mapping each formal definition and theorem in `BotgePqcLean` to its
canonical LaTeX label in `pqc/docs/botge-pqc.tex`.
-/

namespace BotgePqcLean.Paper

@[expose] public section

/-- Label `def:fips-parameters`. -/
theorem def_fips_parameters :
    mlKemQ = 3329 ∧ mlKemN = 256 ∧ mlKemM = 128 ∧ mlKemZeta = 17 ∧
      mlKemK = 3 ∧ mlKemEta1 = 2 ∧ mlKemEta2 = 2 ∧ mlKemDu = 10 ∧ mlKemDv = 4 ∧
      mlKemMontR = 2 ^ 16 ∧ mlKemQInv = 62209 ∧ mlKemBarrettS = 2 ^ 26 ∧
      mlKemBarrettV = 20159 ∧ mlKemMaxNoise = 831 ∧
      mlDsaQ = 8380417 ∧ mlDsaN = 256 ∧ mlDsaZeta = 1753 ∧
      mlDsaK = 6 ∧ mlDsaL = 5 ∧ mlDsaEta = 4 ∧ mlDsaD = 13 ∧
      mlDsaTau = 49 ∧ mlDsaBeta = mlDsaTau * mlDsaEta ∧
      mlDsaGamma1 = 2 ^ 19 ∧ mlDsaGamma2 = (mlDsaQ - 1) / 32 ∧
      mlDsaMontR = 2 ^ 32 ∧ mlDsaQInv = 58728449 ∧
      ((mlKemQ : ℤ) * mlKemQInv) % mlKemMontR = 1 ∧
      ((mlKemQ : ℤ) * mlKemQInvSigned) % mlKemMontR = 1 ∧
      ((mlDsaQ : ℤ) * mlDsaQInv) % mlDsaMontR = 1 :=
  BotgePqcLean.def_fips_parameters

/-- Label `thm:fips-primality-and-roots`. -/
theorem thm_fips_primality_and_roots :
    Nat.Prime mlKemQ ∧ Nat.Prime mlDsaQ ∧
      mlKemQ % 256 = 1 ∧ mlDsaQ % 512 = 1 ∧
      (((mlKemZeta : ZMod mlKemQ) ^ 128) = -1 ∧
        ((mlKemZeta : ZMod mlKemQ) ^ 256) = 1 ∧
        ((mlKemZeta : ZMod mlKemQ) ^ 64) ≠ -1) ∧
      (((mlDsaZeta : ZMod mlDsaQ) ^ 256) = -1 ∧
        ((mlDsaZeta : ZMod mlDsaQ) ^ 512) = 1 ∧
        ((mlDsaZeta : ZMod mlDsaQ) ^ 128) ≠ -1) :=
  BotgePqcLean.thm_fips_primality_and_roots

/-- Label `thm:montgomery-reduction`. -/
theorem thm_montgomery_reduction (a : ℤ) :
    (montReduce mlKemQ mlKemMontR (mlKemQInv : ℤ) a * (mlKemMontR : ℤ) ≡ a [ZMOD (mlKemQ : ℤ)] ∧
      (|a| < 3329 * 32768 → |montReduce mlKemQ mlKemMontR (mlKemQInv : ℤ) a| < 3329)) ∧
    (montReduce mlDsaQ mlDsaMontR (mlDsaQInv : ℤ) a * (mlDsaMontR : ℤ) ≡ a [ZMOD (mlDsaQ : ℤ)] ∧
      (|a| < 8380417 * 2147483648 →
        |montReduce mlDsaQ mlDsaMontR (mlDsaQInv : ℤ) a| < 8380417)) :=
  BotgePqcLean.thm_montgomery_reduction a

/-- Label `thm:barrett-reduction`. -/
theorem thm_barrett_reduction (a : ℤ) :
    mlKemBarrettReduce a ≡ a [ZMOD (mlKemQ : ℤ)] ∧
      (|a| ≤ 32767 → |mlKemBarrettReduce a| ≤ 1665) :=
  BotgePqcLean.thm_barrett_reduction a

/-- Label `thm:butterfly-invertibility`. -/
theorem thm_butterfly_invertibility {R : Type*} [CommRing R]
    (inv2 ω invω : R) (h2 : inv2 * 2 = 1) (hω : invω * ω = 1) (u v : R) :
    gsInvButterfly inv2 invω (ctButterfly ω (u, v)) = (u, v) ∧
      ctButterfly ω (gsInvButterfly inv2 invω (u, v)) = (u, v) :=
  BotgePqcLean.thm_butterfly_invertibility inv2 ω invω h2 hω u v

/-- Label `thm:mldsa-ntt-isomorphism`. -/
theorem thm_mldsa_ntt_isomorphism (f g : Fin mlDsaN → ZMod mlDsaQ) :
    (∀ j : Fin mlDsaN,
      negacyclicEval (mlDsaZeta : ZMod mlDsaQ) (negacyclicMul f g) j =
        negacyclicEval (mlDsaZeta : ZMod mlDsaQ) f j *
        negacyclicEval (mlDsaZeta : ZMod mlDsaQ) g j) ∧
    negacyclicInvEval (mlDsaZeta : ZMod mlDsaQ)
      (negacyclicEval (mlDsaZeta : ZMod mlDsaQ) f) = f :=
  BotgePqcLean.thm_mldsa_ntt_isomorphism f g

/-- Label `thm:mlkem-incomplete-ntt`. -/
theorem thm_mlkem_incomplete_ntt (f0 f1 g0 g1 : Fin mlKemM → ZMod mlKemQ) :
    (∀ j : Fin mlKemM,
      let prod := quadraticConv f0 f1 g0 g1
      incompleteNtt (mlKemZeta : ZMod mlKemQ) prod.1 prod.2 j =
        basecaseMul ((mlKemZeta : ZMod mlKemQ) ^ (2 * j.val + 1))
          (incompleteNtt (mlKemZeta : ZMod mlKemQ) f0 f1 j)
          (incompleteNtt (mlKemZeta : ZMod mlKemQ) g0 g1 j)) ∧
    incompleteInvNtt (mlKemZeta : ZMod mlKemQ)
      (incompleteNtt (mlKemZeta : ZMod mlKemQ) f0 f1) = (f0, f1) ∧
    (∀ (γ : ZMod mlKemQ) (a b c : ZMod mlKemQ × ZMod mlKemQ),
      basecaseMul γ a b = basecaseMul γ b a ∧
        basecaseMul γ (basecaseMul γ a b) c = basecaseMul γ a (basecaseMul γ b c)) :=
  BotgePqcLean.thm_mlkem_incomplete_ntt f0 f1 g0 g1

/-- Label `thm:mlkem-compress-bound`. -/
theorem thm_mlkem_compress_bound :
    compressErrBound 1 = 832 ∧ compressErrBound 4 = 104 ∧ compressErrBound 5 = 52 ∧
      compressErrBound 10 = 2 ∧ compressErrBound 11 = 1 ∧
      ∀ d x : ℕ, d ∈ ([1, 4, 5, 10, 11] : List ℕ) → x < mlKemQ →
        |centerMod mlKemQ ((x : ℤ) - (mlKemDecompress d (mlKemCompress d x) : ℤ))| ≤
          (compressErrBound d : ℤ) :=
  BotgePqcLean.thm_mlkem_compress_bound

/-- Label `thm:mlkem-decryption-correctness`. -/
theorem thm_mlkem_decryption_correctness (m : ℕ) (hm : m ≤ 1) (e : ℤ)
    (he : |e| ≤ (mlKemMaxNoise : ℤ)) :
    mlKemCompress 1 (((1665 * (m : ℤ) + e) % (mlKemQ : ℤ)).toNat) = m :=
  BotgePqcLean.thm_mlkem_decryption_correctness m hm e he

/-- Label `thm:mldsa-round-and-decompose`. -/
theorem thm_mldsa_round_and_decompose (r : ℕ) (hr : r < mlDsaQ) :
    ((mlDsaPower2Round r).1 * 8192 + (mlDsaPower2Round r).2 = (r : ℤ) ∧
      -4096 < (mlDsaPower2Round r).2 ∧ (mlDsaPower2Round r).2 ≤ 4096) ∧
    (((mlDsaDecompose r).1 * 523776 + (mlDsaDecompose r).2) ≡ (r : ℤ) [ZMOD (mlDsaQ : ℤ)] ∧
      -261888 ≤ (mlDsaDecompose r).2 ∧ (mlDsaDecompose r).2 ≤ 261888) ∧
    (mlDsaGamma1 - mlDsaBeta < mlDsaQ / 2 ∧
      ∀ y cs1 : ℤ, |y + cs1| < (mlDsaGamma1 - mlDsaBeta : ℕ) →
        |cs1| ≤ (mlDsaBeta : ℕ) → |y| < (mlDsaGamma1 : ℕ)) :=
  BotgePqcLean.thm_mldsa_round_and_decompose r hr

/-- Label `thm:transcript-injectivity`. -/
theorem thm_transcript_injectivity {tag₁ tag₂ : List ℕ} {fs₁ fs₂ : List (List ℕ)}
    (ht₁ : tag₁.length < 2 ^ 64) (ht₂ : tag₂.length < 2 ^ 64)
    (hc₁ : fs₁.length < 2 ^ 64) (hc₂ : fs₂.length < 2 ^ 64)
    (hf₁ : ∀ f ∈ fs₁, f.length < 2 ^ 64)
    (hf₂ : ∀ g ∈ fs₂, g.length < 2 ^ 64)
    (heq : encodeFrame tag₁ fs₁ = encodeFrame tag₂ fs₂) :
    tag₁ = tag₂ ∧ fs₁ = fs₂ :=
  BotgePqcLean.thm_transcript_injectivity ht₁ ht₂ hc₁ hc₂ hf₁ hf₂ heq

/-- Label `thm:hybrid-kem-robustness`. -/
theorem thm_hybrid_kem_robustness {S₁ S₂ C K : Type}
    (kdf : List ℕ → K) (tag : List ℕ) (enc : S₁ → S₂ → C → List ℕ)
    (hkdf : Function.Injective kdf)
    (henc : ∀ s₁ s₁' s₂ s₂' c c',
      enc s₁ s₂ c = enc s₁' s₂' c' → s₁ = s₁' ∧ s₂ = s₂' ∧ c = c') :
    (∀ s₁ s₂ s₂' c,
      s₂ ≠ s₂' →
      hybridKemCombine kdf tag enc s₁ s₂ c ≠ hybridKemCombine kdf tag enc s₁ s₂' c) ∧
    (∀ s₁ s₁' s₂ c,
      s₁ ≠ s₁' →
      hybridKemCombine kdf tag enc s₁ s₂ c ≠ hybridKemCombine kdf tag enc s₁' s₂ c) ∧
    (∀ s₁ s₁' s₂ s₂' c c',
      c ≠ c' →
      hybridKemCombine kdf tag enc s₁ s₂ c ≠ hybridKemCombine kdf tag enc s₁' s₂' c') :=
  BotgePqcLean.thm_hybrid_kem_robustness kdf tag enc hkdf henc

/-- Label `thm:hybrid-sig-and-pinning`. -/
theorem thm_hybrid_sig_and_pinning {PK₁ PK₂ Sig₁ Sig₂ : Type}
    (verifyC : PK₁ → List ℕ → Sig₁ → Bool)
    (verifyP : PK₂ → List ℕ → Sig₂ → Bool)
    (store : List (PinnedKey PK₁ PK₂))
    (tag : List ℕ) (kid : List ℕ)
    (pkC : PK₁) (pkP : PK₂) (ctx msg : List ℕ) (sigC : Sig₁) (sigP : Sig₂) :
    (hybridVerify verifyC verifyP tag pkC pkP ctx msg sigC sigP = true ↔
      verifyC pkC (encodeFrame tag [ctx, msg]) sigC = true ∧
      verifyP pkP (encodeFrame tag [ctx, msg]) sigP = true) ∧
    (verifyPinned verifyC verifyP store tag kid ctx msg sigC sigP = true →
      ∃ k ∈ store, k.kid = kid ∧ k.active = true ∧
        verifyC k.pkClassical (encodeFrame tag [ctx, msg]) sigC = true ∧
        verifyP k.pkPq (encodeFrame tag [ctx, msg]) sigP = true) ∧
    (∀ k ∈ store, k.kid = kid → k.active = false →
      (∀ k' ∈ store, k'.kid = kid → k' = k) →
      verifyPinned verifyC verifyP store tag kid ctx msg sigC sigP = false) :=
  BotgePqcLean.thm_hybrid_sig_and_pinning verifyC verifyP store tag kid pkC pkP ctx msg sigC sigP

/-- Label `thm:chunked-merkle-envelope`. -/
theorem thm_chunked_merkle_envelope (hash : List ℕ → List ℕ)
    (hcoll : Function.Injective hash) (hlen : ∀ xs : List ℕ, (hash xs).length = 32)
    (chunks : List ChunkRecord) (hvalid : validChunkSequence chunks)
    (h₁ h₂ : List ℕ) (hh₁ : h₁.length < 2 ^ 64) (hh₂ : h₂.length < 2 ^ 64)
    (i₁ i₂ l₁ l₂ : ℕ) (hi₁ : i₁ < 2 ^ 64) (hi₂ : i₂ < 2 ^ 64)
    (hl₁ : l₁ < 2 ^ 64) (hl₂ : l₂ < 2 ^ 64) (f₁ f₂ : Bool)
    (ds₁ ds₂ : List (List ℕ)) :
    (∀ i (hi : i < chunks.length),
      (chunks[i]'hi).isFinal = true ↔ i + 1 = chunks.length) ∧
    (∀ i j (hi : i < chunks.length) (hj : j < chunks.length),
      i ≠ j → (chunks[i]'hi).index ≠ (chunks[j]'hj).index) ∧
    (chunkAad h₁ i₁ f₁ l₁ = chunkAad h₂ i₂ f₂ l₂ →
      h₁ = h₂ ∧ i₁ = i₂ ∧ f₁ = f₂ ∧ l₁ = l₂) ∧
    (merkleFold hash (merkleLeafHash hash) ds₁ = merkleFold hash (merkleLeafHash hash) ds₂ →
      ds₁ = ds₂) :=
  BotgePqcLean.thm_chunked_merkle_envelope hash hcoll hlen chunks hvalid
    h₁ h₂ hh₁ hh₂ i₁ i₂ l₁ l₂ hi₁ hi₂ hl₁ hl₂ f₁ f₂ ds₁ ds₂

/-- Label `thm:audit-chain-integrity`. -/
theorem thm_audit_chain_integrity {hash : List ℕ → List ℕ} {genesis : List ℕ}
    {verified : AuditEntry → Prop}
    (hcoll : Function.Injective hash)
    (hbound : ∀ (e : AuditEntry), e.seq < 2 ^ 64 ∧ e.prevHash.length < 2 ^ 64 ∧
      e.stateHash.length < 2 ^ 64 ∧ e.opTag.length < 2 ^ 64)
    {c₁ c₂ : List AuditEntry}
    (hv₁ : ValidAuditChain hash genesis verified c₁)
    (hv₂ : ValidAuditChain hash genesis verified c₂) :
    (∃ h rest, c₁ = h :: rest ∧ h.seq = rest.length) ∧
    (c₁.head? = c₂.head? → c₁ = c₂) ∧
    (∀ e prev rest, c₁ = e :: prev :: rest →
      ValidAuditChain hash genesis verified (prev :: rest)) :=
  BotgePqcLean.thm_audit_chain_integrity hcoll hbound hv₁ hv₂

end

end BotgePqcLean.Paper
