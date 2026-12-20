/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgePqcLean.Combiner
public import Mathlib.Data.List.Basic

/-!
# Chunked Merkle AEAD Envelope and Hash-Chained Audit Log Invariants

Formal safety properties of Botge's streaming backup envelope (anti-truncation,
anti-reordering, and domain-separated Merkle binding) and `state.json` signed audit chain
(unique genesis, strict sequence monotonicity, prefix integrity, and fork rejection).
-/

namespace BotgePqcLean

@[expose] public section

/-- Domain-separation tag byte for Merkle leaf hashes (`0x00`). -/
def merkleLeafPrefix : ℕ := 0

/-- Domain-separation tag byte for Merkle internal node hashes (`0x01`). -/
def merkleNodePrefix : ℕ := 1

/-- Record representing a single encrypted chunk inside a `.pqc` backup envelope. -/
structure ChunkRecord where
  /-- Zero-based chunk index. -/
  index : ℕ
  /-- Whether this chunk terminates the stream. -/
  isFinal : Bool
  /-- Ciphertext payload length in bytes. -/
  ctLen : ℕ
  /-- Ciphertext bytes (modeled as `List ℕ`). -/
  ciphertext : List ℕ

/-- Canonical AEAD associated data (AAD) bound to each chunk. -/
def chunkAad (headerHash : List ℕ) (idx : ℕ) (isFinal : Bool) (ctLen : ℕ) : List ℕ :=
  let finByte := if isFinal then 1 else 0
  encodeFrame [80, 81, 67, 49] [headerHash, encodeLen idx, [finByte], encodeLen ctLen]

/-- Chunk AAD uniquely determines `(headerHash, index, isFinal, ctLen)`. -/
theorem chunkAad_inj {h₁ h₂ : List ℕ} {i₁ i₂ l₁ l₂ : ℕ} {f₁ f₂ : Bool}
    (hh₁ : h₁.length < 2 ^ 64) (hh₂ : h₂.length < 2 ^ 64)
    (hi₁ : i₁ < 2 ^ 64) (hi₂ : i₂ < 2 ^ 64)
    (hl₁ : l₁ < 2 ^ 64) (hl₂ : l₂ < 2 ^ 64)
    (heq : chunkAad h₁ i₁ f₁ l₁ = chunkAad h₂ i₂ f₂ l₂) :
    h₁ = h₂ ∧ i₁ = i₂ ∧ f₁ = f₂ ∧ l₁ = l₂ := by
  unfold chunkAad at heq
  have hbound : ∀ (n : ℕ), (encodeLen n).length < 2 ^ 64 := fun _ => by
    simp [encodeLen_length]
  have ⟨_, hfields⟩ := thm_transcript_injectivity
    (by decide) (by decide) (by simp) (by simp)
    (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact hh₁
        · exact hbound _
        · simp
        · exact hbound _)
    (by intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · exact hh₂
        · exact hbound _
        · simp
        · exact hbound _)
    heq
  simp only [List.cons.injEq, and_true] at hfields
  have ⟨hh, hi, hf, hl⟩ := hfields
  refine ⟨hh, encodeLen_inj hi₁ hi₂ hi, ?_, encodeLen_inj hl₁ hl₂ hl⟩
  cases f₁ <;> cases f₂ <;> simp_all

/-- Well-formed chunk sequence: non-empty, indices `0, 1, ..., k-1`, and `isFinal = true`
exclusively on the final chunk. -/
def validChunkSequence (chunks : List ChunkRecord) : Prop :=
  chunks ≠ [] ∧
    (∀ i (hi : i < chunks.length), (chunks[i]'hi).index = i) ∧
    (∀ i (hi : i < chunks.length), (chunks[i]'hi).isFinal = decide (i + 1 = chunks.length))

/-- Domain-separated linear Merkle-chain fold over chunk hashes (collision-resistant binding). -/
def merkleFold (hash : List ℕ → List ℕ) (leaf : List ℕ → List ℕ) : List (List ℕ) → List ℕ
  | [] => hash [merkleNodePrefix]
  | [x] => leaf x
  | x :: xs => hash (merkleNodePrefix :: leaf x ++ merkleFold hash leaf xs)

/-- Leaf hash helper using the `0x00` domain prefix. -/
def merkleLeafHash (hash : List ℕ → List ℕ) (chunkDigest : List ℕ) : List ℕ :=
  hash (merkleLeafPrefix :: chunkDigest)

/-- Under a collision-resistant hash, `merkleFold` uniquely commits to the exact leaf sequence. -/
theorem merkleFold_inj (hash : List ℕ → List ℕ) (hcoll : Function.Injective hash)
    (hlen : ∀ xs : List ℕ, (hash xs).length = 32) :
    ∀ {as bs : List (List ℕ)},
      merkleFold hash (merkleLeafHash hash) as = merkleFold hash (merkleLeafHash hash) bs →
      as = bs
  | [], [], _ => rfl
  | [], [b], heq => by
    simp only [merkleFold, merkleLeafHash] at heq
    have h := (List.cons.inj (hcoll heq)).1
    simp [merkleNodePrefix, merkleLeafPrefix] at h
  | [], b :: c :: bs, heq => by
    simp only [merkleFold, merkleLeafHash] at heq
    have h := (List.append_eq_nil_iff.mp (List.cons.inj (hcoll heq)).2.symm).1
    have := congrArg List.length h
    simp [hlen] at this
  | [a], [], heq => by
    simp only [merkleFold, merkleLeafHash] at heq
    have h := (List.cons.inj (hcoll heq)).1
    simp [merkleNodePrefix, merkleLeafPrefix] at h
  | a :: c :: as, [], heq => by
    simp only [merkleFold, merkleLeafHash] at heq
    have h := (List.append_eq_nil_iff.mp (List.cons.inj (hcoll heq)).2).1
    have := congrArg List.length h
    simp [hlen] at this
  | [a], [b], heq => by
    simp only [merkleFold, merkleLeafHash] at heq
    have := hcoll heq
    simp only [List.cons.injEq, true_and] at this
    rw [this]
  | [a], b :: c :: bs, heq => by
    simp only [merkleFold, merkleLeafHash] at heq
    have := hcoll heq
    simp [merkleLeafPrefix, merkleNodePrefix] at this
  | a :: c :: as, [b], heq => by
    simp only [merkleFold, merkleLeafHash] at heq
    have := hcoll heq
    simp [merkleLeafPrefix, merkleNodePrefix] at this
  | a :: c :: as, b :: d :: bs, heq => by
    simp only [merkleFold, merkleLeafHash] at heq
    have h1 := (List.cons.inj (hcoll heq)).2
    have hlen_l : (hash (merkleLeafPrefix :: a)).length =
        (hash (merkleLeafPrefix :: b)).length := by simp [hlen]
    have ⟨hl, hr⟩ := List.append_inj h1 hlen_l
    have hab : a = b := (List.cons.inj (hcoll hl)).2
    have htail : c :: as = d :: bs := merkleFold_inj hash hcoll hlen hr
    rw [hab, htail]

/-- Combined safety theorem for chunked Merkle AEAD envelopes: unique terminal flag
(anti-truncation), strict index ordering (anti-reordering), and collision-resistant Merkle
binding. -/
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
      ds₁ = ds₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hf := hvalid.2.2 i hi
    simp [hf]
  · intro i j hi hj hne
    rw [hvalid.2.1 i hi, hvalid.2.1 j hj]
    exact hne
  · intro heq
    exact chunkAad_inj hh₁ hh₂ hi₁ hi₂ hl₁ hl₂ heq
  · intro heq
    exact merkleFold_inj hash hcoll hlen heq

/-- Single signed entry in the `state.json` hash-chained audit log. -/
structure AuditEntry where
  /-- Monotonic sequence number starting from `0` at genesis. -/
  seq : ℕ
  /-- Hash of the preceding entry (or `genesisPrevHash` for `seq = 0`). -/
  prevHash : List ℕ
  /-- Canonical hash of the `state.json` snapshot after this operation. -/
  stateHash : List ℕ
  /-- Operation tag (e.g., `deploy`, `rollback`, `stack_enable`, `restore`). -/
  opTag : List ℕ

/-- Canonical link hash of an `AuditEntry`. -/
def entryLinkHash (hash : List ℕ → List ℕ) (e : AuditEntry) : List ℕ :=
  hash (encodeFrame [65, 85, 68, 49] [encodeLen e.seq, e.prevHash, e.stateHash, e.opTag])

/-- Well-formed hash-chained audit log stored newest-at-head (`head :: prev :: ... :: genesis`). -/
inductive ValidAuditChain (hash : List ℕ → List ℕ) (genesis : List ℕ)
    (verified : AuditEntry → Prop) : List AuditEntry → Prop
  | single (e : AuditEntry) :
      e.seq = 0 →
      e.prevHash = genesis →
      verified e →
      ValidAuditChain hash genesis verified [e]
  | step (e prev : AuditEntry) (rest : List AuditEntry) :
      ValidAuditChain hash genesis verified (prev :: rest) →
      e.seq = prev.seq + 1 →
      e.prevHash = entryLinkHash hash prev →
      verified e →
      ValidAuditChain hash genesis verified (e :: prev :: rest)

/-- Every valid chain is non-empty and its head sequence number equals `chain.length - 1`. -/
theorem validAuditChain_head_seq {hash : List ℕ → List ℕ} {genesis : List ℕ}
    {verified : AuditEntry → Prop} {chain : List AuditEntry}
    (hv : ValidAuditChain hash genesis verified chain) :
    ∃ h rest, chain = h :: rest ∧ h.seq = rest.length := by
  induction hv with
  | single e hseq _ _ => exact ⟨e, [], rfl, hseq⟩
  | step e prev rest _ hseq _ _ ih =>
    obtain ⟨h, r, heq, hhseq⟩ := ih
    have hhp : prev = h := (List.cons.inj heq).1
    have hrr : rest = r := (List.cons.inj heq).2
    refine ⟨e, prev :: rest, rfl, ?_⟩
    simp [hseq, hhp, hhseq, hrr]

/-- Collision resistance on `entryLinkHash` yields entry equality when fields fit in `2⁶⁴`. -/
theorem entryLinkHash_inj {hash : List ℕ → List ℕ} (hcoll : Function.Injective hash)
    {a b : AuditEntry}
    (haseq : a.seq < 2 ^ 64) (hbseq : b.seq < 2 ^ 64)
    (hap : a.prevHash.length < 2 ^ 64) (hbp : b.prevHash.length < 2 ^ 64)
    (has : a.stateHash.length < 2 ^ 64) (hbs : b.stateHash.length < 2 ^ 64)
    (hao : a.opTag.length < 2 ^ 64) (hbo : b.opTag.length < 2 ^ 64)
    (heq : entryLinkHash hash a = entryLinkHash hash b) :
    a = b := by
  unfold entryLinkHash at heq
  have hf := hcoll heq
  have ⟨_, hfields⟩ := thm_transcript_injectivity
    (by decide) (by decide) (by simp) (by simp)
    (by intro f hfm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hfm
        rcases hfm with rfl | rfl | rfl | rfl
        · simp [encodeLen_length]
        · exact hap
        · exact has
        · exact hao)
    (by intro g hgm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hgm
        rcases hgm with rfl | rfl | rfl | rfl
        · simp [encodeLen_length]
        · exact hbp
        · exact hbs
        · exact hbo)
    hf
  simp only [List.cons.injEq, and_true] at hfields
  have ⟨hs, hp, hst, ho⟩ := hfields
  have hseq : a.seq = b.seq := encodeLen_inj haseq hbseq hs
  cases a; cases b; simp_all

/-- Fork rejection: under collision resistance, two valid chains whose heads agree have
identical histories back to genesis. -/
theorem validAuditChain_fork_free {hash : List ℕ → List ℕ} {genesis : List ℕ}
    {verified : AuditEntry → Prop}
    (hcoll : Function.Injective hash)
    (hbound : ∀ (e : AuditEntry), e.seq < 2 ^ 64 ∧ e.prevHash.length < 2 ^ 64 ∧
      e.stateHash.length < 2 ^ 64 ∧ e.opTag.length < 2 ^ 64) :
    ∀ {c₁ c₂ : List AuditEntry},
      ValidAuditChain hash genesis verified c₁ →
      ValidAuditChain hash genesis verified c₂ →
      c₁.head? = c₂.head? →
      c₁ = c₂
  | _, _, .single _ _ _ _, .single _ _ _ _, hhd => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    rw [hhd]
  | _, _, .single _ hs₁ _ _, .step _ _ _ _ hs₂ _ _, hhd => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    have := congrArg AuditEntry.seq hhd
    omega
  | _, _, .step _ _ _ _ hs₁ _ _, .single _ hs₂ _ _, hhd => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    have := congrArg AuditEntry.seq hhd
    omega
  | _, _, .step _ prev₁ _ hprev₁ _ hp₁ _,
          .step _ prev₂ _ hprev₂ _ hp₂ _, hhd => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    have hlink : entryLinkHash hash prev₁ = entryLinkHash hash prev₂ := by
      rw [← hp₁, ← hp₂, hhd]
    have hp_eq : prev₁ = prev₂ := entryLinkHash_inj hcoll
      (hbound prev₁).1 (hbound prev₂).1
      (hbound prev₁).2.1 (hbound prev₂).2.1
      (hbound prev₁).2.2.1 (hbound prev₂).2.2.1
      (hbound prev₁).2.2.2 (hbound prev₂).2.2.2 hlink
    have htail := validAuditChain_fork_free hcoll hbound hprev₁ hprev₂ (by simp [hp_eq])
    rw [hhd, htail]

/-- Combined audit-chain integrity theorem matching `thm:audit-chain-integrity`. -/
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
      ValidAuditChain hash genesis verified (prev :: rest)) := by
  refine ⟨validAuditChain_head_seq hv₁,
    validAuditChain_fork_free hcoll hbound hv₁ hv₂, ?_⟩
  intro e prev rest heq
  rw [heq] at hv₁
  cases hv₁ with
  | step _ _ _ hprev _ _ _ => exact hprev

end

end BotgePqcLean
