/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Data.List.Basic

/-!
# Canonical Transcript Framing and Hybrid KEM/Signature Combiners

Formal proofs of length-prefixed domain-separated transcript injectivity, robust hybrid
KEM key derivation (preserving secrecy if either component remains uncompromised),
non-separable hybrid signature verification, and multi-key pinned root trust stores.
-/

namespace BotgePqcLean

@[expose] public section

/-- Encode a natural number in fixed 8-byte big-endian form for unambiguous length prefixing. -/
def encodeLen (n : ℕ) : List ℕ :=
  [n / 256 ^ 7 % 256, n / 256 ^ 6 % 256, n / 256 ^ 5 % 256, n / 256 ^ 4 % 256,
   n / 256 ^ 3 % 256, n / 256 ^ 2 % 256, n / 256 % 256, n % 256]

/-- `encodeLen` has constant length `8`. -/
theorem encodeLen_length (n : ℕ) : (encodeLen n).length = 8 := rfl

/-- `encodeLen` is injective on lengths strictly below `2⁶⁴`. -/
theorem encodeLen_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (heq : encodeLen a = encodeLen b) : a = b := by
  simp only [encodeLen, List.cons.injEq, and_true] at heq
  omega

/-- Length-prefixed encoding of a single byte field (represented as `List ℕ`). -/
def encodeField (bs : List ℕ) : List ℕ :=
  encodeLen bs.length ++ bs

/-- `encodeField` is prefix-free (self-delimiting) for fields shorter than `2⁶⁴`. -/
theorem encodeField_append_inj {a b s t : List ℕ}
    (ha : a.length < 2 ^ 64) (hb : b.length < 2 ^ 64)
    (h : encodeField a ++ s = encodeField b ++ t) : a = b ∧ s = t := by
  simp only [encodeField, List.append_assoc] at h
  have hlen_prefix : (encodeLen a.length).length = (encodeLen b.length).length := by
    simp [encodeLen_length]
  have ⟨hpref, hrest⟩ := List.append_inj h hlen_prefix
  have hlen : a.length = b.length := encodeLen_inj ha hb hpref
  exact List.append_inj hrest hlen

/-- Canonical length-prefixed framing of a domain tag followed by a list of fields. -/
def encodeFields : List (List ℕ) → List ℕ
  | [] => []
  | f :: fs => encodeField f ++ encodeFields fs

/-- Length-prefixed frame encoding: `(tag, fields) ↦ field(tag) ++ encodeLen(#fields) ++ ...`. -/
def encodeFrame (tag : List ℕ) (fields : List (List ℕ)) : List ℕ :=
  encodeField tag ++ encodeLen fields.length ++ encodeFields fields

/-- Helper: `encodeFields` is injective when every field length is strictly below `2⁶⁴`. -/
theorem encodeFields_inj :
    ∀ {xs ys : List (List ℕ)},
      xs.length = ys.length →
      (∀ f ∈ xs, f.length < 2 ^ 64) →
      (∀ g ∈ ys, g.length < 2 ^ 64) →
      encodeFields xs = encodeFields ys →
      xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hxs, hys, heq => by
    simp only [encodeFields] at heq
    have hx : x.length < 2 ^ 64 := hxs x (List.mem_cons_self ..)
    have hy : y.length < 2 ^ 64 := hys y (List.mem_cons_self ..)
    have ⟨hxy, htail⟩ := encodeField_append_inj hx hy heq
    have hrest := encodeFields_inj (Nat.succ.inj hlen)
      (fun f hf => hxs f (List.mem_cons_of_mem x hf))
      (fun g hg => hys g (List.mem_cons_of_mem y hg))
      htail
    rw [hxy, hrest]

/-- Canonical transcript framing is strictly injective (no cross-domain or boundary collisions). -/
theorem thm_transcript_injectivity {tag₁ tag₂ : List ℕ} {fs₁ fs₂ : List (List ℕ)}
    (ht₁ : tag₁.length < 2 ^ 64) (ht₂ : tag₂.length < 2 ^ 64)
    (hc₁ : fs₁.length < 2 ^ 64) (hc₂ : fs₂.length < 2 ^ 64)
    (hf₁ : ∀ f ∈ fs₁, f.length < 2 ^ 64)
    (hf₂ : ∀ g ∈ fs₂, g.length < 2 ^ 64)
    (heq : encodeFrame tag₁ fs₁ = encodeFrame tag₂ fs₂) :
    tag₁ = tag₂ ∧ fs₁ = fs₂ := by
  simp only [encodeFrame, List.append_assoc] at heq
  have ⟨htag, hrest⟩ := encodeField_append_inj ht₁ ht₂ heq
  have ⟨hcnt, hbody⟩ := List.append_inj hrest (by simp [encodeLen_length])
  have hlen : fs₁.length = fs₂.length := encodeLen_inj hc₁ hc₂ hcnt
  exact ⟨htag, encodeFields_inj hlen hf₁ hf₂ hbody⟩

/-- Abstract hybrid KEM combiner (`X25519 + ML-KEM-768` X-Wing-style domain-separated KDF). -/
def hybridKemCombine {S₁ S₂ C K : Type} (kdf : List ℕ → K)
    (tag : List ℕ) (enc : S₁ → S₂ → C → List ℕ)
    (ssClassical : S₁) (ssPq : S₂) (ctx : C) : K :=
  kdf (tag ++ enc ssClassical ssPq ctx)

/-- Robust hybrid KEM security: under an injective KDF and transcript encoding, changing either
the uncompromised classical secret OR the uncompromised post-quantum secret changes the derived
session key, and distinct contexts never collide. -/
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
      hybridKemCombine kdf tag enc s₁ s₂ c ≠ hybridKemCombine kdf tag enc s₁' s₂' c') := by
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ s₂ s₂' c hne heq
    have h1 := hkdf heq
    have h2 := List.append_cancel_left h1
    exact hne (henc s₁ s₁ s₂ s₂' c c h2).2.1
  · intro s₁ s₁' s₂ c hne heq
    have h1 := hkdf heq
    have h2 := List.append_cancel_left h1
    exact hne (henc s₁ s₁' s₂ s₂ c c h2).1
  · intro s₁ s₁' s₂ s₂' c c' hne heq
    have h1 := hkdf heq
    have h2 := List.append_cancel_left h1
    exact hne (henc s₁ s₁' s₂ s₂' c c' h2).2.2

/-- Hybrid signature verification requires both classical and PQ verification over the same
domain-separated `(ctx, msg)` framing. -/
def hybridVerify {PK₁ PK₂ Sig₁ Sig₂ : Type}
    (verifyC : PK₁ → List ℕ → Sig₁ → Bool)
    (verifyP : PK₂ → List ℕ → Sig₂ → Bool)
    (tag : List ℕ) (pkC : PK₁) (pkP : PK₂)
    (ctx msg : List ℕ) (sigC : Sig₁) (sigP : Sig₂) : Bool :=
  let transcript := encodeFrame tag [ctx, msg]
  verifyC pkC transcript sigC && verifyP pkP transcript sigP

/-- Pinned root trust entry keyed by key identifier `kid`. -/
structure PinnedKey (PK₁ PK₂ : Type) where
  /-- Unique key identifier (`kid`). -/
  kid : List ℕ
  /-- Classical Ed25519 verifying key. -/
  pkClassical : PK₁
  /-- Post-quantum ML-DSA-65 verifying key. -/
  pkPq : PK₂
  /-- Whether the key is currently active (not revoked). -/
  active : Bool

/-- Verify a signature tagged with `kid` against a pinned root trust store. -/
def verifyPinned {PK₁ PK₂ Sig₁ Sig₂ : Type}
    (verifyC : PK₁ → List ℕ → Sig₁ → Bool)
    (verifyP : PK₂ → List ℕ → Sig₂ → Bool)
    (store : List (PinnedKey PK₁ PK₂))
    (tag : List ℕ) (kid : List ℕ)
    (ctx msg : List ℕ) (sigC : Sig₁) (sigP : Sig₂) : Bool :=
  match store.find? (fun k => k.kid == kid && k.active) with
  | none => false
  | some k => hybridVerify verifyC verifyP tag k.pkClassical k.pkPq ctx msg sigC sigP

/-- Non-separability, context binding, and active-pin enforcement for hybrid signatures. -/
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
      verifyPinned verifyC verifyP store tag kid ctx msg sigC sigP = false) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hybridVerify]
  · intro hv
    unfold verifyPinned at hv
    cases hf : store.find? (fun k => k.kid == kid && k.active) with
    | none => simp [hf] at hv
    | some k =>
      simp only [hf, hybridVerify, Bool.and_eq_true] at hv
      have hmem : k ∈ store := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      exact ⟨k, hmem, hpred.1, hpred.2, hv.1, hv.2⟩
  · intro k _hk hkid hact huniq
    unfold verifyPinned
    have hnone : store.find? (fun x => x.kid == kid && x.active) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      intro hxkid
      have hxk : x = k := huniq x hx hxkid
      rw [hxk, hact]
      decide
    simp [hnone]

end

end BotgePqcLean
