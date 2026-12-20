/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/

/-!
# Control-Plane Deploy, Rollback, Audit, and Release-Update State Machine

Models `crates/botge-control/src/state.rs`, `crates/botge-control/src/compose/deploy.rs`,
`crates/botge-control/src/admin/pqc.rs`, and the post-quantum release policy in
`crates/botge-control/src/admin/update.rs`. Service IDs and image references are natural numbers;
only their equality matters. The model proves:
1. `recordDeploy_nodup`: rollback history stays duplicate-free.
2. `recordDeploy_length_le`: rollback history never exceeds `retention`.
3. `recordDeploy_current_mem_history`: when `retention > 0`, the new current image is in history.
4. `recordDeploy_previous_is_prior_current`: when `retention ≥ 2` and the prior current image
   differs from the new one and was in history, `previousDigestService` yields that prior image.
5. `recordDeploy_service_non_interference`: deploying one service leaves all other services
   unchanged.
6. `rollback_service_non_interference`: rolling back one service leaves all other services
   unchanged.
7. `rollback_preserves_history`: `setCurrentService` keeps the service's history unchanged.
8. `rollback_explicit_requires_history`: explicit `rollback --to` succeeds iff the target is in
   history.
9. `rollback_implicit_advances_index`: implicit `rollback` returns the entry immediately after
   `current` when `current` appears in history.
10. `protected_contains_current_and_history`: `protectedService` contains both `current` (if set)
    and every entry in `history`.
11. `step_preserves_invariants`: `stepDeploy`, `stepRollback`, and `stepAuditInit` preserve
    `SystemInv`, and every non-`ok` step leaves both `services` and `audit` unchanged.
12. `update_policy_soundness`: malformed signature layer digests are always rejected, invalid or
    revoked signatures are rejected whenever the trust store is non-empty (even under `allow`),
    and a strict non-empty trust store accepts iff the signature is valid.
-/

namespace BotgeCoreLean.ControlState

/-- Pinned image and duplicate-free newest-first rollback history for one service. -/
structure ServiceState where
  current : Option Nat
  history : List Nat
  deriving DecidableEq, Repr

/-- Default state for a service with no pinned image and empty history. -/
def ServiceState.empty : ServiceState := { current := none, history := [] }

/-- Lookup a service entry in an association list, defaulting to `ServiceState.empty`. -/
def lookupService : List (Nat × ServiceState) → Nat → ServiceState
  | [], _ => ServiceState.empty
  | (k, v) :: rest, s => if k = s then v else lookupService rest s

/-- Update or insert a service entry in an association list. -/
def updateService : List (Nat × ServiceState) → Nat → ServiceState → List (Nat × ServiceState)
  | [], s, v => [(s, v)]
  | (k, old) :: rest, s, v =>
    if k = s then (k, v) :: rest else (k, old) :: updateService rest s v

theorem lookupService_updateService_self (m : List (Nat × ServiceState)) (s : Nat)
    (v : ServiceState) : lookupService (updateService m s v) s = v := by
  induction m with
  | nil => simp [updateService, lookupService]
  | cons hd tl ih =>
    obtain ⟨k, old⟩ := hd
    unfold updateService
    by_cases h : k = s
    · subst h; simp [lookupService]
    · simp [h, lookupService, ih]

theorem lookupService_updateService_other (m : List (Nat × ServiceState)) {s t : Nat}
    (v : ServiceState) (h : s ≠ t) :
    lookupService (updateService m s v) t = lookupService m t := by
  induction m with
  | nil => simp [updateService, lookupService, h]
  | cons hd tl ih =>
    obtain ⟨k, old⟩ := hd
    unfold updateService
    by_cases hk : k = s
    · subst hk; simp [lookupService, h]
    · by_cases ht : k = t
      · subst ht; simp [lookupService, h.symm]
      · simp [lookupService, hk, ht, ih]

/-- First index of `x` in `xs`, matching Rust's `Iterator::position`. -/
def indexOf (x : Nat) : List Nat → Option Nat
  | [] => none
  | a :: rest => if a = x then some 0 else (indexOf x rest).map (· + 1)

/-- Left rotation matching Rust's `slice::rotate_left(k)` for `k < xs.length`. -/
def rotateLeft (xs : List Nat) (k : Nat) : List Nat :=
  xs.drop k ++ xs.take k

/-- Mirrors `ControlState::record_deploy` on a single `ServiceState`. -/
def recordDeployService (st : ServiceState) (img retention : Nat) : ServiceState :=
  let rotated :=
    match st.current with
    | none => st.history
    | some cur =>
      match indexOf cur st.history with
      | none => st.history
      | some atIdx => rotateLeft st.history atIdx
  let dedup := rotated.filter (fun existing => decide (existing ≠ img))
  let inserted := img :: dedup
  let kept := if retention > 0 then inserted.take retention else []
  { current := some img, history := kept }

/-- Mirrors `ControlState::set_current` on a single `ServiceState`. -/
def setCurrentService (st : ServiceState) (img : Nat) : ServiceState :=
  { current := some img, history := st.history }

/-- Mirrors `ControlState::in_history` on a single `ServiceState`. -/
def inHistoryService (st : ServiceState) (img : Nat) : Bool :=
  st.history.contains img

/-- Mirrors `ControlState::previous_digest` on a single `ServiceState`. -/
def previousDigestService (st : ServiceState) : Option Nat :=
  match st.current with
  | none => st.history.head?
  | some cur =>
    match indexOf cur st.history with
    | some atIdx => st.history[atIdx + 1]?
    | none => st.history.find? (fun img => decide (img ≠ cur))

/-- Mirrors `ControlState::protected_images` contribution for a single `ServiceState`. -/
def protectedService (st : ServiceState) : List Nat :=
  match st.current with
  | none => st.history
  | some cur => cur :: st.history

/-- Mirrors `resolve_deploy_target` in `crates/botge-control/src/compose/deploy.rs`. -/
def resolveDeployTarget (st : ServiceState) (explicit : Option Nat) : Option Nat :=
  match explicit with
  | some img => some img
  | none => st.current

/-- Mirrors `resolve_rollback_target` in `crates/botge-control/src/compose/deploy.rs`. -/
def resolveRollbackTarget (st : ServiceState) (explicit : Option Nat) : Option Nat :=
  match explicit with
  | some img => if inHistoryService st img then some img else none
  | none => previousDigestService st

/-- Action tag recorded in the audit chain. -/
inductive AuditAction where
  | genesis
  | deploy (service : Nat)
  | rollback (service : Nat)
  deriving DecidableEq, Repr

/-- Abstract audit-chain entry anchored to a full state snapshot. -/
structure AuditRecord where
  seq : Nat
  action : AuditAction
  snapshot : List (Nat × ServiceState)
  deriving DecidableEq, Repr

/-- Full control-plane state with retention bound and optional initialized audit chain. -/
structure SystemState where
  services : List (Nat × ServiceState)
  retention : Nat
  audit : Option (List AuditRecord)
  deriving DecidableEq, Repr

/-- Empty initial system state with the given rollback retention. -/
def SystemState.empty (retention : Nat) : SystemState :=
  { services := [], retention := retention, audit := none }

/-- Outcome of one state-machine transition step. -/
inductive StepOutcome where
  | ok
  | denied
  | deployFailed
  | auditFailed
  | alreadyInitialized
  deriving DecidableEq, Repr

/-- Prepare and apply a deploy transition atomically with respect to `state.json` and audit. -/
def stepDeploy (sys : SystemState) (service : Nat) (explicit : Option Nat)
    (deployOk auditOk : Bool) : SystemState × StepOutcome :=
  let st := lookupService sys.services service
  match resolveDeployTarget st explicit with
  | none => (sys, .denied)
  | some target =>
    if !deployOk then
      (sys, .deployFailed)
    else
      let nextSvc := recordDeployService st target sys.retention
      let nextServices := updateService sys.services service nextSvc
      match sys.audit with
      | none =>
        ({ sys with services := nextServices }, .ok)
      | some entries =>
        if !auditOk then
          (sys, .auditFailed)
        else
          let recEntry : AuditRecord :=
            { seq := entries.length, action := .deploy service, snapshot := nextServices }
          ({ sys with services := nextServices, audit := some (entries ++ [recEntry]) }, .ok)

/-- Prepare and apply a rollback transition atomically with respect to `state.json` and audit. -/
def stepRollback (sys : SystemState) (service : Nat) (explicit : Option Nat)
    (deployOk auditOk : Bool) : SystemState × StepOutcome :=
  let st := lookupService sys.services service
  match resolveRollbackTarget st explicit with
  | none => (sys, .denied)
  | some target =>
    if !deployOk then
      (sys, .deployFailed)
    else
      let nextSvc := setCurrentService st target
      let nextServices := updateService sys.services service nextSvc
      match sys.audit with
      | none =>
        ({ sys with services := nextServices }, .ok)
      | some entries =>
        if !auditOk then
          (sys, .auditFailed)
        else
          let recEntry : AuditRecord :=
            { seq := entries.length, action := .rollback service, snapshot := nextServices }
          ({ sys with services := nextServices, audit := some (entries ++ [recEntry]) }, .ok)

/-- Initialize the audit chain anchored at the current service snapshot. -/
def stepAuditInit (sys : SystemState) : SystemState × StepOutcome :=
  match sys.audit with
  | some _ => (sys, .alreadyInitialized)
  | none =>
    let genesis : AuditRecord := { seq := 0, action := .genesis, snapshot := sys.services }
    ({ sys with audit := some [genesis] }, .ok)

/-- Audit chain well-formedness and tip-snapshot agreement invariant. -/
def AuditChainInv (services : List (Nat × ServiceState)) (entries : List AuditRecord) : Prop :=
  (∃ g rest, entries = g :: rest ∧ g.seq = 0 ∧ g.action = .genesis) ∧
    (∀ i (h : i < entries.length), entries[i].seq = i) ∧
    (∀ tip, entries.getLast? = some tip → tip.snapshot = services)

/-- Global control-plane state invariant across all services and the audit chain. -/
def SystemInv (sys : SystemState) : Prop :=
  (∀ s, (lookupService sys.services s).history.Nodup ∧
        (lookupService sys.services s).history.length ≤ sys.retention) ∧
    (∀ entries, sys.audit = some entries → AuditChainInv sys.services entries)

/-- Policy when `SHA256SUMS.pqc.sig` is absent from an OCI release manifest. -/
inductive LegacyPolicy where
  | reject
  | allow
  deriving DecidableEq, Repr

/-- Status of the `SHA256SUMS.pqc.sig` OCI layer and its hybrid signature verification. -/
inductive SigAsset where
  | absent
  | malformedDigest
  | validSig
  | invalidOrRevokedSig
  deriving DecidableEq, Repr

/-- Decision reached by `fetch_verified_ghcr_assets` + `verify_pqc_release_signature`. -/
inductive UpdateDecision where
  | accept
  | rejectMalformedManifest
  | rejectMissingSig
  | rejectInvalidSig
  deriving DecidableEq, Repr

/-- Models `find_optional_layer_digest` followed by `verify_pqc_release_signature`. -/
def evalUpdatePolicy (trustStoreEmpty : Bool) (legacy : LegacyPolicy) (asset : SigAsset) :
    UpdateDecision :=
  match asset with
  | .malformedDigest => .rejectMalformedManifest
  | .absent =>
    if trustStoreEmpty then .accept
    else
      match legacy with
      | .allow => .accept
      | .reject => .rejectMissingSig
  | .validSig => .accept
  | .invalidOrRevokedSig =>
    if trustStoreEmpty then .accept
    else .rejectInvalidSig

/-! ### Helper lemmas -/

private theorem indexOf_some_lt {x : Nat} {xs : List Nat} {i : Nat}
    (h : indexOf x xs = some i) : i < xs.length := by
  induction xs generalizing i with
  | nil => simp [indexOf] at h
  | cons a rest ih =>
    unfold indexOf at h
    by_cases ha : a = x
    · simp [ha] at h; subst h; simp
    · simp only [ha, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      exact Nat.succ_lt_succ (ih hj)

private theorem indexOf_some_getElem {x : Nat} {xs : List Nat} {i : Nat}
    (h : indexOf x xs = some i) : xs[i]'(indexOf_some_lt h) = x := by
  induction xs generalizing i with
  | nil => simp [indexOf] at h
  | cons a rest ih =>
    unfold indexOf at h
    by_cases ha : a = x
    · simp [ha] at h; subst h; simp [ha]
    · simp only [ha, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      simpa using ih hj

private theorem indexOf_some_getElem? {x : Nat} {xs : List Nat} {i : Nat}
    (h : indexOf x xs = some i) : xs[i]? = some x := by
  have hlt := indexOf_some_lt h
  have hget := indexOf_some_getElem h
  simp [List.getElem?_eq_getElem hlt, hget]

private theorem indexOf_exists_of_mem {x : Nat} {xs : List Nat} (hmem : x ∈ xs) :
    ∃ atIdx, indexOf x xs = some atIdx := by
  induction xs with
  | nil => simp at hmem
  | cons a rest ih =>
    unfold indexOf
    by_cases ha : a = x
    · exact ⟨0, by simp [ha]⟩
    · have hrest : x ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact absurd rfl ha
        · exact htl
      obtain ⟨j, hj⟩ := ih hrest
      exact ⟨j + 1, by simp [ha, hj]⟩

private theorem rotateLeft_perm (xs : List Nat) (k : Nat) :
    List.Perm (rotateLeft xs k) xs := by
  unfold rotateLeft
  simpa [List.take_append_drop] using
    (List.perm_append_comm (l₁ := xs.drop k) (l₂ := xs.take k))

private theorem rotateLeft_nodup {xs : List Nat} {k : Nat} (hn : xs.Nodup) :
    (rotateLeft xs k).Nodup :=
  (rotateLeft_perm xs k).nodup_iff.mpr hn

private theorem rotateLeft_head?_of_lt {xs : List Nat} {k : Nat} (hk : k < xs.length) :
    (rotateLeft xs k).head? = some xs[k] := by
  unfold rotateLeft
  cases hdrop : xs.drop k with
  | nil =>
    have hlen : (xs.drop k).length = 0 := by simp [hdrop]
    simp [List.length_drop] at hlen
    omega
  | cons hd tl =>
    have hhead : (xs.drop k).head? = some hd := by simp [hdrop]
    rw [List.head?_drop, List.getElem?_eq_getElem hk] at hhead
    simp [Option.some.injEq] at hhead
    simp [hhead]

private theorem nodup_take {xs : List Nat} {n : Nat} (h : xs.Nodup) : (xs.take n).Nodup := by
  have hsplit : xs.take n ++ xs.drop n = xs := List.take_append_drop n xs
  rw [← hsplit, List.nodup_append] at h
  exact h.1

private theorem recordDeploy_rotated_nodup {st : ServiceState} (hn : st.history.Nodup) :
    (match st.current with
      | none => st.history
      | some cur =>
        match indexOf cur st.history with
        | none => st.history
        | some atIdx => rotateLeft st.history atIdx).Nodup := by
  split
  · exact hn
  · split
    · exact hn
    · exact rotateLeft_nodup hn

private theorem filter_ne_head?_eq_of_ne {xs : List Nat} {x img : Nat}
    (hh : xs.head? = some x) (hne : x ≠ img) :
    (xs.filter (fun existing => decide (existing ≠ img))).head? = some x := by
  cases xs with
  | nil => simp at hh
  | cons a rest =>
    simp at hh
    subst hh
    simp [hne]

private theorem auditChainInv_append {services nextServices : List (Nat × ServiceState)}
    {entries : List AuditRecord} {action : AuditAction}
    (hinv : AuditChainInv services entries) :
    AuditChainInv nextServices
      (entries ++ [{ seq := entries.length, action := action, snapshot := nextServices }]) := by
  obtain ⟨⟨g, rest, hent, hgseq, hgact⟩, hseqs, _⟩ := hinv
  refine ⟨⟨g, rest ++ [{ seq := entries.length, action := action, snapshot := nextServices }],
      ?_, hgseq, hgact⟩, ?_, ?_⟩
  · simp [hent]
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < entries.length
    · rw [List.getElem_append_left hlt]
      exact hseqs i hlt
    · have heq : i = entries.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
  · intro tip htip
    rw [List.getLast?_append] at htip
    simp at htip
    subst htip
    rfl

/-! ### Milestone theorems -/

/-- 1. `recordDeployService` preserves duplicate-freedom of rollback history. -/
theorem recordDeploy_nodup (st : ServiceState) (img retention : Nat)
    (hn : st.history.Nodup) : (recordDeployService st img retention).history.Nodup := by
  unfold recordDeployService
  by_cases hret : retention > 0
  · simp only [hret, ↓reduceIte]
    apply nodup_take
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp [List.mem_filter]
    · exact (recordDeploy_rotated_nodup hn).filter _
  · simp [hret]

/-- 2. `recordDeployService` caps rollback history at `retention`. -/
theorem recordDeploy_length_le (st : ServiceState) (img retention : Nat) :
    (recordDeployService st img retention).history.length ≤ retention := by
  unfold recordDeployService
  by_cases hret : retention > 0
  · simp only [hret, ↓reduceIte, List.length_take]
    exact Nat.min_le_left _ _
  · simp [hret]

/-- 3. When `retention > 0`, `recordDeployService` places the newly deployed image in history. -/
theorem recordDeploy_current_mem_history (st : ServiceState) (img retention : Nat)
    (hret : retention > 0) : img ∈ (recordDeployService st img retention).history := by
  unfold recordDeployService
  simp only [hret, ↓reduceIte]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hret)
  simp

/-- 4. When `retention ≥ 2` and a prior current image in history differs from `img`,
    `previousDigestService` yields that prior current image after deploying `img`. -/
theorem recordDeploy_previous_is_prior_current (st : ServiceState) (img retention prev : Nat)
    (hret : 2 ≤ retention) (hcur : st.current = some prev) (hmem : prev ∈ st.history)
    (hne : prev ≠ img) :
    previousDigestService (recordDeployService st img retention) = some prev := by
  unfold recordDeployService
  have hpos : retention > 0 := by omega
  simp only [hpos, ↓reduceIte, hcur]
  obtain ⟨atIdx, hidx⟩ := indexOf_exists_of_mem hmem
  have hlt := indexOf_some_lt hidx
  have hget := indexOf_some_getElem hidx
  have hhead : (rotateLeft st.history atIdx).head? = some prev := by
    simpa [hget] using rotateLeft_head?_of_lt hlt
  have hfhead := filter_ne_head?_eq_of_ne hhead hne
  rw [hidx]
  cases hf : (rotateLeft st.history atIdx).filter (fun existing => decide (existing ≠ img)) with
  | nil =>
    rw [hf] at hfhead
    simp at hfhead
  | cons hd tl =>
    rw [hf] at hfhead
    simp at hfhead
    subst hfhead
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hret
    unfold previousDigestService
    simp [indexOf]

/-- 5. Deploying one service leaves every other service's state unchanged. -/
theorem recordDeploy_service_non_interference (m : List (Nat × ServiceState))
    {s t : Nat} (img retention : Nat) (h : s ≠ t) :
    lookupService (updateService m s (recordDeployService (lookupService m s) img retention)) t =
      lookupService m t :=
  lookupService_updateService_other m _ h

/-- 6. Rolling back one service leaves every other service's state unchanged. -/
theorem rollback_service_non_interference (m : List (Nat × ServiceState))
    {s t : Nat} (img : Nat) (h : s ≠ t) :
    lookupService (updateService m s (setCurrentService (lookupService m s) img)) t =
      lookupService m t :=
  lookupService_updateService_other m _ h

/-- 7. `setCurrentService` preserves the service's rollback history identically. -/
theorem rollback_preserves_history (st : ServiceState) (img : Nat) :
    (setCurrentService st img).history = st.history := rfl

/-- 8. Explicit `rollback --to img` resolves to `some img` iff `img` is in history. -/
theorem rollback_explicit_requires_history (st : ServiceState) (img : Nat) :
    resolveRollbackTarget st (some img) = some img ↔ img ∈ st.history := by
  unfold resolveRollbackTarget inHistoryService
  cases h : st.history.contains img <;> simp_all

/-- 9. Implicit `rollback` returns the entry immediately after `current` when `current` is in
    history. -/
theorem rollback_implicit_advances_index (st : ServiceState) (cur atIdx : Nat)
    (hcur : st.current = some cur) (hidx : indexOf cur st.history = some atIdx) :
    resolveRollbackTarget st none = st.history[atIdx + 1]? := by
  unfold resolveRollbackTarget previousDigestService
  simp [hcur, hidx]

/-- 10. `protectedService` contains the current image (if set) and every image in history. -/
theorem protected_contains_current_and_history (st : ServiceState) :
    (∀ img, st.current = some img → img ∈ protectedService st) ∧
      (∀ img, img ∈ st.history → img ∈ protectedService st) := by
  unfold protectedService
  cases st.current with
  | none =>
    refine ⟨?_, ?_⟩
    · intro _ h; cases h
    · intro _ h; exact h
  | some cur =>
    refine ⟨?_, ?_⟩
    · intro img h; cases h; simp
    · intro img h; exact List.mem_cons_of_mem cur h

/-- 11. `stepDeploy`, `stepRollback`, and `stepAuditInit` preserve `SystemInv`, and every
    non-`ok` step leaves `services` and `audit` unchanged. -/
theorem step_preserves_invariants (sys : SystemState) (hinv : SystemInv sys) :
    (∀ s e d a,
      SystemInv (stepDeploy sys s e d a).1 ∧
      ((stepDeploy sys s e d a).2 ≠ .ok → (stepDeploy sys s e d a).1 = sys)) ∧
    (∀ s e d a,
      SystemInv (stepRollback sys s e d a).1 ∧
      ((stepRollback sys s e d a).2 ≠ .ok → (stepRollback sys s e d a).1 = sys)) ∧
    (SystemInv (stepAuditInit sys).1 ∧
      ((stepAuditInit sys).2 ≠ .ok → (stepAuditInit sys).1 = sys)) := by
  obtain ⟨hsvcInv, hauditInv⟩ := hinv
  refine ⟨?_, ?_, ?_⟩
  · intro s e d a
    unfold stepDeploy
    dsimp only []
    split
    · exact ⟨⟨hsvcInv, hauditInv⟩, fun _ => rfl⟩
    · split
      · exact ⟨⟨hsvcInv, hauditInv⟩, fun _ => rfl⟩
      · rename_i target _
        cases haud : sys.audit with
        | none =>
          dsimp only []
          refine ⟨⟨?_, ?_⟩, fun hne => absurd rfl hne⟩
          · intro t
            by_cases hst : s = t
            · subst hst
              rw [lookupService_updateService_self]
              exact ⟨recordDeploy_nodup _ _ _ (hsvcInv s).1, recordDeploy_length_le _ _ _⟩
            · rw [lookupService_updateService_other _ _ hst]
              exact hsvcInv t
          · intro entries he; cases he
        | some entries =>
          dsimp only []
          cases a with
          | false => exact ⟨⟨hsvcInv, hauditInv⟩, fun _ => rfl⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨?_, ?_⟩, fun hne => absurd rfl hne⟩
            · intro t
              by_cases hst : s = t
              · subst hst
                rw [lookupService_updateService_self]
                exact ⟨recordDeploy_nodup _ _ _ (hsvcInv s).1, recordDeploy_length_le _ _ _⟩
              · rw [lookupService_updateService_other _ _ hst]
                exact hsvcInv t
            · intro entries' he
              simp only [Option.some.injEq] at he
              subst he
              exact auditChainInv_append (hauditInv entries haud)
  · intro s e d a
    unfold stepRollback
    dsimp only []
    split
    · exact ⟨⟨hsvcInv, hauditInv⟩, fun _ => rfl⟩
    · split
      · exact ⟨⟨hsvcInv, hauditInv⟩, fun _ => rfl⟩
      · rename_i target _
        cases haud : sys.audit with
        | none =>
          dsimp only []
          refine ⟨⟨?_, ?_⟩, fun hne => absurd rfl hne⟩
          · intro t
            by_cases hst : s = t
            · subst hst
              rw [lookupService_updateService_self]
              exact hsvcInv s
            · rw [lookupService_updateService_other _ _ hst]
              exact hsvcInv t
          · intro entries he; cases he
        | some entries =>
          dsimp only []
          cases a with
          | false => exact ⟨⟨hsvcInv, hauditInv⟩, fun _ => rfl⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨?_, ?_⟩, fun hne => absurd rfl hne⟩
            · intro t
              by_cases hst : s = t
              · subst hst
                rw [lookupService_updateService_self]
                exact hsvcInv s
              · rw [lookupService_updateService_other _ _ hst]
                exact hsvcInv t
            · intro entries' he
              simp only [Option.some.injEq] at he
              subst he
              exact auditChainInv_append (hauditInv entries haud)
  · unfold stepAuditInit
    cases haud : sys.audit with
    | some entries => exact ⟨⟨hsvcInv, hauditInv⟩, fun _ => rfl⟩
    | none =>
      refine ⟨⟨hsvcInv, ?_⟩, fun hne => absurd rfl hne⟩
      intro entries' he
      simp only [Option.some.injEq] at he
      subst he
      refine ⟨⟨{ seq := 0, action := .genesis, snapshot := sys.services }, [], rfl, rfl, rfl⟩,
        ?_, ?_⟩
      · intro i hi
        simp at hi
        subst hi
        rfl
      · intro tip htip
        simp at htip
        subst htip
        rfl

/-- 12. Update-policy soundness: malformed digests are always rejected, invalid or revoked
    signatures are rejected whenever the trust store is non-empty (even under `allow`), and a
    strict non-empty trust store accepts iff the signature is valid. -/
theorem update_policy_soundness (trustStoreEmpty : Bool) (legacy : LegacyPolicy)
    (asset : SigAsset) :
    evalUpdatePolicy trustStoreEmpty legacy .malformedDigest = .rejectMalformedManifest ∧
    (trustStoreEmpty = false →
      evalUpdatePolicy trustStoreEmpty legacy .invalidOrRevokedSig = .rejectInvalidSig) ∧
    (trustStoreEmpty = false →
      (evalUpdatePolicy trustStoreEmpty .reject asset = .accept ↔ asset = .validSig)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro he
    subst he
    rfl
  · intro he
    subst he
    cases asset <;> simp [evalUpdatePolicy]

end BotgeCoreLean.ControlState
