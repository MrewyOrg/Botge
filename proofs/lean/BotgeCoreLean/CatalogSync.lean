/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/

/-!
# Live Catalog Synchronization and Watch Protocol Specification

Models live catalog synchronization, ticketed WebSocket watch backoff/catch-up, selection bounds,
and dirty-settings navigation guards, proving:
1. `watch_backoff_bounded_and_resets`: `1 ≤ watchDelay attempt ≤ 30` for all `attempt`, and
   `watchAccepted` resets `reconnectAttempt = 0` and clears the disconnected attempt.
2. `watch_reconnect_triggers_catchup`: when `connectedBefore = true`, `watchAccepted` sets
   `needsRefresh = true`.
3. `watch_changed_triggers_refresh`: `watchChanged` while `.live` sets `needsRefresh = true`.
4. `watch_nonmember_stops_without_retry`: `watchTicketRejected` transitions to `.stopped` with no
   scheduled reconnect.
5. `catalog_stale_epoch_ignored`: `catalogFetchComplete epoch` with `epoch ≠ s.catalogEpoch`
   leaves `s` unchanged.
6. `selection_bounded_by_max_batch`: `toggleSelect` and `applyBatchResult` preserve
   `selected.length ≤ maxBatchEmotes` (`12`) and `selected.Nodup`.
7. `batch_retains_only_failures`: after `applyBatchResult`, every succeeded ID is absent from
   `selected` and every failed ID that was selected remains in `selected`.
8. `dirty_guard_blocks_silent_nav`: navigating when `dirty = true` sets `pendingNav` without
   discarding edits until explicit `saveOrDiscardSettings`.
-/

namespace BotgeCoreLean.CatalogSync

def maxBatchEmotes : Nat := 12
def maxWatchDelaySecs : Nat := 30

inductive WatchPhase where
  | idle
  | connecting
  | live
  | disconnected (attempt : Nat)
  | stopped
  deriving DecidableEq, Repr

structure SyncState where
  watch : WatchPhase
  reconnectAttempt : Nat
  connectedBefore : Bool
  needsRefresh : Bool
  catalogEpoch : Nat
  loadedEpoch : Option Nat
  guild : Option Nat
  selected : List Nat
  dirty : Bool
  pendingNav : Option Nat
  deriving DecidableEq, Repr

def SyncState.empty : SyncState :=
  { watch := .idle
    reconnectAttempt := 0
    connectedBefore := false
    needsRefresh := false
    catalogEpoch := 0
    loadedEpoch := none
    guild := none
    selected := []
    dirty := false
    pendingNav := none }

def watchDelay (attempt : Nat) : Nat :=
  min (2 ^ attempt) maxWatchDelaySecs

def scheduledWatchRetry (s : SyncState) : Option Nat :=
  match s.watch with
  | .disconnected attempt => some (watchDelay attempt)
  | _ => none

private def switchGuildImmediate (s : SyncState) (guildId : Nat) : SyncState :=
  { s with
    watch := .idle
    reconnectAttempt := 0
    connectedBefore := false
    needsRefresh := true
    catalogEpoch := s.catalogEpoch + 1
    loadedEpoch := none
    guild := some guildId
    selected := []
    pendingNav := none }

def selectGuild (s : SyncState) (guildId : Nat) : SyncState :=
  if s.dirty then
    { s with pendingNav := some guildId }
  else
    switchGuildImmediate s guildId

def startWatch (s : SyncState) : SyncState :=
  match s.watch with
  | .idle | .disconnected _ => { s with watch := .connecting }
  | _ => s

def watchTicketRejected (s : SyncState) : SyncState :=
  { s with watch := .stopped }

def watchAccepted (s : SyncState) : SyncState :=
  match s.watch with
  | .connecting | .live =>
    { s with
      watch := .live
      reconnectAttempt := 0
      connectedBefore := true
      needsRefresh := s.needsRefresh || s.connectedBefore }
  | _ => s

def watchChanged (s : SyncState) : SyncState :=
  match s.watch with
  | .live => { s with needsRefresh := true }
  | _ => s

def watchDisconnected (s : SyncState) : SyncState :=
  match s.watch with
  | .connecting | .live =>
    { s with
      watch := .disconnected s.reconnectAttempt
      reconnectAttempt := s.reconnectAttempt + 1 }
  | _ => s

def watchBackoffTick (s : SyncState) : SyncState :=
  match s.watch with
  | .disconnected _ => { s with watch := .connecting }
  | _ => s

def stopWatch (s : SyncState) : SyncState :=
  { s with watch := .stopped }

def catalogFetchComplete (s : SyncState) (epoch : Nat) : SyncState :=
  if epoch == s.catalogEpoch then
    { s with loadedEpoch := some epoch, needsRefresh := false }
  else
    s

def toggleSelect (s : SyncState) (id : Nat) : SyncState :=
  if s.selected.contains id then
    { s with selected := s.selected.filter (fun x => x != id) }
  else if s.selected.length < maxBatchEmotes then
    { s with selected := s.selected ++ [id] }
  else
    s

def isSucceeded (results : List (Nat × Bool)) (id : Nat) : Bool :=
  results.any (fun r => r.1 == id && r.2)

def applyBatchResult (s : SyncState) (results : List (Nat × Bool)) : SyncState :=
  { s with selected := s.selected.filter (fun id => !isSucceeded results id) }

def editSettings (s : SyncState) : SyncState :=
  { s with dirty := true }

def saveOrDiscardSettings (s : SyncState) (proceedPending : Bool) : SyncState :=
  let cleared := { s with dirty := false }
  if proceedPending then
    match s.pendingNav with
    | some target => switchGuildImmediate cleared target
    | none => { cleared with pendingNav := none }
  else
    { cleared with pendingNav := none }

/-! ### Helper lemmas -/

private theorem length_filter_le {γ : Type} (p : γ → Bool) (xs : List γ) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> simp <;> omega

private theorem pow2_pos (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem not_mem_of_contains_false {xs : List Nat} {x : Nat}
    (hc : xs.contains x = false) : x ∉ xs := by
  intro hmem
  have htrue : xs.contains x = true := List.contains_iff_mem.mpr hmem
  rw [hc] at htrue
  cases htrue

/-! ### Milestone Theorems -/

/-- 1. `watchDelay` stays in `[1, 30]` for every attempt, and `watchAccepted` resets
    `reconnectAttempt = 0` and clears any disconnected backoff state. -/
theorem watch_backoff_bounded_and_resets (attempt : Nat) (s : SyncState)
    (hconn : s.watch = .connecting ∨ s.watch = .live) :
    1 ≤ watchDelay attempt ∧
      watchDelay attempt ≤ maxWatchDelaySecs ∧
      (watchAccepted s).reconnectAttempt = 0 ∧
      scheduledWatchRetry (watchAccepted s) = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold watchDelay maxWatchDelaySecs
    have hpow := pow2_pos attempt
    omega
  · unfold watchDelay
    exact Nat.min_le_right _ _
  · rcases hconn with h | h <;> simp [watchAccepted, h]
  · rcases hconn with h | h <;> simp [watchAccepted, scheduledWatchRetry, h]

/-- 2. When `connectedBefore = true`, `watchAccepted` sets `needsRefresh = true` so no
    invalidation across reconnect is missed. -/
theorem watch_reconnect_triggers_catchup (s : SyncState)
    (hconn : s.watch = .connecting ∨ s.watch = .live) (hbefore : s.connectedBefore = true) :
    (watchAccepted s).needsRefresh = true := by
  rcases hconn with h | h <;> simp [watchAccepted, h, hbefore]

/-- 3. `watchChanged` while `.live` sets `needsRefresh = true`. -/
theorem watch_changed_triggers_refresh (s : SyncState) (hlive : s.watch = .live) :
    (watchChanged s).needsRefresh = true := by
  simp [watchChanged, hlive]

/-- 4. `watchTicketRejected` transitions to `.stopped` with no scheduled reconnect. -/
theorem watch_nonmember_stops_without_retry (s : SyncState) :
    let s' := watchTicketRejected s
    s'.watch = .stopped ∧
      scheduledWatchRetry s' = none ∧
      watchDisconnected s' = s' ∧
      watchBackoffTick s' = s' := by
  simp [watchTicketRejected, scheduledWatchRetry, watchDisconnected, watchBackoffTick]

/-- 5. `catalogFetchComplete` with `epoch ≠ s.catalogEpoch` leaves `s` unchanged. -/
theorem catalog_stale_epoch_ignored (s : SyncState) (epoch : Nat)
    (hne : epoch ≠ s.catalogEpoch) :
    catalogFetchComplete s epoch = s := by
  have hb : (epoch == s.catalogEpoch) = false := beq_false_of_ne hne
  simp [catalogFetchComplete, hb]

/-- 6. `toggleSelect` and `applyBatchResult` preserve `selected.length ≤ maxBatchEmotes` (`12`)
    and `selected.Nodup`. -/
theorem selection_bounded_by_max_batch (s : SyncState) (id : Nat)
    (results : List (Nat × Bool))
    (hlen : s.selected.length ≤ maxBatchEmotes) (hnodup : s.selected.Nodup) :
    ((toggleSelect s id).selected.length ≤ maxBatchEmotes ∧
      (toggleSelect s id).selected.Nodup) ∧
    ((applyBatchResult s results).selected.length ≤ maxBatchEmotes ∧
      (applyBatchResult s results).selected.Nodup) := by
  refine ⟨?_, ?_⟩
  · unfold toggleSelect
    by_cases hc : s.selected.contains id = true
    · simp only [hc, ↓reduceIte]
      exact ⟨Nat.le_trans (length_filter_le _ _) hlen, hnodup.filter _⟩
    · have hcf : s.selected.contains id = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : s.selected.length < maxBatchEmotes
      · simp only [hlt, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        · rw [List.nodup_append]
          refine ⟨hnodup, by simp, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb
          subst hb
          intro heq
          subst heq
          exact not_mem_of_contains_false hcf ha
      · simp only [hlt, ↓reduceIte]
        exact ⟨hlen, hnodup⟩
  · unfold applyBatchResult
    exact ⟨Nat.le_trans (length_filter_le _ _) hlen, hnodup.filter _⟩

/-- 7. After `applyBatchResult`, every succeeded ID is absent from `selected'` and every failed
    ID that was selected remains in `selected'`. -/
theorem batch_retains_only_failures (s : SyncState) (results : List (Nat × Bool)) :
    let s' := applyBatchResult s results
    (∀ id, (id, true) ∈ results → id ∉ s'.selected) ∧
    (∀ id, id ∈ s.selected → (id, false) ∈ results → (id, true) ∉ results →
      id ∈ s'.selected) := by
  refine ⟨?_, ?_⟩
  · intro id hsuc hmem
    unfold applyBatchResult at hmem
    have hfilt := (List.mem_filter.mp hmem).2
    have his : isSucceeded results id = true := by
      unfold isSucceeded
      exact List.any_eq_true.mpr ⟨(id, true), hsuc, by simp⟩
    simp [his] at hfilt
  · intro id hsel _ hnosuc
    unfold applyBatchResult
    refine List.mem_filter.mpr ⟨hsel, ?_⟩
    have hnot : isSucceeded results id = false := by
      unfold isSucceeded
      cases hany : results.any (fun r => r.1 == id && r.2) with
      | false => rfl
      | true =>
        obtain ⟨⟨r1, r2⟩, hmem, hpred⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        rcases hpred with ⟨rfl, rfl⟩
        exact absurd hmem hnosuc
    simp [hnot]

/-- 8. Navigating via `selectGuild` when `dirty = true` records `pendingNav` without discarding
    edits or changing the active guild until explicit `saveOrDiscardSettings`. -/
theorem dirty_guard_blocks_silent_nav (s : SyncState) (target : Nat) (hdirty : s.dirty = true) :
    let s' := selectGuild s target
    s'.pendingNav = some target ∧
      s'.dirty = true ∧
      s'.guild = s.guild ∧
      s'.catalogEpoch = s.catalogEpoch ∧
      (saveOrDiscardSettings s' true).dirty = false ∧
      (saveOrDiscardSettings s' true).guild = some target ∧
      (saveOrDiscardSettings s' true).pendingNav = none ∧
      (saveOrDiscardSettings s' false).dirty = false ∧
      (saveOrDiscardSettings s' false).guild = s.guild ∧
      (saveOrDiscardSettings s' false).pendingNav = none := by
  simp [selectGuild, saveOrDiscardSettings, switchGuildImmediate, hdirty]

end BotgeCoreLean.CatalogSync
