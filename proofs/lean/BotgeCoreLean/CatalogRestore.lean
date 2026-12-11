/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/

/-!
# Catalog History, Restore Preview and Restore

Models one guild's managed catalog in `crates/botge-storage/src/catalog_history.rs` and the
preview in `crates/botge-domain/src/catalog_history.rs`. Emote IDs, names, details and policies are
natural numbers; only their equality matters. The model proves:
8. `restore_refusal_keeps_store`: a restore that does not return `Restored` writes nothing, and
   `restore_stale_never_writes`: a confirmation against an outdated revision is `Stale`.
9. `restore_sets_live`: a successful restore makes the live catalog equal to the selected
   snapshot and records it as the newest revision. A settings-only restore of a drifted guild
   keeps the live additions (`restoreTarget`), so it resolves drift while additions are off.
10. `tracked_*`: every recorded edit and restore keeps the newest snapshot equal to the live
    catalog. `drifted_edit_keeps_store`: once the live catalog drifts from its newest snapshot, an
    ordinary edit is refused and writes nothing, and `restored_is_tracked`: a successful restore
    always leaves the guild tracked again, so restoring resolves drift, and
    `drifted_restore_not_disabled`: that holds with additions off too.
11. `nodupIds_*`: emote IDs stay unique in the live catalog and in every snapshot.
12. `preview_additions_unchanged_iff`: with unique IDs, the preview lists no added, removed or
    updated emote and no order change exactly when the additions are equal.
13. `preview_matches_restore`: on a tracked guild, confirming a preview returns `Unchanged`
    exactly when the preview shows no change, `AdditionsDisabled` exactly when a settings-only
    restore would change additions, and otherwise restores the next revision.
-/

namespace BotgeCoreLean.CatalogRestore

/-- Snapshots kept per guild, including the newest (`RETAINED_REVISIONS`). -/
def retainedRevisions : Nat := 32

/-- Saved additions allowed per guild (`add_emote`). -/
def maxAdditions : Nat := 1000

structure Emote where
  id : Nat
  name : Nat
  detail : Nat
  deriving DecidableEq, Repr

structure Snapshot where
  settings : Nat
  additions : List Emote
  deriving DecidableEq, Repr

/-- The live tables and the retained history, newest revision first. -/
structure Store where
  live : Snapshot
  history : List (Nat × Snapshot)
  deriving DecidableEq, Repr

def Store.empty : Store := { live := { settings := 0, additions := [] }, history := [] }

/-- Which live table a recorded edit writes; a restore writes both. -/
inductive Part where
  | settings
  | additions
  deriving DecidableEq, Repr

inductive AddOutcome where
  | Added
  | DuplicateId
  | DuplicateName
  | Full
  deriving DecidableEq, Repr

inductive Scope where
  | all
  | settingsOnly
  deriving DecidableEq, Repr

inductive RestoreOutcome where
  | Restored (revision : Nat)
  | Stale
  | Missing
  | Unchanged
  | AdditionsDisabled
  deriving DecidableEq, Repr

/-- Position of `x` in `ids`, as the preview's ID-to-position map finds it. -/
def pos (x : Nat) : List Nat → Option Nat
  | [] => none
  | a :: rest => if a = x then some 0 else (pos x rest).map (· + 1)

/-- The first emote with ID `x`. -/
def findId (x : Nat) : List Emote → Option Emote
  | [] => none
  | e :: rest => if e.id = x then some e else findId x rest

/-- Whether adjacent values never decrease, as Rust's `Iterator::is_sorted` checks. -/
def sortedB : List Nat → Bool
  | a :: b :: rest => decide (a ≤ b) && sortedB (b :: rest)
  | _ => true

def ids (l : List Emote) : List Nat := l.map (·.id)

structure Preview where
  currentRevision : Nat
  targetRevision : Nat
  added : List Nat
  removed : List Nat
  updated : List Nat
  orderChanged : Bool
  currentSettings : Nat
  restoredSettings : Nat
  deriving DecidableEq, Repr

/-- `CatalogPreview::compare`: entries are matched by ID, lists keep catalog order. -/
def compare (currentRevision targetRevision : Nat) (current target : Snapshot) : Preview where
  currentRevision := currentRevision
  targetRevision := targetRevision
  added := (target.additions.filter (fun e => (pos e.id (ids current.additions)).isNone)).map
    (·.name)
  removed := (current.additions.filter (fun e => !(ids target.additions).contains e.id)).map
    (·.name)
  updated := (target.additions.filter (fun e =>
    match findId e.id current.additions with
    | some previous => previous != e
    | none => false)).map (·.name)
  orderChanged := !sortedB (target.additions.filterMap (fun e => pos e.id (ids current.additions)))
  currentSettings := current.settings
  restoredSettings := target.settings

def latest (s : Store) : Option Nat := s.history.head?.map (·.1)

def snapshotAt (s : Store) (revision : Nat) : Option Snapshot :=
  (s.history.find? (·.1 == revision)).map (·.2)

/-- The revision number `write_revision` assigns after `previous`. -/
def nextRevision : Option Nat → Nat
  | some p => p + 1
  | none => 0

/-- `write_revision`: records `snap` after `previous` and drops the expired predecessor. -/
def writeRevision (history : List (Nat × Snapshot)) (previous : Option Nat) (snap : Snapshot) :
    List (Nat × Snapshot) :=
  let revision := nextRevision previous
  let kept := if retainedRevisions ≤ revision then
      history.filter (·.1 != revision - retainedRevisions)
    else history
  (revision, snap) :: kept

/-- `commit_catalog`'s live write: a recorded edit writes only the table it changed. -/
def writeLive (live : Snapshot) : Part → Snapshot → Snapshot
  | .settings, catalog => { live with settings := catalog.settings }
  | .additions, catalog => { live with additions := catalog.additions }

/-- Whether the live catalog differs from its newest recorded snapshot (`CatalogDrift`). -/
def drifted (s : Store) : Bool :=
  match latest s with
  | some current => snapshotAt s current != some s.live
  | none => false

/-- `edit_catalog`: `change` either refuses with an outcome or returns the outcome, the edited
    catalog and the live table to write. The first recorded edit also records a baseline. A change
    on a drifted catalog is refused with `none` (`CatalogDrift`) and writes nothing. -/
def editCatalog {β : Type} (s : Store) (change : Snapshot → β ⊕ (β × Part × Snapshot)) :
    Store × Option β :=
  match change s.live with
  | .inl out => (s, some out)
  | .inr (out, part, catalog) =>
    if drifted s then (s, none)
    else
      let baseline := if s.history.isEmpty then writeRevision [] none s.live else s.history
      ({ live := writeLive s.live part catalog,
         history := writeRevision baseline (some ((latest s).getD 0)) catalog }, some out)

/-- `add_emote`: rejects a duplicate ID, a duplicate name or a full list, else appends. -/
def addChange (e : Emote) (c : Snapshot) : AddOutcome ⊕ (AddOutcome × Part × Snapshot) :=
  if c.additions.any (·.id == e.id) then .inl .DuplicateId
  else if c.additions.any (·.name == e.name) then .inl .DuplicateName
  else if maxAdditions ≤ c.additions.length then .inl .Full
  else .inr (.Added, .additions, { c with additions := c.additions ++ [e] })

/-- `remove_emote`: removes every addition with ID `x`, or reports that none matched. -/
def removeChange (x : Nat) (c : Snapshot) : Bool ⊕ (Bool × Part × Snapshot) :=
  if c.additions.any (·.id == x) then
    .inr (true, .additions, { c with additions := c.additions.filter (·.id != x) })
  else .inl false

/-- `save_guild_emotes`: replaces the policy unless it is already saved. -/
def settingsChange (settings : Nat) (c : Snapshot) : Unit ⊕ (Unit × Part × Snapshot) :=
  if c.settings = settings then .inl ()
  else .inr ((), .settings, { c with settings := settings })

def addEmote (s : Store) (e : Emote) : Store × Option AddOutcome := editCatalog s (addChange e)

def removeEmote (s : Store) (x : Nat) : Store × Option Bool := editCatalog s (removeChange x)

def saveSettings (s : Store) (settings : Nat) : Store × Option Unit :=
  editCatalog s (settingsChange settings)

/-- A write to the live additions that bypasses history, as an older binary can make. -/
def untrackedAdd (s : Store) (e : Emote) : Store :=
  if s.live.additions.any (·.id == e.id) then s
  else { s with live := { s.live with additions := s.live.additions ++ [e] } }

def preview (s : Store) (revision : Nat) : Option Preview :=
  (snapshotAt s revision).map (compare ((latest s).getD 0) revision s.live)

/-- The catalog a restore writes: the selected snapshot, except that a settings-only restore of
    a drifted guild keeps the live additions, so it can resolve drift while additions are off. -/
def restoreTarget (s : Store) (scope : Scope) (target : Snapshot) : Snapshot :=
  if scope = .settingsOnly ∧ drifted s = true then { target with additions := s.live.additions }
  else target

def restore (s : Store) (revision expected : Nat) (scope : Scope) : Store × RestoreOutcome :=
  match latest s with
  | none => (s, .Missing)
  | some current =>
    if current ≠ expected then (s, .Stale)
    else match snapshotAt s revision with
      | none => (s, .Missing)
      | some target =>
        if s.live = target ∧ snapshotAt s current = some s.live then (s, .Unchanged)
        else if scope = .settingsOnly ∧ s.live.additions ≠ target.additions ∧ drifted s = false then
          (s, .AdditionsDisabled)
        else
          let kept := restoreTarget s scope target
          ({ live := kept, history := writeRevision s.history (some current) kept },
            .Restored (current + 1))

/-! ### Invariants -/

/-- The newest recorded snapshot equals the live catalog. -/
def Tracked (s : Store) : Prop :=
  ∀ r snap rest, s.history = (r, snap) :: rest → snap = s.live

/-- Emote IDs are unique in the live catalog and in every retained snapshot. -/
def NodupIds (s : Store) : Prop :=
  (ids s.live.additions).Nodup ∧ ∀ entry ∈ s.history, (ids entry.2.additions).Nodup

/-- A change keeps the untouched table, so the live write equals the recorded catalog, and keeps
    IDs unique. -/
def WellFormed {β : Type} (s : Store) (change : Snapshot → β ⊕ (β × Part × Snapshot)) : Prop :=
  ∀ out part catalog, change s.live = .inr (out, part, catalog) →
    writeLive s.live part catalog = catalog ∧ (ids catalog.additions).Nodup

theorem mem_writeRevision {history : List (Nat × Snapshot)} {previous : Option Nat}
    {snap : Snapshot} {entry : Nat × Snapshot} (h : entry ∈ writeRevision history previous snap) :
    entry = (nextRevision previous, snap) ∨ entry ∈ history := by
  unfold writeRevision at h
  rcases List.mem_cons.mp h with h | h
  · exact .inl h
  · right
    split at h
    · exact (List.mem_filter.mp h).1
    · exact h

theorem snapshotAt_of_head {s : Store} {r : Nat} {snap : Snapshot}
    {rest : List (Nat × Snapshot)} (h : s.history = (r, snap) :: rest) :
    snapshotAt s r = some snap := by
  simp [snapshotAt, h]

theorem mem_of_snapshotAt {s : Store} {r : Nat} {snap : Snapshot}
    (h : snapshotAt s r = some snap) : (r, snap) ∈ s.history := by
  unfold snapshotAt at h
  cases hf : s.history.find? (·.1 == r) with
  | none => simp [hf] at h
  | some entry =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hr : entry.1 = r := by simpa using List.find?_some hf
    have : entry = (r, snap) := by
      cases entry
      simp_all
    exact this ▸ hmem

theorem tracked_editCatalog {β : Type} {s : Store} {change : Snapshot → β ⊕ (β × Part × Snapshot)}
    (hs : Tracked s) (hw : WellFormed s change) : Tracked (editCatalog s change).1 := by
  unfold editCatalog
  cases hc : change s.live with
  | inl out => simpa [hc] using hs
  | inr res =>
    obtain ⟨out, part, catalog⟩ := res
    have hlive := (hw out part catalog hc).1
    simp only
    split
    · exact hs
    · intro r snap rest h
      simp only [writeRevision, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨_, rfl⟩, _⟩ := h
      exact hlive.symm

theorem nodupIds_editCatalog {β : Type} {s : Store}
    {change : Snapshot → β ⊕ (β × Part × Snapshot)} (hs : NodupIds s) (hw : WellFormed s change) :
    NodupIds (editCatalog s change).1 := by
  unfold editCatalog
  cases hc : change s.live with
  | inl out => simpa [hc] using hs
  | inr res =>
    obtain ⟨out, part, catalog⟩ := res
    obtain ⟨hlive, hcat⟩ := hw out part catalog hc
    simp only
    split
    · exact hs
    refine ⟨by simpa [hlive] using hcat, ?_⟩
    intro entry hentry
    rcases mem_writeRevision hentry with rfl | hentry
    · exact hcat
    · split at hentry
      · rcases mem_writeRevision hentry with rfl | hentry
        · exact hs.1
        · cases hentry
      · exact hs.2 entry hentry

theorem nodup_ids_append {l : List Emote} {e : Emote} (hl : (ids l).Nodup)
    (he : l.any (·.id == e.id) = false) : (ids (l ++ [e])).Nodup := by
  simp only [ids, List.map_append, List.map_cons, List.map_nil]
  rw [List.nodup_append]
  refine ⟨hl, by simp, ?_⟩
  intro x hx y hy
  simp only [List.mem_singleton] at hy
  subst hy
  intro hxy
  subst hxy
  obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hx
  have := List.any_eq_false.mp he f hf
  simp_all

theorem wellFormed_addEmote (s : Store) (e : Emote) (hs : NodupIds s) :
    WellFormed s (addChange e) := by
  intro out part catalog h
  unfold addChange at h
  split at h
  · cases h
  · rename_i hid
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨rfl, nodup_ids_append hs.1 (by simpa using hid)⟩

theorem wellFormed_removeEmote (s : Store) (x : Nat) (hs : NodupIds s) :
    WellFormed s (removeChange x) := by
  intro out part catalog h
  unfold removeChange at h
  split at h
  · cases h
    refine ⟨rfl, ?_⟩
    exact hs.1.sublist ((List.filter_sublist).map _)
  · cases h

theorem wellFormed_saveSettings (s : Store) (settings : Nat) (hs : NodupIds s) :
    WellFormed s (settingsChange settings) := by
  intro out part catalog h
  unfold settingsChange at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, hs.1⟩

/-- 10a. Recorded edits keep the newest snapshot equal to the live catalog. -/
theorem tracked_edits {s : Store} (hs : Tracked s) (hn : NodupIds s) (e : Emote)
    (x settings : Nat) :
    Tracked (addEmote s e).1 ∧ Tracked (removeEmote s x).1 ∧ Tracked (saveSettings s settings).1 :=
  ⟨tracked_editCatalog hs (wellFormed_addEmote s e hn),
    tracked_editCatalog hs (wellFormed_removeEmote s x hn),
    tracked_editCatalog hs (wellFormed_saveSettings s settings hn)⟩

/-- 11a. Recorded edits and untracked additions keep emote IDs unique. -/
theorem nodupIds_edits {s : Store} (hn : NodupIds s) (e : Emote) (x settings : Nat) :
    NodupIds (addEmote s e).1 ∧ NodupIds (removeEmote s x).1 ∧
      NodupIds (saveSettings s settings).1 ∧ NodupIds (untrackedAdd s e) := by
  refine ⟨nodupIds_editCatalog hn (wellFormed_addEmote s e hn),
    nodupIds_editCatalog hn (wellFormed_removeEmote s x hn),
    nodupIds_editCatalog hn (wellFormed_saveSettings s settings hn), ?_⟩
  unfold untrackedAdd
  split
  · exact hn
  · rename_i hid
    exact ⟨nodup_ids_append hn.1 (by simpa using hid), hn.2⟩

/-! ### Restore -/

/-- 8a. A restore that returns anything other than `Restored` leaves the store unchanged. -/
theorem restore_refusal_keeps_store {s s' : Store} {revision expected : Nat} {scope : Scope}
    {out : RestoreOutcome} (h : restore s revision expected scope = (s', out))
    (hout : ∀ r, out ≠ .Restored r) : s' = s := by
  unfold restore at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | (cases h; exact absurd rfl (hout _))

/-- 8b. Confirming against a revision that is no longer current is `Stale` and writes nothing. -/
theorem restore_stale_never_writes {s : Store} {current revision expected : Nat} {scope : Scope}
    (hlat : latest s = some current) (hne : current ≠ expected) :
    restore s revision expected scope = (s, .Stale) := by
  simp [restore, hlat, hne]

/-- A restore writes the selected settings, and the selected additions unless it is a
    settings-only restore of a drifted guild. -/
theorem restoreTarget_settings (s : Store) (scope : Scope) (target : Snapshot) :
    (restoreTarget s scope target).settings = target.settings := by
  unfold restoreTarget; split <;> rfl

/-- A guild that has not drifted gets exactly the selected snapshot. -/
theorem restoreTarget_of_not_drifted {s : Store} (scope : Scope) (target : Snapshot)
    (hd : drifted s = false) : restoreTarget s scope target = target := by
  simp [restoreTarget, hd]

/-- 9. A successful restore makes the selected snapshot live (keeping the live additions for a
    settings-only restore of a drifted guild) and records it as the newest revision. -/
theorem restore_sets_live {s s' : Store} {revision expected r : Nat} {scope : Scope}
    (h : restore s revision expected scope = (s', .Restored r)) :
    ∃ target, snapshotAt s revision = some target ∧ s'.live = restoreTarget s scope target ∧
      latest s' = some r ∧ snapshotAt s' r = some s'.live ∧ r = expected + 1 := by
  unfold restore at h
  split at h
  · cases h
  · rename_i current hlat
    split at h
    · cases h
    · rename_i heq
      split at h
      · cases h
      · rename_i target htarget
        split at h
        · cases h
        · split at h
          · cases h
          · cases h
            have hce : current = expected := Classical.byContradiction heq
            refine ⟨target, htarget, rfl, ?_, ?_, by rw [hce]⟩
            · simp [latest, writeRevision, nextRevision]
            · simp [snapshotAt, writeRevision, nextRevision]

/-- 10b. Restores keep the newest snapshot equal to the live catalog. -/
theorem tracked_restore {s : Store} {revision expected : Nat} {scope : Scope} (hs : Tracked s) :
    Tracked (restore s revision expected scope).1 := by
  cases hr : restore s revision expected scope with
  | mk s' out =>
    by_cases hout : ∃ r, out = .Restored r
    · obtain ⟨r, rfl⟩ := hout
      obtain ⟨target, _, hlive, _, _, _⟩ := restore_sets_live hr
      intro r' snap rest h
      unfold restore at hr
      repeat' split at hr
      all_goals (try cases hr)
      all_goals
        simp only [writeRevision, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨_, rfl⟩, _⟩ := h
        rfl
    · have := restore_refusal_keeps_store hr (fun r h => hout ⟨r, h⟩)
      simpa [this] using hs

/-- 10c. Once the live catalog drifts from its newest snapshot, an ordinary edit is refused
    with `none` and writes nothing, whatever the change would have been. -/
theorem drifted_edit_keeps_store {β : Type} {s : Store}
    {change : Snapshot → β ⊕ (β × Part × Snapshot)} (hd : drifted s = true) :
    (editCatalog s change).1 = s ∧
      ((editCatalog s change).2 = none ↔ ∃ edit, change s.live = .inr edit) := by
  unfold editCatalog
  cases hc : change s.live with
  | inl out => simp
  | inr res => simp [hd]

/-- 10d. A tracked guild never drifts, so its ordinary edits are never refused for drift. -/
theorem tracked_not_drifted {s : Store} (hs : Tracked s) : drifted s = false := by
  unfold drifted
  cases hh : s.history with
  | nil => simp [latest, hh]
  | cons head rest =>
    obtain ⟨r, snap⟩ := head
    have hlat : latest s = some r := by simp [latest, hh]
    have hsnap := snapshotAt_of_head hh
    rw [hs r snap rest hh] at hsnap
    simp [hlat, hsnap]

/-- 10e. A successful restore leaves the guild tracked, even when it started drifted, so a
    restore is how an administrator resolves drift. -/
theorem restored_is_tracked {s s' : Store} {revision expected r : Nat} {scope : Scope}
    (h : restore s revision expected scope = (s', .Restored r)) : Tracked s' := by
  obtain ⟨_, _, _, hlat, hsnap, _⟩ := restore_sets_live h
  intro r' snap rest hh
  have hr : r' = r := by simpa [latest, hh] using hlat
  subst hr
  rw [snapshotAt_of_head hh] at hsnap
  exact Option.some.inj hsnap

/-- 10f. A drifted guild is never told that additions are off: with additions disabled its
    restore keeps the live additions and resolves drift instead. -/
theorem drifted_restore_not_disabled {s : Store} {revision expected : Nat} {scope : Scope}
    (hd : drifted s = true) : (restore s revision expected scope).2 ≠ .AdditionsDisabled := by
  unfold restore
  repeat' split
  all_goals simp_all

/-- 11b. Restores keep emote IDs unique. -/
theorem nodupIds_restore {s : Store} {revision expected : Nat} {scope : Scope} (hn : NodupIds s) :
    NodupIds (restore s revision expected scope).1 := by
  unfold restore
  split
  · exact hn
  · split
    · exact hn
    · split
      · exact hn
      · rename_i target htarget
        repeat' split
        all_goals try exact hn
        have htn : (ids (restoreTarget s scope target).additions).Nodup := by
          unfold restoreTarget
          split
          · exact hn.1
          · exact hn.2 _ (mem_of_snapshotAt htarget)
        refine ⟨htn, ?_⟩
        intro entry hentry
        rcases mem_writeRevision hentry with rfl | hentry
        · exact htn
        · exact hn.2 entry hentry

/-! ### Preview -/

/-- The preview lists no added, removed or updated emote and no order change. -/
def additionsUnchanged (p : Preview) : Bool :=
  p.added.isEmpty && p.removed.isEmpty && p.updated.isEmpty && !p.orderChanged

theorem pos_isNone_iff {x : Nat} : ∀ {l : List Nat}, (pos x l).isNone ↔ x ∉ l
  | [] => by simp [pos]
  | a :: l => by
    by_cases h : a = x
    · subst h
      simp [pos]
    · have ih := pos_isNone_iff (x := x) (l := l)
      simp only [pos, h, ↓reduceIte, Option.isNone_map, List.mem_cons]
      constructor
      · intro hn hm
        rcases hm with hm | hm
        · exact h hm.symm
        · exact ih.mp hn hm
      · intro hm
        exact ih.mpr (fun hl => hm (.inr hl))

theorem sortedB_map_succ : ∀ l : List Nat, sortedB (l.map (· + 1)) = sortedB l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := sortedB_map_succ (b :: rest)
    simp only [List.map_cons] at ih ⊢
    simp [sortedB, ih]

theorem sortedB_cons_zero (l : List Nat) : sortedB (0 :: l) = sortedB l := by
  cases l <;> simp [sortedB]

theorem sortedB_head_le : ∀ {a : Nat} {l : List Nat}, sortedB (a :: l) = true → ∀ x ∈ l, a ≤ x
  | _, [], _, _, hx => by cases hx
  | _, b :: rest, h, x, hx => by
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.le_trans h.1 (sortedB_head_le h.2 x hx)

theorem filterMap_pos_cons {a : Nat} {A : List Nat} : ∀ {B : List Nat}, a ∉ B →
    B.filterMap (fun x => pos x (a :: A)) = (B.filterMap (fun x => pos x A)).map (· + 1)
  | [], _ => rfl
  | x :: B, h => by
    have hx : a ≠ x := fun e => h (by simp [e])
    have ih := filterMap_pos_cons (A := A) (B := B) (fun hm => h (List.mem_cons_of_mem _ hm))
    have hpos : pos x (a :: A) = (pos x A).map (· + 1) := by simp [pos, hx]
    simp only [List.filterMap_cons, hpos, ih]
    cases pos x A <;> simp

/-- Positions that never decrease mean the target IDs appear in the current order. -/
theorem sublist_of_sortedB : ∀ {A B : List Nat}, A.Nodup → B.Nodup → (∀ x ∈ B, x ∈ A) →
    sortedB (B.filterMap (fun x => pos x A)) = true → B.Sublist A
  | [], B, _, _, hsub, _ => by
    cases B with
    | nil => exact List.Sublist.slnil
    | cons x _ => exact absurd (hsub x (by simp)) (by simp)
  | a :: A, B, hA, hB, hsub, hsort => by
    have hA' := List.nodup_cons.mp hA
    by_cases ha : a ∈ B
    · cases B with
      | nil => cases ha
      | cons b B =>
        have hB' := List.nodup_cons.mp hB
        by_cases hba : b = a
        · subst hba
          have hsort' : sortedB (B.filterMap (fun x => pos x A)) = true := by
            have hzero : pos b (b :: A) = some 0 := by simp [pos]
            simp only [List.filterMap_cons, hzero] at hsort
            rw [filterMap_pos_cons hB'.1, sortedB_cons_zero, sortedB_map_succ] at hsort
            exact hsort
          have hsubB : ∀ x ∈ B, x ∈ A := by
            intro x hx
            rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem _ hx)) with rfl | h
            · exact absurd hx hB'.1
            · exact h
          exact (sublist_of_sortedB hA'.2 hB'.2 hsubB hsort').cons_cons b
        · exfalso
          have haB : a ∈ B := by
            rcases List.mem_cons.mp ha with h | h
            · exact absurd h.symm hba
            · exact h
          have hbA : b ∈ A := by
            rcases List.mem_cons.mp (hsub b (by simp)) with h | h
            · exact absurd h hba
            · exact h
          cases hk : pos b A with
          | none => exact (pos_isNone_iff.mp (by simp [hk])) hbA
          | some k =>
            have hhead : pos b (a :: A) = some (k + 1) := by
              simp [pos, Ne.symm hba, hk]
            have hzero : 0 ∈ B.filterMap (fun x => pos x (a :: A)) :=
              List.mem_filterMap.mpr ⟨a, haB, by simp [pos]⟩
            simp only [List.filterMap_cons, hhead] at hsort
            have := sortedB_head_le hsort 0 hzero
            omega
    · have hsort' : sortedB (B.filterMap (fun x => pos x A)) = true := by
        rw [filterMap_pos_cons ha, sortedB_map_succ] at hsort
        exact hsort
      have hsubB : ∀ x ∈ B, x ∈ A := by
        intro x hx
        rcases List.mem_cons.mp (hsub x hx) with rfl | h
        · exact absurd hx ha
        · exact h
      exact (sublist_of_sortedB hA'.2 hB hsubB hsort').cons a

theorem sortedB_of_sublist {B A : List Nat} (h : B.Sublist A) :
    A.Nodup → sortedB (B.filterMap (fun x => pos x A)) = true := by
  induction h with
  | slnil => intro _; rfl
  | cons a h ih =>
    intro hA
    have hA' := List.nodup_cons.mp hA
    rw [filterMap_pos_cons (fun hm => hA'.1 (h.subset hm)), sortedB_map_succ]
    exact ih hA'.2
  | cons_cons a h ih =>
    intro hA
    have hA' := List.nodup_cons.mp hA
    have hzero : ∀ L, pos a (a :: L) = some 0 := by intro L; simp [pos]
    simp only [List.filterMap_cons, hzero]
    rw [filterMap_pos_cons (fun hm => hA'.1 (h.subset hm)), sortedB_cons_zero, sortedB_map_succ]
    exact ih hA'.2

theorem eq_of_sublist_covers {B A : List Nat} (h : B.Sublist A) :
    A.Nodup → (∀ x ∈ A, x ∈ B) → B = A := by
  induction h with
  | slnil => intro _ _; rfl
  | cons a h _ =>
    intro hA hcov
    exact absurd (h.subset (hcov a (by simp))) (List.nodup_cons.mp hA).1
  | cons_cons a h ih =>
    intro hA hcov
    have hA' := List.nodup_cons.mp hA
    congr 1
    apply ih hA'.2
    intro x hx
    rcases List.mem_cons.mp (hcov x (List.mem_cons_of_mem _ hx)) with rfl | h
    · exact absurd hx hA'.1
    · exact h

theorem findId_eq_of_mem : ∀ {a : List Emote} {e p : Emote}, (ids a).Nodup → e ∈ a →
    findId e.id a = some p → p = e
  | [], _, _, _, he, _ => by cases he
  | x :: a, e, p, hn, he, hf => by
    have hn' := List.nodup_cons.mp (by simpa [ids] using hn : (x.id :: ids a).Nodup)
    by_cases hx : x.id = e.id
    · simp only [findId, hx, ↓reduceIte, Option.some.injEq] at hf
      rcases List.mem_cons.mp he with rfl | he'
      · exact hf.symm
      · exact absurd (hx ▸ List.mem_map.mpr ⟨e, he', rfl⟩) hn'.1
    · simp only [findId, hx, ↓reduceIte] at hf
      rcases List.mem_cons.mp he with rfl | he'
      · exact absurd rfl hx
      · exact findId_eq_of_mem hn'.2 he' hf

theorem eq_of_ids_eq : ∀ {a b : List Emote}, ids a = ids b → (ids b).Nodup →
    (∀ e ∈ b, ∀ p, findId e.id a = some p → p = e) → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp [ids] at h
  | _ :: _, [], h, _, _ => by simp [ids] at h
  | x :: a, y :: b, h, hn, hf => by
    simp only [ids, List.map_cons, List.cons.injEq] at h
    have hxy : x = y := hf y (by simp) x (by simp [findId, h.1])
    have hn' := List.nodup_cons.mp (by simpa [ids] using hn : (y.id :: ids b).Nodup)
    have ih : a = b := eq_of_ids_eq h.2 hn'.2 (fun e he p hp => hf e (List.mem_cons_of_mem _ he) p
      (by
        have hne : x.id ≠ e.id := fun heq =>
          hn'.1 (h.1 ▸ heq ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
        simp [findId, hne, hp]))
    rw [hxy, ih]

/-- 12. With unique IDs, the preview reports no change to additions exactly when they are equal. -/
theorem preview_additions_unchanged_iff {c t : Nat} {cur tgt : Snapshot}
    (hc : (ids cur.additions).Nodup) (ht : (ids tgt.additions).Nodup) :
    additionsUnchanged (compare c t cur tgt) = true ↔ cur.additions = tgt.additions := by
  have hfm : tgt.additions.filterMap (fun e => pos e.id (ids cur.additions)) =
      (ids tgt.additions).filterMap (fun x => pos x (ids cur.additions)) := by
    simp [ids, List.filterMap_map, Function.comp_def]
  simp only [additionsUnchanged, compare, hfm, Bool.and_eq_true, Bool.not_eq_true',
    Bool.not_eq_false', List.isEmpty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  constructor
  · rintro ⟨⟨⟨hadd, hrem⟩, hupd⟩, hord⟩
    have hTC : ∀ x ∈ ids tgt.additions, x ∈ ids cur.additions := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact Classical.byContradiction fun hm => hadd e he (pos_isNone_iff.mpr hm)
    have hCT : ∀ x ∈ ids cur.additions, x ∈ ids tgt.additions := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have := hrem e he
      simpa using this
    have hsorted : sortedB ((ids tgt.additions).filterMap (fun x => pos x (ids cur.additions)))
        = true := by simpa using hord
    have hsub := sublist_of_sortedB hc ht hTC hsorted
    have hids := eq_of_sublist_covers hsub hc hCT
    apply eq_of_ids_eq hids.symm ht
    intro e he p hp
    have := hupd e he
    simp only [hp, bne_iff_ne, ne_eq, Classical.not_not] at this
    exact this
  · intro heq
    rw [← heq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro e he
      have : e.id ∈ ids cur.additions := List.mem_map.mpr ⟨e, he, rfl⟩
      intro hn
      exact (pos_isNone_iff.mp (by simpa using hn)) this
    · intro e he
      have hm : e.id ∈ ids cur.additions := List.mem_map.mpr ⟨e, he, rfl⟩
      simp only [Bool.not_eq_false, List.contains_iff_mem]
      exact hm
    · intro e he
      cases hf : findId e.id cur.additions with
      | none => simp
      | some p => simp [findId_eq_of_mem hc he hf]
    · simpa using sortedB_of_sublist (List.Sublist.refl _) hc

/-- 13. Confirming a preview of a tracked guild does what the preview shows: `Unchanged` when it
    shows no change, `AdditionsDisabled` when a settings-only restore would change additions, and
    otherwise the next revision. -/
theorem preview_matches_restore {s : Store} {revision : Nat} {p : Preview} (scope : Scope)
    (hs : Tracked s) (hn : NodupIds s) (hp : preview s revision = some p) :
    (restore s revision p.currentRevision scope).2 =
      if additionsUnchanged p ∧ p.currentSettings = p.restoredSettings then .Unchanged
      else if scope = .settingsOnly ∧ additionsUnchanged p = false then .AdditionsDisabled
      else .Restored (p.currentRevision + 1) := by
  unfold preview at hp
  cases htarget : snapshotAt s revision with
  | none => simp [htarget] at hp
  | some target =>
    simp only [htarget, Option.map_some, Option.some.injEq] at hp
    subst hp
    cases hh : s.history with
    | nil => simp [snapshotAt, hh] at htarget
    | cons head rest =>
      obtain ⟨current, snap⟩ := head
      have hlat : latest s = some current := by simp [latest, hh]
      have hcur := snapshotAt_of_head hh
      rw [hs current snap rest hh] at hcur
      have htn := hn.2 _ (mem_of_snapshotAt htarget)
      have hiff := preview_additions_unchanged_iff (c := current) (t := revision) hn.1 htn
      have heqiff : s.live = target ↔ s.live.additions = target.additions ∧
          s.live.settings = target.settings := by
        constructor
        · rintro rfl; exact ⟨rfl, rfl⟩
        · rintro ⟨ha, hs⟩
          cases hl : s.live
          cases target
          simp_all
      have hcr : ∀ c t a b, (compare c t a b).currentRevision = c := fun _ _ _ _ => rfl
      have hcs : ∀ c t a b, (compare c t a b).currentSettings = a.settings := fun _ _ _ _ => rfl
      have hrs : ∀ c t a b, (compare c t a b).restoredSettings = b.settings := fun _ _ _ _ => rfl
      simp only [hlat, Option.getD_some, hcr, hcs, hrs]
      generalize additionsUnchanged (compare current revision s.live target) = u at hiff ⊢
      have hd := tracked_not_drifted hs
      simp only [restore, hlat, ne_eq, not_true_eq_false, ↓reduceIte, htarget, hcur, hd, and_true]
      by_cases hl : s.live = target
      · have hu : u = true := hiff.mpr (by rw [hl])
        simp [hl, hu]
      · have hne : ¬ (u = true ∧ s.live.settings = target.settings) := by
          rw [hiff]
          exact fun h => hl (heqiff.mpr h)
        simp only [hl, ↓reduceIte, hne]
        cases scope <;> cases u <;> simp_all

end BotgeCoreLean.CatalogRestore
