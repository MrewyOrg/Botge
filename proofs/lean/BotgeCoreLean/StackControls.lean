/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
import BotgeCoreLean.Tickets

/-!
# Stack Controls State Machine and Invariants

Models `StackControls` from `crates/botge-app/src/stacks.rs` over `BotgeCoreLean.Tickets` and
proves:
6. `guild_non_interference`: foreign guilds receive `Err .Stale` with state unchanged.
7. `draft_commit_at_most_once`: `saveDraft` retires `tok` and demotes the replacement to
   `Draft false`, so neither `tok` nor `retry` can commit again.
-/

namespace BotgeCoreLean.StackControls

open BotgeCoreLean.Tickets

inductive Control where
  | Page
  | Form
  | Draft (prepared : Bool)
  | Delete
  deriving DecidableEq, Repr

def Control.lifetime : Control → Nat
  | .Page | .Draft _ => 300
  | .Form | .Delete => 120

structure ScopedControl where
  guild : Nat
  ctrl : Control
  deriving DecidableEq, Repr

abbrev StackTable := Table ScopedControl

def issueStack (table : StackTable) (owner guild : Nat) (ctrl : Control) (now fresh : Nat) :
    StackTable × Except TicketProblem Nat :=
  issue table owner { guild := guild, ctrl := ctrl } (now + ctrl.lifetime) now fresh

def readStack (table : StackTable) (owner guild tok now : Nat) :
    StackTable × Except TicketProblem Control :=
  match Tickets.read table owner tok now with
  | (t, .error e) => (t, .error e)
  | (t, .ok sc) =>
    if sc.guild == guild then (t, .ok sc.ctrl)
    else (t, .error .Stale)

def editDraft (table : StackTable) (owner guild source now fresh : Nat) :
    StackTable × Except TicketProblem Nat :=
  let res := issueDerived table owner source (now + Control.Form.lifetime) now fresh
    (fun sc =>
      match sc.ctrl with
      | .Draft _ =>
        if sc.guild == guild then some ({ guild := sc.guild, ctrl := .Form }, ()) else none
      | _ => none)
  (res.1, res.2.map Prod.fst)

def rotateStack (table : StackTable) (owner guild tok : Nat) (next : Option Control)
    (now fresh : Nat) : StackTable × Except TicketProblem (Option Nat) :=
  let expires := match next with | none => now | some c => now + c.lifetime
  rotateWhen table owner tok (next.map fun c => { guild := guild, ctrl := c }) expires now fresh
    (fun sc => sc.guild == guild)

def saveDraft (table : StackTable) (owner guild tok now fresh : Nat) :
    StackTable × Except TicketProblem Nat :=
  let next := Control.Draft false
  let res := rotateWhen table owner tok (some { guild := guild, ctrl := next })
    (now + next.lifetime) now fresh
    (fun sc => sc.guild == guild && sc.ctrl == .Draft true)
  match res with
  | (t, .error e) => (t, .error e)
  | (t, .ok none) => (t, .error .Stale)
  | (t, .ok (some retry)) => (t, .ok retry)

/-- 6. Guild non-interference: a foreign guild on a live token fails with `Stale`,
    leaving `table` unchanged. -/
theorem guild_non_interference {table : StackTable} {e : Entry ScopedControl}
    {owner guild tok now fresh : Nat} (hlook : lookup table tok = some e)
    (hlive : e.expires > now) (hown : e.owner = owner) (hne : e.grant.guild ≠ guild)
    (next : Option Control) :
    readStack table owner guild tok now = (table, .error .Stale) ∧
      rotateStack table owner guild tok next now fresh = (table, .error .Stale) ∧
      saveDraft table owner guild tok now fresh = (table, .error .Stale) ∧
      editDraft table owner guild tok now fresh = (table, .error .Stale) := by
  have hauth : authorized table owner tok now = .ok e := by
    unfold authorized
    rw [hlook]
    have hnotle : ¬(e.expires ≤ now) := Nat.not_le_of_gt hlive
    simp [hnotle, hown]
  have hne_bool : (e.grant.guild == guild) = false := beq_false_of_ne hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [readStack, Tickets.read, hauth, hne_bool]
  · simp [rotateStack, rotateWhen, hauth, hne_bool]
  · simp [saveDraft, rotateWhen, hauth, hne_bool]
  · simp only [editDraft, issueDerived, hauth]
    cases e.grant.ctrl <;> simp [hne_bool, Except.map]

/-- 7. At-most-once draft save: `saveDraft` retires `tok` and demotes `retry` to `Draft false`,
    so neither `tok` nor `retry` can ever pass `saveDraft` again. -/
theorem draft_commit_at_most_once {table table' : StackTable}
    {owner guild tok now fresh retry : Nat}
    (hfresh : fresh ≠ tok)
    (hstep : saveDraft table owner guild tok now fresh = (table', .ok retry))
    (nextOwner1 nextGuild1 nextNow1 nextFresh1 : Nat)
    (nextOwner2 nextGuild2 nextNow2 nextFresh2 : Nat) :
    (saveDraft table' nextOwner1 nextGuild1 tok nextNow1 nextFresh1).2 = .error .Stale ∧
      (saveDraft table' nextOwner2 nextGuild2 retry nextNow2 nextFresh2).2 ≠ .ok nextFresh2 := by
  have hcore :
      lookup table' tok = none ∧
      ∃ e, lookup table' retry = some e ∧ e.grant.ctrl = .Draft false := by
    unfold saveDraft at hstep
    dsimp only at hstep
    split at hstep
    · simp at hstep
    · simp at hstep
    · rename_i t r hrot
      injection hstep with htab hretry
      injection hretry with hr'
      subst htab
      subst hr'
      have hret := single_use_retire_rotateWhen (nextOwner := 0) (nextNow := 0) hfresh hrot
      refine ⟨hret.1, ?_⟩
      unfold rotateWhen at hrot
      cases hauth : authorized table owner tok now with
      | error err => simp [hauth] at hrot
      | ok entry =>
        simp only [hauth] at hrot
        split at hrot
        · simp at hrot
        · injection hrot with htab' hopt'
          injection hopt' with hr
          injection hr with hr2
          subst hr2
          subst htab'
          refine ⟨Entry.mk fresh owner (ScopedControl.mk guild (.Draft false))
            (now + Control.lifetime (.Draft false)), ?_, rfl⟩
          unfold lookup
          simp only [List.find?_cons, beq_self_eq_true]
  obtain ⟨htok_none, e, hretry_some, hfalse⟩ := hcore
  constructor
  · simp [saveDraft, rotateWhen, authorized, htok_none]
  · intro hok
    unfold saveDraft rotateWhen at hok
    cases hauth2 : authorized table' nextOwner2 retry nextNow2 with
    | error err => simp [hauth2] at hok
    | ok e2 =>
      have hlook2 : lookup table' retry = some e2 := (authorized_ok_props hauth2).1
      rw [hretry_some] at hlook2
      injection hlook2 with heq
      subst heq
      simp [hauth2, hfalse] at hok

end BotgeCoreLean.StackControls
