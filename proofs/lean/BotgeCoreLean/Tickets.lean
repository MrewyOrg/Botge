/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/

/-!
# Pure Ticket Table Specification and Invariants

Models `PersonalTicketTable<T, Time>` from `crates/botge-app/src/tickets.rs` and proves:
1. `table_card_le_max`: global capacity bound (`≤ maxTickets`).
2. `owner_live_le_max`: per-owner live control bound (`≤ maxOwnerTickets`), including `rotate_when`.
3. `single_use_retire`: retired tokens are absent and cannot be re-used.
4. `owner_non_interference`: foreign owners receive `Err .Owner` with state unchanged.
5. `issue_derived_source_survives_and_dominates`: `source` survives purge and
   `expires'(source) ≥ expires'(derived)`.
-/

namespace BotgeCoreLean.Tickets

def maxTickets : Nat := 512
def maxOwnerTickets : Nat := 16

inductive TicketProblem where
  | Busy
  | Stale
  | Owner
  deriving DecidableEq, Repr

structure Entry (α : Type) where
  token : Nat
  owner : Nat
  grant : α
  expires : Nat
  deriving DecidableEq, Repr

abbrev Table (α : Type) := List (Entry α)

def lookup {α : Type} (table : Table α) (tok : Nat) : Option (Entry α) :=
  table.find? (fun e => e.token == tok)

def eraseTok {α : Type} (table : Table α) (tok : Nat) : Table α :=
  table.filter (fun e => e.token != tok)

def purge {α : Type} (table : Table α) (now : Nat) : Table α :=
  table.filter (fun e => decide (e.expires > now))

def liveCount {α : Type} (table : Table α) (owner now : Nat) : Nat :=
  (table.filter (fun e => e.owner == owner && decide (e.expires > now))).length

def hasRoom {α : Type} (table : Table α) (owner now : Nat) : Bool :=
  let purged := purge table now
  decide (purged.length < maxTickets) && decide (liveCount purged owner now < maxOwnerTickets)

def authorized {α : Type} (table : Table α) (owner tok now : Nat) :
    Except TicketProblem (Entry α) :=
  match lookup table tok with
  | none => .error .Stale
  | some e =>
    if e.expires ≤ now then .error .Stale
    else if e.owner != owner then .error .Owner
    else .ok e

def extendSource {α : Type} (table : Table α) (source deadline : Nat) : Table α :=
  table.map (fun e => if e.token == source then { e with expires := max e.expires deadline } else e)

def issue {α : Type} (table : Table α) (owner : Nat) (grant : α) (expires now fresh : Nat) :
    Table α × Except TicketProblem Nat :=
  let purged := purge table now
  if decide (purged.length < maxTickets) &&
      decide (liveCount purged owner now < maxOwnerTickets) then
    ({ token := fresh, owner := owner, grant := grant, expires := expires } :: purged, .ok fresh)
  else
    (table, .error .Busy)

def read {α : Type} (table : Table α) (owner tok now : Nat) :
    Table α × Except TicketProblem α :=
  match authorized table owner tok now with
  | .error e => (table, .error e)
  | .ok e => (table, .ok e.grant)

def issueDerived {α β : Type} (table : Table α) (owner source deadline now fresh : Nat)
    (derive : α → Option (α × β)) : Table α × Except TicketProblem (Nat × β) :=
  match authorized table owner source now with
  | .error e => (table, .error e)
  | .ok e =>
    match derive e.grant with
    | none => (table, .error .Stale)
    | some (derived, resp) =>
      let purged := purge table now
      if decide (purged.length < maxTickets) &&
          decide (liveCount purged owner now < maxOwnerTickets) then
        let extended := extendSource purged source deadline
        ({ token := fresh, owner := owner, grant := derived, expires := deadline } :: extended,
          .ok (fresh, resp))
      else
        (table, .error .Busy)

def redeem {α : Type} (table : Table α) (owner tok now : Nat) :
    Table α × Except TicketProblem α :=
  match authorized table owner tok now with
  | .error e => (table, .error e)
  | .ok e => (eraseTok table tok, .ok e.grant)

def rotateWhen {α : Type} (table : Table α) (owner tok : Nat) (replacement : Option α)
    (expires now fresh : Nat) (allow : α → Bool) :
    Table α × Except TicketProblem (Option Nat) :=
  match authorized table owner tok now with
  | .error e => (table, .error e)
  | .ok e =>
    if !allow e.grant then
      (table, .error .Stale)
    else
      let retired := eraseTok table tok
      match replacement with
      | none => (retired, .ok none)
      | some grant =>
        ({ token := fresh, owner := owner, grant := grant, expires := expires } :: retired,
          .ok (some fresh))

/-! ### Helper lemmas -/

private theorem length_filter_le {γ : Type} (p : γ → Bool) (xs : List γ) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> simp <;> omega

private theorem length_filter_lt_of_mem {γ : Type} (p : γ → Bool) {xs : List γ} {x : γ}
    (hmem : x ∈ xs) (hp : p x = false) : (xs.filter p).length < xs.length := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem_ys
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hle := length_filter_le p ys
      omega
    · have ih' := ih hmem_ys
      cases hpy : p y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte, List.length_cons]
        omega

private theorem filter_comm {γ : Type} (p q : γ → Bool) (xs : List γ) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih]

private theorem mem_of_find?_eq_some {γ : Type} {p : γ → Bool} {xs : List γ} {x : γ}
    (h : xs.find? p = some x) : x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.find?_cons] at h
    cases hpy : p y
    · rw [hpy] at h
      obtain ⟨hmem, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem y hmem, hp⟩
    · rw [hpy] at h
      injection h with hEq
      subst hEq
      exact ⟨List.mem_cons_self, hpy⟩

private theorem find?_eq_none_of_forall {γ : Type} {p : γ → Bool} {xs : List γ}
    (h : ∀ x ∈ xs, p x = false) : xs.find? p = none := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.find?_cons]
    have hy : p y = false := h y List.mem_cons_self
    rw [hy]
    exact ih (fun x hx => h x (List.mem_cons_of_mem y hx))

private theorem lookup_eraseTok_self {α : Type} (table : Table α) (tok : Nat) :
    lookup (eraseTok table tok) tok = none := by
  unfold lookup eraseTok
  apply find?_eq_none_of_forall
  intro e he
  have hmem := (List.mem_filter.mp he).2
  simp only [bne_iff_ne, ne_eq] at hmem
  simp [hmem]

private theorem length_eraseTok_lt {α : Type} {table : Table α} {tok : Nat} {e : Entry α}
    (hlook : lookup table tok = some e) :
    (eraseTok table tok).length < table.length := by
  obtain ⟨hmem, htok⟩ := mem_of_find?_eq_some hlook
  have hfalse : (e.token != tok) = false := by
    simp only [beq_iff_eq] at htok
    simp [htok]
  exact length_filter_lt_of_mem (fun x : Entry α => x.token != tok) hmem hfalse

private theorem liveCount_eraseTok_lt {α : Type} {table : Table α} {tok now : Nat} {e : Entry α}
    (hlook : lookup table tok = some e) (hlive : e.expires > now) :
    liveCount (eraseTok table tok) e.owner now < liveCount table e.owner now := by
  obtain ⟨hmem, htok⟩ := mem_of_find?_eq_some hlook
  unfold liveCount eraseTok
  rw [filter_comm]
  have hmem' : e ∈ table.filter (fun a => a.owner == e.owner && decide (a.expires > now)) :=
    List.mem_filter.mpr ⟨hmem, by simp [hlive]⟩
  have hfalse : (e.token != tok) = false := by
    simp only [beq_iff_eq] at htok
    simp [htok]
  exact length_filter_lt_of_mem (fun a : Entry α => a.token != tok) hmem' hfalse

private theorem liveCount_eraseTok_le {α : Type} (table : Table α) (tok owner now : Nat) :
    liveCount (eraseTok table tok) owner now ≤ liveCount table owner now := by
  unfold liveCount eraseTok
  rw [filter_comm]
  exact length_filter_le _ _

private theorem liveCount_purge_eq {α : Type} (table : Table α) (owner now : Nat) :
    liveCount (purge table now) owner now = liveCount table owner now := by
  unfold liveCount purge
  induction table with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : x.expires > now <;> by_cases h2 : x.owner == owner <;>
      simp [h1, h2] <;> exact ih

private theorem length_extendSource {α : Type} (table : Table α) (source deadline : Nat) :
    (extendSource table source deadline).length = table.length := by
  unfold extendSource
  simp

private theorem liveCount_extendSource {α : Type} (table : Table α)
    (source deadline owner now : Nat)
    (hmono : ∀ e ∈ table, e.expires > now) :
    liveCount (extendSource table source deadline) owner now = liveCount table owner now := by
  induction table with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.expires > now := hmono x List.mem_cons_self
    have ih' := ih (fun e he => hmono e (List.mem_cons_of_mem x he))
    unfold liveCount extendSource at ih' ⊢
    simp only [List.map_cons, List.filter_cons]
    by_cases htok : x.token == source <;> by_cases hown : x.owner == owner
    · have hmax : max x.expires deadline > now := Nat.lt_of_lt_of_le hx (Nat.le_max_left _ _)
      simp only [htok, hown, decide_eq_true_eq.mpr hx, decide_eq_true_eq.mpr hmax,
        Bool.and_self, ↓reduceIte, List.length_cons]
      exact congrArg (· + 1) ih'
    · simp only [htok, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
        (Bool.eq_false_iff.mpr hown)]
      exact ih'
    · simp only [htok, Bool.false_eq_true, ↓reduceIte, hown, decide_eq_true_eq.mpr hx,
        Bool.and_self, List.length_cons]
      exact congrArg (· + 1) ih'
    · simp only [htok, Bool.false_eq_true, ↓reduceIte, (Bool.eq_false_iff.mpr hown),
        Bool.false_and]
      exact ih'

theorem authorized_ok_props {α : Type} {table : Table α} {owner tok now : Nat} {e : Entry α}
    (hauth : authorized table owner tok now = .ok e) :
    lookup table tok = some e ∧ e.expires > now ∧ e.owner = owner := by
  unfold authorized at hauth
  cases hlook : lookup table tok with
  | none => simp [hlook] at hauth
  | some entry =>
    simp only [hlook] at hauth
    split at hauth
    · contradiction
    · split at hauth
      · contradiction
      · injection hauth with hEq
        cases hEq
        rename_i hnotle hnotne
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnotne
        exact ⟨rfl, Nat.gt_of_not_le hnotle, hnotne⟩

private theorem lookup_extendSource_of_mem {α : Type} (xs : Table α) (source deadline : Nat)
    {e : Entry α} (hmem : e ∈ xs) (htok : e.token == source) :
    ∃ s, lookup (extendSource xs source deadline) source = some s ∧ s.expires ≥ deadline := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    unfold lookup extendSource
    simp only [List.map_cons, List.find?_cons]
    by_cases hx : x.token == source
    · refine ⟨{ x with expires := max x.expires deadline }, ?_, Nat.le_max_right _ _⟩
      simp [hx]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | hxs
      · simp [htok] at hx
      · exact ih hxs

/-! ### Milestone 1 Theorems -/

/-- 1. Global memory bound: `issue` preserves `table.length ≤ maxTickets`. -/
theorem table_card_le_max_issue {α : Type} {table table' : Table α}
    {owner : Nat} {grant : α} {expires now fresh : Nat} {res : Except TicketProblem Nat}
    (hinv : table.length ≤ maxTickets)
    (hstep : issue table owner grant expires now fresh = (table', res)) :
    table'.length ≤ maxTickets := by
  unfold issue at hstep
  by_cases hroom :
      (decide ((purge table now).length < maxTickets) &&
        decide (liveCount (purge table now) owner now < maxOwnerTickets)) = true
  · simp only [hroom, ↓reduceIte] at hstep
    injection hstep with htab _
    subst htab
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hroom
    simp only [List.length_cons]
    omega
  · simp only [hroom, Bool.false_eq_true, ↓reduceIte] at hstep
    injection hstep with htab _
    subst htab
    exact hinv

/-- 1b. Global memory bound: `issueDerived` preserves `table.length ≤ maxTickets`. -/
theorem table_card_le_max_issueDerived {α β : Type} {table table' : Table α}
    {owner source deadline now fresh : Nat} {derive : α → Option (α × β)}
    {res : Except TicketProblem (Nat × β)}
    (hinv : table.length ≤ maxTickets)
    (hstep : issueDerived table owner source deadline now fresh derive = (table', res)) :
    table'.length ≤ maxTickets := by
  unfold issueDerived at hstep
  cases hauth : authorized table owner source now with
  | error e =>
    simp [hauth] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact hinv
  | ok e =>
    simp only [hauth] at hstep
    cases hder : derive e.grant with
    | none =>
      simp [hder] at hstep
      rcases hstep with ⟨rfl, _⟩
      exact hinv
    | some p =>
      simp only [hder] at hstep
      by_cases hroom :
          (decide ((purge table now).length < maxTickets) &&
            decide (liveCount (purge table now) owner now < maxOwnerTickets)) = true
      · simp only [hroom, ↓reduceIte] at hstep
        injection hstep with htab _
        subst htab
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hroom
        simp only [List.length_cons, length_extendSource]
        omega
      · simp only [hroom, Bool.false_eq_true, ↓reduceIte] at hstep
        injection hstep with htab _
        subst htab
        exact hinv

/-- 1c. Global memory bound: `redeem` preserves `table.length ≤ maxTickets`. -/
theorem table_card_le_max_redeem {α : Type} {table table' : Table α}
    {owner tok now : Nat} {res : Except TicketProblem α}
    (hinv : table.length ≤ maxTickets)
    (hstep : redeem table owner tok now = (table', res)) :
    table'.length ≤ maxTickets := by
  unfold redeem at hstep
  cases hauth : authorized table owner tok now with
  | error e =>
    simp [hauth] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact hinv
  | ok e =>
    simp only [hauth] at hstep
    injection hstep with htab _
    subst htab
    exact Nat.le_trans (length_filter_le _ _) hinv

/-- 1d. Global memory bound: `rotateWhen` preserves `table.length ≤ maxTickets`
    without calling `hasRoom`. -/
theorem table_card_le_max_rotateWhen {α : Type} {table table' : Table α}
    {owner tok : Nat} {replacement : Option α} {expires now fresh : Nat} {allow : α → Bool}
    {res : Except TicketProblem (Option Nat)}
    (hinv : table.length ≤ maxTickets)
    (hstep : rotateWhen table owner tok replacement expires now fresh allow = (table', res)) :
    table'.length ≤ maxTickets := by
  unfold rotateWhen at hstep
  cases hauth : authorized table owner tok now with
  | error e =>
    simp [hauth] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact hinv
  | ok e =>
    simp only [hauth] at hstep
    split at hstep
    · injection hstep with htab _
      subst htab
      exact hinv
    · obtain ⟨hlook, _, _⟩ := authorized_ok_props hauth
      have hlt : (eraseTok table tok).length < table.length := length_eraseTok_lt hlook
      cases replacement with
      | none =>
        injection hstep with htab _
        subst htab
        omega
      | some grant =>
        injection hstep with htab _
        subst htab
        simp only [List.length_cons]
        omega

/-- 2. Per-owner live cap: `issue` preserves `liveCount ≤ maxOwnerTickets`. -/
theorem owner_live_le_max_issue {α : Type} {table table' : Table α}
    {owner : Nat} {grant : α} {expires now fresh : Nat} {res : Except TicketProblem Nat}
    (hinv : ∀ o, liveCount table o now ≤ maxOwnerTickets)
    (hstep : issue table owner grant expires now fresh = (table', res)) :
    ∀ o, liveCount table' o now ≤ maxOwnerTickets := by
  unfold issue at hstep
  by_cases hroom :
      (decide ((purge table now).length < maxTickets) &&
        decide (liveCount (purge table now) owner now < maxOwnerTickets)) = true
  · simp only [hroom, ↓reduceIte] at hstep
    injection hstep with htab _
    subst htab
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hroom
    intro o
    unfold liveCount
    simp only [List.filter_cons]
    by_cases hcond : (owner == o && decide (expires > now)) = true
    · simp only [hcond, ↓reduceIte, List.length_cons]
      have ho : owner = o := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).1
      have hlt : liveCount (purge table now) owner now < maxOwnerTickets := hroom.2
      rw [ho] at hlt
      unfold liveCount at hlt
      omega
    · simp only [Bool.not_eq_true] at hcond
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hle := hinv o
      rw [← liveCount_purge_eq table o now] at hle
      exact hle
  · simp only [hroom, Bool.false_eq_true, ↓reduceIte] at hstep
    injection hstep with htab _
    subst htab
    exact hinv

/-- 2b. Per-owner live cap: `issueDerived` preserves `liveCount ≤ maxOwnerTickets`. -/
theorem owner_live_le_max_issueDerived {α β : Type} {table table' : Table α}
    {owner source deadline now fresh : Nat} {derive : α → Option (α × β)}
    {res : Except TicketProblem (Nat × β)}
    (hinv : ∀ o, liveCount table o now ≤ maxOwnerTickets)
    (hstep : issueDerived table owner source deadline now fresh derive = (table', res)) :
    ∀ o, liveCount table' o now ≤ maxOwnerTickets := by
  unfold issueDerived at hstep
  cases hauth : authorized table owner source now with
  | error e =>
    simp [hauth] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact hinv
  | ok e =>
    simp only [hauth] at hstep
    cases hder : derive e.grant with
    | none =>
      simp [hder] at hstep
      rcases hstep with ⟨rfl, _⟩
      exact hinv
    | some p =>
      simp only [hder] at hstep
      by_cases hroom :
          (decide ((purge table now).length < maxTickets) &&
            decide (liveCount (purge table now) owner now < maxOwnerTickets)) = true
      · simp only [hroom, ↓reduceIte] at hstep
        injection hstep with htab _
        subst htab
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hroom
        intro o
        have hpurged : ∀ x ∈ purge table now, x.expires > now := by
          intro x hx
          exact decide_eq_true_eq.mp (List.mem_filter.mp hx).2
        have hext : liveCount (extendSource (purge table now) source deadline) o now =
            liveCount (purge table now) o now :=
          liveCount_extendSource (purge table now) source deadline o now hpurged
        unfold liveCount
        simp only [List.filter_cons]
        by_cases hcond : (owner == o && decide (deadline > now)) = true
        · simp only [hcond, ↓reduceIte, List.length_cons]
          have ho : owner = o := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).1
          change liveCount (extendSource (purge table now) source deadline) o now + 1 ≤
            maxOwnerTickets
          rw [hext, ← ho]
          omega
        · simp only [Bool.not_eq_true] at hcond
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          change liveCount (extendSource (purge table now) source deadline) o now ≤
            maxOwnerTickets
          rw [hext, liveCount_purge_eq]
          exact hinv o
      · simp only [hroom, Bool.false_eq_true, ↓reduceIte] at hstep
        injection hstep with htab _
        subst htab
        exact hinv

/-- 2c. Per-owner live cap: `rotateWhen` preserves `liveCount ≤ maxOwnerTickets`
    without calling `hasRoom`. -/
theorem owner_live_le_max_rotateWhen {α : Type} {table table' : Table α}
    {owner tok : Nat} {replacement : Option α} {expires now fresh : Nat} {allow : α → Bool}
    {res : Except TicketProblem (Option Nat)}
    (hinv : ∀ o, liveCount table o now ≤ maxOwnerTickets)
    (hstep : rotateWhen table owner tok replacement expires now fresh allow = (table', res)) :
    ∀ o, liveCount table' o now ≤ maxOwnerTickets := by
  unfold rotateWhen at hstep
  cases hauth : authorized table owner tok now with
  | error e =>
    simp [hauth] at hstep
    rcases hstep with ⟨rfl, _⟩
    exact hinv
  | ok e =>
    simp only [hauth] at hstep
    split at hstep
    · injection hstep with htab _
      subst htab
      exact hinv
    · obtain ⟨hlook, hlive, hown⟩ := authorized_ok_props hauth
      have hlt : liveCount (eraseTok table tok) owner now < liveCount table owner now := by
        rw [← hown]
        exact liveCount_eraseTok_lt hlook hlive
      cases replacement with
      | none =>
        injection hstep with htab _
        subst htab
        intro o
        exact Nat.le_trans (liveCount_eraseTok_le table tok o now) (hinv o)
      | some grant =>
        injection hstep with htab _
        subst htab
        intro o
        unfold liveCount
        simp only [List.filter_cons]
        by_cases hcond : (owner == o && decide (expires > now)) = true
        · simp only [hcond, ↓reduceIte, List.length_cons]
          have ho : owner = o := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).1
          change liveCount (eraseTok table tok) o now + 1 ≤ maxOwnerTickets
          have hown_le := hinv owner
          rw [← ho]
          omega
        · simp only [Bool.not_eq_true] at hcond
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact Nat.le_trans (liveCount_eraseTok_le table tok o now) (hinv o)

/-- 3. Single-use retirement: `redeem` removes `tok`, so any follow-up `read` returns `Stale`. -/
theorem single_use_retire_redeem {α : Type} {table table' : Table α}
    {owner tok now nextOwner nextNow : Nat} {grant : α}
    (hstep : redeem table owner tok now = (table', .ok grant)) :
    lookup table' tok = none ∧
      (read table' nextOwner tok nextNow).2 = .error .Stale := by
  unfold redeem at hstep
  cases hauth : authorized table owner tok now with
  | error e => simp [hauth] at hstep
  | ok e =>
    simp only [hauth] at hstep
    injection hstep with htab _
    subst htab
    have hnone := lookup_eraseTok_self table tok
    refine ⟨hnone, ?_⟩
    simp [read, authorized, hnone]

/-- 3b. Single-use retirement: `rotateWhen` removes `tok` when `fresh ≠ tok`,
    so `tok` is `Stale`. -/
theorem single_use_retire_rotateWhen {α : Type} {table table' : Table α}
    {owner tok : Nat} {replacement : Option α} {expires now fresh nextOwner nextNow : Nat}
    {allow : α → Bool} {out : Option Nat}
    (hfresh : fresh ≠ tok)
    (hstep : rotateWhen table owner tok replacement expires now fresh allow = (table', .ok out)) :
    lookup table' tok = none ∧
      (read table' nextOwner tok nextNow).2 = .error .Stale := by
  unfold rotateWhen at hstep
  cases hauth : authorized table owner tok now with
  | error e => simp [hauth] at hstep
  | ok e =>
    simp only [hauth] at hstep
    split at hstep
    · simp at hstep
    · have hnone := lookup_eraseTok_self table tok
      cases replacement with
      | none =>
        injection hstep with htab _
        subst htab
        exact ⟨hnone, by simp [read, authorized, hnone]⟩
      | some grant =>
        injection hstep with htab _
        subst htab
        have hne : (fresh == tok) = false := beq_false_of_ne hfresh
        have hfind : lookup
            ({ token := fresh, owner := owner, grant := grant, expires := expires } ::
            eraseTok table tok) tok = none := by
          unfold lookup
          simp only [List.find?_cons, hne]
          exact hnone
        exact ⟨hfind, by simp [read, authorized, hfind]⟩

/-- 4. Owner non-interference: a foreign owner on a live token fails with `Owner`
    and leaves `table` unchanged. -/
theorem owner_non_interference {α β : Type} {table : Table α} {e : Entry α}
    {caller tok now : Nat} (hlook : lookup table tok = some e) (hlive : e.expires > now)
    (hne : caller ≠ e.owner) (replacement : Option α) (expires fresh : Nat)
    (allow : α → Bool) (deadline : Nat) (derive : α → Option (α × β)) :
    read table caller tok now = (table, .error .Owner) ∧
      redeem table caller tok now = (table, .error .Owner) ∧
      rotateWhen table caller tok replacement expires now fresh allow = (table, .error .Owner) ∧
      issueDerived table caller tok deadline now fresh derive = (table, .error .Owner) := by
  have hauth : authorized table caller tok now = .error .Owner := by
    unfold authorized
    rw [hlook]
    have hnotle : ¬(e.expires ≤ now) := Nat.not_le_of_gt hlive
    have howner : (e.owner != caller) = true := by
      simp [bne_iff_ne, Ne.symm hne]
    simp [hnotle, howner]
  simp [read, redeem, rotateWhen, issueDerived, hauth]

/-- 5. `issueDerived` keeps `source` alive through purge and guarantees
    `expires'(source) ≥ expires'(derived)`. -/
theorem issue_derived_source_survives_and_dominates {α β : Type} {table table' : Table α}
    {owner source deadline now fresh newTok : Nat} {derive : α → Option (α × β)} {resp : β}
    (hfresh : fresh ≠ source)
    (hstep : issueDerived table owner source deadline now fresh derive =
      (table', .ok (newTok, resp))) :
    ∃ srcEntry derEntry,
      lookup table' source = some srcEntry ∧
      lookup table' newTok = some derEntry ∧
      srcEntry.expires ≥ derEntry.expires := by
  unfold issueDerived at hstep
  cases hauth : authorized table owner source now with
  | error e => simp [hauth] at hstep
  | ok e =>
    simp only [hauth] at hstep
    cases hder : derive e.grant with
    | none => simp [hder] at hstep
    | some p =>
      simp only [hder] at hstep
      by_cases hroom :
          (decide ((purge table now).length < maxTickets) &&
            decide (liveCount (purge table now) owner now < maxOwnerTickets)) = true
      · simp only [hroom, ↓reduceIte] at hstep
        injection hstep with htab hres
        injection hres with hpair
        cases hpair
        subst htab
        obtain ⟨hlook, hlive, _⟩ := authorized_ok_props hauth
        obtain ⟨hmem, hsrcTok⟩ := mem_of_find?_eq_some hlook
        have hmem_purged : e ∈ purge table now := by
          unfold purge
          exact List.mem_filter.mpr ⟨hmem, decide_eq_true_eq.mpr hlive⟩
        obtain ⟨srcEntry, hfind_ext, hdom⟩ :=
          lookup_extendSource_of_mem (purge table now) source deadline hmem_purged hsrcTok
        have hne : (fresh == source) = false := beq_false_of_ne hfresh
        have hfind_src : lookup
            ({ token := fresh, owner := owner, grant := p.1, expires := deadline } ::
              extendSource (purge table now) source deadline) source = some srcEntry := by
          unfold lookup
          simp only [List.find?_cons, hne]
          exact hfind_ext
        have hfind_der : lookup
            ({ token := fresh, owner := owner, grant := p.1, expires := deadline } ::
              extendSource (purge table now) source deadline) fresh =
            some { token := fresh, owner := owner, grant := p.1, expires := deadline } := by
          unfold lookup
          simp only [List.find?_cons, beq_self_eq_true]
        exact ⟨srcEntry, _, hfind_src, hfind_der, hdom⟩
      · simp only [hroom, Bool.false_eq_true, ↓reduceIte] at hstep
        simp at hstep

end BotgeCoreLean.Tickets
