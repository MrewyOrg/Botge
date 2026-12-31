/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/

/-!
# Multiplayer Guess Protocol Specification and Invariants

Models the client-side multiplayer Guess state machine and proves:
1. `guess_limited_len_le_hint`: round guess truncation caps length to `hintLen` in `.round` and
   leaves it unchanged otherwise.
2. `guess_stale_generation_noop`: `recvState`, `recvWrong`, and `recvError` with mismatched
   generation leave the client state unchanged.
3. `guess_state_clears_wrong`: `recvState` with matching generation clears `wasWrong` and installs
   the new game state.
4. `guess_wrong_only_in_round`: `recvWrong` sets `wasWrong = true` iff the current state is in
   `.round`; otherwise the state is unchanged.
5. `guess_error_closes_session`: `recvError` with matching generation clears `room` and `state`,
   sets `connected = false`, increments `generation`, and preserves `notice = some msg`.
6. `guess_leave_resets_and_fences`: `leave` clears `room`, `state`, `draftLen`, `wasWrong`, and
   `notice`, and strictly increases `generation`.
7. `guess_match_result_sound`: in `.final` with score-descending `players`, `matchResult` is
   sound and complete for `.nobodyScored`, `.tie`, and `.won p`.
8. `guess_reconnect_backoff_bounded`: `reconnectDelay` yields `[1, 2, 4]` for
   `step < maxAutoReconnect` (with `maxAutoReconnect ≤ 3`) and `none` for
   `step ≥ maxAutoReconnect`, and `joinFailed` never schedules auto-reconnect.
-/

namespace BotgeCoreLean.GuessProtocol

def maxGuessBytes : Nat := 200
def maxAutoReconnectCap : Nat := 3
def reconnectDelays : List Nat := [1, 2, 4]

inductive Phase where
  | lobby
  | loading
  | ready
  | round
  | reveal
  | final
  deriving DecidableEq, Repr

inductive MatchResult where
  | nobodyScored
  | tie
  | won (id : Nat)
  deriving DecidableEq, Repr

structure GameState where
  phase : Phase
  round : Nat
  rounds : Nat
  roundMs : Nat
  image : Option Nat
  remainingMs : Option Nat
  hintLen : Option Nat
  answer : Option Nat
  winner : Option Nat
  points : Option Nat
  players : List (Nat × Nat)
  guesses : List (Nat × Nat)
  notice : Option Nat
  deriving DecidableEq, Repr

structure ClientGuessState where
  generation : Nat
  connected : Bool
  room : Option Nat
  state : Option GameState
  draftLen : Nat
  wasWrong : Bool
  notice : Option Nat
  reconnectStep : Nat
  maxAutoReconnect : Nat
  deriving DecidableEq, Repr

def ClientGuessState.empty (maxAutoReconnect : Nat := 3) : ClientGuessState :=
  { generation := 0
    connected := false
    room := none
    state := none
    draftLen := 0
    wasWrong := false
    notice := none
    reconnectStep := 0
    maxAutoReconnect := maxAutoReconnect }

def limitedGuessLen (state : Option GameState) (typedLen : Nat) : Nat :=
  match state with
  | some s =>
    if s.phase == .round then
      match s.hintLen with
      | some h => min typedLen h
      | none => typedLen
    else typedLen
  | none => typedLen

def isPlaying (state : Option GameState) : Bool :=
  match state with
  | some s => s.phase != .lobby && s.phase != .final
  | none => false

def needsLeaveConfirmation (c : ClientGuessState) : Bool :=
  c.connected && isPlaying c.state

def matchResultPlayers : List (Nat × Nat) → MatchResult
  | [] => .nobodyScored
  | (p, sc) :: rest =>
    if sc == 0 then .nobodyScored
    else match rest with
      | (_, sc2) :: _ => if sc2 == sc then .tie else .won p
      | [] => .won p

def matchResult (s : GameState) : Option MatchResult :=
  if s.phase == .final then some (matchResultPlayers s.players) else none

def rankOf (players : List (Nat × Nat)) (playerId : Nat) : Option Nat :=
  match players.find? (fun p => p.1 == playerId) with
  | none => none
  | some (_, score) => some ((players.filter (fun p => decide (p.2 > score))).length + 1)

def reconnectDelay (step maxAutoReconnect : Nat) : Option Nat :=
  let cap := min maxAutoReconnect reconnectDelays.length
  if step < cap then reconnectDelays[step]? else none

def joinStart (c : ClientGuessState) (room : Nat) : ClientGuessState :=
  { c with
    generation := c.generation + 1
    connected := false
    room := some room
    state := none
    draftLen := 0
    wasWrong := false
    notice := none
    reconnectStep := 0 }

def joinFailed (c : ClientGuessState) (msg : Nat) : ClientGuessState × Option Nat :=
  ({ c with
     generation := c.generation + 1
     connected := false
     room := none
     state := none
     draftLen := 0
     wasWrong := false
     notice := some msg
     reconnectStep := 0 }, none)

def joinAccept (c : ClientGuessState) (room : Nat) : ClientGuessState :=
  { c with
    connected := true
    room := some room
    notice := none
    reconnectStep := 0 }

def recvState (c : ClientGuessState) (msgGen : Nat) (s : GameState) : ClientGuessState :=
  if msgGen != c.generation then c
  else
    { c with
      state := some s
      draftLen := limitedGuessLen (some s) c.draftLen
      wasWrong := false
      notice := none
      reconnectStep := 0 }

def recvWrong (c : ClientGuessState) (msgGen : Nat) : ClientGuessState :=
  if msgGen != c.generation then c
  else
    match c.state with
    | some s => if s.phase == .round then { c with wasWrong := true } else c
    | none => c

def recvError (c : ClientGuessState) (msgGen msg : Nat) : ClientGuessState :=
  if msgGen != c.generation then c
  else
    { c with
      generation := c.generation + 1
      connected := false
      room := none
      state := none
      draftLen := 0
      wasWrong := false
      notice := some msg
      reconnectStep := 0 }

def editDraft (c : ClientGuessState) (typedLen : Nat) : ClientGuessState :=
  { c with draftLen := limitedGuessLen c.state typedLen }

def submitGuess (c : ClientGuessState) : ClientGuessState × Option Nat :=
  match c.state with
  | some s =>
    if c.connected && s.phase == .round && c.draftLen > 0 && c.draftLen ≤ maxGuessBytes then
      ({ c with draftLen := 0, wasWrong := false }, some c.draftLen)
    else
      (c, none)
  | none => (c, none)

def leave (c : ClientGuessState) : ClientGuessState :=
  { c with
    generation := c.generation + 1
    connected := false
    room := none
    state := none
    draftLen := 0
    wasWrong := false
    notice := none
    reconnectStep := 0 }

def disconnect (c : ClientGuessState) (reason : Nat) : ClientGuessState × Option Nat :=
  if !c.connected && c.room.isNone then
    (c, none)
  else
    match reconnectDelay c.reconnectStep c.maxAutoReconnect with
    | some delay =>
      ({ c with connected := false, reconnectStep := c.reconnectStep + 1 }, some delay)
    | none =>
      ({ c with
         generation := c.generation + 1
         connected := false
         room := none
         notice := some reason
         reconnectStep := 0 }, none)

def retryTimer (c : ClientGuessState) : ClientGuessState × Bool :=
  if c.room.isSome && !c.connected && c.reconnectStep > 0 then
    (c, true)
  else
    (c, false)

/-- Score-descending invariant for `players`. -/
def ScoreDesc : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | (_, s1) :: (p2, s2) :: rest => s2 ≤ s1 ∧ ScoreDesc ((p2, s2) :: rest)

private theorem scoreDesc_tail_le {p1 s1 : Nat} {rest : List (Nat × Nat)}
    (hdesc : ScoreDesc ((p1, s1) :: rest)) : ∀ q ∈ rest, q.2 ≤ s1 := by
  induction rest generalizing p1 s1 with
  | nil =>
    intro _ hmem
    cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p2, s2⟩
    intro q hmem
    simp only [ScoreDesc] at hdesc
    obtain ⟨hle, htail⟩ := hdesc
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact hle
    · exact Nat.le_trans (ih htail q htl) hle

/-! ### Milestone Theorems -/

/-- 1. `limitedGuessLen` caps length by `h` in `.round` with `hintLen = some h` and leaves
    `typedLen` unchanged otherwise. -/
theorem guess_limited_len_le_hint (state : Option GameState) (typedLen : Nat) :
    (∀ s h, state = some s → s.phase = .round → s.hintLen = some h →
      limitedGuessLen state typedLen ≤ h) ∧
    ((∀ s, state = some s → s.phase ≠ .round ∨ s.hintLen = none) →
      limitedGuessLen state typedLen = typedLen) := by
  refine ⟨?_, ?_⟩
  · intro s h hst hphase hhint
    subst hst
    simp [limitedGuessLen, hphase, hhint, Nat.min_le_right]
  · intro hcond
    cases state with
    | none => rfl
    | some s =>
      rcases hcond s rfl with hphase | hnone
      · have hb : (s.phase == .round) = false := beq_false_of_ne hphase
        simp [limitedGuessLen, hb]
      · simp [limitedGuessLen, hnone]

/-- 2. Messages with `msgGen ≠ c.generation` leave `c` unchanged. -/
theorem guess_stale_generation_noop (c : ClientGuessState) (msgGen : Nat)
    (s : GameState) (msg : Nat) (hne : msgGen ≠ c.generation) :
    recvState c msgGen s = c ∧
      recvWrong c msgGen = c ∧
      recvError c msgGen msg = c := by
  have hb : (msgGen != c.generation) = true := by simp [bne_iff_ne, hne]
  simp [recvState, recvWrong, recvError, hb]

/-- 3. `recvState` with matching generation clears `wasWrong` and installs `state = some s`. -/
theorem guess_state_clears_wrong (c : ClientGuessState) (s : GameState) :
    (recvState c c.generation s).wasWrong = false ∧
      (recvState c c.generation s).state = some s := by
  simp [recvState]

/-- 4. `recvWrong` sets `wasWrong = true` iff `state` is in `.round` (when `wasWrong` starts
    `false`); outside `.round` it leaves the client unchanged. -/
theorem guess_wrong_only_in_round (c : ClientGuessState) :
    (c.wasWrong = false →
      ((recvWrong c c.generation).wasWrong = true ↔
        ∃ s, c.state = some s ∧ s.phase = .round)) ∧
    ((∀ s, c.state = some s → s.phase ≠ .round) → recvWrong c c.generation = c) := by
  refine ⟨?_, ?_⟩
  · intro hfalse
    constructor
    · intro htrue
      unfold recvWrong at htrue
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at htrue
      cases hst : c.state with
      | none =>
        rw [hst] at htrue
        simp [hfalse] at htrue
      | some s =>
        rw [hst] at htrue
        by_cases hp : s.phase = .round
        · exact ⟨s, rfl, hp⟩
        · have hb : (s.phase == .round) = false := beq_false_of_ne hp
          simp [hb, hfalse] at htrue
    · intro ⟨s, hst, hp⟩
      unfold recvWrong
      simp [hst, hp]
  · intro hnot
    unfold recvWrong
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases hst : c.state with
    | none => rfl
    | some s =>
      have hb : (s.phase == .round) = false := beq_false_of_ne (hnot s hst)
      simp [hb]

/-- 5. `recvError` with matching generation closes the session, bumps `generation`, and preserves
    `notice = some msg`. -/
theorem guess_error_closes_session (c : ClientGuessState) (msg : Nat) :
    let c' := recvError c c.generation msg
    c'.room = none ∧
      c'.state = none ∧
      c'.connected = false ∧
      c'.generation = c.generation + 1 ∧
      c'.notice = some msg := by
  simp [recvError]

/-- 6. `leave` resets room/state/draft/wrong/notice and strictly increases `generation`. -/
theorem guess_leave_resets_and_fences (c : ClientGuessState) :
    let c' := leave c
    c'.room = none ∧
      c'.state = none ∧
      c'.draftLen = 0 ∧
      c'.wasWrong = false ∧
      c'.notice = none ∧
      c.generation < c'.generation := by
  simp [leave]

/-- 7. In `.final` with score-descending `players`, `matchResult` is sound and complete for
    `.nobodyScored`, `.tie`, and `.won p`. -/
theorem guess_match_result_sound (s : GameState) (hfinal : s.phase = .final)
    (hdesc : ScoreDesc s.players) :
    (matchResult s = some .nobodyScored ↔ s.players = [] ∨ (∀ q ∈ s.players, q.2 = 0)) ∧
    (matchResult s = some .tie ↔
      ∃ p1 p2 sc rest, s.players = (p1, sc) :: (p2, sc) :: rest ∧ sc > 0) ∧
    (∀ p, matchResult s = some (.won p) ↔
      ∃ sc rest, s.players = (p, sc) :: rest ∧ sc > 0 ∧ (∀ q ∈ rest, q.2 < sc)) := by
  unfold matchResult
  simp only [hfinal, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
  refine ⟨?_, ?_, ?_⟩
  · cases hpl : s.players with
    | nil => simp [matchResultPlayers]
    | cons hd tl =>
      rcases hd with ⟨p1, s1⟩
      rw [hpl] at hdesc
      by_cases hs1 : s1 = 0
      · subst hs1
        have hzero : ∀ q ∈ ((p1, 0) :: tl), q.2 = 0 := by
          intro q hmem
          rcases List.mem_cons.mp hmem with rfl | htl
          · rfl
          · have hle := scoreDesc_tail_le hdesc q htl
            omega
        simp only [matchResultPlayers, beq_self_eq_true, ↓reduceIte, true_iff]
        exact Or.inr hzero
      · have hne : (s1 == 0) = false := beq_false_of_ne hs1
        have hres : matchResultPlayers ((p1, s1) :: tl) ≠ .nobodyScored := by
          unfold matchResultPlayers
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          cases tl with
          | nil => simp
          | cons hd2 tl2 =>
            rcases hd2 with ⟨p2, s2⟩
            by_cases heq : s2 = s1 <;> simp [heq]
        have hnonzero : ¬∀ q ∈ ((p1, s1) :: tl), q.2 = 0 := by
          intro hall
          exact hs1 (hall (p1, s1) List.mem_cons_self)
        simp only [hres, false_iff, not_or]
        exact ⟨by simp, hnonzero⟩
  · cases hpl : s.players with
    | nil => simp [matchResultPlayers]
    | cons hd tl =>
      rcases hd with ⟨p1, s1⟩
      cases tl with
      | nil =>
        simp only [matchResultPlayers]
        by_cases hs1 : s1 = 0 <;> simp [hs1]
      | cons hd2 tl2 =>
        rcases hd2 with ⟨p2, s2⟩
        simp only [matchResultPlayers]
        by_cases hs1 : s1 = 0
        · subst hs1
          simp
        · have hne : (s1 == 0) = false := beq_false_of_ne hs1
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          by_cases heq : s2 = s1
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, true_iff]
            exact ⟨p1, p2, s2, tl2, rfl, Nat.pos_of_ne_zero hs1⟩
          · have hne2 : (s2 == s1) = false := beq_false_of_ne heq
            simp only [hne2, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
            intro ⟨_, _, sc, _, hcons, _⟩
            injection hcons with h1 htl
            injection h1 with _ hsc1
            injection htl with h2 _
            injection h2 with _ hsc2
            exact heq (hsc2.trans hsc1.symm)
  · intro p
    cases hpl : s.players with
    | nil => simp [matchResultPlayers]
    | cons hd tl =>
      rcases hd with ⟨p1, s1⟩
      rw [hpl] at hdesc
      cases tl with
      | nil =>
        simp only [matchResultPlayers]
        by_cases hs1 : s1 = 0
        · subst hs1
          simp only [beq_self_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
          intro ⟨sc, rest, hcons, hpos, _⟩
          injection hcons with h1 _
          injection h1 with _ hsc
          omega
        · have hne : (s1 == 0) = false := beq_false_of_ne hs1
          simp only [hne, Bool.false_eq_true, ↓reduceIte, MatchResult.won.injEq]
          constructor
          · intro hp
            subst hp
            exact ⟨s1, [], rfl, Nat.pos_of_ne_zero hs1, fun _ hmem => nomatch hmem⟩
          · intro ⟨sc, rest, hcons, _, _⟩
            cases hcons
            rfl
      | cons hd2 tl2 =>
        rcases hd2 with ⟨p2, s2⟩
        simp only [matchResultPlayers]
        by_cases hs1 : s1 = 0
        · subst hs1
          simp only [beq_self_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
          intro ⟨sc, rest, hcons, hpos, _⟩
          injection hcons with h1 _
          injection h1 with _ hsc
          omega
        · have hne : (s1 == 0) = false := beq_false_of_ne hs1
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          by_cases heq : s2 = s1
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
            intro ⟨sc, rest, hcons, _, hlt⟩
            injection hcons with h1 htl
            injection h1 with _ hsc
            subst htl
            subst hsc
            have hlt2 := hlt (p2, s2) List.mem_cons_self
            omega
          · have hne2 : (s2 == s1) = false := beq_false_of_ne heq
            simp only [hne2, Bool.false_eq_true, ↓reduceIte, MatchResult.won.injEq]
            constructor
            · intro hp
              subst hp
              refine ⟨s1, (p2, s2) :: tl2, rfl, Nat.pos_of_ne_zero hs1, ?_⟩
              intro q hmem
              have hle := scoreDesc_tail_le hdesc q hmem
              rcases List.mem_cons.mp hmem with rfl | htl2
              · omega
              · simp only [ScoreDesc] at hdesc
                have hle2 := scoreDesc_tail_le hdesc.2 q htl2
                omega
            · intro ⟨sc, rest, hcons, _, _⟩
              cases hcons
              rfl

/-- 8. `reconnectDelay` returns values in `[1, 2, 4]` for `step < maxAutoReconnect ≤ 3`,
    returns `none` at `step ≥ maxAutoReconnect`, and `joinFailed` schedules no auto-reconnect. -/
theorem guess_reconnect_backoff_bounded (c : ClientGuessState) (step maxAuto msg : Nat)
    (hmax : maxAuto ≤ maxAutoReconnectCap) :
    (step < maxAuto → ∃ d, reconnectDelay step maxAuto = some d ∧ d ∈ reconnectDelays) ∧
    (step ≥ maxAuto → reconnectDelay step maxAuto = none) ∧
    (joinFailed c msg).2 = none := by
  refine ⟨?_, ?_, rfl⟩
  · intro hlt
    unfold maxAutoReconnectCap at hmax
    have hcap : min maxAuto reconnectDelays.length = maxAuto := by
      simp [reconnectDelays]
      omega
    have hstep3 : step < 3 := by omega
    unfold reconnectDelay
    rw [hcap]
    simp only [hlt, ↓reduceIte]
    match step with
    | 0 => exact ⟨1, rfl, by simp [reconnectDelays]⟩
    | 1 => exact ⟨2, rfl, by simp [reconnectDelays]⟩
    | 2 => exact ⟨4, rfl, by simp [reconnectDelays]⟩
  · intro hge
    unfold maxAutoReconnectCap at hmax
    have hcap : min maxAuto reconnectDelays.length = maxAuto := by
      simp [reconnectDelays]
      omega
    have hnot : ¬(step < maxAuto) := Nat.not_lt_of_le hge
    unfold reconnectDelay
    rw [hcap]
    simp [hnot]

end BotgeCoreLean.GuessProtocol
