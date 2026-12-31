//! Multiplayer Guess protocol state machine, hint formatting, scoring, and blur curve.

use serde::{Deserialize, Serialize};

use crate::wire::{GameCommand, GameMessage, GamePhase, GameSnapshot, MAX_GUESS_BYTES};

/// Maximum number of automatic Guess WebSocket reconnect attempts.
pub const MAX_AUTO_RECONNECT_CAP: usize = 3;
/// Automatic reconnect delays in milliseconds (`1s, 2s, 4s`).
pub const RECONNECT_DELAYS_MS: [u64; 3] = [1_000, 2_000, 4_000];
/// Starting image blur radius at the beginning of a Guess round, in pixels.
pub const START_BLUR_PX: f64 = 28.0;
/// Ending image blur radius when a Guess round expires, in pixels.
pub const END_BLUR_PX: f64 = 3.0;

/// Cuts `typed` to `hint`'s Unicode scalar count while a round is open; otherwise returns
/// `typed` unchanged.
#[must_use]
pub fn limited_guess(phase: Option<GamePhase>, hint: Option<&str>, typed: &str) -> String {
  if phase != Some(GamePhase::Round) {
    return typed.to_owned();
  }
  let Some(hint_text) = hint else {
    return typed.to_owned();
  };
  let max_scalars = hint_text.chars().count();
  let mut out = String::new();
  for ch in typed.chars().take(max_scalars) {
    out.push(ch);
  }
  out
}

/// Formats `hint` with spaces between Unicode scalars so letter counts remain legible.
#[must_use]
pub fn format_hint_slots(hint: Option<&str>) -> String {
  let Some(text) = hint else {
    return String::new();
  };
  if text.trim().is_empty() {
    return String::new();
  }
  let mut out = String::new();
  for (idx, ch) in text.chars().enumerate() {
    if idx > 0 {
      out.push(' ');
    }
    out.push(ch);
  }
  out
}

/// Outcome of a finished Guess match (`GamePhase::Final`).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum MatchResult {
  /// No players joined or top score is `0`.
  NobodyScored,
  /// Two or more players share the highest positive score.
  Tie,
  /// A single player finished strictly ahead of everyone else with a positive score.
  Won {
    /// Winning player's Discord account ID.
    player_id: String,
  },
}

impl GameSnapshot {
  /// Returns `true` when a match is actively in progress (outside `Lobby` and `Final`).
  #[must_use]
  pub const fn is_playing(&self) -> bool {
    !matches!(self.phase, GamePhase::Lobby | GamePhase::Final)
  }

  /// Evaluates the final match outcome once `phase == GamePhase::Final`.
  #[must_use]
  pub fn match_result(&self) -> Option<MatchResult> {
    if self.phase != GamePhase::Final {
      return None;
    }
    let Some(first) = self.players.first() else {
      return Some(MatchResult::NobodyScored);
    };
    if first.score == 0 {
      return Some(MatchResult::NobodyScored);
    }
    if let Some(second) = self.players.get(1)
      && second.score == first.score
    {
      return Some(MatchResult::Tie);
    }
    Some(MatchResult::Won {
      player_id: first.id.clone(),
    })
  }

  /// Returns the 1-based rank of `player_id` (shared on ties), or `None` if not seated.
  #[must_use]
  pub fn rank_of(&self, player_id: &str) -> Option<usize> {
    let score = self
      .players
      .iter()
      .find(|player| player.id == player_id)?
      .score;
    let ahead = self
      .players
      .iter()
      .filter(|player| player.score > score)
      .count();
    Some(ahead.saturating_add(1))
  }

  /// Computes the round image blur radius (`28px` -> `3px` linear ramp) for `remaining_secs` out
  /// of `round_secs`.
  #[must_use]
  pub fn blur_radius(remaining_secs: f64, round_secs: f64) -> f64 {
    let left = if !round_secs.is_finite() || !remaining_secs.is_finite() || round_secs <= 0.0 {
      0.0
    } else {
      (remaining_secs / round_secs).clamp(0.0, 1.0)
    };
    (START_BLUR_PX - END_BLUR_PX).mul_add(left, END_BLUR_PX)
  }

  /// Cuts `typed` to the active round's hint length in Unicode scalars.
  #[must_use]
  pub fn limited_guess(&self, typed: &str) -> String {
    limited_guess(Some(self.phase), self.hint.as_deref(), typed)
  }
}

/// Computes the automatic reconnect delay in milliseconds for `step` given `max_auto_reconnect`.
#[must_use]
pub fn reconnect_delay_ms(step: usize, max_auto_reconnect: usize) -> Option<u64> {
  let cap = max_auto_reconnect.min(RECONNECT_DELAYS_MS.len());
  if step < cap {
    RECONNECT_DELAYS_MS.get(step).copied()
  } else {
    None
  }
}

/// Side effect emitted by [`GuessState`].
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "effect", rename_all = "snake_case")]
pub enum GuessEffect {
  /// Acquire a join ticket and open `/app/v1/game/ws` for `room`.
  Connect {
    /// Target room code or instance ID.
    room: String,
  },
  /// Send a command over the active Guess WebSocket.
  SendCommand(GameCommand),
  /// Close the active Guess WebSocket.
  CloseSocket,
  /// Schedule an automatic reconnect attempt after `delay_ms`.
  ScheduleReconnect {
    /// Delay in milliseconds (`1000`, `2000`, or `4000`).
    delay_ms: u64,
  },
}

/// Generation-fenced multiplayer Guess client state machine matching `BotgeCoreLean.GuessProtocol`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GuessState {
  generation: u64,
  connected: bool,
  room: Option<String>,
  snapshot: Option<GameSnapshot>,
  user_id: Option<String>,
  draft: String,
  was_wrong: bool,
  notice: Option<String>,
  reconnect_attempt: usize,
  max_auto_reconnect: usize,
}

impl Default for GuessState {
  fn default() -> Self {
    Self::new(MAX_AUTO_RECONNECT_CAP)
  }
}

impl GuessState {
  /// Creates an idle Guess state machine allowing up to `max_auto_reconnect` (capped at 3)
  /// automatic reconnects on unexpected mid-session socket drops.
  #[must_use]
  pub fn new(max_auto_reconnect: usize) -> Self {
    Self {
      generation: 0,
      connected: false,
      room: None,
      snapshot: None,
      user_id: None,
      draft: String::new(),
      was_wrong: false,
      notice: None,
      reconnect_attempt: 0,
      max_auto_reconnect: max_auto_reconnect.min(MAX_AUTO_RECONNECT_CAP),
    }
  }

  /// Returns the current connection generation used to fence stale socket events.
  #[must_use]
  pub const fn generation(&self) -> u64 {
    self.generation
  }

  /// Returns `true` when the Guess WebSocket is currently open and joined.
  #[must_use]
  pub const fn connected(&self) -> bool {
    self.connected
  }

  /// Returns the active or connecting room identifier, if any.
  #[must_use]
  pub fn room(&self) -> Option<&str> {
    self.room.as_deref()
  }

  /// Returns the latest room snapshot, if received.
  #[must_use]
  pub const fn snapshot(&self) -> Option<&GameSnapshot> {
    self.snapshot.as_ref()
  }

  /// Returns the signed-in user's Discord account ID for the active room, if known.
  #[must_use]
  pub fn user_id(&self) -> Option<&str> {
    self.user_id.as_deref()
  }

  /// Returns the current draft guess text.
  #[must_use]
  pub fn draft(&self) -> &str {
    &self.draft
  }

  /// Returns `true` if the last guess in the active round was rejected.
  #[must_use]
  pub const fn was_wrong(&self) -> bool {
    self.was_wrong
  }

  /// Returns the latest terminal error or disconnect notice, if any.
  #[must_use]
  pub fn notice(&self) -> Option<&str> {
    self.notice.as_deref()
  }

  /// Returns the current automatic reconnect attempt count.
  #[must_use]
  pub const fn reconnect_attempt(&self) -> usize {
    self.reconnect_attempt
  }

  /// Returns the configured maximum number of automatic reconnects.
  #[must_use]
  pub const fn max_auto_reconnect(&self) -> usize {
    self.max_auto_reconnect
  }

  /// Returns `true` when a match is currently running.
  #[must_use]
  pub fn is_playing(&self) -> bool {
    self.snapshot.as_ref().is_some_and(GameSnapshot::is_playing)
  }

  /// Returns `true` when leaving now would abandon an active connected match.
  #[must_use]
  pub fn needs_leave_confirmation(&self) -> bool {
    self.connected && self.is_playing()
  }

  /// Starts joining `room`, bumping `generation` and clearing prior match state.
  pub fn begin_join(&mut self, room: impl Into<String>) -> Vec<GuessEffect> {
    let target = room.into();
    self.generation = self.generation.saturating_add(1);
    self.connected = false;
    self.room = Some(target.clone());
    self.snapshot = None;
    self.user_id = None;
    self.draft.clear();
    self.was_wrong = false;
    self.notice = None;
    self.reconnect_attempt = 0;
    vec![GuessEffect::Connect { room: target }]
  }

  /// Handles an initial join failure before the socket ever joined (never auto-retries).
  pub fn join_failed(&mut self, msg: impl Into<String>) -> Option<u64> {
    self.generation = self.generation.saturating_add(1);
    self.connected = false;
    self.room = None;
    self.snapshot = None;
    self.user_id = None;
    self.draft.clear();
    self.was_wrong = false;
    self.notice = Some(msg.into());
    self.reconnect_attempt = 0;
    None
  }

  /// Marks the room connection as open and joined.
  pub fn joined(&mut self, room: impl Into<String>, user_id: Option<String>) {
    self.connected = true;
    self.room = Some(room.into());
    self.user_id = user_id;
    self.notice = None;
    self.reconnect_attempt = 0;
  }

  /// Applies an incoming WebSocket message if `generation` matches `self.generation`.
  pub fn on_message(&mut self, generation: u64, msg: GameMessage) -> Vec<GuessEffect> {
    if generation != self.generation {
      return Vec::new();
    }
    match msg {
      GameMessage::State { state } => {
        self.draft = limited_guess(Some(state.phase), state.hint.as_deref(), &self.draft);
        self.snapshot = Some(*state);
        self.was_wrong = false;
        self.notice = None;
        self.reconnect_attempt = 0;
        Vec::new()
      }
      GameMessage::Wrong => {
        if self
          .snapshot
          .as_ref()
          .is_some_and(|s| s.phase == GamePhase::Round)
        {
          self.was_wrong = true;
        }
        Vec::new()
      }
      GameMessage::Error { message } => {
        self.generation = self.generation.saturating_add(1);
        self.connected = false;
        self.room = None;
        self.snapshot = None;
        self.user_id = None;
        self.draft.clear();
        self.was_wrong = false;
        self.notice = Some(message);
        self.reconnect_attempt = 0;
        vec![GuessEffect::CloseSocket]
      }
    }
  }

  /// Updates the draft guess, truncating to the active round's hint length in Unicode scalars.
  pub fn set_draft(&mut self, text: &str) {
    let phase = self.snapshot.as_ref().map(|s| s.phase);
    let hint = self.snapshot.as_ref().and_then(|s| s.hint.as_deref());
    self.draft = limited_guess(phase, hint, text);
  }

  /// Validates and consumes the current draft for submission, returning `Some(text)` when ready.
  pub fn prepare_submit(&mut self) -> Option<String> {
    let in_round = self
      .snapshot
      .as_ref()
      .is_some_and(|s| s.phase == GamePhase::Round);
    if !self.connected || !in_round || self.draft.is_empty() || self.draft.len() > MAX_GUESS_BYTES {
      return None;
    }
    self.was_wrong = false;
    Some(std::mem::take(&mut self.draft))
  }

  /// Handles an unexpected socket disconnect for `generation`.
  ///
  /// Returns `Some(delay_ms)` when an automatic reconnect should be scheduled, or `None` when
  /// retries are exhausted (or disabled) and manual reconnect notice is shown.
  pub fn on_disconnect(&mut self, generation: u64, reason: impl Into<String>) -> Option<u64> {
    if generation != self.generation || (!self.connected && self.room.is_none()) {
      return None;
    }
    if let Some(delay_ms) = reconnect_delay_ms(self.reconnect_attempt, self.max_auto_reconnect) {
      self.connected = false;
      self.reconnect_attempt = self.reconnect_attempt.saturating_add(1);
      Some(delay_ms)
    } else {
      self.generation = self.generation.saturating_add(1);
      self.connected = false;
      self.room = None;
      self.notice = Some(reason.into());
      self.reconnect_attempt = 0;
      None
    }
  }

  /// Returns `true` when an automatic reconnect timer firing should trigger a rejoin.
  #[must_use]
  pub const fn retry_timer(&self) -> bool {
    self.room.is_some() && !self.connected && self.reconnect_attempt > 0
  }

  /// Leaves the room, clearing state and bumping `generation` to fence any late socket events.
  pub fn leave(&mut self) -> Vec<GuessEffect> {
    let had_socket = self.connected || self.room.is_some();
    self.generation = self.generation.saturating_add(1);
    self.connected = false;
    self.room = None;
    self.snapshot = None;
    self.user_id = None;
    self.draft.clear();
    self.was_wrong = false;
    self.notice = None;
    self.reconnect_attempt = 0;
    if had_socket {
      vec![GuessEffect::CloseSocket]
    } else {
      Vec::new()
    }
  }
}
