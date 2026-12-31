//! Live catalog synchronization and ticketed WebSocket watch state machine.

use serde::{Deserialize, Serialize};
use url::Url;

use crate::wire::{CatalogPage, EmoteChange, MAX_BATCH_EMOTES, WatchEvent};

/// Watch reconnect backoff delays in milliseconds (`1s, 2s, 4s, 8s, 16s, 30s`).
pub const WATCH_DELAYS_MS: [u64; 6] = [1_000, 2_000, 4_000, 8_000, 16_000, 30_000];
/// Maximum watch reconnect delay in seconds.
pub const MAX_WATCH_DELAY_SECS: u64 = 30;

/// Computes the bounded watch reconnect delay in seconds (`min(2^attempt, 30)`).
#[must_use]
pub const fn watch_delay_secs(attempt: u32) -> u64 {
  if attempt >= 5 {
    MAX_WATCH_DELAY_SECS
  } else {
    1_u64 << attempt
  }
}

/// Computes the bounded watch reconnect delay in milliseconds.
#[must_use]
pub const fn watch_delay_ms(attempt: u32) -> u64 {
  watch_delay_secs(attempt) * 1_000
}

/// Converts an `http(s)` Botge base URL into the `/app/v1/catalog/ws` WebSocket URL.
///
/// # Errors
///
/// Returns an error if the base URL is malformed or uses an unsupported scheme.
pub fn watch_ws_url(api_base_url: &str) -> Result<String, &'static str> {
  socket_ws_url(api_base_url, "/app/v1/catalog/ws")
}

/// Converts an `http(s)` Botge base URL into the `/app/v1/{suffix}` WebSocket URL.
///
/// # Errors
///
/// Returns an error if `api_base_url` is malformed or does not use `http://` or `https://`.
pub fn socket_ws_url(api_base_url: &str, suffix: &str) -> Result<String, &'static str> {
  let mut url = Url::parse(api_base_url).map_err(|_err| "Invalid Botge API base URL.")?;
  let scheme = match url.scheme() {
    "https" => "wss",
    "http" => "ws",
    _ => return Err("Unsupported URL scheme for WebSocket connection."),
  };
  url
    .set_scheme(scheme)
    .map_err(|()| "Could not set WebSocket scheme.")?;
  let trimmed = url.path().trim_end_matches('/');
  let clean_suffix = suffix.trim_start_matches('/');
  url.set_path(&format!("{trimmed}/{clean_suffix}"));
  url.set_query(None);
  url.set_fragment(None);
  Ok(url.into())
}

/// Current phase of the catalog watch WebSocket connection.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "phase", rename_all = "snake_case")]
pub enum WatchStatus {
  /// Watch loop has not been started yet.
  #[default]
  Idle,
  /// Fetching a one-use ticket or establishing the WebSocket connection.
  Connecting,
  /// Ticket accepted (`watching` received); listening for invalidations.
  Live,
  /// Temporarily disconnected; waiting `delay_ms` before retrying.
  Disconnected {
    /// Zero-based backoff attempt index that produced `delay_ms`.
    attempt: u32,
    /// Scheduled retry delay in milliseconds.
    delay_ms: u64,
  },
  /// Permanently stopped (explicit stop or non-member/auth rejection).
  Stopped,
}

/// Input event fed into [`WatchReducer`].
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum WatchEventInput {
  /// Start or restart watching.
  Start,
  /// `/app/v1/catalog/watch` issued a one-use ticket.
  TicketIssued {
    /// One-use ticket to send once the socket opens.
    ticket: String,
  },
  /// `/app/v1/catalog/watch` rejected the caller (non-member or `401`).
  TicketRejectedAuth,
  /// `/app/v1/catalog/watch` failed with a transient network or 5xx error.
  TicketTransientError,
  /// WebSocket transport opened cleanly.
  SocketOpen,
  /// Valid JSON frame decoded from `/app/v1/catalog/ws`.
  Frame(WatchEvent),
  /// Non-JSON or unexpected WebSocket frame received.
  MalformedFrame,
  /// WebSocket transport closed.
  SocketClosed,
  /// Backoff retry timer expired.
  RetryTimerFired,
  /// Stop watching (for example, guild switch or teardown).
  Stop,
}

/// Side effect emitted by [`WatchReducer`].
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "effect", rename_all = "snake_case")]
pub enum WatchEffect {
  /// Request a fresh one-use ticket via `POST /app/v1/catalog/watch`.
  FetchTicket,
  /// Open a WebSocket connection to `/app/v1/catalog/ws`.
  OpenSocket,
  /// Send the watch command carrying `ticket`.
  SendWatch {
    /// One-use watch ticket.
    ticket: String,
  },
  /// Close the active WebSocket connection.
  CloseSocket,
  /// Reload the guild catalog from `POST /app/v1/catalog`.
  RefreshCatalog,
  /// Schedule `RetryTimerFired` after `delay_ms`.
  ScheduleRetry {
    /// Delay in milliseconds (`1000..=30000`).
    delay_ms: u64,
  },
}

/// Output of a [`WatchReducer::step`] transition.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct WatchTransition {
  /// Updated watch status after applying the input.
  pub status: WatchStatus,
  /// Ordered side effects to perform.
  pub effects: Vec<WatchEffect>,
}

/// Pure watch WebSocket state machine matching `BotgeCoreLean.CatalogSync`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct WatchReducer {
  status: WatchStatus,
  reconnect_attempt: u32,
  connected_before: bool,
  pending_ticket: Option<String>,
}

impl WatchReducer {
  /// Creates an idle watch reducer.
  #[must_use]
  pub const fn new() -> Self {
    Self {
      status: WatchStatus::Idle,
      reconnect_attempt: 0,
      connected_before: false,
      pending_ticket: None,
    }
  }

  /// Returns the current [`WatchStatus`].
  #[must_use]
  pub const fn status(&self) -> WatchStatus {
    self.status
  }

  /// Returns the current reconnect attempt counter (reset to `0` on `watching`).
  #[must_use]
  pub const fn reconnect_attempt(&self) -> u32 {
    self.reconnect_attempt
  }

  /// Returns whether at least one `watching` confirmation has been seen in this guild session.
  #[must_use]
  pub const fn connected_before(&self) -> bool {
    self.connected_before
  }

  /// Advances the watch state machine for one input event.
  pub fn step(&mut self, input: WatchEventInput) -> WatchTransition {
    let mut effects = Vec::new();
    match input {
      WatchEventInput::Start => {
        if matches!(
          self.status,
          WatchStatus::Idle | WatchStatus::Disconnected { .. }
        ) {
          self.status = WatchStatus::Connecting;
          self.pending_ticket = None;
          effects.push(WatchEffect::FetchTicket);
        }
      }
      WatchEventInput::TicketIssued { ticket } => {
        if self.status == WatchStatus::Connecting {
          self.pending_ticket = Some(ticket);
          effects.push(WatchEffect::OpenSocket);
        }
      }
      WatchEventInput::TicketRejectedAuth => {
        self.pending_ticket = None;
        self.status = WatchStatus::Stopped;
      }
      WatchEventInput::TicketTransientError => {
        if self.status == WatchStatus::Connecting {
          self.enter_disconnected(&mut effects);
        }
      }
      WatchEventInput::SocketOpen => {
        if self.status == WatchStatus::Connecting
          && let Some(ticket) = self.pending_ticket.take()
        {
          effects.push(WatchEffect::SendWatch { ticket });
        }
      }
      WatchEventInput::Frame(WatchEvent::Watching) => {
        if matches!(self.status, WatchStatus::Connecting | WatchStatus::Live) {
          self.status = WatchStatus::Live;
          self.reconnect_attempt = 0;
          if self.connected_before {
            effects.push(WatchEffect::RefreshCatalog);
          }
          self.connected_before = true;
        }
      }
      WatchEventInput::Frame(WatchEvent::Changed) => {
        if self.status == WatchStatus::Live {
          effects.push(WatchEffect::RefreshCatalog);
        }
      }
      WatchEventInput::Frame(WatchEvent::Error { .. }) | WatchEventInput::MalformedFrame => {
        if matches!(self.status, WatchStatus::Connecting | WatchStatus::Live) {
          effects.push(WatchEffect::CloseSocket);
          self.enter_disconnected(&mut effects);
        }
      }
      WatchEventInput::SocketClosed => {
        if matches!(self.status, WatchStatus::Connecting | WatchStatus::Live) {
          self.enter_disconnected(&mut effects);
        }
      }
      WatchEventInput::RetryTimerFired => {
        if matches!(self.status, WatchStatus::Disconnected { .. }) {
          self.status = WatchStatus::Connecting;
          self.pending_ticket = None;
          effects.push(WatchEffect::FetchTicket);
        }
      }
      WatchEventInput::Stop => {
        let was_active = matches!(self.status, WatchStatus::Connecting | WatchStatus::Live);
        self.pending_ticket = None;
        self.status = WatchStatus::Stopped;
        if was_active {
          effects.push(WatchEffect::CloseSocket);
        }
      }
    }
    WatchTransition {
      status: self.status,
      effects,
    }
  }

  fn enter_disconnected(&mut self, effects: &mut Vec<WatchEffect>) {
    let attempt = self.reconnect_attempt;
    let delay_ms = watch_delay_ms(attempt);
    self.reconnect_attempt = self.reconnect_attempt.saturating_add(1);
    self.pending_ticket = None;
    self.status = WatchStatus::Disconnected { attempt, delay_ms };
    effects.push(WatchEffect::ScheduleRetry { delay_ms });
  }
}

/// Summary of applying a `/app/v1/emotes/batch` response to the selection set.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct BatchSummary {
  /// Number of items reported `ok: true`.
  pub succeeded: usize,
  /// Number of items reported `ok: false`.
  pub failed: usize,
  /// Remaining selected 7TV IDs (retaining only failed items).
  pub remaining_selected: Vec<String>,
}

/// Coordinated guild catalog, selection, dirty-settings guard, and watch state.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CatalogSyncState {
  guild_id: Option<String>,
  catalog_epoch: u64,
  loaded_epoch: Option<u64>,
  catalog: Option<CatalogPage>,
  needs_refresh: bool,
  selected_ids: Vec<String>,
  dirty_settings: bool,
  pending_nav: Option<String>,
  watch: WatchReducer,
}

impl CatalogSyncState {
  /// Creates an empty [`CatalogSyncState`].
  #[must_use]
  pub const fn new() -> Self {
    Self {
      guild_id: None,
      catalog_epoch: 0,
      loaded_epoch: None,
      catalog: None,
      needs_refresh: false,
      selected_ids: Vec::new(),
      dirty_settings: false,
      pending_nav: None,
      watch: WatchReducer::new(),
    }
  }

  /// Returns the currently selected guild ID.
  #[must_use]
  pub fn guild_id(&self) -> Option<&str> {
    self.guild_id.as_deref()
  }

  /// Returns the active catalog epoch used to fence stale responses.
  #[must_use]
  pub const fn catalog_epoch(&self) -> u64 {
    self.catalog_epoch
  }

  /// Returns the epoch of the latest applied catalog snapshot, if any.
  #[must_use]
  pub const fn loaded_epoch(&self) -> Option<u64> {
    self.loaded_epoch
  }

  /// Returns the currently loaded catalog page.
  #[must_use]
  pub const fn catalog(&self) -> Option<&CatalogPage> {
    self.catalog.as_ref()
  }

  /// Returns whether a catalog refresh is currently pending.
  #[must_use]
  pub const fn needs_refresh(&self) -> bool {
    self.needs_refresh
  }

  /// Returns the ordered slice of selected 7TV IDs (at most [`MAX_BATCH_EMOTES`]).
  #[must_use]
  pub fn selected_ids(&self) -> &[String] {
    &self.selected_ids
  }

  /// Returns whether settings have unsaved edits.
  #[must_use]
  pub const fn dirty_settings(&self) -> bool {
    self.dirty_settings
  }

  /// Returns the deferred guild ID blocked behind [`Self::dirty_settings`], if any.
  #[must_use]
  pub fn pending_nav(&self) -> Option<&str> {
    self.pending_nav.as_deref()
  }

  /// Returns a shared reference to the embedded [`WatchReducer`].
  #[must_use]
  pub const fn watch(&self) -> &WatchReducer {
    &self.watch
  }

  /// Feeds an event into the embedded [`WatchReducer`] and updates `needs_refresh`.
  pub fn step_watch(&mut self, input: WatchEventInput) -> WatchTransition {
    let transition = self.watch.step(input);
    if transition.effects.contains(&WatchEffect::RefreshCatalog) {
      self.needs_refresh = true;
    }
    transition
  }

  /// Requests switching to `guild_id`.
  ///
  /// When [`Self::dirty_settings`] is `true`, records `pending_nav` without switching guilds
  /// and returns `false`. Otherwise switches guilds immediately, clears selection, bumps
  /// `catalog_epoch`, resets watch state, and returns `true`.
  pub fn select_guild(&mut self, guild_id: impl Into<String>) -> bool {
    let target = guild_id.into();
    if self.dirty_settings {
      self.pending_nav = Some(target);
      return false;
    }
    self.switch_guild_immediate(target);
    true
  }

  /// Requests navigating to `target_guild` (deferring if `dirty_settings` is `true`).
  pub fn request_navigation(&mut self, target_guild: impl Into<String>) -> bool {
    self.select_guild(target_guild)
  }

  /// Marks settings as dirty.
  pub const fn edit_settings(&mut self) {
    self.dirty_settings = true;
  }

  /// Clears `dirty_settings` after saving or discarding edits.
  ///
  /// When `proceed_pending` is `true` and a pending navigation was deferred, switches to that
  /// guild and returns `Some(target_guild)`.
  pub fn save_or_discard_settings(&mut self, proceed_pending: bool) -> Option<String> {
    self.dirty_settings = false;
    let pending = self.pending_nav.take();
    if proceed_pending && let Some(target) = pending {
      self.switch_guild_immediate(target.clone());
      return Some(target);
    }
    None
  }

  /// Advances `catalog_epoch` before starting a fresh catalog fetch.
  pub const fn begin_catalog_load(&mut self) -> u64 {
    self.catalog_epoch = self.catalog_epoch.saturating_add(1);
    self.needs_refresh = true;
    self.catalog_epoch
  }

  /// Applies a fetched catalog page if `epoch` matches `self.catalog_epoch`.
  pub fn apply_catalog_page(&mut self, epoch: u64, page: CatalogPage) -> bool {
    if epoch != self.catalog_epoch {
      return false;
    }
    self.catalog = Some(page);
    self.loaded_epoch = Some(epoch);
    self.needs_refresh = false;
    true
  }

  /// Marks `epoch` as loaded without replacing an external catalog store (returns `false` if
  /// `epoch` is stale).
  pub const fn mark_catalog_loaded(&mut self, epoch: u64) -> bool {
    if epoch != self.catalog_epoch {
      return false;
    }
    self.loaded_epoch = Some(epoch);
    self.needs_refresh = false;
    true
  }

  /// Toggles `id` in `selected_ids`, enforcing the 12-item cap and uniqueness.
  ///
  /// Returns `true` if `selected_ids` changed.
  pub fn toggle_select(&mut self, id: &str) -> bool {
    if let Some(pos) = self.selected_ids.iter().position(|existing| existing == id) {
      self.selected_ids.remove(pos);
      return true;
    }
    if self.selected_ids.len() >= MAX_BATCH_EMOTES {
      return false;
    }
    self.selected_ids.push(id.to_owned());
    true
  }

  /// Removes succeeded IDs from `selected_ids`, retaining only failed items for retry.
  pub fn apply_batch_result(&mut self, results: &[EmoteChange]) -> BatchSummary {
    let succeeded = results.iter().filter(|item| item.ok).count();
    let failed = results.len().saturating_sub(succeeded);
    self.selected_ids.retain(|id| {
      !results
        .iter()
        .any(|result| result.emote_id == *id && result.ok)
    });
    BatchSummary {
      succeeded,
      failed,
      remaining_selected: self.selected_ids.clone(),
    }
  }

  fn switch_guild_immediate(&mut self, guild_id: String) {
    self.watch = WatchReducer::new();
    self.needs_refresh = true;
    self.catalog_epoch = self.catalog_epoch.saturating_add(1);
    self.loaded_epoch = None;
    self.catalog = None;
    self.guild_id = Some(guild_id);
    self.selected_ids.clear();
    self.pending_nav = None;
  }
}
