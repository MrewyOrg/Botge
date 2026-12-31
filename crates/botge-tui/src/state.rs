//! Pure Elm-style application state and action reducer for `botge-tui`.

use botge_client_core::catalog_sync::CatalogSyncState;
use crossterm::event::{KeyCode, KeyEvent, KeyModifiers};

use crate::{
  config::GraphicsPreference,
  graphics::GraphicsProtocol,
  watch::WatchUpdate,
  wire::{
    CatalogEmote, CatalogHistoryResponse, CatalogPage, CatalogPreview, DiscoveryMode,
    DiscoveryPage, EmoteAction, EmoteChange, EmoteFilter, EmoteSettingsResponse,
    GuildEmotesPayload, GuildRole, MAX_BATCH_EMOTES, SharedGuild, VoiceChannel, VoiceSettings,
    VoiceSettingsResponse, normalize_border_hex,
  },
};

/// Top-level workspace view.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Section {
  /// Server and 7TV emote catalog browser.
  #[default]
  Catalog,
  /// Personal border color and administrator server settings.
  Settings,
  /// Administrator catalog revision history and restore diff view.
  History,
}

/// Active tab inside [`Section::Catalog`].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum CatalogTab {
  /// All server catalog emotes (feeds + individual additions).
  #[default]
  Server,
  /// Only individually added server emotes.
  AddedOnly,
  /// Public 7TV weekly trending emotes.
  Trending,
  /// Public 7TV all-time top emotes.
  Top,
}

impl CatalogTab {
  /// Short label displayed in the tab strip.
  #[must_use]
  pub const fn label(self) -> &'static str {
    match self {
      Self::Server => "1:Server",
      Self::AddedOnly => "2:Added",
      Self::Trending => "3:7TV Trending",
      Self::Top => "4:7TV Top",
    }
  }

  /// Returns the 7TV discovery mode when this tab queries public 7TV rankings.
  #[must_use]
  pub const fn discovery_mode(self) -> Option<DiscoveryMode> {
    match self {
      Self::Trending => Some(DiscoveryMode::Trending),
      Self::Top => Some(DiscoveryMode::Top),
      Self::Server | Self::AddedOnly => None,
    }
  }
}

/// Deferred navigation paused behind the unsaved-changes confirmation modal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PendingNav {
  /// Exit `botge-tui`.
  Quit,
  /// Move to another top-level section.
  Section(Section),
  /// Switch to another shared guild.
  Guild(String),
}

/// Overlay modal currently intercepting keyboard input.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub enum Modal {
  /// No modal is open.
  #[default]
  None,
  /// Server picker listing shared guilds.
  GuildSwitcher,
  /// Keyboard shortcut reference overlay.
  Help,
  /// Graphics mode, animation, cache clear, and sign-out dialog.
  Preferences,
  /// Confirmation before discarding unsaved settings edits.
  DirtyGuard(PendingNav),
  /// Confirmation before committing a catalog revision restore.
  ConfirmRestore {
    /// Target revision number.
    revision: u64,
    /// Current revision expected by the server.
    expected_revision: u64,
  },
  /// Per-item results returned by `/app/v1/emotes/batch`.
  BatchResult {
    /// Action that was applied.
    action: EmoteAction,
    /// Server outcomes in request order.
    results: Vec<EmoteChange>,
  },
}

/// Text field currently receiving typed characters.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum InputTarget {
  /// Normal shortcut mode.
  #[default]
  None,
  /// Catalog search query input.
  Search,
  /// Comma-separated tag filter input.
  Tags,
  /// Personal border hex color input.
  BorderHex,
  /// Voice channel status emoji input.
  StatusEmoji,
  /// Guild 7TV emote set ID input.
  SevenTvSet,
  /// Pasted OAuth redirect URL on the auth screen.
  PasteCallback,
}

/// Current authentication state.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub enum AuthStatus {
  /// Waiting for user sign-in.
  #[default]
  SignedOut,
  /// Loopback sign-in is active; holds the authorize URL for headless pasting.
  SigningIn(String),
  /// Authenticated and ready to call `/app/v1`.
  SignedIn,
  /// Token expired and could not be silently renewed.
  Expired(String),
}

/// Live catalog watch socket status indicator.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub enum WatchStatus {
  /// Watch loop has not started.
  #[default]
  Idle,
  /// Fetching ticket or connecting WebSocket.
  Connecting,
  /// Ticket accepted; receiving live invalidations.
  Live,
  /// Temporarily disconnected; reconnecting with backoff.
  Disconnected(String),
  /// Watch stopped permanently (for example non-member `403 Forbidden`).
  Stopped(String),
}

/// Editable copy of personal border and guild settings.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SettingsState {
  /// User's border hex color draft (`RRGGBB` or empty).
  pub border_hex: String,
  /// Saved border hex color from the server.
  pub saved_border_hex: String,
  /// Draft voice settings.
  pub voice: VoiceSettings,
  /// Saved voice settings.
  pub saved_voice: VoiceSettings,
  /// Available Discord voice channels.
  pub channels: Vec<VoiceChannel>,
  /// Draft guild emote policy.
  pub emotes: GuildEmotesPayload,
  /// Saved guild emote policy.
  pub saved_emotes: GuildEmotesPayload,
  /// Available guild roles.
  pub roles: Vec<GuildRole>,
  /// Cursor index in the settings list.
  pub cursor: usize,
  /// Whether any draft value differs from the last loaded/saved values.
  pub dirty: bool,
}

impl SettingsState {
  /// Recomputes `dirty` from draft vs saved fields.
  pub fn recompute_dirty(&mut self) {
    self.dirty = self.border_hex != self.saved_border_hex
      || self.voice != self.saved_voice
      || self.emotes != self.saved_emotes;
  }

  /// Reverts all drafts back to the last saved server state.
  pub fn discard(&mut self) {
    self.border_hex.clone_from(&self.saved_border_hex);
    self.voice.clone_from(&self.saved_voice);
    self.emotes.clone_from(&self.saved_emotes);
    self.dirty = false;
  }
}

/// Side-effect commands returned by [`AppState`] transitions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Effect {
  /// Exit the event loop and restore the terminal.
  Quit,
  /// Begin Discord `OAuth2` PKCE login.
  StartLogin {
    /// Print URL instead of launching a system browser.
    headless: bool,
  },
  /// Complete headless login from a pasted redirect URL.
  SubmitCallback(String),
  /// Revoke and clear stored OAuth tokens.
  Logout,
  /// Load guild catalog and restart the watch socket for `guild_id`.
  SelectGuild(String),
  /// Reload the active guild catalog from `/app/v1/catalog`.
  RefreshCatalog,
  /// Fetch one page of public 7TV Trending or Top discovery emotes.
  FetchDiscovery {
    /// Ranking mode.
    mode: DiscoveryMode,
    /// One-based page index.
    page: u32,
    /// Active search and filter parameters.
    filter: EmoteFilter,
  },
  /// Add one 7TV emote to the active guild.
  AddEmote(String),
  /// Remove one individually added guild emote.
  RemoveEmote(String),
  /// Apply a batch add/remove to up to 12 selected emotes.
  BatchEmotes {
    /// Mutation direction.
    action: EmoteAction,
    /// Selected 7TV IDs.
    ids: Vec<String>,
  },
  /// Fetch border, voice (if admin), and emote settings (if admin).
  LoadSettings,
  /// Save or clear the user's personal border color.
  SaveBorder(String),
  /// Save guild voice settings (admin only).
  SaveVoice(VoiceSettings),
  /// Save guild emote policy (admin only).
  SaveEmoteSettings(GuildEmotesPayload),
  /// Fetch guild catalog revision history (admin only).
  LoadHistory,
  /// Fetch restore preview for a revision.
  PreviewRestore(u64),
  /// Commit a catalog revision restore.
  ConfirmRestore {
    /// Revision to restore.
    revision: u64,
    /// Expected current revision.
    expected_revision: u64,
  },
  /// Clear cached snapshots and emote media files.
  ClearCache,
  /// Persist updated graphics and animation preferences.
  SavePrefs {
    /// Selected graphics preference.
    graphics: GraphicsPreference,
    /// Whether animations advance.
    animations: bool,
  },
  /// Request media bytes/frames for the selected emote preview.
  FetchPreview {
    /// Catalog image path (`/7tv-cdn/...`).
    path: String,
    /// Stable cache/animation key.
    key: String,
    /// Whether the emote is animated.
    animated: bool,
  },
}

/// Complete client state for the interactive TUI.
#[derive(Clone, Debug)]
pub struct AppState {
  /// Authentication status.
  pub auth: AuthStatus,
  /// Active top-level section.
  pub section: Section,
  /// Active catalog tab.
  pub catalog_tab: CatalogTab,
  /// Active overlay modal.
  pub modal: Modal,
  /// Focused text input field.
  pub input_target: InputTarget,
  /// Scratch buffer while editing a text input.
  pub input_buffer: String,
  /// Shared Discord servers returned by `/app/v1/guilds`.
  pub guilds: Vec<SharedGuild>,
  /// Currently selected guild ID.
  pub active_guild_id: Option<String>,
  /// Highlighted index in the guild switcher modal.
  pub guild_cursor: usize,
  /// Server catalog emotes for the active guild.
  pub server_emotes: Vec<CatalogEmote>,
  /// Whether the caller may add or remove guild emotes.
  pub can_manage_emotes: bool,
  /// Public 7TV discovery entries for the current tab/page.
  pub discovery_emotes: Vec<CatalogEmote>,
  /// Current one-based 7TV discovery page.
  pub discovery_page: u32,
  /// Total pages reported by 7TV for the current query.
  pub discovery_page_count: u32,
  /// Search and filter settings.
  pub filter: EmoteFilter,
  /// Highlighted row in the active catalog list.
  pub catalog_cursor: usize,
  /// Coordinated catalog epoch, selection cap (12), and batch state.
  pub sync: CatalogSyncState,
  /// Settings drafts and live choices.
  pub settings: SettingsState,
  /// Loaded catalog revision history (admin only).
  pub history: Option<CatalogHistoryResponse>,
  /// Highlighted index in the revision list.
  pub history_cursor: usize,
  /// Latest loaded restore preview diff.
  pub restore_preview: Option<CatalogPreview>,
  /// Live catalog watch indicator.
  pub watch_status: WatchStatus,
  /// Active graphics preference.
  pub graphics_pref: GraphicsPreference,
  /// Resolved graphics protocol used for rendering.
  pub graphics_protocol: GraphicsProtocol,
  /// Whether animations play beyond frame 0.
  pub animations: bool,
  /// Reported total cache size in bytes.
  pub cache_bytes: u64,
  /// Status bar / toast message.
  pub status_message: String,
  /// Whether the status message indicates an error.
  pub status_is_error: bool,
  /// Token storage backend label shown in preferences.
  pub token_backend: String,
}

impl AppState {
  /// Constructs initial state before any async requests finish.
  #[must_use]
  pub fn new(
    graphics_pref: GraphicsPreference,
    graphics_protocol: GraphicsProtocol,
    animations: bool,
    token_backend: String,
  ) -> Self {
    Self {
      auth: AuthStatus::SignedOut,
      section: Section::Catalog,
      catalog_tab: CatalogTab::Server,
      modal: Modal::None,
      input_target: InputTarget::None,
      input_buffer: String::new(),
      guilds: Vec::new(),
      active_guild_id: None,
      guild_cursor: 0,
      server_emotes: Vec::new(),
      can_manage_emotes: false,
      discovery_emotes: Vec::new(),
      discovery_page: 1,
      discovery_page_count: 1,
      filter: EmoteFilter::default(),
      catalog_cursor: 0,
      sync: CatalogSyncState::new(),
      settings: SettingsState::default(),
      history: None,
      history_cursor: 0,
      restore_preview: None,
      watch_status: WatchStatus::Idle,
      graphics_pref,
      graphics_protocol,
      animations,
      cache_bytes: 0,
      status_message: "Press Enter to sign in with Discord.".to_owned(),
      status_is_error: false,
      token_backend,
    }
  }

  /// Returns the currently active guild metadata, if any.
  #[must_use]
  pub fn active_guild(&self) -> Option<&SharedGuild> {
    let id = self.active_guild_id.as_deref()?;
    self.guilds.iter().find(|guild| guild.id == id)
  }

  /// Returns the ordered slice of selected 7TV IDs for batch actions.
  #[must_use]
  pub fn selected_ids(&self) -> &[String] {
    self.sync.selected_ids()
  }

  /// Returns `true` when `id` is currently selected for a batch operation.
  #[must_use]
  pub fn is_selected(&self, id: &str) -> bool {
    self.sync.selected_ids().iter().any(|item| item == id)
  }

  /// Returns the current catalog epoch used to fence stale async responses.
  #[must_use]
  pub const fn catalog_epoch(&self) -> u64 {
    self.sync.catalog_epoch()
  }

  /// Advances the catalog epoch before spawning an async catalog load.
  pub const fn begin_catalog_load(&mut self) -> u64 {
    self.sync.begin_catalog_load()
  }

  /// Clears authenticated guild, catalog, and selection state on sign-out.
  pub fn clear_session(&mut self) {
    self.auth = AuthStatus::SignedOut;
    self.guilds.clear();
    self.active_guild_id = None;
    self.server_emotes.clear();
    self.sync = CatalogSyncState::new();
  }

  /// Returns `true` when the active guild grants administrator rights.
  #[must_use]
  pub fn is_admin(&self) -> bool {
    self.active_guild().is_some_and(|guild| guild.administrator)
  }

  /// Returns the filtered emote list visible on the active catalog tab.
  #[must_use]
  pub fn visible_emotes(&self) -> Vec<&CatalogEmote> {
    match self.catalog_tab {
      CatalogTab::Server => self
        .server_emotes
        .iter()
        .filter(|emote| self.filter.matches(emote))
        .collect(),
      CatalogTab::AddedOnly => self
        .server_emotes
        .iter()
        .filter(|emote| emote.added && self.filter.matches(emote))
        .collect(),
      CatalogTab::Trending | CatalogTab::Top => self.discovery_emotes.iter().collect(),
    }
  }

  /// Returns the emote currently highlighted by `catalog_cursor`.
  #[must_use]
  pub fn selected_emote(&self) -> Option<&CatalogEmote> {
    let items = self.visible_emotes();
    items.get(self.catalog_cursor).copied()
  }

  /// Records a non-error status toast.
  pub fn set_status(&mut self, msg: impl Into<String>) {
    self.status_message = msg.into();
    self.status_is_error = false;
  }

  /// Records an error status toast.
  pub fn set_error(&mut self, msg: impl Into<String>) {
    self.status_message = msg.into();
    self.status_is_error = true;
  }

  /// Applies guild list response and selects a preferred or first guild.
  pub fn apply_guilds(&mut self, guilds: Vec<SharedGuild>, preferred: Option<&str>) -> Vec<Effect> {
    self.guilds = guilds;
    if self.guilds.is_empty() {
      self.active_guild_id = None;
      self.set_status("No shared Discord servers found.");
      return Vec::new();
    }
    let chosen = preferred
      .and_then(|id| self.guilds.iter().find(|guild| guild.id == id))
      .or_else(|| self.guilds.first())
      .map(|guild| guild.id.clone());
    if let Some(id) = chosen {
      self.active_guild_id = Some(id.clone());
      let _ = self.sync.select_guild(id.clone());
      self.auth = AuthStatus::SignedIn;
      return vec![Effect::SelectGuild(id)];
    }
    Vec::new()
  }

  /// Applies a freshly loaded server catalog page when `epoch` matches the active epoch.
  pub fn apply_catalog_page(&mut self, epoch: u64, page: CatalogPage) -> Vec<Effect> {
    if !self.sync.apply_catalog_page(epoch, page.clone()) {
      return Vec::new();
    }
    self.can_manage_emotes = page.can_manage_emotes;
    self.server_emotes = page.emotes;
    self.clamp_catalog_cursor();
    self.set_status(page.message);
    self.preview_effect()
  }

  /// Applies a freshly loaded server catalog page immediately and triggers preview loading.
  pub fn apply_catalog(&mut self, page: CatalogPage) -> Vec<Effect> {
    let epoch = self.sync.begin_catalog_load();
    self.apply_catalog_page(epoch, page)
  }

  /// Applies `/app/v1/emotes/batch` outcomes, retaining failed IDs for retry.
  pub fn apply_batch_result(
    &mut self,
    action: EmoteAction,
    results: Vec<EmoteChange>,
  ) -> Vec<Effect> {
    let summary = self.sync.apply_batch_result(&results);
    self.modal = Modal::BatchResult { action, results };
    if summary.failed > 0 {
      self.set_error(format!(
        "{} succeeded, {} failed (failed items remain selected).",
        summary.succeeded, summary.failed
      ));
    } else {
      self.set_status(format!(
        "Batch completed ({} succeeded).",
        summary.succeeded
      ));
    }
    vec![Effect::RefreshCatalog]
  }

  /// Applies a 7TV discovery page response and triggers preview loading.
  pub fn apply_discovery(&mut self, page: DiscoveryPage) -> Vec<Effect> {
    self.discovery_page_count = page.page_count.max(1);
    self.discovery_emotes = page.emotes.into_iter().map(CatalogEmote::from).collect();
    self.clamp_catalog_cursor();
    self.set_status(format!(
      "Loaded page {}/{} ({} emotes).",
      self.discovery_page,
      self.discovery_page_count,
      self.discovery_emotes.len()
    ));
    self.preview_effect()
  }

  /// Applies loaded border color from `/app/v1/settings/border/read`.
  pub fn apply_border(&mut self, color: String) {
    self.settings.saved_border_hex.clone_from(&color);
    self.settings.border_hex = color;
    self.settings.recompute_dirty();
  }

  /// Applies loaded voice settings and channel list.
  pub fn apply_voice_settings(&mut self, response: VoiceSettingsResponse) {
    self.settings.saved_voice = response.voice.clone();
    self.settings.voice = response.voice;
    self.settings.channels = response.channels;
    self.settings.recompute_dirty();
  }

  /// Applies loaded emote policy settings and live role choices.
  pub fn apply_emote_settings(&mut self, response: EmoteSettingsResponse) {
    let payload = GuildEmotesPayload {
      seven_tv_set: response.seven_tv_set,
      allow_everyone: response.allow_everyone,
      allowed_roles: response.allowed_roles,
    };
    self.settings.saved_emotes = payload.clone();
    self.settings.emotes = payload;
    self.settings.roles = response.roles;
    self.settings.recompute_dirty();
  }

  /// Applies a catalog watch update from the background WebSocket loop.
  pub fn apply_watch(&mut self, update: WatchUpdate) -> Vec<Effect> {
    match update {
      WatchUpdate::Connecting => {
        self.watch_status = WatchStatus::Connecting;
        Vec::new()
      }
      WatchUpdate::Live => {
        self.watch_status = WatchStatus::Live;
        Vec::new()
      }
      WatchUpdate::Changed => {
        self.set_status("Catalog updated — reloading…");
        vec![Effect::RefreshCatalog]
      }
      WatchUpdate::Disconnected(reason) => {
        self.watch_status = WatchStatus::Disconnected(reason);
        Vec::new()
      }
      WatchUpdate::Stopped(reason) => {
        self.watch_status = WatchStatus::Stopped(reason.clone());
        self.set_error(reason);
        Vec::new()
      }
      WatchUpdate::OAuthExpired => {
        self.auth = AuthStatus::Expired("Session expired. Sign in again.".to_owned());
        self.set_error("Session expired. Press Enter to sign in again.");
        Vec::new()
      }
    }
  }

  /// Handles a single keyboard event and returns follow-up effects.
  pub fn handle_key(&mut self, key: KeyEvent) -> Vec<Effect> {
    if key.modifiers.contains(KeyModifiers::CONTROL) && key.code == KeyCode::Char('c') {
      return self.request_nav(PendingNav::Quit);
    }
    if self.input_target != InputTarget::None {
      return self.handle_text_input(key);
    }
    if self.modal != Modal::None {
      return self.handle_modal_key(key);
    }
    if !matches!(self.auth, AuthStatus::SignedIn) {
      return self.handle_auth_key(key);
    }
    self.handle_workspace_key(key)
  }

  /// Handles keyboard input on the sign-in screen.
  fn handle_auth_key(&mut self, key: KeyEvent) -> Vec<Effect> {
    match key.code {
      KeyCode::Char('q') => vec![Effect::Quit],
      KeyCode::Enter => vec![Effect::StartLogin { headless: false }],
      KeyCode::Char('h') => vec![Effect::StartLogin { headless: true }],
      KeyCode::Char('p') => {
        self.input_target = InputTarget::PasteCallback;
        self.input_buffer.clear();
        Vec::new()
      }
      _ => Vec::new(),
    }
  }

  /// Handles keyboard input while editing a text field.
  fn handle_text_input(&mut self, key: KeyEvent) -> Vec<Effect> {
    match key.code {
      KeyCode::Esc => {
        self.input_target = InputTarget::None;
        self.input_buffer.clear();
        Vec::new()
      }
      KeyCode::Backspace => {
        self.input_buffer.pop();
        Vec::new()
      }
      KeyCode::Char(ch) if !ch.is_control() => {
        self.input_buffer.push(ch);
        Vec::new()
      }
      KeyCode::Enter => self.commit_text_input(),
      _ => Vec::new(),
    }
  }

  /// Commits the active text input buffer to the owning field and triggers follow-up effects.
  fn commit_text_input(&mut self) -> Vec<Effect> {
    let target = self.input_target;
    let value = std::mem::take(&mut self.input_buffer);
    self.input_target = InputTarget::None;
    match target {
      InputTarget::Search => {
        self.filter.query = value;
        self.catalog_cursor = 0;
        self.discovery_page = 1;
        self.refresh_active_tab()
      }
      InputTarget::Tags => {
        self.filter.tags_input = value;
        self.catalog_cursor = 0;
        self.discovery_page = 1;
        self.refresh_active_tab()
      }
      InputTarget::BorderHex => match normalize_border_hex(&value) {
        Ok(hex) => {
          self.settings.border_hex = hex;
          self.settings.recompute_dirty();
          Vec::new()
        }
        Err(msg) => {
          self.set_error(msg);
          Vec::new()
        }
      },
      InputTarget::StatusEmoji => {
        let trimmed = value.trim();
        self.settings.voice.status_emoji = (!trimmed.is_empty()).then(|| trimmed.to_owned());
        self.settings.recompute_dirty();
        Vec::new()
      }
      InputTarget::SevenTvSet => {
        let trimmed = value.trim();
        self.settings.emotes.seven_tv_set = (!trimmed.is_empty()).then(|| trimmed.to_owned());
        self.settings.recompute_dirty();
        Vec::new()
      }
      InputTarget::PasteCallback => vec![Effect::SubmitCallback(value)],
      InputTarget::None => Vec::new(),
    }
  }

  /// Handles keyboard input while an overlay modal is open.
  fn handle_modal_key(&mut self, key: KeyEvent) -> Vec<Effect> {
    let modal = self.modal.clone();
    match modal {
      Modal::Help | Modal::BatchResult { .. } => {
        if matches!(
          key.code,
          KeyCode::Esc | KeyCode::Enter | KeyCode::Char('?' | 'q')
        ) {
          self.modal = Modal::None;
        }
        Vec::new()
      }
      Modal::GuildSwitcher => self.handle_guild_switcher_key(key),
      Modal::Preferences => self.handle_prefs_key(key),
      Modal::DirtyGuard(pending) => self.handle_dirty_guard_key(key, pending),
      Modal::ConfirmRestore {
        revision,
        expected_revision,
      } => match key.code {
        KeyCode::Char('y' | 'Y') | KeyCode::Enter => {
          self.modal = Modal::None;
          vec![Effect::ConfirmRestore {
            revision,
            expected_revision,
          }]
        }
        KeyCode::Esc | KeyCode::Char('n' | 'N' | 'q') => {
          self.modal = Modal::None;
          Vec::new()
        }
        _ => Vec::new(),
      },
      Modal::None => Vec::new(),
    }
  }

  /// Handles keys inside the server picker modal.
  fn handle_guild_switcher_key(&mut self, key: KeyEvent) -> Vec<Effect> {
    match key.code {
      KeyCode::Esc | KeyCode::Char('q') => {
        self.modal = Modal::None;
        Vec::new()
      }
      KeyCode::Up | KeyCode::Char('k') => {
        self.guild_cursor = self.guild_cursor.saturating_sub(1);
        Vec::new()
      }
      KeyCode::Down | KeyCode::Char('j') => {
        if !self.guilds.is_empty() {
          self.guild_cursor = (self.guild_cursor + 1).min(self.guilds.len() - 1);
        }
        Vec::new()
      }
      KeyCode::Enter => {
        self.modal = Modal::None;
        let selected = self
          .guilds
          .get(self.guild_cursor)
          .map(|guild| guild.id.clone());
        selected.map_or_else(Vec::new, |id| self.request_nav(PendingNav::Guild(id)))
      }
      _ => Vec::new(),
    }
  }

  /// Handles keys inside the app preferences modal.
  fn handle_prefs_key(&mut self, key: KeyEvent) -> Vec<Effect> {
    match key.code {
      KeyCode::Esc | KeyCode::Char('q') => {
        self.modal = Modal::None;
        Vec::new()
      }
      KeyCode::Char('g') => {
        self.graphics_pref = match self.graphics_pref {
          GraphicsPreference::Auto => GraphicsPreference::Kitty,
          GraphicsPreference::Kitty => GraphicsPreference::Sixel,
          GraphicsPreference::Sixel => GraphicsPreference::Halfblocks,
          GraphicsPreference::Halfblocks => GraphicsPreference::None,
          GraphicsPreference::None => GraphicsPreference::Auto,
        };
        vec![Effect::SavePrefs {
          graphics: self.graphics_pref,
          animations: self.animations,
        }]
      }
      KeyCode::Char('a') => {
        self.animations = !self.animations;
        vec![Effect::SavePrefs {
          graphics: self.graphics_pref,
          animations: self.animations,
        }]
      }
      KeyCode::Char('c') => vec![Effect::ClearCache],
      KeyCode::Char('o') => {
        self.modal = Modal::None;
        vec![Effect::Logout]
      }
      _ => Vec::new(),
    }
  }

  /// Handles keys inside the unsaved-changes confirmation modal.
  fn handle_dirty_guard_key(&mut self, key: KeyEvent, pending: PendingNav) -> Vec<Effect> {
    match key.code {
      KeyCode::Char('d' | 'D') => {
        self.settings.discard();
        self.modal = Modal::None;
        self.apply_nav(pending)
      }
      KeyCode::Char('s' | 'S') => {
        self.modal = Modal::None;
        let mut effects = self.save_settings_effects();
        effects.extend(self.apply_nav(pending));
        effects
      }
      KeyCode::Esc | KeyCode::Char('c' | 'C') => {
        self.modal = Modal::None;
        Vec::new()
      }
      _ => Vec::new(),
    }
  }

  /// Dispatches normal-mode keys across shared shortcuts and the active section.
  fn handle_workspace_key(&mut self, key: KeyEvent) -> Vec<Effect> {
    match key.code {
      KeyCode::Char('q') => return self.request_nav(PendingNav::Quit),
      KeyCode::Char('?') => {
        self.modal = Modal::Help;
        return Vec::new();
      }
      KeyCode::Char('g') => {
        self.modal = Modal::GuildSwitcher;
        return Vec::new();
      }
      KeyCode::Char('p') if self.section != Section::History => {
        self.modal = Modal::Preferences;
        return Vec::new();
      }
      KeyCode::Char('s') if self.section != Section::Settings => {
        return self.request_nav(PendingNav::Section(Section::Settings));
      }
      KeyCode::Char('h') => {
        if self.is_admin() {
          return self.request_nav(PendingNav::Section(Section::History));
        }
        self.set_error("Administrator permission is required to view catalog history.");
        return Vec::new();
      }
      KeyCode::Esc if self.section != Section::Catalog => {
        return self.request_nav(PendingNav::Section(Section::Catalog));
      }
      _ => {}
    }
    match self.section {
      Section::Catalog => self.handle_catalog_key(key),
      Section::Settings => self.handle_settings_key(key),
      Section::History => self.handle_history_key(key),
    }
  }

  /// Handles keys inside [`Section::Catalog`].
  fn handle_catalog_key(&mut self, key: KeyEvent) -> Vec<Effect> {
    match key.code {
      KeyCode::Char('1') => self.switch_tab(CatalogTab::Server),
      KeyCode::Char('2') => self.switch_tab(CatalogTab::AddedOnly),
      KeyCode::Char('3') => self.switch_tab(CatalogTab::Trending),
      KeyCode::Char('4') => self.switch_tab(CatalogTab::Top),
      KeyCode::Up | KeyCode::Char('k') => self.move_catalog_cursor(-1),
      KeyCode::Down | KeyCode::Char('j') => self.move_catalog_cursor(1),
      KeyCode::Char('/') => {
        self.input_target = InputTarget::Search;
        self.input_buffer.clone_from(&self.filter.query);
        Vec::new()
      }
      KeyCode::Char('t') => {
        self.input_target = InputTarget::Tags;
        self.input_buffer.clone_from(&self.filter.tags_input);
        Vec::new()
      }
      KeyCode::Char('m') => {
        self.filter.motion = self.filter.motion.next();
        self.catalog_cursor = 0;
        self.discovery_page = 1;
        self.refresh_active_tab()
      }
      KeyCode::Char('o') => {
        self.filter.overlay = self.filter.overlay.next();
        self.catalog_cursor = 0;
        self.discovery_page = 1;
        self.refresh_active_tab()
      }
      KeyCode::Char('[') => self.step_discovery_page(-1),
      KeyCode::Char(']') => self.step_discovery_page(1),
      KeyCode::Char('r') => self.refresh_active_tab(),
      KeyCode::Char(' ') => self.toggle_selected_emote(),
      KeyCode::Char('a') => self.mutate_single(EmoteAction::Add),
      KeyCode::Char('d') => self.mutate_single(EmoteAction::Remove),
      KeyCode::Char('A') => self.mutate_batch(EmoteAction::Add),
      KeyCode::Char('D') => self.mutate_batch(EmoteAction::Remove),
      _ => Vec::new(),
    }
  }

  /// Handles keys inside [`Section::Settings`].
  fn handle_settings_key(&mut self, key: KeyEvent) -> Vec<Effect> {
    match key.code {
      KeyCode::Char('b') => {
        self.input_target = InputTarget::BorderHex;
        self.input_buffer.clone_from(&self.settings.border_hex);
        Vec::new()
      }
      KeyCode::Char('x') => {
        self.settings.border_hex.clear();
        self.settings.recompute_dirty();
        Vec::new()
      }
      KeyCode::Char('v') if self.is_admin() => {
        self.cycle_voice_channel();
        Vec::new()
      }
      KeyCode::Char('e') if self.is_admin() => {
        self.settings.voice.status_enabled = !self.settings.voice.status_enabled;
        self.settings.recompute_dirty();
        Vec::new()
      }
      KeyCode::Char('i') if self.is_admin() => {
        self.input_target = InputTarget::StatusEmoji;
        self.input_buffer = self.settings.voice.status_emoji.clone().unwrap_or_default();
        Vec::new()
      }
      KeyCode::Char('u') if self.is_admin() => {
        self.input_target = InputTarget::SevenTvSet;
        self.input_buffer = self
          .settings
          .emotes
          .seven_tv_set
          .clone()
          .unwrap_or_default();
        Vec::new()
      }
      KeyCode::Char('a') if self.is_admin() => {
        self.settings.emotes.allow_everyone = !self.settings.emotes.allow_everyone;
        self.settings.recompute_dirty();
        Vec::new()
      }
      KeyCode::Char('w') => self.save_settings_effects(),
      KeyCode::Char('c') => self.request_nav(PendingNav::Section(Section::Catalog)),
      _ => Vec::new(),
    }
  }

  /// Handles keys inside [`Section::History`].
  fn handle_history_key(&mut self, key: KeyEvent) -> Vec<Effect> {
    let count = self.history.as_ref().map_or(0, |hist| hist.revisions.len());
    match key.code {
      KeyCode::Up | KeyCode::Char('k') => {
        self.history_cursor = self.history_cursor.saturating_sub(1);
        Vec::new()
      }
      KeyCode::Down | KeyCode::Char('j') => {
        if count > 0 {
          self.history_cursor = (self.history_cursor + 1).min(count - 1);
        }
        Vec::new()
      }
      KeyCode::Enter | KeyCode::Char('p') => self
        .history
        .as_ref()
        .and_then(|hist| hist.revisions.get(self.history_cursor))
        .map_or_default(|rev| vec![Effect::PreviewRestore(rev.revision)]),
      KeyCode::Char('R') => {
        if let Some(preview) = &self.restore_preview {
          self.modal = Modal::ConfirmRestore {
            revision: preview.target_revision,
            expected_revision: preview.current_revision,
          };
        } else {
          self.set_error("Preview a revision first (Enter).");
        }
        Vec::new()
      }
      KeyCode::Char('r') => vec![Effect::LoadHistory],
      KeyCode::Char('c') => self.request_nav(PendingNav::Section(Section::Catalog)),
      _ => Vec::new(),
    }
  }

  /// Switches tabs inside [`Section::Catalog`] and triggers refresh/discovery as needed.
  fn switch_tab(&mut self, tab: CatalogTab) -> Vec<Effect> {
    self.catalog_tab = tab;
    self.catalog_cursor = 0;
    self.discovery_page = 1;
    if let Some(mode) = tab.discovery_mode() {
      vec![Effect::FetchDiscovery {
        mode,
        page: self.discovery_page,
        filter: self.filter.clone(),
      }]
    } else {
      self.preview_effect()
    }
  }

  /// Moves the catalog highlight cursor and requests the new emote preview.
  fn move_catalog_cursor(&mut self, delta: isize) -> Vec<Effect> {
    let len = self.visible_emotes().len();
    if len == 0 {
      self.catalog_cursor = 0;
      return Vec::new();
    }
    let next = if delta < 0 {
      self.catalog_cursor.saturating_sub(1)
    } else {
      self.catalog_cursor.saturating_add(1).min(len - 1)
    };
    if next == self.catalog_cursor {
      return Vec::new();
    }
    self.catalog_cursor = next;
    self.preview_effect()
  }

  /// Changes the 7TV discovery page when viewing a discovery tab.
  fn step_discovery_page(&mut self, delta: isize) -> Vec<Effect> {
    let Some(mode) = self.catalog_tab.discovery_mode() else {
      return Vec::new();
    };
    let next = if delta < 0 {
      self.discovery_page.saturating_sub(1).max(1)
    } else {
      self
        .discovery_page
        .saturating_add(1)
        .min(self.discovery_page_count.max(1))
    };
    if next == self.discovery_page {
      return Vec::new();
    }
    self.discovery_page = next;
    self.catalog_cursor = 0;
    vec![Effect::FetchDiscovery {
      mode,
      page: self.discovery_page,
      filter: self.filter.clone(),
    }]
  }

  /// Refreshes either the server catalog or active 7TV discovery page.
  fn refresh_active_tab(&self) -> Vec<Effect> {
    self.catalog_tab.discovery_mode().map_or_else(
      || vec![Effect::RefreshCatalog],
      |mode| {
        vec![Effect::FetchDiscovery {
          mode,
          page: self.discovery_page,
          filter: self.filter.clone(),
        }]
      },
    )
  }

  /// Toggles the highlighted emote in the multi-select batch set (max 12).
  fn toggle_selected_emote(&mut self) -> Vec<Effect> {
    if !self.can_manage_emotes {
      self.set_error("You do not have permission to manage emotes in this server.");
      return Vec::new();
    }
    let Some(id) = self.selected_emote().and_then(|e| e.seven_tv_id.clone()) else {
      return Vec::new();
    };
    if !self.sync.toggle_select(&id) {
      self.set_error(format!("You can select at most {MAX_BATCH_EMOTES} emotes."));
    }
    Vec::new()
  }

  /// Requests adding or removing the currently highlighted emote.
  fn mutate_single(&mut self, action: EmoteAction) -> Vec<Effect> {
    if !self.can_manage_emotes {
      self.set_error("You do not have permission to manage emotes in this server.");
      return Vec::new();
    }
    let Some(emote) = self.selected_emote() else {
      return Vec::new();
    };
    let Some(id) = emote.seven_tv_id.clone() else {
      return Vec::new();
    };
    match action {
      EmoteAction::Add => vec![Effect::AddEmote(id)],
      EmoteAction::Remove => {
        if self.catalog_tab != CatalogTab::Trending
          && self.catalog_tab != CatalogTab::Top
          && !emote.added
        {
          self.set_error("Only individually added emotes can be removed.");
          Vec::new()
        } else {
          vec![Effect::RemoveEmote(id)]
        }
      }
    }
  }

  /// Requests a batch mutation across `self.selected_ids`.
  fn mutate_batch(&mut self, action: EmoteAction) -> Vec<Effect> {
    if !self.can_manage_emotes {
      self.set_error("You do not have permission to manage emotes in this server.");
      return Vec::new();
    }
    if self.sync.selected_ids().is_empty() {
      self.set_error("Select emotes with Space before running a batch action.");
      return Vec::new();
    }
    let ids = self.sync.selected_ids().to_vec();
    vec![Effect::BatchEmotes { action, ids }]
  }

  /// Cycles the selected guild voice channel draft (including cleared `None`).
  fn cycle_voice_channel(&mut self) {
    let options_len = self.settings.channels.len() + 1;
    let current_idx = self
      .settings
      .voice
      .channel_id
      .as_deref()
      .and_then(|id| self.settings.channels.iter().position(|ch| ch.id == id))
      .map_or(0, |idx| idx + 1);
    let next_idx = (current_idx + 1) % options_len;
    self.settings.voice.channel_id = next_idx
      .checked_sub(1)
      .and_then(|idx| self.settings.channels.get(idx))
      .map(|ch| ch.id.clone());
    self.settings.recompute_dirty();
  }

  /// Builds save effects for every modified settings section.
  fn save_settings_effects(&self) -> Vec<Effect> {
    let mut effects = Vec::new();
    if self.settings.border_hex != self.settings.saved_border_hex {
      effects.push(Effect::SaveBorder(self.settings.border_hex.clone()));
    }
    if self.is_admin() && self.settings.voice != self.settings.saved_voice {
      effects.push(Effect::SaveVoice(self.settings.voice.clone()));
    }
    if self.is_admin() && self.settings.emotes != self.settings.saved_emotes {
      effects.push(Effect::SaveEmoteSettings(self.settings.emotes.clone()));
    }
    effects
  }

  /// Checks the unsaved-changes guard before navigating away from Settings.
  fn request_nav(&mut self, nav: PendingNav) -> Vec<Effect> {
    if self.section == Section::Settings && self.settings.dirty {
      self.modal = Modal::DirtyGuard(nav);
      return Vec::new();
    }
    self.apply_nav(nav)
  }

  /// Performs a navigation action unconditionally.
  fn apply_nav(&mut self, nav: PendingNav) -> Vec<Effect> {
    match nav {
      PendingNav::Quit => vec![Effect::Quit],
      PendingNav::Section(target) => {
        self.section = target;
        match target {
          Section::Catalog => self.preview_effect(),
          Section::Settings => vec![Effect::LoadSettings],
          Section::History => vec![Effect::LoadHistory],
        }
      }
      PendingNav::Guild(id) => {
        self.active_guild_id = Some(id.clone());
        let _ = self.sync.select_guild(id.clone());
        self.catalog_cursor = 0;
        self.restore_preview = None;
        self.history = None;
        vec![Effect::SelectGuild(id)]
      }
    }
  }

  /// Clamps `catalog_cursor` to the bounds of the active visible emote list.
  fn clamp_catalog_cursor(&mut self) {
    let len = self.visible_emotes().len();
    if len == 0 {
      self.catalog_cursor = 0;
    } else if self.catalog_cursor >= len {
      self.catalog_cursor = len - 1;
    }
  }

  /// Builds a [`Effect::FetchPreview`] for the currently selected emote, if any.
  #[must_use]
  pub fn preview_effect(&self) -> Vec<Effect> {
    let Some(emote) = self.selected_emote() else {
      return Vec::new();
    };
    let path = emote.preview.clone().unwrap_or_else(|| emote.image.clone());
    let key = emote
      .seven_tv_id
      .clone()
      .unwrap_or_else(|| format!("{}:{path}", emote.name));
    vec![Effect::FetchPreview {
      path,
      key,
      animated: emote.animated,
    }]
  }
}

#[cfg(test)]
mod tests;
