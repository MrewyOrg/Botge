//! CLI dispatch, terminal RAII lifecycle, async side-effect runner, and TUI event loop.

use std::{
  io::{self, BufRead, Write},
  path::PathBuf,
  process::ExitCode,
  sync::Arc,
  time::Duration,
};

use anyhow::{Context as _, Result};
use clap::Parser as _;
use crossterm::{
  cursor::{Hide, MoveTo, Show},
  event::{self, Event, KeyEventKind},
  execute,
  terminal::{EnterAlternateScreen, LeaveAlternateScreen, disable_raw_mode, enable_raw_mode},
};
use ratatui::{Terminal, backend::CrosstermBackend, layout::Rect};
use tokio::sync::{mpsc, watch};
use tracing_subscriber::EnvFilter;
use url::Url;

use crate::{
  api::{ApiError, BotgeClient, SevenTvClient},
  auth::{
    DiscordOAuth, FALLBACK_TOKEN_FILE, FallbackTokenStore, FileTokenStore, KeyringTokenStore,
    OAuthTokens, PkcePair, TOKEN_REFRESH_MARGIN_SECS, TokenStore, await_loopback_callback,
    bind_loopback_listener, open_browser, parse_callback_url,
  },
  cache::DiskCache,
  config::{
    AppPaths, Cli, Command, ConfigAction, DEFAULT_CACHE_LIMIT_BYTES, FileConfig, ResolvedConfig,
    load_file_config, normalize_api_base_url, save_file_config, set_config_key, validate_snowflake,
  },
  graphics::{
    AnimationClock, DEFAULT_BG_RGB, EnvSnapshot, GraphicsProtocol, HalfBlockGrid, detect_protocol,
    encode_halfblocks, encode_kitty, encode_sixel, kitty_delete_sequence,
  },
  media::{DecodedEmote, decode_emote},
  state::{AppState, AuthStatus, Effect, WatchStatus},
  ui::{UiLayout, render},
  watch::{WatchUpdate, watch_loop},
  wire::{EmoteAction, GuildEmotesPayload, VoiceSettings, emote_image_url},
};

/// Tick interval for polling terminal input, background results, and animation frames.
const TICK_INTERVAL: Duration = Duration::from_millis(50);
/// Kitty image identifier reused for emote previews to avoid leaking terminal memory.
const PREVIEW_IMAGE_ID: u32 = 1;
/// Maximum wait time for browser `OAuth2` PKCE callback delivery.
const OAUTH_WAIT_LIMIT: Duration = Duration::from_secs(180);

/// Initializes `tracing_subscriber` without corrupting stdout during interactive TUI mode.
pub fn init_tracing(interactive: bool) {
  let filter = EnvFilter::try_from_default_env().unwrap_or_else(|_err| EnvFilter::new("warn"));
  if interactive {
    drop(
      tracing_subscriber::fmt()
        .with_env_filter(filter)
        .with_writer(io::sink)
        .try_init(),
    );
  } else {
    drop(
      tracing_subscriber::fmt()
        .with_env_filter(filter)
        .with_writer(io::stderr)
        .try_init(),
    );
  }
}

/// Builds the default OS-keyring token store with automatic `0600` file fallback.
#[must_use]
pub fn default_token_store(config_dir: &std::path::Path, account: &str) -> FallbackTokenStore {
  FallbackTokenStore::new(
    Box::new(KeyringTokenStore::new(account)),
    FileTokenStore::new(config_dir.join(FALLBACK_TOKEN_FILE)),
  )
}

/// Parses CLI arguments, runs the requested command, and returns the process exit code.
pub fn run_main() -> ExitCode {
  let cli = Cli::parse();
  init_tracing(cli.command.is_none());
  let Ok(runtime) = tokio::runtime::Builder::new_multi_thread()
    .enable_all()
    .build()
  else {
    let _written = writeln!(io::stderr(), "Failed to initialize Tokio runtime.");
    return ExitCode::FAILURE;
  };
  let mut stdout = io::stdout();
  match runtime.block_on(dispatch_cli(cli, &mut stdout)) {
    Ok(()) => ExitCode::SUCCESS,
    Err(err) => {
      let _written = writeln!(io::stderr(), "error: {err}");
      ExitCode::FAILURE
    }
  }
}

/// Dispatches a parsed [`Cli`] command.
///
/// # Errors
///
/// Returns an error if config resolution, authentication, or terminal execution fails.
pub async fn dispatch_cli(cli: Cli, out: &mut impl Write) -> Result<()> {
  let mut stdin = io::stdin().lock();
  dispatch_cli_with_io(cli, &mut stdin, out).await
}

/// Dispatches a parsed [`Cli`] command using explicit input/output streams for testing.
///
/// # Errors
///
/// Returns an error if config resolution, authentication, or terminal execution fails.
async fn dispatch_cli_with_io(
  cli: Cli,
  reader: &mut impl BufRead,
  out: &mut impl Write,
) -> Result<()> {
  let paths = AppPaths::resolve(cli.config.as_deref())?;
  match cli.command {
    Some(Command::Config { action }) => handle_config_command(action, &paths, out),
    Some(Command::Logout) => handle_logout_command(&cli, &paths, out).await,
    Some(Command::Login { headless }) => {
      let file = load_file_config(&paths.config_file)?;
      let cfg = ResolvedConfig::from_parts(&file, &cli, paths.clone())?;
      let discord = DiscordOAuth::new(cfg.discord_application_id.clone())?;
      let store = default_token_store(&paths.config_dir, &cfg.keyring_account());
      perform_cli_login(&discord, &store, cfg.redirect_port, headless, reader, out).await
    }
    None => {
      let ctx = build_session_context(&cli, paths)?;
      let mut driver = CrosstermDriver::new()?;
      run_tui_session(ctx, &mut driver).await
    }
  }
}

/// Builds a [`SessionContext`] from CLI flags, `config.toml`, and OS defaults.
///
/// # Errors
///
/// Returns an error if configuration loading, validation, or HTTP client creation fails.
fn build_session_context(cli: &Cli, paths: AppPaths) -> Result<SessionContext> {
  let file = load_file_config(&paths.config_file)?;
  let resolved = ResolvedConfig::from_parts(&file, cli, paths)?;
  let store = Arc::new(default_token_store(
    &resolved.paths.config_dir,
    &resolved.keyring_account(),
  ));
  let discord = DiscordOAuth::new(resolved.discord_application_id.clone())?;
  let api = BotgeClient::new(resolved.api_base_url.clone())?;
  let seventv = SevenTvClient::new()?;
  let cache = DiskCache::new(resolved.paths.cache_dir.clone(), DEFAULT_CACHE_LIMIT_BYTES);
  let initial_tokens = resolved
    .token_override
    .as_deref()
    .map(OAuthTokens::ephemeral)
    .or_else(|| store.load().ok().flatten());
  let ephemeral = resolved.token_override.is_some();
  Ok(SessionContext {
    api,
    seventv,
    discord,
    cache,
    store,
    config_file: resolved.paths.config_file.clone(),
    file_config: file,
    tokens: initial_tokens,
    ephemeral,
    redirect_port: resolved.redirect_port,
    preferred_guild: resolved.guild_id.clone(),
    graphics_pref: resolved.graphics,
    animations: resolved.animations,
    token_backend: if ephemeral {
      "ephemeral token".to_owned()
    } else {
      "OS keyring (0600 fallback)".to_owned()
    },
    env: EnvSnapshot::from_env(),
  })
}

/// Handles `botge-tui config show|init|set`.
///
/// # Errors
///
/// Returns an error if reading, validating, or saving `config.toml` fails.
pub fn handle_config_command(
  action: ConfigAction,
  paths: &AppPaths,
  out: &mut impl Write,
) -> Result<()> {
  match action {
    ConfigAction::Show => {
      let file = load_file_config(&paths.config_file)?;
      let port = file
        .redirect_port
        .map_or_else(|| "none".to_owned(), |value| value.to_string());
      let guild = file.last_guild_id.as_deref().unwrap_or("none");
      write!(
        out,
        "config_file = {}\ncache_dir   = {}\napi_base_url           = {}\n\
         discord_application_id = {}\nredirect_port          = {port}\n\
         last_guild_id          = {guild}\ngraphics               = {:?}\n\
         animations             = {}\n",
        paths.config_file.display(),
        paths.cache_dir.display(),
        file.api_base_url,
        file.discord_application_id,
        file.graphics,
        file.animations,
      )?;
    }
    ConfigAction::Init {
      api_base_url,
      discord_app_id,
      redirect_port,
    } => {
      let file = FileConfig {
        api_base_url: normalize_api_base_url(&api_base_url)?,
        discord_application_id: validate_snowflake(&discord_app_id, "Discord application ID")?,
        redirect_port,
        ..FileConfig::default()
      };
      if let Some(port) = file.redirect_port {
        anyhow::ensure!(port > 0, "redirect_port must be between 1 and 65535.");
      }
      save_file_config(&paths.config_file, &file)?;
      writeln!(
        out,
        "Saved configuration to {}",
        paths.config_file.display()
      )?;
    }
    ConfigAction::Set { key, value } => {
      let mut file = load_file_config(&paths.config_file)?;
      set_config_key(&mut file, &key, &value)?;
      save_file_config(&paths.config_file, &file)?;
      writeln!(out, "Updated `{key}` in {}", paths.config_file.display())?;
    }
  }
  Ok(())
}

/// Handles `botge-tui logout` by clearing the stored token and revoking best-effort.
///
/// # Errors
///
/// Returns an error if clearing the local token store fails.
pub async fn handle_logout_command(
  cli: &Cli,
  paths: &AppPaths,
  out: &mut impl Write,
) -> Result<()> {
  let file = load_file_config(&paths.config_file)?;
  let resolved = ResolvedConfig::from_parts(&file, cli, paths.clone());
  let fallback_path = paths.config_dir.join(FALLBACK_TOKEN_FILE);
  if let Ok(cfg) = resolved {
    let store = default_token_store(&paths.config_dir, &cfg.keyring_account());
    let discord = DiscordOAuth::new(cfg.discord_application_id).ok();
    return logout_with_store(&store, discord.as_ref(), out).await;
  }
  let file_store = FileTokenStore::new(fallback_path);
  file_store.clear()?;
  writeln!(
    out,
    "Cleared fallback token file (configure API URL and app ID to also clear the OS keyring)."
  )?;
  Ok(())
}

/// Revokes any token present in `store`, clears `store`, and writes confirmation.
///
/// # Errors
///
/// Returns an error if clearing the token store or writing confirmation fails.
async fn logout_with_store(
  store: &dyn TokenStore,
  discord: Option<&DiscordOAuth>,
  out: &mut impl Write,
) -> Result<()> {
  if let Ok(Some(tokens)) = store.load()
    && let Some(client) = discord
  {
    drop(client.revoke_token(&tokens.access_token).await);
  }
  store.clear()?;
  writeln!(out, "Signed out and cleared stored credentials.")?;
  Ok(())
}

/// Executes Discord `OAuth2` PKCE login using either a pasted callback URL or loopback listener.
///
/// # Errors
///
/// Returns an error if PKCE generation, loopback binding, callback validation, or exchange fails.
async fn perform_cli_login(
  discord: &DiscordOAuth,
  store: &dyn TokenStore,
  redirect_port: Option<u16>,
  headless: bool,
  reader: &mut impl BufRead,
  out: &mut impl Write,
) -> Result<()> {
  let pkce = PkcePair::generate()?;
  let (listener, redirect_uri) = bind_loopback_listener(redirect_port).await?;
  let auth_url = discord.authorization_url(&redirect_uri, &pkce);
  writeln!(out, "Open this URL to sign in with Discord:\n  {auth_url}")?;
  if !headless {
    drop(open_browser(&auth_url));
  }
  let (_tx, rx) = watch::channel(false);
  let code = if headless {
    writeln!(out, "Paste the redirected URL (or press Ctrl+C to cancel):")?;
    out.flush()?;
    let mut line = String::new();
    let _read = reader.read_line(&mut line)?;
    let parsed = Url::parse(line.trim()).context("Invalid callback URL")?;
    parse_callback_url(&parsed, &redirect_uri, pkce.state())?
  } else {
    await_loopback_callback(listener, &redirect_uri, pkce.state(), OAUTH_WAIT_LIMIT, rx).await?
  };
  let tokens = discord
    .exchange_code(&code, &redirect_uri, &pkce, OAuthTokens::unix_now()?)
    .await?;
  store.save(&tokens)?;
  writeln!(out, "Signed in successfully.")?;
  Ok(())
}

/// Terminal I/O abstraction enabling headless integration tests via `MockDriver`.
pub trait TerminalDriver {
  /// Enters raw mode / alternate screen for interactive rendering.
  ///
  /// # Errors
  ///
  /// Returns an error if the terminal cannot enter interactive mode.
  fn enter(&mut self) -> Result<()>;

  /// Restores terminal state cleanly.
  ///
  /// # Errors
  ///
  /// Returns an error if restoring terminal state fails.
  fn exit(&mut self) -> Result<()>;

  /// Polls for the next terminal event up to `timeout`.
  ///
  /// # Errors
  ///
  /// Returns an error if reading from the terminal fails.
  fn poll_event(&mut self, timeout: Duration) -> Result<Option<Event>>;

  /// Renders a frame and returns computed overlay layout regions.
  ///
  /// # Errors
  ///
  /// Returns an error if drawing to the terminal buffer fails.
  fn draw(&mut self, state: &AppState, preview: Option<&HalfBlockGrid>) -> Result<UiLayout>;

  /// Emits a raw Kitty or Sixel overlay escape sequence positioned at `(col, row)`.
  ///
  /// # Errors
  ///
  /// Returns an error if writing to stdout fails.
  fn emit_overlay(&mut self, col: u16, row: u16, sequence: &str) -> Result<()>;

  /// Clears any active Kitty preview image overlay.
  ///
  /// # Errors
  ///
  /// Returns an error if writing to stdout fails.
  fn clear_overlay(&mut self) -> Result<()>;
}

/// Panic-safe RAII `crossterm` terminal driver.
struct CrosstermDriver<W: Write> {
  /// `ratatui` terminal bound to `W` (stdout in production, buffer in tests).
  terminal: Terminal<CrosstermBackend<W>>,
  /// Whether raw mode / alternate screen are currently active.
  entered: bool,
}

impl CrosstermDriver<io::Stdout> {
  /// Constructs a `CrosstermDriver` backed by stdout.
  ///
  /// # Errors
  ///
  /// Returns an error if initializing the `ratatui` terminal fails.
  fn new() -> Result<Self> {
    let terminal = Terminal::new(CrosstermBackend::new(io::stdout()))
      .context("Failed to initialize terminal backend")?;
    Ok(Self {
      terminal,
      entered: false,
    })
  }
}

#[cfg(test)]
impl<W: Write> CrosstermDriver<W> {
  /// Constructs a headless `CrosstermDriver` with a fixed viewport for non-TTY tests.
  ///
  /// # Errors
  ///
  /// Returns an error if initializing the `ratatui` terminal fails.
  fn with_writer(writer: W) -> Result<Self> {
    let options = ratatui::TerminalOptions {
      viewport: ratatui::Viewport::Fixed(Rect::new(0, 0, 90, 26)),
    };
    let terminal = Terminal::with_options(CrosstermBackend::new(writer), options)
      .context("Failed to initialize terminal backend")?;
    Ok(Self {
      terminal,
      entered: false,
    })
  }
}

impl<W: Write> TerminalDriver for CrosstermDriver<W> {
  fn enter(&mut self) -> Result<()> {
    enable_raw_mode().context("Failed to enable raw terminal mode")?;
    execute!(self.terminal.backend_mut(), EnterAlternateScreen, Hide)
      .context("Failed to enter alternate screen")?;
    self.entered = true;
    Ok(())
  }

  fn exit(&mut self) -> Result<()> {
    if !self.entered {
      return Ok(());
    }
    self.entered = false;
    let _cleared = self.clear_overlay();
    let _raw = disable_raw_mode();
    let _left = execute!(self.terminal.backend_mut(), Show, LeaveAlternateScreen);
    Ok(())
  }

  fn poll_event(&mut self, timeout: Duration) -> Result<Option<Event>> {
    if event::poll(timeout).context("Failed polling terminal events")? {
      Ok(Some(
        event::read().context("Failed reading terminal event")?,
      ))
    } else {
      Ok(None)
    }
  }

  fn draw(&mut self, state: &AppState, preview: Option<&HalfBlockGrid>) -> Result<UiLayout> {
    let mut layout = UiLayout::default();
    self
      .terminal
      .draw(|frame| {
        layout = render(frame, state, preview);
      })
      .context("Failed drawing terminal frame")?;
    Ok(layout)
  }

  fn emit_overlay(&mut self, col: u16, row: u16, sequence: &str) -> Result<()> {
    execute!(self.terminal.backend_mut(), MoveTo(col, row))?;
    write!(self.terminal.backend_mut(), "{sequence}")?;
    self.terminal.backend_mut().flush()?;
    Ok(())
  }

  fn clear_overlay(&mut self) -> Result<()> {
    let seq = kitty_delete_sequence(PREVIEW_IMAGE_ID);
    write!(self.terminal.backend_mut(), "{seq}")?;
    self.terminal.backend_mut().flush()?;
    Ok(())
  }
}

impl<W: Write> Drop for CrosstermDriver<W> {
  fn drop(&mut self) {
    let _exited = self.exit();
  }
}

/// Dependencies and initial state for an interactive TUI session.
#[derive(Debug)]
pub struct SessionContext {
  /// Botge `/app/v1` API client.
  pub api: BotgeClient,
  /// Public 7TV GraphQL and media client.
  pub seventv: SevenTvClient,
  /// Discord `OAuth2` PKCE client.
  pub discord: DiscordOAuth,
  /// Bounded on-disk snapshot and media cache.
  pub cache: DiskCache,
  /// Persistent token store (keyring + file fallback or memory mock).
  pub store: Arc<dyn TokenStore>,
  /// Path to `config.toml` for saving preferences and last guild.
  pub config_file: PathBuf,
  /// Current file configuration snapshot.
  pub file_config: FileConfig,
  /// Initial OAuth tokens if already signed in or supplied via `--token`.
  pub tokens: Option<OAuthTokens>,
  /// Whether `tokens` came from `--token` / `BOTGE_TUI_TOKEN`.
  pub ephemeral: bool,
  /// Optional fixed loopback port for OAuth callbacks.
  pub redirect_port: Option<u16>,
  /// Preferred guild ID from CLI or config.
  pub preferred_guild: Option<String>,
  /// Initial graphics preference.
  pub graphics_pref: crate::config::GraphicsPreference,
  /// Whether animations advance automatically.
  pub animations: bool,
  /// Display label describing active token backend.
  pub token_backend: String,
  /// Terminal environment snapshot for graphics detection.
  pub env: EnvSnapshot,
}

/// Internal events delivered by background async tasks to the main event loop.
enum AsyncMsg {
  /// OAuth login completed with new tokens.
  LoginOk(OAuthTokens),
  /// OAuth login URL generated for headless/browser sign-in.
  LoginUrl(String),
  /// Guild list loaded.
  Guilds(Vec<crate::wire::SharedGuild>),
  /// Guild server catalog loaded.
  Catalog {
    /// Catalog load epoch captured when the request started.
    epoch: u64,
    /// Loaded catalog page.
    page: crate::wire::CatalogPage,
  },
  /// 7TV discovery page loaded.
  Discovery(crate::wire::DiscoveryPage),
  /// Settings responses loaded.
  Settings {
    /// Border color.
    border: String,
    /// Voice settings (admin only).
    voice: Option<crate::wire::VoiceSettingsResponse>,
    /// Emote policy settings (admin only).
    emotes: Option<crate::wire::EmoteSettingsResponse>,
  },
  /// Border saved successfully.
  BorderSaved(String),
  /// Voice settings saved successfully.
  VoiceSaved(VoiceSettings),
  /// Emote policy saved successfully.
  EmoteSettingsSaved(GuildEmotesPayload),
  /// Revision history loaded.
  History(crate::wire::CatalogHistoryResponse),
  /// Restore diff preview loaded.
  RestorePreview(crate::wire::CatalogPreview),
  /// Restore completed.
  Restored(String),
  /// Single emote mutation completed.
  EmoteMutated(String),
  /// Batch mutation completed.
  BatchDone {
    /// Action requested.
    action: EmoteAction,
    /// Per-emote results.
    results: Vec<crate::wire::EmoteChange>,
  },
  /// Preview media decoded.
  PreviewDecoded {
    /// Emote key.
    key: String,
    /// Decoded frames.
    emote: DecodedEmote,
  },
  /// Error message to display in the footer.
  Error {
    /// Whether the session token expired.
    oauth_expired: bool,
    /// Safe user-facing message.
    message: String,
  },
}

/// Holds live runtime session state shared across effect dispatch and rendering.
struct LiveSession {
  /// Shared client/store dependencies.
  ctx: SessionContext,
  /// Pure UI state reducer.
  state: AppState,
  /// Channel sender for background task completions.
  msg_tx: mpsc::UnboundedSender<AsyncMsg>,
  /// Watch update sender passed to background watcher.
  watch_tx: mpsc::UnboundedSender<WatchUpdate>,
  /// Cancel sender for the active catalog watch loop.
  watch_cancel: Option<watch::Sender<bool>>,
  /// Pending PKCE state for paste-callback fallback.
  pending_oauth: Option<(PkcePair, Url)>,
  /// Cancel sender for an in-flight loopback OAuth listener.
  oauth_cancel: Option<watch::Sender<bool>>,
  /// Currently decoded preview emote.
  preview_emote: Option<DecodedEmote>,
  /// Animation frame clock.
  anim_clock: AnimationClock,
  /// Whether the session should terminate on the next loop check.
  quit: bool,
}

/// Runs the interactive TUI event loop until the user quits.
///
/// # Errors
///
/// Returns an error if terminal enter/draw/poll fails.
pub async fn run_tui_session(ctx: SessionContext, driver: &mut impl TerminalDriver) -> Result<()> {
  let (msg_tx, mut msg_rx) = mpsc::unbounded_channel();
  let (watch_tx, mut watch_rx) = mpsc::unbounded_channel();
  let protocol = detect_protocol(ctx.graphics_pref, &ctx.env);
  let mut state = AppState::new(
    ctx.graphics_pref,
    protocol,
    ctx.animations,
    ctx.token_backend.clone(),
  );
  state.cache_bytes = ctx.cache.total_bytes();
  let has_tokens = ctx.tokens.is_some();

  let mut live = LiveSession {
    ctx,
    state,
    msg_tx,
    watch_tx,
    watch_cancel: None,
    pending_oauth: None,
    oauth_cancel: None,
    preview_emote: None,
    anim_clock: AnimationClock::default(),
    quit: false,
  };

  driver.enter()?;
  if has_tokens {
    live.state.set_status("Loading shared Discord servers…");
    live.spawn_load_guilds();
  }

  let result = run_event_loop(&mut live, driver, &mut msg_rx, &mut watch_rx).await;
  live.stop_watch();
  live.cancel_oauth();
  let _exit = driver.exit();
  result
}

/// Inner event loop separated so `run_tui_session` guarantees cleanup on exit.
///
/// # Errors
///
/// Returns an error if terminal polling or drawing fails.
async fn run_event_loop(
  live: &mut LiveSession,
  driver: &mut impl TerminalDriver,
  msg_rx: &mut mpsc::UnboundedReceiver<AsyncMsg>,
  watch_rx: &mut mpsc::UnboundedReceiver<WatchUpdate>,
) -> Result<()> {
  while !live.quit {
    let halfblocks = build_halfblocks(
      live.preview_emote.as_ref(),
      &live.anim_clock,
      live.state.graphics_protocol,
    );
    let layout = driver.draw(&live.state, halfblocks.as_ref())?;
    if let Some(rect) = layout.preview_rect {
      emit_native_preview(driver, live, rect)?;
    }

    while let Ok(msg) = msg_rx.try_recv() {
      let effects = apply_async_msg(live, msg);
      dispatch_effects(live, effects).await;
    }
    while let Ok(update) = watch_rx.try_recv() {
      let effects = live.state.apply_watch(update);
      dispatch_effects(live, effects).await;
    }

    if let Some(Event::Key(key)) = driver.poll_event(TICK_INTERVAL)?
      && matches!(key.kind, KeyEventKind::Press | KeyEventKind::Repeat)
    {
      let effects = live.state.handle_key(key);
      dispatch_effects(live, effects).await;
    } else if live.state.animations
      && let Some(emote) = &live.preview_emote
    {
      let delays = emote.delays_ms();
      let step_ms = u32::try_from(TICK_INTERVAL.as_millis()).unwrap_or(50);
      let _advanced = live.anim_clock.tick(step_ms, &delays);
    }
  }
  Ok(())
}

/// Converts the active decoded frame into half-blocks when in `HalfBlocks` mode.
fn build_halfblocks(
  emote: Option<&DecodedEmote>,
  clock: &AnimationClock,
  protocol: GraphicsProtocol,
) -> Option<HalfBlockGrid> {
  if protocol != GraphicsProtocol::HalfBlocks {
    return None;
  }
  let decoded = emote?;
  let idx = clock.frame_index(decoded.frames.len());
  let frame = decoded.frames.get(idx)?;
  Some(encode_halfblocks(
    &frame.rgba,
    decoded.width,
    decoded.height,
    DEFAULT_BG_RGB,
  ))
}

/// Emits Kitty or Sixel sequences into the computed preview rectangle when active.
///
/// # Errors
///
/// Returns an error if writing overlay escape sequences fails.
fn emit_native_preview(
  driver: &mut impl TerminalDriver,
  live: &LiveSession,
  rect: Rect,
) -> Result<()> {
  let Some(decoded) = live.preview_emote.as_ref() else {
    return Ok(());
  };
  let idx = live.anim_clock.frame_index(decoded.frames.len());
  let Some(frame) = decoded.frames.get(idx) else {
    return Ok(());
  };
  let seq = match live.state.graphics_protocol {
    GraphicsProtocol::Kitty => encode_kitty(
      &frame.rgba,
      decoded.width,
      decoded.height,
      rect.width,
      rect.height,
      PREVIEW_IMAGE_ID,
    ),
    GraphicsProtocol::Sixel => encode_sixel(&frame.rgba, decoded.width, decoded.height),
    GraphicsProtocol::HalfBlocks | GraphicsProtocol::None => return Ok(()),
  };
  if !seq.is_empty() {
    driver.emit_overlay(rect.x, rect.y, &seq)?;
  }
  Ok(())
}

/// Applies one completed background message to [`LiveSession`] and returns follow-up effects.
fn apply_async_msg(live: &mut LiveSession, msg: AsyncMsg) -> Vec<Effect> {
  match msg {
    AsyncMsg::LoginOk(tokens) => {
      if !live.ctx.ephemeral {
        drop(live.ctx.store.save(&tokens));
      }
      live.ctx.tokens = Some(tokens);
      live.pending_oauth = None;
      live.cancel_oauth();
      live.state.auth = AuthStatus::SignedIn;
      live.state.set_status("Signed in! Loading servers…");
      live.spawn_load_guilds();
      Vec::new()
    }
    AsyncMsg::LoginUrl(url) => {
      live.state.auth = AuthStatus::SigningIn(url);
      Vec::new()
    }
    AsyncMsg::Guilds(guilds) => {
      let preferred = live.ctx.preferred_guild.clone();
      live.state.apply_guilds(guilds, preferred.as_deref())
    }
    AsyncMsg::Catalog { epoch, page } => live.state.apply_catalog_page(epoch, page),
    AsyncMsg::Discovery(page) => live.state.apply_discovery(page),
    AsyncMsg::Settings {
      border,
      voice,
      emotes,
    } => apply_settings_msg(live, border, voice, emotes),
    AsyncMsg::BorderSaved(hex) => {
      live.state.apply_border(hex);
      live.state.set_status("Border color saved.");
      Vec::new()
    }
    AsyncMsg::VoiceSaved(voice) => {
      live.state.settings.saved_voice = voice.clone();
      live.state.settings.voice = voice;
      live.state.settings.recompute_dirty();
      live.state.set_status("Voice settings saved.");
      Vec::new()
    }
    AsyncMsg::EmoteSettingsSaved(payload) => {
      live.state.settings.saved_emotes = payload.clone();
      live.state.settings.emotes = payload;
      live.state.settings.recompute_dirty();
      live.state.set_status("Emote settings saved.");
      Vec::new()
    }
    AsyncMsg::History(history) => {
      live.state.history = Some(history);
      live.state.history_cursor = 0;
      live.state.set_status("Revision history loaded.");
      Vec::new()
    }
    AsyncMsg::RestorePreview(preview) => {
      live.state.restore_preview = Some(preview);
      live
        .state
        .set_status("Restore preview loaded. Press R to restore.");
      Vec::new()
    }
    AsyncMsg::Restored(message) => {
      live.state.restore_preview = None;
      live.state.set_status(message);
      vec![Effect::LoadHistory, Effect::RefreshCatalog]
    }
    AsyncMsg::EmoteMutated(message) => {
      live.state.set_status(message);
      vec![Effect::RefreshCatalog]
    }
    AsyncMsg::BatchDone { action, results } => live.state.apply_batch_result(action, results),
    AsyncMsg::PreviewDecoded { key, emote } => {
      live.anim_clock.select(Some(&key));
      live.preview_emote = Some(emote);
      live.state.cache_bytes = live.ctx.cache.total_bytes();
      Vec::new()
    }
    AsyncMsg::Error {
      oauth_expired,
      message,
    } => {
      if oauth_expired {
        live.state.auth = AuthStatus::Expired(message.clone());
      }
      live.state.set_error(message);
      Vec::new()
    }
  }
}

/// Executes side-effect commands emitted by [`AppState`].
async fn dispatch_effects(live: &mut LiveSession, effects: Vec<Effect>) {
  for effect in effects {
    match effect {
      Effect::Quit => live.quit = true,
      Effect::StartLogin { headless } => live.spawn_login(headless),
      Effect::SubmitCallback(raw) => live.spawn_submit_callback(raw),
      Effect::Logout => live.do_logout().await,
      Effect::SelectGuild(id) => {
        live.ctx.file_config.last_guild_id = Some(id.clone());
        drop(save_file_config(
          &live.ctx.config_file,
          &live.ctx.file_config,
        ));
        live.start_watch(id.clone());
        if let Some(cached) = live.ctx.cache.load_snapshot(&id) {
          drop(live.state.apply_catalog(cached));
        }
        let epoch = live.state.begin_catalog_load();
        live.spawn_refresh_catalog(id, epoch);
      }
      Effect::RefreshCatalog => {
        if let Some(id) = live.state.active_guild_id.clone() {
          let _token = live.ensure_token().await;
          let epoch = live.state.begin_catalog_load();
          live.spawn_refresh_catalog(id, epoch);
        }
      }
      Effect::FetchDiscovery { mode, page, filter } => live.spawn_discovery(mode, page, filter),
      Effect::AddEmote(id) => live.spawn_single_emote(id, EmoteAction::Add),
      Effect::RemoveEmote(id) => live.spawn_single_emote(id, EmoteAction::Remove),
      Effect::BatchEmotes { action, ids } => live.spawn_batch_emotes(action, ids),
      Effect::LoadSettings => live.spawn_load_settings(),
      Effect::SaveBorder(hex) => live.spawn_save_border(hex),
      Effect::SaveVoice(voice) => live.spawn_save_voice(voice),
      Effect::SaveEmoteSettings(payload) => live.spawn_save_emotes(payload),
      Effect::LoadHistory => live.spawn_load_history(),
      Effect::PreviewRestore(rev) => live.spawn_preview_restore(rev),
      Effect::ConfirmRestore {
        revision,
        expected_revision,
      } => live.spawn_restore_catalog(revision, expected_revision),
      Effect::FetchPreview {
        path,
        key,
        animated,
      } => live.spawn_fetch_preview(path, key, animated),
      Effect::ClearCache => {
        drop(live.ctx.cache.clear());
        live.state.cache_bytes = live.ctx.cache.total_bytes();
        live.state.set_status("Local cache cleared.");
      }
      Effect::SavePrefs {
        graphics,
        animations,
      } => {
        live.state.graphics_protocol = detect_protocol(graphics, &live.ctx.env);
        live.ctx.file_config.graphics = graphics;
        live.ctx.file_config.animations = animations;
        drop(save_file_config(
          &live.ctx.config_file,
          &live.ctx.file_config,
        ));
        live.state.set_status("Preferences saved.");
      }
    }
  }
}

/// Applies loaded settings responses to [`LiveSession`].
fn apply_settings_msg(
  live: &mut LiveSession,
  border: String,
  voice: Option<crate::wire::VoiceSettingsResponse>,
  emotes: Option<crate::wire::EmoteSettingsResponse>,
) -> Vec<Effect> {
  live.state.apply_border(border);
  if let Some(resp) = voice {
    live.state.apply_voice_settings(resp);
  }
  if let Some(resp) = emotes {
    live.state.apply_emote_settings(resp);
  }
  live.state.set_status("Settings loaded.");
  Vec::new()
}

/// Converts an [`ApiError`] into an [`AsyncMsg::Error`].
fn api_err_msg(err: &ApiError) -> AsyncMsg {
  AsyncMsg::Error {
    oauth_expired: err.is_oauth_expired(),
    message: err.message().to_owned(),
  }
}

/// Runs the loopback `OAuth2` PKCE sign-in flow and returns issued tokens.
///
/// # Errors
///
/// Returns an error if PKCE generation, loopback binding, callback wait, or exchange fails.
async fn run_login_flow(
  discord: &DiscordOAuth,
  port: Option<u16>,
  headless: bool,
  tx: &mpsc::UnboundedSender<AsyncMsg>,
  cancel_rx: watch::Receiver<bool>,
) -> Result<OAuthTokens> {
  let pkce = PkcePair::generate()?;
  let (listener, redirect_uri) = bind_loopback_listener(port).await?;
  let url = discord.authorization_url(&redirect_uri, &pkce);
  drop(tx.send(AsyncMsg::LoginUrl(url.to_string())));
  if !headless {
    drop(open_browser(&url));
  }
  let code = await_loopback_callback(
    listener,
    &redirect_uri,
    pkce.state(),
    OAUTH_WAIT_LIMIT,
    cancel_rx,
  )
  .await?;
  let now = OAuthTokens::unix_now()?;
  discord
    .exchange_code(&code, &redirect_uri, &pkce, now)
    .await
}

/// Fetches raw emote bytes (cache-first) and decodes a bounded preview frame set.
async fn fetch_preview_decoded(
  cache: &DiskCache,
  seventv: &SevenTvClient,
  path: &str,
  url: Option<Url>,
  animate: bool,
) -> Option<DecodedEmote> {
  let bytes = if let Some(hit) = cache.load_media(path) {
    hit
  } else {
    let downloaded = seventv.download_media(&url?).await.ok()?;
    drop(cache.save_media(path, &downloaded));
    downloaded
  };
  let decoded = decode_emote(&bytes, animate).ok()?;
  Some(decoded.scaled_to_fit(48, 48))
}

impl LiveSession {
  /// Returns a valid access token, refreshing it automatically when near expiry.
  async fn ensure_token(&mut self) -> Option<String> {
    let tokens = self.ctx.tokens.clone()?;
    let now = OAuthTokens::unix_now().ok()?;
    if !self.ctx.ephemeral
      && tokens.is_expiring(now, TOKEN_REFRESH_MARGIN_SECS)
      && let Some(refresh) = tokens.refresh_token.as_deref()
      && let Ok(fresh) = self.ctx.discord.refresh_tokens(refresh, now).await
    {
      drop(self.ctx.store.save(&fresh));
      let access = fresh.access_token.to_string();
      self.ctx.tokens = Some(fresh);
      return Some(access);
    }
    Some(tokens.access_token.to_string())
  }

  /// Cancels any active catalog watch loop.
  fn stop_watch(&mut self) {
    if let Some(tx) = self.watch_cancel.take() {
      let _sent = tx.send(true);
    }
    self.state.watch_status = WatchStatus::Idle;
  }

  /// Cancels any in-flight OAuth loopback listener.
  fn cancel_oauth(&mut self) {
    if let Some(tx) = self.oauth_cancel.take() {
      let _sent = tx.send(true);
    }
  }

  /// Starts a background watch loop for `guild_id`.
  fn start_watch(&mut self, guild_id: String) {
    self.stop_watch();
    let Some(tokens) = self.ctx.tokens.clone() else {
      return;
    };
    let (cancel_tx, cancel_rx) = watch::channel(false);
    self.watch_cancel = Some(cancel_tx);
    let api = self.ctx.api.clone();
    let updates = self.watch_tx.clone();
    let access = tokens.access_token.to_string();
    drop(tokio::spawn(async move {
      watch_loop(api, access, guild_id, updates, cancel_rx).await;
    }));
  }

  /// Clears stored credentials and returns to the sign-in screen.
  async fn do_logout(&mut self) {
    self.stop_watch();
    if let Some(tokens) = self.ctx.tokens.take() {
      drop(self.ctx.discord.revoke_token(&tokens.access_token).await);
    }
    if !self.ctx.ephemeral {
      drop(self.ctx.store.clear());
    }
    self.state.clear_session();
    self.state.set_status("Signed out.");
  }

  /// Spawns the `OAuth2` PKCE loopback sign-in flow.
  fn spawn_login(&mut self, headless: bool) {
    self.cancel_oauth();
    let (cancel_tx, cancel_rx) = watch::channel(false);
    self.oauth_cancel = Some(cancel_tx);
    let discord = self.ctx.discord.clone();
    let port = self.ctx.redirect_port;
    let tx = self.msg_tx.clone();
    drop(tokio::spawn(async move {
      let msg = match run_login_flow(&discord, port, headless, &tx, cancel_rx).await {
        Ok(tokens) => AsyncMsg::LoginOk(tokens),
        Err(err) => AsyncMsg::Error {
          oauth_expired: false,
          message: err.to_string(),
        },
      };
      drop(tx.send(msg));
    }));
  }

  /// Validates and exchanges a manually pasted redirect URL.
  fn spawn_submit_callback(&mut self, raw: String) {
    let Some((pkce, redirect_uri)) = self.pending_oauth.clone() else {
      self
        .state
        .set_error("Start login first before pasting a callback URL.");
      return;
    };
    let discord = self.ctx.discord.clone();
    let tx = self.msg_tx.clone();
    drop(tokio::spawn(async move {
      let res = async {
        let url = Url::parse(raw.trim()).context("Invalid callback URL")?;
        let code = parse_callback_url(&url, &redirect_uri, pkce.state())?;
        discord
          .exchange_code(&code, &redirect_uri, &pkce, OAuthTokens::unix_now()?)
          .await
      }
      .await;
      match res {
        Ok(tokens) => drop(tx.send(AsyncMsg::LoginOk(tokens))),
        Err(err) => drop(tx.send(AsyncMsg::Error {
          oauth_expired: false,
          message: err.to_string(),
        })),
      }
    }));
  }

  /// Loads shared Discord guilds for the active token.
  fn spawn_load_guilds(&self) {
    let Some(token) = self.ctx.tokens.as_ref().map(|t| t.access_token.to_string()) else {
      return;
    };
    let api = self.ctx.api.clone();
    let tx = self.msg_tx.clone();
    drop(tokio::spawn(async move {
      let res = api.list_guilds(&token).await;
      Self::send_api_result(&tx, res, |resp| AsyncMsg::Guilds(resp.guilds));
    }));
  }

  /// Returns cloned client, token, guild ID, and channel sender when signed in with a guild.
  fn active_target(
    &self,
  ) -> Option<(BotgeClient, String, String, mpsc::UnboundedSender<AsyncMsg>)> {
    let token = self.ctx.tokens.as_ref()?.access_token.to_string();
    let guild_id = self.state.active_guild_id.clone()?;
    Some((self.ctx.api.clone(), token, guild_id, self.msg_tx.clone()))
  }

  /// Sends either a mapped success message or an [`AsyncMsg::Error`] to the event loop.
  fn send_api_result<T>(
    tx: &mpsc::UnboundedSender<AsyncMsg>,
    result: Result<T, ApiError>,
    map_ok: impl FnOnce(T) -> AsyncMsg,
  ) {
    let msg = match result {
      Ok(value) => map_ok(value),
      Err(err) => api_err_msg(&err),
    };
    drop(tx.send(msg));
  }

  /// Refreshes the guild server catalog and persists it to disk cache.
  fn spawn_refresh_catalog(&self, guild_id: String, epoch: u64) {
    let api = self.ctx.api.clone();
    let cache = self.ctx.cache.clone();
    let tx = self.msg_tx.clone();
    let Some(token) = self.ctx.tokens.as_ref().map(|t| t.access_token.to_string()) else {
      return;
    };
    drop(tokio::spawn(async move {
      let res = api.read_catalog(&token, &guild_id).await;
      Self::send_api_result(&tx, res, |page| {
        drop(cache.save_snapshot(&guild_id, &page));
        AsyncMsg::Catalog { epoch, page }
      });
    }));
  }

  /// Fetches one page of 7TV discovery results.
  fn spawn_discovery(
    &self,
    mode: crate::wire::DiscoveryMode,
    page: u32,
    filter: crate::wire::EmoteFilter,
  ) {
    let seventv = self.ctx.seventv.clone();
    let tx = self.msg_tx.clone();
    drop(tokio::spawn(async move {
      let res = seventv.fetch_page(mode, page, &filter).await;
      Self::send_api_result(&tx, res, AsyncMsg::Discovery);
    }));
  }

  /// Adds or removes a single emote in the active guild.
  fn spawn_single_emote(&self, emote_id: String, action: EmoteAction) {
    let Some((api, token, guild_id, tx)) = self.active_target() else {
      return;
    };
    drop(tokio::spawn(async move {
      let res = match action {
        EmoteAction::Add => api
          .add_emote(&token, &guild_id, &emote_id)
          .await
          .map(|reply| reply.message),
        EmoteAction::Remove => api
          .remove_emote(&token, &guild_id, &emote_id)
          .await
          .map(|reply| reply.message),
      };
      Self::send_api_result(&tx, res, AsyncMsg::EmoteMutated);
    }));
  }

  /// Executes a batch add/remove request against `/app/v1/catalog/change`.
  fn spawn_batch_emotes(&self, action: EmoteAction, ids: Vec<String>) {
    let Some((api, token, guild_id, tx)) = self.active_target() else {
      return;
    };
    drop(tokio::spawn(async move {
      let res = api.change_emotes(&token, &guild_id, action, ids).await;
      Self::send_api_result(&tx, res, |results| AsyncMsg::BatchDone { action, results });
    }));
  }

  /// Loads border color and (for admins) voice and emote settings.
  fn spawn_load_settings(&self) {
    let Some((api, token, guild_id, tx)) = self.active_target() else {
      return;
    };
    let is_admin = self.state.is_admin();
    drop(tokio::spawn(async move {
      let border = match api.read_border(&token, &guild_id).await {
        Ok(resp) => resp.color,
        Err(err) => {
          drop(tx.send(api_err_msg(&err)));
          return;
        }
      };
      let voice = if is_admin {
        api.read_voice_settings(&token, &guild_id).await.ok()
      } else {
        None
      };
      let emotes = if is_admin {
        api.read_emote_settings(&token, &guild_id).await.ok()
      } else {
        None
      };
      drop(tx.send(AsyncMsg::Settings {
        border,
        voice,
        emotes,
      }));
    }));
  }

  /// Saves personal border color.
  fn spawn_save_border(&self, hex: String) {
    let Some((api, token, guild_id, tx)) = self.active_target() else {
      return;
    };
    drop(tokio::spawn(async move {
      let res = api.save_border(&token, &guild_id, &hex).await;
      Self::send_api_result(&tx, res, |resp| AsyncMsg::BorderSaved(resp.color));
    }));
  }

  /// Saves administrator voice settings.
  fn spawn_save_voice(&self, voice: VoiceSettings) {
    let Some((api, token, guild_id, tx)) = self.active_target() else {
      return;
    };
    drop(tokio::spawn(async move {
      let res = api.save_voice_settings(&token, &guild_id, voice).await;
      Self::send_api_result(&tx, res, |resp| AsyncMsg::VoiceSaved(resp.voice));
    }));
  }

  /// Saves administrator emote policy settings.
  fn spawn_save_emotes(&self, payload: GuildEmotesPayload) {
    let Some((api, token, guild_id, tx)) = self.active_target() else {
      return;
    };
    drop(tokio::spawn(async move {
      let res = api.save_emote_settings(&token, &guild_id, payload).await;
      Self::send_api_result(&tx, res, |resp| {
        AsyncMsg::EmoteSettingsSaved(GuildEmotesPayload {
          seven_tv_set: resp.seven_tv_set,
          allow_everyone: resp.allow_everyone,
          allowed_roles: resp.allowed_roles,
        })
      });
    }));
  }

  /// Loads catalog revision history.
  fn spawn_load_history(&self) {
    let Some((api, token, guild_id, tx)) = self.active_target() else {
      return;
    };
    drop(tokio::spawn(async move {
      let res = api.list_history(&token, &guild_id).await;
      Self::send_api_result(&tx, res, AsyncMsg::History);
    }));
  }

  /// Requests a restore diff preview for `revision`.
  fn spawn_preview_restore(&self, revision: u64) {
    let Some((api, token, guild_id, tx)) = self.active_target() else {
      return;
    };
    drop(tokio::spawn(async move {
      let res = api.preview_restore(&token, &guild_id, revision).await;
      Self::send_api_result(&tx, res, AsyncMsg::RestorePreview);
    }));
  }

  /// Executes a catalog restore after confirmation.
  fn spawn_restore_catalog(&self, revision: u64, expected_revision: u64) {
    let Some((api, token, guild_id, tx)) = self.active_target() else {
      return;
    };
    drop(tokio::spawn(async move {
      let res = api
        .restore_catalog(&token, &guild_id, revision, expected_revision)
        .await;
      Self::send_api_result(&tx, res, |resp| {
        AsyncMsg::Restored(format!(
          "Restored revision (now r{}).",
          resp.current_revision
        ))
      });
    }));
  }

  /// Fetches (via cache or 7TV CDN) and decodes an emote preview.
  fn spawn_fetch_preview(&self, path: String, key: String, animated: bool) {
    if self.state.graphics_protocol == GraphicsProtocol::None {
      return;
    }
    let animate = self.state.animations && animated;
    let cache = self.ctx.cache.clone();
    let seventv = self.ctx.seventv.clone();
    let tx = self.msg_tx.clone();
    drop(tokio::spawn(async move {
      let url = emote_image_url(&path, animated);
      if let Some(emote) = fetch_preview_decoded(&cache, &seventv, &path, url, animate).await {
        drop(tx.send(AsyncMsg::PreviewDecoded { key, emote }));
      }
    }));
  }
}

#[cfg(test)]
mod tests;
