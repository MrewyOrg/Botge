// Copyright (c) 2026 MrewyOrg. Licensed under the MIT license.
// See LICENSE.txt in the project root for license information.

//! Botge's process entry point and service lifecycle.
//!
//! Maintenance flags return before credentials or storage are loaded. Normal startup creates
//! shared services, then races the gateway, HTTP listeners, and shutdown signal; an exit from
//! any branch stops the workers and Discord shards.
//!
//! # Module boundaries
//!
//! - [`botge_commands::Commands`] adapts interactions and prefix messages to [`botge_app`].
//! - [`activity`] validates HTTP input; [`discord`] verifies identity and current permissions.
//! - [`storage`] owns synchronous transactions; [`voice`] applies committed preferences.
//! - [`proxy`] authenticates the Activity proxy independently of the OAuth caller.
//!
//! # Maintenance entry points
//!
//! These modes return before the normal gateway and worker lifecycle starts:
//!
//! ```sh
//! botge --version
//! botge --healthcheck
//! botge --verify-database /path/to/offline-backup.redb
//! ```
//!
//! Database verification reads the backup without loading Discord credentials or creating a file.
//! The health check queries the local readiness listener and does not open storage.

// Nightly libtest supplies repeatable benchmarks without a production dependency; stable tests
// build without the `nightly-bench` feature.
#![cfg_attr(all(test, feature = "nightly-bench"), feature(test))]
// Spawning the cross-crate voice worker needs a deeper Send trait check.
#![recursion_limit = "256"]

use botge_activity as activity;
use botge_commands::Commands;
mod config;
use botge_discord::discord;
mod health;
use botge_activity::proxy;
use botge_domain::settings;
use botge_storage as storage;
use botge_voice as voice;

#[cfg(all(test, feature = "nightly-bench"))]
extern crate test;

// Miri cannot interpret the allocator's C implementation; its suite uses the system allocator.
// Native tests and production use the same measured allocator.
#[cfg(not(miri))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

use std::{
  env,
  net::{IpAddr, Ipv4Addr, SocketAddr},
  num::NonZeroU64,
  path::{Path, PathBuf},
  sync::Arc,
  time::Duration,
};

use anyhow::{Context as _, Result};
use reqwest::Url;
use serenity::{
  all::{CommandInteraction, ComponentInteraction, GatewayIntents, Message, ModalInteraction},
  client::ClientBuilder,
  http::Http,
};
use songbird::{Config as VoiceConfig, SerenityInit as _, Songbird};
use tokio::{
  net::TcpListener,
  sync::{Notify, OnceCell, watch},
};
use tracing_subscriber::EnvFilter;

use botge_analysis::{AnalysisClient, Secret as AnalysisSecret};
use botge_app::Application;
use botge_chemistry::{ChemistryClient, Secret as ChemistrySecret};
use botge_orbital::{OrbitalClient, Secret as OrbitalSecret};
use botge_quantum::{QuantumClient, Secret};
use botge_robotics::{RoboticsClient, Secret as RoboticsSecret};

use crate::{
  discord::{DiscordAccess, Events},
  proxy::ProxyAuthenticator,
  storage::Store,
};

/// Runtime settings read once before the bot opens its database or connects to Discord.
struct Options {
  token: String,
  data: PathBuf,
  activity: Option<ActivityOptions>,
  cache: Option<Url>,
  /// Client for the optional Q# sidecar that enables `/quantum-emote`.
  quantum: Option<QuantumClient>,
  /// Client for the optional `RDKit` sidecar that enables `/react-emote`.
  chemistry: Option<ChemistryClient>,
  /// Client for the optional analysis sidecar that enables `/path-emote` and `/gauge-emote`.
  analysis: Option<AnalysisClient>,
  /// Client for the optional robotics sidecar that enables `/robot-emote`.
  robotics: Option<RoboticsClient>,
  /// Client for the optional orbital sidecar that enables `/orbit-emote`.
  orbital: Option<OrbitalClient>,
  register_commands: bool,
  prefix_compose: bool,
  health_address: SocketAddr,
}

/// Credentials and bind address for an enabled Activity API.
struct ActivityOptions {
  secret: String,
  public_key: String,
  application_id: NonZeroU64,
  address: SocketAddr,
  /// Whether the bearer-only API for the Botge companion apps is served under `/app/v1`.
  app_api: activity::AppApi,
}

impl Options {
  /// Validates environment values through a lookup that tests can supply without global state.
  ///
  /// The bot token is required. Supplying Activity credentials also requires an application
  /// ID and enables the Activity listener, which defaults to the loopback address on port 3080.
  /// Command registration, the message prefix, and the companion app API are enabled only by the
  /// literal value `true`. A non-blank `BOTGE_QUANTUM_URL` enables `/quantum-emote` and expects
  /// `BOTGE_QUANTUM_SECRET`; a URL without it only logs a warning, so the bot still starts.
  /// The lookup is borrowed so cold startup parsing shares one implementation across providers.
  ///
  /// # Errors
  ///
  /// Returns an error for a missing bot token, incomplete Activity credentials, a noncanonical
  /// application ID, invalid configured listener addresses, cache or quantum sidecar URL, or a
  /// quantum secret without a sidecar URL.
  fn read(get: &dyn Fn(&str) -> Option<String>) -> Result<Self> {
    let token = get("DISCORD_TOKEN")
      .filter(|value| !value.trim().is_empty())
      .context("DISCORD_TOKEN is required")?;
    let activity = match (
      get("DISCORD_ACTIVITY_CLIENT_SECRET"),
      get("DISCORD_ACTIVITY_PUBLIC_KEY"),
    ) {
      (None, None) => None,
      (Some(secret), Some(public_key)) if !secret.is_empty() => {
        let application_id = get("APP_ID")
          .and_then(|value| settings::discord_id(&value))
          .context("APP_ID must contain the Discord application ID")?;
        let host = get("ACTIVITY_BIND_HOST")
          .map(|host| host.parse::<IpAddr>())
          .transpose()
          .context("invalid ACTIVITY_BIND_HOST")?
          .unwrap_or(IpAddr::V4(Ipv4Addr::LOCALHOST));
        Some(ActivityOptions {
          secret,
          public_key,
          application_id,
          address: SocketAddr::new(host, 3080),
          app_api: if get("BOTGE_APP_API").as_deref() == Some("true") {
            activity::AppApi::Enabled
          } else {
            activity::AppApi::Disabled
          },
        })
      }
      _ => anyhow::bail!(
        "Activity requires both DISCORD_ACTIVITY_CLIENT_SECRET and DISCORD_ACTIVITY_PUBLIC_KEY"
      ),
    };
    Ok(Self {
      token,
      activity,
      data: get("BOTGE_DATA_DIR").map_or_else(|| PathBuf::from("data"), PathBuf::from),
      cache: get("LOCAL_CACHE_BASE")
        .map(|value| Url::parse(&value))
        .transpose()
        .context("invalid LOCAL_CACHE_BASE")?,
      quantum: quantum_client(get)?,
      chemistry: chemistry_client(get)?,
      analysis: analysis_client(get)?,
      robotics: robotics_client(get)?,
      orbital: orbital_client(get)?,
      register_commands: get("BOTGE_REGISTER_COMMANDS").as_deref() == Some("true"),
      prefix_compose: get("BOTGE_ENABLE_PREFIX_COMPOSE").as_deref() == Some("true"),
      health_address: SocketAddr::new(
        get("HEALTH_BIND_HOST")
          .map(|host| host.parse::<IpAddr>())
          .transpose()
          .context("invalid HEALTH_BIND_HOST")?
          .unwrap_or(IpAddr::V4(Ipv4Addr::LOCALHOST)),
        3081,
      ),
    })
  }
}

/// Warns at startup when a sidecar URL is set without the secret the sidecar requires, since
/// the sidecar then refuses to start and every request to it fails.
fn warn_without_secret(name: &str, missing: bool) {
  if missing {
    tracing::warn!(
      variable = name,
      message = "sidecar URL is set without its secret; the sidecar refuses to start without it"
    );
  }
}

/// Builds the quantum sidecar client when `BOTGE_QUANTUM_URL` is set and not blank.
///
/// The sidecar is optional at runtime: an offline sidecar only fails `/quantum-emote` requests.
///
/// # Errors
///
/// Returns an error for an unparsable or non-HTTP sidecar URL, a non-blank
/// `BOTGE_QUANTUM_SECRET` without a URL, or a client that cannot be built.
fn quantum_client(get: &dyn Fn(&str) -> Option<String>) -> Result<Option<QuantumClient>> {
  let secret = get("BOTGE_QUANTUM_SECRET").as_deref().and_then(Secret::new);
  let Some(url) = get("BOTGE_QUANTUM_URL").filter(|url| !url.trim().is_empty()) else {
    anyhow::ensure!(
      secret.is_none(),
      "BOTGE_QUANTUM_SECRET requires BOTGE_QUANTUM_URL"
    );
    return Ok(None);
  };
  let url = Url::parse(url.trim()).context("invalid BOTGE_QUANTUM_URL")?;
  warn_without_secret("BOTGE_QUANTUM_SECRET", secret.is_none());
  Ok(Some(
    QuantumClient::new(&url, secret).context("invalid BOTGE_QUANTUM_URL")?,
  ))
}

/// Builds the chemistry sidecar client when `BOTGE_CHEMISTRY_URL` is set and not blank.
///
/// The sidecar is optional at runtime: an offline sidecar only fails `/react-emote` requests.
///
/// # Errors
///
/// Returns an error for an unparsable or non-HTTP sidecar URL, a non-blank
/// `BOTGE_CHEMISTRY_SECRET` without a URL, or a client that cannot be built.
fn chemistry_client(get: &dyn Fn(&str) -> Option<String>) -> Result<Option<ChemistryClient>> {
  let secret = get("BOTGE_CHEMISTRY_SECRET")
    .as_deref()
    .and_then(ChemistrySecret::new);
  let Some(url) = get("BOTGE_CHEMISTRY_URL").filter(|url| !url.trim().is_empty()) else {
    anyhow::ensure!(
      secret.is_none(),
      "BOTGE_CHEMISTRY_SECRET requires BOTGE_CHEMISTRY_URL"
    );
    return Ok(None);
  };
  let url = Url::parse(url.trim()).context("invalid BOTGE_CHEMISTRY_URL")?;
  warn_without_secret("BOTGE_CHEMISTRY_SECRET", secret.is_none());
  Ok(Some(
    ChemistryClient::new(&url, secret).context("invalid BOTGE_CHEMISTRY_URL")?,
  ))
}

/// Builds the analysis sidecar client when `BOTGE_ANALYSIS_URL` is set and not blank.
///
/// The sidecar is optional at runtime: an offline sidecar only fails `/path-emote` requests.
///
/// # Errors
///
/// Returns an error for an unparsable or non-HTTP sidecar URL, a non-blank
/// `BOTGE_ANALYSIS_SECRET` without a URL, or a client that cannot be built.
fn analysis_client(get: &dyn Fn(&str) -> Option<String>) -> Result<Option<AnalysisClient>> {
  let secret = get("BOTGE_ANALYSIS_SECRET")
    .as_deref()
    .and_then(AnalysisSecret::new);
  let Some(url) = get("BOTGE_ANALYSIS_URL").filter(|url| !url.trim().is_empty()) else {
    anyhow::ensure!(
      secret.is_none(),
      "BOTGE_ANALYSIS_SECRET requires BOTGE_ANALYSIS_URL"
    );
    return Ok(None);
  };
  let url = Url::parse(url.trim()).context("invalid BOTGE_ANALYSIS_URL")?;
  warn_without_secret("BOTGE_ANALYSIS_SECRET", secret.is_none());
  Ok(Some(
    AnalysisClient::new(&url, secret).context("invalid BOTGE_ANALYSIS_URL")?,
  ))
}

/// Selects one process-wide TLS provider before any client or background task is created.
/// Builds the robotics sidecar client when `BOTGE_ROBOTICS_URL` is set and not blank.
///
/// The sidecar is optional at runtime: an offline sidecar only fails `/robot-emote` requests.
///
/// # Errors
///
/// Returns an error for an unparsable or non-HTTP sidecar URL, a non-blank
/// `BOTGE_ROBOTICS_SECRET` without a URL, or a client that cannot be built.
fn robotics_client(get: &dyn Fn(&str) -> Option<String>) -> Result<Option<RoboticsClient>> {
  let secret = get("BOTGE_ROBOTICS_SECRET")
    .as_deref()
    .and_then(RoboticsSecret::new);
  let Some(url) = get("BOTGE_ROBOTICS_URL").filter(|url| !url.trim().is_empty()) else {
    anyhow::ensure!(
      secret.is_none(),
      "BOTGE_ROBOTICS_SECRET requires BOTGE_ROBOTICS_URL"
    );
    return Ok(None);
  };
  let url = Url::parse(url.trim()).context("invalid BOTGE_ROBOTICS_URL")?;
  warn_without_secret("BOTGE_ROBOTICS_SECRET", secret.is_none());
  Ok(Some(
    RoboticsClient::new(&url, secret).context("invalid BOTGE_ROBOTICS_URL")?,
  ))
}

/// Builds the orbital sidecar client when `BOTGE_ORBITAL_URL` is set and not blank.
///
/// The sidecar is optional at runtime: an offline sidecar only fails `/orbit-emote` requests.
///
/// # Errors
///
/// Returns an error for an unparsable or non-HTTP sidecar URL, a non-blank
/// `BOTGE_ORBITAL_SECRET` without a URL, or a client that cannot be built.
fn orbital_client(get: &dyn Fn(&str) -> Option<String>) -> Result<Option<OrbitalClient>> {
  let secret = get("BOTGE_ORBITAL_SECRET")
    .as_deref()
    .and_then(OrbitalSecret::new);
  let Some(url) = get("BOTGE_ORBITAL_URL").filter(|url| !url.trim().is_empty()) else {
    anyhow::ensure!(
      secret.is_none(),
      "BOTGE_ORBITAL_SECRET requires BOTGE_ORBITAL_URL"
    );
    return Ok(None);
  };
  let url = Url::parse(url.trim()).context("invalid BOTGE_ORBITAL_URL")?;
  warn_without_secret("BOTGE_ORBITAL_SECRET", secret.is_none());
  Ok(Some(
    OrbitalClient::new(&url, secret).context("invalid BOTGE_ORBITAL_URL")?,
  ))
}

fn initialize_tls() {
  // Reqwest and voice dependencies enable different providers; feature inference is ambiguous.
  // An existing selection is preserved if initialization is called more than once.
  drop(rustls::crypto::aws_lc_rs::default_provider().install_default());
}

/// Handles maintenance flags before loading credentials; otherwise starts the bot services.
///
/// # Errors
///
/// Returns maintenance-check, environment, initialization, or service errors. Maintenance
/// commands finish before normal Discord credentials and storage are loaded.
///
/// # Panics
///
/// Panics if the Tokio runtime cannot be initialized, a tracing subscriber is already
/// installed, or version output cannot be written to standard output.
#[tokio::main]
async fn main() -> Result<()> {
  install_fatal_panic_hook();
  initialize_tls();
  let mut arguments = env::args().skip(1);
  match arguments.next().as_deref() {
    Some("--verify-database") => {
      let path = arguments
        .next()
        .context("--verify-database requires an offline backup path")?;
      return storage::verify_backup(Path::new(&path));
    }
    Some("--healthcheck") => return health::check("http://127.0.0.1:3081/readyz").await,
    Some("--version") => {
      println!("Botge {}", env!("CARGO_PKG_VERSION"));
      return Ok(());
    }
    _ => (),
  }
  tracing_subscriber::fmt()
    .with_env_filter(
      EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new("botge=info")),
    )
    .init();
  let options = Options::read(&|key| env::var(key).ok())?;
  let http = Http::new(&options.token);
  run(
    options,
    http,
    Path::new("botge.config.json"),
    shutdown_signal(),
  )
  .await
}

/// Installs fail-stop behavior for panics, including detached and blocking tasks.
///
/// Normal operation errors still propagate through `Result`. A programming panic prints
/// the standard diagnostic and exits, allowing the container restart policy to recover.
///
/// # Panics
///
/// Panics if called from a thread that is already panicking. Call only during startup.
fn install_fatal_panic_hook() {
  let previous = std::panic::take_hook();
  std::panic::set_hook(Box::new(move |info| {
    previous(info);
    #[expect(
      clippy::exit,
      reason = "A programming panic must stop the entire process, including worker tasks"
    )]
    std::process::exit(101);
  }));
}

/// Starts the gateway, Activity API, and workers. Shuts them down on a service exit or signal.
///
/// Storage, configuration, and the optional listener are initialized before spawning workers.
/// Once running, the gateway, Activity listener, and shutdown future race. The first to finish
/// determines the result, and the worker tasks are stopped before the Discord shards shut down.
/// Programming panics instead terminate the process immediately through the startup hook;
/// no graceful shutdown or rollback is attempted in that case.
///
/// # Errors
///
/// Returns an error when initialization fails or the first terminating service or shutdown
/// future fails. Changes already applied before that failure are not rolled back.
async fn run(
  options: Options,
  http: Http,
  config_path: &Path,
  shutdown: impl Future<Output = std::io::Result<()>>,
) -> Result<()> {
  std::fs::create_dir_all(&options.data).context("could not create the data directory")?;
  let store = Arc::new(Store::open(&options.data.join("botge.redb"))?);
  let config = config::Config::load(config_path)?;
  let mut application = Application::new(config.general, Arc::clone(&store))?;
  application.set_game_cache(options.cache.clone());
  let application = Arc::new(application);
  // Without sidecar URLs, `/quantum-emote`, `/react-emote`, `/path-emote`, and `/robot-emote`
  // are neither registered nor answered.
  let commands = options.quantum.into_iter().fold(
    Commands::new(Arc::clone(&application), options.cache),
    Commands::with_quantum,
  );
  let commands = options
    .chemistry
    .into_iter()
    .fold(commands, Commands::with_chemistry);
  let commands = options
    .analysis
    .into_iter()
    .fold(commands, Commands::with_analysis);
  let commands = options
    .robotics
    .into_iter()
    .fold(commands, Commands::with_robotics);
  let commands = options
    .orbital
    .into_iter()
    .fold(commands, Commands::with_orbital);
  let watch_sets = config.general.watches_seven_tv_sets();
  let voice_changed = Arc::new(Notify::new());
  let (ready, voice_ready) = watch::channel(false);
  let health_router = health::router(ready.subscribe(), Arc::clone(&application));
  let gateway_ready = ready.subscribe();
  let health_listener = TcpListener::bind(options.health_address)
    .await
    .context("could not bind health listener")?;
  let songbird = Songbird::serenity_from_config(
    VoiceConfig::default()
      .gateway_timeout(Some(Duration::from_secs(10)))
      .driver_timeout(Some(Duration::from_secs(10))),
  );
  let members = discord::MemberCache::default();
  let mut discord = ClientBuilder::new_with_http(http, gateway_intents(options.prefix_compose))
    .activity(discord::presence())
    .event_handler(Events {
      ready,
      commands: CommandHandler(commands),
      register_commands: options.register_commands,
      registration: OnceCell::new(),
      voice_changed: Arc::clone(&voice_changed),
      members: members.clone(),
    })
    .register_songbird_with(Arc::clone(&songbird))
    .await?;
  let http = Arc::clone(&discord.http);
  let api = activity_server(
    options.activity,
    &http,
    discord::Gateway {
      cache: Arc::clone(&discord.cache),
      ready: gateway_ready,
      members,
    },
    Arc::clone(&application),
    Arc::clone(&voice_changed),
  )
  .await?;
  let shards = Arc::clone(&discord.shard_manager);
  let set_worker = watch_sets.then(|| tokio::spawn(Arc::clone(&application).watch_sets()));
  let voice_worker = tokio::spawn(voice::reconcile(
    application,
    songbird,
    http,
    voice_changed,
    voice_ready,
  ));

  let result = tokio::select! {
      result = discord.start() => result.context("Discord gateway stopped"),
      result = serve_activity(api) => result.context("Activity API stopped"),
      result = axum::serve(health_listener, health_router) => result.context("Health listener stopped"),
      result = shutdown => result.context("could not listen for shutdown"),
  };
  abort_workers(&voice_worker, set_worker.as_ref());
  shards.shutdown_all().await;
  result
}

/// Requests cancellation before the Discord gateway is shut down.
///
/// Cancellation is immediate to request; the runtime drops each task at its next suspension.
fn abort_workers(voice: &tokio::task::JoinHandle<()>, sets: Option<&tokio::task::JoinHandle<()>>) {
  voice.abort();
  if let Some(sets) = sets {
    sets.abort();
  }
}

/// Requests message content only when the operator enables prefix commands.
///
/// The privileged members intent keeps the gateway cache's member records current for Activity
/// permission checks; the Developer Portal must enable it or Discord refuses the connection.
fn gateway_intents(prefix_compose: bool) -> GatewayIntents {
  let intents =
    GatewayIntents::GUILDS | GatewayIntents::GUILD_MEMBERS | GatewayIntents::GUILD_VOICE_STATES;
  if prefix_compose {
    intents
      | GatewayIntents::GUILD_MESSAGES
      | GatewayIntents::DIRECT_MESSAGES
      | GatewayIntents::MESSAGE_CONTENT
  } else {
    intents
  }
}

/// Binds the Activity listener when configured and returns it with the router.
///
/// An enabled listener needs a valid proxy key and the bot's Discord identity. Configuration,
/// identity lookup, or bind failures abort startup rather than silently disabling the API.
///
/// # Errors
///
/// Returns an error for an invalid proxy key, unavailable bot identity, failed HTTP client
/// initialization, or a listener bind failure. Disabled Activity configuration returns `Ok(None)`.
async fn activity_server(
  options: Option<ActivityOptions>,
  http: &Arc<Http>,
  gateway: discord::Gateway,
  application: Arc<Application>,
  voice_changed: Arc<Notify>,
) -> Result<Option<(TcpListener, axum::Router)>> {
  let Some(options) = options else {
    return Ok(None);
  };
  let app_api = options.app_api;
  let proxy = ProxyAuthenticator::new(&options.public_key)?;
  let bot_user = http.get_current_user().await?.id;
  let access = DiscordAccess::new(
    discord::OAuthClient {
      application_id: options.application_id,
      secret: options.secret,
    },
    bot_user,
    Arc::clone(http),
    gateway,
  )?;
  let listener = TcpListener::bind(options.address).await?;
  Ok(Some((
    listener,
    activity::router(application, voice_changed, proxy, access, app_api),
  )))
}

/// Keeps the Activity branch pending when disabled so it cannot end the bot's service loop.
///
/// # Errors
///
/// Returns an error if the bound address cannot be read or the HTTP listener fails.
/// The disabled branch remains pending until its caller cancels it.
async fn serve_activity(api: Option<(TcpListener, axum::Router)>) -> std::io::Result<()> {
  let Some((listener, router)) = api else {
    return std::future::pending().await;
  };
  tracing::info!(address = %listener.local_addr()?, message = "Activity API listening");
  axum::serve(listener, router).await
}

/// Waits for Ctrl-C or, on Unix, the termination signal sent by container runtimes.
///
/// # Errors
///
/// Returns an error if platform signal handlers cannot be installed or Ctrl-C listening fails.
async fn shutdown_signal() -> std::io::Result<()> {
  #[cfg(unix)]
  {
    use tokio::signal::unix::{SignalKind, signal};
    let mut terminate = signal(SignalKind::terminate())?;
    tokio::select! {
        result = tokio::signal::ctrl_c() => result,
        _ = terminate.recv() => Ok(()),
    }
  }
  #[cfg(not(unix))]
  tokio::signal::ctrl_c().await
}

/// Forwards gateway callbacks to slash, component, modal, and prefix commands.
#[derive(Debug)]
struct CommandHandler(Commands);

impl discord::InteractionHandler for CommandHandler {
  async fn register(&self, http: &Http) -> Result<()> {
    self.0.register(http).await
  }

  async fn respond(&self, http: &Http, command: CommandInteraction) -> Result<()> {
    self.0.respond(http, command).await
  }

  async fn autocomplete(&self, http: &Http, command: CommandInteraction) -> Result<()> {
    self.0.autocomplete(http, command).await
  }

  async fn component(&self, http: &Http, button: ComponentInteraction) -> Result<()> {
    self.0.component(http, button).await
  }

  async fn modal(&self, http: &Http, modal: ModalInteraction) -> Result<()> {
    self.0.modal(http, modal).await
  }

  async fn respond_message(&self, http: &Http, message: &Message) -> Result<()> {
    self.0.respond_message(http, message).await
  }
}

#[cfg(test)]
mod tests;
