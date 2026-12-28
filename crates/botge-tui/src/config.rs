//! CLI arguments, XDG paths, and validated configuration for `botge-tui`.

use std::{
  env, fs,
  io::Write as _,
  path::{Path, PathBuf},
};

use anyhow::{Context as _, Result, bail, ensure};
use clap::{Parser, Subcommand, ValueEnum};
use directories::ProjectDirs;
use serde::{Deserialize, Serialize};
use url::Url;

/// Loopback callback path registered for desktop `OAuth2` PKCE sign-in.
pub const DEFAULT_REDIRECT_PATH: &str = "/callback";

/// Reverse-DNS qualifier used with `directories::ProjectDirs`.
const APP_QUALIFIER: &str = "org";
/// Organization segment used with `directories::ProjectDirs`.
const APP_ORG: &str = "MrewyOrg";
/// Application segment used with `directories::ProjectDirs`.
const APP_NAME: &str = "botge-tui";
/// Configuration filename inside the config directory.
const CONFIG_FILE_NAME: &str = "config.toml";
/// Default maximum on-disk media cache budget in bytes (64 MiB).
pub const DEFAULT_CACHE_LIMIT_BYTES: u64 = 64 * 1024 * 1024;
/// Minimum length of a Discord snowflake application ID.
const MIN_SNOWFLAKE_LEN: usize = 17;
/// Maximum length of a Discord snowflake application ID.
const MAX_SNOWFLAKE_LEN: usize = 20;

/// User preference for terminal emote rendering.
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize, ValueEnum)]
#[serde(rename_all = "lowercase")]
pub enum GraphicsPreference {
  /// Automatically detect Kitty, Sixel, or Unicode half-block support.
  #[default]
  Auto,
  /// Emit Kitty graphics protocol escape sequences.
  Kitty,
  /// Emit Sixel graphics escape sequences.
  Sixel,
  /// Render using native 24-bit Unicode half-block cells.
  Halfblocks,
  /// Disable image rendering and display metadata only.
  None,
}

/// Top-level command-line interface for `botge-tui`.
#[derive(Debug, Parser)]
#[command(
  name = "botge-tui",
  version,
  about = "Terminal client for Botge's /app/v1 companion API and 7TV discovery"
)]
pub struct Cli {
  /// Path to the TOML configuration file.
  #[arg(long, env = "BOTGE_TUI_CONFIG", global = true)]
  pub config: Option<PathBuf>,

  /// Base URL of the deployed Botge server (for example `https://botge.example.com`).
  #[arg(long, env = "BOTGE_TUI_API_URL", global = true)]
  pub api_base_url: Option<String>,

  /// Discord application ID configured as a Public Client.
  #[arg(long, env = "BOTGE_TUI_DISCORD_APP_ID", global = true)]
  pub discord_app_id: Option<String>,

  /// Optional fixed loopback port for the OAuth callback listener.
  #[arg(long, env = "BOTGE_TUI_REDIRECT_PORT", global = true)]
  pub redirect_port: Option<u16>,

  /// Terminal image protocol override.
  #[arg(long, env = "BOTGE_TUI_GRAPHICS", value_enum, global = true)]
  pub graphics: Option<GraphicsPreference>,

  /// Render only the first frame of animated emotes.
  #[arg(long, env = "BOTGE_TUI_NO_ANIMATION", global = true)]
  pub no_animation: bool,

  /// Ephemeral Discord OAuth bearer token (never persisted to disk).
  #[arg(long, env = "BOTGE_TUI_TOKEN", global = true)]
  pub token: Option<String>,

  /// Initial guild ID to open instead of the last selected guild.
  #[arg(long, env = "BOTGE_TUI_GUILD", global = true)]
  pub guild: Option<String>,

  /// Optional subcommand. When omitted, launches the interactive TUI.
  #[command(subcommand)]
  pub command: Option<Command>,
}

/// Subcommands supported by `botge-tui`.
#[derive(Clone, Debug, Eq, PartialEq, Subcommand)]
pub enum Command {
  /// Sign in with Discord `OAuth2` PKCE and store the token.
  Login {
    /// Print the authorization URL and accept a pasted redirect URL instead of opening a browser.
    #[arg(long)]
    headless: bool,
  },
  /// Revoke and clear the stored Discord OAuth token.
  Logout,
  /// Inspect, initialize, or update the local configuration file.
  Config {
    /// Configuration operation to perform.
    #[command(subcommand)]
    action: ConfigAction,
  },
}

/// Operations under `botge-tui config`.
#[derive(Clone, Debug, Eq, PartialEq, Subcommand)]
pub enum ConfigAction {
  /// Print the resolved configuration and file paths.
  Show,
  /// Write a configuration file with the supplied API URL and Discord application ID.
  Init {
    /// Base URL of the deployed Botge server.
    #[arg(long)]
    api_base_url: String,
    /// Discord application ID configured as a Public Client.
    #[arg(long)]
    discord_app_id: String,
    /// Optional fixed loopback port for the OAuth callback listener.
    #[arg(long)]
    redirect_port: Option<u16>,
  },
  /// Update a single configuration key in `config.toml`.
  Set {
    /// Key name (`api_base_url`, `discord_application_id`, `redirect_port`, `last_guild_id`, `graphics`, or `animations`).
    key: String,
    /// New value to persist. Use `none` to clear optional values.
    value: String,
  },
}

/// Configuration persisted in `config.toml`. Never stores OAuth tokens.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(default)]
pub struct FileConfig {
  /// Base URL of the Botge instance.
  pub api_base_url: String,
  /// Discord application ID configured as a Public Client.
  pub discord_application_id: String,
  /// Optional pinned loopback port for OAuth callbacks.
  pub redirect_port: Option<u16>,
  /// Last guild selected in the server switcher.
  pub last_guild_id: Option<String>,
  /// Preferred terminal graphics protocol.
  pub graphics: GraphicsPreference,
  /// Whether animated emotes advance beyond their first frame.
  pub animations: bool,
}

impl Default for FileConfig {
  fn default() -> Self {
    Self {
      api_base_url: String::new(),
      discord_application_id: String::new(),
      redirect_port: None,
      last_guild_id: None,
      graphics: GraphicsPreference::Auto,
      animations: true,
    }
  }
}

/// Runtime paths for configuration and caches.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AppPaths {
  /// Path to `config.toml`.
  pub config_file: PathBuf,
  /// Directory containing `config.toml` and optional fallback `tokens.json`.
  pub config_dir: PathBuf,
  /// Directory storing cached catalog snapshots and emote media.
  pub cache_dir: PathBuf,
}

impl AppPaths {
  /// Resolves OS-standard paths, honoring an explicit `--config` path when provided.
  ///
  /// # Errors
  ///
  /// Returns an error if the platform has no home/config directory and no override was passed.
  pub fn resolve(config_override: Option<&Path>) -> Result<Self> {
    let project = ProjectDirs::from(APP_QUALIFIER, APP_ORG, APP_NAME);
    let cache_dir = project
      .as_ref()
      .map(|dirs| dirs.cache_dir().to_path_buf())
      .or_else(|| env::var_os("XDG_CACHE_HOME").map(|dir| PathBuf::from(dir).join(APP_NAME)))
      .or_else(|| env::var_os("HOME").map(|dir| PathBuf::from(dir).join(".cache").join(APP_NAME)))
      .unwrap_or_else(|| env::temp_dir().join(APP_NAME));

    let (config_dir, config_file) = if let Some(path) = config_override {
      let parent = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
      (parent, path.to_path_buf())
    } else if let Some(dirs) = project {
      let dir = dirs.config_dir().to_path_buf();
      let file = dir.join(CONFIG_FILE_NAME);
      (dir, file)
    } else {
      bail!("Could not determine the configuration directory; pass --config <PATH>.");
    };

    Ok(Self {
      config_file,
      config_dir,
      cache_dir,
    })
  }
}

/// Validated runtime configuration merged from `config.toml`, env vars, and CLI flags.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedConfig {
  /// Normalized Botge API base URL without a trailing slash.
  pub api_base_url: String,
  /// Validated Discord application ID.
  pub discord_application_id: String,
  /// Optional fixed loopback port for OAuth callbacks.
  pub redirect_port: Option<u16>,
  /// Guild ID to select on startup.
  pub guild_id: Option<String>,
  /// Terminal graphics protocol preference.
  pub graphics: GraphicsPreference,
  /// Whether animated emotes play beyond their first frame.
  pub animations: bool,
  /// Ephemeral bearer token override (never serialized).
  pub token_override: Option<String>,
  /// Resolved file and cache locations.
  pub paths: AppPaths,
}

impl ResolvedConfig {
  /// Returns the normalized keyring account identifier for this deployment.
  #[must_use]
  pub fn keyring_account(&self) -> String {
    format!("{}:{}", self.api_base_url, self.discord_application_id)
  }

  /// Resolves a file config merged with CLI/environment overrides.
  ///
  /// # Errors
  ///
  /// Returns an error if the merged API URL, Discord application ID, redirect port, or guild ID
  /// is missing or invalid.
  pub fn from_parts(file: &FileConfig, cli: &Cli, paths: AppPaths) -> Result<Self> {
    let raw_url = cli.api_base_url.as_deref().unwrap_or(&file.api_base_url);
    let api_base_url = normalize_api_base_url(raw_url)?;
    let raw_app_id = cli
      .discord_app_id
      .as_deref()
      .unwrap_or(&file.discord_application_id);
    let discord_application_id = validate_snowflake(raw_app_id, "Discord application ID")?;
    let redirect_port = cli.redirect_port.or(file.redirect_port);
    if let Some(port) = redirect_port {
      ensure!(port > 0, "Redirect port must be between 1 and 65535.");
    }
    let guild_id = match cli.guild.as_deref().or(file.last_guild_id.as_deref()) {
      Some(raw) if !raw.trim().is_empty() => Some(validate_snowflake(raw, "guild ID")?),
      _ => None,
    };
    let graphics = cli.graphics.unwrap_or(file.graphics);
    let animations = file.animations && !cli.no_animation;
    let token_override = cli
      .token
      .as_deref()
      .map(str::trim)
      .filter(|value| !value.is_empty())
      .map(str::to_owned);

    Ok(Self {
      api_base_url,
      discord_application_id,
      redirect_port,
      guild_id,
      graphics,
      animations,
      token_override,
      paths,
    })
  }
}

/// Validates and normalizes the Botge API base URL.
///
/// Requires `https://`, except loopback hosts (`127.0.0.1`, `localhost`, `::1`) which also allow
/// `http://` for local development and loopback testing.
///
/// # Errors
///
/// Returns an error when the URL is empty, malformed, uses a disallowed scheme, contains
/// credentials, or carries query/fragment components.
pub fn normalize_api_base_url(raw: &str) -> Result<String> {
  let trimmed = raw.trim();
  ensure!(
    !trimmed.is_empty(),
    "Botge API base URL is required. Run `botge-tui config init --api-base-url <URL> --discord-app-id <ID>` or pass --api-base-url."
  );
  let url = Url::parse(trimmed).context("Invalid Botge API base URL")?;
  ensure!(
    url.username().is_empty() && url.password().is_none(),
    "Botge API base URL must not contain credentials."
  );
  ensure!(
    url.query().is_none() && url.fragment().is_none(),
    "Botge API base URL must not include a query string or fragment."
  );
  let host = url
    .host_str()
    .context("Botge API base URL is missing a host")?;
  let is_loopback = matches!(host, "127.0.0.1" | "localhost" | "[::1]" | "::1");
  match url.scheme() {
    "https" => {}
    "http" if is_loopback => {}
    other => {
      bail!("Botge API base URL must use https:// (or http:// on loopback); got `{other}://`.");
    }
  }
  let mut normalized = url.to_string();
  while normalized.ends_with('/') {
    normalized.pop();
  }
  Ok(normalized)
}

/// Validates a Discord numeric snowflake string (`17..=20` ASCII digits).
///
/// # Errors
///
/// Returns an error when the value is empty, has the wrong length, or contains non-digits.
pub fn validate_snowflake(raw: &str, label: &str) -> Result<String> {
  let trimmed = raw.trim();
  ensure!(
    !trimmed.is_empty(),
    "{label} is required. Run `botge-tui config init --api-base-url <URL> --discord-app-id <ID>` or pass --discord-app-id."
  );
  let valid_len = (MIN_SNOWFLAKE_LEN..=MAX_SNOWFLAKE_LEN).contains(&trimmed.len());
  let all_digits = trimmed.bytes().all(|byte| byte.is_ascii_digit());
  ensure!(
    valid_len && all_digits,
    "Invalid {label}: expected {MIN_SNOWFLAKE_LEN}-{MAX_SNOWFLAKE_LEN} ASCII digits."
  );
  Ok(trimmed.to_owned())
}

/// Loads `config.toml` if present, or returns defaults when the file does not exist yet.
///
/// # Errors
///
/// Returns an error if reading or parsing an existing config file fails.
pub fn load_file_config(path: &Path) -> Result<FileConfig> {
  match fs::read_to_string(path) {
    Ok(contents) => toml::from_str(&contents)
      .with_context(|| format!("Failed to parse configuration at {}", path.display())),
    Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(FileConfig::default()),
    Err(error) => {
      Err(error).with_context(|| format!("Failed to read configuration at {}", path.display()))
    }
  }
}

/// Persists `config.toml` atomically with owner-only permissions (`0600`) on Unix.
///
/// # Errors
///
/// Returns an error if creating parent directories, serializing TOML, writing the temp file,
/// setting permissions, or renaming the file fails.
pub fn save_file_config(path: &Path, config: &FileConfig) -> Result<()> {
  let body = toml::to_string_pretty(config).context("Failed to serialize configuration TOML")?;
  write_private_atomic(path, body.as_bytes())
}

/// Updates a single key on `config` from string input.
///
/// # Errors
///
/// Returns an error for unknown keys or invalid values.
pub fn set_config_key(config: &mut FileConfig, key: &str, value: &str) -> Result<()> {
  let trimmed = value.trim();
  match key {
    "api_base_url" => config.api_base_url = normalize_api_base_url(trimmed)?,
    "discord_application_id" => {
      config.discord_application_id = validate_snowflake(trimmed, "Discord application ID")?;
    }
    "redirect_port" => {
      if trimmed.eq_ignore_ascii_case("none") || trimmed.is_empty() {
        config.redirect_port = None;
      } else {
        let port: u16 = trimmed
          .parse()
          .context("redirect_port must be a number between 1 and 65535 or `none`")?;
        ensure!(port > 0, "redirect_port must be between 1 and 65535.");
        config.redirect_port = Some(port);
      }
    }
    "last_guild_id" => {
      if trimmed.eq_ignore_ascii_case("none") || trimmed.is_empty() {
        config.last_guild_id = None;
      } else {
        config.last_guild_id = Some(validate_snowflake(trimmed, "guild ID")?);
      }
    }
    "graphics" => {
      config.graphics = match trimmed.to_ascii_lowercase().as_str() {
        "auto" => GraphicsPreference::Auto,
        "kitty" => GraphicsPreference::Kitty,
        "sixel" => GraphicsPreference::Sixel,
        "halfblocks" => GraphicsPreference::Halfblocks,
        "none" => GraphicsPreference::None,
        other => bail!(
          "Invalid graphics value `{other}`; expected auto, kitty, sixel, halfblocks, or none."
        ),
      };
    }
    "animations" => {
      config.animations = match trimmed.to_ascii_lowercase().as_str() {
        "true" | "1" | "on" | "yes" => true,
        "false" | "0" | "off" | "no" => false,
        other => bail!("Invalid animations value `{other}`; expected true or false."),
      };
    }
    other => bail!("Unknown configuration key `{other}`."),
  }
  Ok(())
}

/// Writes bytes atomically to `path` with mode `0600` on Unix.
///
/// # Errors
///
/// Returns an error if creating the directory, creating the temp file, applying permissions,
/// writing contents, or renaming fails.
pub fn write_private_atomic(path: &Path, bytes: &[u8]) -> Result<()> {
  let parent = path
    .parent()
    .filter(|dir| !dir.as_os_str().is_empty())
    .unwrap_or_else(|| Path::new("."));
  fs::create_dir_all(parent)
    .with_context(|| format!("Failed to create directory {}", parent.display()))?;
  let file_name = path
    .file_name()
    .and_then(|name| name.to_str())
    .unwrap_or("file");
  let tmp_path = parent.join(format!(".{file_name}.tmp-{}", std::process::id()));

  let mut options = fs::OpenOptions::new();
  options.write(true).create(true).truncate(true);
  #[cfg(unix)]
  {
    use std::os::unix::fs::OpenOptionsExt as _;
    options.mode(0o600)
  };
  let mut file = options
    .open(&tmp_path)
    .with_context(|| format!("Failed to create temp file {}", tmp_path.display()))?;
  let write_result = file.write_all(bytes).and_then(|()| file.sync_all());
  drop(file);
  if let Err(error) = write_result {
    drop(fs::remove_file(&tmp_path));
    return Err(error).with_context(|| format!("Failed to write {}", tmp_path.display()));
  }
  #[cfg(unix)]
  {
    use std::os::unix::fs::PermissionsExt as _;
    fs::set_permissions(&tmp_path, fs::Permissions::from_mode(0o600))
      .with_context(|| format!("Failed to chmod {}", tmp_path.display()))?
  };
  fs::rename(&tmp_path, path).with_context(|| format!("Failed to replace {}", path.display()))?;
  Ok(())
}

#[cfg(test)]
mod tests;
