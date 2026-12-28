//! Unit tests for `botge_tui::config`.
#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::assertions_on_result_states,
  clippy::create_dir,
  reason = "unit tests assert errors, panics, and temp directory edge cases directly"
)]

use std::fs;

use anyhow::Result;
use clap::Parser as _;
use tempfile::tempdir;

use super::{
  AppPaths, Cli, Command, ConfigAction, FileConfig, GraphicsPreference, ResolvedConfig,
  load_file_config, normalize_api_base_url, save_file_config, set_config_key, validate_snowflake,
  write_private_atomic,
};

#[test]
fn normalizes_and_rejects_api_base_urls() -> Result<()> {
  assert_eq!(
    normalize_api_base_url("https://botge.example.com///")?,
    "https://botge.example.com"
  );
  assert_eq!(
    normalize_api_base_url("http://127.0.0.1:3080/")?,
    "http://127.0.0.1:3080"
  );
  assert_eq!(
    normalize_api_base_url("http://localhost:3080")?,
    "http://localhost:3080"
  );
  assert_eq!(
    normalize_api_base_url("http://[::1]:3080/")?,
    "http://[::1]:3080"
  );
  for bad in [
    "",
    "not a url",
    "http://botge.example.com",
    "ftp://botge.example.com",
    "https://user:pass@botge.example.com",
    "https://user@botge.example.com",
    "https://:pass@botge.example.com",
    "https://botge.example.com?x=1",
    "https://botge.example.com#frag",
  ] {
    assert!(
      normalize_api_base_url(bad).is_err(),
      "expected error for {bad}"
    );
  }
  Ok(())
}

#[test]
fn validates_discord_snowflakes() -> Result<()> {
  assert_eq!(
    validate_snowflake(" 12345678901234567 ", "app ID")?,
    "12345678901234567"
  );
  assert_eq!(
    validate_snowflake("12345678901234567890", "app ID")?,
    "12345678901234567890"
  );
  for bad in ["", "123", "123456789012345678901", "1234567890123456a"] {
    assert!(
      validate_snowflake(bad, "app ID").is_err(),
      "expected error for {bad}"
    );
  }
  Ok(())
}

#[test]
fn loads_saves_and_updates_file_config() -> Result<()> {
  let dir = tempdir()?;
  let path = dir.path().join("nested").join("config.toml");
  assert_eq!(load_file_config(&path)?, FileConfig::default());

  let mut cfg = FileConfig::default();
  set_config_key(&mut cfg, "api_base_url", "https://botge.example.com/")?;
  set_config_key(&mut cfg, "discord_application_id", "123456789012345678")?;
  set_config_key(&mut cfg, "redirect_port", "4317")?;
  set_config_key(&mut cfg, "last_guild_id", "222222222222222222")?;
  set_config_key(&mut cfg, "graphics", "sixel")?;
  set_config_key(&mut cfg, "animations", "false")?;
  save_file_config(&path, &cfg)?;
  assert_eq!(load_file_config(&path)?, cfg);

  #[cfg(unix)]
  {
    use std::os::unix::fs::PermissionsExt as _;
    let mode = fs::metadata(&path)?.permissions().mode() & 0o777;
    assert_eq!(mode, 0o600)
  };

  set_config_key(&mut cfg, "redirect_port", "none")?;
  set_config_key(&mut cfg, "redirect_port", "")?;
  set_config_key(&mut cfg, "last_guild_id", "none")?;
  set_config_key(&mut cfg, "last_guild_id", "")?;
  set_config_key(&mut cfg, "graphics", "auto")?;
  set_config_key(&mut cfg, "graphics", "kitty")?;
  set_config_key(&mut cfg, "graphics", "halfblocks")?;
  set_config_key(&mut cfg, "graphics", "none")?;
  set_config_key(&mut cfg, "animations", "false")?;
  set_config_key(&mut cfg, "animations", "yes")?;
  assert_eq!(cfg.redirect_port, None);
  assert_eq!(cfg.last_guild_id, None);
  assert_eq!(cfg.graphics, GraphicsPreference::None);
  assert!(cfg.animations);

  let resolved_with_guild = ResolvedConfig::from_parts(
    &FileConfig {
      api_base_url: "https://botge.example.com".to_owned(),
      discord_application_id: "123456789012345678".to_owned(),
      last_guild_id: Some("111111111111111111".to_owned()),
      ..FileConfig::default()
    },
    &Cli::try_parse_from(["botge-tui"])?,
    AppPaths::resolve(Some(&path))?,
  )?;
  assert_eq!(
    resolved_with_guild.guild_id.as_deref(),
    Some("111111111111111111")
  );
  let no_guild = ResolvedConfig::from_parts(
    &FileConfig {
      api_base_url: "https://botge.example.com".to_owned(),
      discord_application_id: "123456789012345678".to_owned(),
      redirect_port: Some(4317),
      last_guild_id: Some("   ".to_owned()),
      animations: false,
      ..FileConfig::default()
    },
    &Cli::try_parse_from(["botge-tui"])?,
    AppPaths::resolve(Some(&path))?,
  )?;
  assert_eq!(no_guild.guild_id, None);
  assert_eq!(no_guild.redirect_port, Some(4317));
  assert!(!no_guild.animations);
  assert_eq!(
    AppPaths::resolve(Some(std::path::Path::new("botge.toml")))?.config_dir,
    std::path::PathBuf::from(".")
  );
  // Writing to an existing directory fails cleanly without leaving a temp file behind.
  let existing_dir = dir.path().join("cannot_replace");
  fs::create_dir(&existing_dir)?;
  assert!(write_private_atomic(&existing_dir, b"x").is_err());

  assert!(set_config_key(&mut cfg, "redirect_port", "0").is_err());
  assert!(set_config_key(&mut cfg, "redirect_port", "abc").is_err());
  assert!(set_config_key(&mut cfg, "graphics", "ascii").is_err());
  assert!(set_config_key(&mut cfg, "animations", "maybe").is_err());
  assert!(set_config_key(&mut cfg, "unknown", "val").is_err());

  fs::write(&path, "not valid = [ toml")?;
  assert!(load_file_config(&path).is_err());

  let bad_dir = dir.path().join("as_dir");
  fs::create_dir(&bad_dir)?;
  assert!(load_file_config(&bad_dir).is_err());
  assert!(write_private_atomic(&dir.path().join("ok.toml"), b"x").is_ok());
  Ok(())
}

#[test]
fn resolves_cli_and_paths() -> Result<()> {
  let dir = tempdir()?;
  let cfg_path = dir.path().join("botge.toml");
  let paths = AppPaths::resolve(Some(&cfg_path))?;
  assert_eq!(paths.config_file, cfg_path);
  let default_paths = AppPaths::resolve(None)?;
  assert!(default_paths.config_file.ends_with("config.toml"));

  let cli = Cli::try_parse_from([
    "botge-tui",
    "--api-base-url",
    "https://botge.example.com/",
    "--discord-app-id",
    "123456789012345678",
    "--redirect-port",
    "4317",
    "--graphics",
    "kitty",
    "--no-animation",
    "--token",
    "  secret-tok  ",
    "--guild",
    "111111111111111111",
    "login",
    "--headless",
  ])?;
  assert_eq!(cli.command, Some(Command::Login { headless: true }));
  let resolved = ResolvedConfig::from_parts(&FileConfig::default(), &cli, paths.clone())?;
  assert_eq!(resolved.api_base_url, "https://botge.example.com");
  assert_eq!(resolved.graphics, GraphicsPreference::Kitty);
  assert!(!resolved.animations);
  assert_eq!(resolved.token_override.as_deref(), Some("secret-tok"));
  assert_eq!(
    resolved.keyring_account(),
    "https://botge.example.com:123456789012345678"
  );

  let bad_port_cli = Cli::try_parse_from([
    "botge-tui",
    "--api-base-url",
    "https://botge.example.com",
    "--discord-app-id",
    "123456789012345678",
    "--redirect-port",
    "0",
  ])?;
  assert!(ResolvedConfig::from_parts(&FileConfig::default(), &bad_port_cli, paths).is_err());

  let cfg_cli = Cli::try_parse_from([
    "botge-tui",
    "config",
    "init",
    "--api-base-url",
    "https://botge.example.com",
    "--discord-app-id",
    "123456789012345678",
  ])?;
  assert!(matches!(
    cfg_cli.command,
    Some(Command::Config {
      action: ConfigAction::Init { .. }
    })
  ));
  Ok(())
}
