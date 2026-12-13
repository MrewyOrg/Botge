//! Exercises command replies, autocomplete, and registration through local Discord and media fixtures.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture failures and assertion panics describe test failures"
)]

use anyhow::Context as _;
use serde_json::json;
use serenity::all::Message;

use super::*;

#[tokio::test]
async fn returns_friendly_errors_for_missing_and_ambiguous_input() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Arc::new(crate::storage::Store::open(
    &directory.path().join("botge.redb"),
  )?);
  let emotes = Arc::new(Application::new(
    botge_domain::providers::Providers::default(),
    store,
  )?);
  let commands = Commands::new(emotes, None);
  assert!(
    commands
      .shortcuts_answer(&[], None)
      .await?
      .contains("No unique")
  );
  let unknown = serde_json::from_value(json!({
    "id":"9", "application_id":"42", "type":2,
    "data":{"id":"7", "name":"emote-compose", "type":1},
    "channel_id":"42", "token":"fixture", "version":1,
    "locale":"en-US", "entitlements":[], "attachment_size_limit":10_485_760,
    "user":crate::tests::user("3")
  }))?;
  commands.respond(&Http::new("unused"), unknown).await?;
  Ok(())
}

#[tokio::test]
#[expect(
  clippy::too_many_lines,
  reason = "Keep the sequential fixture setup, actions, and assertions in one scenario"
)]
async fn sends_provider_variants_and_compositions_and_rejects_concurrent_rendering() -> Result<()> {
  use axum::{
    Json, Router,
    body::Bytes,
    http::StatusCode,
    routing::{get, patch, post},
  };
  let pixel = crate::tests::png_pixel()?;
  let (replies, mut sent) = tokio::sync::mpsc::unbounded_channel();
  let prefix_replies = replies.clone();
  let discovered_id = "01234567890123456789012345";
  let server = crate::tests::TestServer::start(
    Router::new()
      .route(
        "/api/v10/channels/2/messages",
        post(move |body: Bytes| async move {
          drop(prefix_replies.send(body));
          Json(Message::default())
        }),
      )
      .route(
        "/api/v10/interactions/9/fixture/callback",
        post(|| async { StatusCode::NO_CONTENT }),
      )
      .route(
        "/api/v10/webhooks/42/fixture/messages/@original",
        patch(move |body: Bytes| async move {
          drop(replies.send(body));
          Json(Message::default())
        }),
      )
      .route("/7tv/emote/{id}/2x.png", get(move || async move { pixel }))
      .route(
        "/v3/emotes/{id}",
        get(move || async move {
          Json(
            json!({"id":discovered_id,"name":"Discovery","animated":false,"flags":256,
                    "listed":true,"host":{"files":[{"name":"2x.png"}]}}),
          )
        }),
      ),
  )
  .await?;
  let directory = tempfile::tempdir()?;
  let store = Arc::new(crate::storage::Store::open(
    &directory.path().join("botge.redb"),
  )?);
  let guild = NonZeroU64::MIN;
  store.add_emote(
    botge_storage::CatalogEditor::system(guild),
    botge_test_support::example("Wave", "1"),
  )?;
  store.save_emote_border(guild, Some(0x00ff_7700))?;
  let mut emotes = Application::new(
    botge_domain::providers::Providers {
      seven_added: true,
      ..Default::default()
    },
    Arc::clone(&store),
  )?;
  emotes.use_provider_fixture(server.origin.clone());
  let commands = Commands::new(Arc::new(emotes), Some(server.origin.clone()));
  let fit = botge_app::Fit::Natural;
  // Hold the permit directly to make the busy checks independent of render timing.
  let busy = commands.application.reserve_render_fixture().await?;
  assert!(
    matches!(commands.compose("Wave", Some(guild), None, None, fit).await?, Answer::Text(message) if message.contains("rendering"))
  );
  drop(busy);
  assert!(
    matches!(commands.compose("Wave", Some(guild), None, None, fit).await?, Answer::Image(image) if image.filename == "emote.png")
  );
  assert!(
    matches!(commands.compose("Wave Wave", Some(guild), None, Some(4), fit).await?, Answer::Image(image) if image.filename == "emotes.png")
  );
  assert!(
    matches!(commands.compose("Wave Wave", Some(guild), None, None, botge_app::Fit::Stretch).await?, Answer::Image(image) if image.filename == "emotes.png")
  );
  assert!(
    matches!(commands.compose("Wave", Some(guild), Some(guild), None, fit).await?,
            Answer::Image(image) if crate::tests::png_dimensions(&image.bytes)? == (9, 9))
  );
  assert!(matches!(
      commands.compose(&format!("Wave 7tv:{discovered_id}"), Some(guild), None, None, fit).await?,
      Answer::Image(image) if crate::tests::png_dimensions(&image.bytes)? == (1, 1)
  ));
  // Exercise prefix and slash adapters with the same guild and a distinct user's saved border.
  store.save_emote_border(
    NonZeroU64::new(3).ok_or_else(|| anyhow::anyhow!("invalid fixture ID"))?,
    Some(0x0011_2233),
  )?;
  let mut user = serde_json::to_value(serenity::all::User::default())?;
  user
    .as_object_mut()
    .ok_or_else(|| anyhow::anyhow!("invalid fixture user"))?
    .extend([("id".into(), json!("3")), ("bot".into(), json!(false))]);
  let mut message = serde_json::to_value(Message::default())?;
  message
    .as_object_mut()
    .ok_or_else(|| anyhow::anyhow!("invalid fixture message"))?
    .extend([
      ("id".into(), json!("10")),
      ("channel_id".into(), json!("2")),
      ("guild_id".into(), json!("1")),
      ("author".into(), user.clone()),
      ("content".into(), json!("+Wave")),
    ]);
  let http = crate::tests::http_for(&server);
  commands
    .respond_message(&http, &serde_json::from_value(message)?)
    .await?;
  let body = sent.try_recv()?;
  let png = body
    .windows(8)
    .position(|bytes| bytes == b"\x89PNG\r\n\x1a\n")
    .ok_or_else(|| anyhow::anyhow!("missing bordered attachment"))?;
  assert_eq!(
    crate::tests::png_dimensions(body.get(png..).context("missing PNG data")?)?,
    (9, 9)
  );
  let shortcut_interaction = json!({
    "id":"9", "application_id":"42", "guild_id":"1", "channel_id":"2",
    "token":"fixture", "version":1, "locale":"en-US", "entitlements":[],
    "attachment_size_limit":10_485_760, "user":user,
    "data":{"id":"7", "type":1, "name":"emote-shortcuts", "options":[
      {"name":"emotes", "type":3, "value":"Wave"}
    ]}
  });
  commands
    .respond(&http, serde_json::from_value(shortcut_interaction.clone())?)
    .await?;
  let shortcut_body = sent.try_recv()?;
  assert!(String::from_utf8_lossy(&shortcut_body).contains("Wave"));
  assert_eq!(store.added_emotes(guild)?.len(), 1);
  Ok(())
}

#[tokio::test]
async fn rejects_failed_acknowledgements_and_unreadable_shortcut_catalogs() -> Result<()> {
  use axum::{
    Json, Router,
    body::Bytes,
    http::StatusCode,
    routing::{patch, post},
  };
  let (replies, mut sent) = tokio::sync::mpsc::unbounded_channel::<Bytes>();
  let directory = tempfile::tempdir()?;
  let store = Arc::new(crate::storage::Store::open(
    &directory.path().join("botge.redb"),
  )?);
  let commands = Commands::new(
    Arc::new(Application::new(
      botge_domain::providers::Providers::default(),
      Arc::clone(&store),
    )?),
    None,
  );
  let unavailable = crate::tests::TestServer::start(Router::new()).await?;
  let command = serde_json::from_value(json!({
    "id":"9", "application_id":"42", "guild_id":"1", "channel_id":"2",
    "token":"fixture", "version":1, "locale":"en-US", "entitlements":[], "attachment_size_limit":10_485_760,
    "data":{"id":"7","type":1,"name":"emote-shortcuts","options":[]}
  }))?;
  std::assert_matches!(
    commands
      .respond(&crate::tests::http_for(&unavailable), command)
      .await,
    Err(_)
  );
  store.invalidate_table("guild_emotes")?;
  std::assert_matches!(
    commands.shortcuts_answer(&[], Some(NonZeroU64::MIN)).await,
    Err(_)
  );
  let server = crate::tests::TestServer::start(
    Router::new()
      .route(
        "/api/v10/interactions/9/fixture/callback",
        post(|| async { StatusCode::NO_CONTENT }),
      )
      .route(
        "/api/v10/webhooks/42/fixture/messages/@original",
        patch(move |body: Bytes| async move {
          drop(replies.send(body));
          Json(Message::default())
        }),
      ),
  )
  .await?;
  let failing = serde_json::from_value(json!({
    "id":"9", "application_id":"42", "guild_id":"1", "channel_id":"2",
    "token":"fixture", "version":1, "locale":"en-US", "entitlements":[], "attachment_size_limit":10_485_760,
    "data":{"id":"7","type":1,"name":"emote-shortcuts","options":[]}
  }))?;
  commands
    .respond(&crate::tests::http_for(&server), failing)
    .await?;
  let body = sent.try_recv()?;
  assert!(String::from_utf8_lossy(&body).contains(compose::FAILED));
  Ok(())
}
