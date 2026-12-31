//! Loopback integration and unit tests for `botge_tui::api`.
#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  clippy::assertions_on_result_states,
  reason = "API tests assert errors, status mappings, and loopback payloads directly"
)]

use anyhow::Result;
use axum::{
  Router,
  http::StatusCode,
  routing::{get, post},
};
use url::Url;

use super::{ApiError, BotgeClient, SevenTvClient, map_status_error};
use crate::wire::{DiscoveryMode, EmoteAction, EmoteFilter, GuildEmotesPayload, VoiceSettings};

#[test]
fn maps_status_codes_and_error_helpers() {
  let expired = map_status_error(
    StatusCode::UNAUTHORIZED,
    br#"{"message":"expired","code":"oauth_expired"}"#,
  );
  assert!(expired.is_oauth_expired());
  assert_eq!(expired.message(), "expired");
  assert_eq!(expired.to_string(), "expired");

  assert!(matches!(
    map_status_error(StatusCode::BAD_REQUEST, br#"{"message":"bad"}"#),
    ApiError::InvalidInput(_)
  ));
  assert!(matches!(
    map_status_error(StatusCode::FORBIDDEN, br#"{"message":"denied"}"#),
    ApiError::Forbidden(_)
  ));
  assert!(matches!(
    map_status_error(StatusCode::NOT_FOUND, br#"{"message":"missing"}"#),
    ApiError::NotFound(_)
  ));
  assert!(matches!(
    map_status_error(StatusCode::CONFLICT, br#"{"message":"dup"}"#),
    ApiError::Conflict(_)
  ));
  assert!(matches!(
    map_status_error(StatusCode::TOO_MANY_REQUESTS, br#"{"message":"slow"}"#),
    ApiError::RateLimited(_)
  ));
  assert!(matches!(
    map_status_error(StatusCode::BAD_GATEWAY, b""),
    ApiError::Unavailable(_)
  ));
  assert!(matches!(
    map_status_error(StatusCode::IM_A_TEAPOT, b"not json"),
    ApiError::Malformed(_)
  ));
}

fn mock_fixture(name: &'static str) -> &'static str {
  match name {
    "guilds" => include_str!("../../../../tests/fixtures/wire/guilds.json"),
    "catalog" => include_str!("../../../../tests/fixtures/wire/catalog-page.json"),
    "changes" => include_str!("../../../../tests/fixtures/wire/emote-changes.json"),
    "voice" => include_str!("../../../../tests/fixtures/wire/voice-settings.json"),
    "emotes" => include_str!("../../../../tests/fixtures/wire/emote-settings.json"),
    "border" => include_str!("../../../../tests/fixtures/wire/border-color.json"),
    "history" => include_str!("../../../../tests/fixtures/wire/catalog-history.json"),
    "preview" => include_str!("../../../../tests/fixtures/wire/catalog-preview.json"),
    "restored" => include_str!("../../../../tests/fixtures/wire/catalog-restored.json"),
    "watch" => include_str!("../../../../tests/fixtures/wire/watch-ticket.json"),
    _ => "{}",
  }
}

fn mock_router() -> Router {
  Router::new()
    .route("/app/v1/guilds", post(|| async { mock_fixture("guilds") }))
    .route(
      "/app/v1/catalog",
      post(|| async { mock_fixture("catalog") }),
    )
    .route(
      "/app/v1/emotes",
      post(|| async { (StatusCode::CREATED, r#"{"message":"Added.","added":true}"#) }),
    )
    .route(
      "/app/v1/emotes/remove",
      post(|| async { r#"{"message":"Removed.","removed":true}"# }),
    )
    .route(
      "/app/v1/emotes/batch",
      post(|| async { mock_fixture("changes") }),
    )
    .route("/app/v1/settings", post(|| async { mock_fixture("voice") }))
    .route(
      "/app/v1/settings/voice",
      post(|| async { mock_fixture("voice") }),
    )
    .route(
      "/app/v1/settings/emotes/read",
      post(|| async { mock_fixture("emotes") }),
    )
    .route(
      "/app/v1/settings/emotes",
      post(|| async { mock_fixture("emotes") }),
    )
    .route(
      "/app/v1/settings/border/read",
      post(|| async { mock_fixture("border") }),
    )
    .route(
      "/app/v1/settings/border",
      post(|| async { mock_fixture("border") }),
    )
    .route(
      "/app/v1/catalog/history",
      post(|| async { mock_fixture("history") }),
    )
    .route(
      "/app/v1/catalog/history/preview",
      post(|| async { mock_fixture("preview") }),
    )
    .route(
      "/app/v1/catalog/history/restore",
      post(|| async { mock_fixture("restored") }),
    )
    .route(
      "/app/v1/catalog/watch",
      post(|| async { mock_fixture("watch") }),
    )
    .route(
      "/gql",
      post(|| async { include_str!("../../../../tests/fixtures/discovery/seventv-page.json") }),
    )
    .route(
      "/gql-500",
      post(|| async { StatusCode::INTERNAL_SERVER_ERROR }),
    )
    .route("/media.png", get(|| async { b"\x89PNG".to_vec() }))
    .route("/media-404", get(|| async { StatusCode::NOT_FOUND }))
    .route(
      "/app/v1/err-401",
      post(|| async {
        (
          StatusCode::UNAUTHORIZED,
          r#"{"message":"expired","code":"oauth_expired"}"#,
        )
      }),
    )
    .route("/app/v1/bad-json", post(|| async { "not-json" }))
    .route(
      "/app/v1/oversized",
      post(|| async { vec![b'a'; super::MAX_API_BYTES + 1] }),
    )
    .route("/gql-bad-utf8", post(|| async { vec![0xff_u8, 0xfe] }))
}

async fn assert_seventv_client(addr: &str) -> Result<()> {
  let stv = SevenTvClient::with_endpoint(Url::parse(&format!("http://{addr}/gql"))?)?;
  let page = stv
    .fetch_page(DiscoveryMode::Trending, 1, &EmoteFilter::default())
    .await?;
  assert_eq!(page.page_count, 7);
  let bytes = stv
    .download_media(&Url::parse(&format!("http://{addr}/media.png"))?)
    .await?;
  assert_eq!(bytes, b"\x89PNG");
  assert!(
    stv
      .download_media(&Url::parse(&format!("http://{addr}/media-404"))?)
      .await
      .is_err()
  );

  let stv_err = SevenTvClient::with_endpoint(Url::parse(&format!("http://{addr}/gql-500"))?)?;
  assert!(
    stv_err
      .fetch_page(DiscoveryMode::Top, 1, &EmoteFilter::default())
      .await
      .is_err()
  );
  assert!(SevenTvClient::new().is_ok());
  let bad_utf8 = SevenTvClient::with_endpoint(Url::parse(&format!("http://{addr}/gql-bad-utf8"))?)?;
  assert!(matches!(
    bad_utf8
      .fetch_page(DiscoveryMode::Top, 1, &EmoteFilter::default())
      .await,
    Err(ApiError::Malformed(_))
  ));
  assert_error_paths(addr).await
}

async fn assert_error_paths(addr: &str) -> Result<()> {
  let client = BotgeClient::new(format!("http://{addr}"))?;
  assert!(matches!(
    client
      .post_json::<(), serde_json::Value>("t", "/err-401", None)
      .await,
    Err(ApiError::OAuthExpired(_))
  ));
  assert!(matches!(
    client
      .post_json::<(), serde_json::Value>("t", "/bad-json", None)
      .await,
    Err(ApiError::Malformed(_))
  ));
  assert!(matches!(
    client
      .post_json::<(), serde_json::Value>("t", "/oversized", None)
      .await,
    Err(ApiError::Malformed(_))
  ));
  assert!(matches!(
    client
      .change_emotes("t", "1", EmoteAction::Add, vec!["x".to_owned(); 13])
      .await,
    Err(ApiError::InvalidInput(_))
  ));
  assert!(matches!(
    map_status_error(StatusCode::UNAUTHORIZED, br#"{"message":"  "}"#),
    ApiError::OAuthExpired(_)
  ));
  Ok(())
}

#[tokio::test]
async fn exercises_all_app_v1_endpoints_and_seventv_client() -> Result<()> {
  let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
  let addr = listener.local_addr()?;
  let server = tokio::spawn(async move {
    drop(axum::serve(listener, mock_router()).await);
  });

  let client = BotgeClient::new(format!("http://{addr}/"))?;
  assert_eq!(client.base_url(), format!("http://{addr}"));
  let tok = "tok";
  let gid = "111111111111111111";

  assert_eq!(client.list_guilds(tok).await?.guilds.len(), 2);
  assert_eq!(client.read_catalog(tok, gid).await?.emotes.len(), 2);
  assert!(
    client
      .add_emote(tok, gid, "0123456789abcdef01234567")
      .await?
      .added
  );
  assert!(
    client
      .remove_emote(tok, gid, "0123456789abcdef01234567")
      .await?
      .removed
  );
  assert!(
    client
      .change_emotes(tok, gid, EmoteAction::Add, vec![])
      .await
      .is_err()
  );
  let batch = client
    .change_emotes(
      tok,
      gid,
      EmoteAction::Add,
      vec!["0123456789abcdef01234567".to_owned()],
    )
    .await?;
  assert_eq!(batch.len(), 2);
  assert_eq!(
    client.read_voice_settings(tok, gid).await?.channels.len(),
    2
  );
  assert_eq!(
    client
      .save_voice_settings(tok, gid, VoiceSettings::default())
      .await?
      .channels
      .len(),
    2
  );
  assert_eq!(client.read_emote_settings(tok, gid).await?.roles.len(), 2);
  assert_eq!(
    client
      .save_emote_settings(tok, gid, GuildEmotesPayload::default())
      .await?
      .roles
      .len(),
    2
  );
  assert_eq!(client.read_border(tok, gid).await?.color, "FF7700");
  assert_eq!(
    client.save_border(tok, gid, "FF7700").await?.color,
    "FF7700"
  );
  assert_eq!(client.list_history(tok, gid).await?.current_revision, 4);
  assert_eq!(
    client.preview_restore(tok, gid, 1).await?.target_revision,
    1
  );
  assert_eq!(
    client
      .restore_catalog(tok, gid, 1, 4)
      .await?
      .current_revision,
    5
  );
  assert_eq!(
    client.watch_ticket(tok, gid).await?.ticket,
    "golden-watch-ticket"
  );

  assert_seventv_client(&addr.to_string()).await?;
  server.abort();

  // Exercise SevenTvClient::new and closed-port network errors.
  assert!(SevenTvClient::new().is_ok());
  let dead_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
  let dead_addr = dead_listener.local_addr()?;
  drop(dead_listener);
  let dead_url = Url::parse(&format!("http://{dead_addr}/gql"))?;
  let dead_seventv = SevenTvClient::with_endpoint(dead_url.clone())?;
  assert!(matches!(
    dead_seventv
      .fetch_page(DiscoveryMode::Trending, 1, &EmoteFilter::default())
      .await,
    Err(ApiError::Network(_))
  ));
  assert!(matches!(
    dead_seventv.download_media(&dead_url).await,
    Err(ApiError::Network(_))
  ));
  Ok(())
}
