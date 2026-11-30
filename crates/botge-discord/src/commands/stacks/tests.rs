//! Exercises the Discord stack workflow through real interaction and message builders.

use std::{
  num::NonZeroU64,
  sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
  },
};

use anyhow::{Context as _, ensure};
use axum::{
  Json, Router,
  body::Bytes,
  http::StatusCode,
  routing::{get, patch, post},
};
use botge_app::Application;
use botge_domain::{
  providers::Providers,
  stacks::{Placement, StackFit, StackLayer, StackRecipe},
};
use serde_json::{Value, json};
use serenity::all::{Message, MessageFlags};
use tokio::sync::mpsc::{self, error::TryRecvError};

use crate::storage::{CatalogEditor, Store};
use crate::tests::{TestServer, http_for, png_pixel, user};

use super::*;

const GUILD: &str = "5";
const OWNER: &str = "7";
const OTHER: &str = "8";
const ID: &str = "01234567890123456789012345";
const TOTAL_PERMISSIONS: Permissions = Permissions::VIEW_CHANNEL
  .union(Permissions::ATTACH_FILES)
  .union(Permissions::SEND_MESSAGES);
const THREAD_PERMISSIONS: Permissions = Permissions::VIEW_CHANNEL
  .union(Permissions::ATTACH_FILES)
  .union(Permissions::SEND_MESSAGES_IN_THREADS);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Route {
  Callback,
  Edit,
  Followup,
  Channel,
}

struct Fixture {
  commands: Commands,
  http: Http,
  received: mpsc::UnboundedReceiver<(Route, Bytes)>,
  store: Arc<Store>,
  reject_post: Arc<AtomicBool>,
  _directory: tempfile::TempDir,
  _server: TestServer,
}

impl Fixture {
  /// Builds the stack application and captures the API routes its interactions use.
  ///
  /// # Errors
  ///
  /// Returns a fixture, storage, or server setup error.
  async fn start() -> Result<Self> {
    let (sent, received) = mpsc::unbounded_channel();
    let callback = sent.clone();
    let edit = sent.clone();
    let followup = sent.clone();
    let reject_post = Arc::new(AtomicBool::new(false));
    let reject = Arc::clone(&reject_post);
    let png = png_pixel()?;
    let server = TestServer::start(
      Router::new()
        .route(
          "/api/v10/interactions/11/stacks/callback",
          post(move |body: Bytes| async move {
            drop(callback.send((Route::Callback, body)));
            StatusCode::NO_CONTENT
          }),
        )
        .route(
          "/api/v10/webhooks/42/stacks/messages/@original",
          patch(move |body: Bytes| async move {
            drop(edit.send((Route::Edit, body)));
            Json(Message::default())
          }),
        )
        .route(
          "/api/v10/webhooks/42/stacks",
          post(move |body: Bytes| async move {
            drop(followup.send((Route::Followup, body)));
            Json(Message::default())
          }),
        )
        .route(
          "/api/v10/channels/3/messages",
          post(move |body: Bytes| async move {
            drop(sent.send((Route::Channel, body)));
            if reject.load(Ordering::Relaxed) {
              (
                StatusCode::FORBIDDEN,
                Json(json!({"code": 50013, "message": "Missing Permissions"})),
              )
            } else {
              (StatusCode::OK, Json(json!(Message::default())))
            }
          }),
        )
        .route("/7tv/emote/{id}/2x.png", get(move || async move { png })),
    )
    .await?;
    let directory = tempfile::tempdir()?;
    let store = Arc::new(Store::open(&directory.path().join("emote-stacks.redb"))?);
    let mut emote = botge_test_support::example("Wave", ID);
    emote.sizes.insert(2, emote.image.clone());
    store.add_emote(CatalogEditor::system(GUILD.parse()?), emote)?;
    let app = Arc::new(Application::new(
      Providers {
        seven_added: true,
        ..Providers::default()
      },
      Arc::clone(&store),
    )?);
    Ok(Self {
      commands: Commands::new(app, Some(server.origin.clone())),
      http: http_for(&server),
      received,
      store,
      reject_post,
      _directory: directory,
      _server: server,
    })
  }

  /// Runs one slash command through the normal dispatcher.
  ///
  /// # Errors
  ///
  /// Returns an input decoding error or Discord request failure.
  async fn command(&self, invocation: Invocation, sub: &str, options: &Value) -> Result<()> {
    self
      .commands
      .respond(&self.http, invocation.parse(&slash(sub, options))?)
      .await
  }

  /// Runs autocomplete for saved stack names.
  ///
  /// # Errors
  ///
  /// Returns an input decoding error or Discord request failure.
  async fn autocomplete(&self, invocation: Invocation, query: &str) -> Result<()> {
    let option = json!([{"name": "name", "type": 3, "value": query, "focused": true}]);
    self
      .commands
      .autocomplete(&self.http, invocation.parse(&slash(POST, &option))?)
      .await
  }

  /// Runs a component interaction for a button from an earlier response.
  ///
  /// # Errors
  ///
  /// Returns an input decoding error or Discord request failure.
  async fn click(&self, invocation: Invocation, id: &str) -> Result<()> {
    self
      .commands
      .component(
        &self.http,
        invocation.parse(&json!({"custom_id": id, "component_type": 2}))?,
      )
      .await
  }

  /// Submits the editor with one emote field and default render options.
  ///
  /// # Errors
  ///
  /// Returns an input decoding error or Discord request failure.
  async fn submit(&self, id: &str, name: &str, layers: &str) -> Result<()> {
    let data = json!({
      "custom_id": id, "components": [
        {"type": 1, "components": [{"type": 4, "custom_id": "stack-name", "value": name}]},
        {"type": 1, "components": [{"type": 4, "custom_id": "stack-emotes", "value": layers}]}
      ]
    });
    self
      .commands
      .modal(&self.http, Invocation::default().parse(&data)?)
      .await
  }

  /// Reads the next response on the named route and decodes its payload.
  ///
  /// # Errors
  ///
  /// Returns an error for a missing response, wrong endpoint, or invalid JSON.
  fn response(&mut self, expected: Route) -> Result<Value> {
    let (route, body) = self.received.try_recv()?;
    ensure!(
      route == expected,
      "expected {expected:?}, received {route:?}"
    );
    if let Ok(value) = serde_json::from_slice(&body) {
      return Ok(value);
    }
    let text = String::from_utf8_lossy(&body);
    let json = text
      .split("\r\n")
      .find(|line| line.starts_with('{'))
      .context("missing multipart JSON payload")?;
    Ok(serde_json::from_str(json)?)
  }

  /// Inserts one prepared recipe for a posting or browsing scenario.
  ///
  /// # Errors
  ///
  /// Returns a storage or fixture validation error.
  fn seed(&self, guild: &str, owner: &str, name: &str, id: &str) -> Result<()> {
    let scope = StackScope {
      guild: guild.parse::<NonZeroU64>()?,
      owner: owner.parse::<NonZeroU64>()?,
    };
    let recipe = StackRecipe::new(
      vec![StackLayer {
        id: id.to_owned(),
        placement: Placement::Base,
      }],
      2,
      StackFit::Natural,
    )?;
    self
      .store
      .save_stack(scope, None, &name.parse()?, &recipe)?;
    Ok(())
  }

  /// Checks that no additional Discord callback or message was generated.
  ///
  /// # Panics
  ///
  /// Panics if the capture contains an unexpected request.
  fn quiet(&mut self) {
    assert_eq!(self.received.try_recv(), Err(TryRecvError::Empty));
  }
}

#[derive(Clone, Copy)]
struct Invocation {
  guild: Option<&'static str>,
  owner: &'static str,
  member: Permissions,
  app: Permissions,
  archived_thread: Option<bool>,
  limit: u32,
}

impl Default for Invocation {
  fn default() -> Self {
    Self {
      guild: Some(GUILD),
      owner: OWNER,
      member: TOTAL_PERMISSIONS,
      app: TOTAL_PERMISSIONS,
      archived_thread: None,
      limit: 10_485_760,
    }
  }
}

impl Invocation {
  /// Builds the payload seen by the current Serenity models.
  ///
  /// # Errors
  ///
  /// Returns an error if the fixture fails to deserialize as the requested interaction.
  fn parse<T: serde::de::DeserializeOwned>(self, data: &Value) -> Result<T> {
    let channel = self.archived_thread.map_or_else(
      || json!({"id": "3", "type": 0}),
      |archived| json!({
        "id": "3", "type": 11, "thread_metadata": {"archived": archived, "auto_archive_duration": 60}
      }),
    );
    let member = self.guild.map(|_id| {
      json!({
        "user": user(self.owner), "roles": [], "permissions": self.member.bits().to_string(),
      "deaf": false, "mute": false, "pending": false, "flags": 0
      })
    });
    Ok(serde_json::from_value(json!({
      "id": "11", "application_id": "42", "channel_id": "3", "token": "stacks",
      "version": 1, "locale": "en-US", "entitlements": [], "attachment_size_limit": self.limit,
      "guild_id": self.guild, "member": member, "user": user(self.owner), "channel": channel,
      "app_permissions": self.app.bits().to_string(), "data": data, "message": Message::default(),
    }))?)
  }
}

/// Creates the nested options of a real Discord slash command.
fn slash(sub: &str, options: &Value) -> Value {
  json!({"id": "9", "name": NAME, "type": 1, "options": [{"name": sub, "type": 1, "options": options}]})
}

/// Reads a required string from a captured response.
///
/// # Errors
///
/// Returns an error if the selected field is missing or is not text.
fn field<'a>(value: &'a Value, pointer: &str) -> Result<&'a str> {
  value
    .pointer(pointer)
    .and_then(Value::as_str)
    .with_context(|| format!("missing {pointer} in {value}"))
}

/// Finds a named button regardless of its position in a row.
///
/// # Errors
///
/// Returns an error if the captured response lacks that control.
fn control<'a>(value: &'a Value, label: &str) -> Result<&'a str> {
  let row = value
    .pointer("/data/components/0/components")
    .or_else(|| value.pointer("/components/0/components"));
  let components = row.and_then(Value::as_array).context("missing controls")?;
  let button = components
    .iter()
    .find(|button| button.get("label").and_then(Value::as_str) == Some(label))
    .with_context(|| format!("missing {label}"))?;
  field(button, "/custom_id")
}

/// Exercises editor correction, multipart preview, Save, and a replayed button.
///
/// # Errors
///
/// Returns a fixture or unexpected HTTP error.
///
/// # Panics
///
/// Panics if Discord receives a response that differs from the expected behavior.
#[tokio::test]
async fn opens_private_preview_corrects_input_and_saves_once() -> Result<()> {
  let mut fixture = Fixture::start().await?;
  let invocation = Invocation::default();
  fixture.command(invocation, NEW, &json!([])).await?;
  let modal = fixture.response(Route::Callback)?;
  assert_eq!(modal.get("type"), Some(&json!(9)));
  assert!(field(&modal, "/data/components/1/components/0/placeholder")?.contains("automatically"));
  fixture
    .submit(field(&modal, "/data/custom_id")?, "First", "Wrong")
    .await?;
  assert_eq!(
    fixture.response(Route::Callback)?.pointer("/data/flags"),
    Some(&json!(64))
  );
  let error = fixture.response(Route::Edit)?;
  assert!(field(&error, "/content")?.contains("Layer 1"));
  assert!(control(&error, "Save").err().is_some());
  fixture
    .click(invocation, control(&error, "Edit draft")?)
    .await?;
  let reopened = fixture.response(Route::Callback)?;
  assert_eq!(
    field(&reopened, "/data/components/1/components/0/value")?,
    "Wrong"
  );

  fixture
    .submit(field(&reopened, "/data/custom_id")?, "First", "Wave")
    .await?;
  assert_eq!(
    fixture.response(Route::Callback)?.get("type"),
    Some(&json!(5))
  );
  let preview = fixture.response(Route::Edit)?;
  assert!(preview.get("attachments").is_some());
  let save = control(&preview, "Save")?;
  fixture.click(invocation, save).await?;
  assert_eq!(
    fixture.response(Route::Callback)?.get("type"),
    Some(&json!(6))
  );
  assert!(field(&fixture.response(Route::Edit)?, "/content")?.contains("Saved emote stack"));
  fixture.click(invocation, save).await?;
  fixture.response(Route::Callback)?;
  let followup = fixture.response(Route::Followup)?;
  assert_eq!(followup.get("flags"), Some(&json!(64)));
  assert!(field(&followup, "/content")?.contains("out of date"));
  fixture.quiet();
  Ok(())
}

/// Checks private list paging, editor prefill, cancel, and confirmed deletion.
///
/// # Errors
///
/// Returns a fixture or unexpected HTTP error.
///
/// # Panics
///
/// Panics if Discord receives a response that differs from the expected behavior.
#[tokio::test]
async fn browses_and_confirms_deletion_inside_the_callers_library() -> Result<()> {
  let mut fixture = Fixture::start().await?;
  fixture.seed(GUILD, OWNER, "Second", ID)?;
  fixture.seed(GUILD, OWNER, "First", ID)?;
  fixture
    .command(Invocation::default(), LIST, &json!([]))
    .await?;
  let list = fixture.response(Route::Callback)?;
  assert_eq!(list.pointer("/data/flags"), Some(&json!(64)));
  assert!(field(&list, "/data/content")?.contains("First"));
  fixture
    .click(Invocation::default(), control(&list, "Next")?)
    .await?;
  let page = fixture.response(Route::Callback)?;
  assert_eq!(page.get("type"), Some(&json!(7)));
  assert!(field(&page, "/data/content")?.contains("Second"));
  fixture
    .click(Invocation::default(), control(&page, "Edit")?)
    .await?;
  let form = fixture.response(Route::Callback)?;
  assert_eq!(
    field(&form, "/data/components/1/components/0/value")?,
    format!("7tv:{ID}")
  );
  fixture
    .click(
      Invocation {
        owner: OTHER,
        ..Invocation::default()
      },
      control(&page, "Delete")?,
    )
    .await?;
  let denied = fixture.response(Route::Callback)?;
  assert!(field(&denied, "/data/content")?.contains("out of date"));
  fixture
    .click(Invocation::default(), control(&page, "Delete")?)
    .await?;
  let prompt = fixture.response(Route::Callback)?;
  assert_eq!(prompt.pointer("/data/flags"), Some(&json!(64)));
  fixture
    .click(Invocation::default(), control(&prompt, "Cancel")?)
    .await?;
  assert!(field(&fixture.response(Route::Callback)?, "/data/content")?.contains("canceled"));
  fixture
    .click(Invocation::default(), control(&page, "Delete")?)
    .await?;
  let prompt = fixture.response(Route::Callback)?;
  fixture
    .click(Invocation::default(), control(&prompt, "Delete stack")?)
    .await?;
  fixture.response(Route::Callback)?;
  assert!(field(&fixture.response(Route::Edit)?, "/content")?.contains("Deleted"));
  fixture.autocomplete(Invocation::default(), "").await?;
  assert_eq!(
    fixture.response(Route::Callback)?.pointer("/data/choices"),
    Some(&json!([{"name":"First","value":"First"}]))
  );
  fixture
    .click(Invocation::default(), control(&page, "Refresh")?)
    .await?;
  let refreshed = fixture.response(Route::Callback)?;
  assert!(field(&refreshed, "/data/content")?.contains("First"));
  let refresh = control(&refreshed, "Refresh")?;
  fixture
    .click(Invocation::default(), control(&refreshed, "Delete")?)
    .await?;
  let prompt = fixture.response(Route::Callback)?;
  fixture
    .click(Invocation::default(), control(&prompt, "Delete stack")?)
    .await?;
  fixture.response(Route::Callback)?;
  fixture.response(Route::Edit)?;
  fixture.click(Invocation::default(), refresh).await?;
  let empty = fixture.response(Route::Callback)?;
  assert!(field(&empty, "/data/content")?.contains("no saved emote stacks"));
  fixture.quiet();
  Ok(())
}

/// Checks library isolation in command autocomplete and direct messages.
///
/// # Errors
///
/// Returns a fixture or unexpected HTTP error.
///
/// # Panics
///
/// Panics if Discord receives a response that differs from the expected behavior.
#[tokio::test]
async fn autocomplete_hides_other_users_and_servers_and_rejects_dms() -> Result<()> {
  let mut fixture = Fixture::start().await?;
  fixture.seed(GUILD, OWNER, "Wave One", ID)?;
  fixture.seed(GUILD, OTHER, "Other member", ID)?;
  fixture.seed("6", OWNER, "Other server", ID)?;
  fixture.autocomplete(Invocation::default(), "wa").await?;
  let found = fixture.response(Route::Callback)?;
  assert_eq!(
    found.pointer("/data/choices"),
    Some(&json!([{"name":"Wave One","value":"Wave One"}]))
  );
  let dm = Invocation {
    guild: None,
    ..Invocation::default()
  };
  fixture.autocomplete(dm, "").await?;
  assert_eq!(
    fixture.response(Route::Callback)?.pointer("/data/choices"),
    Some(&json!([]))
  );
  fixture.command(dm, NEW, &json!([])).await?;
  let denied = fixture.response(Route::Callback)?;
  assert_eq!(denied.pointer("/data/flags"), Some(&json!(64)));
  assert!(field(&denied, "/data/content")?.contains("server members"));
  fixture.quiet();
  Ok(())
}

/// Checks attachment permissions, open threads, silent attribution, and the enforced nonce.
///
/// # Errors
///
/// Returns a fixture or unexpected HTTP error.
///
/// # Panics
///
/// Panics if Discord receives a response that differs from the expected behavior.
#[tokio::test]
async fn posting_checks_text_and_thread_permissions_before_one_public_upload() -> Result<()> {
  let mut fixture = Fixture::start().await?;
  fixture.seed(GUILD, OWNER, "Stack", ID)?;
  let options = json!([{"name": "name", "type":3, "value":"Stack"}]);
  for denied in [
    Invocation {
      member: Permissions::VIEW_CHANNEL,
      ..Invocation::default()
    },
    Invocation {
      app: Permissions::VIEW_CHANNEL,
      ..Invocation::default()
    },
    Invocation {
      archived_thread: Some(false),
      ..Invocation::default()
    },
    Invocation {
      archived_thread: Some(true),
      member: THREAD_PERMISSIONS,
      app: THREAD_PERMISSIONS,
      ..Invocation::default()
    },
  ] {
    fixture.command(denied, POST, &options).await?;
    assert_eq!(
      fixture.response(Route::Callback)?.pointer("/data/flags"),
      Some(&json!(64))
    );
    fixture.quiet();
  }
  let thread = Invocation {
    archived_thread: Some(false),
    member: THREAD_PERMISSIONS,
    app: THREAD_PERMISSIONS,
    ..Invocation::default()
  };
  fixture.command(thread, POST, &options).await?;
  assert_eq!(
    fixture.response(Route::Callback)?.pointer("/data/flags"),
    Some(&json!(64))
  );
  let message = fixture.response(Route::Channel)?;
  assert_eq!(message.get("nonce"), Some(&json!("11")));
  assert_eq!(message.get("enforce_nonce"), Some(&json!(true)));
  assert_eq!(field(&message, "/content")?, format!("<@{OWNER}>"));
  assert_eq!(message.pointer("/allowed_mentions/parse"), Some(&json!([])));
  assert_eq!(
    message.pointer("/allowed_mentions/users"),
    Some(&json!([OWNER]))
  );
  assert_eq!(
    message.get("flags"),
    Some(&json!(MessageFlags::SUPPRESS_NOTIFICATIONS.bits()))
  );
  assert!(message.get("attachments").is_some());
  assert!(field(&fixture.response(Route::Edit)?, "/content")?.contains("Posted"));
  fixture.quiet();
  Ok(())
}

/// Checks absent media, upload overflow, and a rejected channel send.
///
/// # Errors
///
/// Returns a fixture or unexpected HTTP error.
///
/// # Panics
///
/// Panics if Discord receives a response that differs from the expected behavior.
#[tokio::test]
async fn reports_render_and_upload_failures_privately() -> Result<()> {
  let mut fixture = Fixture::start().await?;
  fixture.seed(GUILD, OWNER, "Missing", "aaaaaaaaaaaaaaaaaaaaaaaa")?;
  fixture.seed(GUILD, OWNER, "Small", ID)?;
  for (name, limit, reason) in [
    ("Missing", 1024, "unavailable"),
    ("Small", 1, "upload limit"),
  ] {
    let option = json!([{"name": "name", "type": 3, "value": name}]);
    fixture
      .command(
        Invocation {
          limit,
          ..Invocation::default()
        },
        POST,
        &option,
      )
      .await?;
    assert_eq!(
      fixture.response(Route::Callback)?.pointer("/data/flags"),
      Some(&json!(64))
    );
    assert!(field(&fixture.response(Route::Edit)?, "/content")?.contains(reason));
    fixture.quiet();
  }
  fixture.reject_post.store(true, Ordering::Relaxed);
  fixture
    .command(
      Invocation::default(),
      POST,
      &json!([{"name":"name","type":3,"value":"Small"}]),
    )
    .await?;
  assert_eq!(
    fixture.response(Route::Callback)?.pointer("/data/flags"),
    Some(&json!(64))
  );
  fixture.response(Route::Channel)?;
  assert!(field(&fixture.response(Route::Edit)?, "/content")?.contains("Could not post"));
  fixture.quiet();
  Ok(())
}
