//! Exercises the quote commands through Discord's interaction payloads and loopback API.

use std::sync::Arc;

use anyhow::Context as _;
use axum::{
  Json, Router,
  http::StatusCode,
  routing::{patch, post},
};
use botge_app::Application;
use botge_domain::providers::Providers;
use serde_json::{Value, json};
use serenity::all::Message;
use tokio::sync::mpsc::{self, error::TryRecvError};

use crate::tests::{TestServer, http_for, user};

use super::*;

const OWNER: &str = "7";
const OTHER: &str = "8";
const RAW: &str = "@everyone <@123> <@&456> quoted text";

struct Fixture {
  commands: Commands,
  http: Http,
  replies: mpsc::UnboundedReceiver<Value>,
  _directory: tempfile::TempDir,
  _server: TestServer,
}

impl Fixture {
  /// Starts a loopback Discord endpoint and temporary quote store.
  ///
  /// # Errors
  ///
  /// Returns any server, database, or application initialization error.
  async fn start() -> Result<Self> {
    let (sent, replies) = mpsc::unbounded_channel();
    let callback = sent.clone();
    let server = TestServer::start(
      Router::new()
        .route(
          "/api/v10/interactions/{id}/quotes/callback",
          post(move |Json(body): Json<Value>| async move {
            drop(callback.send(body));
            StatusCode::NO_CONTENT
          }),
        )
        .route(
          "/api/v10/webhooks/42/quotes/messages/@original",
          patch(move |Json(body): Json<Value>| async move {
            drop(sent.send(body));
            Json(Message::default())
          }),
        ),
    )
    .await?;
    let directory = tempfile::tempdir()?;
    let store = Arc::new(crate::storage::Store::open(
      &directory.path().join("quotes.redb"),
    )?);
    let app = Arc::new(Application::new(Providers::default(), store)?);
    Ok(Self {
      commands: Commands::new(app, None),
      http: http_for(&server),
      replies,
      _directory: directory,
      _server: server,
    })
  }

  /// Runs one command and reads its interaction response.
  ///
  /// # Errors
  ///
  /// Returns an error if the payload is invalid or the command does not respond.
  async fn command(&mut self, author: &str, data: &Value) -> Result<Value> {
    let command = serde_json::from_value(interaction(author, data))?;
    self.commands.respond(&self.http, command).await?;
    Ok(self.replies.try_recv()?)
  }

  /// Clicks one component and reads its interaction response.
  ///
  /// # Errors
  ///
  /// Returns an error if the payload is invalid or the component does not respond.
  async fn click(&mut self, author: &str, custom_id: &str) -> Result<Value> {
    self
      .commands
      .component(&self.http, button(author, custom_id)?)
      .await?;
    Ok(self.replies.try_recv()?)
  }

  /// Submits a modal and reads the content written to its deferred response.
  ///
  /// # Errors
  ///
  /// Returns an error if the payload is invalid or Discord receives no response.
  ///
  /// # Panics
  ///
  /// Panics if the acknowledgement is not a private deferral.
  async fn submit(&mut self, author: &str, id: &str, field: &str, input: &str) -> Result<Value> {
    let modal = serde_json::from_value(interaction(
      author,
      &json!({
        "custom_id": id, "components": [{"type": 1, "components": [
          {"type": 4, "custom_id": field, "value": input}
        ]}]
      }),
    ))?;
    self.commands.modal(&self.http, modal).await?;
    let deferred = self.replies.try_recv()?;
    assert_eq!(deferred.get("type"), Some(&json!(5)));
    assert_eq!(deferred.pointer("/data/flags"), Some(&json!(64)));
    Ok(self.replies.try_recv()?)
  }

  /// Saves a quote through the message context action and naming form.
  ///
  /// # Errors
  ///
  /// Returns an error if the modal or confirmation cannot be read.
  ///
  /// # Panics
  ///
  /// Panics if the command does not open a modal or acknowledge the save.
  async fn save(&mut self, author: &str, name: &str, text: &str) -> Result<()> {
    let prompt = Box::pin(self.command(author, &context_command(SAVE, text))).await?;
    assert_eq!(prompt.get("type"), Some(&json!(9)));
    let id = field(&prompt, "/data/custom_id")?;
    let saved = self.submit(author, id, FIELD, name).await?;
    let content = field(&saved, "/content")?;
    assert!(
      content.starts_with(&format!("Saved your quote “{name}”... ")),
      "{content}"
    );
    assert!(
      persona::CALM
        .iter()
        .any(|k| content.ends_with(&format!(" {k}"))),
      "{content}"
    );
    Ok(())
  }
}

fn interaction(author: &str, data: &Value) -> Value {
  json!({
    "id": "11", "application_id": "42", "channel_id": "3", "token": "quotes",
    "version": 1, "locale": "en-US", "entitlements": [], "attachment_size_limit": 10_485_760,
    "user": user(author), "data": data
  })
}

/// Builds the payload Discord sends after a component click.
///
/// # Errors
///
/// Returns a fixture decoding error if the payload is invalid.
fn button(author: &str, custom_id: &str) -> Result<ComponentInteraction> {
  let mut value = interaction(
    author,
    &json!({"custom_id": custom_id, "component_type": 2}),
  );
  value
    .as_object_mut()
    .context("expected interaction object")?
    .insert("message".to_owned(), json!(Message::default()));
  Ok(serde_json::from_value(value)?)
}

fn context_command(name: &str, text: &str) -> Value {
  let mut message = Message::default();
  message.content = text.to_owned();
  json!({
    "id": "9", "name": name, "type": 3, "target_id": "20",
    "resolved": {"messages": {"20": message}}
  })
}

fn slash(name: &str, options: &Value) -> Value {
  json!({"id": "9", "name": name, "type": 1, "options": options})
}

/// Reads a required string from a Discord response.
///
/// # Errors
///
/// Returns an error if the field is missing or is not a string.
fn field<'a>(value: &'a Value, pointer: &str) -> Result<&'a str> {
  value
    .pointer(pointer)
    .and_then(Value::as_str)
    .with_context(|| format!("Missing {pointer} in {value}"))
}

/// Checks that unsuccessful commands answer visibly only to the caller.
///
/// # Errors
///
/// Returns an error when the response text is missing.
///
/// # Panics
///
/// Panics if the response is public or omits the expected reason.
fn private_error(reply: &Value, expected: &str) -> Result<()> {
  assert_eq!(reply.get("type"), Some(&json!(4)));
  assert_eq!(reply.pointer("/data/flags"), Some(&json!(64)));
  assert!(field(reply, "/data/content")?.contains(expected));
  Ok(())
}

/// Checks the public reply, mention policy, and private autocomplete choices.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[tokio::test]
async fn posts_only_the_owners_quote_and_suppresses_every_mention() -> Result<()> {
  let mut fixture = Fixture::start().await?;
  fixture.save(OWNER, "Owner Quote", RAW).await?;
  fixture
    .save(OTHER, "Other Quote", "Someone else's quote")
    .await?;

  let name = |value| json!([{"name": "name", "type": 3, "value": value}]);
  let post = fixture
    .command(OWNER, &slash(POST, &name("OWNER QUOTE")))
    .await?;
  assert_eq!(post.get("type"), Some(&json!(4)));
  assert_eq!(post.pointer("/data/flags"), None);
  assert_eq!(field(&post, "/data/content")?, RAW);
  assert_eq!(
    post.pointer("/data/allowed_mentions/parse"),
    Some(&json!([]))
  );
  assert_eq!(
    post.pointer("/data/allowed_mentions/users"),
    Some(&json!([]))
  );
  assert_eq!(
    post.pointer("/data/allowed_mentions/roles"),
    Some(&json!([]))
  );

  private_error(
    &fixture
      .command(OTHER, &slash(POST, &name("owner quote")))
      .await?,
    "do not have",
  )?;
  private_error(
    &fixture.command(OWNER, &slash(POST, &json!([]))).await?,
    "quote name",
  )?;
  let command = serde_json::from_value(interaction(
    OWNER,
    &slash(
      POST,
      &json!([
        {"name": "name", "type": 3, "value": "quote", "focused": true}
      ]),
    ),
  ))?;
  fixture
    .commands
    .autocomplete(&fixture.http, command)
    .await?;
  let choices = fixture.replies.try_recv()?;
  assert_eq!(choices.get("type"), Some(&json!(8)));
  assert_eq!(
    choices.pointer("/data/choices"),
    Some(&json!([{"name": "Owner Quote", "value": "Owner Quote"}]))
  );
  Ok(())
}

/// Checks that context actions and form submissions use the invoking owner.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[tokio::test]
async fn denies_foreign_context_and_modal_requests_without_mutating_saved_quotes() -> Result<()> {
  let mut fixture = Fixture::start().await?;
  private_error(
    &fixture.command(OWNER, &context_command(SAVE, "\n")).await?,
    "message with",
  )?;
  private_error(
    &fixture
      .command(OWNER, &json!({"id": "9", "name": SAVE, "type": 3}))
      .await?,
    "message with",
  )?;
  fixture.save(OWNER, "Private", RAW).await?;
  private_error(
    &fixture.command(OWNER, &context_command(SAVE, RAW)).await?,
    "already saved",
  )?;
  private_error(
    &fixture
      .command(OTHER, &context_command(DELETE, RAW))
      .await?,
    "do not have",
  )?;

  let prompt = fixture
    .command(OWNER, &context_command(DELETE, RAW))
    .await?;
  assert_eq!(prompt.get("type"), Some(&json!(9)));
  let id = field(&prompt, "/data/custom_id")?;
  let denied = fixture.submit(OTHER, id, FIELD, "DELETE").await?;
  assert!(field(&denied, "/content")?.contains("another user"));
  let cancelled = fixture.submit(OWNER, id, "different", "DELETE").await?;
  assert!(field(&cancelled, "/content")?.contains("confirm"));
  // A wrong confirmation keeps the form: its Try again button reopens the same form.
  let retry = field(&cancelled, "/components/0/components/0/custom_id")?;
  let token = id.strip_prefix(FORM_PREFIX).context("form prefix")?;
  assert_eq!(retry, format!("{BUTTON_PREFIX}{token}:retry"));
  let foreign = fixture.click(OTHER, retry).await?;
  assert!(field(&foreign, "/data/content")?.contains("another user"));
  let reopened = fixture.click(OWNER, retry).await?;
  assert_eq!(reopened.get("type"), Some(&json!(9)));
  assert_eq!(field(&reopened, "/data/custom_id")?, id);
  let deleted = fixture.submit(OWNER, id, FIELD, "delete").await?;
  let content = field(&deleted, "/content")?;
  assert!(
    content.starts_with("Deleted your saved quote... "),
    "{content}"
  );
  assert!(
    persona::CALM
      .iter()
      .any(|k| content.ends_with(&format!(" {k}"))),
    "{content}"
  );
  assert!(deleted.pointer("/components/0").is_none());
  let stale = fixture.submit(OWNER, id, FIELD, "DELETE").await?;
  assert!(field(&stale, "/content")?.contains("out of date"));
  assert!(stale.pointer("/components/0").is_none());
  let gone = fixture.click(OWNER, retry).await?;
  assert!(field(&gone, "/data/content")?.contains("out of date"));
  private_error(
    &fixture
      .command(OWNER, &context_command(DELETE, RAW))
      .await?,
    "do not have",
  )?;
  Ok(())
}

/// Navigates between pages and rejects a form for a superseded quote revision.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[tokio::test]
async fn private_list_rotates_controls_and_keeps_forms_bound_to_the_selected_quote() -> Result<()> {
  let mut fixture = Fixture::start().await?;
  let list = || slash(LIST, &json!([]));
  private_error(
    &fixture.command(OWNER, &list()).await?,
    "any saved quotes yet",
  )?;
  fixture.save(OWNER, "Beta", "second").await?;
  fixture.save(OWNER, "Alpha", "first").await?;
  let first = fixture.command(OWNER, &list()).await?;
  assert_eq!(first.pointer("/data/flags"), Some(&json!(64)));
  assert_eq!(field(&first, "/data/embeds/0/title")?, "Alpha");
  assert_eq!(field(&first, "/data/embeds/0/footer/text")?, "Quote 1 of 2");
  assert_eq!(
    first.pointer("/data/components/0/components/0/disabled"),
    Some(&json!(true))
  );
  let next_id = field(&first, "/data/components/0/components/2/custom_id")?;
  private_error(&fixture.click(OTHER, next_id).await?, "another user")?;
  let second = fixture.click(OWNER, next_id).await?;
  assert_eq!(second.get("type"), Some(&json!(7)));
  assert_eq!(field(&second, "/data/embeds/0/title")?, "Beta");
  private_error(&fixture.click(OWNER, next_id).await?, "out of date")?;
  let delete = field(&second, "/data/components/0/components/4/custom_id")?;
  private_error(&fixture.click(OTHER, delete).await?, "another user")?;
  let stale = fixture.click(OWNER, delete).await?;
  let rename = fixture
    .click(
      OWNER,
      field(&second, "/data/components/0/components/3/custom_id")?,
    )
    .await?;
  let renamed = fixture
    .submit(OWNER, field(&rename, "/data/custom_id")?, FIELD, "Zeta")
    .await?;
  assert!(field(&renamed, "/content")?.contains("Renamed it to “Zeta”"));
  let rejected = fixture
    .submit(OWNER, field(&stale, "/data/custom_id")?, FIELD, "DELETE")
    .await?;
  assert!(field(&rejected, "/content")?.contains("out of date"));
  let refreshed = fixture
    .click(
      OWNER,
      field(&second, "/data/components/0/components/1/custom_id")?,
    )
    .await?;
  assert_eq!(field(&refreshed, "/data/embeds/0/title")?, "Zeta");
  let prior = fixture
    .click(
      OWNER,
      field(&refreshed, "/data/components/0/components/0/custom_id")?,
    )
    .await?;
  assert_eq!(field(&prior, "/data/embeds/0/title")?, "Alpha");
  Ok(())
}

/// Checks malformed controls, unrelated components, and the timeout response.
///
/// # Errors
/// Returns any fixture setup or unexpected operation error.
///
/// # Panics
/// Panics if an observed outcome differs from the expected one.
#[tokio::test(start_paused = true)]
async fn handles_bad_controls_and_lookup_deadlines_without_exposing_errors() -> Result<()> {
  let mut fixture = Fixture::start().await?;
  fixture
    .commands
    .component(&fixture.http, button(OWNER, "foreign")?)
    .await?;
  assert_eq!(fixture.replies.try_recv(), Err(TryRecvError::Empty));
  for id in ["quotes:page:missing", "quotes:page:missing:invalid"] {
    private_error(&fixture.click(OWNER, id).await?, "out of date")?;
  }
  let result = within_lookup(std::future::pending::<Result<CreateInteractionResponse>>()).await;
  let formatted = serde_json::to_value(response(result))?;
  private_error(&formatted, "try again")?;
  Ok(())
}
