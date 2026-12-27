//! Resolves emote inputs, bounds rendering work, and converts failures into reply text.

use std::num::NonZeroU64;

use anyhow::Result;

use super::{Answer, Commands, persona};
impl Commands {
  /// Translates Discord command arguments into one shared application composition request.
  ///
  /// # Errors
  /// Returns application catalog, preference, provider or rendering failures.
  pub(super) async fn compose(
    &self,
    input: &str,
    guild: Option<NonZeroU64>,
    user: Option<NonZeroU64>,
    scale: Option<u16>,
    fit: botge_app::Fit,
  ) -> Result<Answer> {
    self
      .application
      .compose(botge_app::ComposeRequest {
        input,
        guild,
        user,
        scale,
        fit,
        cache: self.cache.as_ref(),
      })
      .await
  }
}

pub(super) use botge_app::COMPOSITION_DEADLINE as DEADLINE;

/// Reply for work that exceeded [`DEADLINE`] or an inner timeout.
pub(super) const TIMED_OUT: &str = "That emote request timed out... could you try again?";

/// Reply for lookup, download or rendering failures, without their details.
pub(super) const FAILED: &str = "I couldn't load or render those emotes... sorry about that.";

/// Applies the reply deadline and converts failures to user-facing messages.
pub(super) async fn render_reply(answer: impl Future<Output = Result<Answer>>) -> Answer {
  render_result(tokio::time::timeout(DEADLINE, answer).await)
}

/// Converts completed or timed-out work into a client-safe reply without exposing error details.
fn render_result(result: Result<Result<Answer>, tokio::time::error::Elapsed>) -> Answer {
  match result {
    Ok(Ok(Answer::Image(image))) => Answer::Image(image),
    Ok(Ok(Answer::Text(text))) => Answer::Text(persona::soft(text)),
    Ok(Err(error)) => {
      tracing::warn!(%error, message = "emote request failed");
      if error.is::<tokio::time::error::Elapsed>() {
        Answer::Text(persona::soft(TIMED_OUT))
      } else {
        Answer::Text(persona::soft(FAILED))
      }
    }
    Err(_) => Answer::Text(persona::soft(TIMED_OUT)),
  }
}

#[cfg(test)]
mod tests;
