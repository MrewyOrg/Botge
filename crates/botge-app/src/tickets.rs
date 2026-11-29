//! Bounded tickets that carry authorization across requests.
//!
//! A browser cannot attach a bearer token to a WebSocket, so an authorized HTTP route issues a
//! ticket and the connection redeems it in its first message.

use std::{
  collections::HashMap,
  num::NonZeroU64,
  sync::{Mutex, PoisonError},
  time::Duration,
};

use tokio::time::Instant;

use crate::game::token;
use botge_domain::quotes::QuoteProblem;

/// Unredeemed tickets kept at once; expired ones are dropped before this is checked.
pub(crate) const MAX_TICKETS: usize = 512;
/// Active controls one owner can hold in each personal ticket pool.
pub(crate) const MAX_OWNER_TICKETS: usize = 16;
/// How long a ticket can wait for its connection.
pub(crate) const TICKET_LIFETIME: Duration = Duration::from_secs(30);

/// Tickets waiting for a connection, each holding what its redemption grants.
#[derive(Debug)]
pub(crate) struct Tickets<T> {
  waiting: Mutex<Waiting<T>>,
}

type Waiting<T> = HashMap<String, (T, Instant)>;

impl<T> Default for Tickets<T> {
  fn default() -> Self {
    Self {
      waiting: Mutex::new(HashMap::new()),
    }
  }
}

impl<T> Tickets<T> {
  /// Issues a random ticket for `grant`, valid for [`TICKET_LIFETIME`].
  ///
  /// Returns `None` while [`MAX_TICKETS`] unexpired tickets are waiting.
  pub(crate) fn issue(&self, grant: T) -> Option<String> {
    self.issue_for(grant, TICKET_LIFETIME, |_| true)
  }

  /// Purges expired grants and applies feature-specific admission while holding the lock.
  fn issue_for(
    &self,
    grant: T,
    lifetime: Duration,
    admissible: impl FnOnce(&Waiting<T>) -> bool,
  ) -> Option<String> {
    let mut waiting = self.waiting.lock().unwrap_or_else(PoisonError::into_inner);
    let now = Instant::now();
    waiting.retain(|_, (_, expires)| *expires > now);
    if waiting.len() >= MAX_TICKETS || !admissible(&waiting) {
      return None;
    }
    let ticket = Self::insert(&mut waiting, grant, now + lifetime);
    drop(waiting);
    Some(ticket)
  }

  /// Adds a grant to a pool whose capacity has already been checked.
  fn insert(waiting: &mut Waiting<T>, grant: T, expires: Instant) -> String {
    let ticket = token();
    waiting.insert(ticket.clone(), (grant, expires));
    ticket
  }

  /// Redeems a ticket once. Returns `None` for an unknown, used, or expired ticket.
  pub(crate) fn redeem(&self, ticket: &str) -> Option<T> {
    let (grant, expires) = self
      .waiting
      .lock()
      .unwrap_or_else(PoisonError::into_inner)
      .remove(ticket)?;
    (expires > Instant::now()).then_some(grant)
  }

  /// Whether no ticket is waiting.
  #[cfg(test)]
  pub(crate) fn is_empty(&self) -> bool {
    self
      .waiting
      .lock()
      .unwrap_or_else(PoisonError::into_inner)
      .is_empty()
  }
}

/// Pairs each grant with the Discord user who may inspect or redeem it.
#[derive(Debug)]
pub(crate) struct PersonalTickets<T>(Tickets<(NonZeroU64, T)>);

impl<T> Default for PersonalTickets<T> {
  fn default() -> Self {
    Self(Tickets::default())
  }
}

impl<T: Clone> PersonalTickets<T> {
  /// Issues a control for the caller without exposing their ID in its token.
  ///
  /// # Errors
  ///
  /// Returns an error when the owner or the pool has reached its ticket limit.
  pub(crate) fn issue(
    &self,
    owner: NonZeroU64,
    grant: T,
    lifetime: Duration,
  ) -> Result<String, QuoteProblem> {
    self
      .0
      .issue_for((owner, grant), lifetime, |waiting| {
        waiting
          .values()
          .filter(|((issued_to, _), _)| *issued_to == owner)
          .take(MAX_OWNER_TICKETS)
          .count()
          < MAX_OWNER_TICKETS
      })
      .ok_or(QuoteProblem::Busy)
  }

  /// Reads a grant while leaving the control usable for later requests.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, or foreign control.
  pub(crate) fn read(&self, owner: NonZeroU64, ticket: &str) -> Result<T, QuoteProblem> {
    let waiting = self
      .0
      .waiting
      .lock()
      .unwrap_or_else(PoisonError::into_inner);
    Self::authorized(waiting.get(ticket), owner).cloned()
  }

  /// Redeems a grant once, preserving it if the requester fails the ownership check.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, or foreign control.
  pub(crate) fn redeem(&self, owner: NonZeroU64, ticket: &str) -> Result<T, QuoteProblem> {
    let mut waiting = self
      .0
      .waiting
      .lock()
      .unwrap_or_else(PoisonError::into_inner);
    Self::authorized(waiting.get(ticket), owner)?;
    waiting
      .remove(ticket)
      .map(|((_, grant), _)| grant)
      .ok_or(QuoteProblem::Stale)
  }

  /// Retires the currently displayed control, optionally replacing it in the same slot.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, or foreign control.
  pub(crate) fn rotate(
    &self,
    owner: NonZeroU64,
    ticket: &str,
    replacement: Option<T>,
    lifetime: Duration,
  ) -> Result<Option<String>, QuoteProblem> {
    let mut waiting = self
      .0
      .waiting
      .lock()
      .unwrap_or_else(PoisonError::into_inner);
    Self::authorized(waiting.get(ticket), owner)?;
    waiting.remove(ticket);
    let replacement = replacement
      .map(|grant| Tickets::insert(&mut waiting, (owner, grant), Instant::now() + lifetime));
    drop(waiting);
    Ok(replacement)
  }

  /// Checks expiry and ownership while the ticket table is locked.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, or foreign control.
  fn authorized(
    entry: Option<&((NonZeroU64, T), Instant)>,
    owner: NonZeroU64,
  ) -> Result<&T, QuoteProblem> {
    let ((issued_to, grant), expires) = entry.ok_or(QuoteProblem::Stale)?;
    if *expires <= Instant::now() {
      return Err(QuoteProblem::Stale);
    }
    if owner != *issued_to {
      return Err(QuoteProblem::Owner);
    }
    Ok(grant)
  }
}
