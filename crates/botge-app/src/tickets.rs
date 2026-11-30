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
    if !Self::has_room(&mut waiting, now, admissible) {
      return None;
    }
    let ticket = Self::insert(&mut waiting, grant, now + lifetime);
    drop(waiting);
    Some(ticket)
  }

  /// Checks pool capacity after discarding expired grants using the operation's clock.
  fn has_room(
    waiting: &mut Waiting<T>,
    now: Instant,
    admissible: impl FnOnce(&Waiting<T>) -> bool,
  ) -> bool {
    waiting.retain(|_, (_, expires)| *expires > now);
    waiting.len() < MAX_TICKETS && admissible(waiting)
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

/// Failure categories for bounded personal controls.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TicketProblem {
  /// The owner or pool has reached its active control limit.
  Busy,
  /// The token expired, was redeemed, or does not support the requested action.
  Stale,
  /// The token belongs to a different owner.
  Owner,
}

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
  ) -> Result<String, TicketProblem> {
    self
      .0
      .issue_for((owner, grant), lifetime, |waiting| {
        Self::owner_has_room(waiting, owner)
      })
      .ok_or(TicketProblem::Busy)
  }

  /// Counts the live controls owned by the requester.
  fn owner_has_room(waiting: &Waiting<(NonZeroU64, T)>, owner: NonZeroU64) -> bool {
    waiting
      .values()
      .filter(|((issued_to, _), _)| *issued_to == owner)
      .take(MAX_OWNER_TICKETS)
      .count()
      < MAX_OWNER_TICKETS
  }

  /// Reads a grant while leaving the control usable for later requests.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, or foreign control.
  pub(crate) fn read(&self, owner: NonZeroU64, ticket: &str) -> Result<T, TicketProblem> {
    let waiting = self
      .0
      .waiting
      .lock()
      .unwrap_or_else(PoisonError::into_inner);
    Self::authorized(waiting.get(ticket), owner, Instant::now()).cloned()
  }

  /// Issues a dependent control and keeps its source live through the submission window.
  ///
  /// The callback checks the source grant and returns the new grant and its response data.
  /// The source is extended only when the new control is admitted.
  ///
  /// # Errors
  ///
  /// Returns an error if the source is unavailable or unsuitable, or the pool is full.
  pub(crate) fn issue_derived<R>(
    &self,
    owner: NonZeroU64,
    source: &str,
    lifetime: Duration,
    derive: impl FnOnce(&T) -> Option<(T, R)>,
  ) -> Result<(String, R), TicketProblem> {
    let mut waiting = self
      .0
      .waiting
      .lock()
      .unwrap_or_else(PoisonError::into_inner);
    let now = Instant::now();
    let grant = Self::authorized(waiting.get(source), owner, now)?;
    let (derived, response) = derive(grant).ok_or(TicketProblem::Stale)?;
    if !Tickets::has_room(&mut waiting, now, |waiting| {
      Self::owner_has_room(waiting, owner)
    }) {
      return Err(TicketProblem::Busy);
    }
    let deadline = now + lifetime;
    let (_, expires) = waiting.get_mut(source).ok_or(TicketProblem::Stale)?;
    *expires = (*expires).max(deadline);
    let ticket = Tickets::insert(&mut waiting, (owner, derived), deadline);
    drop(waiting);
    Ok((ticket, response))
  }

  /// Redeems a grant once, preserving it if the requester fails the ownership check.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, or foreign control.
  pub(crate) fn redeem(&self, owner: NonZeroU64, ticket: &str) -> Result<T, TicketProblem> {
    let mut waiting = self
      .0
      .waiting
      .lock()
      .unwrap_or_else(PoisonError::into_inner);
    Self::authorized(waiting.get(ticket), owner, Instant::now())?;
    waiting
      .remove(ticket)
      .map(|((_, grant), _)| grant)
      .ok_or(TicketProblem::Stale)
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
  ) -> Result<Option<String>, TicketProblem> {
    let mut waiting = self
      .0
      .waiting
      .lock()
      .unwrap_or_else(PoisonError::into_inner);
    Self::authorized(waiting.get(ticket), owner, Instant::now())?;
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
    now: Instant,
  ) -> Result<&T, TicketProblem> {
    let ((issued_to, grant), expires) = entry.ok_or(TicketProblem::Stale)?;
    if *expires <= now {
      return Err(TicketProblem::Stale);
    }
    if owner != *issued_to {
      return Err(TicketProblem::Owner);
    }
    Ok(grant)
  }
}
