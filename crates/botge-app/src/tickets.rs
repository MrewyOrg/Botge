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
  waiting: Mutex<TicketTable<T, Instant>>,
}

type Waiting<T, Time> = HashMap<String, (T, Time)>;

/// Operation timestamp and target expiration bound for pure table transitions.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TicketWindow<Time> {
  pub(crate) now: Time,
  pub(crate) expires: Time,
}

/// Pure, lock-free state table for bounded, expiring tickets.
#[derive(Debug)]
pub(crate) struct TicketTable<T, Time> {
  waiting: Waiting<T, Time>,
}

impl<T, Time> Default for TicketTable<T, Time> {
  fn default() -> Self {
    Self {
      waiting: HashMap::new(),
    }
  }
}

impl<T, Time: Ord + Copy> TicketTable<T, Time> {
  /// Issues a ticket for `grant` expiring at `expires` when the pool has room.
  pub(crate) fn issue_for(
    &mut self,
    grant: T,
    expires: Time,
    now: Time,
    fresh: impl FnOnce() -> String,
    admissible: impl FnOnce(&Waiting<T, Time>) -> bool,
  ) -> Option<String> {
    if !self.has_room(now, admissible) {
      return None;
    }
    Some(self.insert(grant, expires, fresh))
  }

  /// Checks pool capacity after discarding expired grants using `now`.
  fn has_room(&mut self, now: Time, admissible: impl FnOnce(&Waiting<T, Time>) -> bool) -> bool {
    self.waiting.retain(|_, (_, expires)| *expires > now);
    self.waiting.len() < MAX_TICKETS && admissible(&self.waiting)
  }

  /// Adds a grant to a pool whose capacity has already been checked.
  fn insert(&mut self, grant: T, expires: Time, fresh: impl FnOnce() -> String) -> String {
    let ticket = fresh();
    self.waiting.insert(ticket.clone(), (grant, expires));
    ticket
  }

  /// Redeems a ticket once. Returns `None` for an unknown, used, or expired ticket.
  pub(crate) fn redeem(&mut self, ticket: &str, now: Time) -> Option<T> {
    let (grant, expires) = self.waiting.remove(ticket)?;
    (expires > now).then_some(grant)
  }

  /// Number of entries currently stored, including any unpurged expired entries.
  #[cfg(test)]
  pub(crate) fn len(&self) -> usize {
    self.waiting.len()
  }

  /// Whether no ticket is waiting.
  #[cfg(test)]
  pub(crate) fn is_empty(&self) -> bool {
    self.waiting.is_empty()
  }
}

impl<T> Default for Tickets<T> {
  fn default() -> Self {
    Self {
      waiting: Mutex::new(TicketTable::default()),
    }
  }
}

impl<T> Tickets<T> {
  /// Issues a random ticket for `grant`, valid for [`TICKET_LIFETIME`].
  ///
  /// Returns `None` while [`MAX_TICKETS`] unexpired tickets are waiting.
  pub(crate) fn issue(&self, grant: T) -> Option<String> {
    let mut table = self.waiting.lock().unwrap_or_else(PoisonError::into_inner);
    let now = Instant::now();
    let ticket = table.issue_for(grant, now + TICKET_LIFETIME, now, token, |_| true);
    drop(table);
    ticket
  }

  /// Redeems a ticket once. Returns `None` for an unknown, used, or expired ticket.
  pub(crate) fn redeem(&self, ticket: &str) -> Option<T> {
    self
      .waiting
      .lock()
      .unwrap_or_else(PoisonError::into_inner)
      .redeem(ticket, Instant::now())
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

/// Pure, lock-free state table for owner-bound, expiring controls.
#[derive(Debug)]
pub(crate) struct PersonalTicketTable<T, Time>(TicketTable<(NonZeroU64, T), Time>);

impl<T, Time> Default for PersonalTicketTable<T, Time> {
  fn default() -> Self {
    Self(TicketTable::default())
  }
}

/// Pairs each grant with the Discord user who may inspect or redeem it.
#[derive(Debug)]
pub(crate) struct PersonalTickets<T>(Mutex<PersonalTicketTable<T, Instant>>);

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
    Self(Mutex::new(PersonalTicketTable::default()))
  }
}

impl<T, Time: Ord + Copy> PersonalTicketTable<T, Time> {
  /// Issues a control for `owner` expiring at `expires` without exposing their ID.
  ///
  /// # Errors
  ///
  /// Returns an error when the owner or the pool has reached its ticket limit.
  pub(crate) fn issue(
    &mut self,
    owner: NonZeroU64,
    grant: T,
    expires: Time,
    now: Time,
    fresh: impl FnOnce() -> String,
  ) -> Result<String, TicketProblem> {
    self
      .0
      .issue_for((owner, grant), expires, now, fresh, |waiting| {
        Self::owner_has_room(waiting, owner)
      })
      .ok_or(TicketProblem::Busy)
  }

  /// Counts the live controls owned by the requester.
  fn owner_has_room(waiting: &Waiting<(NonZeroU64, T), Time>, owner: NonZeroU64) -> bool {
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
  pub(crate) fn read(
    &self,
    owner: NonZeroU64,
    ticket: &str,
    now: Time,
  ) -> Result<&T, TicketProblem> {
    Self::authorized(self.0.waiting.get(ticket), owner, now)
  }

  /// Issues a dependent control and extends its source deadline to at least `window.expires`.
  ///
  /// # Errors
  ///
  /// Returns an error if the source is unavailable or unsuitable, or the pool is full.
  pub(crate) fn issue_derived<R>(
    &mut self,
    owner: NonZeroU64,
    source: &str,
    window: TicketWindow<Time>,
    fresh: impl FnOnce() -> String,
    derive: impl FnOnce(&T) -> Option<(T, R)>,
  ) -> Result<(String, R), TicketProblem> {
    let grant = Self::authorized(self.0.waiting.get(source), owner, window.now)?;
    let (derived, response) = derive(grant).ok_or(TicketProblem::Stale)?;
    if !self
      .0
      .has_room(window.now, |waiting| Self::owner_has_room(waiting, owner))
    {
      return Err(TicketProblem::Busy);
    }
    let (_, expires) = self.0.waiting.get_mut(source).ok_or(TicketProblem::Stale)?;
    *expires = (*expires).max(window.expires);
    let ticket = self.0.insert((owner, derived), window.expires, fresh);
    Ok((ticket, response))
  }

  /// Redeems a grant once, preserving it if the requester fails the ownership check. Its
  /// deadline comes with it, so [`Self::put_back`] can return it unchanged.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, or foreign control.
  pub(crate) fn take(
    &mut self,
    owner: NonZeroU64,
    ticket: &str,
    now: Time,
  ) -> Result<(T, Time), TicketProblem> {
    Self::authorized(self.0.waiting.get(ticket), owner, now)?;
    self
      .0
      .waiting
      .remove(ticket)
      .map(|((_, grant), expires)| (grant, expires))
      .ok_or(TicketProblem::Stale)
  }

  /// Returns a grant from [`Self::take`] under its old token and deadline, unless that deadline
  /// has passed or the owner's or the pool's limit was reached while it was out; the grant is
  /// then dropped, as if it had expired.
  pub(crate) fn put_back(
    &mut self,
    owner: NonZeroU64,
    ticket: &str,
    grant: T,
    expires: Time,
    now: Time,
  ) {
    if expires > now
      && self
        .0
        .has_room(now, |waiting| Self::owner_has_room(waiting, owner))
    {
      let _previous = self
        .0
        .waiting
        .insert(ticket.to_owned(), ((owner, grant), expires));
    }
  }

  /// Retires a control after checking `allow`, optionally replacing it in the same slot.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, foreign, or predicate-rejected control.
  #[expect(
    clippy::too_many_arguments,
    reason = "pure kernel takes explicit clock, token generator, and predicate"
  )]
  pub(crate) fn rotate_when(
    &mut self,
    owner: NonZeroU64,
    ticket: &str,
    replacement: Option<T>,
    window: TicketWindow<Time>,
    fresh: impl FnOnce() -> String,
    allow: impl FnOnce(&T) -> bool,
  ) -> Result<Option<String>, TicketProblem> {
    let grant = Self::authorized(self.0.waiting.get(ticket), owner, window.now)?;
    if !allow(grant) {
      return Err(TicketProblem::Stale);
    }
    self.0.waiting.remove(ticket);
    Ok(replacement.map(|grant| self.0.insert((owner, grant), window.expires, fresh)))
  }

  /// Number of live controls currently owned by `owner` at `now`.
  #[cfg(test)]
  pub(crate) fn live_count(&self, owner: NonZeroU64, now: Time) -> usize {
    self
      .0
      .waiting
      .values()
      .filter(|((issued_to, _), expires)| *issued_to == owner && *expires > now)
      .count()
  }

  /// Stored deadline for `ticket`, if still present in the table.
  #[cfg(test)]
  pub(crate) fn deadline_of(&self, ticket: &str) -> Option<Time> {
    self.0.waiting.get(ticket).map(|(_, expires)| *expires)
  }

  /// Checks expiry and ownership while the ticket table is locked.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, or foreign control.
  fn authorized(
    entry: Option<&((NonZeroU64, T), Time)>,
    owner: NonZeroU64,
    now: Time,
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
    let mut table = self.0.lock().unwrap_or_else(PoisonError::into_inner);
    let now = Instant::now();
    table.issue(owner, grant, now + lifetime, now, token)
  }

  /// Reads a grant while leaving the control usable for later requests.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, or foreign control.
  pub(crate) fn read(&self, owner: NonZeroU64, ticket: &str) -> Result<T, TicketProblem> {
    let table = self.0.lock().unwrap_or_else(PoisonError::into_inner);
    table.read(owner, ticket, Instant::now()).cloned()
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
    let mut table = self.0.lock().unwrap_or_else(PoisonError::into_inner);
    let now = Instant::now();
    table.issue_derived(
      owner,
      source,
      TicketWindow {
        now,
        expires: now + lifetime,
      },
      token,
      derive,
    )
  }

  /// Takes a grant out once, with its deadline, so a rejected input can [`Self::put_back`] it.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, or foreign control.
  pub(crate) fn take(
    &self,
    owner: NonZeroU64,
    ticket: &str,
  ) -> Result<(T, Instant), TicketProblem> {
    let mut table = self.0.lock().unwrap_or_else(PoisonError::into_inner);
    table.take(owner, ticket, Instant::now())
  }

  /// Returns a grant from [`Self::take`] under its old token, unless it has expired since.
  pub(crate) fn put_back(&self, owner: NonZeroU64, ticket: &str, grant: T, expires: Instant) {
    let mut table = self.0.lock().unwrap_or_else(PoisonError::into_inner);
    table.put_back(owner, ticket, grant, expires, Instant::now());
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
    self.rotate_when(owner, ticket, replacement, lifetime, |_| true)
  }

  /// Retires a control after checking `allow` under the lock, optionally replacing it.
  ///
  /// # Errors
  ///
  /// Returns an error for an unknown, expired, foreign, or predicate-rejected control.
  pub(crate) fn rotate_when(
    &self,
    owner: NonZeroU64,
    ticket: &str,
    replacement: Option<T>,
    lifetime: Duration,
    allow: impl FnOnce(&T) -> bool,
  ) -> Result<Option<String>, TicketProblem> {
    let mut table = self.0.lock().unwrap_or_else(PoisonError::into_inner);
    let now = Instant::now();
    table.rotate_when(
      owner,
      ticket,
      replacement,
      TicketWindow {
        now,
        expires: now + lifetime,
      },
      token,
      allow,
    )
  }
}

#[cfg(test)]
mod tests;
