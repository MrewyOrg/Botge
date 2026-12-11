//! Bounded expiring maps and the REST member records shared with the gateway handler.

use std::{
  collections::HashMap,
  hash::Hash,
  sync::{
    Arc, Mutex, PoisonError,
    atomic::{AtomicU64, Ordering},
  },
  time::{Duration, Instant},
};

use serenity::all::{GuildId, Member, UserId};

use super::USER_CACHE_LIMIT;

/// A bounded map whose entries expire a fixed time after they were stored.
///
/// When an insert finds the map full, expired entries are dropped first, then every entry.
pub(super) struct Expiring<K, V> {
  entries: Mutex<HashMap<K, (Instant, V)>>,
  limit: usize,
}

impl<K: Eq + Hash, V: Clone> Expiring<K, V> {
  pub(super) fn new(limit: usize) -> Self {
    Self {
      entries: Mutex::new(HashMap::new()),
      limit,
    }
  }

  /// Returns the value stored for `key` less than `ttl(value)` ago.
  pub(super) fn get(&self, key: &K, ttl: impl FnOnce(&V) -> Duration) -> Option<V> {
    let now = Instant::now();
    self
      .entries
      .lock()
      .unwrap_or_else(PoisonError::into_inner)
      .get(key)
      .filter(|(stored, value)| now.duration_since(*stored) < ttl(value))
      .map(|(_, value)| value.clone())
  }

  /// Stores `value`, replacing any earlier entry for `key`.
  pub(super) fn insert(&self, key: K, value: V, ttl: Duration) {
    let now = Instant::now();
    let mut entries = self.entries.lock().unwrap_or_else(PoisonError::into_inner);
    if entries.len() >= self.limit {
      entries.retain(|_, (stored, _)| now.duration_since(*stored) < ttl);
      if entries.len() >= self.limit {
        entries.clear();
      }
    }
    entries.insert(key, (now, value));
  }

  /// Drops any entry stored for `key`.
  fn remove(&self, key: &K) {
    self
      .entries
      .lock()
      .unwrap_or_else(PoisonError::into_inner)
      .remove(key);
  }
}

/// Member records fetched over REST, shared between the Activity API and the gateway handler.
///
/// The gateway handler forgets a member as soon as Discord reports them removed, kicked or banned,
/// so a removed member loses access at once instead of after
/// [`MEMBER_CACHE_TTL`](super::MEMBER_CACHE_TTL).
#[derive(Clone)]
pub struct MemberCache(pub(super) Arc<RestMembers>);

/// REST member records by guild and user, and a count of removals so a fetch that a removal
/// overtook is not cached.
pub(super) struct RestMembers {
  /// `None` records that the user is not a member.
  pub(super) records: Expiring<(GuildId, UserId), Option<Arc<Member>>>,
  removals: AtomicU64,
}

impl Default for MemberCache {
  fn default() -> Self {
    Self(Arc::new(RestMembers {
      records: Expiring::new(USER_CACHE_LIMIT),
      removals: AtomicU64::new(0),
    }))
  }
}

impl MemberCache {
  /// Forgets the REST record of `user` in `guild`, so the next request asks Discord again.
  ///
  /// A REST fetch already in flight when this runs is not cached when it returns.
  pub fn forget(&self, guild: GuildId, user: UserId) {
    self.0.removals.fetch_add(1, Ordering::AcqRel);
    self.0.records.remove(&(guild, user));
  }

  /// A mark to pass to [`Self::insert`] once a fetch started before it returns.
  pub(super) fn mark(&self) -> u64 {
    self.0.removals.load(Ordering::Acquire)
  }

  /// Caches `record` unless a member was forgotten since `mark`, when it may be stale.
  pub(super) fn insert(
    &self,
    mark: u64,
    key: (GuildId, UserId),
    record: Option<Arc<Member>>,
    window: Duration,
  ) {
    if self.mark() == mark {
      self.0.records.insert(key, record, window);
    }
  }
}

impl std::fmt::Debug for MemberCache {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("MemberCache").finish_non_exhaustive()
  }
}
