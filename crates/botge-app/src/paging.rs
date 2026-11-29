//! One-item pages over a bounded, ordered snapshot.

/// Selects another page relative to the one the caller received.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PageMove {
  /// Read the preceding page.
  Previous,
  /// Read the current page against the latest collection.
  Refresh,
  /// Read the following page.
  Next,
}

impl PageMove {
  /// Moves a zero-based index before applying the current collection size.
  pub(crate) const fn apply(self, index: usize) -> usize {
    match self {
      Self::Previous => index.saturating_sub(1),
      Self::Refresh => index,
      Self::Next => index.saturating_add(1),
    }
  }
}

/// One item and its position in the current list.
#[derive(Debug)]
pub struct Page<T> {
  /// The selected item.
  pub item: T,
  /// The zero-based position.
  pub index: usize,
  /// The number of items in the list.
  pub total: usize,
}

impl<T> Page<T> {
  /// Selects an item, clamping to the last position if the collection has shrunk.
  pub(crate) fn at(mut items: impl ExactSizeIterator<Item = T>, index: usize) -> Option<Self> {
    let total = items.len();
    let index = index.min(total.saturating_sub(1));
    Some(Self {
      item: items.nth(index)?,
      index,
      total,
    })
  }
}
