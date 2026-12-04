//! Measures catalog mapping with the pinned nightly's benchmark harness (`nightly-bench`) and
//! checks future sizes on every toolchain.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture failures and assertion panics describe test failures"
)]

#[cfg(feature = "nightly-bench")]
use std::hint::black_box;

#[cfg(feature = "nightly-bench")]
use test::Bencher;

use super::*;

#[cfg(feature = "nightly-bench")]
#[bench]
fn shared_catalog_request(b: &mut Bencher) {
  let snapshot: Arc<[botge_domain::emotes::Emote]> = (0..1000)
    .map(|id| botge_test_support::example(&format!("Wave{id}"), &id.to_string()))
    .collect();
  b.iter(|| {
    let catalog = botge_app::Catalog::new(vec![], vec![Arc::clone(&snapshot)]);
    black_box(botge_domain::emotes::browser_catalog(&catalog));
  });
}

#[cfg(feature = "nightly-bench")]
#[bench]
fn cloned_catalog_request(b: &mut Bencher) {
  let snapshot: Arc<[botge_domain::emotes::Emote]> = (0..1000)
    .map(|id| botge_test_support::example(&format!("Wave{id}"), &id.to_string()))
    .collect();
  b.iter(|| {
    let catalog = snapshot.to_vec();
    black_box(botge_domain::emotes::browser_catalog(&catalog));
  });
}

#[cfg(feature = "nightly-bench")]
#[bench]
fn browser_catalog(b: &mut Bencher) {
  let catalog: Vec<_> = (0..1000)
    .map(|id| botge_test_support::example(&format!("Wave{id}"), &id.to_string()))
    .collect();
  b.iter(|| black_box(botge_domain::emotes::browser_catalog(black_box(&catalog))));
}

#[test]
fn catalog_future_fits_the_worker_budget() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let store = Arc::new(Store::open(&directory.path().join("future.redb"))?);
  let emotes = Application::new(config::Providers::default(), store)?;
  let future = emotes.catalog(None);
  let bytes = size_of_val(&future);
  // Keep per-request state below one memory page; a regression needs an explicit review.
  assert!(bytes <= 4096, "catalog future grew to {bytes} bytes");
  println!("catalog future: {bytes} bytes");
  Ok(())
}
