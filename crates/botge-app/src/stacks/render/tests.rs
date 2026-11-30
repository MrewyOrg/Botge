//! Checks the catalog matching rules shared by stack previews and posts.

use botge_test_support::{SEVEN_ID, example};

use super::*;

/// Checks that the winning catalog record provides both the ID and overlay flag.
///
/// # Errors
///
/// Returns an error if an exact fixture name cannot be resolved.
///
/// # Panics
///
/// Panics if the feed shadows a guild entry or a partial name resolves.
#[test]
fn exact_names_use_catalog_precedence() -> Result<()> {
  let added = example("Cloud", SEVEN_ID);
  let mut feed = example("Cloud", "aaaaaaaaaaaaaaaaaaaaaaaa");
  feed.overlaying = true;
  let catalog = Catalog::new(vec![added.clone()], vec![Arc::from([feed])]);
  assert_eq!(resolve(&catalog, [StackInput::Name("cloud")])?, [&added]);
  assert_eq!(
    resolve(&catalog, [StackInput::Name("clou")]),
    Err(StackProblem::Unavailable(1))
  );
  Ok(())
}
