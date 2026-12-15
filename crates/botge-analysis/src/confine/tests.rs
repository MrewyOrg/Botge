//! Pins the strong-coupling rows to `spec.json` and checks the flux-tube card layout.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use std::collections::BTreeMap;

use anyhow::Context as _;
use botge_domain::emotes::Source as Provider;
use serde_json::Value;

use super::*;

/// Lean-exported certificates, embedded so Miri does no host file I/O.
const SPEC: &str = include_str!("../../../../analysis/proofs/spec.json");

fn emote(name: &str) -> Emote {
  Emote {
    id: format!("id-{name}"),
    name: name.into(),
    source: Provider::SevenTv,
    image: format!("https://cdn.7tv.app/emote/{name}/2x.webp"),
    sizes: BTreeMap::new(),
    animated: false,
    overlaying: false,
    tags: Vec::new(),
    added: false,
  }
}

#[test]
fn rows_match_the_kernel_checked_certificates() -> anyhow::Result<()> {
  let spec: Value = serde_json::from_str(SPEC)?;
  let rows = spec
    .get("su3d_evaluated_rows")
    .and_then(Value::as_array)
    .context("rows")?;
  assert_eq!(rows.len(), ROWS.len());
  for (row, certified) in rows.iter().zip(ROWS) {
    let field = |key: &str| -> anyhow::Result<u64> {
      row.get(key).and_then(Value::as_u64).context(key.to_owned())
    };
    assert_eq!(field("dim")?, u64::from(certified.dimension.get()));
    assert_eq!(field("beta_num")?, 1);
    assert_eq!(field("beta_den")?, u64::from(certified.beta_den));
    assert_eq!(
      (field("sigma_lb_lo_1e6")?, field("sigma_lb_hi_1e6")?),
      (certified.tension.0.into(), certified.tension.1.into())
    );
    assert_eq!(
      (field("mass_gap_lb_lo_1e6")?, field("mass_gap_lb_hi_1e6")?),
      (certified.clustering.0.into(), certified.clustering.1.into())
    );
  }
  Ok(())
}

#[test]
fn parses_certified_couplings_per_dimension() -> anyhow::Result<()> {
  let labels = |dimension| {
    StrongCoupling::choices(dimension)
      .map(StrongCoupling::label)
      .collect::<Vec<_>>()
  };
  assert_eq!(labels(Dimension::Three), ["1/1000", "1/500", "1/250"]);
  assert_eq!(labels(Dimension::Four), ["1/1000", "1/500", "1/400"]);
  let row = StrongCoupling::parse_option(Dimension::Four, "0.0025").context("1/400")?;
  assert_eq!(row.label(), "1/400");
  assert_eq!(StrongCoupling::parse_option(Dimension::Four, "1/250"), None);
  let label = StrongCoupling::parse_option(Dimension::Three, " 1/250 ").context("1/250")?;
  assert_eq!(label.decimal(), "0.004");
  assert_eq!(
    StrongCoupling::strongest(Dimension::Four).tension(),
    (1.332_109, 1.332_11)
  );
  assert_eq!(
    Dimension::try_from(2),
    Err(OutOfRange::new("dimension", 3, 4))
  );
  assert_eq!(Length::try_from(9), Err(OutOfRange::new("length", 1, 8)));
  Ok(())
}

#[test]
fn draws_one_row_faded_by_the_certified_tension() -> anyhow::Result<()> {
  let (start, end) = (emote("Aww"), emote("Ez"));
  let coupling = StrongCoupling::strongest(Dimension::Four);
  let tube = FluxTube::new(&start, &end, coupling, Length::try_from(3)?);
  assert_eq!(tube.columns(), 5);
  let cells = tube.cells();
  assert_eq!(cells.len(), tube.columns());
  let opacity = |at: usize| cells.get(at).map(|cell| cell.opacity);
  let source = |at: usize| cells.get(at).map(|cell| cell.source);
  assert_eq!(source(0), Some(Source::Start));
  assert_eq!(source(1), Some(Source::Start));
  assert_eq!(source(4), Some(Source::End));
  assert_eq!(opacity(0), Some(1.0));
  assert_eq!(opacity(4), Some(1.0));
  // The tube fades monotonically by the area factor of the lower tension bound.
  assert_eq!(opacity(1), Some((-1.332_109_f64).exp()));
  assert!(opacity(2) < opacity(1) && opacity(3) < opacity(2));
  // The clustering bound would draw below 8% at d = 1 for every row, so it is caption-only.
  for row in
    StrongCoupling::choices(Dimension::Three).chain(StrongCoupling::choices(Dimension::Four))
  {
    assert!(row.clustering_rate().0 > 3.5, "{}", row.label());
  }
  let caption = tube.to_string();
  assert!(caption.contains("D = 4 · β = 1/1000 · R = 3"), "{caption}");
  assert!(
    caption.contains("String-tension lower bound σ_sc ∈ (1.332109, 1.332110)"),
    "{caption}"
  );
  assert!(
    caption.contains("Clustering-rate lower bound m_G ∈ (7.208451, 7.208452)"),
    "{caption}"
  );
  // The caption never presents a bound as the string tension or a mass gap.
  assert!(!caption.contains("Glueball gap"), "{caption}");
  assert!(
    caption.contains("not a continuum Yang–Mills result"),
    "{caption}"
  );
  assert_eq!(
    tube.emotes().map(|emote| emote.name.as_str()),
    ["Aww", "Ez"]
  );
  Ok(())
}
