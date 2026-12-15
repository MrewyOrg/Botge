//! Pins the certified couplings and shapes to `spec.json` and checks the mosaic verifier against a
//! sidecar-generated response and its tamperings.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use std::collections::BTreeMap;

use anyhow::Context as _;
use botge_domain::emotes::Source;
use serde_json::Value;

use super::*;

/// Lean-exported certificates, embedded so Miri does no host file I/O.
const SPEC: &str = include_str!("../../../../analysis/proofs/spec.json");
/// `POST /v1/wilson` for a pool of 8, `2 × 2`, `β = 6`, seed 1.
const FIXTURE: &str = include_str!("mosaic.json");

fn emotes(count: usize) -> Vec<Emote> {
  (0..count)
    .map(|at| Emote {
      id: format!("id{at}"),
      name: format!("e{at}"),
      source: Source::SevenTv,
      image: format!("https://cdn.7tv.app/emote/id{at}/2x.webp"),
      sizes: BTreeMap::new(),
      animated: false,
      overlaying: false,
      tags: Vec::new(),
      added: false,
    })
    .collect()
}

fn plan(emotes: &[Emote]) -> anyhow::Result<MosaicPlan<'_>> {
  let shape = Shape::new(2, 2)?;
  Ok(MosaicPlan::new(
    Pool::spanning(emotes)?,
    MosaicConfig {
      shape,
      coupling: Coupling::Six,
    },
  ))
}

fn fixture() -> anyhow::Result<WilsonResponse> {
  Ok(serde_json::from_str(FIXTURE)?)
}

fn scaled(value: &Value, key: &str) -> anyhow::Result<f64> {
  let raw = value
    .get(key)
    .and_then(Value::as_u64)
    .context(key.to_owned())?;
  Ok(micro(u32::try_from(raw)?))
}

#[test]
fn couplings_and_shapes_match_the_certified_domain() -> anyhow::Result<()> {
  let spec: Value = serde_json::from_str(SPEC)?;
  let rows = spec
    .get("su3_evaluated_rows")
    .and_then(Value::as_array)
    .context("rows")?;
  assert_eq!(rows.len(), Coupling::ALL.len());
  for (row, coupling) in rows.iter().zip(Coupling::ALL) {
    let (num, den) = coupling.ratio();
    assert_eq!(
      row.get("beta_num").and_then(Value::as_u64),
      Some(num.into())
    );
    assert_eq!(
      row.get("beta_den").and_then(Value::as_u64),
      Some(den.into())
    );
    assert_eq!(
      coupling.mean_trace(),
      (
        scaled(row, "fund_ratio_lo_1e6")?,
        scaled(row, "fund_ratio_hi_1e6")?
      )
    );
  }
  let domain = spec.get("su3_domain").context("domain")?;
  let bound = |key: &str| domain.get(key).and_then(Value::as_u64);
  assert_eq!(bound("min_width"), Some(Shape::MIN_SIDE.into()));
  assert_eq!(bound("max_height"), Some(Shape::MAX_SIDE.into()));
  assert!(bound("max_plaquettes") >= Some(Shape::MAX_TILES.into()));
  assert_eq!(
    domain.get("trace_min").and_then(Value::as_f64),
    Some(TRACE_MIN)
  );
  Ok(())
}

#[test]
fn parses_coupling_labels_and_rejects_others() {
  assert_eq!(Coupling::parse_option(" 1/2 "), Some(Coupling::Half));
  assert_eq!(Coupling::parse_option("0.5"), Some(Coupling::Half));
  assert_eq!(Coupling::parse_option("18"), Some(Coupling::Eighteen));
  assert_eq!(Coupling::parse_option("5"), None);
  assert_eq!(Coupling::default(), Coupling::Six);
}

#[test]
fn caps_mosaics_at_thirty_plaquettes() -> anyhow::Result<()> {
  assert_eq!(Shape::new(6, 5)?.tiles(), 30);
  assert_eq!(Shape::default().tiles(), 16);
  assert_eq!(
    Shape::new(6, 6),
    Err(ShapeError::TooManyTiles {
      width: 6,
      height: 6
    })
  );
  assert_eq!(
    Shape::new(6, 6).err().context("error")?.to_string(),
    "A mosaic holds at most 30 plaquettes; 6 × 6 needs 36. Try 6 × 5."
  );
  assert_eq!(Shape::new(1, 4), Err(ShapeError::Side("width")));
  assert_eq!(Shape::new(4, 7), Err(ShapeError::Side("height")));
  Ok(())
}

#[test]
fn projects_traces_onto_the_grid() {
  for pool_size in [2_u16, 7, 1024] {
    for index in 0..pool_size {
      let y = TRACE_MIN + TRACE_SPAN * f64::from(index) / f64::from(pool_size - 1);
      assert!(trace_projects_to(pool_size, y, index));
    }
    assert!(trace_projects_to(pool_size, -3.0, 0));
    assert!(trace_projects_to(pool_size, 2.0, pool_size - 1));
  }
  assert!(!trace_projects_to(8, f64::NAN, 0));
}

#[test]
fn resolves_a_sidecar_mosaic() -> anyhow::Result<()> {
  let emotes = emotes(8);
  let plan = plan(&emotes)?;
  assert_eq!(
    plan.request(),
    WilsonRequest {
      pool_size: 8,
      width: 2,
      height: 2,
      beta_num: 6,
      beta_den: 1
    }
  );
  let mosaic = plan.resolve(&fixture()?)?;
  let names: Vec<_> = mosaic
    .emotes()
    .iter()
    .map(|emote| emote.name.as_str())
    .collect();
  assert_eq!(names, ["e4", "e5", "e2", "e5"]);
  assert_eq!(mosaic.shape(), Shape::new(2, 2)?);
  let caption = mosaic.to_string();
  assert!(caption.contains("β = 6 · 2 × 2 plaquettes"), "{caption}");
  assert!(caption.contains("(0.422531, 0.422532)"), "{caption}");
  Ok(())
}

type Tamper = fn(&mut WilsonResponse);

fn tile(response: &mut WilsonResponse, at: usize, change: impl FnOnce(&mut u16)) {
  if let Some(tile) = response.tiles.get_mut(at) {
    change(tile);
  }
}

fn plaquette(response: &mut WilsonResponse, at: usize, change: impl FnOnce(&mut PlaquetteSample)) {
  if let Some(plaquette) = response.plaquettes.get_mut(at) {
    change(plaquette);
  }
}

#[test]
fn refuses_every_tampered_mosaic() -> anyhow::Result<()> {
  let emotes = emotes(8);
  let plan = plan(&emotes)?;
  let tamperings: [(&str, Tamper); 18] = [
    ("tile", |r| tile(r, 0, |t| *t += 1)),
    ("tile beyond pool", |r| tile(r, 1, |t| *t = 8)),
    ("missing plaquette", |r| {
      r.plaquettes.pop();
    }),
    ("extra tile", |r| r.tiles.push(0)),
    ("trace", |r| plaquette(r, 0, |p| p.trace += 1e-6)),
    ("phase", |r| plaquette(r, 1, |p| p.phases[0] += 1e-6)),
    ("phase beyond pi", |r| {
      plaquette(r, 1, |p| p.phases[1] = 4.0)
    }),
    ("matrix entry", |r| {
      plaquette(r, 2, |p| p.matrix[1][2][0] += 1e-6)
    }),
    ("non-finite entry", |r| {
      plaquette(r, 2, |p| p.matrix[0][0][1] = f64::NAN);
    }),
    ("non-finite phase", |r| {
      plaquette(r, 1, |p| p.phases[0] = f64::NAN);
    }),
    ("determinant -1", |r| {
      plaquette(r, 2, |p| {
        for entry in p.matrix.iter_mut().flatten().flatten() {
          *entry = -*entry;
        }
      });
    }),
    ("loop real", |r| r.loop_trace[0] += 1e-6),
    ("non-finite loop real", |r| r.loop_trace[0] = f64::NAN),
    ("non-finite loop imaginary", |r| {
      r.loop_trace[1] = f64::INFINITY
    }),
    ("loop imaginary", |r| r.loop_trace[1] = -r.loop_trace[1]),
    ("mean", |r| r.mean_trace += 1e-6),
    ("non-finite mean", |r| r.mean_trace = f64::NAN),
    ("swapped plaquettes", |r| r.plaquettes.swap(0, 3)),
  ];
  let untouched = fixture()?;
  plan.resolve(&untouched)?;
  for (name, tamper) in tamperings {
    let mut response = fixture()?;
    tamper(&mut response);
    assert_ne!(response, untouched, "{name} changed nothing");
    assert!(
      matches!(plan.resolve(&response), Err(AnalysisError::Invalid)),
      "{name}"
    );
  }
  Ok(())
}
