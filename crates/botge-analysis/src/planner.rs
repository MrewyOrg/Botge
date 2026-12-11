//! Request planning and strict validation of harmonic path-integral sidecar responses.

use core::fmt;

use botge_domain::emotes::Emote;

use crate::{
  AnalysisError, Diagram, Frequency, Horizon, PathIntegralRequest, PathIntegralResponse, Pool,
  PoolError, Slices, types::decode_diagram_png,
};

/// Bounded harmonic lattice and output options for [`Plan::new`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LatticeConfig {
  /// Number of interior Euclidean time slices (`2..=14`).
  pub slices: Slices,
  /// Euclidean time horizon `T` (`1..=4`).
  pub horizon: Horizon,
  /// Harmonic frequency `omega` (`0.5`, `1`, or `2`).
  pub omega: Frequency,
  /// Whether to request the dark-mode worldline PNG diagram.
  pub diagram: Diagram,
}

/// Plans one `/path-emote` evaluation and checks sidecar output against the guild's base pool.
#[derive(Clone, Debug)]
pub struct Plan<'a> {
  pool: Pool<'a>,
  start: &'a Emote,
  end: &'a Emote,
  start_index: u16,
  end_index: u16,
  config: LatticeConfig,
}

impl<'a> Plan<'a> {
  /// Creates a validated path-integral plan between two non-overlay base emotes in `pool`.
  ///
  /// # Errors
  ///
  /// Returns [`PoolError::EndpointNotEligible`] if `start` or `end` is not inside `pool`.
  pub fn new(
    pool: Pool<'a>,
    start: &'a Emote,
    end: &'a Emote,
    config: LatticeConfig,
  ) -> Result<Self, PoolError> {
    let start_index = pool.index_of(start).ok_or(PoolError::EndpointNotEligible)?;
    let end_index = pool.index_of(end).ok_or(PoolError::EndpointNotEligible)?;
    Ok(Self {
      pool,
      start,
      end,
      start_index,
      end_index,
      config,
    })
  }

  /// Builds the strict JSON request payload for `POST /v1/path-integral`.
  #[must_use]
  pub fn request(&self) -> PathIntegralRequest {
    PathIntegralRequest {
      pool_size: self.pool.len(),
      start_index: self.start_index,
      end_index: self.end_index,
      slices: self.config.slices.get(),
      horizon: self.config.horizon.get(),
      omega: self.config.omega.as_f64(),
      include_diagram: self.config.diagram.is_included(),
    }
  }

  /// Validates a sidecar [`PathIntegralResponse`] against this plan's pool and parameters.
  ///
  /// # Errors
  ///
  /// Returns [`AnalysisError::Invalid`] if trajectory endpoints/length do not match, any index
  /// is out of range, metrics contain non-finite/non-positive invariants, or the diagram PNG is
  /// missing, unexpected, oversized, or malformed.
  pub fn resolve(&self, response: PathIntegralResponse) -> Result<Worldline<'a>, AnalysisError> {
    let interior_len = self.config.slices.usize_len();
    if response.trajectory.len() != interior_len + 2
      || response.trajectory.first().copied() != Some(self.start_index)
      || response.trajectory.last().copied() != Some(self.end_index)
      || response.interior_coords.len() != interior_len
      || response.classical_coords.len() != interior_len
    {
      return Err(AnalysisError::Invalid);
    }
    if !all_valid_floats(&response) {
      return Err(AnalysisError::Invalid);
    }

    let mut emotes = Vec::with_capacity(response.trajectory.len());
    for index in response.trajectory {
      let emote = self
        .pool
        .get(usize::from(index))
        .ok_or(AnalysisError::Invalid)?;
      emotes.push(emote);
    }

    let diagram_png = match (self.config.diagram, response.diagram_png_b64.as_deref()) {
      (Diagram::Include, Some(b64)) => Some(decode_diagram_png(b64)?),
      (Diagram::Omit, None) => None,
      _ => return Err(AnalysisError::Invalid),
    };

    Ok(Worldline {
      start: self.start,
      end: self.end,
      emotes,
      slices: self.config.slices,
      horizon: self.config.horizon,
      omega: self.config.omega,
      prefactor_ratio: response.prefactor_ratio,
      classical_action: response.classical_action,
      sample_action: response.sample_action,
      discrete_observable: response.discrete_observable,
      continuum_observable: response.continuum_observable,
      diagram_png,
    })
  }
}

fn all_valid_floats(response: &PathIntegralResponse) -> bool {
  let scalars_finite = [
    response.start_coord,
    response.end_coord,
    response.step_size,
    response.dispersion_kappa,
    response.prefactor_ratio,
    response.classical_action,
    response.sample_action,
    response.discrete_observable,
    response.continuum_observable,
  ]
  .into_iter()
  .all(f64::is_finite);
  let coords_finite = response
    .interior_coords
    .iter()
    .chain(&response.classical_coords)
    .all(|value| value.is_finite());
  scalars_finite
    && coords_finite
    && response.step_size > 0.0
    && response.dispersion_kappa > 0.0
    && response.prefactor_ratio > 0.0
    && response.discrete_observable >= 0.0
    && response.continuum_observable >= 0.0
}

/// Validated Euclidean worldline trajectory ready for emote composition.
#[derive(Clone, Debug)]
pub struct Worldline<'a> {
  start: &'a Emote,
  end: &'a Emote,
  emotes: Vec<&'a Emote>,
  slices: Slices,
  horizon: Horizon,
  omega: Frequency,
  prefactor_ratio: f64,
  classical_action: f64,
  sample_action: f64,
  discrete_observable: f64,
  continuum_observable: f64,
  diagram_png: Option<Vec<u8>>,
}

impl<'a> Worldline<'a> {
  /// Ordered trajectory emotes `(start, interior_1..N, end)`.
  #[must_use]
  pub fn emotes(&self) -> &[&'a Emote] {
    &self.emotes
  }

  /// Boundary start emote.
  #[must_use]
  pub const fn start(&self) -> &'a Emote {
    self.start
  }

  /// Boundary end emote.
  #[must_use]
  pub const fn end(&self) -> &'a Emote {
    self.end
  }

  /// Validated diagnostic PNG diagram bytes when requested.
  #[must_use]
  pub fn diagram_png(&self) -> Option<&[u8]> {
    self.diagram_png.as_deref()
  }

  /// Evaluated discrete interior slice count.
  #[must_use]
  pub const fn slices(&self) -> Slices {
    self.slices
  }

  /// Evaluated Euclidean horizon `T`.
  #[must_use]
  pub const fn horizon(&self) -> Horizon {
    self.horizon
  }

  /// Evaluated harmonic oscillator frequency.
  #[must_use]
  pub const fn omega(&self) -> Frequency {
    self.omega
  }
}

impl fmt::Display for Worldline<'_> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let start_name = self.start.name.replace('`', "");
    let end_name = self.end.name.replace('`', "");
    write!(
      f,
      "`{start_name}` → `{end_name}` (`N={}`, `T={}`, `ω={}`)\n`S={:.3}` (`S_cl={:.3}`) · `D_N/D_∞={:.4}` · `⟨φ(T/2)²⟩={:.3}` (∞ `{:.3}`)",
      self.slices.get(),
      self.horizon.get(),
      self.omega,
      self.sample_action,
      self.classical_action,
      self.prefactor_ratio,
      self.discrete_observable,
      self.continuum_observable,
    )
  }
}

#[cfg(test)]
mod tests {
  #![expect(
    clippy::missing_errors_doc,
    clippy::missing_panics_doc,
    reason = "Fixture errors and assertion panics describe test failures"
  )]

  use std::collections::BTreeMap;

  use anyhow::Context as _;
  use base64::{Engine as _, engine::general_purpose::STANDARD};
  use botge_domain::emotes::Source;

  use super::*;

  fn sample_emote(id: &str, name: &str) -> Emote {
    Emote {
      id: id.into(),
      name: name.into(),
      source: Source::SevenTv,
      image: format!("https://cdn.7tv.app/emote/{id}/2x.webp"),
      sizes: BTreeMap::new(),
      animated: false,
      overlaying: false,
      tags: Vec::new(),
      added: false,
    }
  }

  fn valid_response(start: u16, end: u16, diagram: Option<String>) -> PathIntegralResponse {
    PathIntegralResponse {
      trajectory: vec![start, 0, 1, end],
      start_coord: -2.0,
      end_coord: 2.0,
      interior_coords: vec![-0.8, 0.7],
      classical_coords: vec![-0.6, 0.6],
      step_size: 2.0 / 3.0,
      dispersion_kappa: 1.0,
      prefactor_ratio: 1.04,
      classical_action: 1.2,
      sample_action: 1.5,
      discrete_observable: 0.4,
      continuum_observable: 0.39,
      diagram_png_b64: diagram,
    }
  }

  #[test]
  fn resolves_valid_worldline_and_rejects_mismatches() -> anyhow::Result<()> {
    let e0 = sample_emote("e0", "KEKW");
    let e1 = sample_emote("e1", "Pog");
    let e2 = sample_emote("e2", "Sadge");
    let emotes = [e0.clone(), e1, e2.clone()];
    let pool = Pool::new(&emotes)?;
    let start_idx = pool.index_of(&e0).context("start index")?;
    let end_idx = pool.index_of(&e2).context("end index")?;

    let plan = Plan::new(
      pool,
      &e0,
      &e2,
      LatticeConfig {
        slices: Slices::try_from(2)?,
        horizon: Horizon::default(),
        omega: Frequency::One,
        diagram: Diagram::Include,
      },
    )?;

    let fake_png = STANDARD.encode(b"\x89PNG\r\n\x1a\nfake");
    let worldline = plan.resolve(valid_response(start_idx, end_idx, Some(fake_png)))?;
    assert_eq!(worldline.emotes().len(), 4);
    assert!(worldline.to_string().contains("KEKW"));
    assert!(worldline.diagram_png().is_some());

    // Missing diagram when requested fails.
    assert_eq!(
      plan
        .resolve(valid_response(start_idx, end_idx, None))
        .err()
        .context("expected Invalid")?,
      AnalysisError::Invalid
    );
    Ok(())
  }
}
