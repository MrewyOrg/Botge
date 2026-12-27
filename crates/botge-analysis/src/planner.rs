//! Request planning and strict validation of harmonic path-integral sidecar responses.

use core::fmt;

use botge_domain::emotes::Emote;

use crate::{
  AnalysisError, Diagram, Frequency, Horizon, PathIntegralRequest, PathIntegralResponse, Pool,
  Slices, physics, types::decode_diagram_png,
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
  config: LatticeConfig,
}

impl<'a> Plan<'a> {
  /// Creates a path-integral plan between the endpoints that `pool` was built around.
  #[must_use]
  pub const fn new(pool: Pool<'a>, config: LatticeConfig) -> Self {
    Self {
      start: pool.start(),
      end: pool.end(),
      pool,
      config,
    }
  }

  /// Builds the strict JSON request payload for `POST /v1/path-integral`.
  #[must_use]
  pub fn request(&self) -> PathIntegralRequest {
    PathIntegralRequest {
      pool_size: self.pool.len(),
      start_index: self.pool.start_index(),
      end_index: self.pool.end_index(),
      slices: self.config.slices.get(),
      horizon: self.config.horizon.get(),
      omega: self.config.omega.as_f64(),
      include_diagram: self.config.diagram.is_included(),
    }
  }

  /// Validates a sidecar [`PathIntegralResponse`] against this plan's pool and parameters.
  ///
  /// Recomputes everything the sidecar derives deterministically: the boundary grid coordinates,
  /// lattice spacing, dispersion, classical saddle, prefactor ratio, both actions, both
  /// observables, and the reflected projection of every sampled slice onto the trajectory.
  ///
  /// # Errors
  ///
  /// Returns [`AnalysisError::Invalid`] if the trajectory shape, endpoints, or projection do not
  /// match, any value is non-finite or disagrees with its closed form, or the diagram PNG is
  /// missing, unexpected, oversized, or malformed.
  pub fn resolve(&self, response: PathIntegralResponse) -> Result<Worldline<'a>, AnalysisError> {
    let interior_len = self.config.slices.usize_len();
    let (start_index, end_index) = (self.pool.start_index(), self.pool.end_index());
    if response.trajectory.len() != interior_len + 2
      || response.trajectory.first().copied() != Some(start_index)
      || response.trajectory.last().copied() != Some(end_index)
      || response.interior_coords.len() != interior_len
      || response.classical_coords.len() != interior_len
      || !all_finite(&response)
      || !self.matches_closed_forms(&response)
    {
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

  /// Checks every deterministic response field against its closed form and the trajectory against
  /// the reflected projection of the sampled slices.
  fn matches_closed_forms(&self, response: &PathIntegralResponse) -> bool {
    let (pool_size, config) = (self.pool.len(), self.config);
    let (start_index, end_index) = (self.pool.start_index(), self.pool.end_index());
    let (start, end) = (
      physics::grid_coord(pool_size, start_index),
      physics::grid_coord(pool_size, end_index),
    );
    let lattice = physics::Lattice::new(config, start, end);
    let exact = response.start_coord.to_bits() == start.to_bits()
      && response.end_coord.to_bits() == end.to_bits()
      && response.step_size.to_bits() == lattice.step().to_bits();
    let projected = response
      .interior_coords
      .iter()
      .zip(response.trajectory.iter().skip(1))
      .all(|(&phi, &index)| index < pool_size && physics::projects_to(pool_size, phi, index));
    let classical = lattice.classical_path();
    let saddle = response
      .classical_coords
      .iter()
      .zip(&classical)
      .all(|(&actual, &expected)| physics::close(actual, expected));
    exact
      && projected
      && saddle
      && physics::close(response.dispersion_kappa, lattice.kappa())
      && physics::close(response.prefactor_ratio, lattice.prefactor_ratio())
      && physics::close(response.classical_action, lattice.action(&classical))
      && physics::close(
        response.sample_action,
        lattice.action(&response.interior_coords),
      )
      && physics::close(response.discrete_observable, lattice.discrete_observable())
      && physics::close(
        response.continuum_observable,
        lattice.continuum_observable(),
      )
  }
}

fn all_finite(response: &PathIntegralResponse) -> bool {
  [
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
  .chain(response.interior_coords.iter().copied())
  .chain(response.classical_coords.iter().copied())
  .all(f64::is_finite)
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
      "Sampled a Euclidean path from `{start_name}` to `{end_name}` (`N={}`, `T={}`, `ω={}`)...\n`S={:.3}` (`S_cl={:.3}`) · `D_N/D_∞={:.4}` · `⟨φ(T/2)²⟩={:.3}` (∞ `{:.3}`)",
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
mod tests;
