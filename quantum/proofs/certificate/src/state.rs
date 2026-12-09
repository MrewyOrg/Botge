//! Interval statevectors of the spectral Bell circuit, from the Dirichlet kernel or the QFT matrix.

use crate::{
  config::{Config, shift_scale},
  interval::Interval,
};

/// A complex enclosure `(re, im)`.
type Complex = (Interval, Interval);

/// Which construction fills the statevector.
#[derive(Clone, Copy)]
enum Construction {
  /// The closed Dirichlet kernel of `eq:dirichlet`.
  Dirichlet,
  /// The same unitary as a sum over the bit-reversed Fourier matrix.
  Matrix,
}

const fn bitrev(value: usize, bits: u32) -> usize {
  if bits == 0 {
    0
  } else {
    value.reverse_bits() >> (usize::BITS - bits)
  }
}

fn cis(theta: Interval) -> Complex {
  let (sin, cos) = theta.sin_cos();
  (cos, sin)
}

fn add(left: Complex, right: Complex) -> Complex {
  (left.0 + right.0, left.1 + right.1)
}

fn scale(value: Complex, factor: Interval) -> Complex {
  (value.0 * factor, value.1 * factor)
}

/// Amplitude `⟨y|U_s|x⟩` on a narrow register of `bits` qubits.
#[expect(
  clippy::cast_precision_loss,
  reason = "narrow widths are at most 7, so every index fits in an f64 mantissa"
)]
fn translation(
  bits: u32,
  shift: Interval,
  input: usize,
  output: usize,
  kind: Construction,
) -> Complex {
  let size = 1_usize << bits;
  let width = Interval::point(size as f64);
  let delta = Interval::point(input as f64) - Interval::point(output as f64) + shift;
  let full_turn = Interval::point(2.0) * Interval::pi();
  match kind {
    Construction::Dirichlet => {
      let (numerator, _) = (Interval::pi() * delta).sin_cos();
      let (denominator, _) = (Interval::pi() * delta / width).sin_cos();
      let magnitude = numerator / (width * denominator);
      let phase = Interval::pi() * Interval::point((size - 1) as f64) * delta / width;
      scale(cis(phase), magnitude)
    }
    Construction::Matrix => {
      let mut total = (Interval::point(0.0), Interval::point(0.0));
      for frequency in 0..size {
        let angle = full_turn * Interval::point(bitrev(frequency, bits) as f64) * delta / width;
        total = add(total, cis(angle));
      }
      scale(total, Interval::point(1.0) / width)
    }
  }
}

/// Enclosure of a complex statevector over `n_b + n_o` qubits in split real and imaginary parts.
#[derive(Clone, Debug)]
pub struct State {
  pub(crate) re: Vec<Interval>,
  pub(crate) im: Vec<Interval>,
}

impl State {
  /// Closed-form spectral Bell state of `eq:state`, with Dirichlet amplitudes.
  #[must_use]
  pub fn closed_form(config: Config) -> Self {
    Self::prepare(config, Construction::Dirichlet)
  }

  /// The same state from the bit-reversed Fourier matrix, the circuit's `Q† D Q`.
  #[must_use]
  pub fn gate_by_gate(config: Config) -> Self {
    Self::prepare(config, Construction::Matrix)
  }

  #[expect(
    clippy::indexing_slicing,
    clippy::cast_precision_loss,
    reason = "Statevector buffers are sized to 2^(n_b + n_o) <= 65_536, which f64 represents exactly"
  )]
  fn prepare(config: Config, kind: Construction) -> Self {
    let (base_size, overlay_size) = (config.base_size(), config.overlay_size());
    let narrow_bits = config.base().min(config.overlay());
    let slack = config.base().max(config.overlay()) - narrow_bits;
    let norm = Interval::point(1.0) / Interval::point((base_size.max(overlay_size) as f64).sqrt());
    let shift = shift_scale(config.level());
    let mut state = Self::zeros(config.qubits());
    for base in 0..base_size {
      for overlay in 0..overlay_size {
        let (input, output) = if config.base() >= config.overlay() {
          (base >> slack, overlay)
        } else {
          (overlay >> slack, base)
        };
        let amplitude = scale(translation(narrow_bits, shift, input, output, kind), norm);
        let index = config.index(base, overlay);
        state.re[index] = amplitude.0;
        state.im[index] = amplitude.1;
      }
    }
    state
  }

  /// Enclosures of the Born probabilities `|ψ_x|²`, indexed by [`Config::index`].
  #[must_use]
  pub fn probabilities(&self) -> Vec<Interval> {
    self
      .re
      .iter()
      .zip(&self.im)
      .map(|(re, im)| re.square() + im.square())
      .collect()
  }

  /// Whether every amplitude enclosure overlaps the matching one of `other`.
  ///
  /// Two enclosures of the same exact state always overlap, so `false` proves the states differ.
  #[must_use]
  pub fn overlaps(&self, other: &Self) -> bool {
    self.re.len() == other.re.len()
      && self
        .re
        .iter()
        .zip(&self.im)
        .zip(other.re.iter().zip(&other.im))
        .all(|((sr, si), (or, oi))| sr.overlaps(*or) && si.overlaps(*oi))
  }

  /// Largest enclosure width over every real and imaginary part.
  #[must_use]
  pub fn max_width(&self) -> f64 {
    self
      .re
      .iter()
      .chain(&self.im)
      .map(|part| part.width())
      .fold(0.0, f64::max)
  }

  fn zeros(qubits: u32) -> Self {
    let dimension = 1 << qubits;
    Self {
      re: vec![Interval::point(0.0); dimension],
      im: vec![Interval::point(0.0); dimension],
    }
  }

  /// `Rx(-π/4) = cos(π/8) I + i sin(π/8) X` on every qubit.
  #[cfg(test)]
  #[expect(
    clippy::indexing_slicing,
    reason = "Butterfly indices low and high stay below dimension = 1 << qubits"
  )]
  fn apply_readout(&mut self, qubits: u32) {
    let dimension = 1_usize << qubits;
    let (sin, cos) = (Interval::pi() / Interval::point(8.0)).sin_cos();
    for qubit in 0..qubits {
      let step = 1_usize << qubit;
      for start in (0..dimension).step_by(2 * step) {
        for low in start..start + step {
          let high = low + step;
          let (zero_re, zero_im) = (self.re[low], self.im[low]);
          let (one_re, one_im) = (self.re[high], self.im[high]);
          self.re[low] = cos * zero_re - sin * one_im;
          self.im[low] = cos * zero_im + sin * one_re;
          self.re[high] = cos * one_re - sin * zero_im;
          self.im[high] = cos * one_im + sin * zero_re;
        }
      }
    }
  }
}

#[cfg(test)]
mod tests;
