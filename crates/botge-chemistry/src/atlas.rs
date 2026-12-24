//! Stable 32-substrate organic atlas and FNV-1a 64-bit `emote.id` mapping (`def:substrate-map`).

use core::fmt;

use serde::Serialize;

use crate::Condition;

/// Number of curated organic substrates in the deterministic atlas.
pub const ATLAS_SIZE: u16 = 32;

/// Standard 64-bit FNV-1a offset basis (`def:substrate-map`).
const FNV1A_64_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
/// Standard 64-bit FNV-1a prime multiplier (`def:substrate-map`).
const FNV1A_64_PRIME: u64 = 0x0100_0000_01b3;

/// Metadata for one curated organic substrate, kept in lockstep with `chemistry/atlas.py`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubstrateInfo {
  /// Common IUPAC/trivial substrate name.
  pub name: &'static str,
  /// Concise functional-group classification for autocomplete and `NoReaction` diagnostics.
  pub group: &'static str,
}

/// Curated 32-substrate organic table; order and text must match `chemistry/atlas.py`.
const SUBSTRATES: [SubstrateInfo; ATLAS_SIZE as usize] = [
  SubstrateInfo {
    name: "1,3-butadiene",
    group: "conjugated diene",
  },
  SubstrateInfo {
    name: "isoprene",
    group: "conjugated diene",
  },
  SubstrateInfo {
    name: "1,3-cyclohexadiene",
    group: "cyclic diene",
  },
  SubstrateInfo {
    name: "cyclopentadiene",
    group: "cyclic diene",
  },
  SubstrateInfo {
    name: "maleic anhydride",
    group: "cyclic dienophile",
  },
  SubstrateInfo {
    name: "methyl acrylate",
    group: "enoate / Michael acceptor",
  },
  SubstrateInfo {
    name: "acrylonitrile",
    group: "conjugated nitrile",
  },
  SubstrateInfo {
    name: "methyl vinyl ketone",
    group: "enone / Michael acceptor",
  },
  SubstrateInfo {
    name: "acetic acid",
    group: "carboxylic acid",
  },
  SubstrateInfo {
    name: "propanoic acid",
    group: "carboxylic acid",
  },
  SubstrateInfo {
    name: "benzoic acid",
    group: "aryl carboxylic acid",
  },
  SubstrateInfo {
    name: "methanol",
    group: "primary alcohol",
  },
  SubstrateInfo {
    name: "ethanol",
    group: "primary alcohol",
  },
  SubstrateInfo {
    name: "benzyl alcohol",
    group: "benzylic alcohol",
  },
  SubstrateInfo {
    name: "methylamine",
    group: "primary amine",
  },
  SubstrateInfo {
    name: "ethylamine",
    group: "primary amine",
  },
  SubstrateInfo {
    name: "aniline",
    group: "arylamine",
  },
  SubstrateInfo {
    name: "pyrrolidine",
    group: "secondary amine",
  },
  SubstrateInfo {
    name: "acetaldehyde",
    group: "aldehyde",
  },
  SubstrateInfo {
    name: "propanal",
    group: "aldehyde",
  },
  SubstrateInfo {
    name: "benzaldehyde",
    group: "aryl aldehyde",
  },
  SubstrateInfo {
    name: "acetone",
    group: "ketone",
  },
  SubstrateInfo {
    name: "acetyl chloride",
    group: "acyl chloride",
  },
  SubstrateInfo {
    name: "benzoyl chloride",
    group: "aroyl chloride",
  },
  SubstrateInfo {
    name: "1-bromobutane",
    group: "primary alkyl bromide",
  },
  SubstrateInfo {
    name: "benzyl bromide",
    group: "benzylic bromide",
  },
  SubstrateInfo {
    name: "bromobenzene",
    group: "aryl bromide",
  },
  SubstrateInfo {
    name: "4-bromoanisole",
    group: "aryl bromide",
  },
  SubstrateInfo {
    name: "phenylboronic acid",
    group: "arylboronic acid",
  },
  SubstrateInfo {
    name: "4-tolylboronic acid",
    group: "arylboronic acid",
  },
  SubstrateInfo {
    name: "acetylacetone",
    group: "1,3-diketone",
  },
  SubstrateInfo {
    name: "dimethyl malonate",
    group: "1,3-diester",
  },
];

/// Validated substrate index strictly below [`ATLAS_SIZE`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(transparent)]
pub struct AtlasIndex(u16);

impl AtlasIndex {
  /// Returns a validated substrate index for `index < ATLAS_SIZE`.
  #[must_use]
  pub const fn from_index(index: u16) -> Option<Self> {
    if index < ATLAS_SIZE {
      Some(Self(index))
    } else {
      None
    }
  }

  /// Returns the numeric bucket in `0..32`.
  #[must_use]
  pub const fn get(self) -> u16 {
    self.0
  }

  /// Returns the substrate metadata for this bucket.
  #[must_use]
  pub const fn info(self) -> &'static SubstrateInfo {
    #[expect(
      clippy::indexing_slicing,
      reason = "AtlasIndex(u16) is only constructed modulo ATLAS_SIZE (32)"
    )]
    &SUBSTRATES[self.0 as usize]
  }
}

impl fmt::Display for AtlasIndex {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let info = self.info();
    write!(f, "{} ({})", info.name, info.group)
  }
}

/// Computes the 64-bit FNV-1a digest of `bytes`.
#[must_use]
pub(crate) const fn fnv1a_64(bytes: &[u8]) -> u64 {
  let mut hash = FNV1A_64_OFFSET;
  let mut rest = bytes;
  while let Some((&byte, tail)) = rest.split_first() {
    hash ^= byte as u64;
    hash = hash.wrapping_mul(FNV1A_64_PRIME);
    rest = tail;
  }
  hash
}

/// Maps an immutable emote ID to its deterministic substrate bucket (`0..32`).
#[must_use]
pub const fn substrate_index(emote_id: &str) -> AtlasIndex {
  #[expect(
    clippy::cast_possible_truncation,
    reason = "ATLAS_SIZE is 32, so remainder fits in u16"
  )]
  let bucket = (fnv1a_64(emote_id.as_bytes()) % (ATLAS_SIZE as u64)) as u16;
  AtlasIndex(bucket)
}

/// Returns the deterministic organic substrate assigned to `emote_id`.
#[must_use]
pub const fn substrate(emote_id: &str) -> &'static SubstrateInfo {
  substrate_index(emote_id).info()
}

/// 32x32 symmetric compatibility bitmasks for `Condition::Heat` (`32` ordered pairs).
const COMPAT_HEAT: [u32; ATLAS_SIZE as usize] = [
  0x0000_00f0,
  0x0000_00f0,
  0x0000_00f0,
  0x0000_00f0,
  0x0000_000f,
  0x0000_000f,
  0x0000_000f,
  0x0000_000f,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
];

/// 32x32 symmetric compatibility bitmasks for `Condition::Acid` (`54` ordered pairs).
const COMPAT_ACID: [u32; ATLAS_SIZE as usize] = [
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0001_c000,
  0x0000_3800,
  0x0000_3800,
  0x0000_3800,
  0x0000_0700,
  0x0000_0700,
  0x0000_0700,
  0x403c_0080,
  0x403c_0080,
  0x403c_0080,
  0x0000_0000,
  0x0001_c000,
  0x0001_c000,
  0x0001_c000,
  0x0001_c000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0001_c000,
  0x0000_0000,
];

/// 32x32 symmetric compatibility bitmasks for `Condition::Base` (`72` ordered pairs).
const COMPAT_BASE: [u32; ATLAS_SIZE as usize] = [
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0xc000_0000,
  0xc000_0000,
  0xc01c_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0300_0000,
  0x0300_0000,
  0x0300_0000,
  0x00c0_0000,
  0x00c0_0000,
  0x00c0_0000,
  0x00c0_0000,
  0xc03c_0080,
  0xc03c_0080,
  0xc02c_0080,
  0x001c_0000,
  0x0003_c000,
  0x0003_c000,
  0x0000_3800,
  0x0000_3800,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x001c_00e0,
  0x001c_00e0,
];

/// 32x32 symmetric compatibility bitmasks for `Condition::Palladium` (`8` ordered pairs).
const COMPAT_PALLADIUM: [u32; ATLAS_SIZE as usize] = [
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x0000_0000,
  0x3000_0000,
  0x3000_0000,
  0x0c00_0000,
  0x0c00_0000,
  0x0000_0000,
  0x0000_0000,
];

/// Returns the symmetric compatibility bitmask row for substrate `a` under `condition`.
#[must_use]
pub const fn compat_mask(a: AtlasIndex, condition: Condition) -> u32 {
  let row = a.0 as usize;
  #[expect(
    clippy::indexing_slicing,
    reason = "AtlasIndex(u16) is constructed strictly below ATLAS_SIZE (32)"
  )]
  match condition {
    Condition::Auto => {
      COMPAT_HEAT[row] | COMPAT_ACID[row] | COMPAT_BASE[row] | COMPAT_PALLADIUM[row]
    }
    Condition::Heat => COMPAT_HEAT[row],
    Condition::Acid => COMPAT_ACID[row],
    Condition::Base => COMPAT_BASE[row],
    Condition::Palladium => COMPAT_PALLADIUM[row],
  }
}

/// Returns `true` iff substrate buckets `a` and `b` react cleanly under `condition`.
#[must_use]
pub const fn can_react(a: AtlasIndex, b: AtlasIndex, condition: Condition) -> bool {
  (compat_mask(a, condition) & (1_u32 << b.0)) != 0
}

/// Returns `true` iff substrate `a` participates in at least one reaction under `condition`.
#[must_use]
pub const fn can_react_any(a: AtlasIndex, condition: Condition) -> bool {
  compat_mask(a, condition) != 0
}

/// Returns the 32-bit mask of substrates that participate in at least one reaction under
/// `condition`.
#[must_use]
pub const fn active_mask(condition: Condition) -> u32 {
  let mut mask = 0_u32;
  let mut idx = 0_u16;
  while idx < ATLAS_SIZE {
    if compat_mask(AtlasIndex(idx), condition) != 0 {
      mask |= 1_u32 << idx;
    }
    idx += 1;
  }
  mask
}

/// Streitwieser heteroatom Hückel `(alpha, beta)` parameters for each of the 32 substrates.
///
/// Conjugated all-carbon dienes (`0..4`) use the canonical `(0.0, 1.0)` baseline so a
/// 1,3-butadiene pair yields exact `alphas = [0.0; 4]`, `betas = [1.0; 3]`.
const SUBSTRATE_HUCKEL: [(f64, f64); ATLAS_SIZE as usize] = [
  (0.0, 1.0),  // 0: 1,3-butadiene
  (0.0, 1.0),  // 1: isoprene
  (0.0, 1.0),  // 2: 1,3-cyclohexadiene
  (0.0, 1.0),  // 3: cyclopentadiene
  (1.0, 0.8),  // 4: maleic anhydride (C=O)
  (0.8, 0.85), // 5: methyl acrylate
  (0.5, 0.9),  // 6: acrylonitrile
  (1.0, 0.85), // 7: methyl vinyl ketone
  (1.2, 0.8),  // 8: acetic acid
  (1.2, 0.8),  // 9: propanoic acid
  (1.1, 0.85), // 10: benzoic acid
  (1.5, 0.75), // 11: methanol
  (1.5, 0.75), // 12: ethanol
  (1.3, 0.8),  // 13: benzyl alcohol
  (1.0, 0.8),  // 14: methylamine
  (1.0, 0.8),  // 15: ethylamine
  (0.7, 0.9),  // 16: aniline
  (1.1, 0.8),  // 17: pyrrolidine
  (1.0, 0.9),  // 18: acetaldehyde
  (1.0, 0.9),  // 19: propanal
  (0.9, 0.95), // 20: benzaldehyde
  (1.0, 0.85), // 21: acetone
  (0.8, 0.75), // 22: acetyl chloride
  (0.7, 0.8),  // 23: benzoyl chloride
  (0.4, 0.7),  // 24: 1-bromobutane
  (0.3, 0.75), // 25: benzyl bromide
  (0.2, 0.85), // 26: bromobenzene
  (0.6, 0.85), // 27: 4-bromoanisole
  (-0.6, 0.8), // 28: phenylboronic acid
  (-0.5, 0.8), // 29: 4-tolylboronic acid
  (0.9, 0.9),  // 30: acetylacetone
  (0.9, 0.85), // 31: dimethyl malonate
];

/// Returns canonical, symmetric 4-site Hückel `(alphas, betas)` parameters for substrates
/// `(a, b)`, ordered by `(min(a, b), max(a, b))` so `huckel_params(a, b) == huckel_params(b, a)`.
#[must_use]
pub const fn huckel_params(a: AtlasIndex, b: AtlasIndex) -> ([f64; 4], [f64; 3]) {
  let (lo, hi) = if a.0 <= b.0 { (a.0, b.0) } else { (b.0, a.0) };
  #[expect(
    clippy::indexing_slicing,
    reason = "AtlasIndex(u16) is constructed strictly below ATLAS_SIZE (32)"
  )]
  let (a_lo, b_lo) = SUBSTRATE_HUCKEL[lo as usize];
  #[expect(
    clippy::indexing_slicing,
    reason = "AtlasIndex(u16) is constructed strictly below ATLAS_SIZE (32)"
  )]
  let (a_hi, b_hi) = SUBSTRATE_HUCKEL[hi as usize];
  let a_mid = f64::midpoint(a_lo, a_hi);
  let b_mid = f64::midpoint(b_lo, b_hi);
  ([a_lo, a_mid, a_mid, a_hi], [b_lo, b_mid, b_hi])
}

/// Closed-form 4-site Streitwieser Hückel orbital spectrum in units of `|β|`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HuckelSpectrum {
  /// Sorted orbital eigenvalues `λ₁ ≥ λ₂ ≥ λ₃ ≥ λ₄`.
  pub eigenvalues: [f64; 4],
  /// Frontier HOMO–LUMO gap `λ₂ - λ₃` (always strictly positive across the atlas).
  pub homo_lumo_gap: f64,
  /// Delocalization energy `2(λ₁ + λ₂) - E_loc` relative to two isolated ethylenic π-bonds.
  pub deloc_energy: f64,
}

/// Computes the exact 4-site Hückel spectrum for substrate pair `(a, b)` via fixed-sweep cyclic
/// Jacobi diagonalization of the symmetric tridiagonal matrix `H_4(α, β)`.
#[must_use]
#[expect(
  clippy::indexing_slicing,
  reason = "Jacobi indices iterate exclusively over fixed 4x4 bounds (0..4)"
)]
pub fn huckel_spectrum(a: AtlasIndex, b: AtlasIndex) -> HuckelSpectrum {
  const PAIRS: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
  let (alphas, betas) = huckel_params(a, b);
  let mut mat = [
    [alphas[0], betas[0], 0.0, 0.0],
    [betas[0], alphas[1], betas[1], 0.0],
    [0.0, betas[1], alphas[2], betas[2]],
    [0.0, 0.0, betas[2], alphas[3]],
  ];
  for _ in 0..12 {
    for (row, col) in PAIRS {
      let off = mat[row][col];
      if off.abs() <= 1e-15 {
        continue;
      }
      let diag_p = mat[row][row];
      let diag_q = mat[col][col];
      let tau = (diag_q - diag_p) / (2.0 * off);
      let tan_t = tau.signum() / (tau.abs() + tau.hypot(1.0));
      let cos_t = 1.0 / tan_t.hypot(1.0);
      let sin_t = tan_t * cos_t;

      mat[row][row] = tan_t.mul_add(-off, diag_p);
      mat[col][col] = tan_t.mul_add(off, diag_q);
      mat[row][col] = 0.0;
      mat[col][row] = 0.0;
      for idx in 0..4 {
        if idx != row && idx != col {
          let entry_p = mat[idx][row];
          let entry_q = mat[idx][col];
          let next_p = sin_t.mul_add(-entry_q, cos_t * entry_p);
          let next_q = cos_t.mul_add(entry_q, sin_t * entry_p);
          mat[idx][row] = next_p;
          mat[row][idx] = next_p;
          mat[idx][col] = next_q;
          mat[col][idx] = next_q;
        }
      }
    }
  }
  let mut eigenvalues = [mat[0][0], mat[1][1], mat[2][2], mat[3][3]];
  eigenvalues.sort_by(|lhs, rhs| rhs.total_cmp(lhs));
  let homo_lumo_gap = eigenvalues[1] - eigenvalues[2];
  let e_loc = (alphas[0] + alphas[1])
    + (alphas[0] - alphas[1]).hypot(2.0 * betas[0])
    + (alphas[2] + alphas[3])
    + (alphas[2] - alphas[3]).hypot(2.0 * betas[2]);
  let deloc_energy = 2.0_f64.mul_add(eigenvalues[0] + eigenvalues[1], -e_loc);
  HuckelSpectrum {
    eigenvalues,
    homo_lumo_gap,
    deloc_energy,
  }
}

#[cfg(test)]
mod tests;
