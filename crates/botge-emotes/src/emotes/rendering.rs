//! Downloads bounded image inputs and renders attachments with `FFmpeg`.
//!
//! [`Layer`] identifies a validated remote image and its place in a composition. The
//! renderer stages inputs in a temporary directory, probes them, and invokes `FFmpeg` with
//! local-only protocols. [`original`] bypasses conversion when the caller needs the source
//! bytes, and [`compose`] handles resizing, borders, and multiple layers.
//!
//! `layout` owns fitting and filter graphs, `probe` validates local media, `webp` reads
//! animation metadata and normalizes frame timing, `normalize` applies perceptual `L2` contrast
//! and multi-scale wavelet crispness, and `metadata` strips upstream metadata and stamps `Botge`
//! provenance.

mod layout;
mod metadata;
mod normalize;
mod probe;
mod webp;

use std::{
  collections::HashMap,
  fmt::Write as _,
  path::{Path, PathBuf},
  process::Stdio,
  time::Duration,
};

use anyhow::{Context as _, Result};
use futures_util::future::join_all;
use reqwest::{Client, Url};
use serde::Deserialize;
use tokio::{
  fs,
  io::{AsyncReadExt as _, AsyncWriteExt as _},
  process::Command,
};

use super::{Emote, Source, cdn_url, providers::bounded_bytes};

use layout::layout;
use probe::inspect;
use webp::{
  WebpAnimation, normalize_webp_timing, set_webp_frame_delays, webp_animation, webp_frame_delays,
};

// These policy budgets bound staging files and decoded work within the Compose memory limit.
// Raising them requires measuring peak memory with voice connected (see RESOURCE_USAGE.md).
const MAX_INPUTS: usize = 32;
const MAX_ASSET: usize = 2 * 1024 * 1024;
const MAX_ATTACHMENT: usize = 20 * 1024 * 1024;

// Bound simultaneous decoder canvases and the source animation's decoded pixel work.
const MAX_SOURCE_PIXELS: u64 = 16 * 1024 * 1024;
const MAX_FRAME_PIXELS: u64 = 256 * 1024 * 1024;
// Chromium treats delays at or below 10 ms as 100 ms; use the first unaffected millisecond.
const MIN_WEBP_FRAME_MS: u64 = 11;
const IMAGE_FORMATS: &str = "png_pipe,jpeg_pipe,gif,webp_pipe,webp_anim,apng";

/// Attachment bytes and the filename Discord uses to identify their format.
#[derive(Debug)]
pub struct Image {
  /// Encoded image bytes ready for upload.
  pub bytes: Vec<u8>,
  /// Filename assigned to the encoded upload.
  pub filename: &'static str,
}

/// One validated media input in composition order.
///
/// Constructors apply the CDN rules before a layer reaches the downloader. A non-overlay
/// input begins a column, while subsequent overlay inputs are drawn in that column in order.
#[derive(Clone, Debug)]
pub struct Layer {
  url: Url,
  /// Place this input over the current column when a preceding layer exists.
  pub overlay: bool,
}

impl Layer {
  /// Borrows the validated URL without allowing callers to replace it.
  ///
  /// # Examples
  ///
  /// Internal callers resolve Discord media before passing it to the downloader:
  ///
  /// ```rust
  /// # use botge_emotes::rendering::Layer;
  /// # fn example() -> Option<()> {
  /// let layer = Layer::discord("<:wave:123456789012345678>")?;
  /// assert_eq!(layer.url().host_str(), Some("cdn.discordapp.com"));
  /// # Some(())
  /// # }
  /// # assert_eq!(example(), Some(()));
  /// ```
  #[must_use]
  pub const fn url(&self) -> &Url {
    &self.url
  }

  /// Accepts a catalog entry whose image URL passes the rules for its declared provider.
  #[cfg(test)]
  #[must_use]
  pub fn emote(emote: &Emote) -> Option<Self> {
    Some(Self {
      url: cdn_url(&emote.image)?,
      overlay: emote.overlaying,
    })
  }

  /// Selects a published provider scale before applying the CDN allowlist.
  #[must_use]
  pub fn emote_at(emote: &Emote, scale: u16) -> Option<Self> {
    Some(Self {
      url: cdn_url(emote.image_at(scale))?,
      overlay: emote.overlaying,
    })
  }

  /// Accepts custom emoji markup and HTTPS links to Discord emoji or attachment paths.
  ///
  /// Animated markup selects the GIF asset. The returned layer starts its own column because
  /// Discord media inputs carry no provider overlay flag.
  #[must_use]
  pub fn discord(input: &str) -> Option<Self> {
    let url = if let Some(id) = input
      .strip_prefix("<a:")
      .or_else(|| input.strip_prefix("<:"))
      .and_then(|input| input.strip_suffix('>'))
      .and_then(|input| input.rsplit_once(':'))
      .and_then(|(_, id)| botge_domain::settings::discord_id(id))
    {
      let ext = if input.starts_with("<a:") {
        "gif"
      } else {
        "png"
      };
      Url::parse(&format!("https://cdn.discordapp.com/emojis/{id}.{ext}")).ok()?
    } else {
      Url::parse(input).ok()?
    };
    if url.scheme() != "https"
      || url.port().is_some()
      || !url.username().is_empty()
      || url.password().is_some()
      || url.fragment().is_some()
      || !matches!(
        url.host_str(),
        Some("cdn.discordapp.com" | "media.discordapp.net")
      )
      || !(url.path().starts_with("/attachments/") || url.path().starts_with("/emojis/"))
    {
      return None;
    }
    Some(Self {
      url,
      overlay: false,
    })
  }
}

/// Routes known provider URLs through nginx when a cache is configured.
fn cache_url(url: &Url, cache: Option<&Url>) -> Url {
  let (host, path) = Source::cdn();
  if url.host_str() == Some(host)
    && let Some(cache) = cache
  {
    let mut cache = cache.clone();
    cache.set_path(&format!("/{path}{}", url.path()));
    cache.set_query(url.query());
    return cache;
  }
  url.clone()
}

/// Recognizes the supported formats from their signatures rather than HTTP metadata.
fn image_type(bytes: &[u8]) -> Option<&'static str> {
  if bytes.starts_with(b"\x89PNG\r\n\x1a\n") {
    Some("png")
  } else if bytes.starts_with(b"GIF87a") || bytes.starts_with(b"GIF89a") {
    Some("gif")
  } else if bytes.starts_with(b"\xff\xd8\xff") {
    Some("jpg")
  } else if bytes.starts_with(b"RIFF") && bytes.get(8..12) == Some(b"WEBP") {
    Some("webp")
  } else {
    None
  }
}

/// Downloads a layer within the input byte budget and identifies its image format.
///
/// # Errors
///
/// Returns an error if the provider request fails, exceeds the input byte limit, or lacks a
/// supported image signature. No image decoding occurs here.
async fn fetch(
  http: &Client,
  layer: &Layer,
  cache: Option<&Url>,
) -> Result<(Vec<u8>, &'static str)> {
  let bytes = bounded_bytes(
    http.get(cache_url(layer.url(), cache)).send().await?,
    MAX_ASSET,
  )
  .await?;
  let ext = image_type(&bytes).context("unrecognized emote image format")?;
  Ok((bytes, ext))
}

/// Returns the original bytes with an extension chosen from their image signature.
///
/// # Errors
///
/// Returns an error when the download fails, exceeds the per-input byte limit, or lacks
/// a recognized image signature. This path neither probes nor re-encodes the file.
pub async fn original(http: &Client, layer: &Layer, cache: Option<&Url>) -> Result<Image> {
  let (bytes, extension) = fetch(http, layer, cache).await?;
  let filename = match extension {
    "gif" => "emote.gif",
    "jpg" => "emote.jpg",
    "webp" => "emote.webp",
    _ => "emote.png",
  };
  Ok(Image { bytes, filename })
}

const MAX_SPRITE_BYTES: usize = 256 * 1024;
const MAX_SPRITE_FRAMES: usize = 48;

const fn sprite_within_budget(info: &Dimensions) -> bool {
  let pixels = info.width as u64 * info.height as u64;
  pixels <= MAX_SOURCE_PIXELS && pixels.saturating_mul(info.frames as u64) <= MAX_FRAME_PIXELS
}

/// Downloads one layer and returns a bounded static PNG or animated WebP sprite at `size_px`.
///
/// Animated emotes encode to looping `libwebp_anim` WebP capped at 48 frames and 256 KiB; if the
/// animated output cannot fit or fails, it falls back to a static first-frame PNG. `size_px` is
/// clamped to `48..=128`.
///
/// # Errors
///
/// Returns an error when the download, pixel budget, probe, or `FFmpeg` invocation fails, or when
/// even the static fallback PNG exceeds 256 KiB.
pub async fn emote_sprite(
  http: &Client,
  layer: &Layer,
  cache: Option<&Url>,
  size_px: u16,
) -> Result<Vec<u8>> {
  emote_sprite_bounded(http, layer, cache, size_px, MAX_SPRITE_BYTES).await
}

/// # Errors
///
/// Propagates download, probe, pixel-budget, and static fallback errors.
async fn emote_sprite_bounded(
  http: &Client,
  layer: &Layer,
  cache: Option<&Url>,
  size_px: u16,
  max_animated_bytes: usize,
) -> Result<Vec<u8>> {
  let px = size_px.clamp(48, 128);
  let (bytes, extension) = fetch(http, layer, cache).await?;
  let temp = tempfile::tempdir().context("could not stage the emote sprite")?;
  let input = temp.path().join(format!("source.{extension}"));
  let webp_anim = (extension == "webp")
    .then(|| webp_animation(&bytes))
    .flatten();
  fs::write(&input, &bytes).await?;
  let (info, duration_ms) = inspect(&input).await?;
  anyhow::ensure!(
    sprite_within_budget(&info),
    "emote sprite exceeds the decoded pixel budget"
  );
  let duration_ms = duration_ms.map(|dur| webp_anim.as_ref().map_or(dur, |w| w.duration_ms));
  if let Some(dur) = duration_ms
    && let Some(animated) = encode_animated_sprite(
      temp.path(),
      &input,
      info.frames,
      webp_anim.is_some(),
      dur,
      (px, max_animated_bytes),
    )
    .await
  {
    return Ok(animated);
  }
  encode_static_sprite(&input, px).await
}

/// Encodes the first frame of `input` as a padded square PNG sprite of `px`×`px`.
///
/// # Errors
///
/// Returns an error if `FFmpeg` fails, times out, or writes a sprite outside `MAX_SPRITE_BYTES`.
async fn encode_static_sprite(input: &Path, px: u16) -> Result<Vec<u8>> {
  let mut command = Command::new("ffmpeg");
  command
    .kill_on_drop(true)
    .stdin(Stdio::null())
    .stdout(Stdio::piped())
    .stderr(Stdio::piped());
  command.args([
    "-nostdin",
    "-hide_banner",
    "-loglevel",
    "error",
    "-protocol_whitelist",
    "file,pipe",
    "-format_whitelist",
    IMAGE_FORMATS,
    "-threads",
    "1",
    "-i",
  ]);
  command.arg(input);
  let filter = format!(
    "scale={px}:{px}:force_original_aspect_ratio=decrease,pad={px}:{px}:(ow-iw)/2:(oh-ih)/2:color=0x00000000"
  );
  command.args([
    "-frames:v",
    "1",
    "-vf",
    &filter,
    "-f",
    "image2pipe",
    "-vcodec",
    "png",
    "-",
  ]);
  let output = tokio::time::timeout(Duration::from_secs(25), command.output())
    .await
    .context("FFmpeg exceeded its 25-second sprite budget")?
    .context("could not run FFmpeg")?;
  let stderr = String::from_utf8_lossy(&output.stderr);
  anyhow::ensure!(
    output.status.success(),
    "FFmpeg could not render the sprite: {stderr}"
  );
  anyhow::ensure!(
    output.stdout.len() <= MAX_SPRITE_BYTES,
    "sprite exceeds {MAX_SPRITE_BYTES} bytes"
  );
  anyhow::ensure!(
    output.stdout.starts_with(b"\x89PNG\r\n\x1a\n"),
    "sprite is not a PNG"
  );
  Ok(output.stdout)
}

async fn encode_animated_sprite(
  directory: &Path,
  input: &Path,
  frames: usize,
  is_webp_anim: bool,
  duration_ms: u64,
  bounds: (u16, usize),
) -> Option<Vec<u8>> {
  let (px, max_animated_bytes) = bounds;
  let output_path = directory.join("sprite.webp");
  let resample = frames > MAX_SPRITE_FRAMES;
  let mut command = Command::new("ffmpeg");
  command
    .kill_on_drop(true)
    .stdin(Stdio::null())
    .stdout(Stdio::null())
    .stderr(Stdio::null());
  command.args([
    "-nostdin",
    "-y",
    "-hide_banner",
    "-loglevel",
    "error",
    "-reinit_filter",
    "0",
    "-protocol_whitelist",
    "file,pipe",
    "-format_whitelist",
    IMAGE_FORMATS,
    "-threads",
    "1",
    "-max_pixels",
    "4194304",
  ]);
  if is_webp_anim {
    command.args(["-min_delay", "1"]);
  }
  command.arg("-i").arg(input);
  let fps_prefix = if resample { "fps=12," } else { "" };
  let filter = format!(
    "{fps_prefix}scale={px}:{px}:force_original_aspect_ratio=decrease,pad={px}:{px}:(ow-iw)/2:(oh-ih)/2:color=0x00000000,format=bgra"
  );
  command.args(["-vf", &filter, "-an", "-threads", "1"]);
  if resample {
    command.args(["-frames:v", "48"]);
  } else {
    command.args(["-fps_mode", "passthrough", "-enc_time_base", "1:1000"]);
  }
  command
    .args([
      "-c:v",
      "libwebp_anim",
      "-pix_fmt",
      "bgra",
      "-lossless",
      "0",
      "-quality",
      "75",
      "-compression_level",
      "3",
      "-loop",
      "0",
    ])
    .arg(&output_path);
  let output = tokio::time::timeout(Duration::from_secs(25), command.output())
    .await
    .ok()
    .and_then(std::result::Result::ok);
  if !output.is_some_and(|result| result.status.success()) {
    return None;
  }
  let mut bytes = fs::read(&output_path).await.unwrap_or_default();
  if !resample {
    let _ = normalize_webp_timing(&mut bytes, duration_ms);
  }
  (bytes.len() <= max_animated_bytes && image_type(&bytes) == Some("webp")).then_some(bytes)
}

/// Output choices shared by slash commands and message shortcuts.
#[derive(Debug)]
pub struct RenderOptions {
  /// Optional pixel target, independent of provider scale selection in [`Layer::emote_at`].
  /// Values clamp to 24–256: a single image fits that square, while a composition uses the
  /// target as its column height. `None` preserves native dimensions within the width budget.
  pub size_pixels: Option<u16>,
  /// Scale overlays to the full column rather than preserving their aspect ratio.
  pub stretch: bool,
  /// Optional border in packed RGB form (`0xRRGGBB`), drawn four pixels wide around the canvas.
  pub border: Option<u32>,
}

/// Downloads bounded batches, probes each input, and renders from local temporary files.
///
/// Inputs are kept in the caller's order even though downloads within each batch run
/// concurrently. The temporary directory owns the staged assets until the output bytes have
/// been read. An animated composition uses the longest input's playback cycle.
///
/// # Errors
///
/// Fails on an empty or oversized layer list, failed or oversized downloads, invalid image
/// dimensions, excessive aggregate pixels or animation frames, missing animation timing,
/// a subprocess failure or deadline, or output above the attachment budget.
/// Any failed input stops the composition.
pub async fn compose(
  http: &Client,
  layers: &[Layer],
  cache: Option<&Url>,
  options: RenderOptions,
) -> Result<Image> {
  anyhow::ensure!(
    !layers.is_empty() && layers.len() <= MAX_INPUTS,
    "use 1–32 emotes or Discord images"
  );
  let temp = tempfile::tempdir()?;
  let mut total = 0;
  let mut assets = Vec::with_capacity(layers.len());
  for batch in layers.chunks(4) {
    let downloads = batch.iter().map(|layer| fetch(http, layer, cache));
    for (layer, download) in batch.iter().zip(join_all(downloads).await) {
      let (bytes, ext) = download?;
      total += bytes.len();
      anyhow::ensure!(
        total <= 20 * 1024 * 1024,
        "composition inputs exceed 20 MiB"
      );
      let file = temp.path().join(format!("{}.{ext}", assets.len()));
      let webp_animation = if ext == "webp" {
        webp_animation(&bytes)
      } else {
        None
      };
      let webp_delays = if ext == "webp" {
        webp_frame_delays(&bytes)
      } else {
        None
      };
      fs::write(&file, bytes).await?;
      let (info, duration_ms) = inspect(&file).await?;
      // Use the source WebP frame delays when available, while preserving static inputs.
      let duration_ms = duration_ms.map(|duration| {
        webp_animation
          .as_ref()
          .map_or(duration, |webp| webp.duration_ms)
      });
      let frame_delays = webp_delays.unwrap_or_else(|| info.frame_delays.clone());
      assets.push(Asset {
        info,
        duration_ms,
        path: file,
        overlay: layer.overlay,
        webp_animation,
        encoding: AssetEncoding::Encoded,
        frame_delays,
      });
    }
  }
  render(temp.path(), &assets, options).await
}

/// Downloads deduplicated inputs and renders an animated looping WebP worldline sequence.
///
/// Each trajectory step takes the first frame of its emote (`trim=end_frame=1`), fits it into a
/// uniform square cell with transparent padding, appends a 4 px bottom slice-progress bar, and
/// normalizes per-frame WebP delays (`600 ms` per step). Repeated catalog emotes are fetched once.
///
/// # Errors
///
/// Fails when fewer than 2 or more than 32 layers are passed, a download or pixel budget check
/// fails, `FFmpeg` cannot encode within its 25-second deadline, or output exceeds the budget.
#[expect(
  clippy::too_many_lines,
  reason = "Keep deduplicated staging, filter graph construction, and animated WebP encoding together"
)]
pub async fn compose_sequence(
  http: &Client,
  layers: &[Layer],
  cache: Option<&Url>,
  options: RenderOptions,
) -> Result<Image> {
  anyhow::ensure!(
    (2..=MAX_INPUTS).contains(&layers.len()),
    "use 2–32 path frames"
  );
  let mut unique_indices: HashMap<String, usize> = HashMap::with_capacity(layers.len());
  let mut unique_layers: Vec<&Layer> = Vec::with_capacity(layers.len());
  let mut step_to_unique: Vec<usize> = Vec::with_capacity(layers.len());
  for layer in layers {
    let key = String::from(cache_url(layer.url(), cache));
    if let Some(&idx) = unique_indices.get(&key) {
      step_to_unique.push(idx);
    } else {
      let idx = unique_layers.len();
      unique_indices.insert(key, idx);
      unique_layers.push(layer);
      step_to_unique.push(idx);
    }
  }

  let temp = tempfile::tempdir()?;
  let mut total_bytes = 0usize;
  let mut unique_assets: Vec<Asset> = Vec::with_capacity(unique_layers.len());
  for batch in unique_layers.chunks(4) {
    let downloads = batch.iter().map(|layer| fetch(http, layer, cache));
    for download in join_all(downloads).await {
      let (bytes, ext) = download?;
      total_bytes += bytes.len();
      anyhow::ensure!(
        total_bytes <= 20 * 1024 * 1024,
        "composition inputs exceed 20 MiB"
      );
      let file = temp.path().join(format!("u{}.{ext}", unique_assets.len()));
      fs::write(&file, bytes).await?;
      let (info, _duration_ms) = inspect(&file).await?;
      unique_assets.push(Asset {
        info,
        duration_ms: None,
        path: file,
        overlay: false,
        webp_animation: None,
        encoding: AssetEncoding::Encoded,
        frame_delays: Vec::new(),
      });
    }
  }

  let mut frame_pixels = 0u64;
  for asset in &unique_assets {
    let pixels = u64::from(asset.info.width) * u64::from(asset.info.height);
    frame_pixels = frame_pixels.saturating_add(pixels.saturating_mul(asset.info.frames as u64));
  }
  let step_assets: Vec<&Asset> = step_to_unique
    .iter()
    .filter_map(|&idx| unique_assets.get(idx))
    .collect();
  let mut step_pixels = 0u64;
  for asset in &step_assets {
    step_pixels =
      step_pixels.saturating_add(u64::from(asset.info.width) * u64::from(asset.info.height));
  }
  anyhow::ensure!(
    step_pixels <= MAX_SOURCE_PIXELS && frame_pixels <= MAX_FRAME_PIXELS,
    "path sequence exceeds the decoded pixel budget"
  );

  let steps = step_assets.len();
  let step_ms = 600u64;
  let total_ms = (steps as u64) * step_ms;
  let output = temp.path().join("path-emote.webp");
  let bytes = tokio::time::timeout(Duration::from_secs(25), async {
    let mut command = Command::new("ffmpeg");
    command
      .kill_on_drop(true)
      .stdin(Stdio::null())
      .stdout(Stdio::null())
      .stderr(Stdio::piped());
    command.args([
      "-nostdin",
      "-y",
      "-hide_banner",
      "-loglevel",
      "error",
      "-filter_complex_threads",
      "1",
    ]);
    for asset in &step_assets {
      command.args([
        "-reinit_filter",
        "0",
        "-protocol_whitelist",
        "file,pipe",
        "-format_whitelist",
        IMAGE_FORMATS,
        "-threads",
        "1",
        "-max_pixels",
        "4194304",
      ]);
      command.arg("-i").arg(&asset.path);
    }

    let frame_size = u32::from(options.size_pixels.unwrap_or(112).clamp(32, 160));
    let bar_h = 4u32;
    let total_h = frame_size + bar_h;
    let mut filters = Vec::new();
    for step in 0..steps {
      let fill_w = (((u64::from(frame_size) * (step as u64 + 1)) + (steps as u64 / 2))
        / steps as u64)
        .clamp(1, u64::from(frame_size));
      filters.push(format!(
        "[{step}:v]trim=end_frame=1,setpts=PTS-STARTPTS,format=rgba,\
        scale={frame_size}:{frame_size}:force_original_aspect_ratio=decrease,\
        pad={frame_size}:{frame_size}:(ow-iw)/2:(oh-ih)/2:color=0x00000000,\
        pad={frame_size}:{total_h}:0:0:color=0x161b22ff,\
        drawbox=x=0:y={frame_size}:w={fill_w}:h={bar_h}:color=0x58a6ffff:t=fill,setsar=1[s{step}]"
      ));
    }
    let concat_inputs = (0..steps)
      .map(|step| format!("[s{step}]"))
      .collect::<Vec<_>>()
      .concat();
    filters.push(format!("{concat_inputs}concat=n={steps}:v=1:a=0[seq_raw]"));
    if let Some(color) = options.border {
      filters.push(format!(
        "[seq_raw]format=rgba,pad=iw+8:ih+8:4:4:color=0x{color:06x}[decorated]"
      ));
    } else {
      filters.push("[seq_raw]null[decorated]".to_owned());
    }
    filters.push(format!("[decorated]settb=1/1000,setpts=N*{step_ms}[out]"));

    command
      .arg("-filter_complex")
      .arg(filters.join(";"))
      .args([
        "-map",
        "[out]",
        "-map_metadata",
        "-1",
        "-an",
        "-threads",
        "1",
        "-fs",
      ])
      .arg(MAX_ATTACHMENT.to_string())
      .args([
        "-c:v",
        "libwebp_anim",
        "-pix_fmt",
        "bgra",
        "-lossless",
        "1",
        "-compression_level",
        "2",
        "-fps_mode",
        "passthrough",
        "-enc_time_base",
        "1:1000",
        "-loop",
        "0",
        "-t",
      ])
      .arg(format!("{total_ms}ms"))
      .arg(&output);

    let status = command.output().await?;
    anyhow::ensure!(
      status.status.success(),
      "FFmpeg could not render the worldline animation: {}",
      String::from_utf8_lossy(&status.stderr)
    );
    let mut stamped = fs::read(&output).await?;
    anyhow::ensure!(
      normalize_webp_timing(&mut stamped, total_ms),
      "could not normalize worldline animation timing"
    );
    stamp_bounded(
      stamped,
      "path-emote.webp",
      "worldline animation is too large",
    )
  })
  .await
  .context("FFmpeg exceeded its 25-second rendering budget")??;

  Ok(Image {
    bytes,
    filename: "path-emote.webp",
  })
}

/// One drawn grid cell: an index into the grid's layers and an opacity in `(0, 1]`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Tile {
  /// Index into the layers passed to [`compose_grid`].
  pub layer: usize,
  /// Opacity applied to the layer's alpha channel.
  pub opacity: f64,
}

/// Most cells one grid renders; each cell is one overlay in the filter graph.
const MAX_GRID_CELLS: usize = 32;
/// Transparent spacing around and between grid cells, in pixels.
const GRID_GAP: u32 = 4;

/// Renders a static PNG grid of first frames, `columns` cells wide, over a dark card.
///
/// Each layer is downloaded and decoded once, however many cells show it. Cells are square,
/// sized by `options.size_pixels` (clamped to `32..=128`, default `72`); `None` leaves a cell
/// empty, and a [`Tile`] fades its layer by its opacity.
///
/// # Errors
///
/// Fails when the layer, cell, or column counts are out of bounds, a tile names a missing layer
/// or has an opacity outside `(0, 1]`, a download or pixel budget check fails, `FFmpeg` cannot
/// encode within its 25-second deadline, or the output exceeds the attachment budget.
pub async fn compose_grid(
  http: &Client,
  layers: &[Layer],
  cells: &[Option<Tile>],
  columns: usize,
  cache: Option<&Url>,
  options: RenderOptions,
) -> Result<Image> {
  anyhow::ensure!(
    (1..=MAX_INPUTS).contains(&layers.len()),
    "use 1–32 grid layers"
  );
  anyhow::ensure!(
    (1..=MAX_GRID_CELLS).contains(&cells.len())
      && columns > 0
      && cells.len().is_multiple_of(columns),
    "use 1–32 grid cells in full rows"
  );
  anyhow::ensure!(
    cells
      .iter()
      .flatten()
      .all(|tile| { tile.layer < layers.len() && tile.opacity > 0.0 && tile.opacity <= 1.0 }),
    "grid tiles must name a layer and have an opacity in (0, 1]"
  );

  let temp = tempfile::tempdir()?;
  let assets = stage_stills(http, layers, cache, temp.path()).await?;
  let uses: Vec<usize> = (0..assets.len())
    .map(|layer| {
      cells
        .iter()
        .flatten()
        .filter(|tile| tile.layer == layer)
        .count()
    })
    .collect();
  let filters = grid_filters(&uses, cells, columns, &options);
  let output = temp.path().join("gauge-emote.png");
  let bytes = tokio::time::timeout(Duration::from_secs(25), async {
    let mut command = Command::new("ffmpeg");
    command
      .kill_on_drop(true)
      .stdin(Stdio::null())
      .stdout(Stdio::null())
      .stderr(Stdio::piped());
    command.args([
      "-nostdin",
      "-y",
      "-hide_banner",
      "-loglevel",
      "error",
      "-filter_complex_threads",
      "1",
    ]);
    for asset in &assets {
      // A mid-stream pixel format change must not rebuild the graph and drop finished inputs.
      command.args([
        "-reinit_filter",
        "0",
        "-protocol_whitelist",
        "file,pipe",
        "-format_whitelist",
        IMAGE_FORMATS,
        "-threads",
        "1",
        "-max_pixels",
        "4194304",
      ]);
      command.arg("-i").arg(&asset.path);
    }
    command
      .arg("-filter_complex")
      .arg(filters)
      .args([
        "-map",
        "[out]",
        "-map_metadata",
        "-1",
        "-an",
        "-threads",
        "1",
        "-frames:v",
        "1",
        "-fs",
      ])
      .arg(MAX_ATTACHMENT.to_string())
      .args(["-c:v", "png", "-pix_fmt", "rgba"])
      .arg(&output);
    let status = command.output().await?;
    anyhow::ensure!(
      status.status.success(),
      "FFmpeg could not render the grid: {}",
      String::from_utf8_lossy(&status.stderr)
    );
    stamp_bounded(
      fs::read(&output).await?,
      "gauge-emote.png",
      "grid image is too large",
    )
  })
  .await
  .context("FFmpeg exceeded its 25-second rendering budget")??;

  Ok(Image {
    bytes,
    filename: "gauge-emote.png",
  })
}

/// Downloads and probes each layer once for a still render, within the byte and pixel budgets.
///
/// # Errors
///
/// Fails on a download, probe, or write failure, inputs above 20 MiB, or decoded source pixels or
/// animation frame work above the budgets `compose_sequence` uses.
async fn stage_stills(
  http: &Client,
  layers: &[Layer],
  cache: Option<&Url>,
  directory: &Path,
) -> Result<Vec<Asset>> {
  let mut total_bytes = 0usize;
  let mut assets: Vec<Asset> = Vec::with_capacity(layers.len());
  for batch in layers.chunks(4) {
    let downloads = batch.iter().map(|layer| fetch(http, layer, cache));
    for download in join_all(downloads).await {
      let (bytes, ext) = download?;
      total_bytes += bytes.len();
      anyhow::ensure!(
        total_bytes <= 20 * 1024 * 1024,
        "composition inputs exceed 20 MiB"
      );
      let file = directory.join(format!("g{}.{ext}", assets.len()));
      fs::write(&file, bytes).await?;
      let (info, _duration_ms) = inspect(&file).await?;
      assets.push(Asset {
        info,
        duration_ms: None,
        path: file,
        overlay: false,
        webp_animation: None,
        encoding: AssetEncoding::Encoded,
        frame_delays: Vec::new(),
      });
    }
  }
  anyhow::ensure!(
    within_still_budget(&assets),
    "grid exceeds the decoded pixel budget"
  );
  Ok(assets)
}

/// Whether staged inputs fit the decoder canvas budget and, counting every frame `FFmpeg` may decode
/// from an animation, the animation work budget.
fn within_still_budget(assets: &[Asset]) -> bool {
  let mut source_pixels = 0u64;
  let mut frame_pixels = 0u64;
  for asset in assets {
    let pixels = u64::from(asset.info.width) * u64::from(asset.info.height);
    source_pixels = source_pixels.saturating_add(pixels);
    frame_pixels = frame_pixels.saturating_add(pixels.saturating_mul(asset.info.frames as u64));
  }
  source_pixels <= MAX_SOURCE_PIXELS && frame_pixels <= MAX_FRAME_PIXELS
}

/// Builds the grid filter graph: one split per used input, faded tiles, and overlays on a card.
///
/// `uses[i]` counts the tiles that show input `i`; inputs with no tile are left unconnected.
fn grid_filters(
  uses: &[usize],
  cells: &[Option<Tile>],
  columns: usize,
  options: &RenderOptions,
) -> String {
  let cell = u32::from(options.size_pixels.unwrap_or(72).clamp(32, 128));
  let rows = cells.len().div_ceil(columns.max(1));
  let span = |count: usize| {
    let count = u32::try_from(count).unwrap_or(u32::MAX);
    count
      .saturating_mul(cell)
      .saturating_add(count.saturating_add(1).saturating_mul(GRID_GAP))
  };
  let (width, height) = (span(columns), span(rows));
  let mut filters = Vec::with_capacity(uses.len() + 2 * cells.len() + 2);
  for (input, &count) in uses.iter().enumerate() {
    if count == 0 {
      continue;
    }
    let mut outputs = String::new();
    for copy in 0..count {
      #[expect(
        clippy::let_underscore_must_use,
        reason = "Writing into a String cannot fail"
      )]
      let _ = write!(outputs, "[u{input}_{copy}]");
    }
    filters.push(format!(
      "[{input}:v]trim=end_frame=1,setpts=PTS-STARTPTS,format=rgba,\
      scale={cell}:{cell}:force_original_aspect_ratio=decrease,\
      pad={cell}:{cell}:(ow-iw)/2:(oh-ih)/2:color=0x00000000,setsar=1,\
      split={count}{outputs}"
    ));
  }
  filters.push(format!(
    "color=c=0x161b22ff:s={width}x{height}:r=1:d=1,format=rgba[card0]"
  ));
  let mut card = 0usize;
  for (position, tile) in cells.iter().enumerate() {
    let Some(tile) = tile else { continue };
    // Earlier tiles of the same layer consumed that many split outputs.
    let copy = cells
      .iter()
      .take(position)
      .flatten()
      .filter(|earlier| earlier.layer == tile.layer)
      .count();
    let source = format!("u{}_{copy}", tile.layer);
    let faded = format!("t{position}");
    if tile.opacity < 1.0 {
      filters.push(format!(
        "[{source}]colorchannelmixer=aa={:.6}[{faded}]",
        tile.opacity
      ));
    } else {
      filters.push(format!("[{source}]null[{faded}]"));
    }
    let (row, column) = (position / columns.max(1), position % columns.max(1));
    let x = GRID_GAP + u32::try_from(column).unwrap_or(0) * (cell + GRID_GAP);
    let y = GRID_GAP + u32::try_from(row).unwrap_or(0) * (cell + GRID_GAP);
    filters.push(format!(
      "[card{card}][{faded}]overlay=x={x}:y={y}:format=auto[card{}]",
      card + 1
    ));
    card += 1;
  }
  if let Some(color) = options.border {
    filters.push(format!(
      "[card{card}]pad=iw+8:ih+8:4:4:color=0x{color:06x}[out]"
    ));
  } else {
    filters.push(format!("[card{card}]null[out]"));
  }
  filters.join(";")
}

/// First video stream dimensions and its number of image packets.
///
/// [`inspect`] rejects zero dimensions and bounds decoded pixel counts before construction
/// reaches layout planning.
#[derive(Debug, Deserialize)]
struct Dimensions {
  width: u32,
  height: u32,
  #[serde(skip)]
  frames: usize,
  /// Per-frame durations in milliseconds reported by `FFprobe` for animated inputs.
  #[serde(skip)]
  frame_delays: Vec<u32>,
}

/// On-disk representation of a staged [`Asset`] passed to `FFmpeg`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AssetEncoding {
  /// Standard image container decoded via `FFmpeg`'s allowlisted image demuxers.
  Encoded,
  /// Pre-normalized tightly packed RGBA pixels (`width × height × 4` bytes).
  RawRgba,
}

/// Probed media staged for one render. The composition owns the temporary directory.
struct Asset {
  info: Dimensions,
  /// The duration of one playback cycle, or `None` for a static image.
  duration_ms: Option<u64>,
  path: PathBuf,
  overlay: bool,
  webp_animation: Option<WebpAnimation>,
  /// Whether `path` holds an encoded image container or normalized raw RGBA bytes.
  encoding: AssetEncoding,
  /// Source per-frame delays in milliseconds for animated inputs.
  frame_delays: Vec<u32>,
}

/// Converts validated image dimensions into `(width, height, rgba_frame_bytes)`.
fn frame_dimensions(info: &Dimensions) -> (usize, usize, usize) {
  let width = usize::try_from(info.width).unwrap_or(0);
  let height = usize::try_from(info.height).unwrap_or(0);
  let frame_len = width.saturating_mul(height).saturating_mul(4);
  (width, height, frame_len)
}

/// Strips upstream metadata, stamps `Botge` provenance, and enforces [`MAX_ATTACHMENT`].
///
/// # Errors
///
/// Returns an error if the stamped output exceeds [`MAX_ATTACHMENT`].
fn stamp_bounded(bytes: Vec<u8>, filename: &str, too_large: &str) -> Result<Vec<u8>> {
  let stamped = metadata::stamp_output(bytes, filename);
  anyhow::ensure!(stamped.len() <= MAX_ATTACHMENT, "{too_large}");
  Ok(stamped)
}

/// Parses an `FFmpeg` `P7` PAM RGBA frame into `(width, height, rgba_payload)`.
fn parse_pam_rgba(bytes: &[u8]) -> Option<(u32, u32, &[u8])> {
  let rest = bytes.strip_prefix(b"P7\n")?;
  let end = rest.windows(7).position(|window| window == b"ENDHDR\n")?;
  let header = std::str::from_utf8(rest.get(..end)?).ok()?;
  let payload = rest.get(end + 7..)?;
  let (mut width, mut height, mut depth, mut maxval) = (None, None, None, None);
  for line in header.lines() {
    if let Some(value) = line.strip_prefix("WIDTH ") {
      width = value.parse::<u32>().ok();
    } else if let Some(value) = line.strip_prefix("HEIGHT ") {
      height = value.parse::<u32>().ok();
    } else if let Some(value) = line.strip_prefix("DEPTH ") {
      depth = value.parse::<u32>().ok();
    } else if let Some(value) = line.strip_prefix("MAXVAL ") {
      maxval = value.parse::<u32>().ok();
    }
  }
  let width = width.filter(|&w| w > 0)?;
  let height = height.filter(|&h| h > 0)?;
  if depth != Some(4) || maxval != Some(255) {
    return None;
  }
  let expected = usize::try_from(width)
    .ok()?
    .checked_mul(usize::try_from(height).ok()?)?
    .checked_mul(4)?;
  (payload.len() == expected).then_some((width, height, payload))
}

/// Normalizes a static image into a tightly packed raw RGBA file.
///
/// Decodes via self-describing PAM so EXIF-rotated JPEGs carry their autorotated display
/// dimensions instead of `FFprobe`'s coded dimensions.
///
/// # Errors
///
/// Returns an error if `FFmpeg` cannot decode the image, the blocking normalization task fails,
/// or writing the staged RGBA file fails.
async fn normalize_static_asset(directory: &Path, index: usize, asset: &Asset) -> Result<Asset> {
  let mut command = Command::new("ffmpeg");
  command
    .kill_on_drop(true)
    .stdin(Stdio::null())
    .stdout(Stdio::piped())
    .stderr(Stdio::piped());
  command.args([
    "-nostdin",
    "-hide_banner",
    "-loglevel",
    "error",
    "-reinit_filter",
    "0",
    "-protocol_whitelist",
    "file,pipe",
    "-format_whitelist",
    IMAGE_FORMATS,
    "-threads",
    "1",
    "-max_pixels",
    "4194304",
  ]);
  command.arg("-i").arg(&asset.path).args([
    "-frames:v",
    "1",
    "-f",
    "image2pipe",
    "-c:v",
    "pam",
    "-pix_fmt",
    "rgba",
    "-",
  ]);
  let output = command.output().await?;
  anyhow::ensure!(
    output.status.success(),
    "FFmpeg could not render the normalized frame: {}",
    String::from_utf8_lossy(&output.stderr)
  );
  // Synthetic layout fixtures may pair a 1×1 PNG with larger declared dimensions.
  let Some((pam_w, pam_h, payload)) = parse_pam_rgba(&output.stdout).filter(|&(w, h, _)| {
    (w, h) == (asset.info.width, asset.info.height)
      || (w, h) == (asset.info.height, asset.info.width)
  }) else {
    return Ok(clone_asset_ref(
      asset,
      asset.path.clone(),
      AssetEncoding::Encoded,
      Vec::new(),
    ));
  };
  let width = usize::try_from(pam_w)?;
  let height = usize::try_from(pam_h)?;
  let mut rgba = payload.to_vec();
  let normalized = tokio::task::spawn_blocking(move || {
    let mut scratch = normalize::FrameScratch::default();
    normalize::normalize_frame(&mut rgba, width, height, &mut scratch);
    rgba
  })
  .await?;
  let raw_path = directory.join(format!("norm-{index}.rgba"));
  fs::write(&raw_path, normalized).await?;
  let mut updated = clone_asset_ref(asset, raw_path, AssetEncoding::RawRgba, Vec::new());
  updated.info.width = pam_w;
  updated.info.height = pam_h;
  Ok(updated)
}

/// Background task collecting a child process's stderr output.
type StderrDrain = tokio::task::JoinHandle<Vec<u8>>;

/// Piped `FFmpeg` decoder/encoder pair and concurrent stderr drain tasks.
struct NormalizerPair {
  dec_child: tokio::process::Child,
  dec_stdout: tokio::process::ChildStdout,
  dec_stderr: StderrDrain,
  enc_child: tokio::process::Child,
  enc_stdin: tokio::process::ChildStdin,
  enc_stderr: StderrDrain,
}

/// Spawns a background task to drain a child process's stderr pipe without deadlocking.
fn spawn_stderr_drain(pipe: Option<tokio::process::ChildStderr>) -> StderrDrain {
  tokio::spawn(async move {
    let mut buf = Vec::new();
    if let Some(mut reader) = pipe {
      let _bytes = reader.read_to_end(&mut buf).await.unwrap_or(0);
    }
    buf
  })
}

/// Spawns the lossless `libwebp_anim` encoder process for animation normalization.
///
/// # Errors
///
/// Returns an error if the encoder process fails to spawn or lacks piped stdin/stderr.
fn spawn_normalizer_encoder(
  asset: &Asset,
  out_path: &Path,
  loops: u16,
) -> Result<(
  tokio::process::Child,
  tokio::process::ChildStdin,
  StderrDrain,
)> {
  let mut encoder = Command::new("ffmpeg");
  encoder
    .kill_on_drop(true)
    .stdin(Stdio::piped())
    .stdout(Stdio::null())
    .stderr(Stdio::piped());
  encoder
    .args([
      "-nostdin",
      "-y",
      "-hide_banner",
      "-loglevel",
      "error",
      "-f",
      "rawvideo",
      "-pix_fmt",
      "rgba",
      "-s",
    ])
    .arg(format!("{}x{}", asset.info.width, asset.info.height))
    .args([
      "-r",
      "25",
      "-i",
      "-",
      "-map_metadata",
      "-1",
      "-an",
      "-threads",
      "1",
      "-fs",
    ])
    .arg(MAX_ATTACHMENT.to_string())
    .args([
      "-c:v",
      "libwebp_anim",
      "-pix_fmt",
      "bgra",
      "-lossless",
      "1",
      "-compression_level",
      "2",
      "-fps_mode",
      "passthrough",
      "-enc_time_base",
      "1:1000",
      "-loop",
    ])
    .arg(loops.to_string())
    .arg(out_path);
  let mut enc_child = encoder.spawn()?;
  let enc_stdin = enc_child
    .stdin
    .take()
    .context("missing encoder stdin pipe")?;
  let enc_stderr = spawn_stderr_drain(enc_child.stderr.take());
  Ok((enc_child, enc_stdin, enc_stderr))
}

/// Spawns the `FFmpeg` decoder and lossless `libwebp_anim` encoder pair for animation normalization.
///
/// # Errors
///
/// Returns an error if either process fails to spawn or lacks the required stdio pipes.
fn spawn_normalizer_pair(asset: &Asset, out_path: &Path, loops: u16) -> Result<NormalizerPair> {
  let mut decoder = Command::new("ffmpeg");
  decoder
    .kill_on_drop(true)
    .stdin(Stdio::null())
    .stdout(Stdio::piped())
    .stderr(Stdio::piped());
  decoder.args([
    "-nostdin",
    "-hide_banner",
    "-loglevel",
    "error",
    "-reinit_filter",
    "0",
    "-protocol_whitelist",
    "file,pipe",
    "-format_whitelist",
    IMAGE_FORMATS,
    "-threads",
    "1",
    "-max_pixels",
    "4194304",
  ]);
  if asset.webp_animation.is_some() {
    decoder.args(["-min_delay", "1"]);
  }
  decoder.arg("-i").arg(&asset.path).args([
    "-fps_mode",
    "passthrough",
    "-f",
    "rawvideo",
    "-pix_fmt",
    "rgba",
    "-",
  ]);
  let mut dec_child = decoder.spawn()?;
  let dec_stdout = dec_child
    .stdout
    .take()
    .context("missing decoder stdout pipe")?;
  let dec_stderr = spawn_stderr_drain(dec_child.stderr.take());
  let (enc_child, enc_stdin, enc_stderr) = spawn_normalizer_encoder(asset, out_path, loops)?;
  Ok(NormalizerPair {
    dec_child,
    dec_stdout,
    dec_stderr,
    enc_child,
    enc_stdin,
    enc_stderr,
  })
}

/// Normalizes an animated asset frame-by-frame into a lossless animated WebP.
///
/// Downgrades to a static WebP when all normalized frames collapse to a single identical frame.
///
/// # Errors
///
/// Returns an error if either `FFmpeg` subprocess fails or reading/writing the normalized WebP
/// fails.
async fn normalize_animated_asset(directory: &Path, index: usize, asset: &Asset) -> Result<Asset> {
  let (width, height, frame_len) = frame_dimensions(&asset.info);
  let loops = asset.webp_animation.as_ref().map_or(0, |src| src.loops);
  let out_path = directory.join(format!("norm-{index}.webp"));
  let NormalizerPair {
    mut dec_child,
    mut dec_stdout,
    dec_stderr,
    mut enc_child,
    mut enc_stdin,
    enc_stderr,
  } = spawn_normalizer_pair(asset, &out_path, loops)?;

  let mut scratch = normalize::FrameScratch::default();
  let mut frame = vec![0_u8; frame_len];
  let mut pending: Option<(Vec<u8>, u32)> = None;
  let mut dedup_delays: Vec<u32> = Vec::new();
  let mut frame_index = 0_usize;
  loop {
    if dec_stdout.read_exact(&mut frame).await.is_err() {
      break;
    }
    let delay = asset.frame_delays.get(frame_index).copied().unwrap_or(100);
    frame_index += 1;
    let work = frame;
    let (normalized, returned_scratch) = tokio::task::spawn_blocking(move || {
      let mut buf = work;
      normalize::normalize_frame(&mut buf, width, height, &mut scratch);
      (buf, scratch)
    })
    .await?;
    scratch = returned_scratch;
    if let Some((prev, prev_delay)) = pending.as_mut()
      && *prev == normalized
    {
      *prev_delay = prev_delay.saturating_add(delay);
      frame = normalized;
    } else if let Some((prev, prev_delay)) = pending.replace((normalized, delay)) {
      if enc_stdin.write_all(&prev).await.is_err() {
        pending = None;
        break;
      }
      dedup_delays.push(prev_delay);
      frame = prev;
    } else {
      frame = vec![0_u8; frame_len];
    }
  }
  if let Some((last, last_delay)) = pending
    && enc_stdin.write_all(&last).await.is_ok()
  {
    dedup_delays.push(last_delay);
  }
  drop(enc_stdin);
  drop(dec_stdout);
  let dec_status = dec_child.wait().await?;
  let enc_status = enc_child.wait().await?;
  let dec_err = dec_stderr.await.unwrap_or_default();
  let enc_err = enc_stderr.await.unwrap_or_default();
  anyhow::ensure!(
    dec_status.success(),
    "FFmpeg could not decode animated emote: {}",
    String::from_utf8_lossy(&dec_err)
  );
  anyhow::ensure!(
    enc_status.success(),
    "FFmpeg could not encode normalized emote: {}",
    String::from_utf8_lossy(&enc_err)
  );

  if dedup_delays.len() > 1 {
    let mut bytes = fs::read(&out_path).await?;
    anyhow::ensure!(
      set_webp_frame_delays(&mut bytes, &dedup_delays),
      "FFmpeg produced an animated WebP whose frame timings could not be updated"
    );
    fs::write(&out_path, &bytes).await?;
    let mut updated = clone_asset_ref(asset, out_path, AssetEncoding::Encoded, dedup_delays);
    // Downstream `encode()` needs `-min_delay 1` for normalized GIF/APNG inputs stored as WebP.
    updated.webp_animation = Some(WebpAnimation {
      loops,
      duration_ms: asset.duration_ms.unwrap_or(0),
    });
    Ok(updated)
  } else {
    let mut updated = clone_asset_ref(asset, out_path, AssetEncoding::Encoded, Vec::new());
    updated.duration_ms = None;
    updated.webp_animation = None;
    updated.info.frames = 1;
    Ok(updated)
  }
}

/// Copies an [`Asset`]'s metadata with a replacement path and encoding.
fn clone_asset_ref(
  asset: &Asset,
  path: PathBuf,
  encoding: AssetEncoding,
  frame_delays: Vec<u32>,
) -> Asset {
  Asset {
    info: Dimensions {
      width: asset.info.width,
      height: asset.info.height,
      frames: asset.info.frames,
      frame_delays: asset.info.frame_delays.clone(),
    },
    duration_ms: asset.duration_ms,
    path,
    overlay: asset.overlay,
    webp_animation: asset.webp_animation.as_ref().map(|anim| WebpAnimation {
      loops: anim.loops,
      duration_ms: anim.duration_ms,
    }),
    encoding,
    frame_delays,
  }
}

/// Applies per-emote normalization to every staged asset.
///
/// # Errors
///
/// Propagates failures from [`normalize_static_asset`] or [`normalize_animated_asset`].
async fn normalize_assets(directory: &Path, assets: &[Asset]) -> Result<Vec<Asset>> {
  let mut normalized = Vec::with_capacity(assets.len());
  for (index, asset) in assets.iter().enumerate() {
    let updated = if asset.duration_ms.is_some() {
      normalize_animated_asset(directory, index, asset).await?
    } else {
      normalize_static_asset(directory, index, asset).await?
    };
    normalized.push(updated);
  }
  Ok(normalized)
}

/// Renders a PNG or WebP and fits animation timing within one rendering deadline.
///
/// Normalizes each input emote with perceptual `L2` contrast and multi-scale wavelet crispness,
/// uses WebP for an animated result or a single WebP input, enforces browser-safe WebP frame
/// timing, strips upstream metadata, and stamps `Botge` provenance.
///
/// # Errors
///
/// Returns an error for excessive decoded pixels or animation work, failed encoding, the
/// shared 25-second deadline, or animation timing that cannot be preserved.
async fn render(directory: &Path, assets: &[Asset], options: RenderOptions) -> Result<Image> {
  let mut source_pixels = 0u64;
  let mut frame_pixels = 0u64;
  for asset in assets {
    let pixels = u64::from(asset.info.width) * u64::from(asset.info.height);
    source_pixels = source_pixels.saturating_add(pixels);
    frame_pixels = frame_pixels.saturating_add(pixels.saturating_mul(asset.info.frames as u64));
  }
  anyhow::ensure!(
    source_pixels <= MAX_SOURCE_PIXELS && frame_pixels <= MAX_FRAME_PIXELS,
    "composition exceeds the decoded pixel budget; use fewer or smaller images"
  );
  let single_webp = match assets {
    [asset] => asset.path.extension().is_some_and(|ext| ext == "webp"),
    _ => false,
  };
  let (bytes, filename) = tokio::time::timeout(Duration::from_secs(25), async {
    let normalized = normalize_assets(directory, assets).await?;
    // Recompute animation duration after normalization in case identical frames collapsed to one.
    let duration_ms = normalized
      .iter()
      .filter_map(|asset| asset.duration_ms)
      .max();
    let filename = if duration_ms.is_some() || single_webp {
      "emotes.webp"
    } else {
      "emotes.png"
    };
    let output = directory.join(filename);
    // Skip a redundant second FFmpeg encode for a lone native-size animated emote when timing fits.
    if let [single] = normalized.as_slice()
      && let Some(duration) = single.duration_ms
      && options.border.is_none()
      && options.size_pixels.is_none()
      && single.info.width <= layout::MAX_CANVAS_WIDTH
    {
      let mut fast = fs::read(&single.path).await?;
      if normalize_webp_timing(&mut fast, duration) {
        let stamped = metadata::stamp_output(fast, filename);
        if stamped.len() <= MAX_ATTACHMENT {
          return Ok::<_, anyhow::Error>((stamped, filename));
        }
      }
    }
    let mut bytes = encode(&output, &normalized, &options, duration_ms, None).await?;
    if let Some(duration) = duration_ms
      && !normalize_webp_timing(&mut bytes, duration)
    {
      // Retry with fewer frame boundaries when the source timings cannot fit as encoded.
      bytes = encode(&output, &normalized, &options, duration_ms, Some(duration)).await?;
      anyhow::ensure!(
        normalize_webp_timing(&mut bytes, duration),
        "could not preserve the animation duration"
      );
    }
    let stamped = stamp_bounded(bytes, filename, "composition is too large")?;
    Ok::<_, anyhow::Error>((stamped, filename))
  })
  .await
  .context("FFmpeg exceeded its 25-second rendering budget")??;
  Ok(Image { bytes, filename })
}

/// Runs `FFmpeg` with local-only protocols and enforces the attachment size limit.
///
/// Filter labels form a pipeline: layout produces `canvas`, optional padding produces
/// `decorated`, and frame sampling produces the mapped output `out`.
///
/// `sample` supplies a playback duration for the retry filter, which drops frame boundaries
/// that are too close together. Animated output uses a millisecond time base and preserves a
/// single WebP's loop count when available. Multi-input animation loops indefinitely.
///
/// # Errors
///
/// Returns an error if `FFmpeg` cannot run or exits unsuccessfully, the output cannot be read,
/// or the encoded attachment exceeds the byte budget. Its caller owns the overall deadline.
#[expect(
  clippy::too_many_lines,
  reason = "Keep the ordered encoder setup and output validation together"
)]
async fn encode(
  output: &Path,
  assets: &[Asset],
  options: &RenderOptions,
  duration_ms: Option<u64>,
  sample: Option<u64>,
) -> Result<Vec<u8>> {
  let composition_duration = duration_ms
    .filter(|_| assets.len() > 1)
    .map(|duration| format!("{duration}ms"));
  let mut command = Command::new("ffmpeg");
  command
    .kill_on_drop(true)
    .stdin(Stdio::null())
    .stdout(Stdio::null())
    .stderr(Stdio::piped());
  command.args([
    "-nostdin",
    "-y",
    "-hide_banner",
    "-loglevel",
    "error",
    "-filter_complex_threads",
    "1",
  ]);
  for asset in assets {
    if asset.encoding == AssetEncoding::RawRgba {
      command
        .args(["-f", "rawvideo", "-pix_fmt", "rgba", "-s"])
        .arg(format!("{}x{}", asset.info.width, asset.info.height));
    } else {
      // Animated WebP decoders switch pixel formats between lossy and lossless frames. Rebuilding
      // the graph on such a switch would drop already finished still inputs and stall `hstack`
      // and `overlay`; the scale filter converts each frame's format without a rebuild instead.
      command.args(["-reinit_filter", "0"]);
      command.args([
        "-protocol_whitelist",
        "file,pipe",
        "-format_whitelist",
        IMAGE_FORMATS,
        "-threads",
        "1",
        "-max_pixels",
        "4194304",
      ]);
      if asset.webp_animation.is_some() {
        command.args(["-min_delay", "1"]);
      }
      if let Some(duration) = composition_duration.as_ref()
        && asset.duration_ms.is_some()
      {
        command.args(["-ignore_loop", "0", "-t", duration]);
      }
    }
    command.arg("-i").arg(&asset.path);
  }
  let border_filter = options.border.map_or_else(
    || "[canvas]null[decorated]".to_owned(),
    |color| format!("[canvas]format=rgba,pad=iw+8:ih+8:4:4:color=0x{color:06x}[decorated]"),
  );
  let sample_filter = sample.map_or_else(
    || "[decorated]null[out]".to_owned(),
    |duration| {
      // Dense bursts may contain more frames than fit at the browser's minimum delay.
      let last_start = duration.saturating_sub(MIN_WEBP_FRAME_MS);
      format!(
        "[decorated]settb=1/1000,select='isnan(prev_selected_pts)+gte(pts-prev_selected_pts,{MIN_WEBP_FRAME_MS})*lte(pts,{last_start})'[out]"
      )
    },
  );
  let filters = [layout(assets, options), border_filter, sample_filter].join(";");
  command
    .arg("-filter_complex")
    .arg(filters)
    .args([
      "-map",
      "[out]",
      "-map_metadata",
      "-1",
      "-an",
      "-threads",
      "1",
      "-fs",
    ])
    .arg(MAX_ATTACHMENT.to_string());
  if duration_ms.is_some() {
    let loops = match assets {
      [asset] => asset
        .webp_animation
        .as_ref()
        .map_or(0, |source| source.loops),
      _ => 0,
    };
    command
      .args([
        "-c:v",
        "libwebp_anim",
        "-pix_fmt",
        "bgra",
        "-lossless",
        "1",
        "-compression_level",
        "2",
        "-fps_mode",
        "passthrough",
        "-enc_time_base",
        "1:1000",
        "-loop",
      ])
      .arg(loops.to_string());
    if let Some(duration) = composition_duration.as_ref() {
      command.args(["-t", duration]);
    }
  } else {
    command.args(["-frames:v", "1", "-update", "1"]);
    if output.extension().is_some_and(|ext| ext == "webp") {
      command.args(["-c:v", "libwebp", "-lossless", "1"]);
    }
  }
  let status = command.arg(output).output().await?;
  anyhow::ensure!(
    status.status.success(),
    "FFmpeg could not render the composition: {}",
    String::from_utf8_lossy(&status.stderr)
  );
  anyhow::ensure!(
    fs::metadata(output).await?.len() <= MAX_ATTACHMENT as u64,
    "composition is too large"
  );
  Ok(fs::read(output).await?)
}

#[cfg(test)]
mod tests;
