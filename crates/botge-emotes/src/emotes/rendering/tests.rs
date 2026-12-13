//! Renders small media fixtures with `FFmpeg` and checks the resulting bytes and playback timing.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture failures and assertion panics describe test failures"
)]

use axum::{Router, routing::get};
use base64::{Engine as _, engine::general_purpose::STANDARD};

use super::webp::tests::{ANIMATED_OVERLAY, delays};
use super::*;

#[tokio::test]
#[expect(
  clippy::literal_string_with_formatting_args,
  reason = "Braces identify an Axum route capture"
)]
async fn keeps_original_bytes_and_filenames_for_each_supported_image_format() -> Result<()> {
  let server = crate::tests::TestServer::start(Router::new().route(
    "/7tv/emote/{format}/2x.png",
    get(
      |axum::extract::Path(format): axum::extract::Path<String>| async move {
        match format.as_str() {
          "gif" => b"GIF89a".to_vec(),
          "jpg" => vec![255, 216, 255],
          "webp" => b"RIFF1234WEBP".to_vec(),
          _ => vec![],
        }
      },
    ),
  ))
  .await?;
  let http = Client::new();
  for format in ["gif", "jpg", "webp"] {
    let layer = Layer::emote(&botge_test_support::example("Original", format))
      .context("invalid fixture layer")?;
    let image = original(&http, &layer, Some(&server.origin)).await?;
    assert_eq!(image.filename, format!("emote.{format}"));
    assert_eq!(image_type(&image.bytes), Some(format));
  }
  Ok(())
}

#[tokio::test]
async fn rejects_decoder_memory_and_animation_work_before_starting_ffmpeg() -> Result<()> {
  let directory = tempfile::tempdir()?;
  // Missing inputs would produce an FFmpeg error if encoding were started.
  for (count, frames) in [(5, 1), (1, 100)] {
    let assets: Vec<_> = (0..count)
      .map(|index| Asset {
        info: Dimensions {
          width: 2048,
          height: 2048,
          frames,
        },
        duration_ms: Some(5000),
        path: directory.path().join(format!("missing-{index}.png")),
        overlay: false,
        transform: CanonicalTransform::default(),
        webp_animation: None,
      })
      .collect();
    let result = render(
      directory.path(),
      &assets,
      RenderOptions {
        size_pixels: Some(24),
        stretch: false,
        border: None,
      },
    )
    .await;
    assert!(matches!(result, Err(error) if error.to_string().contains("decoded pixel budget")));
    assert_eq!(std::fs::read_dir(directory.path())?.count(), 0);
  }
  Ok(())
}

#[test]
fn accepts_only_discord_media_and_maps_the_provider_cache() -> Result<()> {
  assert_eq!(
    Layer::discord("<:Wave:42>")
      .context("missing static emoji")?
      .url
      .path(),
    "/emojis/42.png"
  );
  assert_eq!(image_type(b"RIFF0000xxxx"), None);
  for invalid in [
    "https://:secret@cdn.discordapp.com/emojis/42.png",
    "https://cdn.discordapp.com/emojis/42.png#fragment",
    "https://cdn.discordapp.com/unsupported",
  ] {
    assert!(Layer::discord(invalid).is_none());
  }
  let emoji = Layer::discord("<a:Wave:42>").context("expected custom emoji")?;
  assert_eq!(
    emoji.url.as_str(),
    "https://cdn.discordapp.com/emojis/42.gif"
  );
  let attachment = Layer::discord("https://media.discordapp.net/attachments/1/2/test.png?x=1")
    .context("expected attachment")?;
  assert_eq!(attachment.url.path(), "/attachments/1/2/test.png");
  for rejected in [
    "http://cdn.discordapp.com/emojis/42.png",
    "https://cdn.discordapp.com/@me",
    "https://user@cdn.discordapp.com/emojis/42.png",
    "https://cdn.discordapp.com:8080/emojis/42.png",
    "https://127.0.0.1:80/attachments/1/2/test.png",
    "localhost",
    "<:x:invalid>",
  ] {
    assert!(Layer::discord(rejected).is_none());
  }
  let url = Url::parse("https://cdn.7tv.app/emote/abcd/2x.png?x=1")?;
  let cache = Url::parse("http://nginx:80")?;
  assert_eq!(
    cache_url(&url, Some(&cache)).as_str(),
    "http://nginx/7tv/emote/abcd/2x.png?x=1"
  );
  assert_eq!(cache_url(&url, None), url);
  assert_eq!(image_type(b"GIF87a"), Some("gif"));
  assert_eq!(image_type(b"GIF89a"), Some("gif"));
  assert_eq!(image_type(b"RIFF____WEBP"), Some("webp"));
  assert_eq!(image_type(b"\xff\xd8\xff"), Some("jpg"));
  assert_eq!(image_type(b"<html>"), None);
  Ok(())
}

// 8×8 red, green, and blue frames with delays of 73, 117, and 4000 ms.
const ANIMATED_BASE: &str = concat!(
  "UklGRrQAAABXRUJQVlA4WAoAAAACAAAABwAABwAAQU5JTQYAAAD/////AABBTk1GKAAAAAAA",
  "AAAAAAcAAAcAAEkAAAJWUDhMDwAAAC8HwAEABxD9j/4HIqL/AQBBTk1GKAAAAAAAAAAAAAcA",
  "AAcAAHUAAABWUDhMDwAAAC8HwAEAB1DAiP4HIqL/AQBBTk1GKAAAAAAAAAAAAAcAAAcAAKAP",
  "AABWUDhMDwAAAC8HwAEABxDR//4HIqL/AQA=",
);

#[tokio::test]
async fn downloads_originals_and_stacks_static_columns_with_a_gap() -> Result<()> {
  let pixel = crate::tests::png_pixel()?;
  let server = crate::tests::TestServer::start(Router::new().route(
    "/7tv/emote/1/2x.png",
    get({
      let pixel = pixel.clone();
      move || async move { pixel }
    }),
  ))
  .await?;
  let layer = Layer::emote(&botge_test_support::example("Wave", "1")).context("invalid fixture")?;
  let mut overlay = layer.clone();
  overlay.overlay = true;
  let client = Client::new();
  let image = original(&client, &layer, Some(&server.origin)).await?;
  assert_eq!(image.filename, "emote.png");
  assert_eq!(image.bytes, pixel);
  let png = compose(
    &client,
    &[layer.clone(), overlay, layer],
    Some(&server.origin),
    RenderOptions {
      size_pixels: Some(32),
      stretch: true,
      border: None,
    },
  )
  .await?;
  assert_eq!(png.filename, "emotes.png");
  assert_eq!(image_type(&png.bytes), Some("png"));
  // Two 32 px columns plus a 2 px gap; the overlay shares the first column.
  assert_eq!(crate::tests::png_dimensions(&png.bytes)?, (66, 32));
  std::assert_matches!(
    compose(
      &client,
      &[],
      Some(&server.origin),
      RenderOptions {
        size_pixels: Some(24),
        stretch: false,
        border: None,
      },
    )
    .await,
    Err(_)
  );
  Ok(())
}

#[tokio::test]
#[expect(
  clippy::too_many_lines,
  reason = "Keep the sequential fixture setup, actions, and assertions in one scenario"
)]
async fn preserves_webp_timing_and_syncs_static_and_animated_overlays() -> Result<()> {
  let pixel = crate::tests::png_pixel()?;
  let base = STANDARD.decode(ANIMATED_BASE)?;
  let overlay = STANDARD.decode(ANIMATED_OVERLAY)?;
  let server = crate::tests::TestServer::start(
    Router::new()
      .route("/7tv/emote/1/2x.png", get(move || async move { pixel }))
      .route("/7tv/emote/2/2x.webp", get(move || async move { base }))
      .route("/7tv/emote/3/2x.webp", get(move || async move { overlay })),
  )
  .await?;
  let layer = |id: &str, extension: &str, overlay: bool| -> Result<Layer> {
    let mut emote = botge_test_support::example("Wave", id);
    emote.image = format!("https://cdn.7tv.app/emote/{id}/2x.{extension}");
    emote.overlaying = overlay;
    Layer::emote(&emote).context("invalid fixture")
  };
  let client = Client::new();
  let still = layer("1", "png", false)?;
  let base = layer("2", "webp", false)?;
  let overlay = layer("3", "webp", true)?;
  let resize = compose(
    &client,
    std::slice::from_ref(&overlay),
    Some(&server.origin),
    RenderOptions {
      size_pixels: Some(24),
      stretch: false,
      border: None,
    },
  )
  .await?;
  assert_eq!(resize.filename, "emotes.webp");
  assert_eq!(delays(&resize), [101, 89, 59]);
  assert_eq!(
    webp_animation(&resize.bytes)
      .context("missing animation")?
      .loops,
    3
  );

  let still_overlay = compose(
    &client,
    &[still, overlay.clone()],
    Some(&server.origin),
    RenderOptions {
      size_pixels: Some(24),
      stretch: false,
      border: None,
    },
  )
  .await?;
  assert_eq!(delays(&still_overlay), [101, 89, 59]);
  let moving = compose(
    &client,
    &[base, overlay.clone()],
    Some(&server.origin),
    RenderOptions {
      size_pixels: Some(24),
      stretch: false,
      border: None,
    },
  )
  .await?;
  assert!(delays(&moving).starts_with(&[73, 28, 89, 59, 101, 89, 59, 101, 89]));
  assert_eq!(
    webp_animation(&moving.bytes)
      .context("missing composition animation")?
      .duration_ms,
    4190,
  );

  let mut column = overlay;
  column.overlay = false;
  let wide = compose(
    &client,
    &[layer("1", "png", false)?, column],
    Some(&server.origin),
    RenderOptions {
      size_pixels: Some(32),
      stretch: false,
      border: None,
    },
  )
  .await?;
  let dir = tempfile::tempdir()?;
  let file = dir.path().join(wide.filename);
  fs::write(&file, wide.bytes).await?;
  let (size, duration_ms) = inspect(&file).await?;
  assert_eq!((size.width, size.height), (32 + 2 + 16, 32));
  assert_eq!(duration_ms, Some(249));
  let frame = Command::new("ffmpeg")
    .args(["-v", "error", "-i"])
    .arg(&file)
    .args([
      "-frames:v",
      "1",
      "-pix_fmt",
      "rgba",
      "-f",
      "rawvideo",
      "pipe:1",
    ])
    .output()
    .await?;
  assert!(frame.status.success());
  assert_eq!(frame.stdout.len(), 50 * 32 * 4);
  assert_eq!(frame.stdout.get(32 * 4..34 * 4), Some([0; 8].as_slice()));
  assert_eq!(frame.stdout.get(34 * 4 + 3), Some(&255));
  Ok(())
}

#[tokio::test]
async fn rejects_non_images_and_oversized_inputs() -> Result<()> {
  let server = crate::tests::TestServer::start(
    Router::new()
      .route(
        "/7tv/emote/1/2x.png",
        get(|| async { "<html>Provider error</html>" }),
      )
      .route(
        "/7tv/emote/2/2x.png",
        get(|| async { vec![0; MAX_ASSET + 1] }),
      ),
  )
  .await?;
  let client = Client::new();
  for (id, expected) in [
    ("1", "unrecognized emote image format"),
    ("2", "provider response too large"),
  ] {
    let layer =
      Layer::emote(&botge_test_support::example("Wave", id)).context("invalid fixture")?;
    let error = original(&client, &layer, Some(&server.origin))
      .await
      .err()
      .context("accepted invalid input")?;
    assert_eq!(error.to_string(), expected);
  }
  Ok(())
}

#[tokio::test]
async fn renders_static_webp_and_reports_inaccessible_output_and_invalid_inputs() -> Result<()> {
  let directory = tempfile::tempdir()?;
  let png = directory.path().join("source.png");
  fs::write(&png, crate::tests::png_pixel()?).await?;
  let asset = Asset {
    info: Dimensions {
      width: 1,
      height: 1,
      frames: 1,
    },
    duration_ms: None,
    path: png,
    overlay: false,
    transform: CanonicalTransform::default(),
    webp_animation: None,
  };
  let options = RenderOptions {
    size_pixels: None,
    stretch: false,
    border: None,
  };
  let webp = directory.path().join("source.webp");
  let bytes = encode(&webp, std::slice::from_ref(&asset), &options, None, None).await?;
  assert_eq!(image_type(&bytes), Some("webp"));
  let asset = Asset {
    path: webp,
    ..asset
  };
  let image = render(directory.path(), std::slice::from_ref(&asset), options).await?;
  assert_eq!(image.filename, "emotes.webp");
  assert_eq!(image_type(&image.bytes), Some("webp"));
  let options = RenderOptions {
    size_pixels: None,
    stretch: false,
    border: None,
  };
  let error = encode(
    &directory.path().join("absent/output.png"),
    std::slice::from_ref(&asset),
    &options,
    None,
    None,
  )
  .await
  .err()
  .context("inaccessible output accepted")?;
  assert!(error.to_string().contains("FFmpeg could not render"));
  let invalid = botge_test_support::example("Untrusted", "bad");
  let mut invalid = invalid;
  invalid.image = "https://untrusted.example/image.png".into();
  assert!(Layer::emote(&invalid).is_none());
  Ok(())
}

/// Returns a one-pixel PNG of exactly `MAX_ASSET` bytes.
///
/// `FFmpeg` 9.1 scores `png_pipe` as a retry when bytes follow `IEND` inside the probe buffer, so a
/// `.png` name then selects `image2` and the format whitelist rejects the file. A `tEXt` chunk keeps
/// `IEND` outside that buffer. Probing accepts a placeholder chunk CRC.
fn max_asset_png() -> Result<Vec<u8>> {
  let png = crate::tests::png_pixel()?;
  let iend_tag = png
    .windows(4)
    .rposition(|bytes| bytes == b"IEND")
    .context("png fixture is missing IEND")?;
  let iend_at = iend_tag
    .checked_sub(4)
    .context("png fixture IEND chunk is truncated")?;
  let (body, iend) = png
    .split_at_checked(iend_at)
    .context("png fixture IEND chunk is truncated")?;
  let data_len = MAX_ASSET
    .checked_sub(
      body
        .len()
        .checked_add(12)
        .and_then(|len| len.checked_add(iend.len()))
        .context("png fixture length overflowed")?,
    )
    .filter(|len| *len >= b"Comment\0".len())
    .context("png fixture does not fit in the input budget")?;
  let mut chunk = Vec::new();
  chunk.extend(u32::try_from(data_len)?.to_be_bytes());
  chunk.extend(b"tEXtComment\0");
  chunk.resize(
    data_len
      .checked_add(8)
      .context("png chunk length overflowed")?,
    b'x',
  );
  chunk.extend(0u32.to_be_bytes());
  let mut padded = Vec::with_capacity(MAX_ASSET);
  padded.extend_from_slice(body);
  padded.extend_from_slice(&chunk);
  padded.extend_from_slice(iend);
  anyhow::ensure!(padded.len() == MAX_ASSET, "padded png has the wrong length");
  Ok(padded)
}

#[tokio::test]
async fn rejects_aggregate_input_bytes_and_propagates_encoder_failures() -> Result<()> {
  let padded = max_asset_png()?;
  let server = crate::tests::TestServer::start(Router::new().route(
    "/7tv/emote/padded/2x.png",
    get(move || async move { padded }),
  ))
  .await?;
  let layer = Layer::emote(&botge_test_support::example("Padded", "padded"))
    .context("invalid padded fixture")?;
  let error = compose(
    &Client::new(),
    &vec![layer; 11],
    Some(&server.origin),
    RenderOptions {
      size_pixels: None,
      stretch: false,
      border: None,
    },
  )
  .await
  .err()
  .context("aggregate input budget was ignored")?;
  assert!(
    error.to_string().contains("inputs exceed 20 MiB"),
    "{error:#}"
  );
  let directory = tempfile::tempdir()?;
  let asset = Asset {
    info: Dimensions {
      width: 1,
      height: 1,
      frames: 1,
    },
    path: directory.path().join("absent.png"),
    duration_ms: None,
    overlay: false,
    transform: CanonicalTransform::default(),
    webp_animation: None,
  };
  let error = render(
    directory.path(),
    &[asset],
    RenderOptions {
      size_pixels: None,
      stretch: false,
      border: None,
    },
  )
  .await
  .err()
  .context("encoder failure was lost")?;
  assert!(error.to_string().contains("FFmpeg could not render"));
  Ok(())
}

/// Two lossy frames followed by two lossless frames: the decoder switches from `yuva420p` to `argb`.
const MIXED_FORMAT: &str = "UklGRhwBAABXRUJQVlA4WAoAAAACAAAABwAABwAAQU5JTQYAAAD/////AABBTk1GQgAAAAAAAAAAAAcAAAcAABQAAAJWUDggKgAAAPABAJ0BKggACAACwEwloAJ0ugH4AATIAACb/8btxhvwXf+YJX5BuuQAAEFOTUZCAAAAAAAAAAAABwAABwAAFAAAAFZQOCAqAAAA1AEAnQEqCAAIAAAATCWgAnS6AfgAA7AA/rZX/4hno9TJd/8WcjEdl4AAQU5NRioAAAAAAAAAAAAHAAAHAAAUAAAAVlA4TBEAAAAvB8ABAAfQz3r1vf+BiOh/AABBTk1GKgAAAAAAAAAAAAcAAAcAABQAAABWUDhMEQAAAC8HwAEAB9DP+vW9/4GI6H8AAA==";

#[tokio::test]
async fn composes_still_images_with_animations_that_switch_pixel_formats() -> Result<()> {
  let pixel = crate::tests::png_pixel()?;
  let mixed = STANDARD.decode(MIXED_FORMAT)?;
  let server = crate::tests::TestServer::start(
    Router::new()
      .route("/7tv/emote/1/2x.png", get(move || async move { pixel }))
      .route("/7tv/emote/2/2x.webp", get(move || async move { mixed })),
  )
  .await?;
  let layer = |id: &str, extension: &str, overlay: bool| -> Result<Layer> {
    let mut emote = botge_test_support::example("Mixed", id);
    emote.image = format!("https://cdn.7tv.app/emote/{id}/2x.{extension}");
    emote.overlaying = overlay;
    Layer::emote(&emote).context("invalid fixture")
  };
  let client = Client::new();
  let still = layer("1", "png", false)?;
  // Side by side, and as an overlay on the still image: both previously stalled until the deadline.
  for layers in [
    [still.clone(), layer("2", "webp", false)?],
    [still.clone(), layer("2", "webp", true)?],
  ] {
    let options = RenderOptions {
      size_pixels: Some(16),
      stretch: false,
      border: None,
    };
    let image = tokio::time::timeout(
      Duration::from_secs(15),
      compose(&client, &layers, Some(&server.origin), options),
    )
    .await
    .context("rendering stalled")??;
    assert_eq!(image.filename, "emotes.webp");
    assert_eq!(delays(&image), [20, 20, 20, 20]);
  }
  Ok(())
}

#[tokio::test]
async fn compose_sequence_deduplicates_downloads_and_normalizes_progress_webp() -> Result<()> {
  use std::sync::atomic::{AtomicUsize, Ordering};

  let fetches = std::sync::Arc::new(AtomicUsize::new(0));
  let counter_a = std::sync::Arc::clone(&fetches);
  let counter_b = std::sync::Arc::clone(&fetches);
  let pixel = crate::tests::png_pixel()?;
  let mixed = STANDARD.decode(MIXED_FORMAT)?;

  let server = crate::tests::TestServer::start(
    Router::new()
      .route(
        "/7tv/emote/seq-a/2x.png",
        get(move || {
          counter_a.fetch_add(1, Ordering::Relaxed);
          let bytes = pixel.clone();
          async move { bytes }
        }),
      )
      .route(
        "/7tv/emote/seq-b/2x.webp",
        get(move || {
          counter_b.fetch_add(1, Ordering::Relaxed);
          let bytes = mixed.clone();
          async move { bytes }
        }),
      ),
  )
  .await?;

  let mut emote_a = botge_test_support::example("SeqA", "seq-a");
  emote_a.image = "https://cdn.7tv.app/emote/seq-a/2x.png".into();
  let mut emote_b = botge_test_support::example("SeqB", "seq-b");
  emote_b.image = "https://cdn.7tv.app/emote/seq-b/2x.webp".into();
  let layer_a = Layer::emote(&emote_a).context("layer_a")?;
  let layer_b = Layer::emote(&emote_b).context("layer_b")?;

  let client = Client::new();
  let image = compose_sequence(
    &client,
    &[
      layer_a.clone(),
      layer_b.clone(),
      layer_a.clone(),
      layer_b.clone(),
    ],
    Some(&server.origin),
    RenderOptions {
      size_pixels: Some(48),
      stretch: false,
      border: Some(0x30_363d),
    },
  )
  .await?;

  assert_eq!(image.filename, "path-emote.webp");
  assert_eq!(fetches.load(Ordering::Relaxed), 2);
  assert_eq!(delays(&image), [600, 600, 600, 600]);

  let borderless = compose_sequence(
    &client,
    &[layer_a.clone(), layer_b],
    Some(&server.origin),
    RenderOptions {
      size_pixels: Some(48),
      stretch: false,
      border: None,
    },
  )
  .await?;
  assert_eq!(borderless.filename, "path-emote.webp");
  assert_eq!(delays(&borderless), [600, 600]);

  let too_few_err = compose_sequence(
    &client,
    &[layer_a],
    Some(&server.origin),
    RenderOptions {
      size_pixels: None,
      stretch: false,
      border: None,
    },
  )
  .await
  .err()
  .context("expected layer count error")?;
  assert!(too_few_err.to_string().contains("2–32"));
  Ok(())
}

#[tokio::test]
async fn compose_sequence_enforces_input_and_pixel_budgets() -> Result<()> {
  let padded = max_asset_png()?;
  let mut bad_idat = crate::tests::png_pixel()?;
  if let Some(pos) = bad_idat.windows(4).position(|w| w == b"IDAT")
    && let Some(byte) = bad_idat.get_mut(pos + 6)
  {
    *byte ^= 0xFF;
  }
  let big_png = Command::new("ffmpeg")
    .args([
      "-nostdin",
      "-hide_banner",
      "-loglevel",
      "error",
      "-f",
      "lavfi",
      "-i",
      "color=c=white:s=2048x2048",
      "-frames:v",
      "1",
      "-f",
      "image2pipe",
      "-vcodec",
      "png",
      "pipe:1",
    ])
    .output()
    .await?
    .stdout;
  let server = crate::tests::TestServer::start(Router::new().route(
    "/7tv/emote/{id}/2x.png",
    get({
      let padded = padded.clone();
      move |axum::extract::Path(id): axum::extract::Path<String>| {
        let padded = padded.clone();
        let big = big_png.clone();
        let bad = bad_idat.clone();
        async move {
          if id == "big" {
            big
          } else if id == "bad_idat" {
            bad
          } else {
            padded
          }
        }
      }
    }),
  ))
  .await?;
  let client = Client::new();
  let opts = || RenderOptions {
    size_pixels: None,
    stretch: false,
    border: None,
  };

  let bad_layer =
    Layer::emote(&botge_test_support::example("Bad", "bad_idat")).context("bad layer")?;
  let ffmpeg_err = compose_sequence(
    &client,
    &[bad_layer.clone(), bad_layer],
    Some(&server.origin),
    opts(),
  )
  .await
  .err()
  .context("expected corrupt IDAT ffmpeg error")?;
  assert!(ffmpeg_err.to_string().contains("FFmpeg could not render"));

  let mut many = Vec::with_capacity(11);
  for idx in 0..11 {
    many.push(
      Layer::emote(&botge_test_support::example("Pad", &format!("p{idx}"))).context("pad layer")?,
    );
  }
  let size_err = compose_sequence(&client, &many, Some(&server.origin), opts())
    .await
    .err()
    .context("expected aggregate 20 MiB error")?;
  assert!(size_err.to_string().contains("exceed 20 MiB"));

  let big = Layer::emote(&botge_test_support::example("Big", "big")).context("big layer")?;
  let px_err = compose_sequence(&client, &vec![big; 5], Some(&server.origin), opts())
    .await
    .err()
    .context("expected pixel budget error")?;
  assert!(px_err.to_string().contains("decoded pixel budget"));

  Ok(())
}

async fn raw_rgba_frames(bytes: &[u8]) -> Result<(u32, u32, Vec<Vec<u8>>)> {
  let dir = tempfile::tempdir()?;
  let path = dir.path().join("out.webp");
  fs::write(&path, bytes).await?;
  let (dims, _) = inspect(&path).await?;
  let out = Command::new("ffmpeg")
    .args(["-v", "error", "-i"])
    .arg(&path)
    .args(["-pix_fmt", "rgba", "-f", "rawvideo", "pipe:1"])
    .output()
    .await?;
  anyhow::ensure!(out.status.success(), "ffmpeg decode failed");
  let frame_bytes = (dims.width as usize) * (dims.height as usize) * 4;
  anyhow::ensure!(frame_bytes > 0, "empty frame");
  let frames = out
    .stdout
    .chunks_exact(frame_bytes)
    .map(<[u8]>::to_vec)
    .collect();
  Ok((dims.width, dims.height, frames))
}

#[tokio::test]
#[expect(
  clippy::too_many_lines,
  reason = "Exercises all 8 D4 symmetries, color stages, and temporal filters end-to-end"
)]
async fn lowers_dihedral_color_and_temporal_transforms_with_alpha_and_loops() -> Result<()> {
  use botge_lang::{ColorTransform, Dihedral, Rgb, TemporalTransform};

  // Asymmetric 2×2 RGBA test image: TL=(255,0,0,255), TR=(0,255,0,255), BL=(0,0,255,255), BR=(255,255,0,255).
  let quad = Command::new("ffmpeg")
    .args([
      "-nostdin",
      "-hide_banner",
      "-loglevel",
      "error",
      "-f",
      "lavfi",
      "-i",
      "nullsrc=s=2x2,format=rgba,geq=r='if(lt(X,1),if(lt(Y,1),255,0),if(lt(Y,1),0,255))':g='if(lt(X,1),0,255)':b='if(lt(X,1),if(lt(Y,1),0,255),0)':a='255'",
      "-frames:v",
      "1",
      "-f",
      "image2pipe",
      "-vcodec",
      "png",
      "pipe:1",
    ])
    .output()
    .await?
    .stdout;
  let rect = Command::new("ffmpeg")
    .args([
      "-nostdin",
      "-hide_banner",
      "-loglevel",
      "error",
      "-f",
      "lavfi",
      "-i",
      "color=c=red@0.5:s=4x2,format=rgba",
      "-frames:v",
      "1",
      "-f",
      "image2pipe",
      "-vcodec",
      "png",
      "pipe:1",
    ])
    .output()
    .await?
    .stdout;
  let anim_base = STANDARD.decode(ANIMATED_BASE)?;
  let anim_overlay = STANDARD.decode(ANIMATED_OVERLAY)?;

  let server = crate::tests::TestServer::start(
    Router::new()
      .route("/7tv/emote/quad/2x.png", get(move || async move { quad }))
      .route("/7tv/emote/rect/2x.png", get(move || async move { rect }))
      .route(
        "/7tv/emote/base/2x.webp",
        get(move || async move { anim_base }),
      )
      .route(
        "/7tv/emote/ov/2x.webp",
        get(move || async move { anim_overlay }),
      ),
  )
  .await?;
  let client = Client::new();
  let opts = || RenderOptions {
    size_pixels: None,
    stretch: false,
    border: None,
  };
  let make_layer = |id: &str, ext: &str| -> Result<Layer> {
    let mut emote = botge_test_support::example("Fx", id);
    emote.image = format!("https://cdn.7tv.app/emote/{id}/2x.{ext}");
    Layer::emote(&emote).context("invalid fixture layer")
  };

  // Check D4 corner permutations on 2×2.
  let tl_expected = [
    ((0u8, false), [255u8, 0, 0, 255]),
    ((1, false), [0, 255, 0, 255]),
    ((2, false), [255, 255, 0, 255]),
    ((3, false), [0, 0, 255, 255]),
    ((0, true), [0, 255, 0, 255]),
    ((1, true), [255, 0, 0, 255]),
    ((2, true), [0, 0, 255, 255]),
    ((3, true), [255, 255, 0, 255]),
  ];
  for ((rot, flip), expected_tl) in tl_expected {
    let layer = make_layer("quad", "png")?.with_transform(CanonicalTransform {
      dihedral: Dihedral { rot, flip },
      ..Default::default()
    });
    let out = compose(&client, &[layer], Some(&server.origin), opts()).await?;
    let (_, _, frames) = raw_rgba_frames(&out.bytes).await?;
    assert_eq!(
      frames.first().and_then(|f| f.get(..4)),
      Some(expected_tl.as_slice()),
      "D4 ({rot}, {flip}) mismatch"
    );
  }

  // Quarter turns swap effective dimensions (4×2 -> 2×4).
  for (rot, expected_dims) in [(0, (4, 2)), (1, (2, 4)), (2, (4, 2)), (3, (2, 4))] {
    let layer = make_layer("rect", "png")?.with_transform(CanonicalTransform {
      dihedral: Dihedral { rot, flip: false },
      ..Default::default()
    });
    let out = compose(&client, &[layer], Some(&server.origin), opts()).await?;
    assert_eq!(
      crate::tests::png_dimensions(&out.bytes)?,
      expected_dims,
      "rot={rot}"
    );
  }

  // Alpha-preserving color pipeline on 50% opaque red pixel.
  let color_layer = make_layer("rect", "png")?.with_transform(CanonicalTransform {
    color: ColorTransform {
      hue_deg: 120,
      grayscale: false,
      tint: None,
      invert: true,
      opacity_bps: 5_000,
    },
    ..Default::default()
  });
  let colored = compose(&client, &[color_layer], Some(&server.origin), opts()).await?;
  let (_, _, c_frames) = raw_rgba_frames(&colored.bytes).await?;
  let c_px = c_frames
    .first()
    .and_then(|f| f.get(..4))
    .context("missing colored pixel")?;
  let c_alpha = c_px.get(3).copied().context("missing alpha")?;
  assert!(
    (60..=68).contains(&c_alpha),
    "expected ~64 alpha, got {c_px:?}"
  );

  let tinted_gray = make_layer("rect", "png")?.with_transform(CanonicalTransform {
    color: ColorTransform {
      hue_deg: 0,
      grayscale: true,
      tint: Some(Rgb {
        r: 255,
        g: 128,
        b: 0,
      }),
      invert: false,
      opacity_bps: 10_000,
    },
    ..Default::default()
  });
  let tg_out = compose(&client, &[tinted_gray], Some(&server.origin), opts()).await?;
  let (_, _, tg_frames) = raw_rgba_frames(&tg_out.bytes).await?;
  let tg_px = tg_frames
    .first()
    .and_then(|f| f.get(..4))
    .context("missing tinted gray pixel")?;
  let tg_alpha = tg_px.get(3).copied().context("missing alpha")?;
  assert!((124..=132).contains(&tg_alpha), "alpha dropped: {tg_px:?}");
  assert_eq!(
    tg_px.get(2).copied(),
    Some(0),
    "blue channel should be zeroed by orange tint"
  );

  // Temporal speed(2x) and reverse(base).
  let fast = make_layer("base", "webp")?.with_transform(CanonicalTransform {
    temporal: TemporalTransform::Playing {
      speed_num: 2,
      speed_den: 1,
      reversed: false,
      loops: 1,
    },
    ..Default::default()
  });
  let fast_out = compose(&client, &[fast], Some(&server.origin), opts()).await?;
  assert_eq!(
    webp_animation(&fast_out.bytes)
      .context("missing fast anim")?
      .duration_ms,
    2095
  );

  let reversed = make_layer("base", "webp")?.with_transform(CanonicalTransform {
    temporal: TemporalTransform::Playing {
      speed_num: 1,
      speed_den: 1,
      reversed: true,
      loops: 1,
    },
    ..Default::default()
  });
  let rev_out = compose(&client, &[reversed], Some(&server.origin), opts()).await?;
  let (_, _, rev_frames) = raw_rgba_frames(&rev_out.bytes).await?;
  assert_eq!(
    rev_frames.first().and_then(|f| f.get(..4)),
    Some([0u8, 0, 255, 255].as_slice())
  );
  assert_eq!(
    rev_frames.last().and_then(|f| f.get(..4)),
    Some([255u8, 0, 0, 255].as_slice())
  );

  // Freeze samples one static frame.
  for (num, den, expected_rgb) in [
    (0, 1, [255u8, 0, 0]),
    (1, 2, [0, 128, 0]),
    (1, 1, [0, 0, 255]),
  ] {
    let frozen = make_layer("base", "webp")?.with_transform(CanonicalTransform {
      temporal: TemporalTransform::Frozen { num, den },
      ..Default::default()
    });
    let f_out = compose(&client, &[frozen], Some(&server.origin), opts()).await?;
    assert!(webp_animation(&f_out.bytes).is_none());
    let (_, _, f_frames) = raw_rgba_frames(&f_out.bytes).await?;
    assert_eq!(f_frames.len(), 1);
    assert_eq!(
      f_frames.first().and_then(|f| f.get(..3)),
      Some(expected_rgb.as_slice())
    );
  }

  // Multi-input finite-loop overlay (ov has loops=3, 249ms) must keep looping across 4190ms base!
  let base_plain = make_layer("base", "webp")?;
  let mut ov_plain = make_layer("ov", "webp")?;
  ov_plain.overlay = true;
  let combined = compose(
    &client,
    &[base_plain, ov_plain],
    Some(&server.origin),
    opts(),
  )
  .await?;
  let combined_delays = delays(&combined);
  assert!(
    combined_delays.len() > 25,
    "short finite-loop overlay stopped early: only {} frames",
    combined_delays.len()
  );
  assert_eq!(
    webp_animation(&combined.bytes)
      .context("missing combined anim")?
      .duration_ms,
    4190
  );

  Ok(())
}

#[tokio::test]
#[expect(
  clippy::too_many_lines,
  reason = "Tests three separate budget failure modes in sequence"
)]
async fn rejects_duration_reverse_and_loop_budgets_before_starting_ffmpeg() -> Result<()> {
  use botge_lang::TemporalTransform;

  let directory = tempfile::tempdir()?;
  let dummy = directory.path().join("missing.webp");

  let too_long = Asset {
    info: Dimensions {
      width: 64,
      height: 64,
      frames: 10,
    },
    duration_ms: Some(10_000),
    path: dummy.clone(),
    overlay: false,
    transform: CanonicalTransform {
      temporal: TemporalTransform::Playing {
        speed_num: 1,
        speed_den: 1,
        reversed: false,
        loops: 7,
      },
      ..Default::default()
    },
    webp_animation: None,
  };
  let dur_err = render(
    directory.path(),
    &[too_long],
    RenderOptions {
      size_pixels: None,
      stretch: false,
      border: None,
    },
  )
  .await
  .err()
  .context("expected duration budget error")?;
  assert!(dur_err.to_string().contains("60-second animation budget"));

  let too_big_reverse = Asset {
    info: Dimensions {
      width: 2048,
      height: 1024,
      frames: 20,
    },
    duration_ms: Some(1000),
    path: dummy.clone(),
    overlay: false,
    transform: CanonicalTransform {
      temporal: TemporalTransform::Playing {
        speed_num: 1,
        speed_den: 1,
        reversed: true,
        loops: 1,
      },
      ..Default::default()
    },
    webp_animation: None,
  };
  let rev_err = render(
    directory.path(),
    &[too_big_reverse],
    RenderOptions {
      size_pixels: None,
      stretch: false,
      border: None,
    },
  )
  .await
  .err()
  .context("expected reverse pixel budget error")?;
  assert!(rev_err.to_string().contains("decoded pixel budget"));

  let too_many_loop_frames = Asset {
    info: Dimensions {
      width: 16,
      height: 16,
      frames: 32_768,
    },
    duration_ms: Some(1000),
    path: dummy,
    overlay: false,
    transform: CanonicalTransform {
      temporal: TemporalTransform::Playing {
        speed_num: 1,
        speed_den: 1,
        reversed: false,
        loops: 2,
      },
      ..Default::default()
    },
    webp_animation: None,
  };
  let loop_err = render(
    directory.path(),
    &[too_many_loop_frames],
    RenderOptions {
      size_pixels: None,
      stretch: false,
      border: None,
    },
  )
  .await
  .err()
  .context("expected loop frame budget error")?;
  assert!(loop_err.to_string().contains("loop frame budget"));

  Ok(())
}
