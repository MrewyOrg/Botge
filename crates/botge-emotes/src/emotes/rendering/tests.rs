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
          frame_delays: Vec::new(),
        },
        duration_ms: Some(5000),
        path: directory.path().join(format!("missing-{index}.png")),
        overlay: false,
        webp_animation: None,
        encoding: AssetEncoding::Encoded,
        frame_delays: Vec::new(),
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
      frame_delays: Vec::new(),
    },
    duration_ms: None,
    path: png,
    overlay: false,
    webp_animation: None,
    encoding: AssetEncoding::Encoded,
    frame_delays: Vec::new(),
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
      frame_delays: Vec::new(),
    },
    path: directory.path().join("absent.png"),
    duration_ms: None,
    overlay: false,
    webp_animation: None,
    encoding: AssetEncoding::Encoded,
    frame_delays: Vec::new(),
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
    &[bad_layer.clone(), bad_layer.clone()],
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

  let big = vec![Layer::emote(&botge_test_support::example("Big", "big")).context("big layer")?; 5];
  let px_err = compose_sequence(&client, &big, Some(&server.origin), opts())
    .await
    .err()
    .context("expected pixel budget error")?;
  assert!(px_err.to_string().contains("decoded pixel budget"));

  let tile = [Some(Tile {
    layer: 0,
    opacity: 1.0,
  })];
  for (layers, message) in [
    (&[bad_layer][..], "FFmpeg could not render"),
    (&*many, "exceed 20 MiB"),
    (&*big, "decoded pixel budget"),
  ] {
    let error = compose_grid(&client, layers, &tile, 1, Some(&server.origin), opts())
      .await
      .err()
      .context("expected a grid staging error")?;
    assert!(error.to_string().contains(message), "{error}");
  }

  Ok(())
}

#[tokio::test]
async fn compose_grid_draws_faded_first_frames_on_a_card() -> Result<()> {
  let pixel = crate::tests::png_pixel()?;
  let mixed = STANDARD.decode(MIXED_FORMAT)?;
  let server = crate::tests::TestServer::start(
    Router::new()
      .route(
        "/7tv/emote/grid-a/2x.png",
        get(move || {
          let bytes = pixel.clone();
          async move { bytes }
        }),
      )
      .route(
        "/7tv/emote/grid-b/2x.webp",
        get(move || {
          let bytes = mixed.clone();
          async move { bytes }
        }),
      ),
  )
  .await?;
  let mut emote_a = botge_test_support::example("GridA", "grid-a");
  emote_a.image = "https://cdn.7tv.app/emote/grid-a/2x.png".into();
  let mut emote_b = botge_test_support::example("GridB", "grid-b");
  emote_b.image = "https://cdn.7tv.app/emote/grid-b/2x.webp".into();
  let layers = [
    Layer::emote(&emote_a).context("layer_a")?,
    Layer::emote(&emote_b).context("layer_b")?,
  ];
  let tile = |layer, opacity| Some(Tile { layer, opacity });
  let cells = [
    tile(0, 1.0),
    tile(1, 0.25),
    tile(0, 0.05),
    None,
    tile(1, 1.0),
    None,
  ];
  let options = |border| RenderOptions {
    size_pixels: Some(32),
    stretch: false,
    border,
  };
  let client = Client::new();
  let image = compose_grid(
    &client,
    &layers,
    &cells,
    3,
    Some(&server.origin),
    options(None),
  )
  .await?;
  assert_eq!(image.filename, "gauge-emote.png");
  // Three 32 px columns and two rows with 4 px gaps around and between cells.
  let size = |bytes: &[u8], at: usize| {
    bytes
      .get(at..at + 4)
      .and_then(|word| <[u8; 4]>::try_from(word).ok())
      .map(u32::from_be_bytes)
  };
  assert!(image.bytes.starts_with(b"\x89PNG"));
  assert_eq!(
    (size(&image.bytes, 16), size(&image.bytes, 20)),
    (Some(112), Some(76))
  );
  let bordered = compose_grid(
    &client,
    &layers,
    &cells,
    3,
    Some(&server.origin),
    options(Some(0x30_363d)),
  )
  .await?;
  assert_eq!(size(&bordered.bytes, 16), Some(120));

  for (bad_cells, columns, message) in [
    (&[][..], 1, "full rows"),
    (&cells[..5], 3, "full rows"),
    (&cells[..], 0, "full rows"),
    (&[tile(2, 1.0)][..], 1, "name a layer"),
    (&[tile(0, 0.0)][..], 1, "opacity"),
    (&[tile(0, 1.5)][..], 1, "opacity"),
  ] {
    let error = compose_grid(
      &client,
      &layers,
      bad_cells,
      columns,
      Some(&server.origin),
      options(None),
    )
    .await
    .err()
    .context("expected a grid validation error")?;
    assert!(error.to_string().contains(message), "{error}");
  }
  Ok(())
}

#[test]
fn grid_budget_counts_every_animation_frame() {
  let asset = |frames| Asset {
    info: Dimensions {
      width: 2048,
      height: 2048,
      frames,
      frame_delays: Vec::new(),
    },
    duration_ms: None,
    path: PathBuf::new(),
    overlay: false,
    webp_animation: None,
    encoding: AssetEncoding::Encoded,
    frame_delays: Vec::new(),
  };
  assert!(within_still_budget(&[asset(1), asset(1)]));
  // One frame fits the canvas budget, but 100 frames exceed the animation work budget.
  assert!(!within_still_budget(&[asset(100)]));
  assert!(!within_still_budget(&[
    asset(1),
    asset(1),
    asset(1),
    asset(1),
    asset(1)
  ]));
}

#[test]
fn grid_filters_leave_unused_inputs_unconnected() {
  let tile = |layer| {
    Some(Tile {
      layer,
      opacity: 1.0,
    })
  };
  let options = RenderOptions {
    size_pixels: Some(32),
    stretch: false,
    border: None,
  };
  // Input 1 has no tile, and input 0 is split once per tile in reading order.
  let filters = grid_filters(&[2, 0], &[tile(0), None, tile(0), None], 2, &options);
  assert!(filters.contains("split=2[u0_0][u0_1]"), "{filters}");
  assert!(!filters.contains("[1:v]"), "{filters}");
  assert!(filters.contains("[u0_1]"), "{filters}");
}

#[tokio::test]
async fn compose_grid_refuses_an_empty_layer_list_before_downloading() -> Result<()> {
  let cells = [Some(Tile {
    layer: 0,
    opacity: 1.0,
  })];
  let options = RenderOptions {
    size_pixels: None,
    stretch: false,
    border: None,
  };
  let error = compose_grid(&Client::new(), &[], &cells, 1, None, options)
    .await
    .err()
    .context("expected a layer count error")?;
  assert!(error.to_string().contains("grid layers"), "{error}");
  Ok(())
}

#[tokio::test]
#[expect(
  clippy::too_many_lines,
  reason = "Keep static, animated WebP/GIF, fallback, and error sprite checks together"
)]
async fn renders_static_and_animated_sprites_and_rejects_invalid_downloads() -> Result<()> {
  assert!(sprite_within_budget(&Dimensions {
    width: 64,
    height: 64,
    frames: 1,
    frame_delays: Vec::new(),
  }));
  assert!(!sprite_within_budget(&Dimensions {
    width: 4097,
    height: 4097,
    frames: 1,
    frame_delays: Vec::new(),
  }));
  assert!(!sprite_within_budget(&Dimensions {
    width: 2048,
    height: 2048,
    frames: 100,
    frame_delays: Vec::new(),
  }));

  let png = std::sync::Arc::new(crate::tests::png_pixel()?);
  let animated = std::sync::Arc::new(STANDARD.decode(ANIMATED_OVERLAY)?);
  let mut fifty_gif = Vec::with_capacity(1189);
  fifty_gif.extend_from_slice(b"GIF89a\x01\x00\x01\x00\x80\x00\x00\xff\x00\x00\x00\x00\x00");
  fifty_gif.extend_from_slice(b"\x21\xff\x0bNETSCAPE2.0\x03\x01\x00\x00\x00");
  for _ in 0..50 {
    fifty_gif.extend_from_slice(
      b"\x21\xf9\x04\x04\x05\x00\x00\x00\x2c\x00\x00\x00\x00\x01\x00\x01\x00\x00\x02\x02\x44\x01\x00",
    );
  }
  fifty_gif.push(0x3b);
  let gif_arc = std::sync::Arc::new(fifty_gif);
  let pixels = std::sync::Arc::clone(&png);
  let anim_bytes = std::sync::Arc::clone(&animated);
  let gif_bytes = std::sync::Arc::clone(&gif_arc);
  let server = crate::tests::TestServer::start(
    Router::new()
      .route(
        "/7tv/emote/{id}/2x.png",
        get(
          move |axum::extract::Path(id): axum::extract::Path<String>| {
            let pixels = std::sync::Arc::clone(&pixels);
            async move {
              if id == "thumb" {
                pixels.as_ref().clone()
              } else {
                b"not-an-image".to_vec()
              }
            }
          },
        ),
      )
      .route(
        "/7tv/emote/anim/2x.webp",
        get(move || {
          let anim_bytes = std::sync::Arc::clone(&anim_bytes);
          async move { anim_bytes.as_ref().clone() }
        }),
      )
      .route(
        "/7tv/emote/fifty/2x.gif",
        get(move || {
          let gif_bytes = std::sync::Arc::clone(&gif_bytes);
          async move { gif_bytes.as_ref().clone() }
        }),
      ),
  )
  .await?;
  let http = Client::new();
  let layer = Layer::emote(&botge_test_support::example("Thumb", "thumb")).context("layer")?;
  let sprite = emote_sprite(&http, &layer, Some(&server.origin), 64).await?;
  assert!(sprite.starts_with(b"\x89PNG"));
  assert!(sprite.len() <= MAX_SPRITE_BYTES);

  let mut anim_record = botge_test_support::example("Anim", "anim");
  anim_record.image = "https://cdn.7tv.app/emote/anim/2x.webp".to_owned();
  let anim_layer = Layer::emote(&anim_record).context("anim layer")?;
  let anim_sprite = emote_sprite(&http, &anim_layer, Some(&server.origin), 96).await?;
  assert_eq!(image_type(&anim_sprite), Some("webp"));
  assert!(anim_sprite.len() <= MAX_SPRITE_BYTES);

  let fallback = emote_sprite_bounded(&http, &anim_layer, Some(&server.origin), 64, 1).await?;
  assert!(fallback.starts_with(b"\x89PNG\r\n\x1a\n"));

  let mut gif_record = botge_test_support::example("Fifty", "fifty");
  gif_record.image = "https://cdn.7tv.app/emote/fifty/2x.gif".to_owned();
  let gif_layer = Layer::emote(&gif_record).context("gif layer")?;
  let gif_sprite = emote_sprite(&http, &gif_layer, Some(&server.origin), 48).await?;
  assert_eq!(image_type(&gif_sprite), Some("webp"));
  assert!(gif_sprite.len() <= MAX_SPRITE_BYTES);

  let missing_dir = tempfile::tempdir()?;
  assert!(
    encode_animated_sprite(
      missing_dir.path(),
      &missing_dir.path().join("missing.gif"),
      2,
      false,
      100,
      (64, MAX_SPRITE_BYTES),
    )
    .await
    .is_none()
  );

  let broken = Layer::emote(&botge_test_support::example("Broken", "broken")).context("layer")?;
  let error = emote_sprite(&http, &broken, Some(&server.origin), 64)
    .await
    .err()
    .context("expected an unrecognized image")?;
  assert!(error.to_string().contains("unrecognized"), "{error}");
  let corrupt = std::sync::Arc::new(b"\x89PNG\r\n\x1a\ntruncated".to_vec());
  let bytes = std::sync::Arc::clone(&corrupt);
  let corrupt_server = crate::tests::TestServer::start(Router::new().route(
    "/7tv/emote/{id}/2x.png",
    get(move || {
      let bytes = std::sync::Arc::clone(&bytes);
      async move { bytes.as_ref().clone() }
    }),
  ))
  .await?;
  let corrupt_layer =
    Layer::emote(&botge_test_support::example("Corrupt", "corrupt")).context("layer")?;
  let error = emote_sprite(&http, &corrupt_layer, Some(&corrupt_server.origin), 64)
    .await
    .err()
    .context("expected a corrupt image to fail")?;
  assert!(error.to_string().contains("pixel limit"), "{error}");
  Ok(())
}

#[tokio::test]
#[expect(
  clippy::too_many_lines,
  reason = "Covers single static PNG, fast-path WebP, deduped WebP, animated GIF, and decoder error"
)]
async fn normalizes_single_static_and_animated_emotes_with_metadata_and_dedup() -> Result<()> {
  let overlay = STANDARD.decode(ANIMATED_OVERLAY)?;
  // Build a 3-frame WebP with two identical leading frames ([40, 60, 80] -> [100, 80]).
  let chunks: Vec<([u8; 4], Vec<u8>)> = webp::webp_chunks(&overlay)
    .filter_map(|(tag, range)| overlay.get(range).map(|p| (tag, p.to_vec())))
    .collect();
  let mut anmf_frames: Vec<Vec<u8>> = chunks
    .iter()
    .filter(|(tag, _)| tag == b"ANMF")
    .map(|(_, data)| data.clone())
    .collect();
  let f0 = anmf_frames.first().context("missing frame 0")?.clone();
  let f2 = anmf_frames.pop().context("missing frame 2")?;
  let mut dup_webp = Vec::from(b"RIFF\0\0\0\0WEBP".as_slice());
  for (tag, data) in &chunks {
    if tag == b"ANMF" {
      continue;
    }
    dup_webp.extend_from_slice(tag);
    dup_webp.extend_from_slice(&u32::try_from(data.len())?.to_le_bytes());
    dup_webp.extend_from_slice(data);
    if data.len() % 2 == 1 {
      dup_webp.push(0);
    }
  }
  for frame in [&f0, &f0, &f2] {
    dup_webp.extend_from_slice(b"ANMF");
    dup_webp.extend_from_slice(&u32::try_from(frame.len())?.to_le_bytes());
    dup_webp.extend_from_slice(frame);
    if frame.len() % 2 == 1 {
      dup_webp.push(0);
    }
  }
  let riff_len = u32::try_from(dup_webp.len() - 8)?;
  dup_webp
    .get_mut(4..8)
    .context("missing riff length")?
    .copy_from_slice(&riff_len.to_le_bytes());
  assert!(set_webp_frame_delays(&mut dup_webp, &[40, 60, 80]));

  // Minimal 2-frame looping 1x1 GIF.
  let mut gif = Vec::new();
  gif.extend_from_slice(b"GIF89a\x01\x00\x01\x00\x80\x00\x00\xff\x00\x00\x00\xff\x00");
  gif.extend_from_slice(b"\x21\xff\x0bNETSCAPE2.0\x03\x01\x00\x00\x00");
  for color_idx in [0_u8, 1] {
    gif.extend_from_slice(b"\x21\xf9\x04\x04\x05\x00\x00\x00");
    gif.extend_from_slice(&[
      0x2c, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0x02, 0x02, color_idx, 0x01, 0x00,
    ]);
  }
  gif.push(0x3b);

  // Static PNG with an upstream tEXt chunk to verify stripping and Software=Botge stamping.
  let pixel = crate::tests::png_pixel()?;
  let iend_at = pixel
    .windows(4)
    .rposition(|bytes| bytes == b"IEND")
    .and_then(|pos| pos.checked_sub(4))
    .context("missing IEND")?;
  let mut dirty_png = pixel.get(..iend_at).context("truncated png")?.to_vec();
  let tag_data = b"tEXtComment\0upstream-tag";
  dirty_png.extend_from_slice(&u32::try_from(tag_data.len() - 4)?.to_be_bytes());
  dirty_png.extend_from_slice(tag_data);
  dirty_png.extend_from_slice(&0_u32.to_be_bytes());
  dirty_png.extend_from_slice(pixel.get(iend_at..).context("truncated iend")?);

  let mut burst = overlay.clone();
  assert!(set_webp_frame_delays(&mut burst, &[4, 7, 20]));
  let server = crate::tests::TestServer::start(
    Router::new()
      .route(
        "/7tv/emote/fast/2x.webp",
        get(move || async move { overlay }),
      )
      .route(
        "/7tv/emote/burst/2x.webp",
        get(move || async move { burst }),
      )
      .route(
        "/7tv/emote/dup/2x.webp",
        get(move || async move { dup_webp }),
      )
      .route("/7tv/emote/anim/2x.gif", get(move || async move { gif }))
      .route(
        "/7tv/emote/png/2x.png",
        get(move || async move { dirty_png }),
      ),
  )
  .await?;
  let layer = |id: &str, ext: &str| -> Result<Layer> {
    let mut emote = botge_test_support::example("Norm", id);
    emote.image = format!("https://cdn.7tv.app/emote/{id}/2x.{ext}");
    Layer::emote(&emote).context("invalid fixture layer")
  };
  let client = Client::new();
  let default_opts = || RenderOptions {
    size_pixels: None,
    stretch: false,
    border: None,
  };

  let fast = compose(
    &client,
    &[layer("fast", "webp")?],
    Some(&server.origin),
    default_opts(),
  )
  .await?;
  assert_eq!(fast.filename, "emotes.webp");
  assert_eq!(delays(&fast), [101, 89, 59]);
  assert_eq!(
    webp_animation(&fast.bytes).context("missing anim")?.loops,
    3
  );
  assert!(String::from_utf8_lossy(&fast.bytes).contains("xmp:CreatorTool=\"Botge\""));

  // Bordered native-size animated WebP bypasses the fast path and still stamps Botge XMP.
  let bordered_anim = compose(
    &client,
    &[layer("fast", "webp")?],
    Some(&server.origin),
    RenderOptions {
      size_pixels: None,
      stretch: false,
      border: Some(0x0011_2233),
    },
  )
  .await?;
  assert_eq!(bordered_anim.filename, "emotes.webp");
  assert!(String::from_utf8_lossy(&bordered_anim.bytes).contains("xmp:CreatorTool=\"Botge\""));

  // Dense burst on the native-size path falls through to encode() retry ([4, 7, 20] -> [11, 20]).
  let burst_out = compose(
    &client,
    &[layer("burst", "webp")?],
    Some(&server.origin),
    default_opts(),
  )
  .await?;
  assert_eq!(burst_out.filename, "emotes.webp");
  assert_eq!(delays(&burst_out), [11, 20]);
  assert!(String::from_utf8_lossy(&burst_out.bytes).contains("xmp:CreatorTool=\"Botge\""));

  let dedup = compose(
    &client,
    &[layer("dup", "webp")?],
    Some(&server.origin),
    default_opts(),
  )
  .await?;
  assert_eq!(delays(&dedup), [100, 80]);
  assert!(String::from_utf8_lossy(&dedup.bytes).contains("xmp:CreatorTool=\"Botge\""));

  let anim_gif = compose(
    &client,
    &[layer("anim", "gif")?],
    Some(&server.origin),
    default_opts(),
  )
  .await?;
  assert_eq!(anim_gif.filename, "emotes.webp");
  assert!(String::from_utf8_lossy(&anim_gif.bytes).contains("xmp:CreatorTool=\"Botge\""));

  let cleaned_png = compose(
    &client,
    &[layer("png", "png")?],
    Some(&server.origin),
    default_opts(),
  )
  .await?;
  assert_eq!(cleaned_png.filename, "emotes.png");
  let png_text = String::from_utf8_lossy(&cleaned_png.bytes);
  assert!(!png_text.contains("upstream-tag"));
  assert!(
    cleaned_png
      .bytes
      .windows(14)
      .any(|w| w == b"Software\0Botge")
  );

  // Missing animated source fails cleanly in the decoder stage.
  let dir = tempfile::tempdir()?;
  let missing_anim = Asset {
    info: Dimensions {
      width: 4,
      height: 4,
      frames: 2,
      frame_delays: vec![50, 50],
    },
    duration_ms: Some(100),
    path: dir.path().join("absent.webp"),
    overlay: false,
    webp_animation: None,
    encoding: AssetEncoding::Encoded,
    frame_delays: vec![50, 50],
  };
  let err = render(dir.path(), &[missing_anim], default_opts())
    .await
    .err()
    .context("missing animated asset accepted")?;
  assert!(
    err.to_string().contains("FFmpeg could not decode"),
    "{err:#}"
  );

  // Valid 1x1 PNG decoded as a 4x4 animation yields 0 full frames -> empty decoded frames error.
  let short_png = dir.path().join("short.png");
  fs::write(&short_png, pixel).await?;
  let empty_anim = Asset {
    info: Dimensions {
      width: 4,
      height: 4,
      frames: 1,
      frame_delays: vec![100],
    },
    duration_ms: Some(100),
    path: short_png,
    overlay: false,
    webp_animation: None,
    encoding: AssetEncoding::Encoded,
    frame_delays: vec![100],
  };
  let err = render(dir.path(), &[empty_anim], default_opts())
    .await
    .err()
    .context("empty animated frame stream accepted")?;
  assert!(
    err
      .to_string()
      .contains("FFmpeg could not encode normalized emote")
      || err.to_string().contains("no decoded frames"),
    "{err:#}"
  );
  Ok(())
}

#[test]
fn parses_pam_rgba_headers_and_rejects_malformed_inputs() {
  let valid = [
    b"P7\nWIDTH 2\nHEIGHT 1\nDEPTH 4\nMAXVAL 255\nTUPLTYPE RGB_ALPHA\nENDHDR\n".as_slice(),
    &[1, 2, 3, 4, 5, 6, 7, 8],
  ]
  .concat();
  assert_eq!(
    parse_pam_rgba(&valid),
    Some((2, 1, &[1_u8, 2, 3, 4, 5, 6, 7, 8][..]))
  );
  for bad in [
    b"P6\nWIDTH 1\nHEIGHT 1\nENDHDR\n1234".as_slice(),
    b"P7\nWIDTH 1\nHEIGHT 1\nDEPTH 4\nMAXVAL 255\n",
    b"P7\n\xff\nENDHDR\n1234",
    b"P7\nWIDTH 0\nHEIGHT 1\nDEPTH 4\nMAXVAL 255\nENDHDR\n",
    b"P7\nWIDTH 1\nHEIGHT 0\nDEPTH 4\nMAXVAL 255\nENDHDR\n",
    b"P7\nWIDTH 4294967295\nHEIGHT 4294967295\nDEPTH 4\nMAXVAL 255\nENDHDR\n",
    b"P7\nWIDTH 1\nHEIGHT 1\nDEPTH 3\nMAXVAL 255\nENDHDR\n123",
    b"P7\nWIDTH 1\nHEIGHT 1\nDEPTH 4\nMAXVAL 65535\nENDHDR\n1234",
    b"P7\nWIDTH 1\nHEIGHT 1\nDEPTH 4\nMAXVAL 255\nENDHDR\n123",
  ] {
    assert_eq!(parse_pam_rgba(bad), None);
  }
}

#[test]
fn rejects_stamped_outputs_over_attachment_limit() -> Result<()> {
  let ok = stamp_bounded(vec![1, 2, 3], "out.bin", "too large")?;
  assert_eq!(ok, [1, 2, 3]);
  let err = stamp_bounded(vec![0; MAX_ATTACHMENT + 1], "out.bin", "too large");
  assert!(matches!(err, Err(error) if error.to_string().contains("too large")));
  Ok(())
}

#[tokio::test]
async fn downgrades_identical_frame_animation_and_rotates_exif_jpeg() -> Result<()> {
  let dir = tempfile::tempdir()?;
  // Build an animated GIF with two identical solid frames (collapses to 1 frame after dedup).
  let dup_gif = dir.path().join("same.gif");
  let status = Command::new("ffmpeg")
    .args([
      "-nostdin",
      "-y",
      "-hide_banner",
      "-loglevel",
      "error",
      "-f",
      "lavfi",
      "-i",
      "color=c=red:s=4x4:d=0.2:r=10",
    ])
    .arg(&dup_gif)
    .status()
    .await?;
  assert!(status.success());
  let (info, duration) = inspect(&dup_gif).await?;
  assert!(duration.is_some());
  let image = render(
    dir.path(),
    &[Asset {
      info,
      duration_ms: duration,
      path: dup_gif,
      overlay: false,
      webp_animation: None,
      encoding: AssetEncoding::Encoded,
      frame_delays: vec![100, 100],
    }],
    RenderOptions {
      size_pixels: None,
      stretch: false,
      border: None,
    },
  )
  .await?;
  assert_eq!(image.filename, "emotes.png");
  assert_eq!(image_type(&image.bytes), Some("png"));

  // Build an 8x4 JPEG and inject EXIF Orientation=6 (90° CW) -> rendered output must be 4x8.
  let rot_jpg = dir.path().join("rot.jpg");
  let jpg_status = Command::new("ffmpeg")
    .args([
      "-nostdin",
      "-y",
      "-hide_banner",
      "-loglevel",
      "error",
      "-f",
      "lavfi",
      "-i",
      "color=c=blue:s=8x4",
      "-frames:v",
      "1",
    ])
    .arg(&rot_jpg)
    .status()
    .await?;
  assert!(jpg_status.success());
  let raw = fs::read(&rot_jpg).await?;
  let tiff: &[u8] = &[
    b'I', b'I', 0x2a, 0x00, 0x08, 0x00, 0x00, 0x00, 0x01, 0x00, 0x12, 0x01, 0x03, 0x00, 0x01, 0x00,
    0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  ];
  let exif = [b"Exif\0\0".as_slice(), tiff].concat();
  let app1_len = u16::try_from(exif.len() + 2)?;
  let app1 = [b"\xff\xe1".as_slice(), &app1_len.to_be_bytes(), &exif].concat();
  let (soi, rest) = raw.split_at_checked(2).context("truncated JPEG header")?;
  let with_exif = [soi, &app1, rest].concat();
  fs::write(&rot_jpg, with_exif).await?;
  let (jpg_info, jpg_dur) = inspect(&rot_jpg).await?;
  assert_eq!((jpg_info.width, jpg_info.height), (8, 4));
  let rot_out = render(
    dir.path(),
    &[Asset {
      info: jpg_info,
      duration_ms: jpg_dur,
      path: rot_jpg,
      overlay: false,
      webp_animation: None,
      encoding: AssetEncoding::Encoded,
      frame_delays: Vec::new(),
    }],
    RenderOptions {
      size_pixels: None,
      stretch: false,
      border: None,
    },
  )
  .await?;
  let rot_path = dir.path().join(rot_out.filename);
  fs::write(&rot_path, rot_out.bytes).await?;
  let (out_info, _) = inspect(&rot_path).await?;
  assert_eq!((out_info.width, out_info.height), (4, 8));
  Ok(())
}

#[tokio::test]
async fn skips_mismatched_static_fixtures_and_reports_decode_errors() -> Result<()> {
  let dir = tempfile::tempdir()?;
  // Synthetic 1x1 PNG claiming 4x4 dimensions bypasses static normalization cleanly.
  let small_png = dir.path().join("small.png");
  fs::write(&small_png, crate::tests::png_pixel()?).await?;
  let mismatch = normalize_static_asset(
    dir.path(),
    0,
    &Asset {
      info: Dimensions {
        width: 4,
        height: 4,
        frames: 1,
        frame_delays: Vec::new(),
      },
      duration_ms: None,
      path: small_png.clone(),
      overlay: false,
      webp_animation: None,
      encoding: AssetEncoding::Encoded,
      frame_delays: Vec::new(),
    },
  )
  .await?;
  assert_eq!(mismatch.encoding, AssetEncoding::Encoded);
  assert_eq!(mismatch.path, small_png);

  // Missing static image reports FFmpeg failure clearly.
  let missing_err = normalize_static_asset(
    dir.path(),
    0,
    &Asset {
      info: Dimensions {
        width: 1,
        height: 1,
        frames: 1,
        frame_delays: Vec::new(),
      },
      duration_ms: None,
      path: dir.path().join("absent.png"),
      overlay: false,
      webp_animation: None,
      encoding: AssetEncoding::Encoded,
      frame_delays: Vec::new(),
    },
  )
  .await
  .err()
  .context("missing static asset accepted")?;
  assert!(missing_err.to_string().contains("FFmpeg could not render"));
  Ok(())
}
