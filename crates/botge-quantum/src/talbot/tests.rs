//! Unit tests for Talbot parsing, strict response verification, and closed-form math.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Fixture errors and assertion panics describe test failures"
)]

use super::*;

fn single_cell_frame(tau: f64, shots: u32) -> TalbotFrameCounts {
  let mut grid = vec![vec![0u32; 16]; 16];
  let mut x_counts = vec![0u32; 16];
  let mut y_counts = vec![0u32; 16];
  if let Some(cell) = grid.first_mut().and_then(|row| row.first_mut()) {
    *cell = shots;
  }
  if let Some(cell) = x_counts.first_mut() {
    *cell = shots;
  }
  if let Some(cell) = y_counts.first_mut() {
    *cell = shots;
  }
  TalbotFrameCounts {
    tau_label: "0".into(),
    tau,
    shots,
    x_counts,
    y_counts,
    grid,
    pr_2d: 1.0,
    entropy_2d: 0.0,
    bell_mi_bits: 0.0,
    regime: "integer revival (1x1)".into(),
  }
}

fn frame_plan_and_response() -> Result<(TalbotPlan, TalbotResponse, Vec<u8>), &'static str> {
  let tau = TalbotTau::parse("1/4")?;
  let plan = TalbotPlan::new(
    "Pog".into(),
    TalbotConfig {
      mode: TalbotMode::Frame(tau),
      bits: 4,
      diagram: Diagram::Include,
      size: Size::default(),
    },
  );
  let mut frame = single_cell_frame(0.25, TALBOT_FRAME_SHOTS);
  frame.tau_label = "1/4".into();
  frame.regime = "dyadic revival (2x2)".into();
  let fake_png = [PNG_MAGIC, b"data"].concat();
  let response = TalbotResponse {
    mode: "frame".into(),
    qubits: 8,
    grid_size: 16,
    total_shots: TALBOT_FRAME_SHOTS,
    frames: vec![frame],
    media_mime: "image/png".into(),
    media_b64: STANDARD.encode(&fake_png),
    diagram_png_b64: Some(STANDARD.encode(&fake_png)),
  };
  Ok((plan, response, fake_png))
}

#[test]
fn closed_form_matches_dyadic_revivals_and_certified_nondyadic_windows() {
  let n = 16;
  assert!((talbot_pr_2d_exact(n, 0.0) - 1.0).abs() < 1e-12);
  assert!((talbot_entropy_2d_exact(n, 0.0) - 0.0).abs() < 1e-12);
  assert!((talbot_pr_2d_exact(n, 0.5) - 1.0).abs() < 1e-12);
  assert!((talbot_pr_2d_exact(n, 0.25) - 4.0).abs() < 1e-12);
  assert!((talbot_entropy_2d_exact(n, 0.25) - 2.0).abs() < 1e-12);
  assert!((talbot_pr_2d_exact(n, 0.125) - 16.0).abs() < 1e-12);
  assert!((talbot_pr_2d_exact(n, 1.0 / 32.0) - 256.0).abs() < 1e-12);

  // CertTalbot.lean exact non-dyadic windows (N = 16).
  let certified = [
    (1.0 / 3.0, 18.747_251_5, 18.747_252_5, 5.041_651, 5.041_652),
    (1.0 / 5.0, 45.943_755_5, 45.943_756_5, 6.092_864, 6.092_865),
    (1.0 / 7.0, 82.897_371_5, 82.897_372_5, 6.835_764, 6.835_765),
    (1.0 / 10.0, 43.969_664_5, 43.969_665_5, 6.143_570, 6.143_571),
  ];
  for (tau, pr_lo, pr_hi, h_lo, h_hi) in certified {
    let pr = talbot_pr_2d_exact(n, tau);
    let h = talbot_entropy_2d_exact(n, tau);
    assert!(
      pr > pr_lo && pr < pr_hi,
      "PR2({tau}) = {pr} outside ({pr_lo}, {pr_hi})"
    );
    assert!(
      h > h_lo && h < h_hi,
      "H2({tau}) = {h} outside ({h_lo}, {h_hi})"
    );
  }
  assert!(talbot_prob_1d_exact(n, 1.0 / 3.0, 8) < 1e-24);
  assert!(talbot_prob_1d_exact(n, 1.0 / 5.0, 8) < 1e-24);
  assert!(talbot_prob_1d_exact(n, 1.0 / 10.0, 0) < 1e-24);
}

#[test]
fn parses_tau_fractions_and_decimals_strictly() -> Result<(), &'static str> {
  assert!((TalbotTau::parse("1/4")?.value() - 0.25).abs() < 1e-12);
  assert!((TalbotTau::parse("0.375")?.value() - 0.375).abs() < 1e-12);
  assert!((TalbotTau::parse("1")?.value() - 1.0).abs() < 1e-12);
  assert!((TalbotTau::parse("0")?.value() - 0.0).abs() < 1e-12);
  for bad in [
    "",
    "0.1234567890123456789012345",
    "2",
    "-0.1",
    "5/4",
    "1/0",
    "NaN",
    "inf",
    "abc",
    "a/2",
    "1/b",
  ] {
    assert_ne!(
      TalbotTau::parse(bad).err(),
      None,
      "expected error for {bad:?}"
    );
  }
  Ok(())
}

#[test]
fn plan_resolve_checks_counts_metrics_magic_and_diagram() -> Result<(), String> {
  let (plan, response, fake_png) = frame_plan_and_response()?;
  let verified = plan
    .resolve(response.clone())
    .map_err(|error| error.to_string())?;
  assert_eq!(verified.filename(), "talbot-emote.png");
  assert_eq!(verified.diagram_png(), Some(fake_png.as_slice()));
  assert!(verified.to_string().contains("Pog"));

  let mut bad_metric = response.clone();
  if let Some(frame) = bad_metric.frames.first_mut() {
    frame.pr_2d = 9.0;
  }
  assert_eq!(plan.resolve(bad_metric), Err(QuantumError::Invalid));

  let mut bad_entropy = response.clone();
  if let Some(frame) = bad_entropy.frames.first_mut() {
    frame.entropy_2d = 1.0;
  }
  assert_eq!(plan.resolve(bad_entropy), Err(QuantumError::Invalid));

  let mut bad_diagram_b64 = response.clone();
  bad_diagram_b64.diagram_png_b64 = Some("!!!".into());
  assert_eq!(plan.resolve(bad_diagram_b64), Err(QuantumError::Invalid));

  let mut bad_diagram_magic = response.clone();
  bad_diagram_magic.diagram_png_b64 = Some(STANDARD.encode(b"not-png"));
  assert_eq!(plan.resolve(bad_diagram_magic), Err(QuantumError::Invalid));

  let mut oversized_media = response.clone();
  let mut big_media = PNG_MAGIC.to_vec();
  big_media.resize(MAX_TALBOT_PNG_BYTES + 1, 0);
  oversized_media.media_b64 = STANDARD.encode(&big_media);
  assert_eq!(plan.resolve(oversized_media), Err(QuantumError::Invalid));

  let mut oversized_diagram = response.clone();
  let mut big_diagram = PNG_MAGIC.to_vec();
  big_diagram.resize(MAX_TALBOT_DIAGRAM_BYTES + 1, 0);
  oversized_diagram.diagram_png_b64 = Some(STANDARD.encode(&big_diagram));
  assert_eq!(plan.resolve(oversized_diagram), Err(QuantumError::Invalid));

  let mut missing_diagram = response;
  missing_diagram.diagram_png_b64 = None;
  assert_eq!(plan.resolve(missing_diagram), Err(QuantumError::Invalid));
  Ok(())
}

#[test]
fn plan_resolve_rejects_every_mismatched_header_and_frame_guard() -> Result<(), String> {
  let (plan, response, _) = frame_plan_and_response()?;

  // Header checks.
  let header_mutators: [fn(&mut TalbotResponse); 5] = [
    |r| r.qubits = 6,
    |r| r.grid_size = 8,
    |r| r.frames.clear(),
    |r| r.total_shots = 1,
    |r| r.media_mime = "image/webp".into(),
  ];
  for mutate in header_mutators {
    let mut bad = response.clone();
    mutate(&mut bad);
    assert_eq!(plan.resolve(bad), Err(QuantumError::Invalid));
  }

  // Frame guards.
  let frame_mutators: [fn(&mut TalbotFrameCounts); 8] = [
    |f| f.tau = f64::NAN,
    |f| f.tau = 1.5,
    |f| {
      f.x_counts.pop();
    },
    |f| {
      f.y_counts.pop();
    },
    |f| {
      f.grid.pop();
    },
    |f| f.pr_2d = f64::NAN,
    |f| f.entropy_2d = f64::INFINITY,
    |f| f.bell_mi_bits = f64::NAN,
  ];
  for mutate in frame_mutators {
    let mut bad = response.clone();
    if let Some(frame) = bad.frames.first_mut() {
      mutate(frame);
    }
    assert_eq!(plan.resolve(bad), Err(QuantumError::Invalid));
  }

  // Matching row/column marginals whose total is short of expected_shots.
  let mut short_total = response;
  if let Some(frame) = short_total.frames.first_mut() {
    *frame = single_cell_frame(0.25, TALBOT_FRAME_SHOTS - 1);
    frame.shots = TALBOT_FRAME_SHOTS;
  }
  assert_eq!(plan.resolve(short_total), Err(QuantumError::Invalid));
  Ok(())
}

#[test]
fn covers_sweep_mode_defaults_accessors_and_error_branches() -> Result<(), String> {
  let default_cfg = TalbotConfig::default();
  assert_eq!(default_cfg.mode, TalbotMode::Sweep);
  assert_eq!(default_cfg.diagram, Diagram::Omit);
  let sweep_plan = TalbotPlan::new("Pog".into(), default_cfg);
  let req = sweep_plan.request(Some(b"img"));
  assert_eq!(req.mode, "sweep");
  assert_eq!(req.tau, None);
  assert!(req.sprite_b64.is_some());

  let fake_webp = [WEBP_RIFF, b"\x00\x00\x00\x00", WEBP_MARK, b"ok"].concat();
  let sweep_resp = TalbotResponse {
    mode: "sweep".into(),
    qubits: 8,
    grid_size: 16,
    total_shots: 16 * TALBOT_SWEEP_SHOTS_PER_FRAME,
    frames: std::iter::repeat_with(|| single_cell_frame(0.0, TALBOT_SWEEP_SHOTS_PER_FRAME))
      .take(TALBOT_SWEEP_FRAMES)
      .collect(),
    media_mime: "image/webp".into(),
    media_b64: STANDARD.encode(&fake_webp),
    diagram_png_b64: None,
  };
  let verified = sweep_plan
    .resolve(sweep_resp.clone())
    .map_err(|error| error.to_string())?;
  assert_eq!(verified.filename(), "talbot-emote.webp");
  assert_eq!(verified.media(), fake_webp.as_slice());
  assert_eq!(verified.frames().len(), TALBOT_SWEEP_FRAMES);
  assert!(verified.to_string().contains("sweep"));

  // Shape, shot, MIME, base64, row/col sum, and magic rejections.
  let mut bad_mode = sweep_resp.clone();
  bad_mode.mode = "frame".into();
  assert_eq!(sweep_plan.resolve(bad_mode), Err(QuantumError::Invalid));

  let mut bad_b64 = sweep_resp.clone();
  bad_b64.media_b64 = "!!!".into();
  assert_eq!(sweep_plan.resolve(bad_b64), Err(QuantumError::Invalid));

  let mut bad_magic = sweep_resp.clone();
  bad_magic.media_b64 = STANDARD.encode(b"not-webp");
  assert_eq!(sweep_plan.resolve(bad_magic), Err(QuantumError::Invalid));

  let mut bad_row = sweep_resp.clone();
  if let Some(frame) = bad_row.frames.first_mut() {
    frame.y_counts = vec![0u32; 16];
  }
  assert_eq!(sweep_plan.resolve(bad_row), Err(QuantumError::Invalid));

  let mut bad_col = sweep_resp.clone();
  if let Some(frame) = bad_col.frames.first_mut() {
    frame.x_counts = vec![0u32; 16];
  }
  assert_eq!(sweep_plan.resolve(bad_col), Err(QuantumError::Invalid));

  let mut bad_row_len = sweep_resp.clone();
  if let Some(row) = bad_row_len
    .frames
    .first_mut()
    .and_then(|f| f.grid.first_mut())
  {
    row.pop();
  }
  assert_eq!(sweep_plan.resolve(bad_row_len), Err(QuantumError::Invalid));

  let mut bad_shots = sweep_resp;
  if let Some(frame) = bad_shots.frames.first_mut() {
    frame.shots = 1;
  }
  assert_eq!(sweep_plan.resolve(bad_shots), Err(QuantumError::Invalid));

  Ok(())
}
