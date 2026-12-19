//! Checks label bounds, histogram buckets, and the exposition text.

#![expect(
  clippy::missing_panics_doc,
  reason = "Assertion panics describe test failures"
)]

use super::*;

/// Returns the value of the series line that starts with `series`.
fn value(text: &str, series: &str) -> Option<String> {
  text
    .lines()
    .find_map(|line| line.strip_prefix(series)?.strip_prefix(' '))
    .map(str::to_owned)
}

#[test]
fn bounds_command_labels_and_counts_responses_by_route() {
  let metrics = Metrics::default();
  let quote_names = ["quote", "quote-list", "Save Quote", "Delete Saved Quote"];
  for name in [
    "emote-compose",
    "emote-compose",
    "prefix-compose",
    "emote-stack",
    "drop table",
    "x",
  ]
  .into_iter()
  .chain(quote_names)
  {
    metrics.command(name);
  }
  metrics.activity_request("/catalog", 200);
  metrics.activity_request("/catalog", 200);
  metrics.activity_request("/catalog", 503);
  let text = metrics.render(3);
  let command = |name: &str| {
    value(
      &text,
      &format!("botge_commands_total{{command=\"{name}\"}}"),
    )
  };
  assert_eq!(command("emote-compose").as_deref(), Some("2"));
  assert_eq!(command("prefix-compose").as_deref(), Some("1"));
  assert_eq!(command("emote-stack").as_deref(), Some("1"));
  for name in quote_names {
    assert_eq!(command(name).as_deref(), Some("1"));
  }
  assert_eq!(command("other").as_deref(), Some("2"));
  assert_eq!(command("drop table"), None);
  let request = |status: u16| {
    value(
      &text,
      &format!("botge_activity_requests_total{{route=\"/catalog\",status=\"{status}\"}}"),
    )
  };
  assert_eq!(request(200).as_deref(), Some("2"));
  assert_eq!(request(503).as_deref(), Some("1"));
  assert_eq!(
    value(&text, "botge_seventv_reconnects_total").as_deref(),
    Some("3")
  );
}

#[test]
fn records_outcomes_and_times_only_successful_renders() {
  let metrics = Metrics::default();
  metrics.composition(Outcome::Image, Duration::from_millis(80));
  metrics.composition(Outcome::Image, Duration::from_millis(1_500));
  metrics.composition(Outcome::Image, Duration::from_secs(60));
  metrics.composition(Outcome::Busy, Duration::from_secs(30));
  metrics.composition(Outcome::Rejected, Duration::ZERO);
  metrics.composition(Outcome::Error, Duration::from_secs(2));
  let text = metrics.render(0);
  for (outcome, count) in [
    ("image", "3"),
    ("busy", "1"),
    ("rejected", "1"),
    ("error", "1"),
  ] {
    let series = format!("botge_compositions_total{{outcome=\"{outcome}\"}}");
    assert_eq!(value(&text, &series).as_deref(), Some(count), "{outcome}");
  }
  let bucket = |bound: &str| {
    value(
      &text,
      &format!("botge_render_seconds_bucket{{le=\"{bound}\"}}"),
    )
  };
  assert_eq!(bucket("0.1").as_deref(), Some("1"));
  assert_eq!(bucket("1").as_deref(), Some("1"));
  assert_eq!(bucket("2.5").as_deref(), Some("2"));
  assert_eq!(bucket("40").as_deref(), Some("2"));
  assert_eq!(bucket("+Inf").as_deref(), Some("3"));
  assert_eq!(
    value(&text, "botge_render_seconds_sum").as_deref(),
    Some("61.580")
  );
  assert_eq!(
    value(&text, "botge_render_seconds_count").as_deref(),
    Some("3")
  );
  // Every family is introduced exactly once, and no line is left empty.
  assert_eq!(text.matches("# TYPE ").count(), 11);
  assert!(text.lines().all(|line| !line.is_empty()));
}

#[test]
fn counts_every_chemistry_outcome_under_its_own_label() {
  let metrics = Metrics::default();
  metrics.command("react-emote");
  let outcomes = [
    (ChemistryOutcome::Reacted, "reacted"),
    (ChemistryOutcome::NoReaction, "no_reaction"),
    (ChemistryOutcome::TooFew, "too_few"),
    (ChemistryOutcome::Busy, "busy"),
    (ChemistryOutcome::Unavailable, "unavailable"),
    (ChemistryOutcome::Refused, "refused"),
    (ChemistryOutcome::Invalid, "invalid"),
  ];
  for (outcome, _) in outcomes {
    metrics.chemistry(outcome);
  }
  let text = metrics.render(0);
  assert_eq!(
    value(&text, "botge_commands_total{command=\"react-emote\"}").as_deref(),
    Some("1")
  );
  for (_, label) in outcomes {
    let series = format!("botge_chemistry_reactions_total{{outcome=\"{label}\"}}");
    assert_eq!(value(&text, &series).as_deref(), Some("1"), "{label}");
  }
}

#[test]
fn counts_every_analysis_outcome_under_its_own_label() {
  let metrics = Metrics::default();
  metrics.command("path-emote");
  let outcomes = [
    (AnalysisOutcome::Sampled, "sampled"),
    (AnalysisOutcome::TooFew, "too_few"),
    (AnalysisOutcome::Busy, "busy"),
    (AnalysisOutcome::Unavailable, "unavailable"),
    (AnalysisOutcome::Refused, "refused"),
    (AnalysisOutcome::Invalid, "invalid"),
  ];
  for (outcome, _) in outcomes {
    metrics.analysis(outcome);
  }
  let text = metrics.render(0);
  assert_eq!(
    value(&text, "botge_commands_total{command=\"path-emote\"}").as_deref(),
    Some("1")
  );
  for (_, label) in outcomes {
    let series = format!("botge_analysis_requests_total{{outcome=\"{label}\"}}");
    assert_eq!(value(&text, &series).as_deref(), Some("1"), "{label}");
  }
}

#[test]
fn counts_every_robotics_outcome_under_its_own_label() {
  let metrics = Metrics::default();
  metrics.command("robot-emote");
  let outcomes = [
    (RoboticsOutcome::Built, "built"),
    (RoboticsOutcome::Busy, "busy"),
    (RoboticsOutcome::Unavailable, "unavailable"),
    (RoboticsOutcome::Refused, "refused"),
    (RoboticsOutcome::Invalid, "invalid"),
  ];
  for (outcome, _) in outcomes {
    metrics.robotics(outcome);
  }
  let text = metrics.render(0);
  assert_eq!(
    value(&text, "botge_commands_total{command=\"robot-emote\"}").as_deref(),
    Some("1")
  );
  for (_, label) in outcomes {
    let series = format!("botge_robotics_rollouts_total{{outcome=\"{label}\"}}");
    assert_eq!(value(&text, &series).as_deref(), Some("1"), "{label}");
  }
}

#[test]
fn counts_every_orbital_outcome_under_its_own_label() {
  let metrics = Metrics::default();
  metrics.command("orbit-emote");
  let outcomes = [
    (OrbitalOutcome::Built, "built"),
    (OrbitalOutcome::Busy, "busy"),
    (OrbitalOutcome::Unavailable, "unavailable"),
    (OrbitalOutcome::Refused, "refused"),
    (OrbitalOutcome::Invalid, "invalid"),
  ];
  for (outcome, _) in outcomes {
    metrics.orbital(outcome);
  }
  let text = metrics.render(0);
  assert_eq!(
    value(&text, "botge_commands_total{command=\"orbit-emote\"}").as_deref(),
    Some("1")
  );
  for (_, label) in outcomes {
    let series = format!("botge_orbital_rollouts_total{{outcome=\"{label}\"}}");
    assert_eq!(value(&text, &series).as_deref(), Some("1"), "{label}");
  }
}

#[test]
fn counts_gauge_mosaics_apart_from_worldlines() {
  let metrics = Metrics::default();
  metrics.gauge(AnalysisOutcome::Sampled);
  metrics.gauge(AnalysisOutcome::Invalid);
  metrics.gauge(AnalysisOutcome::Invalid);
  let text = metrics.render(0);
  assert_eq!(
    value(&text, "botge_gauge_mosaics_total{outcome=\"sampled\"}").as_deref(),
    Some("1")
  );
  assert_eq!(
    value(&text, "botge_gauge_mosaics_total{outcome=\"invalid\"}").as_deref(),
    Some("2")
  );
  assert_eq!(
    value(&text, "botge_analysis_requests_total{outcome=\"sampled\"}"),
    None
  );
}

#[test]
fn counts_every_quantum_outcome_under_its_own_label() {
  let metrics = Metrics::default();
  metrics.command("quantum-emote");
  let outcomes = [
    (QuantumOutcome::Sampled, "sampled"),
    (QuantumOutcome::TooFew, "too_few"),
    (QuantumOutcome::Busy, "busy"),
    (QuantumOutcome::Unavailable, "unavailable"),
    (QuantumOutcome::Refused, "refused"),
    (QuantumOutcome::Exhausted, "exhausted"),
    (QuantumOutcome::Invalid, "invalid"),
  ];
  for (outcome, _) in outcomes {
    metrics.quantum(outcome);
  }
  metrics.quantum(QuantumOutcome::Sampled);
  let text = metrics.render(0);
  assert_eq!(
    value(&text, "botge_commands_total{command=\"quantum-emote\"}").as_deref(),
    Some("1")
  );
  for (_, label) in outcomes {
    let series = format!("botge_quantum_samples_total{{outcome=\"{label}\"}}");
    let expected = if label == "sampled" { "2" } else { "1" };
    assert_eq!(value(&text, &series).as_deref(), Some(expected), "{label}");
  }
}

#[test]
fn keeps_counting_after_a_panic_poisons_the_lock() {
  let metrics = Metrics::default();
  let poisoned = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
    metrics.update(|_| std::panic::resume_unwind(Box::new("injected")));
  }));
  assert!(poisoned.is_err());
  metrics.command("emote-shortcuts");
  let text = metrics.render(0);
  assert_eq!(
    value(&text, "botge_commands_total{command=\"emote-shortcuts\"}").as_deref(),
    Some("1")
  );
}
