#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Assertion panics and anyhow failures describe test failures"
)]

use std::collections::HashSet;

use anyhow::Result;

use super::{CALM, SOFT, calm, calm_first_line, soft};

fn ends_with_any(text: &str, pool: &[&str]) -> bool {
  pool
    .iter()
    .any(|kaomoji| text.ends_with(&format!(" {kaomoji}")))
}

#[test]
fn calm_and_soft_append_valid_kaomoji() {
  for _ in 0..24 {
    let reply = calm("ok...");
    assert!(reply.starts_with("ok... "), "{reply}");
    assert!(ends_with_any(&reply, &CALM), "{reply}");

    let err = soft("sorry...");
    assert!(err.starts_with("sorry... "), "{err}");
    assert!(ends_with_any(&err, &SOFT), "{err}");
  }
}

#[test]
fn calm_first_line_handles_single_and_multiline_text() -> Result<()> {
  let single = calm_first_line("one line...");
  assert!(single.starts_with("one line... "), "{single}");
  assert!(ends_with_any(&single, &CALM), "{single}");

  let multi = calm_first_line("headline...\nmetric line");
  let (head, rest) = multi
    .split_once('\n')
    .ok_or_else(|| anyhow::anyhow!("multiline output should preserve newline"))?;
  assert!(head.starts_with("headline... "), "{head}");
  assert!(ends_with_any(head, &CALM), "{head}");
  assert_eq!(rest, "metric line");
  Ok(())
}

#[test]
fn kaomoji_pools_are_markdown_safe_and_randomized() {
  for kaomoji in CALM.into_iter().chain(SOFT) {
    assert!(!kaomoji.contains('`'), "{kaomoji}");
    assert!(!kaomoji.contains('*'), "{kaomoji}");
    assert!(!kaomoji.contains('~'), "{kaomoji}");
    assert!(!kaomoji.contains("__"), "{kaomoji}");
  }

  let mut seen = HashSet::new();
  for _ in 0..64 {
    let reply = calm("x");
    if let Some((_, face)) = reply.split_once(' ') {
      seen.insert(face.to_owned());
    }
  }
  assert!(
    seen.len() > 1,
    "expected randomized calm kaomoji variety, saw {seen:?}"
  );
}
