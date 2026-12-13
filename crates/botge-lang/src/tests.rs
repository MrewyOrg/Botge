//! Unit and Lean-binary integration tests for `botge-lang`.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests assert expectations and propagate setup errors directly"
)]

use std::{
  path::{Path, PathBuf},
  time::Duration,
};

use anyhow::Result;
use tempfile::TempDir;

use crate::{
  CanonicalTransform, ColorTransform, Compiler, Dihedral, ENV_BOTGE_LANG_BIN, LangError,
  MAX_SOURCE_BYTES, Rgb, TemporalTransform,
};

fn find_lean_binary() -> Result<Option<PathBuf>> {
  if let Ok(path) = std::env::var(ENV_BOTGE_LANG_BIN)
    && !path.is_empty()
  {
    let bin = PathBuf::from(path);
    anyhow::ensure!(
      bin.is_file(),
      "{ENV_BOTGE_LANG_BIN} points to missing binary: {}",
      bin.display()
    );
    return Ok(Some(bin));
  }
  let candidate = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
    .join("..")
    .join("..")
    .join("lang")
    .join("proofs")
    .join("lean")
    .join(".lake")
    .join("build")
    .join("bin")
    .join("botge_lang");
  Ok(candidate.is_file().then_some(candidate))
}

fn write_executable_script(dir: &Path, name: &str, body: &str) -> Result<PathBuf> {
  let path = dir.join(name);
  std::fs::write(&path, body)?;
  #[cfg(unix)]
  {
    use std::os::unix::fs::PermissionsExt as _;
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755))?
  };
  Ok(path)
}

#[test]
fn effective_duration_matches_lean_rules() {
  let playing = TemporalTransform::Playing {
    speed_num: 2,
    speed_den: 1,
    reversed: false,
    loops: 3,
  };
  assert_eq!(playing.single_cycle_duration_ms(Some(1000)), Some(500));
  assert_eq!(playing.single_cycle_duration_ms(Some(1001)), Some(501));
  assert_eq!(playing.single_cycle_duration_ms(None), None);
  assert_eq!(playing.effective_duration_ms(Some(1000)), Some(1500));
  assert_eq!(playing.effective_duration_ms(Some(1001)), Some(1503));
  assert_eq!(playing.effective_duration_ms(None), None);
  assert!(!playing.is_identity());

  let frozen = TemporalTransform::Frozen { num: 1, den: 2 };
  assert_eq!(frozen.single_cycle_duration_ms(Some(1000)), None);
  assert_eq!(frozen.effective_duration_ms(Some(1000)), None);
  assert!(!frozen.is_identity());

  let zero_speed = TemporalTransform::Playing {
    speed_num: 0,
    speed_den: 1,
    reversed: false,
    loops: 1,
  };
  assert_eq!(zero_speed.single_cycle_duration_ms(Some(1000)), None);
  assert_eq!(zero_speed.effective_duration_ms(Some(1000)), None);
  assert!(!zero_speed.is_identity());
}

#[test]
fn identity_predicates_detect_non_identity_transforms() {
  assert!(TemporalTransform::default().is_identity());
  assert!(
    !TemporalTransform::Playing {
      speed_num: 1,
      speed_den: 1,
      reversed: true,
      loops: 1,
    }
    .is_identity()
  );
  assert!(
    !TemporalTransform::Playing {
      speed_num: 1,
      speed_den: 1,
      reversed: false,
      loops: 2,
    }
    .is_identity()
  );
  assert!(
    TemporalTransform::Playing {
      speed_num: 2,
      speed_den: 2,
      reversed: false,
      loops: 1,
    }
    .is_identity()
  );

  assert!(Dihedral::default().is_identity());
  assert!(
    !Dihedral {
      rot: 1,
      flip: false
    }
    .is_identity()
  );
  assert!(!Dihedral { rot: 0, flip: true }.is_identity());
}

#[test]
fn color_and_canonical_identity_checks() {
  let frozen = TemporalTransform::Frozen { num: 1, den: 2 };
  let default_color = ColorTransform::default();
  assert_eq!(default_color.opacity_bps, 10_000);
  assert!(default_color.is_identity());
  assert!(
    !ColorTransform {
      invert: true,
      ..default_color
    }
    .is_identity()
  );
  assert!(
    !ColorTransform {
      grayscale: true,
      ..default_color
    }
    .is_identity()
  );
  assert!(
    !ColorTransform {
      hue_deg: 90,
      ..default_color
    }
    .is_identity()
  );
  assert!(
    !ColorTransform {
      tint: Some(Rgb { r: 1, g: 2, b: 3 }),
      ..default_color
    }
    .is_identity()
  );
  assert!(
    !ColorTransform {
      opacity_bps: 5_000,
      ..default_color
    }
    .is_identity()
  );

  let default_canonical = CanonicalTransform::default();
  assert_eq!(default_canonical.temporal, TemporalTransform::default());
  assert!(default_canonical.is_identity());
  assert!(
    !CanonicalTransform {
      dihedral: Dihedral {
        rot: 2,
        flip: false
      },
      ..default_canonical
    }
    .is_identity()
  );
  assert!(
    !CanonicalTransform {
      temporal: frozen,
      ..default_canonical
    }
    .is_identity()
  );
  assert!(
    !CanonicalTransform {
      color: ColorTransform {
        invert: true,
        ..default_color
      },
      ..default_canonical
    }
    .is_identity()
  );
}

#[tokio::test]
async fn compiler_decodes_mock_success_and_error_responses() -> Result<()> {
  let dir = TempDir::new()?;

  let ok_script = write_executable_script(
    dir.path(),
    "ok.sh",
    r#"#!/bin/sh
cat >/dev/null
printf '%s\n' '{"ok":true,"plan":{"items":[{"token":"KEKW","overlay":false,"transform":{"dihedral":{"rot":1,"flip":false},"temporal":{"kind":"playing","speed_num":2,"speed_den":1,"reversed":false,"loops":1},"color":{"invert":false,"grayscale":false,"hue_deg":0,"tint":null,"opacity_bps":10000}}}],"columns":[[{"token":"KEKW","overlay":false,"transform":{"dihedral":{"rot":1,"flip":false},"temporal":{"kind":"playing","speed_num":2,"speed_den":1,"reversed":false,"loops":1},"color":{"invert":false,"grayscale":false,"hue_deg":0,"tint":null,"opacity_bps":10000}}}]]}}'
"#,
  )?;
  let compiler = Compiler::new(&ok_script);
  assert_eq!(compiler.binary_path(), ok_script.as_path());
  let plan = compiler.compile("rotate(KEKW, 90)", &[]).await?;
  assert_eq!(plan.items.len(), 1);
  let item = plan
    .items
    .first()
    .ok_or_else(|| anyhow::anyhow!("missing item"))?;
  assert_eq!(item.token, "KEKW");
  assert_eq!(
    item.transform.dihedral,
    Dihedral {
      rot: 1,
      flip: false
    }
  );

  let err_script = write_executable_script(
    dir.path(),
    "err.sh",
    r#"#!/bin/sh
cat >/dev/null
printf '%s\n' '{"ok":false,"error":{"code":"invalid_speed","message":"bad speed"}}'
"#,
  )?;
  let Err(LangError::Compile(diag)) = Compiler::new(&err_script).compile("KEKW", &[]).await else {
    anyhow::bail!("expected compile diagnostic");
  };
  assert_eq!(diag.code, "invalid_speed");

  let bad_ok_tag = write_executable_script(
    dir.path(),
    "bad-tag.sh",
    r#"#!/bin/sh
cat >/dev/null
printf '%s\n' '{"ok":true}'
"#,
  )?;
  assert!(matches!(
    Compiler::new(&bad_ok_tag).compile("KEKW", &[]).await,
    Err(LangError::InvalidOutput(_))
  ));

  let bad_err_tag = write_executable_script(
    dir.path(),
    "bad-err-tag.sh",
    r#"#!/bin/sh
cat >/dev/null
printf '%s\n' '{"ok":false}'
"#,
  )?;
  assert!(matches!(
    Compiler::new(&bad_err_tag).compile("KEKW", &[]).await,
    Err(LangError::InvalidOutput(_))
  ));

  Ok(())
}

#[tokio::test]
async fn compiler_enforces_size_missing_timeout_and_bad_output_bounds() -> Result<()> {
  let dir = TempDir::new()?;
  let compiler = Compiler::new(dir.path().join("unused"));

  let oversized = "a".repeat(MAX_SOURCE_BYTES + 1);
  assert!(matches!(
    compiler.compile(&oversized, &[]).await,
    Err(LangError::SourceTooLarge)
  ));

  let missing = Compiler::new("/nonexistent/path/to/botge_lang");
  let Err(err) = missing.compile("KEKW", &[]).await else {
    anyhow::bail!("expected missing binary error");
  };
  assert!(matches!(err, LangError::BinaryNotFound(_)));
  assert!(err.to_string().contains("not found"));

  let bad_json =
    write_executable_script(dir.path(), "bad-json.sh", "#!/bin/sh\necho 'not-json'\n")?;
  assert!(matches!(
    Compiler::new(&bad_json).compile("KEKW", &[]).await,
    Err(LangError::InvalidOutput(_))
  ));

  let fail_script = write_executable_script(
    dir.path(),
    "fail.sh",
    "#!/bin/sh\necho 'boom' >&2\nexit 2\n",
  )?;
  assert!(matches!(
    Compiler::new(&fail_script).compile("KEKW", &[]).await,
    Err(LangError::ProcessFailed(_))
  ));

  // Verify large stderr (>64 KiB) drains concurrently without deadlocking stdout.
  let loud_err_script = write_executable_script(
    dir.path(),
    "loud-err.sh",
    "#!/bin/sh\ncat >/dev/null\nhead -c 100000 /dev/zero | tr '\\0' 'e' >&2\nprintf '%s\\n' '{\"ok\":false,\"error\":{\"code\":\"loud\",\"message\":\"ok\"}}'\n",
  )?;
  let Err(LangError::Compile(diag)) = Compiler::new(&loud_err_script).compile("KEKW", &[]).await
  else {
    anyhow::bail!("expected loud-err compile diagnostic");
  };
  assert_eq!(diag.code, "loud");

  let slow_script = write_executable_script(dir.path(), "slow.sh", "#!/bin/sh\nsleep 2\n")?;
  assert!(matches!(
    Compiler::new(&slow_script)
      .with_timeout(Duration::from_millis(50))
      .compile("KEKW", &[])
      .await,
    Err(LangError::Timeout)
  ));

  let big_script = write_executable_script(
    dir.path(),
    "big.sh",
    "#!/bin/sh\nhead -c 300000 /dev/zero | tr '\\0' 'a'\n",
  )?;
  assert!(matches!(
    Compiler::new(&big_script).compile("KEKW", &[]).await,
    Err(LangError::OutputTooLarge)
  ));

  let non_exec = dir.path().join("non-exec.sh");
  std::fs::write(&non_exec, "#!/bin/sh\necho ok\n")?;
  assert!(matches!(
    Compiler::new(&non_exec).compile("KEKW", &[]).await,
    Err(LangError::ProcessFailed(_))
  ));

  Ok(())
}

#[tokio::test]
async fn real_lean_binary_end_to_end_when_available() -> Result<()> {
  let Some(bin) = find_lean_binary()? else {
    return Ok(());
  };
  let compiler = Compiler::new(&bin);
  let overlays = vec!["catJam".to_owned()];

  let plan = compiler
    .compile("rotate(KEKW, 90) speed(catJam, 2x) flipH(Pog)", &overlays)
    .await?;
  assert_eq!(plan.items.len(), 3);
  assert_eq!(plan.columns.len(), 2);

  let col0 = plan
    .columns
    .first()
    .ok_or_else(|| anyhow::anyhow!("missing col0"))?;
  assert_eq!(col0.len(), 2);
  let item0 = col0
    .first()
    .ok_or_else(|| anyhow::anyhow!("missing item0"))?;
  assert_eq!(
    item0.transform.dihedral,
    Dihedral {
      rot: 1,
      flip: false
    }
  );
  let item1 = col0
    .get(1)
    .ok_or_else(|| anyhow::anyhow!("missing item1"))?;
  assert!(item1.overlay);
  assert_eq!(
    item1.transform.temporal,
    TemporalTransform::Playing {
      speed_num: 2,
      speed_den: 1,
      reversed: false,
      loops: 1,
    }
  );

  // Emoticon tokens with parentheses and reversed freeze positions.
  let emoticons = compiler
    .compile(":) (>_<) flipH(\":)\") freeze(reverse(KEKW), 0.25)", &[])
    .await?;
  assert_eq!(emoticons.items.len(), 4);
  let frozen = emoticons
    .items
    .get(3)
    .ok_or_else(|| anyhow::anyhow!("missing frozen item"))?;
  assert_eq!(
    frozen.transform.temporal,
    TemporalTransform::Frozen { num: 3, den: 4 }
  );

  let fused = compiler
    .compile(
      "invert(invert(rotate(rotate(KEKW, 90), 270))) tint(opacity(Pog, 0.7), #ff4488)",
      &[],
    )
    .await?;
  let f0 = fused
    .items
    .first()
    .ok_or_else(|| anyhow::anyhow!("missing f0"))?;
  assert!(f0.transform.dihedral.is_identity());
  assert!(!f0.transform.color.invert);
  let f1 = fused
    .items
    .get(1)
    .ok_or_else(|| anyhow::anyhow!("missing f1"))?;
  assert_eq!(f1.transform.color.opacity_bps, 7000);
  assert_eq!(
    f1.transform.color.tint,
    Some(Rgb {
      r: 0xff,
      g: 0x44,
      b: 0x88,
    })
  );

  for (source, expected_code) in [
    ("", "empty_program"),
    ("speed(KEKW, 16)", "invalid_speed"),
    ("speed(KEKW, 10000000001/10000000000)", "invalid_speed"),
    ("unknown(KEKW)", "unknown_operator"),
    ("loop(KEKW, 9)", "invalid_loop"),
  ] {
    let Err(LangError::Compile(diag)) = compiler.compile(source, &[]).await else {
      anyhow::bail!("expected compile error for {source:?}");
    };
    assert_eq!(diag.code, expected_code);
  }
  let too_many = vec!["KEKW"; 33].join(" ");
  let Err(LangError::Compile(diag)) = compiler.compile(&too_many, &[]).await else {
    anyhow::bail!("expected too_many_inputs");
  };
  assert_eq!(diag.code, "too_many_inputs");

  Ok(())
}

#[test]
fn error_display_and_from_env_messages_are_clear() {
  let diag = crate::Diagnostic {
    code: "empty_program".to_owned(),
    message: "Provide at least one emote.".to_owned(),
  };
  assert!(
    LangError::Compile(diag)
      .to_string()
      .contains("empty_program")
  );
  assert!(LangError::SourceTooLarge.to_string().contains("maximum"));
  assert!(LangError::Timeout.to_string().contains("timed out"));
  assert!(
    LangError::OutputTooLarge
      .to_string()
      .contains("byte budget")
  );
  assert!(
    LangError::ProcessFailed("exit 1".to_owned())
      .to_string()
      .contains("exit 1")
  );
  assert!(
    LangError::InvalidOutput("eof".to_owned())
      .to_string()
      .contains("eof")
  );
  assert!(matches!(
    Compiler::from_env_value(None),
    Err(LangError::BinaryNotFound(_))
  ));
  assert!(matches!(
    Compiler::from_env_value(Some("   ".to_owned())),
    Err(LangError::BinaryNotFound(_))
  ));
  let from_val = Compiler::from_env_value(Some("/usr/local/bin/botge_lang".to_owned()));
  assert!(matches!(
    &from_val,
    Ok(c) if c.binary_path() == Path::new("/usr/local/bin/botge_lang")
  ));
  if std::env::var_os(ENV_BOTGE_LANG_BIN).is_none() {
    assert!(matches!(
      Compiler::from_env(),
      Err(LangError::BinaryNotFound(_))
    ));
  }
  assert!(matches!(
    crate::compiler::zip_pipes::<(), (), ()>(None, None, None),
    Err(LangError::ProcessFailed(_))
  ));
}
