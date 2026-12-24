//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use super::{DeployService, ImageDigest, ImageRef, InstanceName, LogService, Stack};
use crate::compose::tests::assert_err_contains;
use anyhow::Result;

#[test]
fn instance_name_validates_bounds_and_characters() -> Result<()> {
  let valid = InstanceName::parse("_botge_prod-1")?;
  assert_eq!(valid.as_str(), "_botge_prod-1");
  assert_eq!(valid.to_string(), "_botge_prod-1");
  assert_eq!(valid.as_ref(), "_botge_prod-1");

  let max_len = "a".repeat(24);
  assert_eq!(InstanceName::parse(&max_len)?.as_str(), max_len);

  for invalid in ["", "1bot", "-bot", "Bot", "bot.ge", &"a".repeat(25)] {
    assert_err_contains(InstanceName::parse(invalid), "Instance name ");
  }

  let json = serde_json::to_string(&valid)?;
  let parsed: InstanceName = serde_json::from_str(&json)?;
  assert_eq!(parsed, valid);
  assert_err_contains(
    serde_json::from_str::<InstanceName>("\"BadName\"").map_err(anyhow::Error::from),
    "Instance name ",
  );
  Ok(())
}

#[test]
fn deploy_service_log_service_and_stack_metadata_match_compose() {
  assert_eq!(DeployService::Botge.as_str(), "botge");
  assert_eq!(DeployService::Botge.compose_service(), "botge");
  assert_eq!(DeployService::Botge.repository(), "mrewy/botge");
  assert_eq!(DeployService::Botge.env_var(), "BOTGE_IMAGE");
  assert_eq!(DeployService::Quantum.repository(), "mrewy/botge-quantum");
  assert_eq!(DeployService::Quantum.env_var(), "BOTGE_QUANTUM_IMAGE");
  assert_eq!(
    DeployService::Chemistry.repository(),
    "mrewy/botge-chemistry"
  );
  assert_eq!(DeployService::Chemistry.env_var(), "BOTGE_CHEMISTRY_IMAGE");
  assert_eq!(DeployService::Analysis.repository(), "mrewy/botge-analysis");
  assert_eq!(DeployService::Analysis.env_var(), "BOTGE_ANALYSIS_IMAGE");
  assert_eq!(DeployService::Robotics.repository(), "mrewy/botge-robotics");
  assert_eq!(DeployService::Robotics.env_var(), "BOTGE_ROBOTICS_IMAGE");
  assert_eq!(DeployService::Orbital.as_str(), "orbital");
  assert_eq!(DeployService::Orbital.repository(), "mrewy/botge-orbital");
  assert_eq!(DeployService::Orbital.env_var(), "BOTGE_ORBITAL_IMAGE");
  assert_eq!(DeployService::Botge.to_string(), "botge");

  assert_eq!(
    DeployService::from_repository("mrewy/botge"),
    Some(DeployService::Botge)
  );
  assert_eq!(
    DeployService::from_repository("mrewy/botge-quantum"),
    Some(DeployService::Quantum)
  );
  assert_eq!(
    DeployService::from_repository("mrewy/botge-chemistry"),
    Some(DeployService::Chemistry)
  );
  assert_eq!(
    DeployService::from_repository("mrewy/botge-analysis"),
    Some(DeployService::Analysis)
  );
  assert_eq!(
    DeployService::from_repository("mrewy/botge-robotics"),
    Some(DeployService::Robotics)
  );
  assert_eq!(
    DeployService::from_repository("mrewy/botge-orbital"),
    Some(DeployService::Orbital)
  );
  assert_eq!(DeployService::from_repository("nginx"), None);

  assert_eq!(LogService::Nginx.as_str(), "nginx");
  assert_eq!(LogService::Quantum.to_string(), "quantum");
  assert_eq!(LogService::Chemistry.as_str(), "chemistry");
  assert_eq!(LogService::Analysis.as_str(), "analysis");
  assert_eq!(LogService::Robotics.as_str(), "robotics");
  assert_eq!(LogService::Orbital.as_str(), "orbital");
  assert_eq!(LogService::Botge.as_str(), "botge");

  assert_eq!(Stack::Activity.as_str(), "activity");
  assert_eq!(Stack::Chemistry.as_str(), "chemistry");
  assert_eq!(Stack::Analysis.as_str(), "analysis");
  assert_eq!(Stack::Activity.compose_file(), "compose.activity.yaml");
  assert_eq!(Stack::Quantum.compose_file(), "compose.quantum.yaml");
  assert_eq!(Stack::Chemistry.compose_file(), "compose.chemistry.yaml");
  assert_eq!(Stack::Analysis.compose_file(), "compose.analysis.yaml");
  assert_eq!(Stack::Robotics.as_str(), "robotics");
  assert_eq!(Stack::Robotics.compose_file(), "compose.robotics.yaml");
  assert_eq!(Stack::Orbital.as_str(), "orbital");
  assert_eq!(Stack::Orbital.compose_file(), "compose.orbital.yaml");
  assert_eq!(Stack::Quantum.to_string(), "quantum");
}

#[test]
fn image_digest_and_ref_validate_format() -> Result<()> {
  let hex = "a".repeat(64);
  let raw_digest = format!("sha256:{hex}");
  let digest = ImageDigest::parse(&raw_digest)?;
  assert_eq!(digest.as_str(), raw_digest);
  assert_eq!(digest.to_string(), raw_digest);
  assert_eq!(digest.as_ref(), raw_digest);

  for bad in [
    "sha256:abc",
    "md5:1234",
    &format!("sha256:{}", "A".repeat(64)),
  ] {
    assert_err_contains(ImageDigest::parse(bad), "sha256:");
  }

  let image_ref = ImageRef::from_service_digest(DeployService::Quantum, &digest);
  assert_eq!(
    image_ref.as_str(),
    format!("mrewy/botge-quantum@{raw_digest}")
  );
  assert_eq!(image_ref.to_string(), image_ref.as_str());
  assert_eq!(image_ref.as_ref(), image_ref.as_str());
  assert_eq!(ImageRef::parse(image_ref.as_str())?, image_ref);

  assert_err_contains(
    ImageRef::parse("mrewy/botge"),
    "Image reference must contain '@'",
  );
  assert_err_contains(
    ImageRef::parse(&format!("evil/repo@{raw_digest}")),
    "repository",
  );
  assert_err_contains(ImageRef::parse("mrewy/botge@sha256:bad"), "sha256:");

  let serialized = serde_json::to_string(&image_ref)?;
  let deserialized: ImageRef = serde_json::from_str(&serialized)?;
  assert_eq!(deserialized, image_ref);
  assert_err_contains(
    serde_json::from_str::<ImageDigest>("\"bad\"").map_err(anyhow::Error::from),
    "sha256:",
  );
  assert_err_contains(
    serde_json::from_str::<ImageRef>("\"bad\"").map_err(anyhow::Error::from),
    "Image reference must contain '@'",
  );
  assert_err_contains(
    super::write_atomic(std::path::Path::new("/"), b"x", 0o600),
    "parent directory",
  );
  Ok(())
}
