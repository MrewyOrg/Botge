//! Unit tests.

#![expect(
  clippy::missing_errors_doc,
  clippy::missing_panics_doc,
  reason = "Unit tests propagate Result and use assertions"
)]

use anyhow::Result;

use super::{
  COMPOSE_BASE, CONFIG_EXAMPLE, ENV_EXAMPLE, NGINX_CONF, render_service_unit, render_socket_unit,
  stack_template,
};
use crate::{InstanceName, Stack, config::InstanceConfig};

#[test]
fn embedded_templates_are_non_empty() {
  assert!(COMPOSE_BASE.contains("services:"));
  assert!(stack_template(Stack::Activity).contains("ACTIVITY_BIND_HOST"));
  assert!(stack_template(Stack::Quantum).contains("quantum:"));
  assert!(stack_template(Stack::Chemistry).contains("chemistry:"));
  assert!(stack_template(Stack::Analysis).contains("analysis:"));
  assert!(stack_template(Stack::Robotics).contains("robotics:"));
  assert!(stack_template(Stack::Orbital).contains("orbital:"));
  assert!(NGINX_CONF.contains("server"));
  assert_ne!(ENV_EXAMPLE.len(), 0);
  assert_ne!(CONFIG_EXAMPLE.len(), 0);
}

#[test]
fn systemd_units_render_instance_paths_and_hardening() -> Result<()> {
  let config = InstanceConfig::for_new(InstanceName::parse("botge_main")?, 2005, vec![]);
  let socket = render_socket_unit(&config);
  assert!(socket.contains("ListenStream=/run/botge-control/botge_main.sock"));
  assert!(socket.contains("Accept=yes"));
  assert!(socket.contains("SocketUser=botge_main"));
  assert!(socket.contains("SocketGroup=botge_main_trigger"));
  assert!(socket.contains("SocketMode=0660"));

  let service = render_service_unit(&config);
  assert!(service.contains("ExecStart=/usr/local/bin/botge-control serve --instance botge_main"));
  assert!(service.contains("NoNewPrivileges=yes"));
  assert!(service.contains("ProtectSystem=strict"));
  assert!(service.contains("ProtectHome=tmpfs"));
  assert!(service.contains("BindPaths=/run/user/2005"));
  assert!(service.contains("ReadWritePaths=/var/lib/botge-control/botge_main /run/user/2005"));
  Ok(())
}
