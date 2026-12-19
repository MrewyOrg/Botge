//! Compile-time embedded Compose, nginx, example config, and systemd unit templates.

use crate::{Stack, config::InstanceConfig};

/// Canonical base Compose stack (`compose.yaml`).
pub const COMPOSE_BASE: &str = include_str!("../../../compose.yaml");

/// Activity API loopback overlay (`compose.activity.yaml`).
pub const COMPOSE_ACTIVITY: &str = include_str!("../../../compose.activity.yaml");

/// Quantum sidecar overlay (`compose.quantum.yaml`).
pub const COMPOSE_QUANTUM: &str = include_str!("../../../compose.quantum.yaml");

/// Chemistry sidecar overlay (`compose.chemistry.yaml`).
pub const COMPOSE_CHEMISTRY: &str = include_str!("../../../compose.chemistry.yaml");

/// Analysis sidecar overlay (`compose.analysis.yaml`).
pub const COMPOSE_ANALYSIS: &str = include_str!("../../../compose.analysis.yaml");

/// Robotics sidecar overlay (`compose.robotics.yaml`).
pub const COMPOSE_ROBOTICS: &str = include_str!("../../../compose.robotics.yaml");
/// Orbital sidecar overlay (`compose.orbital.yaml`).
pub const COMPOSE_ORBITAL: &str = include_str!("../../../compose.orbital.yaml");

/// Internal nginx media cache configuration (`nginx/botge-nginx.conf`).
pub const NGINX_CONF: &str = include_str!("../../../nginx/botge-nginx.conf");

/// Example environment file (`.env.example`).
pub const ENV_EXAMPLE: &str = include_str!("../../../.env.example");

/// Example Botge configuration (`botge.example.config.jsonc`).
pub const CONFIG_EXAMPLE: &str = include_str!("../../../botge.example.config.jsonc");

/// Returns the embedded Compose overlay YAML for `stack`.
#[must_use]
pub const fn stack_template(stack: Stack) -> &'static str {
  match stack {
    Stack::Activity => COMPOSE_ACTIVITY,
    Stack::Quantum => COMPOSE_QUANTUM,
    Stack::Chemistry => COMPOSE_CHEMISTRY,
    Stack::Analysis => COMPOSE_ANALYSIS,
    Stack::Robotics => COMPOSE_ROBOTICS,
    Stack::Orbital => COMPOSE_ORBITAL,
  }
}

/// Renders the systemd `.socket` unit for `config`.
#[must_use]
pub fn render_socket_unit(config: &InstanceConfig) -> String {
  let socket = config.socket_path.display();
  let user = &config.user;
  let group = &config.group;
  let name = &config.name;
  format!(
    "[Unit]\n\
     Description=Restricted Botge control socket ({name})\n\
     \n\
     [Socket]\n\
     ListenStream={socket}\n\
     Accept=yes\n\
     SocketUser={user}\n\
     SocketGroup={group}\n\
     SocketMode=0660\n\
     RemoveOnStop=yes\n\
     \n\
     [Install]\n\
     WantedBy=sockets.target\n"
  )
}

/// Renders the hardened systemd `@.service` unit for `config`.
#[must_use]
pub fn render_service_unit(config: &InstanceConfig) -> String {
  let name = &config.name;
  let user = &config.user;
  let app_dir = config.app_dir.display();
  let home_dir = config.home_dir.display();
  let runtime_dir = config.runtime_dir.display();
  format!(
    "[Unit]\n\
     Description=Botge control handler ({name} %i)\n\
     \n\
     [Service]\n\
     Type=exec\n\
     User={user}\n\
     Group={user}\n\
     WorkingDirectory={app_dir}\n\
     ExecStart=/usr/local/bin/botge-control serve --instance {name}\n\
     StandardInput=socket\n\
     StandardOutput=inherit\n\
     StandardError=journal\n\
     NoNewPrivileges=yes\n\
     PrivateTmp=yes\n\
     ProtectSystem=strict\n\
     ProtectHome=tmpfs\n\
     BindPaths={runtime_dir}\n\
     ReadWritePaths={home_dir} {runtime_dir}\n\
     RuntimeMaxSec=15min\n"
  )
}

#[cfg(test)]
#[path = "templates_tests.rs"]
mod tests;
