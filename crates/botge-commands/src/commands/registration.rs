//! Declares and registers Botge commands while preserving the Discord Activity entry point.

use anyhow::Result;
use serenity::{
  all::{
    Command, CommandOptionType, CommandType, InstallationContext, InteractionContext, Permissions,
  },
  builder::{CreateCommand, CreateCommandOption},
  http::Http,
};

use super::{NAMES, analysis, chemistry, clear, gauge, orbital, quantum, quotes, robotics, stacks};

/// Creates a Discord text option with the common input length limit.
fn input(name: &str, description: &str) -> CreateCommandOption {
  CreateCommandOption::new(CommandOptionType::String, name, description).max_length(1000)
}

/// Creates a Discord boolean option.
fn toggle(name: &str, description: &str) -> CreateCommandOption {
  CreateCommandOption::new(CommandOptionType::Boolean, name, description)
}

/// Creates a Discord bounded positive integer option (`1..=max`).
fn integer(name: &str, description: &str, max: u64) -> CreateCommandOption {
  bounded_integer(name, description, 1, max)
}

/// Creates a Discord bounded integer option (`min..=max`).
fn bounded_integer(name: &str, description: &str, min: u64, max: u64) -> CreateCommandOption {
  CreateCommandOption::new(CommandOptionType::Integer, name, description)
    .min_int_value(min)
    .max_int_value(max)
}

/// Builds the `/path-emote` slash command definition.
fn path_command(command: CreateCommand) -> CreateCommand {
  command
    .add_option(
      input("start", "Starting boundary emote")
        .required(true)
        .set_autocomplete(true),
    )
    .add_option(
      input("end", "Ending boundary emote")
        .required(true)
        .set_autocomplete(true),
    )
    .add_option(bounded_integer(
      "slices",
      "Interior Euclidean time slices (2–14, default 7)",
      2,
      14,
    ))
    .add_option(integer(
      "horizon",
      "Euclidean time horizon T (1–4, default 2)",
      4,
    ))
    .add_option(
      CreateCommandOption::new(
        CommandOptionType::String,
        "omega",
        "Harmonic oscillator frequency omega (0.5, 1, or 2; default 1)",
      )
      .set_autocomplete(true),
    )
    .add_option(toggle(
      "animate",
      "Render an animated WebP sequence instead of a strip (default true)",
    ))
    .add_option(toggle(
      "diagram",
      "Attach the dark-mode worldline & continuum convergence PNG (default false)",
    ))
    .add_option(integer("size", "Provider image scale (1–4, default 2)", 4))
}

/// Builds the `/robot-emote` slash command definition with `classical` and optional `quantum`.
fn robot_command(command: CreateCommand, has_quantum: bool) -> CreateCommand {
  let subcommand =
    |name, description| CreateCommandOption::new(CommandOptionType::SubCommand, name, description);
  let size = || integer("size", "Output and emote size scale (1–4, default 2)", 4);
  let animate = || {
    toggle(
      "animate",
      "Render an animated WebP instead of a still PNG strip (default true)",
    )
  };
  let diagram = || toggle("diagram", "Attach the telemetry PNG (default false)");
  let command = command.add_option(
    subcommand(
      robotics::CLASSICAL,
      "Place 1–4 catalog emotes with deterministic pick order and staging",
    )
    .add_sub_option(
      input("emotes", "Space-separated catalog emote names (1–4)")
        .required(true)
        .set_autocomplete(true),
    )
    .add_sub_option(animate())
    .add_sub_option(diagram())
    .add_sub_option(size()),
  );
  if !has_quantum {
    return command;
  }
  command.add_option(
    subcommand(
      robotics::QUANTUM,
      "Couple Q# entanglement, Fejér nudges, and GM-QAOA-1 pick planning with MuJoCo",
    )
    .add_sub_option(
      input(
        "emotes",
        "Optional catalog emote names (1–4); omit to draw entangled emotes from Q#",
      )
      .set_autocomplete(true),
    )
    .add_sub_option(
      CreateCommandOption::new(
        CommandOptionType::Integer,
        "pairs",
        "Pairs to draw when emotes is omitted (default 2: 4-party GHZ)",
      )
      .add_int_choice("1 (Spectral Bell pair)", 1)
      .add_int_choice("2 (4-party Spectral GHZ)", 2),
    )
    .add_sub_option(integer(
      "steps",
      "Coupling shift level L (1–6, default 3)",
      6,
    ))
    .add_sub_option(animate())
    .add_sub_option(diagram())
    .add_sub_option(size()),
  )
}

/// Builds the `/gauge-emote` slash command with its `mosaic` and `confine` subcommands.
fn gauge_command(command: CreateCommand) -> CreateCommand {
  let subcommand =
    |name, description| CreateCommandOption::new(CommandOptionType::SubCommand, name, description);
  let beta = |description| {
    CreateCommandOption::new(CommandOptionType::String, "beta", description).set_autocomplete(true)
  };
  let size = || integer("size", "Provider image scale (1–4, default 2)", 4);
  command
    .add_option(
      subcommand(
        gauge::MOSAIC,
        "Sample a 2D SU(3) Wilson plaquette mosaic from the emote catalog",
      )
      .add_sub_option(bounded_integer(
        "width",
        "Plaquettes per row L_r (2–6, default 4; at most 30 in all)",
        2,
        6,
      ))
      .add_sub_option(bounded_integer(
        "height",
        "Rows of plaquettes L_t (2–6, default 4; at most 30 in all)",
        2,
        6,
      ))
      .add_sub_option(beta(
        "Certified coupling beta (1/2, 1, 2, 3, 4, 6, 9, 12, or 18; default 6)",
      ))
      .add_sub_option(size()),
    )
    .add_option(
      subcommand(
        gauge::CONFINE,
        "Join two emotes by a certified strong-coupling flux tube",
      )
      .add_sub_option(
        input("start", "Emote at one end of the tube")
          .required(true)
          .set_autocomplete(true),
      )
      .add_sub_option(
        input("end", "Emote at the other end of the tube")
          .required(true)
          .set_autocomplete(true),
      )
      .add_sub_option(
        CreateCommandOption::new(
          CommandOptionType::Integer,
          "dimension",
          "Lattice dimension D (3 or 4, default 4)",
        )
        .add_int_choice("3", 3)
        .add_int_choice("4", 4),
      )
      .add_sub_option(beta(
        "Certified coupling beta for the chosen D (default 1/1000)",
      ))
      .add_sub_option(integer("length", "Tube length R (1–8, default 4)", 8))
      .add_sub_option(size()),
    )
}

/// Builds the `/react-emote` slash command definition with `classical` and optional `quantum`.
fn react_command(command: CreateCommand, has_quantum: bool) -> CreateCommand {
  let subcommand =
    |name, description| CreateCommandOption::new(CommandOptionType::SubCommand, name, description);
  let condition = || {
    CreateCommandOption::new(
      CommandOptionType::String,
      "condition",
      "Reaction condition (default auto)",
    )
    .set_autocomplete(true)
  };
  let size = || integer("size", "Provider image scale (1–4, default 2)", 4);
  let diagram = || {
    toggle(
      "diagram",
      "Attach a dark-mode 2D skeletal reaction diagram (default true)",
    )
  };
  let command = command.add_option(
    subcommand(
      chemistry::CLASSICAL,
      "React two specified catalog emotes under organic chemistry rules",
    )
    .add_sub_option(
      input("reactant_a", "First emote reactant")
        .required(true)
        .set_autocomplete(true),
    )
    .add_sub_option(
      input("reactant_b", "Second emote reactant")
        .required(true)
        .set_autocomplete(true),
    )
    .add_sub_option(condition())
    .add_sub_option(size())
    .add_sub_option(diagram()),
  );
  if !has_quantum {
    return command;
  }
  command.add_option(
    subcommand(
      chemistry::QUANTUM,
      "Search missing reactants with Grover-5 and overlay Hückel-4 π-electron densities",
    )
    .add_sub_option(
      input(
        "reactant_a",
        "Optional first emote reactant; omit to sample with Grover-5",
      )
      .set_autocomplete(true),
    )
    .add_sub_option(
      input(
        "reactant_b",
        "Optional second emote reactant; omit to search a partner with Grover-5",
      )
      .set_autocomplete(true),
    )
    .add_sub_option(condition())
    .add_sub_option(integer(
      "trotter_steps",
      "First-order Trotter steps for Hückel-4 (1–4, default 2)",
      4,
    ))
    .add_sub_option(size())
    .add_sub_option(diagram()),
  )
}

/// Builds the `/quantum-emote` slash command with its `pair` and `talbot` subcommands.
fn quantum_command(command: CreateCommand) -> CreateCommand {
  let subcommand =
    |name, description| CreateCommandOption::new(CommandOptionType::SubCommand, name, description);
  let size = || integer("size", "Provider image scale (1–4, default 2)", 4);
  command
    .add_option(
      subcommand(
        quantum::PAIR,
        "Draw a base emote and an overlay from one shot of a spectral Bell circuit",
      )
      .add_sub_option(integer(
        "steps",
        "Coupling steps of the circuit (1–6, default 3)",
        6,
      ))
      .add_sub_option(size()),
    )
    .add_option(
      subcommand(
        quantum::TALBOT,
        "Propagate one catalog emote on a discrete 16x16 quantum Talbot torus",
      )
      .add_sub_option(
        input("emote", "Catalog emote name to propagate")
          .required(true)
          .set_autocomplete(true),
      )
      .add_sub_option(
        CreateCommandOption::new(
          CommandOptionType::String,
          "tau",
          "Dimensionless time tau in [0, 1] (fraction like 1/4, or omit for sweep)",
        )
        .set_autocomplete(true),
      )
      .add_sub_option(toggle(
        "diagram",
        "Attach the Q#-measured 1D Talbot marginal carpet PNG (default false)",
      ))
      .add_sub_option(size()),
    )
}

/// Builds the `/orbit-emote` slash command definition.
fn orbit_command(command: CreateCommand) -> CreateCommand {
  command
    .add_option(
      input(
        "emotes",
        "3 base catalog emotes plus optional trailing overlays (max 6 tokens)",
      )
      .required(true)
      .set_autocomplete(true),
    )
    .add_option(
      CreateCommandOption::new(
        CommandOptionType::String,
        "scenario",
        "Deterministic three-body scenario (default classic)",
      )
      .add_string_choice("Classic 1:1:1", "classic")
      .add_string_choice("Burrau 3:4:5 (Pythagorean)", "pythagorean")
      .add_string_choice("Unstable Lagrange", "unstable-lagrange"),
    )
    .add_option(toggle(
      "animate",
      "Return an animated WebP (default true) or a still PNG strip",
    ))
    .add_option(toggle(
      "diagram",
      "Attach a dark-mode 3-panel telemetry PNG (default false)",
    ))
    .add_option(integer(
      "size",
      "Output resolution tier (1–4, default 2)",
      4,
    ))
}

/// Returns the definitions of the commands in `names`, in registration order.
#[expect(
  clippy::too_many_lines,
  reason = "Each slash command stays beside the name list that registers it"
)]
fn definitions(names: &[&str]) -> Vec<CreateCommand> {
  let command = |name, description| {
    CreateCommand::new(name)
      .description(description)
      .contexts(vec![
        InteractionContext::Guild,
        InteractionContext::PrivateChannel,
        InteractionContext::BotDm,
      ])
  };
  let [post, list, save, delete] = quotes::definitions();
  [
    (
      NAMES[0],
      command(
        NAMES[0],
        "Send one emote or combine emotes, custom emoji, and Discord images",
      )
      .add_option(
        input(
          "emotes",
          "Space-separated emote names, custom emoji or Discord image URLs",
        )
        .required(true)
        .set_autocomplete(true),
      )
      .add_option(
        integer(
          "size",
          "Provider image scale (1–4; nearest available size)",
          4,
        )
        .set_autocomplete(true),
      )
      .add_option(toggle(
        "fullsize",
        "Use the largest provider scale (up to 4)",
      ))
      .add_option(toggle("stretch", "Stretch overlays to fill their column")),
    ),
    (
      NAMES[1],
      command(NAMES[1], "Find the shortest unique name for each emote").add_option(
        input("emotes", "Space-separated emote names")
          .required(true)
          .set_autocomplete(true),
      ),
    ),
    (
      clear::NAME,
      command(
        clear::NAME,
        "Delete earlier unpinned messages in this channel after confirmation",
      )
      .contexts(vec![InteractionContext::Guild])
      .integration_types(vec![InstallationContext::Guild])
      .default_member_permissions(Permissions::ADMINISTRATOR),
    ),
    post,
    list,
    save,
    delete,
    (stacks::NAME, stacks::definition()),
    (
      quantum::NAME,
      quantum_command(command(
        quantum::NAME,
        "Sample spectral Bell emote pairs or discrete 2D quantum Talbot revivals",
      )),
    ),
    (
      chemistry::NAME,
      react_command(
        command(
          chemistry::NAME,
          "React two catalog emotes under organic chemistry rules",
        ),
        names.contains(&quantum::NAME),
      ),
    ),
    (
      analysis::NAME,
      path_command(command(
        analysis::NAME,
        "Sample a harmonic Euclidean path integral worldline between two emotes",
      )),
    ),
    (
      gauge::NAME,
      gauge_command(command(
        gauge::NAME,
        "Picture SU(3) lattice gauge theory with emotes",
      )),
    ),
    (
      robotics::NAME,
      robot_command(
        command(
          robotics::NAME,
          "Compose one to four catalog emotes with a certified 3D arm",
        ),
        names.contains(&quantum::NAME),
      ),
    ),
    (
      orbital::NAME,
      orbit_command(command(
        orbital::NAME,
        "Simulate three catalog emotes in chaotic planar gravity",
      )),
    ),
  ]
  .into_iter()
  .filter_map(|(name, definition)| names.contains(&name).then_some(definition))
  .collect()
}

/// Updates Botge's global commands and preserves Discord's Activity entry point.
///
/// Creates or updates the definitions of `names` before removing every other command, so
/// `/quantum-emote` is removed when it is not among them. A Discord error stops the operation, so
/// an earlier update or deletion can already have taken effect.
///
/// # Errors
///
/// Returns an error if a command cannot be read, created, updated, or removed. Earlier
/// successful registration changes remain applied.
pub(super) async fn register(http: &Http, names: &[&str]) -> Result<()> {
  let existing = Command::get_global_commands(http).await?;
  for command in definitions(names) {
    Command::create_global_command(http, command).await?;
  }
  for command in existing {
    if command.kind != CommandType::PrimaryEntryPoint && !names.contains(&command.name.as_str()) {
      Command::delete_global_command(http, command.id).await?;
    }
  }
  Ok(())
}

#[cfg(test)]
mod tests;
