//! Compares Activity JSON with the shared fixtures under `tests/fixtures/wire`.
#![expect(
  clippy::missing_panics_doc,
  clippy::panic,
  reason = "a missing or different fixture must fail the test"
)]
#![expect(
  clippy::unwrap_used,
  reason = "fixture values are known to be present; a panic fails the scenario"
)]

use std::{collections::BTreeMap, num::NonZeroU64, path::PathBuf};

use botge_app::{
  EmoteChange, WatchTicket,
  access::{AccessToken, SharedGuild, VoiceChannel},
  game::{GameTicket, Score, SharedGuess, Snapshot},
};
use botge_domain::{
  catalog_history::{CatalogEdit, CatalogHistory, CatalogPreview, CatalogRevision},
  emotes::{Emote, GuildEmotes, Source},
  settings::VoiceSettings,
};
use serde::Serialize;

use super::{
  GuildRole, Guilds,
  border::border_body,
  catalog::catalog_page,
  catalog_history::restored_catalog,
  game::{self, JOIN_REFUSAL},
  watch::{self, WATCH_REFUSAL},
};

/// The notice a match sends when a server does not have enough emotes to play.
const TOO_FEW_EMOTES: &str =
  "This server needs at least 10 added or personal emotes to play. Add more and try again.";

/// Fails when `value` is not the pretty JSON in `tests/fixtures/wire/{name}.json`.
///
/// # Panics
///
/// Panics when `value` cannot be serialized or the fixture file is missing or different.
pub(super) fn assert_golden(name: &str, value: &impl Serialize) {
  let actual = match serde_json::to_string_pretty(value) {
    Ok(json) => json,
    Err(error) => panic!("{name} did not serialize: {error}"),
  };
  let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
    .join("../../tests/fixtures/wire")
    .join(format!("{name}.json"));
  let body = format!("{actual}\n");
  let expected = match std::fs::read_to_string(&path) {
    Ok(json) => json,
    Err(error) => panic!("{}: {error}\n{actual}", path.display()),
  };
  assert_eq!(expected, body, "{name}");
}

fn round_ms() -> u64 {
  u64::try_from(botge_app::game::ROUND_TIME.as_millis()).unwrap()
}

#[expect(
  clippy::fn_params_excessive_bools,
  reason = "animated, overlay, added, and preview are independent catalog fields"
)]
#[expect(
  clippy::too_many_arguments,
  reason = "each argument is one field of the catalog emote under test"
)]
fn emote(
  id: &str,
  name: &str,
  animated: bool,
  overlaying: bool,
  tags: &[&str],
  added: bool,
  preview: bool,
) -> Emote {
  let image = format!("https://cdn.7tv.app/emote/{id}/2x.webp");
  let mut sizes = BTreeMap::from([(2, image.clone())]);
  if preview {
    sizes.insert(4, format!("https://cdn.7tv.app/emote/{id}/4x.webp"));
  }
  Emote {
    id: id.to_owned(),
    name: name.to_owned(),
    source: Source::SevenTv,
    image,
    sizes,
    animated,
    overlaying,
    tags: tags.iter().copied().map(str::to_owned).collect(),
    added,
  }
}

fn players() -> Vec<Score> {
  vec![
    Score {
      id: "42".to_owned(),
      score: 7,
    },
    Score {
      id: "7".to_owned(),
      score: 2,
    },
  ]
}

fn snapshot(phase: &'static str) -> Snapshot {
  let reveal = phase == "reveal";
  let round = phase == "round";
  Snapshot {
    phase,
    round: if phase == "lobby" { 0 } else { 2 },
    rounds: if phase == "lobby" { 0 } else { 10 },
    image: (round || reveal).then(|| "round-token".to_owned()),
    remaining_ms: (round || reveal).then_some(5_000),
    round_ms: round_ms(),
    hint: round.then(|| "K__W".to_owned()),
    answer: reveal.then(|| "KEKW".to_owned()),
    winner: reveal.then(|| "42".to_owned()),
    points: reveal.then_some(3),
    players: if phase == "lobby" {
      Vec::new()
    } else {
      players()
    },
    guesses: if round {
      vec![SharedGuess {
        id: "7".to_owned(),
        text: "cat".to_owned(),
      }]
    } else {
      Vec::new()
    },
    notice: (phase == "lobby").then_some(TOO_FEW_EMOTES),
  }
}

#[test]
fn catalog_page_matches_the_browser_catalog() {
  let entries = [
    emote(
      "0123456789abcdef01234567",
      "KEKW",
      true,
      false,
      &["laugh", "frog"],
      true,
      true,
    ),
    emote(
      "abcdefghijklmnopqrstuvwxyz",
      "wide pepe",
      false,
      true,
      &[],
      false,
      false,
    ),
  ];
  assert_golden(
    "catalog-page",
    &catalog_page("Server emotes loaded.", &entries, true, false),
  );
}

#[test]
fn settings_payloads_match_their_response_types() {
  assert_golden("border-color", &border_body(Some(0x00FF_7700)));
  assert_golden("border-cleared", &border_body(None));
  assert_golden(
    "voice-settings",
    &super::voice::voice_body(
      VoiceSettings {
        channel_id: Some("123456789012345678".to_owned()),
        status_enabled: false,
        status_emoji: Some("🌴".to_owned()),
      },
      vec![
        VoiceChannel {
          id: "123456789012345678".to_owned(),
          name: "General".to_owned(),
        },
        VoiceChannel {
          id: "223456789012345678".to_owned(),
          name: "Stage".to_owned(),
        },
      ],
    ),
  );
  assert_golden(
    "emote-settings",
    &super::catalog::emote_settings_body(
      GuildEmotes {
        seven_tv_set: Some("0123456789abcdef01234567".to_owned()),
        allow_everyone: false,
        allowed_roles: vec!["323456789012345678".to_owned()],
      },
      vec![
        GuildRole {
          id: "323456789012345678".to_owned(),
          name: "Emote Manager".to_owned(),
        },
        GuildRole {
          id: "423456789012345678".to_owned(),
          name: "Moderator".to_owned(),
        },
      ],
    ),
  );
}

#[test]
fn game_messages_match_the_room_connection() {
  assert_golden("game-lobby", &game::state_message(&snapshot("lobby")));
  assert_golden("game-round", &game::state_message(&snapshot("round")));
  assert_golden("game-reveal", &game::state_message(&snapshot("reveal")));
  assert_golden("game-wrong", &game::wrong_message());
  assert_golden("game-error", &game::error_message(JOIN_REFUSAL));
  assert_golden(
    "game-ticket",
    &GameTicket {
      ticket: "golden-game-ticket".to_owned(),
      user_id: "42".to_owned(),
    },
  );
}

#[test]
fn watch_messages_match_the_catalog_connection() {
  assert_golden(
    "watch-ticket",
    &WatchTicket {
      ticket: "golden-watch-ticket".to_owned(),
    },
  );
  assert_golden("watch-watching", &watch::watching_message());
  assert_golden("watch-changed", &watch::changed_message());
  assert_golden("watch-error", &watch::error_message(WATCH_REFUSAL));
}

#[test]
fn auth_guilds_and_history_match_their_types() {
  assert_golden(
    "access-token",
    &AccessToken {
      access_token: "golden-access-token".to_owned(),
      expires_in: 3_600,
    },
  );
  assert_golden(
    "guilds",
    &Guilds {
      guilds: vec![
        SharedGuild {
          id: "111111111111111111".to_owned(),
          name: "Alpha".to_owned(),
          icon: Some("https://cdn.discordapp.com/icons/111111111111111111/abcdef.png".to_owned()),
          administrator: true,
        },
        SharedGuild {
          id: "222222222222222222".to_owned(),
          name: "Beta".to_owned(),
          icon: None,
          administrator: false,
        },
      ],
    },
  );
  assert_golden(
    "emote-changes",
    &vec![
      EmoteChange {
        emote_id: "0123456789abcdef01234567".to_owned(),
        ok: true,
        message: "Added KEKW.".to_owned(),
      },
      EmoteChange {
        emote_id: "abcdefghijklmnopqrstuvwxyz".to_owned(),
        ok: false,
        message: "That name is already used.".to_owned(),
      },
    ],
  );
  assert_golden("catalog-history", &history());
  assert_golden("catalog-preview", &preview());
  assert_golden("catalog-restored", &restored_catalog(5));
}

fn actor(id: u64) -> NonZeroU64 {
  NonZeroU64::new(id).unwrap()
}

fn history() -> CatalogHistory {
  CatalogHistory {
    current_revision: 4,
    revisions: vec![
      CatalogRevision::new(
        4,
        1_700_000_004,
        Some(actor(42)),
        CatalogEdit::Restored { revision: 1 },
      ),
      CatalogRevision::new(3, 1_700_000_003, Some(actor(42)), CatalogEdit::Settings),
      CatalogRevision::new(
        2,
        1_700_000_002,
        Some(actor(7)),
        CatalogEdit::Removed {
          emote_id: "abcdefghijklmnopqrstuvwxyz".to_owned(),
          name: "wide pepe".to_owned(),
        },
      ),
      CatalogRevision::new(
        1,
        1_700_000_001,
        Some(actor(7)),
        CatalogEdit::Added {
          emote_id: "0123456789abcdef01234567".to_owned(),
          name: "KEKW".to_owned(),
        },
      ),
      CatalogRevision::new(0, 1_700_000_000, None, CatalogEdit::Baseline),
    ],
  }
}

fn preview() -> CatalogPreview {
  CatalogPreview {
    current_revision: 4,
    target_revision: 1,
    added: vec!["Wave".to_owned()],
    removed: vec!["KEKW".to_owned()],
    updated: vec!["peepo".to_owned()],
    order_changed: true,
    current_settings: GuildEmotes {
      seven_tv_set: Some("0123456789abcdef01234567".to_owned()),
      allow_everyone: false,
      allowed_roles: vec!["323456789012345678".to_owned()],
    },
    restored_settings: GuildEmotes {
      seven_tv_set: None,
      allow_everyone: true,
      allowed_roles: Vec::new(),
    },
  }
}
