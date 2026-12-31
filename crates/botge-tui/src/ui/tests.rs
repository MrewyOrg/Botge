//! Headless `ratatui::backend::TestBackend` rendering tests for `botge_tui::ui`.
#![expect(
  clippy::missing_panics_doc,
  reason = "UI snapshot assertions panic on rendering mismatches"
)]

use ratatui::{Terminal, backend::TestBackend};

use super::{render, truncate_chars};
use crate::{
  config::GraphicsPreference,
  graphics::{DEFAULT_BG_RGB, GraphicsProtocol, encode_halfblocks},
  state::{AppState, AuthStatus, Modal, PendingNav, Section, WatchStatus},
  wire::{
    CatalogEdit, CatalogEmote, CatalogHistoryResponse, CatalogPage, CatalogPreview,
    CatalogRevision, EmoteAction, EmoteChange, GuildEmotesPayload, SharedGuild,
  },
};

fn render_text(width: u16, height: u16, state: &AppState, with_preview: bool) -> String {
  let backend = TestBackend::new(width, height);
  let mut terminal = Terminal::new(backend).ok();
  let grid = with_preview.then(|| {
    let rgba = [255_u8, 0, 128, 255].repeat(4);
    encode_halfblocks(&rgba, 2, 2, DEFAULT_BG_RGB)
  });
  let Some(term) = terminal.as_mut() else {
    return String::new();
  };
  let _drawn = term.draw(|frame| {
    let _layout = render(frame, state, grid.as_ref());
  });
  let buffer = term.backend().buffer();
  let mut out = String::new();
  for y in 0..buffer.area.height {
    for x in 0..buffer.area.width {
      if let Some(cell) = buffer.cell((x, y)) {
        out.push_str(cell.symbol());
      }
    }
    out.push('\n');
  }
  out
}

fn sample_state() -> AppState {
  let mut state = AppState::new(
    GraphicsPreference::Auto,
    GraphicsProtocol::HalfBlocks,
    true,
    "OS keyring".to_owned(),
  );
  drop(state.apply_guilds(
    vec![SharedGuild {
      id: "111".to_owned(),
      name: "Alpha".to_owned(),
      icon: None,
      administrator: true,
    }],
    Some("111"),
  ));
  drop(state.apply_catalog(CatalogPage {
    message: "Loaded.".to_owned(),
    emotes: vec![CatalogEmote {
      name: "KEKW".to_owned(),
      source: "7TV".to_owned(),
      image: "/7tv-cdn/emote/e1/2x.webp".to_owned(),
      preview: None,
      animated: true,
      overlaying: true,
      tags: vec!["laugh".to_owned()],
      added: true,
      seven_tv_id: Some("e1".to_owned()),
      compose_token: None,
    }],
    can_manage_emotes: true,
    can_compose_discovery: false,
  }));
  state
}

#[test]
fn renders_auth_catalog_and_modals() {
  assert_eq!(truncate_chars("hello", 0), "");
  assert_eq!(truncate_chars("hello", 10), "hello");
  assert_eq!(truncate_chars("abcd", 4), "abcd");
  assert_eq!(truncate_chars("abcdef", 4), "abc…");
  assert_eq!(truncate_chars("😀😀😀😀", 3), "😀😀…");

  let mut unauth = AppState::new(
    GraphicsPreference::Auto,
    GraphicsProtocol::HalfBlocks,
    true,
    "OS keyring".to_owned(),
  );
  assert!(render_text(90, 24, &unauth, false).contains("Sign in with Discord"));
  unauth.auth = AuthStatus::SigningIn("https://discord.com/oauth2/authorize".to_owned());
  assert!(render_text(90, 24, &unauth, false).contains("Waiting for OAuth"));
  unauth.auth = AuthStatus::Expired("Expired.".to_owned());
  assert!(render_text(90, 24, &unauth, false).contains("Expired."));

  let mut state = sample_state();
  state.watch_status = WatchStatus::Live;
  state.guilds.push(SharedGuild {
    id: "222".to_owned(),
    name: "Beta".to_owned(),
    icon: None,
    administrator: false,
  });
  state.server_emotes.push(CatalogEmote {
    name: "Plain".to_owned(),
    source: "custom".to_owned(),
    image: "/plain.png".to_owned(),
    preview: None,
    animated: false,
    overlaying: false,
    tags: vec![],
    added: false,
    seven_tv_id: None,
    compose_token: None,
  });
  // Wide and narrow catalog layouts.
  assert!(render_text(100, 28, &state, true).contains("KEKW"));
  assert!(render_text(64, 24, &state, false).contains("Plain"));

  for modal in [
    Modal::GuildSwitcher,
    Modal::Help,
    Modal::Preferences,
    Modal::DirtyGuard(PendingNav::Quit),
    Modal::ConfirmRestore {
      revision: 1,
      expected_revision: 2,
    },
    Modal::BatchResult {
      action: EmoteAction::Add,
      results: vec![EmoteChange {
        emote_id: "e1".to_owned(),
        ok: true,
        message: "Added.".to_owned(),
      }],
    },
  ] {
    state.modal = modal;
    assert_ne!(render_text(90, 24, &state, false), "");
  }
}

#[test]
fn renders_settings_history_and_edit_variants() {
  let mut state = sample_state();
  state.section = Section::Settings;
  state.settings.dirty = true;
  state.settings.voice.status_emoji = Some("🌴".to_owned());
  state.settings.emotes.seven_tv_set = Some("set1".to_owned());
  assert!(render_text(90, 24, &state, false).contains("Server Settings"));
  assert!(render_text(90, 24, &state, false).contains("unsaved edits"));
  state.settings.dirty = false;

  state.settings.border_hex = "FF7700".to_owned();
  state.settings.voice.channel_id = Some("c1".to_owned());
  state.settings.channels.push(crate::wire::VoiceChannel {
    id: "c1".to_owned(),
    name: "General".to_owned(),
  });
  state.guilds = vec![SharedGuild {
    id: "111".to_owned(),
    name: "Alpha".to_owned(),
    icon: None,
    administrator: false,
  }];
  assert!(render_text(90, 24, &state, false).contains("#FF7700"));
  state.guilds = vec![SharedGuild {
    id: "111".to_owned(),
    name: "Alpha".to_owned(),
    icon: None,
    administrator: true,
  }];
  assert!(render_text(90, 24, &state, false).contains("General"));

  state.section = Section::History;
  assert!(render_text(90, 24, &state, false).contains("Loading history"));
  state.history = Some(CatalogHistoryResponse {
    current_revision: 2,
    revisions: vec![
      CatalogRevision {
        revision: 2,
        recorded_at: 1,
        actor_id: Some("1".to_owned()),
        edit: CatalogEdit::Added {
          emote_id: "e1".to_owned(),
          name: "KEKW".to_owned(),
        },
      },
      CatalogRevision {
        revision: 1,
        recorded_at: 1,
        actor_id: None,
        edit: CatalogEdit::Baseline,
      },
    ],
  });
  state.restore_preview = Some(CatalogPreview {
    current_revision: 2,
    target_revision: 1,
    added: vec!["Wave".to_owned()],
    removed: vec![],
    updated: vec![],
    order_changed: true,
    current_settings: GuildEmotesPayload::default(),
    restored_settings: GuildEmotesPayload::default(),
  });
  assert!(render_text(90, 24, &state, false).contains("Restore r1"));

  state.restore_preview = None;
  state.history = Some(CatalogHistoryResponse {
    current_revision: 5,
    revisions: vec![
      CatalogRevision {
        revision: 3,
        recorded_at: 1,
        actor_id: None,
        edit: CatalogEdit::Removed {
          emote_id: "e2".to_owned(),
          name: "Old".to_owned(),
        },
      },
      CatalogRevision {
        revision: 4,
        recorded_at: 1,
        actor_id: None,
        edit: CatalogEdit::Settings,
      },
      CatalogRevision {
        revision: 5,
        recorded_at: 1,
        actor_id: None,
        edit: CatalogEdit::Restored { revision: 1 },
      },
      CatalogRevision {
        revision: 6,
        recorded_at: 1,
        actor_id: None,
        edit: CatalogEdit::Unknown,
      },
    ],
  });
  state.history_cursor = 1;
  let rendered = render_text(90, 24, &state, false);
  assert!(rendered.contains("Settings updated"));
  assert!(rendered.contains("Catalog updated"));
}

#[test]
fn renders_watch_badges_inputs_and_guard_variants() {
  let mut state = sample_state();
  for ws in [
    WatchStatus::Idle,
    WatchStatus::Connecting,
    WatchStatus::Disconnected("x".to_owned()),
    WatchStatus::Stopped("denied".to_owned()),
  ] {
    state.watch_status = ws;
    assert_ne!(render_text(90, 24, &state, false), "");
  }
  state.section = Section::Catalog;
  state.catalog_tab = crate::state::CatalogTab::Trending;
  state.can_manage_emotes = false;
  state.discovery_emotes.clear();
  state.settings.dirty = true;
  assert!(render_text(90, 24, &state, false).contains("No emotes"));
  assert!(render_text(90, 24, &state, false).contains("[UNSAVED]"));
  state.catalog_tab = crate::state::CatalogTab::Server;
  assert!(state.sync.toggle_select("e1"));
  if let Some(first) = state.server_emotes.first_mut() {
    first.tags.clear();
  }
  assert!(render_text(100, 28, &state, false).contains("[x]"));

  for target in [
    crate::state::InputTarget::Search,
    crate::state::InputTarget::Tags,
    crate::state::InputTarget::BorderHex,
    crate::state::InputTarget::StatusEmoji,
    crate::state::InputTarget::SevenTvSet,
    crate::state::InputTarget::PasteCallback,
  ] {
    state.input_target = target;
    state.input_buffer = "abc".to_owned();
    assert!(render_text(90, 24, &state, false).contains("abc"));
  }
  state.input_target = crate::state::InputTarget::None;
  state.status_is_error = true;
  state.modal = Modal::DirtyGuard(PendingNav::Section(Section::Catalog));
  assert_ne!(render_text(90, 24, &state, false), "");
  state.modal = Modal::DirtyGuard(PendingNav::Guild("222".to_owned()));
  assert_ne!(render_text(90, 24, &state, false), "");
  state.modal = Modal::BatchResult {
    action: EmoteAction::Remove,
    results: vec![EmoteChange {
      emote_id: "e1".to_owned(),
      ok: false,
      message: "Denied.".to_owned(),
    }],
  };
  assert!(render_text(90, 24, &state, false).contains("ERR"));
}
