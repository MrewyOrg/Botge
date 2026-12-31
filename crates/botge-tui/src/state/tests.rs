//! Unit tests for `botge_tui::state`.
#![expect(
  clippy::missing_panics_doc,
  clippy::assert_is_empty,
  reason = "state reducer tests assert empty effect lists concisely"
)]

use crossterm::event::{KeyCode, KeyEvent, KeyModifiers};

use super::{AppState, AuthStatus, CatalogTab, Effect, InputTarget, Modal, Section, WatchStatus};
use crate::{
  config::GraphicsPreference,
  graphics::GraphicsProtocol,
  watch::WatchUpdate,
  wire::{
    CatalogEmote, CatalogHistoryResponse, CatalogPage, CatalogPreview, CatalogRevision,
    DiscoveryEmote, DiscoveryPage, EmoteAction, EmoteSettingsResponse, GuildEmotesPayload,
    GuildRole, SharedGuild, VoiceChannel, VoiceSettings, VoiceSettingsResponse,
  },
};

fn key(code: KeyCode) -> KeyEvent {
  KeyEvent::new(code, KeyModifiers::NONE)
}

fn sample_emote(id: &str, name: &str, added: bool) -> CatalogEmote {
  CatalogEmote {
    name: name.to_owned(),
    source: "7TV".to_owned(),
    image: format!("/7tv-cdn/emote/{id}/2x.webp"),
    preview: None,
    animated: true,
    overlaying: false,
    tags: vec!["funny".to_owned()],
    added,
    seven_tv_id: Some(id.to_owned()),
    compose_token: None,
  }
}

fn signed_in_state(admin: bool, can_manage: bool) -> AppState {
  let mut state = AppState::new(
    GraphicsPreference::Auto,
    GraphicsProtocol::HalfBlocks,
    true,
    "OS keyring".to_owned(),
  );
  drop(state.apply_guilds(
    vec![
      SharedGuild {
        id: "111".to_owned(),
        name: "Alpha".to_owned(),
        icon: None,
        administrator: admin,
      },
      SharedGuild {
        id: "222".to_owned(),
        name: "Beta".to_owned(),
        icon: None,
        administrator: false,
      },
    ],
    Some("111"),
  ));
  drop(state.apply_catalog(CatalogPage {
    message: "Loaded.".to_owned(),
    emotes: vec![
      sample_emote("e1", "KEKW", true),
      sample_emote("e2", "Pepe", false),
    ],
    can_manage_emotes: can_manage,
    can_compose_discovery: false,
  }));
  state
}

#[test]
fn handles_auth_watch_and_guild_selection() {
  let mut state = AppState::new(
    GraphicsPreference::Auto,
    GraphicsProtocol::HalfBlocks,
    true,
    "token file".to_owned(),
  );
  assert_eq!(
    state.handle_key(key(KeyCode::Enter)),
    vec![Effect::StartLogin { headless: false }]
  );
  assert_eq!(
    state.handle_key(key(KeyCode::Char('h'))),
    vec![Effect::StartLogin { headless: true }]
  );
  assert!(state.handle_key(key(KeyCode::Char('p'))).is_empty());
  assert_eq!(state.input_target, InputTarget::PasteCallback);
  state.input_buffer = "http://127.0.0.1/callback".to_owned();
  assert_eq!(
    state.handle_key(key(KeyCode::Enter)),
    vec![Effect::SubmitCallback(
      "http://127.0.0.1/callback".to_owned()
    )]
  );
  assert_eq!(
    state.handle_key(key(KeyCode::Char('q'))),
    vec![Effect::Quit]
  );

  assert!(state.apply_guilds(vec![], None).is_empty());
  assert_eq!(state.apply_watch(WatchUpdate::Connecting), vec![]);
  assert_eq!(state.watch_status, WatchStatus::Connecting);
  assert_eq!(state.apply_watch(WatchUpdate::Live), vec![]);
  assert_eq!(state.watch_status, WatchStatus::Live);
  assert_eq!(
    state.apply_watch(WatchUpdate::Changed),
    vec![Effect::RefreshCatalog]
  );
  assert!(
    state
      .apply_watch(WatchUpdate::Disconnected("drop".to_owned()))
      .is_empty()
  );
  assert!(state.apply_watch(WatchUpdate::OAuthExpired).is_empty());
  assert!(matches!(state.auth, AuthStatus::Expired(_)));
  assert!(
    state
      .apply_watch(WatchUpdate::Stopped("Not a member".to_owned()))
      .is_empty()
  );
  assert_eq!(
    state.watch_status,
    WatchStatus::Stopped("Not a member".to_owned())
  );
  assert!(state.status_is_error);
}

#[test]
fn handles_catalog_tabs_filters_selection_and_batches() {
  let mut state = signed_in_state(true, true);
  assert_eq!(CatalogTab::Server.label(), "1:Server");
  assert_eq!(CatalogTab::AddedOnly.label(), "2:Added");
  assert_eq!(CatalogTab::Trending.label(), "3:7TV Trending");
  assert_eq!(CatalogTab::Top.label(), "4:7TV Top");

  assert_eq!(state.handle_key(key(KeyCode::Char('2'))).len(), 1);
  assert_eq!(state.visible_emotes().len(), 1);
  assert_eq!(state.handle_key(key(KeyCode::Char('1'))).len(), 1);
  assert_eq!(state.handle_key(key(KeyCode::Char('j'))).len(), 1);
  assert_eq!(state.catalog_cursor, 1);
  assert!(state.handle_key(key(KeyCode::Char('d'))).is_empty());
  assert!(state.status_is_error);
  assert_eq!(
    state.handle_key(key(KeyCode::Char('a'))),
    vec![Effect::AddEmote("e2".to_owned())]
  );
  assert_eq!(state.handle_key(key(KeyCode::Char('k'))).len(), 1);
  assert_eq!(
    state.handle_key(key(KeyCode::Char('d'))),
    vec![Effect::RemoveEmote("e1".to_owned())]
  );

  assert!(state.handle_key(key(KeyCode::Char(' '))).is_empty());
  assert_eq!(
    state.handle_key(key(KeyCode::Char('A'))),
    vec![Effect::BatchEmotes {
      action: EmoteAction::Add,
      ids: vec!["e1".to_owned()],
    }]
  );
  assert!(state.handle_key(key(KeyCode::Char(' '))).is_empty());
  assert!(state.handle_key(key(KeyCode::Char('D'))).is_empty());
  for idx in 0..12 {
    let _ = state.sync.toggle_select(&format!("id{idx}"));
  }
  assert!(state.handle_key(key(KeyCode::Char(' '))).is_empty());
  assert!(state.status_is_error);

  drop(state.handle_key(key(KeyCode::Char('/'))));
  drop(state.handle_key(key(KeyCode::Char('k'))));
  drop(state.handle_key(key(KeyCode::Backspace)));
  drop(state.handle_key(key(KeyCode::Esc)));
  drop(state.handle_key(key(KeyCode::Char('t'))));
  drop(state.handle_key(key(KeyCode::Enter)));
  drop(state.handle_key(key(KeyCode::Char('m'))));
  drop(state.handle_key(key(KeyCode::Char('o'))));
  assert_eq!(state.handle_key(key(KeyCode::Char('3'))).len(), 1);
  drop(state.apply_discovery(DiscoveryPage {
    page_count: 3,
    emotes: vec![DiscoveryEmote {
      id: "d1".to_owned(),
      name: "catJAM".to_owned(),
      image: "/7tv-cdn/emote/d1/2x.webp".to_owned(),
      preview: None,
      animated: true,
      overlay: false,
      tags: vec![],
    }],
  }));
  assert_eq!(state.handle_key(key(KeyCode::Char(']'))).len(), 1);
  assert_eq!(state.discovery_page, 2);
  assert_eq!(state.handle_key(key(KeyCode::Char('['))).len(), 1);
  assert_eq!(state.discovery_page, 1);
  assert_eq!(state.handle_key(key(KeyCode::Char('r'))).len(), 1);
  assert_eq!(state.handle_key(key(KeyCode::Char('4'))).len(), 1);

  let mut ro = signed_in_state(false, false);
  assert!(ro.handle_key(key(KeyCode::Char('a'))).is_empty());
  assert!(ro.handle_key(key(KeyCode::Char(' '))).is_empty());
  assert!(ro.handle_key(key(KeyCode::Char('A'))).is_empty());
  assert!(ro.handle_key(key(KeyCode::Char('h'))).is_empty());
}

#[test]
fn batch_retains_failed_ids_and_fences_stale_catalog_epoch() {
  let mut batch_state = signed_in_state(true, true);
  assert!(batch_state.sync.toggle_select("e1"));
  assert!(batch_state.sync.toggle_select("e2"));
  let effects = batch_state.apply_batch_result(
    EmoteAction::Add,
    vec![
      crate::wire::EmoteChange {
        emote_id: "e1".to_owned(),
        ok: true,
        message: "Added".to_owned(),
      },
      crate::wire::EmoteChange {
        emote_id: "e2".to_owned(),
        ok: false,
        message: "Rate limited".to_owned(),
      },
    ],
  );
  assert_eq!(effects, vec![Effect::RefreshCatalog]);
  assert_eq!(batch_state.selected_ids(), ["e2".to_owned()]);
  assert!(batch_state.status_is_error);
  let active_epoch = batch_state.begin_catalog_load();
  assert!(
    batch_state
      .apply_catalog_page(
        active_epoch - 1,
        CatalogPage {
          message: "stale".to_owned(),
          emotes: vec![],
          can_manage_emotes: false,
          can_compose_discovery: false,
        }
      )
      .is_empty()
  );
  assert_eq!(batch_state.catalog_epoch(), active_epoch);
  assert_eq!(batch_state.server_emotes.len(), 2);
}

#[test]
fn handles_settings_and_dirty_guard() {
  let mut state = signed_in_state(true, true);
  assert_eq!(
    state.handle_key(key(KeyCode::Char('s'))),
    vec![Effect::LoadSettings]
  );
  state.apply_border("112233".to_owned());
  state.apply_voice_settings(VoiceSettingsResponse {
    voice: VoiceSettings::default(),
    channels: vec![VoiceChannel {
      id: "c1".to_owned(),
      name: "General".to_owned(),
    }],
  });
  state.apply_emote_settings(EmoteSettingsResponse {
    seven_tv_set: None,
    allow_everyone: false,
    allowed_roles: vec![],
    roles: vec![GuildRole {
      id: "r1".to_owned(),
      name: "Mod".to_owned(),
    }],
  });

  drop(state.handle_key(key(KeyCode::Char('b'))));
  state.input_buffer = "bad".to_owned();
  drop(state.handle_key(key(KeyCode::Enter)));
  assert!(state.status_is_error);
  drop(state.handle_key(key(KeyCode::Char('b'))));
  state.input_buffer = "#ff7700".to_owned();
  drop(state.handle_key(key(KeyCode::Enter)));
  assert!(state.settings.dirty);
  drop(state.handle_key(key(KeyCode::Char('v'))));
  drop(state.handle_key(key(KeyCode::Char('e'))));
  drop(state.handle_key(key(KeyCode::Char('i'))));
  state.input_buffer = "🌴".to_owned();
  drop(state.handle_key(key(KeyCode::Enter)));
  drop(state.handle_key(key(KeyCode::Char('u'))));
  state.input_buffer = "0123456789abcdef01234567".to_owned();
  drop(state.handle_key(key(KeyCode::Enter)));
  drop(state.handle_key(key(KeyCode::Char('a'))));

  assert!(
    state
      .handle_key(KeyEvent::new(KeyCode::Char('c'), KeyModifiers::CONTROL))
      .is_empty()
  );
  assert!(matches!(state.modal, Modal::DirtyGuard(_)));
  drop(state.handle_key(key(KeyCode::Char('c'))));
  assert_eq!(state.modal, Modal::None);
  drop(state.handle_key(key(KeyCode::Char('q'))));
  assert_eq!(state.handle_key(key(KeyCode::Char('s'))).len(), 4);

  drop(state.handle_key(key(KeyCode::Char('x'))));
  drop(state.handle_key(key(KeyCode::Char('q'))));
  assert_eq!(
    state.handle_key(key(KeyCode::Char('d'))),
    vec![Effect::Quit]
  );
}

#[test]
fn handles_history_and_modals() {
  let mut state = signed_in_state(true, true);
  assert_eq!(
    state.handle_key(key(KeyCode::Char('h'))),
    vec![Effect::LoadHistory]
  );
  state.history = Some(CatalogHistoryResponse {
    current_revision: 4,
    revisions: vec![CatalogRevision {
      revision: 1,
      recorded_at: 1_700_000_000,
      actor_id: None,
      edit: crate::wire::CatalogEdit::Baseline,
    }],
  });
  assert!(state.handle_key(key(KeyCode::Char('R'))).is_empty());
  assert_eq!(
    state.handle_key(key(KeyCode::Enter)),
    vec![Effect::PreviewRestore(1)]
  );
  state.restore_preview = Some(CatalogPreview {
    current_revision: 4,
    target_revision: 1,
    added: vec![],
    removed: vec![],
    updated: vec![],
    order_changed: false,
    current_settings: GuildEmotesPayload::default(),
    restored_settings: GuildEmotesPayload::default(),
  });
  drop(state.handle_key(key(KeyCode::Char('R'))));
  assert_eq!(
    state.handle_key(key(KeyCode::Char('y'))),
    vec![Effect::ConfirmRestore {
      revision: 1,
      expected_revision: 4,
    }]
  );
  drop(state.handle_key(key(KeyCode::Char('c'))));
  assert_eq!(state.section, Section::Catalog);

  drop(state.handle_key(key(KeyCode::Char('g'))));
  drop(state.handle_key(key(KeyCode::Char('j'))));
  assert_eq!(
    state.handle_key(key(KeyCode::Enter)),
    vec![Effect::SelectGuild("222".to_owned())]
  );
  drop(state.handle_key(key(KeyCode::Char('?'))));
  drop(state.handle_key(key(KeyCode::Esc)));
  drop(state.handle_key(key(KeyCode::Char('p'))));
  assert_eq!(state.handle_key(key(KeyCode::Char('g'))).len(), 1);
  assert_eq!(state.handle_key(key(KeyCode::Char('a'))).len(), 1);
  assert_eq!(
    state.handle_key(key(KeyCode::Char('c'))),
    vec![Effect::ClearCache]
  );
  assert_eq!(
    state.handle_key(key(KeyCode::Char('o'))),
    vec![Effect::Logout]
  );
}

#[test]
fn covers_modal_cursor_and_edge_branches() {
  let mut state = signed_in_state(true, true);
  // Cycle all 5 graphics preferences and close prefs.
  drop(state.handle_key(key(KeyCode::Char('p'))));
  for _ in 0..5 {
    assert_eq!(state.handle_key(key(KeyCode::Char('g'))).len(), 1);
  }
  drop(state.handle_key(key(KeyCode::Esc)));
  assert_eq!(state.modal, Modal::None);

  // ConfirmRestore cancel and BatchResult close.
  state.modal = Modal::ConfirmRestore {
    revision: 1,
    expected_revision: 2,
  };
  assert!(state.handle_key(key(KeyCode::Char('n'))).is_empty());
  assert_eq!(state.modal, Modal::None);
  state.modal = Modal::BatchResult {
    action: EmoteAction::Add,
    results: vec![],
  };
  assert!(state.handle_key(key(KeyCode::Enter)).is_empty());
  assert_eq!(state.modal, Modal::None);

  // GuildSwitcher up/esc and empty cursor movement.
  drop(state.handle_key(key(KeyCode::Char('g'))));
  drop(state.handle_key(key(KeyCode::Char('j'))));
  drop(state.handle_key(key(KeyCode::Char('k'))));
  drop(state.handle_key(key(KeyCode::Esc)));
  state.server_emotes.clear();
  state.catalog_cursor = 5;
  assert!(state.handle_key(key(KeyCode::Char('j'))).is_empty());
  assert_eq!(state.catalog_cursor, 0);
  assert!(state.handle_key(key(KeyCode::Char('a'))).is_empty());
  assert!(state.handle_key(key(KeyCode::Char('['))).is_empty());
  assert!(state.handle_key(key(KeyCode::Char(']'))).is_empty());

  // Clamp cursor on apply_catalog and navigate history j/k/r/Esc.
  state.catalog_cursor = 9;
  drop(state.apply_catalog(CatalogPage {
    message: "ok".to_owned(),
    emotes: vec![sample_emote("e1", "KEKW", true)],
    can_manage_emotes: true,
    can_compose_discovery: false,
  }));
  assert_eq!(state.catalog_cursor, 0);
  state.history = Some(CatalogHistoryResponse {
    current_revision: 2,
    revisions: vec![
      CatalogRevision {
        revision: 2,
        recorded_at: 1,
        actor_id: None,
        edit: crate::wire::CatalogEdit::Settings,
      },
      CatalogRevision {
        revision: 1,
        recorded_at: 1,
        actor_id: None,
        edit: crate::wire::CatalogEdit::Baseline,
      },
    ],
  });
  drop(state.handle_key(key(KeyCode::Char('h'))));
  drop(state.handle_key(key(KeyCode::Char('j'))));
  assert_eq!(state.history_cursor, 1);
  drop(state.handle_key(key(KeyCode::Char('k'))));
  assert_eq!(state.history_cursor, 0);
  assert_eq!(
    state.handle_key(key(KeyCode::Char('r'))),
    vec![Effect::LoadHistory]
  );
  drop(state.handle_key(key(KeyCode::Esc)));
  assert_eq!(state.section, Section::Catalog);
}

#[test]
fn covers_remaining_reducer_branch_guards() {
  // Dirty check triggered solely by `emotes` differing from `saved_emotes`.
  let mut state = signed_in_state(true, true);
  state.settings.emotes.allow_everyone = true;
  state.settings.recompute_dirty();
  assert!(state.settings.dirty);
  state.settings.discard();
  assert!(!state.settings.dirty);

  // `apply_guilds` falls back to first guild when preferred id is absent.
  assert_eq!(
    state.apply_guilds(
      vec![
        SharedGuild {
          id: "111".to_owned(),
          name: "Alpha".to_owned(),
          icon: None,
          administrator: true,
        },
        SharedGuild {
          id: "222".to_owned(),
          name: "Beta".to_owned(),
          icon: None,
          administrator: false,
        },
      ],
      Some("missing"),
    ),
    vec![Effect::SelectGuild("111".to_owned())]
  );

  // Control+non-'c', unhandled text input chars/keys, and Esc on Catalog.
  assert!(
    state
      .handle_key(KeyEvent::new(KeyCode::Char('x'), KeyModifiers::CONTROL))
      .is_empty()
  );
  assert!(state.handle_key(key(KeyCode::Esc)).is_empty());
  state.input_target = InputTarget::Search;
  assert!(state.handle_key(key(KeyCode::Char('\n'))).is_empty());
  assert!(state.handle_key(key(KeyCode::Tab)).is_empty());
  state.input_target = InputTarget::None;

  // Unhandled modal keys and GuildSwitcher Down on empty list.
  state.modal = Modal::Help;
  assert!(state.handle_key(key(KeyCode::Char('z'))).is_empty());
  state.modal = Modal::ConfirmRestore {
    revision: 1,
    expected_revision: 2,
  };
  assert!(state.handle_key(key(KeyCode::Char('z'))).is_empty());
  state.modal = Modal::Preferences;
  assert!(state.handle_key(key(KeyCode::Char('z'))).is_empty());
  state.modal = Modal::DirtyGuard(super::PendingNav::Quit);
  assert!(state.handle_key(key(KeyCode::Char('z'))).is_empty());
  state.modal = Modal::GuildSwitcher;
  state.guilds.clear();
  assert!(state.handle_key(key(KeyCode::Down)).is_empty());
  assert!(state.handle_key(key(KeyCode::Enter)).is_empty());
  state.modal = Modal::None;

  // Workspace guards: 's' in Settings, 'p' in History, 'j' with empty history.
  state.section = Section::Settings;
  state.settings.dirty = true;
  assert!(state.handle_key(key(KeyCode::Char('s'))).is_empty());
  assert!(state.handle_key(key(KeyCode::Char('c'))).is_empty());
  assert!(matches!(state.modal, Modal::DirtyGuard(_)));
  state.modal = Modal::None;
  state.settings.dirty = false;
  assert!(state.handle_key(key(KeyCode::Char('w'))).is_empty());
  state.section = Section::History;
  state.history = None;
  assert!(state.handle_key(key(KeyCode::Char('p'))).is_empty());
  assert!(state.handle_key(key(KeyCode::Char('j'))).is_empty());
}

#[test]
fn covers_non_admin_bounds_and_discovery_remove_guards() {
  // Non-admin settings guards and save_settings_effects filtering.
  let mut member = signed_in_state(false, true);
  member.section = Section::Settings;
  member.settings.voice.status_enabled = true;
  member.settings.emotes.allow_everyone = true;
  member.settings.border_hex = "ABCDEF".to_owned();
  for ch in ['v', 'e', 'i', 'u', 'a'] {
    assert!(member.handle_key(key(KeyCode::Char(ch))).is_empty());
  }
  assert_eq!(
    member.handle_key(key(KeyCode::Char('w'))),
    vec![Effect::SaveBorder("ABCDEF".to_owned())]
  );
  // Dirty settings while still on Catalog does not open DirtyGuard.
  member.section = Section::Catalog;
  member.settings.dirty = true;
  assert_eq!(
    member.handle_key(key(KeyCode::Char('q'))),
    vec![Effect::Quit]
  );

  // Catalog cursor bounds, discovery page bounds, missing seven_tv_id, and discovery remove.
  let mut cat = signed_in_state(true, true);
  assert!(cat.handle_key(key(KeyCode::Char('k'))).is_empty());
  assert_eq!(cat.handle_key(key(KeyCode::Char('j'))).len(), 1);
  assert!(cat.handle_key(key(KeyCode::Char('j'))).is_empty());
  cat.server_emotes = vec![CatalogEmote {
    name: "Local".to_owned(),
    source: "custom".to_owned(),
    image: "/img.png".to_owned(),
    preview: Some("/prev.png".to_owned()),
    animated: false,
    overlaying: false,
    tags: vec![],
    added: false,
    seven_tv_id: None,
    compose_token: None,
  }];
  cat.catalog_cursor = 0;
  assert!(cat.handle_key(key(KeyCode::Char(' '))).is_empty());
  assert!(cat.handle_key(key(KeyCode::Char('a'))).is_empty());
  assert_eq!(cat.preview_effect().len(), 1);
  assert_eq!(cat.handle_key(key(KeyCode::Char('3'))).len(), 1);
  cat.discovery_page = 1;
  cat.discovery_page_count = 1;
  assert!(cat.handle_key(key(KeyCode::Char('['))).is_empty());
  assert!(cat.handle_key(key(KeyCode::Char(']'))).is_empty());
  cat.discovery_emotes = vec![sample_emote("d1", "Wave", false)];
  assert_eq!(
    cat.handle_key(key(KeyCode::Char('d'))),
    vec![Effect::RemoveEmote("d1".to_owned())]
  );
  assert_eq!(cat.handle_key(key(KeyCode::Char('4'))).len(), 1);
  cat.discovery_emotes = vec![sample_emote("d2", "Pog", false)];
  assert_eq!(
    cat.handle_key(key(KeyCode::Char('d'))),
    vec![Effect::RemoveEmote("d2".to_owned())]
  );
  drop(cat.apply_catalog(CatalogPage {
    message: "empty".to_owned(),
    emotes: vec![],
    can_manage_emotes: true,
    can_compose_discovery: false,
  }));
  assert_eq!(cat.catalog_cursor, 0);
}
