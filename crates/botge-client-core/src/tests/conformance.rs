//! Randomized Rust-to-Lean conformance trace generators for Guess and `CatalogSync`.
//!
//! Each test executes random operation sequences against `GuessState` and `CatalogSyncState` and
//! prints `RANDOM-GUESS:` / `RANDOM-CATALOG-SYNC:` lines replayed by `lake exe guess_traces` and
//! `lake exe catalog_sync_traces`.

use proptest::{
  prelude::*,
  test_runner::{Config, TestRunner},
};

use crate::{
  catalog_sync::{CatalogSyncState, WatchEventInput, WatchStatus},
  guess::{GuessState, MatchResult},
  wire::{EmoteChange, GameMessage, GamePhase, GameScore, GameSnapshot, WatchEvent},
};

const TRACE_STEPS: usize = 20;
const TRACE_CASES: u32 = 32;

#[derive(Clone, Debug)]
enum GuessOp {
  JoinStart(u64),
  JoinFailed(u64),
  JoinAccept(u64),
  RecvState {
    msg_gen: u64,
    phase: GamePhase,
    hint: Option<usize>,
    players: Vec<(u64, u64)>,
  },
  RecvWrong(u64),
  RecvError(u64, u64),
  EditDraft(usize),
  SubmitGuess,
  Leave,
  Disconnect(u64),
  RetryTimer,
}

fn phase_code(phase: GamePhase) -> &'static str {
  match phase {
    GamePhase::Lobby => "L",
    GamePhase::Loading => "O",
    GamePhase::Ready => "Y",
    GamePhase::Round => "R",
    GamePhase::Reveal => "V",
    GamePhase::Final => "F",
  }
}

fn fmt_opt_str(opt: Option<&str>) -> String {
  opt.map_or_else(|| "-".to_owned(), str::to_owned)
}

fn fmt_guess_state(c: &GuessState) -> String {
  let snap = c.snapshot();
  let ip = u8::from(c.is_playing());
  let lc = u8::from(c.needs_leave_confirmation());
  let mr = match snap.and_then(GameSnapshot::match_result) {
    None => "-".to_owned(),
    Some(MatchResult::NobodyScored) => "N".to_owned(),
    Some(MatchResult::Tie) => "T".to_owned(),
    Some(MatchResult::Won { player_id }) => format!("W{player_id}"),
  };
  let rk = snap
    .and_then(|s| s.rank_of("1"))
    .map_or_else(|| "-".to_owned(), |r| r.to_string());
  format!(
    "g={}:c={}:r={}:p={}:d={}:w={}:n={}:k={}:ip={ip}:lc={lc}:mr={mr}:rk={rk}",
    c.generation(),
    u8::from(c.connected()),
    fmt_opt_str(c.room()),
    snap.map_or("-", |s| phase_code(s.phase)),
    c.draft().chars().count(),
    u8::from(c.was_wrong()),
    fmt_opt_str(c.notice()),
    c.reconnect_attempt(),
  )
}

fn fmt_guess_op(op: &GuessOp) -> String {
  match op {
    GuessOp::JoinStart(room) => format!("JS {room}"),
    GuessOp::JoinFailed(msg) => format!("JF {msg}"),
    GuessOp::JoinAccept(room) => format!("JA {room}"),
    GuessOp::RecvState {
      msg_gen,
      phase,
      hint,
      players,
    } => {
      let hint_tok = hint.map_or_else(|| "-".to_owned(), |h| h.to_string());
      let pl_tok = if players.is_empty() {
        "-".to_owned()
      } else {
        players
          .iter()
          .map(|(id, sc)| format!("{id}:{sc}"))
          .collect::<Vec<_>>()
          .join(".")
      };
      format!("ST {msg_gen} {} {hint_tok} {pl_tok}", phase_code(*phase))
    }
    GuessOp::RecvWrong(msg_gen) => format!("WR {msg_gen}"),
    GuessOp::RecvError(msg_gen, msg) => format!("ER {msg_gen} {msg}"),
    GuessOp::EditDraft(len) => format!("ED {len}"),
    GuessOp::SubmitGuess => "SG".to_owned(),
    GuessOp::Leave => "LV".to_owned(),
    GuessOp::Disconnect(reason) => format!("DC {reason}"),
    GuessOp::RetryTimer => "RT".to_owned(),
  }
}

fn run_guess_op(c: &mut GuessState, op: &GuessOp) -> String {
  match op {
    GuessOp::JoinStart(room) => {
      drop(c.begin_join(room.to_string()));
      "Joining".to_owned()
    }
    GuessOp::JoinFailed(msg) => {
      let d = c.join_failed(msg.to_string());
      let tok = d.map_or_else(|| "-".to_owned(), |ms| (ms / 1000).to_string());
      format!("Failed({tok})")
    }
    GuessOp::JoinAccept(room) => {
      c.joined(room.to_string(), None);
      "Joined".to_owned()
    }
    GuessOp::RecvState {
      msg_gen,
      phase,
      hint,
      players,
    } => {
      let state = GameSnapshot {
        phase: *phase,
        round: 1,
        rounds: 3,
        round_ms: 15_000,
        image: Some("1".to_owned()),
        remaining_ms: Some(15_000),
        hint: hint.map(|n| "_".repeat(n)),
        answer: None,
        winner: None,
        points: None,
        players: players
          .iter()
          .map(|(id, score)| GameScore {
            id: id.to_string(),
            score: *score,
          })
          .collect(),
        guesses: Vec::new(),
        notice: None,
      };
      drop(c.on_message(
        *msg_gen,
        GameMessage::State {
          state: Box::new(state),
        },
      ));
      "State".to_owned()
    }
    GuessOp::RecvWrong(msg_gen) => {
      drop(c.on_message(*msg_gen, GameMessage::Wrong));
      "Wrong".to_owned()
    }
    GuessOp::RecvError(msg_gen, msg) => {
      drop(c.on_message(
        *msg_gen,
        GameMessage::Error {
          message: msg.to_string(),
        },
      ));
      "Error".to_owned()
    }
    GuessOp::EditDraft(len) => {
      c.set_draft(&"a".repeat(*len));
      "Draft".to_owned()
    }
    GuessOp::SubmitGuess => c.prepare_submit().map_or_else(
      || "Blocked".to_owned(),
      |sent| format!("Sent({})", sent.chars().count()),
    ),
    GuessOp::Leave => {
      drop(c.leave());
      "Left".to_owned()
    }
    GuessOp::Disconnect(reason) => c
      .on_disconnect(c.generation(), reason.to_string())
      .map_or_else(
        || "Manual".to_owned(),
        |delay_ms| format!("Retry({})", delay_ms / 1000),
      ),
    GuessOp::RetryTimer => {
      if c.retry_timer() {
        "Retrying".to_owned()
      } else {
        "Noop".to_owned()
      }
    }
  }
}

fn guess_op_strategy() -> impl Strategy<Value = GuessOp> {
  let phase_strat = prop_oneof![
    Just(GamePhase::Lobby),
    Just(GamePhase::Loading),
    Just(GamePhase::Ready),
    Just(GamePhase::Round),
    Just(GamePhase::Reveal),
    Just(GamePhase::Final),
  ];
  let players_strat = prop_oneof![
    Just(vec![]),
    Just(vec![(1, 0), (2, 0)]),
    Just(vec![(1, 30), (2, 10)]),
    Just(vec![(1, 20), (2, 20)]),
    Just(vec![(2, 40), (1, 15)]),
  ];
  prop_oneof![
    3 => (10_u64..=14).prop_map(GuessOp::JoinStart),
    2 => (40_u64..=45).prop_map(GuessOp::JoinFailed),
    3 => (10_u64..=14).prop_map(GuessOp::JoinAccept),
    5 => (0_u64..=6, phase_strat, proptest::option::of(1_usize..=8), players_strat).prop_map(
      |(msg_gen, phase, hint, players)| GuessOp::RecvState {
        msg_gen,
        phase,
        hint,
        players,
      }
    ),
    2 => (0_u64..=6).prop_map(GuessOp::RecvWrong),
    2 => (0_u64..=6, 70_u64..=99).prop_map(|(msg_gen, msg)| GuessOp::RecvError(msg_gen, msg)),
    3 => (0_usize..=10).prop_map(GuessOp::EditDraft),
    2 => Just(GuessOp::SubmitGuess),
    1 => Just(GuessOp::Leave),
    3 => (90_u64..=99).prop_map(GuessOp::Disconnect),
    2 => Just(GuessOp::RetryTimer),
  ]
}

#[test]
fn conformance_random_guess_traces_match_lean_specification()
-> Result<(), Box<dyn std::error::Error>> {
  let mut runner = TestRunner::new(Config {
    cases: TRACE_CASES,
    failure_persistence: None,
    ..Config::default()
  });
  runner.run(
    &proptest::collection::vec(guess_op_strategy(), 1..=TRACE_STEPS),
    |trace| {
      let mut client = GuessState::new(3);
      let mut steps = Vec::with_capacity(trace.len());
      let mut outcomes = Vec::with_capacity(trace.len());
      for op in &trace {
        steps.push(fmt_guess_op(op));
        let out = run_guess_op(&mut client, op);
        outcomes.push(format!("{out}|{}", fmt_guess_state(&client)));
      }
      println!(
        "RANDOM-GUESS: {} => {}",
        steps.join(","),
        outcomes.join(";")
      );
      Ok(())
    },
  )?;
  Ok(())
}

#[derive(Clone, Debug)]
enum SyncOp {
  SelectGuild(u64),
  StartWatch,
  WatchTicketRejected,
  WatchAccepted,
  WatchChanged,
  WatchDisconnected,
  WatchBackoffTick,
  StopWatch,
  CatalogFetchComplete(u64),
  ToggleSelect(u64),
  ApplyBatchResult(Vec<(u64, bool)>),
  EditSettings,
  SaveOrDiscardSettings(bool),
}

fn fmt_watch_phase(status: WatchStatus) -> String {
  match status {
    WatchStatus::Idle => "I".to_owned(),
    WatchStatus::Connecting => "C".to_owned(),
    WatchStatus::Live => "L".to_owned(),
    WatchStatus::Disconnected { attempt, .. } => format!("D{attempt}"),
    WatchStatus::Stopped => "S".to_owned(),
  }
}

fn fmt_sync_state(s: &CatalogSyncState) -> String {
  let watch = s.watch();
  format!(
    "w={}:a={}:cb={}:nr={}:ce={}:le={}:g={}:sel={}:dy={}:pn={}",
    fmt_watch_phase(watch.status()),
    watch.reconnect_attempt(),
    u8::from(watch.connected_before()),
    u8::from(s.needs_refresh()),
    s.catalog_epoch(),
    s.loaded_epoch()
      .map_or_else(|| "-".to_owned(), |e| e.to_string()),
    fmt_opt_str(s.guild_id()),
    s.selected_ids().join("."),
    u8::from(s.dirty_settings()),
    fmt_opt_str(s.pending_nav()),
  )
}

fn fmt_sync_op(op: &SyncOp) -> String {
  match op {
    SyncOp::SelectGuild(g) => format!("SG {g}"),
    SyncOp::StartWatch => "SW".to_owned(),
    SyncOp::WatchTicketRejected => "TR".to_owned(),
    SyncOp::WatchAccepted => "WA".to_owned(),
    SyncOp::WatchChanged => "WC".to_owned(),
    SyncOp::WatchDisconnected => "WD".to_owned(),
    SyncOp::WatchBackoffTick => "WT".to_owned(),
    SyncOp::StopWatch => "WS".to_owned(),
    SyncOp::CatalogFetchComplete(e) => format!("CF {e}"),
    SyncOp::ToggleSelect(id) => format!("TS {id}"),
    SyncOp::ApplyBatchResult(items) => {
      if items.is_empty() {
        "AB -".to_owned()
      } else {
        let encoded = items
          .iter()
          .map(|(id, ok)| format!("{id}:{}", u8::from(*ok)))
          .collect::<Vec<_>>()
          .join(".");
        format!("AB {encoded}")
      }
    }
    SyncOp::EditSettings => "ES".to_owned(),
    SyncOp::SaveOrDiscardSettings(proceed) => format!("SD {}", u8::from(*proceed)),
  }
}

fn run_sync_op(s: &mut CatalogSyncState, op: &SyncOp) -> String {
  match op {
    SyncOp::SelectGuild(g) => {
      if s.select_guild(g.to_string()) {
        "Selected".to_owned()
      } else {
        "Deferred".to_owned()
      }
    }
    SyncOp::StartWatch => {
      drop(s.step_watch(WatchEventInput::Start));
      "Start".to_owned()
    }
    SyncOp::WatchTicketRejected => {
      drop(s.step_watch(WatchEventInput::TicketRejectedAuth));
      "Rejected".to_owned()
    }
    SyncOp::WatchAccepted => {
      drop(s.step_watch(WatchEventInput::Frame(WatchEvent::Watching)));
      "Accepted".to_owned()
    }
    SyncOp::WatchChanged => {
      drop(s.step_watch(WatchEventInput::Frame(WatchEvent::Changed)));
      "Changed".to_owned()
    }
    SyncOp::WatchDisconnected => {
      let tr = s.step_watch(WatchEventInput::SocketClosed);
      let tok = match tr.status {
        WatchStatus::Disconnected { delay_ms, .. } => (delay_ms / 1000).to_string(),
        _ => "-".to_owned(),
      };
      format!("Disc({tok})")
    }
    SyncOp::WatchBackoffTick => {
      drop(s.step_watch(WatchEventInput::RetryTimerFired));
      "Tick".to_owned()
    }
    SyncOp::StopWatch => {
      drop(s.step_watch(WatchEventInput::Stop));
      "Stopped".to_owned()
    }
    SyncOp::CatalogFetchComplete(epoch) => {
      if s.mark_catalog_loaded(*epoch) {
        "Applied".to_owned()
      } else {
        "Stale".to_owned()
      }
    }
    SyncOp::ToggleSelect(id) => {
      let _ = s.toggle_select(&id.to_string());
      "Toggled".to_owned()
    }
    SyncOp::ApplyBatchResult(items) => {
      let changes: Vec<EmoteChange> = items
        .iter()
        .map(|(id, ok)| EmoteChange {
          emote_id: id.to_string(),
          ok: *ok,
          message: String::new(),
        })
        .collect();
      drop(s.apply_batch_result(&changes));
      "Batch".to_owned()
    }
    SyncOp::EditSettings => {
      s.edit_settings();
      "Edited".to_owned()
    }
    SyncOp::SaveOrDiscardSettings(proceed) => {
      drop(s.save_or_discard_settings(*proceed));
      if *proceed {
        "Proceeded".to_owned()
      } else {
        "Discarded".to_owned()
      }
    }
  }
}

fn sync_op_strategy() -> impl Strategy<Value = SyncOp> {
  let batch_strat = proptest::collection::vec((1_u64..=14, any::<bool>()), 0..=4);
  prop_oneof![
    2 => (10_u64..=12).prop_map(SyncOp::SelectGuild),
    2 => Just(SyncOp::StartWatch),
    1 => Just(SyncOp::WatchTicketRejected),
    3 => Just(SyncOp::WatchAccepted),
    2 => Just(SyncOp::WatchChanged),
    3 => Just(SyncOp::WatchDisconnected),
    3 => Just(SyncOp::WatchBackoffTick),
    1 => Just(SyncOp::StopWatch),
    3 => (0_u64..=5).prop_map(SyncOp::CatalogFetchComplete),
    4 => (1_u64..=14).prop_map(SyncOp::ToggleSelect),
    2 => batch_strat.prop_map(SyncOp::ApplyBatchResult),
    1 => Just(SyncOp::EditSettings),
    1 => any::<bool>().prop_map(SyncOp::SaveOrDiscardSettings),
  ]
}

#[test]
fn conformance_random_catalog_sync_traces_match_lean_specification()
-> Result<(), Box<dyn std::error::Error>> {
  let mut runner = TestRunner::new(Config {
    cases: TRACE_CASES,
    failure_persistence: None,
    ..Config::default()
  });
  runner.run(
    &proptest::collection::vec(sync_op_strategy(), 1..=TRACE_STEPS),
    |trace| {
      let mut state = CatalogSyncState::new();
      let mut steps = Vec::with_capacity(trace.len());
      let mut outcomes = Vec::with_capacity(trace.len());
      for op in &trace {
        steps.push(fmt_sync_op(op));
        let out = run_sync_op(&mut state, op);
        outcomes.push(format!("{out}|{}", fmt_sync_state(&state)));
      }
      println!(
        "RANDOM-CATALOG-SYNC: {} => {}",
        steps.join(","),
        outcomes.join(";")
      );
      Ok(())
    },
  )?;
  Ok(())
}
