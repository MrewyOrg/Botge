//! Unit and Lean-conformance tests for the pure ticket table kernel.

use std::num::NonZeroU64;

use anyhow::{Context as _, Result, ensure};
use proptest::{
  prelude::{Just, Strategy, prop_assert, prop_oneof},
  test_runner::{Config, TestCaseError, TestRunner},
};

use super::{
  MAX_OWNER_TICKETS, MAX_TICKETS, PersonalTicketTable, TicketProblem, TicketTable, TicketWindow,
};

/// Builds a nonzero test owner ID.
///
/// # Errors
///
/// Returns an error if `id` is zero.
fn owner(id: u64) -> Result<NonZeroU64> {
  NonZeroU64::new(id).context("test owner id must be nonzero")
}

/// Names the ticket that [`fresh_seq`] issues as its `n`th token.
fn token(n: u64) -> String {
  format!("t{n}")
}

fn fresh_seq(counter: &mut u64) -> impl FnOnce() -> String + '_ {
  move || {
    *counter += 1;
    token(*counter)
  }
}

/// Verifies global pool capacity and strict `expires > now` boundary.
///
/// # Errors
///
/// Returns an error if any capacity or expiry assertion fails.
#[test]
fn ticket_table_enforces_capacity_and_strict_expiry_boundary() -> Result<()> {
  let mut table: TicketTable<u64, u64> = TicketTable::default();
  let mut next = 0_u64;

  for i in 0..MAX_TICKETS {
    let tok = table
      .issue_for(i as u64, 100, 10, fresh_seq(&mut next), |_| true)
      .context("pool below MAX_TICKETS should admit")?;
    ensure!(!tok.is_empty());
  }
  ensure!(table.len() == MAX_TICKETS);

  // At now = 99, all tickets are still live (expires = 100 > 99).
  ensure!(
    table
      .issue_for(999, 200, 99, fresh_seq(&mut next), |_| true)
      .is_none()
  );

  // At now = 100, expires == now counts as expired, so all 512 are purged.
  let tok = table
    .issue_for(1000, 200, 100, fresh_seq(&mut next), |_| true)
    .context("expired entries must be purged before checking capacity")?;
  ensure!(table.len() == 1);

  // Strict expiry on redeem: expires == now returns None and removes the entry.
  ensure!(table.redeem(&tok, 200).is_none());
  ensure!(table.is_empty());
  Ok(())
}

/// Verifies per-owner capacity and slot-preserving rotation at full cap.
///
/// # Errors
///
/// Returns an error if any owner-cap or rotation assertion fails.
#[test]
fn personal_table_enforces_owner_cap_and_allows_rotate_at_full_capacity() -> Result<()> {
  let mut table: PersonalTicketTable<u64, u64> = PersonalTicketTable::default();
  let mut next = 0_u64;
  let alice = owner(1)?;
  let bob = owner(2)?;

  let mut alice_tokens = Vec::new();
  for i in 0..MAX_OWNER_TICKETS {
    let tok = table
      .issue(alice, i as u64, 50, 10, fresh_seq(&mut next))
      .ok()
      .context("owner below MAX_OWNER_TICKETS should admit")?;
    alice_tokens.push(tok);
  }
  ensure!(table.live_count(alice, 10) == MAX_OWNER_TICKETS);

  // 17th ticket for Alice is rejected as Busy.
  ensure!(table.issue(alice, 99, 50, 10, fresh_seq(&mut next)) == Err(TicketProblem::Busy));
  // Bob still has room.
  ensure!(table.issue(bob, 1, 50, 10, fresh_seq(&mut next)).is_ok());

  // Rotate succeeds even while Alice is at MAX_OWNER_TICKETS.
  let first = alice_tokens.first().context("alice has tokens")?;
  let rotated = table
    .rotate_when(
      alice,
      first,
      Some(42),
      TicketWindow {
        now: 20,
        expires: 80,
      },
      fresh_seq(&mut next),
      |_| true,
    )
    .ok()
    .flatten()
    .context("replacement token should be issued")?;
  ensure!(table.live_count(alice, 20) == MAX_OWNER_TICKETS);
  ensure!(table.read(alice, first, 20) == Err(TicketProblem::Stale));
  ensure!(table.read(alice, &rotated, 20) == Ok(&42));
  Ok(())
}

/// Verifies foreign-owner and predicate rejections leave stored state untouched.
///
/// # Errors
///
/// Returns an error if any non-interference assertion fails.
#[test]
fn personal_table_non_interference_and_predicate_rejection_preserve_state() -> Result<()> {
  let mut table: PersonalTicketTable<u64, u64> = PersonalTicketTable::default();
  let mut next = 0_u64;
  let alice = owner(1)?;
  let mallory = owner(2)?;

  let tok = table
    .issue(alice, 7, 100, 10, fresh_seq(&mut next))
    .ok()
    .context("initial issue")?;

  ensure!(table.read(mallory, &tok, 20) == Err(TicketProblem::Owner));
  ensure!(table.take(mallory, &tok, 20) == Err(TicketProblem::Owner));
  ensure!(
    table.rotate_when(
      mallory,
      &tok,
      Some(99),
      TicketWindow {
        now: 20,
        expires: 120,
      },
      fresh_seq(&mut next),
      |_| true,
    ) == Err(TicketProblem::Owner)
  );
  ensure!(
    table.rotate_when(
      alice,
      &tok,
      Some(99),
      TicketWindow {
        now: 20,
        expires: 120,
      },
      fresh_seq(&mut next),
      |val| *val == 8,
    ) == Err(TicketProblem::Stale)
  );

  // Original grant and deadline remain intact.
  ensure!(table.read(alice, &tok, 20) == Ok(&7));
  ensure!(table.deadline_of(&tok) == Some(100));
  Ok(())
}

/// Verifies `issue_derived` extends `source` only to `max(old, window.expires)`.
///
/// # Errors
///
/// Returns an error if any deadline dominance assertion fails.
#[test]
fn issue_derived_extends_source_deadline_only_when_admitted() -> Result<()> {
  let mut table: PersonalTicketTable<&'static str, u64> = PersonalTicketTable::default();
  let mut next = 0_u64;
  let alice = owner(1)?;

  let src = table
    .issue(alice, "draft", 100, 10, fresh_seq(&mut next))
    .ok()
    .context("source issue")?;

  // Shorter deadline (80 < 100) keeps 100.
  let (d1, ()) = table
    .issue_derived(
      alice,
      &src,
      TicketWindow {
        now: 20,
        expires: 80,
      },
      fresh_seq(&mut next),
      |_| Some(("form1", ())),
    )
    .ok()
    .context("first derived")?;
  ensure!(table.deadline_of(&src) == Some(100));
  ensure!(table.deadline_of(&d1) == Some(80));

  // Longer deadline (200 > 100) extends source to 200.
  let (d2, ()) = table
    .issue_derived(
      alice,
      &src,
      TicketWindow {
        now: 30,
        expires: 200,
      },
      fresh_seq(&mut next),
      |_| Some(("form2", ())),
    )
    .ok()
    .context("second derived")?;
  ensure!(table.deadline_of(&src) == Some(200));
  ensure!(table.deadline_of(&d2) == Some(200));
  Ok(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ModelCtrl {
  Page,
  Form,
  Draft { prepared: bool },
  Delete,
}

impl ModelCtrl {
  const fn lifetime(self) -> u64 {
    match self {
      Self::Page | Self::Draft { .. } => 300,
      Self::Form | Self::Delete => 120,
    }
  }

  const fn label(self) -> &'static str {
    match self {
      Self::Page => "Page",
      Self::Form => "Form",
      Self::Draft { prepared: true } => "Draft(true)",
      Self::Draft { prepared: false } => "Draft(false)",
      Self::Delete => "Delete",
    }
  }
}

#[derive(Clone, Debug)]
enum TraceOp {
  Issue {
    owner: u64,
    guild: u64,
    ctrl: ModelCtrl,
    now: u64,
  },
  Read {
    owner: u64,
    guild: u64,
    tok: u64,
    now: u64,
  },
  EditDraft {
    owner: u64,
    guild: u64,
    source: u64,
    now: u64,
  },
  Rotate {
    owner: u64,
    guild: u64,
    tok: u64,
    next: Option<ModelCtrl>,
    now: u64,
  },
  SaveDraft {
    owner: u64,
    guild: u64,
    tok: u64,
    now: u64,
  },
  Redeem {
    owner: u64,
    guild: u64,
    tok: u64,
    now: u64,
  },
}

const fn fmt_problem(p: TicketProblem) -> &'static str {
  match p {
    TicketProblem::Busy => "Busy",
    TicketProblem::Stale => "Stale",
    TicketProblem::Owner => "Owner",
  }
}

/// Executes one conformance trace operation against `table`.
///
/// # Errors
///
/// Returns an error if a test owner ID is zero.
fn run_trace_op(
  table: &mut PersonalTicketTable<(u64, ModelCtrl), u64>,
  counter: &mut u64,
  op: &TraceOp,
) -> Result<String> {
  use TraceOp::{EditDraft, Issue, Read, Redeem, Rotate, SaveDraft};

  let outcome = match *op {
    Issue {
      owner: o,
      guild: g,
      ctrl,
      now,
    } => match table.issue(
      owner(o)?,
      (g, ctrl),
      now + ctrl.lifetime(),
      now,
      fresh_seq(counter),
    ) {
      Ok(tok) => format!("Ok({tok})"),
      Err(e) => format!("Err({})", fmt_problem(e)),
    },
    Read {
      owner: o,
      guild: g,
      tok,
      now,
    } => match table.read(owner(o)?, &token(tok), now) {
      Ok((entry_g, ctrl)) if *entry_g == g => format!("Ok({})", ctrl.label()),
      Ok(_) | Err(TicketProblem::Stale) => "Err(Stale)".to_owned(),
      Err(e) => format!("Err({})", fmt_problem(e)),
    },
    EditDraft {
      owner: o,
      guild: g,
      source,
      now,
    } => match table.issue_derived(
      owner(o)?,
      &token(source),
      TicketWindow {
        now,
        expires: now + ModelCtrl::Form.lifetime(),
      },
      fresh_seq(counter),
      |(entry_g, ctrl)| match ctrl {
        ModelCtrl::Draft { .. } if *entry_g == g => Some(((*entry_g, ModelCtrl::Form), ())),
        _ => None,
      },
    ) {
      Ok((tok, ())) => format!("Ok({tok})"),
      Err(e) => format!("Err({})", fmt_problem(e)),
    },
    Rotate {
      owner: o,
      guild: g,
      tok,
      next,
      now,
    } => run_rotate_op(table, counter, (o, g), tok, next, now)?,
    SaveDraft {
      owner: o,
      guild: g,
      tok,
      now,
    } => run_save_draft_op(table, counter, o, g, tok, now)?,
    Redeem {
      owner: o,
      guild: g,
      tok,
      now,
    } => match table.rotate_when(
      owner(o)?,
      &token(tok),
      None,
      TicketWindow { now, expires: now },
      fresh_seq(counter),
      |(entry_g, _)| *entry_g == g,
    ) {
      Ok(_) => "Ok(Redeemed)".to_owned(),
      Err(e) => format!("Err({})", fmt_problem(e)),
    },
  };
  Ok(outcome)
}

/// Executes a `Rotate` step in the conformance trace.
///
/// # Errors
///
/// Returns an error if the test owner ID is zero.
fn run_rotate_op(
  table: &mut PersonalTicketTable<(u64, ModelCtrl), u64>,
  counter: &mut u64,
  (o, g): (u64, u64),
  tok: u64,
  next: Option<ModelCtrl>,
  now: u64,
) -> Result<String> {
  let expires = next.map_or(now, |c| now + c.lifetime());
  let res = table.rotate_when(
    owner(o)?,
    &token(tok),
    next.map(|c| (g, c)),
    TicketWindow { now, expires },
    fresh_seq(counter),
    |(entry_g, _)| *entry_g == g,
  );
  Ok(match res {
    Ok(Some(new_tok)) => format!("Ok(Some({new_tok}))"),
    Ok(None) => "Ok(None)".to_owned(),
    Err(e) => format!("Err({})", fmt_problem(e)),
  })
}

/// Executes a `SaveDraft` step in the conformance trace.
///
/// # Errors
///
/// Returns an error if the test owner ID is zero.
fn run_save_draft_op(
  table: &mut PersonalTicketTable<(u64, ModelCtrl), u64>,
  counter: &mut u64,
  o: u64,
  g: u64,
  tok: u64,
  now: u64,
) -> Result<String> {
  let next = ModelCtrl::Draft { prepared: false };
  let res = table.rotate_when(
    owner(o)?,
    &token(tok),
    Some((g, next)),
    TicketWindow {
      now,
      expires: now + next.lifetime(),
    },
    fresh_seq(counter),
    |(entry_g, ctrl)| *entry_g == g && matches!(ctrl, ModelCtrl::Draft { prepared: true }),
  );
  Ok(match res {
    Ok(Some(retry)) => format!("Ok({retry})"),
    Ok(None) | Err(TicketProblem::Stale) => "Err(Stale)".to_owned(),
    Err(e) => format!("Err({})", fmt_problem(e)),
  })
}

fn sample_trace() -> Vec<TraceOp> {
  use TraceOp::{EditDraft, Issue, Read, Redeem, Rotate, SaveDraft};

  vec![
    Issue {
      owner: 1,
      guild: 10,
      ctrl: ModelCtrl::Draft { prepared: true },
      now: 0,
    },
    Read {
      owner: 2,
      guild: 10,
      tok: 1,
      now: 10,
    },
    Read {
      owner: 1,
      guild: 20,
      tok: 1,
      now: 10,
    },
    Rotate {
      owner: 1,
      guild: 20,
      tok: 1,
      next: Some(ModelCtrl::Page),
      now: 10,
    },
    EditDraft {
      owner: 1,
      guild: 10,
      source: 1,
      now: 250,
    },
    SaveDraft {
      owner: 1,
      guild: 10,
      tok: 1,
      now: 310,
    },
    SaveDraft {
      owner: 1,
      guild: 10,
      tok: 3,
      now: 320,
    },
    SaveDraft {
      owner: 1,
      guild: 10,
      tok: 1,
      now: 320,
    },
    Redeem {
      owner: 1,
      guild: 10,
      tok: 2,
      now: 320,
    },
    Redeem {
      owner: 1,
      guild: 10,
      tok: 2,
      now: 321,
    },
    Issue {
      owner: 1,
      guild: 10,
      ctrl: ModelCtrl::Delete,
      now: 321,
    },
    Rotate {
      owner: 1,
      guild: 10,
      tok: 4,
      next: None,
      now: 441,
    },
  ]
}

/// Executes the deterministic stack-control trace and checks Lean-matching outcomes.
///
/// # Errors
///
/// Returns an error if any step fails or diverges from the expected trace.
#[test]
fn conformance_trace_matches_lean_specification() -> Result<()> {
  let mut table: PersonalTicketTable<(u64, ModelCtrl), u64> = PersonalTicketTable::default();
  let mut counter = 0_u64;
  let mut lines = Vec::new();

  for (idx, op) in sample_trace().iter().enumerate() {
    let outcome = run_trace_op(&mut table, &mut counter, op)?;
    let line = format!("step {idx}: {outcome}");
    println!("CONFORMANCE: {line}");
    lines.push(line);
  }

  let expected = [
    "step 0: Ok(t1)",
    "step 1: Err(Owner)",
    "step 2: Err(Stale)",
    "step 3: Err(Stale)",
    "step 4: Ok(t2)",
    "step 5: Ok(t3)",
    "step 6: Err(Stale)",
    "step 7: Err(Stale)",
    "step 8: Ok(Redeemed)",
    "step 9: Err(Stale)",
    "step 10: Ok(t4)",
    "step 11: Err(Stale)",
  ];
  ensure!(lines == expected);
  Ok(())
}

/// Owners drawn by random traces: owner 1 mostly, so its [`MAX_OWNER_TICKETS`] limit is reached.
const TRACE_OWNERS: u64 = 2;
/// Highest ticket number a random step names; most traces issue fewer, so some names are unknown.
const TRACE_TOKENS: u64 = 40;
/// Longest random trace, long enough to fill one owner's [`MAX_OWNER_TICKETS`] slots.
const TRACE_STEPS: usize = 96;

impl ModelCtrl {
  /// The control's letter in the trace format `conformance_traces --traces` reads.
  const fn code(self) -> &'static str {
    match self {
      Self::Page => "P",
      Self::Form => "F",
      Self::Draft { prepared: true } => "D1",
      Self::Draft { prepared: false } => "D0",
      Self::Delete => "X",
    }
  }
}

impl TraceOp {
  /// Encodes the step in the space-separated format `conformance_traces --traces` reads.
  fn encode(&self) -> String {
    match *self {
      Self::Issue {
        owner,
        guild,
        ctrl,
        now,
      } => format!("I {owner} {guild} {} {now}", ctrl.code()),
      Self::Read {
        owner,
        guild,
        tok,
        now,
      } => format!("R {owner} {guild} {tok} {now}"),
      Self::EditDraft {
        owner,
        guild,
        source,
        now,
      } => format!("E {owner} {guild} {source} {now}"),
      Self::Rotate {
        owner,
        guild,
        tok,
        next,
        now,
      } => format!(
        "T {owner} {guild} {tok} {} {now}",
        next.map_or("N", ModelCtrl::code)
      ),
      Self::SaveDraft {
        owner,
        guild,
        tok,
        now,
      } => format!("S {owner} {guild} {tok} {now}"),
      Self::Redeem {
        owner,
        guild,
        tok,
        now,
      } => format!("D {owner} {guild} {tok} {now}"),
    }
  }
}

fn ctrl_strategy() -> impl Strategy<Value = ModelCtrl> {
  prop_oneof![
    Just(ModelCtrl::Page),
    Just(ModelCtrl::Form),
    Just(ModelCtrl::Draft { prepared: true }),
    Just(ModelCtrl::Draft { prepared: false }),
    Just(ModelCtrl::Delete),
  ]
}

/// One step at time zero; [`trace_strategy`] then spaces the steps out in increasing time.
fn step_strategy() -> impl Strategy<Value = TraceOp> {
  let who = (
    prop_oneof![3 => Just(1), 1 => 2..=TRACE_OWNERS],
    prop_oneof![3 => Just(10_u64), 1 => Just(11)],
  );
  let tok = 0..=TRACE_TOKENS;
  prop_oneof![
    6 => (who.clone(), ctrl_strategy()).prop_map(|((owner, guild), ctrl)| TraceOp::Issue {
      owner,
      guild,
      ctrl,
      now: 0,
    }),
    1 => (who.clone(), tok.clone()).prop_map(|((owner, guild), tok)| TraceOp::Read {
      owner,
      guild,
      tok,
      now: 0,
    }),
    2 => (who.clone(), tok.clone()).prop_map(|((owner, guild), source)| TraceOp::EditDraft {
      owner,
      guild,
      source,
      now: 0,
    }),
    2 => (who.clone(), tok.clone(), proptest::option::of(ctrl_strategy())).prop_map(
      |((owner, guild), tok, next)| TraceOp::Rotate {
        owner,
        guild,
        tok,
        next,
        now: 0,
      }
    ),
    2 => (who.clone(), tok.clone()).prop_map(|((owner, guild), tok)| TraceOp::SaveDraft {
      owner,
      guild,
      tok,
      now: 0,
    }),
    1 => (who, tok).prop_map(|((owner, guild), tok)| TraceOp::Redeem {
      owner,
      guild,
      tok,
      now: 0,
    }),
  ]
}

/// Random traces whose clock never runs backwards, as [`tokio::time::Instant`] cannot.
///
/// Most steps follow within seconds so controls pile up; occasional long gaps let them expire.
fn trace_strategy() -> impl Strategy<Value = Vec<TraceOp>> {
  let gap = prop_oneof![20 => 0..=5_u64, 1 => 100..=400_u64];
  proptest::collection::vec((step_strategy(), gap), 1..=TRACE_STEPS).prop_map(|steps| {
    let mut now = 0;
    steps
      .into_iter()
      .map(|(mut op, gap)| {
        now += gap;
        op.set_now(now);
        op
      })
      .collect()
  })
}

impl TraceOp {
  /// The time at which the step runs.
  const fn now(&self) -> u64 {
    match *self {
      Self::Issue { now, .. }
      | Self::Read { now, .. }
      | Self::EditDraft { now, .. }
      | Self::Rotate { now, .. }
      | Self::SaveDraft { now, .. }
      | Self::Redeem { now, .. } => now,
    }
  }

  /// Moves the step to time `at`.
  const fn set_now(&mut self, at: u64) {
    match self {
      Self::Issue { now, .. }
      | Self::Read { now, .. }
      | Self::EditDraft { now, .. }
      | Self::Rotate { now, .. }
      | Self::SaveDraft { now, .. }
      | Self::Redeem { now, .. } => *now = at,
    }
  }
}

/// Runs random traces against the Rust table and prints each with its outcomes.
///
/// `botge-dev proofs core` replays every printed trace through the Lean specification
/// (`lake exe conformance_traces --traces`) and requires identical outcomes. The Rust side also
/// checks after every step that no owner holds more than [`MAX_OWNER_TICKETS`] live controls.
/// `PROPTEST_CASES` and `PROPTEST_RNG_SEED` choose how many traces run and reproduce a run.
///
/// # Errors
///
/// Returns an error describing the smallest trace that breaks the per-owner limit.
#[test]
fn conformance_random_traces_match_lean_specification() -> Result<()> {
  let mut runner = TestRunner::new(Config {
    failure_persistence: None,
    ..Config::default()
  });
  runner
    .run(&trace_strategy(), |trace| {
      let mut table: PersonalTicketTable<(u64, ModelCtrl), u64> = PersonalTicketTable::default();
      let mut counter = 0_u64;
      let mut outcomes = Vec::with_capacity(trace.len());
      for op in &trace {
        let outcome = run_trace_op(&mut table, &mut counter, op)
          .map_err(|error| TestCaseError::fail(error.to_string()))?;
        outcomes.push(outcome);
        for id in 1..=TRACE_OWNERS {
          let holder = owner(id).map_err(|error| TestCaseError::fail(error.to_string()))?;
          prop_assert!(table.live_count(holder, op.now()) <= MAX_OWNER_TICKETS);
        }
      }
      let steps: Vec<String> = trace.iter().map(TraceOp::encode).collect();
      println!(
        "RANDOM-TRACE: {} => {}",
        steps.join(","),
        outcomes.join(";")
      );
      Ok(())
    })
    .map_err(|failure| anyhow::anyhow!("{failure}"))
}

/// A taken grant can be put back under its token and deadline once, and not after it expires.
///
/// # Errors
///
/// Returns an error if any assertion fails.
#[test]
fn personal_table_puts_back_a_taken_grant_until_it_expires() -> Result<()> {
  let mut table: PersonalTicketTable<u64, u64> = PersonalTicketTable::default();
  let mut next = 0_u64;
  let alice = owner(1)?;
  let tok = table
    .issue(alice, 7, 100, 10, fresh_seq(&mut next))
    .ok()
    .context("initial issue")?;

  ensure!(table.take(alice, &tok, 20) == Ok((7, 100)));
  // While it is out, nobody can take or read it again.
  ensure!(table.take(alice, &tok, 21) == Err(TicketProblem::Stale));
  ensure!(table.read(alice, &tok, 21) == Err(TicketProblem::Stale));
  table.put_back(alice, &tok, 7, 100, 30);
  ensure!(table.deadline_of(&tok) == Some(100));
  ensure!(table.take(alice, &tok, 40) == Ok((7, 100)));
  table.put_back(alice, &tok, 7, 100, 100);
  ensure!(table.deadline_of(&tok).is_none());

  // A slot taken while the grant was out keeps the owner's limit: the grant is dropped.
  let tok = table
    .issue(alice, 8, 200, 110, fresh_seq(&mut next))
    .ok()
    .context("second issue")?;
  ensure!(table.take(alice, &tok, 120) == Ok((8, 200)));
  for _ in 0..MAX_OWNER_TICKETS {
    ensure!(
      table
        .issue(alice, 9, 200, 120, fresh_seq(&mut next))
        .is_ok()
    );
  }
  table.put_back(alice, &tok, 8, 200, 130);
  ensure!(table.deadline_of(&tok).is_none());
  ensure!(table.live_count(alice, 130) == MAX_OWNER_TICKETS);
  Ok(())
}
