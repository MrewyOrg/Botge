//! `ratatui` layout and rendering for `botge-tui` (zero Guess game, zero compose).

use ratatui::{
  Frame,
  layout::{Constraint, Direction, Layout, Rect},
  style::{Color, Modifier, Style},
  text::{Line, Span},
  widgets::{Block, Borders, Clear, List, ListItem, Paragraph, Tabs, Wrap},
};

use crate::{
  graphics::HalfBlockGrid,
  state::{AppState, AuthStatus, CatalogTab, InputTarget, Modal, PendingNav, Section, WatchStatus},
  wire::{CatalogEdit, CatalogEmote, MAX_BATCH_EMOTES},
};

/// Computed layout regions returned to the runtime for Kitty/Sixel overlay placement.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct UiLayout {
  /// Inner terminal rectangle where an emote preview image should be rendered.
  pub preview_rect: Option<Rect>,
}

/// Primary accent color used for titles, tabs, and highlights.
const ACCENT: Color = Color::Cyan;
/// Warning/dirty indicator color.
const WARN: Color = Color::Yellow;
/// Error color.
const ERR: Color = Color::Red;
/// Success/live color.
const OK: Color = Color::Green;
/// Muted secondary text color.
const MUTED: Color = Color::DarkGray;

/// Truncates a string to at most `max_chars` Unicode scalar values without slicing UTF-8 bytes.
fn truncate_chars(text: &str, max_chars: usize) -> String {
  if max_chars == 0 {
    return String::new();
  }
  let mut iter = text.chars();
  let mut out = String::new();
  for _ in 0..max_chars {
    let Some(ch) = iter.next() else {
      return out;
    };
    out.push(ch);
  }
  if iter.next().is_some() {
    out.pop();
    out.push('…');
  }
  out
}

/// Renders the full TUI frame and returns overlay layout coordinates.
pub fn render(
  frame: &mut Frame<'_>,
  state: &AppState,
  preview: Option<&HalfBlockGrid>,
) -> UiLayout {
  let area = frame.area();
  let mut layout = UiLayout::default();

  let chunks = Layout::default()
    .direction(Direction::Vertical)
    .constraints([
      Constraint::Length(3),
      Constraint::Min(5),
      Constraint::Length(2),
    ])
    .split(area);

  let header_area = chunks.first().copied().unwrap_or(area);
  let body_area = chunks.get(1).copied().unwrap_or(area);
  let footer_area = chunks.get(2).copied().unwrap_or(area);

  render_header(frame, header_area, state);

  if matches!(state.auth, AuthStatus::SignedIn) {
    match state.section {
      Section::Catalog => {
        layout.preview_rect = render_catalog(frame, body_area, state, preview);
      }
      Section::Settings => render_settings(frame, body_area, state),
      Section::History => render_history(frame, body_area, state),
    }
  } else {
    render_auth(frame, body_area, state);
  }

  render_footer(frame, footer_area, state);
  render_modal(frame, area, state);
  layout
}

/// Draws the top header bar with active server, watch status, and section pills.
fn render_header(frame: &mut Frame<'_>, area: Rect, state: &AppState) {
  let guild_name = state
    .active_guild()
    .map_or("No server selected", |guild| guild.name.as_str());
  let admin_badge = if state.is_admin() { " [Admin]" } else { "" };
  let watch_span = match &state.watch_status {
    WatchStatus::Idle => Span::styled("○ Idle", Style::default().fg(MUTED)),
    WatchStatus::Connecting => Span::styled("◌ Connecting", Style::default().fg(WARN)),
    WatchStatus::Live => Span::styled("● Live", Style::default().fg(OK)),
    WatchStatus::Disconnected(_) => Span::styled("○ Reconnecting", Style::default().fg(WARN)),
    WatchStatus::Stopped(_) => Span::styled("○ Stopped", Style::default().fg(MUTED)),
  };
  let dirty = if state.settings.dirty {
    Span::styled(
      " [UNSAVED]",
      Style::default().fg(WARN).add_modifier(Modifier::BOLD),
    )
  } else {
    Span::raw("")
  };
  let line = Line::from(vec![
    Span::styled(
      " Botge TUI ",
      Style::default().fg(ACCENT).add_modifier(Modifier::BOLD),
    ),
    Span::raw("│ "),
    Span::styled(
      format!("{}{admin_badge}", truncate_chars(guild_name, 32)),
      Style::default().add_modifier(Modifier::BOLD),
    ),
    Span::raw(" │ "),
    watch_span,
    dirty,
  ]);
  let block = Block::default().borders(Borders::ALL).title(format!(
    " {} │ s:Settings  h:History  g:Server  p:Prefs  ?:Help ",
    match state.section {
      Section::Catalog => "Catalog",
      Section::Settings => "Settings",
      Section::History => "History",
    }
  ));
  frame.render_widget(Paragraph::new(line).block(block), area);
}

/// Draws the sign-in screen when unauthenticated or expired.
fn render_auth(frame: &mut Frame<'_>, area: Rect, state: &AppState) {
  let mut lines = vec![
    Line::from(Span::styled(
      "Sign in with Discord",
      Style::default().fg(ACCENT).add_modifier(Modifier::BOLD),
    )),
    Line::from(""),
  ];
  match &state.auth {
    AuthStatus::SignedOut => {
      lines.push(Line::from("  [Enter] Open browser for OAuth2 PKCE login"));
      lines.push(Line::from("  [h]     Headless / SSH login (prints URL)"));
      lines.push(Line::from("  [p]     Paste callback redirect URL"));
    }
    AuthStatus::SigningIn(url) => {
      lines.push(Line::from("  Waiting for OAuth callback…"));
      lines.push(Line::from(format!("  URL: {url}")));
      lines.push(Line::from("  [p] Paste redirect URL manually"));
    }
    AuthStatus::Expired(msg) => {
      lines.push(Line::from(Span::styled(
        format!("  {msg}"),
        Style::default().fg(ERR),
      )));
      lines.push(Line::from("  [Enter] Sign in again"));
    }
    AuthStatus::SignedIn => {}
  }
  lines.push(Line::from(""));
  lines.push(Line::from(Span::styled(
    format!("  Token store: {} │ [q] Quit", state.token_backend),
    Style::default().fg(MUTED),
  )));
  let block = Block::default().borders(Borders::ALL).title(" Auth ");
  frame.render_widget(
    Paragraph::new(lines)
      .block(block)
      .wrap(Wrap { trim: false }),
    area,
  );
}

/// Draws the catalog tabs, filter bar, emote list, and preview pane.
fn render_catalog(
  frame: &mut Frame<'_>,
  area: Rect,
  state: &AppState,
  preview: Option<&HalfBlockGrid>,
) -> Option<Rect> {
  let vertical = Layout::default()
    .direction(Direction::Vertical)
    .constraints([
      Constraint::Length(3),
      Constraint::Length(3),
      Constraint::Min(4),
    ])
    .split(area);
  let tabs_area = vertical.first().copied().unwrap_or(area);
  let filter_area = vertical.get(1).copied().unwrap_or(area);
  let content_area = vertical.get(2).copied().unwrap_or(area);

  let titles = [
    CatalogTab::Server.label(),
    CatalogTab::AddedOnly.label(),
    CatalogTab::Trending.label(),
    CatalogTab::Top.label(),
  ];
  let tab_idx = match state.catalog_tab {
    CatalogTab::Server => 0,
    CatalogTab::AddedOnly => 1,
    CatalogTab::Trending => 2,
    CatalogTab::Top => 3,
  };
  let tabs = Tabs::new(titles)
    .block(Block::default().borders(Borders::ALL).title(" Tabs "))
    .select(tab_idx)
    .highlight_style(Style::default().fg(ACCENT).add_modifier(Modifier::BOLD));
  frame.render_widget(tabs, tabs_area);

  let page_info = if state.catalog_tab.discovery_mode().is_some() {
    format!(
      " │ Page {}/{} ([/])",
      state.discovery_page, state.discovery_page_count
    )
  } else {
    String::new()
  };
  let filter_text = format!(
    "/: \"{}\" │ t: [{}] │ m: {} │ o: {} │ Selected: {}/{MAX_BATCH_EMOTES}{page_info}",
    truncate_chars(&state.filter.query, 18),
    truncate_chars(&state.filter.tags_input, 16),
    state.filter.motion.label(),
    state.filter.overlay.label(),
    state.selected_ids().len()
  );
  frame.render_widget(
    Paragraph::new(filter_text).block(Block::default().borders(Borders::ALL).title(" Filters ")),
    filter_area,
  );

  let is_wide = content_area.width >= 80;
  let split = Layout::default()
    .direction(if is_wide {
      Direction::Horizontal
    } else {
      Direction::Vertical
    })
    .constraints([Constraint::Percentage(55), Constraint::Percentage(45)])
    .split(content_area);
  let list_area = split.first().copied().unwrap_or(content_area);
  let preview_area = split.get(1).copied().unwrap_or(content_area);

  render_emote_list(frame, list_area, state);
  render_preview_pane(frame, preview_area, state, preview)
}

/// Draws the filtered catalog list with multi-select markers and badges.
fn render_emote_list(frame: &mut Frame<'_>, area: Rect, state: &AppState) {
  let emotes = state.visible_emotes();
  let items: Vec<ListItem<'_>> = if emotes.is_empty() {
    vec![ListItem::new(Span::styled(
      "  No emotes match the current filters.",
      Style::default().fg(MUTED),
    ))]
  } else {
    emotes
      .iter()
      .enumerate()
      .map(|(idx, emote)| format_emote_row(idx, emote, state))
      .collect()
  };
  let title = if state.can_manage_emotes {
    " Emotes (a:add d:remove Space:select A/D:batch) "
  } else {
    " Emotes (read-only) "
  };
  frame.render_widget(
    List::new(items).block(Block::default().borders(Borders::ALL).title(title)),
    area,
  );
}

/// Formats a single catalog list row with selection and metadata badges.
fn format_emote_row<'a>(idx: usize, emote: &CatalogEmote, state: &AppState) -> ListItem<'a> {
  let cursor = if idx == state.catalog_cursor {
    "▸ "
  } else {
    "  "
  };
  let selected = emote
    .seven_tv_id
    .as_deref()
    .is_some_and(|id| state.is_selected(id));
  let check = if selected { "[x] " } else { "[ ] " };
  let badges = format!(
    "{}{}{}",
    if emote.animated { " [ANIM]" } else { "" },
    if emote.overlaying { " [OVL]" } else { "" },
    if emote.added { " [ADD]" } else { "" }
  );
  let style = if idx == state.catalog_cursor {
    Style::default().fg(ACCENT).add_modifier(Modifier::BOLD)
  } else {
    Style::default()
  };
  ListItem::new(Line::from(vec![
    Span::styled(format!("{cursor}{check}"), style),
    Span::styled(truncate_chars(&emote.name, 28), style),
    Span::styled(badges, Style::default().fg(MUTED)),
  ]))
}

/// Draws the selected emote preview image (half-block or placeholder) and metadata.
fn render_preview_pane(
  frame: &mut Frame<'_>,
  area: Rect,
  state: &AppState,
  preview: Option<&HalfBlockGrid>,
) -> Option<Rect> {
  let block = Block::default()
    .borders(Borders::ALL)
    .title(format!(" Preview ({}) ", state.graphics_protocol.label()));
  let inner = block.inner(area);
  frame.render_widget(block, area);

  let Some(emote) = state.selected_emote() else {
    frame.render_widget(
      Paragraph::new("Select an emote to preview.").style(Style::default().fg(MUTED)),
      inner,
    );
    return None;
  };
  let split = Layout::default()
    .direction(Direction::Vertical)
    .constraints([Constraint::Min(3), Constraint::Length(5)])
    .split(inner);
  let img_area = split.first().copied().unwrap_or(inner);
  let meta_area = split.get(1).copied().unwrap_or(inner);

  if let Some(grid) = preview {
    paint_halfblocks(frame, img_area, grid);
  } else {
    frame.render_widget(
      Paragraph::new("[preview area]").style(Style::default().fg(MUTED)),
      img_area,
    );
  }

  let tags = if emote.tags.is_empty() {
    "none".to_owned()
  } else {
    truncate_chars(&emote.tags.join(", "), 40)
  };
  let meta = vec![
    Line::from(Span::styled(
      truncate_chars(&emote.name, 36),
      Style::default().add_modifier(Modifier::BOLD),
    )),
    Line::from(format!(
      "ID: {}",
      emote.seven_tv_id.as_deref().unwrap_or("n/a")
    )),
    Line::from(format!("Tags: {tags}")),
    Line::from(format!(
      "Animated: {} │ Overlay: {} │ Added: {}",
      yes_no(emote.animated),
      yes_no(emote.overlaying),
      yes_no(emote.added)
    )),
  ];
  frame.render_widget(Paragraph::new(meta).wrap(Wrap { trim: true }), meta_area);
  Some(img_area)
}

/// Paints a [`HalfBlockGrid`] into the `ratatui` buffer using upper half-block glyphs (`▀`).
fn paint_halfblocks(frame: &mut Frame<'_>, area: Rect, grid: &HalfBlockGrid) {
  let buf = frame.buffer_mut();
  let draw_cols = usize::from(area.width.min(grid.cols));
  let draw_rows = usize::from(area.height.min(grid.rows));
  let stride = usize::from(grid.cols);
  for row in 0..draw_rows {
    for col in 0..draw_cols {
      let Some(cell_data) = grid.cells.get(row * stride + col) else {
        continue;
      };
      let x = area.x.saturating_add(u16::try_from(col).unwrap_or(0));
      let y = area.y.saturating_add(u16::try_from(row).unwrap_or(0));
      if let Some(target) = buf.cell_mut((x, y)) {
        target
          .set_symbol("▀")
          .set_fg(Color::Rgb(
            cell_data.top.0,
            cell_data.top.1,
            cell_data.top.2,
          ))
          .set_bg(Color::Rgb(
            cell_data.bottom.0,
            cell_data.bottom.1,
            cell_data.bottom.2,
          ));
      }
    }
  }
}

/// Draws personal border and administrator server settings.
fn render_settings(frame: &mut Frame<'_>, area: Rect, state: &AppState) {
  let border_label = if state.settings.border_hex.is_empty() {
    "(none)".to_owned()
  } else {
    format!("#{}", state.settings.border_hex)
  };
  let mut lines = vec![
    Line::from(Span::styled(
      "Personal Settings",
      Style::default().fg(ACCENT).add_modifier(Modifier::BOLD),
    )),
    Line::from(format!(
      "  [b] Border hex color: {border_label}  ([x] Clear)"
    )),
    Line::from(""),
  ];
  if state.is_admin() {
    let channel_name = state
      .settings
      .voice
      .channel_id
      .as_deref()
      .and_then(|id| state.settings.channels.iter().find(|ch| ch.id == id))
      .map_or("(none)", |ch| ch.name.as_str());
    let emoji = state
      .settings
      .voice
      .status_emoji
      .as_deref()
      .unwrap_or("(none)");
    let set_id = state
      .settings
      .emotes
      .seven_tv_set
      .as_deref()
      .unwrap_or("(none)");
    lines.push(Line::from(Span::styled(
      "Server Settings (Admin)",
      Style::default().fg(ACCENT).add_modifier(Modifier::BOLD),
    )));
    lines.push(Line::from(format!("  [v] Voice channel: {channel_name}")));
    lines.push(Line::from(format!(
      "  [e] Voice status enabled: {}",
      yes_no(state.settings.voice.status_enabled)
    )));
    lines.push(Line::from(format!("  [i] Voice status emoji: {emoji}")));
    lines.push(Line::from(format!("  [u] 7TV emote set ID: {set_id}")));
    lines.push(Line::from(format!(
      "  [a] Allow everyone to manage emotes: {}",
      yes_no(state.settings.emotes.allow_everyone)
    )));
    lines.push(Line::from(format!(
      "      Allowed manager roles: {} configured",
      state.settings.emotes.allowed_roles.len()
    )));
  } else {
    lines.push(Line::from(Span::styled(
      "  Server voice and emote policy settings require Administrator access.",
      Style::default().fg(MUTED),
    )));
  }
  lines.push(Line::from(""));
  lines.push(Line::from(format!(
    "  [w] Save changes ({}) │ [Esc/c] Back to Catalog",
    if state.settings.dirty {
      "unsaved edits"
    } else {
      "clean"
    }
  )));
  let block = Block::default().borders(Borders::ALL).title(" Settings ");
  frame.render_widget(
    Paragraph::new(lines)
      .block(block)
      .wrap(Wrap { trim: false }),
    area,
  );
}

/// Draws the catalog revision history list and restore diff preview.
fn render_history(frame: &mut Frame<'_>, area: Rect, state: &AppState) {
  let split = Layout::default()
    .direction(Direction::Horizontal)
    .constraints([Constraint::Percentage(52), Constraint::Percentage(48)])
    .split(area);
  let list_area = split.first().copied().unwrap_or(area);
  let diff_area = split.get(1).copied().unwrap_or(area);

  let items: Vec<ListItem<'_>> = state.history.as_ref().map_or_else(
    || vec![ListItem::new("  Loading history…")],
    |history| {
      history
        .revisions
        .iter()
        .enumerate()
        .map(|(idx, rev)| {
          let prefix = if idx == state.history_cursor {
            "▸ "
          } else {
            "  "
          };
          let edit = match &rev.edit {
            CatalogEdit::Baseline => "Baseline".to_owned(),
            CatalogEdit::Added { name, .. } => format!("+ {name}"),
            CatalogEdit::Removed { name, .. } => format!("- {name}"),
            CatalogEdit::Settings => "Settings updated".to_owned(),
            CatalogEdit::Restored { revision } => format!("Restored r{revision}"),
            CatalogEdit::Unknown => "Catalog updated".to_owned(),
          };
          let style = if idx == state.history_cursor {
            Style::default().fg(ACCENT).add_modifier(Modifier::BOLD)
          } else {
            Style::default()
          };
          ListItem::new(Span::styled(
            format!("{prefix}r{} │ {edit}", rev.revision),
            style,
          ))
        })
        .collect()
    },
  );
  frame.render_widget(
    List::new(items).block(
      Block::default()
        .borders(Borders::ALL)
        .title(" Revisions (Enter:preview R:restore) "),
    ),
    list_area,
  );

  let preview_lines = state.restore_preview.as_ref().map_or_else(
    || vec![Line::from("Select a revision and press Enter to preview.")],
    |preview| {
      vec![
        Line::from(format!(
          "Restore r{} (current r{})",
          preview.target_revision, preview.current_revision
        )),
        Line::from(format!("Added: {}", join_or_none(&preview.added))),
        Line::from(format!("Removed: {}", join_or_none(&preview.removed))),
        Line::from(format!("Updated: {}", join_or_none(&preview.updated))),
        Line::from(format!("Order changed: {}", yes_no(preview.order_changed))),
      ]
    },
  );
  frame.render_widget(
    Paragraph::new(preview_lines)
      .block(
        Block::default()
          .borders(Borders::ALL)
          .title(" Restore Preview "),
      )
      .wrap(Wrap { trim: false }),
    diff_area,
  );
}

/// Draws the footer showing active text input or status/toast messages.
fn render_footer(frame: &mut Frame<'_>, area: Rect, state: &AppState) {
  let (label, content, color) = if state.input_target == InputTarget::None {
    let fg = if state.status_is_error {
      ERR
    } else {
      Color::White
    };
    ("Status", state.status_message.clone(), fg)
  } else {
    let field = match state.input_target {
      InputTarget::Search => "Search",
      InputTarget::Tags => "Tags (comma-separated)",
      InputTarget::BorderHex => "Border hex (#RRGGBB or blank)",
      InputTarget::StatusEmoji => "Voice status emoji",
      InputTarget::SevenTvSet => "7TV set ID",
      InputTarget::PasteCallback => "Paste callback URL",
      InputTarget::None => "",
    };
    (
      field,
      format!("{}█ (Enter:apply Esc:cancel)", state.input_buffer),
      ACCENT,
    )
  };
  let text = Line::from(vec![
    Span::styled(format!(" {label}: "), Style::default().fg(ACCENT)),
    Span::styled(content, Style::default().fg(color)),
  ]);
  frame.render_widget(Paragraph::new(text).wrap(Wrap { trim: true }), area);
}

/// Renders whichever overlay modal is currently open.
fn render_modal(frame: &mut Frame<'_>, area: Rect, state: &AppState) {
  if state.modal == Modal::None {
    return;
  }
  let popup = centered_rect(area, 64, 14);
  frame.render_widget(Clear, popup);
  match &state.modal {
    Modal::GuildSwitcher => render_guild_modal(frame, popup, state),
    Modal::Help => render_help_modal(frame, popup),
    Modal::Preferences => render_prefs_modal(frame, popup, state),
    Modal::DirtyGuard(pending) => render_dirty_modal(frame, popup, pending),
    Modal::ConfirmRestore {
      revision,
      expected_revision,
    } => {
      let lines = vec![
        Line::from(format!(
          "Restore revision r{revision} (current r{expected_revision})?"
        )),
        Line::from(""),
        Line::from("  [y/Enter] Restore   [n/Esc] Cancel"),
      ];
      frame.render_widget(
        Paragraph::new(lines).block(
          Block::default()
            .borders(Borders::ALL)
            .title(" Confirm Restore "),
        ),
        popup,
      );
    }
    Modal::BatchResult { action, results } => {
      let mut lines = vec![Line::from(format!("Batch {action:?} results:"))];
      for item in results {
        let mark = if item.ok { "OK" } else { "ERR" };
        lines.push(Line::from(format!(
          "  [{mark}] {}: {}",
          item.emote_id, item.message
        )));
      }
      frame.render_widget(
        Paragraph::new(lines).block(
          Block::default()
            .borders(Borders::ALL)
            .title(" Batch Results "),
        ),
        popup,
      );
    }
    Modal::None => {}
  }
}

/// Renders the server picker modal.
fn render_guild_modal(frame: &mut Frame<'_>, popup: Rect, state: &AppState) {
  let items: Vec<ListItem<'_>> = state
    .guilds
    .iter()
    .enumerate()
    .map(|(idx, guild)| {
      let cursor = if idx == state.guild_cursor {
        "▸ "
      } else {
        "  "
      };
      let admin = if guild.administrator { " [Admin]" } else { "" };
      ListItem::new(format!("{cursor}{}{admin}", guild.name))
    })
    .collect();
  frame.render_widget(
    List::new(items).block(
      Block::default()
        .borders(Borders::ALL)
        .title(" Switch Server (Enter/Esc) "),
    ),
    popup,
  );
}

/// Renders the keyboard shortcuts help overlay.
fn render_help_modal(frame: &mut Frame<'_>, popup: Rect) {
  let lines = vec![
    Line::from("  1-4      Switch catalog tabs"),
    Line::from("  j/k      Move cursor"),
    Line::from("  /  t     Search / Tag filter"),
    Line::from("  m  o     Cycle motion / overlay filter"),
    Line::from("  [  ]     Previous / Next 7TV page"),
    Line::from("  a  d     Add / Remove emote"),
    Line::from("  Space    Toggle batch select (max 12)"),
    Line::from("  A  D     Batch add / remove"),
    Line::from("  s  h  g  Settings / History / Server"),
    Line::from("  p  q     Prefs / Quit"),
  ];
  frame.render_widget(
    Paragraph::new(lines).block(Block::default().borders(Borders::ALL).title(" Help (?) ")),
    popup,
  );
}

/// Renders graphics, animation, cache clear, and sign-out preferences.
fn render_prefs_modal(frame: &mut Frame<'_>, popup: Rect, state: &AppState) {
  let lines = vec![
    Line::from(format!(
      "  [g] Graphics mode: {:?} ({})",
      state.graphics_pref,
      state.graphics_protocol.label()
    )),
    Line::from(format!("  [a] Animations: {}", yes_no(state.animations))),
    Line::from(format!("  [c] Clear cache ({} bytes)", state.cache_bytes)),
    Line::from(format!("  [o] Sign out ({})", state.token_backend)),
    Line::from("  [Esc] Close"),
  ];
  frame.render_widget(
    Paragraph::new(lines).block(
      Block::default()
        .borders(Borders::ALL)
        .title(" Preferences "),
    ),
    popup,
  );
}

/// Renders the unsaved-changes confirmation modal.
fn render_dirty_modal(frame: &mut Frame<'_>, popup: Rect, pending: &PendingNav) {
  let target = match pending {
    PendingNav::Quit => "quit",
    PendingNav::Section(_) => "leave Settings",
    PendingNav::Guild(_) => "switch server",
  };
  let lines = vec![
    Line::from(format!("You have unsaved edits. Save before you {target}?")),
    Line::from(""),
    Line::from("  [s] Save and continue   [d] Discard   [c/Esc] Cancel"),
  ];
  frame.render_widget(
    Paragraph::new(lines).block(
      Block::default()
        .borders(Borders::ALL)
        .title(" Unsaved Changes "),
    ),
    popup,
  );
}

/// Computes a centered rectangle capped to the available terminal area.
fn centered_rect(area: Rect, width: u16, height: u16) -> Rect {
  let w = width.min(area.width.saturating_sub(2)).max(10);
  let h = height.min(area.height.saturating_sub(2)).max(5);
  let x = area.x.saturating_add(area.width.saturating_sub(w) / 2);
  let y = area.y.saturating_add(area.height.saturating_sub(h) / 2);
  Rect::new(x, y, w, h)
}

/// Formats a boolean as `Yes` or `No`.
const fn yes_no(flag: bool) -> &'static str {
  if flag { "Yes" } else { "No" }
}

/// Joins string items with commas or returns `none`.
fn join_or_none(items: &[String]) -> String {
  if items.is_empty() {
    "none".to_owned()
  } else {
    items.join(", ")
  }
}

#[cfg(test)]
mod tests;
