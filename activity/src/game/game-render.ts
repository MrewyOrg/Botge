/* Paints the guessing game page from a room state. */

import { requireValue } from '../validation.ts';
import { type GamePhase, type GameState, limitedGuess } from './game-state.ts';

/** Blur at the start of a round, in pixels on the displayed image. */
const START_BLUR_PX = 28 as const;
/** Blur left when the round timer ends. */
const END_BLUR_PX = 3 as const;
const WRONG_FLASH_MS = 400 as const;
/** Guess length allowed when a round state carries no hint. */
const DEFAULT_GUESS_LENGTH = 100 as const;
/** Devices whose text input opens an on-screen keyboard; matches the top bar's touch padding. */
const TOUCH_SCREEN = '(hover: none) and (pointer: coarse)' as const;
/** Space left between the top bar and the stage when a match scrolls it into view. */
const REVEAL_GAP_PX = 8 as const;

/** What the page needs in order to paint a room. */
type RendererOptions = {
  /** Resolves a player ID to a display name from the participant list. */
  readonly playerName: (id: string) => string | undefined;
  /** The local player's ID, once the room connection has resolved. */
  readonly selfId: () => string | undefined;
  /** URL for an image token, or `undefined` until the connection has resolved. */
  readonly imageSource: (token: string) => string | undefined;
  readonly onPlaying?: (playing: boolean) => void;
};

function element(selector: string): HTMLElement {
  return requireValue(document.querySelector<HTMLElement>(selector), `Missing ${selector}.`);
}

/**
 * Blur for a round with `remainingMs` left of `roundMs`.
 *
 * @param remainingMs - Time left in the round.
 * @param roundMs - Length of the round.
 * @returns Pixels between {@link START_BLUR_PX} at the start and {@link END_BLUR_PX} at the end.
 */
export function blurAt(remainingMs: number, roundMs: number): number {
  const left = roundMs <= 0 ? 0 : Math.min(1, Math.max(0, remainingMs / roundMs));
  return END_BLUR_PX + (START_BLUR_PX - END_BLUR_PX) * left;
}

/**
 * Name shown for a player.
 *
 * @param id - Player ID from the room state.
 * @param selfId - The local player's ID, when the connection knows it.
 * @param playerName - Resolves a player ID to a display name from the participant list.
 * @returns "You", the participant name, or a short fallback from the ID.
 */
export function playerLabel(
  id: string,
  selfId: string | undefined,
  playerName: (id: string) => string | undefined
): string {
  if (id === selfId) return 'You';
  return playerName(id) ?? `Player ${id.slice(-4)}`;
}

/**
 * Status sentence for one room state.
 *
 * @param state - The room as every player sees it.
 * @param label - Display name for a player ID, including the local player as "You".
 * @returns The sentence shown in the status line.
 */
export function describeState(state: GameState, label: (id: string) => string): string {
  if (state.phase === 'lobby')
    return (
      state.notice
      ?? (state.players.length === 1 ?
        'You are the only player here. Start whenever you like.'
      : `${state.players.length} players are here. Anyone can start.`)
    );
  if (state.phase === 'loading') return 'Picking emotes…';
  if (state.phase === 'ready') return 'Get ready…';
  if (state.phase === 'round') return 'Type the name of this emote.';
  if (state.phase === 'reveal') {
    const answer = state.answer ?? '';
    if (state.winner === undefined) return `Time is up. It was ${answer}.`;
    const who = label(state.winner);
    const verb = who === 'You' ? 'You got it' : `${who} got it`;
    return `${verb}: ${answer} (+${state.points ?? 0}).`;
  }
  const [first, second] = state.players;
  if (first === undefined || first.score === 0) return 'Match over. Nobody scored.';
  if (second?.score === first.score) return 'Match over. It is a tie.';
  const who = label(first.id);
  return who === 'You' ? 'Match over. You win.' : `Match over. ${who} wins.`;
}

/**
 * Paints room states into the game page.
 *
 * @param options - Name lookup and the open connection's image URL.
 * @returns Painting controls the connection and the page events call.
 * @throws `Error` if required game markup is missing.
 */
export function createGameRenderer(options: RendererOptions): {
  /** Measures the height below the top bar that the stage may fill during a match. */
  readonly fit: () => void;
  /** Scrolls the stage to just below the top bar while a match runs. */
  readonly reveal: () => void;
  /**
   * Brings the start button to the middle of the screen once it shows, or a running match's
   * stage just below the top bar.
   */
  readonly showPage: () => void;
  /** Paints the room state on screen, or does nothing when none is. */
  readonly draw: () => void;
  /**
   * Stores a room state and paints it.
   * @param state - The room as every player sees it.
   */
  readonly show: (state: GameState) => void;
  /** Flashes the guess field after a rejected guess. */
  readonly flashWrong: () => void;
  /**
   * Shows a room error without clearing the board.
   * @param message - The reason the room gave.
   */
  readonly showError: (message: string) => void;
  /**
   * Returns the page to an idle reconnect button.
   * @param feedback - Status text that explains why the room is idle.
   */
  readonly clear: (feedback: string) => void;
  /** Hides the form and the start button while an automatic reconnect waits. */
  readonly showReconnecting: () => void;
  /**
   * Hides the start button and, on a first join, says the page is joining.
   * @param reconnecting - `true` when this attempt follows a lost connection.
   */
  readonly showJoining: (reconnecting: boolean) => void;
  /** The room state on screen, when one is showing. */
  readonly state: () => GameState | undefined;
  /**
   * Reports when a match starts or stops.
   * @param playing - Whether a match is running.
   */
  readonly reportPlaying: (playing: boolean) => void;
  /** The guess form, used to send a guess without leaving the keyboard. */
  readonly form: HTMLElement;
  /** The guess field. */
  readonly guess: HTMLInputElement;
  /** The button that starts a match or connects again. */
  readonly start: HTMLButtonElement;
} {
  const page = element('#activity-game');
  const stage = element('.game-stage');
  const masthead = document.querySelector<HTMLElement>('.masthead');
  const round = element('#game-round');
  // The image has no source until a round starts, so it is created here instead of in markup.
  const image = document.createElement('img');
  image.id = 'game-image';
  image.alt = 'Blurred emote';
  image.draggable = false;
  image.hidden = true;
  element('#game-art').replaceChildren(image);
  const timer = element('#game-timer');
  const status = element('#game-status');
  const form = element('#game-form');
  const guess = requireValue(
    document.querySelector<HTMLInputElement>('#game-guess'),
    'Missing #game-guess.'
  );
  const start = requireValue(
    document.querySelector<HTMLButtonElement>('#game-start'),
    'Missing #game-start.'
  );
  const players = element('#game-players');
  const hint = element('#game-hint');
  const guesses = element('#game-guesses');

  let state: GameState | undefined;
  let shownImage: string | undefined;
  let wrongTimer: ReturnType<typeof setTimeout> | undefined;
  let lastPhase: GamePhase | undefined;
  /** Set when the page is shown; the start button is centered once it appears. */
  let centerPending = false;
  let playing = false;

  /** Measures the height below the top bar that the stage may fill during a match. */
  function fit(): void {
    const visible = window.visualViewport?.height ?? window.innerHeight;
    // Viewport sizes differ by platform (iOS shrinks only the visual viewport, Android's web view
    // usually resizes the page, desktop zoom shrinks it too), so a focused input on a touch screen
    // is the signal that the on-screen keyboard is up.
    const keyboard =
      page.classList.contains('playing')
      && document.activeElement === guess
      && typeof window.matchMedia === 'function'
      && window.matchMedia(TOUCH_SCREEN).matches;
    document.documentElement.classList.toggle('game-keyboard', keyboard);
    const bar = masthead?.offsetHeight ?? 0;
    page.style.setProperty('--game-bar', `${bar}px`);
    page.style.setProperty('--game-space', `${Math.max(0, visible - bar)}px`);
  }

  /** Scrolls the start button to the middle of the space below the top bar. */
  function centerStart(): void {
    if (page.hidden !== false || start.hidden !== false) return;
    const box = start.getBoundingClientRect();
    const visible = window.visualViewport?.height ?? window.innerHeight;
    const bar = masthead?.offsetHeight ?? 0;
    const offset = box.top + box.height / 2 - (bar + (visible - bar) / 2);
    if (Math.abs(offset) > 1) window.scrollBy({ top: offset, behavior: 'instant' });
  }

  /** Scrolls the stage to just below the top bar while a match runs. */
  function reveal(): void {
    if (page.hidden !== false || !page.classList.contains('playing')) return;
    const offset =
      stage.getBoundingClientRect().top - (masthead?.offsetHeight ?? 0) - REVEAL_GAP_PX;
    if (Math.abs(offset) > 1) window.scrollBy({ top: offset, behavior: 'instant' });
  }

  function reportPlaying(now: boolean): void {
    if (now === playing) return;
    playing = now;
    options.onPlaying?.(now);
  }

  function name(id: string): string {
    return playerLabel(id, options.selfId(), options.playerName);
  }

  /** Restarts the image's blur or the timer bar's scale from `from` to `to` over `durationMs`. */
  function animate(
    property: 'filter' | 'transform',
    from: string,
    to: string,
    durationMs: number
  ): void {
    const target = property === 'filter' ? image : timer;
    target.style.transition = 'none';
    target.style[property] = from;
    // Reading layout commits the starting value before the transition is set.
    target.getBoundingClientRect();
    target.style.transition = `${property} ${Math.max(0, durationMs)}ms linear`;
    target.style[property] = to;
  }

  function drawImage(current: GameState): void {
    const loaded =
      current.phase === 'ready' || current.phase === 'round' || current.phase === 'reveal';
    const source =
      loaded && current.image !== undefined ? options.imageSource(current.image) : undefined;
    if (!loaded || current.image === undefined || source === undefined) {
      image.hidden = true;
      image.removeAttribute('src');
      shownImage = undefined;
      timer.hidden = true;
      return;
    }
    if (shownImage !== current.image) {
      shownImage = current.image;
      image.src = source;
    }
    if (current.phase === 'ready') {
      // The picture loads now and appears, blurred, when the round timer starts.
      image.hidden = true;
      timer.hidden = true;
      return;
    }
    image.hidden = false;
    if (current.phase === 'reveal') {
      image.style.transition = 'filter 200ms ease-out';
      image.style.filter = 'none';
      timer.hidden = true;
      return;
    }
    const remaining = current.remainingMs ?? 0;
    animate(
      'filter',
      `blur(${blurAt(remaining, current.roundMs)}px)`,
      `blur(${END_BLUR_PX}px)`,
      remaining
    );
    timer.hidden = false;
    const left = current.roundMs <= 0 ? 0 : Math.min(1, remaining / current.roundMs);
    animate('transform', `scaleX(${left})`, 'scaleX(0)', remaining);
  }

  function drawPlayers(current: GameState): void {
    const self = options.selfId();
    players.replaceChildren(
      ...current.players.map((player) => {
        const row = document.createElement('li');
        const label = document.createElement('span');
        label.textContent = name(player.id);
        const score = document.createElement('span');
        score.className = 'score';
        score.textContent = String(player.score);
        row.classList.toggle('self', player.id === self);
        row.append(label, score);
        return row;
      })
    );
  }

  function drawGuesses(current: GameState): void {
    const shown = current.phase === 'round' || current.phase === 'reveal' ? current.guesses : [];
    guesses.replaceChildren(
      ...shown.map((entry) => {
        const row = document.createElement('li');
        const who = document.createElement('span');
        who.textContent = `${name(entry.id)}: `;
        row.append(who, entry.text);
        return row;
      })
    );
    // During a match the list is one scrolling line; keep the newest guess in view.
    guesses.scrollLeft = guesses.scrollWidth;
  }

  function draw(): void {
    if (state === undefined) return;
    const current = state;
    const guessing = current.phase === 'round';
    reportPlaying(current.phase !== 'lobby' && current.phase !== 'final');
    round.textContent =
      current.round > 0 && current.phase !== 'lobby' ?
        `Round ${current.round} of ${current.rounds}`
      : '';
    status.textContent = describeState(current, name);
    drawImage(current);
    drawPlayers(current);
    drawGuesses(current);
    hint.hidden = !guessing || current.hint === undefined;
    hint.textContent = guessing ? (current.hint ?? '') : '';
    // The view cuts a round's guess to the hint by Unicode scalars; maxLength counts UTF-16 units.
    guess.maxLength = DEFAULT_GUESS_LENGTH;
    const limited = limitedGuess(current, guess.value);
    if (limited !== guess.value) guess.value = limited;
    // The input stays on screen between rounds so the keyboard a tap opened on mobile stays up.
    const typing = current.phase !== 'lobby' && current.phase !== 'final';
    const wasGuessing = lastPhase === 'round';
    lastPhase = current.phase;
    form.hidden = !typing;
    const wasTyping = page.classList.contains('playing');
    page.classList.toggle('playing', typing);
    page.dataset['phase'] = current.phase;
    if (typing !== wasTyping) fit();
    start.hidden = current.phase !== 'lobby' && current.phase !== 'final';
    start.disabled = false;
    start.textContent = current.phase === 'final' ? 'Play again' : 'Start match';
    if (centerPending && !start.hidden) {
      centerPending = false;
      centerStart();
    }
    // Clear what was typed as soon as the round ends, so the reveal and the next round start empty.
    if (!guessing) guess.value = '';
    if (typing && !wasTyping) reveal();
    if (guessing && !wasGuessing) {
      if (page.hidden === false) guess.focus({ preventScroll: true });
      reveal();
    }
  }

  return {
    fit,
    reveal,
    showPage(): void {
      if (page.classList.contains('playing')) reveal();
      else if (start.hidden !== false) centerPending = true;
      else centerStart();
    },
    draw,
    show(next: GameState): void {
      state = next;
      draw();
    },
    flashWrong(): void {
      guess.classList.add('wrong');
      clearTimeout(wrongTimer);
      wrongTimer = setTimeout(() => {
        guess.classList.remove('wrong');
      }, WRONG_FLASH_MS);
      guess.select();
    },
    showError(message: string): void {
      status.textContent = message;
    },
    clear(feedback: string): void {
      state = undefined;
      shownImage = undefined;
      image.hidden = true;
      image.removeAttribute('src');
      timer.hidden = true;
      form.hidden = true;
      round.textContent = '';
      players.replaceChildren();
      guesses.replaceChildren();
      hint.hidden = true;
      status.textContent = feedback;
      start.hidden = false;
      start.disabled = false;
      start.textContent = 'Reconnect';
    },
    showReconnecting(): void {
      form.hidden = true;
      start.hidden = true;
      status.textContent = 'Connection lost. Reconnecting…';
    },
    showJoining(reconnecting: boolean): void {
      start.hidden = true;
      if (!reconnecting) status.textContent = 'Joining the game…';
    },
    state(): GameState | undefined {
      return state;
    },
    reportPlaying,
    form,
    guess,
    start
  };
}
