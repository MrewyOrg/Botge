/* Renders the guessing game page from room states and sends the player's commands. */

import { createGameSession } from './game-connection.ts';
import { createGameRenderer } from './game-render.ts';
import { type ConnectGame, limitedGuess } from './game-state.ts';

export { blurAt } from './game-render.ts';

/** Controls for the mounted game page. */
type GameView = {
  /**
   * Call each time the page is shown. Connects on the first call; later calls do nothing to the
   * connection while it is open or pending. Brings the start button to the middle of the screen
   * once it shows, or a running match's stage just below the top bar.
   */
  readonly open: () => void;
  /** Redraws player names after the participant list changes. */
  readonly refresh: () => void;
  /** Disconnects the room and stops listening for viewport resizes. */
  readonly dispose: () => void;
};

/**
 * Connects the game page's markup to a room.
 *
 * @remarks
 * The page blurs the round image itself and sharpens it over the remaining time with one CSS
 * transition, restarted from each state's remaining time. The emote's name arrives only with
 * the reveal. During the ready beat the image loads while still hidden, so the round starts
 * fairly for a slow connection. A lost connection is retried three times with growing waits
 * while the last room state stays on screen; after that, or when the room gave a reason for
 * closing, the page offers a Reconnect button.
 *
 * Painting lives in `game-render.ts` and the room socket lives in `game-connection.ts`.
 *
 * @param options - `connect` opens a room; `playerName` resolves a player ID to a display name;
 * `onPlaying` reports when a match starts or stops, including a lost connection.
 * @returns Controls for opening the connection and redrawing names.
 * @throws `Error` if required game markup is missing.
 */
export function mountGame(options: {
  readonly connect: ConnectGame;
  readonly playerName: (id: string) => string | undefined;
  readonly onPlaying?: (playing: boolean) => void;
}): GameView {
  const session = createGameSession(options.connect);
  const renderer = createGameRenderer({
    playerName: options.playerName,
    selfId: () => session.connection()?.userId,
    imageSource: (token) => session.connection()?.imageUrl(token),
    ...(options.onPlaying === undefined ? {} : { onPlaying: options.onPlaying })
  });
  const { form, guess, start } = renderer;
  session.listen({
    onState(state): void {
      renderer.show(state);
    },
    onWrong(): void {
      renderer.flashWrong();
    },
    onError(message): void {
      renderer.showError(message);
    },
    onDisconnect(feedback): void {
      renderer.reportPlaying(false);
      renderer.clear(feedback);
    },
    onReconnecting(): void {
      renderer.showReconnecting();
    },
    onJoined(): void {
      renderer.draw();
    },
    onJoining(reconnecting): void {
      renderer.showJoining(reconnecting);
    }
  });

  start.addEventListener('click', () => {
    const connection = session.connection();
    if (connection === undefined) {
      session.open();
      return;
    }
    start.disabled = true;
    // Mobile browsers only open the keyboard for focus requested inside a tap, so focus the
    // input now; the round later reuses it.
    form.hidden = false;
    guess.focus({ preventScroll: true });
    connection.send({ type: 'start' });
  });
  form.addEventListener('submit', (event: Readonly<Pick<Event, 'preventDefault'>>) => {
    event.preventDefault();
    const text = guess.value.trim();
    if (text !== '' && renderer.state()?.phase === 'round') {
      session.connection()?.send({ type: 'guess', text });
      guess.value = '';
    }
    // Tapping Guess must not close the mobile keyboard.
    guess.focus({ preventScroll: true });
  });
  // Pressing the button would move focus off the input and dismiss the mobile keyboard.
  form
    .querySelector('button')
    ?.addEventListener('pointerdown', (event: Readonly<Pick<Event, 'preventDefault'>>) => {
      event.preventDefault();
    });

  // The on-screen keyboard shrinks only the visual viewport, so a resize of it refits the stage.
  // It is absent in some embedded browsers and test environments.
  const controller = new AbortController();
  const viewport: VisualViewport | null | undefined = window.visualViewport;
  (viewport ?? window).addEventListener(
    'resize',
    () => {
      renderer.fit();
      renderer.reveal();
    },
    { signal: controller.signal }
  );
  // A guess longer than the hint cannot match, so the field keeps only the hint's length.
  guess.addEventListener('input', () => {
    const limited = limitedGuess(renderer.state(), guess.value);
    if (limited !== guess.value) guess.value = limited;
  });
  guess.addEventListener('focus', () => {
    renderer.fit();
  });
  guess.addEventListener('blur', () => {
    renderer.fit();
  });
  renderer.fit();

  return {
    open(): void {
      renderer.showPage();
      session.open();
    },
    refresh(): void {
      renderer.draw();
    },
    dispose(): void {
      controller.abort();
      session.dispose();
    }
  };
}
