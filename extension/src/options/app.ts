/**
 * Options page logic for configuring Botge server URL, host permission, and Discord OAuth2 sign-in.
 */

import type { ExtensionPublicState, ExtensionRequest, ExtensionResponse } from '../shared/types.ts';
import { normalizeServerUrl } from '../shared/validation.ts';

type OptionsDocument = Readonly<Pick<Document, 'getElementById'>>;

/** Environment dependencies injected into {@link mountOptionsApp}. */
export type OptionsEnv = Readonly<{
  doc: OptionsDocument;
  sendMessage: (request: ExtensionRequest) => Promise<ExtensionResponse>;
  requestHostPermission: (originPattern: string) => Promise<boolean>;
  copyText: (text: string) => Promise<void>;
}>;

function requireElement<T extends HTMLElement>(
  doc: OptionsDocument,
  id: string,
  ctor: new () => T
): T {
  const el = doc.getElementById(id);
  if (el instanceof ctor) {
    return el;
  }
  throw new Error(`Options markup is missing #${id}.`);
}

/**
 * Mounts the extension options page handlers and populates current settings and redirect URI.
 *
 * @param env - Document, runtime sender, host permission requester, and clipboard helper.
 * @returns Promise resolving after the initial state load completes.
 */
export async function mountOptionsApp(env: OptionsEnv): Promise<void> {
  const { doc } = env;
  const settingsForm = requireElement(doc, 'settings-form', HTMLFormElement);
  const serverUrlInput = requireElement(doc, 'server-url', HTMLInputElement);
  const clientIdInput = requireElement(doc, 'client-id', HTMLInputElement);
  const redirectUriInput = requireElement(doc, 'redirect-uri', HTMLInputElement);
  const copyRedirectBtn = requireElement(doc, 'copy-redirect-btn', HTMLButtonElement);
  const accountSummary = requireElement(doc, 'account-summary', HTMLElement);
  const signInBtn = requireElement(doc, 'sign-in-btn', HTMLButtonElement);
  const signOutBtn = requireElement(doc, 'sign-out-btn', HTMLButtonElement);
  const manualTokenForm = requireElement(doc, 'manual-token-form', HTMLFormElement);
  const manualTokenInput = requireElement(doc, 'manual-token-input', HTMLInputElement);
  const statusMessage = requireElement(doc, 'status-message', HTMLElement);

  const setStatus = (text: string, tone: 'neutral' | 'ok' | 'error' = 'neutral'): void => {
    statusMessage.textContent = text;
    statusMessage.className = tone === 'neutral' ? 'status-message' : `status-message ${tone}`;
  };

  const renderState = (state: ExtensionPublicState, syncInputs: boolean): void => {
    if (syncInputs) {
      serverUrlInput.value = state.settings.serverUrl;
      clientIdInput.value = state.settings.clientId;
    }
    redirectUriInput.value = state.redirectUri;
    if (state.authMode === 'signed_out') {
      accountSummary.textContent = 'Signed out.';
      signInBtn.hidden = false;
      signOutBtn.hidden = true;
    } else if (state.authMode === 'manual_token') {
      accountSummary.textContent = `Connected via manual token (${state.guilds.length} shared server(s)).`;
      signInBtn.hidden = false;
      signOutBtn.hidden = false;
    } else {
      accountSummary.textContent = `Signed in with Discord (${state.guilds.length} shared server(s)).`;
      signInBtn.hidden = true;
      signOutBtn.hidden = false;
    }
  };

  const loadState = async (): Promise<void> => {
    const response = await env.sendMessage({ type: 'getState' });
    if (!response.ok || response.type !== 'getState') {
      setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
      return;
    }
    renderState(response.state, true);
  };

  settingsForm.addEventListener(
    'submit',
    (event: Readonly<Pick<Event, 'preventDefault'>>): void => {
      event.preventDefault();
      void (async (): Promise<void> => {
        let normalized: Readonly<{ baseUrl: string; originPattern: string }>;
        try {
          normalized = normalizeServerUrl(serverUrlInput.value);
        } catch (error) {
          setStatus(error instanceof Error ? error.message : 'Invalid server URL.', 'error');
          return;
        }
        let granted: boolean;
        try {
          granted = await env.requestHostPermission(normalized.originPattern);
        } catch {
          setStatus(`Could not request host permission for ${normalized.originPattern}.`, 'error');
          return;
        }
        if (!granted) {
          setStatus(
            `Host permission denied for ${normalized.originPattern}. Botge cannot reach the server without it.`,
            'error'
          );
          return;
        }
        const response = await env.sendMessage({
          type: 'saveSettings',
          serverUrl: normalized.baseUrl,
          clientId: clientIdInput.value
        });
        if (!response.ok || response.type !== 'saveSettings') {
          setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
          return;
        }
        renderState(response.state, true);
        setStatus('Settings saved.', 'ok');
      })();
    }
  );

  copyRedirectBtn.addEventListener('click', (): void => {
    void env.copyText(redirectUriInput.value).then(
      (): void => {
        setStatus('Copied Discord OAuth2 Redirect URI.', 'ok');
      },
      (): void => {
        setStatus('Could not copy Redirect URI.', 'error');
      }
    );
  });

  signInBtn.addEventListener('click', (): void => {
    if (signInBtn.disabled) {
      return;
    }
    signInBtn.disabled = true;
    setStatus('Opening Discord sign-in…');
    void env.sendMessage({ type: 'signIn' }).then((response): void => {
      signInBtn.disabled = false;
      if (!response.ok || response.type !== 'signIn') {
        setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
        return;
      }
      renderState(response.state, false);
      setStatus('Signed in with Discord.', 'ok');
    });
  });

  signOutBtn.addEventListener('click', (): void => {
    void env.sendMessage({ type: 'signOut' }).then((response): void => {
      if (!response.ok || response.type !== 'signOut') {
        setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
        return;
      }
      renderState(response.state, false);
      setStatus('Signed out.', 'ok');
    });
  });

  manualTokenForm.addEventListener(
    'submit',
    (event: Readonly<Pick<Event, 'preventDefault'>>): void => {
      event.preventDefault();
      const token = manualTokenInput.value;
      void env.sendMessage({ type: 'setManualToken', token }).then((response): void => {
        if (!response.ok || response.type !== 'setManualToken') {
          setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
          return;
        }
        manualTokenInput.value = '';
        renderState(response.state, false);
        setStatus('Saved manual bearer token.', 'ok');
      });
    }
  );

  await loadState();
}
