/**
 * Popup application logic for browsing the active guild catalog and 7TV discovery.
 */

import type {
  CatalogEmote,
  DiscoveryEmote,
  DiscoveryMode,
  EmoteFilter,
  ExtensionPublicState,
  ExtensionRequest,
  ExtensionResponse,
  MotionFilter,
  OverlayFilter,
  SharedGuild
} from '../shared/types.ts';
import { filterCatalogEmotes, resolveCdnImageUrl } from '../shared/validation.ts';

type PopupDocument = Readonly<Pick<Document, 'getElementById' | 'createElement'>>;

/** Environment dependencies injected into {@link mountPopupApp}. */
export type PopupEnv = Readonly<{
  doc: PopupDocument;
  sendMessage: (request: ExtensionRequest) => Promise<ExtensionResponse>;
  openOptionsPage: () => void;
  copyText: (text: string) => Promise<void>;
}>;

type ActiveTab = 'catalog' | 'discovery';

function requireElement<T extends HTMLElement>(
  doc: PopupDocument,
  id: string,
  ctor: new () => T
): T {
  const el = doc.getElementById(id);
  if (el instanceof ctor) {
    return el;
  }
  throw new Error(`Popup markup is missing #${id}.`);
}

function readMotion(value: string): MotionFilter {
  return value === 'animated' || value === 'static' ? value : 'any';
}

function readOverlay(value: string): OverlayFilter {
  return value === 'overlaying' || value === 'regular' ? value : 'any';
}

/**
 * Mounts interactive popup handlers for catalog browsing, filtering, copying, and 7TV discovery.
 *
 * @param env - Document, runtime sender, options opener, and clipboard helper.
 * @returns Promise resolving after the initial state load finishes.
 */
export async function mountPopupApp(env: PopupEnv): Promise<void> {
  const { doc } = env;
  const authPanel = requireElement(doc, 'auth-panel', HTMLElement);
  const authMessage = requireElement(doc, 'auth-message', HTMLElement);
  const workspace = requireElement(doc, 'workspace', HTMLElement);
  const guildSelect = requireElement(doc, 'guild-select', HTMLSelectElement);
  const refreshButton = requireElement(doc, 'refresh-button', HTMLButtonElement);
  const optionsButton = requireElement(doc, 'options-button', HTMLButtonElement);
  const openOptionsButton = requireElement(doc, 'open-options-button', HTMLButtonElement);
  const signInButton = requireElement(doc, 'sign-in-button', HTMLButtonElement);
  const tabCatalog = requireElement(doc, 'tab-catalog', HTMLButtonElement);
  const tabDiscovery = requireElement(doc, 'tab-discovery', HTMLButtonElement);
  const searchInput = requireElement(doc, 'search-input', HTMLInputElement);
  const motionSelect = requireElement(doc, 'motion-select', HTMLSelectElement);
  const overlaySelect = requireElement(doc, 'overlay-select', HTMLSelectElement);
  const discoveryControls = requireElement(doc, 'discovery-controls', HTMLElement);
  const modeTrending = requireElement(doc, 'mode-trending', HTMLButtonElement);
  const modeTop = requireElement(doc, 'mode-top', HTMLButtonElement);
  const discoverySearchBtn = requireElement(doc, 'discovery-search-btn', HTMLButtonElement);
  const emoteGrid = requireElement(doc, 'emote-grid', HTMLUListElement);
  const pager = requireElement(doc, 'pager', HTMLElement);
  const prevPage = requireElement(doc, 'prev-page', HTMLButtonElement);
  const nextPage = requireElement(doc, 'next-page', HTMLButtonElement);
  const pageLabel = requireElement(doc, 'page-label', HTMLElement);
  const statusMessage = requireElement(doc, 'status-message', HTMLElement);

  let activeTab: ActiveTab = 'catalog';
  let discoveryMode: DiscoveryMode = 'trending';
  let discoveryPage = 1;
  let discoveryPageCount = 1;
  let catalogEntries: readonly CatalogEmote[] = [];
  let canManageEmotes = false;
  let discoveryEntries: readonly DiscoveryEmote[] = [];
  let currentGuildId = '';
  let catalogSeq = 0;
  let discoverySeq = 0;

  const setStatus = (text: string, tone: 'neutral' | 'ok' | 'error' = 'neutral'): void => {
    statusMessage.textContent = text;
    statusMessage.className = tone === 'neutral' ? 'status-message' : `status-message ${tone}`;
  };

  const currentFilter = (): EmoteFilter => ({
    query: searchInput.value,
    tagsInput: '',
    motion: readMotion(motionSelect.value),
    overlay: readOverlay(overlaySelect.value)
  });

  const renderGuildSelect = (state: ExtensionPublicState): void => {
    guildSelect.replaceChildren();
    for (const guild of state.guilds) {
      const option = doc.createElement('option');
      option.value = guild.id;
      option.textContent = guild.name;
      option.selected = guild.id === state.selectedGuild?.id;
      guildSelect.append(option);
    }
    currentGuildId = state.selectedGuild?.id ?? '';
  };

  const createThumb = (imagePath: string, name: string): HTMLElement => {
    const resolved = resolveCdnImageUrl(imagePath);
    if (resolved !== null) {
      const img = doc.createElement('img');
      img.className = 'emote-thumb';
      img.src = resolved;
      img.alt = name;
      return img;
    }
    const placeholder = doc.createElement('span');
    placeholder.className = 'emote-thumb';
    placeholder.textContent = name.slice(0, 2);
    return placeholder;
  };

  const setCurrentGuildId = (guildId: string): void => {
    currentGuildId = guildId;
  };

  let renderCatalogGrid = (_preserveStatus?: boolean): void => {
    emoteGrid.replaceChildren();
  };

  const loadCatalog = async (preserveStatus = false): Promise<void> => {
    catalogSeq += 1;
    const seq = catalogSeq;
    if (!preserveStatus) {
      setStatus('Loading server catalog…');
    }
    const response = await env.sendMessage({
      type: 'readCatalog',
      ...(currentGuildId.length === 0 ? {} : { guildId: currentGuildId })
    });
    if (seq !== catalogSeq) {
      return;
    }
    if (!response.ok || response.type !== 'readCatalog') {
      setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
      return;
    }
    catalogEntries = response.catalog.emotes;
    ({ canManageEmotes } = response.catalog);
    setCurrentGuildId(response.guildId);
    if (activeTab === 'catalog') {
      renderCatalogGrid(preserveStatus);
    }
  };

  const handleAdd = async (emoteId: string, name: string): Promise<void> => {
    setStatus(`Adding ${name}…`);
    const response = await env.sendMessage({
      type: 'addEmote',
      emoteId,
      ...(currentGuildId.length === 0 ? {} : { guildId: currentGuildId })
    });
    if (!response.ok || response.type !== 'addEmote') {
      setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
      return;
    }
    setStatus(response.result.message, 'ok');
    await loadCatalog(true);
  };

  const handleRemove = async (emoteId: string, name: string): Promise<void> => {
    setStatus(`Removing ${name}…`);
    const response = await env.sendMessage({
      type: 'removeEmote',
      emoteId,
      ...(currentGuildId.length === 0 ? {} : { guildId: currentGuildId })
    });
    if (!response.ok || response.type !== 'removeEmote') {
      setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
      return;
    }
    setStatus(response.result.message, 'ok');
    await loadCatalog(true);
  };

  renderCatalogGrid = (preserveStatus = false): void => {
    emoteGrid.replaceChildren();
    const visible = filterCatalogEmotes(catalogEntries, currentFilter());
    if (visible.length === 0) {
      if (!preserveStatus) {
        setStatus('No matching emotes in this server.');
      }
      return;
    }
    for (const emote of visible) {
      const card = doc.createElement('li');
      card.className = 'emote-card';
      const nameEl = doc.createElement('span');
      nameEl.className = 'emote-name';
      nameEl.textContent = emote.name;
      nameEl.title = emote.name;
      const actions = doc.createElement('div');
      actions.className = 'emote-actions';

      const copyBtn = doc.createElement('button');
      copyBtn.type = 'button';
      copyBtn.className = 'ghost-btn';
      copyBtn.textContent = 'Copy';
      copyBtn.addEventListener('click', (): void => {
        void env.copyText(emote.name).then(
          (): void => {
            setStatus(`Copied ${emote.name}.`, 'ok');
          },
          (): void => {
            setStatus('Could not copy emote name.', 'error');
          }
        );
      });
      actions.append(copyBtn);

      const emoteId = emote.sevenTVId;
      if (canManageEmotes && emote.added && emoteId !== undefined) {
        const removeBtn = doc.createElement('button');
        removeBtn.type = 'button';
        removeBtn.className = 'danger-btn';
        removeBtn.textContent = 'Remove';
        removeBtn.addEventListener('click', (): void => {
          void handleRemove(emoteId, emote.name);
        });
        actions.append(removeBtn);
      }

      card.append(createThumb(emote.image, emote.name), nameEl, actions);
      emoteGrid.append(card);
    }
    if (!preserveStatus) {
      setStatus(`Showing ${visible.length} of ${catalogEntries.length} emotes.`);
    }
  };

  const renderDiscoveryGrid = (): void => {
    emoteGrid.replaceChildren();
    pageLabel.textContent = `Page ${discoveryPage} / ${Math.max(1, discoveryPageCount)}`;
    prevPage.disabled = discoveryPage <= 1;
    nextPage.disabled = discoveryPage >= discoveryPageCount;
    if (discoveryEntries.length === 0) {
      setStatus('No 7TV emotes found for this query.');
      return;
    }
    for (const emote of discoveryEntries) {
      const card = doc.createElement('li');
      card.className = 'emote-card';
      const nameEl = doc.createElement('span');
      nameEl.className = 'emote-name';
      nameEl.textContent = emote.name;
      nameEl.title = emote.name;
      const actions = doc.createElement('div');
      actions.className = 'emote-actions';

      const addBtn = doc.createElement('button');
      addBtn.type = 'button';
      addBtn.className = 'primary-btn';
      addBtn.textContent = canManageEmotes ? 'Add' : 'View';
      addBtn.disabled = !canManageEmotes;
      addBtn.addEventListener('click', (): void => {
        void handleAdd(emote.id, emote.name);
      });
      actions.append(addBtn);

      card.append(createThumb(emote.image, emote.name), nameEl, actions);
      emoteGrid.append(card);
    }
    setStatus(`Loaded ${discoveryEntries.length} 7TV emotes.`);
  };

  const loadDiscovery = async (): Promise<void> => {
    discoverySeq += 1;
    const seq = discoverySeq;
    setStatus('Searching 7TV…');
    const response = await env.sendMessage({
      type: 'searchSevenTv',
      mode: discoveryMode,
      page: discoveryPage,
      filter: currentFilter()
    });
    if (seq !== discoverySeq) {
      return;
    }
    if (!response.ok || response.type !== 'searchSevenTv') {
      setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
      return;
    }
    discoveryEntries = response.page.emotes;
    discoveryPageCount = response.page.pageCount;
    if (activeTab === 'discovery') {
      renderDiscoveryGrid();
    }
  };

  const applyState = async (state: ExtensionPublicState): Promise<void> => {
    const missingSetup =
      state.settings.serverUrl.length === 0 || state.settings.clientId.length === 0;
    if (missingSetup && state.authMode === 'signed_out') {
      authPanel.hidden = false;
      workspace.hidden = true;
      signInButton.disabled = true;
      authMessage.textContent = 'Set your Botge server URL and Discord Application ID in Settings.';
      setStatus('Setup required.');
      return;
    }
    if (state.authMode === 'signed_out') {
      authPanel.hidden = false;
      workspace.hidden = true;
      signInButton.disabled = false;
      authMessage.textContent =
        state.lastError ?? 'Sign in with Discord to browse your Botge server emotes.';
      setStatus('Signed out.');
      return;
    }
    authPanel.hidden = true;
    workspace.hidden = false;
    renderGuildSelect(state);
    const guilds: readonly SharedGuild[] = state.guilds;
    if (guilds.length === 0) {
      emoteGrid.replaceChildren();
      setStatus(state.lastError ?? 'No shared Botge servers found.', 'error');
      return;
    }
    await loadCatalog();
  };

  const syncTabs = (tab: ActiveTab): void => {
    activeTab = tab;
    tabCatalog.setAttribute('aria-pressed', String(tab === 'catalog'));
    tabDiscovery.setAttribute('aria-pressed', String(tab === 'discovery'));
    discoveryControls.hidden = tab !== 'discovery';
    pager.hidden = tab !== 'discovery';
    if (tab === 'catalog') {
      renderCatalogGrid();
    } else if (discoveryEntries.length === 0) {
      void loadDiscovery();
    } else {
      renderDiscoveryGrid();
    }
  };

  const loadState = async (): Promise<void> => {
    const response = await env.sendMessage({ type: 'getState' });
    if (!response.ok || response.type !== 'getState') {
      setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
      return;
    }
    await applyState(response.state);
  };

  optionsButton.addEventListener('click', (): void => {
    env.openOptionsPage();
  });
  openOptionsButton.addEventListener('click', (): void => {
    env.openOptionsPage();
  });
  signInButton.addEventListener('click', (): void => {
    if (signInButton.disabled) {
      return;
    }
    signInButton.disabled = true;
    setStatus('Opening Discord sign-in…');
    void env.sendMessage({ type: 'signIn' }).then((response): void => {
      if (!response.ok || response.type !== 'signIn') {
        signInButton.disabled = false;
        setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
        return;
      }
      void applyState(response.state);
    });
  });
  refreshButton.addEventListener('click', (): void => {
    void loadState();
  });
  guildSelect.addEventListener('change', (): void => {
    const nextGuildId = guildSelect.value;
    void env.sendMessage({ type: 'selectGuild', guildId: nextGuildId }).then((response): void => {
      if (!response.ok || response.type !== 'selectGuild') {
        setStatus(response.ok ? 'Unexpected response.' : response.message, 'error');
        return;
      }
      currentGuildId = nextGuildId;
      void loadCatalog();
    });
  });
  tabCatalog.addEventListener('click', (): void => {
    syncTabs('catalog');
  });
  tabDiscovery.addEventListener('click', (): void => {
    syncTabs('discovery');
  });
  searchInput.addEventListener('input', (): void => {
    if (activeTab === 'catalog') {
      renderCatalogGrid();
    }
  });
  searchInput.addEventListener(
    'keydown',
    (event: Readonly<Pick<KeyboardEvent, 'key' | 'preventDefault'>>): void => {
      if (event.key === 'Enter' && activeTab === 'discovery') {
        event.preventDefault();
        discoveryPage = 1;
        void loadDiscovery();
      }
    }
  );
  motionSelect.addEventListener('change', (): void => {
    if (activeTab === 'catalog') {
      renderCatalogGrid();
    } else {
      discoveryPage = 1;
      void loadDiscovery();
    }
  });
  overlaySelect.addEventListener('change', (): void => {
    if (activeTab === 'catalog') {
      renderCatalogGrid();
    } else {
      discoveryPage = 1;
      void loadDiscovery();
    }
  });
  modeTrending.addEventListener('click', (): void => {
    discoveryMode = 'trending';
    discoveryPage = 1;
    modeTrending.setAttribute('aria-pressed', 'true');
    modeTop.setAttribute('aria-pressed', 'false');
    void loadDiscovery();
  });
  modeTop.addEventListener('click', (): void => {
    discoveryMode = 'top';
    discoveryPage = 1;
    modeTrending.setAttribute('aria-pressed', 'false');
    modeTop.setAttribute('aria-pressed', 'true');
    void loadDiscovery();
  });
  discoverySearchBtn.addEventListener('click', (): void => {
    discoveryPage = 1;
    void loadDiscovery();
  });
  prevPage.addEventListener('click', (): void => {
    if (discoveryPage > 1) {
      discoveryPage -= 1;
      void loadDiscovery();
    }
  });
  nextPage.addEventListener('click', (): void => {
    if (discoveryPage < discoveryPageCount) {
      discoveryPage += 1;
      void loadDiscovery();
    }
  });

  await loadState();
}
