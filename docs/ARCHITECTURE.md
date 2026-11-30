# Rust bot architecture

The production image builds one [Rust binary](../crates/botge/Cargo.toml). Discord commands and the
Activity API share the same emote catalog. The [Activity](../activity/README.md) uses TypeScript in
the browser and Go at the origin. The [iOS app](../ios/README.md) uses SwiftUI.

## Diagrams

Each PNG is rendered from its Mermaid source in [`diagrams/`](diagrams/) with the shared dark theme
in [`mermaid.config.json`](diagrams/mermaid.config.json). Edit the source, then re-render. The
[workspace guide](../crates/README.md) defines the full dependency policy.

- [Rust workspace](architecture.png) ([source](diagrams/architecture.mmd)): crates, allowed
  dependency edges and capabilities.
- [Request and data flow](request-flow.png) ([source](diagrams/request-flow.mmd)): compositions, the
  Activity page and a settings save.
- [Production topology](deployment.png) ([source](diagrams/deployment.mmd)): VM services, the
  optional quantum and chemistry sidecars, Cloud Run, Discord URL mappings and 7TV.
- [Development and release workflow](development-workflow.png)
  ([source](diagrams/development-workflow.mmd)): hooks, PR checks, approval and both deploy paths.
- [Startup and shutdown](startup.png) ([source](diagrams/startup.mmd)): maintenance flags,
  initialization, readiness and exit.
- [Discord event handling](discord-interactions.png) ([source](diagrams/discord-interactions.mmd))
  covers slash commands, quote message actions and browser controls, autocomplete, modals and prefix
  messages.

Render every diagram from the repository root with the installed Chrome. `--ignore-scripts` skips
Puppeteer's browser download, and the Puppeteer configuration widens the layout viewport:

```sh
export PUPPETEER_SKIP_DOWNLOAD=true
export PUPPETEER_EXECUTABLE_PATH="/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
for source in docs/diagrams/*.mmd; do
  npm exec --yes --ignore-scripts --package=@mermaid-js/mermaid-cli@12.2.0 -- mmdc \
    --puppeteerConfigFile docs/diagrams/puppeteer.config.json \
    --configFile docs/diagrams/mermaid.config.json --backgroundColor '#0e1117' --scale 2 \
    --input "$source" --output "docs/$(basename "$source" .mmd).png"
done
```

Diagrams show architectural boundaries rather than every feature. Only implemented handlers are
active. Personal border requests identify the caller without requiring guild authorization.

## Startup and dependencies

```mermaid
flowchart TD
    Start["Rust executable"] --> Store["Open redb database"]
    Start --> Discord["Connect Serenity to Discord"]
    Start --> API["Start Axum when Activity credentials are configured"]
    Start --> Health["Internal health listener :3081"]
    Discord --> Health
    Discord --> Ready["Gateway ready"]
    Ready --> Voice["Reconcile saved voice settings with Songbird"]
    App["Application operations"] --> Store
    Voice --> App
    API --> App
    Discord --> Commands["Handle Discord commands"]
    Commands --> App
    App --> Catalog["Resolve emotes"]
    App --> Renderer["Render images with FFmpeg"]
    Catalog --> Feeds["7TV snapshots and events"]
    Renderer --> Cache["nginx 7TV media cache"]
```

The root Cargo manifest is a virtual workspace. The executable lives in
[`crates/botge/`](../crates/botge/), alongside the private libraries in [`crates/`](../crates/). The
startup module wires the dependencies together. The Activity routes validate input and translate
failures into HTTP responses. The Discord adapter exchanges OAuth codes and checks permissions.
Storage owns redb transactions, and the voice worker applies settings to Discord.

The larger services separate their internal responsibilities into child modules:

- [`commands.rs`](../crates/botge-discord/src/commands.rs) dispatches to
  [`commands/`](../crates/botge-discord/src/commands/): composition, message prefixes, autocomplete,
  shortcuts, registration, cleanup, personal quotes, saved emote stacks, `/quantum-emote`, and
  `/react-emote`.
- The stack workflow derives placement from one enabled catalog snapshot during preview. Save and
  Post check each ID against the enabled catalog. Posts use the saved placement with current media.
  The application binds expiring controls to the server and member, and storage checks revisions in
  the write transaction. [App](../crates/botge-app/src/stacks.rs) ·
  [Storage](../crates/botge-storage/src/stacks.rs)
- [`quantum.rs`](../crates/botge-discord/src/commands/quantum.rs) registers only when
  `BOTGE_QUANTUM_URL` is set. It defers, slices the catalog with
  [`botge-quantum`](../crates/botge-quantum/src/lib.rs), asks the Q# sidecar
  ([quantum guide](../quantum/README.md)) for one accepted shot outside the render permit, and
  renders the drawn pair through `Application::compose_selected`. A failure deletes the deferred
  reply and explains itself ephemerally; nothing is retried or replaced by classical randomness.
- [`chemistry.rs`](../crates/botge-discord/src/commands/chemistry.rs) registers `/react-emote` only
  when `BOTGE_CHEMISTRY_URL` is set. It maps each reactant emote's ID to a 32-substrate organic
  atlas in [`botge-chemistry`](../crates/botge-chemistry/src/lib.rs) with mutual reactant/condition
  autocomplete, queries the CPU-only RDKit sidecar ([chemistry guide](../chemistry/README.md)),
  renders reacted pairs via `Application::compose_selected` with the optional `320x120` 2D skeletal
  PNG sent in a follow-up reply to the emote message (or interaction followup fallback), and deletes
  the deferred placeholder before explaining incompatible pairs ephemerally without fake reactions.
- [`activity.rs`](../crates/botge-activity/src/activity.rs) shares authentication and state across
  the voice, catalog, personal border, and guessing game routes in
  [`activity/`](../crates/botge-activity/src/activity/).
- [`game.rs`](../crates/botge-app/src/game.rs) keeps the guessing game's rooms, rounds, and scores
  in memory: it owns tickets, seats, and the emote pool, and
  [`game/`](../crates/botge-app/src/game/) holds one room's state and scoring, the match task, and
  token generation. A room belongs to one Activity instance, or one `app-<code>` room of the iOS
  app, in one guild and closes with its last connection. The Activity adapter issues a one-use
  ticket to a verified guild member, seats the WebSocket that presents it, and serves each round's
  image under a random token so the emote's name stays on the server until the reveal.
- [`providers.rs`](../crates/botge-emotes/src/emotes/providers.rs) keeps networking and snapshots
  separate from [`normalization.rs`](../crates/botge-emotes/src/emotes/providers/normalization.rs)
  and [`events.rs`](../crates/botge-emotes/src/emotes/providers/events.rs).
- [`rendering.rs`](../crates/botge-emotes/src/emotes/rendering.rs) coordinates downloads and
  encoding; its [`child modules`](../crates/botge-emotes/src/emotes/rendering/) own layout planning,
  media probing, and WebP timing.

Feature tests live in each child module's `tests.rs`. Parent test modules retain shared fixtures and
scenarios that exercise dispatch, authentication, networking, or the complete render pipeline.

### Workspace boundaries

The [workspace guide](../crates/README.md) defines the private crate responsibilities and allowed
production dependencies. Domain records and pure rules sit below storage and provider services.
Application operations authorize and coordinate those services; Discord and Activity translate
transport requests without owning database access. Authorization calls the application's injected
`GuildAccess` capability, implemented by `botge-discord`. Voice consumes an application
settings-source capability. The executable wires concrete services together.

The dependency-policy integration test guards these edges and keeps fixture features out of
production declarations. Cargo rejects cycles. Shared metadata and lint policy live in the root
manifest; validation, coverage and build inputs include every workspace crate.

The [Discord quote adapter](../crates/botge-discord/src/commands/quotes.rs) takes the owner ID from
the Discord interaction and uses resolved message text for **Save Quote** and **Delete Saved
Quote**. The [application](../crates/botge-app/src/quotes.rs) validates ownership on every form and
browser action and runs database work on blocking workers. Browser controls expire after five
minutes and forms after two minutes. A completed page read replaces the old browser control
atomically. Storage keys quotes by owner and normalized name, checks for duplicate names and text in
the save transaction, and checks the selected revision in each rename or delete transaction.

The internal health listener is independent of the Activity API. It exposes process liveness at
`/healthz`, gateway readiness at `/readyz`, and operation counters at `/metrics`. Ready/Resumed
enables readiness; reconnect stages remove it without failing liveness. `--healthcheck` checks local
readiness, and `--verify-database` reads an offline redb backup without loading Discord credentials.
See [production operations contracts](PRODUCTION.md).

## Activity request flow

```mermaid
sequenceDiagram
    participant Browser as Activity
    participant Proxy as Discord proxy
    participant API as botge-activity
    participant App as botge-app
    participant Discord as botge-discord / Discord
    participant DB as botge-storage
    participant Voice as botge-voice
    opt No usable access token
        Browser->>Proxy: Send OAuth code to /auth
        Proxy->>API: Forward signed exchange request
        API->>API: Verify proxy signature
        API->>Discord: Exchange one-use code
        Discord-->>API: Access token and lifetime
        API-->>Proxy: Return token (no-store)
        Proxy-->>Browser: Keep token in memory and authenticate SDK
    end
    Browser->>Proxy: Send voice settings and bearer token
    Proxy->>API: Forward signed request through the API HTTPS endpoint
    API->>API: Verify proxy signature and decode request
    API->>App: Save voice settings
    App->>Discord: Identify token holder and check current guild/channel permissions
    alt Authorized guild administrator
        App->>DB: Commit guild voice settings on blocking worker
        DB-->>App: Committed settings
        App-->>Voice: Notify after successful commit
        App-->>API: Return saved settings
        API-->>Proxy: Return HTTP response
        Voice->>App: Load saved settings through settings source
        App->>DB: Read saved voice settings
        DB-->>App: Settings snapshot
        App-->>Voice: Saved settings
        Voice->>Discord: Reconcile gateway membership and optional status
    else Authorization failed
        App-->>API: Sanitized access error (no write)
        API-->>Proxy: Reject the request
    end
    Proxy-->>Browser: Return the response
```

Discord routes `/` to the Go origin on Cloud Run and `/botge-api` to the Rust bot on the VM through
a [public HTTPS endpoint](../activity/README.md#api-https-endpoint). The Go origin verifies
signatures on HTML and asset requests and sends HTML with a strict Content Security Policy. The
browser reaches the bot through Discord's API mapping. The iOS app uses the same HTTPS endpoint with
bearer-only requests under `/app/v1`.

The diagram shows a voice settings save. The API verifies signatures and accepts a one-use code on
`/auth`; every other route needs the bearer token. Botge asks Discord who owns a token when it
exchanges the code and again every five minutes, so a revoked token stops working within that
window; membership and roles are checked on every request. Guilds and members come from the gateway
cache, which the `GUILDS` and privileged `GUILD_MEMBERS` intents keep current, so role, owner,
channel and membership changes apply at once. Until the gateway delivers a guild, requests for it
answer that Botge is still connecting. Discord sends every member at startup only for guilds of up
to 250 members; a member the cache lacks is fetched over REST and reused for 30 seconds. Denials are
reused for 10 seconds, and a Discord rate limit on OAuth pauses those calls until its retry time.
Responses over 1 KiB are gzip-compressed when the client accepts it. An open catalog keeps a
ticketed WebSocket at `/catalog/ws` that reports when the server's catalog changed, so the page
reloads it without polling.

Guild owners and administrators can manage voice and emote settings. Members can read the server
catalog. Adding or removing emotes follows the server's emote management policy, and personal border
settings use the authenticated user's ID.

The API offers voice channels the bot can view and join. Startup, gateway resume, and a periodic
check reconcile the saved channel. A call that is already connected only has its status refreshed;
guilds that keep failing are retried with backoff up to an hour, and saving settings retries at
once. Clearing it requests a disconnect. The optional voice status emoji stays saved when the toggle
is off.

## iOS app request flow

With `BOTGE_APP_API=true`, the same handlers are also mounted under `/app/v1` with a bearer-token
gate instead of the Discord proxy signature, plus `POST /app/v1/guilds` for the server picker. The
app has no client secret: it exchanges its login code with Discord itself using PKCE and keeps the
tokens in the Keychain. Membership, administrator, and personal-border checks are the same as for
the Activity.

```mermaid
sequenceDiagram
    participant App as iOS app
    participant Discord as Discord OAuth
    participant API as botge-activity (/app/v1)
    participant Core as botge-app
    App->>Discord: Authorize in the system sign-in sheet (PKCE, identify)
    Discord-->>App: Code, exchanged by the app for access and refresh tokens
    App->>API: POST guilds, catalog or settings with the bearer token
    API->>Core: Same handler as the Activity route
    Core->>Discord: Identify the caller and check membership or administrator access
    alt Authorized
        Core-->>API: Result
        API-->>App: JSON response (no-store)
    else Token expired
        API-->>App: 401 oauth_expired
        App->>Discord: Refresh the token once, then retry
    end
    App->>API: POST game/join for an app-<code> room
    API-->>App: One-use ticket
    App->>API: Open game/ws and present the ticket
    API-->>App: Room states, then round images by random token
```

## Emote catalog and rendering

Each guild catalog combines individually added 7TV emotes, the guild-selected 7TV set, and the
global 7TV set in that order. Each source within 7TV remains opt-in. A single 7TV WebSocket
invalidates affected snapshots after changes. Timed refreshes and a reconnect refresh cover missed
events. Autocomplete can use cached results when a provider is slow. The shared refresh continues in
the background so later requests can use the updated snapshot. Requests retain immutable provider
snapshots rather than cloning their records; an in-flight request keeps its previous view across a
refresh. Bounded provider JSON normalization and shortcut searches run on blocking workers. Added
emotes and guild settings use separate redb tables. The add transaction checks duplicate IDs and
names, and the API checks guild membership and roles before writing.

Discord defers emote interactions while it resolves names and reads media. Downloads use provider
CDN allowlists and the nginx cache where available. The renderer admits up to five requests at once,
caps file sizes, and runs FFmpeg on local image files. Columns follow the Activity preview's
proportions. The renderer synchronizes each overlaying group before compositing so all layers retain
their timing. Animated compositions export WebP with variable frame delays and use the longest
source animation's duration.

### Managed catalog history

The Activity and iOS Server settings show catalog history to current guild administrators. Every
committed addition, removal, or emote policy change creates a revision in the same redb transaction
as the change. A bulk action records each committed item in order. A guild's first change records
its prior managed state as a starting revision. Botge retains up to 32 revisions per guild.

Choose a revision and preview the emote additions, removals, changed details and policy changes.
Confirming the preview creates a new revision and reloads open guild catalogs. If a different edit
commits after the preview, Botge asks the administrator to preview the restore again. Restore
preserves the saved emote order and respects the operator's switch for individual additions. Live
7TV set contents are fetched independently, even when a restore changes which set the guild uses.

The proxy and bearer routes share the same implementation. Send `guildId` to
`POST /catalog/history`, add `revision` for `POST /catalog/history/preview`, and pass the preview's
`currentRevision` as `expectedRevision` to `POST /catalog/history/restore`.

## Checks and deployment

The [test guide](../tests/README.md) owns toolchains, check commands, coverage gates and live
testing. The [workflow guide](../.github/workflows/README.md) owns CI, the release PR, image
promotion and approved deployment; the development-workflow diagram above summarizes it.
[Production contracts](PRODUCTION.md) cover readiness, backups and the cost policy. See the
[roadmap](https://github.com/orgs/MrewyOrg/projects/2/views/6) for planned commands and
integrations.
