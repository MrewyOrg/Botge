<p align="center">
  <img src="assets/botge-banner-1024x576.png" alt="Botge" width="640">
</p>

<p align="center">
  7TV emotes for Discord: chat, an Activity, and iPhone, Mac, Android and Windows apps.
</p>

<p align="center">
  <a href="https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml"
    ><img
      src="https://github.com/MrewyOrg/Botge/actions/workflows/ci.yml/badge.svg?branch=dev"
      alt="CI"
  /></a>
  <a href="https://github.com/MrewyOrg/Botge/releases/latest"
    ><img src="https://img.shields.io/github/v/release/MrewyOrg/Botge" alt="Latest release"
  /></a>
  <a href="https://hub.docker.com/r/mrewy/botge"
    ><img src="https://img.shields.io/docker/pulls/mrewy/botge" alt="Docker pulls"
  /></a>
  <a href="LICENSE.txt"
    ><img src="https://img.shields.io/github/license/MrewyOrg/Botge" alt="License"
  /></a>
</p>

Botge brings 7TV emotes to Discord. It stacks emotes in chat, runs a Discord Activity for browsing
and composing them, hosts a multiplayer guessing game, and serves native apps for managing each
server's catalog. Botge is open source, and you run your own instance.

## What's in Botge

| Area                  | What it does                                                                         | Stack                   | Docs                                                                                |
| --------------------- | ------------------------------------------------------------------------------------ | ----------------------- | ----------------------------------------------------------------------------------- |
| Discord bot           | Stack emotes with `/emote-compose` or `+emote`, save stacks and quotes, server tools | Rust                    | [Chat emotes](https://mrewyorg.github.io/Botge/user-guide/chat-emotes/)             |
| Discord Activity      | Browse, compose and manage each server's emotes, and play Guess                      | TypeScript, Go origin   | [Activity & Guess](https://mrewyorg.github.io/Botge/user-guide/activity-and-guess/) |
| iPhone and Mac app    | Manage catalogs, browse 7TV and play Guess, with a Live Activity on iPhone           | SwiftUI                 | [iPhone & Mac](https://mrewyorg.github.io/Botge/user-guide/ios-app/)                |
| Android app           | The same app for Android 9 and later, with a Guess notification                      | Kotlin, Jetpack Compose | [Android](https://mrewyorg.github.io/Botge/user-guide/android-app/)                 |
| Windows app           | The same app for Windows 11, with a Guess notification and App Lock                  | C#, WinUI 3             | [Windows](https://mrewyorg.github.io/Botge/user-guide/windows-app/)                 |
| Quantum and chemistry | Optional sidecars: `/quantum-emote` runs a Q# circuit, `/react-emote` reacts emotes  | Q#, Python, RDKit       | [Science](https://mrewyorg.github.io/Botge/science/)                                |
| `botge-control`       | Host tool for provisioning, rollbacks, backups and self-update                       | Rust                    | [botge-control](https://mrewyorg.github.io/Botge/hosting/botge-control/)            |

The apps are not in any store. Build them from source and point them at your own instance, which
enables their `/app/v1` API with `BOTGE_APP_API=true`.

## Run your own Botge

You need Docker with Compose v2 and a Discord application with a bot token. Enable the **Server
Members Intent** in the application's Bot settings.

```sh
cp .env.example .env # set APP_ID and DISCORD_TOKEN
cp botge.example.config.jsonc botge.config.json
docker compose up -d # nginx and the bot
docker compose exec botge /app/botge --healthcheck
```

Add the Activity, the science sidecars or local image builds with the `compose.activity.yaml`,
`compose.quantum.yaml`, `compose.chemistry.yaml` and `compose.build.yaml` overlays, for example
`docker compose -f compose.yaml -f compose.activity.yaml up -d`. See the
[Quick Start](https://mrewyorg.github.io/Botge/getting-started/quick-start/) and
[Self-Hosting & Ops](https://mrewyorg.github.io/Botge/hosting/) for production hosts and backups.

## Develop

Install the system tools with `brew bundle` on a Mac or `winget import -i winget.json` on Windows,
then set up the pinned Node and Python environments:

```sh
fnm install && npm ci
uv sync --locked --group dev --group proofs
.venv/bin/botge-dev doctor # add --go, --proofs, --android or --windows as needed
```

Every stack runs strict linters, dependency security audits and a coverage gate in CI. The
[Testing & Tooling](https://mrewyorg.github.io/Botge/development/testing-and-tooling/) guide lists
each check, and each folder's README lists its quick commands.

## Documentation

The [Botge documentation site](https://mrewyorg.github.io/Botge/) is the source of truth:

- [Getting Started](https://mrewyorg.github.io/Botge/getting-started/)
- [User Guide](https://mrewyorg.github.io/Botge/user-guide/)
- [Self-Hosting & Ops](https://mrewyorg.github.io/Botge/hosting/)
- [Architecture & Development](https://mrewyorg.github.io/Botge/development/)
- [Science](https://mrewyorg.github.io/Botge/science/)
- [API Reference](https://mrewyorg.github.io/Botge/api/)
- [Legal](https://mrewyorg.github.io/Botge/legal/): terms and privacy policies for the bot and apps

## Contributing

Branch from `dev` and open a pull request into `dev`; it merges once the `CI` check passes. Releases
reach `main` through a release pull request from `dev`. Read
[CONTRIBUTING.md](.github/CONTRIBUTING.md) first, ask in
[discussions](https://github.com/MrewyOrg/Botge/discussions), report bugs in
[issues](https://github.com/MrewyOrg/Botge/issues), and report vulnerabilities as described in
[SECURITY.md](.github/SECURITY.md).

## License

Botge is licensed under the [MIT License](LICENSE.txt). Its
[cost policy](https://mrewyorg.github.io/Botge/hosting/production-contracts/#cost-policy) requires
new tooling and infrastructure to stay free to use.
