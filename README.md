<h1 align="center">
  <img src="assets/botge-banner-christmas-1024x576.jpeg" alt="Botge" width="640">
</h1>

<p align="center">
  7TV emotes for Discord: chat, Activity, and native apps.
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
  <a href="LICENSE.txt"
    ><img src="https://img.shields.io/github/license/MrewyOrg/Botge" alt="License"
  /></a>
</p>

Botge brings 7TV emotes to Discord. It composes emotes in chat, saves quotes, runs a Discord
Activity for browsing and composing them, hosts a multiplayer guessing game, and serves native apps
for managing each server's catalog. Botge is open source, and you run your own instance.

## What's in Botge

| Area           | What it does                  | Stack                                | Docs     |
| -------------- | ----------------------------- | ------------------------------------ | -------- |
| 🤖 Discord bot | Compose emotes, save composes | ![Rust][rs] ![Lean][ln]              | [📖][b]  |
| 🎨 Activity    | Browse, compose, play Guess   | ![TypeScript][ts] ![Go][go]          | [📖][a]  |
| 📱 Native apps | iOS, macOS, Android, Windows  | ![Swift][sw] ![Kotlin][kt] ![C#][cs] | [📖][n]  |
| ⚛️ Quantum     | Optional `/quantum-emote`     | ![Q#][qs] ![Python][py] ![Lean][ln]  | [📖][q]  |
| 🧪 Chemistry   | Optional `/react-emote`       | ![Python][py] ![Lean][ln]            | [📖][c]  |
| 📐 Analysis    | Optional path & gauge emotes  | ![Python][py] ![Lean][ln]            | [📖][an] |
| 🦾 Robotics    | Optional `/robot-emote`       | ![Python][py] ![Lean][ln]            | [📖][rb] |
| 🪐 Orbital     | Optional `/orbit-emote`       | ![Python][py] ![Lean][ln]            | [📖][ob] |
| 📜 Formal math | Hodge–Dirac, Besov & Theorem  | ![Lean][ln]                          | [📖][fm] |
| ⚙️ Host tool   | `botge-control` & hybrid PQC  | ![Rust][rs] ![Lean][ln]              | [📖][h]  |

[b]: https://mrewyorg.github.io/Botge/user-guide/chat-emotes/
[a]: https://mrewyorg.github.io/Botge/user-guide/activity-and-guess/
[n]: https://mrewyorg.github.io/Botge/user-guide/
[q]: https://mrewyorg.github.io/Botge/science/quantum/
[c]: https://mrewyorg.github.io/Botge/science/chemistry/
[an]: https://mrewyorg.github.io/Botge/science/analysis/
[rb]: https://mrewyorg.github.io/Botge/science/robotics/
[ob]: https://mrewyorg.github.io/Botge/science/orbital/
[fm]: https://mrewyorg.github.io/Botge/science/
[h]: https://mrewyorg.github.io/Botge/hosting/botge-control/
[rs]: https://img.shields.io/badge/Rust-000000?logo=rust&logoColor=white
[ts]: https://img.shields.io/badge/TypeScript-3178C6?logo=typescript&logoColor=white
[go]: https://img.shields.io/badge/Go-00ADD8?logo=go&logoColor=white
[sw]: https://img.shields.io/badge/Swift-F05138?logo=swift&logoColor=white
[kt]: https://img.shields.io/badge/Kotlin-7F52FF?logo=kotlin&logoColor=white
[cs]: https://img.shields.io/badge/C%23-239120?logo=csharp&logoColor=white
[qs]: https://img.shields.io/badge/Q%23-5C2D91
[py]: https://img.shields.io/badge/Python-3776AB?logo=python&logoColor=white
[ln]: https://img.shields.io/badge/Lean-3B5BDB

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
`compose.quantum.yaml`, `compose.chemistry.yaml`, `compose.analysis.yaml`, `compose.robotics.yaml`,
`compose.orbital.yaml` and `compose.build.yaml` overlays, for example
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
  ([Project History](https://mrewyorg.github.io/Botge/development/history/))
- [Science & Proofs](https://mrewyorg.github.io/Botge/science/)
  ([PDF papers](https://mrewyorg.github.io/Botge/papers/))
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
