---
title: GitHub Backup & Recovery
description: Encrypted repository backups to Google Drive using rclone and botge-dev.
sidebar:
  order: 5
---

The GitHub backup reads `MrewyOrg/Botge` from GitHub and writes encrypted snapshots to an existing
Google Drive account. It includes published Git refs, release assets, repository settings, rulesets,
branch protection, deployment environments, Actions variables and secret names, issues, PRs,
reviews, and discussion threads.

Keep the live database, local working tree, Docker Hub images, GitHub Projects, and embedded binary
attachments outside this job.

## Configure and run

1. Install Git, [GitHub CLI](https://cli.github.com/), and a current
   [rclone](https://rclone.org/install/). Use the repository's Python setup or Python 3.15. Pass a
   fine-grained token with read access to repository administration, contents, issues, pull
   requests, discussions, environments, secrets metadata, and variables via `GH_TOKEN` or `gh` CLI
   credentials.
2. Run `rclone config` to create a [Google Drive remote](https://rclone.org/drive/), then a
   [crypt remote](https://rclone.org/crypt/) wrapping a private folder on that remote (examples use
   `botge-crypt`). Save both encryption passwords in your password manager.
3. Run one foreground backup from the repository root:

   ```sh
   .venv/bin/botge-dev ops backup-github botge-crypt:github/Botge
   ```

   Each successful run creates a dated folder containing `botge.tar.gz` and `SHA256SUMS` and keeps
   the newest 30 completed snapshots by default (pass a second argument to override).

## Schedule on macOS

Copy `scripts/assets/org.mrewy.botge-github-backup.plist` to
`~/Library/LaunchAgents/org.mrewy.botge-github-backup.plist` and replace placeholder paths with
absolute paths to `.venv/bin/botge-dev` and the log files. The template runs at 03:30 local time:

```sh
agent="$HOME/Library/LaunchAgents/org.mrewy.botge-github-backup.plist"
domain="gui/$(id -u)"
plutil -lint "$agent"
launchctl bootstrap "$domain" "$agent"
launchctl kickstart "$domain/org.mrewy.botge-github-backup"
```

## Restore from Google Drive

Verify the checksum before unpacking into a private directory:

```sh
umask 077
mkdir botge-recovery
cd botge-recovery
rclone copy 'botge-crypt:github/Botge/SNAPSHOT_NAME' .
shasum -a 256 -c SHA256SUMS
mkdir snapshot
tar -xzf botge.tar.gz -C snapshot
git -C snapshot/Botge.git fsck --full --no-dangling
git -C snapshot/Botge.git show-ref --verify refs/heads/main
git -C snapshot/Botge.git show-ref --verify refs/heads/dev
```

1. Create an empty recovery repository with Actions disabled before pushing branches and tags.
2. Reconstruct release assets from `releases/assets/` and inspect historical records in `history/`.
3. Reapply supported settings from `settings/` and recreate external integrations and secrets before
   resuming deployments.
