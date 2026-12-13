"""Create a verified offline backup of the Compose bot database."""

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Annotated, cast

import cyclopts

from botge_dev.core.process import require_tool, run

IMAGE_PATTERN = re.compile(r'^mrewy/botge@sha256:[a-f0-9]{64}$')
RELATIVE_DATA_DIRS = frozenset({'data', 'data/', './data', './data/'})


def is_expected_data_dir(config: object) -> bool:
    """Return whether a running container's Config uses `/app/data` as `BOTGE_DATA_DIR`."""
    if not isinstance(config, dict):
        return False
    config_map = cast('dict[str, object]', config)
    env_entries = config_map.get('Env')
    data_dir = 'data'
    if isinstance(env_entries, list):
        for item in cast('list[object]', env_entries):
            if isinstance(item, str) and item.startswith('BOTGE_DATA_DIR='):
                data_dir = item.removeprefix('BOTGE_DATA_DIR=')
    if data_dir in {'/app/data', '/app/data/'}:
        return True
    return config_map.get('WorkingDir') == '/app' and data_dir in RELATIVE_DATA_DIRS


def _run_docker(
    docker: str, args: list[str], *, cwd: Path, env: dict[str, str], capture: bool = True
) -> str:
    """Run a docker command and return stripped stdout."""
    result = run((docker, *args), cwd=cwd, env=env, capture_output=capture)
    return result.stdout.strip() if capture else ''


def _copy_and_verify(
    docker: str,
    container: str,
    image: str,
    resolved_dir: Path,
    env: dict[str, str],
) -> None:
    """Stop the bot, copy `botge.redb`, verify it offline, and restart the container."""
    cwd = Path(env['BOTGE_DIR'])
    body_failed = False
    try:
        _run_docker(
            docker, ['compose', 'stop', '--timeout', '60', 'botge'], cwd=cwd, env=env, capture=False
        )
        db_path = resolved_dir / 'botge.redb'
        _run_docker(
            docker,
            ['cp', f'{container}:/app/data/botge.redb', str(db_path)],
            cwd=cwd,
            env=env,
            capture=False,
        )
        db_path.chmod(0o600)
        uid_gid = f'{os.getuid()}:{os.getgid()}'
        _run_docker(
            docker,
            [
                'run',
                '--rm',
                '--network',
                'none',
                '--read-only',
                '--cap-drop',
                'ALL',
                '--user',
                uid_gid,
                '--mount',
                f'type=bind,src={db_path},dst=/backup.redb,readonly',
                '--entrypoint',
                '/app/botge',
                image,
                '--verify-database',
                '/backup.redb',
            ],
            cwd=cwd,
            env=env,
            capture=False,
        )
    except BaseException:
        body_failed = True
        raise
    finally:
        restart = subprocess.run(  # noqa: S603 - Fixed docker compose start recovery.
            [docker, 'compose', 'start', '--wait', '--wait-timeout', '120', 'botge'],
            cwd=cwd,
            env=env,
            stdout=sys.stderr,
            check=False,
        )
        if restart.returncode != 0 and not body_failed:
            raise SystemExit(restart.returncode)


def _validated_env() -> tuple[Path, Path]:
    """Validate platform, required env vars, and POSIX lock path for Compose backups."""
    if sys.platform == 'win32':
        msg = 'Compose backup requires a POSIX host for file locking and container user mapping.'
        raise SystemExit(msg)
    botge_dir_raw = os.environ.get('BOTGE_DIR')
    if not botge_dir_raw:
        msg = 'Set BOTGE_DIR to the installation directory.'
        raise SystemExit(msg)
    lock_path_raw = os.environ.get('BOTGE_CONTROL_LOCK')
    if not lock_path_raw:
        msg = 'Set BOTGE_CONTROL_LOCK to the same lock used by the control handler.'
        raise SystemExit(msg)
    return Path(botge_dir_raw), Path(lock_path_raw)


def _pinned_compose_env(botge_dir: Path) -> dict[str, str]:
    """Copy environment and apply validated `.botge-image` pin when present."""
    env = dict(os.environ)
    image_file = botge_dir / '.botge-image'
    if image_file.is_file():
        pinned_image = image_file.read_text(encoding='utf-8').strip()
        if not IMAGE_PATTERN.fullmatch(pinned_image):
            msg = f'Invalid pinned image in {image_file}'
            raise SystemExit(msg)
        env['BOTGE_IMAGE'] = pinned_image
    return env


def backup_compose(backup_dir: Path) -> None:
    """Stop the Compose bot briefly, copy `botge.redb`, verify it offline, and restart."""
    resolved_dir = backup_dir.resolve()
    if any(ch in str(resolved_dir) for ch in (',', '\n', '\r')):
        msg = 'Backup directory path must not contain commas or newlines.'
        raise SystemExit(msg)
    if resolved_dir.exists():
        msg = 'Choose a new backup directory; existing backups are never overwritten.'
        raise SystemExit(msg)
    botge_dir, lock_path = _validated_env()

    docker = require_tool('docker')
    env = _pinned_compose_env(botge_dir)

    with lock_path.open('a', encoding='utf-8') as lock_handle:
        import fcntl  # noqa: PLC0415 - POSIX-only locking imported after platform guard.

        try:
            fcntl.flock(lock_handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as exc:
            msg = 'Another deployment or import is active.'
            raise SystemExit(msg) from exc

        container = _run_docker(
            docker, ['compose', 'ps', '-q', '--status', 'running', 'botge'], cwd=botge_dir, env=env
        )
        if not container:
            msg = 'Botge must be running before this backup operation.'
            raise SystemExit(msg)

        raw_config = _run_docker(
            docker, ['inspect', '--format', '{{json .Config}}', container], cwd=botge_dir, env=env
        )
        if not is_expected_data_dir(json.loads(raw_config)):
            msg = (
                'Backup requires /app/data as the running database directory. '
                'Botge was not stopped.'
            )
            raise SystemExit(msg)

        image = _run_docker(
            docker, ['inspect', '--format', '{{.Image}}', container], cwd=botge_dir, env=env
        )
        previous_umask = os.umask(0o077)
        try:
            try:
                resolved_dir.mkdir(mode=0o700)
            except FileExistsError as exc:
                msg = 'Choose a new backup directory; existing backups are never overwritten.'
                raise SystemExit(msg) from exc
            _copy_and_verify(docker, container, image, resolved_dir, env)

            (resolved_dir / 'image-id').write_text(f'{image}\n', encoding='utf-8')
            with (resolved_dir / 'botge.redb').open('rb') as db_handle:
                digest = hashlib.file_digest(db_handle, 'sha256').hexdigest()
            (resolved_dir / 'SHA256SUMS').write_text(f'{digest}  botge.redb\n', encoding='utf-8')
            print(f'Verified offline backup: {resolved_dir}')
        finally:
            os.umask(previous_umask)


def backup_compose_command(
    backup_dir: Annotated[Path, cyclopts.Parameter(help='New backup directory to create.')],
) -> None:
    """Create a verified offline backup of the Compose bot database."""
    backup_compose(backup_dir)
