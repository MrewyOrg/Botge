"""Verify Botge GitHub and Compose backups with deterministic offline fixtures."""

import hashlib
import json
import shutil
import subprocess
import tarfile
from pathlib import Path
from typing import BinaryIO
from unittest.mock import patch

import pytest
from botge_dev.ops import backup_compose
from botge_dev.ops import backup_github as backup

REMOTE = 'test:github/Botge'
OLD = 'botge-20000101T000000Z-00000000'
ASSET = b'release asset'
ASSET_DIGEST = 'sha256:' + hashlib.sha256(ASSET).hexdigest()


def graph_page(nodes: list[object], *, more: bool = False) -> object:
    """Build a GraphQL page with the same connection aliases as the export queries."""
    return {'data': {'result': {'items': {'nodes': nodes, 'pageInfo': {'hasNextPage': more}}}}}


class FakeTools:
    """Provide deterministic responses and store uploaded files in a temporary directory."""

    def __init__(self, drive: Path) -> None:
        """Seed one completed snapshot for retention to remove."""
        self.drive = drive
        prior = drive / OLD
        prior.mkdir(parents=True)
        (prior / backup.CHECKSUM).touch()
        (prior / backup.ARCHIVE).touch()
        self.fail_check = False
        self.remove_checksum = False
        self.asset = ASSET
        self.calls: list[tuple[str, ...]] = []

    def run(self, *args: str, output: BinaryIO | None = None) -> bytes:
        """Dispatch Git, GitHub, and rclone fixture calls."""
        self.calls.append(args)
        if args[0] == 'git':
            if 'clone' in args:
                mirror = Path(args[-1])
                mirror.mkdir()
                (mirror / 'HEAD').write_text('ref: refs/heads/main\n', encoding='utf-8')
            return b''
        if args[0] == 'rclone':
            return self.rclone(args)
        if output is not None:
            output.write(self.asset)
            return b''
        if 'graphql' in args:
            return json.dumps(self.graphql(args)).encode()
        endpoint = args[-1].removeprefix(backup.REPO_API)
        return json.dumps(self.rest(endpoint)).encode()

    def rclone(self, args: tuple[str, ...]) -> bytes:
        """Represent encrypted remote operations with a deterministic local file store."""
        _, command, *fields = args
        match command:
            case 'listremotes':
                return b'test:\n'
            case 'copy':
                archive = self.drive / fields[1].rsplit('/', 1)[1]
                archive.mkdir()
                shutil.copyfile(Path(fields[0]) / backup.ARCHIVE, archive / backup.ARCHIVE)
            case 'cryptcheck':
                if self.fail_check:
                    raise subprocess.CalledProcessError(7, args)
                remote = self.drive / fields[1].rsplit('/', 1)[1] / backup.ARCHIVE
                local = Path(fields[0]) / backup.ARCHIVE
                assert local.read_bytes() == remote.read_bytes()
            case 'copyto':
                if not self.remove_checksum:
                    shutil.copyfile(fields[0], self.remote_file(fields[1]))
            case 'lsf':
                listing = [str(path.relative_to(self.drive)) for path in self.drive.glob('*/*')]
                return '\n'.join(
                    [*listing, 'unrelated/SHA256SUMS', 'nested/extra/SHA256SUMS']
                ).encode()
            case 'deletefile':
                self.remote_file(fields[0]).unlink()
            case 'rmdir':
                (self.drive / fields[0].rsplit('/', 1)[1]).rmdir()
            case _:
                raise AssertionError(command)
        return b''

    def remote_file(self, destination: str) -> Path:
        """Resolve one object path under the fixture's Drive folder."""
        prefix = REMOTE + '/'
        if not destination.startswith(prefix):
            raise AssertionError(destination)
        return self.drive / destination.removeprefix(prefix)

    @staticmethod
    def rest(endpoint: str) -> object:
        """Provide paginated and single-object responses for supported REST endpoints."""
        path = endpoint.partition('?')[0]
        routes: dict[str, object] = {
            '': {
                'full_name': backup.REPOSITORY,
                'default_branch': 'main',
                'has_wiki': True,
                'has_discussions': True,
            },
            '/rulesets': [[{'id': 4}]],
            '/rulesets/4': {'id': 4, 'name': 'Inherited policy'},
            '/actions/permissions': {'allowed_actions': 'selected'},
            '/actions/permissions/workflow': {'default_workflow_permissions': 'read'},
            '/actions/permissions/selected-actions': {'github_owned_allowed': True},
            '/environments': [
                {
                    'environments': [
                        {
                            'id': 8,
                            'name': 'stage / test',
                            'deployment_branch_policy': {'custom_branch_policies': True},
                        },
                        {'id': 9, 'name': 'production', 'deployment_branch_policy': None},
                    ]
                }
            ],
            '/environments/stage%20%2F%20test/deployment-branch-policies': [
                {'branch_policies': [{'name': 'main'}]}
            ],
            '/releases': [[{'id': 50}]],
            '/releases/50/assets': [[{'id': 31, 'size': len(ASSET), 'digest': ASSET_DIGEST}]],
            '/pulls': [[{'number': 15}], [{'number': 17}]],
            '/pulls/17/reviews': [[{'state': 'APPROVED'}]],
        }
        if path in routes:
            return routes[path]
        empty: list[object] = []
        for key in ('secrets', 'variables'):
            if path.endswith(key):
                return [{key: empty}]
        return [empty]

    @staticmethod
    def graphql(args: tuple[str, ...]) -> object:
        """Exercise multi-page discussion results and per-comment reply queries."""
        query = next(arg for arg in args if arg.startswith('query='))
        if 'branchProtectionRules' in query:
            return [graph_page([{'pattern': 'main'}])]
        if 'items: discussions' in query:
            return [
                graph_page([{'id': 'a', 'number': 10}], more=True),
                graph_page([{'id': 'b', 'number': 20}]),
            ]
        if 'id=a' in args:
            return [graph_page([{'id': 'c', 'replies': {'totalCount': 1}}])]
        if 'id=b' in args:
            return [graph_page([{'id': 'd', 'replies': {'totalCount': 0}}])]
        if 'id=c' in args:
            return [graph_page([{'body': 'Thread reply'}])]
        raise AssertionError(query)


def test_backup_and_restore(tmp_path: Path) -> None:
    """Recover a verified archive and retain only completed snapshots in the window."""
    fake = FakeTools(tmp_path)
    with (
        patch.object(backup, '_run', side_effect=fake.run),
        patch.object(backup.shutil, 'which', return_value='/fixture/tool'),
    ):
        backup.backup_github_command(REMOTE, keep=1)
    assert not (tmp_path / OLD).exists()
    marker = next(tmp_path.glob(f'*/{backup.CHECKSUM}'))
    archive = marker.parent / backup.ARCHIVE
    assert (
        marker.read_text(encoding='utf-8').split()[0]
        == hashlib.sha256(archive.read_bytes()).hexdigest()
    )
    restored = tmp_path / 'restored'
    with tarfile.open(archive, 'r:gz') as snapshot:
        snapshot.extractall(restored, filter='data')
    manifest = json.loads((restored / 'manifest.json').read_text(encoding='utf-8'))
    assert manifest['snapshot'] == marker.parent.name
    assert (restored / 'Botge.git/HEAD').is_file()
    assert (restored / 'Botge.wiki.git/HEAD').is_file()
    assert (restored / 'releases/assets/31').read_bytes() == ASSET
    assert (restored / 'settings/environments/8/branches.json').is_file()
    assert (restored / 'history/reviews/17.json').is_file()
    assert (restored / 'history/discussions/10/replies-0.json').is_file()
    assert any('/environments/stage%20%2F%20test/' in call[-1] for call in fake.calls)


@pytest.mark.parametrize(
    'failure', ['asset size', 'asset digest', 'verification', 'remote listing']
)
def test_backup_failures_keep_previous_snapshots(tmp_path: Path, failure: str) -> None:
    """Preserve earlier backups on an asset, upload verification, or marker failure."""
    fake = FakeTools(tmp_path)
    if failure == 'asset size':
        fake.asset = b'short'
    if failure == 'asset digest':
        fake.asset = b'x' * len(ASSET)
    fake.fail_check = failure == 'verification'
    fake.remove_checksum = failure == 'remote listing'
    with (
        patch.object(backup, '_run', side_effect=fake.run),
        patch.object(backup.shutil, 'which', return_value='/fixture/tool'),
        pytest.raises(SystemExit) as exc,
    ):
        backup.backup_github_command(REMOTE, keep=1)
    assert 'backup failed' in str(exc.value)
    assert list(tmp_path.glob('*/SHA256SUMS')) == [tmp_path / OLD / 'SHA256SUMS']
    assert not any('deletefile' in call for call in fake.calls)


@pytest.mark.parametrize(
    ('route', 'payload'),
    [
        (backup.REPO_API, {'full_name': 'Other/Repo'}),
        (backup.REPO_API, {'full_name': backup.REPOSITORY, 'default_branch': 'main'}),
        ('/rulesets?', {}),
        ('/rulesets?', []),
        ('/rulesets?', [None]),
        ('/rulesets?', [[False]]),
        ('/rulesets?', [[{'id': True}]]),
        ('/rulesets?', [[{'id': 0}]]),
        ('/rulesets?', [[{'id': '../escape'}]]),
        ('/environments?', [{'environments': [{'name': ''}]}]),
        ('graphql', []),
        ('graphql', [{'errors': [{'message': 'denied'}]}]),
        ('graphql', [graph_page([], more=True)]),
    ],
)
def test_invalid_export_data(tmp_path: Path, route: str, payload: object) -> None:
    """Abort on malformed JSON, invalid IDs, and incomplete API pages."""
    fake = FakeTools(tmp_path)

    def invalid_response(*args: str, output: BinaryIO | None = None) -> bytes:
        if args[0] == 'gh' and (
            args[-1] == route or route in args or (route.startswith('/') and route in args[-1])
        ):
            return json.dumps(payload).encode()
        return fake.run(*args, output=output)

    with (
        patch.object(backup, '_run', side_effect=invalid_response),
        patch.object(backup.shutil, 'which', return_value='/fixture/tool'),
        pytest.raises(SystemExit) as exc,
    ):
        backup.backup_github_command(REMOTE)
    assert 'backup failed' in str(exc.value)
    assert not any('copy' in call for call in fake.calls)


@pytest.mark.parametrize(
    ('remote', 'keep'),
    [
        ('bad', 30),
        ('remote:/root', 30),
        ('remote:.', 30),
        ('remote:folder/../archive', 30),
        ('remote:a/./b', 30),
        ('remote:a/../b', 30),
        (REMOTE, 0),
        (REMOTE, 10000),
        (REMOTE, -8),
    ],
)
def test_github_backup_cli_validation(remote: str, keep: int) -> None:
    """Reject invalid destination paths and retention counts before running tools."""
    with (
        patch.object(backup, '_run') as runner,
        pytest.raises(SystemExit),
    ):
        backup.backup_github_command(remote, keep=keep)
    runner.assert_not_called()


def test_tool_lookup_and_subprocess_environment(monkeypatch: pytest.MonkeyPatch) -> None:
    """Require tools and a crypt remote, and ignore inherited GitHub debug settings."""
    with (
        patch.object(backup.shutil, 'which', return_value=None),
        pytest.raises(SystemExit, match='Install git'),
    ):
        backup.backup_github_command(REMOTE)

    monkeypatch.setenv('GH_DEBUG', 'api')
    monkeypatch.setenv('GH_REPO', 'Other/Repo')
    with (
        patch.object(backup.shutil, 'which', return_value='/fixture/tool'),
        patch.object(backup.subprocess, 'run') as runner,
    ):
        runner.return_value.stdout = b'other:\n'
        with pytest.raises(SystemExit, match='configured rclone crypt remote'):
            backup.backup_github_command(REMOTE + '/')
    assert runner.call_args.args[0] == ('rclone', 'listremotes', '--type', 'crypt', '--exact')
    assert runner.call_args.kwargs['check'] is True
    assert 'GH_DEBUG' not in runner.call_args.kwargs['env']
    assert 'GH_REPO' not in runner.call_args.kwargs['env']


def test_compose_backup_data_dir_and_flow(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Verify Compose data-dir checks, locking, and backup creation."""
    assert backup_compose.is_expected_data_dir({'Env': ['BOTGE_DATA_DIR=/app/data']})
    assert backup_compose.is_expected_data_dir(
        {'WorkingDir': '/app', 'Env': ['BOTGE_DATA_DIR=./data']}
    )
    assert not backup_compose.is_expected_data_dir(
        {'WorkingDir': '/other', 'Env': ['BOTGE_DATA_DIR=data']}
    )
    assert not backup_compose.is_expected_data_dir('not-a-dict')
    assert not backup_compose.is_expected_data_dir({'Env': 'bad'})
    assert not backup_compose.is_expected_data_dir({'Env': ['OTHER=1']})

    existing = tmp_path / 'exists'
    existing.mkdir()
    with pytest.raises(SystemExit, match='existing backups'):
        backup_compose.backup_compose_command(existing)

    with pytest.raises(SystemExit, match='commas or newlines'):
        backup_compose.backup_compose(tmp_path / 'bad,dir')

    with (
        patch.object(backup_compose.sys, 'platform', 'win32'),
        pytest.raises(SystemExit, match='POSIX host'),
    ):
        backup_compose.backup_compose(tmp_path / 'win-out')

    target = tmp_path / 'backup-out'
    monkeypatch.delenv('BOTGE_DIR', raising=False)
    with pytest.raises(SystemExit, match='BOTGE_DIR'):
        backup_compose.backup_compose(target)

    botge_dir = tmp_path / 'install'
    botge_dir.mkdir()
    (botge_dir / '.botge-image').write_text(f'mrewy/botge@sha256:{"a" * 64}\n', encoding='utf-8')
    lock_file = tmp_path / 'control.lock'
    monkeypatch.setenv('BOTGE_DIR', str(botge_dir))
    monkeypatch.setenv('BOTGE_CONTROL_LOCK', str(lock_file))

    def fake_docker(_docker: str, args: list[str], **_kwargs: object) -> str:
        if args[:2] == ['compose', 'ps']:
            return 'container-123'
        if args[:2] == ['inspect', '--format'] and 'Config' in args[2]:
            return json.dumps({'Env': ['BOTGE_DATA_DIR=/app/data']})
        if args[:2] == ['inspect', '--format'] and '.Image' in args[2]:
            return 'sha256:img'
        if args[0] == 'cp':
            Path(args[2].split(':', 1)[-1]).write_bytes(b'redb-bytes')
        return ''

    with (
        patch.object(backup_compose, 'require_tool', return_value='/usr/bin/docker'),
        patch.object(backup_compose, '_run_docker', side_effect=fake_docker),
        patch.object(
            backup_compose.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['docker'], 0),
        ),
    ):
        backup_compose.backup_compose(target)
    assert (target / 'image-id').read_text(encoding='utf-8') == 'sha256:img\n'
    expected_digest = hashlib.sha256(b'redb-bytes').hexdigest()
    assert (target / 'SHA256SUMS').read_text(encoding='utf-8') == f'{expected_digest}  botge.redb\n'

    # Missing BOTGE_CONTROL_LOCK
    target2 = tmp_path / 'backup-out-2'
    monkeypatch.delenv('BOTGE_CONTROL_LOCK', raising=False)
    with pytest.raises(SystemExit, match='BOTGE_CONTROL_LOCK'):
        backup_compose.backup_compose(target2)

    # Invalid .botge-image
    monkeypatch.setenv('BOTGE_CONTROL_LOCK', str(lock_file))
    (botge_dir / '.botge-image').write_text('bad-image\n', encoding='utf-8')
    with (
        patch.object(backup_compose, 'require_tool', return_value='/usr/bin/docker'),
        pytest.raises(SystemExit, match='Invalid pinned image'),
    ):
        backup_compose.backup_compose(target2)

    # Empty container (not running)
    (botge_dir / '.botge-image').unlink()
    with (
        patch.object(backup_compose, 'require_tool', return_value='/usr/bin/docker'),
        patch.object(backup_compose, '_run_docker', return_value=''),
        pytest.raises(SystemExit, match='Botge must be running'),
    ):
        backup_compose.backup_compose(target2)


def test_compose_backup_restart_and_verify_failures(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Propagate restart failure and still restart when offline verification fails."""
    botge_dir = tmp_path / 'install'
    botge_dir.mkdir()
    lock_file = tmp_path / 'control.lock'
    monkeypatch.setenv('BOTGE_DIR', str(botge_dir))
    monkeypatch.setenv('BOTGE_CONTROL_LOCK', str(lock_file))

    def fake_docker(_docker: str, args: list[str], **_kwargs: object) -> str:
        if args[:2] == ['compose', 'ps']:
            return 'container-123'
        if args[:2] == ['inspect', '--format'] and 'Config' in args[2]:
            return json.dumps({'Env': ['BOTGE_DATA_DIR=/app/data']})
        if args[:2] == ['inspect', '--format'] and '.Image' in args[2]:
            return 'sha256:img'
        if args[0] == 'cp':
            Path(args[2].split(':', 1)[-1]).write_bytes(b'redb-bytes')
        return ''

    target_restart_fail = tmp_path / 'backup-restart-fail'
    with (
        patch.object(backup_compose, 'require_tool', return_value='/usr/bin/docker'),
        patch.object(backup_compose, '_run_docker', side_effect=fake_docker),
        patch.object(
            backup_compose.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['docker'], 4),
        ),
        pytest.raises(SystemExit) as restart_exc,
    ):
        backup_compose.backup_compose(target_restart_fail)
    assert restart_exc.value.code == 4
    assert not (target_restart_fail / 'SHA256SUMS').exists()

    def fail_verify(_docker: str, args: list[str], **_kwargs: object) -> str:
        if args[0] == 'run':
            raise SystemExit(7)
        return fake_docker(_docker, args)

    target_verify_fail = tmp_path / 'backup-verify-fail'
    with (
        patch.object(backup_compose, 'require_tool', return_value='/usr/bin/docker'),
        patch.object(backup_compose, '_run_docker', side_effect=fail_verify),
        patch.object(
            backup_compose.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['docker'], 0),
        ) as restart_mock,
        pytest.raises(SystemExit) as verify_exc,
    ):
        backup_compose.backup_compose(target_verify_fail)
    assert verify_exc.value.code == 7
    restart_mock.assert_called_once()
