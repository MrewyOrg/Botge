"""Stage Activity browser assets and run Go Activity server checks."""

import json
import os
import tempfile
from pathlib import Path
from typing import Annotated, cast

import cyclopts

from botge_dev.client.bindings import ensure_wasm_built
from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool, run

STAGE_ENV_FLAGS = {
    'VITE_ENABLE_ACTIVITY_CATALOG': 'true',
    'VITE_ENABLE_ACTIVITY_ADDS': 'true',
    'VITE_ENABLE_ACTIVITY_SETTINGS': 'true',
    'VITE_ENABLE_ACTIVITY_GAME': 'true',
    'VITE_ENABLE_7TV_DISCOVERY': 'true',
}


def verify_stdlib_only_imports(raw_stream: str) -> None:
    """Reject any non-stdlib, non-local dependency in `go list -deps -json` output."""
    decoder = json.JSONDecoder()
    index = 0
    length = len(raw_stream)
    seen_entries = False
    while index < length:
        while index < length and raw_stream[index].isspace():
            index += 1
        if index >= length:
            break
        try:
            item, index = decoder.raw_decode(raw_stream, index)
        except json.JSONDecodeError as exc:
            fail(f'Invalid Go dependency JSON stream: {exc}')
        if not isinstance(item, dict):
            continue
        seen_entries = True
        item_map = cast('dict[str, object]', item)
        if item_map.get('Standard'):
            continue
        module = item_map.get('Module')
        module_path = (
            cast('dict[str, object]', module).get('Path') if isinstance(module, dict) else None
        )
        if module_path != 'github.com/MrewyOrg/Botge/activity/server':
            import_path = item_map.get('ImportPath', '<unknown>')
            fail(f'Activity origin imports a non-standard dependency: {import_path}')
    if not seen_entries:
        fail('Go dependency stream contained no package entries.')


def _build_binary(go: str, server: Path, output: Path, *, env: dict[str, str]) -> None:
    build_env = {**env, 'CGO_ENABLED': '0', 'GOOS': 'linux', 'GOARCH': 'amd64'}
    run(
        (
            go,
            '-C',
            str(server),
            'build',
            '-trimpath',
            '-mod=readonly',
            '-o',
            str(output),
            './cmd/activity-server',
        ),
        env=build_env,
    )


def _check_vulnerabilities(go: str, server: Path, binary: Path, *, env: dict[str, str]) -> None:
    tools = server / 'tools'
    run((go, '-C', str(tools), 'tool', 'govulncheck', '-C', str(server), './...'), env=env)
    run((go, '-C', str(tools), 'tool', 'govulncheck', '-mode', 'binary', str(binary)), env=env)


def stage_command() -> None:
    """Build Activity production bundle with all flags and stage Go origin assets."""
    root = repo_root()
    ensure_wasm_built(root)
    npm = require_tool('npm')
    node = require_tool('node')
    env = {**os.environ, **STAGE_ENV_FLAGS}
    run((npm, 'run', 'build', '-w', 'activity', '--', '--manifest'), cwd=root, env=env)
    run((node, 'activity/scripts/stage-server-site.ts'), cwd=root, env=env)


def check_command(
    *,
    vulnerabilities_only: Annotated[
        bool,
        cyclopts.Parameter(help='Only build Linux AMD64 binary and run govulncheck.'),
    ] = False,
) -> None:
    """Run Go Activity server static checks, race tests, coverage gate, and govulncheck."""
    root = repo_root()
    go = require_tool('go')
    server = root / 'activity' / 'server'
    tools = server / 'tools'
    reports = root / 'coverage' / 'go'

    with tempfile.TemporaryDirectory(prefix='botge-server-check-') as temporary:
        scratch = Path(temporary)
        sub_cover = scratch / 'subprocess'
        sub_cover.mkdir(parents=True, exist_ok=True)
        reports.mkdir(parents=True, exist_ok=True)

        env = {
            **os.environ,
            'GOTOOLCHAIN': 'local',
            'GOWORK': 'off',
            'CGO_ENABLED': '1',
            'BOTGE_GO_COVERDIR': str(sub_cover),
        }
        binary = scratch / 'activity-server'
        if vulnerabilities_only:
            _build_binary(go, server, binary, env=env)
            _check_vulnerabilities(go, server, binary, env=env)
            return

        golangci = require_tool('golangci-lint')
        run((golangci, 'config', 'verify'), cwd=server, env=env)
        for module in (server, tools):
            run((go, '-C', str(module), 'mod', 'tidy', '-diff'), cwd=root, env=env)
            run((go, '-C', str(module), 'mod', 'verify'), cwd=root, env=env)
            run((golangci, 'run', './...'), cwd=module, env=env)
            run((go, '-C', str(module), 'vet', '-mod=readonly', './...'), cwd=root, env=env)
            run((go, '-C', str(module), 'fix', '-diff', './...'), cwd=root, env=env)

        sources = run(
            (
                go,
                '-C',
                str(server),
                'list',
                '-mod=readonly',
                '-f',
                r'{{range .GoFiles}}{{$.Dir}}/{{.}}{{"\n"}}{{end}}',
                './...',
            ),
            cwd=root,
            env=env,
            capture_output=True,
        ).stdout
        run((go, '-C', str(tools), 'test', '-mod=readonly', './fielddocs'), cwd=root, env=env)
        run(
            (go, '-C', str(tools), 'run', '-mod=readonly', './fielddocs'),
            cwd=root,
            env=env,
            input_text=sources,
        )

        _build_binary(go, server, binary, env=env)
        deps_json = run(
            (
                go,
                '-C',
                str(server),
                'list',
                '-deps',
                '-json',
                '-mod=readonly',
                './cmd/activity-server',
            ),
            cwd=root,
            env=env,
            capture_output=True,
        ).stdout
        verify_stdlib_only_imports(deps_json)

        native_out = reports / 'native.out'
        subprocess_out = reports / 'subprocess.out'
        run(
            (
                go,
                '-C',
                str(server),
                'test',
                '-mod=readonly',
                '-race',
                '-shuffle=on',
                '-count=1',
                '-covermode=atomic',
                '-coverpkg=./...',
                f'-coverprofile={native_out}',
                './...',
            ),
            cwd=root,
            env=env,
        )
        run(
            (go, 'tool', 'covdata', 'textfmt', f'-i={sub_cover}', f'-o={subprocess_out}'),
            cwd=root,
            env=env,
        )

        cov_res = run(
            (
                go,
                '-C',
                str(tools),
                'tool',
                'go-test-coverage',
                '--source-dir',
                str(server),
                '--profile',
                f'{native_out},{subprocess_out}',
                '--threshold-file',
                '90',
            ),
            cwd=root,
            env=env,
            check=False,
            capture_output=True,
        )
        (reports / 'report.txt').write_text(cov_res.stdout + cov_res.stderr, encoding='utf-8')
        print(cov_res.stdout + cov_res.stderr, end='')
        if cov_res.returncode != 0:
            raise SystemExit(cov_res.returncode)
        _check_vulnerabilities(go, server, binary, env=env)
