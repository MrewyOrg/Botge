"""`botge-dev web` thin delegate to root `npm` web/TS scripts."""

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool, run

app = cyclopts.App(name='web', help='Web, TypeScript, and Vitest checks via npm.')


def _npm_run(script: str) -> None:
    run((require_tool('npm'), 'run', script), cwd=repo_root())


@app.command(name='check')
def check_command() -> None:
    """Run static web checks and Vitest suite (`npm run check`)."""
    _npm_run('check')


@app.command(name='static')
def static_command() -> None:
    """Run typecheck, ESLint, Stylelint, and knip (`npm run check:static`)."""
    _npm_run('check:static')


@app.command(name='test')
def test_command() -> None:
    """Run Vitest once (`npm test -- --run`)."""
    run((require_tool('npm'), 'test', '--', '--run'), cwd=repo_root())


@app.command(name='coverage')
def coverage_command() -> None:
    """Run Vitest with coverage (`npm run test:coverage`)."""
    _npm_run('test:coverage')
