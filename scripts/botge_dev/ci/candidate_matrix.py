"""Build the native container candidate matrix JSON for release workflows."""

import json
from pathlib import Path
from typing import Annotated

import cyclopts


def _parse_flag(value: str, name: str) -> bool:
    """Parse a GitHub Actions boolean string ('true' or 'false')."""
    if value == 'true':
        return True
    if value == 'false':
        return False
    msg = f'Expected "true" or "false" for --{name}, got {value!r}'
    raise ValueError(msg)


def build_matrix(  # noqa: PLR0913 - One flag per release image.
    *,
    bot: bool = False,
    activity: bool = False,
    quantum: bool = False,
    chemistry: bool = False,
    analysis: bool = False,
    robotics: bool = False,
    orbital: bool = False,
) -> dict[str, list[dict[str, str]]]:
    """Return the `{include: [...]}` matrix for the requested candidate images."""
    include: list[dict[str, str]] = []
    if bot:
        include.extend(
            (
                {
                    'id': 'bot-amd64',
                    'name': 'Rust bot AMD64',
                    'runner': 'ubuntu-24.04',
                    'arch': 'amd64',
                    'file': 'Dockerfile',
                    'repository': 'docker.io/mrewy/botge',
                },
                {
                    'id': 'bot-arm64',
                    'name': 'Rust bot ARM64',
                    'runner': 'ubuntu-24.04-arm',
                    'arch': 'arm64',
                    'file': 'Dockerfile',
                    'repository': 'docker.io/mrewy/botge',
                },
            )
        )
    if activity:
        include.append(
            {
                'id': 'activity-amd64',
                'name': 'Activity server AMD64',
                'runner': 'ubuntu-24.04',
                'arch': 'amd64',
                'file': 'activity/server/Dockerfile',
            }
        )
    if quantum:
        include.extend(
            (
                {
                    'id': 'quantum-amd64',
                    'name': 'Quantum sidecar AMD64',
                    'runner': 'ubuntu-24.04',
                    'arch': 'amd64',
                    'file': 'quantum/Dockerfile',
                    'repository': 'docker.io/mrewy/botge-quantum',
                },
                {
                    'id': 'quantum-arm64',
                    'name': 'Quantum sidecar ARM64',
                    'runner': 'ubuntu-24.04-arm',
                    'arch': 'arm64',
                    'file': 'quantum/Dockerfile',
                    'repository': 'docker.io/mrewy/botge-quantum',
                },
            )
        )
    if chemistry:
        include.extend(
            (
                {
                    'id': 'chemistry-amd64',
                    'name': 'Chemistry sidecar AMD64',
                    'runner': 'ubuntu-24.04',
                    'arch': 'amd64',
                    'file': 'chemistry/Dockerfile',
                    'repository': 'docker.io/mrewy/botge-chemistry',
                },
                {
                    'id': 'chemistry-arm64',
                    'name': 'Chemistry sidecar ARM64',
                    'runner': 'ubuntu-24.04-arm',
                    'arch': 'arm64',
                    'file': 'chemistry/Dockerfile',
                    'repository': 'docker.io/mrewy/botge-chemistry',
                },
            )
        )
    if analysis:
        include.extend(
            (
                {
                    'id': 'analysis-amd64',
                    'name': 'Analysis sidecar AMD64',
                    'runner': 'ubuntu-24.04',
                    'arch': 'amd64',
                    'file': 'analysis/Dockerfile',
                    'repository': 'docker.io/mrewy/botge-analysis',
                },
                {
                    'id': 'analysis-arm64',
                    'name': 'Analysis sidecar ARM64',
                    'runner': 'ubuntu-24.04-arm',
                    'arch': 'arm64',
                    'file': 'analysis/Dockerfile',
                    'repository': 'docker.io/mrewy/botge-analysis',
                },
            )
        )
    if robotics:
        include.extend(
            (
                {
                    'id': 'robotics-amd64',
                    'name': 'Robotics sidecar AMD64',
                    'runner': 'ubuntu-24.04',
                    'arch': 'amd64',
                    'file': 'robotics/Dockerfile',
                    'repository': 'docker.io/mrewy/botge-robotics',
                },
                {
                    'id': 'robotics-arm64',
                    'name': 'Robotics sidecar ARM64',
                    'runner': 'ubuntu-24.04-arm',
                    'arch': 'arm64',
                    'file': 'robotics/Dockerfile',
                    'repository': 'docker.io/mrewy/botge-robotics',
                },
            )
        )
    if orbital:
        include.extend(
            (
                {
                    'id': 'orbital-amd64',
                    'name': 'Orbital sidecar AMD64',
                    'runner': 'ubuntu-24.04',
                    'arch': 'amd64',
                    'file': 'orbital/Dockerfile',
                    'repository': 'docker.io/mrewy/botge-orbital',
                },
                {
                    'id': 'orbital-arm64',
                    'name': 'Orbital sidecar ARM64',
                    'runner': 'ubuntu-24.04-arm',
                    'arch': 'arm64',
                    'file': 'orbital/Dockerfile',
                    'repository': 'docker.io/mrewy/botge-orbital',
                },
            )
        )
    return {'include': include}


def matrix_command(  # noqa: PLR0913 - CLI flags mirror release targets.
    *,
    bot: Annotated[str, cyclopts.Parameter(help='"true" or "false"')] = 'false',
    activity: Annotated[str, cyclopts.Parameter(help='"true" or "false"')] = 'false',
    quantum: Annotated[str, cyclopts.Parameter(help='"true" or "false"')] = 'false',
    chemistry: Annotated[str, cyclopts.Parameter(help='"true" or "false"')] = 'false',
    analysis: Annotated[str, cyclopts.Parameter(help='"true" or "false"')] = 'false',
    robotics: Annotated[str, cyclopts.Parameter(help='"true" or "false"')] = 'false',
    orbital: Annotated[str, cyclopts.Parameter(help='"true" or "false"')] = 'false',
    github_output: Annotated[
        Path | None,
        cyclopts.Parameter(help='Append `matrix=...` to this GitHub Actions output file.'),
    ] = None,
) -> None:
    """Emit the candidate matrix JSON to stdout or `--github-output`."""
    try:
        matrix = build_matrix(
            bot=_parse_flag(bot, 'bot'),
            activity=_parse_flag(activity, 'activity'),
            quantum=_parse_flag(quantum, 'quantum'),
            chemistry=_parse_flag(chemistry, 'chemistry'),
            analysis=_parse_flag(analysis, 'analysis'),
            robotics=_parse_flag(robotics, 'robotics'),
            orbital=_parse_flag(orbital, 'orbital'),
        )
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc

    payload = json.dumps(matrix, separators=(',', ':'))
    if github_output is not None:
        with github_output.open('a', encoding='utf-8') as handle:
            handle.write(f'matrix={payload}\n')
    else:
        print(payload)
