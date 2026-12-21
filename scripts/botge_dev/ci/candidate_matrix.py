"""Build the native container candidate matrix JSON for release workflows."""

import json
from pathlib import Path
from typing import Annotated

import cyclopts

_MULTIARCH_TARGETS: tuple[tuple[str, str, str, str, str], ...] = (
    ('bot', 'bot', 'Rust bot', 'Dockerfile', 'docker.io/mrewy/botge'),
    (
        'quantum',
        'quantum',
        'Quantum sidecar',
        'quantum/Dockerfile',
        'docker.io/mrewy/botge-quantum',
    ),
    (
        'chemistry',
        'chemistry',
        'Chemistry sidecar',
        'chemistry/Dockerfile',
        'docker.io/mrewy/botge-chemistry',
    ),
    (
        'analysis',
        'analysis',
        'Analysis sidecar',
        'analysis/Dockerfile',
        'docker.io/mrewy/botge-analysis',
    ),
    (
        'robotics',
        'robotics',
        'Robotics sidecar',
        'robotics/Dockerfile',
        'docker.io/mrewy/botge-robotics',
    ),
    (
        'orbital',
        'orbital',
        'Orbital sidecar',
        'orbital/Dockerfile',
        'docker.io/mrewy/botge-orbital',
    ),
)


def _parse_flag(value: str, name: str) -> bool:
    """Parse a GitHub Actions boolean string ('true' or 'false')."""
    if value == 'true':
        return True
    if value == 'false':
        return False
    msg = f'Expected "true" or "false" for --{name}, got {value!r}'
    raise ValueError(msg)


def _multiarch_entries(
    prefix: str, label: str, dockerfile: str, repository: str
) -> tuple[dict[str, str], dict[str, str]]:
    return (
        {
            'id': f'{prefix}-amd64',
            'name': f'{label} AMD64',
            'runner': 'ubuntu-24.04',
            'arch': 'amd64',
            'file': dockerfile,
            'repository': repository,
        },
        {
            'id': f'{prefix}-arm64',
            'name': f'{label} ARM64',
            'runner': 'ubuntu-24.04-arm',
            'arch': 'arm64',
            'file': dockerfile,
            'repository': repository,
        },
    )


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
    enabled = {
        'bot': bot,
        'quantum': quantum,
        'chemistry': chemistry,
        'analysis': analysis,
        'robotics': robotics,
        'orbital': orbital,
    }
    include: list[dict[str, str]] = []
    for key, prefix, label, dockerfile, repository in _MULTIARCH_TARGETS:
        if enabled[key]:
            include.extend(_multiarch_entries(prefix, label, dockerfile, repository))
        if key == 'bot' and activity:
            include.append(
                {
                    'id': 'activity-amd64',
                    'name': 'Activity server AMD64',
                    'runner': 'ubuntu-24.04',
                    'arch': 'amd64',
                    'file': 'activity/server/Dockerfile',
                }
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
