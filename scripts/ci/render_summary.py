"""Render a Markdown CI summary table from domain job outcomes."""

import argparse
import json
import os
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from collections.abc import Mapping, Sequence

STATE_LABELS: dict[str, str] = {
    'success': 'Passed',
    'failure': 'Failed',
    'skipped': 'Skipped (unchanged)',
    'cancelled': 'Cancelled',
}


def format_summary(title: str, statuses: Mapping[str, str]) -> str:
    """Format a GitHub Markdown summary table for domain outcomes.

    Raises:
        ValueError: When any status value is not a recognized GitHub Actions job result.

    """
    lines = [f'## {title}', '', '| Domain | Result |', '| --- | --- |']
    for domain, state in statuses.items():
        if state not in STATE_LABELS:
            msg = f'Invalid status {state!r} for domain {domain!r}'
            raise ValueError(msg)
        lines.append(f'| {domain} | {STATE_LABELS[state]} |')
    lines.append('')
    return '\n'.join(lines)


def _parse_status_args(pairs: Sequence[str], json_payload: str | None) -> dict[str, str]:
    """Combine `--json` and `--status NAME=STATE` inputs into an ordered mapping."""
    statuses: dict[str, str] = {}
    if json_payload is not None:
        raw: object = json.loads(json_payload)
        if not isinstance(raw, dict):
            msg = '--json payload must be a JSON object'
            raise TypeError(msg)
        for key, value in raw.items():  # pyright: ignore[reportUnknownVariableType]
            if not isinstance(key, str) or not isinstance(value, str):
                msg = '--json payload keys and values must be strings'
                raise TypeError(msg)
            statuses[key] = value

    for item in pairs:
        if '=' not in item:
            msg = f'Expected NAME=STATE, got {item!r}'
            raise ValueError(msg)
        name, state = item.split('=', 1)
        if not name:
            msg = f'Empty domain name in {item!r}'
            raise ValueError(msg)
        statuses[name] = state

    if not statuses:
        msg = 'Provide at least one --status or --json entry'
        raise ValueError(msg)
    return statuses


def main() -> None:
    """Render the CI summary table to `--output`, `$GITHUB_STEP_SUMMARY`, or stdout."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--title', default='CI Summary', help='Heading for the Markdown table.')
    parser.add_argument(
        '--status',
        action='append',
        default=[],
        metavar='NAME=STATE',
        help='Domain outcome (success, failure, skipped, cancelled).',
    )
    parser.add_argument('--json', dest='json_payload', help='JSON object mapping domain to state.')
    parser.add_argument('--output', type=Path, help='Destination file (defaults to step summary).')
    args = parser.parse_args()

    try:
        statuses = _parse_status_args(args.status, args.json_payload)
        markdown = format_summary(args.title, statuses)
    except (json.JSONDecodeError, TypeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    target = args.output
    if target is None and (env_summary := os.environ.get('GITHUB_STEP_SUMMARY')):
        target = Path(env_summary)

    if target is not None:
        with target.open('a', encoding='utf-8') as handle:
            handle.write(markdown)
    else:
        print(markdown, end='')


if __name__ == '__main__':
    main()
