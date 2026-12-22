"""Render a Markdown CI summary table from domain job outcomes."""

import json
import os
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import cyclopts

if TYPE_CHECKING:
    from collections.abc import Mapping, Sequence

STATE_LABELS: dict[str, str] = {
    'success': 'Passed',
    'failure': 'Failed',
    'skipped': 'Skipped (unchanged)',
    'cancelled': 'Cancelled',
    'abandoned': 'Abandoned',
}


def _sanitize_cell(value: str, *, escape_pipes: bool = True) -> str:
    """Normalize line breaks and optionally escape Markdown table delimiters."""
    cleaned = ' '.join(value.replace('\r', ' ').replace('\n', ' ').split())
    return cleaned.replace('|', '\\|') if escape_pipes else cleaned


def format_summary(title: str, statuses: Mapping[str, str]) -> str:
    """Format a GitHub Markdown summary table for domain outcomes.

    Raises:
        ValueError: When any status value is not a recognized GitHub Actions job result.

    """
    safe_title = _sanitize_cell(title, escape_pipes=False)
    lines = [f'## {safe_title}', '', '| Domain | Result |', '| --- | --- |']
    for domain, state in statuses.items():
        if state not in STATE_LABELS:
            msg = f'Invalid status {state!r} for domain {domain!r}'
            raise ValueError(msg)
        safe_domain = _sanitize_cell(domain)
        lines.append(f'| {safe_domain} | {STATE_LABELS[state]} |')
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


def summary_command(
    *,
    title: Annotated[
        str, cyclopts.Parameter(help='Heading for the Markdown table.')
    ] = 'CI Summary',
    status: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            help='Domain outcome NAME=STATE (success, failure, skipped, cancelled, abandoned).'
        ),
    ] = (),
    json_payload: Annotated[
        str | None,
        cyclopts.Parameter(name='--json', help='JSON object mapping domain to state.'),
    ] = None,
    output: Annotated[
        Path | None,
        cyclopts.Parameter(help='Destination file (defaults to $GITHUB_STEP_SUMMARY).'),
    ] = None,
) -> None:
    """Render the CI summary table to `--output`, `$GITHUB_STEP_SUMMARY`, or stdout."""
    try:
        statuses = _parse_status_args(status, json_payload)
        markdown = format_summary(title, statuses)
    except (json.JSONDecodeError, TypeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    target = output
    if target is None and (env_summary := os.environ.get('GITHUB_STEP_SUMMARY')):
        target = Path(env_summary)

    if target is not None:
        with target.open('a', encoding='utf-8') as handle:
            handle.write(markdown)
    else:
        print(markdown, end='')
