"""Check an OSV-Scanner JSON report, blocking only on critical vulnerabilities."""

import json
import sys
from pathlib import Path
from typing import Annotated, cast

import cyclopts

CRITICAL_SCORE = 9.0
"""Lowest CVSS base score of the critical band, the threshold the other audits block on."""


def _objects(value: object, what: str) -> list[dict[str, object]]:
    if value is None:
        return []
    if not isinstance(value, list) or not all(
        isinstance(item, dict) for item in cast('list[object]', value)
    ):
        msg = f'OSV report {what} must be an array of objects'
        raise TypeError(msg)
    return cast('list[dict[str, object]]', value)


def _score(group: dict[str, object]) -> float | None:
    raw = group.get('max_severity')
    if not isinstance(raw, str) or not raw:
        return None
    try:
        return float(raw)
    except ValueError:
        return None


def evaluate_report(payload: object) -> tuple[list[str], list[str]]:
    """Return `(critical, other)` findings as `package@version: ids` from an OSV JSON payload.

    Raises:
        TypeError: If the report does not have OSV-Scanner's `results` structure.

    """
    if not isinstance(payload, dict):
        msg = 'OSV report must be a JSON object'
        raise TypeError(msg)
    critical: list[str] = []
    other: list[str] = []
    for result in _objects(cast('dict[str, object]', payload).get('results'), 'results'):
        for entry in _objects(result.get('packages'), 'packages'):
            package = entry.get('package')
            if not isinstance(package, dict):
                msg = 'OSV report package entry is missing package metadata'
                raise TypeError(msg)
            details = cast('dict[str, object]', package)
            name = f'{details.get("name", "unknown")}@{details.get("version", "unknown")}'
            for group in _objects(entry.get('groups'), 'groups'):
                ids = group.get('ids')
                label = ', '.join(cast('list[str]', ids)) if isinstance(ids, list) else 'unknown'
                score = _score(group)
                finding = f'{name}: {label}'
                if score is not None and score >= CRITICAL_SCORE:
                    critical.append(finding)
                else:
                    other.append(finding)
    return critical, other


def osv_audit_command(
    report: Annotated[
        str,
        cyclopts.Parameter(help='Path to OSV-Scanner JSON output, or "-" for stdin.'),
    ],
) -> None:
    """Validate an OSV-Scanner JSON report and exit non-zero on critical vulnerabilities."""
    try:
        raw = sys.stdin.read() if report == '-' else Path(report).read_text(encoding='utf-8')
        payload: object = json.loads(raw)
        critical, other = evaluate_report(payload)
    except (OSError, json.JSONDecodeError, TypeError) as exc:
        raise SystemExit(str(exc)) from exc

    if other:
        print('Informational non-critical advisories:', *other, sep='\n  ', file=sys.stderr)
    if critical:
        print('Blocking critical advisories:', *critical, sep='\n  ', file=sys.stderr)
        raise SystemExit(1)
