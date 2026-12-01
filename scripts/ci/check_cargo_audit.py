"""Check a cargo-audit JSON report, blocking only on CVSS-scored vulnerabilities."""

import argparse
import json
import sys
from pathlib import Path
from typing import cast


def evaluate_report(payload: object) -> tuple[list[str], list[str]]:
    """Return `(scored_ids, unscored_ids)` from a parsed `cargo-audit --json` payload.

    Raises:
        TypeError: If the report does not contain a `vulnerabilities.list` array of objects.

    """
    if not isinstance(payload, dict):
        msg = 'Cargo audit report must be a JSON object'
        raise TypeError(msg)

    root = cast('dict[str, object]', payload)
    vulnerabilities = root.get('vulnerabilities')
    if not isinstance(vulnerabilities, dict):
        msg = 'Cargo audit did not produce a vulnerabilities object'
        raise TypeError(msg)

    entries = cast('dict[str, object]', vulnerabilities).get('list')
    if not isinstance(entries, list):
        msg = 'Cargo audit did not produce a vulnerability report'
        raise TypeError(msg)

    scored: list[str] = []
    unscored: list[str] = []
    for entry in cast('list[object]', entries):
        if not isinstance(entry, dict):
            msg = 'Cargo audit vulnerability entry must be a JSON object'
            raise TypeError(msg)
        advisory = cast('dict[str, object]', entry).get('advisory')
        if not isinstance(advisory, dict):
            msg = 'Cargo audit vulnerability entry is missing advisory metadata'
            raise TypeError(msg)
        advisory_map = cast('dict[str, object]', advisory)
        advisory_id = advisory_map.get('id', 'unknown')
        if not isinstance(advisory_id, str):
            advisory_id = 'unknown'
        if advisory_map.get('cvss') is None:
            unscored.append(advisory_id)
        else:
            scored.append(advisory_id)

    return scored, unscored


def main() -> None:
    """Validate a `cargo-audit --json` file (or `-` for stdin) and exit non-zero on findings."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('report', help='Path to cargo-audit JSON output, or "-" for stdin.')
    args = parser.parse_args()

    try:
        raw = (
            sys.stdin.read()
            if args.report == '-'
            else Path(args.report).read_text(encoding='utf-8')
        )
        payload: object = json.loads(raw)
        scored, unscored = evaluate_report(payload)
    except (OSError, json.JSONDecodeError, TypeError) as exc:
        raise SystemExit(str(exc)) from exc

    if unscored:
        print(
            'Informational unscored Cargo advisories: ' + ', '.join(unscored),
            file=sys.stderr,
        )
    if scored:
        print('Blocking scored Cargo advisories: ' + ', '.join(scored), file=sys.stderr)
        raise SystemExit(1)


if __name__ == '__main__':
    main()
