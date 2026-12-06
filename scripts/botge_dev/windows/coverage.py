"""Enforce 90% line coverage per class and 90% line and branch coverage per project."""

from __future__ import annotations

import xml.etree.ElementTree as ET
from pathlib import Path

EXCLUDED_SUFFIXES = ('.g.cs', '.g.i.cs', '.xaml.cs')
EXCLUDED_FILES = frozenset(
    {
        'PasswordVaultStore.cs',
        'SystemBrowser.cs',
        'AppHost.cs',
        'ClientWebSocketConnector.cs',
    }
)


def check_windows_coverage(reports: list[Path], *, minimum: int = 90) -> list[str]:
    """Return one message per class or project under the coverage gate."""
    failures: list[str] = []
    for report in reports:
        tree = ET.parse(report)  # noqa: S314 - Coverlet wrote this file locally.
        for package in tree.getroot().iter('package'):
            failures.extend(_package_failures(package, minimum))
    return failures


def _package_failures(package: ET.Element, minimum: int) -> list[str]:
    name = package.get('name') or 'project'
    included, skipped, failures = _included(package, minimum)
    if not included:
        return failures
    hits, total, branch_weight = _totals(included)
    if total:
        line_percent = 100 * hits / total
        if line_percent + 1e-9 < minimum:
            failures.append(
                f'{name} line coverage is {line_percent:.1f}% ({hits}/{total}); need {minimum}%.'
            )
    branch_percent = _branch_percent(
        package, skipped=skipped, branch_weight=branch_weight, total=total
    )
    if branch_percent + 1e-9 < minimum:
        failures.append(f'{name} branch coverage is {branch_percent:.1f}%; need {minimum}%.')
    return failures


def _included(package: ET.Element, minimum: int) -> tuple[list[ET.Element], bool, list[str]]:
    included: list[ET.Element] = []
    skipped = False
    failures: list[str] = []
    for cls in package.iter('class'):
        if '<' in (cls.get('name') or ''):
            continue
        if _excluded(cls):
            skipped = True
            continue
        included.append(cls)
        hits, total = _lines(cls)
        if total == 0:
            continue
        percent = 100 * hits / total
        if percent + 1e-9 < minimum:
            short = (cls.get('name') or 'class').rsplit('.', 1)[-1]
            failures.append(
                f'{short} line coverage is {percent:.1f}% ({hits}/{total}); need {minimum}%.'
            )
    return included, skipped, failures


def _excluded(cls: ET.Element) -> bool:
    filename = Path(cls.get('filename') or '').name
    return filename.endswith(EXCLUDED_SUFFIXES) or filename in EXCLUDED_FILES


def _totals(classes: list[ET.Element]) -> tuple[int, int, float]:
    hits = 0
    total = 0
    branch_weight = 0.0
    for cls in classes:
        class_hits, class_total = _lines(cls)
        hits += class_hits
        total += class_total
        branch_weight += float(cls.get('branch-rate') or 0) * class_total
    return hits, total, branch_weight


def _branch_percent(
    package: ET.Element, *, skipped: bool, branch_weight: float, total: int
) -> float:
    if not skipped:
        return 100 * float(package.get('branch-rate') or 0)
    if total == 0:
        return 100
    return 100 * branch_weight / total


def _lines(cls: ET.Element) -> tuple[int, int]:
    lines = cls.find('lines')
    if lines is None:
        return (0, 0)
    total = 0
    hits = 0
    for line in lines.findall('line'):
        total += 1
        if int(line.get('hits') or 0) > 0:
            hits += 1
    return hits, total
