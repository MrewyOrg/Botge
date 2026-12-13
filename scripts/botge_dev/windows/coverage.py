"""Enforce 90% line coverage per class and 90% line and branch coverage per project."""

from __future__ import annotations

import re
import xml.etree.ElementTree as ET
from pathlib import Path, PurePosixPath

from botge_dev.core.coverage import DEFAULT_MINIMUM, meets_budget, reported_percent_meets

EXCLUDED_SUFFIXES = ('.g.cs', '.g.i.cs', '.xaml.cs')
EXCLUDED_FILES = frozenset(
    {
        'DpapiSecretStore.cs',
        'SystemBrowser.cs',
        'AppHost.cs',
        'ClientWebSocketConnector.cs',
        'GuessNotifier.cs',
        'Program.cs',
        'WindowsHello.cs',
    }
)
CONDITION_COVERAGE = re.compile(r'\((\d+)/(\d+)\)')


def check_windows_coverage(reports: list[Path], *, minimum: int = DEFAULT_MINIMUM) -> list[str]:
    """Return one message per class or project under the coverage gate."""
    if not reports:
        return ['No Windows coverage reports provided.']
    failures: list[str] = []
    for report in reports:
        tree = ET.parse(report)  # noqa: S314 - Coverlet wrote this file locally.
        packages = list(tree.getroot().iter('package'))
        if not packages:
            failures.append(f'{report.name} contains no coverage packages.')
            continue
        for package in packages:
            failures.extend(_package_failures(package, minimum))
    return failures


def _package_failures(package: ET.Element, minimum: int) -> list[str]:
    name = package.get('name') or 'project'
    grouped, skipped, saw_branch_line = _group_classes(package)
    if not grouped:
        return [f'{name} contains no measured classes.']
    failures: list[str] = []
    hits = 0
    total = 0
    branch_hits = 0
    branch_total = 0
    for class_name, (class_hits, class_total, cls_bh, cls_bt) in grouped.items():
        hits += class_hits
        total += class_total
        branch_hits += cls_bh
        branch_total += cls_bt
        if class_total == 0 or meets_budget(covered=class_hits, total=class_total, minimum=minimum):
            continue
        percent = 100 * class_hits / class_total
        short = class_name.rsplit('.', 1)[-1]
        msg = f'{short} line coverage is {percent:.1f}% ({class_hits}/{class_total})'
        failures.append(f'{msg}; need {minimum}%.')
    if total and not meets_budget(covered=hits, total=total, minimum=minimum):
        line_percent = 100 * hits / total
        failures.append(
            f'{name} line coverage is {line_percent:.1f}% ({hits}/{total}); need {minimum}%.'
        )
    if saw_branch_line and branch_total == 0:
        failures.append(f'{name} has branch lines with missing condition-coverage counts.')
        return failures
    branch_percent = _branch_percent(
        package, skipped=skipped, branch_hits=branch_hits, branch_total=branch_total
    )
    # Condition counts use the integer budget. A package with no condition
    # counts falls back to branch-rate and a strict percent compare, with no
    # 1e-9 slack.
    if branch_total > 0:
        branch_under = not meets_budget(covered=branch_hits, total=branch_total, minimum=minimum)
    else:
        branch_under = not reported_percent_meets(branch_percent, minimum=minimum)
    if branch_under:
        failures.append(f'{name} branch coverage is {branch_percent:.1f}%; need {minimum}%.')
    return failures


def _group_classes(package: ET.Element) -> tuple[dict[str, tuple[int, int, int, int]], bool, bool]:
    grouped: dict[str, tuple[int, int, int, int]] = {}
    skipped = False
    saw_branch_line = False
    for cls in package.iter('class'):
        if _excluded(cls):
            skipped = True
            continue
        owner = _enclosing_class_name(cls.get('name') or 'class')
        class_hits, class_total, cls_bh, cls_bt, cls_saw_branch = _class_counts(cls)
        saw_branch_line = saw_branch_line or cls_saw_branch
        prev_hits, prev_total, prev_bh, prev_bt = grouped.get(owner, (0, 0, 0, 0))
        grouped[owner] = (
            prev_hits + class_hits,
            prev_total + class_total,
            prev_bh + cls_bh,
            prev_bt + cls_bt,
        )
    return grouped, skipped, saw_branch_line


def _enclosing_class_name(name: str) -> str:
    for separator in ('/', '+'):
        if separator in name:
            head, tail = name.split(separator, 1)
            if '<' in tail:
                return head
    return name


def _excluded(cls: ET.Element) -> bool:
    filename = PurePosixPath((cls.get('filename') or '').replace('\\', '/')).name
    return filename.endswith(EXCLUDED_SUFFIXES) or filename in EXCLUDED_FILES


def _branch_percent(
    package: ET.Element, *, skipped: bool, branch_hits: int, branch_total: int
) -> float:
    if branch_total > 0:
        return 100 * branch_hits / branch_total
    if not skipped:
        return 100 * float(package.get('branch-rate') or 0)
    return 100.0


def _class_counts(cls: ET.Element) -> tuple[int, int, int, int, bool]:
    lines = cls.find('lines')
    if lines is None:
        return (0, 0, 0, 0, False)
    total = 0
    hits = 0
    branch_hits = 0
    branch_total = 0
    saw_branch_line = False
    for line in lines.findall('line'):
        total += 1
        if int(line.get('hits') or 0) > 0:
            hits += 1
        if (line.get('branch') or '').lower() == 'true':
            saw_branch_line = True
            match = CONDITION_COVERAGE.search(line.get('condition-coverage') or '')
            if match is not None:
                branch_hits += int(match.group(1))
                branch_total += int(match.group(2))
    return hits, total, branch_hits, branch_total, saw_branch_line
