"""Validate .github/ci-filters.yml syntax, uniqueness, and repository path references."""

import re
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root

FILTER_HEADER = re.compile(r'^([a-z][a-z0-9-]*):\s*$')
LIST_ITEM = re.compile(r"^\s+-\s+'([^']+)'\s*$")
GLOB_META = re.compile(r'[*?\[\]{}]')
CI_FILTER_REF = re.compile(r'steps\.paths\.outputs\.([a-z][a-z0-9-]*)')
RELEASE_FILTER_REF = re.compile(r'steps\.changes\.outputs\.([a-z][a-z0-9-]*)')


def _strip_comment(line: str) -> str:
    """Remove trailing unquoted YAML comments and trailing whitespace."""
    in_quotes = False
    for index, char in enumerate(line):
        if char == "'":
            in_quotes = not in_quotes
        elif char == '#' and not in_quotes:
            return line[:index].rstrip()
    return line.rstrip()


def _add_pattern(
    filters: dict[str, list[str]],
    current_name: str | None,
    pattern: str,
    line_number: int,
) -> None:
    """Append a pattern to the active filter, rejecting orphans and duplicates."""
    if current_name is None:
        msg = f'List item before any filter header on line {line_number}'
        raise ValueError(msg)
    if pattern in filters[current_name]:
        msg = f'Duplicate pattern {pattern!r} in filter {current_name!r} on line {line_number}'
        raise ValueError(msg)
    filters[current_name].append(pattern)


def parse_filters(text: str) -> dict[str, list[str]]:
    """Parse a 2-level dorny/paths-filter YAML file into a mapping of filter names to patterns.

    Raises:
        ValueError: On malformed YAML lines, duplicate filter names, empty lists, or duplicate
            patterns within a filter.

    """
    filters: dict[str, list[str]] = {}
    current_name: str | None = None

    for line_number, raw_line in enumerate(text.splitlines(), start=1):
        line = _strip_comment(raw_line)
        if not line:
            continue

        if header_match := FILTER_HEADER.match(line):
            name = header_match.group(1)
            if name in filters:
                msg = f'Duplicate filter name {name!r} on line {line_number}'
                raise ValueError(msg)
            filters[name] = []
            current_name = name
            continue

        if item_match := LIST_ITEM.match(line):
            _add_pattern(filters, current_name, item_match.group(1), line_number)
            continue

        msg = f'Malformed line {line_number} in filters file: {raw_line!r}'
        raise ValueError(msg)

    for name, patterns in filters.items():
        if not patterns:
            msg = f'Filter {name!r} must contain at least one pattern'
            raise ValueError(msg)

    if not filters:
        msg = 'Filters file contains no filter definitions'
        raise ValueError(msg)

    return filters


def _static_prefix(pattern: str) -> str:
    """Return the leading directory prefix before any glob metacharacter."""
    clean = pattern.removeprefix('!')
    meta_match = GLOB_META.search(clean)
    prefix = clean if meta_match is None else clean[: meta_match.start()]
    if '/' not in prefix:
        return ''
    return prefix.rsplit('/', 1)[0]


def validate_paths(filters: dict[str, list[str]], root: Path) -> list[str]:
    """Return validation error messages for non-existent literal paths or static prefixes."""
    errors: list[str] = []
    for name, patterns in filters.items():
        for pattern in patterns:
            clean = pattern.removeprefix('!')
            is_glob = GLOB_META.search(clean) is not None
            if not is_glob:
                if not (root / clean).exists():
                    kind = 'negated literal path' if pattern.startswith('!') else 'literal path'
                    errors.append(f'{name}: {kind} does not exist: {pattern}')
                continue

            prefix = _static_prefix(pattern)
            if prefix and not (root / prefix).exists():
                errors.append(f'{name}: static prefix does not exist for {pattern!r}: {prefix}')
    return errors


def validate_workflow_references(filters: dict[str, list[str]], root: Path) -> list[str]:
    """Return mismatch errors between filter keys and workflow references."""
    workflows_dir = root / '.github' / 'workflows'
    ci_path = workflows_dir / 'ci.yml'
    release_path = workflows_dir / 'release.yml'
    if not (ci_path.is_file() and release_path.is_file()):
        return []

    referenced = set(CI_FILTER_REF.findall(ci_path.read_text(encoding='utf-8'))) | set(
        RELEASE_FILTER_REF.findall(release_path.read_text(encoding='utf-8'))
    )
    for workflow_name in ('codeql.yml', 'ios.yml', 'docs.yml'):
        workflow_path = workflows_dir / workflow_name
        if workflow_path.is_file():
            referenced |= set(CI_FILTER_REF.findall(workflow_path.read_text(encoding='utf-8')))
    defined = set(filters)
    errors = [
        f'Workflow references undefined CI filter: {name}' for name in sorted(referenced - defined)
    ]
    errors.extend(
        'Unused CI filter not referenced by ci.yml, release.yml, codeql.yml, ios.yml, or '
        f'docs.yml: {name}'
        for name in sorted(defined - referenced)
    )
    return errors


def validate_file(filters_path: Path, root: Path) -> dict[str, list[str]]:
    """Parse and validate a filters YAML file against the repository root.

    Raises:
        ValueError: If parsing, path validation, or workflow cross-checking fails.

    """
    filters = parse_filters(filters_path.read_text(encoding='utf-8'))
    errors = [*validate_paths(filters, root), *validate_workflow_references(filters, root)]
    if errors:
        msg = 'Invalid CI filter paths:\n' + '\n'.join(f'  - {err}' for err in errors)
        raise ValueError(msg)
    return filters


def filters_command(
    *,
    filters: Annotated[
        Path | None,
        cyclopts.Parameter(help='Path to the ci-filters.yml file.'),
    ] = None,
    root: Annotated[
        Path | None,
        cyclopts.Parameter(help='Repository root to check literal paths against.'),
    ] = None,
) -> None:
    """Validate CI path filters from the command line."""
    resolved_root = root if root is not None else repo_root()
    filters_path = filters if filters is not None else resolved_root / '.github' / 'ci-filters.yml'
    try:
        parsed = validate_file(filters_path, resolved_root)
    except (OSError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc
    print(f'Validated {len(parsed)} CI filters in {filters_path}')
