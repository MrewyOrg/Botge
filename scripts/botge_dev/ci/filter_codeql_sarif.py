"""Drop CodeQL results whose primary location is generated WinUI C#."""

import json
import re
from pathlib import Path
from typing import Annotated, cast
from urllib.parse import unquote, urlparse

import cyclopts

_WINDOWS_DRIVE = re.compile(r'^/[A-Za-z]:')
_GENERATED_SUFFIXES = ('.g.cs', '.g.i.cs')
_GENERATED_DIRECTORY = 'obj'


def normalized_sarif_path(uri: str) -> str:
    """Return a slash-separated path for a SARIF artifact URI."""
    text = unquote(uri.strip())
    if text.lower().startswith('file:'):
        text = urlparse(text).path
        if _WINDOWS_DRIVE.match(text):
            text = text[1:]
    text = text.replace('\\', '/')
    return text.removeprefix('//?/')


def is_generated_csharp(uri: str) -> bool:
    """Return whether a SARIF artifact URI is WinUI-generated C#.

    Generated files are compiled into `obj/` or named `*.g.cs` / `*.g.i.cs`.
    """
    path = normalized_sarif_path(uri).lower()
    name = path.rsplit('/', 1)[-1]
    if name.endswith(_GENERATED_SUFFIXES):
        return True
    return _GENERATED_DIRECTORY in path.split('/')


def _object(value: object, what: str) -> dict[str, object]:
    if not isinstance(value, dict):
        msg = f'SARIF {what} must be an object'
        raise TypeError(msg)
    return cast('dict[str, object]', value)


def _objects(value: object, what: str) -> list[dict[str, object]]:
    items = cast('list[object]', value) if isinstance(value, list) else None
    if items is None or not all(isinstance(item, dict) for item in items):
        msg = f'SARIF {what} must be an array of objects'
        raise TypeError(msg)
    return cast('list[dict[str, object]]', items)


def _indexed_uri(artifacts: object, index: object) -> str | None:
    if isinstance(index, bool) or not isinstance(index, int):
        return None
    items = cast('list[object]', artifacts) if isinstance(artifacts, list) else None
    if items is None or not 0 <= index < len(items):
        return None
    artifact = items[index]
    if not isinstance(artifact, dict):
        return None
    location = cast('dict[str, object]', artifact).get('location')
    if not isinstance(location, dict):
        return None
    uri = cast('dict[str, object]', location).get('uri')
    if isinstance(uri, str) and uri:
        return uri
    return None


def _primary_uri(result: dict[str, object], artifacts: object) -> str | None:
    locations = result.get('locations')
    if not isinstance(locations, list) or not locations:
        return None
    location = cast('list[object]', locations)[0]
    if not isinstance(location, dict):
        return None
    physical = cast('dict[str, object]', location).get('physicalLocation')
    if not isinstance(physical, dict):
        return None
    artifact = cast('dict[str, object]', physical).get('artifactLocation')
    if not isinstance(artifact, dict):
        return None
    artifact_location = cast('dict[str, object]', artifact)
    uri = artifact_location.get('uri')
    if isinstance(uri, str) and uri:
        return uri
    return _indexed_uri(artifacts, artifact_location.get('index'))


def filter_sarif(payload: object) -> tuple[int, int]:
    """Drop generated-code results from a SARIF document, in place.

    A result stays when its primary location is hand-written source, even if a related location is
    generated. A result with no physical location also stays.

    Returns:
        The numbers of dropped and kept results.

    Raises:
        TypeError: If the document, its runs, or a run's results are not objects.

    """
    document = _object(payload, 'document')
    dropped = 0
    kept = 0
    for run in _objects(document.get('runs'), 'runs'):
        if 'results' not in run:
            continue
        artifacts = run.get('artifacts')
        retained: list[dict[str, object]] = []
        for result in _objects(run.get('results'), 'results'):
            uri = _primary_uri(result, artifacts)
            if uri is not None and is_generated_csharp(uri):
                dropped += 1
                continue
            retained.append(result)
            kept += 1
        run['results'] = retained
    return dropped, kept


def filter_sarif_file(path: Path) -> tuple[int, int]:
    """Filter one SARIF file in place and return dropped and kept counts."""
    try:
        payload: object = json.loads(path.read_text(encoding='utf-8'))
    except json.JSONDecodeError as exc:
        msg = f'{path}: {exc.msg}'
        raise ValueError(msg) from exc
    dropped, kept = filter_sarif(payload)
    temporary = path.with_name(f'{path.name}.tmp')
    temporary.write_text(json.dumps(payload, ensure_ascii=False) + '\n', encoding='utf-8')
    temporary.replace(path)
    return dropped, kept


def filter_sarif_path(path: Path) -> list[tuple[Path, int, int]]:
    """Filter a SARIF file, or every `*.sarif` file in a directory.

    Raises:
        ValueError: If `path` is missing or the directory contains no SARIF files.

    """
    if path.is_file():
        files = [path]
    elif path.is_dir():
        files = sorted(
            item
            for item in path.iterdir()
            if item.is_file() and item.name.lower().endswith('.sarif')
        )
    else:
        files = []
    if not files:
        msg = f'No SARIF files found at {path}'
        raise ValueError(msg)
    return [(file, *filter_sarif_file(file)) for file in files]


def filter_codeql_sarif_command(
    sarif: Annotated[Path, cyclopts.Parameter(help='SARIF file or directory of SARIF files.')],
) -> None:
    """Drop generated WinUI results from CodeQL SARIF before upload."""
    try:
        summaries = filter_sarif_path(sarif)
    except (OSError, TypeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc
    for file, dropped, kept in summaries:
        print(f'Filtered {file.name}: dropped {dropped} generated results, kept {kept}.')
