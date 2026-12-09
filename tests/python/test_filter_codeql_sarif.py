"""Offline unit tests for `botge_dev.ci.filter_codeql_sarif`."""

import json
from pathlib import Path
from typing import cast

import pytest
from botge_dev.ci import filter_codeql_sarif

_HANDWRITTEN = 'windows/Botge.App/Pages/EmotesPage.xaml.cs'
_GENERATED = 'windows/Botge.App/obj/x64/Debug/net11.0-windows10.0.22621.0/Pages/EmotesPage.g.cs'


def _result(uri: str, *, rule_id: str = 'cs/useless-assignment-to-local') -> dict[str, object]:
    return {
        'ruleId': rule_id,
        'locations': [{'physicalLocation': {'artifactLocation': {'uri': uri}}}],
    }


def _document(
    *results: dict[str, object], artifacts: list[object] | None = None
) -> dict[str, object]:
    run: dict[str, object] = {'results': list(results)}
    if artifacts is not None:
        run['artifacts'] = artifacts
    return {'version': '2.1.0', 'runs': [run, {'properties': {'kept': True}}]}


def test_generated_paths() -> None:
    """Classify obj output and generated suffixes, and leave hand-written paths alone."""
    generated = [
        _GENERATED,
        r'D:\a\Botge\windows\Botge.App\obj\x64\Debug\MainWindow.g.cs',
        'file:///D:/a/Botge/windows/Botge.App/obj/x64/Debug/XamlTypeInfo.g.cs',
        'file:///tmp/obj/Foo.cs',
        r'\\?\D:\a\Botge\windows\Botge.App\obj\Foo.cs',
        'windows/Botge.App/obj/x64/Debug/Foo%20Bar.g.i.cs',
        'windows/Botge.App/Generated/XamlTypeInfo.G.CS',
        'windows/Botge.App/Generated/App.g.i.cs',
        'OBJ/Generated.cs',
    ]
    handwritten = [
        _HANDWRITTEN,
        'windows/Botge.Core/Api/BotgeApi.cs',
        'windows/Botge.App/Services/ObjectCache.cs',
        'windows/obj.cs',
        'windows/Botge.App/Pages/Foo.g.cs.txt',
        'objective/File.cs',
    ]
    assert all(filter_codeql_sarif.is_generated_csharp(uri) for uri in generated)
    assert not any(filter_codeql_sarif.is_generated_csharp(uri) for uri in handwritten)


def test_filter_sarif_keeps_handwritten_results() -> None:
    """Drop generated primary locations and keep every other result."""
    payload = _document(
        _result(_GENERATED),
        _result(_HANDWRITTEN, rule_id='cs/path-injection'),
        {
            'ruleId': 'cs/path-injection',
            'locations': [
                {'physicalLocation': {'artifactLocation': {'uri': _HANDWRITTEN}}},
            ],
            'relatedLocations': [
                {'physicalLocation': {'artifactLocation': {'uri': _GENERATED}}},
            ],
        },
        {'ruleId': 'cs/unknown', 'message': {'text': 'no location'}},
        {'ruleId': 'cs/unknown', 'locations': []},
        {'ruleId': 'cs/unknown', 'locations': ['bad']},
        {'ruleId': 'cs/unknown', 'locations': [{'physicalLocation': 'bad'}]},
        {
            'ruleId': 'cs/unknown',
            'locations': [{'physicalLocation': {'artifactLocation': {'index': True}}}],
        },
        {
            'ruleId': 'cs/unknown',
            'locations': [{'physicalLocation': {'artifactLocation': {'index': 5}}}],
        },
        {
            'ruleId': 'cs/unknown',
            'locations': [{'physicalLocation': {'artifactLocation': {'index': 1}}}],
        },
        {
            'ruleId': 'cs/static-field-written-by-instance',
            'locations': [{'physicalLocation': {'artifactLocation': {'index': 0}}}],
        },
        {
            'ruleId': 'cs/unknown',
            'locations': [{'physicalLocation': {'artifactLocation': {'index': 2}}}],
        },
        {
            'ruleId': 'cs/unknown',
            'locations': [{'physicalLocation': {'artifactLocation': {'index': 3}}}],
        },
        {
            'ruleId': 'cs/unknown',
            'locations': [{'physicalLocation': {'artifactLocation': 'bad'}}],
        },
    )
    runs_value = payload['runs']
    assert isinstance(runs_value, list)
    runs = cast('list[object]', runs_value)
    first_value = runs[0]
    assert isinstance(first_value, dict)
    first = cast('dict[str, object]', first_value)
    first['artifacts'] = [
        {'location': {'uri': _GENERATED}},
        {'location': 'bad'},
        'nope',
        {'location': {'uri': ''}},
    ]
    dropped, kept = filter_codeql_sarif.filter_sarif(payload)
    assert dropped == 2
    assert kept == 12
    results_value = first['results']
    assert isinstance(results_value, list)
    rule_ids: list[object] = []
    for result_value in cast('list[object]', results_value):
        assert isinstance(result_value, dict)
        rule_ids.append(cast('dict[str, object]', result_value)['ruleId'])
    assert rule_ids == [
        'cs/path-injection',
        'cs/path-injection',
        'cs/unknown',
        'cs/unknown',
        'cs/unknown',
        'cs/unknown',
        'cs/unknown',
        'cs/unknown',
        'cs/unknown',
        'cs/unknown',
        'cs/unknown',
        'cs/unknown',
    ]
    assert runs[1] == {'properties': {'kept': True}}
    again_dropped, again_kept = filter_codeql_sarif.filter_sarif(payload)
    assert (again_dropped, again_kept) == (0, 12)


def test_filter_sarif_rejects_malformed_documents() -> None:
    """Reject documents that are not SARIF objects with object runs and results."""
    bad_payloads: list[object] = [
        [],
        {'runs': 'bad'},
        {'runs': ['bad']},
        {'runs': [{'results': ['bad']}]},
    ]
    dropped, kept = filter_codeql_sarif.filter_sarif(cast('object', {'runs': [{}]}))
    assert (dropped, kept) == (0, 0)
    for payload in bad_payloads:
        with pytest.raises(TypeError):
            filter_codeql_sarif.filter_sarif(payload)
    dropped, kept = filter_codeql_sarif.filter_sarif({'runs': []})
    assert (dropped, kept) == (0, 0)


def test_filter_codeql_sarif_command(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """Rewrite a file or directory and fail on missing, empty, or invalid SARIF."""
    sarif = tmp_path / 'csharp.sarif'
    sarif.write_text(json.dumps(_document(_result(_GENERATED), _result(_HANDWRITTEN))), 'utf-8')
    filter_codeql_sarif.filter_codeql_sarif_command(sarif)
    assert 'dropped 1 generated results, kept 1' in capsys.readouterr().out
    written = json.loads(sarif.read_text(encoding='utf-8'))
    results = written['runs'][0]['results']
    assert results[0]['locations'][0]['physicalLocation']['artifactLocation']['uri'] == _HANDWRITTEN
    assert not sarif.with_name(f'{sarif.name}.tmp').exists()

    directory = tmp_path / 'out'
    directory.mkdir()
    quality = directory / 'csharp.quality.sarif'
    quality.write_text(
        json.dumps(_document(_result('windows/Botge.App/obj/MainWindow.g.i.cs'))), 'utf-8'
    )
    (directory / 'notes.txt').write_text('leave me', encoding='utf-8')
    filter_codeql_sarif.filter_codeql_sarif_command(directory)
    assert 'csharp.quality.sarif: dropped 1 generated results, kept 0' in capsys.readouterr().out
    assert json.loads(quality.read_text(encoding='utf-8'))['runs'][0]['results'] == []
    assert (directory / 'notes.txt').read_text(encoding='utf-8') == 'leave me'

    missing = tmp_path / 'missing'
    with pytest.raises(SystemExit, match='No SARIF files found'):
        filter_codeql_sarif.filter_codeql_sarif_command(missing)
    empty = tmp_path / 'empty'
    empty.mkdir()
    with pytest.raises(SystemExit, match='No SARIF files found'):
        filter_codeql_sarif.filter_codeql_sarif_command(empty)

    broken = tmp_path / 'broken.sarif'
    broken.write_text('nope', encoding='utf-8')
    with pytest.raises(SystemExit, match='Expecting value'):
        filter_codeql_sarif.filter_codeql_sarif_command(broken)
    structure = tmp_path / 'structure.sarif'
    structure.write_text('[]', encoding='utf-8')
    with pytest.raises(SystemExit, match='SARIF document must be an object'):
        filter_codeql_sarif.filter_codeql_sarif_command(structure)
