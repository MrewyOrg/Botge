"""Offline unit tests for `botge_dev.ci.osv_audit`."""

import io
import json
import sys
from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.ci import osv_audit


def _report(*groups: dict[str, object]) -> dict[str, object]:
    package = {'package': {'name': 'com.example:lib', 'version': '1.0'}, 'groups': list(groups)}
    return {'results': [{'packages': [package]}]}


def test_evaluate_osv_report_cases() -> None:
    """Split critical from other findings and reject malformed reports."""
    critical, other = osv_audit.evaluate_report(
        _report(
            {'ids': ['GHSA-1'], 'max_severity': '9.8'},
            {'ids': ['GHSA-2'], 'max_severity': '7.5'},
            {'ids': ['GHSA-3'], 'max_severity': ''},
            {'ids': ['GHSA-4'], 'max_severity': 'high'},
            {'max_severity': 'NaN'},
            {'ids': None},
        )
    )
    assert critical == ['com.example:lib@1.0: GHSA-1']
    assert other == [
        'com.example:lib@1.0: GHSA-2',
        'com.example:lib@1.0: GHSA-3',
        'com.example:lib@1.0: GHSA-4',
        'com.example:lib@1.0: unknown',
        'com.example:lib@1.0: unknown',
    ]
    assert osv_audit.evaluate_report({'results': []}) == ([], [])

    bad_payloads: list[object] = [
        [],
        {},
        {'results': 'bad'},
        {'results': [{'packages': ['bad']}]},
        {'results': [{'packages': [{}]}]},
        _report({'ids': 'bad'}),
        _report({'ids': [1]}),
    ]
    for payload in bad_payloads:
        with pytest.raises(TypeError):
            osv_audit.evaluate_report(payload)


def test_osv_audit_command(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """Pass on non-critical reports, fail on critical ones and bad files, and read stdin."""
    ok_file = tmp_path / 'ok.json'
    ok_file.write_text(json.dumps(_report({'ids': ['GHSA-2'], 'max_severity': '5.0'})), 'utf-8')
    osv_audit.osv_audit_command(str(ok_file))
    assert 'GHSA-2' in capsys.readouterr().err

    critical = json.dumps(_report({'ids': ['GHSA-1'], 'max_severity': '10.0'}))
    with patch.object(sys, 'stdin', io.StringIO(critical)), pytest.raises(SystemExit) as exit_info:
        osv_audit.osv_audit_command('-')
    assert exit_info.value.code == 1
    assert 'GHSA-1' in capsys.readouterr().err

    bad = tmp_path / 'bad.json'
    bad.write_text('nope', encoding='utf-8')
    with pytest.raises(SystemExit, match='Expecting value'):
        osv_audit.osv_audit_command(str(bad))
