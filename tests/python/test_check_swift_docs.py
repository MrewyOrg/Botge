"""Exercise Swift documentation tag rules on temporary source trees."""

from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.ios import swift_docs as docs


def _tree(root: Path, source: str) -> Path:
    """Write one framework source file and return its path."""
    path = root / 'ios' / 'BotgeKit' / 'Sample.swift'
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source, encoding='utf-8')
    return path


def _findings(root: Path, source: str) -> list[str]:
    """Check `source` as a framework file and return the finding messages."""
    _tree(root, source)
    return [finding.message for finding in docs.check(root)]


def test_untagged_parameters_and_results_are_reported(tmp_path: Path) -> None:
    """Report each undocumented parameter and a missing result tag."""
    source = (
        '/// Adds numbers.\n'
        '@discardableResult\n'
        'public static func add(_ first: Int, to second: Int) -> Int {\n'
        '  first + second\n'
        '}\n'
    )
    assert _findings(tmp_path, source) == [
        'document parameter `first`',
        'document parameter `second`',
        'document the result with `- Returns:`',
    ]


def test_tags_backticked_names_and_described_results_pass(tmp_path: Path) -> None:
    """Accept tags, names in backticks, `Whether` summaries and unnamed parameters."""
    source = (
        '/// Sums values.\n'
        '///\n'
        '/// - Parameters:\n'
        '///   - first: The first value.\n'
        '///   - second: The second value.\n'
        '/// - Returns: The sum.\n'
        'func sum(\n'
        '  first: Int,\n'
        '  second: [String: Int]\n'
        ') -> Int where Int: Sendable {\n'
        '  0\n'
        '}\n'
        '\n'
        '/// Whether `value` is even.\n'
        'func isEven(_ value: Int) -> Bool { value % 2 == 0 }\n'
        '\n'
        '/// Creates a sample with `name`.\n'
        'init(name: String) {}\n'
        '\n'
        '/// - Parameter count: How many.\n'
        'mutating func repeatCount(count: Int) {}\n'
        '\n'
        '/// Answers every request.\n'
        'func data(for _: URLRequest) -> Void {}\n'
        '\n'
        'func undocumented(value: Int) -> Int { value }\n'
        '\n'
        '/// Returns the text.\n'
        'subscript(index: Int) -> String { "" }\n'
    )
    assert _findings(tmp_path, source) == ['document parameter `index`']


def test_unterminated_signatures_and_command_report_findings(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Read truncated signatures and exit with status 1 when tags are missing."""
    assert docs.signature(['func broken(value: Int'], 0)[0] == 'value: Int'
    assert docs.result_type(' throws') is None

    _tree(tmp_path, '/// Uses a value.\nfunc use(value: Int) {}\n')
    with (
        patch.object(docs, 'repo_root', return_value=tmp_path),
        pytest.raises(SystemExit) as raised,
    ):
        docs.check_docs_command()
    assert raised.value.code == 1
    assert 'ios/BotgeKit/Sample.swift:2: document parameter `value`' in capsys.readouterr().err

    _tree(tmp_path, '/// Uses `value`.\nfunc use(value: Int) {}\n')
    with (
        patch.object(docs, 'repo_root', return_value=tmp_path),
        pytest.raises(SystemExit) as raised_ok,
    ):
        docs.check_docs_command()
    assert raised_ok.value.code == 0
