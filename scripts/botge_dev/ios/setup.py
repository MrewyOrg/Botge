"""Build and link pinned iOS tools (xcodegen, swiftformat, swiftlint) in `ios/Tools/bin`."""

import os
from pathlib import Path

from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool, run

SWIFTLINT_REL = Path(
    '.build/artifacts/swiftlintplugins/SwiftLintBinary/SwiftLintBinary.artifactbundle/macos/swiftlint'
)


def setup_ios_tools(root: Path) -> None:
    """Build or link pinned iOS tools into `ios/Tools/bin` and print their versions."""
    tools_dir = root / 'ios' / 'Tools'
    swift = require_tool('swift')
    release = tools_dir / '.build' / 'release'
    swiftlint = tools_dir / SWIFTLINT_REL
    use_cached = os.environ.get('BOTGE_IOS_USE_CACHED_TOOLS') == 'true'

    if not (
        use_cached
        and os.access(release / 'xcodegen', os.X_OK)
        and os.access(release / 'swiftformat', os.X_OK)
        and os.access(swiftlint, os.X_OK)
    ):
        run((swift, 'package', 'resolve', '--force-resolved-versions'), cwd=tools_dir)
        run((swift, 'build', '--configuration', 'release', '--product', 'xcodegen'), cwd=tools_dir)
        run(
            (swift, 'build', '--configuration', 'release', '--product', 'swiftformat'),
            cwd=tools_dir,
        )
        bin_path = run(
            (swift, 'build', '--configuration', 'release', '--show-bin-path'),
            cwd=tools_dir,
            capture_output=True,
        ).stdout.strip()
        if bin_path:
            release = Path(bin_path)

    if not os.access(swiftlint, os.X_OK):
        fail(f'The pinned SwiftLint binary is missing: {swiftlint}')

    bin_dir = tools_dir / 'bin'
    bin_dir.mkdir(parents=True, exist_ok=True)
    targets = {
        'xcodegen': release / 'xcodegen',
        'swiftformat': release / 'swiftformat',
        'swiftlint': swiftlint,
    }
    for name, target in targets.items():
        link = bin_dir / name
        if link.exists() or link.is_symlink():
            link.unlink()
        link.symlink_to(target)

    for name in ('xcodegen', 'swiftformat', 'swiftlint'):
        version = run((str(bin_dir / name), '--version'), cwd=tools_dir, capture_output=True).stdout
        print(f'{name} {version.strip()}')


def setup_command() -> None:
    """Build and link pinned iOS tools into `ios/Tools/bin`."""
    setup_ios_tools(repo_root())
