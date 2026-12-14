"""Build pydoc HTML for `botge_dev` and symbolic proof helpers."""

import html
import os
import pydoc
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root


def _discover_modules(root: Path) -> tuple[list[str], list[Path]]:
    """Return importable module names and sys.path roots for `botge_dev` and symbolic helpers."""
    modules: list[str] = []
    extra_dirs: list[Path] = []
    package_root = root / 'scripts' / 'botge_dev'
    if package_root.is_dir():
        extra_dirs.append(root / 'scripts')
        for path in sorted(package_root.rglob('*.py')):
            if path.name == '__init__.py':
                rel = path.parent.relative_to(root / 'scripts')
                modules.append('.'.join(rel.parts))
            else:
                rel = path.with_suffix('').relative_to(root / 'scripts')
                modules.append('.'.join(rel.parts))
    for symbolic_dir in (
        root / 'analysis' / 'proofs' / 'symbolic',
        root / 'quantum' / 'proofs' / 'symbolic',
        root / 'chemistry' / 'proofs' / 'symbolic',
    ):
        if symbolic_dir.is_dir():
            extra_dirs.append(symbolic_dir)
            modules.extend(
                path.stem
                for path in sorted(symbolic_dir.glob('*.py'))
                if path.stem != '__init__' and path.stem.isidentifier()
            )
    return modules, extra_dirs


def build(root: Path, output: Path) -> tuple[Path, ...]:
    """Render each module and publish HTML only after every module succeeds.

    Raises:
        SystemExit: Module names collide, imports fail or pydoc omits a document.
        OSError: Files cannot be created, copied or read.
        subprocess.TimeoutExpired: Documentation does not finish within 60 seconds.

    """
    modules, directories = _discover_modules(root)
    if not modules or len(modules) != len(set(modules)):
        message = 'Python helpers must have unique, importable module names'
        raise SystemExit(message)

    with tempfile.TemporaryDirectory(prefix='botge-pydoc-') as temporary:
        staging = Path(temporary)
        script = (
            'import pydoc, sys\n'
            'for name in sys.argv[1:]:\n'
            '    __import__(name)\n'
            '    pydoc.writedoc(name)\n'
        )
        result = subprocess.run(  # noqa: S603 - Runs pydoc on repository-owned modules without a shell.
            (sys.executable, '-c', script, *modules),
            cwd=staging,
            env={
                **os.environ,
                'PYTHONPATH': os.pathsep.join(map(str, directories)),
            },
            timeout=60,
            check=False,
        )
        if result.returncode:
            raise SystemExit(result.returncode)
        pages = tuple(staging / f'{name}.html' for name in modules)
        missing = [page.name for page in pages if not page.is_file()]
        if missing:
            message = f'Missing pydoc output for: {", ".join(missing)}'
            raise SystemExit(message)
        if output.exists():
            shutil.rmtree(output)
        output.mkdir(parents=True)
        published = tuple(output / page.name for page in pages)
        for source_page, target_page in zip(pages, published, strict=True):
            shutil.copyfile(source_page, target_page)
        items = '\n'.join(
            f'<li><a href="{html.escape(page.name)}">{html.escape(page.stem)}</a></li>'
            for page in published
        )
        index = pydoc.html.page(
            'Botge Python Helpers',
            f'<h1>Botge Python Helpers</h1><ul>\n{items}\n</ul>',
        )
        (output / 'index.html').write_text(index, encoding='utf-8')
        return published


def pydoc_command(
    *,
    output: Annotated[
        Path | None,
        cyclopts.Parameter(help='Destination directory (defaults to target/pydoc).'),
    ] = None,
) -> None:
    """Build pydoc HTML for `botge_dev` and symbolic proof helpers."""
    root = repo_root()
    destination = output if output is not None else root / 'target' / 'pydoc'
    pages = build(root, destination)
    print(f'Built {len(pages)} pydoc pages in {destination}')
