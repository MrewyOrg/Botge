"""Record native benchmark medians without switching revisions or starting the bot."""

import hashlib
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType
from typing import TYPE_CHECKING, Annotated, TypedDict

import cyclopts

from botge_dev.core.console import fail
from botge_dev.core.json_validation import positive_number, read_json, record, sequence, text
from botge_dev.core.paths import repo_root

if TYPE_CHECKING:
    from collections.abc import Mapping

MAX_RUNS = 20  # Bound an accidental repeat request; three runs is the normal comparison.
MATCHING_METADATA = ('system', 'cpu', 'arch', 'rustc', 'profile', 'rustflags')


def command(*args: str) -> str:
    """Run a program-defined argument vector without invoking a shell."""
    executable = shutil.which(args[0])
    if executable is None:
        fail(f'Missing executable: {args[0]}')
    return subprocess.check_output(  # noqa: S603 - Fixed commands without a shell.
        (executable, *args[1:]),
        text=True,
        stderr=subprocess.STDOUT,
    ).strip()


def fingerprint() -> str:
    """Hash tracked and untracked Rust inputs so changing sources invalidate a recording."""
    digest = hashlib.sha256()
    paths = [
        *Path('crates').rglob('*.rs'),
        *Path('crates').rglob('Cargo.toml'),
        Path('Cargo.toml'),
        Path('Cargo.lock'),
        Path('rust-toolchain.toml'),
    ]
    for path in sorted(paths):
        digest.update(str(path).encode())
        digest.update(path.read_bytes())
    return digest.hexdigest()


@dataclass(frozen=True, slots=True)
class Results:
    """Validated machine metadata and immutable native timing samples."""

    metadata: Mapping[str, str]
    samples: Mapping[str, tuple[float, ...]]

    @classmethod
    def load(cls, path: Path) -> Results:
        """Reject malformed, empty, nonfinite or inconsistent benchmark recordings."""
        data = record(read_json(path))
        metadata = {key: text(data.get(key)) for key in MATCHING_METADATA if key != 'rustflags'}
        flags = data.get('rustflags')
        if not isinstance(flags, str):
            fail('Expected a RUSTFLAGS string')
        metadata['rustflags'] = flags
        samples = {
            name: tuple(positive_number(item) for item in sequence(values))
            for name, values in record(data.get('samples')).items()
        }
        runs = data.get('runs')
        if isinstance(runs, bool) or not isinstance(runs, int) or not 1 <= runs <= MAX_RUNS:
            fail('Invalid benchmark run count')
        if not samples or any(not name or len(values) != runs for name, values in samples.items()):
            fail('Benchmark samples must match the recorded run count')
        return cls(MappingProxyType(metadata), MappingProxyType(samples))


class Recording(TypedDict):
    """The complete JSON recording schema, including mutable samples during measurement."""

    system: str
    cpu: str
    arch: str
    rustc: str
    profile: str
    rustflags: str
    commit: str
    diff_sha256: str
    runs: int
    samples: dict[str, list[float]]


def record_benchmarks(path: Path, runs: int) -> None:
    """Measure repeated native benchmarks and create a new recording file."""
    if not 1 <= runs <= MAX_RUNS:
        fail(f'Runs must be between 1 and {MAX_RUNS}')
    if path.exists():
        fail('Use a new output path; benchmark recordings are never overwritten')
    state = fingerprint()
    samples: dict[str, list[float]] = {}
    metadata: Recording = {
        'system': platform.system(),
        'cpu': platform.processor() or 'unknown',
        'arch': platform.machine(),
        'rustc': command('rustc', '--version'),
        'profile': 'bench',
        'rustflags': os.environ.get('RUSTFLAGS', ''),
        'commit': command('git', 'rev-parse', 'HEAD'),
        'diff_sha256': state,
        'runs': runs,
        'samples': samples,
    }
    for index in range(runs):
        print(f'Benchmark run {index + 1}/{runs}', flush=True)
        output = command(sys.executable, '-m', 'botge_dev.cli', 'rust', 'bench')
        matches = re.findall(
            r'^test (\S+)\s+\.\.\. bench:\s+([\d,.]+) ns/iter', output, re.MULTILINE
        )
        if not matches:
            fail('No benchmark measurements found.\n' + output)
        for name, value in matches:
            samples.setdefault(name, []).append(positive_number(float(value.replace(',', ''))))
    if state != fingerprint() or any(len(values) != runs for values in samples.values()):
        fail('Source changed during recording or benchmark sets differed; discard this run')
    with path.open('x', encoding='utf-8') as output:
        json.dump(metadata, output, indent=2)
        output.write('\n')
    print(f'Saved {len(samples)} benchmarks to {path}')


def compare(before: Results, after: Results) -> None:
    """Compare matching benchmark sets on matching machines and toolchains."""
    for key in MATCHING_METADATA:
        if before.metadata[key] != after.metadata[key]:
            fail(f'Incompatible benchmark metadata: {key}')
    if before.samples.keys() != after.samples.keys():
        fail('Benchmark sets differ; record matching sets before comparing')
    print('Benchmark | before ns | after ns | change (negative is faster)')
    for name, samples in before.samples.items():
        old = statistics.median(samples)
        new = statistics.median(after.samples[name])
        print(f'{name} | {old:.2f} | {new:.2f} | {(new / old - 1) * 100:+.1f}%')


app = cyclopts.App(name='compare-benchmarks', help='Record and compare Rust benchmarks.')


@app.command(name='record')
def record_command(
    file: Annotated[Path, cyclopts.Parameter(help='New JSON output path.')],
    runs: Annotated[int, cyclopts.Parameter(help='Number of benchmark runs (1..20).')] = 3,
) -> None:
    """Measure repeated native benchmarks and create a new recording file."""
    target = file.resolve()
    os.chdir(repo_root())
    record_benchmarks(target, runs)


@app.command(name='compare')
def compare_command(
    before: Annotated[Path, cyclopts.Parameter(help='Baseline recording JSON.')],
    after: Annotated[Path, cyclopts.Parameter(help='Candidate recording JSON.')],
) -> None:
    """Compare matching benchmark recordings."""
    compare(Results.load(before), Results.load(after))
