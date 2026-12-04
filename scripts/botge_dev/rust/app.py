"""`botge-dev rust` subcommand group."""

import cyclopts

app = cyclopts.App(
    name='rust', help='Rust workspace checks, coverage, stable tests, Miri, and benchmarks.'
)
app.command(
    'botge_dev.rust.checks:static_command',
    name='static',
    help='Run rustfmt, Clippy, private Rustdoc, and doctests.',
)
app.command(
    'botge_dev.rust.checks:dependencies_command',
    name='dependencies',
    help='Run cargo-hack feature powerset and cargo-udeps checks.',
)
app.command(
    'botge_dev.rust.checks:coverage_command',
    name='coverage',
    help='Run all Rust tests and enforce the 95% per-file coverage gate.',
)
app.command(
    'botge_dev.rust.checks:stable_command',
    name='stable',
    help='Build and run the workspace tests on the stable `rust-version` production uses.',
)
app.command(
    'botge_dev.rust.checks:miri_command',
    name='miri',
    help='Run pure Rust unit tests under Miri.',
)
app.command(
    'botge_dev.rust.checks:bench_command',
    name='bench',
    help='Run nightly libtest benchmarks.',
)
app.command(
    'botge_dev.rust.ffmpeg:install_ffmpeg_command',
    name='install-ffmpeg',
    help='Install pinned FFmpeg and FFprobe binaries into `install_dir`.',
)
