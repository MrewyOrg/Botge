"""`botge-dev windows` subcommand group."""

import cyclopts

app = cyclopts.App(name='windows', help='Windows WinUI lint, tests, coverage, and publish.')
app.command(
    'botge_dev.windows.checks:static_command',
    name='static',
    help='Verify C# formatting and build with warnings as errors.',
)
app.command(
    'botge_dev.windows.checks:test_command',
    name='test',
    help='Run tests and enforce 90% line coverage per class and 90% line and branch coverage.',
)
app.command(
    'botge_dev.windows.checks:publish_command',
    name='publish',
    help='Publish self-contained unpackaged win-x64 and win-arm64 builds.',
)
app.command(
    'botge_dev.windows.checks:ci_command',
    name='ci',
    help='Run static checks, tests, coverage, and the self-contained publish.',
)
