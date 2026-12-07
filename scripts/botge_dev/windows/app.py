"""`botge-dev windows` subcommand group."""

import cyclopts

app = cyclopts.App(name='windows', help='Windows WinUI lint, tests, coverage, and publish.')
app.command(
    'botge_dev.windows.checks:static_command',
    name='static',
    help='Verify C# formatting and build with warnings as errors.',
)
app.command(
    'botge_dev.windows.checks:format_command',
    name='format',
    help='Format C# projects, or only the staged files that belong to them.',
)
app.command(
    'botge_dev.windows.checks:test_command',
    name='test',
    help='Run the core tests, and the WinUI tests on Windows, then enforce 90% coverage.',
)
app.command(
    'botge_dev.windows.checks:lock_command',
    name='lock',
    help='Refresh the NuGet package lockfiles for the Windows solution.',
)
app.command(
    'botge_dev.windows.checks:publish_command',
    name='publish',
    help='Publish win-x64 and win-arm64 MSIX packages (self-contained Windows App SDK).',
)
app.command(
    'botge_dev.windows.checks:sign_command',
    name='sign',
    help='Sign published MSIX packages with a local self-signed certificate.',
)
app.command(
    'botge_dev.windows.checks:ci_command',
    name='ci',
    help='Run static checks, tests, the coverage gate, and both MSIX publishes.',
)
