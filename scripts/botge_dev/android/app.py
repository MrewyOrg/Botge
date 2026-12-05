"""`botge-dev android` subcommand group."""

import cyclopts

app = cyclopts.App(
    name='android', help='Android Gradle lint, tests, coverage, screenshots, and emulator checks.'
)
app.command(
    'botge_dev.android.checks:static_command',
    name='static',
    help='Run ktlint, detekt, and Android Lint with warnings as errors.',
)
app.command(
    'botge_dev.android.checks:format_command',
    name='format',
    help='Rewrite Kotlin files with ktlint through Spotless.',
)
app.command(
    'botge_dev.android.checks:test_command',
    name='test',
    help='Run unit, Robolectric, and screenshot tests and enforce 90% coverage.',
)
app.command(
    'botge_dev.android.checks:ci_command',
    name='ci',
    help='Run static checks, tests, coverage, and the release and test APK builds.',
)
app.command(
    'botge_dev.android.checks:device_command',
    name='device',
    help='Run instrumented tests, including Advanced Protection, on a connected emulator.',
)
app.command(
    'botge_dev.android.checks:screenshots_command',
    name='screenshots',
    help='Compare screenshots with reviewed goldens, or re-record them with --record.',
)
app.command(
    'botge_dev.android.checks:lock_command',
    name='lock',
    help='Refresh the Gradle dependency lockfiles.',
)
