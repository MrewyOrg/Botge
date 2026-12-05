"""`botge-dev ios` subcommand group."""

import cyclopts

app = cyclopts.App(
    name='ios', help='iOS and macOS Xcode, SwiftLint, SwiftFormat, and coverage checks.'
)
app.command(
    'botge_dev.ios.checks:static_command',
    name='static',
    help='Run SwiftFormat lint, strict SwiftLint, and Swift documentation tag checks.',
)
app.command(
    'botge_dev.ios.checks:lint_command',
    name='lint',
    help='Run SwiftFormat lint and strict SwiftLint (or targeted SwiftLint on given files).',
)
app.command(
    'botge_dev.ios.checks:format_command',
    name='format',
    help='Rewrite Swift files with SwiftFormat.',
)
app.command(
    'botge_dev.ios.checks:generate_command',
    name='generate',
    help='Regenerate `ios/Botge.xcodeproj` from `ios/project.yml` using XcodeGen.',
)
app.command(
    'botge_dev.ios.checks:analyze_command',
    name='analyze',
    help="Clean-build every target and run SwiftLint's analyzer rules.",
)
app.command(
    'botge_dev.ios.checks:test_command',
    name='test',
    help='Generate project, run all iOS tests, and enforce 90% per-file Swift coverage.',
)
app.command(
    'botge_dev.ios.checks:ci_command',
    name='ci',
    help='Analyze a clean instrumented build, test that build, and check coverage.',
)
app.command(
    'botge_dev.ios.checks:lockdown_command',
    name='lockdown',
    help='Run Lockdown.xctestplan on the Lockdown simulator.',
)
app.command(
    'botge_dev.ios.checks:targeted_command',
    name='targeted',
    help='Run only the named test suites or tests and print one result line per test.',
)
app.command(
    'botge_dev.ios.checks:run_command',
    name='run',
    help='Build, install, and launch the iOS app on the simulator.',
)
app.command(
    'botge_dev.ios.mac:mac_build_command',
    name='mac-build',
    help='Build the macOS app and its test bundles.',
)
app.command(
    'botge_dev.ios.mac:mac_test_command',
    name='mac-test',
    help='Run the macOS tests, signed with the development team so Keychain calls work.',
)
app.command(
    'botge_dev.ios.mac:mac_run_command',
    name='mac-run',
    help='Build and open the macOS app.',
)
app.command(
    'botge_dev.ios.setup:setup_command',
    name='setup',
    help='Build and link pinned iOS tools into `ios/Tools/bin`.',
)
app.command(
    'botge_dev.ios.swift_docs:check_docs_command',
    name='swift-docs',
    help='Print findings and exit with status 1 when any Swift doc tag is missing.',
)
