"""Root CLI entrypoint for `botge-dev`."""

import cyclopts

app = cyclopts.App(
    name='botge-dev',
    help='Botge development, CI, and operations CLI.',
)

app.command(
    'botge_dev.doctor:doctor_command',
    name='doctor',
    help='Check development prerequisites without installing tools or starting services.',
)
app.command(
    'botge_dev.rust.app:app',
    name='rust',
    help='Rust workspace checks, coverage, stable tests, Miri, and benchmarks.',
)
app.command(
    'botge_dev.ios.app:app',
    name='ios',
    help='iOS Xcode, SwiftLint, SwiftFormat, and coverage checks.',
)
app.command(
    'botge_dev.android.app:app',
    name='android',
    help='Android Gradle lint, tests, coverage, screenshots, and emulator checks.',
)
app.command(
    'botge_dev.windows.app:app',
    name='windows',
    help='Windows WinUI lint, tests, coverage, and publish.',
)
app.command(
    'botge_dev.activity.app:app',
    name='activity',
    help='Go Activity origin staging and server checks.',
)
app.command(
    'botge_dev.docs.app:app',
    name='docs',
    help='Starlight documentation site and API reference checks.',
)
app.command(
    'botge_dev.web:app',
    name='web',
    help='Web, TypeScript, and Vitest checks via npm.',
)
app.command(
    'botge_dev.client.app:app',
    name='client',
    help='Cross-client WASM/UniFFI binding generation and parity tests.',
)
app.command(
    'botge_dev.proofs.app:app',
    name='proofs',
    help='Formal verification checks (Lean, SymPy/Z3, certificates, TeX).',
)
app.command(
    'botge_dev.quantum.app:app',
    name='quantum',
    help='Q# static lint, Base QIR, tests, and coverage.',
)
app.command(
    'botge_dev.quality.app:app',
    name='quality',
    help='Repository-wide lint, type, coverage, and doc checks.',
)
app.command(
    'botge_dev.ci.app:app',
    name='ci',
    help='GitHub Actions CI helpers and gates.',
)
app.command(
    'botge_dev.ops.app:app',
    name='ops',
    help='Operational backup and maintenance commands.',
)
app.command(
    'botge_dev.agent.app:app',
    name='agent',
    help='Agent reference cache and benchmark helpers.',
)


def main() -> None:
    """Run the `botge-dev` CLI."""
    app()


if __name__ == '__main__':
    main()
