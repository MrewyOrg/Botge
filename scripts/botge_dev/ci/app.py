"""`botge-dev ci` subcommand group."""

import cyclopts

app = cyclopts.App(name='ci', help='GitHub Actions CI helpers and gates.')
app.command(
    'botge_dev.ci.coverage:check_python_coverage_command',
    name='python-coverage',
    help='Enforce per-file line and branch coverage budgets from a coverage.py JSON report.',
)
app.command(
    'botge_dev.ci.cargo_audit:cargo_audit_command',
    name='cargo-audit',
    help='Validate a `cargo-audit --json` file (or `-` for stdin) and exit non-zero on findings.',
)
app.command(
    'botge_dev.ci.osv_audit:osv_audit_command',
    name='osv-audit',
    help='Validate an OSV-Scanner JSON report and exit non-zero on critical vulnerabilities.',
)
app.command(
    'botge_dev.ci.candidate_matrix:matrix_command',
    name='matrix',
    help='Emit the candidate matrix JSON to stdout or `--github-output`.',
)
app.command(
    'botge_dev.ci.render_summary:summary_command',
    name='summary',
    help='Render the CI summary table to `--output`, `$GITHUB_STEP_SUMMARY`, or stdout.',
)
app.command(
    'botge_dev.ci.validate_filters:filters_command',
    name='filters',
    help='Validate CI path filters from the command line.',
)
app.command(
    'botge_dev.ci.smoke_sidecar:smoke_sidecar_command',
    name='smoke-sidecar',
    help='Smoke-test a built sidecar container image.',
)
app.command(
    'botge_dev.ci.stage_papers:stage_papers_command',
    name='stage-papers',
    help='Stage compiled specification PDFs and proof specs into a verified release tar archive.',
)
app.command(
    'botge_dev.ci.stage_lectures:stage_lectures_command',
    name='stage-lectures',
    help='Stage compiled dark lecture PPTX decks into a verified release tar archive.',
)
