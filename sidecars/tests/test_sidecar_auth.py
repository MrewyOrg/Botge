"""Unit tests for the bearer check and docs switch shared by both science sidecars."""

import os
import sys
import unittest
from pathlib import Path
from unittest import mock

SIDECARS_DIR = Path(__file__).resolve().parent.parent
if str(SIDECARS_DIR) not in sys.path:
    sys.path.insert(0, str(SIDECARS_DIR))

import sidecar_auth  # noqa: E402 - The shared module lives in the parent sidecars directory.


class SidecarAuthTests(unittest.TestCase):
    """Cover secret loading, the start-up refusal, bearer matching, and the docs flag."""

    def test_configured_secret_prefers_the_override_and_trims(self) -> None:
        """An explicit value wins over the environment, and whitespace is ignored."""
        with mock.patch.dict(os.environ, {'BOTGE_TEST_SECRET': '  from-env \n'}):
            self.assertEqual(sidecar_auth.configured_secret('BOTGE_TEST_SECRET'), 'from-env')
            self.assertEqual(
                sidecar_auth.configured_secret('BOTGE_TEST_SECRET', ' given '), 'given'
            )
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertEqual(sidecar_auth.configured_secret('BOTGE_TEST_SECRET'), '')

    def test_require_secret_refuses_blank(self) -> None:
        """A blank secret raises with the variable's name; a set one passes."""
        with self.assertRaisesRegex(RuntimeError, 'BOTGE_TEST_SECRET must be set'):
            sidecar_auth.require_secret('BOTGE_TEST_SECRET', '')
        sidecar_auth.require_secret('BOTGE_TEST_SECRET', 'set')

    def test_bearer_matches_only_the_exact_ascii_header(self) -> None:
        """Only `Bearer <secret>` matches; missing, wrong, non-ASCII and blank-secret do not."""
        self.assertTrue(sidecar_auth.bearer_matches('Bearer s3cret', 's3cret'))
        for header in (None, '', 'Bearer other', 'bearer s3cret', 'Bearer s3creté'):
            with self.subTest(header=header):
                self.assertFalse(sidecar_auth.bearer_matches(header, 's3cret'))
        self.assertFalse(sidecar_auth.bearer_matches('Bearer ', ''))

    def test_docs_flag_reads_the_environment(self) -> None:
        """`BOTGE_SIDECAR_DOCS` enables docs for 1, true or yes; an override wins."""
        for value, expected in (('1', True), (' TRUE ', True), ('yes', True), ('0', False)):
            with (
                self.subTest(value=value),
                mock.patch.dict(os.environ, {'BOTGE_SIDECAR_DOCS': value}),
            ):
                self.assertIs(sidecar_auth.docs_enabled(), expected)
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertFalse(sidecar_auth.docs_enabled())
            self.assertTrue(sidecar_auth.docs_enabled(override=True))


if __name__ == '__main__':
    unittest.main()
