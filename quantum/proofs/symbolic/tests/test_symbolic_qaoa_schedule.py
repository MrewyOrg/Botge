"""Unit test for `symbolic_qaoa_schedule`."""

import unittest

from symbolic_qaoa_schedule import verify_qaoa_schedule


class QaoaScheduleTests(unittest.TestCase):
    """Run the GM-QAOA-1 symbolic and Z3 verification."""

    def test_qaoa_schedule_checks_pass(self) -> None:
        """All normalization, variance advantage, gate count, and Z3 checks pass."""
        verify_qaoa_schedule()
