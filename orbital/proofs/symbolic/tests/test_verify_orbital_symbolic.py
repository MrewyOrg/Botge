"""Tests for the orbital SymPy, Z3, and 50-digit mpmath verifier."""

from __future__ import annotations

import pytest
import verify_orbital_symbolic


def test_verify_orbital_symbolic_passes() -> None:
    """All scenario, symbolic, Z3, and `2^-80` certificate checks succeed."""
    verify_orbital_symbolic.verify_all()


def test_verify_certificates_rejects_bad_enclosure() -> None:
    """A shifted lower endpoint fails the `2^-80` enclosure check."""
    spec = verify_orbital_symbolic.load_spec()
    bad = dict(spec)
    bad_certs = dict(spec['certificates'])
    bad_certs['sqrt2_lo'] = str(int(bad_certs['sqrt2_lo']) + 5)
    bad['certificates'] = bad_certs
    with pytest.raises(ValueError, match='sqrt2_lo enclosure'):
        verify_orbital_symbolic.verify_certificates(bad)
