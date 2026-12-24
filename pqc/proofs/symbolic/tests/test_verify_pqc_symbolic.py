"""Offline tests for `verify_pqc_symbolic.py`."""

import copy

import pytest
import verify_pqc_symbolic as vp


def test_real_spec_passes_all_checks() -> None:
    """The exported `pqc/proofs/spec.json` satisfies every SymPy, NTT, and Z3 check."""
    vp.main()


def test_failure_paths_raise_clearly() -> None:
    """Corrupted parameters, bounds, framing, or theorem lists fail loudly."""
    spec = vp.load_spec()

    bad_root = copy.deepcopy(spec)
    bad_root['ml_kem']['zeta'] = 19
    with pytest.raises(SystemExit, match='zeta'):
        vp.verify_params_and_roots(bad_root)

    bad_bound = copy.deepcopy(spec)
    bad_bound['ml_kem']['compress_bounds'][0]['max_err'] = 831
    with pytest.raises(SystemExit, match='Compress bound mismatch'):
        vp.verify_modular_and_rounding_z3(bad_bound)

    bad_noise = copy.deepcopy(spec)
    bad_noise['ml_kem']['max_noise_bound'] = 832
    with pytest.raises(SystemExit, match='Z3 counterexample'):
        vp.verify_modular_and_rounding_z3(bad_noise)

    bad_proto = copy.deepcopy(spec)
    bad_proto['protocol']['sig_domain'] = bad_proto['protocol']['kem_domain']
    with pytest.raises(SystemExit, match='domain tags'):
        vp.verify_protocol_invariants(bad_proto)

    with pytest.raises(SystemExit, match='outside u64'):
        vp.encode_len(vp.U64_MAX)
