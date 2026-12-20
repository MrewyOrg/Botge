"""Independent SymPy, Z3, and finite-field verification for `pqc/proofs/spec.json`."""

from __future__ import annotations

import importlib
import json
from pathlib import Path
from typing import Any, cast

# SymPy and Z3 ship without complete type stubs; expressions are dynamically typed.
type Dynamic = Any

sp: Dynamic = importlib.import_module('sympy')
z3: Dynamic = importlib.import_module('z3')

DEFAULT_SPEC_PATH = Path(__file__).resolve().parent.parent / 'spec.json'
U64_MAX = 2**64
I16_MAX = 32767
BARRETT_BOUND = 1665
DOMAIN_TAG_COUNT = 3


def require(condition: object, message: str) -> None:
    """Raise `SystemExit` with `message` if `condition` is false."""
    if not bool(condition):
        raise SystemExit(message)


def load_spec(spec_path: Path = DEFAULT_SPEC_PATH) -> dict[str, Any]:
    """Load and parse `pqc/proofs/spec.json`."""
    return cast('dict[str, Any]', json.loads(spec_path.read_text(encoding='utf-8')))


def verify_params_and_roots(spec: dict[str, Any]) -> None:
    """Verify primality, NTT root orders, and Montgomery/Barrett constants with SymPy."""
    kem = cast('dict[str, Any]', spec['ml_kem'])
    dsa = cast('dict[str, Any]', spec['ml_dsa'])

    q_kem = int(kem['q'])
    zeta_kem = int(kem['zeta'])
    r_kem = int(kem['mont_r'])
    require(sp.isprime(q_kem), f'ML-KEM q={q_kem} is not prime')
    require(q_kem % int(kem['n']) == 1, 'ML-KEM q - 1 must be divisible by n')
    require(pow(zeta_kem, 128, q_kem) == q_kem - 1, 'ML-KEM zeta^128 != -1 mod q')
    require(pow(zeta_kem, 256, q_kem) == 1, 'ML-KEM zeta^256 != 1 mod q')
    require(pow(zeta_kem, 64, q_kem) != q_kem - 1, 'ML-KEM zeta is not primitive 256-th root')
    require((q_kem * int(kem['q_inv'])) % r_kem == 1, 'ML-KEM q * q_inv != 1 mod R')
    require((q_kem * int(kem['q_inv_signed'])) % r_kem == 1, 'ML-KEM signed q_inv invalid')
    barrett_v = (int(kem['barrett_s']) + q_kem // 2) // q_kem
    require(int(kem['barrett_v']) == barrett_v, 'ML-KEM Barrett multiplier mismatch')

    q_dsa = int(dsa['q'])
    zeta_dsa = int(dsa['zeta'])
    r_dsa = int(dsa['mont_r'])
    require(sp.isprime(q_dsa), f'ML-DSA q={q_dsa} is not prime')
    require(q_dsa % (2 * int(dsa['n'])) == 1, 'ML-DSA q - 1 must be divisible by 2n')
    require(pow(zeta_dsa, 256, q_dsa) == q_dsa - 1, 'ML-DSA zeta^256 != -1 mod q')
    require(pow(zeta_dsa, 512, q_dsa) == 1, 'ML-DSA zeta^512 != 1 mod q')
    require(pow(zeta_dsa, 128, q_dsa) != q_dsa - 1, 'ML-DSA zeta is not primitive 512-th root')
    require((q_dsa * int(dsa['q_inv'])) % r_dsa == 1, 'ML-DSA q * q_inv != 1 mod R')
    require(int(dsa['beta']) == int(dsa['tau']) * int(dsa['eta']), 'ML-DSA beta != tau * eta')
    require(int(dsa['gamma2']) == (q_dsa - 1) // 32, 'ML-DSA gamma2 != (q - 1) / 32')


def _negacyclic_eval(coeffs: list[int], zeta: int, q: int) -> list[int]:
    """Evaluate polynomial at odd powers `zeta^(2j+1)` modulo `q`."""
    n = len(coeffs)
    out: list[int] = []
    for j in range(n):
        r = pow(zeta, 2 * j + 1, q)
        acc = 0
        rp = 1
        for c in coeffs:
            acc = (acc + c * rp) % q
            rp = (rp * r) % q
        out.append(acc)
    return out


def _negacyclic_inv_eval(evals: list[int], zeta: int, q: int) -> list[int]:
    """Invert `_negacyclic_eval` over `Z_q`."""
    n = len(evals)
    inv_n = pow(n, -1, q)
    out: list[int] = []
    for i in range(n):
        acc = 0
        for j, yj in enumerate(evals):
            inv_r = pow(zeta, -(2 * j + 1), q)
            acc = (acc + yj * pow(inv_r, i, q)) % q
        out.append((inv_n * acc) % q)
    return out


def _negacyclic_mul(a: list[int], b: list[int], q: int) -> list[int]:
    """Exact negacyclic convolution in `Z_q[X]/(X^n + 1)`."""
    n = len(a)
    out = [0] * n
    for i, ai in enumerate(a):
        for l_idx, bl in enumerate(b):
            s = i + l_idx
            if s < n:
                out[s] = (out[s] + ai * bl) % q
            else:
                out[s - n] = (out[s - n] - ai * bl) % q
    return out


def verify_ntt_isomorphisms(spec: dict[str, Any]) -> None:
    """Cross-check ML-DSA 256-point NTT and ML-KEM 128-slot incomplete quadratic NTT."""
    dsa = cast('dict[str, Any]', spec['ml_dsa'])
    q_dsa = int(dsa['q'])
    zeta_dsa = int(dsa['zeta'])
    n_dsa = int(dsa['n'])
    a_dsa = [(37 * i + 11) % q_dsa for i in range(n_dsa)]
    b_dsa = [(53 * i * i + 19) % q_dsa for i in range(n_dsa)]
    ea = _negacyclic_eval(a_dsa, zeta_dsa, q_dsa)
    eb = _negacyclic_eval(b_dsa, zeta_dsa, q_dsa)
    require(_negacyclic_inv_eval(ea, zeta_dsa, q_dsa) == a_dsa, 'ML-DSA NTT round-trip failed')
    prod_dsa = _negacyclic_mul(a_dsa, b_dsa, q_dsa)
    ep = _negacyclic_eval(prod_dsa, zeta_dsa, q_dsa)
    pw = [(ea[j] * eb[j]) % q_dsa for j in range(n_dsa)]
    require(ep == pw, 'ML-DSA NTT convolution mismatch')

    kem = cast('dict[str, Any]', spec['ml_kem'])
    q_kem = int(kem['q'])
    zeta_kem = int(kem['zeta'])
    m_kem = int(kem['m'])
    a0 = [(29 * i + 3) % q_kem for i in range(m_kem)]
    a1 = [(41 * i + 7) % q_kem for i in range(m_kem)]
    b0 = [(17 * i + 5) % q_kem for i in range(m_kem)]
    b1 = [(61 * i + 13) % q_kem for i in range(m_kem)]
    full_a = [val for pair in zip(a0, a1, strict=True) for val in pair]
    full_b = [val for pair in zip(b0, b1, strict=True) for val in pair]
    full_prod = _negacyclic_mul(full_a, full_b, q_kem)
    c0, c1 = full_prod[0::2], full_prod[1::2]
    ea0 = _negacyclic_eval(a0, zeta_kem, q_kem)
    ea1 = _negacyclic_eval(a1, zeta_kem, q_kem)
    eb0 = _negacyclic_eval(b0, zeta_kem, q_kem)
    eb1 = _negacyclic_eval(b1, zeta_kem, q_kem)
    ec0 = _negacyclic_eval(c0, zeta_kem, q_kem)
    ec1 = _negacyclic_eval(c1, zeta_kem, q_kem)
    require(_negacyclic_inv_eval(ea0, zeta_kem, q_kem) == a0, 'ML-KEM INTT even round-trip failed')
    require(_negacyclic_inv_eval(ea1, zeta_kem, q_kem) == a1, 'ML-KEM INTT odd round-trip failed')
    for j in range(m_kem):
        gamma = pow(zeta_kem, 2 * j + 1, q_kem)
        lhs = (ec0[j], ec1[j])
        rhs = (
            (ea0[j] * eb0[j] + ea1[j] * eb1[j] * gamma) % q_kem,
            (ea0[j] * eb1[j] + ea1[j] * eb0[j]) % q_kem,
        )
        require(lhs == rhs, f'ML-KEM basecase convolution mismatch at slot {j}')


def _z3_center_mod(x: Dynamic, m: int) -> Dynamic:
    r = x % m
    return z3.If(2 * r > m, r - m, r)


def _assert_unsat(solver: Dynamic, label: str) -> None:
    result = solver.check()
    require(result == z3.unsat, f'Z3 counterexample found for {label}: {result}')


def _verify_montgomery_z3(q: int, r: int, q_inv: int, label: str) -> None:
    a = z3.Int('a')
    t = _z3_center_mod(a * q_inv, r)
    num = a - t * q
    red = num / r

    s_div = z3.Solver()
    s_div.add(num % r != 0)
    _assert_unsat(s_div, f'{label} Montgomery divisibility')

    red_var = z3.Int('red')
    s_cong = z3.Solver()
    s_cong.add(num == r * red_var, (red_var * r) % q != a % q)
    _assert_unsat(s_cong, f'{label} Montgomery congruence')

    s_rng = z3.Solver()
    s_rng.add(2 * z3.If(a >= 0, a, -a) < q * r)
    s_rng.add(z3.Or(red >= q, red <= -q))
    _assert_unsat(s_rng, f'{label} Montgomery range bound')


def _verify_rounding_and_decompose_z3(kem: dict[str, Any], dsa: dict[str, Any]) -> None:
    """Prove FIPS 203 compression/decryption and FIPS 204 Power2Round/Decompose bounds."""
    q_kem = int(kem['q'])
    for entry in cast('list[dict[str, int]]', kem['compress_bounds']):
        d = int(entry['d'])
        bound = int(entry['max_err'])
        expected = (q_kem + 2**d) // 2 ** (d + 1)
        require(bound == expected, f'Compress bound mismatch for d={d}: {bound} != {expected}')
        x = z3.Int('x')
        p = 2**d
        y = ((p * x + q_kem // 2) / q_kem) % p
        z_val = (q_kem * y + 2 ** (d - 1)) / p
        err = _z3_center_mod(x - z_val, q_kem)
        sc = z3.Solver()
        sc.add(x >= 0, x < q_kem)
        sc.add(z3.Or(err > bound, err < -bound))
        _assert_unsat(sc, f'ML-KEM Compress_{d} rounding bound')

    max_noise = int(kem['max_noise_bound'])
    m = z3.Int('m')
    e = z3.Int('e')
    enc = (1665 * m + e) % q_kem
    dec = ((2 * enc + q_kem // 2) / q_kem) % 2
    sd = z3.Solver()
    sd.add(z3.Or(m == 0, m == 1), e >= -max_noise, e <= max_noise, dec != m)
    _assert_unsat(sd, 'ML-KEM decryption correctness')

    q_dsa = int(dsa['q'])
    r = z3.Int('r')
    two_d = 2 ** int(dsa['d'])
    half_d = two_d // 2
    r0_p = z3.If(r % two_d > half_d, r % two_d - two_d, r % two_d)
    r1_p = (r - r0_p) / two_d
    sp2 = z3.Solver()
    sp2.add(r >= 0, r < q_dsa)
    sp2.add(z3.Or(r1_p * two_d + r0_p != r, r0_p <= -half_d, r0_p > half_d))
    _assert_unsat(sp2, 'ML-DSA Power2Round')

    g2 = int(dsa['gamma2'])
    two_g = 2 * g2
    r0_raw = z3.If(r % two_g > g2, r % two_g - two_g, r % two_g)
    r1_d = z3.If(r - r0_raw == q_dsa - 1, 0, (r - r0_raw) / two_g)
    r0_d = z3.If(r - r0_raw == q_dsa - 1, r0_raw - 1, r0_raw)
    sdec = z3.Solver()
    sdec.add(r >= 0, r < q_dsa)
    sdec.add(z3.Or((r1_d * two_g + r0_d) % q_dsa != r % q_dsa, r0_d < -g2, r0_d > g2))
    _assert_unsat(sdec, 'ML-DSA Decompose')


def verify_modular_and_rounding_z3(spec: dict[str, Any]) -> None:
    """Prove Montgomery, Barrett, compression, decryption, and Decompose bounds with Z3."""
    kem = cast('dict[str, Any]', spec['ml_kem'])
    dsa = cast('dict[str, Any]', spec['ml_dsa'])
    q_kem = int(kem['q'])
    _verify_montgomery_z3(q_kem, int(kem['mont_r']), int(kem['q_inv']), 'ML-KEM')
    _verify_montgomery_z3(int(dsa['q']), int(dsa['mont_r']), int(dsa['q_inv']), 'ML-DSA')

    a = z3.Int('a')
    t = (a * int(kem['barrett_v']) + 2**25) / int(kem['barrett_s'])
    red = a - t * q_kem
    sb = z3.Solver()
    sb.add(a >= -I16_MAX, a <= I16_MAX)
    sb.add(z3.Or(red % q_kem != a % q_kem, red > BARRETT_BOUND, red < -BARRETT_BOUND))
    _assert_unsat(sb, 'ML-KEM Barrett reduction')

    _verify_rounding_and_decompose_z3(kem, dsa)


def encode_len(n: int) -> bytes:
    """Encode a non-negative integer as 8-byte big-endian length prefix."""
    require(0 <= n < U64_MAX, f'Length {n} outside u64 range')
    return n.to_bytes(8, 'big')


def encode_frame(tag: bytes, fields: list[bytes]) -> bytes:
    """Canonical length-prefixed domain-separated transcript encoding."""
    parts = [encode_len(len(tag)), tag, encode_len(len(fields))]
    for field in fields:
        parts.extend((encode_len(len(field)), field))
    return b''.join(parts)


def verify_protocol_invariants(spec: dict[str, Any]) -> None:
    """Check framing injectivity, domain separation, and required theorem list consistency."""
    proto = cast('dict[str, Any]', spec['protocol'])
    kem_tag = str(proto['kem_domain']).encode('ascii')
    sig_tag = str(proto['sig_domain']).encode('ascii')
    audit_tag = str(proto['audit_domain']).encode('ascii')
    require(
        len({kem_tag, sig_tag, audit_tag}) == DOMAIN_TAG_COUNT,
        'Protocol domain tags must be distinct',
    )
    require(
        int(proto['merkle_leaf_prefix']) != int(proto['merkle_node_prefix']),
        'Merkle leaf and node prefixes must be distinct',
    )
    f1 = encode_frame(sig_tag, [b'ab', b'c'])
    f2 = encode_frame(sig_tag, [b'a', b'bc'])
    f3 = encode_frame(audit_tag, [b'ab', b'c'])
    require(f1 not in (f2, f3), 'Transcript framing collided')

    theorems = cast('list[dict[str, str]]', spec['theorems'])
    required = cast('list[str]', spec['required_theorems'])
    require([entry['lean'] for entry in theorems] == required, 'Theorem list drift in spec.json')


def main(spec_path: Path = DEFAULT_SPEC_PATH) -> None:
    """Run all symbolic, finite-field, Z3 SMT, and protocol checks."""
    spec = load_spec(spec_path)
    verify_params_and_roots(spec)
    verify_ntt_isomorphisms(spec)
    verify_modular_and_rounding_z3(spec)
    verify_protocol_invariants(spec)
    print('PQC symbolic, finite-field, and Z3 checks passed.')


if __name__ == '__main__':  # pragma: no cover
    main()
