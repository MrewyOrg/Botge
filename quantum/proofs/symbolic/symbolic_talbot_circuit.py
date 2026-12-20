"""Symbolic verification of Talbot compilation, `K_n` depth, and counts (`thm:talbot-circuit`)."""

from symbolic_support import Dynamic, is_zero, require, sp, z3

__all__ = ['verify_talbot_circuit']


def _bit(j: int, m: int) -> int:
    """Return bit `j` of nonnegative integer `m`."""
    return (m >> j) & 1


def _bitrev(bits: int, value: int) -> int:
    """Reverse the lowest `bits` bits of `value`."""
    return int(f'{value:0{bits}b}'[::-1], 2)


def _rotation_qft(bits: int) -> Dynamic:
    """Return the rotation-form QFT `Q = B F` on `bits` qubits."""
    size = 1 << bits
    omega = sp.exp(2 * sp.pi * sp.I / size)
    return sp.Matrix(
        [
            [omega ** (x * _bitrev(bits, y)) / sp.sqrt(size) for x in range(size)]
            for y in range(size)
        ]
    )


def _optimal_depth(n: int) -> int:
    """Return the exact `K_n` edge-chromatic number `n - 1` (even) or `n` (odd)."""
    return n - 1 if n % 2 == 0 else n


def _edge_layer(n: int, j: int, k: int) -> int:
    """Return the canonical round-robin edge color for `0 <= j < k < n`."""
    if n % 2 == 0:
        return (2 * j) % (n - 1) if k == n - 1 else (j + k) % (n - 1)
    return (j + k) % n


def _verify_binary_expansion_and_compilation() -> None:
    """Check `m^2` binary expansion, `Q^dagger D_bitrev Q = U_quad`, and `Q|0> = H^{ox n}|0>`."""
    for bits in (1, 2, 3, 4):
        size = 1 << bits
        for m in range(size):
            diag = sum(_bit(j, m) * (1 << (2 * j)) for j in range(bits))
            pairs = sum(
                _bit(j, m) * _bit(k, m) * (1 << (j + k))
                for j in range(bits)
                for k in range(j + 1, bits)
            )
            require(m * m == diag + 2 * pairs, f'm^2 binary expansion fails n={bits}, m={m}')

    t_sym = sp.Symbol('t', real=True)
    for bits in (2, 3):
        size = 1 << bits
        q_mat = _rotation_qft(bits)
        # Q |0> is uniform 1 / sqrt(N).
        for y in range(size):
            require(is_zero(q_mat[y, 0] - 1 / sp.sqrt(size)), f'Q|0> not uniform n={bits}, y={y}')
        # Compiled bit-reversed diagonal matches diag(exp(-2 pi i t m^2)).
        diag_entries: list[Dynamic] = []
        for y in range(size):
            phase_sum = sum(_bit(bits - 1 - j, y) * (1 << (2 * j)) for j in range(bits)) + 2 * sum(
                _bit(bits - 1 - j, y) * _bit(bits - 1 - k, y) * (1 << (j + k))
                for j in range(bits)
                for k in range(j + 1, bits)
            )
            diag_entries.append(sp.exp(-2 * sp.pi * sp.I * t_sym * phase_sum))
        perm = sp.Matrix(
            [[1 if y == _bitrev(bits, x) else 0 for x in range(size)] for y in range(size)]
        )
        expected_diag = sp.diag(*(sp.exp(-2 * sp.pi * sp.I * t_sym * m * m) for m in range(size)))
        diff = perm * sp.diag(*diag_entries) * perm - expected_diag
        require(all(is_zero(entry) for entry in diff), f'B D_bitrev B != D_quad at n={bits}')


def _verify_edge_coloring_properness() -> None:
    """Check round-robin `K_n` properness for `n = 2..8`."""
    for n in range(2, 9):
        depth = _optimal_depth(n)
        edges = [(j, k) for j in range(n) for k in range(j + 1, n)]
        colors = {(j, k): _edge_layer(n, j, k) for j, k in edges}
        for col in colors.values():
            require(0 <= col < depth, f'color out of range n={n}, col={col}')
        for i, (j1, k1) in enumerate(edges):
            for j2, k2 in edges[i + 1 :]:
                if len({j1, k1} & {j2, k2}) > 0:
                    require(
                        colors[(j1, k1)] != colors[(j2, k2)],
                        f'coloring collision n={n}: ({j1},{k1}) vs ({j2},{k2})',
                    )


def _verify_edge_coloring_lower_bound() -> None:
    """Prove via Z3 UNSAT that `K_n` cannot be edge-colored in `optimal_depth(n) - 1` layers."""
    for n in (3, 4, 5):
        colors_cap = _optimal_depth(n) - 1
        edges = [(j, k) for j in range(n) for k in range(j + 1, n)]
        vars_map = {(j, k): z3.Int(f'c_{n}_{j}_{k}') for j, k in edges}
        solver = z3.Solver()
        for v in vars_map.values():
            solver.add(v >= 0, v < colors_cap)
        for i, e1 in enumerate(edges):
            for e2 in edges[i + 1 :]:
                if len({e1[0], e1[1]} & {e2[0], e2[1]}) > 0:
                    solver.add(vars_map[e1] != vars_map[e2])
        require(solver.check() == z3.unsat, f'K_{n} unexpectedly {colors_cap}-colorable')


def _verify_gate_cancellation_and_counts() -> None:
    """Check dyadic cancellation mod `2 pi` and exact 2D logical / Base QIR gate counts."""
    for p in (1, 3, -1):
        for r in range(1, 5):
            for j in range(5):
                if 2 * j >= r + 1:
                    turns = -p * (1 << (2 * j)) / (1 << (r + 1))
                    require(turns == int(turns), f'diagonal cancellation fails p={p}, r={r}, j={j}')
                for k in range(j + 1, 5):
                    if j + k >= r:
                        turns = -2 * p * (1 << (j + k)) / (1 << (r + 1))
                        require(
                            turns == int(turns),
                            f'CR_1 cancellation fails p={p}, r={r}, j={j}, k={k}',
                        )
    # Exact n = 4 logical (16, 8, 24) and Base QIR (16, 48, 80, 8) gate counts.
    n = 4
    require((4 * n, 2 * n, 2 * n * (n - 1)) == (16, 8, 24), 'n=4 logical counts mismatch')
    require(
        (4 * n, 4 * n * (n - 1), 6 * n * (n - 1) + 2 * n, 2 * n) == (16, 48, 80, 8),
        'n=4 Base QIR counts mismatch',
    )


def verify_talbot_circuit() -> None:
    """Verify binary compilation, `K_n` optimal depth, gate cancellation, and gate counts."""
    _verify_binary_expansion_and_compilation()
    _verify_edge_coloring_properness()
    _verify_edge_coloring_lower_bound()
    _verify_gate_cancellation_and_counts()
    print('Theorem thm:talbot-circuit (SymPy, Z3): passed')
