"""Gate count and depth of the spectral Bell preparation (`prop:compile`)."""

from symbolic_support import MAX_BASE_BITS, MAX_OVERLAY_BITS, MAX_QUBITS, require


def verify_compile() -> None:
    """Check `n_max + n_min^2 + 3 n_min` gates and depth `4 n_min + 1` over the planner widths."""
    widths = [
        (base_bits, overlay_bits)
        for base_bits in range(1, MAX_BASE_BITS + 1)
        for overlay_bits in range(1, MAX_OVERLAY_BITS + 1)
        if base_bits + overlay_bits <= MAX_QUBITS
    ]
    gate_counts = [
        max(base, overlay) + min(base, overlay) ** 2 + 3 * min(base, overlay)
        for base, overlay in widths
    ]
    depths = [4 * min(base, overlay) + 1 for base, overlay in widths]
    require(max(gate_counts) == 79, 'the maximum of n_max + n_min^2 + 3 n_min is not 79')  # noqa: PLR2004
    require(max(depths) == 29, 'the maximum of 4 n_min + 1 is not 29')  # noqa: PLR2004
    print('Proposition prop:compile (exhaustive): passed')
