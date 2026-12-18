"""End-to-end bounded harmonic path-integral evaluation and diagram packaging."""

from __future__ import annotations

import base64
from dataclasses import dataclass

import depict
import measure
import operators


@dataclass(frozen=True, slots=True)
class PathIntegralRequest:
    """Validated inputs for a single `/v1/path-integral` evaluation."""

    pool_size: int
    start_index: int
    end_index: int
    slices: int = measure.DEFAULT_SLICES
    horizon: int = measure.DEFAULT_HORIZON
    omega: float = measure.DEFAULT_FREQUENCY
    seed: int | None = None
    include_diagram: bool = False


@dataclass(frozen=True, slots=True)
class PathIntegralResult:
    """Exact trajectory indices, action/observable diagnostics, and optional diagram PNG."""

    trajectory: tuple[int, ...]
    start_coord: float
    end_coord: float
    interior_coords: tuple[float, ...]
    classical_coords: tuple[float, ...]
    step_size: float
    dispersion_kappa: float
    prefactor_ratio: float
    classical_action: float
    sample_action: float
    discrete_observable: float
    continuum_observable: float
    diagram_png_b64: str | None


def evaluate_path_integral(req: PathIntegralRequest) -> PathIntegralResult:
    """Validate inputs, sample the Gaussian bridge, and return path metrics."""
    measure.validate_endpoints(
        pool_size=req.pool_size,
        start_index=req.start_index,
        end_index=req.end_index,
    )
    measure.validate_lattice(
        slices=req.slices,
        horizon=req.horizon,
        omega=req.omega,
    )

    xa = measure.grid_coord(req.pool_size, req.start_index)
    xb = measure.grid_coord(req.pool_size, req.end_index)
    a = req.horizon / (req.slices + 1)

    phi_sample, phi_cl, stddev = operators.sample_harmonic_bridge(
        req.slices,
        req.horizon,
        req.omega,
        (xa, xb),
        seed=req.seed,
    )
    projected = tuple(measure.project_worldline(req.pool_size, float(v)) for v in phi_sample)
    trajectory = (req.start_index, *projected, req.end_index)

    kappa = measure.lattice_dispersion(a, req.omega)
    d_n = measure.discrete_prefactor(req.slices, a, req.omega)
    d_inf = measure.continuum_prefactor(req.horizon, req.omega)
    ratio = d_n / d_inf
    s_cl = measure.harmonic_action(phi_cl, a, req.omega, xa, xb)
    s_sample = measure.harmonic_action(phi_sample, a, req.omega, xa, xb)
    obs_discrete = operators.discrete_canonical_observable(
        req.slices,
        req.horizon,
        req.omega,
        xa,
        xb,
    )
    obs_continuum = operators.continuum_canonical_observable(req.horizon, req.omega, xa, xb)

    diagram_b64: str | None = None
    if req.include_diagram:
        curve = operators.convergence_curve(req.horizon, req.omega, xa, xb)
        png_bytes = depict.render_worldline_diagram(
            depict.WorldlineDiagramData(
                phi_sample=phi_sample,
                phi_cl=phi_cl,
                stddev=stddev,
                xa=xa,
                xb=xb,
                horizon=req.horizon,
                omega=req.omega,
                prefactor_ratio=ratio,
                curve=curve,
            )
        )
        diagram_b64 = base64.b64encode(png_bytes).decode('ascii')

    return PathIntegralResult(
        trajectory=trajectory,
        start_coord=xa,
        end_coord=xb,
        interior_coords=tuple(float(v) for v in phi_sample),
        classical_coords=tuple(float(v) for v in phi_cl),
        step_size=a,
        dispersion_kappa=kappa,
        prefactor_ratio=ratio,
        classical_action=s_cl,
        sample_action=s_sample,
        discrete_observable=obs_discrete,
        continuum_observable=obs_continuum,
        diagram_png_b64=diagram_b64,
    )
