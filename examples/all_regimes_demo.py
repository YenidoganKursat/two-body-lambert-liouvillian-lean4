"""Demonstrate ``solve_two_body`` across every conic and collision regime (Theorems A, A23-A28)."""

import math
from twobody_exact import CollisionError, TwoBodyOrbit

cases = [
    ("Circular (e=0, A25)", [1.0, 0.0, 0.0], [0.0, 1.0, 0.0], 1.0, 3.0),
    ("Moderate Elliptic (e=0.44)", [1.0, 0.0, 0.0], [0.0, 1.2, 0.0], 1.0, 3.0),
    ("High-e Elliptic (e=0.95)", [0.05, 0.0, 0.0], [0.0, math.sqrt(1.95 / 0.05), 0.0], 1.0, 2.0),
    ("Exact Parabolic (K=0, A23)", [1.0, 0.0, 0.0], [0.0, 2.0, 0.0], 2.0, 3.0),
    ("Near-Parabolic (K=-1e-10, A24)", [1.0, 0.0, 0.0], [0.0, math.sqrt(2.0 - 1e-10), 0.0], 1.0, 3.0),
    ("Hyperbolic Flyby (e=1.6)", [1.0, 0.0, 0.0], [0.0, math.sqrt(2.6), 0.0], 1.0, 3.0),
    ("Radial Free-Fall (h=0, K=-2, A28)", [1.0, 0.0, 0.0], [0.0, 0.0, 0.0], 1.0, 1.0),
]

print(f"{'Case':<34} {'Regime':<16} {'e':>8} {'K':>12} {'||r(t)||':>12} {'|res|':>10} {'it':>3}")
print("-" * 102)
for label, r0, v0, mu, t in cases:
    orb = TwoBodyOrbit(r0, v0, mu=mu)
    st = orb.at(t)
    print(f"{label:<34} {st.regime:<16} {st.eccentricity:8.5f} {st.K:12.4e} {st.rho:12.6f} {abs(st.residual):10.2e} {st.iterations:3d}")

# Verify radial collision exception at t = t_c = pi / (2*sqrt(2))
orb_rad = TwoBodyOrbit([1.0, 0.0, 0.0], [0.0, 0.0, 0.0], mu=1.0)
tc = orb_rad.t_bounds[1]
print(f"\nRadial collision domain: ({orb_rad.t_bounds[0]:.6f}, {tc:.6f})")
try:
    orb_rad.at(tc)
except CollisionError as exc:
    print(f"Expected CollisionError at t_c: {exc}")
