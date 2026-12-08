# `twobody-exact`

Minimal, high-accuracy Python package implementing the exact universal Sundman-variable solution and all-order physical time-derivative closure (`r^(n)(t) = A_n r(t) + B_n v(t)`) of the Newtonian two-body problem, paired with the unconditional Lean 4 formal proof (`TwoBodyProof`).

## Quick Start

```python
from twobody_exact import solve_two_body

res = solve_two_body(r0=[1.0, 0.0, 0.0], v0=[0.0, 1.2, 0.0], t=2.5, mu=1.0)
print("r(t) =", res.r)
print("v(t) =", res.v)
print("a(t) =", res.a)
print("jerk r'''(t) =", res.derivative(3))
```

Install locally:

```bash
pip install -e ./python
# Optional arbitrary-precision (mpmath) and benchmark dependencies:
pip install -e "./python[bench]"
```

## Guarantees and conventions (v1.0.1)

- **Maximal domain only.** Every query time must lie in the maximal collision-free interval containing `t0` (Lean: `unique_and_maximal`). Both `TwoBodyOrbit.at` and `TwoBodyOrbit.at_mp` raise `CollisionError` at or beyond a radial collision; neither returns a regularized post-collision continuation.
- **Radial means `h = 0`.** In float64, an orbit is classified as radial only when `|r0 × v0|` vanishes to within the round-off of the cross product (`≤ 32 ε |r0| |v0|`). Any larger angular momentum, however small, gives a global orbit (Lean A27). `at_mp` repeats the classification at its own working precision.
- **Exact high-precision inputs.** `at_mp(t, dps)` uses the initial data exactly as passed to `TwoBodyOrbit`: strings, `Fraction`, `Decimal` and `mpmath.mpf` keep all their digits (floats are taken at their exact binary value), so `dps=80` means 80 digits for *your* data, not for its float64 rounding.
- **Certified convergence.** Both clock inversions return the residual of the returned iterate and raise `ConvergenceError` instead of silently returning an unconverged value.
