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
