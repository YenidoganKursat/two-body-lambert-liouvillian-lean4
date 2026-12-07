"""Exact absolute two-body binary-star trajectories r1(t), r2(t) (Theorem A29)."""

import numpy as np
from twobody_exact import solve_absolute_two_body

ts = np.linspace(0.0, 6.0, 7)
out = solve_absolute_two_body(
    m1=2.0, m2=1.0,
    r1_0=[-0.5, 0.0, 0.0], v1_0=[0.05, -0.45, 0.0],
    r2_0=[1.0, 0.0, 0.0], v2_0=[0.05, 0.90, 0.0],
    t=ts, G=1.0,
)

for i, t in enumerate(ts):
    p_check = 2.0 * out["a1"][i] + 1.0 * out["a2"][i]
    print(
        f"t={t:4.1f} | r1={np.round(out['r1'][i], 4)} | "
        f"r2={np.round(out['r2'][i], 4)} | ||m1*a1 + m2*a2||={np.linalg.norm(p_check):.2e}"
    )
