"""High-precision numerical ODE integrators for benchmarking against the exact solution.

Includes:
- ``integrate_scipy``: Adaptive ``DOP853`` (8th-order Dormand-Prince), ``RK45``, and implicit ``Radau``.
- ``integrate_yoshida6``: Fixed-step 6th-order symplectic Yoshida (1990) Solution A integrator.
- ``integrate_yoshida8``: Fixed-step 8th-order symplectic Yoshida (1990) Solution D integrator.
- ``integrate_rk4``: Classical 4th-order Runge-Kutta baseline.
- ``integrate_taylor_mp``: Arbitrary-precision Taylor series ODE integrator using our own
  exact Lean-verified ``(A_n, B_n)`` derivative recursion (Theorem C)!

Note (T30 honesty rule): Numerical integrators serve strictly as independent accuracy and
runtime benchmarks, NEVER as formal mathematical proof substitutes for the Lean 4 kernel.
"""

from __future__ import annotations

import math
import time
from typing import Tuple
import numpy as np


def _two_body_rhs(t: float, y: np.ndarray, mu: float) -> np.ndarray:
    d = y.size // 2
    r = y[:d]
    v = y[d:]
    r2 = float(np.dot(r, r))
    inv_r3 = -mu / (r2 * math.sqrt(r2))
    out = np.empty_like(y)
    out[:d] = v
    out[d:] = inv_r3 * r
    return out


def integrate_scipy(
    r0: np.ndarray,
    v0: np.ndarray,
    t_eval: np.ndarray,
    mu: float = 1.0,
    t0: float = 0.0,
    method: str = "DOP853",
    rtol: float = 1e-13,
    atol: float = 1e-15,
) -> dict:
    """Integrate the two-body ODE using ``scipy.integrate.solve_ivp``."""
    from scipy.integrate import solve_ivp

    r0 = np.asarray(r0, dtype=float)
    v0 = np.asarray(v0, dtype=float)
    t_eval = np.asarray(t_eval, dtype=float)
    d = r0.size
    y0 = np.concatenate([r0, v0])
    t_span = (float(t0), float(t_eval[-1]))

    tic = time.perf_counter()
    sol = solve_ivp(
        _two_body_rhs, t_span, y0, method=method, t_eval=t_eval,
        args=(mu,), rtol=rtol, atol=atol,
    )
    elapsed = time.perf_counter() - tic
    if not sol.success:
        raise RuntimeError(f"solve_ivp({method}) failed: {sol.message}")
    Y = sol.y.T
    return {
        "t": sol.t,
        "r": Y[:, :d],
        "v": Y[:, d:],
        "nfev": int(sol.nfev),
        "elapsed_s": elapsed,
        "method": method,
        "rtol": rtol,
        "atol": atol,
    }


def _yoshida_coeffs(w: Tuple[float, ...]) -> Tuple[Tuple[float, ...], Tuple[float, ...]]:
    """Build symmetric drift/kick coefficients (c, d) from Yoshida (1990) weights w_1..w_m."""
    w0 = 1.0 - 2.0 * sum(w)
    seq = list(reversed(w)) + [w0] + list(w)
    s = len(seq)
    c = [0.5 * seq[0]]
    for i in range(1, s):
        c.append(0.5 * (seq[i - 1] + seq[i]))
    c.append(0.5 * seq[-1])
    return tuple(c), tuple(seq)


# Yoshida (1990), Physics Letters A 150, 262-268, Table 1 (6th-order Solution A, 7 stages)
_YOSHIDA6_W = (
    -0.117767998417887e1,
    0.235573213359357e0,
    0.784513610477560e0,
)
_Y6_C, _Y6_D = _yoshida_coeffs(_YOSHIDA6_W)

# Yoshida (1990), Physics Letters A 150, 262-268, Table 2 (8th-order Solution D, 15 stages)
_YOSHIDA8_W = (
    -0.161582374150097e1,
    -0.244699182370524e1,
    -0.716989419708120e-2,
    0.244002732616735e1,
    0.157739928123617e0,
    0.182020630970714e1,
    0.104242620869991e1,
)
_Y8_C, _Y8_D = _yoshida_coeffs(_YOSHIDA8_W)


def _integrate_symplectic(
    r0: np.ndarray,
    v0: np.ndarray,
    t_eval: np.ndarray,
    mu: float,
    t0: float,
    dt_max: float,
    c_coeffs: Tuple[float, ...],
    d_coeffs: Tuple[float, ...],
    name: str,
) -> dict:
    r = np.asarray(r0, dtype=float).copy()
    v = np.asarray(v0, dtype=float).copy()
    t_eval = np.asarray(t_eval, dtype=float)
    n_out = t_eval.size
    dim = r.size
    rs = np.empty((n_out, dim), dtype=float)
    vs = np.empty((n_out, dim), dtype=float)
    n_stages = len(d_coeffs)
    nfev = 0
    t_cur = float(t0)

    tic = time.perf_counter()
    if dim == 3:
        rx, ry, rz = float(r[0]), float(r[1]), float(r[2])
        vx, vy, vz = float(v[0]), float(v[1]), float(v[2])
        sqrt = math.sqrt
        c0 = c_coeffs[0]
        cd_pairs = tuple(zip(d_coeffs, c_coeffs[1:]))
        for idx, t_tgt in enumerate(t_eval):
            span = float(t_tgt) - t_cur
            if span != 0.0:
                n_steps = max(1, int(math.ceil(abs(span) / dt_max)))
                h = span / n_steps
                c0h = c0 * h
                pairs_h = tuple((dj * h * (-mu), cj * h) for dj, cj in cd_pairs)
                for _ in range(n_steps):
                    rx += c0h * vx
                    ry += c0h * vy
                    rz += c0h * vz
                    for dh_mu, ch in pairs_h:
                        r2 = rx * rx + ry * ry + rz * rz
                        fac = dh_mu / (r2 * sqrt(r2))
                        vx += fac * rx
                        vy += fac * ry
                        vz += fac * rz
                        rx += ch * vx
                        ry += ch * vy
                        rz += ch * vz
                nfev += n_steps * n_stages
                t_cur = float(t_tgt)
            rs[idx, 0], rs[idx, 1], rs[idx, 2] = rx, ry, rz
            vs[idx, 0], vs[idx, 1], vs[idx, 2] = vx, vy, vz
    else:
        for idx, t_tgt in enumerate(t_eval):
            span = float(t_tgt) - t_cur
            if span != 0.0:
                n_steps = max(1, int(math.ceil(abs(span) / dt_max)))
                h = span / n_steps
                for _ in range(n_steps):
                    r += (c_coeffs[0] * h) * v
                    for j in range(n_stages):
                        r2 = float(np.dot(r, r))
                        inv_r3 = -mu / (r2 * math.sqrt(r2))
                        v += (d_coeffs[j] * h * inv_r3) * r
                        r += (c_coeffs[j + 1] * h) * v
                    nfev += n_stages
                t_cur = float(t_tgt)
            rs[idx] = r
            vs[idx] = v
    elapsed = time.perf_counter() - tic
    return {
        "t": t_eval.copy(),
        "r": rs,
        "v": vs,
        "nfev": nfev,
        "elapsed_s": elapsed,
        "method": name,
        "dt_max": dt_max,
    }


def integrate_yoshida6(
    r0: np.ndarray,
    v0: np.ndarray,
    t_eval: np.ndarray,
    mu: float = 1.0,
    t0: float = 0.0,
    dt_max: float = 1e-2,
) -> dict:
    """Fixed-step 6th-order symplectic Yoshida (1990, Sol. A) integrator."""
    return _integrate_symplectic(r0, v0, t_eval, mu, t0, dt_max, _Y6_C, _Y6_D, "Yoshida6")


def integrate_yoshida8(
    r0: np.ndarray,
    v0: np.ndarray,
    t_eval: np.ndarray,
    mu: float = 1.0,
    t0: float = 0.0,
    dt_max: float = 1e-2,
) -> dict:
    """Fixed-step 8th-order symplectic Yoshida (1990, Sol. D) integrator."""
    return _integrate_symplectic(r0, v0, t_eval, mu, t0, dt_max, _Y8_C, _Y8_D, "Yoshida8")


def integrate_rk4(
    r0: np.ndarray,
    v0: np.ndarray,
    t_eval: np.ndarray,
    mu: float = 1.0,
    t0: float = 0.0,
    dt_max: float = 1e-2,
) -> dict:
    """Classical 4th-order Runge-Kutta fixed-step integrator."""
    r0 = np.asarray(r0, dtype=float)
    v0 = np.asarray(v0, dtype=float)
    t_eval = np.asarray(t_eval, dtype=float)
    dim = r0.size
    y = np.concatenate([r0, v0])
    rs = np.empty((t_eval.size, dim), dtype=float)
    vs = np.empty((t_eval.size, dim), dtype=float)
    nfev = 0
    t_cur = float(t0)

    tic = time.perf_counter()
    for idx, t_tgt in enumerate(t_eval):
        span = float(t_tgt) - t_cur
        if span != 0.0:
            n_steps = max(1, int(math.ceil(abs(span) / dt_max)))
            h = span / n_steps
            if dim == 3:
                rx, ry, rz = float(y[0]), float(y[1]), float(y[2])
                vx, vy, vz = float(y[3]), float(y[4]), float(y[5])
                sqrt = math.sqrt
                hh = 0.5 * h
                h6 = h / 6.0
                for _ in range(n_steps):
                    r2 = rx * rx + ry * ry + rz * rz
                    f1 = -mu / (r2 * sqrt(r2))
                    k1x, k1y, k1z = vx, vy, vz
                    k1vx, k1vy, k1vz = f1 * rx, f1 * ry, f1 * rz
                    x2, y2, z2 = rx + hh * k1x, ry + hh * k1y, rz + hh * k1z
                    vx2, vy2, vz2 = vx + hh * k1vx, vy + hh * k1vy, vz + hh * k1vz
                    r2 = x2 * x2 + y2 * y2 + z2 * z2
                    f2 = -mu / (r2 * sqrt(r2))
                    k2vx, k2vy, k2vz = f2 * x2, f2 * y2, f2 * z2
                    x3, y3, z3 = rx + hh * vx2, ry + hh * vy2, rz + hh * vz2
                    vx3, vy3, vz3 = vx + hh * k2vx, vy + hh * k2vy, vz + hh * k2vz
                    r2 = x3 * x3 + y3 * y3 + z3 * z3
                    f3 = -mu / (r2 * sqrt(r2))
                    k3vx, k3vy, k3vz = f3 * x3, f3 * y3, f3 * z3
                    x4, y4, z4 = rx + h * vx3, ry + h * vy3, rz + h * vz3
                    vx4, vy4, vz4 = vx + h * k3vx, vy + h * k3vy, vz + h * k3vz
                    r2 = x4 * x4 + y4 * y4 + z4 * z4
                    f4 = -mu / (r2 * sqrt(r2))
                    rx += h6 * (k1x + 2.0 * vx2 + 2.0 * vx3 + vx4)
                    ry += h6 * (k1y + 2.0 * vy2 + 2.0 * vy3 + vy4)
                    rz += h6 * (k1z + 2.0 * vz2 + 2.0 * vz3 + vz4)
                    vx += h6 * (k1vx + 2.0 * k2vx + 2.0 * k3vx + f4 * x4)
                    vy += h6 * (k1vy + 2.0 * k2vy + 2.0 * k3vy + f4 * y4)
                    vz += h6 * (k1vz + 2.0 * k2vz + 2.0 * k3vz + f4 * z4)
                y[0], y[1], y[2], y[3], y[4], y[5] = rx, ry, rz, vx, vy, vz
                nfev += 4 * n_steps
                t_cur = float(t_tgt)
            else:
                for _ in range(n_steps):
                    k1 = _two_body_rhs(t_cur, y, mu)
                    k2 = _two_body_rhs(t_cur + 0.5 * h, y + 0.5 * h * k1, mu)
                    k3 = _two_body_rhs(t_cur + 0.5 * h, y + 0.5 * h * k2, mu)
                    k4 = _two_body_rhs(t_cur + h, y + h * k3, mu)
                    y = y + (h / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
                    t_cur += h
                    nfev += 4
                t_cur = float(t_tgt)
        rs[idx] = y[:dim]
        vs[idx] = y[dim:]
    elapsed = time.perf_counter() - tic
    return {
        "t": t_eval.copy(),
        "r": rs,
        "v": vs,
        "nfev": nfev,
        "elapsed_s": elapsed,
        "method": "RK4",
        "dt_max": dt_max,
    }


def integrate_taylor_mp(
    r0: np.ndarray,
    v0: np.ndarray,
    t_final: float,
    mu: float = 1.0,
    t0: float = 0.0,
    order: int = 12,
    n_steps: int = 200,
    dps: int = 60,
) -> dict:
    """Ultra-high-precision fixed-step Taylor integrator using exact (A_n, B_n) recurrence (Theorem C)."""
    import mpmath as mp
    from .derivatives import derivative_polynomials, eval_poly

    polys = [derivative_polynomials(k) for k in range(order + 1)]
    tic = time.perf_counter()
    with mp.workdps(dps + 10):
        mu_m = mp.mpf(mu)
        r = [mp.mpf(x) for x in r0]
        v = [mp.mpf(y) for y in v0]
        h = (mp.mpf(t_final) - mp.mpf(t0)) / n_steps
        h_pows = [h ** k / mp.factorial(k) for k in range(order + 1)]
        rho0 = mp.sqrt(sum(x * x for x in r))
        K = sum(y * y for y in v) - 2 * mu_m / rho0
        for _ in range(n_steps):
            rho = mp.sqrt(sum(x * x for x in r))
            u = mp.mpf(1) / rho
            P = sum(x * y for x, y in zip(r, v))
            f_sum = mp.mpf(0)
            g_sum = mp.mpf(0)
            fd_sum = mp.mpf(0)
            gd_sum = mp.mpf(0)
            for k in range(order + 1):
                Ap, Bp = polys[k]
                Ak = eval_poly(Ap, mu_m, K, u, P)
                Bk = eval_poly(Bp, mu_m, K, u, P)
                f_sum += Ak * h_pows[k]
                g_sum += Bk * h_pows[k]
                if k >= 1:
                    fd_sum += Ak * h_pows[k - 1]
                    gd_sum += Bk * h_pows[k - 1]
            r_new = [f_sum * x + g_sum * y for x, y in zip(r, v)]
            v_new = [fd_sum * x + gd_sum * y for x, y in zip(r, v)]
            r, v = r_new, v_new
    elapsed = time.perf_counter() - tic
    with mp.workdps(dps):
        return {
            "t": +mp.mpf(t_final),
            "r": [+x for x in r],
            "v": [+y for y in v],
            "order": order,
            "n_steps": n_steps,
            "dps": dps,
            "elapsed_s": elapsed,
        }
