"""Exact all-order physical time derivatives r^(n)(t) = A_n r(t) + B_n v(t).

Implements Main Theorem C (C01-C04) from `TwoBodyProof/Mechanics/DerivativeClosure.lean`:
    A_0 = 1,   B_0 = 0
    A_{n+1} = D(A_n) - mu * u^3 * B_n
    B_{n+1} = D(B_n) + A_n
where u = 1 / ||r||, P = <r, v>, K = ||v||^2 - 2*mu*u, and
    D(f) = -P * u^3 * (df/du) + (K + mu * u) * (df/dP).

All polynomials A_n, B_n lie strictly in Z[mu, K, u, P] with NO matrices and NO
external dependencies required for exact integer-coefficient polynomial evaluation!
"""

from __future__ import annotations

from functools import lru_cache
from typing import Dict, Tuple
import numpy as np

# Sparse polynomial in Z[mu, K, u, P]: maps exponent tuple (e_mu, e_K, e_u, e_P) -> int coeff
PolyDict = Dict[Tuple[int, int, int, int], int]


def _poly_add(p: PolyDict, q: PolyDict, scale: int = 1) -> PolyDict:
    out = dict(p)
    for exp, c in q.items():
        val = out.get(exp, 0) + scale * c
        if val == 0:
            out.pop(exp, None)
        else:
            out[exp] = val
    return out


def _poly_shift(p: PolyDict, d_mu: int, d_K: int, d_u: int, d_P: int, scale: int = 1) -> PolyDict:
    if scale == 0:
        return {}
    return {
        (e_mu + d_mu, e_K + d_K, e_u + d_u, e_P + d_P): c * scale
        for (e_mu, e_K, e_u, e_P), c in p.items()
    }


def _poly_deriv(p: PolyDict) -> PolyDict:
    """Apply D = -P * u^3 * d/du + (K + mu * u) * d/dP inside Z[mu, K, u, P]."""
    out: PolyDict = {}
    for (e_mu, e_K, e_u, e_P), c in p.items():
        if e_u > 0:
            k1 = (e_mu, e_K, e_u + 2, e_P + 1)
            v1 = out.get(k1, 0) - c * e_u
            if v1 == 0:
                out.pop(k1, None)
            else:
                out[k1] = v1
        if e_P > 0:
            k2 = (e_mu, e_K + 1, e_u, e_P - 1)
            v2 = out.get(k2, 0) + c * e_P
            if v2 == 0:
                out.pop(k2, None)
            else:
                out[k2] = v2
            k3 = (e_mu + 1, e_K, e_u + 1, e_P - 1)
            v3 = out.get(k3, 0) + c * e_P
            if v3 == 0:
                out.pop(k3, None)
            else:
                out[k3] = v3
    return out


@lru_cache(maxsize=64)
def derivative_polynomials(n: int) -> Tuple[PolyDict, PolyDict]:
    """Return exact sparse integer polynomials ``(A_n, B_n)`` in ``Z[mu, K, u, P]``.

    Each polynomial is a ``dict`` mapping ``(e_mu, e_K, e_u, e_P) -> int``.
    """
    if n < 0:
        raise ValueError(f"Derivative order n must be >= 0, got {n}")
    if n == 0:
        return {(0, 0, 0, 0): 1}, {}
    A_prev, B_prev = derivative_polynomials(n - 1)
    A_next = _poly_add(_poly_deriv(A_prev), _poly_shift(B_prev, 1, 0, 3, 0, -1))
    B_next = _poly_add(_poly_deriv(B_prev), A_prev)
    return A_next, B_next


def eval_poly(p: PolyDict, mu, K, u, P):
    """Evaluate a sparse ``Z[mu, K, u, P]`` polynomial (works for float or mpmath.mpf)."""
    if not p:
        return mu * 0
    total = mu * 0
    for (e_mu, e_K, e_u, e_P), c in p.items():
        term = c
        if e_mu:
            term = term * (mu ** e_mu)
        if e_K:
            term = term * (K ** e_K)
        if e_u:
            term = term * (u ** e_u)
        if e_P:
            term = term * (P ** e_P)
        total = total + term
    return total


def eval_ab(n: int, mu, K, u, P):
    """Evaluate scalar closure coefficients ``(A_n, B_n)`` at ``(mu, K, u, P)``."""
    A_p, B_p = derivative_polynomials(n)
    return eval_poly(A_p, mu, K, u, P), eval_poly(B_p, mu, K, u, P)


def nth_derivative(n: int, r: np.ndarray, v: np.ndarray, mu: float) -> np.ndarray:
    """Compute the exact ``n``-th physical time derivative ``r^(n)(t) = A_n r + B_n v``.

    Works in any dimension ``d >= 1`` (1D radial, 2D planar, 3D spatial, ...).
    """
    r_arr = np.asarray(r, dtype=float)
    v_arr = np.asarray(v, dtype=float)
    rho = float(np.linalg.norm(r_arr))
    if rho == 0.0:
        raise ZeroDivisionError("Collision singularity ||r|| = 0: physical derivatives undefined.")
    u = 1.0 / rho
    P = float(np.dot(r_arr, v_arr))
    K = float(np.dot(v_arr, v_arr)) - 2.0 * mu * u
    An, Bn = eval_ab(n, mu, K, u, P)
    return An * r_arr + Bn * v_arr


def nth_derivative_mp(n: int, r, v, mu, dps: int | None = None):
    """Arbitrary-precision exact ``n``-th derivative ``r^(n)(t)`` via ``mpmath``."""
    import mpmath as mp

    def _run():
        mu_m = mp.mpf(mu)
        rv = [mp.mpf(x) for x in r]
        vv = [mp.mpf(x) for x in v]
        rho = mp.sqrt(sum(x * x for x in rv))
        if rho == 0:
            raise ZeroDivisionError("Collision singularity ||r|| = 0.")
        u = mp.mpf(1) / rho
        P = sum(x * y for x, y in zip(rv, vv))
        K = sum(y * y for y in vv) - 2 * mu_m * u
        An, Bn = eval_ab(n, mu_m, K, u, P)
        return [An * x + Bn * y for x, y in zip(rv, vv)]

    if dps is not None:
        with mp.workdps(dps):
            return _run()
    return _run()


def format_polynomial(p: PolyDict) -> str:
    """Human-readable string representation of a ``Z[mu, K, u, P]`` polynomial."""
    if not p:
        return "0"
    names = ("mu", "K", "u", "P")
    parts = []
    for exps in sorted(p.keys(), reverse=True):
        c = p[exps]
        factors = []
        for name, e in zip(names, exps):
            if e == 1:
                factors.append(name)
            elif e > 1:
                factors.append(f"{name}^{e}")
        mon = "*".join(factors)
        if not mon:
            term = str(abs(c))
        elif abs(c) == 1:
            term = mon
        else:
            term = f"{abs(c)}*{mon}"
        if not parts:
            parts.append(f"-{term}" if c < 0 else term)
        else:
            parts.append(f" - {term}" if c < 0 else f" + {term}")
    return "".join(parts)
