r"""Entire universal functions S_K(s), C_K(s), D_K(s) without 1/K singularity.

Matches the Lean 4 formal definitions in `TwoBodyProof/Mechanics/UniversalFunctions.lean`:
    S_K(s) = sum_{n=0}^\infty K^n s^{2n+1} / (2n+1)!
    C_K(s) = sum_{n=0}^\infty K^n s^{2n+2} / (2n+2)!
    D_K(s) = sum_{n=0}^\infty K^n s^{2n+3} / (2n+3)!

Near K * s^2 = 0 (|z| <= 0.25), direct Horner/Maclaurin series are used so there is
ZERO catastrophic cancellation and ZERO division by K at or near parabolic energy K = 0.
For larger |z|, exact trigonometric (K < 0) or hyperbolic (K > 0) closed forms are used
(matching Lean's `univS_of_neg`, `univS_of_pos`, `univC_of_neg`, `univC_of_pos`, and
`univS_eq_add_mul_univD`).
"""

from __future__ import annotations

import math
from typing import Tuple

_SMALL_Z_THRESHOLD = 0.25


def _stumpff_series_float(z: float, m: int, tol: float = 1e-17) -> float:
    r"""Evaluate sum_{n=0}^\infty z^n / (2n + m)! for small |z| in IEEE-754 float64."""
    term = 1.0 / math.factorial(m)
    total = term
    n = 0
    while abs(term) > tol * max(1.0, abs(total)):
        n += 1
        term *= z / ((2 * n + m - 1) * (2 * n + m))
        total += term
        if n > 80:
            break
    return total


def univ_scd(K: float, s: float) -> Tuple[float, float, float]:
    """Return ``(S_K(s), C_K(s), D_K(s))`` accurately for all real ``K`` and ``s``.

    Parameters
    ----------
    K : float
        Vis-viva energy constant ``K = ||v0||^2 - 2*mu/||r0||``.
    s : float
        Sundman universal variable (satisfies ``dt/ds = ||r||``).

    Returns
    -------
    tuple of (float, float, float)
        ``(S_K(s), C_K(s), D_K(s))``.
    """
    if s == 0.0:
        return 0.0, 0.0, 0.0
    s2 = s * s
    z = K * s2
    if abs(z) <= _SMALL_Z_THRESHOLD:
        S = s * _stumpff_series_float(z, 1)
        C = s2 * _stumpff_series_float(z, 2)
        D = (s2 * s) * _stumpff_series_float(z, 3)
        return S, C, D
    if K < 0.0:
        negK = -K
        w = math.sqrt(negK)
        theta = w * s
        S = math.sin(theta) / w
        # 1 - cos(theta) = 2 * sin^2(theta/2) avoids cancellation near theta = 2*pi*k
        half_sin = math.sin(0.5 * theta)
        C = (2.0 * half_sin * half_sin) / negK
        D = (s - S) / negK
        return S, C, D
    else:
        k = math.sqrt(K)
        u = k * s
        S = math.sinh(u) / k
        # cosh(u) - 1 = 2 * sinh^2(u/2) avoids cancellation for moderate u
        half_sinh = math.sinh(0.5 * u)
        C = (2.0 * half_sinh * half_sinh) / K
        D = (S - s) / K
        return S, C, D


def univ_scd_mp(K, s, dps: int | None = None):
    """Arbitrary-precision ``(S_K(s), C_K(s), D_K(s))`` using ``mpmath``.

    Requires the optional ``mpmath`` dependency. If ``dps`` is provided,
    computes inside ``mp.workdps(dps)``; otherwise uses current ``mp.dps``.
    """
    import mpmath as mp

    def _eval(Kv, sv):
        Kv = mp.mpf(Kv)
        sv = mp.mpf(sv)
        if sv == 0:
            z0 = mp.mpf(0)
            return z0, z0, z0
        s2 = sv * sv
        z = Kv * s2
        if abs(z) <= mp.mpf("0.25"):
            eps = mp.mpf(10) ** (-(mp.mp.dps + 8))

            def _series(m: int):
                term = mp.mpf(1) / mp.factorial(m)
                acc = term
                n = 0
                while abs(term) > eps * max(mp.mpf(1), abs(acc)):
                    n += 1
                    term *= z / ((2 * n + m - 1) * (2 * n + m))
                    acc += term
                return acc

            return sv * _series(1), s2 * _series(2), (s2 * sv) * _series(3)
        if Kv < 0:
            negK = -Kv
            w = mp.sqrt(negK)
            theta = w * sv
            S = mp.sin(theta) / w
            hs = mp.sin(theta / 2)
            C = (2 * hs * hs) / negK
            D = (sv - S) / negK
            return S, C, D
        k = mp.sqrt(Kv)
        u = k * sv
        S = mp.sinh(u) / k
        hs = mp.sinh(u / 2)
        C = (2 * hs * hs) / Kv
        D = (S - sv) / Kv
        return S, C, D

    if dps is not None:
        with mp.workdps(dps):
            return _eval(K, s)
    return _eval(K, s)
