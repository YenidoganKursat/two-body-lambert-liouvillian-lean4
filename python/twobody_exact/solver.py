"""Simple, exact universal Sundman-variable solver for the Newtonian two-body problem.

Directly mirrors the Lean 4 formalization in `TwoBodyProof/Mechanics/ExactSolution.lean`
and `TwoBodyProof/Mechanics/Exceptions.lean` (Main Theorem A, A23-A29).

Simple input-output usage::

    from twobody_exact import solve_two_body

    res = solve_two_body(r0=[1.0, 0.0, 0.0], v0=[0.0, 1.2, 0.0], t=2.5, mu=1.0)
    print(res.r, res.v, res.a)
    print(res.derivative(3))  # exact physical jerk r'''(t)

Supports:
- Any spatial dimension d >= 1 (1D radial, 2D planar, 3D orbital, ...).
- Scalar time ``t`` or 1D array of times ``t``.
- All energy & eccentricity regimes with NO 1/K singularity at K = 0:
  circular (e = 0), elliptic (K < 0), near-parabolic (|K| << 1), exact parabolic
  (K = 0, Cardano cubic), hyperbolic (K > 0), and radial collision (h^2 = 0).
- Optional arbitrary-precision mode :meth:`TwoBodyOrbit.at_mp` (``dps=80`` digits via ``mpmath``).

Domain conventions (mirroring ``unique_and_maximal`` in Lean):
- Every query time must lie in the maximal collision-free interval containing ``t0``.
  Both :meth:`TwoBodyOrbit.at` and :meth:`TwoBodyOrbit.at_mp` raise :class:`CollisionError`
  otherwise; neither ever returns the regularized post-collision continuation.
- In float64, an orbit is treated as radial iff its angular momentum is zero to within
  round-off, ``|r0 x v0| <= _RADIAL_RTOL * |r0| |v0|``. Genuinely non-radial orbits, however
  small ``h`` is, are global (Lean ``global_collision_free_of_hSq_pos``, A27).
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
import math
from typing import Optional, Sequence, Tuple, Union
import numpy as np

from .universal import univ_scd, univ_scd_mp
from .derivatives import nth_derivative, nth_derivative_mp


ArrayLike = Union[Sequence[float], np.ndarray]
TimeLike = Union[float, int, Sequence[float], np.ndarray]

_EPS = np.finfo(float).eps
# Relative round-off level of the float64 cross product |r0 x v0| / (|r0| |v0|).
_RADIAL_RTOL = 32.0 * _EPS


class CollisionError(ValueError):
    """Raised when a query time ``t`` lies at or beyond a radial collision ``||r|| = 0``."""


class ConvergenceError(ArithmeticError):
    """Raised when the Sundman clock equation ``F(s) = t - t0`` could not be solved to tolerance."""


def _to_mpf(x):
    """Convert a user-supplied scalar to ``mpmath.mpf`` without an intermediate float64 rounding.

    Strings, ``Fraction``, ``Decimal``, ``int`` and ``mpf`` are converted exactly (to the working
    precision); binary floats are taken at their exact IEEE-754 value.
    """
    import mpmath as mp

    if isinstance(x, (str, Decimal)):
        return mp.mpf(str(x))
    if isinstance(x, Fraction):
        return mp.mpf(x.numerator) / x.denominator
    if isinstance(x, (bool, np.bool_)):
        raise TypeError("Boolean values are not valid orbital data.")
    if isinstance(x, (int, np.integer)):
        return mp.mpf(int(x))
    if isinstance(x, np.floating):
        return mp.mpf(float(x))
    return mp.mpf(x)


def _cbrt(x: float) -> float:
    return math.copysign(abs(x) ** (1.0 / 3.0), x) if x != 0.0 else 0.0


def _solve_cardano_parabolic(R: float, p: float, mu: float, dt: float) -> float:
    """Exact unique real root of ``R*s + (p/2)*s^2 + (mu/6)*s^3 = dt`` (Theorem A23).

    Uses the cancellation-free form of Cardano's formula and then polishes the root with
    at most three safeguarded Halley steps, giving ~1 ulp accuracy over the full float range.
    """
    # Depressed cubic in w = s + p/mu: w^3 + A*w + B = 0
    # Matches `Exceptions.lean`: A = 3*h^2/mu^2 >= 0, h^2 = 2*mu*R - p^2
    h_sq = max(0.0, 2.0 * mu * R - p * p)
    A = 3.0 * h_sq / (mu * mu)
    B = (-6.0 * dt) / mu - (3.0 * R * p) / (mu * mu) + (2.0 * p * p * p) / (mu * mu * mu)
    half_B = 0.5 * B
    third_A = A / 3.0
    disc = half_B * half_B + third_A * third_A * third_A
    sqrt_disc = math.sqrt(max(0.0, disc))
    # Numerically stable Cardano formula avoiding cancellation when A >> |B|^(2/3)
    if half_B >= 0.0:
        u = -_cbrt(half_B + sqrt_disc)
        v = -third_A / u if u != 0.0 else 0.0
    else:
        u = _cbrt(-half_B + sqrt_disc)
        v = -third_A / u if u != 0.0 else 0.0
    s = (u + v) - p / mu
    # Up to three safeguarded Halley steps remove rounding error from u+v - p/mu near dt = 0
    for _ in range(3):
        f = s * (R + s * (0.5 * p + (mu / 6.0) * s)) - dt
        fp = R + s * (p + 0.5 * mu * s)
        fpp = p + mu * s
        if fp <= 0.0:
            break
        denom = fp - 0.5 * f * fpp / fp
        ds = -f / denom if denom != 0.0 else -f / fp
        s_new = s + ds
        if abs(ds) <= 1e-16 * max(1.0, abs(s)):
            s = s_new
            break
        s = s_new
    return s


@dataclass(frozen=True)
class TwoBodyState:
    """Exact two-body state returned by :func:`solve_two_body` or :meth:`TwoBodyOrbit.at`.

    For a scalar time ``t``:
        ``r``, ``v``, ``a`` have shape ``(d,)``; ``rho``, ``s``, ``t``, ``residual`` are floats.
    For an array of ``N`` times:
        ``r``, ``v``, ``a`` have shape ``(N, d)``; ``rho``, ``s``, ``t``, ``residual`` have shape ``(N,)``.
    """

    t: Union[float, np.ndarray]
    r: np.ndarray
    v: np.ndarray
    a: np.ndarray
    rho: Union[float, np.ndarray]
    s: Union[float, np.ndarray]
    mu: float
    K: float
    eccentricity: float
    regime: str
    residual: Union[float, np.ndarray]
    iterations: Union[int, np.ndarray]

    def derivative(self, n: int) -> np.ndarray:
        """Exact ``n``-th physical time derivative ``r^(n)(t) = A_n r(t) + B_n v(t)`` (Theorem C)."""
        if self.r.ndim == 1:
            return nth_derivative(n, self.r, self.v, self.mu)
        return np.array([nth_derivative(n, ri, vi, self.mu) for ri, vi in zip(self.r, self.v)])

    def energy(self) -> Union[float, np.ndarray]:
        """Vis-viva specific energy invariant ``K(t) = ||v||^2 - 2*mu/||r||``."""
        if self.r.ndim == 1:
            return float(np.dot(self.v, self.v) - 2.0 * self.mu / self.rho)
        return np.sum(self.v * self.v, axis=-1) - 2.0 * self.mu / self.rho

    def angular_momentum(self) -> np.ndarray:
        """Specific angular momentum ``h = r x v`` (3D only)."""
        if self.r.shape[-1] != 3:
            raise ValueError("Cross-product angular momentum requires 3D vectors.")
        return np.cross(self.r, self.v)

    def lrl_vector(self) -> np.ndarray:
        """Laplace-Runge-Lenz eccentricity vector ``e_vec = (v x (r x v))/mu - r/||r||`` (3D only)."""
        if self.r.shape[-1] != 3:
            raise ValueError("LRL vector requires 3D vectors.")
        h = np.cross(self.r, self.v)
        if self.r.ndim == 1:
            return np.cross(self.v, h) / self.mu - self.r / self.rho
        return np.cross(self.v, h) / self.mu - self.r / self.rho[:, None]


class TwoBodyOrbit:
    """Exact universal Newtonian two-body trajectory parameterized by Sundman time ``s``.

    Parameters
    ----------
    r0 : array-like of shape (d,)
        Initial relative position vector (must be nonzero).
    v0 : array-like of shape (d,)
        Initial relative velocity vector (same dimension as ``r0``).
    mu : float, default=1.0
        Gravitational parameter ``mu = G * (m1 + m2) > 0``.
    t0 : float, default=0.0
        Initial epoch.

    Notes
    -----
    Float64 evaluation (:meth:`at`) uses the inputs rounded to float64. The exact inputs are
    also kept, so :meth:`at_mp` works with the data as given: pass strings, ``Fraction``,
    ``Decimal`` or ``mpmath.mpf`` values to supply initial conditions with more than 16 digits.
    """

    def __init__(self, r0: ArrayLike, v0: ArrayLike, mu: float = 1.0, t0: float = 0.0) -> None:
        # Exact user inputs (used by the arbitrary-precision path `at_mp`).
        self._r0_exact = tuple(np.asarray(r0, dtype=object).ravel().tolist())
        self._v0_exact = tuple(np.asarray(v0, dtype=object).ravel().tolist())
        self._mu_exact = mu
        self._t0_exact = t0
        self.r0 = np.asarray(r0, dtype=float).copy()
        self.v0 = np.asarray(v0, dtype=float).copy()
        if self.r0.ndim != 1 or self.v0.shape != self.r0.shape:
            raise ValueError("r0 and v0 must be 1D vectors of the same dimension.")
        self.mu = float(mu)
        self.t0 = float(t0)
        if self.mu <= 0.0:
            raise ValueError(f"Gravitational parameter mu must be > 0, got {self.mu}.")
        self.R = float(np.linalg.norm(self.r0))
        if self.R == 0.0:
            raise CollisionError("Initial position r0 must be nonzero (||r0|| > 0).")
        self.p = float(np.dot(self.r0, self.v0))
        self.v0_sq = float(np.dot(self.v0, self.v0))
        self.K = self.v0_sq - 2.0 * self.mu / self.R
        # Gram invariant h^2 = ||r0||^2 ||v0||^2 - <r0, v0>^2 >= 0 (more accurate than R^2 K + 2 mu R - p^2)
        if self.r0.size == 3:
            h_vec = np.cross(self.r0, self.v0)
            self.h_sq = float(np.dot(h_vec, h_vec))
        else:
            # Stable orthogonal component ||v0 - (p/R^2) r0||^2 * R^2
            v_perp = self.v0 - (self.p / (self.R * self.R)) * self.r0
            self.h_sq = float(self.R * self.R * np.dot(v_perp, v_perp))
        # Exact eccentricity squared e^2 = ((R*K + mu)^2 - K*p^2) / mu^2 = 1 + K*h^2/mu^2 >= 0
        rk_mu = self.R * self.K + self.mu
        ecc_sq_alt = (rk_mu * rk_mu - self.K * self.p * self.p) / (self.mu * self.mu)
        self.ecc_sq = max(0.0, ecc_sq_alt)
        self.eccentricity = math.sqrt(self.ecc_sq)
        # Radial iff h = |r0 x v0| vanishes to within float64 round-off of the cross product.
        # (A non-zero h above round-off means a global, collision-free orbit: Lean A27.)
        self._is_radial = self.h_sq <= (_RADIAL_RTOL * _RADIAL_RTOL) * (self.R * self.R) * self.v0_sq
        self._is_circular = self.ecc_sq <= 1e-30
        self._is_parabolic = abs(self.K) == 0.0
        self.regime = self._classify_regime()
        self.s_bounds, self.t_bounds = self._compute_domain_bounds()

    def _classify_regime(self) -> str:
        if self._is_radial:
            if self.K < 0.0:
                return "radial_elliptic"
            elif self.K == 0.0:
                return "radial_parabolic"
            return "radial_hyperbolic"
        if self._is_circular:
            return "circular"
        if self.K < 0.0:
            return "elliptic"
        if self.K == 0.0:
            return "parabolic"
        return "hyperbolic"

    def _compute_domain_bounds(self) -> Tuple[Tuple[float, float], Tuple[float, float]]:
        """Return maximal collision-free ``posDomain = (s_min, s_max)`` and ``physDomain = (t_min, t_max)``."""
        if not self._is_radial:
            return (-math.inf, math.inf), (-math.inf, math.inf)
        if self.K == 0.0:
            sc = -self.p / self.mu
            tc = self.t0 + self.clock(sc)
            if sc > 0.0:
                return (-math.inf, sc), (-math.inf, tc)
            return (sc, math.inf), (tc, math.inf)
        if self.K > 0.0:
            k = math.sqrt(self.K)
            denom = self.R * self.K + self.mu + k * self.p
            Hc = self.mu / denom
            sc = math.log(Hc) / k
            tc = self.t0 + self.clock(sc)
            if sc > 0.0:
                return (-math.inf, sc), (-math.inf, tc)
            return (sc, math.inf), (tc, math.inf)
        # K < 0, radial elliptic: double zeros at cos(w*s) = (R*K + mu)/mu, sin(w*s) = -w*p/mu
        w = math.sqrt(-self.K)
        theta = math.atan2(-w * self.p / self.mu, (self.R * self.K + self.mu) / self.mu)
        if theta > 0.0:
            s_hi = theta / w
            s_lo = (theta - 2.0 * math.pi) / w
        else:
            s_lo = theta / w
            s_hi = (theta + 2.0 * math.pi) / w
        return (s_lo, s_hi), (self.t0 + self.clock(s_lo), self.t0 + self.clock(s_hi))

    @property
    def period(self) -> Optional[float]:
        """Exact orbital period ``T = 2*pi*mu / (-K)^(3/2)`` for bound non-radial orbits, else ``None``."""
        if self.K < 0.0 and not self._is_radial:
            return 2.0 * math.pi * self.mu / ((-self.K) ** 1.5)
        return None

    @property
    def semi_major_axis(self) -> Optional[float]:
        """Semi-major axis ``a = -mu / K`` (defined when ``K != 0``)."""
        if self.K == 0.0:
            return None
        return -self.mu / self.K

    def canonical_ab(self) -> Tuple[complex, complex]:
        """Canonical two-pole kernel constants ``(a, b)`` with ``a * b = -e^2 / 4`` (D01-D03)."""
        if self.K == 0.0:
            raise ValueError("Canonical H = exp(k*s) kernel requires K != 0.")
        k = math.sqrt(self.K) + 0j if self.K > 0.0 else 1j * math.sqrt(-self.K)
        rk_mu = self.R * self.K + self.mu
        a = -(rk_mu + k * self.p) / (2.0 * self.mu)
        b = (rk_mu - k * self.p) / (2.0 * self.mu)
        return a, b

    def clock(self, s: float) -> float:
        """Clock function ``F(s) = R*S_K(s) + p*C_K(s) + mu*D_K(s)`` (Theorem A12)."""
        S, C, D = univ_scd(self.K, s)
        return self.R * S + self.p * C + self.mu * D

    def rho_of_s(self, s: float) -> float:
        """Radial distance ``rho(s) = R + p*S_K(s) + (R*K + mu)*C_K(s)`` (Theorem A11)."""
        S, C, _ = univ_scd(self.K, s)
        return self.R + self.p * S + (self.R * self.K + self.mu) * C

    def _eval_clock_derivs(self, s: float) -> Tuple[float, float, float, float, float, float]:
        """Return ``(F, F', F'', S, C, D)`` at Sundman parameter ``s``."""
        S, C, D = univ_scd(self.K, s)
        rk_mu = self.R * self.K + self.mu
        F = self.R * S + self.p * C + self.mu * D
        rho = self.R + self.p * S + rk_mu * C
        rho_p = self.p * (1.0 + self.K * C) + rk_mu * S
        return F, rho, rho_p, S, C, D

    def _invert_clock_single(self, dt: float, tol: float = 1e-15, max_iter: int = 60) -> Tuple[float, float, float, int]:
        """Solve ``F(s) = dt`` on ``posDomain``.

        Returns ``(s_total, s_eval, residual, iterations)``, where ``s_eval`` is period-folded
        into ``[-pi/sqrt(-K), pi/sqrt(-K)]`` for bound non-radial orbits to prevent
        trigonometric argument loss at large orbit counts.
        """
        t_query = self.t0 + dt
        t_lo, t_hi = self.t_bounds
        if not (t_lo < t_query < t_hi):
            raise CollisionError(
                f"Time t={t_query} lies outside maximal collision-free domain ({t_lo}, {t_hi})."
            )
        if dt == 0.0:
            return 0.0, 0.0, 0.0, 0

        # Exact closed-form circular shortcut (Theorem A25)
        if self._is_circular:
            s_tot = dt / self.R
            T = self.period
            if T is not None:
                n_orb = round(dt / T)
                dt_fold = dt - n_orb * T
                s_eval = dt_fold / self.R
            else:
                s_eval = s_tot
            res = self.clock(s_eval) - (dt - (round(dt / T) * T if T is not None else 0.0))
            return s_tot, s_eval, res, 0

        # Exact closed-form parabolic Cardano shortcut (Theorem A23)
        if self._is_parabolic:
            s = _solve_cardano_parabolic(self.R, self.p, self.mu, dt)
            return s, s, self.clock(s) - dt, 1

        # Exact period folding for bound non-radial orbits (K < 0, h^2 > 0)
        s_shift = 0.0
        dt_work = dt
        if self.K < 0.0 and not self._is_radial:
            w = math.sqrt(-self.K)
            s_per = 2.0 * math.pi / w
            T = self.period
            assert T is not None
            n_orb = round(dt / T)
            if n_orb != 0:
                dt_work = dt - n_orb * T
                s_shift = n_orb * s_per

        if dt_work == 0.0:
            return s_shift, 0.0, 0.0, 0

        # Construct guaranteed monotonic bracket [lo, hi] inside posDomain
        s_dom_lo, s_dom_hi = self.s_bounds
        if self._is_radial:
            if dt_work > 0.0:
                lo = 0.0
                if math.isfinite(s_dom_hi):
                    hi = s_dom_hi
                    step = 0.5 * s_dom_hi
                    while self.clock(hi) < dt_work and step > 0.0:
                        hi = s_dom_hi
                        break
                    # Approach collision boundary strictly from inside
                    eps_b = 1e-12 * max(1.0, abs(s_dom_hi))
                    hi = s_dom_hi - eps_b
                    while self.clock(hi) < dt_work:
                        eps_b *= 0.1
                        hi = s_dom_hi - eps_b
                        if hi == s_dom_hi:
                            raise CollisionError("Time too close to collision singularity in float64.")
                else:
                    hi = max(1e-6, min(abs(dt_work) / self.R, 1.0))
                    while self.clock(hi) < dt_work:
                        hi *= 2.0
            else:
                hi = 0.0
                if math.isfinite(s_dom_lo):
                    eps_b = 1e-12 * max(1.0, abs(s_dom_lo))
                    lo = s_dom_lo + eps_b
                    while self.clock(lo) > dt_work:
                        eps_b *= 0.1
                        lo = s_dom_lo + eps_b
                        if lo == s_dom_lo:
                            raise CollisionError("Time too close to collision singularity in float64.")
                else:
                    lo = -max(1e-6, min(abs(dt_work) / self.R, 1.0))
                    while self.clock(lo) > dt_work:
                        lo *= 2.0
        elif self.K < 0.0:
            w = math.sqrt(-self.K)
            half_per = math.pi / w
            if dt_work > 0.0:
                lo, hi = 0.0, half_per * 1.05
                while self.clock(hi) < dt_work:
                    hi += half_per
            else:
                lo, hi = -half_per * 1.05, 0.0
                while self.clock(lo) > dt_work:
                    lo -= half_per
        else:
            # Hyperbolic K > 0: F(s) grows exponentially like exp(sqrt(K)*|s|)
            k = math.sqrt(self.K)
            if dt_work > 0.0:
                lo = 0.0
                # Smart asymptotic initial bracket
                scale = max(self.R, abs(self.p) / k, self.mu / self.K)
                hi = max(1e-8, math.asinh(k * dt_work / scale) / k + 0.5 / k)
                while self.clock(hi) < dt_work:
                    hi = hi * 1.5 + 1.0 / k
            else:
                hi = 0.0
                scale = max(self.R, abs(self.p) / k, self.mu / self.K)
                lo = -max(1e-8, math.asinh(k * (-dt_work) / scale) / k + 0.5 / k)
                while self.clock(lo) > dt_work:
                    lo = lo * 1.5 - 1.0 / k

        # Smart initial guess inside (lo, hi)
        if abs(self.K) * (abs(dt_work) / self.R) ** 2 < 0.1:
            s = _solve_cardano_parabolic(self.R, self.p, self.mu, dt_work)
            if not (lo < s < hi):
                s = 0.5 * (lo + hi)
        elif self.K < 0.0:
            # Linear-Chobotov initial guess: s ≈ -K * dt / mu
            s = -self.K * dt_work / self.mu
            if not (lo < s < hi):
                s = 0.5 * (lo + hi)
        else:
            s = 0.5 * (lo + hi)

        target_res = tol * max(1.0, abs(dt_work))
        it = 0
        f = 0.0
        for it in range(1, max_iter + 1):
            F, fp, fpp, _, _, _ = self._eval_clock_derivs(s)
            f = F - dt_work
            if f < 0.0:
                lo = s
            elif f > 0.0:
                hi = s
            else:
                break
            if abs(f) <= target_res and (hi - lo) <= 4.0 * tol * max(1.0, abs(s)):
                break
            # Halley cubic step (safeguarded by bracket (lo, hi))
            if fp > 0.0:
                denom = 2.0 * fp * fp - f * fpp
                if denom > 0.0:
                    s_try = s - (2.0 * f * fp) / denom
                else:
                    s_try = s - f / fp
            else:
                s_try = 0.5 * (lo + hi)
            if not (lo < s_try < hi):
                # Fallback to safeguarded Laguerre-Conway (n=5) then bisection
                rad = max(0.0, 16.0 * fp * fp - 20.0 * f * fpp)
                d_lag = fp + math.copysign(math.sqrt(rad), fp)
                s_lag = s - 5.0 * f / d_lag if d_lag != 0.0 else 0.5 * (lo + hi)
                s_try = s_lag if (lo < s_lag < hi) else 0.5 * (lo + hi)
            ds = abs(s_try - s)
            s = s_try
            if ds <= 1e-16 * max(1.0, abs(s)) or (hi - lo) <= 2e-16 * max(1.0, abs(s)):
                break
        # Always report the residual of the returned iterate and certify convergence.
        F, _, _, S, C, D = self._eval_clock_derivs(s)
        f = F - dt_work
        self._certify_root(s, f, dt_work, S, C, D, lo, hi, target_res)
        return s_shift + s, s, f, it

    def _certify_root(self, s, f, dt_work, S, C, D, lo, hi, target_res) -> None:
        """Raise :class:`ConvergenceError` unless ``s`` solves ``F(s) = dt`` to float64 accuracy.

        Accepted if the residual is within ``target_res`` or within a small multiple of the
        rounding level of the clock terms, or if the bracket around the root has collapsed to
        a few ulps (then ``s`` is the best float64 approximation available).
        """
        term_scale = abs(self.R * S) + abs(self.p * C) + abs(self.mu * D) + abs(dt_work)
        if not math.isfinite(f):
            raise ConvergenceError(f"Non-finite clock residual at s={s!r}.")
        if abs(f) <= max(target_res, 64.0 * _EPS * term_scale):
            return
        if (hi - lo) <= 8.0 * _EPS * max(1.0, abs(s)):
            return
        raise ConvergenceError(
            f"Sundman clock inversion did not converge for dt={dt_work!r}: "
            f"residual {f!r} at s={s!r} (bracket width {hi - lo!r})."
        )

    def _state_from_s(self, s_eval: float) -> Tuple[np.ndarray, np.ndarray, np.ndarray, float]:
        """Evaluate exact ``(r, v, a, rho)`` at Sundman parameter ``s_eval`` (Main Theorem A)."""
        S, C, _ = univ_scd(self.K, s_eval)
        f_coeff = 1.0 - self.mu * C / self.R
        g_coeff = self.R * S + self.p * C
        r = f_coeff * self.r0 + g_coeff * self.v0
        # Exact theoretical rho(s) = R + p*S + (R*K + mu)*C == ||r|| (Theorem A14)
        rho = float(np.linalg.norm(r))
        if rho == 0.0:
            raise CollisionError("Encountered exact collision ||r|| = 0.")
        v = self.v0 - (self.mu / rho) * ((S / self.R) * self.r0 + C * self.v0)
        a = (-self.mu / (rho * rho * rho)) * r
        return r, v, a, rho

    def at(self, t: TimeLike, tol: float = 1e-15) -> TwoBodyState:
        """Evaluate the exact trajectory at a scalar time or array of times ``t``."""
        t_arr = np.asarray(t, dtype=float)
        if t_arr.ndim == 0:
            tf = float(t_arr)
            s_tot, s_eval, res, it = self._invert_clock_single(tf - self.t0, tol=tol)
            r, v, a, rho = self._state_from_s(s_eval)
            return TwoBodyState(
                t=tf, r=r, v=v, a=a, rho=rho, s=s_tot,
                mu=self.mu, K=self.K, eccentricity=self.eccentricity,
                regime=self.regime, residual=res, iterations=it,
            )
        if t_arr.ndim != 1:
            raise ValueError("t must be a scalar or 1D array of times.")
        n = t_arr.shape[0]
        d = self.r0.shape[0]
        rs = np.empty((n, d), dtype=float)
        vs = np.empty((n, d), dtype=float)
        accs = np.empty((n, d), dtype=float)
        rhos = np.empty(n, dtype=float)
        ss = np.empty(n, dtype=float)
        ress = np.empty(n, dtype=float)
        iters = np.empty(n, dtype=int)
        for i, tf in enumerate(t_arr):
            s_tot, s_eval, res, it = self._invert_clock_single(float(tf) - self.t0, tol=tol)
            r, v, a, rho = self._state_from_s(s_eval)
            rs[i] = r
            vs[i] = v
            accs[i] = a
            rhos[i] = rho
            ss[i] = s_tot
            ress[i] = res
            iters[i] = it
        return TwoBodyState(
            t=t_arr.copy(), r=rs, v=vs, a=accs, rho=rhos, s=ss,
            mu=self.mu, K=self.K, eccentricity=self.eccentricity,
            regime=self.regime, residual=ress, iterations=iters,
        )

    @staticmethod
    def _mp_collision_bounds(R, p, K, mu, h_sq, dps: int):
        """Maximal collision-free Sundman interval ``posDomain`` computed in ``mpmath``.

        Returns ``(s_lo, s_hi)`` (possibly infinite). Non-radial data (``h^2 > 0`` at the
        working precision) give the whole line, as in Lean ``global_collision_free_of_hSq_pos``.
        """
        import mpmath as mp

        radial = h_sq <= mp.mpf(10) ** (-(dps + 10)) * (R * R * (abs(K) + 2 * mu / R))
        if not radial:
            return -mp.inf, mp.inf
        if K == 0:
            sc = -p / mu
        elif K > 0:
            k = mp.sqrt(K)
            sc = mp.log(mu / (R * K + mu + k * p)) / k
        else:
            w = mp.sqrt(-K)
            theta = mp.atan2(-w * p / mu, (R * K + mu) / mu)
            if theta > 0:
                return (theta - 2 * mp.pi) / w, theta / w
            return theta / w, (theta + 2 * mp.pi) / w
        return (-mp.inf, sc) if sc > 0 else (sc, mp.inf)

    def at_mp(self, t, dps: int = 80, max_iter: int = 200) -> dict:
        """Evaluate ``(r, v, a, rho, s, residual)`` to ``dps`` decimal digits via ``mpmath``.

        The initial data are taken exactly as passed to the constructor (strings, ``Fraction``,
        ``Decimal`` or ``mpf`` keep all their digits). The collision-free domain is decided at
        the working precision; a time at or beyond a collision raises :class:`CollisionError`,
        and failure to solve the clock equation raises :class:`ConvergenceError`.
        """
        import mpmath as mp

        with mp.workdps(dps + 15):
            mu = _to_mpf(self._mu_exact)
            t0 = _to_mpf(self._t0_exact)
            t_mp = _to_mpf(t)
            dt = t_mp - t0
            r0 = [_to_mpf(x) for x in self._r0_exact]
            v0 = [_to_mpf(x) for x in self._v0_exact]
            R = mp.sqrt(sum(x * x for x in r0))
            p = sum(x * y for x, y in zip(r0, v0))
            v0_sq = sum(y * y for y in v0)
            K = v0_sq - 2 * mu / R
            rk_mu = R * K + mu
            h_sq = R * R * v0_sq - p * p

            def _clock(sv):
                S, C, D = univ_scd_mp(K, sv)
                return R * S + p * C + mu * D, R + p * S + rk_mu * C, p * (1 + K * C) + rk_mu * S, S, C

            s_lo, s_hi = self._mp_collision_bounds(R, p, K, mu, h_sq, dps)
            F_lo = _clock(s_lo)[0] if mp.isfinite(s_lo) else -mp.inf
            F_hi = _clock(s_hi)[0] if mp.isfinite(s_hi) else mp.inf
            if not (F_lo < dt < F_hi):
                raise CollisionError(
                    f"Time t={mp.nstr(t_mp, 20)} lies outside the maximal collision-free domain "
                    f"({mp.nstr(t0 + F_lo, 20)}, {mp.nstr(t0 + F_hi, 20)})."
                )

            iters = 0
            if dt == 0:
                s = mp.mpf(0)
            else:
                # Bracket [lo, hi] with F(lo) <= dt <= F(hi); F is strictly increasing on posDomain.
                # Expand geometrically away from s = 0; near a collision boundary, halve the gap.
                sign = 1 if dt > 0 else -1
                edge = s_hi if dt > 0 else s_lo
                inner, outer = mp.mpf(0), None
                c = sign * max(abs(dt) / R, mp.mpf(10) ** -6)
                for _ in range(4000):
                    if mp.isfinite(edge) and sign * (c - edge) >= 0:
                        c = (inner + edge) / 2
                    if sign * (_clock(c)[0] - dt) >= 0:
                        outer = c
                        break
                    inner, c = c, 2 * c
                lo, hi = (inner, outer) if dt > 0 else (outer, inner)
                if lo is None or hi is None:
                    raise ConvergenceError(f"Could not bracket the clock root for t={mp.nstr(t_mp, 20)}.")

                # Initial guess: float64 solution when it is available and inside the bracket.
                s = (lo + hi) / 2
                try:
                    s_init = mp.mpf(self._invert_clock_single(float(dt))[0])
                    if lo <= s_init <= hi:
                        s = s_init
                except (CollisionError, ConvergenceError, OverflowError, ValueError):
                    pass  # float64 cannot resolve this time; keep the mp bracket midpoint

                target = mp.mpf(10) ** (-(dps + 8)) * max(mp.mpf(1), abs(dt))
                width_tol = mp.mpf(10) ** (-(dps + 10)) * max(mp.mpf(1), abs(s))
                converged = False
                for iters in range(1, max_iter + 1):
                    F, fp, fpp, _, _ = _clock(s)
                    f = F - dt
                    if abs(f) <= target:
                        converged = True
                        break
                    if f < 0:
                        lo = s
                    else:
                        hi = s
                    denom = 2 * fp * fp - f * fpp
                    s_new = s - (2 * f * fp) / denom if (fp > 0 and denom > 0) else (lo + hi) / 2
                    # The root lies in the closed bracket [lo, hi] (it may sit on an endpoint up to
                    # rounding, e.g. F(s) = s for circular orbits), so accept steps landing there.
                    if not (lo <= s_new <= hi):
                        s_new = (lo + hi) / 2  # safeguarded Halley: fall back to bisection
                    s = s_new
                    if hi - lo <= width_tol:
                        converged = True
                        break
                if not converged:
                    raise ConvergenceError(
                        f"mp clock inversion did not converge in {max_iter} iterations for t={mp.nstr(t_mp, 20)}."
                    )

            F, rho_s, _, S, C = _clock(s)
            fc = 1 - mu * C / R
            gc = R * S + p * C
            r = [fc * x + gc * y for x, y in zip(r0, v0)]
            rho = mp.sqrt(sum(x * x for x in r))
            v = [y - (mu / rho) * ((S / R) * x + C * y) for x, y in zip(r0, v0)]
            a = [(-mu / (rho ** 3)) * x for x in r]
            res = F - dt

        with mp.workdps(dps):
            return {
                "t": +mp.mpf(t),
                "r": [+x for x in r],
                "v": [+y for y in v],
                "a": [+z for z in a],
                "rho": +rho,
                "rho_formula": +rho_s,
                "s": +s,
                "K": +K,
                "residual": +res,
                "iterations": iters,
                "dps": dps,
            }


def solve_two_body(
    r0: ArrayLike,
    v0: ArrayLike,
    t: TimeLike,
    mu: float = 1.0,
    t0: float = 0.0,
    tol: float = 1e-15,
) -> TwoBodyState:
    """Ultra-simple input-output interface to the exact Newtonian two-body solution.

    Parameters
    ----------
    r0 : array-like of shape (d,)
        Initial relative position ``r(t0)``.
    v0 : array-like of shape (d,)
        Initial relative velocity ``v(t0)``.
    t : float or 1D array-like
        Query time(s) inside the maximal collision-free interval.
    mu : float, default=1.0
        Gravitational parameter ``G * (m1 + m2) > 0``.
    t0 : float, default=0.0
        Initial time.
    tol : float, default=1e-15
        Relative residual tolerance for Sundman clock inversion ``F(s) = t - t0``.

    Returns
    -------
    TwoBodyState
        Exact ``r(t)``, ``v(t)``, ``a(t)``, distance ``rho(t)``, universal variable ``s(t)``,
        clock residual, iteration count, and ``.derivative(n)`` for any order ``n >= 0``.

    Example
    -------
    >>> state = solve_two_body([1, 0, 0], [0, 1.2, 0], t=2.5, mu=1.0)
    >>> state.r.shape, state.v.shape, state.a.shape
    ((3,), (3,), (3,))
    """
    return TwoBodyOrbit(r0, v0, mu=mu, t0=t0).at(t, tol=tol)


def solve_absolute_two_body(
    m1: float,
    m2: float,
    r1_0: ArrayLike,
    v1_0: ArrayLike,
    r2_0: ArrayLike,
    v2_0: ArrayLike,
    t: TimeLike,
    G: float = 1.0,
    t0: float = 0.0,
    tol: float = 1e-15,
) -> dict:
    """Recover exact absolute positions/velocities/accelerations ``(r1, v1, a1, r2, v2, a2)`` (A29).

    Uses ``M = m1 + m2``, ``mu = G * M``, center-of-mass motion ``R_c(t) = R_c0 + (t - t0)*V_c``,
    and relative vector ``r = r2 - r1``.
    """
    if m1 <= 0.0 or m2 <= 0.0:
        raise ValueError("Masses m1 and m2 must both be strictly positive.")
    if G <= 0.0:
        raise ValueError("Gravitational constant G must be strictly positive.")
    r1_0 = np.asarray(r1_0, dtype=float)
    v1_0 = np.asarray(v1_0, dtype=float)
    r2_0 = np.asarray(r2_0, dtype=float)
    v2_0 = np.asarray(v2_0, dtype=float)
    M = m1 + m2
    mu = G * M
    rc0 = (m1 * r1_0 + m2 * r2_0) / M
    vc = (m1 * v1_0 + m2 * v2_0) / M
    rel = solve_two_body(r2_0 - r1_0, v2_0 - v1_0, t=t, mu=mu, t0=t0, tol=tol)
    if rel.r.ndim == 1:
        dt = float(rel.t) - t0
        rc = rc0 + dt * vc
        vc_out = vc.copy()
    else:
        dt = (rel.t - t0)[:, None]
        rc = rc0[None, :] + dt * vc[None, :]
        vc_out = np.broadcast_to(vc, rel.v.shape).copy()
    f1 = m2 / M
    f2 = m1 / M
    return {
        "t": rel.t,
        "r1": rc - f1 * rel.r,
        "v1": vc_out - f1 * rel.v,
        "a1": -f1 * rel.a,
        "r2": rc + f2 * rel.r,
        "v2": vc_out + f2 * rel.v,
        "a2": f2 * rel.a,
        "r_cm": rc,
        "v_cm": vc_out,
        "relative": rel,
    }
