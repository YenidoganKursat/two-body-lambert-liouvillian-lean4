"""``twobody_exact`` — Exact universal Newtonian two-body solver & all-order derivatives.

Simple input-output API paired with the unconditional Lean 4 formalization ``TwoBodyProof``.

Quick start::

    from twobody_exact import solve_two_body

    res = solve_two_body(r0=[1, 0, 0], v0=[0, 1.2, 0], t=2.5, mu=1.0)
    print(res.r, res.v, res.a)
    print(res.derivative(3))  # exact jerk r'''(t)
"""

from .solver import (
    CollisionError,
    ConvergenceError,
    TwoBodyOrbit,
    TwoBodyState,
    solve_absolute_two_body,
    solve_two_body,
)
from .universal import univ_scd, univ_scd_mp
from .derivatives import (
    derivative_polynomials,
    eval_ab,
    format_polynomial,
    nth_derivative,
    nth_derivative_mp,
)

__version__ = "1.0.1"
__author__ = "Kürşat Yenidoğan"

__all__ = [
    "CollisionError",
    "ConvergenceError",
    "TwoBodyOrbit",
    "TwoBodyState",
    "solve_two_body",
    "solve_absolute_two_body",
    "univ_scd",
    "univ_scd_mp",
    "derivative_polynomials",
    "eval_ab",
    "format_polynomial",
    "nth_derivative",
    "nth_derivative_mp",
]
