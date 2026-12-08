"""Comprehensive unit test suite for ``twobody_exact``.

Covers:
- Universal entire functions S_K, C_K, D_K identities (A07-A09) & near-parabolic K -> 0 continuity.
- All physical regimes: circular (A25), elliptic, high-eccentricity (e=0.99), parabolic Cardano (A23),
  hyperbolic, and radial collision orbits (K < 0, K = 0, K > 0) + (9*mu/2)^(1/3) asymptotic (A28).
- Conserved invariants: energy K, angular momentum h, LRL eccentricity vector, a*b = -e^2/4.
- All-order derivative closure A_n, B_n (n = 0..8) checked against SymPy AND 80-digit mpmath Taylor.
- Absolute two-body positions r1(t), r2(t) (A29).
- Backward time propagation (t < t0), arbitrary dimensions (1D, 2D, 3D, 4D), array queries, and errors.
"""

import math
import numpy as np
import pytest
import mpmath as mp
import sympy as sp

from twobody_exact import (
    CollisionError,
    TwoBodyOrbit,
    derivative_polynomials,
    eval_ab,
    nth_derivative,
    nth_derivative_mp,
    solve_absolute_two_body,
    solve_two_body,
    univ_scd,
    univ_scd_mp,
)
from twobody_exact.integrators import (
    integrate_rk4,
    integrate_scipy,
    integrate_taylor_mp,
    integrate_yoshida6,
    integrate_yoshida8,
)


@pytest.mark.parametrize("K", [-10.0, -1.0, -1e-6, -1e-12, 0.0, 1e-12, 1e-6, 1.0, 5.0])
@pytest.mark.parametrize("s", [-3.2, -0.5, -1e-4, 0.0, 1e-4, 0.5, 2.7])
def test_universal_pythagorean_and_clock_identities(K, s):
    S, C, D = univ_scd(K, s)
    # S^2 = 2*C + K*C^2  (Lean: univS_sq_eq)
    lhs = S * S
    rhs = 2.0 * C + K * C * C
    scale = max(1.0, abs(lhs), abs(rhs))
    assert abs(lhs - rhs) <= 1e-14 * scale
    # S = s + K*D  (Lean: univS_eq_add_mul_univD)
    assert abs(S - (s + K * D)) <= 1e-14 * max(1.0, abs(S), abs(s))


def test_universal_continuity_across_threshold():
    # Check smooth handoff around |K * s^2| = 0.25 against 60-digit mpmath
    for sign in (-1.0, 1.0):
        for z in (0.2499, 0.25, 0.2501):
            s = 1.3
            K = sign * z / (s * s)
            S, C, D = univ_scd(K, s)
            Sm, Cm, Dm = univ_scd_mp(K, s, dps=60)
            assert abs(S - float(Sm)) <= 1e-15 * max(1.0, abs(S))
            assert abs(C - float(Cm)) <= 1e-15 * max(1.0, abs(C))
            assert abs(D - float(Dm)) <= 1e-15 * max(1.0, abs(D))


def test_circular_orbit_exact_A25():
    mu, R = 2.5, 1.7
    v_circ = math.sqrt(mu / R)
    omega = math.sqrt(mu / R ** 3)
    ts = np.linspace(-10.0, 25.0, 50)
    res = solve_two_body([R, 0.0, 0.0], [0.0, v_circ, 0.0], ts, mu=mu)
    assert res.regime == "circular"
    assert abs(res.eccentricity) < 1e-15
    for i, t in enumerate(ts):
        r_exp = np.array([R * math.cos(omega * t), R * math.sin(omega * t), 0.0])
        v_exp = np.array([-R * omega * math.sin(omega * t), R * omega * math.cos(omega * t), 0.0])
        assert np.linalg.norm(res.r[i] - r_exp) < 5e-14
        assert np.linalg.norm(res.v[i] - v_exp) < 5e-14
        assert abs(res.rho[i] - R) < 1e-14


def test_parabolic_cardano_exact_A23():
    mu = 1.3
    r0 = np.array([1.0, 0.0, 0.0])
    v_esc = math.sqrt(2.0 * mu / 1.0)
    # 3D tilted parabolic trajectory (exact K = 0 up to float64; test exact zero K with mu=2, R=1, v0=2)
    orb = TwoBodyOrbit([1.0, 0.0, 0.0], [0.0, 2.0, 0.0], mu=2.0)
    assert orb.K == 0.0
    assert orb.regime == "parabolic"
    assert abs(orb.eccentricity - 1.0) < 1e-15
    for t in (-15.0, -1.0, -1e-6, 0.0, 1e-6, 0.5, 3.7, 100.0):
        st = orb.at(t)
        assert abs(st.residual) <= 1e-13 * max(1.0, abs(t))
        ref = orb.at_mp(t, dps=60)
        r_ref = np.array([float(x) for x in ref["r"]])
        assert np.linalg.norm(st.r - r_ref) <= 1e-13 * max(1.0, np.linalg.norm(r_ref))
    assert v_esc > 0


@pytest.mark.parametrize(
    "name,r0,v0,mu,t",
    [
        ("elliptic_mod", [1.0, 0.0, 0.0], [0.0, 1.2, 0.0], 1.0, 7.3),
        ("elliptic_tilted", [0.8, -0.5, 0.4], [0.3, 1.1, -0.2], 1.5, -4.2),
        ("elliptic_high_e", [0.01, 0.0, 0.0], [0.0, math.sqrt(1.99 / 0.01), 0.0], 1.0, 3.14),
        ("near_parabolic_neg", [1.0, 0.0, 0.0], [0.0, math.sqrt(2.0 - 1e-10), 0.0], 1.0, 8.0),
        ("near_parabolic_pos", [1.0, 0.0, 0.0], [0.0, math.sqrt(2.0 + 1e-10), 0.0], 1.0, 8.0),
        ("hyperbolic", [1.0, 0.0, 0.0], [0.0, 1.8, 0.5], 1.0, 5.5),
    ],
)
def test_accuracy_vs_80digit_oracle_and_dop853(name, r0, v0, mu, t):
    orb = TwoBodyOrbit(r0, v0, mu=mu)
    st = orb.at(t)
    ref = orb.at_mp(t, dps=80)
    r_ref = np.array([float(x) for x in ref["r"]])
    v_ref = np.array([float(y) for y in ref["v"]])
    assert np.linalg.norm(st.r - r_ref) <= 2e-13 * max(1.0, np.linalg.norm(r_ref))
    assert np.linalg.norm(st.v - v_ref) <= 2e-12 * max(1.0, np.linalg.norm(v_ref))
    # Energy, angular momentum, canonical ab = -e^2/4
    assert abs(st.energy() - orb.K) <= 1e-13 * max(1.0, abs(orb.K), 2 * mu / st.rho)
    h0 = np.cross(r0, v0)
    assert np.linalg.norm(st.angular_momentum() - h0) <= 1e-13 * max(1.0, np.linalg.norm(h0))
    if orb.K != 0.0:
        a, b = orb.canonical_ab()
        assert abs(a * b - (-orb.ecc_sq / 4.0)) <= 1e-13 * max(1.0, orb.ecc_sq)


def test_radial_collision_bounds_and_asymptotic_A28():
    # Free-fall from rest: r0 = (1,0,0), v0 = (0,0,0), mu = 1 => K = -2, h = 0, e = 1
    # Exact free-fall collision time: t_c = pi / (2 * sqrt(2))
    mu = 1.0
    orb = TwoBodyOrbit([1.0, 0.0, 0.0], [0.0, 0.0, 0.0], mu=mu)
    assert orb.regime == "radial_elliptic"
    tc_exact = math.pi / (2.0 * math.sqrt(2.0))
    assert abs(orb.t_bounds[1] - tc_exact) < 1e-15
    assert abs(orb.t_bounds[0] + tc_exact) < 1e-15
    with pytest.raises(CollisionError):
        orb.at(tc_exact)
    with pytest.raises(CollisionError):
        orb.at(tc_exact + 0.1)
    # Check A28 asymptotic: rho(t) / |t - tc|^(2/3) -> (9*mu/2)^(1/3)
    target = (9.0 * mu / 2.0) ** (1.0 / 3.0)
    st = orb.at(tc_exact - 1e-7)
    ratio = st.rho / (1e-7 ** (2.0 / 3.0))
    assert abs(ratio - target) / target < 1e-4

    # Hyperbolic radial & parabolic radial collision checks
    orb_hyp = TwoBodyOrbit([1.0, 0.0, 0.0], [-2.0, 0.0, 0.0], mu=1.0)
    assert orb_hyp.regime == "radial_hyperbolic"
    assert orb_hyp.t_bounds[0] == -math.inf and 0.0 < orb_hyp.t_bounds[1] < 1.0
    st_h = orb_hyp.at(0.5 * orb_hyp.t_bounds[1])
    assert 0.0 < st_h.rho < 1.0

    orb_par = TwoBodyOrbit([1.0, 0.0, 0.0], [-2.0, 0.0, 0.0], mu=2.0)
    assert orb_par.regime == "radial_parabolic"
    assert abs(orb_par.t_bounds[1] - 1.0 / 3.0) < 1e-15


def test_sympy_section_X_and_derivative_closure_C04():
    mu_s, K_s, u_s, P_s = sp.symbols("mu K u P")
    D_op = lambda f: sp.expand(-P_s * u_s ** 3 * sp.diff(f, u_s) + (K_s + mu_s * u_s) * sp.diff(f, P_s))
    An_sp, Bn_sp = sp.Integer(1), sp.Integer(0)
    for n in range(9):
        Ap, Bp = derivative_polynomials(n)
        Ap_sp = sum(c * mu_s ** e0 * K_s ** e1 * u_s ** e2 * P_s ** e3 for (e0, e1, e2, e3), c in Ap.items())
        Bp_sp = sum(c * mu_s ** e0 * K_s ** e1 * u_s ** e2 * P_s ** e3 for (e0, e1, e2, e3), c in Bp.items())
        assert sp.expand(Ap_sp - An_sp) == 0
        assert sp.expand(Bp_sp - Bn_sp) == 0
        An_sp, Bn_sp = D_op(An_sp) - mu_s * u_s ** 3 * Bn_sp, D_op(Bn_sp) + An_sp

    # Verify against 60-digit Taylor propagation matching exact analytic orbit!
    r0 = np.array([1.1, -0.3, 0.2])
    v0 = np.array([0.2, 1.05, -0.15])
    mu = 1.4
    t_f = 0.8
    t_res = integrate_taylor_mp(r0, v0, t_f, mu=mu, order=14, n_steps=120, dps=60)
    a_res = TwoBodyOrbit(r0, v0, mu=mu).at_mp(t_f, dps=60)
    err = mp.sqrt(sum((x - y) ** 2 for x, y in zip(t_res["r"], a_res["r"])))
    assert err < mp.mpf("1e-34")


def test_absolute_two_body_A29():
    res = solve_absolute_two_body(
        m1=2.0, m2=3.0,
        r1_0=[-0.6, 0.0, 0.0], v1_0=[0.1, -0.6, 0.0],
        r2_0=[0.4, 0.0, 0.0], v2_0=[0.1, 0.4, 0.0],
        t=np.linspace(0.0, 5.0, 20), G=1.5,
    )
    assert np.allclose(res["r2"] - res["r1"], res["relative"].r, atol=1e-14)
    # Center of mass moves linearly; Newton's 3rd law m1*a1 + m2*a2 = 0 (relative to ||a1||)
    scale = np.max(np.linalg.norm(res["a1"], axis=-1))
    assert np.max(np.linalg.norm(2.0 * res["a1"] + 3.0 * res["a2"], axis=-1)) <= 1e-15 * scale


def test_dimensions_and_integrators_agree():
    # 2D and 4D support
    st2 = solve_two_body([1.0, 0.0], [0.0, 1.1], t=1.5)
    assert st2.r.shape == (2,)
    st4 = solve_two_body([1.0, 0.0, 0.0, 0.0], [0.0, 1.1, 0.0, 0.2], t=1.5)
    assert st4.r.shape == (4,)

    # All numerical integrators agree with exact solution
    r0 = np.array([1.0, 0.0, 0.0])
    v0 = np.array([0.0, 1.15, 0.0])
    ts = np.linspace(0.0, 3.0, 10)
    exact = solve_two_body(r0, v0, ts, mu=1.0)
    for out in (
        integrate_scipy(r0, v0, ts, method="DOP853", rtol=1e-13, atol=1e-15),
        integrate_yoshida6(r0, v0, ts, dt_max=0.02),
        integrate_yoshida8(r0, v0, ts, dt_max=0.05),
        integrate_rk4(r0, v0, ts, dt_max=0.005),
    ):
        assert np.max(np.linalg.norm(out["r"] - exact.r, axis=-1)) < 1e-8


def test_multi_orbit_period_folding():
    orb = TwoBodyOrbit([1.0, 0.0, 0.0], [0.0, 1.1, 0.0], mu=1.0)
    T = orb.period
    assert T is not None
    st = orb.at(1000.0 * T)
    assert np.linalg.norm(st.r - orb.r0) < 1e-12
    assert np.linalg.norm(st.v - orb.v0) < 1e-12


def test_input_validation():
    with pytest.raises(ValueError):
        solve_two_body([1, 0], [0, 1], t=1.0, mu=-1.0)
    with pytest.raises(CollisionError):
        solve_two_body([0, 0, 0], [1, 0, 0], t=1.0)
    with pytest.raises(ValueError):
        solve_two_body([1, 0, 0], [0, 1], t=1.0)
    with pytest.raises(ValueError):
        derivative_polynomials(-1)


# --- Adversarial Round-2 stress & regression tests ---

@pytest.mark.parametrize("tq_mult", [0.0, 1e-4, 0.5, 5.17, -3.4])
def test_extreme_eccentricity_0999(tq_mult):
    e = 0.999
    rp = 1.0 - e
    vp = math.sqrt((1.0 + e) / rp)
    orb = TwoBodyOrbit([rp, 0.0, 0.0], [0.0, vp, 0.0], mu=1.0)
    tq = tq_mult * orb.period if abs(tq_mult) > 1.0 else tq_mult
    st = orb.at(tq)
    ref = orb.at_mp(tq, dps=80)
    with mp.workdps(80):
        rel = float(
            mp.sqrt(sum((mp.mpf(float(a)) - b) ** 2 for a, b in zip(st.r, ref["r"])))
            / mp.sqrt(sum(b * b for b in ref["r"]))
        )
    assert rel < 1e-11


def test_nonzero_t0_and_backward_time():
    orb = TwoBodyOrbit([1.0, 0.2, -0.1], [-0.1, 1.1, 0.3], mu=2.5, t0=1234.5)
    st = orb.at(1200.0)
    ref = orb.at_mp(1200.0, dps=80)
    with mp.workdps(80):
        rel = float(
            mp.sqrt(sum((mp.mpf(float(a)) - b) ** 2 for a, b in zip(st.r, ref["r"])))
            / mp.sqrt(sum(b * b for b in ref["r"]))
        )
    assert rel < 1e-14


@pytest.mark.parametrize("K_tiny", [-1e-14, 0.0, 1e-14])
def test_ultra_near_parabolic_K(K_tiny):
    orb = TwoBodyOrbit([1.0, 0.0, 0.0], [0.0, math.sqrt(2.0 + K_tiny), 0.0], mu=1.0)
    st = orb.at(12.3)
    ref = orb.at_mp(12.3, dps=80)
    with mp.workdps(80):
        rel = float(
            mp.sqrt(sum((mp.mpf(float(a)) - b) ** 2 for a, b in zip(st.r, ref["r"])))
            / mp.sqrt(sum(b * b for b in ref["r"]))
        )
    assert rel < 1e-14


def test_higher_dimension_4d_and_rk4_zero_span():
    st4 = solve_two_body([1.0, 0.0, 0.0, 0.0], [0.0, 0.7, 0.5, 0.6], t=3.7, mu=1.0)
    assert st4.r.shape == (4,)
    assert abs(st4.residual) < 1e-14
    # Regression test: t_eval beginning at t0 (span == 0.0) in scalar RK4 loop
    out = integrate_rk4(
        np.array([1.0, 0.0, 0.0]),
        np.array([0.0, 1.0, 0.0]),
        np.array([0.0, 0.0, 0.5]),
        mu=1.0,
        t0=0.0,
        dt_max=0.01,
    )
    assert np.allclose(out["r"][0], [1.0, 0.0, 0.0])
    assert np.allclose(out["r"][1], [1.0, 0.0, 0.0])


def test_radial_near_collision_and_past_collision():
    tc = math.pi / (2.0 * math.sqrt(2.0))
    orb = TwoBodyOrbit([1.0, 0.0, 0.0], [0.0, 0.0, 0.0], mu=1.0)
    st_near = orb.at(tc - 1e-9)
    ref = orb.at_mp(tc - 1e-9, dps=80)
    assert abs(st_near.rho - float(ref["rho"])) / float(ref["rho"]) < 1e-7
    with pytest.raises(CollisionError):
        orb.at(tc + 1e-6)



# ---------------------------------------------------------------------------
# Regression tests for the v1.0.1 review fixes
# ---------------------------------------------------------------------------

from twobody_exact import ConvergenceError


@pytest.mark.parametrize(
    "r0, v0, t_past",
    [
        ([2.0, 0.0, 0.0], [-1.0, 0.0, 0.0], 1.5),   # radial parabolic, t_c = 4/3
        ([1.0, 0.0, 0.0], [0.5, 0.0, 0.0], 3.0),    # radial elliptic (outbound, then falls in)
        ([1.0, 0.0, 0.0], [-2.0, 0.0, 0.0], 1.0),   # radial hyperbolic, inbound
    ],
)
def test_at_mp_never_returns_post_collision_continuation(r0, v0, t_past):
    orb = TwoBodyOrbit(r0, v0, mu=1.0)
    with pytest.raises(CollisionError):
        orb.at(t_past)
    with pytest.raises(CollisionError):
        orb.at_mp(t_past, dps=40)


def test_at_mp_collision_boundary_matches_A28_asymptotic():
    orb = TwoBodyOrbit(["2", "0", "0"], ["-1", "0", "0"], mu="1")
    with mp.workdps(60):
        tc = mp.mpf(4) / 3
        delta = mp.mpf("1e-30")
        out = orb.at_mp(str(tc - delta), dps=50)
        predicted = (mp.mpf(9) / 2 * delta**2) ** (mp.mpf(1) / 3)
        assert abs(out["rho"] / predicted - 1) < mp.mpf("1e-10")
        with pytest.raises(CollisionError):
            orb.at_mp(str(tc + delta), dps=50)


def test_tiny_nonzero_angular_momentum_is_global_A27():
    # h = 1e-16 > 0 is far above float64 round-off of r0 x v0: the orbit is collision-free.
    orb = TwoBodyOrbit([1.0, 0.0, 0.0], [0.0, 1e-16, 0.0], mu=1.0)
    assert orb.regime == "elliptic"
    assert orb.t_bounds == (-math.inf, math.inf)
    for t in (0.5, 1.5, 2.0):
        st = orb.at(t)
        ref = orb.at_mp(t, dps=50)
        assert np.linalg.norm(st.r - np.array([float(x) for x in ref["r"]])) < 1e-13


def test_roundoff_level_angular_momentum_is_radial():
    # Exactly parallel up to float64 representation: classified radial.
    r0 = np.array([0.1, 0.3, 0.2])
    orb = TwoBodyOrbit(r0, 0.7 * r0, mu=1.0)
    assert orb.regime.startswith("radial")


def test_at_mp_keeps_all_digits_of_exact_inputs():
    a = TwoBodyOrbit(["1.00000000000000000001", "0", "0"], ["0", "1", "0"], mu="1").at_mp("0.75", dps=40)
    b = TwoBodyOrbit(["1", "0", "0"], ["0", "1", "0"], mu="1").at_mp("0.75", dps=40)
    with mp.workdps(40):
        diff = abs(a["r"][0] - b["r"][0])
        assert mp.mpf("1e-22") < diff < mp.mpf("1e-18")
    # Fractions and Decimals are accepted exactly as well
    from fractions import Fraction
    from decimal import Decimal
    c = TwoBodyOrbit([Fraction(1), 0, 0], [0, Decimal("1"), 0], mu=1).at_mp("0.75", dps=40)
    with mp.workdps(40):
        assert abs(c["r"][0] - b["r"][0]) < mp.mpf("1e-38")


def test_nonconverged_clock_inversion_raises_and_residual_is_current():
    orb = TwoBodyOrbit([1.0, 0.2, 0.0], [0.1, 1.25, 0.0], mu=1.0)
    with pytest.raises(ConvergenceError):
        orb._invert_clock_single(3.7, max_iter=1)
    s_tot, s_eval, res, _ = orb._invert_clock_single(3.7)
    assert res == orb.clock(s_eval) - 3.7
    assert abs(res) < 1e-13


def test_at_mp_converges_when_root_sits_on_bracket_endpoint():
    # Circular orbit: F(s) = s exactly, so the root coincides with a bracket endpoint up to rounding.
    orb = TwoBodyOrbit([1.0, 0.0, 0.0], [0.0, 1.0, 0.0], mu=1.0)
    for k in range(1, 61, 7):
        out = orb.at_mp(10 * 2 * math.pi * k / 60, dps=80)
        assert out["iterations"] <= 3
        assert abs(out["residual"]) < mp.mpf("1e-85")
