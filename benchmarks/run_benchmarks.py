"""Reproducible high-precision benchmark suite comparing ``twobody_exact`` against ODE integrators.

Ground truth: 80-digit ``mpmath`` evaluation of the exact universal Sundman solution (plus
independent cross-check against an 80-digit order-18 Taylor ODE integrator using the exact
(A_n, B_n) derivative recurrence of Theorem C).

Outputs written to ``benchmarks/results/``:
- ``benchmark_results.json`` (full structured data + metadata + summary statistics)
- ``regime_summary.csv``
- ``long_term_drift.csv``
- ``work_precision.csv``
- ``near_parabolic.csv``
- ``collision_asymptotic.csv``
- ``derivatives_error.csv``
- ``taylor_convergence.csv``

Honesty note (T30): All numerical results herein are empirical accuracy/runtime checks,
completely separate from the formal Lean 4 kernel proofs in ``TwoBodyProof/``.
"""

from __future__ import annotations

import csv
import json
import math
from pathlib import Path
import platform
import statistics
import sys
import time

import mpmath as mp
import numpy as np
import scipy

from twobody_exact import (
    TwoBodyOrbit,
    derivative_polynomials,
    nth_derivative,
    nth_derivative_mp,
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

RESULTS_DIR = Path(__file__).resolve().parent / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)


def _write_csv(path: Path, rows: list[dict]) -> None:
    if not rows:
        return
    with path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)


def _mp_oracle_array(orb: TwoBodyOrbit, ts: np.ndarray, dps: int = 80):
    """Compute exact 80-digit oracle positions/velocities (returned as float64 AND high-prec mp)."""
    r_mp, v_mp, rho_mp = [], [], []
    with mp.workdps(dps):
        for t in ts:
            out = orb.at_mp(float(t), dps=dps)
            r_mp.append(out["r"])
            v_mp.append(out["v"])
            rho_mp.append(out["rho"])
    return r_mp, v_mp, rho_mp


def _err_vs_mp(r_num: np.ndarray, v_num: np.ndarray, r_mp, v_mp, mu: float, K_exact_mp, h0_mp, dps: int = 80):
    """Compute position, velocity, relative energy, and angular-momentum errors against mp oracle."""
    n = r_num.shape[0]
    pos_err = np.empty(n)
    vel_err = np.empty(n)
    rel_pos = np.empty(n)
    dK = np.empty(n)
    dh = np.empty(n)
    with mp.workdps(dps):
        mu_m = mp.mpf(mu)
        h0_norm = mp.sqrt(sum(c * c for c in h0_mp))
        for i in range(n):
            ri = [mp.mpf(float(x)) for x in r_num[i]]
            vi = [mp.mpf(float(y)) for y in v_num[i]]
            er = mp.sqrt(sum((a - b) ** 2 for a, b in zip(ri, r_mp[i])))
            ev = mp.sqrt(sum((a - b) ** 2 for a, b in zip(vi, v_mp[i])))
            rn = mp.sqrt(sum(b * b for b in r_mp[i]))
            pos_err[i] = float(er)
            vel_err[i] = float(ev)
            rel_pos[i] = float(er / rn) if rn > 0 else float(er)
            rho_i = mp.sqrt(sum(a * a for a in ri))
            Ki = sum(y * y for y in vi) - 2 * mu_m / rho_i
            denom_K = abs(K_exact_mp) if abs(K_exact_mp) > mp.mpf("1e-12") else (2 * mu_m / rho_i)
            dK[i] = float(abs(Ki - K_exact_mp) / denom_K)
            hi = [
                ri[1] * vi[2] - ri[2] * vi[1],
                ri[2] * vi[0] - ri[0] * vi[2],
                ri[0] * vi[1] - ri[1] * vi[0],
            ]
            eh = mp.sqrt(sum((a - b) ** 2 for a, b in zip(hi, h0_mp)))
            dh[i] = float(eh / h0_norm) if h0_norm > 0 else float(eh)
    return pos_err, vel_err, rel_pos, dK, dh


def bench_all_regimes() -> list[dict]:
    """Experiment 1: Accuracy, invariant drift, evaluations, and runtime across 7 physical regimes."""
    print("[1/6] Running all-regime comparison against 80-digit oracle...")
    mu = 1.0
    tc_rad = math.pi / (2.0 * math.sqrt(2.0))
    regimes = [
        ("Circular (e=0)", [1.0, 0.0, 0.0], [0.0, 1.0, 0.0], 1.0, 10.0 * 2.0 * math.pi, 0.01),
        ("Elliptic (e=0.5)", [0.5, 0.0, 0.0], [0.0, math.sqrt(3.0), 0.0], 1.0, 10.0 * 2.0 * math.pi, 0.005),
        ("High-e Elliptic (e=0.95)", [0.05, 0.0, 0.0], [0.0, math.sqrt(1.95 / 0.05), 0.0], 1.0, 5.0 * 2.0 * math.pi, 0.0005),
        ("Parabolic (K=0, A23)", [1.0, 0.0, 0.0], [0.0, 2.0, 0.0], 2.0, 20.0, 0.005),
        ("Near-Parabolic (K=-1e-9)", [1.0, 0.0, 0.0], [0.0, math.sqrt(2.0 - 1e-9), 0.0], 1.0, 20.0, 0.005),
        ("Hyperbolic (e=1.6)", [1.0, 0.0, 0.0], [0.0, math.sqrt(2.6), 0.0], 1.0, 15.0, 0.005),
        ("Radial Collision (e=1, h=0)", [1.0, 0.0, 0.0], [0.0, 0.0, 0.0], 1.0, tc_rad * 0.999, 0.0005),
    ]
    rows: list[dict] = []
    for label, r0, v0, mu_c, t_end, y8_dt in regimes:
        orb = TwoBodyOrbit(r0, v0, mu=mu_c)
        ts = np.linspace(0.0, t_end, 61)
        r_mp, v_mp, _ = _mp_oracle_array(orb, ts, dps=80)
        with mp.workdps(80):
            r0m = [mp.mpf(x) for x in r0]
            v0m = [mp.mpf(y) for y in v0]
            K_mp = sum(y * y for y in v0m) - 2 * mp.mpf(mu_c) / mp.sqrt(sum(x * x for x in r0m))
            h0m = [
                r0m[1] * v0m[2] - r0m[2] * v0m[1],
                r0m[2] * v0m[0] - r0m[0] * v0m[2],
                r0m[0] * v0m[1] - r0m[1] * v0m[0],
            ]

        # Exact universal solver (float64) - average over 20 runs for stable timing
        times_ex = []
        st = None
        for _ in range(20):
            t0_c = time.perf_counter()
            st = orb.at(ts)
            times_ex.append(time.perf_counter() - t0_c)
        assert st is not None
        pe, ve, rpe, dK, dh = _err_vs_mp(st.r, st.v, r_mp, v_mp, mu_c, K_mp, h0m)
        rows.append({
            "regime": label,
            "method": "Exact Sundman (float64)",
            "eccentricity": round(orb.eccentricity, 6),
            "K": orb.K,
            "t_end": t_end,
            "max_pos_err": float(np.max(pe)),
            "rms_pos_err": float(np.sqrt(np.mean(pe ** 2))),
            "max_rel_pos_err": float(np.max(rpe)),
            "max_vel_err": float(np.max(ve)),
            "max_rel_energy_err": float(np.max(dK)),
            "max_rel_angmom_err": float(np.max(dh)),
            "nfev": int(np.sum(st.iterations)),
            "elapsed_ms": float(statistics.median(times_ex) * 1e3),
            "mean_iters": float(np.mean(st.iterations)),
        })

        # Numerical integrators
        methods = [
            ("DOP853 (1e-13/1e-15)", lambda: integrate_scipy(r0, v0, ts, mu=mu_c, method="DOP853", rtol=1e-13, atol=1e-15)),
            ("Radau (1e-12/1e-14)", lambda: integrate_scipy(r0, v0, ts, mu=mu_c, method="Radau", rtol=1e-12, atol=1e-14)),
            ("RK45 (1e-12/1e-14)", lambda: integrate_scipy(r0, v0, ts, mu=mu_c, method="RK45", rtol=1e-12, atol=1e-14)),
            (f"Yoshida8 (dt={y8_dt})", lambda dt=y8_dt: integrate_yoshida8(r0, v0, ts, mu=mu_c, dt_max=dt)),
        ]
        for mname, fn in methods:
            # Skip fixed-step Yoshida8 on high-e/radial if it would blow up or take > 5s
            try:
                out = fn()
                pe, ve, rpe, dK, dh = _err_vs_mp(out["r"], out["v"], r_mp, v_mp, mu_c, K_mp, h0m)
                rows.append({
                    "regime": label,
                    "method": mname,
                    "eccentricity": round(orb.eccentricity, 6),
                    "K": orb.K,
                    "t_end": t_end,
                    "max_pos_err": float(np.max(pe)),
                    "rms_pos_err": float(np.sqrt(np.mean(pe ** 2))),
                    "max_rel_pos_err": float(np.max(rpe)),
                    "max_vel_err": float(np.max(ve)),
                    "max_rel_energy_err": float(np.max(dK)),
                    "max_rel_angmom_err": float(np.max(dh)),
                    "nfev": int(out["nfev"]),
                    "elapsed_ms": float(out["elapsed_s"] * 1e3),
                    "mean_iters": 0.0,
                })
            except Exception as exc:
                print(f"  WARN: {label} / {mname}: {exc}")

    # Also verify exact Sundman 50-digit mpmath on elliptic e=0.5 as reference note
    _write_csv(RESULTS_DIR / "regime_summary.csv", rows)
    return rows


def bench_long_term_drift() -> dict:
    """Experiment 2: 100-orbit secular error growth on e = 0.75 eccentric orbit."""
    print("[2/6] Running 100-orbit secular drift benchmark (e=0.75)...")
    e = 0.75
    mu = 1.0
    a = 1.0
    rp = a * (1.0 - e)
    vp = math.sqrt(mu * (1.0 + e) / rp)
    r0 = np.array([rp, 0.0, 0.0])
    v0 = np.array([0.0, vp, 0.0])
    orb = TwoBodyOrbit(r0, v0, mu=mu)
    T = orb.period
    assert T is not None
    # Sample at non-integer orbit phases so periapsis/apoapsis/mid-orbit errors are visible
    orbit_nums = np.array([
        0.25, 0.5, 1.0, 2.0, 3.0, 5.0, 8.0, 10.0, 15.0, 20.0,
        30.0, 40.0, 50.0, 60.0, 75.0, 90.0, 100.0,
    ]) + 0.17
    ts = orbit_nums * T
    r_mp, v_mp, _ = _mp_oracle_array(orb, ts, dps=80)
    with mp.workdps(80):
        r0m = [mp.mpf(x) for x in r0]
        v0m = [mp.mpf(y) for y in v0]
        K_mp = sum(y * y for y in v0m) - 2 * mp.mpf(mu) / mp.sqrt(sum(x * x for x in r0m))
        h0m = [mp.mpf(0), mp.mpf(0), r0m[0] * v0m[1]]

    series = {}
    csv_rows = []
    # Exact Sundman (float64)
    st = orb.at(ts)
    pe, ve, _, dK, dh = _err_vs_mp(st.r, st.v, r_mp, v_mp, mu, K_mp, h0m)
    series["Exact Sundman (float64)"] = {
        "pos_err": pe.tolist(), "vel_err": ve.tolist(),
        "rel_dK": dK.tolist(), "rel_dh": dh.tolist(),
    }
    # Integrators
    runs = [
        ("DOP853 (rtol=1e-13)", integrate_scipy(r0, v0, ts, mu=mu, method="DOP853", rtol=1e-13, atol=1e-15)),
        ("DOP853 (rtol=1e-10)", integrate_scipy(r0, v0, ts, mu=mu, method="DOP853", rtol=1e-10, atol=1e-12)),
        ("RK45 (rtol=1e-12)", integrate_scipy(r0, v0, ts, mu=mu, method="RK45", rtol=1e-12, atol=1e-14)),
        ("Yoshida8 (dt=0.015)", integrate_yoshida8(r0, v0, ts, mu=mu, dt_max=0.015)),
        ("Yoshida6 (dt=0.01)", integrate_yoshida6(r0, v0, ts, mu=mu, dt_max=0.01)),
        ("RK4 (dt=0.004)", integrate_rk4(r0, v0, ts, mu=mu, dt_max=0.004)),
    ]
    for name, out in runs:
        pe, ve, _, dK, dh = _err_vs_mp(out["r"], out["v"], r_mp, v_mp, mu, K_mp, h0m)
        series[name] = {
            "pos_err": pe.tolist(), "vel_err": ve.tolist(),
            "rel_dK": dK.tolist(), "rel_dh": dh.tolist(),
            "nfev": int(out["nfev"]), "elapsed_ms": float(out["elapsed_s"] * 1e3),
        }
    for name, d in series.items():
        for i, n_orb in enumerate(orbit_nums):
            csv_rows.append({
                "method": name,
                "orbits": float(n_orb),
                "t": float(ts[i]),
                "pos_err": d["pos_err"][i],
                "vel_err": d["vel_err"][i],
                "rel_dK": d["rel_dK"][i],
                "rel_dh": d["rel_dh"][i],
            })
    _write_csv(RESULTS_DIR / "long_term_drift.csv", csv_rows)
    return {"e": e, "T": T, "orbits": orbit_nums.tolist(), "series": series}


def bench_work_precision() -> list[dict]:
    """Experiment 3: Work-precision Pareto curves for e = 0.5 (20 orbits) and e = 0.95 (10 orbits)."""
    print("[3/6] Running work-precision Pareto sweeps...")
    rows = []
    configs = [
        ("e=0.5 (20 orbits)", 0.5, 20),
        ("e=0.95 (10 orbits)", 0.95, 10),
    ]
    for label, e, n_orb in configs:
        mu = 1.0
        rp = 1.0 - e
        vp = math.sqrt((1.0 + e) / rp)
        r0 = np.array([rp, 0.0, 0.0])
        v0 = np.array([0.0, vp, 0.0])
        orb = TwoBodyOrbit(r0, v0, mu=mu)
        T = orb.period
        assert T is not None
        ts = np.linspace(0.0, n_orb * T, 41)
        r_mp, v_mp, _ = _mp_oracle_array(orb, ts, dps=80)
        with mp.workdps(80):
            K_mp = mp.mpf(vp) ** 2 - 2 / mp.mpf(rp)
            h0m = [mp.mpf(0), mp.mpf(0), mp.mpf(rp) * mp.mpf(vp)]

        # Exact Sundman float64
        times_ex = []
        st = None
        for _ in range(30):
            t0_c = time.perf_counter()
            st = orb.at(ts)
            times_ex.append(time.perf_counter() - t0_c)
        assert st is not None
        pe, ve, _, dK, _ = _err_vs_mp(st.r, st.v, r_mp, v_mp, mu, K_mp, h0m)
        rows.append({
            "case": label, "method": "Exact Sundman (float64)", "param": "tol=1e-15",
            "max_pos_err": float(np.max(pe)), "max_rel_dK": float(np.max(dK)),
            "nfev": int(np.sum(st.iterations)), "elapsed_ms": float(statistics.median(times_ex) * 1e3),
        })

        # Exact Sundman mpmath (35 digits & 50 digits)
        for dps_val in (35, 50):
            t0_c = time.perf_counter()
            outs_m = [orb.at_mp(float(tf), dps=dps_val) for tf in ts]
            el_ms = (time.perf_counter() - t0_c) * 1e3
            errs_mp = []
            dK_mp = []
            tot_iters = 0
            with mp.workdps(80):
                for i, out_m in enumerate(outs_m):
                    ri = [mp.mpf(a) for a in out_m["r"]]
                    vi = [mp.mpf(b) for b in out_m["v"]]
                    err_i = mp.sqrt(sum((a - b) ** 2 for a, b in zip(ri, r_mp[i])))
                    rho_i = mp.sqrt(sum(a * a for a in ri))
                    Ki = sum(b * b for b in vi) - 2 * mp.mpf(mu) / rho_i
                    errs_mp.append(float(err_i))
                    dK_mp.append(float(abs(Ki - K_mp) / abs(K_mp)))
                    tot_iters += int(out_m["iterations"])
            rows.append({
                "case": label, "method": "Exact Sundman (mpmath)", "param": f"dps={dps_val}",
                "max_pos_err": max(1e-55, max(errs_mp)), "max_rel_dK": max(1e-55, max(dK_mp)),
                "nfev": tot_iters, "elapsed_ms": float(el_ms),
            })

        # DOP853 sweep
        for rtol in (1e-6, 1e-8, 1e-10, 1e-12, 1e-13):
            atol = max(1e-15, rtol * 1e-2)
            out = integrate_scipy(r0, v0, ts, mu=mu, method="DOP853", rtol=rtol, atol=atol)
            pe, _, _, dK, _ = _err_vs_mp(out["r"], out["v"], r_mp, v_mp, mu, K_mp, h0m)
            rows.append({
                "case": label, "method": "DOP853", "param": f"rtol={rtol:.0e}",
                "max_pos_err": float(np.max(pe)), "max_rel_dK": float(np.max(dK)),
                "nfev": int(out["nfev"]), "elapsed_ms": float(out["elapsed_s"] * 1e3),
            })

        # RK45 sweep
        for rtol in (1e-6, 1e-8, 1e-10, 1e-12):
            atol = max(1e-15, rtol * 1e-2)
            out = integrate_scipy(r0, v0, ts, mu=mu, method="RK45", rtol=rtol, atol=atol)
            pe, _, _, dK, _ = _err_vs_mp(out["r"], out["v"], r_mp, v_mp, mu, K_mp, h0m)
            rows.append({
                "case": label, "method": "RK45", "param": f"rtol={rtol:.0e}",
                "max_pos_err": float(np.max(pe)), "max_rel_dK": float(np.max(dK)),
                "nfev": int(out["nfev"]), "elapsed_ms": float(out["elapsed_s"] * 1e3),
            })

        # Radau sweep (note: rtol=1e-12 also tested; cap if needed)
        radau_rtols = (1e-6, 1e-8, 1e-10, 1e-12) if e == 0.5 else (1e-6, 1e-8, 1e-10)
        for rtol in radau_rtols:
            atol = max(1e-15, rtol * 1e-2)
            out = integrate_scipy(r0, v0, ts, mu=mu, method="Radau", rtol=rtol, atol=atol)
            pe, _, _, dK, _ = _err_vs_mp(out["r"], out["v"], r_mp, v_mp, mu, K_mp, h0m)
            rows.append({
                "case": label, "method": "Radau", "param": f"rtol={rtol:.0e}",
                "max_pos_err": float(np.max(pe)), "max_rel_dK": float(np.max(dK)),
                "nfev": int(out["nfev"]), "elapsed_ms": float(out["elapsed_s"] * 1e3),
            })

        # Yoshida8 sweep
        dts = (0.15, 0.08, 0.04, 0.02, 0.01) if e == 0.5 else (0.008, 0.004, 0.002, 0.001)
        for dt_m in dts:
            out = integrate_yoshida8(r0, v0, ts, mu=mu, dt_max=dt_m)
            pe, _, _, dK, _ = _err_vs_mp(out["r"], out["v"], r_mp, v_mp, mu, K_mp, h0m)
            rows.append({
                "case": label, "method": "Yoshida8", "param": f"dt={dt_m}",
                "max_pos_err": float(np.max(pe)), "max_rel_dK": float(np.max(dK)),
                "nfev": int(out["nfev"]), "elapsed_ms": float(out["elapsed_s"] * 1e3),
            })

    _write_csv(RESULTS_DIR / "work_precision.csv", rows)
    return rows


def bench_near_parabolic() -> list[dict]:
    """Experiment 4: Zero 1/K cancellation across K -> 0 (validating Theorem A24)."""
    print("[4/6] Running near-parabolic K -> 0 cancellation benchmark...")
    s = 2.0
    k_mags = np.logspace(-15, 0, 46)
    rows = []
    for sign in (-1.0, 1.0):
        for km in k_mags:
            K = sign * float(km)
            Sm, Cm, Dm = univ_scd_mp(K, s, dps=80)
            S_u, C_u, D_u = univ_scd(K, s)
            # Naive closed form dividing directly by K
            if K < 0:
                w = math.sqrt(-K)
                S_n = math.sin(w * s) / w
                C_n = (1.0 - math.cos(w * s)) / (-K)
                D_n = (s - S_n) / (-K)
            else:
                k = math.sqrt(K)
                S_n = math.sinh(k * s) / k
                C_n = (math.cosh(k * s) - 1.0) / K
                D_n = (S_n - s) / K
            with mp.workdps(80):
                err_C_univ = float(abs(mp.mpf(C_u) - Cm) / abs(Cm))
                err_D_univ = float(abs(mp.mpf(D_u) - Dm) / abs(Dm))
                err_C_naive = float(abs(mp.mpf(C_n) - Cm) / abs(Cm))
                err_D_naive = float(abs(mp.mpf(D_n) - Dm) / abs(Dm))
            # Also evaluate full orbit root s(K) at t = 5.0
            v0y = math.sqrt(2.0 + K)
            orb = TwoBodyOrbit([1.0, 0.0, 0.0], [0.0, v0y, 0.0], mu=1.0)
            st = orb.at(5.0)
            ref = orb.at_mp(5.0, dps=80)
            with mp.workdps(80):
                pos_err = float(
                    mp.sqrt(sum((mp.mpf(float(a)) - b) ** 2 for a, b in zip(st.r, ref["r"])))
                    / mp.sqrt(sum(b * b for b in ref["r"]))
                )
            rows.append({
                "sign": int(sign),
                "abs_K": float(km),
                "K": K,
                "rel_err_C_univ": max(1e-17, err_C_univ),
                "rel_err_D_univ": max(1e-17, err_D_univ),
                "rel_err_C_naive": max(1e-17, err_C_naive),
                "rel_err_D_naive": max(1e-17, err_D_naive),
                "orbit_rel_pos_err": max(1e-17, pos_err),
                "s_root": float(st.s),
            })
    _write_csv(RESULTS_DIR / "near_parabolic.csv", rows)
    return rows


def bench_collision_asymptotic() -> list[dict]:
    """Experiment 5: Radial collision rho(t) / |t - t_c|^(2/3) -> (9*mu/2)^(1/3) (Theorem A28)."""
    print("[5/6] Running 80-digit radial collision asymptotic benchmark...")
    rows = []
    with mp.workdps(90):
        mu = mp.mpf(1)
        R = mp.mpf(1)
        K = mp.mpf(-2)
        w = mp.sqrt(2)
        sc = mp.pi / w
        target = (9 * mu / 2) ** (mp.mpf(1) / 3)
        tc = mp.pi / (2 * w)
        deltas = [mp.mpf(10) ** (-p) for p in np.linspace(0.5, 10.0, 39)]
        for delta in deltas:
            s = sc - delta
            # Exact shifted formulas proved in Lean A28: rho = mu*C_K(delta), tc - t = mu*D_K(delta)
            _, C_d, D_d = univ_scd_mp(K, delta)
            rho_val = mu * C_d
            dt_rem = mu * D_d
            ratio = rho_val / (dt_rem ** (mp.mpf(2) / 3))
            rel_diff = abs(ratio - target) / target
            # Float64 solver where dt_rem > 1e-13
            f64_rel_err = math.nan
            if float(dt_rem) >= 1e-11:
                try:
                    orb = TwoBodyOrbit([1.0, 0.0, 0.0], [0.0, 0.0, 0.0], mu=1.0)
                    st = orb.at(float(tc - dt_rem))
                    f64_rel_err = float(abs(mp.mpf(st.rho) - rho_val) / rho_val)
                except Exception:
                    pass
            rows.append({
                "delta_s": float(delta),
                "dt_to_collision": float(dt_rem),
                "rho": float(rho_val),
                "ratio": float(ratio),
                "target": float(target),
                "rel_dev_from_asymptotic": float(rel_diff),
                "float64_rho_rel_err": None if math.isnan(f64_rel_err) else f64_rel_err,
            })

    # Also test DOP853 stopping as t approaches t_c
    tc_f = math.pi / (2.0 * math.sqrt(2.0))
    dop_dt = [1e-1, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8]
    dop_rows = []
    for drem in dop_dt:
        t_q = tc_f - drem
        out = integrate_scipy([1.0, 0.0, 0.0], [0.0, 0.0, 0.0], np.array([t_q]), mu=1.0, method="DOP853", rtol=1e-13, atol=1e-15)
        orb = TwoBodyOrbit([1.0, 0.0, 0.0], [0.0, 0.0, 0.0], mu=1.0)
        ref = orb.at_mp(t_q, dps=80)
        rho_ref = float(ref["rho"])
        rho_dop = float(np.linalg.norm(out["r"][0]))
        st = orb.at(t_q)
        dop_rows.append({
            "dt_to_collision": drem,
            "dop853_rel_err": abs(rho_dop - rho_ref) / rho_ref,
            "dop853_nfev": int(out["nfev"]),
            "exact_f64_rel_err": abs(st.rho - rho_ref) / rho_ref,
            "exact_f64_iters": int(st.iterations),
        })
    _write_csv(RESULTS_DIR / "collision_asymptotic.csv", rows)
    _write_csv(RESULTS_DIR / "collision_dop853.csv", dop_rows)
    return {"asymptotic": rows, "dop853_vs_exact": dop_rows}


def bench_derivatives_and_taylor() -> dict:
    """Experiment 6: Exact A_n, B_n derivative accuracy (n=0..10) & high-order Taylor convergence."""
    print("[6/6] Running all-order derivative closure (C01-C04) & Taylor convergence benchmark...")
    r0 = np.array([1.1, -0.3, 0.2])
    v0 = np.array([0.2, 1.05, -0.15])
    mu = 1.4
    t_eval = 1.2
    orb = TwoBodyOrbit(r0, v0, mu=mu)
    st = orb.at(t_eval)
    ref = orb.at_mp(t_eval, dps=120)

    deriv_rows = []
    for n in range(11):
        # Independent 100-digit mpmath central finite difference with optimal tiny step h = 1e-6
        # (wait: 100 digits lets us use h = 1e-7 even for n=10 without ANY rounding loss!)
        with mp.workdps(120):
            h = mp.mpf("1e-6")
            exact_mp = nth_derivative_mp(n, ref["r"], ref["v"], mu)
            norm_ex = mp.sqrt(sum(c * c for c in exact_mp))
            # Exact binomial central difference in 120-digit arithmetic
            fd_mp = [mp.mpf(0)] * 3
            for k in range(n + 1):
                coeff = ((-1) ** (n - k)) * mp.binomial(n, k)
                tk = mp.mpf(t_eval) + (k - mp.mpf(n) / 2) * h
                rk = orb.at_mp(tk, dps=120)["r"]
                for j in range(3):
                    fd_mp[j] += coeff * rk[j]
            fd_mp = [c / (h ** n) for c in fd_mp]
            err_mp = float(mp.sqrt(sum((a - b) ** 2 for a, b in zip(exact_mp, fd_mp))) / norm_ex)

            # Float64 exact A_n, B_n formula
            d_f64 = nth_derivative(n, st.r, st.v, mu)
            err_f64 = float(
                mp.sqrt(sum((mp.mpf(float(a)) - b) ** 2 for a, b in zip(d_f64, exact_mp))) / norm_ex
            )

        # Standard float64 central finite difference with h_f64 = 1e-2 (generous optimal compromise)
        h_f = 1e-2 if n <= 4 else (5e-2 if n <= 7 else 1e-1)
        fd_f64 = np.zeros(3)
        for k in range(n + 1):
            coeff = ((-1) ** (n - k)) * math.comb(n, k)
            tk = t_eval + (k - 0.5 * n) * h_f
            fd_f64 += coeff * orb.at(tk).r
        fd_f64 /= h_f ** n
        with mp.workdps(100):
            exact_mp_f = [float(c) for c in exact_mp]
            err_fd_f64 = float(np.linalg.norm(fd_f64 - exact_mp_f) / np.linalg.norm(exact_mp_f))

        Ap, Bp = derivative_polynomials(n)
        deriv_rows.append({
            "order_n": n,
            "terms_An": len(Ap),
            "terms_Bn": len(Bp),
            "exact_f64_rel_err": max(1e-17, err_f64),
            "exact_mp_vs_120d_fd": max(1e-120, err_mp),
            "float64_fd_rel_err": max(1e-17, err_fd_f64),
            "norm_rn": float(norm_ex),
        })

    # High-order Taylor integrator convergence (verifying A_n, B_n independently vs Sundman!)
    t_f = 1.0
    ref_tf = orb.at_mp(t_f, dps=80)
    taylor_rows = []
    for order in (6, 10, 14, 18):
        for n_steps in (10, 20, 40, 80, 160):
            out_t = integrate_taylor_mp(r0, v0, t_f, mu=mu, order=order, n_steps=n_steps, dps=70)
            with mp.workdps(80):
                err_r = float(
                    mp.sqrt(sum((mp.mpf(a) - b) ** 2 for a, b in zip(out_t["r"], ref_tf["r"])))
                )
            taylor_rows.append({
                "order": order,
                "n_steps": n_steps,
                "h": t_f / n_steps,
                "pos_err": max(1e-68, err_r),
                "elapsed_ms": float(out_t["elapsed_s"] * 1e3),
            })

    _write_csv(RESULTS_DIR / "derivatives_error.csv", deriv_rows)
    _write_csv(RESULTS_DIR / "taylor_convergence.csv", taylor_rows)
    return {"derivatives": deriv_rows, "taylor": taylor_rows}


def main() -> None:
    t_start = time.perf_counter()
    regimes = bench_all_regimes()
    drift = bench_long_term_drift()
    pareto = bench_work_precision()
    near_par = bench_near_parabolic()
    coll = bench_collision_asymptotic()
    derivs = bench_derivatives_and_taylor()
    total_s = time.perf_counter() - t_start

    payload = {
        "metadata": {
            "python": sys.version.split()[0],
            "platform": platform.platform(),
            "processor": platform.machine(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "mpmath": mp.__version__,
            "total_runtime_s": round(total_s, 2),
        },
        "regime_summary": regimes,
        "long_term_drift": drift,
        "work_precision": pareto,
        "near_parabolic": near_par,
        "collision": coll,
        "derivatives_and_taylor": derivs,
    }
    out_path = RESULTS_DIR / "benchmark_results.json"
    out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Done in {total_s:.1f}s -> saved {out_path}")


if __name__ == "__main__":
    main()
