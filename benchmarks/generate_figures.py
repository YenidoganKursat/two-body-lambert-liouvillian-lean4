"""Generate 7 publication-grade vector PDF + 300 DPI PNG figures from benchmark_results.json."""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
import numpy as np

from twobody_exact import TwoBodyOrbit, univ_scd

BASE = Path(__file__).resolve().parent
RESULTS_PATH = BASE / "results" / "benchmark_results.json"
FIG_DIR = BASE / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# Clean academic typography & Okabe-Ito colorblind-safe palette
mpl.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman", "STIXGeneral"],
    "mathtext.fontset": "stix",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 7.8,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linewidth": 0.6,
    "lines.linewidth": 1.7,
    "figure.dpi": 150,
    "savefig.dpi": 300,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.08,
})

COLORS = {
    "exact": "#0072B2",      # deep blue
    "exact_mp": "#009E73",   # teal green
    "dop853": "#D55E00",     # vermilion
    "dop853_10": "#E69F00",  # amber
    "radau": "#CC79A7",      # muted magenta
    "rk45": "#56B4E9",       # sky blue
    "y8": "#882255",         # wine
    "y6": "#AA4499",         # purple
    "rk4": "#666666",        # charcoal gray
}


def _save(fig: plt.Figure, stem: str) -> None:
    fig.savefig(FIG_DIR / f"{stem}.pdf")
    fig.savefig(FIG_DIR / f"{stem}.png", dpi=300)
    plt.close(fig)
    print(f"  saved {stem}.{{pdf,png}}")


def make_fig1_orbits_and_regimes() -> None:
    fig, axes = plt.subplots(1, 3, figsize=(11.8, 3.65))

    # Panel A: Planar conic & radial trajectories
    ax = axes[0]
    specs = [
        ("Circular ($e=0$, A25)", [1.0, 0.0], [0.0, 1.0], 1.0, np.linspace(0, 2 * math.pi, 300), "#009E73", "-"),
        ("Elliptic ($e=0.5$)", [1.0, 0.0], [0.0, math.sqrt(1.5)], 1.0, np.linspace(0, 2 * math.pi * 2 ** 1.5, 400), "#0072B2", "-"),
        ("Parabolic ($K=0$, A23)", [1.0, 0.0], [0.0, math.sqrt(2.0)], 1.0, np.linspace(-5.5, 5.5, 300), "#E69F00", "--"),
        ("Hyperbolic ($e=1.6$)", [1.0, 0.0], [0.0, math.sqrt(2.6)], 1.0, np.linspace(-3.0, 3.0, 300), "#D55E00", "-."),
        ("Radial ($h=0, e=1$)", [1.0, 0.0], [0.0, 0.0], 1.0, np.linspace(0.0, math.pi / (2 * math.sqrt(2)) - 1e-4, 200), "#CC79A7", ":"),
    ]
    for label, r0, v0, mu, ts, col, ls in specs:
        st = TwoBodyOrbit(r0, v0, mu=mu).at(ts)
        ax.plot(st.r[:, 0], st.r[:, 1], label=label, color=col, linestyle=ls, linewidth=1.8)
    ax.scatter([0], [0], color="black", s=42, zorder=6, label="Focus ($r=0$)")
    ax.scatter([1], [0], color="#333333", marker="D", s=26, zorder=6)
    ax.set_xlim(-3.3, 1.65)
    ax.set_ylim(-2.45, 2.45)
    ax.set_aspect("equal", adjustable="box")
    ax.set_xlabel("$x$")
    ax.set_ylabel("$y$")
    ax.set_title("(a) Conic & Radial Regimes")
    ax.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=6.9)

    # Panel B: Clock function F(s) = R S + p C + mu D
    ax = axes[1]
    s_grid = np.linspace(-2.5, 2.5, 400)
    for label, r0, v0, mu, col, ls in [
        ("Circular ($K=-1$)", [1, 0], [0, 1.0], 1.0, "#009E73", "-"),
        ("Elliptic ($K=-0.5$)", [1, 0], [0, math.sqrt(1.5)], 1.0, "#0072B2", "-"),
        ("Parabolic ($K=0$)", [1, 0], [0, math.sqrt(2.0)], 1.0, "#E69F00", "--"),
        ("Hyperbolic ($K=+0.6$)", [1, 0], [0, math.sqrt(2.6)], 1.0, "#D55E00", "-."),
    ]:
        orb = TwoBodyOrbit(r0, v0, mu=mu)
        fs = [orb.clock(float(s)) for s in s_grid]
        ax.plot(s_grid, fs, label=label, color=col, linestyle=ls)
    ax.axhline(0, color="k", linewidth=0.5, alpha=0.4)
    ax.axvline(0, color="k", linewidth=0.5, alpha=0.4)
    ax.set_ylim(-8.5, 8.5)
    ax.set_xlabel("Sundman variable $s$")
    ax.set_ylabel("Physical time shift $F(s) = t - t_0$")
    ax.set_title("(b) Strictly Increasing Clock $F'(s)=\\varrho(s)>0$")
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.2)

    # Panel C: Radial distance rho(s) showing A27 lower bound vs A28 double zero
    ax = axes[2]
    s_grid2 = np.linspace(-3.4, 3.4, 400)
    orb_e = TwoBodyOrbit([1.0, 0.0], [0.0, 0.7], mu=1.0)
    orb_r = TwoBodyOrbit([1.0, 0.0], [0.0, 0.0], mu=1.0)
    orb_c = TwoBodyOrbit([1.0, 0.0], [0.0, 1.0], mu=1.0)
    rho_e = [orb_e.rho_of_s(float(s)) for s in s_grid2]
    rho_r = [orb_r.rho_of_s(float(s)) for s in s_grid2]
    rho_c = [orb_c.rho_of_s(float(s)) for s in s_grid2]
    delta_a27 = min(1.0, orb_e.h_sq / (2.0 * (abs(orb_e.K) + 2.0 * orb_e.mu)))
    ax.plot(s_grid2, rho_c, color="#009E73", label="Circular ($h^2=1, \\varrho\\equiv R$)")
    ax.plot(s_grid2, rho_e, color="#0072B2", label="Elliptic ($h^2=0.49 > 0$)")
    ax.axhline(delta_a27, color="#0072B2", linestyle=":", linewidth=1.2, label=f"A27 bound $\\delta={delta_a27:.3f}$")
    ax.plot(s_grid2, rho_r, color="#CC79A7", linestyle="--", label="Radial ($h^2=0$, double zeros)")
    sc = math.pi / math.sqrt(2.0)
    ax.scatter([-sc, sc], [0, 0], color="#CC79A7", s=45, zorder=6, label="Collision $s_c = \\pm\\pi/\\sqrt{2}$")
    ax.set_ylim(-0.08, 1.22)
    ax.set_xlabel("Sundman variable $s$")
    ax.set_ylabel("Radial distance $\\varrho(s)$")
    ax.set_title("(c) Uniform Positivity (A27) vs. Collision (A28)")
    ax.legend(loc="lower center", frameon=True, framealpha=0.92, fontsize=6.7, ncol=1)

    fig.tight_layout(w_pad=2.0)
    _save(fig, "fig1_orbits_and_regimes")


def make_fig2_long_term_drift(data: dict) -> None:
    drift = data["long_term_drift"]
    orbits = np.array(drift["orbits"])
    series = drift["series"]

    fig, axes = plt.subplots(2, 2, figsize=(10.4, 6.9), sharex=True)
    order_styles = [
        ("Exact Sundman (float64)", COLORS["exact"], "-", "o", 2.2),
        ("DOP853 (rtol=1e-13)", COLORS["dop853"], "-", "s", 1.7),
        ("DOP853 (rtol=1e-10)", COLORS["dop853_10"], "--", "^", 1.5),
        ("RK45 (rtol=1e-12)", COLORS["rk45"], "-.", "v", 1.5),
        ("Yoshida8 (dt=0.015)", COLORS["y8"], "-", "D", 1.5),
        ("Yoshida6 (dt=0.01)", COLORS["y6"], ":", "p", 1.5),
        ("RK4 (dt=0.004)", COLORS["rk4"], "--", "x", 1.4),
    ]
    panels = [
        (axes[0, 0], "pos_err", "Position error $\\|\\mathbf{r} - \\mathbf{r}_{\\mathrm{ref}}\\|$", "(a) Position Error vs. 80-Digit Oracle"),
        (axes[0, 1], "vel_err", "Velocity error $\\|\\mathbf{v} - \\mathbf{v}_{\\mathrm{ref}}\\|$", "(b) Velocity Error vs. 80-Digit Oracle"),
        (axes[1, 0], "rel_dK", "Relative energy error $|\\Delta K / K|$", "(c) Specific Energy Invariant Drift"),
        (axes[1, 1], "rel_dh", "Relative ang. mom. error $\\|\\Delta\\mathbf{h}\\|/\\|\\mathbf{h}\\|$", "(d) Angular Momentum Invariant Drift"),
    ]
    floor = 1e-17
    for ax, key, ylabel, title in panels:
        for name, col, ls, mk, lw in order_styles:
            if name not in series:
                continue
            vals = np.maximum(floor, np.array(series[name][key], dtype=float))
            ax.loglog(orbits, vals, label=name, color=col, linestyle=ls, marker=mk, markersize=4.0, linewidth=lw)
        ax.set_ylabel(ylabel)
        ax.set_title(title)
        ax.set_ylim(bottom=5e-18)
    axes[1, 0].set_xlabel("Completed orbits $t / T$ ($e = 0.75$)")
    axes[1, 1].set_xlabel("Completed orbits $t / T$ ($e = 0.75$)")

    handles, labels = axes[0, 0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=4, frameon=True, bbox_to_anchor=(0.5, -0.025), fontsize=8.0)
    fig.tight_layout(rect=(0, 0.055, 1, 1))
    _save(fig, "fig2_long_term_drift")


def make_fig3_work_precision(data: dict) -> None:
    rows = data["work_precision"]
    cases = ["e=0.5 (20 orbits)", "e=0.95 (10 orbits)"]
    fig, axes = plt.subplots(1, 2, figsize=(11.0, 4.75))

    style_map = {
        "DOP853": (COLORS["dop853"], "-", "s"),
        "RK45": (COLORS["rk45"], "-.", "^"),
        "Radau": (COLORS["radau"], "--", "v"),
        "Yoshida8": (COLORS["y8"], ":", "D"),
    }
    for ax, case in zip(axes, cases):
        sub = [r for r in rows if r["case"] == case]
        for mname, (col, ls, mk) in style_map.items():
            pts = sorted([r for r in sub if r["method"] == mname], key=lambda x: x["nfev"])
            if not pts:
                continue
            xs = [p["elapsed_ms"] for p in pts]
            ys = [max(1e-17, p["max_pos_err"]) for p in pts]
            ax.loglog(xs, ys, label=mname, color=col, linestyle=ls, marker=mk, markersize=6.0)
        # Exact Sundman float64 star
        ex = [r for r in sub if r["method"] == "Exact Sundman (float64)"]
        if ex:
            p = ex[0]
            ax.scatter([p["elapsed_ms"]], [max(1e-17, p["max_pos_err"])],
                       color=COLORS["exact"], marker="*", s=230, zorder=8, edgecolor="black", linewidth=0.6,
                       label="Exact Sundman (float64)")
            ax.annotate(
                f"{p['elapsed_ms']:.2f} ms\n{p['max_pos_err']:.1e}",
                xy=(p["elapsed_ms"], max(1e-17, p["max_pos_err"])),
                xytext=(12, 18), textcoords="offset points", fontsize=7.6, color=COLORS["exact"], fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=COLORS["exact"], lw=0.9),
            )
        # Exact Sundman mpmath cross(es)
        mp_pts = sorted([r for r in sub if r["method"] == "Exact Sundman (mpmath)"], key=lambda x: x["max_pos_err"], reverse=True)
        if mp_pts:
            xs = [p["elapsed_ms"] for p in mp_pts]
            ys = [p["max_pos_err"] for p in mp_pts]
            ax.scatter(xs, ys, color=COLORS["exact_mp"], marker="P", s=115, zorder=8, edgecolor="black", linewidth=0.5,
                       label="Exact Sundman (mpmath 35/50d)")
            for p in mp_pts:
                ax.annotate(p["param"], xy=(p["elapsed_ms"], p["max_pos_err"]),
                            xytext=(8, 4), textcoords="offset points", fontsize=7.4, color=COLORS["exact_mp"], fontweight="bold")

        ax.axhline(2.22e-16, color="#888888", linestyle=":", linewidth=0.95, label="IEEE-754 $\\varepsilon_{\\mathrm{mach}}$")
        ax.set_xlabel("Wall-clock runtime (ms, 41 output epochs)")
        ax.set_ylabel("Max position error $\\|\\mathbf{r} - \\mathbf{r}_{\\mathrm{ref}}\\|$")
        ax.set_title(f"Work–Precision: {case}")
        ax.set_ylim(1e-54, 2.5e2)

    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=4, frameon=True, bbox_to_anchor=(0.5, -0.015), fontsize=7.9)
    fig.tight_layout(rect=(0, 0.085, 1, 1), w_pad=2.2)
    _save(fig, "fig3_work_precision_pareto")


def make_fig4_near_parabolic(data: dict) -> None:
    rows = data["near_parabolic"]
    neg = [r for r in rows if r["sign"] == -1]
    pos = [r for r in rows if r["sign"] == 1]

    fig, axes = plt.subplots(1, 2, figsize=(10.6, 3.9))
    ax = axes[0]
    ax.loglog([r["abs_K"] for r in neg], [r["rel_err_C_naive"] for r in neg], color=COLORS["dop853"], linestyle="--", label="Naive $(1-\\cos(\\omega s))/(-K)$")
    ax.loglog([r["abs_K"] for r in neg], [r["rel_err_D_naive"] for r in neg], color=COLORS["y8"], linestyle="-.", label="Naive $(s - S_K)/(-K)$")
    ax.loglog([r["abs_K"] for r in neg], [r["rel_err_C_univ"] for r in neg], color=COLORS["rk45"], linestyle="-", linewidth=1.4, label="Entire series $C_K(s)$")
    ax.loglog([r["abs_K"] for r in neg], [r["rel_err_D_univ"] for r in neg], color=COLORS["exact_mp"], linestyle="-", linewidth=1.6, label="Entire series $D_K(s)$")
    ax.loglog([r["abs_K"] for r in neg], [r["orbit_rel_pos_err"] for r in neg], color=COLORS["exact"], linestyle="-", marker=".", markersize=3.8, linewidth=1.3, label="Full orbit rel. error ($t=5$)")
    ax.axvline(0.25 / 4.0, color="#666666", linestyle=":", linewidth=1.0, label="Switch $|K s^2| = 0.25$")
    ax.set_xlabel("Energy magnitude $|K|$ ($K < 0$, $s = 2$)")
    ax.set_ylabel("Relative error vs. 80-digit oracle")
    ax.set_title("(a) Elliptic-to-Parabolic Limit $K \\to 0^-$")
    ax.set_ylim(5e-18, 5e1)
    ax.legend(loc="upper right", frameon=True, framealpha=0.93, fontsize=6.9)

    ax = axes[1]
    ax.loglog([r["abs_K"] for r in pos], [r["rel_err_C_naive"] for r in pos], color=COLORS["dop853"], linestyle="--", label="Naive $(\\cosh(ks)-1)/K$")
    ax.loglog([r["abs_K"] for r in pos], [r["rel_err_D_naive"] for r in pos], color=COLORS["y8"], linestyle="-.", label="Naive $(S_K - s)/K$")
    ax.loglog([r["abs_K"] for r in pos], [r["rel_err_C_univ"] for r in pos], color=COLORS["rk45"], linestyle="-", linewidth=1.4, label="Entire series $C_K(s)$")
    ax.loglog([r["abs_K"] for r in pos], [r["rel_err_D_univ"] for r in pos], color=COLORS["exact_mp"], linestyle="-", linewidth=1.6, label="Entire series $D_K(s)$")
    ax.loglog([r["abs_K"] for r in pos], [r["orbit_rel_pos_err"] for r in pos], color=COLORS["exact"], linestyle="-", marker=".", markersize=3.8, linewidth=1.3, label="Full orbit rel. error ($t=5$)")
    ax.axvline(0.25 / 4.0, color="#666666", linestyle=":", linewidth=1.0, label="Switch $|K s^2| = 0.25$")
    ax.set_xlabel("Energy magnitude $|K|$ ($K > 0$, $s = 2$)")
    ax.set_ylabel("Relative error vs. 80-digit oracle")
    ax.set_title("(b) Hyperbolic-to-Parabolic Limit $K \\to 0^+$ (Theorem A24)")
    ax.set_ylim(5e-18, 5e1)
    ax.legend(loc="upper right", frameon=True, framealpha=0.93, fontsize=6.9)

    fig.tight_layout(w_pad=2.2)
    _save(fig, "fig4_near_parabolic_stability")


def make_fig5_collision_asymptotic(data: dict) -> None:
    arows = data["collision"]["asymptotic"]
    drows = data["collision"]["dop853_vs_exact"]
    dts = np.array([r["dt_to_collision"] for r in arows])
    rhos = np.array([r["rho"] for r in arows])
    devs = np.array([r["rel_dev_from_asymptotic"] for r in arows])
    target = arows[0]["target"]

    fig, axes = plt.subplots(1, 2, figsize=(10.6, 3.95))

    ax = axes[0]
    ax.loglog(dts, rhos, color=COLORS["exact"], linewidth=2.0, label="Exact $\\varrho(t)$ (90-digit)")
    ax.loglog(dts, target * dts ** (2.0 / 3.0), color=COLORS["dop853"], linestyle="--", linewidth=1.5,
              label="$(9\\mu/2)^{1/3} |t - t_c|^{2/3}$")
    ax.invert_xaxis()
    ax.set_xlabel("Time remaining to collision $|t_c - t|$ (decreasing $\\to$)")
    ax.set_ylabel("Radial distance $\\varrho(t)$")
    ax.set_title("(a) Collision Power Law $\\varrho \\propto |t_c - t|^{2/3}$ (A28)")
    ax.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.8)

    ax = axes[1]
    ax.loglog(dts, devs, color=COLORS["exact_mp"], linewidth=1.9, label="90-digit $|\\varrho/|\\Delta t|^{2/3} - (9\\mu/2)^{1/3}| / (9\\mu/2)^{1/3}$")
    # Overlay float64 vs DOP853 accuracy approaching collision
    dd = np.array([r["dt_to_collision"] for r in drows])
    ax.loglog(dd, np.maximum(1e-17, [r["dop853_rel_err"] for r in drows]),
              color=COLORS["dop853"], marker="s", markersize=5.0, linestyle="--", label="DOP853 ($10^{-13}$) rel. $\\varrho$ error")
    ax.loglog(dd, np.maximum(1e-17, [r["exact_f64_rel_err"] for r in drows]),
              color=COLORS["exact"], marker="o", markersize=4.8, linestyle="-", label="Exact Sundman (float64) rel. $\\varrho$ error")
    ax.invert_xaxis()
    ax.set_xlabel("Time remaining to collision $|t_c - t|$ (decreasing $\\to$)")
    ax.set_ylabel("Relative deviation / error")
    ax.set_title("(b) Asymptotic Convergence & Near-Singularity Accuracy")
    ax.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=6.9)

    fig.tight_layout(w_pad=2.2)
    _save(fig, "fig5_collision_asymptotic")


def make_fig6_derivatives_and_taylor(data: dict) -> None:
    drows = data["derivatives_and_taylor"]["derivatives"]
    trows = data["derivatives_and_taylor"]["taylor"]
    ns = np.array([r["order_n"] for r in drows])

    fig, axes = plt.subplots(1, 2, figsize=(10.6, 3.95))

    ax = axes[0]
    ax.semilogy(ns, [r["float64_fd_rel_err"] for r in drows], color=COLORS["dop853"], marker="s", linestyle="--", label="Float64 central finite diff.")
    ax.semilogy(ns, [r["exact_f64_rel_err"] for r in drows], color=COLORS["exact"], marker="o", linestyle="-", linewidth=1.9, label="Exact $A_n\\mathbf{r}+B_n\\mathbf{v}$ (float64)")
    ax.semilogy(ns, [max(1e-22, r["exact_mp_vs_120d_fd"]) for r in drows], color=COLORS["exact_mp"], marker="D", linestyle=":", label="120d central FD ($h=10^{-6}$, $\\mathcal{O}(h^2)$ floor)")
    ax.set_xticks(ns)
    ax.set_xlabel("Physical derivative order $n$")
    ax.set_ylabel("Relative error $\\|\\mathbf{r}^{(n)} - \\mathbf{r}^{(n)}_{\\mathrm{ref}}\\| / \\|\\mathbf{r}^{(n)}_{\\mathrm{ref}}\\|$")
    ax.set_title("(a) All-Order Derivative Closure (Theorem C, $n=0\\ldots 10$)")
    ax.set_ylim(1e-23, 5e3)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.3)

    ax = axes[1]
    t_colors = {6: COLORS["rk4"], 10: COLORS["dop853_10"], 14: COLORS["dop853"], 18: COLORS["exact"]}
    t_markers = {6: "^", 10: "s", 14: "D", 18: "o"}
    for order in (6, 10, 14, 18):
        sub = sorted([r for r in trows if r["order"] == order], key=lambda x: x["h"])
        hs = [r["h"] for r in sub]
        errs = [r["pos_err"] for r in sub]
        ax.loglog(hs, errs, color=t_colors[order], marker=t_markers[order], label=f"Taylor order $p={order}$")
    ax.set_xlabel("Time step $h = 1 / N_{\\mathrm{steps}}$ (70-digit arithmetic)")
    ax.set_ylabel("Position error vs. 80-digit Sundman oracle")
    ax.set_title("(b) Cross-Check: Exact $(A_n, B_n)$ Taylor Integrator")
    ax.set_ylim(1e-66, 1e-2)
    ax.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.8)

    fig.tight_layout(w_pad=2.2)
    _save(fig, "fig6_derivatives_and_taylor")


def make_fig7_kernel_pole_landscape() -> None:
    fig, axes = plt.subplots(1, 2, figsize=(10.8, 4.15))

    # Panel A: Complex-plane magnitude |T(x)/dx| = |a + 1/x - b/x^2| vs Lambert W |1 + 1/w|
    ax = axes[0]
    r_vals = np.logspace(-2.0, 2.0, 500)
    # Along positive real axis for a = 0.5, b = 0.5 (e^2 = -4ab; take a = 0.5, b = -0.5 for real e^2 = 1)
    a_val, b_val = 0.5, -0.5
    lam_W = np.abs(1.0 + 1.0 / r_vals)
    kep_two_pole = np.abs(a_val + 1.0 / r_vals - b_val / (r_vals ** 2))
    ax.loglog(r_vals, lam_W, color=COLORS["exact_mp"], linestyle="--", linewidth=1.9,
              label="Lambert $W$: $|1 + w^{-1}|$ ($O(w^{-1})$ at $0$, $O(1)$ at $\\infty$)")
    ax.loglog(r_vals, kep_two_pole, color=COLORS["exact"], linewidth=2.1,
              label="Kepler kernel: $|a + x^{-1} - b x^{-2}|$ ($a=0.5, b=-0.5$)")
    ax.loglog(r_vals, 0.5 / (r_vals ** 2), color=COLORS["dop853"], linestyle=":", linewidth=1.2,
              label="Double pole $|b| x^{-2}$ as $x \\to 0$ (no simple pole!)")
    ax.annotate("Pole of order $\\geq 2$ at $x=0$\n(zero of order $m$: $\\mathrm{ord}\\,T = -m-1 \\leq -2$)",
                xy=(0.03, 0.5 / 0.03 ** 2), xytext=(0.06, 600), fontsize=7.3, color=COLORS["dop853"],
                arrowprops=dict(arrowstyle="->", color=COLORS["dop853"], lw=0.9))
    ax.annotate("Pole of order $\\geq 2$ at $x=\\infty$\n(pole of order $|m|$: $\\mathrm{ord}\\,T = m-1 \\leq -2$)",
                xy=(40.0, 0.52), xytext=(2.8, 0.08), fontsize=7.3, color=COLORS["exact"],
                arrowprops=dict(arrowstyle="->", color=COLORS["exact"], lw=0.9))
    ax.set_xlabel("Radial coordinate $|x|$ (or $|w|$)")
    ax.set_ylabel("Differential coefficient magnitude")
    ax.set_title("(a) Pole Structure: Lambert $W$ vs. Two-Pole Kernel (B13)")
    ax.set_ylim(0.03, 1.5e4)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=6.7)

    # Panel B: Complete (K, e^2) physical expressibility phase diagram (Theorem D + Exceptions)
    ax = axes[1]
    ax.axvspan(-2.2, 0.0, ymin=0.0, ymax=1.0, color="#DCEAF7", alpha=0.85)
    ax.axvspan(0.0, 2.2, ymin=0.0, ymax=1.0, color="#FCE6D4", alpha=0.85)
    # Unphysical region: for K < 0, e^2 = 1 + K h^2/mu^2 <= 1; for K > 0, e^2 >= 1
    ax.fill_between([-2.2, 0.0], [1.0, 1.0], [2.4, 2.4], color="#E8E8E8", hatch="///", edgecolor="#BBBBBB", linewidth=0.0, zorder=3)
    ax.fill_between([0.0, 2.2], [0.0, 0.0], [1.0, 1.0], color="#E8E8E8", hatch="///", edgecolor="#BBBBBB", linewidth=0.0, zorder=3)
    ax.fill_between([-2.2, 2.2], [-0.15, -0.15], [0.0, 0.0], color="#E8E8E8", hatch="///", edgecolor="#BBBBBB", linewidth=0.0, zorder=3)

    # Radial e^2 = 1 line (STILL obstructed for K != 0!)
    ax.plot([-2.15, -0.04], [1.0, 1.0], color="#882255", linewidth=2.6, zorder=5, label="Radial $h=0,\\ e^2=1,\\ K\\neq 0$ (obstructed)")
    ax.plot([0.04, 2.15], [1.0, 1.0], color="#882255", linewidth=2.6, zorder=5)

    # Exact closed-form exceptions!
    ax.plot([-2.15, -0.04], [0.0, 0.0], color="#009E73", linewidth=3.4, zorder=6, label="Circular $e^2=0$ ($a=b=0$; elementary, A25)")
    ax.scatter([0.0], [1.0], color="#E69F00", edgecolor="black", s=130, zorder=7, label="Parabolic $K=0, e^2=1$ (Cardano cubic, A23)")

    ax.text(-1.12, 0.48, "Elliptic ($K<0,\\ 0<e^2<1$)\nobstructed (Theorem D)\n$ab = -e^2/4 \\neq 0$",
            ha="center", va="center", fontsize=8.0, color="#004C78", fontweight="bold")
    ax.text(1.12, 1.68, "Hyperbolic ($K>0,\\ e^2>1$)\nobstructed (Theorem D)\n$ab = -e^2/4 \\neq 0$",
            ha="center", va="center", fontsize=8.0, color="#8C3800", fontweight="bold")
    ax.text(-1.12, 1.72, "Unphysical ($h^2 < 0$)", ha="center", va="center", fontsize=7.6, color="#666666", style="italic")
    ax.text(1.12, 0.45, "Unphysical ($h^2 < 0$)", ha="center", va="center", fontsize=7.6, color="#666666", style="italic")

    ax.axvline(0.0, color="#333333", linestyle=":", linewidth=0.9, zorder=4)
    ax.set_xlim(-2.2, 2.2)
    ax.set_ylim(-0.12, 2.35)
    ax.set_xlabel("Specific energy constant $K = \\|\\mathbf{v}_0\\|^2 - 2\\mu/R$")
    ax.set_ylabel("Eccentricity squared $e^2 = 1 + K h^2 / \\mu^2$")
    ax.set_title("(b) Complete Two-Body Expressibility Phase Diagram")
    ax.legend(loc="upper left", bbox_to_anchor=(0.01, 0.99), frameon=True, framealpha=0.94, fontsize=6.5)

    fig.tight_layout(w_pad=2.2)
    _save(fig, "fig7_kernel_pole_landscape")


def main() -> None:
    data = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
    print("Generating 7 publication-grade figures...")
    make_fig1_orbits_and_regimes()
    make_fig2_long_term_drift(data)
    make_fig3_work_precision(data)
    make_fig4_near_parabolic(data)
    make_fig5_collision_asymptotic(data)
    make_fig6_derivatives_and_taylor(data)
    make_fig7_kernel_pole_landscape()
    print(f"All figures written to {FIG_DIR}")


if __name__ == "__main__":
    main()
