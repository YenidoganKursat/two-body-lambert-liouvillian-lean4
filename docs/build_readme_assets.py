"""Build every image used by README.md, in a light and a dark variant.

Usage (from the repository root):
    python docs/build_readme_assets.py

Requires: pdflatex + pdftocairo (TeX Live / poppler), matplotlib, numpy, and the
twobody-exact package (pip install -e ./python). Outputs go to docs/figures/readme/.
"""
from __future__ import annotations

import json
import math
import shutil
import subprocess
import tempfile
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib import font_manager  # noqa: E402
from matplotlib.collections import LineCollection  # noqa: E402
from matplotlib.patches import Rectangle  # noqa: E402

from twobody_exact import TwoBodyOrbit  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
ASSETS = ROOT / "docs" / "readme_assets"
OUT = ROOT / "docs" / "figures" / "readme"
OUT.mkdir(parents=True, exist_ok=True)

# GitHub Primer palette (light / dark), shared with docs/readme_assets/theme.tex
THEMES = {
    "light": dict(fg="#1F2328", muted="#59636E", rule="#D1D9E0", panel="#F6F8FA", accent="#0969DA",
                  ell="#2F6FDE", par="#1A7F37", hyp="#CF222E", rad="#9A6700", bg="#FFFFFF"),
    "dark": dict(fg="#E6EDF3", muted="#9198A1", rule="#30363D", panel="#161B22", accent="#4493F8",
                 ell="#6CA4F8", par="#3FB950", hyp="#F47067", rad="#D4A72C", bg="#0D1117"),
}

LM_DIR = Path("/usr/share/texmf/fonts/opentype/public/lm")
for f in ("lmsans10-regular.otf", "lmsans10-bold.otf", "lmroman10-regular.otf"):
    if (LM_DIR / f).exists():
        font_manager.fontManager.addfont(str(LM_DIR / f))
plt.rcParams.update({
    "font.family": "Latin Modern Sans",
    "mathtext.fontset": "cm",
    "axes.unicode_minus": False,
})


# ---------------------------------------------------------------------------
# LaTeX cards (equations, proof architecture)
# ---------------------------------------------------------------------------
def build_tex(name: str) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        for theme in THEMES:
            pre = r"\def\isdark{1}" if theme == "dark" else ""
            job = f"{name}_{theme}"
            subprocess.run(
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"-output-directory={tmp}",
                 f"-jobname={job}", pre + r"\input{" + name + ".tex}"],
                cwd=ASSETS, check=True, stdout=subprocess.DEVNULL,
            )
            subprocess.run(["pdftocairo", "-png", "-singlefile", "-r", "300", "-transp",
                            str(Path(tmp) / f"{job}.pdf"), str(OUT / job)], check=True)
            print("wrote", OUT / f"{job}.png")


# ---------------------------------------------------------------------------
# Hero: one formula, every orbit
# ---------------------------------------------------------------------------
XLIM, YLIM = (-2.30, 2.25), (-1.80, 1.80)


def _orbit_xy(v0, t_lo, t_hi, n=2400):
    orb = TwoBodyOrbit([1.0, 0.0], v0, mu=1.0)
    lo, hi = orb.t_bounds
    t_lo = max(t_lo, lo + 1e-6) if math.isfinite(lo) else t_lo
    t_hi = min(t_hi, hi - 1e-6) if math.isfinite(hi) else t_hi
    return np.array([orb.at(float(t)).r for t in np.linspace(t_lo, t_hi, n)]), orb


def _faded(ax, xy, color, lw, fade=0.35):
    """Draw an open curve whose opacity fades out towards the frame boundary."""
    inside = (xy[:, 0] > XLIM[0]) & (xy[:, 0] < XLIM[1]) & (xy[:, 1] > YLIM[0]) & (xy[:, 1] < YLIM[1])
    xy = xy[inside]
    d = np.minimum.reduce([xy[:, 0] - XLIM[0], XLIM[1] - xy[:, 0], xy[:, 1] - YLIM[0], YLIM[1] - xy[:, 1]])
    alpha = np.clip(d / fade, 0.0, 1.0) ** 1.5
    segs = np.stack([xy[:-1], xy[1:]], axis=1)
    rgba = np.array([matplotlib.colors.to_rgba(color, a) for a in 0.5 * (alpha[:-1] + alpha[1:])])
    ax.add_collection(LineCollection(segs, colors=rgba, linewidths=lw, capstyle="round"))


def hero(theme: str) -> None:
    c = THEMES[theme]
    fig = plt.figure(figsize=(7.0, 5.54), dpi=286)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(*XLIM)
    ax.set_ylim(*YLIM)
    ax.set_aspect("equal")
    ax.axis("off")

    ell_cmap = matplotlib.colors.LinearSegmentedColormap.from_list("e", [c["ell"], c["muted"]])
    speeds = [0.56, 0.68, 0.80, 0.90, 1.0, 1.07, 1.13]
    for i, v in enumerate(speeds):
        xy, orb = _orbit_xy([0.0, v], 0.0, 1.0)
        period = 2 * math.pi * (1.0 / (-orb.K)) ** 1.5
        xy, _ = _orbit_xy([0.0, v], 0.0, period, n=1600)
        col = c["accent"] if v == 1.0 else ell_cmap(i / (len(speeds) - 1) * 0.55)
        ax.plot(xy[:, 0], xy[:, 1], color=col, lw=2.4 if v == 1.0 else 1.35, alpha=1.0 if v == 1.0 else 0.9)
    xy, _ = _orbit_xy([0.0, math.sqrt(2.0)], -9.0, 9.0)
    _faded(ax, xy, c["par"], 2.6)
    for v in (1.62, 1.88, 2.25):
        xy, _ = _orbit_xy([0.0, v], -6.0, 6.0)
        _faded(ax, xy, c["hyp"], 1.5)
    xy, _ = _orbit_xy([-0.42, 0.0], 0.0, 5.0)
    ax.plot(xy[:, 0], xy[:, 1], color=c["rad"], lw=2.6, solid_capstyle="round")

    ax.scatter([0], [0], s=170, color=c["fg"], zorder=6)
    ax.scatter([0], [0], s=900, color=c["fg"], alpha=0.10, zorder=5, linewidths=0)
    ax.scatter([1.0], [0.0], s=60, marker="D", color=c["bg"], edgecolors=c["fg"], linewidths=1.6, zorder=7)
    ax.annotate(r"$\mathbf{r}_0$", (1.0, 0.0), xytext=(1.10, 0.12), color=c["fg"], fontsize=17)

    kw = dict(fontsize=15, fontweight="bold")
    sub = dict(color=c["muted"], fontsize=14, va="top")
    ax.text(-2.15, -1.40, "elliptic", color=c["ell"], **kw)
    ax.text(-2.15, -1.50, r"$K<0$", **sub)
    ax.annotate("circular", xy=(-0.94, 0.34), xytext=(-2.15, 0.62), color=c["accent"], fontsize=15,
                fontweight="bold", arrowprops=dict(arrowstyle="-", color=c["accent"], lw=1.2, shrinkA=2, shrinkB=1))
    ax.text(-2.15, 0.52, r"$e=0$", **sub)
    ax.text(-0.10, 1.60, "parabolic", color=c["par"], ha="right", **kw)
    ax.text(-0.10, 1.50, r"$K=0$", ha="right", **sub)
    ax.text(1.02, 1.60, "hyperbolic", color=c["hyp"], **kw)
    ax.text(1.02, 1.50, r"$K>0$", **sub)
    ax.annotate("radial", xy=(0.62, 0.0), xytext=(1.30, -0.55), color=c["rad"], fontsize=15,
                fontweight="bold", arrowprops=dict(arrowstyle="-", color=c["rad"], lw=1.2, shrinkA=2, shrinkB=2))
    ax.text(1.30, -0.65, r"$h=0$", **sub)
    fig.savefig(OUT / f"hero_{theme}.png", transparent=True)
    plt.close(fig)
    print("wrote", OUT / f"hero_{theme}.png")


# ---------------------------------------------------------------------------
# Where closed forms exist: the (K, e^2) plane
# ---------------------------------------------------------------------------
def phase(theme: str) -> None:
    c = THEMES[theme]
    fig, ax = plt.subplots(figsize=(8.4, 4.6), dpi=275)
    fig.patch.set_alpha(0.0)
    ax.set_facecolor("none")
    kmin, kmax, emax = -2.0, 2.0, 2.0
    # unphysical regions (h^2 < 0)
    for x0, y0, w, h in ((kmin, 1.0, -kmin, emax - 1.0), (0.0, 0.0, kmax, 1.0)):
        ax.add_patch(Rectangle((x0, y0), w, h, facecolor="none", edgecolor=c["rule"], hatch="///", lw=0))
    ax.add_patch(Rectangle((kmin, 0.0), -kmin, 1.0, facecolor=c["ell"], alpha=0.13, lw=0))
    ax.add_patch(Rectangle((0.0, 1.0), kmax, emax - 1.0, facecolor=c["hyp"], alpha=0.12, lw=0))
    ax.plot([kmin, -0.02], [1, 1], color=c["rad"], lw=3.2, solid_capstyle="butt")
    ax.plot([0.02, kmax], [1, 1], color=c["rad"], lw=3.2, solid_capstyle="butt")
    ax.plot([kmin, -0.0], [0, 0], color=c["par"], lw=5.0, solid_capstyle="butt", clip_on=False)
    ax.scatter([0], [1], s=170, color=c["par"], edgecolors=c["bg"], linewidths=2.0, zorder=5)

    big = dict(fontsize=16, fontweight="bold", ha="center")
    small = dict(fontsize=13, ha="center", color=c["fg"])
    ax.text(-1.0, 0.56, "elliptic", color=c["ell"], **big)
    ax.text(-1.0, 0.40, "no finite Lambert–Liouvillian\nformula (Theorem D)", va="top", **small)
    ax.text(1.0, 1.56, "hyperbolic", color=c["hyp"], **big)
    ax.text(1.0, 1.40, "no finite Lambert–Liouvillian\nformula (Theorem D)", va="top", **small)
    ax.text(-1.0, 1.08, "radial  h = 0:  obstructed too", color=c["rad"], fontsize=13, fontweight="bold", ha="center")
    ax.text(-1.0, 0.07, "circular  e = 0:  elementary (cos, sin)", color=c["par"], fontsize=13, fontweight="bold", ha="center")
    ax.annotate("parabolic  K = 0:\nalgebraic (Cardano)", xy=(0, 1), xytext=(0.42, 0.55), color=c["par"],
                fontsize=13, fontweight="bold", ha="left",
                arrowprops=dict(arrowstyle="-", color=c["par"], lw=1.3, shrinkA=0, shrinkB=7))
    ax.text(-1.0, 1.55, "unphysical", color=c["muted"], fontsize=12, ha="center", style="italic")
    ax.text(1.0, 0.25, "unphysical", color=c["muted"], fontsize=12, ha="center", style="italic")

    ax.set_xlim(kmin, kmax)
    ax.set_ylim(-0.04, emax)
    ax.set_xticks([-2, -1, 0, 1, 2])
    ax.set_yticks([0, 0.5, 1, 1.5, 2])
    ax.set_xlabel(r"energy constant   $K = \|\mathbf{v}_0\|^2 - 2\mu/R$", color=c["fg"], fontsize=14, labelpad=8)
    ax.set_ylabel(r"$e^2 = 1 + K h^2/\mu^2$", color=c["fg"], fontsize=14, labelpad=8)
    ax.tick_params(colors=c["muted"], labelsize=12)
    for s in ax.spines.values():
        s.set_color(c["rule"])
    ax.axvline(0, color=c["rule"], lw=0.8, zorder=0)
    fig.tight_layout()
    fig.savefig(OUT / f"phase_{theme}.png", transparent=True)
    plt.close(fig)
    print("wrote", OUT / f"phase_{theme}.png")


# ---------------------------------------------------------------------------
# Accuracy across regimes (from benchmarks/results/benchmark_results.json)
# ---------------------------------------------------------------------------
REGIMES = [
    ("Circular (e=0)", "circular"),
    ("Elliptic (e=0.5)", r"elliptic  $e=0.5$"),
    ("High-e Elliptic (e=0.95)", r"elliptic  $e=0.95$"),
    ("Parabolic (K=0, A23)", r"parabolic  $K=0$"),
    ("Near-Parabolic (K=-1e-9)", r"near-parabolic  $K=-10^{-9}$"),
    ("Hyperbolic (e=1.6)", r"hyperbolic  $e=1.6$"),
    ("Radial Collision (e=1, h=0)", r"radial  $h=0$, near collision"),
]
METHODS = [
    ("Exact Sundman (float64)", "this work (universal, float64)", "accent"),
    ("DOP853 (1e-13/1e-15)", "DOP853  rtol 1e-13", "muted"),
    ("Radau (1e-12/1e-14)", "Radau  rtol 1e-12", "rad"),
    ("RK45 (1e-12/1e-14)", "RK45  rtol 1e-12", "hyp"),
]


def accuracy(theme: str) -> None:
    c = THEMES[theme]
    data = json.loads((ROOT / "benchmarks" / "results" / "benchmark_results.json").read_text())
    rows = {(r["regime"], r["method"]): r for r in data["regime_summary"]}
    fig, ax = plt.subplots(figsize=(8.6, 5.4), dpi=270)
    fig.patch.set_alpha(0.0)
    ax.set_facecolor("none")
    h = 0.19
    y = np.arange(len(REGIMES))[::-1]
    for j, (key, label, col) in enumerate(METHODS):
        vals = [rows[(reg, key)]["max_pos_err"] for reg, _ in REGIMES]
        ax.barh(y + (1.5 - j) * h, vals, height=h * 0.92, color=c[col], label=label, left=1e-17,
                alpha=1.0 if j == 0 else 0.85)
    for yi, (reg, _) in zip(y, REGIMES):
        u = rows[(reg, METHODS[0][0])]
        d = rows[(reg, METHODS[1][0])]
        ax.text(4e-8, yi + 0.07, f"{d['max_pos_err'] / u['max_pos_err']:,.0f}× more accurate",
                color=c["fg"], fontsize=11.5, va="center", fontweight="bold")
        ax.text(4e-8, yi - 0.27, f"{d['elapsed_ms'] / u['elapsed_ms']:,.0f}× faster than DOP853",
                color=c["muted"], fontsize=10.5, va="center")
    ax.set_xscale("log")
    ax.set_xlim(1e-17, 1e-1)
    ax.set_yticks(y)
    ax.set_yticklabels([lab for _, lab in REGIMES], color=c["fg"], fontsize=12.5)
    ax.set_xlabel("maximum position error against an 80-digit reference  (lower is better)", color=c["fg"], fontsize=12.5)
    ax.tick_params(axis="x", colors=c["muted"], labelsize=11)
    ax.tick_params(axis="y", length=0)
    for s in ("top", "right", "left"):
        ax.spines[s].set_visible(False)
    ax.spines["bottom"].set_color(c["rule"])
    ax.spines["bottom"].set_bounds(1e-17, 1e-8)
    ax.grid(axis="x", color=c["rule"], lw=0.6, alpha=0.7)
    ax.set_axisbelow(True)
    ax.set_xticks([1e-16, 1e-14, 1e-12, 1e-10, 1e-8])
    leg = ax.legend(loc="upper center", bbox_to_anchor=(0.42, 1.12), ncol=4, frameon=False, fontsize=11.5,
                    handlelength=1.2, columnspacing=1.4)
    for t in leg.get_texts():
        t.set_color(c["fg"])
    fig.tight_layout()
    fig.savefig(OUT / f"accuracy_{theme}.png", transparent=True)
    plt.close(fig)
    print("wrote", OUT / f"accuracy_{theme}.png")


def main() -> None:
    if shutil.which("pdflatex") and shutil.which("pdftocairo"):
        build_tex("equations")
        build_tex("architecture")
    else:
        print("pdflatex/pdftocairo not found: skipping LaTeX cards")
    for theme in THEMES:
        hero(theme)
        phase(theme)
        accuracy(theme)


if __name__ == "__main__":
    main()
