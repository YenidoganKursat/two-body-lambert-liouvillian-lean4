"""Render the README hero image: one universal formula, every Kepler orbit.

Usage: python docs/make_hero.py   (requires the twobody-exact package and matplotlib)
"""
from __future__ import annotations

import math
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import TwoSlopeNorm

from twobody_exact import CollisionError, TwoBodyOrbit

OUT = Path(__file__).resolve().parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)

MU = 1.0
R0 = np.array([1.0, 0.0])
GRAY = "#8b949e"  # readable on both light and dark GitHub themes


def trajectory(v0, t_max=14.0, n=1500):
    orb = TwoBodyOrbit(R0, v0, mu=MU)
    lo, hi = orb.t_bounds
    ts = np.linspace(max(-t_max, lo * 0.999 if math.isfinite(lo) else -t_max),
                     min(t_max, hi * 0.999 if math.isfinite(hi) else t_max), n)
    pts = []
    for t in ts:
        try:
            pts.append(orb.at(float(t)).r)
        except CollisionError:
            continue
    return orb.K, np.array(pts)


def main() -> None:
    speeds = np.concatenate([np.linspace(0.55, 1.38, 9), [math.sqrt(2.0)], np.linspace(1.48, 2.2, 6)])
    fig = plt.figure(figsize=(8.0, 5.4), dpi=200)
    ax = fig.add_axes([0, 0, 1, 1])
    fig.patch.set_alpha(0.0)
    ax.set_facecolor("none")
    norm = TwoSlopeNorm(vmin=-1.7, vcenter=0.0, vmax=2.8)
    cmap = plt.get_cmap("coolwarm")
    for v in speeds:
        K, xy = trajectory(np.array([0.0, v]))
        mask = (xy[:, 0] > -3.45) & (xy[:, 0] < 2.45) & (np.abs(xy[:, 1]) < 2.05)
        xy = np.where(mask[:, None], xy, np.nan)
        lw = 2.2 if abs(K) < 1e-12 else 1.3
        color = "#2da44e" if abs(K) < 1e-12 else cmap(norm(K))
        ax.plot(xy[:, 0], xy[:, 1], color=color, lw=lw, solid_capstyle="round")
    # radial infall (h = 0): rectilinear, ends at the collision
    _, xy = trajectory(np.array([-0.35, 0.0]))
    ax.plot(xy[:, 0], xy[:, 1] + 0.0, color="#bf8700", lw=2.2)
    ax.scatter([0], [0], s=60, color=GRAY, zorder=5)
    ax.scatter([R0[0]], [R0[1]], s=36, marker="D", color=GRAY, zorder=5)
    ax.text(-3.3, -1.92, "K < 0   elliptic", color=cmap(norm(-1.2)), fontsize=12, fontweight="bold")
    ax.text(-0.95, 1.78, "K = 0   parabolic", color="#2da44e", fontsize=12, fontweight="bold", ha="right")
    ax.text(1.25, 1.78, "K > 0   hyperbolic", color=cmap(norm(2.0)), fontsize=12, fontweight="bold")
    ax.annotate("h = 0   radial", xy=(0.55, 0.0), xytext=(1.3, -0.75), color="#bf8700", fontsize=12,
                fontweight="bold", arrowprops=dict(arrowstyle="-", color="#bf8700", lw=1.2))
    ax.set_xlim(-3.45, 2.95)
    ax.set_ylim(-2.1, 2.1)
    ax.set_aspect("equal")
    ax.axis("off")
    fig.savefig(OUT / "hero_orbits.png", transparent=True)
    print("wrote", OUT / "hero_orbits.png")


if __name__ == "__main__":
    main()
