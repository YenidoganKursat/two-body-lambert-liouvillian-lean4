# Two-Body Problem: Exact Universal Solution & Lambert–Liouvillian Non-Expressibility (Lean 4)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.0-12355B.svg)](https://lean-lang.org/)
[![Sorry Count](https://img.shields.io/badge/sorry%20%2F%20admit-0-0E6B5E.svg)](PROOF_STATUS.md)
[![Axioms](https://img.shields.io/badge/axioms-58%2F58%20standard-0E6B5E.svg)](AxiomAudit.lean)
[![Python Tests](https://img.shields.io/badge/pytest-89%2F89%20passing-12355B.svg)](python/tests/test_twobody_exact.py)
[![License: MIT](https://img.shields.io/badge/License-MIT-8C4A00.svg)](LICENSE)

> **Independent Research Monograph & Verified Artifact** — Sole Author: **Kürşat Yenidoğan** (`yenidogankursat@gmail.com`), December 2026.  
> Developed with the joint technical assistance of **Gemini** and **GPT**; every mathematical theorem is independently kernel-verified by **Lean 4 (`v4.33.0`)** under standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

📄 **[Download / Read the Full Monograph PDF (`paper/TwoBody_Lambert_Liouvillian_Monograph.pdf`)](paper/TwoBody_Lambert_Liouvillian_Monograph.pdf)**  
📋 **[Full Verification Matrix (`PROOF_STATUS.md`)](PROOF_STATUS.md)** · **[3-Round Adversarial Audit Log (`AUDIT_LOG.md`)](AUDIT_LOG.md)**

---

## Overview (English)

This repository delivers a complete, self-contained, **unconditionally machine-verified** study of the Newtonian gravitational two-body problem $\mathbf{r}''(t) = -\mu \mathbf{r}(t) / \|\mathbf{r}(t)\|^3$:

1. **Main Theorem A** *(classical astrodynamics, unified & formalized)*: Division-by-$K$-free universal exact parametric solution $\mathbf{r}(t), \mathbf{v}(t), \mathbf{a}(t)$ via entire Stumpff-type functions $S_K, C_K, D_K$ and Sundman clock $F(s) = R S_K(s) + p C_K(s) + \mu D_K(s) = t - t_0$, including Green-function uniqueness & maximality, full **$C^\omega$ real-analyticity**, exact zero-energy **Cardano cubic** (`A23`), full **bivariate real-analytic implicit function theorem** across $K = 0$ (`A24`), circular orbit (`A25`), global bijection for $h^2 > 0$ (`A27`), radial collision power law $\varrho / |t - t_c|^{2/3} \to (9\mu/2)^{1/3}$ (`A28`), and absolute two-body positions (`A29`).
2. **Main Theorem B** *(core differential-algebraic obstruction, **unconditional**)*: In any characteristic-zero differential field $(\Omega, D)$ with constants $C = \ker D$, for $a, b \in C \setminus \{0\}$, any solution of the two-pole kernel ODE $Dx = x^2/(ax^2 + x - b)$ (equivalent to inverting $y = ax + b/x + \log x$) is **transcendental** over **every arbitrary finite tower** built from algebraic extensions (`Alg`), primitives (`Prim`), exponentials of integrals (`ExpInt`), standard **Lambert $W$**, and **Wright $\omega$** (`LambertLike`, $Dg = c\,g/(1+g)$). Local uniformization (`B11`) is proved **unconditionally** via Dedekind integral closure, DVR localization, and formal power-series embeddings — zero external algebraic-geometry axioms! Includes explicit syntax tree `LLWExpr`, holomorphic germ embedding `holoTaylor`, and sharp counterexamples (`b=0`, `a=0`, `a=b=0`, plus obstructed coalesced locus `1+4ab=0`).
3. **Main Theorem C** *(classical recurrence, formalized)*: All-order physical derivative closure $\mathbf{r}^{(n)}(t) = A_n(\mu, K, u, P)\,\mathbf{r}(t) + B_n(\mu, K, u, P)\,\mathbf{v}(t)$ with $A_n, B_n \in \mathbb{Z}[\mu, K, u, P]$, verified explicitly for $n = 0 \dots 6$, jerk, and snap.
4. **Main Theorem D** *(physical 3D non-expressibility)*: Whenever $K \neq 0$ and $e^2 = 1 + K h^2/\mu^2 \neq 0$ (elliptic non-circular, hyperbolic, **and** nonzero-energy radial collision $h^2=0, e^2=1$!), $ab = -e^2/4 \neq 0$. Expanding around any collision-free epoch $t_\ast$ inside $(\mathbb{C}(\!(X)\!), \partial_X)$, $\varrho(t)$ is transcendental over every finite Lambert–Liouvillian tower, and the three components of $\mathbf{r}(t)$, $\mathbf{v}(t)$, or $\mathbf{a}(t)$ cannot **simultaneously** lie in finite towers *(note: single components such as $r_2 \equiv 0$ in a planar orbit can trivially be constant — see Caveat T27)*.

### Scientific Honesty & Non-Claims
- Theorems A and C are **classical** results (Sundman, Stumpff, Goodyear, Battin) unified and formally verified — not claimed as discoveries.
- Theorems B and D exclude **finite univariate** towers over `Alg`, `Prim`, `ExpInt`, standard Lambert $W$, and Wright $\omega$. They do **not** contradict infinite Kapteyn/Lagrange series, definite parametric contour integrals (Siewert–Burniston 1972; Philcox–Goodman–Slepian 2021), or generalized multi-parameter Lambert / $B_\kappa$ hyperfunctions.
- Numerical benchmarks in `benchmarks/` are purely empirical checks and **never** substitutes for the Lean 4 kernel proofs.

---

## Kısa Özet (Türkçe)

Bu depo, klasik Newton iki-cisim probleminin ($\mathbf{r}'' = -\mu \mathbf{r}/\|\mathbf{r}\|^3$) hem **$K$'ye bölme yapmayan tam evrensel Sundman çözümünü** (Ana Teorem A, tam $C^\omega$ analitiklik, $K=0$ Cardano kübik tersi, $K=0$ etrafında iki değişkenli analitik kapalı fonksiyon teoremi `A24` ve çarpışma asimptotiği `A28`) ve **tüm mertebeden fiziksel türev kapanışını** (Ana Teorem C, $A_n, B_n \in \mathbb{Z}[\mu, K, u, P]$), hem de **sonlu Lambert–Liouvillian kuleleri üzerinde ifade edilemezlik ispatını** (Ana Teorem B ve D) **Lean 4 (`v4.33.0`)** çekirdeğiyle koşulsuz doğrulamalı (`7.717` satır, `0 sorry`, `0` uyarı, `58/58` standart aksiyom) olarak sunmaktadır.

$K \neq 0$ ve $e^2 \neq 0$ olan tüm fiziksel yörüngelerde (eliptik, hiperbolik ve sıfır-dışı enerjili radyal çarpışma $e=1$ dahil!), saat denklemi $y = aH + b/H + \log H$ ($ab = -e^2/4 \neq 0$) iki-kutuplu çekirdeğine indirgenir; $\varrho(t)$ ile eşzamanlı olarak $\mathbf{r}(t), \mathbf{v}(t), \mathbf{a}(t)$ vektörlerinin üç bileşeni cebirsel kökler, integraller, üsteller, standart Lambert $W$ ve Wright $\omega$ ile kurulan hiçbir **sonlu** kulede yer alamaz. Depoda ayrıca Türkçe özet içeren tam yayın kalitesinde **[PDF monografi](paper/TwoBody_Lambert_Liouvillian_Monograph.pdf)**, sade arayüzlü **`twobody-exact` Python paketi** (`89/89` test) ve **80 basamaklı `mpmath` referansına karşı yüksek hassasiyetli nümerik integratör kıyaslamaları** (`DOP853`, `Radau`, `RK45`, Yoshida-6/8, `RK4`, Taylor-$p$) yer almaktadır.

---

## Minimal Python API (`twobody-exact`)

```python
from twobody_exact import solve_two_body

res = solve_two_body(
    r0=[1.0, 0.0, 0.0],
    v0=[0.0, 1.2, 0.0],
    t=2.5,
    mu=1.0,
)
print(res.regime, res.eccentricity, res.K)
print("r(t) =", res.r, "v(t) =", res.v, "a(t) =", res.a)
print("jerk =", res.derivative(3), "snap =", res.derivative(4))
```

Array epochs, reusable `TwoBodyOrbit` objects, arbitrary-precision `orb.at_mp(t, dps=80)`, exact sparse polynomial derivation `derivative_polynomials(n)`, and absolute two-body motion `solve_absolute_two_body(...)` are demonstrated in [`examples/`](examples/).

---

## Highlight Figures (Benchmarks vs. 80-Digit `mpmath` Oracle)

| 100-Orbit Secular Drift ($e = 0.75$) | Work–Precision Pareto ($e = 0.5$ & $e = 0.95$) |
| :---: | :---: |
| ![100-Orbit Drift](benchmarks/figures/fig2_long_term_drift.png) | ![Work-Precision Pareto](benchmarks/figures/fig3_work_precision_pareto.png) |

| Near-Parabolic $K \to 0^\pm$ Stability (Theorem A24) | Two-Pole Kernel & $(K, e^2)$ Phase Diagram |
| :---: | :---: |
| ![Near-Parabolic Stability](benchmarks/figures/fig4_near_parabolic_stability.png) | ![Phase Diagram](benchmarks/figures/fig7_kernel_pole_landscape.png) |

All 7 figures (`.pdf` + 300 DPI `.png`) live in [`benchmarks/figures/`](benchmarks/figures/), produced deterministically from [`benchmarks/results/benchmark_results.json`](benchmarks/results/benchmark_results.json) (e.g., on `e = 0.5` over 20 orbits, float64 exact Sundman runs in **0.81 ms** with max error **5.32e-14**, while 50-digit `mpmath` Sundman achieves **1.31e-51** in **37.9 ms** — faster than `DOP853` at `rtol=1e-8`!).

---

## Repository Layout

```text
.
├── TwoBodyProof/                     # Lean 4.33 + mathlib4 formalization (14 modules)
│   ├── Algebra/                      # Derivation, AlgebraicExtension, RelativeDerivation,
│   │                                 # LaurentLocal, Uniformization (B11), PoleObstruction, Tower (Thm B)
│   ├── Analysis/                     # ExpressionTower (B20–B23, LLWExpr, holoTaylor)
│   └── Mechanics/                    # Identities, UniversalFunctions, ExactSolution (Thm A),
│                                     # DerivativeClosure (Thm C), Exceptions (A23–A29, C^ω),
│                                     # NonExpressibility (Thm D)
├── TwoBodyProof.lean                 # Top-level library import
├── AxiomAudit.lean                   # 58 #print axioms checks
├── lakefile.lean / lean-toolchain    # Pinned Lean v4.33.0 & mathlib4 (db584cd6d46c)
├── python/                           # Installable `twobody-exact` package + 89 pytest tests
├── examples/                         # quickstart, all_regimes, derivatives, absolute_two_body
├── benchmarks/                       # run_benchmarks.py, generate_figures.py, results/, figures/
├── paper/
│   ├── TwoBody_Lambert_Liouvillian_Monograph.pdf   # Compiled monograph PDF
│   ├── main.tex / preamble.tex / references.bib    # Complete LaTeX source (26 verified refs)
│   ├── sections/                     # Modular section files
│   ├── extract_snippets.py           # Deterministic verbatim Lean/Python snippet extractor
│   └── snippets/                     # Escaped verbatim snippets used during PDF compilation
├── PROOF_STATUS.md                   # Complete theorem-by-theorem verification status
├── AUDIT_LOG.md                      # Full record of 3 adversarial critique & revision rounds
├── .github/workflows/ci.yml          # GitHub Actions CI (Python tests + Lean 4 verification)
└── LICENSE                           # MIT License (Kürşat Yenidoğan, 2026)
```

---

## Reproducing Everything Locally

### 1. Verify Lean 4 Proofs (0 errors, 0 warnings, 58/58 standard axioms)
```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

### 2. Install Python Package & Run 89 Tests + Examples
```bash
python3 -m venv .venv && source .venv/bin/activate
pip install -e "./python[dev]"
pytest -q python/tests/test_twobody_exact.py
python examples/quickstart.py
```

### 3. Re-run Benchmarks & Regenerate All 7 Figures
```bash
python benchmarks/run_benchmarks.py
python benchmarks/generate_figures.py
```

### 4. Recompile Monograph PDF (Tectonic)
```bash
python paper/extract_snippets.py
cd paper && tectonic -X compile main.tex
```

---

## Citation

If you use this codebase, formalization, or monograph, please cite:

```bibtex
@misc{yenidogan2026twobody,
  author       = {Yenido{\u{g}}an, K{\"u}r{\c{s}}at},
  title        = {Exact Universal Solution, All-Order Derivative Closure, and Non-Expressibility of the Newtonian Two-Body Problem Over Finite {Lambert}--{Liouvillian} Towers: A Machine-Verified Formalization in {Lean}~4},
  year         = {2026},
  month        = dec,
  howpublished = {Independent Research Monograph, GitHub},
  url          = {https://github.com/YenidoganKursat/two-body-lambert-liouvillian-lean4}
}
```
