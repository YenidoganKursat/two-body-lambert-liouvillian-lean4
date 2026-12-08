<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/readme/hero_dark.png">
  <img src="docs/figures/readme/hero_light.png" width="540" alt="Elliptic, circular, parabolic, hyperbolic and radial orbits through one initial point, all produced by the same universal formula">
</picture>

# The Two-Body Problem over Lambert–Liouvillian Towers

**One exact formula for every Kepler orbit, and a machine-checked proof<br>that its clock has no finite closed form, not even with Lambert&nbsp;W.**

[![CI](https://img.shields.io/github/actions/workflow/status/YenidoganKursat/two-body-lambert-liouvillian-lean4/ci.yml?branch=main&style=flat-square&label=CI)](https://github.com/YenidoganKursat/two-body-lambert-liouvillian-lean4/actions/workflows/ci.yml)
[![Lean](https://img.shields.io/badge/Lean_4-v4.33.0-0969DA?style=flat-square)](https://lean-lang.org/)
[![mathlib](https://img.shields.io/badge/mathlib-v4.33.0-0969DA?style=flat-square)](https://github.com/leanprover-community/mathlib4)
[![sorry](https://img.shields.io/badge/sorry-0-1A7F37?style=flat-square)](PROOF_STATUS.md)
[![axioms](https://img.shields.io/badge/axioms-standard_only-1A7F37?style=flat-square)](AxiomAudit.lean)
[![tests](https://img.shields.io/badge/tests-98_passing-1A7F37?style=flat-square)](python/tests/test_twobody_exact.py)
[![license](https://img.shields.io/badge/license-MIT-59636E?style=flat-square)](LICENSE)

[**Paper (PDF)**](paper/two-body-lambert-liouvillian.pdf) &nbsp;·&nbsp; [**Proof status**](PROOF_STATUS.md) &nbsp;·&nbsp; [**Python package**](python/README.md) &nbsp;·&nbsp; [**Cite**](#citation)

</div>

<br>

Every Kepler orbit (circular, elliptic, parabolic, hyperbolic or radial) is described by a single formula built from three entire functions, with no case split on the energy. The time equation that drives this formula is a two-pole transcendental equation. We prove that **no finite combination of algebraic functions, integrals, exponentials, Lambert&nbsp;$W$ and Wright&nbsp;$\omega$ can solve it**, and that the obstruction reaches the physical trajectory itself. Both halves are formalized in **Lean&nbsp;4 with mathlib**: 7,717 lines, no `sorry`, and only the standard axioms.

<br>

## The signature equations

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/readme/equations_dark.png">
  <img src="docs/figures/readme/equations_light.png" width="860" alt="The universal solution: invariants R, p, K; universal functions S_K, C_K, D_K; clock equation; position r(t), velocity v(t), acceleration a(t) and jerk j(t)">
</picture>

Each equation is a theorem in Lean, not an assumption:

| | Lean theorem | What it proves |
|---|---|---|
| $\mathbf r(t)$, $\mathbf v(t)$ | `hasDerivAt_physR`, `hasDerivAt_physV` | the formula solves $\ddot{\mathbf r} = -\mu\mathbf r/\lVert\mathbf r\rVert^3$ |
| | `unique_and_maximal` | it is the unique maximal collision-free solution |
| $\mathbf a(t)$, $\mathbf j(t)$ | `physical_jerk_formula`, `main_theorem_C_iteratedDeriv` | jerk and every higher derivative close as $A_n\mathbf r + B_n\mathbf v$ |

<details>
<summary><b>Copyable form (LaTeX)</b></summary>

<br>

```math
t-t_0 = R\,S_K(s)+p\,C_K(s)+\mu\,D_K(s),\qquad \varrho(s)=\lVert\mathbf r(t)\rVert=R+p\,S_K(s)+(RK+\mu)\,C_K(s)
```

```math
\mathbf r(t)=\Bigl(1-\frac{\mu}{R}C_K(s)\Bigr)\mathbf r_0+\bigl(R\,S_K(s)+p\,C_K(s)\bigr)\mathbf v_0,\qquad
\mathbf v(t)=\mathbf v_0-\frac{\mu}{\varrho(s)}\Bigl(\frac{S_K(s)}{R}\mathbf r_0+C_K(s)\mathbf v_0\Bigr)
```

```math
\mathbf a(t)=-\frac{\mu}{\varrho(s)^3}\,\mathbf r(t),\qquad
\mathbf j(t)=-\frac{\mu}{\varrho(s)^3}\Bigl(\mathbf v(t)-\frac{3\langle\mathbf r(t),\mathbf v(t)\rangle}{\varrho(s)^2}\,\mathbf r(t)\Bigr)
```

```latex
R=\|\mathbf r_0\|,\; p=\langle\mathbf r_0,\mathbf v_0\rangle,\; K=\|\mathbf v_0\|^2-2\mu/R,\;
S_K(s)=\sum_{n\ge0}\frac{K^n s^{2n+1}}{(2n+1)!},\; C_K(s)=\sum_{n\ge0}\frac{K^n s^{2n+2}}{(2n+2)!},\; D_K(s)=\sum_{n\ge0}\frac{K^n s^{2n+3}}{(2n+3)!}
```

</details>

<br>

## The theorem: why Lambert $W$ is not enough

Substituting $H = e^{ks}$ with $k^2 = K \neq 0$ turns the clock equation into the **two-pole kernel**

```math
y \;=\; aH \;+\; \frac{b}{H} \;+\; \log H, \qquad\qquad ab \;=\; -\frac{e^2}{4}.
```

If $a$ or $b$ vanishes (physically: a circular orbit), one Lambert $W$ solves it. Otherwise the differential $(a + H^{-1} - bH^{-2})\,dH$ has poles of order two at $0$ and at $\infty$, whereas every Lambert or Wright step contributes a *simple* pole. That mismatch cannot be repaired by any finite tower of extensions:

> [!IMPORTANT]
> **Theorem B (tower obstruction).** Let $(\Omega, D)$ be a differential field of characteristic zero with constants $C$, and $a, b \in C$ both nonzero. If $x \in \Omega$ satisfies $x \neq 0$, $ax^2 + x - b \neq 0$ and
> ```math
> Dx = \frac{x^2}{ax^2 + x - b},
> ```
> then $x$ is transcendental over every finite tower of algebraic extensions, primitives, exponentials of primitives, Lambert $W$ and Wright $\omega$ steps.
>
> **Theorem D (physical non-expressibility).** For every orbit with $K \neq 0$ and $e \neq 0$ (non-circular ellipses, all hyperbolas, and radial orbits with nonzero energy), the distance $\lVert\mathbf r(t)\rVert$ around any collision-free instant lies in no such tower, and the components of $\mathbf r(t)$, of $\mathbf v(t)$, or of $\mathbf a(t)$ cannot all lie in such towers.

The hypotheses are sharp: $a \neq 0$ and $b \neq 0$ are both necessary, and $x = 0$ solves the equation trivially. The resulting map of where closed forms exist:

<p align="center">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/readme/phase_dark.png">
  <img src="docs/figures/readme/phase_light.png" width="820" alt="The (K, e^2) plane: only circular orbits (elementary) and parabolic orbits (algebraic, Cardano) admit closed forms; elliptic, hyperbolic and radial orbits are obstructed">
</picture>
</p>

<br>

## How the proof works

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/readme/architecture_dark.png">
  <img src="docs/figures/readme/architecture_light.png" width="860" alt="Proof architecture: tower step, constant ratio, local uniformization, pole comparison give Theorem B; the universal solution and the H-form of the clock combine with Theorem B into Theorem D">
</picture>

1. **Constant ratio.** If $x$ were algebraic over one more tower step, a second derivation $\delta$ commuting with $D$ would satisfy $\delta x = h\,x^2/(ax^2+x-b)$ for a nonzero *constant* $h$.
2. **Local uniformization.** The field generated by $x$ and the step is embedded into formal Laurent series $k(\!(X)\!)$. The embedding is built directly from discrete valuation rings, so no algebraic geometry is needed.
3. **Pole comparison.** In $k(\!(X)\!)$, the kernel side never has a simple pole, but the Lambert/Wright side always does (and integrals and exponentials fail on residues). This is a contradiction.
4. **Induction and transfer.** Induction over the tower gives Theorem B. The exact solution and $ab = -e^2/4$ carry it to the physical trajectory (Theorem D).

<br>

## What is verified

| Check | Result |
|---|---|
| Lean 4.33.0 + mathlib `v4.33.0`, built in CI with warnings as errors | ✅ 3,224 jobs, 0 errors, 0 warnings |
| `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `native_decide` | ✅ 0 occurrences (comment-aware scan) |
| Axiom audit of 58 key declarations ([`AxiomAudit.lean`](AxiomAudit.lean)) | ✅ only `propext`, `Classical.choice`, `Quot.sound` |
| Python package, warnings as errors | ✅ 98 / 98 tests, 4 / 4 examples |

**Classical vs. new.** Theorems A (universal solution) and C (derivative closure) are classical in substance (Sundman, Stumpff, Goodyear, Battin); the contribution is a uniform, division-free statement and its complete verification. Theorems B and D are the new results.

**Scope.** The obstruction concerns *finite* towers in *one* variable. It does not contradict infinite series (Lagrange, Kapteyn), parameter-dependent definite integrals (Siewert–Burniston 1972; Philcox–Goodman–Slepian 2021), or special functions introduced for the purpose.

**Not formalized** (paper proofs, marked in the paper): Laurent-polynomial generalizations of the kernel, the second-order collision asymptotics, and the transfer to the normal form $B_\kappa$. Full matrix: [`PROOF_STATUS.md`](PROOF_STATUS.md).

<br>

## Python: `twobody-exact`

A float64 and arbitrary-precision implementation of the universal solution, validated against 80-digit references.

```bash
pip install -e "./python"
```

```python
from twobody_exact import solve_two_body, TwoBodyOrbit

s = solve_two_body(r0=[1, 0, 0], v0=[0, 1.2, 0], t=2.5, mu=1.0)
s.r, s.v, s.a, s.derivative(3)        # position, velocity, acceleration, jerk
s.regime, s.eccentricity              # 'elliptic', 0.44

orbit = TwoBodyOrbit(["1.00000000000000000001", "0", "0"], ["0", "1", "0"], mu="1")
orbit.at_mp("0.75", dps=80)           # 80 digits of *your* data: str / Fraction / Decimal are exact
```

Times outside the maximal collision-free interval raise `CollisionError`, and failed root-finding raises `ConvergenceError`. The solver never returns a silent post-collision or unconverged value.

<p align="center">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/readme/accuracy_dark.png">
  <img src="docs/figures/readme/accuracy_light.png" width="820" alt="Maximum position error per regime: the universal solver is 119 to 2,986 times more accurate and 6 to 223 times faster than DOP853 at rtol 1e-13">
</picture>
</p>

<details>
<summary><b>Reproduce everything</b></summary>

<br>

```bash
# Lean: build and axiom audit
lake exe cache get && lake build --wfail
lake env lean AxiomAudit.lean | tee axioms.log && python3 scripts/check_axioms.py AxiomAudit.lean axioms.log

# Python: tests and examples
pip install -e "./python[dev]" && pytest -q python/tests && python examples/quickstart.py

# Benchmarks, paper, README figures
python benchmarks/run_benchmarks.py && python benchmarks/generate_figures.py
python paper/extract_snippets.py && (cd paper && latexmk -pdf main.tex)
python docs/build_readme_assets.py
```

</details>

<details>
<summary><b>Repository layout</b></summary>

<br>

| Path | Contents |
|---|---|
| [`TwoBodyProof/Algebra/`](TwoBodyProof/Algebra) | differential fields, towers, constant ratio, DVR uniformization, Laurent obstruction, Theorem B |
| [`TwoBodyProof/Analysis/`](TwoBodyProof/Analysis) | closed-form expression language, holomorphic bridge, sharpness |
| [`TwoBodyProof/Mechanics/`](TwoBodyProof/Mechanics) | universal solution (A), exceptional regimes, derivative closure (C), non-expressibility (D) |
| [`AxiomAudit.lean`](AxiomAudit.lean) | `#print axioms` for 58 declarations |
| [`python/`](python) | the `twobody-exact` package and its tests |
| [`benchmarks/`](benchmarks) | benchmark harness, raw results, figures |
| [`paper/`](paper) | LaTeX source and [PDF](paper/two-body-lambert-liouvillian.pdf) of the paper |
| [`scripts/`](scripts), [`docs/`](docs) | CI checkers; sources of the README figures |

</details>

<br>

## Türkçe özet

Bu çalışma Newton iki-cisim problemine iki yönden bakar. **Birincisi:** dairesel, eliptik, parabolik, hiperbolik ve radyal bütün yörüngeler, enerji sabiti $K$'ye hiç bölme yapmayan üç tam fonksiyonla kurulan tek bir formülle verilir; konum, hız, ivme ve sarsıntı (jerk) yukarıdaki imza denklemleridir. Tüm türevler $\mathbf r^{(n)} = A_n\mathbf r + B_n\mathbf v$ biçiminde kapanır. Bu kısım klasik sonuçların birleşik ve eksiksiz doğrulanmış hâlidir.

**İkincisi, yeni sonuç:** $H = e^{ks}$ ile zaman denklemi $y = aH + b/H + \log H$ ($ab = -e^2/4$) çekirdeğine dönüşür. $a, b \neq 0$ iken bu denklemin çözümü cebirsel fonksiyonlar, integraller, üsteller, Lambert $W$ ve Wright $\omega$ ile kurulan **hiçbir sonlu kulede** yer almaz. Dolayısıyla $K \neq 0$ ve $e \neq 0$ olan her yörüngede (radyal çarpışma dahil) uzaklık $\lVert\mathbf r(t)\rVert$ böyle bir kapalı formülle ifade edilemez. Kapalı form yalnızca dairesel ($e = 0$) ve parabolik ($K = 0$) durumlarda vardır. Bütün ana teoremler Lean 4'te yalnızca standart aksiyomlarla doğrulanmıştır. Ayrıntılar için [makaleye](paper/two-body-lambert-liouvillian.pdf) bakınız.

<br>

## Citation

```bibtex
@misc{yenidogan2026twobody,
  author       = {Yenido{\u{g}}an, K{\"u}r{\c{s}}at},
  title        = {Non-expressibility of the {N}ewtonian two-body problem over finite
                  {L}ambert--{L}iouvillian towers, with a formally verified universal solution},
  year         = {2026},
  note         = {Version 1.0.1. Lean~4 formalization and Python package},
  howpublished = {\url{https://github.com/YenidoganKursat/two-body-lambert-liouvillian-lean4}}
}
```

<sub>Kürşat Yenidoğan · yenidogankursat@gmail.com · MIT License. Developed with the assistance of large language models (Gemini, GPT; the v1.0.1 review with Claude). The formal results do not depend on these tools: every theorem is checked by the Lean kernel.</sub>
