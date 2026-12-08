# Proof Verification Status (`PROOF_STATUS.md`)

- **Toolchain:** `leanprover/lean4:v4.33.0`
- **mathlib4 commit:** `db584cd6d46c92f209a44c0f1c829460d327499d` (tag `v4.33.0`)
- **Total Lean 4 LOC:** **7,717 lines** across **16 `.lean` files**
- **Build command (CI):** `lake exe cache get && lake build --wfail` (warnings are errors)
- **Forbidden-token scan (CI):** `python3 scripts/check_forbidden.py` strips comments and strings, then rejects `sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `@[extern]`, `native_decide`, `ofReduceBool`, `debug.skipKernelTC`. Current result: **0** occurrences.
- **Axiom audit (CI):** `lake env lean AxiomAudit.lean | tee axioms.log && python3 scripts/check_axioms.py AxiomAudit.lean axioms.log` — **58 / 58** declarations depend only on `[propext, Classical.choice, Quot.sound]`.
- **Python verification:** `pytest -q python/tests/test_twobody_exact.py` → **98 / 98 passing** under `-W error`; **4 / 4** examples pass under `python -W error`.
- **Status summary:** every statement listed in the matrix below is formalized without gaps. The paper additionally contains three remarks that are proved on paper only (listed at the end of this file).

---

## Milestone Verification Matrix

| ID | Mathematical Statement | Lean Module | Key Declaration(s) | Status |
|---|---|---|---|---|
| **B01** | Uniqueness of relative derivations on algebraic elements | `Algebra/Derivation.lean` | `algebraic_derivation_unique` | **VERIFIED** |
| **B02** | $D$-stability of algebraic extensions; $\ker D$ rel. alg. closed | `Algebra/AlgebraicExtension.lean` | `FieldDerivation.stable_of_isAlgebraic` | **VERIFIED** |
| **B03** | Unique extension of a derivation to simple algebraic ext. | `Algebra/AlgebraicExtension.lean` | `extend_derivation_simple_algebraic` | **VERIFIED** |
| **B04** | $g$-division-free Lambert $W$ & Wright $\omega$ ODEs | `Algebra/Tower.lean` | `lambert_w_ode`, `allowedStep_wright_omega` | **VERIFIED** |
| **B05** | Mutual algebraicity (Steinitz exchange) | `Algebra/AlgebraicExtension.lean` | `mutual_algebraicity` | **VERIFIED** |
| **B06–B09** | Commuting relative derivation $\delta$ & constant ratio $h \in C^\times$ | `Algebra/RelativeDerivation.lean` | `exists_relative_derivation_constant_ratio` | **VERIFIED** |
| **B11** | **Unconditional** DVR local uniformization at zero | `Algebra/Uniformization.lean` | `uniformization_at_zero_simple`, `uniformization_at_zero` | **VERIFIED** |
| **B12** | $\operatorname{Res}(\partial_X f) = 0$ and $\partial_X f / f$ decomposition | `Algebra/LaurentLocal.lean` | `laurentRes_deriv_zero`, `laurent_logDeriv_decomp` | **VERIFIED** |
| **B13** | Local two-pole trichotomy & no simple pole ($a, b \neq 0$) | `Algebra/LaurentLocal.lean` | `targetLocal_at_zero`, `targetLocal_no_simple_pole` | **VERIFIED** |
| **B14** | Kähler-free derivative transfer to $\mathbb{k}(\!(X)\!)$ | `Algebra/PoleObstruction.lean` | `transfer_relative_to_local` | **VERIFIED** |
| **B15–B16** | One-step obstruction (distinct places $z=x$ vs $z=g$) | `Algebra/PoleObstruction.lean` | `one_step_obstruction` | **VERIFIED** |
| **B17–B19** | **Main Theorem B** (arbitrary finite towers + `mathlib` wrapper) | `Algebra/Tower.lean` | `main_theorem_B_finite_tower`, `main_theorem_B_mathlib_derivation` | **VERIFIED** |
| **B20** | Equivalence $y = ax + b/x + \log x \iff Dx = R_\ast(a,b;x)$ | `Analysis/ExpressionTower.lean` | `log_inverse_iff_target_ode` | **VERIFIED** |
| **B21–B22** | Inductive `LLWExpr` syntax, `ValidEval`, holomorphic `holoTaylor` | `Analysis/ExpressionTower.lean` | `expression_to_tower`, `analytic_log_inverse_not_in_tower` | **VERIFIED** |
| **B23** | Sharpness (`b=0`, `a=0`, `a=b=0`) & coalesced `1+4ab=0` | `Analysis/ExpressionTower.lean` | `sharp_exception_{b,a,both}_zero`, `coalesced_critical_points_still_obstructed` | **VERIFIED** |
| **A01–A14** | Algebraic & universal entire function identities ($S_K, C_K, D_K$) | `Mechanics/Identities.lean`, `UniversalFunctions.lean` | `universal_norm_identity`, `univS_sq_eq` | **VERIFIED** |
| **A15–A19** | **Main Theorem A** (existence, Green-function uniqueness & maximality) | `Mechanics/ExactSolution.lean` | `hasDerivAt_{invS,physR,physV}`, `unique_and_maximal` | **VERIFIED** |
| **A20–A22** | Complex $H = e^{ks}$ hyperfunction clock & universal form | `Mechanics/ExactSolution.lean` | `hyperfunction_clock_equation`, `universal_hyperF_identity` | **VERIFIED** |
| **A23** | Zero-energy ($K = 0$) exact Cardano cubic inverse | `Mechanics/Exceptions.lean` | `zero_energy_cardano_solution` | **VERIFIED** |
| **A24 + $C^\omega$** | Full bivariate real-analytic implicit function theorem & $C^\omega$ trajectory | `Mechanics/Exceptions.lean` | `analyticAt_univS_joint`, `analyticAt_invS`, `analyticAt_physR_physV_physA`, `zero_energy_clock_analytic_implicit` | **VERIFIED** |
| **A25** | Circular orbit elementary exception ($e^2 = 0$) | `Mechanics/Exceptions.lean` | `circular_orbit_exact` | **VERIFIED** |
| **A26** | Radial invariant $(\varrho')^2 + h^2 = K\varrho^2 + 2\mu\varrho$ | `Mechanics/Exceptions.lean` | `radial_invariant` | **VERIFIED** |
| **A27** | Uniform lower bound $\varrho \ge \delta > 0$ & global bijection ($h^2 > 0$) | `Mechanics/Exceptions.lean` | `global_collision_free_of_hSq_pos` | **VERIFIED** |
| **A28** | Radial collision asymptotic $\varrho / \lvert t - t_c\rvert^{2/3} \to (9\mu/2)^{1/3}$ | `Mechanics/Exceptions.lean` | `collision_local_asymptotic` | **VERIFIED** |
| **A29** | Recovery of absolute positions $\mathbf{r}_1(t), \mathbf{r}_2(t)$ | `Mechanics/Exceptions.lean` | `absolute_two_body_positions` | **VERIFIED** |
| **C01–C04** | **Main Theorem C** ($\mathbf{r}^{(n)} = A_n \mathbf{r} + B_n \mathbf{v}$, $n=0\dots 6$, jerk, snap) | `Mechanics/DerivativeClosure.lean` | `main_theorem_C_iteratedDeriv`, `table_C04_0..6`, `physical_{jerk,snap}_formula` | **VERIFIED** |
| **D01–D03** | Canonical two-pole kernel & $ab = -e^2/4$ + LRL identity | `Mechanics/NonExpressibility.lean`, `Identities.lean` | `canonical_kernel_ode`, `canonical_ab_eq_neg_quarter_eccSq`, `lrl_eccentricity_norm_sq` | **VERIFIED** |
| **D04–D07** | **Main Theorem D** (abstract & concrete 3D $\varrho, \mathbf{r}, \mathbf{v}, \mathbf{a}$ in $\mathbb{C}(\!(X)\!)$) | `Mechanics/NonExpressibility.lean` | `main_theorem_D_abstract`, `main_theorem_D_physical_3D` | **VERIFIED** |
| **D08** | Single-parameter hyperfunction reduction $X\exp(X+\kappa/X)=Z$ | `Mechanics/NonExpressibility.lean` | `single_parameter_hyperfunction_reduction` | **VERIFIED** |

---

## Line Counts (`wc -l`)

| File | LOC |
|---|---:|
| `TwoBodyProof/Algebra/Derivation.lean` | 380 |
| `TwoBodyProof/Algebra/AlgebraicExtension.lean` | 567 |
| `TwoBodyProof/Algebra/RelativeDerivation.lean` | 444 |
| `TwoBodyProof/Algebra/LaurentLocal.lean` | 433 |
| `TwoBodyProof/Algebra/Uniformization.lean` | 766 |
| `TwoBodyProof/Algebra/PoleObstruction.lean` | 256 |
| `TwoBodyProof/Algebra/Tower.lean` | 347 |
| `TwoBodyProof/Analysis/ExpressionTower.lean` | 631 |
| `TwoBodyProof/Mechanics/Identities.lean` | 344 |
| `TwoBodyProof/Mechanics/UniversalFunctions.lean` | 573 |
| `TwoBodyProof/Mechanics/ExactSolution.lean` | 859 |
| `TwoBodyProof/Mechanics/DerivativeClosure.lean` | 360 |
| `TwoBodyProof/Mechanics/Exceptions.lean` | 975 |
| `TwoBodyProof/Mechanics/NonExpressibility.lean` | 689 |
| `TwoBodyProof.lean` | 14 |
| `AxiomAudit.lean` | 79 |
| **Total** | **7,717** |

---

## Statements in the paper that are *not* formalized

| Paper reference | Statement | Status |
|---|---|---|
| Remark 4.9 | Obstruction for general Laurent-polynomial kernels $y = P(x) + \log x$ | paper proof only |
| Remark 5.6 | Second-order collision asymptotics $(9\mu/2)^{1/3}(1 + K\delta^2/20 + O(\delta^4))$ | paper proof; checked numerically (Experiment 5) |
| §6.4 | Transcendence of the normal form $B_\kappa$ via change of variable $Z = a e^y$ | paper proof only (the algebraic identity D08 is formalized) |
| Theorem 5.5(c) | Explicit value $\delta = \min\{1, h^2/(2(\lvert K\rvert+2\mu))\}$ | Lean proves existence of some $\delta > 0$ |
