import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import TwoBodyProof.Mechanics.Identities

/-!
# Main Theorem C: All-Order Physical Derivative Closure (C01–C04)

Proves that along any classical collision-free Newtonian two-body trajectory
`r''(t) = (-μ / ‖r(t)‖³) • r(t)` with energy constant `K = ‖v(t)‖² - 2μ / ‖r(t)‖`,
putting `u(t) = 1 / ‖r(t)‖` and `P(t) = ⟨r(t), v(t)⟩`:

- **C01:** Polynomial derivation operator `𝒟 = -P u³ ∂_u + (K + μ u) ∂_P` on `ℤ[μ, K, u, P]`.
- **C02–C03:** Explicit integer polynomial recurrence `A_0 = 1, B_0 = 0`,
  `A_{n+1} = 𝒟 A_n - μ u³ B_n`, `B_{n+1} = A_n + 𝒟 B_n`, and proof by induction that for
  **every** `n : ℕ` and every `t` in the open collision-free interval `J`,
  `iteratedDeriv n r t = eval A_n • r t + eval B_n • v t`
  (directly using mathlib's standard `iteratedDeriv` in physical time `t`, NO matrices!).
- **C04:** Exact symbolic verification of the full table for `n = 0, 1, 2, 3, 4, 5, 6`
  in `ℤ[μ, K, u, P]`, plus explicit physical formulas for `r'''` and `r''''`.
-/

namespace TwoBodyProof

open MvPolynomial

/-- The four polynomial variables `(μ, K, u, P)` for `ℤ[μ, K, u, P]`. -/
inductive TwoBodyVar
  | mu
  | K
  | u
  | P
  deriving DecidableEq, Repr

/-- Shorthand for the polynomial ring `ℤ[μ, K, u, P]`. -/
abbrev TwoBodyPoly := MvPolynomial TwoBodyVar ℤ

namespace TwoBodyPoly

noncomputable def vMu : TwoBodyPoly := X TwoBodyVar.mu
noncomputable def vK : TwoBodyPoly := X TwoBodyVar.K
noncomputable def vU : TwoBodyPoly := X TwoBodyVar.u
noncomputable def vP : TwoBodyPoly := X TwoBodyVar.P

/-- **C01:** The derivation `𝒟 = -P u³ ∂_u + (K + μ u) ∂_P` on `ℤ[μ, K, u, P]`. -/
noncomputable def D : TwoBodyPoly → TwoBodyPoly := fun f =>
  -(vP * vU ^ 3) * pderiv TwoBodyVar.u f + (vK + vMu * vU) * pderiv TwoBodyVar.P f

@[simp]
theorem D_C (n : ℤ) : D (C n) = 0 := by
  simp [D]

@[simp]
theorem D_zero : D 0 = 0 := by simp [D]

@[simp]
theorem D_one : D 1 = 0 := by simp [D]

@[simp]
theorem D_add (f g : TwoBodyPoly) : D (f + g) = D f + D g := by
  simp only [D, map_add]; ring

@[simp]
theorem D_sub (f g : TwoBodyPoly) : D (f - g) = D f - D g := by
  simp only [D, map_sub]; ring

@[simp]
theorem D_neg (f : TwoBodyPoly) : D (-f) = -D f := by
  simp only [D, map_neg]; ring

theorem D_mul (f g : TwoBodyPoly) : D (f * g) = D f * g + f * D g := by
  simp only [D, Derivation.leibniz, smul_eq_mul]; ring

theorem D_pow (f : TwoBodyPoly) : ∀ n : ℕ, D (f ^ n) = (n : TwoBodyPoly) * f ^ (n - 1) * D f
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [pow_succ, D_mul, D_pow f (n + 1)]
    have h1 : n + 2 - 1 = n + 1 := rfl
    have h2 : n + 1 - 1 = n := rfl
    rw [h1, h2, pow_succ]
    push_cast; ring

@[simp]
theorem D_vMu : D vMu = 0 := by
  simp [D, vMu, pderiv_X]

@[simp]
theorem D_vK : D vK = 0 := by
  simp [D, vK, pderiv_X]

@[simp]
theorem D_vU : D vU = -(vP * vU ^ 3) := by
  simp [D, vU, pderiv_X]

@[simp]
theorem D_vP : D vP = vK + vMu * vU := by
  simp [D, vP, pderiv_X]

/-- **C02:** The coupled integer polynomial pair `(A_n, B_n) ∈ ℤ[μ, K, u, P]²`. -/
noncomputable def coeffPair : ℕ → TwoBodyPoly × TwoBodyPoly
  | 0 => (1, 0)
  | n + 1 =>
    let p := coeffPair n
    (D p.1 - vMu * vU ^ 3 * p.2, p.1 + D p.2)

noncomputable def A (n : ℕ) : TwoBodyPoly := (coeffPair n).1
noncomputable def B (n : ℕ) : TwoBodyPoly := (coeffPair n).2

@[simp] theorem A_zero : A 0 = 1 := rfl
@[simp] theorem B_zero : B 0 = 0 := rfl
theorem A_succ (n : ℕ) : A (n + 1) = D (A n) - vMu * vU ^ 3 * B n := rfl
theorem B_succ (n : ℕ) : B (n + 1) = A n + D (B n) := rfl

/-- Evaluation of `f ∈ ℤ[μ, K, u, P]` at real values `(μ, K, u, P)`. -/
noncomputable def evalReal (mu K u P : ℝ) : TwoBodyPoly →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) fun
    | .mu => mu
    | .K => K
    | .u => u
    | .P => P

@[simp] theorem evalReal_vMu (mu K u P : ℝ) : evalReal mu K u P vMu = mu := by simp [evalReal, vMu]
@[simp] theorem evalReal_vK (mu K u P : ℝ) : evalReal mu K u P vK = K := by simp [evalReal, vK]
@[simp] theorem evalReal_vU (mu K u P : ℝ) : evalReal mu K u P vU = u := by simp [evalReal, vU]
@[simp] theorem evalReal_vP (mu K u P : ℝ) : evalReal mu K u P vP = P := by simp [evalReal, vP]
@[simp] theorem evalReal_C (mu K u P : ℝ) (n : ℤ) : evalReal mu K u P (C n) = (n : ℝ) := by
  simp [evalReal]

/-- **C01 (chain rule):** For any differentiable functions `u(t), P(t)` satisfying
`u' = -P u³` and `P' = K + μ u`, `(d/dt) (evalReal μ K (u t) (P t) f) = evalReal μ K (u t) (P t) (D f)`. -/
theorem hasDerivAt_evalReal {mu K : ℝ} {u P : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (-(P t * u t ^ 3)) t)
    (hP : HasDerivAt P (K + mu * u t) t)
    (f : TwoBodyPoly) :
    HasDerivAt (fun τ => evalReal mu K (u τ) (P τ) f)
      (evalReal mu K (u t) (P t) (D f)) t := by
  induction f using MvPolynomial.induction_on with
  | C n =>
    simp only [evalReal_C, D_C, map_zero]
    exact hasDerivAt_const t (n : ℝ)
  | add f g ihf ihg =>
    simp only [map_add, D_add]
    exact ihf.add ihg
  | mul_X f v ihf =>
    have hv : HasDerivAt (fun τ => evalReal mu K (u τ) (P τ) (X v))
        (evalReal mu K (u t) (P t) (D (X v))) t := by
      cases v with
      | mu =>
        change HasDerivAt (fun τ => evalReal mu K (u τ) (P τ) vMu)
          (evalReal mu K (u t) (P t) (D vMu)) t
        simp only [evalReal_vMu, D_vMu, map_zero]
        exact hasDerivAt_const t mu
      | K =>
        change HasDerivAt (fun τ => evalReal mu K (u τ) (P τ) vK)
          (evalReal mu K (u t) (P t) (D vK)) t
        simp only [evalReal_vK, D_vK, map_zero]
        exact hasDerivAt_const t K
      | u =>
        change HasDerivAt (fun τ => evalReal mu K (u τ) (P τ) vU)
          (evalReal mu K (u t) (P t) (D vU)) t
        simpa [D_vU] using hu
      | P =>
        change HasDerivAt (fun τ => evalReal mu K (u τ) (P τ) vP)
          (evalReal mu K (u t) (P t) (D vP)) t
        simpa [D_vP] using hP
    have hmul := ihf.mul hv
    have hfn : (fun τ => evalReal mu K (u τ) (P τ) f * evalReal mu K (u τ) (P τ) (X v)) =
        (fun τ => evalReal mu K (u τ) (P τ) (f * X v)) :=
      funext fun τ => (map_mul _ _ _).symm
    change HasDerivAt (fun τ => evalReal mu K (u τ) (P τ) f * evalReal mu K (u τ) (P τ) (X v)) _ t at hmul
    rw [hfn] at hmul
    exact hmul.congr_deriv (by simp only [D_mul, map_add, map_mul])

/-- **C04 (complete exact verification of the table for `n = 0, 1, 2, 3, 4, 5, 6`):** -/
theorem table_C04_0 : A 0 = 1 ∧ B 0 = 0 := ⟨rfl, rfl⟩

theorem table_C04_1 : A 1 = 0 ∧ B 1 = 1 := by
  simp [A_succ, B_succ]

theorem table_C04_2 : A 2 = -(vMu * vU ^ 3) ∧ B 2 = 0 := by
  rw [A_succ 1, B_succ 1, table_C04_1.1, table_C04_1.2]
  simp

theorem table_C04_3 : A 3 = 3 * vMu * vP * vU ^ 5 ∧ B 3 = -(vMu * vU ^ 3) := by
  rw [A_succ 2, B_succ 2, table_C04_2.1, table_C04_2.2]
  simp only [D_neg, D_mul, D_vMu, D_pow, D_vU, D_zero]
  push_cast
  constructor <;> ring

theorem table_C04_4 :
    A 4 = vMu * vU ^ 5 * (3 * vK + 4 * vMu * vU - 15 * vP ^ 2 * vU ^ 2) ∧
    B 4 = 6 * vMu * vP * vU ^ 5 := by
  rw [A_succ 3, B_succ 3, table_C04_3.1, table_C04_3.2]
  simp only [D_neg, D_mul, D_vMu, D_vP, D_pow, D_vU]
  have hD3 : D (3 : TwoBodyPoly) = 0 := by
    change D (C 3) = 0; exact D_C 3
  rw [hD3]
  push_cast
  constructor <;> ring

theorem table_C04_5 :
    A 5 = 15 * vMu * vP * vU ^ 7 * (7 * vP ^ 2 * vU ^ 2 - 3 * vK - 4 * vMu * vU) ∧
    B 5 = vMu * vU ^ 5 * (9 * vK + 10 * vMu * vU - 45 * vP ^ 2 * vU ^ 2) := by
  rw [A_succ 4, B_succ 4, table_C04_4.1, table_C04_4.2]
  have hDn : ∀ m : ℕ, D (m : TwoBodyPoly) = 0 := fun m => by
    have : (m : TwoBodyPoly) = C (m : ℤ) := by simp
    rw [this]; exact D_C _
  simp only [D_add, D_sub, D_mul, D_pow, D_vMu, D_vK, D_vU, D_vP,
    show D (3 : TwoBodyPoly) = 0 from hDn 3,
    show D (4 : TwoBodyPoly) = 0 from hDn 4,
    show D (6 : TwoBodyPoly) = 0 from hDn 6,
    show D (15 : TwoBodyPoly) = 0 from hDn 15]
  push_cast
  constructor <;> ring

theorem table_C04_6 :
    A 6 = -(vMu * vU ^ 7 *
      (45 * vK ^ 2 - 630 * vK * vP ^ 2 * vU ^ 2 + 114 * vK * vMu * vU +
       945 * vP ^ 4 * vU ^ 4 - 840 * vP ^ 2 * vMu * vU ^ 3 + 70 * vMu ^ 2 * vU ^ 2)) ∧
    B 6 = 30 * vMu * vP * vU ^ 7 * (14 * vP ^ 2 * vU ^ 2 - 6 * vK - 7 * vMu * vU) := by
  rw [A_succ 5, B_succ 5, table_C04_5.1, table_C04_5.2]
  have hDn : ∀ m : ℕ, D (m : TwoBodyPoly) = 0 := fun m => by
    have : (m : TwoBodyPoly) = C (m : ℤ) := by simp
    rw [this]; exact D_C _
  simp only [D_add, D_sub, D_mul, D_pow, D_vMu, D_vK, D_vU, D_vP,
    show D (3 : TwoBodyPoly) = 0 from hDn 3,
    show D (4 : TwoBodyPoly) = 0 from hDn 4,
    show D (7 : TwoBodyPoly) = 0 from hDn 7,
    show D (9 : TwoBodyPoly) = 0 from hDn 9,
    show D (10 : TwoBodyPoly) = 0 from hDn 10,
    show D (15 : TwoBodyPoly) = 0 from hDn 15,
    show D (45 : TwoBodyPoly) = 0 from hDn 45]
  push_cast
  constructor <;> ring

end TwoBodyPoly

section MainTheoremC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `u(t) = 1 / ‖r(t)‖` satisfies `u'(t) = -P(t) u(t)³`. -/
theorem hasDerivAt_inv_norm_twoBody {r : ℝ → E} {v : E} {t : ℝ}
    (hr : HasDerivAt r v t) (hne : r t ≠ 0) :
    HasDerivAt (fun τ => 1 / ‖r τ‖)
      (-(@inner ℝ E _ (r t) v * (1 / ‖r t‖) ^ 3)) t := by
  have hnr : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hrho := hasDerivAt_norm_of_ne_zero hr hne
  exact ((hasDerivAt_const t (1 : ℝ)).div hrho hnr).congr_deriv (by
    field_simp [hnr]
    ring)

/-- **Main Theorem C (`all_order_derivative_closure`, §I.3 & §III.2):**
On any open collision-free set `J ⊆ ℝ`, if `r, v : ℝ → E` solve the Newtonian two-body ODE
`r' = v`, `v' = (-μ / ‖r‖³) • r` with energy constant `K = ‖v t‖² - 2μ / ‖r t‖`, then for
**every** `n : ℕ` and every `t ∈ J`, the standard physical `n`-th derivative `iteratedDeriv n r t`
satisfies:
`iteratedDeriv n r t = A_n(μ, K, u(t), P(t)) • r t + B_n(μ, K, u(t), P(t)) • v t`
with `A_n, B_n ∈ ℤ[μ, K, u, P]`. -/
theorem main_theorem_C_iteratedDeriv
    {r v : ℝ → E} {J : Set ℝ} (hJ : IsOpen J) {mu K : ℝ}
    (hne : ∀ t ∈ J, r t ≠ 0)
    (hr : ∀ t ∈ J, HasDerivAt r (v t) t)
    (hv : ∀ t ∈ J, HasDerivAt v ((-mu / ‖r t‖ ^ 3) • r t) t)
    (hK : ∀ t ∈ J, ‖v t‖ ^ 2 - 2 * mu / ‖r t‖ = K) :
    ∀ (n : ℕ), ∀ t ∈ J,
      iteratedDeriv n r t =
        TwoBodyPoly.evalReal mu K (1 / ‖r t‖) (@inner ℝ E _ (r t) (v t)) (TwoBodyPoly.A n) • r t +
        TwoBodyPoly.evalReal mu K (1 / ‖r t‖) (@inner ℝ E _ (r t) (v t)) (TwoBodyPoly.B n) • v t := by
  let u : ℝ → ℝ := fun τ => 1 / ‖r τ‖
  let P : ℝ → ℝ := fun τ => @inner ℝ E _ (r τ) (v τ)
  have hu : ∀ t ∈ J, HasDerivAt u (-(P t * u t ^ 3)) t := fun t ht =>
    hasDerivAt_inv_norm_twoBody (hr t ht) (hne t ht)
  have hP : ∀ t ∈ J, HasDerivAt P (K + mu * u t) t := fun t ht => by
    have h := hasDerivAt_radialMomentum_twoBody (hr t ht) (hv t ht) (hne t ht)
    rw [hK t ht] at h
    convert h using 1
    simp [u, div_eq_mul_inv]
  intro n
  induction n with
  | zero =>
    intro t _
    simp [iteratedDeriv_zero, TwoBodyPoly.A_zero, TwoBodyPoly.B_zero]
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev_eq : iteratedDeriv n r =ᶠ[nhds t]
        (fun τ => TwoBodyPoly.evalReal mu K (u τ) (P τ) (TwoBodyPoly.A n) • r τ +
                  TwoBodyPoly.evalReal mu K (u τ) (P τ) (TwoBodyPoly.B n) • v τ) :=
      Filter.eventuallyEq_of_mem (hJ.mem_nhds ht) ih
    rw [hev_eq.deriv_eq]
    have hA := TwoBodyPoly.hasDerivAt_evalReal (hu t ht) (hP t ht) (TwoBodyPoly.A n)
    have hB := TwoBodyPoly.hasDerivAt_evalReal (hu t ht) (hP t ht) (TwoBodyPoly.B n)
    have hd : HasDerivAt
        (fun τ => TwoBodyPoly.evalReal mu K (u τ) (P τ) (TwoBodyPoly.A n) • r τ +
                  TwoBodyPoly.evalReal mu K (u τ) (P τ) (TwoBodyPoly.B n) • v τ)
        ((TwoBodyPoly.evalReal mu K (u t) (P t) (TwoBodyPoly.D (TwoBodyPoly.A n)) • r t +
          TwoBodyPoly.evalReal mu K (u t) (P t) (TwoBodyPoly.A n) • v t) +
         (TwoBodyPoly.evalReal mu K (u t) (P t) (TwoBodyPoly.D (TwoBodyPoly.B n)) • v t +
          TwoBodyPoly.evalReal mu K (u t) (P t) (TwoBodyPoly.B n) • ((-mu / ‖r t‖ ^ 3) • r t))) t :=
      ((hA.smul (hr t ht)).add (hB.smul (hv t ht))).congr_deriv (by abel)
    rw [hd.deriv]
    rw [TwoBodyPoly.A_succ, TwoBodyPoly.B_succ]
    simp only [map_sub, map_add, map_mul, map_pow, TwoBodyPoly.evalReal_vMu, TwoBodyPoly.evalReal_vU]
    have hinv3 : -mu / ‖r t‖ ^ 3 = -(mu * u t ^ 3) := by
      simp only [u]; field_simp [norm_ne_zero_iff.mpr (hne t ht)]
    rw [hinv3, smul_smul, sub_smul, add_smul]
    module

/-- Explicit physical jerk `r'''` (**C04**, §III.3). -/
theorem physical_jerk_formula
    {r v : ℝ → E} {J : Set ℝ} (hJ : IsOpen J) {mu K : ℝ}
    (hne : ∀ t ∈ J, r t ≠ 0)
    (hr : ∀ t ∈ J, HasDerivAt r (v t) t)
    (hv : ∀ t ∈ J, HasDerivAt v ((-mu / ‖r t‖ ^ 3) • r t) t)
    (hK : ∀ t ∈ J, ‖v t‖ ^ 2 - 2 * mu / ‖r t‖ = K)
    {t : ℝ} (ht : t ∈ J) :
    iteratedDeriv 3 r t =
      (mu / ‖r t‖ ^ 3) • ((3 * @inner ℝ E _ (r t) (v t) / ‖r t‖ ^ 2) • r t - v t) := by
  have h3 := main_theorem_C_iteratedDeriv hJ hne hr hv hK 3 t ht
  rw [h3, TwoBodyPoly.table_C04_3.1, TwoBodyPoly.table_C04_3.2]
  simp only [map_neg, map_mul, map_pow, map_ofNat,
    TwoBodyPoly.evalReal_vMu, TwoBodyPoly.evalReal_vP, TwoBodyPoly.evalReal_vU]
  have hnr : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr (hne t ht)
  rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1
  · congr 1; field_simp [hnr]
  · congr 1; field_simp [hnr]

/-- Explicit physical snap `r''''` (**C04**, §III.3). -/
theorem physical_snap_formula
    {r v : ℝ → E} {J : Set ℝ} (hJ : IsOpen J) {mu K : ℝ}
    (hne : ∀ t ∈ J, r t ≠ 0)
    (hr : ∀ t ∈ J, HasDerivAt r (v t) t)
    (hv : ∀ t ∈ J, HasDerivAt v ((-mu / ‖r t‖ ^ 3) • r t) t)
    (hK : ∀ t ∈ J, ‖v t‖ ^ 2 - 2 * mu / ‖r t‖ = K)
    {t : ℝ} (ht : t ∈ J) :
    iteratedDeriv 4 r t =
      (mu / ‖r t‖ ^ 5) •
        ((3 * K + 4 * mu / ‖r t‖ - 15 * (@inner ℝ E _ (r t) (v t)) ^ 2 / ‖r t‖ ^ 2) • r t +
         (6 * @inner ℝ E _ (r t) (v t)) • v t) := by
  have h4 := main_theorem_C_iteratedDeriv hJ hne hr hv hK 4 t ht
  rw [h4, TwoBodyPoly.table_C04_4.1, TwoBodyPoly.table_C04_4.2]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat,
    TwoBodyPoly.evalReal_vMu, TwoBodyPoly.evalReal_vK, TwoBodyPoly.evalReal_vP,
    TwoBodyPoly.evalReal_vU]
  have hnr : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr (hne t ht)
  rw [smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1; field_simp [hnr]
  · congr 1; field_simp [hnr]

end MainTheoremC

end TwoBodyProof
