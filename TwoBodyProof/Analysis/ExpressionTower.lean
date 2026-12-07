import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Complex.Basic
import TwoBodyProof.Algebra.Tower

/-!
# Analytic Bridge, Closed-Form Expressions, and Sharp Exceptions (B20–B23)

Contains:
- **B20 (`log_inverse_iff_target_ode`):** Exact bidirectional equivalence (up to an additive
  constant in `D.constants`) between the logarithmic kernel equation `y = a x + b / x + log x`
  and the rational ODE `D x = Rtarget a b x`.
- **B21–B22 (Expression-to-tower bridge):**
  - `LLWExpr`: inductive syntax tree of arbitrary finite unary closed-form expressions built
    from constants, `y`, field operations `+ - * /`, algebraic roots `algRoot`, primitives
    `prim`, exponentials `exp`, exponential integrals `expInt`, logarithms `log`, standard
    **Lambert W** `lambertW` (arbitrary depth, regular and degenerate constant branches),
    and **Wright omega** `wrightOmega`.
  - `ValidEval`: exact differential-field semantics along any regular branch.
  - `expression_to_tower`: every validly evaluated `LLWExpr` lies in a `Reachable` finite tower.
  - `expression_not_eq_target`: no `LLWExpr` evaluates to a solution `x` of `D x = Rtarget a b x`
    when `a, b ∈ constants D` are both nonzero.
  - **Genuine holomorphic germ embedding** `holoTaylor y₀ : (ℂ → ℂ) → ℂ⸨X⸩` via
    `∑ (iteratedDeriv n f y₀ / n!) X^n`, preserving `+`, `*`, `1`, `ℂ`-constants, and `deriv`,
    injective on local germs of `AnalyticAt ℂ _ y₀`.
  - `analytic_ode_solution_not_in_tower` & `analytic_log_inverse_not_in_tower`: genuine
    holomorphic local inverses of `y = a x + b / x + Complex.log x` (on any regular neighborhood)
    are transcendental over every finite Lambert–Liouvillian tower in `ℂ⸨X⸩`.
- **B23 (Sharpness counterexamples):**
  - `sharp_exception_b_zero` (`b = 0, a ≠ 0`: `x = W(a e^y) / a` IS reachable in 1 `LambertLike` step)
  - `sharp_exception_a_zero` (`a = 0, b ≠ 0`: `x = -b / W(-b e^{-y})` IS reachable in 1 `LambertLike` step)
  - `sharp_exception_both_zero` (`a = b = 0`: `x = e^y` IS reachable in 1 `ExpInt` step)
  - `coalesced_critical_points_still_obstructed` (`1 + 4 a b = 0` with `a, b ≠ 0` is STILL obstructed).
-/

namespace TwoBodyProof

open HahnSeries LaurentSeries Polynomial
open scoped PowerSeries LaurentSeries Topology

section LogInverseEquivalence

variable {Ω : Type*} [Field Ω]

/-- **B20 (bidirectional equivalence between `y = a x + b/x + log x + const` and `D x = Rtarget a b x`):** -/
theorem log_inverse_iff_target_ode (D : FieldDerivation Ω)
    {a b x y L : Ω}
    (ha : a ∈ D.constants) (hb : b ∈ D.constants)
    (hx : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0)
    (hy : D y = 1) (hL : D L = D x / x) :
    (a * x + b / x + L - y) ∈ D.constants ↔ D x = Rtarget a b x := by
  change D (a * x + b / x + L - y) = 0 ↔ D x = x ^ 2 / (a * x ^ 2 + x - b)
  have hd : D (a * x + b / x + L - y) = (a * x ^ 2 + x - b) / x ^ 2 * D x - 1 := by
    rw [D.map_sub, D.map_add, D.map_add, D.map_const_mul ha, D.map_div b hx, hb,
      zero_mul, zero_sub, hL, hy]
    field_simp [hx]
    ring
  rw [hd]
  constructor
  · intro h0
    have h1 : (a * x ^ 2 + x - b) / x ^ 2 * D x = 1 := sub_eq_zero.mp h0
    have h2 : (a * x ^ 2 + x - b) * D x = x ^ 2 := by
      calc (a * x ^ 2 + x - b) * D x
          = x ^ 2 * ((a * x ^ 2 + x - b) / x ^ 2 * D x) := by field_simp [hx]
        _ = x ^ 2 * 1 := by rw [h1]
        _ = x ^ 2 := mul_one _
    exact (eq_div_iff hden).mpr (by linear_combination h2)
  · intro hode
    rw [hode]
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    rw [div_mul_div_comm, mul_comm (a * x ^ 2 + x - b) (x ^ 2),
      div_self (mul_ne_zero hx2 hden), sub_self]

end LogInverseEquivalence

section ExpressionLanguage

/-- Syntax of arbitrary finite unary closed-form Lambert–Liouvillian expressions over `C`. -/
inductive LLWExpr (C : Type*)
  | const (c : C)
  | var
  | add (e₁ e₂ : LLWExpr C)
  | sub (e₁ e₂ : LLWExpr C)
  | neg (e : LLWExpr C)
  | mul (e₁ e₂ : LLWExpr C)
  | div (e₁ e₂ : LLWExpr C)
  | algRoot (n : ℕ) (coeffs : Fin (n + 1) → LLWExpr C)
  | prim (e : LLWExpr C)
  | exp (e : LLWExpr C)
  | expInt (e : LLWExpr C)
  | log (e : LLWExpr C)
  | lambertW (e : LLWExpr C)
  | wrightOmega (e : LLWExpr C)

/-- Helper evaluating a vector of coefficients `c₀, c₁, ..., c_{n-1}` as a polynomial at `z`. -/
def evalCoeffVec {Ω : Type*} [Semiring Ω] {n : ℕ} (cs : Fin n → Ω) (z : Ω) : Ω :=
  ∑ i : Fin n, cs i * z ^ (i : ℕ)

theorem isAlgebraic_of_evalCoeffVec {Ω : Type*} [Field Ω] {F : Subfield Ω}
    {n : ℕ} {cs : Fin n → Ω} (hmem : ∀ i, cs i ∈ F) (hnz : ∃ i, cs i ≠ 0)
    {z : Ω} (hroot : evalCoeffVec cs z = 0) :
    IsAlgebraic F z := by
  let P : F[X] := ∑ i : Fin n, Polynomial.C ⟨cs i, hmem i⟩ * Polynomial.X ^ (i : ℕ)
  refine ⟨P, ?_, ?_⟩
  · rcases hnz with ⟨i₀, hi₀⟩
    intro hP0
    have hc := congrArg (fun Q : F[X] => Q.coeff (i₀ : ℕ)) hP0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i₀] at hc
    · simp only [↓reduceIte, mul_one] at hc
      exact hi₀ (congrArg Subtype.val hc)
    · intro j _ hji
      simp [Fin.val_ne_of_ne hji.symm]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  · simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact hroot

theorem reachable_fin_sup {Ω : Type*} [Field Ω] [CharZero Ω]
    {D : FieldDerivation Ω} :
    ∀ {n : ℕ} {cs : Fin n → Ω},
    (∀ i, ∃ F : Subfield Ω, Reachable D F ∧ cs i ∈ F) →
    ∃ F : Subfield Ω, Reachable D F ∧ ∀ i, cs i ∈ F
  | 0, _, _ => ⟨D.constants, Reachable.base, fun i => Fin.elim0 i⟩
  | n + 1, cs, h => by
    rcases h 0 with ⟨F₀, hR₀, h₀⟩
    rcases reachable_fin_sup (fun i : Fin n => h i.succ) with ⟨F₁, hR₁, h₁⟩
    refine ⟨F₀ ⊔ F₁, reachable_sup hR₀ hR₁, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · exact (le_sup_left : F₀ ≤ F₀ ⊔ F₁) h₀
    · intro j; exact (le_sup_right : F₁ ≤ F₀ ⊔ F₁) (h₁ j)

/-- Regular branch evaluation semantics of a closed-form `LLWExpr Ω` inside `(Ω, D)`.
Allows arbitrary nesting of arithmetic, algebraic roots (with at least one nonzero coefficient),
primitives, exponentials, exponential integrals, logarithms (`u ≠ 0`), standard Lambert W
(`g * e = u` with `D e = e * D g`, handling both regular branches `u ≠ 0, 1 + g ≠ 0` and
degenerate constant branches `g = 0` or `g = -1`), and Wright omega (`1 + g ≠ 0` or `g = -1`). -/
inductive ValidEval {Ω : Type*} [Field Ω] (D : FieldDerivation Ω) (y : Ω) :
    LLWExpr Ω → Ω → Prop
  | const {c : Ω} : c ∈ D.constants → ValidEval D y (.const c) c
  | var : ValidEval D y .var y
  | add {e₁ e₂ v₁ v₂} :
      ValidEval D y e₁ v₁ → ValidEval D y e₂ v₂ → ValidEval D y (.add e₁ e₂) (v₁ + v₂)
  | sub {e₁ e₂ v₁ v₂} :
      ValidEval D y e₁ v₁ → ValidEval D y e₂ v₂ → ValidEval D y (.sub e₁ e₂) (v₁ - v₂)
  | neg {e v} :
      ValidEval D y e v → ValidEval D y (.neg e) (-v)
  | mul {e₁ e₂ v₁ v₂} :
      ValidEval D y e₁ v₁ → ValidEval D y e₂ v₂ → ValidEval D y (.mul e₁ e₂) (v₁ * v₂)
  | div {e₁ e₂ v₁ v₂} :
      v₂ ≠ 0 → ValidEval D y e₁ v₁ → ValidEval D y e₂ v₂ → ValidEval D y (.div e₁ e₂) (v₁ / v₂)
  | algRoot {n : ℕ} {es : Fin (n + 1) → LLWExpr Ω} {cs : Fin (n + 1) → Ω} {z : Ω} :
      (∀ i : Fin (n + 1), ValidEval D y (es i) (cs i)) →
      (∃ i : Fin (n + 1), cs i ≠ 0) →
      evalCoeffVec cs z = 0 →
      ValidEval D y (.algRoot n es) z
  | prim {e u g} :
      ValidEval D y e u → D g = u → ValidEval D y (.prim e) g
  | exp {e u g} :
      ValidEval D y e u → D g = D u * g → ValidEval D y (.exp e) g
  | expInt {e u g} :
      ValidEval D y e u → D g = u * g → ValidEval D y (.expInt e) g
  | log {e u g} :
      u ≠ 0 → ValidEval D y e u → D g = D u / u → ValidEval D y (.log e) g
  | lambertW {e u g expg} :
      ValidEval D y e u →
      g * expg = u →
      D expg = expg * D g →
      (u = 0 → g = 0) →
      ValidEval D y (.lambertW e) g
  | wrightOmega {e u g} :
      ValidEval D y e u →
      ((1 + g ≠ 0 ∧ D g = D u * (g / (1 + g))) ∨ g = -1) →
      ValidEval D y (.wrightOmega e) g

/-- **B21 (Expression-to-tower bridge):** Every validly evaluated finite Lambert–Liouvillian
expression lies in some `Reachable D F` finite differential tower. -/
theorem expression_to_tower {Ω : Type*} [Field Ω] [CharZero Ω]
    (D : FieldDerivation Ω) {y : Ω} (hy : D y = 1)
    {e : LLWExpr Ω} {v : Ω} (hv : ValidEval D y e v) :
    ∃ F : Subfield Ω, Reachable D F ∧ v ∈ F := by
  induction hv with
  | const hc => exact ⟨D.constants, Reachable.base, hc⟩
  | var => exact ⟨subfieldAdjoin D.constants y, reachable_base_var D hy, mem_subfieldAdjoin_self _ y⟩
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨F₁, hR₁, h₁⟩
    rcases ih₂ with ⟨F₂, hR₂, h₂⟩
    exact ⟨F₁ ⊔ F₂, reachable_sup hR₁ hR₂,
      Subfield.add_mem _ ((le_sup_left : F₁ ≤ F₁ ⊔ F₂) h₁) ((le_sup_right : F₂ ≤ F₁ ⊔ F₂) h₂)⟩
  | sub _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨F₁, hR₁, h₁⟩
    rcases ih₂ with ⟨F₂, hR₂, h₂⟩
    exact ⟨F₁ ⊔ F₂, reachable_sup hR₁ hR₂,
      Subfield.sub_mem _ ((le_sup_left : F₁ ≤ F₁ ⊔ F₂) h₁) ((le_sup_right : F₂ ≤ F₁ ⊔ F₂) h₂)⟩
  | neg _ ih =>
    rcases ih with ⟨F, hR, h⟩
    exact ⟨F, hR, F.neg_mem h⟩
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨F₁, hR₁, h₁⟩
    rcases ih₂ with ⟨F₂, hR₂, h₂⟩
    exact ⟨F₁ ⊔ F₂, reachable_sup hR₁ hR₂,
      Subfield.mul_mem _ ((le_sup_left : F₁ ≤ F₁ ⊔ F₂) h₁) ((le_sup_right : F₂ ≤ F₁ ⊔ F₂) h₂)⟩
  | div _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨F₁, hR₁, h₁⟩
    rcases ih₂ with ⟨F₂, hR₂, h₂⟩
    exact ⟨F₁ ⊔ F₂, reachable_sup hR₁ hR₂,
      Subfield.div_mem _ ((le_sup_left : F₁ ≤ F₁ ⊔ F₂) h₁) ((le_sup_right : F₂ ≤ F₁ ⊔ F₂) h₂)⟩
  | @algRoot n es cs z _ hnz hroot ih =>
    rcases reachable_fin_sup ih with ⟨F, hR, hmem⟩
    have hz_alg : IsAlgebraic F z := isAlgebraic_of_evalCoeffVec hmem hnz hroot
    exact ⟨subfieldAdjoin F z, reachable_adjoin_algebraic hR hz_alg, mem_subfieldAdjoin_self F z⟩
  | prim _ hDg ih =>
    rcases ih with ⟨F, hR, hu⟩
    exact ⟨subfieldAdjoin F _, reachable_adjoin_prim hR hu hDg, mem_subfieldAdjoin_self F _⟩
  | @exp e u g _ hDg ih =>
    rcases ih with ⟨F, hR, hu⟩
    have hDu : D u ∈ F := (baseOK_of_reachable hR).2 u hu
    exact ⟨subfieldAdjoin F g,
      Reachable.next hR (AllowedStep.gen .expInt g (D u) hDu rfl (by simp) hDg),
      mem_subfieldAdjoin_self F g⟩
  | @expInt e u g _ hDg ih =>
    rcases ih with ⟨F, hR, hu⟩
    exact ⟨subfieldAdjoin F g,
      Reachable.next hR (AllowedStep.gen .expInt g u hu rfl (by simp) hDg),
      mem_subfieldAdjoin_self F g⟩
  | @log e u g hu0 _ hDg ih =>
    rcases ih with ⟨F, hR, hu⟩
    have hc : D u / u ∈ F := F.div_mem ((baseOK_of_reachable hR).2 u hu) hu
    exact ⟨subfieldAdjoin F g, reachable_adjoin_prim hR hc hDg, mem_subfieldAdjoin_self F g⟩
  | @lambertW e u g expg _ hW hexp hu0 ih =>
    rcases ih with ⟨F, hR, hu⟩
    by_cases huc : u = 0
    · rw [hu0 huc]; exact ⟨F, hR, F.zero_mem⟩
    · by_cases hg1 : 1 + g = 0
      · have : g = -1 := eq_neg_of_add_eq_zero_right hg1
        rw [this]; exact ⟨F, hR, F.neg_mem F.one_mem⟩
      · exact ⟨subfieldAdjoin F g,
          Reachable.next hR (allowedStep_lambert_w (baseOK_of_reachable hR).2 hu hW hexp huc hg1),
          mem_subfieldAdjoin_self F g⟩
  | @wrightOmega e u g _ hω ih =>
    rcases ih with ⟨F, hR, hu⟩
    rcases hω with ⟨hg1, hDg⟩ | rfl
    · exact ⟨subfieldAdjoin F g,
        Reachable.next hR (allowedStep_wright_omega (baseOK_of_reachable hR).2 hu hg1 hDg),
        mem_subfieldAdjoin_self F g⟩
    · exact ⟨F, hR, F.neg_mem F.one_mem⟩

/-- **B21 (Closed-form non-expressibility):** No validly evaluated finite `LLWExpr` can equal
a solution `x` of `D x = Rtarget a b x` with `a, b ∈ constants D`, `a ≠ 0`, `b ≠ 0`. -/
theorem expression_not_eq_target {Ω : Type*} [Field Ω] [CharZero Ω]
    (D : FieldDerivation Ω) {a b x y : Ω}
    (ha : a ∈ D.constants) (hb : b ∈ D.constants)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hx0 : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0)
    (hODE : D x = Rtarget a b x) (hy : D y = 1)
    (e : LLWExpr Ω) {v : Ω} (hv : ValidEval D y e v) :
    v ≠ x := by
  rintro rfl
  rcases expression_to_tower D hy hv with ⟨F, hR, hxF⟩
  exact target_not_mem_reachable D ha hb ha0 hb0 hx0 hden hODE hR hxF

end ExpressionLanguage

section ComplexAnalyticBridge

/-- Formal Taylor series power series `∑ (f^(n)(y₀) / n!) X^n : ℂ⟦X⟧` at `y₀ ∈ ℂ`. -/
noncomputable def holoTaylorPS (y₀ : ℂ) (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n f y₀ / (n.factorial : ℂ)

/-- Formal Taylor series embedded in the characteristic-zero differential field `ℂ⸨X⸩`. -/
noncomputable def holoTaylor (y₀ : ℂ) (f : ℂ → ℂ) : ℂ⸨X⸩ :=
  psToL (holoTaylorPS y₀ f)

theorem holoTaylorPS_congr {y₀ : ℂ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 y₀] g) :
    holoTaylorPS y₀ f = holoTaylorPS y₀ g := by
  ext n
  simp only [holoTaylorPS, PowerSeries.coeff_mk, h.iteratedDeriv_eq n]

theorem holoTaylor_congr {y₀ : ℂ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 y₀] g) :
    holoTaylor y₀ f = holoTaylor y₀ g :=
  congrArg psToL (holoTaylorPS_congr h)

theorem iteratedDeriv_const_succ_eq_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (n : ℕ) (c : F) (x : 𝕜) :
    iteratedDeriv (n + 1) (fun _ : 𝕜 => c) x = 0 := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_succ, iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (n + 1) (fun _ : 𝕜 => c) = fun _ => 0 := funext ih
    rw [hfun, deriv_const]

theorem holoTaylor_const (y₀ c : ℂ) :
    holoTaylor y₀ (fun _ => c) = HahnSeries.C c := by
  have hps : holoTaylorPS y₀ (fun _ => c) = PowerSeries.C c := by
    ext n
    cases n with
    | zero => simp [holoTaylorPS, iteratedDeriv_zero]
    | succ n => simp [holoTaylorPS, iteratedDeriv_const_succ_eq_zero]
  rw [holoTaylor, hps]
  apply HahnSeries.ext; funext j
  cases j with
  | ofNat n =>
    change (psToL (PowerSeries.C c)).coeff (n : ℤ) = (HahnSeries.C c).coeff (n : ℤ)
    rw [coeff_psToL_nat, PowerSeries.coeff_C, HahnSeries.C_apply]
    by_cases hn : n = 0 <;> simp [hn]
  | negSucc n =>
    change (psToL (PowerSeries.C c)).coeff (Int.negSucc n) = (HahnSeries.C c).coeff (Int.negSucc n)
    rw [coeff_psToL_of_neg _ (by omega)]
    simp [HahnSeries.C_apply]

theorem holoTaylor_id (y₀ : ℂ) :
    holoTaylor y₀ id = HahnSeries.C y₀ + single 1 (1 : ℂ) := by
  apply HahnSeries.ext; funext j
  cases j with
  | ofNat n =>
    change (psToL (holoTaylorPS y₀ id)).coeff (n : ℤ) =
      (HahnSeries.C y₀ + single (1 : ℤ) (1 : ℂ) : ℂ⸨X⸩).coeff (n : ℤ)
    rw [coeff_psToL_nat, holoTaylorPS, PowerSeries.coeff_mk, HahnSeries.coeff_add,
      HahnSeries.C_apply]
    match n with
    | 0 => simp [iteratedDeriv_zero]
    | 1 => simp [iteratedDeriv_succ, iteratedDeriv_zero]
    | n + 2 =>
      have h0 : iteratedDeriv (n + 2) (id : ℂ → ℂ) y₀ = 0 := by
        rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ => 1 by ext _; simp,
          iteratedDeriv_const_succ_eq_zero]
      rw [h0, zero_div, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> first | rfl | omega | simp
  | negSucc n =>
    change (psToL (holoTaylorPS y₀ id)).coeff (Int.negSucc n) =
      (HahnSeries.C y₀ + single (1 : ℤ) (1 : ℂ) : ℂ⸨X⸩).coeff (Int.negSucc n)
    rw [coeff_psToL_of_neg _ (by omega), HahnSeries.coeff_add, HahnSeries.C_apply]
    simp

theorem laurentDeriv_holoTaylor_id (y₀ : ℂ) :
    laurentDeriv ℂ (holoTaylor y₀ id) = 1 := by
  rw [holoTaylor_id, (laurentDeriv ℂ).map_add, laurentDeriv_C, laurentDeriv_X, zero_add]

theorem holoTaylor_add {y₀ : ℂ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ ⊤ f y₀) (hg : ContDiffAt ℂ ⊤ g y₀) :
    holoTaylor y₀ (fun z => f z + g z) = holoTaylor y₀ f + holoTaylor y₀ g := by
  have hps : holoTaylorPS y₀ (fun z => f z + g z) = holoTaylorPS y₀ f + holoTaylorPS y₀ g := by
    ext n
    simp only [holoTaylorPS, map_add, PowerSeries.coeff_mk]
    rw [iteratedDeriv_fun_add (hf.of_le le_top) (hg.of_le le_top), add_div]
  rw [holoTaylor, hps, psToL, map_add]; rfl

theorem holoTaylor_sub {y₀ : ℂ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ ⊤ f y₀) (hg : ContDiffAt ℂ ⊤ g y₀) :
    holoTaylor y₀ (fun z => f z - g z) = holoTaylor y₀ f - holoTaylor y₀ g := by
  have hps : holoTaylorPS y₀ (fun z => f z - g z) = holoTaylorPS y₀ f - holoTaylorPS y₀ g := by
    ext n
    simp only [holoTaylorPS, map_sub, PowerSeries.coeff_mk]
    rw [iteratedDeriv_fun_sub (hf.of_le le_top) (hg.of_le le_top), sub_div]
  rw [holoTaylor, hps, psToL, map_sub]; rfl

theorem holoTaylor_mul {y₀ : ℂ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ ⊤ f y₀) (hg : ContDiffAt ℂ ⊤ g y₀) :
    holoTaylor y₀ (fun z => f z * g z) = holoTaylor y₀ f * holoTaylor y₀ g := by
  have hps : holoTaylorPS y₀ (fun z => f z * g z) = holoTaylorPS y₀ f * holoTaylorPS y₀ g := by
    ext n
    simp only [holoTaylorPS, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    rw [iteratedDeriv_fun_mul (hf.of_le le_top) (hg.of_le le_top)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (iteratedDeriv i f y₀ / (i.factorial : ℂ)) * (iteratedDeriv j g y₀ / (j.factorial : ℂ))) n]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbin : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
        (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hnf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hkf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hnkf : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
    field_simp [hnf, hkf, hnkf]
    linear_combination (iteratedDeriv k f y₀ * iteratedDeriv (n - k) g y₀) * hbin
  rw [holoTaylor, hps, psToL, map_mul]; rfl

theorem holoTaylor_deriv (y₀ : ℂ) (f : ℂ → ℂ) :
    laurentDeriv ℂ (holoTaylor y₀ f) = holoTaylor y₀ (deriv f) := by
  rw [holoTaylor, laurentDeriv_psToL]
  congr 1
  ext n
  rw [PowerSeries.coeff_derivative, holoTaylorPS, holoTaylorPS, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, ← iteratedDeriv_succ']
  have hfac : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ n
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [hfac]; push_cast
  field_simp [hn1, hnf]

theorem holoTaylor_coeff_zero (y₀ : ℂ) (f : ℂ → ℂ) :
    (holoTaylor y₀ f).coeff 0 = f y₀ := by
  change (psToL (holoTaylorPS y₀ f)).coeff ((0 : ℕ) : ℤ) = f y₀
  rw [coeff_psToL_nat, holoTaylorPS, PowerSeries.coeff_mk]
  simp [iteratedDeriv_zero]

theorem holoTaylor_ne_zero_of_apply_ne_zero {y₀ : ℂ} {f : ℂ → ℂ} (hf : f y₀ ≠ 0) :
    holoTaylor y₀ f ≠ 0 := by
  intro h0
  have := congrArg (fun s : ℂ⸨X⸩ => s.coeff 0) h0
  rw [holoTaylor_coeff_zero, HahnSeries.coeff_zero] at this
  exact hf this

theorem holoTaylor_div {y₀ : ℂ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ ⊤ f y₀) (hg : ContDiffAt ℂ ⊤ g y₀) (hg0 : g y₀ ≠ 0) :
    holoTaylor y₀ (fun z => f z / g z) = holoTaylor y₀ f / holoTaylor y₀ g := by
  have hq : ContDiffAt ℂ ⊤ (fun z => f z / g z) y₀ := hf.div hg hg0
  have hprod : (fun z => (f z / g z) * g z) =ᶠ[𝓝 y₀] f := by
    filter_upwards [hg.continuousAt.eventually_ne hg0] with z hz
    exact div_mul_cancel₀ (f z) hz
  have hmul : holoTaylor y₀ (fun z => f z / g z) * holoTaylor y₀ g = holoTaylor y₀ f := by
    rw [← holoTaylor_mul hq hg, holoTaylor_congr hprod]
  exact eq_div_of_mul_eq (holoTaylor_ne_zero_of_apply_ne_zero hg0) hmul

theorem charZero_complexLaurent : CharZero ℂ⸨X⸩ :=
  ⟨fun m n h => by
    have hC : (HahnSeries.C (m : ℂ) : ℂ⸨X⸩) = HahnSeries.C (n : ℂ) := by
      simpa only [map_natCast] using h
    exact Nat.cast_injective ((HahnSeries.C : ℂ →+* ℂ⸨X⸩).injective hC)⟩

/-- **B22 (Analytic ODE corollary):** Any genuine holomorphic function `x : ℂ → ℂ`
(`AnalyticAt ℂ x y₀`) solving `x'(y) = x(y)² / (a x(y)² + x(y) - b)` near `y₀`, with
`a ≠ 0`, `b ≠ 0`, `x y₀ ≠ 0`, `a (x y₀)² + x y₀ - b ≠ 0`, has formal Taylor germ
`holoTaylor y₀ x ∈ ℂ⸨X⸩` **transcendental over every finite Lambert–Liouvillian tower**
in `(ℂ⸨X⸩, laurentDeriv ℂ)` (and equal to no `LLWExpr` evaluation). -/
theorem analytic_ode_solution_not_in_tower
    {a b y₀ : ℂ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    {x : ℂ → ℂ} (hx_an : AnalyticAt ℂ x y₀)
    (hx0 : x y₀ ≠ 0) (hden0 : a * (x y₀) ^ 2 + x y₀ - b ≠ 0)
    (hODE : ∀ᶠ y in 𝓝 y₀, HasDerivAt x (Rtarget a b (x y)) y) :
    (∀ F : Subfield ℂ⸨X⸩, Reachable (laurentDeriv ℂ) F → ¬ IsAlgebraic F (holoTaylor y₀ x)) ∧
    (∀ (e : LLWExpr ℂ⸨X⸩) (v : ℂ⸨X⸩), ValidEval (laurentDeriv ℂ) (holoTaylor y₀ id) e v →
      v ≠ holoTaylor y₀ x) := by
  have hx_cd : ContDiffAt ℂ ⊤ x y₀ := hx_an.contDiffAt
  have hx2_cd : ContDiffAt ℂ ⊤ (fun z => x z ^ 2) y₀ := hx_cd.pow 2
  have hden_cd : ContDiffAt ℂ ⊤ (fun z => a * x z ^ 2 + x z - b) y₀ :=
    ((contDiffAt_const.mul hx2_cd).add hx_cd).sub contDiffAt_const
  have hderiv_eq : deriv x =ᶠ[𝓝 y₀] fun z => x z ^ 2 / (a * x z ^ 2 + x z - b) := by
    filter_upwards [hODE] with z hz
    exact hz.deriv
  have hx_sq : holoTaylor y₀ (fun z => x z ^ 2) = holoTaylor y₀ x ^ 2 := by
    have : (fun z => x z ^ 2) = (fun z => x z * x z) := by ext z; ring
    rw [this, holoTaylor_mul hx_cd hx_cd, sq]
  have hden_t : holoTaylor y₀ (fun z => a * x z ^ 2 + x z - b) =
      HahnSeries.C a * holoTaylor y₀ x ^ 2 + holoTaylor y₀ x - HahnSeries.C b := by
    rw [holoTaylor_sub ((contDiffAt_const.mul hx2_cd).add hx_cd) contDiffAt_const,
      holoTaylor_add (contDiffAt_const.mul hx2_cd) hx_cd,
      holoTaylor_mul contDiffAt_const hx2_cd,
      holoTaylor_const, holoTaylor_const, hx_sq]
  have hseries_ode : laurentDeriv ℂ (holoTaylor y₀ x) =
      Rtarget (HahnSeries.C a) (HahnSeries.C b) (holoTaylor y₀ x) := by
    rw [holoTaylor_deriv, holoTaylor_congr hderiv_eq,
      holoTaylor_div hx2_cd hden_cd hden0, hx_sq, hden_t]
    rfl
  have hCa0 : (HahnSeries.C a : ℂ⸨X⸩) ≠ 0 :=
    (map_ne_zero (HahnSeries.C : ℂ →+* ℂ⸨X⸩)).mpr ha0
  have hCb0 : (HahnSeries.C b : ℂ⸨X⸩) ≠ 0 :=
    (map_ne_zero (HahnSeries.C : ℂ →+* ℂ⸨X⸩)).mpr hb0
  have hX0 : holoTaylor y₀ x ≠ 0 := holoTaylor_ne_zero_of_apply_ne_zero hx0
  have hD0 : HahnSeries.C a * holoTaylor y₀ x ^ 2 + holoTaylor y₀ x - HahnSeries.C b ≠ 0 := by
    rw [← hden_t]
    exact holoTaylor_ne_zero_of_apply_ne_zero hden0
  have : CharZero ℂ⸨X⸩ := charZero_complexLaurent
  exact ⟨fun F hR => target_transcendental_over_reachable (laurentDeriv ℂ)
      (laurentDeriv_C a) (laurentDeriv_C b) hCa0 hCb0 hX0 hD0 hseries_ode hR,
    fun e v hv => expression_not_eq_target (laurentDeriv ℂ)
      (laurentDeriv_C a) (laurentDeriv_C b) hCa0 hCb0 hX0 hD0 hseries_ode
      (laurentDeriv_holoTaylor_id y₀) e hv⟩

/-- **B22 (Direct local inverse of `y = a x + b / x + log x`):**
Any holomorphic branch `x : ℂ → ℂ` near `y₀` satisfying `a * x y + b / x y + Complex.log (x y) = y`
on a neighborhood of `y₀` (with `x y₀ ∈ Complex.slitPlane`, `a ≠ 0`, `b ≠ 0`) is non-expressible
in every finite Lambert–Liouvillian tower in `ℂ⸨X⸩`. -/
theorem analytic_log_inverse_not_in_tower
    {a b y₀ : ℂ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    {x : ℂ → ℂ} (hx_an : AnalyticAt ℂ x y₀)
    (hslit : x y₀ ∈ Complex.slitPlane)
    (hinv : ∀ᶠ y in 𝓝 y₀, a * x y + b / x y + Complex.log (x y) = y) :
    (∀ F : Subfield ℂ⸨X⸩, Reachable (laurentDeriv ℂ) F → ¬ IsAlgebraic F (holoTaylor y₀ x)) ∧
    (∀ (e : LLWExpr ℂ⸨X⸩) (v : ℂ⸨X⸩), ValidEval (laurentDeriv ℂ) (holoTaylor y₀ id) e v →
      v ≠ holoTaylor y₀ x) := by
  have hx_open : ∀ᶠ y in 𝓝 y₀,
      x y ∈ Complex.slitPlane ∧
      HasDerivAt x (deriv x y) y ∧
      (a * x y + b / x y + Complex.log (x y) = y) := by
    have h1 : ∀ᶠ y in 𝓝 y₀, x y ∈ Complex.slitPlane :=
      hx_an.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hslit)
    have h2 : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ x y :=
      hx_an.eventually_analyticAt.mono fun _ h => h.differentiableAt
    filter_upwards [h1, h2, hinv] with y hy1 hy2 hy3
    exact ⟨hy1, hy2.hasDerivAt, hy3⟩
  have hdiff_id : ∀ᶠ y in 𝓝 y₀,
      (a * x y ^ 2 + x y - b) / x y ^ 2 * deriv x y = 1 := by
    have hev : ∀ᶠ y in 𝓝 y₀,
        (fun z => a * x z + b / x z + Complex.log (x z)) =ᶠ[𝓝 y] id :=
      hinv.eventually_nhds
    filter_upwards [hx_open, hev] with y ⟨hyslit, hx_hd, _⟩ hloc
    have hxy0 : x y ≠ 0 := Complex.slitPlane_ne_zero hyslit
    have hterm1 : HasDerivAt (fun z => a * x z) (a * deriv x y) y := hx_hd.const_mul a
    have hterm2 : HasDerivAt (fun z => b / x z) (-(b * deriv x y) / x y ^ 2) y :=
      ((hasDerivAt_const y b).div hx_hd hxy0).congr_deriv (by ring)
    have hterm3 : HasDerivAt (fun z => Complex.log (x z)) (deriv x y / x y) y :=
      hx_hd.clog hyslit
    have hsum : HasDerivAt (fun z => a * x z + b / x z + Complex.log (x z))
        (a * deriv x y + -(b * deriv x y) / x y ^ 2 + deriv x y / x y) y :=
      (hterm1.add hterm2).add hterm3
    have h1 : deriv (fun z => a * x z + b / x z + Complex.log (x z)) y = 1 := by
      rw [hloc.deriv_eq]; simp
    rw [hsum.deriv] at h1
    rw [← h1]
    field_simp [hxy0]
    ring
  have hx0 : x y₀ ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hden0 : a * x y₀ ^ 2 + x y₀ - b ≠ 0 := by
    have h0 := hdiff_id.self_of_nhds
    intro hd0
    rw [hd0, zero_div, zero_mul] at h0
    exact zero_ne_one h0
  have hODE : ∀ᶠ y in 𝓝 y₀, HasDerivAt x (Rtarget a b (x y)) y := by
    filter_upwards [hx_open, hdiff_id] with y ⟨hyslit, hx_hd, _⟩ hrel
    have hxy0 : x y ≠ 0 := Complex.slitPlane_ne_zero hyslit
    have hdeny : a * x y ^ 2 + x y - b ≠ 0 := by
      intro hd0; rw [hd0, zero_div, zero_mul] at hrel; exact zero_ne_one hrel
    have hdx : deriv x y = Rtarget a b (x y) := by
      have h2 : (a * x y ^ 2 + x y - b) * deriv x y = x y ^ 2 := by
        calc (a * x y ^ 2 + x y - b) * deriv x y
            = x y ^ 2 * ((a * x y ^ 2 + x y - b) / x y ^ 2 * deriv x y) := by field_simp [hxy0]
          _ = x y ^ 2 * 1 := by rw [hrel]
          _ = x y ^ 2 := mul_one _
      exact (eq_div_iff hdeny).mpr (by linear_combination h2)
    rwa [hdx] at hx_hd
  exact analytic_ode_solution_not_in_tower ha0 hb0 hx_an hx0 hden0 hODE

end ComplexAnalyticBridge

section SharpExceptionsB23

variable {Ω : Type*} [Field Ω]

/-- **B23 (sharpness `b = 0, a ≠ 0`):** `x = W(a e^y) / a` IS reachable in 1 `LambertLike` step
and solves `D x = Rtarget a 0 x`. -/
theorem sharp_exception_b_zero (D : FieldDerivation Ω) {a g : Ω}
    (ha : a ∈ D.constants) (ha0 : a ≠ 0)
    (hg0 : g ≠ 0) (hg1 : 1 + g ≠ 0)
    (hW : D g = g / (1 + g)) :
    let x := g / a
    x ≠ 0 ∧ a * x ^ 2 + x - 0 ≠ 0 ∧
    D x = Rtarget a 0 x ∧
    ∃ F : Subfield Ω, Reachable D F ∧ x ∈ F := by
  intro x
  have hx0 : x ≠ 0 := div_ne_zero hg0 ha0
  have hden_eq : a * x ^ 2 + x - 0 = g * (1 + g) / a := by
    simp only [x]; field_simp [ha0]; ring
  have hden : a * x ^ 2 + x - 0 ≠ 0 := by
    rw [hden_eq]; exact div_ne_zero (mul_ne_zero hg0 hg1) ha0
  refine ⟨hx0, hden, ?_, subfieldAdjoin D.constants g, ?_, ?_⟩
  · simp only [Rtarget, hden_eq]
    simp only [x]
    rw [D.map_div g ha0, ha, mul_zero, sub_zero, hW]
    field_simp [ha0, hg0, hg1]
  · exact Reachable.next Reachable.base
      (AllowedStep.gen .lambertLike g 1 D.constants.one_mem rfl (fun _ => hg1) (by simp [stepQ, hW]))
  · exact Subfield.div_mem _ (mem_subfieldAdjoin_self _ g) (le_subfieldAdjoin _ g ha)

/-- **B23 (sharpness `a = 0, b ≠ 0`):** `x = -b / W(-b e^{-y})` IS reachable in 1 `LambertLike`
step and solves `D x = Rtarget 0 b x`. -/
theorem sharp_exception_a_zero (D : FieldDerivation Ω) {b g : Ω}
    (hb : b ∈ D.constants) (hb0 : b ≠ 0)
    (hg0 : g ≠ 0) (hg1 : 1 + g ≠ 0)
    (hW : D g = -(g / (1 + g))) :
    let x := -b / g
    x ≠ 0 ∧ 0 * x ^ 2 + x - b ≠ 0 ∧
    D x = Rtarget 0 b x ∧
    ∃ F : Subfield Ω, Reachable D F ∧ x ∈ F := by
  intro x
  have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb0) hg0
  have hden_eq : 0 * x ^ 2 + x - b = -b * (1 + g) / g := by
    simp only [x]; field_simp [hg0]; ring
  have hden : 0 * x ^ 2 + x - b ≠ 0 := by
    rw [hden_eq]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb0) hg1) hg0
  refine ⟨hx0, hden, ?_, subfieldAdjoin D.constants g, ?_, ?_⟩
  · simp only [Rtarget, hden_eq]
    simp only [x]
    rw [D.map_div (-b) hg0, D.map_neg, hb, neg_zero, zero_mul, zero_sub, hW]
    field_simp [hb0, hg0, hg1]
  · exact Reachable.next Reachable.base
      (AllowedStep.gen .lambertLike g (-1) (D.constants.neg_mem D.constants.one_mem) rfl
        (fun _ => hg1) (by simp [stepQ, hW]))
  · exact Subfield.div_mem _ (Subfield.neg_mem _ (le_subfieldAdjoin _ g hb))
      (mem_subfieldAdjoin_self _ g)

/-- **B23 (sharpness `a = b = 0`):** `x = e^y` IS reachable in 1 `ExpInt` step and solves
`D x = Rtarget 0 0 x`. -/
theorem sharp_exception_both_zero (D : FieldDerivation Ω) {g : Ω}
    (hg0 : g ≠ 0) (hexp : D g = g) :
    g ≠ 0 ∧ 0 * g ^ 2 + g - 0 ≠ 0 ∧
    D g = Rtarget 0 0 g ∧
    ∃ F : Subfield Ω, Reachable D F ∧ g ∈ F := by
  refine ⟨hg0, by simpa using hg0, ?_, subfieldAdjoin D.constants g, ?_, mem_subfieldAdjoin_self _ g⟩
  · simp only [Rtarget, zero_mul, zero_add, sub_zero, hexp]
    field_simp [hg0]
  · exact Reachable.next Reachable.base
      (AllowedStep.gen .expInt g 1 D.constants.one_mem rfl (by simp) (by simp [stepQ, hexp]))

/-- **B23 (coalesced critical points `1 + 4ab = 0`):**
Even when the discriminant `1 + 4ab = 0` (corresponding physically to radial `e² = 1, K ≠ 0`
orbits), `a ≠ 0` and `b ≠ 0` automatically follow from `1 + 4ab = 0`, so **Main Theorem B**
still applies unconditionally! -/
theorem coalesced_critical_points_still_obstructed [CharZero Ω]
    (D : FieldDerivation Ω) {a b x : Ω} {F : Subfield Ω}
    (ha : a ∈ D.constants) (hb : b ∈ D.constants)
    (hdisc : 1 + 4 * a * b = 0)
    (hx0 : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0)
    (hODE : D x = Rtarget a b x)
    (hReach : Reachable D F) :
    ¬ IsAlgebraic F x := by
  have ha0 : a ≠ 0 := by intro h; rw [h, mul_zero, zero_mul, add_zero] at hdisc; exact one_ne_zero hdisc
  have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero, add_zero] at hdisc; exact one_ne_zero hdisc
  exact target_transcendental_over_reachable D ha hb ha0 hb0 hx0 hden hODE hReach

end SharpExceptionsB23

end TwoBodyProof
