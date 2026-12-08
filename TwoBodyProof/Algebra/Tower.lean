import TwoBodyProof.Algebra.PoleObstruction

/-!
# Central Theorem B: Finite Lambert–Liouvillian Tower Obstruction (B04, B17–B19)

Proves **Main Theorem B** unconditionally in an arbitrary characteristic-zero differential
field `(Ω, D)` with constants `C = D.constants = ker D`:

- `AllowedStep D F G`: allows arbitrary algebraic extensions (`Alg`), primitives (`Prim`),
  exponentials of integrals (`ExpInt`), and Lambert-W-like extensions (`LambertLike`, with
  explicit `1 + g ≠ 0` hypothesis preventing Lean's division-by-zero totalization).
- `Reachable D F`: arbitrary finite tower starting from `D.constants`.
- `baseOK_of_reachable`: automatically proves `BaseOK D F` (`D.constants ≤ F ∧ D.Stable F`)
  for every reachable subfield (using **B02** for `Alg` steps — no extra assumption needed!).
- `reachable_sup`: merging two finite towers `F` and `E` yields a finite tower `F ⊔ E`
  (needed for vector components in **Main Theorem D**).
- `reachable_rescale`: nonzero constant rescaling of `D` preserves `Reachable`.
- `lambert_w_ode` (**B04**): if `g * e = h` with `D e = e * D g`, `h ≠ 0`, `1 + g ≠ 0`, then
  `D g = (D h / h) * (g / (1 + g))` (a `LambertLike` step!).
- `allowedStep_wright_omega`: if `D g = D h * (g / (1 + g))`, directly a `LambertLike` step.
- `target_transcendental_over_reachable` (**Main Theorem B**, inductive form):
  if `a, b ∈ D.constants`, `a ≠ 0`, `b ≠ 0`, `x ≠ 0`, `a * x^2 + x - b ≠ 0`,
  `D x = Rtarget a b x`, and `Reachable D F`, then `¬ IsAlgebraic F x` (and `x ∉ F`).
- `main_theorem_B_finite_tower` (**Main Theorem B**, explicit `Fin (N + 1)` indexed tower
  starting at `C(y)` with `D y = 1`): for every finite `N` and every allowed tower
  `C(y) = F 0 ≤ F 1 ≤ ... ≤ F N`, `x` is transcendental over `F i` for all `i : Fin (N + 1)`,
  and in particular `x ∉ F ⟨N, ...⟩`.
-/

namespace TwoBodyProof

section AllowedTowers

variable {Ω : Type*} [Field Ω] (D : FieldDerivation Ω)

/-- Algebraic field extension predicate inside `Ω`. -/
def AlgExtension (F G : Subfield Ω) : Prop :=
  F ≤ G ∧ ∀ z ∈ G, IsAlgebraic F z

/-- One permitted step in a Lambert–Liouvillian differential tower. -/
inductive AllowedStep (F G : Subfield Ω) : Prop
  | alg : AlgExtension F G → AllowedStep F G
  | gen (kind : StepKind) (g c : Ω) :
      c ∈ F →
      G = subfieldAdjoin F g →
      (kind = .lambertLike → 1 + g ≠ 0) →
      D g = c * stepQ kind g →
      AllowedStep F G

/-- Arbitrary finite Lambert–Liouvillian differential tower starting from `D.constants`. -/
inductive Reachable : Subfield Ω → Prop
  | base : Reachable D.constants
  | next {F G : Subfield Ω} : Reachable F → AllowedStep D F G → Reachable G

theorem allowedStep_le {D : FieldDerivation Ω} {F G : Subfield Ω}
    (h : AllowedStep D F G) : F ≤ G := by
  cases h with
  | alg halg => exact halg.1
  | gen _ g _ _ hG _ _ => rw [hG]; exact le_subfieldAdjoin F g

/-- `BaseOK` (`D.constants ≤ F ∧ D.Stable F`) is automatically preserved by every `AllowedStep`. -/
theorem baseOK_of_allowedStep [CharZero Ω] {D : FieldDerivation Ω} {F G : Subfield Ω}
    (hF : D.BaseOK F) (hstep : AllowedStep D F G) : D.BaseOK G := by
  refine ⟨le_trans hF.1 (allowedStep_le hstep), ?_⟩
  cases hstep with
  | alg halg =>
    exact D.stable_of_isAlgebraic halg.1 halg.2 hF.2
  | gen kind g c hc hG _ hDg =>
    rw [hG]
    exact D.stable_closure fun z hz => by
      rcases hz with hzg | hz
      · rw [hzg, hDg]
        exact (subfieldAdjoin F g).mul_mem (le_subfieldAdjoin F g hc) (stepQ_mem_adjoin F kind g)
      · exact le_subfieldAdjoin F g (hF.2 z hz)

theorem baseOK_of_reachable [CharZero Ω] {D : FieldDerivation Ω} {F : Subfield Ω}
    (hR : Reachable D F) : D.BaseOK F := by
  induction hR with
  | base => exact D.baseOK_constants
  | next _ hstep ih => exact baseOK_of_allowedStep ih hstep

theorem constants_le_of_reachable [CharZero Ω] {D : FieldDerivation Ω} {F : Subfield Ω}
    (hR : Reachable D F) : D.constants ≤ F :=
  (baseOK_of_reachable hR).1

/-- Joining two subfields: `F ⊔ E` stays algebraic over `F ⊔ E₀` if `E` is algebraic over `E₀`. -/
theorem algExtension_sup_left {F E₀ E : Subfield Ω} (h : AlgExtension E₀ E) :
    AlgExtension (F ⊔ E₀) (F ⊔ E) := by
  refine ⟨sup_le_sup_left h.1 F, ?_⟩
  let FE : Subfield Ω := F ⊔ E₀
  let A : Subfield Ω := {
    carrier := {z : Ω | IsAlgebraic FE z}
    zero_mem' := isAlgebraic_zero
    one_mem' := isAlgebraic_one
    add_mem' {x y} hx hy := (hx.isIntegral.add hy.isIntegral).isAlgebraic
    neg_mem' {x} hx := hx.isIntegral.neg.isAlgebraic
    mul_mem' {x y} hx hy := (hx.isIntegral.mul hy.isIntegral).isAlgebraic
    inv_mem' {x} hx := by
      change IsAlgebraic FE x⁻¹
      by_cases hx0 : x = 0
      · simpa [hx0] using isAlgebraic_zero
      · have hinv : x⁻¹ ∈ subfieldAdjoin FE x :=
          (subfieldAdjoin FE x).inv_mem (mem_subfieldAdjoin_self FE x)
        rcases exists_aeval_of_mem_subfieldAdjoin_algebraic FE hx hinv with ⟨p, hp⟩
        rw [← hp]
        exact (isIntegral_aeval_poly hx.isIntegral p).isAlgebraic
  }
  have hle : F ⊔ E ≤ A := sup_le
    (fun z hz => isAlgebraic_algebraMap (⟨z, (le_sup_left : F ≤ FE) hz⟩ : FE))
    (fun z hz => by
      rcases h.2 z hz with ⟨P, hP0, hPz⟩
      let incl : E₀ →+* FE := Subfield.inclusion le_sup_right
      have hincl : Function.Injective incl := incl.injective
      refine ⟨P.map incl, ?_, ?_⟩
      · intro h0; apply hP0
        refine Polynomial.ext fun i => hincl ?_
        simpa [Polynomial.coeff_map] using congrArg (fun Q => Q.coeff i) h0
      · have : ∀ Q : Polynomial E₀, Polynomial.aeval z (Q.map incl) = Polynomial.aeval z Q := by
          intro Q
          induction Q using Polynomial.induction_on' with
          | add Q₁ Q₂ ih₁ ih₂ =>
            rw [Polynomial.map_add, _root_.map_add, _root_.map_add, ih₁, ih₂]
          | monomial n a =>
            rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
            rfl
        rw [this P, hPz])
  exact fun z hz => hle hz

theorem sup_subfieldAdjoin {F E : Subfield Ω} (g : Ω) :
    F ⊔ subfieldAdjoin E g = subfieldAdjoin (F ⊔ E) g := by
  apply le_antisymm
  · exact sup_le
      (le_trans le_sup_left (le_subfieldAdjoin (F ⊔ E) g))
      (subfieldAdjoin_le (le_trans le_sup_right (le_subfieldAdjoin (F ⊔ E) g))
        (mem_subfieldAdjoin_self (F ⊔ E) g))
  · exact subfieldAdjoin_le
      (sup_le_sup_left (le_subfieldAdjoin E g) F)
      ((le_sup_right : subfieldAdjoin E g ≤ F ⊔ subfieldAdjoin E g) (mem_subfieldAdjoin_self E g))

/-- Tower-merging lemma: the compositum `F ⊔ E` of two reachable subfields is reachable. -/
theorem reachable_sup [CharZero Ω] {D : FieldDerivation Ω} {F E : Subfield Ω}
    (hF : Reachable D F) (hE : Reachable D E) : Reachable D (F ⊔ E) := by
  induction hE with
  | base =>
    have : F ⊔ D.constants = F := sup_eq_left.mpr (constants_le_of_reachable hF)
    rwa [this]
  | next _ hstep ih =>
    cases hstep with
    | alg halg =>
      exact Reachable.next ih (AllowedStep.alg (algExtension_sup_left halg))
    | gen kind g c hc hG h1 hDg =>
      rw [hG, sup_subfieldAdjoin]
      exact Reachable.next ih (AllowedStep.gen kind g c
        ((le_sup_right : _ ≤ F ⊔ _) hc) rfl h1 hDg)

/-- Helper: reachability is invariant under rescaling `D` by a nonzero constant `α ∈ D.constants`. -/
theorem reachable_rescale [CharZero Ω] {D : FieldDerivation Ω} {α : Ω}
    (hα : α ∈ D.constants) (hα0 : α ≠ 0) {F : Subfield Ω} (hR : Reachable D F) :
    Reachable (D.rescale α) F := by
  have hconst : (D.rescale α).constants = D.constants := D.constants_rescale hα0
  induction hR with
  | base => rw [← hconst]; exact Reachable.base
  | next hRF hstep ih =>
    cases hstep with
    | alg halg => exact Reachable.next ih (AllowedStep.alg halg)
    | gen kind g c hc hG h1 hDg =>
      have hαF : α ∈ _ := constants_le_of_reachable hRF hα
      refine Reachable.next ih (AllowedStep.gen kind g (α * c) (Subfield.mul_mem _ hαF hc) hG h1 ?_)
      simp only [FieldDerivation.rescale_apply, hDg]
      ring

/-- Convenience: adjoining a `y` with `D y = 1` from `D.constants` is reachable (1 `Prim` step). -/
theorem reachable_base_var (D : FieldDerivation Ω) {y : Ω} (hy : D y = 1) :
    Reachable D (subfieldAdjoin D.constants y) :=
  Reachable.next Reachable.base
    (AllowedStep.gen .prim y 1 D.constants.one_mem rfl (by simp) (by simp [stepQ, hy]))

/-- Convenience: adjoining a single algebraic element over a reachable subfield stays reachable. -/
theorem reachable_adjoin_algebraic {D : FieldDerivation Ω} {F : Subfield Ω}
    (hF : Reachable D F) {z : Ω} (hz : IsAlgebraic F z) :
    Reachable D (subfieldAdjoin F z) := by
  refine Reachable.next hF (AllowedStep.alg ⟨le_subfieldAdjoin F z, ?_⟩)
  intro y hy
  rcases exists_aeval_of_mem_subfieldAdjoin_algebraic F hz hy with ⟨p, rfl⟩
  exact (isIntegral_aeval_poly hz.isIntegral p).isAlgebraic

/-- Convenience: adjoining a primitive `D g = c ∈ F` stays reachable. -/
theorem reachable_adjoin_prim {D : FieldDerivation Ω} {F : Subfield Ω}
    (hF : Reachable D F) {g c : Ω} (hc : c ∈ F) (hDg : D g = c) :
    Reachable D (subfieldAdjoin F g) :=
  Reachable.next hF (AllowedStep.gen .prim g c hc rfl (by simp) (by simp [stepQ, hDg]))

/-- **B04 (Lambert W differential relation):** If `g` and `e` satisfy `g * e = h` and
`D e = e * D g` (i.e. `g = W(h)` and `e = exp(g)`), with `h ≠ 0` and `1 + g ≠ 0`, then
`D g = (D h / h) * (g / (1 + g))`. Note: division by `g` is NOT even required! -/
theorem lambert_w_ode (D : FieldDerivation Ω) {g e h : Ω}
    (hW : g * e = h) (hexp : D e = e * D g) (hh : h ≠ 0) (hg1 : 1 + g ≠ 0) :
    D g = (D h / h) * stepQ .lambertLike g := by
  have h1 : D h = e * (1 + g) * D g := by
    rw [← hW, D.leibniz, hexp]; ring
  have h2 : g * D h = h * (1 + g) * D g := by
    calc g * D h = g * (e * (1 + g) * D g) := by rw [h1]
      _ = (g * e) * (1 + g) * D g := by ring
      _ = h * (1 + g) * D g := by rw [hW]
  simp only [stepQ]
  field_simp [hh, hg1]
  linear_combination h2.symm

/-- **B04 (tower step corollary):** A regular Lambert W evaluation `g = W(h)` (`h ∈ F`,
`h ≠ 0`, `1 + g ≠ 0`) is a single `AllowedStep` (`LambertLike`). -/
theorem allowedStep_lambert_w {D : FieldDerivation Ω} {F : Subfield Ω}
    (hF : D.Stable F) {g e h : Ω} (hhF : h ∈ F)
    (hW : g * e = h) (hexp : D e = e * D g) (hh : h ≠ 0) (hg1 : 1 + g ≠ 0) :
    AllowedStep D F (subfieldAdjoin F g) :=
  AllowedStep.gen .lambertLike g (D h / h) (F.div_mem (hF h hhF) hhF) rfl
    (fun _ => hg1) (lambert_w_ode D hW hexp hh hg1)

/-- Bonus: a regular Wright omega evaluation `g = ω(h)` (`D g = D h * g / (1 + g)`)
is directly a `LambertLike` step. -/
theorem allowedStep_wright_omega {D : FieldDerivation Ω} {F : Subfield Ω}
    (hF : D.Stable F) {g h : Ω} (hhF : h ∈ F) (hg1 : 1 + g ≠ 0)
    (hω : D g = D h * (g / (1 + g))) :
    AllowedStep D F (subfieldAdjoin F g) :=
  AllowedStep.gen .lambertLike g (D h) (hF h hhF) rfl (fun _ => hg1) hω

end AllowedTowers

section MainTheoremB

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- **Main Theorem B (inductive form, B17–B19, UNCONDITIONAL):**
Let `(Ω, D)` be a characteristic-zero differential field, `a, b ∈ D.constants` with `a ≠ 0`
and `b ≠ 0`, and `x ∈ Ω` with `x ≠ 0`, `a * x^2 + x - b ≠ 0`, and
`D x = x^2 / (a * x^2 + x - b)`.
Then for **every** finite Lambert–Liouvillian tower `F` (`Reachable D F`), `x` is
**transcendental** over `F` (`¬ IsAlgebraic F x`). -/
theorem target_transcendental_over_reachable
    (D : FieldDerivation Ω) {a b x : Ω} {F : Subfield Ω}
    (ha : a ∈ D.constants) (hb : b ∈ D.constants)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hx0 : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0)
    (hODE : D x = Rtarget a b x)
    (hReach : Reachable D F) :
    ¬ IsAlgebraic F x := by
  induction hReach with
  | base =>
    -- Base case over `D.constants`: `D x = Rtarget a b x ≠ 0`, so `x` is transcendental (B02a).
    have hDx0 : D x ≠ 0 := by rw [hODE]; exact Rtarget_ne_zero hx0 hden
    exact D.not_isAlgebraic_constants_of_ne_zero hDx0
  | @next F₁ G₁ hRF hstep ih =>
    cases hstep with
    | alg halg =>
      -- Algebraic step: transitivity of algebraicity (B18).
      intro hx_alg
      exact ih (isAlgebraic_trans_subfield halg.1 halg.2 hx_alg)
    | gen kind g c hc hG _ hDg =>
      rw [hG]
      by_cases hg_alg : IsAlgebraic F₁ g
      · -- Degenerate generator `g` already algebraic over previous field (B18 / T4).
        intro hx_alg
        apply ih
        refine isAlgebraic_trans_subfield (le_subfieldAdjoin F₁ g) ?_ hx_alg
        intro z hz
        rcases exists_aeval_of_mem_subfieldAdjoin_algebraic F₁ hg_alg hz with ⟨p, rfl⟩
        exact (isIntegral_aeval_poly hg_alg.isIntegral p).isAlgebraic
      · -- Transcendental generator `g`: apply one-step obstruction B16.
        exact one_step_obstruction D F₁ (baseOK_of_reachable hRF) kind
          ha hb ha0 hb0 hc ih hg_alg hODE hDg

/-- Non-membership corollary: `x ∉ F` for any reachable `F`. -/
theorem target_not_mem_reachable
    (D : FieldDerivation Ω) {a b x : Ω} {F : Subfield Ω}
    (ha : a ∈ D.constants) (hb : b ∈ D.constants)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hx0 : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0)
    (hODE : D x = Rtarget a b x)
    (hReach : Reachable D F) :
    x ∉ F := fun hxF =>
  target_transcendental_over_reachable D ha hb ha0 hb0 hx0 hden hODE hReach
    (isAlgebraic_algebraMap (⟨x, hxF⟩ : F))

/-- **B17 (base case over `C(y)`):** If `D y = 1`, then `x` is transcendental over `C(y)`. -/
theorem target_transcendental_over_base_var
    (D : FieldDerivation Ω) {a b x y : Ω}
    (ha : a ∈ D.constants) (hb : b ∈ D.constants)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hx0 : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0)
    (hODE : D x = Rtarget a b x) (hy : D y = 1) :
    ¬ IsAlgebraic (subfieldAdjoin D.constants y) x :=
  target_transcendental_over_reachable D ha hb ha0 hb0 hx0 hden hODE (reachable_base_var D hy)

/-- Explicit finite tower structure of arbitrary length `N` starting from `C(y)` (§I.2). -/
structure FiniteTower (D : FieldDerivation Ω) (y : Ω) (N : ℕ) where
  stage : Fin (N + 1) → Subfield Ω
  base_eq : stage 0 = subfieldAdjoin D.constants y
  step : ∀ i : Fin N, AllowedStep D (stage i.castSucc) (stage i.succ)

omit [CharZero Ω] in
theorem FiniteTower.reachable_stage {D : FieldDerivation Ω} {y : Ω} {N : ℕ}
    (hy : D y = 1) (T : FiniteTower D y N) (i : Fin (N + 1)) :
    Reachable D (T.stage i) := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    change Reachable D (T.stage 0)
    rw [T.base_eq]
    exact reachable_base_var D hy
  | succ m ih =>
    have hm' : m < N := Nat.lt_of_succ_lt_succ hm
    have hprev : Reachable D (T.stage ⟨m, Nat.lt_succ_of_lt hm'⟩) := ih (Nat.lt_succ_of_lt hm')
    exact Reachable.next hprev (T.step ⟨m, hm'⟩)

/-- **Main Theorem B (explicit finite-tower formulation, §I.2 eq. (B), UNCONDITIONAL):**
For every `N : ℕ` and every allowed tower `C(y) = F₀ ⊆ F₁ ⊆ ⋯ ⊆ F_N ⊆ Ω` (with `D y = 1`
and each step one of `Alg`, `Prim`, `ExpInt`, `LambertLike`), `x` is transcendental over
every `F_i` (in particular `x ∉ F_N`). -/
theorem main_theorem_B_finite_tower
    (D : FieldDerivation Ω) {a b x y : Ω}
    (ha : a ∈ D.constants) (hb : b ∈ D.constants)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hx0 : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0)
    (hODE : D x = Rtarget a b x) (hy : D y = 1)
    {N : ℕ} (T : FiniteTower D y N) :
    (∀ i : Fin (N + 1), ¬ IsAlgebraic (T.stage i) x) ∧
    x ∉ T.stage (Fin.last N) :=
  ⟨fun i => target_transcendental_over_reachable D ha hb ha0 hb0 hx0 hden hODE
      (T.reachable_stage hy i),
   target_not_mem_reachable D ha hb ha0 hb0 hx0 hden hODE
      (T.reachable_stage hy (Fin.last N))⟩

/-- Compatibility wrapper for mathlib's `Derivation ℚ Ω Ω`. -/
theorem main_theorem_B_mathlib_derivation
    [Algebra ℚ Ω] (D : Derivation ℚ Ω Ω) {a b x y : Ω}
    (ha : D a = 0) (hb : D b = 0)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hx0 : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0)
    (hODE : D x = Rtarget a b x) (hy : D y = 1)
    {N : ℕ} (T : FiniteTower (FieldDerivation.ofMathlibDerivation D) y N) :
    (∀ i : Fin (N + 1), ¬ IsAlgebraic (T.stage i) x) ∧
    x ∉ T.stage (Fin.last N) :=
  main_theorem_B_finite_tower (FieldDerivation.ofMathlibDerivation D)
    ha hb ha0 hb0 hx0 hden hODE hy T

end MainTheoremB

end TwoBodyProof
