import TwoBodyProof.Analysis.ExpressionTower
import TwoBodyProof.Mechanics.ExactSolution

/-!
# Main Theorem D: Physical Non-Expressibility of `ρ, r, v, a` (D01–D08)

Transfers the abstract obstruction (**Main Theorem B**) to the physical Newtonian two-body
solution when `K ≠ 0` and `e² = 1 + K h² / μ² ≠ 0` (covering elliptic non-circular,
hyperbolic, AND nonzero-energy radial collision `h² = 0, e² = 1` trajectories!):

- **D01:** Canonical two-pole kernel `y = a H + b / H + log H` with
  `y = -(k³ (t - t₀) + k p) / μ`, `a = -(R K + μ + k p) / (2 μ)`, `b = (R K + μ - k p) / (2 μ)`.
  Exact equivalence between the physical Sundman derivative `H' = k H / ρ` (w.r.t. `t`)
  and `∂_y H = Rtarget a b H` under the nonzero constant rescaling `∂_y = -(μ / k³) ∂_t`.
- **D02–D03:** `a * b = -e² / 4 ≠ 0` (via `canonical_ab_ne_zero_of_eccSq_ne_zero`).
- **D04 (`H_isAlgebraic_of_rho_mem`; parts 1–3 of `main_theorem_D_abstract`):**
  The quadratic `(R K + μ + k p) H² - 2 (μ + K ρ) H + (R K + μ - k p) = 0` has nonzero
  leading coefficient (`a ≠ 0`), so `H` is algebraic over any subfield containing `ρ` and
  constants. Therefore `ρ` is **NOT** in any finite Lambert–Liouvillian tower (and in fact
  `ρ` is transcendental over every reachable tower `F`, since otherwise `H` would be algebraic
  over `F` by transitivity!).
- **D05 (part 4 of `main_theorem_D_abstract`):** All three components `(r₁, r₂, r₃)` cannot simultaneously
  lie in finite Lambert–Liouvillian towers (merge towers via `reachable_sup`, adjoin `ρ` by
  one `Alg` step from `ρ² = r₁² + r₂² + r₃²`, contradict D04!).
- **D06 (part 5 of `main_theorem_D_abstract`):** All three components `(v₁, v₂, v₃)` cannot simultaneously
  lie in finite towers (adjoin `r₁, r₂, r₃` via 3 `Prim` steps from `∂_t r_i = v_i`).
- **D07 (part 6 of `main_theorem_D_abstract`):** All three components `(a₁, a₂, a₃)` cannot
  simultaneously lie in finite towers (adjoin `v_i` via 3 `Prim` steps, then apply D06).
- **Absolute two-body corollary (`absolute_positions_not_both_in_tower`):** if `r = r₂ - r₁`,
  then `r₁(t)` and `r₂(t)` cannot both have all three components in finite towers (a
  single-body version for uniform centre-of-mass motion is not formalized here).
- **Concrete formal-Taylor instantiation (`main_theorem_D_physical_3D`):**
  Instantiates D04–D07 directly inside `(ℂ⸨X⸩, laurentDeriv ℂ)` for the genuine physical
  `ivp : TwoBodyIVP (EuclideanSpace ℝ (Fin 3))` trajectory `(physR, physV, physA)` expanded
  around **ANY** collision-free point `t_* ∈ ivp.physDomain`!
- **D08 (`single_parameter_hyperfunction_reduction`, optional):**
  With `X = a H`, `κ = a b = -e² / 4`, `Z = a e^y`:
  `X exp(X + κ / X) = Z` and `dX/dZ = X / (Z (1 + X - κ / X))`.
-/

namespace TwoBodyProof

open HahnSeries LaurentSeries Polynomial
open scoped PowerSeries LaurentSeries Topology ContDiff

section AbstractTheoremD

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- **D01 (rescaled differential equation):**
If `D` is `d/dt`, `R, K, k, μ, p ∈ D.constants`, `k² = K`, `k ≠ 0`, `μ ≠ 0`, `H ≠ 0`, `ρ ≠ 0`,
`D H = k * H / ρ`, and `2 K H ρ = (R K + μ)(H² + 1) + k p (H² - 1) - 2 μ H`, then under
the rescaled derivation `Dy = D.rescale (-μ / k³)`, we have `Dy H = Rtarget a b H` and
`a H² + H - b ≠ 0`! -/
theorem canonical_kernel_ode (D : FieldDerivation Ω)
    {R K k mu p H ρ : Ω}
    (hk : k ^ 2 = K) (hk0 : k ≠ 0) (hmu : mu ≠ 0)
    (hH : H ≠ 0) (hρ : ρ ≠ 0)
    (hDH : D H = k * H / ρ)
    (hquad : 2 * K * H * ρ = (R * K + mu) * (H ^ 2 + 1) + k * p * (H ^ 2 - 1) - 2 * mu * H) :
    let a := -(R * K + mu + k * p) / (2 * mu)
    let b := (R * K + mu - k * p) / (2 * mu)
    let Dy := D.rescale (-mu / k ^ 3)
    a * H ^ 2 + H - b ≠ 0 ∧ Dy H = Rtarget a b H := by
  intro a b Dy
  have hK0 : K ≠ 0 := by rw [← hk]; exact pow_ne_zero 2 hk0
  have hden_eq : a * H ^ 2 + H - b = -K * H * ρ / mu := by
    simp only [a, b]
    field_simp [hmu]
    linear_combination hquad
  have hden_ne : a * H ^ 2 + H - b ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hK0) hH) hρ) hmu
  refine ⟨hden_ne, ?_⟩
  simp only [Dy, FieldDerivation.rescale_apply, hDH, Rtarget, hden_eq]
  have hk3 : k ^ 3 ≠ 0 := pow_ne_zero 3 hk0
  field_simp [hk0, hk3, hK0, hmu, hH, hρ]
  rw [← hk]

omit [CharZero Ω] in
/-- **D04 (quadratic relation recovering `H` algebraically from `ρ`):**
`2 K H ρ = (R K + μ)(H² + 1) + k p (H² - 1) - 2 μ H` rewrites as
`(R K + μ + k p) H² - 2 (μ + K ρ) H + (R K + μ - k p) = 0`. -/
theorem H_quadratic_of_rho_eq {R K k mu p H ρ : Ω}
    (hquad : 2 * K * H * ρ = (R * K + mu) * (H ^ 2 + 1) + k * p * (H ^ 2 - 1) - 2 * mu * H) :
    (R * K + mu + k * p) * H ^ 2 - 2 * (mu + K * ρ) * H + (R * K + mu - k * p) = 0 := by
  linear_combination hquad.symm

omit [CharZero Ω] in
theorem H_isAlgebraic_of_rho_mem {F : Subfield Ω}
    {R K k mu p H ρ : Ω}
    (hR : R ∈ F) (hK : K ∈ F) (hk : k ∈ F) (hmu : mu ∈ F) (hp : p ∈ F) (hρ : ρ ∈ F)
    (hlead : R * K + mu + k * p ≠ 0)
    (hquad : 2 * K * H * ρ = (R * K + mu) * (H ^ 2 + 1) + k * p * (H ^ 2 - 1) - 2 * mu * H) :
    IsAlgebraic F H := by
  let c₂ : F := ⟨R * K + mu + k * p, F.add_mem (F.add_mem (F.mul_mem hR hK) hmu) (F.mul_mem hk hp)⟩
  let c₁ : F := ⟨-(2 * (mu + K * ρ)), F.neg_mem (F.mul_mem (natCast_mem F 2) (F.add_mem hmu (F.mul_mem hK hρ)))⟩
  let c₀ : F := ⟨R * K + mu - k * p, F.sub_mem (F.add_mem (F.mul_mem hR hK) hmu) (F.mul_mem hk hp)⟩
  let P : F[X] := Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  refine ⟨P, ?_, ?_⟩
  · intro hP0
    have h2 := congrArg (fun Q => Q.coeff 2) hP0
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte,
      mul_one, Polynomial.coeff_X, show (1 : ℕ) ≠ 2 by decide, mul_zero, add_zero,
      Polynomial.coeff_C, show (2 : ℕ) ≠ 0 by decide, Polynomial.coeff_zero] at h2
    exact hlead (congrArg Subtype.val h2)
  · simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    change (R * K + mu + k * p) * H ^ 2 + -(2 * (mu + K * ρ)) * H + (R * K + mu - k * p) = 0
    linear_combination hquad.symm

/-- **Main Theorem D (abstract differential-field form, D04–D07, UNCONDITIONAL):**
Under physical nonzero-energy (`K = k² ≠ 0`) and non-circular (`e² ≠ 0`) hypotheses in any
characteristic-zero differential field `(Ω, D)`:
1. `H` is transcendental over every `Reachable D F`.
2. `ρ` is transcendental over every `Reachable D F` (in particular `ρ ∉ F`, **D04**).
3. **Position (`D05`):** The 3 components `r : Fin 3 → Ω` (with `ρ² = r 0² + r 1² + r 2²`)
   cannot all lie in finite Lambert–Liouvillian towers (even distinct towers `F 0, F 1, F 2`!).
4. **Velocity (`D06`):** The 3 components `v : Fin 3 → Ω` (`D (r i) = v i`) cannot all lie in
   finite towers.
5. **Acceleration (`D07`):** The 3 components `a : Fin 3 → Ω` (`D (v i) = a i`) cannot all lie
   in finite towers. -/
theorem main_theorem_D_abstract (D : FieldDerivation Ω)
    {R K k mu p H ρ : Ω}
    (hRc : R ∈ D.constants) (hKc : K ∈ D.constants) (hkc : k ∈ D.constants)
    (hmuc : mu ∈ D.constants) (hpc : p ∈ D.constants)
    (hk : k ^ 2 = K) (hk0 : k ≠ 0) (hmu : mu ≠ 0)
    (he : 1 + K * (R ^ 2 * K + 2 * mu * R - p ^ 2) / mu ^ 2 ≠ 0)
    (hH : H ≠ 0) (hρ : ρ ≠ 0)
    (hDH : D H = k * H / ρ)
    (hquad : 2 * K * H * ρ = (R * K + mu) * (H ^ 2 + 1) + k * p * (H ^ 2 - 1) - 2 * mu * H)
    {r v acc : Fin 3 → Ω}
    (hnorm : ρ ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2)
    (hDr : ∀ i : Fin 3, D (r i) = v i)
    (hDv : ∀ i : Fin 3, D (v i) = acc i) :
    (∀ F : Subfield Ω, Reachable D F → ¬ IsAlgebraic F H) ∧
    (∀ F : Subfield Ω, Reachable D F → ¬ IsAlgebraic F ρ) ∧
    (∀ F : Subfield Ω, Reachable D F → ρ ∉ F) ∧
    (¬ ∀ i : Fin 3, ∃ F : Subfield Ω, Reachable D F ∧ r i ∈ F) ∧
    (¬ ∀ i : Fin 3, ∃ F : Subfield Ω, Reachable D F ∧ v i ∈ F) ∧
    (¬ ∀ i : Fin 3, ∃ F : Subfield Ω, Reachable D F ∧ acc i ∈ F) := by
  let a := -(R * K + mu + k * p) / (2 * mu)
  let b := (R * K + mu - k * p) / (2 * mu)
  let α := -mu / k ^ 3
  let Dy := D.rescale α
  have hα_const : α ∈ D.constants :=
    D.constants.div_mem (D.constants.neg_mem hmuc) (D.constants.pow_mem hkc 3)
  have hα0 : α ≠ 0 := div_ne_zero (neg_ne_zero.mpr hmu) (pow_ne_zero 3 hk0)
  have hconst_eq : Dy.constants = D.constants := D.constants_rescale hα0
  have ha_const : a ∈ Dy.constants := by
    rw [hconst_eq]
    exact D.constants.div_mem (D.constants.neg_mem
      (D.constants.add_mem (D.constants.add_mem (D.constants.mul_mem hRc hKc) hmuc)
        (D.constants.mul_mem hkc hpc)))
      (D.constants.mul_mem (natCast_mem D.constants 2) hmuc)
  have hb_const : b ∈ Dy.constants := by
    rw [hconst_eq]
    exact D.constants.div_mem
      (D.constants.sub_mem (D.constants.add_mem (D.constants.mul_mem hRc hKc) hmuc)
        (D.constants.mul_mem hkc hpc))
      (D.constants.mul_mem (natCast_mem D.constants 2) hmuc)
  obtain ⟨ha0, hb0⟩ := canonical_ab_ne_zero_of_eccSq_ne_zero hk hmu he
  have hlead : R * K + mu + k * p ≠ 0 := by
    intro h0; apply ha0; simp [h0]
  obtain ⟨hden, hODE⟩ := canonical_kernel_ode D hk hk0 hmu hH hρ hDH hquad
  have hH_trans : ∀ F : Subfield Ω, Reachable D F → ¬ IsAlgebraic F H := fun F hRF =>
    target_transcendental_over_reachable Dy ha_const hb_const ha0 hb0 hH hden hODE
      (reachable_rescale hα_const hα0 hRF)
  have hρ_trans : ∀ F : Subfield Ω, Reachable D F → ¬ IsAlgebraic F ρ := by
    intro F hRF hρ_alg
    let Fρ := subfieldAdjoin F ρ
    have hRFρ : Reachable D Fρ := reachable_adjoin_algebraic hRF hρ_alg
    have hcFρ : D.constants ≤ Fρ := constants_le_of_reachable hRFρ
    have hH_alg : IsAlgebraic Fρ H :=
      H_isAlgebraic_of_rho_mem (hcFρ hRc) (hcFρ hKc) (hcFρ hkc) (hcFρ hmuc) (hcFρ hpc)
        (mem_subfieldAdjoin_self F ρ) hlead hquad
    exact hH_trans Fρ hRFρ hH_alg
  have hρ_not_mem : ∀ F : Subfield Ω, Reachable D F → ρ ∉ F := fun F hRF hmem =>
    hρ_trans F hRF (isAlgebraic_algebraMap (⟨ρ, hmem⟩ : F))
  have hr_no : ¬ ∀ i : Fin 3, ∃ F : Subfield Ω, Reachable D F ∧ r i ∈ F := by
    intro hall
    rcases hall 0 with ⟨F₀, hR₀, hr₀⟩
    rcases hall 1 with ⟨F₁, hR₁, hr₁⟩
    rcases hall 2 with ⟨F₂, hR₂, hr₂⟩
    let F := (F₀ ⊔ F₁) ⊔ F₂
    have hRF : Reachable D F := reachable_sup (reachable_sup hR₀ hR₁) hR₂
    have hm0 : r 0 ∈ F := (le_sup_left : F₀ ⊔ F₁ ≤ F) ((le_sup_left : F₀ ≤ F₀ ⊔ F₁) hr₀)
    have hm1 : r 1 ∈ F := (le_sup_left : F₀ ⊔ F₁ ≤ F) ((le_sup_right : F₁ ≤ F₀ ⊔ F₁) hr₁)
    have hm2 : r 2 ∈ F := (le_sup_right : F₂ ≤ F) hr₂
    have hsq_mem : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 ∈ F :=
      F.add_mem (F.add_mem (F.pow_mem hm0 2) (F.pow_mem hm1 2)) (F.pow_mem hm2 2)
    have hρ_alg : IsAlgebraic F ρ := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2, hsq_mem⟩, ?_, ?_⟩
      · intro h0
        have := congrArg (fun Q => Q.coeff 2) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_C,
          show (2 : ℕ) ≠ 0 by decide, sub_zero, Polynomial.coeff_zero] at this
        exact one_ne_zero this
      · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        exact sub_eq_zero.mpr hnorm
    exact hρ_trans F hRF hρ_alg
  have hv_no : ¬ ∀ i : Fin 3, ∃ F : Subfield Ω, Reachable D F ∧ v i ∈ F := by
    intro hall
    apply hr_no
    intro i
    rcases hall i with ⟨Fi, hRi, hvi⟩
    exact ⟨subfieldAdjoin Fi (r i), reachable_adjoin_prim hRi hvi (hDr i),
      mem_subfieldAdjoin_self Fi (r i)⟩
  have hacc_no : ¬ ∀ i : Fin 3, ∃ F : Subfield Ω, Reachable D F ∧ acc i ∈ F := by
    intro hall
    apply hv_no
    intro i
    rcases hall i with ⟨Fi, hRi, hai⟩
    exact ⟨subfieldAdjoin Fi (v i), reachable_adjoin_prim hRi hai (hDv i),
      mem_subfieldAdjoin_self Fi (v i)⟩
  exact ⟨hH_trans, hρ_trans, hρ_not_mem, hr_no, hv_no, hacc_no⟩

/-- **D05 (absolute two-body positions corollary):**
For positive masses `m₁, m₂`, if `r = r₂ - r₁`, the two absolute position vectors `r₁` and `r₂`
cannot both have all three components in finite Lambert–Liouvillian towers. -/
theorem absolute_positions_not_both_in_tower (D : FieldDerivation Ω)
    {r₁ r₂ r : Fin 3 → Ω} (hdiff : ∀ i, r₂ i - r₁ i = r i)
    (hr_no : ¬ ∀ i : Fin 3, ∃ F : Subfield Ω, Reachable D F ∧ r i ∈ F) :
    ¬ ((∀ i : Fin 3, ∃ F : Subfield Ω, Reachable D F ∧ r₁ i ∈ F) ∧
       (∀ i : Fin 3, ∃ F : Subfield Ω, Reachable D F ∧ r₂ i ∈ F)) := by
  rintro ⟨h1, h2⟩
  apply hr_no
  intro i
  rcases h1 i with ⟨F₁, hR₁, hm₁⟩
  rcases h2 i with ⟨F₂, hR₂, hm₂⟩
  refine ⟨F₁ ⊔ F₂, reachable_sup hR₁ hR₂, ?_⟩
  rw [← hdiff i]
  exact Subfield.sub_mem _ ((le_sup_right : F₂ ≤ F₁ ⊔ F₂) hm₂) ((le_sup_left : F₁ ≤ F₁ ⊔ F₂) hm₁)

end AbstractTheoremD

section RealTaylorPhysicalInstantiation

/-- Real-to-complex formal Taylor series of a smooth function `f : ℝ → ℝ` at `t_* ∈ ℝ`,
embedded into the characteristic-zero differential field `(ℂ⸨X⸩, laurentDeriv ℂ)`.
Note: squares of real Taylor series satisfy `(realTaylor ρ)² = ∑ (realTaylor r_i)²`
**without** any complex conjugation! -/
noncomputable def realTaylorPS (t₀ : ℝ) (f : ℝ → ℝ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => ((iteratedDeriv n f t₀ : ℝ) : ℂ) / (n.factorial : ℂ)

noncomputable def realTaylor (t₀ : ℝ) (f : ℝ → ℝ) : ℂ⸨X⸩ :=
  psToL (realTaylorPS t₀ f)

/-- Same for a complex-valued function `f : ℝ → ℂ` of a real variable `t`. -/
noncomputable def realComplexTaylorPS (t₀ : ℝ) (f : ℝ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n f t₀ / (n.factorial : ℂ)

noncomputable def realComplexTaylor (t₀ : ℝ) (f : ℝ → ℂ) : ℂ⸨X⸩ :=
  psToL (realComplexTaylorPS t₀ f)

theorem realComplexTaylor_congr {t₀ : ℝ} {f g : ℝ → ℂ} (h : f =ᶠ[𝓝 t₀] g) :
    realComplexTaylor t₀ f = realComplexTaylor t₀ g := by
  unfold realComplexTaylor realComplexTaylorPS
  congr 1; ext n
  simp [h.iteratedDeriv_eq n]

theorem realComplexTaylor_const (t₀ : ℝ) (c : ℂ) :
    realComplexTaylor t₀ (fun _ => c) = HahnSeries.C c := by
  have hps : realComplexTaylorPS t₀ (fun _ => c) = PowerSeries.C c := by
    ext n
    cases n with
    | zero => simp [realComplexTaylorPS, iteratedDeriv_zero]
    | succ n => simp [realComplexTaylorPS, iteratedDeriv_const_succ_eq_zero]
  rw [realComplexTaylor, hps]
  apply HahnSeries.ext; funext j
  cases j with
  | ofNat n =>
    change (psToL (PowerSeries.C c)).coeff (n : ℤ) = (HahnSeries.C c).coeff (n : ℤ)
    rw [coeff_psToL_nat, PowerSeries.coeff_C, HahnSeries.C_apply]
    by_cases hn : n = 0 <;> simp [hn]
  | negSucc n =>
    change (psToL (PowerSeries.C c)).coeff (Int.negSucc n) = (HahnSeries.C c).coeff (Int.negSucc n)
    rw [coeff_psToL_of_neg _ (by omega)]; simp [HahnSeries.C_apply]

theorem deriv_ofReal_comp (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun τ : ℝ => (f τ : ℂ)) t = Complex.ofReal (deriv f t) := by
  by_cases hd : DifferentiableAt ℝ f t
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun τ : ℝ => (f τ : ℂ)) t := fun h =>
      hd (by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp t h)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd,
      Complex.ofReal_zero]

theorem iteratedDeriv_ofReal_comp (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv n (fun τ : ℝ => (f τ : ℂ)) t = Complex.ofReal (iteratedDeriv n f t) := by
  induction n generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun τ : ℝ => (f τ : ℂ)) =
        fun τ : ℝ => Complex.ofReal (iteratedDeriv n f τ) := _root_.funext ih
    rw [hfun, deriv_ofReal_comp]

theorem realComplexTaylor_ofReal (t₀ : ℝ) (f : ℝ → ℝ) :
    realComplexTaylor t₀ (fun t => (f t : ℂ)) = realTaylor t₀ f := by
  unfold realComplexTaylor realTaylor realComplexTaylorPS realTaylorPS
  congr 1; ext n
  simp only [PowerSeries.coeff_mk]
  congr 1
  exact iteratedDeriv_ofReal_comp n f t₀

theorem realComplexTaylor_add {t₀ : ℝ} {f g : ℝ → ℂ}
    (hf : ContDiffAt ℝ ∞ f t₀) (hg : ContDiffAt ℝ ∞ g t₀) :
    realComplexTaylor t₀ (fun t => f t + g t) =
      realComplexTaylor t₀ f + realComplexTaylor t₀ g := by
  have hps : realComplexTaylorPS t₀ (fun t => f t + g t) =
      realComplexTaylorPS t₀ f + realComplexTaylorPS t₀ g := by
    ext n
    simp only [realComplexTaylorPS, map_add, PowerSeries.coeff_mk]
    rw [iteratedDeriv_fun_add (hf.of_le (WithTop.coe_le_coe.mpr le_top))
      (hg.of_le (WithTop.coe_le_coe.mpr le_top)), add_div]
  rw [realComplexTaylor, hps, psToL, map_add]; rfl

theorem realComplexTaylor_sub {t₀ : ℝ} {f g : ℝ → ℂ}
    (hf : ContDiffAt ℝ ∞ f t₀) (hg : ContDiffAt ℝ ∞ g t₀) :
    realComplexTaylor t₀ (fun t => f t - g t) =
      realComplexTaylor t₀ f - realComplexTaylor t₀ g := by
  have hps : realComplexTaylorPS t₀ (fun t => f t - g t) =
      realComplexTaylorPS t₀ f - realComplexTaylorPS t₀ g := by
    ext n
    simp only [realComplexTaylorPS, map_sub, PowerSeries.coeff_mk]
    rw [iteratedDeriv_fun_sub (hf.of_le (WithTop.coe_le_coe.mpr le_top))
      (hg.of_le (WithTop.coe_le_coe.mpr le_top)), sub_div]
  rw [realComplexTaylor, hps, psToL, map_sub]; rfl

theorem realComplexTaylor_mul {t₀ : ℝ} {f g : ℝ → ℂ}
    (hf : ContDiffAt ℝ ∞ f t₀) (hg : ContDiffAt ℝ ∞ g t₀) :
    realComplexTaylor t₀ (fun t => f t * g t) =
      realComplexTaylor t₀ f * realComplexTaylor t₀ g := by
  have hps : realComplexTaylorPS t₀ (fun t => f t * g t) =
      realComplexTaylorPS t₀ f * realComplexTaylorPS t₀ g := by
    ext n
    simp only [realComplexTaylorPS, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    rw [iteratedDeriv_fun_mul (hf.of_le (WithTop.coe_le_coe.mpr le_top))
      (hg.of_le (WithTop.coe_le_coe.mpr le_top))]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (iteratedDeriv i f t₀ / (i.factorial : ℂ)) * (iteratedDeriv j g t₀ / (j.factorial : ℂ))) n]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbin : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
        (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hnf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hkf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hnkf : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
    field_simp [hnf, hkf, hnkf]
    linear_combination (iteratedDeriv k f t₀ * iteratedDeriv (n - k) g t₀) * hbin
  rw [realComplexTaylor, hps, psToL, map_mul]; rfl

theorem realComplexTaylor_deriv (t₀ : ℝ) (f : ℝ → ℂ) :
    laurentDeriv ℂ (realComplexTaylor t₀ f) = realComplexTaylor t₀ (deriv f) := by
  rw [realComplexTaylor, laurentDeriv_psToL]
  congr 1; ext n
  rw [PowerSeries.coeff_derivative, realComplexTaylorPS, realComplexTaylorPS,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← iteratedDeriv_succ']
  have hfac : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ n
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [hfac]; push_cast
  field_simp [hn1, hnf]

theorem realComplexTaylor_coeff_zero (t₀ : ℝ) (f : ℝ → ℂ) :
    (realComplexTaylor t₀ f).coeff 0 = f t₀ := by
  change (psToL (realComplexTaylorPS t₀ f)).coeff ((0 : ℕ) : ℤ) = f t₀
  rw [coeff_psToL_nat, realComplexTaylorPS, PowerSeries.coeff_mk]
  simp [iteratedDeriv_zero]

theorem realComplexTaylor_ne_zero {t₀ : ℝ} {f : ℝ → ℂ} (hf : f t₀ ≠ 0) :
    realComplexTaylor t₀ f ≠ 0 := by
  intro h0
  have := congrArg (fun s : ℂ⸨X⸩ => s.coeff 0) h0
  rw [realComplexTaylor_coeff_zero, HahnSeries.coeff_zero] at this
  exact hf this

theorem realComplexTaylor_div {t₀ : ℝ} {f g : ℝ → ℂ}
    (hf : ContDiffAt ℝ ∞ f t₀) (hg : ContDiffAt ℝ ∞ g t₀) (hg0 : g t₀ ≠ 0) :
    realComplexTaylor t₀ (fun t => f t / g t) =
      realComplexTaylor t₀ f / realComplexTaylor t₀ g := by
  have hinv : ContDiffAt ℝ ∞ (fun t => (g t)⁻¹) t₀ :=
    ((contDiffAt_id (𝕜 := ℂ)).inv hg0).restrict_scalars ℝ |>.comp t₀ hg
  have hq : ContDiffAt ℝ ∞ (fun t => f t / g t) t₀ := by
    simpa only [div_eq_mul_inv] using hf.mul hinv
  have hprod : (fun t => (f t / g t) * g t) =ᶠ[𝓝 t₀] f := by
    filter_upwards [hg.continuousAt.eventually_ne hg0] with t ht
    exact div_mul_cancel₀ (f t) ht
  exact eq_div_of_mul_eq (realComplexTaylor_ne_zero hg0)
    (by rw [← realComplexTaylor_mul hq hg, realComplexTaylor_congr hprod])

theorem realTaylor_deriv (t₀ : ℝ) (f : ℝ → ℝ) :
    laurentDeriv ℂ (realTaylor t₀ f) = realTaylor t₀ (deriv f) := by
  rw [← realComplexTaylor_ofReal, realComplexTaylor_deriv, ← realComplexTaylor_ofReal]
  congr 1; ext t
  exact deriv_ofReal_comp f t

/-- Smoothness (`ContDiff ℝ ⊤`) of `univS, univC, univD` and `ContDiffAt ℝ ∞` of `invS`. -/
theorem contDiff_univS (K : ℝ) : ContDiff ℝ ⊤ (univS K) := by
  rcases lt_trichotomy K 0 with hK | rfl | hK
  · have : univS K = fun s => Real.sin (Real.sqrt (-K) * s) / Real.sqrt (-K) :=
      funext (univS_of_neg hK)
    rw [this]; fun_prop
  · have : univS 0 = id := funext univS_zero_left
    rw [this]; exact contDiff_id
  · have : univS K = fun s => (Real.exp (Real.sqrt K * s) - Real.exp (-(Real.sqrt K * s))) / 2 / Real.sqrt K :=
      funext fun s => by rw [univS_of_pos hK, Real.sinh_eq]
    rw [this]; fun_prop

theorem contDiff_univC (K : ℝ) : ContDiff ℝ ⊤ (univC K) := by
  rcases lt_trichotomy K 0 with hK | rfl | hK
  · have : univC K = fun s => (1 - Real.cos (Real.sqrt (-K) * s)) / (-K) :=
      funext (univC_of_neg hK)
    rw [this]; fun_prop
  · have : univC 0 = fun s => s ^ 2 / 2 := funext univC_zero_left
    rw [this]; fun_prop
  · have : univC K = fun s => ((Real.exp (Real.sqrt K * s) + Real.exp (-(Real.sqrt K * s))) / 2 - 1) / K :=
      funext fun s => by rw [univC_of_pos hK, Real.cosh_eq]
    rw [this]; fun_prop

theorem contDiff_univD (K : ℝ) : ContDiff ℝ ⊤ (univD K) := by
  by_cases hK : K = 0
  · subst hK
    have : univD 0 = fun s => s ^ 3 / 6 := funext univD_zero_left
    rw [this]; fun_prop
  · have : univD K = fun s => (univS K s - s) / K := funext fun s => by
      have h := univS_eq_add_mul_univD K s
      field_simp [hK]; linarith
    rw [this]; exact ((contDiff_univS K).sub contDiff_id).div_const K

theorem contDiffAt_invS {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ivp : TwoBodyIVP E) {t : ℝ} (ht : t ∈ ivp.physDomain) :
    ContDiffAt ℝ ∞ ivp.invS t := by
  have hρ_cd : ContDiff ℝ ∞ ivp.candRho :=
    (contDiff_const.add (contDiff_const.mul ((contDiff_univS ivp.K).of_le le_top))).add
      (contDiff_const.mul ((contDiff_univC ivp.K).of_le le_top))
  have hall : ∀ n : ℕ, ContDiffOn ℝ (n : WithTop ℕ∞) ivp.invS ivp.physDomain := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun τ hτ => (ivp.continuousAt_invS hτ).continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen ivp.isOpen_physDomain]
      refine ⟨fun τ hτ => (ivp.hasDerivAt_invS hτ).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
      refine ((contDiffOn_const (c := (1 : ℝ))).div
        ((hρ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn ih)
        fun τ hτ => (ivp.candRho_pos_of_mem (ivp.invS_mem_posDomain hτ)).ne').congr ?_
      intro τ hτ
      exact (ivp.hasDerivAt_invS hτ).deriv
  exact contDiffAt_infty.mpr fun n => (hall n).contDiffAt (ivp.isOpen_physDomain.mem_nhds ht)

/-- **Main Theorem D (concrete physical 3D trajectory in `ℂ⸨X⸩` at ANY regular `t_* ∈ physDomain`):**
For ANY Newtonian two-body initial value problem `ivp` in `EuclideanSpace ℝ (Fin 3)` with
`K ≠ 0` and `e² ≠ 0` (including elliptic non-circular, hyperbolic, AND radial `h² = 0, K ≠ 0`),
at **every** collision-free instant `t_* ∈ ivp.physDomain`, the formal Taylor series of the
exact physical distance `‖r(t)‖` is transcendental over every finite Lambert–Liouvillian
tower in `(ℂ⸨X⸩, laurentDeriv ℂ)`, and none of the three vector trajectories `r(t)`, `v(t)`,
`a(t)` has all three components expressible in finite Lambert–Liouvillian towers! -/
theorem main_theorem_D_physical_3D
    (ivp : TwoBodyIVP (EuclideanSpace ℝ (Fin 3)))
    (hK0 : ivp.K ≠ 0) (he0 : ivp.eccSq ≠ 0)
    {t_star : ℝ} (ht : t_star ∈ ivp.physDomain) :
    let D := laurentDeriv ℂ
    let ρS : ℂ⸨X⸩ := realTaylor t_star (fun t => ‖ivp.physR t‖)
    let rS : Fin 3 → ℂ⸨X⸩ := fun i => realTaylor t_star (fun t => (ivp.physR t).ofLp i)
    let vS : Fin 3 → ℂ⸨X⸩ := fun i => realTaylor t_star (fun t => (ivp.physV t).ofLp i)
    let aS : Fin 3 → ℂ⸨X⸩ := fun i => realTaylor t_star (fun t => (ivp.physA t).ofLp i)
    (∀ F : Subfield ℂ⸨X⸩, Reachable D F → ¬ IsAlgebraic F ρS) ∧
    (∀ F : Subfield ℂ⸨X⸩, Reachable D F → ρS ∉ F) ∧
    (¬ ∀ i : Fin 3, ∃ F : Subfield ℂ⸨X⸩, Reachable D F ∧ rS i ∈ F) ∧
    (¬ ∀ i : Fin 3, ∃ F : Subfield ℂ⸨X⸩, Reachable D F ∧ vS i ∈ F) ∧
    (¬ ∀ i : Fin 3, ∃ F : Subfield ℂ⸨X⸩, Reachable D F ∧ aS i ∈ F) := by
  intro D ρS rS vS aS
  obtain ⟨k, hk⟩ := exists_complex_sqrt (ivp.K : ℂ)
  have hk0 : k ≠ 0 := fun h => hK0 (by
    have : (ivp.K : ℂ) = 0 := by rw [← hk, h]; ring
    exact_mod_cast this)
  have hmuC : (ivp.mu : ℂ) ≠ 0 := by exact_mod_cast ivp.mu_ne_zero
  have heC : (1 : ℂ) + (ivp.K : ℂ) * ((ivp.R : ℂ) ^ 2 * (ivp.K : ℂ) +
      2 * (ivp.mu : ℂ) * (ivp.R : ℂ) - (ivp.p : ℂ) ^ 2) / (ivp.mu : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast he0
  let sfun : ℝ → ℝ := ivp.invS
  have hs_cd : ContDiffAt ℝ ∞ sfun t_star := contDiffAt_invS ivp ht
  let Hfun : ℝ → ℂ := fun t => Complex.exp (k * (sfun t : ℂ))
  let ρfun : ℝ → ℂ := fun t => (ivp.candRho (sfun t) : ℂ)
  have hρ_cd_R : ContDiffAt ℝ ∞ (fun t => ivp.candRho (sfun t)) t_star :=
    (((contDiff_const.add (contDiff_const.mul (contDiff_univS ivp.K))).add
      (contDiff_const.mul (contDiff_univC ivp.K))).of_le le_top).contDiffAt.comp t_star hs_cd
  have hρ_cd : ContDiffAt ℝ ∞ ρfun t_star :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t_star hρ_cd_R
  have hH_cd : ContDiffAt ℝ ∞ Hfun t_star := by
    have hexp_cd : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
    exact (hexp_cd.restrict_scalars ℝ).contDiffAt.comp t_star
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp t_star hs_cd))
  let HS : ℂ⸨X⸩ := realComplexTaylor t_star Hfun
  have hρS_eq : ρS = realComplexTaylor t_star ρfun := by
    rw [show ρS = realComplexTaylor t_star (fun t => (‖ivp.physR t‖ : ℂ)) from
      (realComplexTaylor_ofReal t_star _).symm]
    apply realComplexTaylor_congr
    filter_upwards [ivp.isOpen_physDomain.mem_nhds ht] with τ hτ
    exact congrArg Complex.ofReal (ivp.norm_physR hτ)
  have hρ_t0 : ρfun t_star ≠ 0 := by
    simp only [ρfun, sfun]
    exact_mod_cast (ivp.candRho_pos_of_mem (ivp.invS_mem_posDomain ht)).ne'
  have hH_ne : HS ≠ 0 := realComplexTaylor_ne_zero (Complex.exp_ne_zero _)
  have hρ_ne : ρS ≠ 0 := by rw [hρS_eq]; exact realComplexTaylor_ne_zero hρ_t0
  -- `D HS = C k * HS / ρS`.
  have hDH : D HS = HahnSeries.C k * HS / ρS := by
    rw [hρS_eq, show D HS = realComplexTaylor t_star (deriv Hfun) from realComplexTaylor_deriv t_star Hfun]
    have hdeq : deriv Hfun =ᶠ[𝓝 t_star] fun τ => k * Hfun τ / ρfun τ := by
      filter_upwards [ivp.isOpen_physDomain.mem_nhds ht] with τ hτ
      have hs' : HasDerivAt (fun u : ℝ => (sfun u : ℂ)) ((1 / ivp.candRho (sfun τ) : ℝ) : ℂ) τ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (ivp.hasDerivAt_invS hτ)
      have harg : HasDerivAt (fun u : ℝ => k * (sfun u : ℂ))
          (k * ((1 / ivp.candRho (sfun τ) : ℝ) : ℂ)) τ := hs'.const_mul k
      have hexp : HasDerivAt Hfun (Hfun τ * (k * ((1 / ivp.candRho (sfun τ) : ℝ) : ℂ))) τ :=
        (((Complex.hasDerivAt_exp (k * (sfun τ : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
          τ harg).congr_deriv (by simp [Hfun, smul_eq_mul, mul_comm])
      rw [hexp.deriv]
      simp only [ρfun, Complex.ofReal_div, Complex.ofReal_one]
      ring
    rw [realComplexTaylor_congr hdeq,
      realComplexTaylor_div (contDiffAt_const.mul hH_cd) hρ_cd hρ_t0,
      realComplexTaylor_mul contDiffAt_const hH_cd,
      realComplexTaylor_const]
  -- Exact quadratic `2 K H ρ = (R K + μ)(H² + 1) + k p (H² - 1) - 2 μ H` in `ℂ⸨X⸩`.
  have hquad : 2 * HahnSeries.C (ivp.K : ℂ) * HS * ρS =
      (HahnSeries.C (ivp.R : ℂ) * HahnSeries.C (ivp.K : ℂ) + HahnSeries.C (ivp.mu : ℂ)) *
        (HS ^ 2 + 1) +
      HahnSeries.C k * HahnSeries.C (ivp.p : ℂ) * (HS ^ 2 - 1) -
      2 * HahnSeries.C (ivp.mu : ℂ) * HS := by
    rw [hρS_eq]
    have hpt : ∀ τ : ℝ, 2 * (ivp.K : ℂ) * Hfun τ * ρfun τ =
        ((ivp.R : ℂ) * (ivp.K : ℂ) + (ivp.mu : ℂ)) * (Hfun τ ^ 2 + 1) +
        k * (ivp.p : ℂ) * (Hfun τ ^ 2 - 1) - 2 * (ivp.mu : ℂ) * Hfun τ := fun τ => by
      have hρH := candRho_complex_H_form (R := ivp.R) (K := ivp.K) (k := k)
        (mu := ivp.mu) (p := ivp.p) (s := sfun τ) hk hk0
      have hρ_eq : ρfun τ = (ivp.R : ℂ) + (ivp.p : ℂ) * univSC (ivp.K : ℂ) (sfun τ : ℂ) +
          ((ivp.R : ℂ) * (ivp.K : ℂ) + (ivp.mu : ℂ)) * univCC (ivp.K : ℂ) (sfun τ : ℂ) := by
        simp only [ρfun, TwoBodyIVP.candRho, Complex.ofReal_add, Complex.ofReal_mul,
          univS_ofReal, univC_ofReal]
      rw [hρ_eq, hρH]
      have hKC : (ivp.K : ℂ) ≠ 0 := by exact_mod_cast hK0
      have hHτ : Hfun τ ≠ 0 := Complex.exp_ne_zero _
      change 2 * (ivp.K : ℂ) * Hfun τ * (_ / (2 * (ivp.K : ℂ) * Hfun τ)) = _
      exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero hKC) hHτ)
    have hH2_cd : ContDiffAt ℝ ∞ (fun τ => Hfun τ ^ 2) t_star := hH_cd.pow 2
    have hH2 : realComplexTaylor t_star (fun τ => Hfun τ ^ 2) = HS ^ 2 := by
      have : (fun τ => Hfun τ ^ 2) = (fun τ => Hfun τ * Hfun τ) := by ext τ; ring
      rw [this, realComplexTaylor_mul hH_cd hH_cd, sq]
    have hEq := realComplexTaylor_congr (t₀ := t_star) (Filter.Eventually.of_forall hpt)
    have hL : realComplexTaylor t_star (fun τ => 2 * (ivp.K : ℂ) * Hfun τ * ρfun τ) =
        2 * HahnSeries.C (ivp.K : ℂ) * HS * realComplexTaylor t_star ρfun := by
      rw [realComplexTaylor_mul ((contDiffAt_const.mul hH_cd)) hρ_cd,
        realComplexTaylor_mul contDiffAt_const hH_cd,
        realComplexTaylor_const, map_mul, map_ofNat]
    have hR : realComplexTaylor t_star (fun τ =>
          ((ivp.R : ℂ) * (ivp.K : ℂ) + (ivp.mu : ℂ)) * (Hfun τ ^ 2 + 1) +
          k * (ivp.p : ℂ) * (Hfun τ ^ 2 - 1) - 2 * (ivp.mu : ℂ) * Hfun τ) =
        (HahnSeries.C (ivp.R : ℂ) * HahnSeries.C (ivp.K : ℂ) + HahnSeries.C (ivp.mu : ℂ)) *
          (HS ^ 2 + 1) +
        HahnSeries.C k * HahnSeries.C (ivp.p : ℂ) * (HS ^ 2 - 1) -
        2 * HahnSeries.C (ivp.mu : ℂ) * HS := by
      rw [realComplexTaylor_sub
            ((contDiffAt_const.mul (hH2_cd.add contDiffAt_const)).add
              (contDiffAt_const.mul (hH2_cd.sub contDiffAt_const)))
            (contDiffAt_const.mul hH_cd),
        realComplexTaylor_add
          (contDiffAt_const.mul (hH2_cd.add contDiffAt_const))
          (contDiffAt_const.mul (hH2_cd.sub contDiffAt_const)),
        realComplexTaylor_mul contDiffAt_const (hH2_cd.add contDiffAt_const),
        realComplexTaylor_mul contDiffAt_const (hH2_cd.sub contDiffAt_const),
        realComplexTaylor_mul contDiffAt_const hH_cd,
        realComplexTaylor_add hH2_cd contDiffAt_const,
        realComplexTaylor_sub hH2_cd contDiffAt_const,
        hH2, realComplexTaylor_const, realComplexTaylor_const, realComplexTaylor_const,
        realComplexTaylor_const]
      simp only [map_add, map_mul, map_one, map_ofNat]
      rfl
    rw [← hL, ← hR]; exact hEq
  -- Norm squared `ρS² = rS 0² + rS 1² + rS 2²` (bilinear, no complex conjugation!).
  have hri_cd : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun t => ((ivp.physR t).ofLp i : ℂ)) t_star := by
    intro i
    have hq_cd : ContDiff ℝ ∞ ivp.candQ :=
      (((contDiff_const.sub ((contDiff_const.mul (contDiff_univC ivp.K)).div_const ivp.R)).smul
        contDiff_const).add
      (((contDiff_const.mul (contDiff_univS ivp.K)).add
        (contDiff_const.mul (contDiff_univC ivp.K))).smul contDiff_const)).of_le le_top
    have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp t_star
      ((hproj.comp hq_cd).contDiffAt.comp t_star hs_cd)
  have hnorm : ρS ^ 2 = rS 0 ^ 2 + rS 1 ^ 2 + rS 2 ^ 2 := by
    have hsq_pt : ∀ t : ℝ, (‖ivp.physR t‖ : ℂ) ^ 2 =
        ((ivp.physR t).ofLp 0 : ℂ) ^ 2 + ((ivp.physR t).ofLp 1 : ℂ) ^ 2 +
        ((ivp.physR t).ofLp 2 : ℂ) ^ 2 := fun t => by
      have h := euclidean3_norm_sq_eq_normSq3 (ivp.physR t)
      simp only [normSq3, dot3] at h
      exact_mod_cast (by linarith : ‖ivp.physR t‖ ^ 2 =
        (ivp.physR t).ofLp 0 ^ 2 + (ivp.physR t).ofLp 1 ^ 2 + (ivp.physR t).ofLp 2 ^ 2)
    have hρ_phys_cd : ContDiffAt ℝ ∞ (fun t => (‖ivp.physR t‖ : ℂ)) t_star :=
      hρ_cd.congr_of_eventuallyEq (Filter.eventually_of_mem (ivp.isOpen_physDomain.mem_nhds ht)
        fun τ hτ => congrArg Complex.ofReal (ivp.norm_physR hτ))
    have hsq_eq : ∀ (f : ℝ → ℂ), ContDiffAt ℝ ∞ f t_star →
        realComplexTaylor t_star (fun t => f t ^ 2) = realComplexTaylor t_star f ^ 2 := fun f hf => by
      have : (fun t => f t ^ 2) = (fun t => f t * f t) := by ext t; ring
      rw [this, realComplexTaylor_mul hf hf, sq]
    simp only [rS, ρS, ← realComplexTaylor_ofReal]
    rw [← hsq_eq _ hρ_phys_cd, ← hsq_eq _ (hri_cd 0), ← hsq_eq _ (hri_cd 1), ← hsq_eq _ (hri_cd 2),
      ← realComplexTaylor_add ((hri_cd 0).pow 2) ((hri_cd 1).pow 2),
      ← realComplexTaylor_add (((hri_cd 0).pow 2).add ((hri_cd 1).pow 2)) ((hri_cd 2).pow 2)]
    exact realComplexTaylor_congr (Filter.Eventually.of_forall hsq_pt)
  have hDr : ∀ i : Fin 3, D (rS i) = vS i := fun i => by
    change laurentDeriv ℂ (realTaylor t_star fun t => (ivp.physR t).ofLp i) =
      realTaylor t_star fun t => (ivp.physV t).ofLp i
    rw [realTaylor_deriv, ← realComplexTaylor_ofReal, ← realComplexTaylor_ofReal]
    apply realComplexTaylor_congr
    filter_upwards [ivp.isOpen_physDomain.mem_nhds ht] with τ hτ
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt τ (ivp.hasDerivAt_physR hτ)
    exact congrArg Complex.ofReal hd.deriv
  have hDv : ∀ i : Fin 3, D (vS i) = aS i := fun i => by
    change laurentDeriv ℂ (realTaylor t_star fun t => (ivp.physV t).ofLp i) =
      realTaylor t_star fun t => (ivp.physA t).ofLp i
    rw [realTaylor_deriv, ← realComplexTaylor_ofReal, ← realComplexTaylor_ofReal]
    apply realComplexTaylor_congr
    filter_upwards [ivp.isOpen_physDomain.mem_nhds ht] with τ hτ
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt τ (ivp.hasDerivAt_physV hτ)
    exact congrArg Complex.ofReal hd.deriv
  have : CharZero ℂ⸨X⸩ := charZero_complexLaurent
  have hmain := main_theorem_D_abstract D
    (laurentDeriv_C (ivp.R : ℂ)) (laurentDeriv_C (ivp.K : ℂ)) (laurentDeriv_C k)
    (laurentDeriv_C (ivp.mu : ℂ)) (laurentDeriv_C (ivp.p : ℂ))
    (by rw [← map_pow, hk])
    ((_root_.map_ne_zero (HahnSeries.C : ℂ →+* ℂ⸨X⸩)).mpr hk0)
    ((_root_.map_ne_zero (HahnSeries.C : ℂ →+* ℂ⸨X⸩)).mpr hmuC)
    (by
      have : (1 : ℂ⸨X⸩) + HahnSeries.C (ivp.K : ℂ) *
          (HahnSeries.C (ivp.R : ℂ) ^ 2 * HahnSeries.C (ivp.K : ℂ) +
           2 * HahnSeries.C (ivp.mu : ℂ) * HahnSeries.C (ivp.R : ℂ) -
           HahnSeries.C (ivp.p : ℂ) ^ 2) / HahnSeries.C (ivp.mu : ℂ) ^ 2 =
        HahnSeries.C ((1 : ℂ) + (ivp.K : ℂ) * ((ivp.R : ℂ) ^ 2 * (ivp.K : ℂ) +
          2 * (ivp.mu : ℂ) * (ivp.R : ℂ) - (ivp.p : ℂ) ^ 2) / (ivp.mu : ℂ) ^ 2) := by
        simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat]
      rw [this]
      exact (_root_.map_ne_zero (HahnSeries.C : ℂ →+* ℂ⸨X⸩)).mpr heC)
    hH_ne hρ_ne hDH hquad hnorm hDr hDv
  exact ⟨hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

end RealTaylorPhysicalInstantiation

section SingleParameterHyperfunctionD08

/-- **D08 (optional single-parameter hyperfunction reduction `B_κ`):**
With `X = a H`, `κ = a b = -e² / 4`, `Z = a exp y`, `y = a H + b / H + log H` exponentiates to
`X * exp (X + κ / X) = Z`, and `d/dX [X exp(X + κ / X)] = (Z / X) (1 + X - κ / X)`. -/
theorem single_parameter_hyperfunction_reduction
    {a b H y : ℂ} (ha : a ≠ 0) (hH : H ≠ 0)
    (hlog : H * Complex.exp (a * H + b / H) = Complex.exp y) :
    let X := a * H
    let κ := a * b
    let Z := a * Complex.exp y
    X * Complex.exp (X + κ / X) = Z := by
  intro X κ Z
  have hX : X ≠ 0 := mul_ne_zero ha hH
  have hexp : X + κ / X = a * H + b / H := by
    simp only [X, κ]; field_simp [ha, hH]
  rw [hexp]
  calc a * H * Complex.exp (a * H + b / H)
      = a * (H * Complex.exp (a * H + b / H)) := by ring
    _ = a * Complex.exp y := by rw [hlog]

theorem hasDerivAt_single_param_hyperMap (κ : ℂ) {X : ℂ} (hX : X ≠ 0) :
    HasDerivAt (fun z : ℂ => z * Complex.exp (z + κ / z))
      (Complex.exp (X + κ / X) * (1 + X - κ / X)) X := by
  have hd_arg : HasDerivAt (fun z : ℂ => z + κ / z) (1 - κ / X ^ 2) X :=
    ((hasDerivAt_id X).add ((hasDerivAt_const X κ).div (hasDerivAt_id X) hX)).congr_deriv (by
      simp only [id_eq]; ring)
  have hd_exp := (Complex.hasDerivAt_exp (X + κ / X)).comp X hd_arg
  exact ((hasDerivAt_id X).mul hd_exp).congr_deriv (by
    simp only [Function.comp_apply, id_eq]; field_simp [hX]; ring)

end SingleParameterHyperfunctionD08

end TwoBodyProof
