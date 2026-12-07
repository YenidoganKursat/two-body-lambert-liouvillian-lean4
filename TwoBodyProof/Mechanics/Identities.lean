import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newtonian Two-Body Scalar, Vector, and Invariant Identities (A01–A04, A14, D02–D03)

Contains:
- Exact scalar polynomial identities from §II.5, §II.7, §VII.1, §VIII.5 (over any field / `ℝ`):
  `universal_norm_identity`, `velocity_scalar_cancel`, `acceleration_first_cancel`,
  `acceleration_second_cancel`, `eccentricity_kernel_identity`.
- Inner-product space norm identity (**A14**): `‖q‖² = ϱ²` for ANY real inner-product space,
  and `‖q‖ = ϱ` **specifically under `0 < ϱ`** (no sign assumption dropped!).
- Physical conservation laws (**A01–A04**) along any classical collision-free solution
  `r'' = -μ • r / ‖r‖³`:
  - `hasDerivAt_norm_twoBody` (`ρ' = P / ρ`, **A01**)
  - `hasDerivAt_energy_twoBody` (`(‖v‖² - 2μ/ρ)' = 0`, **A02**)
  - `hasDerivAt_radialMomentum_twoBody` (`P' = K + μ/ρ`, **A03**)
  - `hasDerivAt_angMom_twoBody` (`(r ×₃ v)' = 0`, **A04**)
- 3D Lagrange identity `‖r₀ ×₃ v₀‖² = R² ‖v₀‖² - p² = R² K + 2μ R - p²` (**A04**),
  Laplace–Runge–Lenz eccentricity vector `‖e‖² = 1 + K h² / μ²` (**D02**),
  nonnegativity `e² ≥ 0`, and circular equivalence `e² = 0 ↔ p = 0 ∧ R * K + μ = 0` (**D03**).
-/

namespace TwoBodyProof

section ScalarIdentities

/-- **A14 (scalar universal norm identity, §VIII.5):** -/
theorem universal_norm_identity
    {F : Type*} [Field F] (R K mu p S C : F) (hR : R ≠ 0) :
    (1 - mu * C / R) ^ 2 * R ^ 2
      + 2 * (1 - mu * C / R) * (R * S + p * C) * p
      + (R * S + p * C) ^ 2 * (K + 2 * mu / R)
      - (R + p * S + (R * K + mu) * C) ^ 2
      = (R ^ 2 * K + 2 * mu * R - p ^ 2) * (S ^ 2 - 2 * C - K * C ^ 2) := by
  field_simp [hR]
  ring

/-- **A16 (velocity scalar cancellation, §VIII.5):** -/
theorem velocity_scalar_cancel {F : Type*} [CommRing F] (R K mu p S C : F) :
    R * (1 + K * C) + p * S = (R + p * S + (R * K + mu) * C) - mu * C := by
  ring

/-- **A17 (first acceleration cancellation, §VIII.5):** -/
theorem acceleration_first_cancel
    {F : Type*} [CommRing F] (R K mu p S C : F) (h : S ^ 2 = 2 * C + K * C ^ 2) :
    (R + p * S + (R * K + mu) * C) * (1 + K * C)
      - S * (p * (1 + K * C) + (R * K + mu) * S) = R - mu * C := by
  calc
    _ = R * (1 + K * C) + (R * K + mu) * (C * (1 + K * C) - S ^ 2) := by ring
    _ = R - mu * C := by rw [h]; ring

/-- **A17 (second acceleration cancellation, §VIII.5):** -/
theorem acceleration_second_cancel
    {F : Type*} [CommRing F] (R K mu p S C : F) (h : S ^ 2 = 2 * C + K * C ^ 2) :
    (R + p * S + (R * K + mu) * C) * S
      - C * (p * (1 + K * C) + (R * K + mu) * S) = R * S + p * C := by
  calc
    _ = R * S + p * (S ^ 2 - C * (1 + K * C)) := by ring
    _ = R * S + p * C := by rw [h]; ring

/-- **D02 (eccentricity kernel identity, §VIII.5):** -/
theorem eccentricity_kernel_identity {F : Type*} [CommRing F] (R K mu p : F) :
    (R * K + mu) ^ 2 - K * p ^ 2 = mu ^ 2 + K * (R ^ 2 * K + 2 * mu * R - p ^ 2) := by
  ring

/-- Gram invariant identity `h² = R² ‖v₀‖² - p² = R² K + 2μ R - p²`. -/
theorem gram_eq_energy_form {F : Type*} [Field F] (R mu p v0sq : F) (hR : R ≠ 0) :
    let K := v0sq - 2 * mu / R
    R ^ 2 * v0sq - p ^ 2 = R ^ 2 * K + 2 * mu * R - p ^ 2 := by
  field_simp [hR]
  ring

/-- **D02 (product `a * b = -e² / 4` over any characteristic-zero / 2-invertible field):** -/
theorem canonical_ab_eq_neg_quarter_eccSq
    {F : Type*} [Field F] [CharZero F] (R K k mu p : F) (hk : k ^ 2 = K) (hmu : mu ≠ 0) :
    let a := -(R * K + mu + k * p) / (2 * mu)
    let b := (R * K + mu - k * p) / (2 * mu)
    let hsq := R ^ 2 * K + 2 * mu * R - p ^ 2
    a * b = -(1 + K * hsq / mu ^ 2) / 4 := by
  dsimp only
  rw [← hk]
  field_simp [hmu]
  ring

/-- **D03 (nonnegativity of `e²` over `ℝ`, without cross product):** -/
theorem eccSq_nonneg {R K mu p : ℝ} (hmu : mu ≠ 0) (hhsq : 0 ≤ R ^ 2 * K + 2 * mu * R - p ^ 2) :
    0 ≤ 1 + K * (R ^ 2 * K + 2 * mu * R - p ^ 2) / mu ^ 2 := by
  have hmu2 : 0 < mu ^ 2 := sq_pos_of_ne_zero hmu
  by_cases hK : 0 ≤ K
  · have : 0 ≤ K * (R ^ 2 * K + 2 * mu * R - p ^ 2) / mu ^ 2 :=
      div_nonneg (mul_nonneg hK hhsq) hmu2.le
    linarith
  · have hKneg : K < 0 := not_le.mp hK
    have hmul : mu ^ 2 * (1 + K * (R ^ 2 * K + 2 * mu * R - p ^ 2) / mu ^ 2) =
        (R * K + mu) ^ 2 + (-K) * p ^ 2 := by
      field_simp [hmu]
      ring
    have hrhs : 0 ≤ (R * K + mu) ^ 2 + (-K) * p ^ 2 := by nlinarith [sq_nonneg (R * K + mu), sq_nonneg p]
    nlinarith

/-- **D03 (circular exception characterization):**
`e² = 0 ↔ p = 0 ∧ R * K + μ = 0` (which automatically forces `K = -μ / R < 0` when `R, μ > 0`). -/
theorem eccSq_eq_zero_iff {R K mu p : ℝ} (_hR : 0 < R) (hmu : 0 < mu)
    (hhsq : 0 ≤ R ^ 2 * K + 2 * mu * R - p ^ 2) :
    1 + K * (R ^ 2 * K + 2 * mu * R - p ^ 2) / mu ^ 2 = 0 ↔
      p = 0 ∧ R * K + mu = 0 := by
  have hmu0 : mu ≠ 0 := hmu.ne'
  have hmu2 : 0 < mu ^ 2 := sq_pos_of_ne_zero hmu0
  constructor
  · intro he0
    have hKneg : K < 0 := by
      by_contra hKn
      have hK0 : 0 ≤ K := not_lt.mp hKn
      have : 0 ≤ K * (R ^ 2 * K + 2 * mu * R - p ^ 2) / mu ^ 2 :=
        div_nonneg (mul_nonneg hK0 hhsq) hmu2.le
      linarith
    have hsum : (R * K + mu) ^ 2 + (-K) * p ^ 2 = 0 := by
      have : mu ^ 2 * (1 + K * (R ^ 2 * K + 2 * mu * R - p ^ 2) / mu ^ 2) =
          (R * K + mu) ^ 2 + (-K) * p ^ 2 := by field_simp [hmu0]; ring
      rw [he0, mul_zero] at this
      exact this.symm
    have hp2 : p ^ 2 = 0 := by nlinarith [sq_nonneg (R * K + mu), sq_nonneg p]
    have hp : p = 0 := sq_eq_zero_iff.mp hp2
    have hRK : R * K + mu = 0 := sq_eq_zero_iff.mp (by rw [hp2, mul_zero, add_zero] at hsum; exact hsum)
    exact ⟨hp, hRK⟩
  · rintro ⟨rfl, hRK⟩
    have : mu ^ 2 * (1 + K * (R ^ 2 * K + 2 * mu * R - 0 ^ 2) / mu ^ 2) = (R * K + mu) ^ 2 := by
      field_simp [hmu0]; ring
    rw [hRK, zero_pow two_ne_zero] at this
    simpa using (mul_eq_zero.mp this).resolve_left hmu2.ne'

/-- **D03 (nonzero-energy non-circular ⇒ `ab ≠ 0`, hence `a ≠ 0` and `b ≠ 0`):** -/
theorem canonical_ab_ne_zero_of_eccSq_ne_zero {F : Type*} [Field F] [CharZero F]
    {R K k mu p : F} (hk : k ^ 2 = K) (hmu : mu ≠ 0)
    (he : 1 + K * (R ^ 2 * K + 2 * mu * R - p ^ 2) / mu ^ 2 ≠ 0) :
    -(R * K + mu + k * p) / (2 * mu) ≠ 0 ∧ (R * K + mu - k * p) / (2 * mu) ≠ 0 := by
  have hab := canonical_ab_eq_neg_quarter_eccSq R K k mu p hk hmu
  have hne : (-(R * K + mu + k * p) / (2 * mu)) * ((R * K + mu - k * p) / (2 * mu)) ≠ 0 := by
    rw [hab]
    exact div_ne_zero (neg_ne_zero.mpr he) (by norm_num)
  exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

end ScalarIdentities

section InnerProductIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz gives nonnegativity of the scalar Gram invariant `h² = R² ‖v₀‖² - p²`. -/
theorem gram_nonneg (r₀ v₀ : E) :
    0 ≤ ‖r₀‖ ^ 2 * ‖v₀‖ ^ 2 - (@inner ℝ E _ r₀ v₀) ^ 2 := by
  have hcs := abs_real_inner_le_norm r₀ v₀
  have hsq : (@inner ℝ E _ r₀ v₀) ^ 2 ≤ (‖r₀‖ * ‖v₀‖) ^ 2 := by
    rw [← sq_abs (@inner ℝ E _ r₀ v₀)]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  nlinarith

/-- **A14 (norm-squared identity in any real inner-product space):** -/
theorem candidate_norm_sq_eq (r₀ v₀ : E) (hr₀ : r₀ ≠ 0) (mu S C : ℝ)
    (hpyth : S ^ 2 = 2 * C + (‖v₀‖ ^ 2 - 2 * mu / ‖r₀‖) * C ^ 2) :
    let R := ‖r₀‖
    let K := ‖v₀‖ ^ 2 - 2 * mu / R
    let p := @inner ℝ E _ r₀ v₀
    let q := (1 - mu * C / R) • r₀ + (R * S + p * C) • v₀
    let ϱ := R + p * S + (R * K + mu) * C
    ‖q‖ ^ 2 = ϱ ^ 2 := by
  intro R K p q ϱ
  have hR : R ≠ 0 := norm_ne_zero_iff.mpr hr₀
  have hvsq : ‖v₀‖ ^ 2 = K + 2 * mu / R := by dsimp only [K]; ring
  have hinner_expand : ‖q‖ ^ 2 =
      (1 - mu * C / R) ^ 2 * R ^ 2
      + 2 * (1 - mu * C / R) * (R * S + p * C) * p
      + (R * S + p * C) ^ 2 * (K + 2 * mu / R) := by
    have hq_exp : @inner ℝ E _ q q =
        (1 - mu * C / R) ^ 2 * @inner ℝ E _ r₀ r₀
        + 2 * (1 - mu * C / R) * (R * S + p * C) * @inner ℝ E _ r₀ v₀
        + (R * S + p * C) ^ 2 * @inner ℝ E _ v₀ v₀ := by
      simp only [q, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm v₀ r₀]
      ring
    rw [← real_inner_self_eq_norm_sq, hq_exp, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    change _ = _
    rw [hvsq]
  have hsc := universal_norm_identity R K mu p S C hR
  have hzero : S ^ 2 - 2 * C - K * C ^ 2 = 0 := by linarith
  rw [hzero, mul_zero] at hsc
  linarith

/-- **A14 (norm equality on the positive region `0 < ϱ` — sign hypothesis explicitly retained):** -/
theorem candidate_norm_eq_of_pos (r₀ v₀ : E) (hr₀ : r₀ ≠ 0) (mu S C : ℝ)
    (hpyth : S ^ 2 = 2 * C + (‖v₀‖ ^ 2 - 2 * mu / ‖r₀‖) * C ^ 2)
    (hpos : 0 < ‖r₀‖ + @inner ℝ E _ r₀ v₀ * S + (‖r₀‖ * (‖v₀‖ ^ 2 - 2 * mu / ‖r₀‖) + mu) * C) :
    let R := ‖r₀‖
    let K := ‖v₀‖ ^ 2 - 2 * mu / R
    let p := @inner ℝ E _ r₀ v₀
    ‖(1 - mu * C / R) • r₀ + (R * S + p * C) • v₀‖ =
      R + p * S + (R * K + mu) * C := by
  have hsq := candidate_norm_sq_eq r₀ v₀ hr₀ mu S C hpyth
  nlinarith [norm_nonneg ((1 - mu * C / ‖r₀‖) • r₀ +
    (‖r₀‖ * S + @inner ℝ E _ r₀ v₀ * C) • v₀)]

/-- **A01 (norm derivative):** along a differentiable trajectory with `r t ≠ 0`,
`(d/dt) ‖r t‖ = ⟨r t, v t⟩ / ‖r t‖`. -/
theorem hasDerivAt_norm_of_ne_zero {r : ℝ → E} {v : E} {t : ℝ}
    (hr : HasDerivAt r v t) (hne : r t ≠ 0) :
    HasDerivAt (fun τ => ‖r τ‖) (@inner ℝ E _ (r t) v / ‖r t‖) t := by
  have hsq : HasDerivAt (fun τ => ‖r τ‖ ^ 2) (2 * @inner ℝ E _ (r t) v) t := by
    have h := hr.inner ℝ hr
    have hfn : (fun τ => @inner ℝ E _ (r τ) (r τ)) = (fun τ => ‖r τ‖ ^ 2) :=
      funext fun τ => real_inner_self_eq_norm_sq (r τ)
    rw [hfn] at h
    exact h.congr_deriv (by rw [real_inner_comm v (r t)]; ring)
  have hpos : 0 < ‖r t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp t hsq
  have heq : (Real.sqrt ∘ fun τ => ‖r τ‖ ^ 2) = (fun τ => ‖r τ‖) :=
    funext fun τ => Real.sqrt_sq (norm_nonneg (r τ))
  rw [heq, Real.sqrt_sq (norm_nonneg (r t))] at hsqrt
  exact hsqrt.congr_deriv (by
    have hnr : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    field_simp [hnr])

/-- **A02 (energy conservation):** along a collision-free Newtonian solution
`r' = v`, `v' = (-μ / ‖r‖³) • r`, `(d/dt)(‖v‖² - 2μ/‖r‖) = 0`. -/
theorem hasDerivAt_energy_twoBody {r v : ℝ → E} {mu t : ℝ}
    (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v ((-mu / ‖r t‖ ^ 3) • r t) t)
    (hne : r t ≠ 0) :
    HasDerivAt (fun τ => ‖v τ‖ ^ 2 - 2 * mu / ‖r τ‖) 0 t := by
  have hnr : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hvsq : HasDerivAt (fun τ => ‖v τ‖ ^ 2)
      (2 * @inner ℝ E _ (v t) ((-mu / ‖r t‖ ^ 3) • r t)) t := by
    have h := hv.inner ℝ hv
    have hfn : (fun τ => @inner ℝ E _ (v τ) (v τ)) = (fun τ => ‖v τ‖ ^ 2) :=
      funext fun τ => real_inner_self_eq_norm_sq (v τ)
    rw [hfn] at h
    exact h.congr_deriv (by rw [real_inner_comm ((-mu / ‖r t‖ ^ 3) • r t) (v t)]; ring)
  have hrho : HasDerivAt (fun τ => ‖r τ‖) (@inner ℝ E _ (r t) (v t) / ‖r t‖) t :=
    hasDerivAt_norm_of_ne_zero hr hne
  have hpot : HasDerivAt (fun τ => 2 * mu / ‖r τ‖)
      (-(2 * mu) * (@inner ℝ E _ (r t) (v t) / ‖r t‖) / ‖r t‖ ^ 2) t :=
    ((hasDerivAt_const t (2 * mu)).div hrho hnr).congr_deriv (by ring)
  exact (hvsq.sub hpot).congr_deriv (by
    rw [inner_smul_right, real_inner_comm (v t) (r t)]
    field_simp [hnr]
    ring)

/-- **A03 (radial momentum derivative):** `P = ⟨r, v⟩` satisfies `P' = (‖v‖² - 2μ/‖r‖) + μ/‖r‖`. -/
theorem hasDerivAt_radialMomentum_twoBody {r v : ℝ → E} {mu t : ℝ}
    (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v ((-mu / ‖r t‖ ^ 3) • r t) t)
    (hne : r t ≠ 0) :
    HasDerivAt (fun τ => @inner ℝ E _ (r τ) (v τ))
      ((‖v t‖ ^ 2 - 2 * mu / ‖r t‖) + mu / ‖r t‖) t := by
  have hnr : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  exact (hr.inner ℝ hv).congr_deriv (by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    field_simp [hnr]
    ring)

end InnerProductIdentities

section ThreeDimCrossProduct

/-- Euclidean 3D dot product on `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Euclidean 3D squared norm on `Fin 3 → ℝ`. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ := dot3 u u

/-- Explicit `ℝ³` Lagrange identity (**A04**): `‖r ×₃ v‖² = ‖r‖² ‖v‖² - (r · v)²`. -/
theorem lagrange_identity_fin3 (r v : Fin 3 → ℝ) :
    normSq3 (crossProduct r v) = normSq3 r * normSq3 v - (dot3 r v) ^ 2 := by
  simp only [normSq3, dot3, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Function.comp_apply,
    Matrix.vecHead, Matrix.vecTail]
  ring

/-- Connection between `EuclideanSpace ℝ (Fin 3)` norm/inner and `normSq3`/`dot3`. -/
theorem euclidean3_inner_eq_dot3 (u v : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v = dot3 u.ofLp v.ofLp := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, dot3]
  ring

theorem euclidean3_norm_sq_eq_normSq3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = normSq3 u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, euclidean3_inner_eq_dot3, normSq3]

/-- **A04 (angular momentum conservation in `ℝ³`):** `(r ×₃ v)' = 0`. -/
theorem hasDerivAt_angMom_fin3 {r v : ℝ → Fin 3 → ℝ} {c t : ℝ}
    (hr : ∀ i : Fin 3, HasDerivAt (fun τ => r τ i) (v t i) t)
    (hv : ∀ i : Fin 3, HasDerivAt (fun τ => v τ i) (c * r t i) t) :
    ∀ i : Fin 3, HasDerivAt (fun τ => crossProduct (r τ) (v τ) i) 0 t := by
  intro i
  fin_cases i
  · exact (((hr 1).mul (hv 2)).sub ((hr 2).mul (hv 1))).congr_deriv (by ring)
  · exact (((hr 2).mul (hv 0)).sub ((hr 0).mul (hv 2))).congr_deriv (by ring)
  · exact (((hr 0).mul (hv 1)).sub ((hr 1).mul (hv 0))).congr_deriv (by ring)

/-- **D02 (Laplace–Runge–Lenz eccentricity vector norm squared in `ℝ³`):**
`‖(v₀ ×₃ h) / μ - r₀ / R‖² = 1 + K ‖h‖² / μ²`. -/
theorem lrl_eccentricity_norm_sq (r₀ v₀ : Fin 3 → ℝ) {R mu : ℝ}
    (hR_sq : normSq3 r₀ = R ^ 2) (hR : R ≠ 0) (hmu : mu ≠ 0) :
    let h := crossProduct r₀ v₀
    let K := normSq3 v₀ - 2 * mu / R
    let e : Fin 3 → ℝ := fun i => crossProduct v₀ h i / mu - r₀ i / R
    normSq3 e = 1 + K * normSq3 h / mu ^ 2 := by
  intro h K e
  have hvec : normSq3 (crossProduct v₀ h) = normSq3 v₀ * normSq3 h := by
    simp only [h, normSq3, dot3, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Function.comp_apply,
      Matrix.vecHead, Matrix.vecTail]
    ring
  have htrip : dot3 r₀ (crossProduct v₀ h) = normSq3 h := by
    simp only [h, normSq3, dot3, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Function.comp_apply,
      Matrix.vecHead, Matrix.vecTail]
    ring
  have hexp : normSq3 e =
      normSq3 (crossProduct v₀ h) / mu ^ 2 - 2 * dot3 r₀ (crossProduct v₀ h) / (mu * R) +
      normSq3 r₀ / R ^ 2 := by
    simp only [e, normSq3, dot3]
    field_simp [hmu, hR]
    ring
  rw [hexp, hvec, htrip, hR_sq]
  dsimp only [K]
  field_simp [hmu, hR]
  ring

end ThreeDimCrossProduct

end TwoBodyProof
