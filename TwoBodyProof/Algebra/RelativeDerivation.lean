import TwoBodyProof.Algebra.AlgebraicExtension

/-!
# Commuting Relative Derivation and Constant Ratio (B06–B09)

Given a characteristic-zero differential field `(Ω, D)`, a subfield `F` with `BaseOK D F`,
constants `a, b ∈ constants D`, `x, g ∈ Ω` both transcendental over `F` with `x` algebraic
over `F(g)`, `D x = Rtarget a b x`, and `D g = c * Q kind g` (`c ∈ F`):

- **B06** (`exists_relative_derivation`): constructs a `FieldDerivation` `δ` on `L = F(x, g)`
  such that `δ|_F = 0` and `δ g = Q kind g`.
- **B07** (`commuting_relative_derivation`): proves `D_L ∘ δ = δ ∘ D_L` on `L`.
- **B08** (`relative_deriv_target_ne_zero`): proves `δ x ≠ 0`.
- **B09** (`constant_ratio`): proves `∃ h ∈ D.constants, h ≠ 0 ∧ δ x = h * Rtarget a b x`.
-/

namespace TwoBodyProof

open Polynomial

/-- Allowed transcendental generator kinds in a Lambert–Liouvillian tower. -/
inductive StepKind
  | prim
  | expInt
  | lambertLike
  deriving DecidableEq, Repr

/-- The autonomous factor `Q(g)` appearing in `D g = c * Q(g)`. -/
def stepQ {Ω : Type*} [Field Ω] : StepKind → Ω → Ω
  | .prim, _ => 1
  | .expInt, g => g
  | .lambertLike, g => g / (1 + g)

/-- The target rational RHS `R_*(x) = x^2 / (a x^2 + x - b)`. -/
def Rtarget {Ω : Type*} [Field Ω] (a b x : Ω) : Ω :=
  x ^ 2 / (a * x ^ 2 + x - b)

/-- The reciprocal target factor `S_*(x) = a + x⁻¹ - b * x⁻² = 1 / R_*(x)`. -/
def Starget {Ω : Type*} [Field Ω] (a b x : Ω) : Ω :=
  a + x⁻¹ - b / x ^ 2

theorem Starget_mul_Rtarget {Ω : Type*} [Field Ω] {a b x : Ω}
    (hx : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0) :
    Starget a b x * Rtarget a b x = 1 := by
  have h1 : (a + x⁻¹ - b / x ^ 2) * x ^ 2 = a * x ^ 2 + x - b := by
    field_simp [hx]
  simp only [Starget, Rtarget, ← mul_div_assoc, h1, div_self hden]

theorem Rtarget_ne_zero {Ω : Type*} [Field Ω] {a b x : Ω}
    (hx : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0) :
    Rtarget a b x ≠ 0 := by
  simp only [Rtarget]
  exact div_ne_zero (pow_ne_zero 2 hx) hden

theorem Starget_ne_zero {Ω : Type*} [Field Ω] {a b x : Ω}
    (hx : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0) :
    Starget a b x ≠ 0 := by
  intro h0
  have h1 := Starget_mul_Rtarget hx hden
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

theorem transcendental_ne_zero {Ω : Type*} [Field Ω] (F : Subfield Ω) {g : Ω}
    (hg : ¬ IsAlgebraic F g) : g ≠ 0 := by
  intro h0
  exact hg ⟨X, X_ne_zero, by simp [h0]⟩

theorem transcendental_one_add_ne_zero {Ω : Type*} [Field Ω] (F : Subfield Ω) {g : Ω}
    (hg : ¬ IsAlgebraic F g) : 1 + g ≠ 0 := by
  intro h0
  refine hg ⟨X + 1, ?_, ?_⟩
  · intro heq
    have := congrArg (fun P => P.coeff 1) heq
    simp only [coeff_add, coeff_X_one, coeff_zero] at this
    by_contra _
    have h10 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
    simp [coeff_one, h10] at this
  · rw [map_add, aeval_X, map_one, add_comm, h0]

theorem stepQ_ne_zero_of_transcendental {Ω : Type*} [Field Ω] (F : Subfield Ω)
    (kind : StepKind) {g : Ω} (hg : ¬ IsAlgebraic F g) :
    stepQ kind g ≠ 0 := by
  cases kind with
  | prim => exact one_ne_zero
  | expInt => exact transcendental_ne_zero F hg
  | lambertLike =>
    exact div_ne_zero (transcendental_ne_zero F hg) (transcendental_one_add_ne_zero F hg)

theorem stepQ_mem_adjoin {Ω : Type*} [Field Ω] (F : Subfield Ω) (kind : StepKind) (g : Ω) :
    stepQ kind g ∈ subfieldAdjoin F g := by
  cases kind with
  | prim => exact (subfieldAdjoin F g).one_mem
  | expInt => exact mem_subfieldAdjoin_self F g
  | lambertLike =>
    exact (subfieldAdjoin F g).div_mem (mem_subfieldAdjoin_self F g)
      ((subfieldAdjoin F g).add_mem (subfieldAdjoin F g).one_mem (mem_subfieldAdjoin_self F g))

/-- Build the formal derivative `d/dg` scaled by `qval` on `F(g)` when `g` is transcendental over `F`. -/
noncomputable def polyRatioDeriv {Ω : Type*} [Field Ω] (F : Subfield Ω) (g : Ω)
    (hg : ¬ IsAlgebraic F g) (qval : subfieldAdjoin F g) :
    FieldDerivation (subfieldAdjoin F g) := by
  let rep : subfieldAdjoin F g → F[X] × F[X] := fun y =>
    let h := exists_ratio_of_mem_subfieldAdjoin F g y.2
    (h.choose, h.choose_spec.choose)
  have hrep_den : ∀ y, aeval g (rep y).2 ≠ 0 := fun y =>
    (exists_ratio_of_mem_subfieldAdjoin F g y.2).choose_spec.choose_spec.1
  have hrep_eq : ∀ y, y.1 = aeval g (rep y).1 / aeval g (rep y).2 := fun y =>
    (exists_ratio_of_mem_subfieldAdjoin F g y.2).choose_spec.choose_spec.2
  let raw : F[X] → F[X] → Ω := fun p q =>
    (aeval g p.derivative * aeval g q - aeval g p * aeval g q.derivative) / (aeval g q) ^ 2 * qval.1
  have hraw_mem : ∀ p q : F[X], raw p q ∈ subfieldAdjoin F g := by
    intro p q
    have haev : ∀ r : F[X], aeval g r ∈ subfieldAdjoin F g := by
      intro r
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      exact (subfieldAdjoin F g).sum_mem fun i _ =>
        (subfieldAdjoin F g).mul_mem (le_subfieldAdjoin F g (r.coeff i).2)
          ((subfieldAdjoin F g).pow_mem (mem_subfieldAdjoin_self F g) i)
    exact (subfieldAdjoin F g).mul_mem
      ((subfieldAdjoin F g).div_mem
        ((subfieldAdjoin F g).sub_mem
          ((subfieldAdjoin F g).mul_mem (haev p.derivative) (haev q))
          ((subfieldAdjoin F g).mul_mem (haev p) (haev q.derivative)))
        ((subfieldAdjoin F g).pow_mem (haev q) 2))
      qval.2
  have hwd : ∀ p₁ q₁ p₂ q₂ : F[X], aeval g q₁ ≠ 0 → aeval g q₂ ≠ 0 →
      aeval g p₁ / aeval g q₁ = aeval g p₂ / aeval g q₂ →
      raw p₁ q₁ = raw p₂ q₂ := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂ heq
    have hcross : aeval g (p₁ * q₂ - p₂ * q₁) = 0 := by
      simp only [map_sub, map_mul]
      field_simp [hq₁, hq₂] at heq
      linear_combination heq
    have hpoly : p₁ * q₂ = p₂ * q₁ :=
      sub_eq_zero.mp ((aeval_eq_zero_iff_of_transcendental F hg _).mp hcross)
    have hder : p₁.derivative * q₂ + p₁ * q₂.derivative =
        p₂.derivative * q₁ + p₂ * q₁.derivative := by
      have := congrArg Polynomial.derivative hpoly
      simpa [derivative_mul] using this
    have hder_ev := congrArg (aeval g) hder
    simp only [map_add, map_mul] at hder_ev
    have hpoly_ev := congrArg (aeval g) hpoly
    simp only [map_mul] at hpoly_ev
    simp only [raw]
    congr 1
    field_simp [hq₁, hq₂]
    linear_combination
      aeval g q₁ * aeval g q₂ * hder_ev -
      (aeval g q₁.derivative * aeval g q₂ + aeval g q₁ * aeval g q₂.derivative) * hpoly_ev
  exact {
    toFun := fun y => ⟨raw (rep y).1 (rep y).2, hraw_mem _ _⟩
    map_add' := fun x y => Subtype.ext <| by
      have hsum : (x + y).1 =
          aeval g ((rep x).1 * (rep y).2 + (rep y).1 * (rep x).2) /
          aeval g ((rep x).2 * (rep y).2) := by
        change x.1 + y.1 = _
        rw [hrep_eq x, hrep_eq y]
        simp only [map_add, map_mul]
        field_simp [hrep_den x, hrep_den y]
      have hden_xy : aeval g ((rep x).2 * (rep y).2) ≠ 0 := by
        simp [hrep_den x, hrep_den y]
      change raw _ _ = raw _ _ + raw _ _
      rw [hwd _ _ _ _ (hrep_den (x + y)) hden_xy ((hrep_eq (x + y)).symm.trans hsum)]
      simp only [raw, derivative_mul, map_add, map_mul]
      field_simp [hrep_den x, hrep_den y]
      ring
    leibniz' := fun x y => Subtype.ext <| by
      have hprod : (x * y).1 =
          aeval g ((rep x).1 * (rep y).1) / aeval g ((rep x).2 * (rep y).2) := by
        change x.1 * y.1 = _
        rw [hrep_eq x, hrep_eq y]
        simp only [map_mul]
        field_simp [hrep_den x, hrep_den y]
      have hden_xy : aeval g ((rep x).2 * (rep y).2) ≠ 0 := by
        simp [hrep_den x, hrep_den y]
      change raw _ _ = raw _ _ * y.1 + x.1 * raw _ _
      rw [hwd _ _ _ _ (hrep_den (x * y)) hden_xy ((hrep_eq (x * y)).symm.trans hprod)]
      rw [hrep_eq x, hrep_eq y]
      simp only [raw, derivative_mul, map_add, map_mul]
      field_simp [hrep_den x, hrep_den y]
      ring
  }

theorem polyRatioDeriv_eval_ratio {Ω : Type*} [Field Ω] (F : Subfield Ω) (g : Ω)
    (hg : ¬ IsAlgebraic F g) (qval : subfieldAdjoin F g)
    (y : subfieldAdjoin F g) (p q : F[X]) (hq : aeval g q ≠ 0)
    (hy : y.1 = aeval g p / aeval g q) :
    (polyRatioDeriv F g hg qval y : Ω) =
      (aeval g p.derivative * aeval g q - aeval g p * aeval g q.derivative) /
        (aeval g q) ^ 2 * qval.1 := by
  let h := exists_ratio_of_mem_subfieldAdjoin F g y.2
  have hq0 : aeval g h.choose_spec.choose ≠ 0 := h.choose_spec.choose_spec.1
  have hy0 : y.1 = aeval g h.choose / aeval g h.choose_spec.choose := h.choose_spec.choose_spec.2
  change (aeval g h.choose.derivative * aeval g h.choose_spec.choose -
      aeval g h.choose * aeval g h.choose_spec.choose.derivative) /
      (aeval g h.choose_spec.choose) ^ 2 * qval.1 = _
  have heq : aeval g h.choose / aeval g h.choose_spec.choose = aeval g p / aeval g q :=
    hy0.symm.trans hy
  have hcross : aeval g (h.choose * q - p * h.choose_spec.choose) = 0 := by
    simp only [map_sub, map_mul]
    field_simp [hq0, hq] at heq
    linear_combination heq
  have hpoly : h.choose * q = p * h.choose_spec.choose :=
    sub_eq_zero.mp ((aeval_eq_zero_iff_of_transcendental F hg _).mp hcross)
  have hder := congrArg (fun r => aeval g r.derivative) hpoly
  simp only [derivative_mul, map_add, map_mul] at hder
  have hpoly_ev := congrArg (aeval g) hpoly
  simp only [map_mul] at hpoly_ev
  congr 1
  field_simp [hq0, hq]
  linear_combination
    aeval g h.choose_spec.choose * aeval g q * hder -
    (aeval g h.choose_spec.choose.derivative * aeval g q +
      aeval g h.choose_spec.choose * aeval g q.derivative) * hpoly_ev

theorem polyRatioDeriv_of_mem {Ω : Type*} [Field Ω] (F : Subfield Ω) (g : Ω)
    (hg : ¬ IsAlgebraic F g) (qval : subfieldAdjoin F g) {a : Ω} (ha : a ∈ F) :
    (polyRatioDeriv F g hg qval ⟨a, le_subfieldAdjoin F g ha⟩ : Ω) = 0 := by
  rw [polyRatioDeriv_eval_ratio F g hg qval _ (C ⟨a, ha⟩) 1 (by simp) (by simp; rfl)]
  simp

theorem polyRatioDeriv_self {Ω : Type*} [Field Ω] (F : Subfield Ω) (g : Ω)
    (hg : ¬ IsAlgebraic F g) (qval : subfieldAdjoin F g) :
    (polyRatioDeriv F g hg qval ⟨g, mem_subfieldAdjoin_self F g⟩ : Ω) = qval.1 := by
  rw [polyRatioDeriv_eval_ratio F g hg qval _ X 1 (by simp) (by simp)]
  simp

/-- Derivative of `stepQ kind g` under any `FieldDerivation`. -/
theorem map_stepQ {L : Type*} [Field L] (d : FieldDerivation L) (kind : StepKind)
    {g : L} (h1 : kind = .lambertLike → 1 + g ≠ 0) :
    d (stepQ kind g) = match kind with
      | .prim => 0
      | .expInt => d g
      | .lambertLike => d g / (1 + g) ^ 2 := by
  cases kind with
  | prim => simp [stepQ]
  | expInt => simp [stepQ]
  | lambertLike =>
    have hg1 : 1 + g ≠ 0 := h1 rfl
    simp only [stepQ]
    rw [d.map_div g hg1, d.map_add, d.map_one, zero_add]
    ring

/-- Derivative of `Starget a b x` under any `FieldDerivation` vanishing on `a` and `b`. -/
theorem map_Starget {L : Type*} [Field L] (d : FieldDerivation L)
    {a b x : L} (ha : d a = 0) (hb : d b = 0) (hx : x ≠ 0) :
    d (Starget a b x) = (-(x ^ 2)⁻¹ + 2 * b / x ^ 3) * d x := by
  simp only [Starget]
  rw [d.map_sub, d.map_add, ha, zero_add, d.map_inv hx, d.map_div b (pow_ne_zero 2 hx),
    hb, zero_mul, zero_sub, d.map_pow x 2]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hx]
  ring

/-- **B06–B09 (commuting relative derivation and constant ratio):**
Under the one-step contradiction hypotheses (`x` and `g` transcendental over `F`, `x` algebraic
over `F(g)`, `D x = Rtarget a b x`, `D g = c * stepQ kind g` with `c ∈ F`),
on `L = F(x, g)` there exist a derivation `δ : FieldDerivation L` and a nonzero constant
`h ∈ D.constants` such that `δ|_F = 0`, `δ g = stepQ kind g`, and `δ x = h * Rtarget a b x`. -/
theorem exists_relative_derivation_constant_ratio
    {Ω : Type*} [Field Ω] [CharZero Ω]
    (D : FieldDerivation Ω) (F : Subfield Ω) (hF : D.BaseOK F)
    (kind : StepKind) {a b c x g : Ω}
    (ha : a ∈ D.constants) (hb : b ∈ D.constants) (hc : c ∈ F)
    (hx : ¬ IsAlgebraic F x) (hg : ¬ IsAlgebraic F g)
    (hx_alg : IsAlgebraic (subfieldAdjoin F g) x)
    (hODE_x : D x = Rtarget a b x)
    (hODE_g : D g = c * stepQ kind g) :
    let L := subfieldAdjoin (subfieldAdjoin F g) x
    ∃ (δ : FieldDerivation L) (h : Ω),
      h ∈ D.constants ∧ h ≠ 0 ∧
      (∀ z : Ω, (hz : z ∈ F) → (δ ⟨z, le_subfieldAdjoin _ x (le_subfieldAdjoin F g hz)⟩ : Ω) = 0) ∧
      (δ ⟨g, le_subfieldAdjoin _ x (mem_subfieldAdjoin_self F g)⟩ : Ω) = stepQ kind g ∧
      (δ ⟨x, mem_subfieldAdjoin_self _ x⟩ : Ω) = h * Rtarget a b x := by
  intro L
  have : CharZero L := RingHom.charZero L.subtype
  have hx0 : x ≠ 0 := transcendental_ne_zero F hx
  have hg1 : 1 + g ≠ 0 := transcendental_one_add_ne_zero F hg
  have haF : a ∈ F := hF.1 ha
  have hbF : b ∈ F := hF.1 hb
  have hden : a * x ^ 2 + x - b ≠ 0 := by
    intro h0
    let P : F[X] := C ⟨a, haF⟩ * X ^ 2 + X - C ⟨b, hbF⟩
    refine hx ⟨P, ?_, ?_⟩
    · intro hP0
      have := congrArg (fun Q => Q.coeff 1) hP0
      simp [P, coeff_X] at this
    · simp only [P, map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X]
      exact h0
  -- Stability of `Fg = F(g)` and `L = F(x, g)` under `D`.
  let Fg := subfieldAdjoin F g
  have hFg_stable : D.Stable Fg := D.stable_closure fun z hz => by
    rcases hz with hzg | hz
    · rw [hzg, hODE_g]
      exact Fg.mul_mem (le_subfieldAdjoin F g hc) (stepQ_mem_adjoin F kind g)
    · exact le_subfieldAdjoin F g (hF.2 z hz)
  have hL_stable : D.Stable L := D.stable_closure fun z hz => by
    rcases hz with hzx | hz
    · rw [hzx, hODE_x]
      exact L.div_mem (L.pow_mem (mem_subfieldAdjoin_self Fg x) 2)
        (L.sub_mem
          (L.add_mem
            (L.mul_mem (le_subfieldAdjoin Fg x (le_subfieldAdjoin F g haF))
              (L.pow_mem (mem_subfieldAdjoin_self Fg x) 2))
            (mem_subfieldAdjoin_self Fg x))
          (le_subfieldAdjoin Fg x (le_subfieldAdjoin F g hbF)))
    · exact le_subfieldAdjoin Fg x (hFg_stable z hz)
  -- B06: Construct `δ₀` on `Fg` and extend to `δ` on `L`.
  let qval : Fg := ⟨stepQ kind g, stepQ_mem_adjoin F kind g⟩
  let δ₀ : FieldDerivation Fg := polyRatioDeriv F g hg qval
  let E_g : Subfield L := subOfLe (le_subfieldAdjoin Fg x)
  let δ₀' : FieldDerivation E_g := {
    toFun := fun y => ⟨⟨(δ₀ ⟨y.1.1, y.2⟩).1, le_subfieldAdjoin Fg x (δ₀ ⟨y.1.1, y.2⟩).2⟩,
      (δ₀ ⟨y.1.1, y.2⟩).2⟩
    map_add' := fun u v => Subtype.ext (Subtype.ext (by
      change (δ₀ (⟨u.1.1, u.2⟩ + ⟨v.1.1, v.2⟩) : Ω) =
        (δ₀ ⟨u.1.1, u.2⟩ : Ω) + (δ₀ ⟨v.1.1, v.2⟩ : Ω)
      exact congrArg Subtype.val (δ₀.map_add ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩)))
    leibniz' := fun u v => Subtype.ext (Subtype.ext (by
      change (δ₀ (⟨u.1.1, u.2⟩ * ⟨v.1.1, v.2⟩) : Ω) =
        (δ₀ ⟨u.1.1, u.2⟩ : Ω) * v.1.1 + u.1.1 * (δ₀ ⟨v.1.1, v.2⟩ : Ω)
      exact congrArg Subtype.val (δ₀.leibniz ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩)))
  }
  let xL : L := ⟨x, mem_subfieldAdjoin_self Fg x⟩
  let gL : L := ⟨g, le_subfieldAdjoin Fg x (mem_subfieldAdjoin_self F g)⟩
  let aL : L := ⟨a, le_subfieldAdjoin Fg x (le_subfieldAdjoin F g haF)⟩
  let bL : L := ⟨b, le_subfieldAdjoin Fg x (le_subfieldAdjoin F g hbF)⟩
  let cL : L := ⟨c, le_subfieldAdjoin Fg x (le_subfieldAdjoin F g hc)⟩
  have hxL_alg : IsAlgebraic E_g xL := isAlgebraic_subOfLe (le_subfieldAdjoin Fg x) xL hx_alg
  have hgen_x : subfieldAdjoin E_g xL = ⊤ := subfieldAdjoin_subOfLe_top Fg x
  rcases extend_derivation_simple_algebraic E_g δ₀' hxL_alg hgen_x with ⟨δ, hδ_ext⟩
  have hδ_F : ∀ z : Ω, (hz : z ∈ F) →
      (δ ⟨z, le_subfieldAdjoin Fg x (le_subfieldAdjoin F g hz)⟩ : Ω) = 0 := by
    intro z hz
    have := hδ_ext ⟨⟨z, le_subfieldAdjoin Fg x (le_subfieldAdjoin F g hz)⟩,
      le_subfieldAdjoin F g hz⟩
    rw [this]
    exact polyRatioDeriv_of_mem F g hg qval hz
  have hδ_g : (δ gL : Ω) = stepQ kind g := by
    have := hδ_ext ⟨gL, mem_subfieldAdjoin_self F g⟩
    rw [this]
    exact polyRatioDeriv_self F g hg qval
  -- B07: Commutator `[DL, δ] = 0` on `L`.
  let DL : FieldDerivation L := D.restrict L hL_stable
  let comm : FieldDerivation L := FieldDerivation.commutator DL δ
  have hcomm_F : ∀ z : Ω, (hz : z ∈ F) →
      comm ⟨z, le_subfieldAdjoin Fg x (le_subfieldAdjoin F g hz)⟩ = 0 := by
    intro z hz
    apply Subtype.ext
    simp only [comm, FieldDerivation.commutator_apply, ZeroMemClass.coe_zero,
      sub_eq_zero, Subfield.coe_sub]
    have h1 : δ ⟨z, le_subfieldAdjoin Fg x (le_subfieldAdjoin F g hz)⟩ = 0 :=
      Subtype.ext (hδ_F z hz)
    rw [h1, DL.map_zero, ZeroMemClass.coe_zero]
    have hDzF : D z ∈ F := hF.2 z hz
    have h2 : DL ⟨z, le_subfieldAdjoin Fg x (le_subfieldAdjoin F g hz)⟩ =
        ⟨D z, le_subfieldAdjoin Fg x (le_subfieldAdjoin F g hDzF)⟩ := rfl
    rw [h2, hδ_F (D z) hDzF]
  have hcomm_g : comm gL = 0 := by
    apply Subtype.ext
    have hg1L : 1 + gL ≠ 0 := fun h => hg1 (congrArg Subtype.val h)
    have hDL_g : DL gL = cL * stepQ kind gL := Subtype.ext (by
      cases kind <;> simp [DL, gL, cL, stepQ, hODE_g])
    have hδ_gL : δ gL = stepQ kind gL := Subtype.ext (by
      cases kind <;> simp [gL, stepQ, hδ_g])
    have hδ_cL : δ cL = 0 := Subtype.ext (hδ_F c hc)
    have hcomm_eq : DL (δ gL) = δ (DL gL) := by
      rw [hδ_gL, hDL_g, δ.map_const_mul hδ_cL]
      rw [map_stepQ DL kind (fun _ => hg1L), map_stepQ δ kind (fun _ => hg1L)]
      cases kind with
      | prim => simp
      | expInt => rw [hDL_g, hδ_gL]
      | lambertLike => rw [hDL_g, hδ_gL]; ring
    simp [comm, hcomm_eq]
  have hcomm_Eg : ∀ y ∈ E_g, comm y = 0 := by
    intro y hy
    let K : Subfield Ω := ((RelDerivation.ofFieldDerivation comm).kerSubfield).map L.subtype
    have hle : Fg ≤ K := subfieldAdjoin_le
      (fun z hz => ⟨⟨z, le_subfieldAdjoin Fg x (le_subfieldAdjoin F g hz)⟩, hcomm_F z hz, rfl⟩)
      ⟨gL, hcomm_g, rfl⟩
    rcases hle hy with ⟨w, hw, hwy⟩
    have : w = y := Subtype.ext hwy
    rw [← this]
    exact hw
  have hcomm_x : comm xL = 0 :=
    (RelDerivation.ofFieldDerivation comm).eq_zero_of_isAlgebraic E_g hcomm_Eg hxL_alg
  have hDL_δx : DL (δ xL) = δ (DL xL) := sub_eq_zero.mp hcomm_x
  -- B08: `δ xL ≠ 0` by mutual algebraicity (B05).
  have hδx_ne : δ xL ≠ 0 := by
    intro hδx0
    have hg_alg_Fx : IsAlgebraic (subfieldAdjoin F x) g :=
      mutual_algebraicity F hx hg hx_alg
    have hL_eq : L = subfieldAdjoin (subfieldAdjoin F x) g := subfieldAdjoin_comm F x g
    have hFx_le_L : subfieldAdjoin F x ≤ L := by
      rw [hL_eq]; exact le_subfieldAdjoin _ g
    let E_x : Subfield L := subOfLe hFx_le_L
    have hδ_Ex : ∀ y ∈ E_x, δ y = 0 := by
      intro y hy
      let K : Subfield Ω := ((RelDerivation.ofFieldDerivation δ).kerSubfield).map L.subtype
      have hle : subfieldAdjoin F x ≤ K := subfieldAdjoin_le
        (fun z hz => ⟨⟨z, le_subfieldAdjoin Fg x (le_subfieldAdjoin F g hz)⟩,
          Subtype.ext (hδ_F z hz), rfl⟩)
        ⟨xL, hδx0, rfl⟩
      rcases hle hy with ⟨w, hw, hwy⟩
      have : w = y := Subtype.ext hwy
      rw [← this]
      exact hw
    have hgL_alg : IsAlgebraic E_x gL := isAlgebraic_subOfLe hFx_le_L gL hg_alg_Fx
    have hδg0 : δ gL = 0 :=
      (RelDerivation.ofFieldDerivation δ).eq_zero_of_isAlgebraic E_x hδ_Ex hgL_alg
    have : stepQ kind g = 0 := hδ_g.symm.trans (congrArg Subtype.val hδg0)
    exact stepQ_ne_zero_of_transcendental F kind hg this
  -- B09: `hL = Starget aL bL xL * δ xL` satisfies `DL hL = 0` and `hL ≠ 0`.
  have hxL0 : xL ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hdenL : aL * xL ^ 2 + xL - bL ≠ 0 := fun h => hden (congrArg Subtype.val h)
  have hDL_x : DL xL = Rtarget aL bL xL := Subtype.ext (by
    simpa [DL, Rtarget, aL, bL, xL] using hODE_x)
  let hL : L := Starget aL bL xL * δ xL
  have hDL_a : DL aL = 0 := Subtype.ext ha
  have hDL_b : DL bL = 0 := Subtype.ext hb
  have hδ_a : δ aL = 0 := Subtype.ext (hδ_F a haF)
  have hδ_b : δ bL = 0 := Subtype.ext (hδ_F b hbF)
  have hS_prod : Starget aL bL xL * DL xL = 1 := by
    rw [hDL_x]
    exact Starget_mul_Rtarget hxL0 hdenL
  have hδ_prod : δ (Starget aL bL xL) * DL xL + Starget aL bL xL * δ (DL xL) = 0 := by
    rw [← δ.leibniz, hS_prod, δ.map_one]
  have hDL_hL : DL hL = 0 := by
    simp only [hL, DL.leibniz, hDL_δx]
    have hsub : Starget aL bL xL * δ (DL xL) = -(δ (Starget aL bL xL) * DL xL) :=
      eq_neg_of_add_eq_zero_right hδ_prod
    rw [hsub, map_Starget DL hDL_a hDL_b hxL0, map_Starget δ hδ_a hδ_b hxL0]
    ring
  have hhL_ne : hL ≠ 0 := mul_ne_zero (Starget_ne_zero hxL0 hdenL) hδx_ne
  refine ⟨δ, hL.1, congrArg Subtype.val hDL_hL, fun h => hhL_ne (Subtype.ext h),
    hδ_F, hδ_g, ?_⟩
  have heq : δ xL = hL * Rtarget aL bL xL := by
    simp only [hL]
    calc δ xL = 1 * δ xL := (one_mul _).symm
      _ = (Starget aL bL xL * Rtarget aL bL xL) * δ xL := by rw [Starget_mul_Rtarget hxL0 hdenL]
      _ = Starget aL bL xL * δ xL * Rtarget aL bL xL := by ring
  simpa [Rtarget, aL, bL, xL] using congrArg Subtype.val heq

end TwoBodyProof
