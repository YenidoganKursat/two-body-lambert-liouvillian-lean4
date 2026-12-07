import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Differential Fields and Relative Derivations (B01)

Defines:
- `FieldDerivation Ω`: a derivation `Ω → Ω` on a field `Ω` (additive + Leibniz rule),
  together with conversions to/from mathlib's `Derivation ℚ Ω Ω` in characteristic zero.
- `constants D : Subfield Ω`: the subfield of constants `{z | D z = 0}`.
- `Stable D F` and `BaseOK D F`: differential stability and containment of all ambient constants.
- `commutator D₁ D₂`: Lie bracket `[D₁, D₂] = D₁ ∘ D₂ - D₂ ∘ D₁` as a `FieldDerivation`.
- `rescale c D`: scaling a derivation by `c ∈ Ω` (preserving `constants` for `c ≠ 0`).
- `RelDerivation ι`: a derivation `L → M` along a ring homomorphism `ι : L →+* M`,
  avoiding module typeclass diamonds during local Laurent-series transfer (B03, B14).
-/

namespace TwoBodyProof

/-- A derivation on a field `Ω`: an additive map satisfying the Leibniz rule. -/
structure FieldDerivation (Ω : Type*) [Field Ω] where
  toFun : Ω → Ω
  map_add' : ∀ x y : Ω, toFun (x + y) = toFun x + toFun y
  leibniz' : ∀ x y : Ω, toFun (x * y) = toFun x * y + x * toFun y

namespace FieldDerivation

variable {Ω : Type*} [Field Ω]

instance : FunLike (FieldDerivation Ω) Ω Ω where
  coe := FieldDerivation.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {D₁ D₂ : FieldDerivation Ω} (h : ∀ x, D₁ x = D₂ x) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

@[simp]
theorem map_add (D : FieldDerivation Ω) (x y : Ω) : D (x + y) = D x + D y :=
  D.map_add' x y

theorem leibniz (D : FieldDerivation Ω) (x y : Ω) : D (x * y) = D x * y + x * D y :=
  D.leibniz' x y

@[simp]
theorem map_zero (D : FieldDerivation Ω) : D 0 = 0 := by
  have h : D (0 + 0) = D 0 + D 0 := D.map_add 0 0
  rw [add_zero] at h
  linear_combination -h

@[simp]
theorem map_neg (D : FieldDerivation Ω) (x : Ω) : D (-x) = -D x := by
  have h : D (-x + x) = D (-x) + D x := D.map_add (-x) x
  rw [neg_add_cancel, D.map_zero] at h
  linear_combination -h

@[simp]
theorem map_sub (D : FieldDerivation Ω) (x y : Ω) : D (x - y) = D x - D y := by
  rw [sub_eq_add_neg, D.map_add, D.map_neg, ← sub_eq_add_neg]

@[simp]
theorem map_one (D : FieldDerivation Ω) : D 1 = 0 := by
  have h := D.leibniz 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

def toAddMonoidHom (D : FieldDerivation Ω) : Ω →+ Ω where
  toFun := D
  map_zero' := D.map_zero
  map_add' := D.map_add

@[simp]
theorem map_sum (D : FieldDerivation Ω) {ι : Type*} (s : Finset ι) (f : ι → Ω) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) :=
  _root_.map_sum D.toAddMonoidHom f s

@[simp]
theorem map_natCast (D : FieldDerivation Ω) (n : ℕ) : D (n : Ω) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih]

@[simp]
theorem map_intCast (D : FieldDerivation Ω) (n : ℤ) : D (n : Ω) = 0 := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [Int.cast_negSucc]

theorem map_inv (D : FieldDerivation Ω) {x : Ω} (hx : x ≠ 0) :
    D x⁻¹ = -D x / x ^ 2 := by
  have h := D.leibniz x x⁻¹
  rw [mul_inv_cancel₀ hx, D.map_one] at h
  field_simp [hx] at h ⊢
  linear_combination -h

theorem map_div (D : FieldDerivation Ω) (x : Ω) {y : Ω} (hy : y ≠ 0) :
    D (x / y) = (D x * y - x * D y) / y ^ 2 := by
  rw [div_eq_mul_inv, D.leibniz, D.map_inv hy]
  field_simp [hy]
  ring

@[simp]
theorem map_ratCast (D : FieldDerivation Ω) [CharZero Ω] (q : ℚ) : D (q : Ω) = 0 := by
  rw [Rat.cast_def, D.map_div _ (by exact_mod_cast q.den_nz)]
  simp

theorem map_pow (D : FieldDerivation Ω) (x : Ω) :
    ∀ n : ℕ, D (x ^ n) = (n : Ω) * x ^ (n - 1) * D x
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [pow_succ, D.leibniz, map_pow D x (n + 1)]
    have h1 : n + 2 - 1 = n + 1 := rfl
    have h2 : n + 1 - 1 = n := rfl
    rw [h1, h2, pow_succ]
    push_cast
    ring

theorem map_const_mul (D : FieldDerivation Ω) {c : Ω} (hc : D c = 0) (x : Ω) :
    D (c * x) = c * D x := by
  rw [D.leibniz, hc, zero_mul, zero_add]

theorem map_mul_const (D : FieldDerivation Ω) (x : Ω) {c : Ω} (hc : D c = 0) :
    D (x * c) = D x * c := by
  rw [D.leibniz, hc, mul_zero, add_zero]

/-- Convert a standard mathlib `Derivation ℚ Ω Ω` to a `FieldDerivation Ω`. -/
def ofMathlibDerivation [Algebra ℚ Ω] (D : Derivation ℚ Ω Ω) : FieldDerivation Ω where
  toFun := D
  map_add' := D.map_add
  leibniz' x y := by rw [D.leibniz]; simp [smul_eq_mul, mul_comm, add_comm]

/-- Convert a `FieldDerivation Ω` (in characteristic zero) to a mathlib `Derivation ℚ Ω Ω`. -/
def toMathlibDerivation [CharZero Ω] [Algebra ℚ Ω] (D : FieldDerivation Ω) : Derivation ℚ Ω Ω where
  toFun := D
  map_add' := D.map_add
  map_smul' q x := by
    simp only [Algebra.smul_def, RingHom.id_apply]
    have hq : D (algebraMap ℚ Ω q) = 0 := by
      rw [← Rat.num_div_den q, map_div₀, _root_.map_intCast, _root_.map_natCast,
        D.map_div _ (by exact_mod_cast q.den_nz)]
      simp
    exact D.map_const_mul hq x
  map_one_eq_zero' := D.map_one
  leibniz' x y := by
    change D (x * y) = x * D y + y * D x
    rw [D.leibniz]
    ring

/-- **B01:** The subfield of constants `ker D = {z ∈ Ω | D z = 0}`. -/
def constants (D : FieldDerivation Ω) : Subfield Ω where
  carrier := {z : Ω | D z = 0}
  zero_mem' := D.map_zero
  one_mem' := D.map_one
  add_mem' {x y} hx hy := by
    change D (x + y) = 0
    change D x = 0 at hx
    change D y = 0 at hy
    rw [D.map_add, hx, hy, add_zero]
  neg_mem' {x} hx := by
    change D (-x) = 0
    change D x = 0 at hx
    rw [D.map_neg, hx, neg_zero]
  mul_mem' {x y} hx hy := by
    change D (x * y) = 0
    change D x = 0 at hx
    change D y = 0 at hy
    rw [D.leibniz, hx, hy]; ring
  inv_mem' {x} hx := by
    change D x⁻¹ = 0
    change D x = 0 at hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · rw [D.map_inv hx0, hx]; simp

@[simp]
theorem mem_constants {D : FieldDerivation Ω} {z : Ω} :
    z ∈ D.constants ↔ D z = 0 := Iff.rfl

/-- A subfield `F` is `D`-stable if `D(F) ⊆ F`. -/
def Stable (D : FieldDerivation Ω) (F : Subfield Ω) : Prop :=
  ∀ z : Ω, z ∈ F → D z ∈ F

/-- A subfield `F` satisfies `BaseOK D F` if it contains all ambient constants and is `D`-stable. -/
def BaseOK (D : FieldDerivation Ω) (F : Subfield Ω) : Prop :=
  D.constants ≤ F ∧ D.Stable F

theorem stable_constants (D : FieldDerivation Ω) : D.Stable D.constants := by
  intro z hz
  change D (D z) = 0
  rw [mem_constants.mp hz, D.map_zero]

theorem baseOK_constants (D : FieldDerivation Ω) : D.BaseOK D.constants :=
  ⟨le_rfl, D.stable_constants⟩

/-- The set of elements of a subfield `F` whose derivative stays in `F` is a subfield. -/
def stableSubfield (D : FieldDerivation Ω) (F : Subfield Ω) : Subfield Ω where
  carrier := {z : Ω | z ∈ F ∧ D z ∈ F}
  zero_mem' := ⟨F.zero_mem, by rw [D.map_zero]; exact F.zero_mem⟩
  one_mem' := ⟨F.one_mem, by rw [D.map_one]; exact F.zero_mem⟩
  add_mem' {x y} hx hy := ⟨F.add_mem hx.1 hy.1, by rw [D.map_add]; exact F.add_mem hx.2 hy.2⟩
  neg_mem' {x} hx := ⟨F.neg_mem hx.1, by rw [D.map_neg]; exact F.neg_mem hx.2⟩
  mul_mem' {x y} hx hy := ⟨F.mul_mem hx.1 hy.1, by
    rw [D.leibniz]; exact F.add_mem (F.mul_mem hx.2 hy.1) (F.mul_mem hx.1 hy.2)⟩
  inv_mem' {x} hx := ⟨F.inv_mem hx.1, by
    by_cases hx0 : x = 0
    · simp [hx0, F.zero_mem]
    · rw [D.map_inv hx0]
      exact F.div_mem (F.neg_mem hx.2) (F.pow_mem hx.1 2)⟩

theorem stable_closure (D : FieldDerivation Ω) {S : Set Ω}
    (hS : ∀ z ∈ S, D z ∈ Subfield.closure S) :
    D.Stable (Subfield.closure S) := by
  intro z hz
  have hle : Subfield.closure S ≤ D.stableSubfield (Subfield.closure S) := by
    rw [Subfield.closure_le]
    intro s hs
    exact ⟨Subfield.subset_closure hs, hS s hs⟩
  exact (hle hz).2

theorem stable_sup (D : FieldDerivation Ω) {F E : Subfield Ω}
    (hF : D.Stable F) (hE : D.Stable E) : D.Stable (F ⊔ E) := by
  have hle : F ⊔ E ≤ D.stableSubfield (F ⊔ E) := sup_le
    (fun z hz => ⟨(le_sup_left : F ≤ F ⊔ E) hz, (le_sup_left : F ≤ F ⊔ E) (hF z hz)⟩)
    (fun z hz => ⟨(le_sup_right : E ≤ F ⊔ E) hz, (le_sup_right : E ≤ F ⊔ E) (hE z hz)⟩)
  intro z hz
  exact (hle hz).2

/-- Restrict a `FieldDerivation Ω` to a `D`-stable subfield `F`. -/
def restrict (D : FieldDerivation Ω) (F : Subfield Ω) (hF : D.Stable F) : FieldDerivation F where
  toFun x := ⟨D x.1, hF x.1 x.2⟩
  map_add' x y := Subtype.ext (D.map_add x.1 y.1)
  leibniz' x y := Subtype.ext (D.leibniz x.1 y.1)

@[simp]
theorem coe_restrict (D : FieldDerivation Ω) (F : Subfield Ω) (hF : D.Stable F) (x : F) :
    (D.restrict F hF x : Ω) = D x.1 := rfl

/-- Lie commutator `[D₁, D₂] = D₁ ∘ D₂ - D₂ ∘ D₁` of two field derivations. -/
def commutator (D₁ D₂ : FieldDerivation Ω) : FieldDerivation Ω where
  toFun x := D₁ (D₂ x) - D₂ (D₁ x)
  map_add' x y := by simp only [map_add]; ring
  leibniz' x y := by simp only [leibniz, map_add]; ring

@[simp]
theorem commutator_apply (D₁ D₂ : FieldDerivation Ω) (x : Ω) :
    commutator D₁ D₂ x = D₁ (D₂ x) - D₂ (D₁ x) := rfl

/-- Scale a field derivation by `c ∈ Ω`. -/
def rescale (c : Ω) (D : FieldDerivation Ω) : FieldDerivation Ω where
  toFun x := c * D x
  map_add' x y := by rw [D.map_add, mul_add]
  leibniz' x y := by rw [D.leibniz]; ring

@[simp]
theorem rescale_apply (c : Ω) (D : FieldDerivation Ω) (x : Ω) :
    rescale c D x = c * D x := rfl

theorem constants_rescale {c : Ω} (hc : c ≠ 0) (D : FieldDerivation Ω) :
    (D.rescale c).constants = D.constants := by
  ext z
  simp [mem_constants, hc]

theorem stable_rescale {c : Ω} {F : Subfield Ω} (hc : c ∈ F) {D : FieldDerivation Ω}
    (hF : D.Stable F) : (D.rescale c).Stable F := fun z hz =>
  F.mul_mem hc (hF z hz)

end FieldDerivation

/-- A derivation `d : L → M` along a field homomorphism `ι : L →+* M`. -/
structure RelDerivation {L M : Type*} [Field L] [Field M] (ι : L →+* M) where
  toFun : L → M
  map_add' : ∀ x y : L, toFun (x + y) = toFun x + toFun y
  leibniz' : ∀ x y : L, toFun (x * y) = toFun x * ι y + ι x * toFun y

namespace RelDerivation

variable {L M : Type*} [Field L] [Field M] {ι : L →+* M}

instance : FunLike (RelDerivation ι) L M where
  coe := RelDerivation.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {d₁ d₂ : RelDerivation ι} (h : ∀ x, d₁ x = d₂ x) : d₁ = d₂ :=
  DFunLike.ext d₁ d₂ h

@[simp]
theorem map_add (d : RelDerivation ι) (x y : L) : d (x + y) = d x + d y :=
  d.map_add' x y

theorem leibniz (d : RelDerivation ι) (x y : L) : d (x * y) = d x * ι y + ι x * d y :=
  d.leibniz' x y

@[simp]
theorem map_zero (d : RelDerivation ι) : d 0 = 0 := by
  have h := d.map_add 0 0
  rw [add_zero] at h
  linear_combination -h

@[simp]
theorem map_neg (d : RelDerivation ι) (x : L) : d (-x) = -d x := by
  have h := d.map_add (-x) x
  rw [neg_add_cancel, d.map_zero] at h
  linear_combination -h

@[simp]
theorem map_sub (d : RelDerivation ι) (x y : L) : d (x - y) = d x - d y := by
  rw [sub_eq_add_neg, d.map_add, d.map_neg, ← sub_eq_add_neg]

@[simp]
theorem map_one (d : RelDerivation ι) : d 1 = 0 := by
  have h := d.leibniz 1 1
  simp only [mul_one, _root_.map_one, one_mul] at h
  linear_combination -h

theorem map_inv (d : RelDerivation ι) {x : L} (hx : x ≠ 0) :
    d x⁻¹ = -d x / (ι x) ^ 2 := by
  have hι : ι x ≠ 0 := (map_ne_zero ι).mpr hx
  have h := d.leibniz x x⁻¹
  rw [mul_inv_cancel₀ hx, d.map_one, map_inv₀] at h
  field_simp [hι] at h ⊢
  linear_combination -h

/-- The kernel `{z ∈ L | d z = 0}` is a subfield of `L`. -/
def kerSubfield (d : RelDerivation ι) : Subfield L where
  carrier := {z : L | d z = 0}
  zero_mem' := d.map_zero
  one_mem' := d.map_one
  add_mem' {x y} hx hy := by
    change d (x + y) = 0; change d x = 0 at hx; change d y = 0 at hy
    rw [d.map_add, hx, hy, add_zero]
  neg_mem' {x} hx := by
    change d (-x) = 0; change d x = 0 at hx
    rw [d.map_neg, hx, neg_zero]
  mul_mem' {x y} hx hy := by
    change d (x * y) = 0; change d x = 0 at hx; change d y = 0 at hy
    rw [d.leibniz, hx, hy]; ring
  inv_mem' {x} hx := by
    change d x⁻¹ = 0; change d x = 0 at hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · rw [d.map_inv hx0, hx]; simp

/-- Difference of two relative derivations along the same homomorphism `ι`. -/
def sub (d₁ d₂ : RelDerivation ι) : RelDerivation ι where
  toFun x := d₁ x - d₂ x
  map_add' x y := by simp only [map_add]; ring
  leibniz' x y := by simp only [leibniz]; ring

/-- Multiply a relative derivation on the left by a scalar `c ∈ M`. -/
def smul (c : M) (d : RelDerivation ι) : RelDerivation ι where
  toFun x := c * d x
  map_add' x y := by rw [d.map_add, mul_add]
  leibniz' x y := by rw [d.leibniz]; ring

/-- View a `FieldDerivation L` as a `RelDerivation (RingHom.id L)`. -/
def ofFieldDerivation (D : FieldDerivation L) : RelDerivation (RingHom.id L) where
  toFun := D
  map_add' := D.map_add
  leibniz' := D.leibniz

/-- Post-compose a `FieldDerivation L` with a ring hom `ι : L →+* M`. -/
def compLeft (ι : L →+* M) (D : FieldDerivation L) : RelDerivation ι where
  toFun x := ι (D x)
  map_add' x y := by rw [D.map_add, _root_.map_add]
  leibniz' x y := by rw [D.leibniz, _root_.map_add, _root_.map_mul, _root_.map_mul]

/-- Pre-compose a `FieldDerivation M` with a ring hom `ι : L →+* M`. -/
def compRight (D : FieldDerivation M) (ι : L →+* M) : RelDerivation ι where
  toFun x := D (ι x)
  map_add' x y := by rw [_root_.map_add, D.map_add]
  leibniz' x y := by rw [_root_.map_mul, D.leibniz]

end RelDerivation

end TwoBodyProof
