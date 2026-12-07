import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Basic
import TwoBodyProof.Algebra.Derivation

/-!
# Derivations on Algebraic Extensions and Mutual Algebraicity (B02, B03, B05)

Contains:
- `RelDerivation.map_eval₂_of_vanish` and **B03** (`algebraic_derivation_unique`):
  two derivations `L → M` along a field embedding `ι : L →+* M` agreeing on `E ≤ L`
  agree on every element separable algebraic over `E` (all algebraic elements in char 0).
- **B02a** (`FieldDerivation.eq_zero_of_isAlgebraic_constants`): any element algebraic over
  `constants D` in characteristic zero has `D z = 0`.
- **B02b** (`FieldDerivation.stable_of_isAlgebraic`): if `F ≤ G` is an algebraic extension in
  characteristic zero and `F` is `D`-stable, then `G` is automatically `D`-stable.
- **B02c** (`extend_derivation_simple_algebraic`): given a `FieldDerivation` on `E` and `z`
  algebraic over `E` (in char 0), construct a `FieldDerivation` on `E⟮z⟯` extending it.
- **B05** (`mutual_algebraicity`): if `x, g ∈ Ω` are both transcendental over `F : Subfield Ω`
  and `x` is algebraic over `F⟮g⟯`, then `g` is algebraic over `F⟮x⟯`.
-/

namespace TwoBodyProof

open Polynomial

/-- Helper: `subfieldAdjoin F g` is the smallest subfield of `Ω` containing `F` and `g`. -/
def subfieldAdjoin {Ω : Type*} [Field Ω] (F : Subfield Ω) (g : Ω) : Subfield Ω :=
  Subfield.closure (insert g (F : Set Ω))

theorem le_subfieldAdjoin {Ω : Type*} [Field Ω] (F : Subfield Ω) (g : Ω) :
    F ≤ subfieldAdjoin F g := fun _ hx =>
  Subfield.subset_closure (Set.mem_insert_of_mem g hx)

theorem mem_subfieldAdjoin_self {Ω : Type*} [Field Ω] (F : Subfield Ω) (g : Ω) :
    g ∈ subfieldAdjoin F g :=
  Subfield.subset_closure (Set.mem_insert g _)

theorem subfieldAdjoin_le {Ω : Type*} [Field Ω] {F G : Subfield Ω} {g : Ω}
    (hFG : F ≤ G) (hg : g ∈ G) : subfieldAdjoin F g ≤ G := by
  rw [subfieldAdjoin, Subfield.closure_le]
  intro x hx
  rcases hx with rfl | hx
  · exact hg
  · exact hFG hx

theorem subfieldAdjoin_eq_adjoin_toSubfield {Ω : Type*} [Field Ω] (F : Subfield Ω) (g : Ω) :
    subfieldAdjoin F g = (IntermediateField.adjoin F ({g} : Set Ω)).toSubfield := by
  apply le_antisymm
  · exact subfieldAdjoin_le
      (fun x hx => IntermediateField.algebraMap_mem (IntermediateField.adjoin F ({g} : Set Ω))
        (⟨x, hx⟩ : F))
      (IntermediateField.mem_adjoin_simple_self F g)
  · intro x hx
    let K : IntermediateField F Ω := {
      carrier := subfieldAdjoin F g
      mul_mem' := (subfieldAdjoin F g).mul_mem'
      add_mem' := (subfieldAdjoin F g).add_mem'
      inv_mem' := (subfieldAdjoin F g).inv_mem'
      algebraMap_mem' := fun r => le_subfieldAdjoin F g r.2
    }
    have hle : IntermediateField.adjoin F ({g} : Set Ω) ≤ K := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact mem_subfieldAdjoin_self F g
    exact hle hx

/-- Membership in `subfieldAdjoin E z` for algebraic `z` means being `aeval z Q` for some `Q : E[X]`. -/
theorem exists_aeval_of_mem_subfieldAdjoin_algebraic {L : Type*} [Field L]
    (E : Subfield L) {z : L} (hz : IsAlgebraic E z) {y : L} (hy : y ∈ subfieldAdjoin E z) :
    ∃ Q : E[X], aeval z Q = y := by
  rw [subfieldAdjoin_eq_adjoin_toSubfield] at hy
  have hy' : y ∈ Algebra.adjoin E ({z} : Set L) := by
    have heq := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (F := E) hz
    change y ∈ (IntermediateField.adjoin E ({z} : Set L)).toSubalgebra at hy
    rwa [heq] at hy
  rwa [Algebra.adjoin_singleton_eq_range_aeval] at hy'

/-- Coefficientwise application of an additive map `d : R →+ S` to a polynomial `P : R[X]`. -/
noncomputable def mapPolyAdd {R S : Type*} [Semiring R] [Semiring S]
    (d : R →+ S) (P : R[X]) : S[X] :=
  ∑ i ∈ P.support, monomial i (d (P.coeff i))

@[simp]
theorem coeff_mapPolyAdd {R S : Type*} [Semiring R] [Semiring S]
    (d : R →+ S) (P : R[X]) (n : ℕ) :
    (mapPolyAdd d P).coeff n = d (P.coeff n) := by
  classical
  simp only [mapPolyAdd, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, d.map_zero]

@[simp]
theorem mapPolyAdd_zero {R S : Type*} [Semiring R] [Semiring S] (d : R →+ S) :
    mapPolyAdd d 0 = 0 :=
  Polynomial.ext fun n => by simp

@[simp]
theorem mapPolyAdd_add {R S : Type*} [Semiring R] [Semiring S]
    (d : R →+ S) (P Q : R[X]) :
    mapPolyAdd d (P + Q) = mapPolyAdd d P + mapPolyAdd d Q :=
  Polynomial.ext fun n => by simp

@[simp]
theorem mapPolyAdd_C {R S : Type*} [Semiring R] [Semiring S]
    (d : R →+ S) (a : R) :
    mapPolyAdd d (C a) = C (d a) :=
  Polynomial.ext fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    · simp [coeff_C, hn]

@[simp]
theorem mapPolyAdd_monomial {R S : Type*} [Semiring R] [Semiring S]
    (d : R →+ S) (n : ℕ) (a : R) :
    mapPolyAdd d (monomial n a) = monomial n (d a) :=
  Polynomial.ext fun m => by
    by_cases hm : m = n
    · subst hm; simp
    · simp [coeff_monomial, Ne.symm hm]

/-- General derivative formula for polynomial evaluation under a `FieldDerivation`. -/
theorem FieldDerivation.map_eval {Ω : Type*} [Field Ω] (D : FieldDerivation Ω)
    (P : Ω[X]) (z : Ω) :
    D (P.eval z) = (mapPolyAdd D.toAddMonoidHom P).eval z + P.derivative.eval z * D z := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [eval_add, D.map_add, mapPolyAdd_add, derivative_add, ihP, ihQ]
    ring
  | monomial n a =>
    cases n with
    | zero =>
      simp [monomial_zero_left, FieldDerivation.toAddMonoidHom]
    | succ n =>
      simp only [eval_monomial, mapPolyAdd_monomial, derivative_monomial,
        D.leibniz, D.map_pow, Nat.add_sub_cancel, Nat.cast_succ, FieldDerivation.toAddMonoidHom,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      ring

theorem RelDerivation.map_pow {L M : Type*} [Field L] [Field M]
    {ι : L →+* M} (d : RelDerivation ι) (z : L) :
    ∀ k : ℕ, d (z ^ k) = (k : M) * (ι z) ^ (k - 1) * d z
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [pow_succ, d.leibniz, map_pow d z (k + 1), _root_.map_pow]
    have h1 : k + 2 - 1 = k + 1 := rfl
    have h2 : k + 1 - 1 = k := rfl
    rw [h1, h2, pow_succ]
    push_cast
    ring

/-- Derivative of `eval₂ E.subtype z P` under a `RelDerivation` that vanishes on `E`. -/
theorem RelDerivation.map_eval₂_of_vanish {L M : Type*} [Field L] [Field M]
    {ι : L →+* M} (d : RelDerivation ι) (E : Subfield L)
    (hE : ∀ a ∈ E, d a = 0) (P : E[X]) (z : L) :
    d (P.eval₂ E.subtype z) = ι (P.derivative.eval₂ E.subtype z) * d z := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [eval₂_add, d.map_add, _root_.map_add, ihP, ihQ]
    ring
  | monomial n a =>
    cases n with
    | zero =>
      simp only [monomial_zero_left, eval₂_C, derivative_C, eval₂_zero, _root_.map_zero, zero_mul,
        Subfield.coe_subtype]
      exact hE a.1 a.2
    | succ n =>
      simp only [eval₂_monomial, derivative_monomial, Subfield.coe_subtype,
        d.leibniz, hE a.1 a.2, zero_mul, zero_add, d.map_pow, Nat.add_sub_cancel,
        _root_.map_mul, _root_.map_pow, _root_.map_add, _root_.map_one, _root_.map_natCast,
        Nat.cast_succ]
      ring

/-- In characteristic zero, the derivative of the minimal polynomial of an algebraic element
is nonzero at that element. -/
theorem minpoly_derivative_aeval_ne_zero {E L : Type*} [Field E] [Field L]
    [Algebra E L] [CharZero E] {z : L} (hz : IsAlgebraic E z) :
    aeval z (minpoly E z).derivative ≠ 0 := by
  have hirr : Irreducible (minpoly E z) := minpoly.irreducible hz.isIntegral
  have hsep : (minpoly E z).Separable := hirr.separable
  exact hsep.aeval_derivative_ne_zero (minpoly.aeval E z)

/-- **B03 (uniqueness into external field):** If `d : RelDerivation ι` vanishes on `E : Subfield L`,
then `d` vanishes on every element `z : L` algebraic over `E` (in characteristic zero). -/
theorem RelDerivation.eq_zero_of_isAlgebraic {L M : Type*} [Field L] [Field M]
    [CharZero L] {ι : L →+* M} (d : RelDerivation ι) (E : Subfield L)
    (hE : ∀ a ∈ E, d a = 0) {z : L} (hz : IsAlgebraic E z) :
    d z = 0 := by
  have : CharZero E := RingHom.charZero E.subtype
  have hP0 : (minpoly E z).eval₂ E.subtype z = 0 := minpoly.aeval E z
  have hd := d.map_eval₂_of_vanish E hE (minpoly E z) z
  rw [hP0, d.map_zero] at hd
  have hder : (minpoly E z).derivative.eval₂ E.subtype z ≠ 0 :=
    minpoly_derivative_aeval_ne_zero hz
  have hιder : ι ((minpoly E z).derivative.eval₂ E.subtype z) ≠ 0 :=
    (map_ne_zero ι).mpr hder
  exact (mul_eq_zero.mp hd.symm).resolve_left hιder

/-- **B03 (equality form):** Two relative derivations `L → M` along `ι` agreeing on `E`
agree on every element of `L` algebraic over `E`. -/
theorem algebraic_derivation_unique {L M : Type*} [Field L] [Field M]
    [CharZero L] {ι : L →+* M} (d₁ d₂ : RelDerivation ι) (E : Subfield L)
    (hE : ∀ a ∈ E, d₁ a = d₂ a) {z : L} (hz : IsAlgebraic E z) :
    d₁ z = d₂ z := by
  have hsub : (d₁.sub d₂) z = 0 :=
    (d₁.sub d₂).eq_zero_of_isAlgebraic E (fun a ha => sub_eq_zero.mpr (hE a ha)) hz
  exact sub_eq_zero.mp hsub

/-- **B02a:** For a `FieldDerivation D`, if `z` is algebraic over `constants D` (char 0),
then `D z = 0`. -/
theorem FieldDerivation.eq_zero_of_isAlgebraic_constants {Ω : Type*} [Field Ω] [CharZero Ω]
    (D : FieldDerivation Ω) {z : Ω} (hz : IsAlgebraic D.constants z) :
    D z = 0 :=
  (RelDerivation.ofFieldDerivation D).eq_zero_of_isAlgebraic D.constants (fun _ ha => ha) hz

/-- **B02a (contrapositive):** If `D z ≠ 0` (char 0), then `z` is transcendental over `constants D`. -/
theorem FieldDerivation.not_isAlgebraic_constants_of_ne_zero {Ω : Type*} [Field Ω] [CharZero Ω]
    (D : FieldDerivation Ω) {z : Ω} (hz : D z ≠ 0) :
    ¬ IsAlgebraic D.constants z :=
  fun halg => hz (D.eq_zero_of_isAlgebraic_constants halg)

/-- **B02 (explicit formula for algebraic element derivative) & automatic stability:**
If `F ≤ G` is an algebraic extension in characteristic zero and `F` is `D`-stable,
then `G` is `D`-stable. -/
theorem FieldDerivation.stable_of_isAlgebraic {Ω : Type*} [Field Ω] [CharZero Ω]
    (D : FieldDerivation Ω) {F G : Subfield Ω} (hFG : F ≤ G)
    (halg : ∀ z ∈ G, IsAlgebraic F z) (hF : D.Stable F) :
    D.Stable G := by
  intro z hz
  have : CharZero F := RingHom.charZero F.subtype
  let P : F[X] := minpoly F z
  let PΩ : Ω[X] := P.map F.subtype
  have hP0 : PΩ.eval z = 0 := by
    rw [eval_map]
    exact minpoly.aeval F z
  have hder_ne : PΩ.derivative.eval z ≠ 0 := by
    simp only [PΩ, derivative_map, eval_map]
    exact minpoly_derivative_aeval_ne_zero (halg z hz)
  have hdiff := D.map_eval PΩ z
  rw [hP0, D.map_zero] at hdiff
  have hDz : D z = -((mapPolyAdd D.toAddMonoidHom PΩ).eval z) / (PΩ.derivative.eval z) := by
    field_simp [hder_ne]
    linear_combination -hdiff
  rw [hDz]
  have heval_mem : ∀ Q : Ω[X], (∀ i, Q.coeff i ∈ G) → Q.eval z ∈ G := by
    intro Q hQ
    rw [Polynomial.eval_eq_sum_range]
    exact G.sum_mem fun i _ => G.mul_mem (hQ i) (G.pow_mem hz i)
  refine G.div_mem (G.neg_mem (heval_mem _ ?_)) (heval_mem _ ?_)
  · intro i
    rw [coeff_mapPolyAdd]
    change D ((P.map F.subtype).coeff i) ∈ G
    rw [coeff_map]
    exact hFG (hF (P.coeff i).1 (P.coeff i).2)
  · intro i
    rw [coeff_derivative, coeff_map]
    exact G.mul_mem (hFG (P.coeff (i + 1)).2) (G.add_mem (natCast_mem G i) G.one_mem)

/-- Polynomial-level helper derivation `δPoly` used in **B02c** (`extend_derivation_simple_algebraic`). -/
private noncomputable def extendPolyDeriv {E L : Type*} [Field E] [Field L] [Algebra E L]
    (d₀ : FieldDerivation E) (z w : L) (Q : E[X]) : L :=
  aeval z (mapPolyAdd d₀.toAddMonoidHom Q) + aeval z Q.derivative * w

private theorem extendPolyDeriv_add {E L : Type*} [Field E] [Field L] [Algebra E L]
    (d₀ : FieldDerivation E) (z w : L) (P Q : E[X]) :
    extendPolyDeriv d₀ z w (P + Q) =
      extendPolyDeriv d₀ z w P + extendPolyDeriv d₀ z w Q := by
  simp only [extendPolyDeriv, mapPolyAdd_add, map_add]
  ring

private theorem extendPolyDeriv_C {E L : Type*} [Field E] [Field L] [Algebra E L]
    (d₀ : FieldDerivation E) (z w : L) (a : E) :
    extendPolyDeriv d₀ z w (C a) = algebraMap E L (d₀ a) := by
  simp [extendPolyDeriv, FieldDerivation.toAddMonoidHom]

private theorem extendPolyDeriv_mul {E L : Type*} [Field E] [Field L] [Algebra E L]
    (d₀ : FieldDerivation E) (z w : L) (P Q : E[X]) :
    extendPolyDeriv d₀ z w (P * Q) =
      extendPolyDeriv d₀ z w P * aeval z Q + aeval z P * extendPolyDeriv d₀ z w Q := by
  have hmap_mul :
      mapPolyAdd d₀.toAddMonoidHom (P * Q) =
        mapPolyAdd d₀.toAddMonoidHom P * Q + P * mapPolyAdd d₀.toAddMonoidHom Q := by
    apply Polynomial.ext; intro n
    simp only [coeff_mapPolyAdd, coeff_mul, coeff_add, FieldDerivation.toAddMonoidHom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, d₀.map_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ij _ => d₀.leibniz (P.coeff ij.1) (Q.coeff ij.2)
  simp only [extendPolyDeriv, hmap_mul, derivative_mul, map_add, map_mul]
  ring

/-- **B02c (existence of derivation extension to a simple algebraic extension in char 0):**
Given `E : Subfield L`, `d₀ : FieldDerivation E`, and `z : L` algebraic over `E` with
`subfieldAdjoin E z = ⊤`, there exists a `FieldDerivation L` extending `d₀`. -/
theorem extend_derivation_simple_algebraic {L : Type*} [Field L] [CharZero L]
    (E : Subfield L) (d₀ : FieldDerivation E) {z : L} (hz : IsAlgebraic E z)
    (hgen : subfieldAdjoin E z = ⊤) :
    ∃ δ : FieldDerivation L, ∀ a : E, δ a.1 = (d₀ a).1 := by
  have : CharZero E := RingHom.charZero E.subtype
  let P : E[X] := minpoly E z
  have hder_ne : aeval z P.derivative ≠ 0 := minpoly_derivative_aeval_ne_zero hz
  let w : L := -(aeval z (mapPolyAdd d₀.toAddMonoidHom P)) / aeval z P.derivative
  have hP_zero : extendPolyDeriv d₀ z w P = 0 := by
    simp only [extendPolyDeriv, w]
    field_simp [hder_ne]
    ring
  have hsurj : ∀ y : L, ∃ Q : E[X], aeval z Q = y := fun y =>
    exists_aeval_of_mem_subfieldAdjoin_algebraic E hz (by rw [hgen]; trivial)
  have hwd : ∀ Q₁ Q₂ : E[X], aeval z Q₁ = aeval z Q₂ →
      extendPolyDeriv d₀ z w Q₁ = extendPolyDeriv d₀ z w Q₂ := by
    intro Q₁ Q₂ heq
    have hdiff : aeval z (Q₁ - Q₂) = 0 := by simp [heq]
    have hdvd : P ∣ Q₁ - Q₂ := minpoly.dvd E z hdiff
    rcases hdvd with ⟨R, hR⟩
    have h0 : extendPolyDeriv d₀ z w (Q₁ - Q₂) = 0 := by
      rw [hR, extendPolyDeriv_mul, hP_zero, minpoly.aeval E z]
      ring
    have hQ₁ : Q₁ = (Q₁ - Q₂) + Q₂ := by ring
    rw [hQ₁, extendPolyDeriv_add, h0, zero_add]
  let rep : L → E[X] := fun y => (hsurj y).choose
  have hrep : ∀ y : L, aeval z (rep y) = y := fun y => (hsurj y).choose_spec
  refine ⟨{
    toFun := fun y => extendPolyDeriv d₀ z w (rep y)
    map_add' := fun x y => by
      rw [← extendPolyDeriv_add]
      exact hwd _ _ (by simp [hrep])
    leibniz' := fun x y => by
      have := hwd (rep (x * y)) (rep x * rep y) (by simp [hrep])
      rw [this, extendPolyDeriv_mul, hrep x, hrep y]
  }, fun a => ?_⟩
  change extendPolyDeriv d₀ z w (rep a.1) = (d₀ a).1
  rw [hwd (rep a.1) (C a) (by simp [hrep]; rfl), extendPolyDeriv_C]
  rfl

/-- Helper: every element of `subfieldAdjoin F g` is a ratio `aeval g p / aeval g q`
with `p, q : F[X]` and `aeval g q ≠ 0`. -/
theorem exists_ratio_of_mem_subfieldAdjoin {Ω : Type*} [Field Ω]
    (F : Subfield Ω) (g : Ω) {y : Ω} (hy : y ∈ subfieldAdjoin F g) :
    ∃ p q : F[X], aeval g q ≠ 0 ∧ y = aeval g p / aeval g q := by
  let S : Subfield Ω := {
    carrier := {y : Ω | ∃ p q : F[X], aeval g q ≠ 0 ∧ y = aeval g p / aeval g q}
    zero_mem' := ⟨0, 1, by simp, by simp⟩
    one_mem' := ⟨1, 1, by simp, by simp⟩
    add_mem' := by
      rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
      refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
      simp only [map_add, map_mul]
      field_simp [hq₁, hq₂]
    neg_mem' := by
      rintro _ ⟨p, q, hq, rfl⟩
      exact ⟨-p, q, hq, by simp [neg_div]⟩
    mul_mem' := by
      rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
      refine ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
      simp only [map_mul]
      field_simp [hq₁, hq₂]
    inv_mem' := by
      rintro _ ⟨p, q, hq, rfl⟩
      by_cases hp : aeval g p = 0
      · exact ⟨0, 1, by simp, by simp [hp]⟩
      · exact ⟨q, p, hp, by rw [inv_div]⟩
  }
  have hle : subfieldAdjoin F g ≤ S := subfieldAdjoin_le
    (fun a ha => ⟨C ⟨a, ha⟩, 1, by simp, by simp; rfl⟩)
    ⟨X, 1, by simp, by simp⟩
  exact hle hy

/-- Characterization of transcendence: `¬ IsAlgebraic F g` iff `aeval g : F[X] → Ω` is injective. -/
theorem aeval_eq_zero_iff_of_transcendental {Ω : Type*} [Field Ω]
    (F : Subfield Ω) {g : Ω} (hg : ¬ IsAlgebraic F g) (p : F[X]) :
    aeval g p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    by_contra hp0
    exact hg ⟨p, hp0, hp⟩
  · rintro rfl; simp

/-- **B05 (mutual algebraicity):** If `x` and `g` are both transcendental over `F : Subfield Ω`,
and `x` is algebraic over `F⟮g⟯`, then `g` is algebraic over `F⟮x⟯`. -/
theorem mutual_algebraicity {Ω : Type*} [Field Ω]
    (F : Subfield Ω) {x g : Ω}
    (hx : ¬ IsAlgebraic F x) (_hg : ¬ IsAlgebraic F g)
    (hx_alg : IsAlgebraic (subfieldAdjoin F g) x) :
    IsAlgebraic (subfieldAdjoin F x) g := by
  classical
  rcases hx_alg with ⟨P, hP_ne, hPx⟩
  have hcoeff : ∀ i : ℕ, ∃ p q : F[X], aeval g q ≠ 0 ∧
      (P.coeff i : Ω) = aeval g p / aeval g q :=
    fun i => exists_ratio_of_mem_subfieldAdjoin F g (P.coeff i).2
  choose num den hden_ne hnumden using hcoeff
  let Dpoly : F[X] := ∏ i ∈ P.support, den i
  have hD_ne : aeval g Dpoly ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i
  let Cpoly : ℕ → F[X] := fun i =>
    if i ∈ P.support then num i * ∏ j ∈ P.support.erase i, den j else 0
  have hC_eval : ∀ i ∈ P.support, aeval g (Cpoly i) = aeval g Dpoly * (P.coeff i : Ω) := by
    intro i hi
    simp only [Cpoly, if_pos hi, map_mul, map_prod, hnumden i]
    have hsplit : ∏ j ∈ P.support, aeval g (den j) =
        aeval g (den i) * ∏ j ∈ P.support.erase i, aeval g (den j) :=
      (Finset.mul_prod_erase P.support (fun j => aeval g (den j)) hi).symm
    have hdi : aeval g (den i) ≠ 0 := hden_ne i
    rw [map_prod, hsplit]
    field_simp [hdi]
  have hsupp_ne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP_ne
  rcases hsupp_ne with ⟨i₀, hi₀⟩
  have hCi₀_ne : Cpoly i₀ ≠ 0 := by
    intro h0
    have hev := hC_eval i₀ hi₀
    rw [h0, map_zero] at hev
    have hPi₀ : (P.coeff i₀ : Ω) ≠ 0 := fun hc =>
      (Polynomial.mem_support_iff.mp hi₀) (Subtype.ext hc)
    exact mul_ne_zero hD_ne hPi₀ hev.symm
  have hCi₀_supp : (Cpoly i₀).support.Nonempty := Polynomial.support_nonempty.mpr hCi₀_ne
  rcases hCi₀_supp with ⟨j₀, hj₀⟩
  let N : ℕ := P.support.sup (fun i => (Cpoly i).natDegree + 1)
  let QcoeffF : ℕ → F[X] := fun j =>
    ∑ i ∈ P.support, monomial i ((Cpoly i).coeff j)
  let QcoeffFx : ℕ → subfieldAdjoin F x := fun j =>
    ⟨aeval x (QcoeffF j), by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      exact (subfieldAdjoin F x).sum_mem fun i _ =>
        (subfieldAdjoin F x).mul_mem (le_subfieldAdjoin F x ((QcoeffF j).coeff i).2)
          ((subfieldAdjoin F x).pow_mem (mem_subfieldAdjoin_self F x) i)⟩
  let Q : (subfieldAdjoin F x)[X] := ∑ j ∈ Finset.range N, monomial j (QcoeffFx j)
  have hQ_ne : Q ≠ 0 := by
    have hj₀_lt : j₀ < N := by
      have h1 : j₀ < (Cpoly i₀).natDegree + 1 :=
        Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j₀ hj₀)
      exact lt_of_lt_of_le h1 (Finset.le_sup (f := fun i => (Cpoly i).natDegree + 1) hi₀)
    intro hQ0
    have hcj : Q.coeff j₀ = 0 := by rw [hQ0, coeff_zero]
    have hcj' : (Q.coeff j₀ : Ω) = aeval x (QcoeffF j₀) := by
      simp only [Q, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
        Finset.mem_range, if_pos hj₀_lt]
      rfl
    rw [hcj, ZeroMemClass.coe_zero] at hcj'
    have hQF0 : QcoeffF j₀ = 0 :=
      (aeval_eq_zero_iff_of_transcendental F hx _).mp hcj'.symm
    have hci₀ : (QcoeffF j₀).coeff i₀ = 0 := by rw [hQF0, coeff_zero]
    simp only [QcoeffF, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', if_pos hi₀] at hci₀
    exact (Polynomial.mem_support_iff.mp hj₀) hci₀
  refine ⟨Q, hQ_ne, ?_⟩
  have hev : aeval g Q = aeval g Dpoly * aeval x P := by
    simp only [Q, map_sum, aeval_monomial]
    change ∑ j ∈ Finset.range N, aeval x (QcoeffF j) * g ^ j = aeval g Dpoly * aeval x P
    have hswap : ∑ j ∈ Finset.range N, aeval x (QcoeffF j) * g ^ j =
        ∑ i ∈ P.support, (∑ j ∈ Finset.range N, ((Cpoly i).coeff j : Ω) * g ^ j) * x ^ i := by
      calc ∑ j ∈ Finset.range N, aeval x (QcoeffF j) * g ^ j
          = ∑ j ∈ Finset.range N, ∑ i ∈ P.support, (((Cpoly i).coeff j : Ω) * x ^ i) * g ^ j := by
            apply Finset.sum_congr rfl; intro j _
            simp only [QcoeffF, map_sum, aeval_monomial, Finset.sum_mul]
            rfl
        _ = ∑ i ∈ P.support, ∑ j ∈ Finset.range N, (((Cpoly i).coeff j : Ω) * g ^ j) * x ^ i := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ i ∈ P.support, (∑ j ∈ Finset.range N, ((Cpoly i).coeff j : Ω) * g ^ j) * x ^ i := by
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.sum_mul]
    rw [hswap]
    have hPsum : aeval x P = ∑ i ∈ P.support, (P.coeff i : Ω) * x ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      rfl
    rw [hPsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : (Cpoly i).natDegree + 1 ≤ N :=
      Finset.le_sup (f := fun k => (Cpoly k).natDegree + 1) hi
    have hinner : ∑ j ∈ Finset.range N, ((Cpoly i).coeff j : Ω) * g ^ j = aeval g (Cpoly i) := by
      rw [Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' (f := algebraMap F Ω) (x := g) (p := Cpoly i)
          (lt_of_lt_of_le (Nat.lt_succ_self _) hle)]
      rfl
    rw [hinner, hC_eval i hi, mul_assoc]
  rw [hev, hPx, mul_zero]

/-- Two-element adjoin `F(x, g)` equals `(F(g))(x)` and `(F(x))(g)`. -/
theorem subfieldAdjoin_comm {Ω : Type*} [Field Ω] (F : Subfield Ω) (x g : Ω) :
    subfieldAdjoin (subfieldAdjoin F g) x = subfieldAdjoin (subfieldAdjoin F x) g := by
  apply le_antisymm
  · exact subfieldAdjoin_le
      (subfieldAdjoin_le (le_trans (le_subfieldAdjoin F x) (le_subfieldAdjoin _ g))
        (mem_subfieldAdjoin_self _ g))
      (le_subfieldAdjoin _ g (mem_subfieldAdjoin_self F x))
  · exact subfieldAdjoin_le
      (subfieldAdjoin_le (le_trans (le_subfieldAdjoin F g) (le_subfieldAdjoin _ x))
        (mem_subfieldAdjoin_self _ x))
      (le_subfieldAdjoin _ x (mem_subfieldAdjoin_self F g))

/-- Pull back a `Subfield Ω` `E ≤ L` to a `Subfield L`. -/
def subOfLe {Ω : Type*} [Field Ω] {E L : Subfield Ω} (_h : E ≤ L) : Subfield L :=
  E.comap L.subtype

theorem mem_subOfLe {Ω : Type*} [Field Ω] {E L : Subfield Ω} (h : E ≤ L) (y : L) :
    y ∈ subOfLe h ↔ y.1 ∈ E := Iff.rfl

theorem isAlgebraic_subOfLe {Ω : Type*} [Field Ω] {E L : Subfield Ω} (h : E ≤ L)
    (y : L) (hy : IsAlgebraic E y.1) : IsAlgebraic (subOfLe h) y := by
  rcases hy with ⟨P, hP0, hPy⟩
  let e : E →+* subOfLe h := {
    toFun := fun a => ⟨⟨a.1, h a.2⟩, a.2⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }
  have he_inj : Function.Injective e := fun _ _ hab =>
    Subtype.ext (congrArg (fun t => t.1.1) hab)
  refine ⟨P.map e, ?_, ?_⟩
  · intro hmap
    apply hP0
    refine Polynomial.ext fun i => he_inj ?_
    have := congrArg (fun Q => Q.coeff i) hmap
    simpa [coeff_map] using this
  · apply Subtype.ext
    have : ∀ Q : E[X], ((aeval y (Q.map e) : L) : Ω) = aeval y.1 Q := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ ih₁ ih₂ =>
        rw [Polynomial.map_add, _root_.map_add, _root_.map_add]
        exact congrArg₂ (· + ·) ih₁ ih₂
      | monomial n a =>
        rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial]
        rfl
    rw [this P, hPy]; rfl

theorem subfieldAdjoin_subOfLe_top {Ω : Type*} [Field Ω] (E : Subfield Ω) (z : Ω) :
    subfieldAdjoin (subOfLe (le_subfieldAdjoin E z)) ⟨z, mem_subfieldAdjoin_self E z⟩ = ⊤ := by
  rw [eq_top_iff]
  intro y _
  let S : Subfield Ω := (subfieldAdjoin (subOfLe (le_subfieldAdjoin E z))
    ⟨z, mem_subfieldAdjoin_self E z⟩).map (subfieldAdjoin E z).subtype
  have hle : subfieldAdjoin E z ≤ S := subfieldAdjoin_le
    (fun a ha => ⟨⟨a, le_subfieldAdjoin E z ha⟩,
      le_subfieldAdjoin _ _ ha, rfl⟩)
    ⟨⟨z, mem_subfieldAdjoin_self E z⟩, mem_subfieldAdjoin_self _ _, rfl⟩
  rcases hle y.2 with ⟨w, hw, hwy⟩
  have : w = y := Subtype.ext hwy
  rwa [← this]

/-- Transitivity of `IsAlgebraic` for subfields `F ≤ G` in `Ω`. -/
theorem isAlgebraic_trans_subfield {Ω : Type*} [Field Ω] {F G : Subfield Ω} (hFG : F ≤ G)
    (hGal : ∀ a ∈ G, IsAlgebraic F a) {x : Ω} (hx : IsAlgebraic G x) :
    IsAlgebraic F x := by
  let _ : Algebra F G := RingHom.toAlgebra (Subfield.inclusion hFG)
  have _ : IsScalarTower F G Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Algebra.IsAlgebraic F G := ⟨fun a => by
    rcases hGal a.1 a.2 with ⟨P, hP0, hPa⟩
    refine ⟨P, hP0, Subtype.ext ?_⟩
    have : ∀ Q : F[X], ((aeval a Q : G) : Ω) = aeval a.1 Q := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ ih₁ ih₂ =>
        rw [_root_.map_add, _root_.map_add]
        exact congrArg₂ (· + ·) ih₁ ih₂
      | monomial n c =>
        rw [aeval_monomial, aeval_monomial]
        rfl
    rw [this P, hPa]; rfl⟩
  exact hx.restrictScalars F

end TwoBodyProof
