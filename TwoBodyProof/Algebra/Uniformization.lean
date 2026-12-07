import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Basic
import TwoBodyProof.Algebra.AlgebraicExtension

/-!
# Local Algebraic Uniformization / Formal Laurent Embedding (B11)

**Unconditional** proof of `uniformization_at_zero` (no axioms, no `sorry`):

Given a characteristic-zero field `L`, a subfield `F : Subfield L`, an element `z : L`
transcendental over `F`, and a finite extension `L / F(z)`, there exist:
- an algebraically closed characteristic-zero field `k`,
- a field embedding `φ : F →+* k`,
- an injective field homomorphism `ι : L →+* LaurentSeries k`
such that `∀ a : F, ι a.1 = HahnSeries.C (φ a)` and `0 < (ι z).order`.

Construction (following §V.4 B11, streamlined via Dedekind integral closure):
1. Work in `Ω' = AlgebraicClosure L`; let `k ≤ Ω'` be the relative algebraic closure of `F` in `Ω'`.
   Prove `IsAlgClosed k` and `z` remains transcendental over `k`.
2. Let `K = k(z) ≤ Ω'` and `M = L · k ≤ Ω'`. Using `L / F(z)` finite, `M / K` is finite separable.
3. Let `S = integralClosure k[X] M`. By `integralClosure.isDedekindDomain`, `S` is a Dedekind domain
   with fraction field `M`.
4. By lying-over (`Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain`), pick a nonzero prime
   (hence maximal) ideal `P` of `S` lying over `(X) ⊂ k[X]`.
5. Localize `R = Localization.AtPrime P`: by `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`,
   `R` is a DVR with uniformizer `ϖ` and fraction field `M`.
6. Since `S / P` is integral over `k[X]/(X) ≅ k` and `k` is algebraically closed, every `r : R` has
   a unique residue `c ∈ k` with `ϖ ∣ r - c`.
7. Recursive division by `ϖ` gives an injective `k`-algebra hom `R →+* k⟦X⟧` sending `z` into `(X)`.
8. Lifting to fraction fields yields `ι : L →+* M →+* k⸨X⸩` with `0 < (ι z).order`.
-/

namespace TwoBodyProof

open Polynomial HahnSeries LaurentSeries
open scoped PowerSeries LaurentSeries

section RelativeAlgClosure

theorem isIntegral_aeval_poly {E L : Type*} [Field E] [Field L] [Algebra E L]
    {z : L} (hz : IsIntegral E z) (p : E[X]) : IsIntegral E (aeval z p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add]; exact ihp.add ihq
  | monomial n c =>
    rw [aeval_monomial]
    exact isIntegral_algebraMap.mul (hz.pow n)

/-- Relative algebraic closure of a subfield `E ≤ Ω` inside an algebraically closed field `Ω`. -/
def relAlgClosure {Ω : Type*} [Field Ω] (E : Subfield Ω) : Subfield Ω where
  carrier := {α : Ω | IsAlgebraic E α}
  zero_mem' := isAlgebraic_zero
  one_mem' := isAlgebraic_one
  add_mem' {x y} hx hy := (hx.isIntegral.add hy.isIntegral).isAlgebraic
  neg_mem' {x} hx := hx.isIntegral.neg.isAlgebraic
  mul_mem' {x y} hx hy := (hx.isIntegral.mul hy.isIntegral).isAlgebraic
  inv_mem' {x} hx := by
    change IsAlgebraic E x⁻¹
    by_cases hx0 : x = 0
    · simpa [hx0] using isAlgebraic_zero
    · have hinv : x⁻¹ ∈ subfieldAdjoin E x :=
        (subfieldAdjoin E x).inv_mem (mem_subfieldAdjoin_self E x)
      rcases exists_aeval_of_mem_subfieldAdjoin_algebraic E hx hinv with ⟨p, hp⟩
      rw [← hp]
      exact (isIntegral_aeval_poly hx.isIntegral p).isAlgebraic

theorem le_relAlgClosure {Ω : Type*} [Field Ω] (E : Subfield Ω) :
    E ≤ relAlgClosure E := fun x hx => by
  change IsAlgebraic E x
  exact isAlgebraic_algebraMap (⟨x, hx⟩ : E)

theorem isAlgClosed_relAlgClosure {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (E : Subfield Ω) :
    IsAlgClosed (relAlgClosure E) := by
  apply IsAlgClosed.of_exists_root
  intro p hmon hirr
  let pΩ : Ω[X] := p.map (relAlgClosure E).subtype
  have hdeg : pΩ.degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (relAlgClosure E).subtype_injective]
    exact hirr.degree_pos.ne'
  rcases IsAlgClosed.exists_root pΩ hdeg with ⟨r, hr⟩
  have hr_alg_k : IsAlgebraic (relAlgClosure E) r := ⟨p, hirr.ne_zero, by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hr⟩
  have hr_alg_E : IsAlgebraic E r :=
    isAlgebraic_trans_subfield (le_relAlgClosure E) (fun _ ha => ha) hr_alg_k
  refine ⟨⟨r, hr_alg_E⟩, ?_⟩
  apply Subtype.ext
  have hev : ∀ q : (relAlgClosure E)[X],
      ((q.eval ⟨r, hr_alg_E⟩ : relAlgClosure E) : Ω) = (q.map (relAlgClosure E).subtype).eval r := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [Polynomial.map_add, eval_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | monomial n c =>
      simp only [Polynomial.map_monomial, eval_monomial]
      rfl
  exact (hev p).trans hr

end RelativeAlgClosure

section DVRPowerSeriesEmbedding

variable {k R : Type*} [Field k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Given a DVR `R` with uniformizer `ϖ`, a ring embedding `cR : k →+* R`, and a proof that
every `r : R` is congruent mod `ϖ` to some `cR c`, construct an injective ring homomorphism
`R →+* k⟦X⟧` sending `cR c ↦ PowerSeries.C c` and every multiple of `ϖ` to a series with
zero constant term. -/
private theorem exists_powerSeries_embedding_of_dvr
    (cR : k →+* R) {ϖ : R} (hϖ : Irreducible ϖ)
    (hres_ex : ∀ r : R, ∃ c : k, ϖ ∣ r - cR c) :
    ∃ ψ : R →+* k⟦X⟧,
      Function.Injective ψ ∧
      (∀ c : k, ψ (cR c) = PowerSeries.C c) ∧
      (∀ r : R, ϖ ∣ r → PowerSeries.coeff 0 (ψ r) = 0) := by
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hϖ_nu : ¬ IsUnit ϖ := hϖ.not_isUnit
  have hres_uniq : ∀ (r : R) (c₁ c₂ : k), ϖ ∣ r - cR c₁ → ϖ ∣ r - cR c₂ → c₁ = c₂ := by
    intro r c₁ c₂ h1 h2
    by_contra hne
    have hd : ϖ ∣ cR (c₂ - c₁) := by
      have : cR (c₂ - c₁) = (r - cR c₁) - (r - cR c₂) := by rw [map_sub]; ring
      rw [this]
      exact dvd_sub h1 h2
    have hu : IsUnit (cR (c₂ - c₁)) := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map cR
    exact hϖ_nu (isUnit_of_dvd_unit hd hu)
  have huniq_sum : ∀ (n : ℕ) (a : ℕ → k),
      ϖ ^ n ∣ ∑ j ∈ Finset.range n, cR (a j) * ϖ ^ j → ∀ j < n, a j = 0 := by
    intro n
    induction n with
    | zero => intro _ _ j hj; omega
    | succ n ih =>
      intro a hdvd
      have hsplit : ∑ j ∈ Finset.range (n + 1), cR (a j) * ϖ ^ j =
          cR (a 0) + ϖ * ∑ j ∈ Finset.range n, cR (a (j + 1)) * ϖ ^ j := by
        rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]; ring
      have hdvd1 : ϖ ∣ ∑ j ∈ Finset.range (n + 1), cR (a j) * ϖ ^ j :=
        dvd_trans (dvd_pow_self ϖ (Nat.succ_ne_zero n)) hdvd
      have ha0_dvd : ϖ ∣ cR (a 0) := by
        rw [hsplit] at hdvd1
        exact (dvd_add_left (dvd_mul_right ϖ _)).mp hdvd1
      have ha0 : a 0 = 0 := by
        have := hres_uniq 0 (a 0) 0 (by simpa using ha0_dvd.neg_right) (by simp)
        exact this
      rw [hsplit, ha0, map_zero, zero_add] at hdvd
      have hdvd_n : ϖ ^ n ∣ ∑ j ∈ Finset.range n, cR (a (j + 1)) * ϖ ^ j := by
        rw [pow_succ'] at hdvd
        rcases hdvd with ⟨q, hq⟩
        exact ⟨q, mul_left_cancel₀ hϖ0 (by linear_combination hq)⟩
      intro j hj
      cases j with
      | zero => exact ha0
      | succ j => exact ih (fun i => a (i + 1)) hdvd_n j (Nat.lt_of_succ_lt_succ hj)
  have huniq_congr : ∀ (n : ℕ) (r : R) (a b : ℕ → k),
      (ϖ ^ n ∣ r - ∑ j ∈ Finset.range n, cR (a j) * ϖ ^ j) →
      (ϖ ^ n ∣ r - ∑ j ∈ Finset.range n, cR (b j) * ϖ ^ j) →
      ∀ j < n, a j = b j := by
    intro n r a b ha hb j hj
    have hd : ϖ ^ n ∣ ∑ i ∈ Finset.range n, cR (a i - b i) * ϖ ^ i := by
      have : ∑ i ∈ Finset.range n, cR (a i - b i) * ϖ ^ i =
          (r - ∑ i ∈ Finset.range n, cR (b i) * ϖ ^ i) -
          (r - ∑ i ∈ Finset.range n, cR (a i) * ϖ ^ i) := by
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; ring
      rw [this]
      exact dvd_sub hb ha
    exact sub_eq_zero.mp (huniq_sum n (fun i => a i - b i) hd j hj)
  let res : R → k := fun r => (hres_ex r).choose
  have hres_spec : ∀ r : R, ϖ ∣ r - cR (res r) := fun r => (hres_ex r).choose_spec
  let quot : R → R := fun r => (hres_spec r).choose
  have hquot_spec : ∀ r : R, r = cR (res r) + ϖ * quot r := fun r => by
    have := (hres_spec r).choose_spec
    linear_combination this
  let rem : ℕ → R → R := fun n r => quot^[n] r
  let cf : R → ℕ → k := fun r n => res (rem n r)
  have hexpand : ∀ (n : ℕ) (r : R),
      r = (∑ j ∈ Finset.range n, cR (cf r j) * ϖ ^ j) + ϖ ^ n * rem n r := by
    intro n
    induction n with
    | zero => intro r; simp [rem]
    | succ n ih =>
      intro r
      have h1 := ih r
      have h2 := hquot_spec (rem n r)
      have hrem : rem (n + 1) r = quot (rem n r) := Function.iterate_succ_apply' quot n r
      rw [Finset.sum_range_succ, hrem]
      calc r = (∑ j ∈ Finset.range n, cR (cf r j) * ϖ ^ j) + ϖ ^ n * rem n r := h1
        _ = (∑ j ∈ Finset.range n, cR (cf r j) * ϖ ^ j) +
              ϖ ^ n * (cR (res (rem n r)) + ϖ * quot (rem n r)) := by rw [← h2]
        _ = (∑ j ∈ Finset.range n, cR (cf r j) * ϖ ^ j) + cR (cf r n) * ϖ ^ n +
              ϖ ^ (n + 1) * quot (rem n r) := by rw [pow_succ]; ring
  have hdvd_cf : ∀ (n : ℕ) (r : R),
      ϖ ^ n ∣ r - ∑ j ∈ Finset.range n, cR (cf r j) * ϖ ^ j := by
    intro n r
    refine ⟨rem n r, ?_⟩
    linear_combination hexpand n r
  have hcf_cR : ∀ (c : k) (n : ℕ), cf (cR c) n = if n = 0 then c else 0 := by
    intro c n
    have hd : ϖ ^ (n + 1) ∣
        cR c - ∑ j ∈ Finset.range (n + 1), cR (if j = 0 then c else 0) * ϖ ^ j := by
      have hs : ∑ j ∈ Finset.range (n + 1), cR (if j = 0 then c else 0) * ϖ ^ j = cR c := by
        rw [Finset.sum_range_succ']
        simp
      rw [hs, sub_self]
      exact dvd_zero _
    exact huniq_congr (n + 1) (cR c) (cf (cR c)) (fun j => if j = 0 then c else 0)
      (hdvd_cf (n + 1) (cR c)) hd n (Nat.lt_succ_self n)
  let ψ : R →+* k⟦X⟧ := {
    toFun := fun r => PowerSeries.mk (cf r)
    map_one' := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
      simpa [map_one] using hcf_cR 1 n
    map_zero' := by
      ext n
      rw [PowerSeries.coeff_mk, map_zero]
      have := hcf_cR 0 n
      simpa using this
    map_add' := fun r₁ r₂ => by
      ext n
      rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hd : ϖ ^ (n + 1) ∣
          (r₁ + r₂) - ∑ j ∈ Finset.range (n + 1), cR (cf r₁ j + cf r₂ j) * ϖ ^ j := by
        have : (r₁ + r₂) - ∑ j ∈ Finset.range (n + 1), cR (cf r₁ j + cf r₂ j) * ϖ ^ j =
            (r₁ - ∑ j ∈ Finset.range (n + 1), cR (cf r₁ j) * ϖ ^ j) +
            (r₂ - ∑ j ∈ Finset.range (n + 1), cR (cf r₂ j) * ϖ ^ j) := by
          simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
        rw [this]
        exact dvd_add (hdvd_cf (n + 1) r₁) (hdvd_cf (n + 1) r₂)
      exact huniq_congr (n + 1) (r₁ + r₂) (cf (r₁ + r₂)) (fun j => cf r₁ j + cf r₂ j)
        (hdvd_cf (n + 1) (r₁ + r₂)) hd n (Nat.lt_succ_self n)
    map_mul' := fun r₁ r₂ => by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      let p : ℕ → k := fun j =>
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, cf r₁ x.1 * cf r₂ x.2
      have hprod_dvd : ϖ ^ (n + 1) ∣
          r₁ * r₂ - ∑ j ∈ Finset.range (n + 1), cR (p j) * ϖ ^ j := by
        let S₁ := ∑ i ∈ Finset.range (n + 1), cR (cf r₁ i) * ϖ ^ i
        let S₂ := ∑ j ∈ Finset.range (n + 1), cR (cf r₂ j) * ϖ ^ j
        have hpart1 : ϖ ^ (n + 1) ∣ r₁ * r₂ - S₁ * S₂ := by
          have : r₁ * r₂ - S₁ * S₂ = (r₁ - S₁) * r₂ + S₁ * (r₂ - S₂) := by ring
          rw [this]
          exact dvd_add (dvd_mul_of_dvd_left (hdvd_cf (n + 1) r₁) r₂)
            (dvd_mul_of_dvd_right (hdvd_cf (n + 1) r₂) S₁)
        have hpart2 : ϖ ^ (n + 1) ∣ S₁ * S₂ - ∑ m ∈ Finset.range (n + 1), cR (p m) * ϖ ^ m := by
          have hS : S₁ * S₂ = ∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
              cR (cf r₁ ij.1 * cf r₂ ij.2) * ϖ ^ (ij.1 + ij.2) := by
            rw [Finset.sum_product]
            simp only [S₁, S₂, Finset.sum_mul_sum]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [map_mul, pow_add]; ring
          have hP : ∑ m ∈ Finset.range (n + 1), cR (p m) * ϖ ^ m =
              ∑ ij ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
                (fun ij => ij.1 + ij.2 < n + 1),
                cR (cf r₁ ij.1 * cf r₂ ij.2) * ϖ ^ (ij.1 + ij.2) := by
            have hsum_anti : ∀ m ∈ Finset.range (n + 1),
                cR (p m) * ϖ ^ m =
                  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
                    cR (cf r₁ ij.1 * cf r₂ ij.2) * ϖ ^ (ij.1 + ij.2) := by
              intro m _
              simp only [p, map_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro ij hij
              rw [(Finset.HasAntidiagonal.mem_antidiagonal (n := m)).mp hij]
            rw [Finset.sum_congr rfl hsum_anti]
            rw [← Finset.sum_biUnion]
            · apply Finset.sum_congr
              · ext ⟨i, j⟩
                simp only [Finset.mem_biUnion, Finset.mem_range,
                  Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product]
                constructor
                · rintro ⟨m, hm, rfl⟩; exact ⟨⟨by omega, by omega⟩, hm⟩
                · rintro ⟨_, hij⟩; exact ⟨i + j, hij, rfl⟩
              · intro _ _; rfl
            · intro m₁ _ m₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro ij h1 h2
              exact hne (((Finset.HasAntidiagonal.mem_antidiagonal (n := m₁)).mp h1).symm.trans
                ((Finset.HasAntidiagonal.mem_antidiagonal (n := m₂)).mp h2))
          rw [hS, hP]
          have hsplit := Finset.sum_filter_add_sum_filter_not
            (Finset.range (n + 1) ×ˢ Finset.range (n + 1))
            (fun ij : ℕ × ℕ => ij.1 + ij.2 < n + 1)
            (fun ij : ℕ × ℕ => cR (cf r₁ ij.1 * cf r₂ ij.2) * ϖ ^ (ij.1 + ij.2))
          rw [← hsplit, add_sub_cancel_left]
          apply Finset.dvd_sum
          intro ij hij
          have hge : n + 1 ≤ ij.1 + ij.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hij).2
          exact dvd_mul_of_dvd_right (pow_dvd_pow ϖ hge) _
        have : r₁ * r₂ - ∑ m ∈ Finset.range (n + 1), cR (p m) * ϖ ^ m =
            (r₁ * r₂ - S₁ * S₂) + (S₁ * S₂ - ∑ m ∈ Finset.range (n + 1), cR (p m) * ϖ ^ m) := by
          ring
        rw [this]
        exact dvd_add hpart1 hpart2
      exact huniq_congr (n + 1) (r₁ * r₂) (cf (r₁ * r₂)) p
        (hdvd_cf (n + 1) (r₁ * r₂)) hprod_dvd n (Nat.lt_succ_self n)
  }
  refine ⟨ψ, ?_, ?_, ?_⟩
  · -- Injectivity of `ψ` via Krull intersection in a DVR (`eq_unit_mul_pow_irreducible`).
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    have hall : ∀ n : ℕ, ϖ ^ n ∣ r := by
      intro n
      have hd := hdvd_cf n r
      have hsum0 : ∑ j ∈ Finset.range n, cR (cf r j) * ϖ ^ j = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hcj : cf r j = 0 := by
          have := congrArg (PowerSeries.coeff j) hr
          simpa [ψ] using this
        simp [hcj]
      simpa [hsum0] using hd
    rcases IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ with ⟨m, u, hu⟩
    have hd := hall (m + 1)
    rw [hu, pow_succ] at hd
    rcases hd with ⟨q, hq⟩
    have hϖm0 : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ0
    have huq : (u : R) = ϖ * q := mul_left_cancel₀ hϖm0 (by linear_combination hq)
    exact hϖ_nu (isUnit_of_dvd_unit ⟨q, huq⟩ u.isUnit)
  · intro c
    ext n
    simp [ψ, PowerSeries.coeff_C, hcf_cR c n]
  · intro r hϖr
    change PowerSeries.coeff 0 (PowerSeries.mk (cf r)) = 0
    rw [PowerSeries.coeff_mk]
    exact hres_uniq r (res r) 0 (hres_spec r) (by simpa using hϖr)

end DVRPowerSeriesEmbedding

/-- **B11 (`uniformization_at_zero`, unconditional):**
Let `L` be a characteristic-zero field, `F : Subfield L`, `z : L` transcendental over `F`,
and `L` a simple algebraic extension of `F(z)` (`subfieldAdjoin (subfieldAdjoin F z) w = ⊤`
with `IsAlgebraic (subfieldAdjoin F z) w`). Then there exist a characteristic-zero
algebraically closed field `k`, a ring hom `φ : F →+* k`, and an injective ring hom
`ι : L →+* k⸨X⸩` such that `ι a = C (φ a)` for all `a ∈ F` and `0 < (ι z).order`. -/
private theorem ofPowerSeries_C_eq {k : Type*} [Field k] (c : k) :
    HahnSeries.ofPowerSeries ℤ k (PowerSeries.C c) = HahnSeries.C c := by
  refine HahnSeries.ext (funext fun n => ?_)
  cases n with
  | ofNat m =>
    change (HahnSeries.ofPowerSeries ℤ k (PowerSeries.C c)).coeff (m : ℤ) =
      (HahnSeries.C c).coeff (m : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C, HahnSeries.C_apply]
    by_cases hm : m = 0 <;> simp [hm]
  | negSucc m =>
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    · simp [HahnSeries.C_apply]
    · rintro ⟨n, hn⟩; simp at hn

set_option maxHeartbeats 800000 in
theorem uniformization_at_zero_simple.{u} {L : Type u} [Field L] [CharZero L]
    (F : Subfield L) (z : L) (hz : ¬ IsAlgebraic F z)
    (w : L) (hw : IsAlgebraic (subfieldAdjoin F z) w)
    (hgen : subfieldAdjoin (subfieldAdjoin F z) w = ⊤) :
    ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k)
      (φ : F →+* k) (ι : L →+* k⸨X⸩),
      (∀ a : F, ι a.1 = HahnSeries.C (φ a)) ∧
      0 < (ι z).order := by
  let Ω' := AlgebraicClosure L
  let jL : L →+* Ω' := algebraMap L Ω'
  have hjL_inj : Function.Injective jL := jL.injective
  let F' : Subfield Ω' := F.map jL
  let k : Subfield Ω' := relAlgClosure F'
  have : CharZero Ω' := charZero_of_injective_algebraMap hjL_inj
  have : CharZero k := RingHom.charZero k.subtype
  have : IsAlgClosed k := isAlgClosed_relAlgClosure F'
  let φ : F →+* k := {
    toFun := fun a => ⟨jL a.1, le_relAlgClosure F' ⟨a.1, a.2, rfl⟩⟩
    map_one' := Subtype.ext (map_one jL)
    map_mul' := fun a b => Subtype.ext (map_mul jL a.1 b.1)
    map_zero' := Subtype.ext (map_zero jL)
    map_add' := fun a b => Subtype.ext (map_add jL a.1 b.1)
  }
  let z' : Ω' := jL z
  let w' : Ω' := jL w
  -- Step 1: `z'` is transcendental over `k`.
  have hz'_trans : ¬ IsAlgebraic k z' := by
    intro hzk
    have hzF' : IsAlgebraic F' z' :=
      isAlgebraic_trans_subfield (le_relAlgClosure F') (fun _ ha => ha) hzk
    rcases hzF' with ⟨P, hP0, hPz'⟩
    let eF : F' →+* F := {
      toFun := fun a => ⟨a.2.choose, a.2.choose_spec.1⟩
      map_one' := Subtype.ext (hjL_inj (by
        have := (F'.one_mem : (1 : Ω') ∈ F').choose_spec.2
        simpa [map_one] using this))
      map_mul' := fun a b => Subtype.ext (hjL_inj (by
        have ha := a.2.choose_spec.2
        have hb := b.2.choose_spec.2
        have hab := (F'.mul_mem a.2 b.2).choose_spec.2
        change jL (F'.mul_mem a.2 b.2).choose = jL (a.2.choose * b.2.choose)
        rw [hab, map_mul, ha, hb]))
      map_zero' := Subtype.ext (hjL_inj (by
        have := (F'.zero_mem : (0 : Ω') ∈ F').choose_spec.2
        change jL F'.zero_mem.choose = jL 0
        rw [this, map_zero]))
      map_add' := fun a b => Subtype.ext (hjL_inj (by
        have ha := a.2.choose_spec.2
        have hb := b.2.choose_spec.2
        have hab := (F'.add_mem a.2 b.2).choose_spec.2
        change jL (F'.add_mem a.2 b.2).choose = jL (a.2.choose + b.2.choose)
        rw [hab, map_add, ha, hb]))
    }
    have hjL_eF : ∀ a : F', jL (eF a).1 = a.1 := fun a => a.2.choose_spec.2
    refine hz ⟨P.map eF, ?_, ?_⟩
    · intro hmap
      apply hP0
      refine Polynomial.ext fun i => Subtype.ext ?_
      have hi := congrArg (fun Q => Q.coeff i) hmap
      simp only [coeff_map, Polynomial.coeff_zero] at hi
      have hi' : (eF (P.coeff i)).1 = 0 := congrArg Subtype.val hi
      rw [← hjL_eF (P.coeff i), hi', map_zero]
      rfl
    · apply hjL_inj
      rw [map_zero, ← hPz']
      have hev : ∀ Q : F'[X], jL (aeval z (Q.map eF)) = aeval z' Q := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add P₁ P₂ ih₁ ih₂ =>
          rw [Polynomial.map_add, _root_.map_add, _root_.map_add, _root_.map_add, ih₁, ih₂]
        | monomial n a =>
          rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, map_mul, map_pow]
          exact congrArg (· * z' ^ n) (hjL_eF a)
      exact hev P
  -- Step 2: `K = k(z')` and `M = K(w')` inside `Ω'`.
  let K : Subfield Ω' := subfieldAdjoin k z'
  let M : Subfield Ω' := subfieldAdjoin K w'
  have : CharZero K := RingHom.charZero K.subtype
  have : CharZero M := RingHom.charZero M.subtype
  have hFz_le_K : (subfieldAdjoin F z).map jL ≤ K := by
    rintro _ ⟨y, hy, rfl⟩
    let T : Subfield L := K.comap jL
    have hle : subfieldAdjoin F z ≤ T := subfieldAdjoin_le
      (fun a ha => le_subfieldAdjoin k z' (le_relAlgClosure F' ⟨a, ha, rfl⟩))
      (mem_subfieldAdjoin_self k z')
    exact hle hy
  have hL_le_M : ∀ y : L, jL y ∈ M := by
    intro y
    let T : Subfield L := M.comap jL
    have hle : subfieldAdjoin (subfieldAdjoin F z) w ≤ T := subfieldAdjoin_le
      (fun a ha => le_subfieldAdjoin K w' (hFz_le_K ⟨a, ha, rfl⟩))
      (mem_subfieldAdjoin_self K w')
    rw [hgen] at hle
    exact hle trivial
  let jLM : L →+* M := {
    toFun := fun y => ⟨jL y, hL_le_M y⟩
    map_one' := Subtype.ext (map_one jL)
    map_mul' := fun x y => Subtype.ext (map_mul jL x y)
    map_zero' := Subtype.ext (map_zero jL)
    map_add' := fun x y => Subtype.ext (map_add jL x y)
  }
  -- `w'` is algebraic over `K`.
  have hw'_alg_K : IsAlgebraic K w' := by
    rcases hw with ⟨P, hP0, hPw⟩
    let iK : subfieldAdjoin F z →+* K := {
      toFun := fun a => ⟨jL a.1, hFz_le_K ⟨a.1, a.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one jL)
      map_mul' := fun x y => Subtype.ext (map_mul jL x.1 y.1)
      map_zero' := Subtype.ext (map_zero jL)
      map_add' := fun x y => Subtype.ext (map_add jL x.1 y.1)
    }
    have hiK_inj : Function.Injective iK := fun a b hab =>
      Subtype.ext (hjL_inj (congrArg Subtype.val hab))
    refine ⟨P.map iK, ?_, ?_⟩
    · intro hmap
      apply hP0
      refine Polynomial.ext fun i => hiK_inj ?_
      simpa [coeff_map] using congrArg (fun Q => Q.coeff i) hmap
    · have : ∀ Q : (subfieldAdjoin F z)[X], aeval w' (Q.map iK) = jL (aeval w Q) := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add Q₁ Q₂ ih₁ ih₂ =>
          rw [Polynomial.map_add, _root_.map_add, _root_.map_add, _root_.map_add, ih₁, ih₂]
        | monomial n a =>
          rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, map_mul, map_pow]
          rfl
      rw [this P, hPw, map_zero]
  -- Algebra instances `k[X] → K → M`.
  let zK : K := ⟨z', mem_subfieldAdjoin_self k z'⟩
  let incl_kK : k →+* K := Subfield.inclusion (le_subfieldAdjoin k z')
  let incl_KM : K →+* M := Subfield.inclusion (le_subfieldAdjoin K w')
  let polyToK : k[X] →+* K := Polynomial.eval₂RingHom incl_kK zK
  let polyToM : k[X] →+* M := incl_KM.comp polyToK
  have hpolyToK_val : ∀ p : k[X], (polyToK p : Ω') = aeval z' p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [_root_.map_add, _root_.map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | monomial n c =>
      simp only [polyToK, Polynomial.coe_eval₂RingHom, eval₂_monomial, aeval_monomial]
      rfl
  have hpolyToK_inj : Function.Injective polyToK := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have : aeval z' p = 0 := by rw [← hpolyToK_val p, hp]; rfl
    exact (aeval_eq_zero_iff_of_transcendental k hz'_trans p).mp this
  let _ : Algebra k[X] K := RingHom.toAlgebra polyToK
  let _ : Algebra K M := RingHom.toAlgebra incl_KM
  let _ : Algebra k[X] M := RingHom.toAlgebra polyToM
  have _ : IsScalarTower k[X] K M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  -- `IsFractionRing k[X] K`.
  have _ : IsFractionRing k[X] K := {
    map_units := fun ⟨p, hp⟩ => by
      have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
      exact isUnit_iff_ne_zero.mpr (fun h => hp0 (hpolyToK_inj ((show polyToK p = 0 from h).trans (map_zero polyToK).symm)))
    surj := fun y => by
      rcases exists_ratio_of_mem_subfieldAdjoin k z' y.2 with ⟨p, q, hq_ne, hy⟩
      have hq0 : q ≠ 0 := by
        intro h; rw [h, map_zero] at hq_ne; exact hq_ne rfl
      refine ⟨⟨p, ⟨q, mem_nonZeroDivisors_of_ne_zero hq0⟩⟩, Subtype.ext ?_⟩
      change y.1 * (polyToK q : Ω') = (polyToK p : Ω')
      rw [hpolyToK_val, hpolyToK_val, hy, div_mul_cancel₀ _ hq_ne]
    exists_of_eq := fun {p q} h => ⟨1, by simp [hpolyToK_inj h]⟩
  }
  -- `FiniteDimensional K M` (since `M = K(w')` and `w'` is algebraic over `K`).
  let wM : M := ⟨w', mem_subfieldAdjoin_self K w'⟩
  have hwM_alg : IsAlgebraic K wM := by
    rcases hw'_alg_K with ⟨P, hP0, hPw'⟩
    refine ⟨P, hP0, Subtype.ext ?_⟩
    have : ∀ Q : K[X], ((aeval wM Q : M) : Ω') = aeval w' Q := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ ih₁ ih₂ =>
        rw [_root_.map_add, _root_.map_add]
        exact congrArg₂ (· + ·) ih₁ ih₂
      | monomial n a =>
        rw [aeval_monomial, aeval_monomial]
        rfl
    rw [this P, hPw']; rfl
  have hM_adjoin_top : IntermediateField.adjoin K ({wM} : Set M) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let T : Subfield Ω' := (IntermediateField.adjoin K ({wM} : Set M)).toSubfield.map M.subtype
    have hle : M ≤ T := subfieldAdjoin_le
      (fun a ha => ⟨incl_KM ⟨a, ha⟩,
        IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({wM} : Set M)) (⟨a, ha⟩ : K),
        rfl⟩)
      ⟨wM, IntermediateField.mem_adjoin_simple_self K wM, rfl⟩
    rcases hle y.2 with ⟨u, hu, huy⟩
    have : u = y := Subtype.ext huy
    rwa [← this]
  have _ : FiniteDimensional K M := by
    have _ : FiniteDimensional K (IntermediateField.adjoin K ({wM} : Set M)) :=
      IntermediateField.adjoin.finiteDimensional hwM_alg.isIntegral
    exact Module.Finite.equiv ((IntermediateField.equivOfEq hM_adjoin_top).trans
      IntermediateField.topEquiv).toLinearEquiv
  have _ : Algebra.IsSeparable K M := inferInstance
  -- Step 3: `S = integralClosure k[X] M` is a Dedekind domain with fraction field `M`.
  let S := integralClosure k[X] M
  have _ : IsDedekindDomain S := integralClosure.isDedekindDomain k[X] K M
  have _ : IsFractionRing S M :=
    IsIntegralClosure.isFractionRing_of_finite_extension k[X] K M S
  -- Step 4: Lying-over above `(X) ⊂ k[X]`.
  let pX : Ideal k[X] := Ideal.span {Polynomial.X}
  have hpX_prime : pX.IsPrime := by
    rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
    exact Polynomial.prime_X
  have hpolyToS_inj : Function.Injective (algebraMap k[X] S) := fun a b hab =>
    hpolyToK_inj (incl_KM.injective (by
      have h := congrArg (algebraMap S M) hab
      rw [← IsScalarTower.algebraMap_apply k[X] S M, ← IsScalarTower.algebraMap_apply k[X] S M] at h
      exact h))
  have _ : Algebra.IsIntegral k[X] S := IsIntegralClosure.isIntegral_algebra k[X] M
  obtain ⟨P, hP_prime, hP_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := S) pX
      (fun x hx => by
        have hx0 : x = 0 := hpolyToS_inj ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
        rw [hx0]; exact pX.zero_mem)
  have _ : P.IsPrime := hP_prime
  have hX_mem_P : algebraMap k[X] S Polynomial.X ∈ P := by
    have : Polynomial.X ∈ P.comap (algebraMap k[X] S) := by
      rw [hP_over]; exact Ideal.subset_span (Set.mem_singleton _)
    exact this
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hX_mem_P
    exact Polynomial.X_ne_zero (hpolyToS_inj (hX_mem_P.trans (map_zero _).symm))
  have _ : P.IsMaximal :=
    (@IsDedekindDomainDvr.ring_dimensionLEOne S _ _
      (IsDedekindDomain.isDedekindDomainDvr S)).maximalOfPrime hP_ne_bot hP_prime
  -- Step 5: `R = Localization.AtPrime P` is a DVR with fraction field `M`.
  let R := Localization.AtPrime P
  have _ : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP_ne_bot R
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let cS : k →+* S := (algebraMap k[X] S).comp Polynomial.C
  let cR : k →+* R := (algebraMap S R).comp cS
  -- Step 6: Residue existence: every `s : S` is congruent mod `P` to some `cS c`.
  have hS_res : ∀ s : S, ∃ c : k, s - cS c ∈ P := by
    intro s
    have hs_int : IsIntegral k[X] s := Algebra.IsIntegral.isIntegral s
    rcases hs_int with ⟨q, hq_mon, hqs⟩
    let ev0 : k[X] →+* k := Polynomial.evalRingHom 0
    let q0 : k[X] := q.map ev0
    have hq0_mon : q0.Monic := hq_mon.map ev0
    let mkP : S →+* S ⧸ P := Ideal.Quotient.mk P
    let kToQ : k →+* S ⧸ P := mkP.comp cS
    have hpoly_mod : ∀ f : k[X], mkP (algebraMap k[X] S f) = kToQ (ev0 f) := by
      intro f
      change Ideal.Quotient.mk P (algebraMap k[X] S f) =
        Ideal.Quotient.mk P (algebraMap k[X] S (Polynomial.C (f.eval 0)))
      rw [Ideal.Quotient.eq, ← map_sub]
      have hXdvd : Polynomial.X ∣ f - Polynomial.C (f.eval 0) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, coeff_C_zero,
          Polynomial.coeff_zero_eq_eval_zero, sub_self]
      have hmem_pX : f - Polynomial.C (f.eval 0) ∈ pX := Ideal.mem_span_singleton.mpr hXdvd
      rw [← hP_over] at hmem_pX
      exact hmem_pX
    have hroot_Q : Polynomial.eval₂ kToQ (mkP s) q0 = 0 := by
      have hev : ∀ q' : (k[X])[X],
          Polynomial.eval₂ kToQ (mkP s) (q'.map ev0) =
            mkP (Polynomial.eval₂ (algebraMap k[X] S) s q') := by
        intro q'
        induction q' using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
          rw [Polynomial.map_add, eval₂_add, eval₂_add, _root_.map_add, ih₁, ih₂]
        | monomial n f =>
          simp only [map_monomial, eval₂_monomial, map_mul, map_pow, hpoly_mod f]
      rw [hev q, hqs, map_zero]
    -- `q0` is monic over algebraically closed `k` and has a root in the field `S ⧸ P`,
    -- so `q0` splits over `k` into linear factors, one of which vanishes at `mkP s`.
    have hsplit : q0.Splits := IsAlgClosed.splits q0
    have hfac := Polynomial.Splits.eq_prod_roots_of_monic hsplit hq0_mon
    have hprod0 : (q0.roots.map (fun r : k => mkP s - kToQ r)).prod = 0 := by
      have hev_prod : ∀ m : Multiset k,
          Polynomial.eval₂ kToQ (mkP s) (m.map (fun r => Polynomial.X - Polynomial.C r)).prod =
            (m.map (fun r => mkP s - kToQ r)).prod := by
        intro m
        induction m using Multiset.induction_on with
        | empty => simp
        | cons r m ih =>
          rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
            eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, ih]
      rw [← hev_prod, ← hfac, hroot_Q]
    have hmem0 : (0 : S ⧸ P) ∈ q0.roots.map (fun r : k => mkP s - kToQ r) :=
      Multiset.prod_eq_zero_iff.mp hprod0
    rcases Multiset.mem_map.mp hmem0 with ⟨c, _, hc⟩
    refine ⟨c, ?_⟩
    exact Ideal.Quotient.eq.mp (sub_eq_zero.mp hc)
  have hR_res : ∀ r : R, ∃ c : k, ϖ ∣ r - cR c := by
    intro r
    rcases IsLocalization.mk'_surjective P.primeCompl r with ⟨⟨s, t⟩, rfl⟩
    rcases hS_res s with ⟨cs, hcs⟩
    rcases hS_res t.1 with ⟨ct, hct⟩
    have hct0 : ct ≠ 0 := by
      intro h0
      rw [h0, map_zero, sub_zero] at hct
      exact t.2 hct
    refine ⟨cs / ct, ?_⟩
    rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]
    have hnum_mem : s - cS (cs / ct) * t.1 ∈ P := by
      have : s - cS (cs / ct) * t.1 = (s - cS cs) - cS (cs / ct) * (t.1 - cS ct) := by
        have hmul : cS (cs / ct) * cS ct = cS cs := by
          rw [← map_mul, div_mul_cancel₀ _ hct0]
        linear_combination -hmul
      rw [this]
      exact P.sub_mem hcs (P.mul_mem_left _ hct)
    have hdiff : IsLocalization.mk' R s t - cR (cs / ct) =
        IsLocalization.mk' R (s - cS (cs / ct) * t.1) t := by
      symm
      apply (IsLocalization.mk'_eq_iff_eq_mul).mpr
      have hsp : algebraMap S R t.1 * IsLocalization.mk' R s t = algebraMap S R s :=
        IsLocalization.mk'_spec' R s t
      have hcr : algebraMap S R (cS (cs / ct)) = cR (cs / ct) := rfl
      rw [map_sub, map_mul, hcr]
      symm
      rw [@sub_mul R _ (IsLocalization.mk' R s t) (cR (cs / ct)) (algebraMap S R t.1),
        @mul_comm R _ (IsLocalization.mk' R s t) (algebraMap S R t.1), hsp]
    rw [hdiff]
    exact (IsLocalization.AtPrime.mk'_mem_maximal_iff R P _ _).mpr hnum_mem
  -- Step 7: Build injective `ψ : R →+* k⟦X⟧` and lift to `M →+* k⸨X⸩` via `S → R → k⸨X⸩`.
  obtain ⟨ψ, hψ_inj, hψ_cR, hψ_dvd⟩ := exists_powerSeries_embedding_of_dvr cR hϖ hR_res
  let ψL : R →+* k⸨X⸩ := (HahnSeries.ofPowerSeries ℤ k).comp ψ
  have hψL_inj : Function.Injective ψL := by
    intro x y hxy
    apply hψ_inj
    ext n
    have := congrArg (fun f : k⸨X⸩ => f.coeff (n : ℤ)) hxy
    simpa [ψL, HahnSeries.ofPowerSeries_apply_coeff] using this
  let sToL : S →+* k⸨X⸩ := ψL.comp (algebraMap S R)
  have hsToL_inj : Function.Injective sToL :=
    hψL_inj.comp (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors)
  let ιM : M →+* k⸨X⸩ := IsFractionRing.lift hsToL_inj
  let ι : L →+* k⸨X⸩ := ιM.comp jLM
  refine ⟨↥k, inferInstance, inferInstance, inferInstance, φ, ι, ?_, ?_⟩
  · -- `ι a.1 = C (φ a)` for `a : F`.
    intro a
    have hmem : jLM a.1 = algebraMap S M (cS (φ a)) := by
      change jLM a.1 = algebraMap S M (algebraMap k[X] S (Polynomial.C (φ a)))
      rw [← IsScalarTower.algebraMap_apply k[X] S M]
      apply Subtype.ext
      change jL a.1 = (polyToK (Polynomial.C (φ a)) : Ω')
      rw [hpolyToK_val]
      simp [φ]; rfl
    change ιM (jLM a.1) = _
    rw [hmem, IsFractionRing.lift_algebraMap hsToL_inj]
    change HahnSeries.ofPowerSeries ℤ k (ψ (cR (φ a))) = HahnSeries.C (φ a)
    rw [hψ_cR (φ a), ofPowerSeries_C_eq]
  · -- `0 < (ι z).order`.
    let zS : S := algebraMap k[X] S Polynomial.X
    have hzM : jLM z = algebraMap S M zS := by
      change jLM z = algebraMap S M (algebraMap k[X] S Polynomial.X)
      rw [← IsScalarTower.algebraMap_apply k[X] S M]
      apply Subtype.ext
      change jL z = (polyToK Polynomial.X : Ω')
      rw [hpolyToK_val]; simp [z']
    have hιz : ι z = HahnSeries.ofPowerSeries ℤ k (ψ (algebraMap S R zS)) := by
      change ιM (jLM z) = _
      rw [hzM, IsFractionRing.lift_algebraMap hsToL_inj]; rfl
    have hz_ne : z ≠ 0 := fun h0 => hz ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
    have hιz_ne : ι z ≠ 0 := (map_ne_zero ι).mpr hz_ne
    have hϖ_dvd_z : ϖ ∣ algebraMap S R zS := by
      rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R P zS).mpr hX_mem_P
    have hc0 : (ι z).coeff 0 = 0 := by
      rw [hιz]
      change (HahnSeries.ofPowerSeries ℤ k (ψ (algebraMap S R zS))).coeff ((0 : ℕ) : ℤ) = 0
      rw [HahnSeries.ofPowerSeries_apply_coeff]
      exact hψ_dvd _ hϖ_dvd_z
    have hc_neg : ∀ j : ℤ, j < 0 → (ι z).coeff j = 0 := by
      intro j hj
      rw [hιz, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      rintro ⟨n, hn⟩
      simp only [Nat.castOrderEmbedding_apply] at hn
      omega
    by_contra hle
    have hord_le : (ι z).order ≤ 0 := not_lt.mp hle
    have hnz : (ι z).coeff (ι z).order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hιz_ne
    rcases lt_or_eq_of_le hord_le with hlt | heq
    · exact hnz (hc_neg _ hlt)
    · rw [heq] at hnz; exact hnz hc0

/-- **B11 (`uniformization_at_zero`, general finite-extension form):**
Same statement for an arbitrary `FiniteDimensional (subfieldAdjoin F z) L` (using the
primitive element theorem in characteristic zero). -/
theorem uniformization_at_zero.{u} {L : Type u} [Field L] [CharZero L]
    (F : Subfield L) (z : L) (hz : ¬ IsAlgebraic F z)
    [FiniteDimensional (subfieldAdjoin F z) L] :
    ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k)
      (φ : F →+* k) (ι : L →+* k⸨X⸩),
      (∀ a : F, ι a.1 = HahnSeries.C (φ a)) ∧
      0 < (ι z).order := by
  have : CharZero (subfieldAdjoin F z) := RingHom.charZero (subfieldAdjoin F z).subtype
  obtain ⟨w, hw_gen⟩ := Field.exists_primitive_element (subfieldAdjoin F z) L
  have hw_alg : IsAlgebraic (subfieldAdjoin F z) w :=
    (Algebra.IsIntegral.isIntegral w).isAlgebraic
  have hgen : subfieldAdjoin (subfieldAdjoin F z) w = ⊤ := by
    rw [subfieldAdjoin_eq_adjoin_toSubfield, hw_gen]
    rfl
  exact uniformization_at_zero_simple F z hz w hw_alg hgen

end TwoBodyProof
