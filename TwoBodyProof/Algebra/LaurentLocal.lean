import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import TwoBodyProof.Algebra.Derivation
import TwoBodyProof.Algebra.RelativeDerivation

/-!
# Formal Laurent Series Derivative, Residue, and Target Signature (B12–B13)

Defines:
- `laurentDeriv k : FieldDerivation (LaurentSeries k)`: the formal derivative `∂_U`
  (coinciding with `LaurentSeries.derivative k = LaurentSeries.hasseDeriv k 1`),
  proved to satisfy the Leibniz rule using `LaurentSeries.single_order_mul_powerSeriesPart`.
- `laurentDeriv_constants`: in characteristic zero, `ker ∂_U` consists precisely of constant
  series `HahnSeries.C c` (`c : k`).
- `laurentRes f : k := f.coeff (-1)` and `laurentRes_deriv_zero`: `res (∂_U f) = 0`.
- `laurent_logDeriv_decomp`: for `f ≠ 0` with `n = f.order`,
  `∂_U f / f = single (-1) (n : k) + (r : k⸨X⸩)` for an explicit power series `r : k⟦X⟧`.
- `targetLocal a b X := Starget (C a) (C b) X * ∂_U X` (**B13**):
  - If `X.order > 0`: `res (targetLocal a b X) = (X.order : k) ≠ 0` and
    `(targetLocal a b X).coeff (-X.order - 1) ≠ 0` (with `-X.order - 1 ≤ -2`).
  - If `X.order < 0`: `(targetLocal a b X).coeff (X.order - 1) ≠ 0` (with `X.order - 1 ≤ -2`).
  - If `X.order = 0`: `targetLocal a b X` is a power series, so `res = 0`.
  - Consequently `targetLocal_no_simple_pole`: `targetLocal a b X` NEVER has a simple pole
    (`res ≠ 0` with all coefficients at `j ≤ -2` equal to `0`).
-/

namespace TwoBodyProof

open HahnSeries LaurentSeries
open scoped PowerSeries LaurentSeries

section LaurentCalculus

variable {k : Type*} [Field k]

/-- Coercion of a power series into `k⸨X⸩` via `HahnSeries.ofPowerSeries ℤ k`. -/
noncomputable abbrev psToL (p : k⟦X⟧) : k⸨X⸩ := HahnSeries.ofPowerSeries ℤ k p

theorem coeff_psToL_of_neg (p : k⟦X⟧) {j : ℤ} (hj : j < 0) :
    (psToL p).coeff j = 0 := by
  rw [psToL, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  intro ⟨n, hn⟩
  simp only [Nat.castOrderEmbedding_apply] at hn
  omega

@[simp]
theorem coeff_psToL_nat (p : k⟦X⟧) (n : ℕ) :
    (psToL p).coeff (n : ℤ) = PowerSeries.coeff n p :=
  HahnSeries.ofPowerSeries_apply_coeff p n

theorem coeff_laurent_derivative (f : k⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative k f).coeff n = ((n + 1 : ℤ) : k) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

theorem laurent_derivative_psToL (p : k⟦X⟧) :
    LaurentSeries.derivative k (psToL p) = psToL (PowerSeries.derivative k p) := by
  ext j
  rw [coeff_laurent_derivative]
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    have h1 : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, coeff_psToL_nat, coeff_psToL_nat, PowerSeries.coeff_derivative]
    push_cast; ring
  · have hjlt : j < 0 := not_le.mp hj
    rw [coeff_psToL_of_neg _ hjlt]
    by_cases hj1 : j = -1
    · subst hj1; simp
    · have hj1lt : j + 1 < 0 := by omega
      rw [coeff_psToL_of_neg _ hj1lt, mul_zero]

theorem laurent_derivative_single_mul_psToL (m : ℤ) (p : k⟦X⟧) :
    LaurentSeries.derivative k (single m (1 : k) * psToL p) =
      single (m - 1) (m : k) * psToL p +
      single m (1 : k) * psToL (PowerSeries.derivative k p) := by
  ext j
  rw [coeff_add, coeff_laurent_derivative]
  have hL : (single m (1 : k) * psToL p).coeff (j + 1) = (psToL p).coeff (j + 1 - m) := by
    rw [HahnSeries.coeff_single_mul, one_mul]
  have hR1 : (single (m - 1) (m : k) * psToL p).coeff j = (m : k) * (psToL p).coeff (j + 1 - m) := by
    rw [HahnSeries.coeff_single_mul]
    congr 2; ring
  have hR2 : (single m (1 : k) * psToL (PowerSeries.derivative k p)).coeff j =
      (psToL (PowerSeries.derivative k p)).coeff (j - m) := by
    rw [HahnSeries.coeff_single_mul, one_mul]
  rw [hL, hR1, hR2, ← laurent_derivative_psToL, coeff_laurent_derivative]
  have hidx2 : j - m + 1 = j + 1 - m := by ring
  rw [hidx2]
  push_cast
  ring

theorem laurent_derivative_leibniz (f g : k⸨X⸩) :
    LaurentSeries.derivative k (f * g) =
      LaurentSeries.derivative k f * g + f * LaurentSeries.derivative k g := by
  have hf : f = single f.order (1 : k) * psToL f.powerSeriesPart :=
    (LaurentSeries.single_order_mul_powerSeriesPart f).symm
  have hg : g = single g.order (1 : k) * psToL g.powerSeriesPart :=
    (LaurentSeries.single_order_mul_powerSeriesPart g).symm
  let mf := f.order
  let mg := g.order
  let pf := f.powerSeriesPart
  let pg := g.powerSeriesPart
  have hfg : f * g = single (mf + mg) (1 : k) * psToL (pf * pg) := by
    conv_lhs => rw [hf, hg]
    simp only [psToL, map_mul]
    calc (single mf (1 : k) * ofPowerSeries ℤ k pf) * (single mg (1 : k) * ofPowerSeries ℤ k pg)
        = (single mf (1 : k) * single mg (1 : k)) *
            (ofPowerSeries ℤ k pf * ofPowerSeries ℤ k pg) := by ring
      _ = single (mf + mg) (1 : k) * (ofPowerSeries ℤ k pf * ofPowerSeries ℤ k pg) := by
            rw [single_mul_single, one_mul]
  rw [hfg, laurent_derivative_single_mul_psToL]
  have hpf : PowerSeries.derivative k (pf * pg) =
      pf * PowerSeries.derivative k pg + pg * PowerSeries.derivative k pf := by
    simp [smul_eq_mul, (PowerSeries.derivative k).leibniz pf pg]
  rw [hpf]
  conv_rhs => rw [hf, hg]
  rw [laurent_derivative_single_mul_psToL mf pf, laurent_derivative_single_mul_psToL mg pg]
  simp only [psToL, map_add, map_mul]
  have hsm1 : single (mf - 1) (mf : k) * single mg (1 : k) = single (mf + mg - 1) (mf : k) := by
    rw [single_mul_single, mul_one, show mf - 1 + mg = mf + mg - 1 by ring]
  have hsm2 : single mf (1 : k) * single (mg - 1) (mg : k) = single (mf + mg - 1) (mg : k) := by
    rw [single_mul_single, one_mul, show mf + (mg - 1) = mf + mg - 1 by ring]
  have hsm3 : single mf (1 : k) * single mg (1 : k) = single (mf + mg) (1 : k) := by
    rw [single_mul_single, one_mul]
  have hsm4 : single (mf + mg - 1) ((mf + mg : ℤ) : k) =
      single (mf + mg - 1) (mf : k) + single (mf + mg - 1) (mg : k) := by
    push_cast; rw [← single_add]
  rw [hsm4]
  calc (single (mf + mg - 1) (mf : k) + single (mf + mg - 1) (mg : k)) *
          (ofPowerSeries ℤ k pf * ofPowerSeries ℤ k pg) +
        single (mf + mg) (1 : k) *
          (ofPowerSeries ℤ k pf * ofPowerSeries ℤ k (PowerSeries.derivative k pg) +
           ofPowerSeries ℤ k pg * ofPowerSeries ℤ k (PowerSeries.derivative k pf))
      = (single (mf - 1) (mf : k) * single mg (1 : k)) *
          (ofPowerSeries ℤ k pf * ofPowerSeries ℤ k pg) +
        (single mf (1 : k) * single (mg - 1) (mg : k)) *
          (ofPowerSeries ℤ k pf * ofPowerSeries ℤ k pg) +
        (single mf (1 : k) * single mg (1 : k)) *
          (ofPowerSeries ℤ k pf * ofPowerSeries ℤ k (PowerSeries.derivative k pg) +
           ofPowerSeries ℤ k pg * ofPowerSeries ℤ k (PowerSeries.derivative k pf)) := by
          rw [hsm1, hsm2, hsm3]; ring
    _ = _ := by ring

/-- Formal derivative `∂_U` on `LaurentSeries k` packaged as a `FieldDerivation`. -/
noncomputable def laurentDeriv (k : Type*) [Field k] : FieldDerivation (k⸨X⸩) where
  toFun := LaurentSeries.derivative k
  map_add' f g := map_add (LaurentSeries.derivative k) f g
  leibniz' := laurent_derivative_leibniz

@[simp]
theorem coeff_laurentDeriv (f : k⸨X⸩) (n : ℤ) :
    (laurentDeriv k f).coeff n = ((n + 1 : ℤ) : k) * f.coeff (n + 1) :=
  coeff_laurent_derivative f n

@[simp]
theorem laurentDeriv_C (c : k) : laurentDeriv k (HahnSeries.C c) = 0 := by
  ext n
  rw [coeff_laurentDeriv, coeff_zero]
  by_cases hn : n + 1 = 0
  · simp [hn]
  · simp [HahnSeries.C_apply, hn]

@[simp]
theorem laurentDeriv_X : laurentDeriv k (single 1 (1 : k)) = 1 := by
  ext n
  rw [coeff_laurentDeriv]
  by_cases hn : n = 0
  · subst hn; simp [HahnSeries.coeff_one]
  · have h1 : n + 1 ≠ 1 := by omega
    simp [HahnSeries.coeff_one, hn, h1]

theorem laurentDeriv_psToL (p : k⟦X⟧) :
    laurentDeriv k (psToL p) = psToL (PowerSeries.derivative k p) :=
  laurent_derivative_psToL p

/-- In characteristic zero, the constants of `laurentDeriv k` are precisely the constant series. -/
theorem laurentDeriv_eq_zero_iff [CharZero k] (f : k⸨X⸩) :
    laurentDeriv k f = 0 ↔ ∃ c : k, f = HahnSeries.C c := by
  constructor
  · intro hf
    refine ⟨f.coeff 0, ?_⟩
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · have hcm : (laurentDeriv k f).coeff (m - 1) = 0 := by rw [hf, coeff_zero]
      rw [coeff_laurentDeriv, sub_add_cancel] at hcm
      have hm_ne : (m : k) ≠ 0 := by exact_mod_cast hm
      have hfm : f.coeff m = 0 := (mul_eq_zero.mp hcm).resolve_left hm_ne
      simp [HahnSeries.C_apply, hm, hfm]
  · rintro ⟨c, rfl⟩
    exact laurentDeriv_C c

/-- Formal residue `res(f dU) = [U⁻¹] f`. -/
def laurentRes (f : k⸨X⸩) : k := f.coeff (-1)

@[simp]
theorem laurentRes_zero : laurentRes (0 : k⸨X⸩) = 0 := by
  simp [laurentRes]

@[simp]
theorem laurentRes_add (f g : k⸨X⸩) : laurentRes (f + g) = laurentRes f + laurentRes g := by
  simp [laurentRes]

@[simp]
theorem laurentRes_sub (f g : k⸨X⸩) : laurentRes (f - g) = laurentRes f - laurentRes g := by
  simp [laurentRes]

@[simp]
theorem laurentRes_C_mul (c : k) (f : k⸨X⸩) :
    laurentRes (HahnSeries.C c * f) = c * laurentRes f := by
  simp [laurentRes, HahnSeries.C_apply]

@[simp]
theorem laurentRes_psToL (p : k⟦X⟧) : laurentRes (psToL p) = 0 :=
  coeff_psToL_of_neg p (by omega)

/-- **B12 (`res_deriv_zero`):** Every formal derivative has zero residue. -/
@[simp]
theorem laurentRes_deriv_zero (f : k⸨X⸩) : laurentRes (laurentDeriv k f) = 0 := by
  simp [laurentRes, coeff_laurentDeriv]

/-- Every nonzero Laurent series has invertible `powerSeriesPart` in `k⟦X⟧`. -/
theorem isUnit_powerSeriesPart {f : k⸨X⸩} (hf : f ≠ 0) :
    IsUnit f.powerSeriesPart := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  apply isUnit_iff_ne_zero.mpr
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, LaurentSeries.powerSeriesPart_coeff,
    Nat.cast_zero, add_zero]
  exact HahnSeries.coeff_order_eq_zero.not.mpr hf

/-- Explicit inverse factorization: for `f ≠ 0`, `f⁻¹ = single (-f.order) 1 * psToL w`
where `w : k⟦X⟧` satisfies `f.powerSeriesPart * w = 1` and `PowerSeries.coeff 0 w ≠ 0`. -/
theorem exists_inv_factorization {f : k⸨X⸩} (hf : f ≠ 0) :
    ∃ w : k⟦X⟧, f.powerSeriesPart * w = 1 ∧ PowerSeries.coeff 0 w ≠ 0 ∧
      f⁻¹ = single (-f.order) (1 : k) * psToL w := by
  rcases isUnit_powerSeriesPart hf with ⟨u, hu⟩
  refine ⟨(u⁻¹ : k⟦X⟧ˣ).val, ?_, ?_, ?_⟩
  · rw [← hu]; exact u.mul_inv
  · intro h0
    have h1 := congrArg PowerSeries.constantCoeff u.mul_inv
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero] at h1
    exact zero_ne_one h1
  · apply inv_eq_of_mul_eq_one_right
    have hfac : f = single f.order (1 : k) * psToL f.powerSeriesPart :=
      (LaurentSeries.single_order_mul_powerSeriesPart f).symm
    let m : ℤ := f.order
    let v : k⟦X⟧ := f.powerSeriesPart
    calc f * (single (-m) (1 : k) * psToL (u⁻¹ : k⟦X⟧ˣ).val)
        = (single m (1 : k) * psToL v) * (single (-m) (1 : k) * psToL (u⁻¹ : k⟦X⟧ˣ).val) := by
            rw [hfac]
      _ = (single m (1 : k) * single (-m) (1 : k)) *
            psToL (v * (u⁻¹ : k⟦X⟧ˣ).val) := by
          simp only [psToL, map_mul]; ring
      _ = single 0 (1 : k) * psToL 1 := by
          rw [single_mul_single, add_neg_cancel, one_mul, show v = u.val from hu.symm, u.mul_inv]
      _ = 1 := by
          simp [psToL, ← HahnSeries.C_apply]

/-- **B12 (`logDeriv_decomp`):** For `f ≠ 0`, `∂_U f / f = n * U⁻¹ + r`
for some regular power series `r : k⟦X⟧`, where `n = f.order`. -/
theorem laurent_logDeriv_decomp {f : k⸨X⸩} (hf : f ≠ 0) :
    ∃ r : k⟦X⟧, laurentDeriv k f / f = single (-1) (f.order : k) + psToL r := by
  rcases exists_inv_factorization hf with ⟨w, hvw, _, hfinv⟩
  let m : ℤ := f.order
  let v : k⟦X⟧ := f.powerSeriesPart
  refine ⟨PowerSeries.derivative k v * w, ?_⟩
  rw [div_eq_mul_inv, hfinv]
  have hfac : f = single m (1 : k) * psToL v :=
    (LaurentSeries.single_order_mul_powerSeriesPart f).symm
  have hd : laurentDeriv k f =
      single (m - 1) (m : k) * psToL v + single m (1 : k) * psToL (PowerSeries.derivative k v) := by
    change LaurentSeries.derivative k f = _
    rw [hfac, laurent_derivative_single_mul_psToL]
  have h1 : single (m - 1) (m : k) * single (-m) (1 : k) = single (-1) (m : k) := by
    rw [single_mul_single, mul_one, show m - 1 + -m = -1 by ring]
  have h2 : single m (1 : k) * single (-m) (1 : k) = 1 := by
    rw [single_mul_single, add_neg_cancel, one_mul]; rfl
  rw [hd]
  calc (single (m - 1) (m : k) * psToL v +
          single m (1 : k) * psToL (PowerSeries.derivative k v)) *
          (single (-m) (1 : k) * psToL w)
      = (single (m - 1) (m : k) * single (-m) (1 : k)) * psToL (v * w) +
        (single m (1 : k) * single (-m) (1 : k)) * psToL (PowerSeries.derivative k v * w) := by
        simp only [psToL, map_mul]; ring
    _ = single (-1) (m : k) + psToL (PowerSeries.derivative k v * w) := by
        rw [h1, h2, hvw, one_mul]
        simp [psToL]

/-- **B12 (`res_logDeriv`):** For `f ≠ 0`, `res (∂_U f / f) = (f.order : k)`. -/
theorem laurentRes_logDeriv {f : k⸨X⸩} (hf : f ≠ 0) :
    laurentRes (laurentDeriv k f / f) = (f.order : k) := by
  rcases laurent_logDeriv_decomp hf with ⟨r, hr⟩
  rw [hr, laurentRes_add, laurentRes_psToL, add_zero]
  simp [laurentRes]

/-- **B12:** A logarithmic derivative has no poles of order ≥ 2 (`coeff j = 0` for all `j ≤ -2`). -/
theorem coeff_logDeriv_eq_zero_of_le_neg_two {f : k⸨X⸩} (hf : f ≠ 0)
    {j : ℤ} (hj : j ≤ -2) :
    (laurentDeriv k f / f).coeff j = 0 := by
  rcases laurent_logDeriv_decomp hf with ⟨r, hr⟩
  rw [hr, coeff_add, coeff_psToL_of_neg r (by omega), add_zero]
  have hne : j ≠ -1 := by omega
  simp [hne]

/-- Local target differential expression `T(X) = (a + X⁻¹ - b / X²) ∂_U X`. -/
noncomputable def targetLocal (a b : k) (X : k⸨X⸩) : k⸨X⸩ :=
  Starget (HahnSeries.C a) (HahnSeries.C b) X * laurentDeriv k X

theorem targetLocal_decomp (a b : k) {X : k⸨X⸩} (hX : X ≠ 0) :
    targetLocal a b X =
      HahnSeries.C a * laurentDeriv k X +
      HahnSeries.C b * laurentDeriv k X⁻¹ +
      laurentDeriv k X / X := by
  simp only [targetLocal, Starget]
  rw [(laurentDeriv k).map_inv hX]
  field_simp [hX]
  ring

theorem coeff_C_mul (c : k) (f : k⸨X⸩) (j : ℤ) :
    (HahnSeries.C c * f).coeff j = c * f.coeff j := by
  simp [HahnSeries.C_apply]

/-- Leading derivative coefficient of `single m 1 * psToL p` is `m * p.coeff 0` at `m - 1`. -/
theorem coeff_deriv_single_mul_psToL_leading (m : ℤ) (p : k⟦X⟧) :
    (laurentDeriv k (single m (1 : k) * psToL p)).coeff (m - 1) =
      (m : k) * PowerSeries.coeff 0 p := by
  change (LaurentSeries.derivative k _).coeff _ = _
  rw [laurent_derivative_single_mul_psToL, coeff_add]
  have h1 : (single (m - 1) (m : k) * psToL p).coeff (m - 1) = (m : k) * PowerSeries.coeff 0 p := by
    rw [HahnSeries.coeff_single_mul, sub_self]
    exact congrArg ((m : k) * ·) (coeff_psToL_nat p 0)
  have h2 : (single m (1 : k) * psToL (PowerSeries.derivative k p)).coeff (m - 1) = 0 := by
    rw [HahnSeries.coeff_single_mul, one_mul, show m - 1 - m = -1 by ring,
      coeff_psToL_of_neg _ (by omega)]
  rw [h1, h2, add_zero]

theorem psToL_of_order_nonneg {f : k⸨X⸩} (hf : 0 ≤ f.order) :
    ∃ p : k⟦X⟧, f = psToL p := by
  lift f.order to ℕ using hf with n hn
  refine ⟨PowerSeries.X ^ n * f.powerSeriesPart, ?_⟩
  simpa [psToL] using (LaurentSeries.X_order_mul_powerSeriesPart hn).symm

/-- **B13 (at a zero `X.order > 0`):** residue equals `(X.order : k) ≠ 0` and
coefficient at `-X.order - 1 ≤ -2` is nonzero (double-or-higher pole). -/
theorem targetLocal_at_zero [CharZero k] {a b : k} (hb : b ≠ 0) {X : k⸨X⸩}
    (hX : X ≠ 0) (hpos : 0 < X.order) :
    laurentRes (targetLocal a b X) = (X.order : k) ∧
    laurentRes (targetLocal a b X) ≠ 0 ∧
    (targetLocal a b X).coeff (-X.order - 1) ≠ 0 ∧
    -X.order - 1 ≤ -2 := by
  have hres : laurentRes (targetLocal a b X) = (X.order : k) := by
    rw [targetLocal_decomp a b hX, laurentRes_add, laurentRes_add,
      laurentRes_C_mul, laurentRes_C_mul, laurentRes_deriv_zero, laurentRes_deriv_zero,
      mul_zero, mul_zero, zero_add, zero_add, laurentRes_logDeriv hX]
  have hres_ne : laurentRes (targetLocal a b X) ≠ 0 := by
    rw [hres]; exact_mod_cast (ne_of_gt hpos)
  have hj : -X.order - 1 ≤ -2 := by omega
  have hj_neg : -X.order - 1 < 0 := by omega
  rcases psToL_of_order_nonneg (le_of_lt hpos) with ⟨p, hp⟩
  rcases exists_inv_factorization hX with ⟨w, _, hw0, hXinv⟩
  have hc1 : (HahnSeries.C a * laurentDeriv k X).coeff (-X.order - 1) = 0 := by
    rw [coeff_C_mul]
    conv_lhs => arg 2; arg 1; arg 2; rw [hp]
    rw [laurentDeriv_psToL, coeff_psToL_of_neg _ hj_neg, mul_zero]
  have hc2 : (HahnSeries.C b * laurentDeriv k X⁻¹).coeff (-X.order - 1) =
      b * ((-X.order : ℤ) : k) * PowerSeries.coeff 0 w := by
    rw [coeff_C_mul, hXinv, coeff_deriv_single_mul_psToL_leading, mul_assoc]
  have hc3 : (laurentDeriv k X / X).coeff (-X.order - 1) = 0 :=
    coeff_logDeriv_eq_zero_of_le_neg_two hX hj
  have hcoeff_ne : (targetLocal a b X).coeff (-X.order - 1) ≠ 0 := by
    rw [targetLocal_decomp a b hX, coeff_add, coeff_add, hc1, hc2, hc3, zero_add, add_zero]
    have hneg_ne : ((-X.order : ℤ) : k) ≠ 0 := by exact_mod_cast (show -X.order ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero hb hneg_ne) hw0
  exact ⟨hres, hres_ne, hcoeff_ne, hj⟩

/-- **B13 (at a pole `X.order < 0`):** coefficient at `X.order - 1 ≤ -2` is nonzero. -/
theorem targetLocal_at_pole [CharZero k] {a b : k} (ha : a ≠ 0) {X : k⸨X⸩}
    (hX : X ≠ 0) (hneg : X.order < 0) :
    (targetLocal a b X).coeff (X.order - 1) ≠ 0 ∧ X.order - 1 ≤ -2 := by
  have hj : X.order - 1 ≤ -2 := by omega
  have hj_neg : X.order - 1 < 0 := by omega
  have hfac : X = single X.order (1 : k) * psToL X.powerSeriesPart :=
    (LaurentSeries.single_order_mul_powerSeriesPart X).symm
  have hv0 : PowerSeries.coeff 0 X.powerSeriesPart ≠ 0 := by
    rw [LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hX
  rcases exists_inv_factorization hX with ⟨w, _, _, hXinv⟩
  have hXinv_ps : ∃ q : k⟦X⟧, X⁻¹ = psToL q := by
    have hnn : 0 ≤ -X.order := by omega
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hnn
    refine ⟨PowerSeries.X ^ r * w, ?_⟩
    rw [hXinv, hr]
    simp [psToL, map_mul, map_pow, HahnSeries.ofPowerSeries_X, single_pow]
  rcases hXinv_ps with ⟨q, hq⟩
  have hc1 : (HahnSeries.C a * laurentDeriv k X).coeff (X.order - 1) =
      a * (X.order : k) * PowerSeries.coeff 0 X.powerSeriesPart := by
    rw [coeff_C_mul]
    conv_lhs => arg 2; arg 1; arg 2; rw [hfac]
    rw [coeff_deriv_single_mul_psToL_leading, mul_assoc]
  have hc2 : (HahnSeries.C b * laurentDeriv k X⁻¹).coeff (X.order - 1) = 0 := by
    rw [coeff_C_mul, hq, laurentDeriv_psToL, coeff_psToL_of_neg _ hj_neg, mul_zero]
  have hc3 : (laurentDeriv k X / X).coeff (X.order - 1) = 0 :=
    coeff_logDeriv_eq_zero_of_le_neg_two hX hj
  refine ⟨?_, hj⟩
  rw [targetLocal_decomp a b hX, coeff_add, coeff_add, hc1, hc2, hc3, add_zero, add_zero]
  have hn_ne : (X.order : k) ≠ 0 := by exact_mod_cast (ne_of_lt hneg)
  exact mul_ne_zero (mul_ne_zero ha hn_ne) hv0

/-- **B13 (at a unit `X.order = 0`):** `targetLocal a b X` has zero residue (in fact is regular). -/
theorem targetLocal_at_unit (a b : k) {X : k⸨X⸩} (hX : X ≠ 0) (h0 : X.order = 0) :
    laurentRes (targetLocal a b X) = 0 := by
  rw [targetLocal_decomp a b hX, laurentRes_add, laurentRes_add,
    laurentRes_C_mul, laurentRes_C_mul, laurentRes_deriv_zero, laurentRes_deriv_zero,
    mul_zero, mul_zero, zero_add, zero_add, laurentRes_logDeriv hX, h0, Int.cast_zero]

/-- **B13 (no simple pole):** For `a, b ∈ k*` and `X ≠ 0`, `targetLocal a b X` never has a
simple pole (`res ≠ 0` together with `coeff j = 0` for all `j ≤ -2`). -/
theorem targetLocal_no_simple_pole [CharZero k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : k⸨X⸩} (hX : X ≠ 0) :
    ¬ (laurentRes (targetLocal a b X) ≠ 0 ∧
       ∀ j : ℤ, j ≤ -2 → (targetLocal a b X).coeff j = 0) := by
  rintro ⟨hres, hno⟩
  rcases lt_trichotomy X.order 0 with hneg | h0 | hpos
  · obtain ⟨hc, hj⟩ := targetLocal_at_pole ha hX hneg
    exact hc (hno _ hj)
  · exact hres (targetLocal_at_unit a b hX h0)
  · obtain ⟨_, _, hc, hj⟩ := targetLocal_at_zero hb hX hpos
    exact hc (hno _ hj)

end LaurentCalculus

end TwoBodyProof
