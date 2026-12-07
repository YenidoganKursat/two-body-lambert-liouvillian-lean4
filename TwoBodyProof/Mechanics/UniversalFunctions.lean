import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Analytic Functions `S_K, C_K, D_K` (A07–A09)

Defined uniformly for ALL energies `K` (over both `ℝ` and `ℂ`) by the entire power series (§II.3):
- `univS K s = ∑' n, K^n * s^(2n+1) / (2n+1)!`
- `univC K s = ∑' n, K^n * s^(2n+2) / (2n+2)!`
- `univD K s = ∑' n, K^n * s^(2n+3) / (2n+3)!`

Proves:
- **A07:** Absolute convergence for all `(K, s)` via exponential majorant; closed-form
  elementary identities for `K = 0`, `K = k² ≠ 0` (`ℂ`), `K > 0` (`ℝ`), `K < 0` (`ℝ`);
  `AnalyticAt` and `ContDiff ⊤` for all `K` and `s`.
- **A08:** Exact derivatives `S' = 1 + K C`, `C' = S`, `D' = C` (both `ℝ` and `ℂ`),
  initial values `S(0) = C(0) = D(0) = 0`, `S = s + K D`, `S'' = K S`, `C'' = 1 + K C`.
- **A09:** Universal Pythagorean identity `S² = 2 C + K C²` (and `C S' - S² = -C`) for ALL `K`,
  with no division by `K`.
- **A20 (rational `H = exp(k s)` identities):** for `K = k² ≠ 0`,
  `S = (H² - 1) / (2 k H)` and `C = (H - 1)² / (2 K H)`.
-/

namespace TwoBodyProof

open Filter Topology

section Definitions

/-- Universal function `S_K(s) = ∑' n, K^n s^{2n+1} / (2n+1)!` over `ℂ`. -/
noncomputable def univSC (K s : ℂ) : ℂ :=
  ∑' n : ℕ, K ^ n * s ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ)

/-- Universal function `C_K(s) = ∑' n, K^n s^{2n+2} / (2n+2)!` over `ℂ`. -/
noncomputable def univCC (K s : ℂ) : ℂ :=
  ∑' n : ℕ, K ^ n * s ^ (2 * n + 2) / ((2 * n + 2).factorial : ℂ)

/-- Universal function `D_K(s) = ∑' n, K^n s^{2n+3} / (2n+3)!` over `ℂ`. -/
noncomputable def univDC (K s : ℂ) : ℂ :=
  ∑' n : ℕ, K ^ n * s ^ (2 * n + 3) / ((2 * n + 3).factorial : ℂ)

/-- Universal function `S_K(s) = ∑' n, K^n s^{2n+1} / (2n+1)!` over `ℝ`. -/
noncomputable def univS (K s : ℝ) : ℝ :=
  ∑' n : ℕ, K ^ n * s ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)

/-- Universal function `C_K(s) = ∑' n, K^n s^{2n+2} / (2n+2)!` over `ℝ`. -/
noncomputable def univC (K s : ℝ) : ℝ :=
  ∑' n : ℕ, K ^ n * s ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ)

/-- Universal function `D_K(s) = ∑' n, K^n s^{2n+3} / (2n+3)!` over `ℝ`. -/
noncomputable def univD (K s : ℝ) : ℝ :=
  ∑' n : ℕ, K ^ n * s ^ (2 * n + 3) / ((2 * n + 3).factorial : ℝ)

end Definitions

section ConvergenceAndClosedForms

/-- **A07:** `∑' n, K^n s^{2n+j} / (2n+j)!` converges absolutely on `ℂ × ℂ`. -/
theorem summable_univ_term_complex (j : ℕ) (K s : ℂ) :
    Summable (fun n : ℕ => K ^ n * s ^ (2 * n + j) / ((2 * n + j).factorial : ℂ)) := by
  let M : ℝ := max 1 ‖K‖ * max 1 ‖s‖
  have hsub : Summable (fun n : ℕ => M ^ (2 * n + j) / ((2 * n + j).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial M).comp_injective fun a b h => by omega
  refine Summable.of_norm_bounded hsub fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hpowK : ‖K‖ ^ n ≤ (max 1 ‖K‖) ^ (2 * n + j) :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) n)
      (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  have hpows : ‖s‖ ^ (2 * n + j) ≤ (max 1 ‖s‖) ^ (2 * n + j) :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
  calc ‖K‖ ^ n * ‖s‖ ^ (2 * n + j)
      ≤ (max 1 ‖K‖) ^ (2 * n + j) * (max 1 ‖s‖) ^ (2 * n + j) :=
        mul_le_mul hpowK hpows (pow_nonneg (norm_nonneg _) _)
          (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
    _ = M ^ (2 * n + j) := (mul_pow _ _ _).symm

theorem summable_univ_term_real (j : ℕ) (K s : ℝ) :
    Summable (fun n : ℕ => K ^ n * s ^ (2 * n + j) / ((2 * n + j).factorial : ℝ)) := by
  have hc := summable_univ_term_complex j (K : ℂ) (s : ℂ)
  have hre : (fun n : ℕ => K ^ n * s ^ (2 * n + j) / ((2 * n + j).factorial : ℝ)) =
      fun n => ((K : ℂ) ^ n * (s : ℂ) ^ (2 * n + j) / ((2 * n + j).factorial : ℂ)).re := by
    ext n; norm_cast
  rw [hre]
  exact Complex.reCLM.summable hc

theorem univS_ofReal (K s : ℝ) : (univS K s : ℂ) = univSC (K : ℂ) (s : ℂ) := by
  simp only [univS, univSC, Complex.ofReal_tsum]
  congr 1; ext n; push_cast; rfl

theorem univC_ofReal (K s : ℝ) : (univC K s : ℂ) = univCC (K : ℂ) (s : ℂ) := by
  simp only [univC, univCC, Complex.ofReal_tsum]
  congr 1; ext n; push_cast; rfl

theorem univD_ofReal (K s : ℝ) : (univD K s : ℂ) = univDC (K : ℂ) (s : ℂ) := by
  simp only [univD, univDC, Complex.ofReal_tsum]
  congr 1; ext n; push_cast; rfl

/-- Uniform identity `S_K(s) = s + K D_K(s)` for ALL `K, s : ℂ` (including `K = 0`). -/
theorem univSC_eq_add_mul_univDC (K s : ℂ) :
    univSC K s = s + K * univDC K s := by
  have hsum := summable_univ_term_complex 1 K s
  rw [univSC, hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one, univDC, ← tsum_mul_left]
  refine congrArg (s + ·) (tsum_congr fun n => ?_)
  have hidx : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  rw [hidx, pow_succ']; ring

theorem univS_eq_add_mul_univD (K s : ℝ) :
    univS K s = s + K * univD K s := by
  apply Complex.ofReal_injective; push_cast
  rw [univS_ofReal, univD_ofReal]
  exact univSC_eq_add_mul_univDC K s

@[simp] theorem univSC_zero_right (K : ℂ) : univSC K 0 = 0 := by simp [univSC]
@[simp] theorem univCC_zero_right (K : ℂ) : univCC K 0 = 0 := by simp [univCC]
@[simp] theorem univDC_zero_right (K : ℂ) : univDC K 0 = 0 := by simp [univDC]
@[simp] theorem univS_zero_right (K : ℝ) : univS K 0 = 0 := by simp [univS]
@[simp] theorem univC_zero_right (K : ℝ) : univC K 0 = 0 := by simp [univC]
@[simp] theorem univD_zero_right (K : ℝ) : univD K 0 = 0 := by simp [univD]

@[simp] theorem univSC_zero_left (s : ℂ) : univSC 0 s = s := by
  rw [univSC, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

@[simp] theorem univCC_zero_left (s : ℂ) : univCC 0 s = s ^ 2 / 2 := by
  rw [univCC, tsum_eq_single 0]
  · norm_num
  · intro n hn; simp [zero_pow hn]

@[simp] theorem univDC_zero_left (s : ℂ) : univDC 0 s = s ^ 3 / 6 := by
  rw [univDC, tsum_eq_single 0]
  · norm_num [Nat.factorial]
  · intro n hn; simp [zero_pow hn]

@[simp] theorem univS_zero_left (s : ℝ) : univS 0 s = s := by
  apply Complex.ofReal_injective; rw [univS_ofReal]; simp

@[simp] theorem univC_zero_left (s : ℝ) : univC 0 s = s ^ 2 / 2 := by
  apply Complex.ofReal_injective; push_cast; rw [univC_ofReal]; simp

@[simp] theorem univD_zero_left (s : ℝ) : univD 0 s = s ^ 3 / 6 := by
  apply Complex.ofReal_injective; push_cast; rw [univD_ofReal]; simp

/-- Self-contained even/odd splitting of a summable complex series. -/
private theorem tsum_split_even_odd {f : ℕ → ℂ} (hf : Summable f) :
    (∑' m : ℕ, f m) = (∑' n : ℕ, f (2 * n)) + (∑' n : ℕ, f (2 * n + 1)) := by
  have he : Summable (fun n : ℕ => f (2 * n)) := hf.comp_injective fun a b h => by omega
  have ho : Summable (fun n : ℕ => f (2 * n + 1)) := hf.comp_injective fun a b h => by omega
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range (2 * N), f m =
      (∑ n ∈ Finset.range N, f (2 * n)) + (∑ n ∈ Finset.range N, f (2 * n + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hL : Tendsto (fun N => ∑ m ∈ Finset.range (2 * N), f m) atTop (𝓝 (∑' m, f m)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_mul_of_pos_left n (by decide)) tendsto_id)
  have hR : Tendsto (fun N => (∑ n ∈ Finset.range N, f (2 * n)) +
      (∑ n ∈ Finset.range N, f (2 * n + 1))) atTop
      (𝓝 ((∑' n, f (2 * n)) + (∑' n, f (2 * n + 1)))) :=
    he.hasSum.tendsto_sum_nat.add ho.hasSum.tendsto_sum_nat
  simp only [hpart] at hL
  exact tendsto_nhds_unique hL hR

private theorem complex_exp_term_summable (z : ℂ) :
    Summable (fun m : ℕ => z ^ m / (m.factorial : ℂ)) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) fun m => by
    rw [norm_div, norm_pow, Complex.norm_natCast]

private theorem complex_sinh_def (z : ℂ) :
    Complex.sinh z = (Complex.exp z - Complex.exp (-z)) / 2 := rfl

private theorem complex_cosh_def (z : ℂ) :
    Complex.cosh z = (Complex.exp z + Complex.exp (-z)) / 2 := rfl

theorem complex_sinh_eq_tsum (z : ℂ) :
    Complex.sinh z = ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) := by
  have he : Complex.exp z = ∑' m : ℕ, z ^ m / (m.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hem : Complex.exp (-z) = ∑' m : ℕ, (-z) ^ m / (m.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hs1 := complex_exp_term_summable z
  have hs2 := complex_exp_term_summable (-z)
  have hdiff : Summable (fun m : ℕ => (z ^ m - (-z) ^ m) / (m.factorial : ℂ)) :=
    (hs1.sub hs2).congr fun m => by ring
  have hsub : Complex.exp z - Complex.exp (-z) =
      ∑' m : ℕ, (z ^ m - (-z) ^ m) / (m.factorial : ℂ) := by
    rw [he, hem, ← hs1.tsum_sub hs2]; exact tsum_congr fun m => by ring
  rw [complex_sinh_def, hsub, tsum_split_even_odd hdiff]
  have heven0 : (∑' n : ℕ, (z ^ (2 * n) - (-z) ^ (2 * n)) / ((2 * n).factorial : ℂ)) = 0 := by
    have hfun : (fun n : ℕ => (z ^ (2 * n) - (-z) ^ (2 * n)) / ((2 * n).factorial : ℂ)) =
        fun _ => 0 := funext fun n => by
      have : (-z) ^ (2 * n) = z ^ (2 * n) := by rw [pow_mul, neg_sq, ← pow_mul]
      rw [this, sub_self, zero_div]
    rw [hfun, tsum_zero]
  rw [heven0, zero_add, ← tsum_div_const]
  refine tsum_congr fun n => ?_
  have hodd : (-z) ^ (2 * n + 1) = -(z ^ (2 * n + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
  rw [hodd]; ring

theorem complex_cosh_eq_tsum (z : ℂ) :
    Complex.cosh z = ∑' n : ℕ, z ^ (2 * n) / ((2 * n).factorial : ℂ) := by
  have he : Complex.exp z = ∑' m : ℕ, z ^ m / (m.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hem : Complex.exp (-z) = ∑' m : ℕ, (-z) ^ m / (m.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hs1 := complex_exp_term_summable z
  have hs2 := complex_exp_term_summable (-z)
  have hsum : Summable (fun m : ℕ => (z ^ m + (-z) ^ m) / (m.factorial : ℂ)) :=
    (hs1.add hs2).congr fun m => by ring
  have hadd : Complex.exp z + Complex.exp (-z) =
      ∑' m : ℕ, (z ^ m + (-z) ^ m) / (m.factorial : ℂ) := by
    rw [he, hem, ← hs1.tsum_add hs2]; exact tsum_congr fun m => by ring
  rw [complex_cosh_def, hadd, tsum_split_even_odd hsum]
  have hodd0 : (∑' n : ℕ, (z ^ (2 * n + 1) + (-z) ^ (2 * n + 1)) / ((2 * n + 1).factorial : ℂ)) = 0 := by
    have hfun : (fun n : ℕ => (z ^ (2 * n + 1) + (-z) ^ (2 * n + 1)) / ((2 * n + 1).factorial : ℂ)) =
        fun _ => 0 := funext fun n => by
      have : (-z) ^ (2 * n + 1) = -(z ^ (2 * n + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      rw [this, add_neg_cancel, zero_div]
    rw [hfun, tsum_zero]
  rw [hodd0, add_zero, ← tsum_div_const]
  refine tsum_congr fun n => ?_
  have heven : (-z) ^ (2 * n) = z ^ (2 * n) := by rw [pow_mul, neg_sq, ← pow_mul]
  rw [heven]; ring

/-- Closed form of `univSC` for `K = k² ≠ 0` over `ℂ`. -/
theorem univSC_sq {k : ℂ} (hk : k ≠ 0) (s : ℂ) :
    univSC (k ^ 2) s = Complex.sinh (k * s) / k := by
  rw [complex_sinh_eq_tsum, ← tsum_div_const, univSC]
  refine tsum_congr fun n => ?_
  rw [mul_pow, pow_succ k (2 * n), pow_mul k 2 n]
  field_simp [hk]

/-- Closed form of `univCC` for `K = k² ≠ 0` over `ℂ`. -/
theorem univCC_sq {k : ℂ} (hk : k ≠ 0) (s : ℂ) :
    univCC (k ^ 2) s = (Complex.cosh (k * s) - 1) / k ^ 2 := by
  have hs : Summable (fun n : ℕ => (k * s) ^ (2 * n) / ((2 * n).factorial : ℂ)) :=
    (complex_exp_term_summable (k * s)).comp_injective fun a b h => by omega
  rw [complex_cosh_eq_tsum, hs.tsum_eq_zero_add]
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
  rw [← tsum_div_const, univCC]
  refine tsum_congr fun n => ?_
  have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [hidx, mul_pow, pow_add k (2 * n) 2, pow_mul k 2 n]
  field_simp [hk]

/-- Closed form of `univDC` for `K = k² ≠ 0` over `ℂ`. -/
theorem univDC_sq {k : ℂ} (hk : k ≠ 0) (s : ℂ) :
    univDC (k ^ 2) s = (univSC (k ^ 2) s - s) / k ^ 2 := by
  have h := univSC_eq_add_mul_univDC (k ^ 2) s
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  field_simp [hk2]
  linear_combination -h

/-- **A20 (rational `H = exp(k s)` formulas for `S` and `C` when `K = k² ≠ 0`):** -/
theorem univSC_eq_H_form {k : ℂ} (hk : k ≠ 0) (s : ℂ) :
    let H := Complex.exp (k * s)
    univSC (k ^ 2) s = (H ^ 2 - 1) / (2 * k * H) := by
  intro H
  have hH : H ≠ 0 := Complex.exp_ne_zero _
  rw [univSC_sq hk, complex_sinh_def, Complex.exp_neg]
  change (H - H⁻¹) / 2 / k = _
  field_simp [hk, hH]

theorem univCC_eq_H_form {k : ℂ} (hk : k ≠ 0) (s : ℂ) :
    let H := Complex.exp (k * s)
    univCC (k ^ 2) s = (H - 1) ^ 2 / (2 * k ^ 2 * H) := by
  intro H
  have hH : H ≠ 0 := Complex.exp_ne_zero _
  rw [univCC_sq hk, complex_cosh_def, Complex.exp_neg]
  change ((H + H⁻¹) / 2 - 1) / k ^ 2 = _
  field_simp [hk, hH]
  ring

/-- Real closed forms for `K > 0` (`sinh`/`cosh`) and `K < 0` (`sin`/`cos`). -/
theorem univS_of_pos {K : ℝ} (hK : 0 < K) (s : ℝ) :
    univS K s = Real.sinh (Real.sqrt K * s) / Real.sqrt K := by
  apply Complex.ofReal_injective
  rw [univS_ofReal]
  have hsq : ((Real.sqrt K : ℂ)) ^ 2 = (K : ℂ) := by
    exact_mod_cast Real.sq_sqrt hK.le
  have hk0 : (Real.sqrt K : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hK).ne'
  rw [← hsq, univSC_sq hk0]
  push_cast [Complex.ofReal_sinh]; rfl

theorem univC_of_pos {K : ℝ} (hK : 0 < K) (s : ℝ) :
    univC K s = (Real.cosh (Real.sqrt K * s) - 1) / K := by
  apply Complex.ofReal_injective
  rw [univC_ofReal]
  have hsq : ((Real.sqrt K : ℂ)) ^ 2 = (K : ℂ) := by
    exact_mod_cast Real.sq_sqrt hK.le
  have hk0 : (Real.sqrt K : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hK).ne'
  rw [← hsq, univCC_sq hk0, hsq]
  push_cast [Complex.ofReal_cosh]; rfl

theorem univS_of_neg {K : ℝ} (hK : K < 0) (s : ℝ) :
    univS K s = Real.sin (Real.sqrt (-K) * s) / Real.sqrt (-K) := by
  apply Complex.ofReal_injective
  rw [univS_ofReal]
  let ω : ℝ := Real.sqrt (-K)
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  have hωsq : ω ^ 2 = -K := Real.sq_sqrt (neg_pos.mpr hK).le
  let k : ℂ := Complex.I * (ω : ℂ)
  have hksq : k ^ 2 = (K : ℂ) := by
    simp only [k, mul_pow, Complex.I_sq]
    have : (ω : ℂ) ^ 2 = -(K : ℂ) := by exact_mod_cast hωsq
    rw [this]; ring
  have hk0 : k ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hωpos.ne')
  rw [← hksq, univSC_sq hk0]
  have hks : k * (s : ℂ) = ((ω * s : ℝ) : ℂ) * Complex.I := by simp [k]; ring
  rw [hks, Complex.sinh_mul_I]
  push_cast [Complex.ofReal_sin]
  simp only [k, ω]
  field_simp [Complex.I_ne_zero, (show (Real.sqrt (-K) : ℂ) ≠ 0 by exact_mod_cast hωpos.ne')]

theorem univC_of_neg {K : ℝ} (hK : K < 0) (s : ℝ) :
    univC K s = (1 - Real.cos (Real.sqrt (-K) * s)) / (-K) := by
  apply Complex.ofReal_injective
  rw [univC_ofReal]
  let ω : ℝ := Real.sqrt (-K)
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  have hωsq : ω ^ 2 = -K := Real.sq_sqrt (neg_pos.mpr hK).le
  let k : ℂ := Complex.I * (ω : ℂ)
  have hksq : k ^ 2 = (K : ℂ) := by
    simp only [k, mul_pow, Complex.I_sq]
    have : (ω : ℂ) ^ 2 = -(K : ℂ) := by exact_mod_cast hωsq
    rw [this]; ring
  have hk0 : k ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hωpos.ne')
  rw [← hksq, univCC_sq hk0, hksq]
  have hks : k * (s : ℂ) = ((ω * s : ℝ) : ℂ) * Complex.I := by simp [k]; ring
  rw [hks, Complex.cosh_mul_I]
  push_cast [Complex.ofReal_cos]
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne
  simp only [ω]
  field_simp [hK0]
  ring

end ConvergenceAndClosedForms

section DerivativesAndPythagorean

/-- Every `K : ℂ` has a square root `k : ℂ` with `k ^ 2 = K` (explicit formula). -/
theorem exists_complex_sqrt (K : ℂ) : ∃ k : ℂ, k ^ 2 = K := by
  let r : ℝ := Real.sqrt (K.re ^ 2 + K.im ^ 2)
  have hr2 : r ^ 2 = K.re ^ 2 + K.im ^ 2 := Real.sq_sqrt (by positivity)
  have hr_ge : |K.re| ≤ r := by
    have : K.re ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg K.im]
    exact Real.abs_le_sqrt (by linarith [sq_nonneg K.im])
  have hpos1 : 0 ≤ (r + K.re) / 2 := by linarith [(abs_le.mp hr_ge).1]
  have hpos2 : 0 ≤ (r - K.re) / 2 := by linarith [(abs_le.mp hr_ge).2]
  let u : ℝ := Real.sqrt ((r + K.re) / 2)
  let v : ℝ := if 0 ≤ K.im then Real.sqrt ((r - K.re) / 2) else -Real.sqrt ((r - K.re) / 2)
  have hu2 : u ^ 2 = (r + K.re) / 2 := Real.sq_sqrt hpos1
  have hv2 : v ^ 2 = (r - K.re) / 2 := by
    simp only [v]
    split_ifs
    · exact Real.sq_sqrt hpos2
    · rw [neg_sq]; exact Real.sq_sqrt hpos2
  have huv_abs : 2 * Real.sqrt ((r + K.re) / 2) * Real.sqrt ((r - K.re) / 2) = |K.im| := by
    have hnn : 0 ≤ 2 * Real.sqrt ((r + K.re) / 2) * Real.sqrt ((r - K.re) / 2) := by positivity
    have hsq : (2 * Real.sqrt ((r + K.re) / 2) * Real.sqrt ((r - K.re) / 2)) ^ 2 = |K.im| ^ 2 := by
      rw [sq_abs]
      calc (2 * Real.sqrt ((r + K.re) / 2) * Real.sqrt ((r - K.re) / 2)) ^ 2
          = 4 * (Real.sqrt ((r + K.re) / 2)) ^ 2 * (Real.sqrt ((r - K.re) / 2)) ^ 2 := by ring
        _ = 4 * ((r + K.re) / 2) * ((r - K.re) / 2) := by
            rw [Real.sq_sqrt hpos1, Real.sq_sqrt hpos2]
        _ = r ^ 2 - K.re ^ 2 := by ring
        _ = K.im ^ 2 := by linarith
    nlinarith [abs_nonneg K.im]
  refine ⟨⟨u, v⟩, Complex.ext ?_ ?_⟩
  · rw [sq, Complex.mul_re]
    nlinarith
  · rw [sq, Complex.mul_im]
    simp only [v]
    split_ifs with him
    · linarith [abs_of_nonneg him]
    · linarith [abs_of_neg (not_le.mp him)]

private theorem complex_hasDerivAt_sinh (z : ℂ) :
    HasDerivAt Complex.sinh (Complex.cosh z) z := by
  have h1 := Complex.hasDerivAt_exp z
  have h2 := (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
  exact ((h1.sub h2).div_const 2).congr_deriv (by
    rw [complex_cosh_def]; ring)

private theorem complex_hasDerivAt_cosh (z : ℂ) :
    HasDerivAt Complex.cosh (Complex.sinh z) z := by
  have h1 := Complex.hasDerivAt_exp z
  have h2 := (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
  exact ((h1.add h2).div_const 2).congr_deriv (by
    rw [complex_sinh_def]; ring)

/-- **A08 (complex derivatives for ALL `K : ℂ`):** `S' = 1 + K C`, `C' = S`, `D' = C`. -/
theorem hasDerivAt_univSC (K s : ℂ) :
    HasDerivAt (univSC K) (1 + K * univCC K s) s := by
  by_cases hK : K = 0
  · subst hK
    have : univSC 0 = id := funext univSC_zero_left
    rw [this]; simpa using hasDerivAt_id s
  · rcases exists_complex_sqrt K with ⟨k, rfl⟩
    have hk : k ≠ 0 := fun h => hK (by simp [h])
    have heq : univSC (k ^ 2) = fun z => Complex.sinh (k * z) / k := funext (univSC_sq hk)
    rw [heq, univCC_sq hk]
    have h1 : HasDerivAt (fun z => k * z) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    exact (((complex_hasDerivAt_sinh (k * s)).comp s h1).div_const k).congr_deriv (by
      field_simp [hk]; ring)

theorem hasDerivAt_univCC (K s : ℂ) :
    HasDerivAt (univCC K) (univSC K s) s := by
  by_cases hK : K = 0
  · subst hK
    have : univCC 0 = fun z => z ^ 2 / 2 := funext univCC_zero_left
    rw [this, univSC_zero_left]
    exact ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
  · rcases exists_complex_sqrt K with ⟨k, rfl⟩
    have hk : k ≠ 0 := fun h => hK (by simp [h])
    have heq : univCC (k ^ 2) = fun z => (Complex.cosh (k * z) - 1) / k ^ 2 :=
      funext (univCC_sq hk)
    rw [heq, univSC_sq hk]
    have h1 : HasDerivAt (fun z => k * z) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    exact ((((complex_hasDerivAt_cosh (k * s)).comp s h1).sub_const 1).div_const (k ^ 2)).congr_deriv (by
      field_simp [hk])

theorem hasDerivAt_univDC (K s : ℂ) :
    HasDerivAt (univDC K) (univCC K s) s := by
  by_cases hK : K = 0
  · subst hK
    have : univDC 0 = fun z => z ^ 3 / 6 := funext univDC_zero_left
    rw [this, univCC_zero_left]
    exact ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring)
  · rcases exists_complex_sqrt K with ⟨k, rfl⟩
    have hk : k ≠ 0 := fun h => hK (by simp [h])
    have heq : univDC (k ^ 2) = fun z => (univSC (k ^ 2) z - z) / k ^ 2 :=
      funext (univDC_sq hk)
    rw [heq]
    exact (((hasDerivAt_univSC (k ^ 2) s).sub (hasDerivAt_id s)).div_const (k ^ 2)).congr_deriv (by
      field_simp [hk]; ring)

/-- **A08 (real derivatives for ALL `K : ℝ`):** `S' = 1 + K C`, `C' = S`, `D' = C`. -/
theorem hasDerivAt_univS (K s : ℝ) :
    HasDerivAt (univS K) (1 + K * univC K s) s := by
  have hc := (hasDerivAt_univSC (K : ℂ) (s : ℂ)).comp_ofReal
  have hre : HasDerivAt (fun τ : ℝ => (univSC (K : ℂ) (τ : ℂ)).re)
      ((1 + (K : ℂ) * univCC (K : ℂ) (s : ℂ)).re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc
  have hfn : (fun τ : ℝ => (univSC (K : ℂ) (τ : ℂ)).re) = univS K :=
    funext fun τ => by rw [← univS_ofReal, Complex.ofReal_re]
  rw [hfn] at hre
  exact hre.congr_deriv (by rw [← univC_ofReal]; norm_cast)

theorem hasDerivAt_univC (K s : ℝ) :
    HasDerivAt (univC K) (univS K s) s := by
  have hc := (hasDerivAt_univCC (K : ℂ) (s : ℂ)).comp_ofReal
  have hre : HasDerivAt (fun τ : ℝ => (univCC (K : ℂ) (τ : ℂ)).re)
      ((univSC (K : ℂ) (s : ℂ)).re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc
  have hfn : (fun τ : ℝ => (univCC (K : ℂ) (τ : ℂ)).re) = univC K :=
    funext fun τ => by rw [← univC_ofReal, Complex.ofReal_re]
  rw [hfn] at hre
  exact hre.congr_deriv (by rw [← univS_ofReal, Complex.ofReal_re])

theorem hasDerivAt_univD (K s : ℝ) :
    HasDerivAt (univD K) (univC K s) s := by
  have hc := (hasDerivAt_univDC (K : ℂ) (s : ℂ)).comp_ofReal
  have hre : HasDerivAt (fun τ : ℝ => (univDC (K : ℂ) (τ : ℂ)).re)
      ((univCC (K : ℂ) (s : ℂ)).re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc
  have hfn : (fun τ : ℝ => (univDC (K : ℂ) (τ : ℂ)).re) = univD K :=
    funext fun τ => by rw [← univD_ofReal, Complex.ofReal_re]
  rw [hfn] at hre
  exact hre.congr_deriv (by rw [← univC_ofReal, Complex.ofReal_re])

theorem differentiable_univS (K : ℝ) : Differentiable ℝ (univS K) :=
  fun s => (hasDerivAt_univS K s).differentiableAt

theorem differentiable_univC (K : ℝ) : Differentiable ℝ (univC K) :=
  fun s => (hasDerivAt_univC K s).differentiableAt

theorem differentiable_univD (K : ℝ) : Differentiable ℝ (univD K) :=
  fun s => (hasDerivAt_univD K s).differentiableAt

theorem continuous_univS (K : ℝ) : Continuous (univS K) := (differentiable_univS K).continuous
theorem continuous_univC (K : ℝ) : Continuous (univC K) := (differentiable_univC K).continuous
theorem continuous_univD (K : ℝ) : Continuous (univD K) := (differentiable_univD K).continuous

/-- **A07 (analyticity in `s` for fixed `K : ℂ`):** `univSC`, `univCC`, `univDC` are entire. -/
theorem differentiable_univSC (K : ℂ) : Differentiable ℂ (univSC K) :=
  fun s => (hasDerivAt_univSC K s).differentiableAt

theorem differentiable_univCC (K : ℂ) : Differentiable ℂ (univCC K) :=
  fun s => (hasDerivAt_univCC K s).differentiableAt

theorem differentiable_univDC (K : ℂ) : Differentiable ℂ (univDC K) :=
  fun s => (hasDerivAt_univDC K s).differentiableAt

/-- **A09 (Pythagorean universal identity, real — ALL `K ∈ ℝ`, no division):**
`S_K(s)² = 2 C_K(s) + K C_K(s)²`. -/
theorem univS_sq_eq (K s : ℝ) :
    univS K s ^ 2 = 2 * univC K s + K * univC K s ^ 2 := by
  let g : ℝ → ℝ := fun τ => univS K τ ^ 2 - 2 * univC K τ - K * univC K τ ^ 2
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g 0 τ := by
    intro τ
    have h1 := (hasDerivAt_univS K τ).pow 2
    have h2 := (hasDerivAt_univC K τ).const_mul 2
    have h3 := ((hasDerivAt_univC K τ).pow 2).const_mul K
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun τ => (hg_deriv τ).differentiableAt)
    (fun τ => (hg_deriv τ).deriv) s 0
  have hg0 : g 0 = 0 := by simp [g]
  linarith [hconst.trans hg0]

/-- **A09 (corollary):** `C S' - S² = -C`. -/
theorem univC_mul_deriv_sub_sq (K s : ℝ) :
    univC K s * (1 + K * univC K s) - univS K s ^ 2 = -univC K s := by
  rw [univS_sq_eq]; ring

/-- **A09 (complex Pythagorean universal identity, ALL `K, s : ℂ`):** -/
theorem univSC_sq_eq (K s : ℂ) :
    univSC K s ^ 2 = 2 * univCC K s + K * univCC K s ^ 2 := by
  by_cases hK : K = 0
  · subst hK; simp; ring
  · rcases exists_complex_sqrt K with ⟨k, rfl⟩
    have hk : k ≠ 0 := fun h => hK (by simp [h])
    rw [univSC_sq hk, univCC_sq hk]
    have hc := Complex.cosh_sq_sub_sinh_sq (k * s)
    field_simp [hk]
    linear_combination -hc

/-- Second derivatives (**A08**): `S'' = K S` and `C'' = 1 + K C`. -/
theorem hasDerivAt_deriv_univS (K s : ℝ) :
    HasDerivAt (deriv (univS K)) (K * univS K s) s := by
  have heq : deriv (univS K) = fun τ => 1 + K * univC K τ :=
    funext fun τ => (hasDerivAt_univS K τ).deriv
  rw [heq]
  exact ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_univC K s).const_mul K)).congr_deriv
    (by ring)

theorem hasDerivAt_deriv_univC (K s : ℝ) :
    HasDerivAt (deriv (univC K)) (1 + K * univC K s) s := by
  have heq : deriv (univC K) = univS K :=
    funext fun τ => (hasDerivAt_univC K τ).deriv
  rw [heq]
  exact hasDerivAt_univS K s

end DerivativesAndPythagorean

end TwoBodyProof
