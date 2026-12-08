import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Basic
import TwoBodyProof.Mechanics.ExactSolution

/-!
# Exceptional Cases, Global Collision-Free Regime, and Collisions (A23–A29)

Contains:
- **A23 (`zero_energy_cardano_solution`, existence and uniqueness conjuncts):**
  For `K = 0`, `F(s) = R s + p s² / 2 + μ s³ / 6` reduces via `z = s + p / μ` to the
  depressed cubic `z³ + A z + B = 0` with `A = 3 h² / μ² ≥ 0`, `Δ = (B/2)² + (A/3)³ ≥ 0`,
  and the explicit real cube-root Cardano formula solves `F(s) = Δt` **identically** and
  is the **unique** real root for every `Δt ∈ ℝ` (including `A = 0`, where `s = -p / μ` is
  the collision singularity `ϱ = 0` with cube-root non-analyticity).
- **A25 (`circular_orbit_exact`):** When `e² = 0` (i.e., `p = 0 ∧ R K + μ = 0`),
  `ϱ(s) = R` identically, `posDomain = univ`, `physDomain = univ`, `invS(t) = (t - t₀) / R`,
  and `r(t) = cos(ω Δt) • r₀ + (sin(ω Δt) / ω) • v₀` with `ω = √(μ / R³)`.
- **A26 (`radial_invariant`):** `(ϱ'(s))² + h² = K ϱ(s)² + 2 μ ϱ(s)` for ALL `s ∈ ℝ`.
- **A27 (`global_collision_free_of_hSq_pos`):** If `h² > 0`, there is an explicit `δ > 0`
  (`δ = min 1 (h² / (2 * (|K| + 2 μ)))`) with `ϱ(s) ≥ δ` for ALL `s ∈ ℝ`; hence
  `posDomain = univ`, `physDomain = univ`, and `timeMap : ℝ → ℝ` is a strictly increasing
  bijection (global smooth solution for all `t ∈ ℝ`).
- **A28 (`collision_local_asymptotic`):** If `h² = 0` and `ϱ(s_c) = 0`, then `ϱ'(s_c) = 0`,
  `ϱ''(s_c) = μ`, `ϱ'''(s_c) = 0`, and in physical time `t = t₀ + F(s)` as `s → s_c` (`s ≠ s_c`):
  `ϱ(s) / |t - t_c|^(2/3) → (9 μ / 2)^(1/3)`!
- **A29 (`absolute_two_body_positions`):** Recovery of absolute positions `r₁(t), r₂(t)` from
  center-of-mass motion `R_c(t) = R_{c,0} + (t - t₀) • V_c` and relative solution `r(t)`,
  verifying `m₁ r₁'' = G_eff (r₂ - r₁) / ‖r₂ - r₁‖³` and `m₂ r₂'' = -G_eff (r₂ - r₁) / ‖r₂ - r₁‖³`.
-/

namespace TwoBodyProof

open Set Filter Topology

section ZeroEnergyA23

/-- Real signed cube root `cbrt(x) = sign(x) * |x|^(1/3)` satisfying `(cbrt x)^3 = x` for all `x ∈ ℝ`. -/
noncomputable def realCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

theorem realCbrt_pow_three (x : ℝ) : (realCbrt x) ^ 3 = x := by
  unfold realCbrt
  split_ifs with hx
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  · have hnx : 0 ≤ -x := by linarith
    have hneg : (-((-x) ^ ((1 : ℝ) / 3))) ^ 3 = -(((-x) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
    rw [hneg, ← Real.rpow_natCast, ← Real.rpow_mul hnx]
    norm_num

theorem realCbrt_mul (x y : ℝ) : realCbrt (x * y) = realCbrt x * realCbrt y := by
  have h1 : (realCbrt (x * y)) ^ 3 = (realCbrt x * realCbrt y) ^ 3 := by
    rw [mul_pow, realCbrt_pow_three, realCbrt_pow_three, realCbrt_pow_three]
  have hinj : Function.Injective (fun t : ℝ => t ^ 3) := (Odd.strictMono_pow (by decide)).injective
  exact hinj h1

theorem realCbrt_neg (x : ℝ) : realCbrt (-x) = -realCbrt x := by
  have h1 : (realCbrt (-x)) ^ 3 = (-realCbrt x) ^ 3 := by
    rw [realCbrt_pow_three]; ring_nf; rw [realCbrt_pow_three]
  exact (Odd.strictMono_pow (by decide)).injective h1

/-- **A23 (depressed cubic exact real Cardano root):**
For ANY `A ≥ 0` and `B ∈ ℝ`, `z = cbrt(-B/2 + √Δ) + cbrt(-B/2 - √Δ)` with
`Δ = (B/2)² + (A/3)³ ≥ 0` is the **unique** real root of `z³ + A z + B = 0`. -/
theorem depressed_cubic_cardano {A B : ℝ} (hA : 0 ≤ A) :
    let Δ := (B / 2) ^ 2 + (A / 3) ^ 3
    let z := realCbrt (-B / 2 + Real.sqrt Δ) + realCbrt (-B / 2 - Real.sqrt Δ)
    0 ≤ Δ ∧ z ^ 3 + A * z + B = 0 ∧
    ∀ w : ℝ, w ^ 3 + A * w + B = 0 → w = z := by
  intro Δ z
  have hΔ : 0 ≤ Δ := add_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg hA (by norm_num)) 3)
  let α := realCbrt (-B / 2 + Real.sqrt Δ)
  let β := realCbrt (-B / 2 - Real.sqrt Δ)
  have hαβ : α * β = -(A / 3) := by
    rw [← realCbrt_mul]
    have hprod : (-B / 2 + Real.sqrt Δ) * (-B / 2 - Real.sqrt Δ) = -(A / 3) ^ 3 := by
      have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
      linear_combination -hsq
    rw [hprod, realCbrt_neg]
    have h3 : (realCbrt ((A / 3) ^ 3)) ^ 3 = (A / 3) ^ 3 := realCbrt_pow_three _
    rw [(Odd.strictMono_pow (by decide)).injective h3]
  have hroot : z ^ 3 + A * z + B = 0 := by
    change (α + β) ^ 3 + A * (α + β) + B = 0
    have hα3 : α ^ 3 = -B / 2 + Real.sqrt Δ := realCbrt_pow_three _
    have hβ3 : β ^ 3 = -B / 2 - Real.sqrt Δ := realCbrt_pow_three _
    linear_combination hα3 + hβ3 + 3 * (α + β) * hαβ
  have hmono : StrictMono (fun w : ℝ => w ^ 3 + A * w + B) := by
    intro w₁ w₂ hw
    have h1 : w₁ ^ 3 < w₂ ^ 3 := Odd.strictMono_pow (by decide) hw
    nlinarith
  exact ⟨hΔ, hroot, fun w hw => hmono.injective (hw.trans hroot.symm)⟩

/-- **A23 (zero-energy two-body algebraic inverse, `K = 0`):**
Exact Cardano solution `s` of `F(s) = R s + p s²/2 + μ s³/6 = Δt` and global uniqueness. -/
theorem zero_energy_cardano_solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ivp : TwoBodyIVP E) (hK : ivp.K = 0) (Δt : ℝ) :
    let A := 3 * ivp.hSq / ivp.mu ^ 2
    let B := 2 * ivp.p ^ 3 / ivp.mu ^ 3 - 6 * ivp.R * ivp.p / ivp.mu ^ 2 - 6 * Δt / ivp.mu
    let Δ := (B / 2) ^ 2 + (A / 3) ^ 3
    let s := realCbrt (-B / 2 + Real.sqrt Δ) + realCbrt (-B / 2 - Real.sqrt Δ) - ivp.p / ivp.mu
    ivp.candClock s = Δt ∧ ∀ s' : ℝ, ivp.candClock s' = Δt → s' = s := by
  intro A B Δ s
  have hmu : ivp.mu ≠ 0 := ivp.mu_ne_zero
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (by norm_num) ivp.hSq_nonneg) (sq_nonneg _)
  have hcard := depressed_cubic_cardano (B := B) hA
  have hF_eq : ∀ u : ℝ,
      6 * (ivp.candClock u - Δt) / ivp.mu =
        (u + ivp.p / ivp.mu) ^ 3 + A * (u + ivp.p / ivp.mu) + B := by
    intro u
    simp only [TwoBodyIVP.candClock, hK, univS_zero_left, univC_zero_left, univD_zero_left,
      A, B, TwoBodyIVP.hSq]
    field_simp [hmu]
    ring
  have hsol : ivp.candClock s = Δt := by
    have h1 := hF_eq s
    have hsp : s + ivp.p / ivp.mu =
        realCbrt (-B / 2 + Real.sqrt Δ) + realCbrt (-B / 2 - Real.sqrt Δ) := by
      simp only [s]; ring
    rw [hsp, hcard.2.1] at h1
    have : ivp.candClock s - Δt = 0 := by
      have := congrArg (· * (ivp.mu / 6)) h1
      field_simp [hmu] at this
      linarith
    linarith
  refine ⟨hsol, fun s' hs' => ?_⟩
  have h1 := hF_eq s'
  rw [hs', sub_self, mul_zero, zero_div] at h1
  have hw := hcard.2.2 (s' + ivp.p / ivp.mu) h1.symm
  simp only [s]; linarith

end ZeroEnergyA23

section ZeroEnergyLimitA24

/-- **A24 (joint continuity of universal entire series `univS, univC, univD` on `ℝ × ℝ`):**
No `1 / K` coordinate singularity occurs at `K = 0`. -/
theorem continuous_univ_series_joint (m : ℕ) :
    Continuous (fun q : ℝ × ℝ =>
      ∑' n : ℕ, q.1 ^ n * q.2 ^ (2 * n + m) / ((2 * n + m).factorial : ℝ)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨K₀, s₀⟩
  let M : ℝ := max 1 (max (|K₀| + 1) (|s₀| + 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  let U : Set (ℝ × ℝ) := {q | |q.1| < |K₀| + 1 ∧ |q.2| < |s₀| + 1}
  have hUo : IsOpen U :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hUmem : (K₀, s₀) ∈ U := ⟨by linarith, by linarith⟩
  have hsumB : Summable (fun n : ℕ => M ^ (3 * n + m) / ((2 * n + m).factorial : ℝ)) := by
    have hpow : ∀ n : ℕ, M ^ (3 * n + m) ≤ (M ^ 2) ^ (2 * n + m) := fun n => by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hM1 (by omega)
    have hbig : Summable (fun n : ℕ => (M ^ 2) ^ (2 * n + m) / ((2 * n + m).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (M ^ 2)).comp_injective fun a b h => by omega
    exact Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => div_le_div_of_nonneg_right (hpow n) (Nat.cast_nonneg _)) hbig
  have hcontOn : ContinuousOn
      (fun q : ℝ × ℝ => ∑' n : ℕ, q.1 ^ n * q.2 ^ (2 * n + m) / ((2 * n + m).factorial : ℝ)) U := by
    have h := continuous_tsum
      (f := fun n (q : U) => q.1.1 ^ n * q.1.2 ^ (2 * n + m) / ((2 * n + m).factorial : ℝ))
      (u := fun n => M ^ (3 * n + m) / ((2 * n + m).factorial : ℝ))
      (fun n => by fun_prop) hsumB fun n ⟨⟨K, s⟩, hK, hs⟩ => by
        have hfn : |((2 * n + m).factorial : ℝ)| = ((2 * n + m).factorial : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, hfn]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have hKM : |K| ≤ M := le_trans hK.le (le_trans (le_max_left _ _) (le_max_right _ _))
        have hsM : |s| ≤ M := le_trans hs.le (le_trans (le_max_right _ _) (le_max_right _ _))
        calc |K| ^ n * |s| ^ (2 * n + m)
            ≤ M ^ n * M ^ (2 * n + m) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hKM _)
                (pow_le_pow_left₀ (abs_nonneg _) hsM _)
                (pow_nonneg (abs_nonneg _) _) (pow_nonneg hM0 _)
          _ = M ^ (3 * n + m) := by rw [← pow_add]; congr 1; omega
    exact continuousOn_iff_continuous_domRestrict.mpr h
  exact hcontOn.continuousAt (hUo.mem_nhds hUmem)

theorem continuous_univS_joint : Continuous (fun q : ℝ × ℝ => univS q.1 q.2) :=
  continuous_univ_series_joint 1

theorem continuous_univC_joint : Continuous (fun q : ℝ × ℝ => univC q.1 q.2) :=
  continuous_univ_series_joint 2

theorem continuous_univD_joint : Continuous (fun q : ℝ × ℝ => univD q.1 q.2) :=
  continuous_univ_series_joint 3

/-- **A24 (explicit `K → 0` limits of `univS, univC, univD`):** -/
theorem tendsto_univ_K_zero (s : ℝ) :
    Tendsto (fun K : ℝ => univS K s) (𝓝 0) (𝓝 s) ∧
    Tendsto (fun K : ℝ => univC K s) (𝓝 0) (𝓝 (s ^ 2 / 2)) ∧
    Tendsto (fun K : ℝ => univD K s) (𝓝 0) (𝓝 (s ^ 3 / 6)) := by
  have h1 : Tendsto (fun K : ℝ => (K, s)) (𝓝 0) (𝓝 (0, s)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨?_, ?_, ?_⟩
  · have h := (continuous_univS_joint.continuousAt (x := (0, s))).tendsto.comp h1
    simpa only [Function.comp_def, univS_zero_left] using h
  · rw [← univC_zero_left s]
    exact (continuous_univC_joint.continuousAt (x := (0, s))).tendsto.comp h1
  · rw [← univD_zero_left s]
    exact (continuous_univD_joint.continuousAt (x := (0, s))).tendsto.comp h1

/-- **A24 (continuous implicit-root stability at `K = 0` near any collision-free point):**
For any `R, p, μ, s₀, Δt ∈ ℝ` solving the zero-energy clock equation `F(0, s₀) = Δt` with
`ϱ(0, s₀) = R + p s₀ + μ s₀² / 2 > 0`, and every `ε > 0`, there exist `0 < r ≤ ε` and `η > 0`
such that for all `|K| < η`, there is a **unique** root `s ∈ (s₀ - r, s₀ + r)` satisfying
`F(K, s) = Δt` and `ϱ(K, s) > 0`. In particular, a local implicit branch `s(K)` exists near
`K = 0` with `s(K) → s₀` as `K → 0`. -/
theorem zero_energy_clock_implicit_limit
    (R p mu s₀ Δt : ℝ)
    (hsol : R * s₀ + p * (s₀ ^ 2 / 2) + mu * (s₀ ^ 3 / 6) = Δt)
    (hreg : 0 < R + p * s₀ + mu * (s₀ ^ 2 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    let rho := fun K s => R + p * univS K s + (R * K + mu) * univC K s
    let F := fun K s => R * univS K s + p * univC K s + mu * univD K s
    ∃ r η : ℝ, 0 < r ∧ r ≤ ε ∧ 0 < η ∧ ∀ K : ℝ, |K| < η →
      ∃! s : ℝ, s ∈ Ioo (s₀ - r) (s₀ + r) ∧ F K s = Δt ∧ 0 < rho K s := by
  intro rho F
  have hrho_cont : Continuous (fun q : ℝ × ℝ => rho q.1 q.2) :=
    (continuous_const.add (continuous_const.mul continuous_univS_joint)).add
      (((continuous_const.mul continuous_fst).add continuous_const).mul continuous_univC_joint)
  have hF_cont : Continuous (fun q : ℝ × ℝ => F q.1 q.2) :=
    ((continuous_const.mul continuous_univS_joint).add
      (continuous_const.mul continuous_univC_joint)).add
      (continuous_const.mul continuous_univD_joint)
  have hrho0 : 0 < rho 0 s₀ := by
    simpa [rho, univS_zero_left, univC_zero_left] using hreg
  have hopen : IsOpen {q : ℝ × ℝ | 0 < rho q.1 q.2} := isOpen_lt continuous_const hrho_cont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (0, s₀) hrho0
  let r : ℝ := min ε (δ / 2)
  have hr : 0 < r := lt_min hε (half_pos hδ)
  have hr_le : r ≤ ε := min_le_left _ _
  have hrho_box : ∀ K s, |K| < δ / 2 → s ∈ Icc (s₀ - r) (s₀ + r) → 0 < rho K s := by
    intro K s hK hs
    refine hball (show dist (K, s) (0, s₀) < δ by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      constructor
      · linarith
      · rw [abs_lt]
        have hsr : r ≤ δ / 2 := min_le_right _ _
        constructor <;> linarith [hs.1, hs.2])
  have hFd : ∀ K s, HasDerivAt (F K) (rho K s) s := fun K s =>
    (((hasDerivAt_univS K s).const_mul R).add ((hasDerivAt_univC K s).const_mul p)).add
      ((hasDerivAt_univD K s).const_mul mu) |>.congr_deriv (by simp [rho]; ring)
  have hmono : ∀ K, |K| < δ / 2 → StrictMonoOn (F K) (Icc (s₀ - r) (s₀ + r)) := fun K hK =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hFd K s).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [(hFd K s).deriv]
        exact hrho_box K s hK (interior_subset hs))
  have hF0_eq : F 0 s₀ = Δt := by
    simpa [F, univS_zero_left, univC_zero_left, univD_zero_left] using hsol
  have hlo0 : F 0 (s₀ - r) < Δt := by
    rw [← hF0_eq]
    exact hmono 0 (by simp [hδ]) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hhi0 : Δt < F 0 (s₀ + r) := by
    rw [← hF0_eq]
    exact hmono 0 (by simp [hδ]) ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hcont_lo : Continuous (fun K => F K (s₀ - r)) :=
    hF_cont.comp (continuous_id.prodMk continuous_const)
  have hcont_hi : Continuous (fun K => F K (s₀ + r)) :=
    hF_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨η₁, hη₁, hball₁⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_lo continuous_const) 0 hlo0
  obtain ⟨η₂, hη₂, hball₂⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_hi) 0 hhi0
  refine ⟨r, min (δ / 2) (min η₁ η₂), hr, hr_le,
    lt_min (half_pos hδ) (lt_min hη₁ hη₂), fun K hK => ?_⟩
  have hKδ : |K| < δ / 2 := lt_of_lt_of_le hK (min_le_left _ _)
  have hK1 : F K (s₀ - r) < Δt := hball₁ (by
    show dist K 0 < η₁; rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hK (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hK2 : Δt < F K (s₀ + r) := hball₂ (by
    show dist K 0 < η₂; rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hK (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hcontK : ContinuousOn (F K) (Icc (s₀ - r) (s₀ + r)) :=
    fun s _ => (hFd K s).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc (by linarith) hcontK ⟨hK1.le, hK2.le⟩ with ⟨s, hs, hFs⟩
  have hs_open : s ∈ Ioo (s₀ - r) (s₀ + r) := by
    constructor
    · refine lt_of_le_of_ne hs.1 fun heq => ?_; rw [heq, hFs] at hK1; exact lt_irrefl _ hK1
    · refine lt_of_le_of_ne hs.2 fun heq => ?_; rw [← heq, hFs] at hK2; exact lt_irrefl _ hK2
  refine ⟨s, ⟨hs_open, hFs, hrho_box K s hKδ hs⟩, fun s' ⟨hs', hFs', _⟩ => ?_⟩
  exact (hmono K hKδ).injOn ⟨hs'.1.le, hs'.2.le⟩ hs (hFs'.trans hFs.symm)

/-- Rescaled entire Stumpff-type scalar power series `∑' n, z^n / (2n + m)!`. -/
noncomputable def stumpffSeries (m : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ n / ((2 * n + m).factorial : ℝ)

theorem univ_series_eq_stumpff (m : ℕ) (K s : ℝ) :
    (∑' n : ℕ, K ^ n * s ^ (2 * n + m) / ((2 * n + m).factorial : ℝ)) =
      s ^ m * stumpffSeries m (K * s ^ 2) := by
  rw [stumpffSeries, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_pow, ← pow_mul, pow_add]; ring

theorem analyticAt_stumpffSeries (m : ℕ) (z : ℝ) : AnalyticAt ℝ (stumpffSeries m) z := by
  let c : ℕ → ℝ := fun n => ((2 * n + m).factorial : ℝ)⁻¹
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r => ?_
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_pow_div_factorial (r : ℝ))
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (pow_nonneg r.coe_nonneg n)
      (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
  have hball : HasFPowerSeriesOnBall (stumpffSeries m) p 0 ⊤ := by
    refine ⟨hrad ▸ le_rfl, ENNReal.zero_lt_top, fun {y} _ => ?_⟩
    rw [zero_add]
    have hsum : HasSum (fun n : ℕ => c n • y ^ n) (stumpffSeries m y) := by
      have hsumm : Summable (fun n : ℕ => c n • y ^ n) := by
        refine Summable.of_norm_bounded (g := fun n => |y| ^ n / (n.factorial : ℝ))
          (Real.summable_pow_div_factorial |y|) fun n => ?_
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg y) n)
          (Nat.cast_pos.mpr (Nat.factorial_pos n))
          (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
      simpa only [stumpffSeries, c, smul_eq_mul, inv_mul_eq_div] using hsumm.hasSum
    exact hsum.congr_fun fun n => FormalMultilinearSeries.ofScalars_apply_eq c y n
  exact hball.analyticAt_of_mem (by simp)

/-- **A07 (joint real-analyticity `C^ω` on `ℝ × ℝ`):** `univS`, `univC`, `univD` are jointly
real-analytic everywhere on `ℝ × ℝ` (no `1 / K` singularity). -/
theorem analyticAt_univS_joint (q : ℝ × ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => univS p.1 p.2) q := by
  have hfun : (fun p : ℝ × ℝ => univS p.1 p.2) = fun p => p.2 ^ 1 * stumpffSeries 1 (p.1 * p.2 ^ 2) :=
    funext fun p => univ_series_eq_stumpff 1 p.1 p.2
  rw [hfun]
  have harg : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1 * p.2 ^ 2) q :=
    analyticAt_fst.mul (analyticAt_snd.pow 2)
  have hc : AnalyticAt ℝ (fun p : ℝ × ℝ => stumpffSeries 1 (p.1 * p.2 ^ 2)) q :=
    AnalyticAt.comp (f := fun p : ℝ × ℝ => p.1 * p.2 ^ 2) (g := stumpffSeries 1)
      (analyticAt_stumpffSeries 1 _) harg
  exact (analyticAt_snd.pow 1).mul hc

theorem analyticAt_univC_joint (q : ℝ × ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => univC p.1 p.2) q := by
  have hfun : (fun p : ℝ × ℝ => univC p.1 p.2) = fun p => p.2 ^ 2 * stumpffSeries 2 (p.1 * p.2 ^ 2) :=
    funext fun p => univ_series_eq_stumpff 2 p.1 p.2
  rw [hfun]
  have harg : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1 * p.2 ^ 2) q :=
    analyticAt_fst.mul (analyticAt_snd.pow 2)
  have hc : AnalyticAt ℝ (fun p : ℝ × ℝ => stumpffSeries 2 (p.1 * p.2 ^ 2)) q :=
    AnalyticAt.comp (f := fun p : ℝ × ℝ => p.1 * p.2 ^ 2) (g := stumpffSeries 2)
      (analyticAt_stumpffSeries 2 _) harg
  exact (analyticAt_snd.pow 2).mul hc

theorem analyticAt_univD_joint (q : ℝ × ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => univD p.1 p.2) q := by
  have hfun : (fun p : ℝ × ℝ => univD p.1 p.2) = fun p => p.2 ^ 3 * stumpffSeries 3 (p.1 * p.2 ^ 2) :=
    funext fun p => univ_series_eq_stumpff 3 p.1 p.2
  rw [hfun]
  have harg : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1 * p.2 ^ 2) q :=
    analyticAt_fst.mul (analyticAt_snd.pow 2)
  have hc : AnalyticAt ℝ (fun p : ℝ × ℝ => stumpffSeries 3 (p.1 * p.2 ^ 2)) q :=
    AnalyticAt.comp (f := fun p : ℝ × ℝ => p.1 * p.2 ^ 2) (g := stumpffSeries 3)
      (analyticAt_stumpffSeries 3 _) harg
  exact (analyticAt_snd.pow 3).mul hc

/-- **A15 (`C^ω` real-analyticity of `s(t) = invS t`):** At every collision-free instant
`t ∈ ivp.physDomain`, the Sundman clock inverse `invS` is real-analytic (`AnalyticAt ℝ`). -/
theorem analyticAt_invS {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ivp : TwoBodyIVP E) {t : ℝ} (ht : t ∈ ivp.physDomain) :
    AnalyticAt ℝ ivp.invS t := by
  let s := ivp.invS t
  have hs : s ∈ ivp.posDomain := ivp.invS_mem_posDomain ht
  have hts : ivp.timeMap s = t := ivp.timeMap_invS ht
  have hpair : AnalyticAt ℝ (fun u : ℝ => (ivp.K, u)) s := analyticAt_const.prod analyticAt_id
  have htm_an : AnalyticAt ℝ ivp.timeMap s := by
    change AnalyticAt ℝ (fun u => ivp.t₀ +
      (ivp.R * univS ivp.K u + ivp.p * univC ivp.K u + ivp.mu * univD ivp.K u)) s
    exact analyticAt_const.add
      (((analyticAt_const.mul ((analyticAt_univS_joint (ivp.K, s)).comp hpair)).add
        (analyticAt_const.mul ((analyticAt_univC_joint (ivp.K, s)).comp hpair))).add
        (analyticAt_const.mul ((analyticAt_univD_joint (ivp.K, s)).comp hpair)))
  have hderiv_ne : deriv ivp.timeMap s ≠ 0 := by
    rw [(ivp.hasDerivAt_timeMap s).deriv]
    exact (ivp.candRho_pos_of_mem hs).ne'
  have hloc_an := htm_an.analyticAt_localInverse hderiv_ne
  rw [hts] at hloc_an
  refine hloc_an.congr ?_
  have hev_left := htm_an.hasStrictDerivAt.eventually_left_inverse hderiv_ne
  have hev_inv := (ivp.continuousAt_invS ht).eventually hev_left
  filter_upwards [ivp.isOpen_physDomain.mem_nhds ht, hev_inv] with τ hτ hlinv
  rw [ivp.timeMap_invS hτ] at hlinv
  exact hlinv

/-- **Main Theorem A (`C^ω` real-analyticity of `r(t), v(t), a(t)`):**
At every collision-free instant `t ∈ ivp.physDomain`, the exact physical trajectory
`physR`, `physV`, and `physA` are all real-analytic (`AnalyticAt ℝ`). -/
theorem analyticAt_physR_physV_physA {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ivp : TwoBodyIVP E) {t : ℝ} (ht : t ∈ ivp.physDomain) :
    AnalyticAt ℝ ivp.physR t ∧ AnalyticAt ℝ ivp.physV t ∧ AnalyticAt ℝ ivp.physA t := by
  have hs_an : AnalyticAt ℝ ivp.invS t := analyticAt_invS ivp ht
  have hpair : AnalyticAt ℝ (fun τ : ℝ => (ivp.K, ivp.invS τ)) t := analyticAt_const.prod hs_an
  have hS_an : AnalyticAt ℝ (fun τ => univS ivp.K (ivp.invS τ)) t :=
    AnalyticAt.comp (f := fun τ : ℝ => (ivp.K, ivp.invS τ)) (g := fun q : ℝ × ℝ => univS q.1 q.2)
      (analyticAt_univS_joint (ivp.K, ivp.invS t)) hpair
  have hC_an : AnalyticAt ℝ (fun τ => univC ivp.K (ivp.invS τ)) t :=
    AnalyticAt.comp (f := fun τ : ℝ => (ivp.K, ivp.invS τ)) (g := fun q : ℝ × ℝ => univC q.1 q.2)
      (analyticAt_univC_joint (ivp.K, ivp.invS t)) hpair
  have hρ_an : AnalyticAt ℝ (fun τ => ivp.candRho (ivp.invS τ)) t :=
    (analyticAt_const.add (analyticAt_const.mul hS_an)).add (analyticAt_const.mul hC_an)
  have hρ0 : ivp.candRho (ivp.invS t) ≠ 0 :=
    (ivp.candRho_pos_of_mem (ivp.invS_mem_posDomain ht)).ne'
  have hr_an : AnalyticAt ℝ ivp.physR t := by
    change AnalyticAt ℝ (fun τ =>
      (1 - ivp.mu * univC ivp.K (ivp.invS τ) / ivp.R) • ivp.r₀ +
      (ivp.R * univS ivp.K (ivp.invS τ) + ivp.p * univC ivp.K (ivp.invS τ)) • ivp.v₀) t
    exact ((analyticAt_const.sub ((analyticAt_const.mul hC_an).div analyticAt_const ivp.R_ne_zero)).smul
      analyticAt_const).add
      (((analyticAt_const.mul hS_an).add (analyticAt_const.mul hC_an)).smul analyticAt_const)
  have hv_an : AnalyticAt ℝ ivp.physV t := by
    have haux : AnalyticAt ℝ (fun τ =>
        ivp.v₀ - (ivp.mu / ivp.candRho (ivp.invS τ)) •
          ((univS ivp.K (ivp.invS τ) / ivp.R) • ivp.r₀ + univC ivp.K (ivp.invS τ) • ivp.v₀)) t :=
      analyticAt_const.sub
        ((analyticAt_const.div hρ_an hρ0).smul
          (((hS_an.div analyticAt_const ivp.R_ne_zero).smul analyticAt_const).add
            (hC_an.smul analyticAt_const)))
    refine haux.congr ?_
    filter_upwards [ivp.isOpen_physDomain.mem_nhds ht] with τ hτ
    simp only [TwoBodyIVP.physV, ivp.norm_physR hτ]
  have ha_an : AnalyticAt ℝ ivp.physA t := by
    have haux : AnalyticAt ℝ (fun τ => (-ivp.mu / ivp.candRho (ivp.invS τ) ^ 3) • ivp.physR τ) t :=
      (analyticAt_const.div (hρ_an.pow 3) (pow_ne_zero 3 hρ0)).smul hr_an
    refine haux.congr ?_
    filter_upwards [ivp.isOpen_physDomain.mem_nhds ht] with τ hτ
    simp only [TwoBodyIVP.physA, ivp.norm_physR hτ]
  exact ⟨hr_an, hv_an, ha_an⟩

/-- **A24 (full bivariate real-analytic implicit function theorem at `K = 0`):**
Near any collision-free zero-energy root `(0, s₀)` satisfying `F(0, s₀) = Δt` and
`ϱ(0, s₀) > 0`, there exists a **jointly real-analytic** local implicit branch
`s : ℝ × ℝ → ℝ` (`AnalyticAt ℝ s (0, Δt)`) such that `s (0, Δt) = s₀` and
`F(K, s(K, Δt')) = Δt'` with `ϱ(K, s(K, Δt')) > 0` for all `(K, Δt')` near `(0, Δt)`.
Confirms that the `1 / K` denominators near `K = 0` are purely removable coordinate artifacts. -/
theorem zero_energy_clock_analytic_implicit
    (R p mu s₀ Δt : ℝ)
    (hsol : R * s₀ + p * (s₀ ^ 2 / 2) + mu * (s₀ ^ 3 / 6) = Δt)
    (hreg : 0 < R + p * s₀ + mu * (s₀ ^ 2 / 2)) :
    let rho : ℝ → ℝ → ℝ := fun K s => R + p * univS K s + (R * K + mu) * univC K s
    let F : ℝ → ℝ → ℝ := fun K s => R * univS K s + p * univC K s + mu * univD K s
    ∃ s : ℝ × ℝ → ℝ,
      AnalyticAt ℝ s (0, Δt) ∧
      s (0, Δt) = s₀ ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (0, Δt), F q.1 (s q) = q.2 ∧ 0 < rho q.1 (s q) := by
  intro rho F
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, F q.1 q.2)
  have hF_an : AnalyticAt ℝ (fun q : ℝ × ℝ => F q.1 q.2) (0, s₀) :=
    ((analyticAt_const.mul (analyticAt_univS_joint (0, s₀))).add
      (analyticAt_const.mul (analyticAt_univC_joint (0, s₀)))).add
      (analyticAt_const.mul (analyticAt_univD_joint (0, s₀)))
  have hΦ_an : AnalyticAt ℝ Φ (0, s₀) := analyticAt_fst.prod hF_an
  have hΦ0 : Φ (0, s₀) = (0, Δt) := by
    ext
    · rfl
    · simpa [Φ, F, univS_zero_left, univC_zero_left, univD_zero_left] using hsol
  have hF_fd := hF_an.hasStrictFDerivAt
  let α : ℝ := fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) (0, s₀) (1, 0)
  let β : ℝ := rho 0 s₀
  have hβ_pos : 0 < β := by simpa [β, rho, univS_zero_left, univC_zero_left] using hreg
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hFs : fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) (0, s₀) (0, 1) = β := by
    have hcomp : HasDerivAt (fun u : ℝ => F 0 u)
        (fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) (0, s₀) (0, 1)) s₀ :=
      hF_fd.hasFDerivAt.comp_hasDerivAt s₀ ((hasDerivAt_const s₀ (0 : ℝ)).prodMk (hasDerivAt_id s₀))
    have hdir : HasDerivAt (fun u : ℝ => F 0 u) β s₀ :=
      (((hasDerivAt_univS 0 s₀).const_mul R).add ((hasDerivAt_univC 0 s₀).const_mul p)).add
        ((hasDerivAt_univD 0 s₀).const_mul mu) |>.congr_deriv (by simp [β, rho])
    exact hcomp.unique hdir
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun v => (v.1, α * v.1 + β * v.2)
      invFun := fun w => (w.1, (w.2 - α * w.1) / β)
      map_add' := fun u v => by ext; rfl; dsimp; ring
      map_smul' := fun c v => by ext; rfl; dsimp; ring
      left_inv := fun ⟨u, v⟩ => by ext; rfl; dsimp; field_simp [hβ_ne]; ring
      right_inv := fun ⟨u, w⟩ => by ext; rfl; dsimp; field_simp [hβ_ne]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hfderiv_eq : fderiv ℝ Φ (0, s₀) = e.toContinuousLinearMap := by
    have hΦ_fd : HasFDerivAt Φ (ContinuousLinearMap.fst ℝ ℝ ℝ |>.prod
        (fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) (0, s₀))) (0, s₀) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk hF_fd.hasFDerivAt
    rw [hΦ_fd.fderiv]
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    ext
    · rfl
    · have hdecomp : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      change (fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) (0, s₀)) (u, v) = α * u + β * v
      rw [hdecomp, map_add, map_smul, map_smul, hFs]
      simp only [α, smul_eq_mul]; ring
  have hstrict : HasStrictFDerivAt Φ e.toContinuousLinearMap (0, s₀) := by
    rw [← hfderiv_eq]; exact hΦ_an.hasStrictFDerivAt
  let H := hstrict.toOpenPartialHomeomorph Φ
  have hmem_src : (0, s₀) ∈ H.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hsymm_an : AnalyticAt ℝ H.symm (0, Δt) := by
    rcases hΦ_an with ⟨p, hp⟩
    have h1 : (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)) (p 1) = e.toContinuousLinearMap :=
      hp.hasFDerivAt.unique hstrict.hasFDerivAt
    have hp1 : p 1 =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm e.toContinuousLinearMap := by
      rw [← h1]
      exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm_apply_apply (p 1)).symm
    have hser := H.hasFPowerSeriesAt_symm hmem_src hp hp1
    have hH0 : H (0, s₀) = (0, Δt) := hΦ0
    rw [hH0] at hser
    exact hser.analyticAt
  have hsymm0 : H.symm (0, Δt) = (0, s₀) := by
    rw [← hΦ0]
    exact H.left_inv hmem_src
  refine ⟨fun q => (H.symm q).2, analyticAt_snd.comp hsymm_an, by simp [hsymm0], ?_⟩
  have hrho_cont : Continuous (fun q : ℝ × ℝ => rho q.1 q.2) :=
    (continuous_const.add (continuous_const.mul continuous_univS_joint)).add
      (((continuous_const.mul continuous_fst).add continuous_const).mul continuous_univC_joint)
  have hmem_tgt : (0, Δt) ∈ H.target := by
    rw [← hΦ0]; exact H.map_source hmem_src
  have hrho_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, Δt), 0 < rho (H.symm q).1 (H.symm q).2 := by
    have hcont_comp : ContinuousAt (fun q : ℝ × ℝ => rho (H.symm q).1 (H.symm q).2) (0, Δt) :=
      hrho_cont.continuousAt.comp hsymm_an.continuousAt
    exact hcont_comp.eventually (isOpen_Ioi.mem_nhds (by simpa [hsymm0] using hβ_pos))
  filter_upwards [H.open_target.mem_nhds hmem_tgt, hrho_ev] with q hq hposq
  have hrinv : Φ (H.symm q) = q := H.right_inv hq
  have hfst : (H.symm q).1 = q.1 := by simpa [Φ] using congrArg Prod.fst hrinv
  have hsnd : F (H.symm q).1 (H.symm q).2 = q.2 := by simpa [Φ] using congrArg Prod.snd hrinv
  rw [hfst] at hsnd hposq
  exact ⟨hsnd, hposq⟩

end ZeroEnergyLimitA24

section RadialInvariantAndGlobalA26A27

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A26 (radial invariant):** `(ϱ'(s))² + h² = K ϱ(s)² + 2 μ ϱ(s)` for ALL `s ∈ ℝ`. -/
theorem radial_invariant (ivp : TwoBodyIVP E) (s : ℝ) :
    ivp.candRho' s ^ 2 + ivp.hSq = ivp.K * ivp.candRho s ^ 2 + 2 * ivp.mu * ivp.candRho s := by
  let g : ℝ → ℝ := fun τ =>
    ivp.candRho' τ ^ 2 - ivp.K * ivp.candRho τ ^ 2 - 2 * ivp.mu * ivp.candRho τ
  have hg : ∀ τ : ℝ, HasDerivAt g 0 τ := fun τ => by
    have h1 := (ivp.hasDerivAt_candRho' τ).pow 2
    have h2 := ((ivp.hasDerivAt_candRho τ).pow 2).const_mul ivp.K
    have h3 := (ivp.hasDerivAt_candRho τ).const_mul (2 * ivp.mu)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun τ => (hg τ).differentiableAt)
    (fun τ => (hg τ).deriv) s 0
  have hg0 : g 0 = -ivp.hSq := by
    simp only [g, TwoBodyIVP.candRho'_zero, TwoBodyIVP.candRho_zero, TwoBodyIVP.hSq]; ring
  linarith [hconst.trans hg0]

/-- **A27 (global collision-free theorem when `h² > 0`):**
There exists an explicit `δ > 0` such that `ϱ(s) ≥ δ` for ALL `s ∈ ℝ`; hence
`posDomain = univ`, `physDomain = univ`, and `timeMap : ℝ → ℝ` is a strictly increasing
bijection onto all of `ℝ`. -/
theorem global_collision_free_of_hSq_pos (ivp : TwoBodyIVP E) (hh : 0 < ivp.hSq) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, δ ≤ ivp.candRho s) ∧
    ivp.posDomain = Set.univ ∧
    ivp.physDomain = Set.univ ∧
    Function.Bijective ivp.timeMap := by
  have hne0 : ∀ s : ℝ, ivp.candRho s ≠ 0 := by
    intro s hs0
    have hinv := radial_invariant ivp s
    rw [hs0] at hinv
    nlinarith [sq_nonneg (ivp.candRho' s)]
  have hpos : ∀ s : ℝ, 0 < ivp.candRho s := by
    intro s
    by_contra hle
    have hlt : ivp.candRho s < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne0 s)
    rcases le_or_gt 0 s with hs | hs
    · have := intermediate_value_Icc' hs ivp.continuous_candRho.continuousOn
        ⟨hlt.le, by rw [TwoBodyIVP.candRho_zero]; exact ivp.R_pos.le⟩
      rcases this with ⟨c, _, hc⟩
      exact hne0 c hc
    · have := intermediate_value_Icc hs.le ivp.continuous_candRho.continuousOn
        ⟨hlt.le, by rw [TwoBodyIVP.candRho_zero]; exact ivp.R_pos.le⟩
      rcases this with ⟨c, _, hc⟩
      exact hne0 c hc
  let δ : ℝ := min 1 (ivp.hSq / (2 * (|ivp.K| + 2 * ivp.mu)))
  have hden_pos : 0 < 2 * (|ivp.K| + 2 * ivp.mu) := by
    have := abs_nonneg ivp.K; have := ivp.hmu; linarith
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hh hden_pos)
  have hδ_le : ∀ s : ℝ, δ ≤ ivp.candRho s := by
    intro s
    by_contra hlt
    have hρlt : ivp.candRho s < δ := not_le.mp hlt
    have hρ1 : ivp.candRho s ≤ 1 := le_trans hρlt.le (min_le_left _ _)
    have hρ0 : 0 ≤ ivp.candRho s := (hpos s).le
    have hρ2 : ivp.candRho s ^ 2 ≤ ivp.candRho s := by nlinarith
    have hinv := radial_invariant ivp s
    have hK_le : ivp.K * ivp.candRho s ^ 2 ≤ |ivp.K| * ivp.candRho s ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self ivp.K) (sq_nonneg _)
    have hbound : ivp.hSq ≤ (|ivp.K| + 2 * ivp.mu) * ivp.candRho s := by
      nlinarith [sq_nonneg (ivp.candRho' s), abs_nonneg ivp.K]
    have hstrict : (|ivp.K| + 2 * ivp.mu) * ivp.candRho s <
        (|ivp.K| + 2 * ivp.mu) * δ :=
      mul_lt_mul_of_pos_left hρlt (by linarith [abs_nonneg ivp.K, ivp.hmu])
    have hhalf : (|ivp.K| + 2 * ivp.mu) * δ ≤ ivp.hSq / 2 := by
      have hδ2 : δ ≤ ivp.hSq / (2 * (|ivp.K| + 2 * ivp.mu)) := min_le_right _ _
      have hposK : 0 < |ivp.K| + 2 * ivp.mu := by linarith [abs_nonneg ivp.K, ivp.hmu]
      calc (|ivp.K| + 2 * ivp.mu) * δ
          ≤ (|ivp.K| + 2 * ivp.mu) * (ivp.hSq / (2 * (|ivp.K| + 2 * ivp.mu))) :=
            mul_le_mul_of_nonneg_left hδ2 hposK.le
        _ = ivp.hSq / 2 := by field_simp [hposK.ne']
    linarith
  have hposDom : ivp.posDomain = Set.univ := by
    apply eq_univ_of_forall; intro s
    exact isPreconnected_univ.subset_connectedComponentIn (mem_univ 0)
      (fun u _ => hpos u) (mem_univ s)
  -- Linear growth `timeMap s - t₀ ≥ δ s` (for `s ≥ 0`) and `≤ δ s` (for `s ≤ 0`).
  have hmono_diff : Monotone (fun s : ℝ => ivp.candClock s - δ * s) := by
    apply monotone_of_deriv_nonneg
    · exact fun s => ((ivp.hasDerivAt_candClock s).sub
        (by simpa using (hasDerivAt_id s).const_mul δ)).differentiableAt
    · intro s
      have hd : HasDerivAt (fun τ => ivp.candClock τ - δ * τ) (ivp.candRho s - δ) s :=
        (ivp.hasDerivAt_candClock s).sub (by simpa using (hasDerivAt_id s).const_mul δ)
      rw [hd.deriv]; linarith [hδ_le s]
  have hsurj : Function.Surjective ivp.timeMap := by
    intro t
    let M : ℝ := |t - ivp.t₀| / δ + 1
    have hM : 0 < M := by positivity
    have hhi : t ≤ ivp.timeMap M := by
      have := hmono_diff hM.le
      simp only [TwoBodyIVP.candClock_zero, mul_zero, sub_zero] at this
      have hδM : δ * M = |t - ivp.t₀| + δ := by simp only [M]; field_simp [hδ_pos.ne']
      simp only [TwoBodyIVP.timeMap]
      linarith [le_abs_self (t - ivp.t₀)]
    have hlo : ivp.timeMap (-M) ≤ t := by
      have := hmono_diff (neg_nonpos.mpr hM.le)
      simp only [TwoBodyIVP.candClock_zero, mul_zero, sub_zero] at this
      have hδM : δ * (-M) = -(|t - ivp.t₀| + δ) := by simp only [M]; field_simp [hδ_pos.ne']
      simp only [TwoBodyIVP.timeMap]
      linarith [neg_abs_le (t - ivp.t₀)]
    have hcont : ContinuousOn ivp.timeMap (Icc (-M) M) :=
      fun s _ => (ivp.hasDerivAt_timeMap s).continuousAt.continuousWithinAt
    rcases intermediate_value_Icc (by linarith) hcont ⟨hlo, hhi⟩ with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  have hphysDom : ivp.physDomain = Set.univ := by
    rw [TwoBodyIVP.physDomain, hposDom, Set.image_univ, hsurj.range_eq]
  have hinj : Function.Injective ivp.timeMap := by
    intro s₁ s₂ h
    exact ivp.strictMonoOn_timeMap.injOn (by rw [hposDom]; trivial) (by rw [hposDom]; trivial) h
  exact ⟨⟨δ, hδ_pos, hδ_le⟩, hposDom, hphysDom, hinj, hsurj⟩

end RadialInvariantAndGlobalA26A27

section CircularOrbitA25

/-- **A25 (circular orbit elementary exception, `e² = 0 ↔ p = 0 ∧ R K + μ = 0`):**
`ϱ(s) = R` identically, `posDomain = physDomain = univ`, `invS(t) = (t - t₀) / R`, and
`r(t) = cos(ω (t - t₀)) • r₀ + (sin(ω (t - t₀)) / ω) • v₀` with `ω = √(μ / R³)`. -/
theorem circular_orbit_exact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ivp : TwoBodyIVP E) (he0 : ivp.eccSq = 0) :
    let ω := Real.sqrt (ivp.mu / ivp.R ^ 3)
    (∀ s : ℝ, ivp.candRho s = ivp.R) ∧
    ivp.posDomain = Set.univ ∧
    ivp.physDomain = Set.univ ∧
    (∀ t : ℝ, ivp.invS t = (t - ivp.t₀) / ivp.R) ∧
    (∀ t : ℝ, ivp.physR t =
      Real.cos (ω * (t - ivp.t₀)) • ivp.r₀ +
      (Real.sin (ω * (t - ivp.t₀)) / ω) • ivp.v₀) := by
  intro ω
  obtain ⟨hp, hRK⟩ := ivp.eccSq_eq_zero_iff.mp he0
  have hKeq : ivp.K = -ivp.mu / ivp.R := by
    field_simp [ivp.R_ne_zero]; linarith
  have hKneg : ivp.K < 0 := by
    rw [hKeq]; exact div_neg_of_neg_of_pos (neg_neg_of_pos ivp.hmu) ivp.R_pos
  have hnegK : -ivp.K = ivp.mu / ivp.R := by rw [hKeq]; ring
  have hρ : ∀ s : ℝ, ivp.candRho s = ivp.R := fun s => by
    simp [TwoBodyIVP.candRho, hp, hRK]
  have hposDom : ivp.posDomain = Set.univ :=
    eq_univ_of_forall fun s =>
      isPreconnected_univ.subset_connectedComponentIn (mem_univ 0)
        (fun u _ => by show 0 < ivp.candRho u; rw [hρ u]; exact ivp.R_pos) (mem_univ s)
  have hF : ∀ s : ℝ, ivp.candClock s = ivp.R * s := fun s => by
    have hd : ∀ τ : ℝ, HasDerivAt (fun u => ivp.candClock u - ivp.R * u) 0 τ := fun τ => by
      have h := (ivp.hasDerivAt_candClock τ).sub
        (by simpa using (hasDerivAt_id τ).const_mul ivp.R)
      rwa [hρ τ, sub_self] at h
    have hc := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt)
      (fun τ => (hd τ).deriv) s 0
    simp only [TwoBodyIVP.candClock_zero, mul_zero, sub_zero] at hc
    linarith
  have hphysDom : ivp.physDomain = Set.univ := by
    apply eq_univ_of_forall; intro t
    refine ⟨(t - ivp.t₀) / ivp.R, by rw [hposDom]; trivial, ?_⟩
    simp only [TwoBodyIVP.timeMap, hF]
    field_simp [ivp.R_ne_zero]; ring
  have hinvS : ∀ t : ℝ, ivp.invS t = (t - ivp.t₀) / ivp.R := fun t => by
    have ht : ivp.timeMap ((t - ivp.t₀) / ivp.R) = t := by
      simp only [TwoBodyIVP.timeMap, hF]; field_simp [ivp.R_ne_zero]; ring
    conv_lhs => rw [← ht]
    exact ivp.invS_timeMap (by rw [hposDom]; trivial)
  have hωR : Real.sqrt (-ivp.K) = ω * ivp.R := by
    have hpos1 : 0 ≤ Real.sqrt (-ivp.K) := Real.sqrt_nonneg _
    have hpos2 : 0 ≤ ω * ivp.R := mul_nonneg (Real.sqrt_nonneg _) ivp.R_pos.le
    have hsq : Real.sqrt (-ivp.K) ^ 2 = (ω * ivp.R) ^ 2 := by
      rw [Real.sq_sqrt (neg_pos.mpr hKneg).le, mul_pow,
        Real.sq_sqrt (div_nonneg ivp.hmu.le (pow_nonneg ivp.R_pos.le 3)), hnegK]
      field_simp [ivp.R_ne_zero]
    nlinarith
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (div_pos ivp.hmu (pow_pos ivp.R_pos 3))
  refine ⟨hρ, hposDom, hphysDom, hinvS, fun t => ?_⟩
  simp only [TwoBodyIVP.physR, TwoBodyIVP.candQ, hinvS, hp, zero_mul, add_zero,
    univS_of_neg hKneg, univC_of_neg hKneg]
  have harg : Real.sqrt (-ivp.K) * ((t - ivp.t₀) / ivp.R) = ω * (t - ivp.t₀) := by
    rw [hωR]; field_simp [ivp.R_ne_zero]
  rw [harg, hωR, hnegK]
  congr 1
  · congr 1; field_simp [ivp.R_ne_zero, ivp.mu_ne_zero]; ring
  · congr 1; field_simp [ivp.R_ne_zero, hωpos.ne']

end CircularOrbitA25

section CollisionAsymptoticA28

/-- **A28 (local collision behavior when `h² = 0` and `ϱ(s_c) = 0`):**
Proves `ϱ'(s_c) = 0`, `ϱ''(s_c) = μ`, the exact Taylor representations
`ϱ(s_c + δ) = μ C_K(δ)` and `F(s_c + δ) - F(s_c) = μ D_K(δ)`, and the exact
physical-time collision asymptotic
`ϱ(s_c + δ) / |F(s_c + δ) - F(s_c)|^(2/3) → (9 μ / 2)^(1/3)` as `δ → 0` (`δ ≠ 0`). -/
theorem collision_local_asymptotic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ivp : TwoBodyIVP E) {s_c : ℝ} (hcoll : ivp.candRho s_c = 0) :
    ivp.hSq = 0 ∧
    ivp.candRho' s_c = 0 ∧
    (∀ δ : ℝ, ivp.candRho (s_c + δ) = ivp.mu * univC ivp.K δ) ∧
    (∀ δ : ℝ, ivp.candClock (s_c + δ) - ivp.candClock s_c = ivp.mu * univD ivp.K δ) ∧
    Tendsto (fun δ : ℝ =>
      ivp.candRho (s_c + δ) / |ivp.candClock (s_c + δ) - ivp.candClock s_c| ^ ((2 : ℝ) / 3))
      (𝓝[≠] 0) (𝓝 ((9 * ivp.mu / 2) ^ ((1 : ℝ) / 3))) := by
  have hinv := radial_invariant ivp s_c
  rw [hcoll] at hinv
  have hhsq0 : ivp.hSq = 0 := by nlinarith [ivp.hSq_nonneg, sq_nonneg (ivp.candRho' s_c)]
  have hρ'0 : ivp.candRho' s_c = 0 := by
    have : ivp.candRho' s_c ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp this
  -- Exact shifted identity `ϱ(s_c + δ) = μ C_K(δ)` via Green-function uniqueness!
  have hρ_shift : ∀ δ : ℝ, ivp.candRho (s_c + δ) = ivp.mu * univC ivp.K δ := by
    have h := eq_zero_of_second_deriv_eq_smul isOpen_univ convex_univ (mem_univ 0)
      (y := fun δ => ivp.candRho (s_c + δ) - ivp.mu * univC ivp.K δ)
      (y' := fun δ => ivp.candRho' (s_c + δ) - ivp.mu * univS ivp.K δ)
      (K := ivp.K)
      (fun δ _ => by
        have h1 := (ivp.hasDerivAt_candRho (s_c + δ)).comp δ ((hasDerivAt_id δ).const_add s_c)
        have h2 := (hasDerivAt_univC ivp.K δ).const_mul ivp.mu
        exact (h1.sub h2).congr_deriv (by simp))
      (fun δ _ => by
        have h1 := (ivp.hasDerivAt_candRho' (s_c + δ)).comp δ ((hasDerivAt_id δ).const_add s_c)
        have h2 := (hasDerivAt_univS ivp.K δ).const_mul ivp.mu
        exact (h1.sub h2).congr_deriv (by simp only [smul_eq_mul]; ring))
      (by simp [hcoll])
      (by simp [hρ'0])
    exact fun δ => sub_eq_zero.mp (h δ (mem_univ δ))
  -- Exact shifted clock identity `F(s_c + δ) - F(s_c) = μ D_K(δ)`!
  have hF_shift : ∀ δ : ℝ, ivp.candClock (s_c + δ) - ivp.candClock s_c = ivp.mu * univD ivp.K δ := by
    intro δ
    have hd : ∀ τ : ℝ, HasDerivAt
        (fun u => ivp.candClock (s_c + u) - ivp.candClock s_c - ivp.mu * univD ivp.K u) 0 τ :=
      fun τ => by
        have h1 := (ivp.hasDerivAt_candClock (s_c + τ)).comp τ ((hasDerivAt_id τ).const_add s_c)
        have h2 := (hasDerivAt_univD ivp.K τ).const_mul ivp.mu
        exact ((h1.sub (hasDerivAt_const τ (ivp.candClock s_c))).sub h2).congr_deriv (by
          simp [hρ_shift τ])
    have hc := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt)
      (fun τ => (hd τ).deriv) δ 0
    simp only [add_zero, sub_self, univD_zero_right, mul_zero] at hc
    linarith
  -- Compute limits `C_K(δ) / δ² → 1/2` and `D_K(δ) / δ³ → 1/6` as `δ → 0` (`δ ≠ 0`).
  have hClim : Tendsto (fun δ : ℝ => univC ivp.K δ / δ ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
    have hsplit : ∀ δ : ℝ, δ ≠ 0 → univC ivp.K δ / δ ^ 2 =
        1 / 2 + δ ^ 2 * (∑' n : ℕ, ivp.K ^ (n + 1) * δ ^ (2 * n) /
          ((2 * (n + 1) + 2).factorial : ℝ)) := by
      intro δ hδ
      have hs := summable_univ_term_real 2 ivp.K δ
      rw [univC, hs.tsum_eq_zero_add]
      simp only [pow_zero, one_mul, mul_zero, zero_add, Nat.factorial_two, Nat.cast_ofNat]
      have hfac : (∑' n : ℕ, ivp.K ^ (n + 1) * δ ^ (2 * (n + 1) + 2) /
            ((2 * (n + 1) + 2).factorial : ℝ)) =
          δ ^ 4 * (∑' n : ℕ, ivp.K ^ (n + 1) * δ ^ (2 * n) /
            ((2 * (n + 1) + 2).factorial : ℝ)) := by
        rw [← tsum_mul_left]; congr 1; ext n
        have : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
        rw [this, pow_add]; ring
      rw [hfac]; field_simp [hδ]
    -- Bound tail uniformly on `|δ| ≤ 1`.
    let B : ℝ := ∑' n : ℕ, (max 1 |ivp.K|) ^ (2 * (n + 1) + 2) / ((2 * (n + 1) + 2).factorial : ℝ)
    have hBsum : Summable (fun n : ℕ =>
        (max 1 |ivp.K|) ^ (2 * (n + 1) + 2) / ((2 * (n + 1) + 2).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (max 1 |ivp.K|)).comp_injective fun a b h => by omega
    have htail_bound : ∀ᶠ δ : ℝ in 𝓝[≠] 0,
        |univC ivp.K δ / δ ^ 2 - 1 / 2| ≤ δ ^ 2 * B := by
      have hcb : {δ : ℝ | |δ| ≤ 1} ∈ 𝓝 (0 : ℝ) := by
        simpa [Metric.closedBall, Real.dist_eq] using Metric.closedBall_mem_nhds (0 : ℝ) one_pos
      have hmem : {δ : ℝ | |δ| ≤ 1 ∧ δ ≠ 0} ∈ 𝓝[≠] 0 :=
        Filter.inter_mem (nhdsWithin_le_nhds hcb) self_mem_nhdsWithin
      filter_upwards [hmem] with δ ⟨hδ1, hδ0⟩
      rw [hsplit δ hδ0, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg δ)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
      have hnorm : ∀ n : ℕ,
          ‖ivp.K ^ (n + 1) * δ ^ (2 * n) / ((2 * (n + 1) + 2).factorial : ℝ)‖ ≤
            (max 1 |ivp.K|) ^ (2 * (n + 1) + 2) / ((2 * (n + 1) + 2).factorial : ℝ) := fun n => by
        have hfn : |((2 * (n + 1) + 2).factorial : ℝ)| = ((2 * (n + 1) + 2).factorial : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, hfn]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 : |ivp.K| ^ (n + 1) ≤ (max 1 |ivp.K|) ^ (2 * (n + 1) + 2) :=
          le_trans (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
            (pow_le_pow_right₀ (le_max_left _ _) (by omega))
        have h2 : |δ| ^ (2 * n) ≤ 1 := pow_le_one₀ (abs_nonneg _) hδ1
        exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) h2).trans h1
      have hsum : Summable (fun n : ℕ =>
          ivp.K ^ (n + 1) * δ ^ (2 * n) / ((2 * (n + 1) + 2).factorial : ℝ)) :=
        hBsum.of_norm_bounded hnorm
      simpa [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hsum.norm).trans
        (Summable.tsum_le_tsum hnorm hsum.norm hBsum)
    have hzero : Tendsto (fun δ : ℝ => δ ^ 2 * B) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun δ : ℝ => δ ^ 2 * B) (𝓝 0) (𝓝 (0 ^ 2 * B)) :=
        ((continuous_pow 2).mul continuous_const).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa [Real.norm_eq_abs] using htail_bound) hzero)
  have hDlim : Tendsto (fun δ : ℝ => univD ivp.K δ / δ ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6 : ℝ)) := by
    have hsplit : ∀ δ : ℝ, δ ≠ 0 → univD ivp.K δ / δ ^ 3 =
        1 / 6 + δ ^ 2 * (∑' n : ℕ, ivp.K ^ (n + 1) * δ ^ (2 * n) /
          ((2 * (n + 1) + 3).factorial : ℝ)) := by
      intro δ hδ
      have hs := summable_univ_term_real 3 ivp.K δ
      rw [univD, hs.tsum_eq_zero_add]
      have hf3 : ((2 * 0 + 3).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [pow_zero, one_mul, hf3]
      have hfac : (∑' n : ℕ, ivp.K ^ (n + 1) * δ ^ (2 * (n + 1) + 3) /
            ((2 * (n + 1) + 3).factorial : ℝ)) =
          δ ^ 5 * (∑' n : ℕ, ivp.K ^ (n + 1) * δ ^ (2 * n) /
            ((2 * (n + 1) + 3).factorial : ℝ)) := by
        rw [← tsum_mul_left]; congr 1; ext n
        have : 2 * (n + 1) + 3 = 2 * n + 5 := by omega
        rw [this, pow_add]; ring
      rw [hfac]; simp only [mul_zero, zero_add]; field_simp [hδ]
    let B : ℝ := ∑' n : ℕ, (max 1 |ivp.K|) ^ (2 * (n + 1) + 3) / ((2 * (n + 1) + 3).factorial : ℝ)
    have hBsum : Summable (fun n : ℕ =>
        (max 1 |ivp.K|) ^ (2 * (n + 1) + 3) / ((2 * (n + 1) + 3).factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (max 1 |ivp.K|)).comp_injective fun a b h => by omega
    have htail_bound : ∀ᶠ δ : ℝ in 𝓝[≠] 0,
        |univD ivp.K δ / δ ^ 3 - 1 / 6| ≤ δ ^ 2 * B := by
      have hcb : {δ : ℝ | |δ| ≤ 1} ∈ 𝓝 (0 : ℝ) := by
        simpa [Metric.closedBall, Real.dist_eq] using Metric.closedBall_mem_nhds (0 : ℝ) one_pos
      have hmem : {δ : ℝ | |δ| ≤ 1 ∧ δ ≠ 0} ∈ 𝓝[≠] 0 :=
        Filter.inter_mem (nhdsWithin_le_nhds hcb) self_mem_nhdsWithin
      filter_upwards [hmem] with δ ⟨hδ1, hδ0⟩
      rw [hsplit δ hδ0, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg δ)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
      have hnorm : ∀ n : ℕ,
          ‖ivp.K ^ (n + 1) * δ ^ (2 * n) / ((2 * (n + 1) + 3).factorial : ℝ)‖ ≤
            (max 1 |ivp.K|) ^ (2 * (n + 1) + 3) / ((2 * (n + 1) + 3).factorial : ℝ) := fun n => by
        have hfn : |((2 * (n + 1) + 3).factorial : ℝ)| = ((2 * (n + 1) + 3).factorial : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, hfn]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 : |ivp.K| ^ (n + 1) ≤ (max 1 |ivp.K|) ^ (2 * (n + 1) + 3) :=
          le_trans (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
            (pow_le_pow_right₀ (le_max_left _ _) (by omega))
        have h2 : |δ| ^ (2 * n) ≤ 1 := pow_le_one₀ (abs_nonneg _) hδ1
        exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) h2).trans h1
      have hsum : Summable (fun n : ℕ =>
          ivp.K ^ (n + 1) * δ ^ (2 * n) / ((2 * (n + 1) + 3).factorial : ℝ)) :=
        hBsum.of_norm_bounded hnorm
      simpa [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hsum.norm).trans
        (Summable.tsum_le_tsum hnorm hsum.norm hBsum)
    have hzero : Tendsto (fun δ : ℝ => δ ^ 2 * B) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun δ : ℝ => δ ^ 2 * B) (𝓝 0) (𝓝 (0 ^ 2 * B)) :=
        ((continuous_pow 2).mul continuous_const).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa [Real.norm_eq_abs] using htail_bound) hzero)
  refine ⟨hhsq0, hρ'0, hρ_shift, hF_shift, ?_⟩
  have hquot_eq : ∀ᶠ δ : ℝ in 𝓝[≠] 0,
      ivp.candRho (s_c + δ) / |ivp.candClock (s_c + δ) - ivp.candClock s_c| ^ ((2 : ℝ) / 3) =
        (ivp.mu * (univC ivp.K δ / δ ^ 2)) /
          (ivp.mu * |univD ivp.K δ / δ ^ 3|) ^ ((2 : ℝ) / 3) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ≠ 0)
    rw [hρ_shift, hF_shift]
    have hμ0 : 0 ≤ ivp.mu := ivp.hmu.le
    have hδabs : 0 < |δ| := abs_pos.mpr hδ
    have hpow : (|δ| ^ 3) ^ ((2 : ℝ) / 3) = δ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδabs.le]
      norm_num
    have hDabs : |ivp.mu * univD ivp.K δ| = (ivp.mu * |univD ivp.K δ / δ ^ 3|) * |δ| ^ 3 := by
      rw [abs_mul, abs_of_nonneg hμ0, abs_div, abs_pow, mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 3 hδabs.ne')]
    rw [hDabs, Real.mul_rpow (mul_nonneg hμ0 (abs_nonneg _)) (pow_nonneg hδabs.le 3), hpow]
    field_simp [hδ]
  refine Tendsto.congr' (hquot_eq.mono fun _ h => h.symm) ?_
  have hnum : Tendsto (fun δ : ℝ => ivp.mu * (univC ivp.K δ / δ ^ 2))
      (𝓝[≠] 0) (𝓝 (ivp.mu * (1 / 2))) := hClim.const_mul ivp.mu
  have hden : Tendsto (fun δ : ℝ => (ivp.mu * |univD ivp.K δ / δ ^ 3|) ^ ((2 : ℝ) / 3))
      (𝓝[≠] 0) (𝓝 ((ivp.mu * |(1 / 6 : ℝ)|) ^ ((2 : ℝ) / 3))) :=
    ((hDlim.abs.const_mul ivp.mu).rpow_const (Or.inr (by norm_num)))
  have hden_ne : (ivp.mu * |(1 / 6 : ℝ)|) ^ ((2 : ℝ) / 3) ≠ 0 := by
    have : 0 < ivp.mu * |(1 / 6 : ℝ)| := by positivity [ivp.hmu]
    exact (Real.rpow_pos_of_pos this _).ne'
  have hval : (ivp.mu * (1 / 2)) / (ivp.mu * |(1 / 6 : ℝ)|) ^ ((2 : ℝ) / 3) =
      (9 * ivp.mu / 2) ^ ((1 : ℝ) / 3) := by
    have hposL : 0 ≤ (ivp.mu * (1 / 2)) / (ivp.mu * |(1 / 6 : ℝ)|) ^ ((2 : ℝ) / 3) := by
      have := ivp.hmu; positivity
    have hposR : 0 ≤ (9 * ivp.mu / 2) ^ ((1 : ℝ) / 3) := by
      have := ivp.hmu; positivity
    apply (Odd.strictMono_pow (n := 3) (by decide)).injective
    dsimp only
    have hden3 : ((ivp.mu * |(1 / 6 : ℝ)|) ^ ((2 : ℝ) / 3)) ^ 3 = (ivp.mu * (1 / 6)) ^ 2 := by
      rw [show |(1 / 6 : ℝ)| = 1 / 6 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith [ivp.hmu])]
      norm_num
    have hrhs3 : ((9 * ivp.mu / 2) ^ ((1 : ℝ) / 3)) ^ 3 = 9 * ivp.mu / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [ivp.hmu])]
      norm_num
    rw [div_pow, hden3, hrhs3]
    have hmu0 : ivp.mu ≠ 0 := ivp.mu_ne_zero
    field_simp [hmu0]
    ring
  rw [← hval]
  exact hnum.div hden hden_ne

end CollisionAsymptoticA28

section AbsolutePositionsA29

/-- **A29 (recovery of absolute two-body positions from center-of-mass + relative solution):** -/
theorem absolute_two_body_positions
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m₁ m₂ G t₀ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (R_c0 V_c : E) {r v : ℝ → E} {t : ℝ}
    (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v ((-(G * (m₁ + m₂)) / ‖r t‖ ^ 3) • r t) t) :
    let M := m₁ + m₂
    let Rc : ℝ → E := fun τ => R_c0 + (τ - t₀) • V_c
    let r₁ : ℝ → E := fun τ => Rc τ - (m₂ / M) • r τ
    let r₂ : ℝ → E := fun τ => Rc τ + (m₁ / M) • r τ
    let v₁ : ℝ → E := fun τ => V_c - (m₂ / M) • v τ
    let v₂ : ℝ → E := fun τ => V_c + (m₁ / M) • v τ
    (∀ τ, r₂ τ - r₁ τ = r τ) ∧
    HasDerivAt r₁ (v₁ t) t ∧
    HasDerivAt r₂ (v₂ t) t ∧
    HasDerivAt v₁ ((G * m₂ / ‖r₂ t - r₁ t‖ ^ 3) • (r₂ t - r₁ t)) t ∧
    HasDerivAt v₂ ((-(G * m₁) / ‖r₂ t - r₁ t‖ ^ 3) • (r₂ t - r₁ t)) t := by
  intro M Rc r₁ r₂ v₁ v₂
  have hM : M ≠ 0 := (add_pos hm₁ hm₂).ne'
  have hdiff : ∀ τ, r₂ τ - r₁ τ = r τ := fun τ => by
    simp only [r₁, r₂, add_sub_sub_cancel, ← add_smul]
    have : m₁ / M + m₂ / M = 1 := by simp only [M]; field_simp [hM]
    rw [this, one_smul]
  have hRc : HasDerivAt Rc V_c t :=
    ((hasDerivAt_const t R_c0).add
      (((hasDerivAt_id t).sub_const t₀).smul_const V_c)).congr_deriv (by simp)
  refine ⟨hdiff, hRc.sub (hr.const_smul (m₂ / M)), hRc.add (hr.const_smul (m₁ / M)), ?_, ?_⟩
  · rw [hdiff t]
    exact ((hasDerivAt_const t V_c).sub (hv.const_smul (m₂ / M))).congr_deriv (by
      rw [zero_sub, smul_smul, ← neg_smul]
      congr 1; simp only [M]; field_simp [hM])
  · rw [hdiff t]
    exact ((hasDerivAt_const t V_c).add (hv.const_smul (m₁ / M))).congr_deriv (by
      rw [zero_add, smul_smul]
      congr 1; simp only [M]; field_simp [hM])

end AbsolutePositionsA29

end TwoBodyProof
