import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue
import TwoBodyProof.Mechanics.Identities
import TwoBodyProof.Mechanics.UniversalFunctions

/-!
# Main Theorem A: Unified Exact Newtonian Two-Body Solution (A05–A06, A10–A22)

Works in ANY real inner-product space `E` (including `EuclideanSpace ℝ (Fin 3)`), with **no
matrices** and **no case-splitting by orbit type** (`K < 0`, `K = 0`, `K > 0`).

Contains:
- **A10–A12:** Candidate parametric functions `candQ(s)`, `candRho(s)`, `candClock(s)` and
  their linear ODEs `q''' = K • q'`, `ϱ'' = K ϱ + μ`, `F' = ϱ`.
- **A14:** `‖candQ s‖ = candRho s > 0` on `posDomain`, the maximal open connected component
  of `{s | 0 < candRho s}` containing `0`.
- **A15:** Strict monotonicity of `candClock` on `posDomain`, open physical interval
  `physDomain = t₀ + F(posDomain)`, unique inverse `invS : physDomain → posDomain` with
  `invS t₀ = 0` and `HasDerivAt invS (1 / candRho (invS t)) t`.
- **A16–A18 (sufficiency):** `physR`, `physV`, `physA` satisfy exact initial conditions,
  `physR ≠ 0`, `physR' = physV`, and `physV' = (-μ / ‖physR‖³) • physR = physA`.
- **A05–A06 & A19 (Sundman linearization + global uniqueness + maximality):**
  Using an exact Green-function identity for `y'' = K • y`, proves that **every** classical
  collision-free solution `(r̃, ṽ)` on ANY open connected interval `J ∋ t₀` with
  `r̃ t₀ = r₀, ṽ t₀ = v₀` satisfies `J ⊆ physDomain` and `r̃ = physR`, `ṽ = physV` on `J`!
- **A20–A22:** Explicit `K = k² ≠ 0` `H = exp(k s)` hyperfunction equation
  `H * exp (hyperF H) = exp (-k³ (t - t₀) / μ)`, nonvanishing derivative
  `1 + H f'(H) = -K ϱ / μ` (`-R K / μ ≠ 0` at `H = 1`), explicit rational `H`-formulas
  for `r, v, ϱ`, and universal energy-independent representation `f_U(z) = log (F(z) / (R z))`.
-/

namespace TwoBodyProof

open Set Filter Topology

section LinearODEUniqueness

/-- Constancy on an open convex subset of `ℝ` when `HasDerivAt w 0 s` everywhere on `I`. -/
theorem eq_of_hasDerivAt_zero_on_open_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    {w : ℝ → E} (hw : ∀ s ∈ I, HasDerivAt w 0 s)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    w b = w a := by
  exact (hIc.is_const_of_fderivWithin_eq_zero
    (fun s hs => (hw s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hf : HasFDerivAt w (0 : ℝ →L[ℝ] E) s := by
        simpa using (hw s hs).hasFDerivAt
      exact hf.hasFDerivWithinAt.fderivWithin (hIo.uniqueDiffWithinAt hs))
    ha hb).symm

/-- Exact Green-function uniqueness for `y'' = K • y` in any real normed space `E`,
uniform over ALL `K ∈ ℝ` (positive, zero, negative), with zero Grönwall/Lipschitz machinery. -/
theorem eq_zero_of_second_deriv_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {y y' : ℝ → E} {K : ℝ}
    (hy : ∀ s ∈ I, HasDerivAt y (y' s) s)
    (hy' : ∀ s ∈ I, HasDerivAt y' (K • y s) s)
    (hinit0 : y 0 = 0) (hinit1 : y' 0 = 0) :
    ∀ s₀ ∈ I, y s₀ = 0 := by
  intro s₀ hs₀
  let S' : ℝ → ℝ := fun τ => 1 + K * univC K τ
  let w : ℝ → E := fun s => univS K (s₀ - s) • y' s + S' (s₀ - s) • y s
  have hw_deriv : ∀ s ∈ I, HasDerivAt w 0 s := by
    intro s hs
    have hsub : HasDerivAt (fun τ => s₀ - τ) (-1) s :=
      ((hasDerivAt_const s s₀).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hS : HasDerivAt (fun τ => univS K (s₀ - τ)) (-S' (s₀ - s)) s :=
      ((hasDerivAt_univS K (s₀ - s)).comp s hsub).congr_deriv (by simp [S'])
    have hS' : HasDerivAt (fun τ => S' (s₀ - τ)) (-(K * univS K (s₀ - s))) s := by
      have hd : HasDerivAt S' (K * univS K (s₀ - s)) (s₀ - s) :=
        ((hasDerivAt_const (s₀ - s) (1 : ℝ)).add
          ((hasDerivAt_univC K (s₀ - s)).const_mul K)).congr_deriv (by ring)
      exact (hd.comp s hsub).congr_deriv (by ring)
    have h1 := hS.smul (hy' s hs)
    have h2 := hS'.smul (hy s hs)
    exact (h1.add h2).congr_deriv (by
      rw [neg_smul, neg_smul, smul_smul, mul_comm (univS K (s₀ - s)) K]
      abel)
  have hconst : w s₀ = w 0 :=
    eq_of_hasDerivAt_zero_on_open_convex hIo hIc hw_deriv h0 hs₀
  have hws₀ : w s₀ = y s₀ := by simp [w, S']
  have hw0 : w 0 = 0 := by simp [w, hinit0, hinit1]
  rw [← hws₀, hconst, hw0]

end LinearODEUniqueness

section TwoBodyData

/-- Initial-value problem data for the relative Newtonian two-body problem in an inner-product
space `E` (§I.1). -/
structure TwoBodyIVP (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  mu : ℝ
  r₀ : E
  v₀ : E
  t₀ : ℝ
  hmu : 0 < mu
  hr₀ : r₀ ≠ 0

namespace TwoBodyIVP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ivp : TwoBodyIVP E)

/-- Initial radius `R = ‖r₀‖ > 0`. -/
noncomputable def R : ℝ := ‖ivp.r₀‖

theorem R_pos : 0 < ivp.R := norm_pos_iff.mpr ivp.hr₀
theorem R_ne_zero : ivp.R ≠ 0 := ivp.R_pos.ne'
theorem mu_ne_zero : ivp.mu ≠ 0 := ivp.hmu.ne'

/-- Vis-viva energy constant `K = ‖v₀‖² - 2 μ / R`. -/
noncomputable def K : ℝ := ‖ivp.v₀‖ ^ 2 - 2 * ivp.mu / ivp.R

/-- Initial radial momentum `p = ⟨r₀, v₀⟩`. -/
noncomputable def p : ℝ := @inner ℝ E _ ivp.r₀ ivp.v₀

/-- Scalar Gram invariant `h² = R² ‖v₀‖² - p² = R² K + 2 μ R - p² ≥ 0`. -/
noncomputable def hSq : ℝ := ivp.R ^ 2 * ivp.K + 2 * ivp.mu * ivp.R - ivp.p ^ 2

theorem hSq_eq_gram : ivp.hSq = ivp.R ^ 2 * ‖ivp.v₀‖ ^ 2 - ivp.p ^ 2 := by
  simp only [hSq, K]
  field_simp [ivp.R_ne_zero]
  ring

theorem hSq_nonneg : 0 ≤ ivp.hSq := by
  rw [hSq_eq_gram]
  exact gram_nonneg ivp.r₀ ivp.v₀

/-- Eccentricity squared `e² = 1 + K h² / μ² ≥ 0`. -/
noncomputable def eccSq : ℝ := 1 + ivp.K * ivp.hSq / ivp.mu ^ 2

theorem eccSq_nonneg : 0 ≤ ivp.eccSq :=
  TwoBodyProof.eccSq_nonneg ivp.mu_ne_zero ivp.hSq_nonneg

theorem eccSq_eq_zero_iff : ivp.eccSq = 0 ↔ ivp.p = 0 ∧ ivp.R * ivp.K + ivp.mu = 0 :=
  TwoBodyProof.eccSq_eq_zero_iff ivp.R_pos ivp.hmu ivp.hSq_nonneg

/-- **A10:** Candidate parametric position `q(s)`. -/
noncomputable def candQ (s : ℝ) : E :=
  (1 - ivp.mu * univC ivp.K s / ivp.R) • ivp.r₀ +
  (ivp.R * univS ivp.K s + ivp.p * univC ivp.K s) • ivp.v₀

/-- First Sundman derivative candidate `q'(s)`. -/
noncomputable def candQ' (s : ℝ) : E :=
  (-(ivp.mu * univS ivp.K s / ivp.R)) • ivp.r₀ +
  (ivp.R * (1 + ivp.K * univC ivp.K s) + ivp.p * univS ivp.K s) • ivp.v₀

/-- Second Sundman derivative candidate `q''(s)`. -/
noncomputable def candQ'' (s : ℝ) : E :=
  (-(ivp.mu * (1 + ivp.K * univC ivp.K s) / ivp.R)) • ivp.r₀ +
  (ivp.R * (ivp.K * univS ivp.K s) + ivp.p * (1 + ivp.K * univC ivp.K s)) • ivp.v₀

/-- **A11:** Candidate parametric radial distance `ϱ(s) = R + p S + (R K + μ) C`. -/
noncomputable def candRho (s : ℝ) : ℝ :=
  ivp.R + ivp.p * univS ivp.K s + (ivp.R * ivp.K + ivp.mu) * univC ivp.K s

/-- First Sundman derivative `ϱ'(s) = p (1 + K C) + (R K + μ) S`. -/
noncomputable def candRho' (s : ℝ) : ℝ :=
  ivp.p * (1 + ivp.K * univC ivp.K s) + (ivp.R * ivp.K + ivp.mu) * univS ivp.K s

/-- **A12:** Physical clock function `F(s) = R S + p C + μ D`. -/
noncomputable def candClock (s : ℝ) : ℝ :=
  ivp.R * univS ivp.K s + ivp.p * univC ivp.K s + ivp.mu * univD ivp.K s

@[simp] theorem candQ_zero : ivp.candQ 0 = ivp.r₀ := by simp [candQ]
@[simp] theorem candQ'_zero : ivp.candQ' 0 = ivp.R • ivp.v₀ := by simp [candQ']
@[simp] theorem candQ''_zero : ivp.candQ'' 0 = ivp.p • ivp.v₀ - (ivp.mu / ivp.R) • ivp.r₀ := by
  simp only [candQ'', univC_zero_right, univS_zero_right, mul_zero, add_zero, mul_one, zero_add,
    neg_smul]
  abel
@[simp] theorem candRho_zero : ivp.candRho 0 = ivp.R := by simp [candRho]
@[simp] theorem candRho'_zero : ivp.candRho' 0 = ivp.p := by simp [candRho']
@[simp] theorem candClock_zero : ivp.candClock 0 = 0 := by simp [candClock]

theorem hasDerivAt_candQ (s : ℝ) : HasDerivAt ivp.candQ (ivp.candQ' s) s := by
  have hA : HasDerivAt (fun τ => 1 - ivp.mu * univC ivp.K τ / ivp.R)
      (-(ivp.mu * univS ivp.K s / ivp.R)) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub
      (((hasDerivAt_univC ivp.K s).const_mul ivp.mu).div_const ivp.R)).congr_deriv (by ring)
  have hB : HasDerivAt (fun τ => ivp.R * univS ivp.K τ + ivp.p * univC ivp.K τ)
      (ivp.R * (1 + ivp.K * univC ivp.K s) + ivp.p * univS ivp.K s) s :=
    ((hasDerivAt_univS ivp.K s).const_mul ivp.R).add ((hasDerivAt_univC ivp.K s).const_mul ivp.p)
  exact (hA.smul_const ivp.r₀).add (hB.smul_const ivp.v₀)

theorem hasDerivAt_candQ' (s : ℝ) : HasDerivAt ivp.candQ' (ivp.candQ'' s) s := by
  have hA : HasDerivAt (fun τ => -(ivp.mu * univS ivp.K τ / ivp.R))
      (-(ivp.mu * (1 + ivp.K * univC ivp.K s) / ivp.R)) s :=
    (((hasDerivAt_univS ivp.K s).const_mul ivp.mu).div_const ivp.R).neg
  have hB : HasDerivAt (fun τ => ivp.R * (1 + ivp.K * univC ivp.K τ) + ivp.p * univS ivp.K τ)
      (ivp.R * (ivp.K * univS ivp.K s) + ivp.p * (1 + ivp.K * univC ivp.K s)) s :=
    ((((hasDerivAt_const s (1 : ℝ)).add
      ((hasDerivAt_univC ivp.K s).const_mul ivp.K)).const_mul ivp.R).add
      ((hasDerivAt_univS ivp.K s).const_mul ivp.p)).congr_deriv (by ring)
  exact (hA.smul_const ivp.r₀).add (hB.smul_const ivp.v₀)

/-- **A10 (`q''' = K • q'`):** -/
theorem hasDerivAt_candQ'' (s : ℝ) : HasDerivAt ivp.candQ'' (ivp.K • ivp.candQ' s) s := by
  have hA : HasDerivAt (fun τ => -(ivp.mu * (1 + ivp.K * univC ivp.K τ) / ivp.R))
      (ivp.K * (-(ivp.mu * univS ivp.K s / ivp.R))) s :=
    (((((hasDerivAt_const s (1 : ℝ)).add
      ((hasDerivAt_univC ivp.K s).const_mul ivp.K)).const_mul ivp.mu).div_const ivp.R).neg).congr_deriv
      (by ring)
  have hB : HasDerivAt
      (fun τ => ivp.R * (ivp.K * univS ivp.K τ) + ivp.p * (1 + ivp.K * univC ivp.K τ))
      (ivp.K * (ivp.R * (1 + ivp.K * univC ivp.K s) + ivp.p * univS ivp.K s)) s :=
    ((((hasDerivAt_univS ivp.K s).const_mul ivp.K).const_mul ivp.R).add
      (((hasDerivAt_const s (1 : ℝ)).add
        ((hasDerivAt_univC ivp.K s).const_mul ivp.K)).const_mul ivp.p)).congr_deriv (by ring)
  exact ((hA.smul_const ivp.r₀).add (hB.smul_const ivp.v₀)).congr_deriv (by
    simp only [candQ', smul_add, smul_smul])

theorem hasDerivAt_candRho (s : ℝ) : HasDerivAt ivp.candRho (ivp.candRho' s) s :=
  (((hasDerivAt_const s ivp.R).add ((hasDerivAt_univS ivp.K s).const_mul ivp.p)).add
    ((hasDerivAt_univC ivp.K s).const_mul (ivp.R * ivp.K + ivp.mu))).congr_deriv (by
      simp only [candRho']; ring)

/-- **A11 (`ϱ'' = K ϱ + μ`):** -/
theorem hasDerivAt_candRho' (s : ℝ) :
    HasDerivAt ivp.candRho' (ivp.K * ivp.candRho s + ivp.mu) s :=
  ((((hasDerivAt_const s (1 : ℝ)).add
    ((hasDerivAt_univC ivp.K s).const_mul ivp.K)).const_mul ivp.p).add
    ((hasDerivAt_univS ivp.K s).const_mul (ivp.R * ivp.K + ivp.mu))).congr_deriv (by
      simp only [candRho]; ring)

theorem continuous_candRho : Continuous ivp.candRho :=
  continuous_iff_continuousAt.mpr fun _ => (ivp.hasDerivAt_candRho _).continuousAt

/-- **A13 (`F' = ϱ`):** -/
theorem hasDerivAt_candClock (s : ℝ) : HasDerivAt ivp.candClock (ivp.candRho s) s :=
  ((((hasDerivAt_univS ivp.K s).const_mul ivp.R).add
    ((hasDerivAt_univC ivp.K s).const_mul ivp.p)).add
    ((hasDerivAt_univD ivp.K s).const_mul ivp.mu)).congr_deriv (by
      simp only [candRho]; ring)

theorem continuous_candClock : Continuous ivp.candClock :=
  continuous_iff_continuousAt.mpr fun _ => (ivp.hasDerivAt_candClock _).continuousAt

/-- **A14 (norm-squared identity for all `s : ℝ`):** -/
theorem norm_candQ_sq (s : ℝ) : ‖ivp.candQ s‖ ^ 2 = ivp.candRho s ^ 2 :=
  candidate_norm_sq_eq ivp.r₀ ivp.v₀ ivp.hr₀ ivp.mu (univS ivp.K s) (univC ivp.K s)
    (univS_sq_eq ivp.K s)

/-- Maximal open connected component `I` of `{s | 0 < candRho s}` containing `0`. -/
def posDomain : Set ℝ :=
  connectedComponentIn {s : ℝ | 0 < ivp.candRho s} 0

theorem zero_mem_posDomain : (0 : ℝ) ∈ ivp.posDomain :=
  mem_connectedComponentIn (by show 0 < ivp.candRho 0; rw [candRho_zero]; exact ivp.R_pos)

theorem posDomain_subset_pos : ivp.posDomain ⊆ {s : ℝ | 0 < ivp.candRho s} :=
  connectedComponentIn_subset _ _

theorem candRho_pos_of_mem {s : ℝ} (hs : s ∈ ivp.posDomain) : 0 < ivp.candRho s :=
  ivp.posDomain_subset_pos hs

theorem isOpen_posDomain : IsOpen ivp.posDomain :=
  (isOpen_lt continuous_const ivp.continuous_candRho).connectedComponentIn

theorem isPreconnected_posDomain : IsPreconnected ivp.posDomain :=
  isPreconnected_connectedComponentIn

theorem convex_posDomain : Convex ℝ ivp.posDomain :=
  ivp.isPreconnected_posDomain.convex

/-- **A14 (`‖q(s)‖ = ϱ(s) > 0` on `posDomain`, sign hypothesis preserved!):** -/
theorem norm_candQ_eq {s : ℝ} (hs : s ∈ ivp.posDomain) :
    ‖ivp.candQ s‖ = ivp.candRho s :=
  candidate_norm_eq_of_pos ivp.r₀ ivp.v₀ ivp.hr₀ ivp.mu (univS ivp.K s) (univC ivp.K s)
    (univS_sq_eq ivp.K s) (ivp.candRho_pos_of_mem hs)

theorem candQ_ne_zero {s : ℝ} (hs : s ∈ ivp.posDomain) : ivp.candQ s ≠ 0 :=
  norm_pos_iff.mp (by rw [ivp.norm_candQ_eq hs]; exact ivp.candRho_pos_of_mem hs)

/-- **A15:** Physical time map `t(s) = t₀ + F(s)` is strictly increasing on `posDomain`. -/
noncomputable def timeMap (s : ℝ) : ℝ := ivp.t₀ + ivp.candClock s

theorem hasDerivAt_timeMap (s : ℝ) : HasDerivAt ivp.timeMap (ivp.candRho s) s :=
  ((hasDerivAt_const s ivp.t₀).add (ivp.hasDerivAt_candClock s)).congr_deriv (by ring)

theorem strictMonoOn_timeMap : StrictMonoOn ivp.timeMap ivp.posDomain := by
  apply strictMonoOn_of_deriv_pos ivp.convex_posDomain
  · exact (fun s _ => (ivp.hasDerivAt_timeMap s).continuousAt.continuousWithinAt)
  · intro s hs
    rw [(ivp.hasDerivAt_timeMap s).deriv]
    exact ivp.candRho_pos_of_mem (interior_subset hs)

/-- Physical time domain `J = t₀ + F(I)`. -/
def physDomain : Set ℝ := ivp.timeMap '' ivp.posDomain

theorem t₀_mem_physDomain : ivp.t₀ ∈ ivp.physDomain :=
  ⟨0, ivp.zero_mem_posDomain, by simp [timeMap]⟩

theorem isPreconnected_physDomain : IsPreconnected ivp.physDomain :=
  ivp.isPreconnected_posDomain.image ivp.timeMap
    (fun s _ => (ivp.hasDerivAt_timeMap s).continuousAt.continuousWithinAt)

theorem convex_physDomain : Convex ℝ ivp.physDomain :=
  ivp.isPreconnected_physDomain.convex

theorem isOpen_physDomain : IsOpen ivp.physDomain := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨s, hs, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ivp.isOpen_posDomain s hs
  have hs_lo : s - ε / 2 ∈ ivp.posDomain := hball (by
    show dist (s - ε / 2) s < ε
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]; linarith)
  have hs_hi : s + ε / 2 ∈ ivp.posDomain := hball (by
    show dist (s + ε / 2) s < ε
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
  have hlt1 : ivp.timeMap (s - ε / 2) < ivp.timeMap s :=
    ivp.strictMonoOn_timeMap hs_lo hs (by linarith)
  have hlt2 : ivp.timeMap s < ivp.timeMap (s + ε / 2) :=
    ivp.strictMonoOn_timeMap hs hs_hi (by linarith)
  refine Filter.mem_of_superset (Ioo_mem_nhds hlt1 hlt2) ?_
  intro τ hτ
  have hsub : Icc (s - ε / 2) (s + ε / 2) ⊆ ivp.posDomain :=
    ivp.convex_posDomain.ordConnected.out hs_lo hs_hi
  have hcont : ContinuousOn ivp.timeMap (Icc (s - ε / 2) (s + ε / 2)) :=
    fun u _ => (ivp.hasDerivAt_timeMap u).continuousAt.continuousWithinAt
  have hmem := intermediate_value_Icc (by linarith) hcont ⟨hτ.1.le, hτ.2.le⟩
  rcases hmem with ⟨u, hu, rfl⟩
  exact ⟨u, hsub hu, rfl⟩

/-- **A15:** Unique inverse `s(t)` of `t₀ + F(s)` on `physDomain` (totalized to `0` outside). -/
noncomputable def invS (t : ℝ) : ℝ :=
  Function.invFunOn ivp.timeMap ivp.posDomain t

theorem invS_mem_posDomain {t : ℝ} (ht : t ∈ ivp.physDomain) : ivp.invS t ∈ ivp.posDomain :=
  Function.invFunOn_mem ht

theorem timeMap_invS {t : ℝ} (ht : t ∈ ivp.physDomain) : ivp.timeMap (ivp.invS t) = t :=
  Function.invFunOn_eq ht

theorem candClock_invS {t : ℝ} (ht : t ∈ ivp.physDomain) :
    ivp.candClock (ivp.invS t) = t - ivp.t₀ := by
  have := ivp.timeMap_invS ht
  simp only [timeMap] at this
  linarith

theorem invS_timeMap {s : ℝ} (hs : s ∈ ivp.posDomain) : ivp.invS (ivp.timeMap s) = s := by
  have hmem : ivp.timeMap s ∈ ivp.physDomain := ⟨s, hs, rfl⟩
  exact ivp.strictMonoOn_timeMap.injOn (ivp.invS_mem_posDomain hmem) hs (ivp.timeMap_invS hmem)

@[simp] theorem invS_t₀ : ivp.invS ivp.t₀ = 0 := by
  have h : ivp.timeMap 0 = ivp.t₀ := by simp [timeMap]
  rw [← h, ivp.invS_timeMap ivp.zero_mem_posDomain]

theorem continuousAt_invS {t : ℝ} (ht : t ∈ ivp.physDomain) : ContinuousAt ivp.invS t := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let s := ivp.invS t
  have hs : s ∈ ivp.posDomain := ivp.invS_mem_posDomain ht
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp ivp.isOpen_posDomain s hs
  let r := min (ε / 2) (η / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hη)
  have hlo : s - r ∈ ivp.posDomain := hball (by
    show dist (s - r) s < η
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hhi : s + r ∈ ivp.posDomain := hball (by
    show dist (s + r) s < η
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hlt1 : ivp.timeMap (s - r) < t := by
    rw [← ivp.timeMap_invS ht]; exact ivp.strictMonoOn_timeMap hlo hs (by linarith)
  have hlt2 : t < ivp.timeMap (s + r) := by
    rw [← ivp.timeMap_invS ht]; exact ivp.strictMonoOn_timeMap hs hhi (by linarith)
  obtain ⟨δ₁, hδ₁, hsubJ⟩ := Metric.isOpen_iff.mp ivp.isOpen_physDomain t ht
  refine ⟨min δ₁ (min (t - ivp.timeMap (s - r)) (ivp.timeMap (s + r) - t)),
    lt_min hδ₁ (lt_min (by linarith) (by linarith)), fun τ hτ => ?_⟩
  have hτJ : τ ∈ ivp.physDomain := hsubJ (lt_of_lt_of_le hτ (min_le_left _ _))
  have hτ_lo : ivp.timeMap (s - r) < τ := by
    have := lt_of_lt_of_le hτ (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
  have hτ_hi : τ < ivp.timeMap (s + r) := by
    have := lt_of_lt_of_le hτ (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  have hsτ : ivp.invS τ ∈ ivp.posDomain := ivp.invS_mem_posDomain hτJ
  have h1 : s - r < ivp.invS τ :=
    ivp.strictMonoOn_timeMap.lt_iff_lt hlo hsτ |>.mp (by rwa [ivp.timeMap_invS hτJ])
  have h2 : ivp.invS τ < s + r :=
    ivp.strictMonoOn_timeMap.lt_iff_lt hsτ hhi |>.mp (by rwa [ivp.timeMap_invS hτJ])
  rw [Real.dist_eq, abs_lt]
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  constructor <;> linarith

/-- **A15 (inverse derivative `ds/dt = 1 / ϱ(s(t))`):** -/
theorem hasDerivAt_invS {t : ℝ} (ht : t ∈ ivp.physDomain) :
    HasDerivAt ivp.invS (1 / ivp.candRho (ivp.invS t)) t := by
  have hs : ivp.invS t ∈ ivp.posDomain := ivp.invS_mem_posDomain ht
  have hpos : ivp.candRho (ivp.invS t) ≠ 0 := (ivp.candRho_pos_of_mem hs).ne'
  have hright : ∀ᶠ τ in 𝓝 t, ivp.timeMap (ivp.invS τ) = τ :=
    Filter.eventually_of_mem (ivp.isOpen_physDomain.mem_nhds ht) fun _ h => ivp.timeMap_invS h
  have h := HasDerivAt.of_local_left_inverse (ivp.continuousAt_invS ht)
    (ivp.hasDerivAt_timeMap (ivp.invS t)) hpos hright
  simpa [one_div] using h

/-- **Main Theorem A (§I.1):** Exact physical position `r(t)`. -/
noncomputable def physR (t : ℝ) : E := ivp.candQ (ivp.invS t)

/-- **Main Theorem A (§I.1):** Exact physical velocity `v(t)` (no matrices). -/
noncomputable def physV (t : ℝ) : E :=
  ivp.v₀ - (ivp.mu / ‖ivp.physR t‖) •
    ((univS ivp.K (ivp.invS t) / ivp.R) • ivp.r₀ + univC ivp.K (ivp.invS t) • ivp.v₀)

/-- **Main Theorem A (§I.1):** Exact physical acceleration `a(t) = -μ r(t) / ‖r(t)‖³`. -/
noncomputable def physA (t : ℝ) : E :=
  (-ivp.mu / ‖ivp.physR t‖ ^ 3) • ivp.physR t

@[simp] theorem physR_t₀ : ivp.physR ivp.t₀ = ivp.r₀ := by simp [physR]
@[simp] theorem physV_t₀ : ivp.physV ivp.t₀ = ivp.v₀ := by simp [physV]

theorem norm_physR {t : ℝ} (ht : t ∈ ivp.physDomain) :
    ‖ivp.physR t‖ = ivp.candRho (ivp.invS t) :=
  ivp.norm_candQ_eq (ivp.invS_mem_posDomain ht)

theorem physR_ne_zero {t : ℝ} (ht : t ∈ ivp.physDomain) : ivp.physR t ≠ 0 :=
  ivp.candQ_ne_zero (ivp.invS_mem_posDomain ht)

/-- **A16 (exact first derivative `dr/dt = v(t)`):** -/
theorem hasDerivAt_physR {t : ℝ} (ht : t ∈ ivp.physDomain) :
    HasDerivAt ivp.physR (ivp.physV t) t := by
  have hs := ivp.invS_mem_posDomain ht
  have hρ0 : ivp.candRho (ivp.invS t) ≠ 0 := (ivp.candRho_pos_of_mem hs).ne'
  have hcomp := (ivp.hasDerivAt_candQ (ivp.invS t)).scomp t (ivp.hasDerivAt_invS ht)
  refine hcomp.congr_deriv ?_
  rw [physV, ivp.norm_physR ht, candQ']
  have hcancel := velocity_scalar_cancel ivp.R ivp.K ivp.mu ivp.p
    (univS ivp.K (ivp.invS t)) (univC ivp.K (ivp.invS t))
  rw [hcancel]
  have hρdef : ivp.R + ivp.p * univS ivp.K (ivp.invS t) +
      (ivp.R * ivp.K + ivp.mu) * univC ivp.K (ivp.invS t) = ivp.candRho (ivp.invS t) := rfl
  rw [hρdef, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, sub_add_eq_sub_sub]
  have hc1 : 1 / ivp.candRho (ivp.invS t) * -(ivp.mu * univS ivp.K (ivp.invS t) / ivp.R) =
      -(ivp.mu / ivp.candRho (ivp.invS t) * (univS ivp.K (ivp.invS t) / ivp.R)) := by
    field_simp [hρ0, ivp.R_ne_zero]
  have hc2 : 1 / ivp.candRho (ivp.invS t) *
        (ivp.candRho (ivp.invS t) - ivp.mu * univC ivp.K (ivp.invS t)) =
      1 - ivp.mu / ivp.candRho (ivp.invS t) * univC ivp.K (ivp.invS t) := by
    field_simp [hρ0]
  rw [hc1, hc2, neg_smul, sub_smul, one_smul]
  abel

/-- **A17–A18 (exact second derivative `dv/dt = -μ r(t) / ‖r(t)‖³ = a(t)`):** -/
theorem hasDerivAt_physV {t : ℝ} (ht : t ∈ ivp.physDomain) :
    HasDerivAt ivp.physV (ivp.physA t) t := by
  let s := ivp.invS t
  have hs : s ∈ ivp.posDomain := ivp.invS_mem_posDomain ht
  have hρ0 : ivp.candRho s ≠ 0 := (ivp.candRho_pos_of_mem hs).ne'
  let w : ℝ → E := fun u =>
    ivp.v₀ - (ivp.mu * univS ivp.K u / (ivp.R * ivp.candRho u)) • ivp.r₀ -
      (ivp.mu * univC ivp.K u / ivp.candRho u) • ivp.v₀
  have hloc : ivp.physV =ᶠ[𝓝 t] fun τ => w (ivp.invS τ) := by
    filter_upwards [ivp.isOpen_physDomain.mem_nhds ht] with τ hτ
    simp only [physV, w, ivp.norm_physR hτ, smul_add, smul_smul, sub_add_eq_sub_sub]
    have hρτ : ivp.candRho (ivp.invS τ) ≠ 0 :=
      (ivp.candRho_pos_of_mem (ivp.invS_mem_posDomain hτ)).ne'
    have h1 : ivp.mu / ivp.candRho (ivp.invS τ) * (univS ivp.K (ivp.invS τ) / ivp.R) =
        ivp.mu * univS ivp.K (ivp.invS τ) / (ivp.R * ivp.candRho (ivp.invS τ)) := by
      field_simp [hρτ, ivp.R_ne_zero]
    have h2 : ivp.mu / ivp.candRho (ivp.invS τ) * univC ivp.K (ivp.invS τ) =
        ivp.mu * univC ivp.K (ivp.invS τ) / ivp.candRho (ivp.invS τ) := by
      field_simp [hρτ]
    rw [h1, h2]
  have hpyth : univS ivp.K s ^ 2 = 2 * univC ivp.K s + ivp.K * univC ivp.K s ^ 2 :=
    univS_sq_eq ivp.K s
  have hc1_eq : ivp.candRho s * (1 + ivp.K * univC ivp.K s) -
      univS ivp.K s * ivp.candRho' s = ivp.R - ivp.mu * univC ivp.K s :=
    acceleration_first_cancel ivp.R ivp.K ivp.mu ivp.p (univS ivp.K s) (univC ivp.K s) hpyth
  have hc2_eq : ivp.candRho s * univS ivp.K s -
      univC ivp.K s * ivp.candRho' s = ivp.R * univS ivp.K s + ivp.p * univC ivp.K s :=
    acceleration_second_cancel ivp.R ivp.K ivp.mu ivp.p (univS ivp.K s) (univC ivp.K s) hpyth
  have hdS : HasDerivAt (fun u => ivp.mu * univS ivp.K u / (ivp.R * ivp.candRho u))
      (ivp.mu * (1 - ivp.mu * univC ivp.K s / ivp.R) / ivp.candRho s ^ 2) s :=
    (((hasDerivAt_univS ivp.K s).const_mul ivp.mu).div
      ((ivp.hasDerivAt_candRho s).const_mul ivp.R) (mul_ne_zero ivp.R_ne_zero hρ0)).congr_deriv (by
        field_simp [ivp.R_ne_zero, hρ0]
        linear_combination ivp.mu * hc1_eq)
  have hdC : HasDerivAt (fun u => ivp.mu * univC ivp.K u / ivp.candRho u)
      (ivp.mu * (ivp.R * univS ivp.K s + ivp.p * univC ivp.K s) / ivp.candRho s ^ 2) s :=
    (((hasDerivAt_univC ivp.K s).const_mul ivp.mu).div
      (ivp.hasDerivAt_candRho s) hρ0).congr_deriv (by
        field_simp [hρ0]
        linear_combination ivp.mu * hc2_eq)
  have hdw : HasDerivAt w
      ((-(ivp.mu / ivp.candRho s ^ 2)) • ivp.candQ s) s :=
    (((hasDerivAt_const s ivp.v₀).sub (hdS.smul_const ivp.r₀)).sub (hdC.smul_const ivp.v₀)).congr_deriv (by
      simp only [candQ, zero_sub]
      rw [smul_add, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, ← neg_smul]
      congr 1 <;> congr 1 <;> ring)
  have hcomp := hdw.scomp t (ivp.hasDerivAt_invS ht)
  refine (hcomp.congr_of_eventuallyEq hloc).congr_deriv ?_
  rw [physA, physR, ivp.norm_candQ_eq hs, smul_smul]
  congr 1
  change 1 / ivp.candRho s * -(ivp.mu / ivp.candRho s ^ 2) = -ivp.mu / ivp.candRho s ^ 3
  field_simp [hρ0]

/-- Energy invariant holds everywhere on `physDomain`. -/
theorem energy_phys {t : ℝ} (ht : t ∈ ivp.physDomain) :
    ‖ivp.physV t‖ ^ 2 - 2 * ivp.mu / ‖ivp.physR t‖ = ivp.K := by
  have hconst := eq_of_hasDerivAt_zero_on_open_convex ivp.isOpen_physDomain ivp.convex_physDomain
    (fun τ hτ => hasDerivAt_energy_twoBody (ivp.hasDerivAt_physR hτ)
      (ivp.hasDerivAt_physV hτ) (ivp.physR_ne_zero hτ))
    ivp.t₀_mem_physDomain ht
  simpa [K, R] using hconst

/-- **A05–A06 & A19 (Sundman linearization, uniqueness, AND maximality of `physDomain`):**
Every classical collision-free Newtonian two-body solution `(r̃, ṽ)` on ANY open connected
interval `J ∋ t₀` with `r̃ t₀ = r₀` and `ṽ t₀ = v₀` satisfies:
1. `J ⊆ ivp.physDomain` (maximality of the collision-free branch!),
2. `∀ t ∈ J, r̃ t = ivp.physR t ∧ ṽ t = ivp.physV t` (exact uniqueness!). -/
theorem unique_and_maximal
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) (ht₀ : ivp.t₀ ∈ J)
    {r1 v1 : ℝ → E}
    (hne : ∀ t ∈ J, r1 t ≠ 0)
    (hr : ∀ t ∈ J, HasDerivAt r1 (v1 t) t)
    (hv : ∀ t ∈ J, HasDerivAt v1 ((-ivp.mu / ‖r1 t‖ ^ 3) • r1 t) t)
    (hinit_r : r1 ivp.t₀ = ivp.r₀)
    (hinit_v : v1 ivp.t₀ = ivp.v₀) :
    J ⊆ ivp.physDomain ∧ ∀ t ∈ J, r1 t = ivp.physR t ∧ v1 t = ivp.physV t := by
  have hJconv : Convex ℝ J := hJc.convex
  have hE : ∀ t ∈ J, ‖v1 t‖ ^ 2 - 2 * ivp.mu / ‖r1 t‖ = ivp.K := fun t ht => by
    have hc := eq_of_hasDerivAt_zero_on_open_convex hJo hJconv
      (fun τ hτ => hasDerivAt_energy_twoBody (hr τ hτ) (hv τ hτ) (hne τ hτ)) ht₀ ht
    simpa [hinit_r, hinit_v, K, R] using hc
  let f : ℝ → ℝ := fun τ => 1 / ‖r1 τ‖
  have hf_cont : ∀ t ∈ J, ContinuousAt f t := fun t ht =>
    continuousAt_const.div (hr t ht).continuousAt.norm (norm_ne_zero_iff.mpr (hne t ht))
  let s1 : ℝ → ℝ := fun t => ∫ τ in ivp.t₀..t, f τ
  have hs1_zero : s1 ivp.t₀ = 0 := intervalIntegral.integral_same
  have hs1_deriv : ∀ t ∈ J, HasDerivAt s1 (1 / ‖r1 t‖) t := by
    intro t ht
    have hint : IntervalIntegrable f MeasureTheory.volume ivp.t₀ t := by
      apply ContinuousOn.intervalIntegrable
      intro τ hτ
      have hτJ : τ ∈ J := by
        rw [uIcc_eq_union] at hτ
        rcases hτ with h1 | h2
        · exact hJconv.ordConnected.out ht₀ ht h1
        · exact hJconv.ordConnected.out ht ht₀ h2
      exact (hf_cont τ hτJ).continuousWithinAt
    have hstrong : StronglyMeasurableAtFilter f (𝓝 t) MeasureTheory.volume :=
      (ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin
        (fun τ hτ => (hf_cont τ hτ).continuousWithinAt) hJo.measurableSet t).filter_mono
        (by rw [nhdsWithin_eq_nhds.mpr (hJo.mem_nhds ht)])
    exact intervalIntegral.integral_hasDerivAt_right hint hstrong (hf_cont t ht)
  have hs1_mono : StrictMonoOn s1 J := by
    apply strictMonoOn_of_deriv_pos hJconv
      (fun t ht => (hs1_deriv t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hs1_deriv t (interior_subset ht)).deriv]
    exact one_div_pos.mpr (norm_pos_iff.mpr (hne t (interior_subset ht)))
  let I1 : Set ℝ := s1 '' J
  have h0I1 : (0 : ℝ) ∈ I1 := ⟨ivp.t₀, ht₀, hs1_zero⟩
  have hI1_conn : IsPreconnected I1 :=
    hJc.image s1 (fun t ht => (hs1_deriv t ht).continuousAt.continuousWithinAt)
  have hI1_conv : Convex ℝ I1 := hI1_conn.convex
  have hI1_open : IsOpen I1 := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨t, ht, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJo t ht
    have hlo : t - ε / 2 ∈ J := hball (by
      show dist (t - ε / 2) t < ε
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]; linarith)
    have hhi : t + ε / 2 ∈ J := hball (by
      show dist (t + ε / 2) t < ε
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
    refine Filter.mem_of_superset (Ioo_mem_nhds
      (hs1_mono hlo ht (by linarith)) (hs1_mono ht hhi (by linarith))) fun σ hσ => ?_
    have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ J := hJconv.ordConnected.out hlo hhi
    have hcont : ContinuousOn s1 (Icc (t - ε / 2) (t + ε / 2)) :=
      fun u hu => (hs1_deriv u (hsub hu)).continuousAt.continuousWithinAt
    rcases intermediate_value_Icc (by linarith) hcont ⟨hσ.1.le, hσ.2.le⟩ with ⟨u, hu, rfl⟩
    exact ⟨u, hsub hu, rfl⟩
  let t1 : ℝ → ℝ := Function.invFunOn s1 J
  have ht1_mem : ∀ {s}, s ∈ I1 → t1 s ∈ J := fun hs => Function.invFunOn_mem hs
  have hs1_t1 : ∀ {s}, s ∈ I1 → s1 (t1 s) = s := fun hs => Function.invFunOn_eq hs
  have ht1_s1 : ∀ {t}, t ∈ J → t1 (s1 t) = t := fun {t} ht =>
    hs1_mono.injOn (ht1_mem ⟨t, ht, rfl⟩) ht (hs1_t1 ⟨t, ht, rfl⟩)
  have ht1_zero : t1 0 = ivp.t₀ := by rw [← hs1_zero, ht1_s1 ht₀]
  have ht1_cont : ∀ {s}, s ∈ I1 → ContinuousAt t1 s := by
    intro s hs
    rw [Metric.continuousAt_iff]
    intro ε hε
    let t := t1 s
    have ht : t ∈ J := ht1_mem hs
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hJo t ht
    let rad := min (ε / 2) (η / 2)
    have hrad : 0 < rad := lt_min (half_pos hε) (half_pos hη)
    have hlo : t - rad ∈ J := hball (by
      show dist (t - rad) t < η
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hrad]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hhi : t + rad ∈ J := hball (by
      show dist (t + rad) t < η
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hrad]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hlt1 : s1 (t - rad) < s := by
      rw [← hs1_t1 hs]; exact hs1_mono hlo ht (by linarith)
    have hlt2 : s < s1 (t + rad) := by
      rw [← hs1_t1 hs]; exact hs1_mono ht hhi (by linarith)
    obtain ⟨δ₁, hδ₁, hsubI⟩ := Metric.isOpen_iff.mp hI1_open s hs
    refine ⟨min δ₁ (min (s - s1 (t - rad)) (s1 (t + rad) - s)),
      lt_min hδ₁ (lt_min (by linarith) (by linarith)), fun σ hσ => ?_⟩
    have hσI : σ ∈ I1 := hsubI (lt_of_lt_of_le hσ (min_le_left _ _))
    have hσ_lo : s1 (t - rad) < σ := by
      have := lt_of_lt_of_le hσ (le_trans (min_le_right _ _) (min_le_left _ _))
      rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
    have hσ_hi : σ < s1 (t + rad) := by
      have := lt_of_lt_of_le hσ (le_trans (min_le_right _ _) (min_le_right _ _))
      rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    have htσ : t1 σ ∈ J := ht1_mem hσI
    have h1 : t - rad < t1 σ := hs1_mono.lt_iff_lt hlo htσ |>.mp (by rwa [hs1_t1 hσI])
    have h2 : t1 σ < t + rad := hs1_mono.lt_iff_lt htσ hhi |>.mp (by rwa [hs1_t1 hσI])
    rw [Real.dist_eq, abs_lt]
    have hradε : rad < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    constructor <;> linarith
  have ht1_deriv : ∀ s ∈ I1, HasDerivAt t1 ‖r1 (t1 s)‖ s := by
    intro s hs
    have hnr : ‖r1 (t1 s)‖ ≠ 0 := norm_ne_zero_iff.mpr (hne _ (ht1_mem hs))
    have hright : ∀ᶠ σ in 𝓝 s, s1 (t1 σ) = σ :=
      Filter.eventually_of_mem (hI1_open.mem_nhds hs) fun _ h => hs1_t1 h
    have h := HasDerivAt.of_local_left_inverse (ht1_cont hs) (hs1_deriv (t1 s) (ht1_mem hs))
      (one_div_ne_zero hnr) hright
    simpa [one_div, inv_inv] using h
  -- **A06 (Sundman linearization):** `rho1'' = K rho1 + μ` and `q1''' = K • q1'`.
  let q1 : ℝ → E := fun s => r1 (t1 s)
  let rho1 : ℝ → ℝ := fun s => ‖q1 s‖
  let P1 : ℝ → ℝ := fun s => @inner ℝ E _ (r1 (t1 s)) (v1 (t1 s))
  let q1' : ℝ → E := fun s => rho1 s • v1 (t1 s)
  let q1'' : ℝ → E := fun s => P1 s • v1 (t1 s) - (ivp.mu / rho1 s) • q1 s
  have hrho1_pos : ∀ s ∈ I1, 0 < rho1 s := fun s hs => norm_pos_iff.mpr (hne _ (ht1_mem hs))
  have hrho1_d : ∀ s ∈ I1, HasDerivAt rho1 (P1 s) s := fun s hs =>
    ((hasDerivAt_norm_of_ne_zero (hr _ (ht1_mem hs)) (hne _ (ht1_mem hs))).comp s
      (ht1_deriv s hs)).congr_deriv (div_mul_cancel₀ _ (hrho1_pos s hs).ne')
  have hP1_d : ∀ s ∈ I1, HasDerivAt P1 (ivp.K * rho1 s + ivp.mu) s := fun s hs => by
    have h := (hasDerivAt_radialMomentum_twoBody (hr _ (ht1_mem hs)) (hv _ (ht1_mem hs))
      (hne _ (ht1_mem hs))).comp s (ht1_deriv s hs)
    rw [hE _ (ht1_mem hs)] at h
    exact h.congr_deriv (by
      change (ivp.K + ivp.mu / rho1 s) * rho1 s = ivp.K * rho1 s + ivp.mu
      rw [add_mul, div_mul_cancel₀ _ (hrho1_pos s hs).ne'])
  have hϱ_eq : ∀ s ∈ I1, rho1 s = ivp.candRho s := by
    have h := eq_zero_of_second_deriv_eq_smul hI1_open hI1_conv h0I1
      (y := fun s => rho1 s - ivp.candRho s) (y' := fun s => P1 s - ivp.candRho' s) (K := ivp.K)
      (fun s hs => (hrho1_d s hs).sub (ivp.hasDerivAt_candRho s))
      (fun s hs => ((hP1_d s hs).sub (ivp.hasDerivAt_candRho' s)).congr_deriv (by
        simp only [smul_eq_mul]; ring))
      (by simp [rho1, q1, ht1_zero, hinit_r, R])
      (by simp [P1, ht1_zero, hinit_r, hinit_v, p])
    exact fun s hs => sub_eq_zero.mp (h s hs)
  have hq1_d : ∀ s ∈ I1, HasDerivAt q1 (q1' s) s := fun s hs =>
    (hr _ (ht1_mem hs)).scomp s (ht1_deriv s hs)
  have hvt1_d : ∀ s ∈ I1, HasDerivAt (fun σ => v1 (t1 σ)) ((-(ivp.mu / rho1 s ^ 2)) • q1 s) s :=
    fun s hs => ((hv _ (ht1_mem hs)).scomp s (ht1_deriv s hs)).congr_deriv (by
      rw [smul_smul]; congr 1
      change rho1 s * (-ivp.mu / rho1 s ^ 3) = -(ivp.mu / rho1 s ^ 2)
      field_simp [(hrho1_pos s hs).ne'])
  have hq1'_d : ∀ s ∈ I1, HasDerivAt q1' (q1'' s) s := fun s hs =>
    ((hrho1_d s hs).smul (hvt1_d s hs)).congr_deriv (by
      simp only [q1'', smul_smul, sub_eq_add_neg, ← neg_smul]
      rw [add_comm]
      congr 2
      field_simp [(hrho1_pos s hs).ne'])
  have hq1''_d : ∀ s ∈ I1, HasDerivAt q1'' (ivp.K • q1' s) s := fun s hs => by
    have hρ0 : rho1 s ≠ 0 := (hrho1_pos s hs).ne'
    have h1 := (hP1_d s hs).smul (hvt1_d s hs)
    have hcoeff : HasDerivAt (fun σ => ivp.mu / rho1 σ) (-(ivp.mu * P1 s / rho1 s ^ 2)) s :=
      ((hasDerivAt_const s ivp.mu).div (hrho1_d s hs) hρ0).congr_deriv (by ring)
    have h2 := hcoeff.smul (hq1_d s hs)
    refine (h1.sub h2).congr_deriv ?_
    simp only [q1', smul_neg, add_smul, smul_smul, neg_smul, sub_eq_add_neg, neg_add, neg_neg]
    have hmul : ivp.mu / rho1 s * rho1 s = ivp.mu := div_mul_cancel₀ _ hρ0
    have hmul2 : P1 s * (ivp.mu / rho1 s ^ 2) = ivp.mu * P1 s / rho1 s ^ 2 := by ring
    rw [hmul, hmul2]
    abel
  have hq'_eq : ∀ s ∈ I1, q1' s = ivp.candQ' s := by
    have h := eq_zero_of_second_deriv_eq_smul hI1_open hI1_conv h0I1
      (y := fun s => q1' s - ivp.candQ' s) (y' := fun s => q1'' s - ivp.candQ'' s) (K := ivp.K)
      (fun s hs => (hq1'_d s hs).sub (ivp.hasDerivAt_candQ' s))
      (fun s hs => ((hq1''_d s hs).sub (ivp.hasDerivAt_candQ'' s)).congr_deriv (smul_sub _ _ _).symm)
      (by simp [q1', rho1, q1, ht1_zero, hinit_r, hinit_v, R])
      (by simp [q1'', P1, rho1, q1, ht1_zero, hinit_r, hinit_v, p, R])
    exact fun s hs => sub_eq_zero.mp (h s hs)
  have hq_eq : ∀ s ∈ I1, q1 s = ivp.candQ s := fun s hs => by
    have hc := eq_of_hasDerivAt_zero_on_open_convex hI1_open hI1_conv
      (w := fun σ => q1 σ - ivp.candQ σ)
      (fun σ hσ => ((hq1_d σ hσ).sub (ivp.hasDerivAt_candQ σ)).congr_deriv
        (by rw [hq'_eq σ hσ, sub_self]))
      h0I1 hs
    have h0 : q1 0 - ivp.candQ 0 = 0 := by simp [q1, ht1_zero, hinit_r]
    exact sub_eq_zero.mp (hc.trans h0)
  have ht_eq : ∀ s ∈ I1, t1 s = ivp.timeMap s := fun s hs => by
    have hc := eq_of_hasDerivAt_zero_on_open_convex hI1_open hI1_conv
      (w := fun σ => t1 σ - ivp.timeMap σ)
      (fun σ hσ => ((ht1_deriv σ hσ).sub (ivp.hasDerivAt_timeMap σ)).congr_deriv
        (by rw [show ‖r1 (t1 σ)‖ = rho1 σ from rfl, hϱ_eq σ hσ, sub_self]))
      h0I1 hs
    have h0 : t1 0 - ivp.timeMap 0 = 0 := by simp [ht1_zero, timeMap]
    exact sub_eq_zero.mp (hc.trans h0)
  have hI1_sub : I1 ⊆ ivp.posDomain :=
    hI1_conn.subset_connectedComponentIn h0I1 fun s hs => by
      show 0 < ivp.candRho s; rw [← hϱ_eq s hs]; exact hrho1_pos s hs
  have hJ_sub : J ⊆ ivp.physDomain := fun t ht => by
    have hs : s1 t ∈ I1 := ⟨t, ht, rfl⟩
    exact ⟨s1 t, hI1_sub hs, by rw [← ht_eq _ hs, ht1_s1 ht]⟩
  refine ⟨hJ_sub, fun t ht => ?_⟩
  have hs : s1 t ∈ I1 := ⟨t, ht, rfl⟩
  have hs_inv : ivp.invS t = s1 t := by
    have ht_tm : t = ivp.timeMap (s1 t) := by rw [← ht_eq _ hs, ht1_s1 ht]
    conv_lhs => rw [ht_tm]
    exact ivp.invS_timeMap (hI1_sub hs)
  have hr_eq : r1 t = ivp.physR t := by
    calc r1 t = q1 (s1 t) := by simp [q1, ht1_s1 ht]
      _ = ivp.candQ (s1 t) := hq_eq _ hs
      _ = ivp.physR t := by rw [physR, hs_inv]
  have hv_eq : v1 t = ivp.physV t := by
    have hloc : r1 =ᶠ[𝓝 t] ivp.physR := by
      filter_upwards [hJo.mem_nhds ht] with τ hτ
      have hsτ : s1 τ ∈ I1 := ⟨τ, hτ, rfl⟩
      have hinvτ : ivp.invS τ = s1 τ := by
        have htm : τ = ivp.timeMap (s1 τ) := by rw [← ht_eq _ hsτ, ht1_s1 hτ]
        conv_lhs => rw [htm]
        exact ivp.invS_timeMap (hI1_sub hsτ)
      calc r1 τ = q1 (s1 τ) := by simp [q1, ht1_s1 hτ]
        _ = ivp.candQ (s1 τ) := hq_eq _ hsτ
        _ = ivp.physR τ := by rw [physR, hinvτ]
    rw [← (hr t ht).deriv, hloc.deriv_eq, (ivp.hasDerivAt_physR (hJ_sub ht)).deriv]
  exact ⟨hr_eq, hv_eq⟩

end TwoBodyIVP

end TwoBodyData

section HyperfunctionA20A22

/-- **A20:** The rational Lambert-hyperfunction exponent
`f(z) = -(z - 1) [(R K + μ)(z + 1) + k p (z - 1)] / (2 μ z)`. -/
noncomputable def hyperF (R K k mu p z : ℂ) : ℂ :=
  -((z - 1) * ((R * K + mu) * (z + 1) + k * p * (z - 1))) / (2 * mu * z)

@[simp]
theorem hyperF_one (R K k mu p : ℂ) : hyperF R K k mu p 1 = 0 := by
  simp [hyperF]

/-- Decomposition `hyperF z = a z + k p / μ + b / z`. -/
theorem hyperF_decomp (R K k mu p : ℂ) (hmu : mu ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    hyperF R K k mu p z =
      (-(R * K + mu + k * p) / (2 * mu)) * z + k * p / mu +
      ((R * K + mu - k * p) / (2 * mu)) / z := by
  simp only [hyperF]
  field_simp [hmu, hz]
  ring

/-- **A20 (initial derivative check at `z = 1`):** `[z exp f(z)]'_{z=1} = -R K / μ ≠ 0`. -/
theorem hasDerivAt_hyperMap_one (R K k mu p : ℂ) (hmu : mu ≠ 0) :
    HasDerivAt (fun z : ℂ => z * Complex.exp (hyperF R K k mu p z)) (-R * K / mu) 1 := by
  let a : ℂ := -(R * K + mu + k * p) / (2 * mu)
  let b : ℂ := (R * K + mu - k * p) / (2 * mu)
  have hloc : (fun z : ℂ => z * Complex.exp (hyperF R K k mu p z)) =ᶠ[𝓝 (1 : ℂ)]
      (fun z => z * Complex.exp (a * z + k * p / mu + b / z)) := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz
    rw [hyperF_decomp R K k mu p hmu hz]
  have hdf : HasDerivAt (fun z : ℂ => a * z + k * p / mu + b / z) (a - b) 1 := by
    have h1 : HasDerivAt (fun z : ℂ => a * z) a 1 :=
      ((hasDerivAt_id (1 : ℂ)).const_mul a).congr_deriv (by ring)
    have h2 : HasDerivAt (fun z : ℂ => b / z) (-b) 1 :=
      ((hasDerivAt_const (1 : ℂ) b).div (hasDerivAt_id 1) one_ne_zero).congr_deriv (by simp)
    exact ((h1.add (hasDerivAt_const 1 (k * p / mu))).add h2).congr_deriv (by ring)
  have hval : a * 1 + k * p / mu + b / 1 = 0 := by
    simp only [a, b]; field_simp [hmu]; ring
  have hexp : HasDerivAt (fun z : ℂ => Complex.exp (a * z + k * p / mu + b / z)) (a - b) 1 :=
    ((Complex.hasDerivAt_exp _).comp 1 hdf).congr_deriv (by rw [hval, Complex.exp_zero, one_mul])
  have hprod := (hasDerivAt_id (1 : ℂ)).mul hexp
  refine (hprod.congr_of_eventuallyEq hloc).congr_deriv ?_
  simp only [id_eq, hval, Complex.exp_zero, one_mul, a, b]
  field_simp [hmu]
  ring

/-- **A20 (exact radial distance in terms of `H = exp(k s)`):** -/
theorem candRho_complex_H_form {R K k mu p s : ℂ} (hk : k ^ 2 = K) (hk0 : k ≠ 0) :
    let H := Complex.exp (k * s)
    R + p * univSC K s + (R * K + mu) * univCC K s =
      ((R * K + mu) * (H ^ 2 + 1) + k * p * (H ^ 2 - 1) - 2 * mu * H) / (2 * K * H) := by
  intro H
  have hH : H ≠ 0 := Complex.exp_ne_zero _
  have hK0 : K ≠ 0 := by rw [← hk]; exact pow_ne_zero 2 hk0
  rw [← hk, univSC_eq_H_form hk0 s, univCC_eq_H_form hk0 s]
  change R + p * ((H ^ 2 - 1) / (2 * k * H)) +
    (R * k ^ 2 + mu) * ((H - 1) ^ 2 / (2 * k ^ 2 * H)) = _
  field_simp [hk0, hH]
  ring

/-- **A20 (exact hyperfunction clock equation):**
For `K = k² ≠ 0`, `μ ≠ 0`, `H = exp(k s)`, `F(s) = R S + p C + μ D`:
`k * s + hyperF(H) = -k³ * F(s) / μ` and `H * exp(hyperF(H)) = exp(-k³ * F(s) / μ)`. -/
theorem hyperfunction_clock_equation {R K k mu p s : ℂ}
    (hk : k ^ 2 = K) (hk0 : k ≠ 0) (hmu : mu ≠ 0) :
    let H := Complex.exp (k * s)
    let F := R * univSC K s + p * univCC K s + mu * univDC K s
    k * s + hyperF R K k mu p H = -k ^ 3 * F / mu ∧
    H * Complex.exp (hyperF R K k mu p H) = Complex.exp (-k ^ 3 * F / mu) := by
  intro H F
  have hH : H ≠ 0 := Complex.exp_ne_zero _
  have hlog : k * s + hyperF R K k mu p H = -k ^ 3 * F / mu := by
    simp only [F, hyperF, ← hk, univDC_sq hk0 s, univSC_eq_H_form hk0 s, univCC_eq_H_form hk0 s]
    change k * s + -((H - 1) * ((R * k ^ 2 + mu) * (H + 1) + k * p * (H - 1))) / (2 * mu * H) =
      -k ^ 3 * (R * ((H ^ 2 - 1) / (2 * k * H)) + p * ((H - 1) ^ 2 / (2 * k ^ 2 * H)) +
        mu * (((H ^ 2 - 1) / (2 * k * H) - s) / k ^ 2)) / mu
    field_simp [hk0, hmu, hH]
    ring
  refine ⟨hlog, ?_⟩
  rw [← hlog, Complex.exp_add]

/-- **A20 (nonvanishing derivative identity along the entire physical branch):**
`1 + H f'(H) = -K ϱ / μ`. -/
theorem hyperF_branch_deriv_identity {R K k mu p H : ℂ}
    (_hk : k ^ 2 = K) (hK0 : K ≠ 0) (hmu : mu ≠ 0) (hH : H ≠ 0) :
    let a := -(R * K + mu + k * p) / (2 * mu)
    let b := (R * K + mu - k * p) / (2 * mu)
    let ϱ := ((R * K + mu) * (H ^ 2 + 1) + k * p * (H ^ 2 - 1) - 2 * mu * H) / (2 * K * H)
    1 + H * (a - b / H ^ 2) = -K * ϱ / mu := by
  dsimp only
  field_simp [hK0, hmu, hH]
  ring

/-- **A22 (energy-independent universal inverse identity):**
On `posDomain \ {0}`, `F(z) / (R z) > 0` and `z * exp (log (F(z) / (R z))) = F(z) / R`. -/
theorem universal_hyperF_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ivp : TwoBodyIVP E) {z : ℝ} (hz : z ∈ ivp.posDomain) (hz0 : z ≠ 0) :
    0 < ivp.candClock z / (ivp.R * z) ∧
    z * Real.exp (Real.log (ivp.candClock z / (ivp.R * z))) = ivp.candClock z / ivp.R := by
  have hpos : 0 < ivp.candClock z / (ivp.R * z) := by
    have htm := ivp.strictMonoOn_timeMap
    rcases lt_or_gt_of_ne hz0 with hlt | hgt
    · have hFneg : ivp.candClock z < 0 := by
        have := htm hz ivp.zero_mem_posDomain hlt
        simp only [TwoBodyIVP.timeMap, TwoBodyIVP.candClock_zero, add_zero] at this
        linarith
      exact div_pos_of_neg_of_neg hFneg (mul_neg_of_pos_of_neg ivp.R_pos hlt)
    · have hFpos : 0 < ivp.candClock z := by
        have := htm ivp.zero_mem_posDomain hz hgt
        simp only [TwoBodyIVP.timeMap, TwoBodyIVP.candClock_zero, add_zero] at this
        linarith
      exact div_pos hFpos (mul_pos ivp.R_pos hgt)
  refine ⟨hpos, ?_⟩
  rw [Real.exp_log hpos]
  field_simp [ivp.R_ne_zero, hz0]

end HyperfunctionA20A22

end TwoBodyProof
