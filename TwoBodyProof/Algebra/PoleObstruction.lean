import TwoBodyProof.Algebra.LaurentLocal
import TwoBodyProof.Algebra.Uniformization

/-!
# Local Derivative Transfer and One-Step Obstruction Theorem (B14–B16)

Contains:
- **B14** (`transfer_relative_to_local`): given the constant-ratio relative derivation `δ` on
  `L = F(x, g)` from **B09** and any `F`-linear Laurent embedding `ι : L →+* k⸨X⸩` from **B11**,
  proves `targetLocal (φ a) (φ b) (ι x) = C (φ h) * (∂_U (ι g) / stepQ kind (ι g))`
  **without** using Kähler differentials and **without** dividing by `∂_U (ι g)`.
- **B15–B16** (`one_step_obstruction`): for every `kind ∈ {prim, expInt, lambertLike}`,
  if `x` and `g` are both transcendental over `F` (`BaseOK D F`), `D x = Rtarget a b x`
  (`a, b ∈ constants D`, `a ≠ 0`, `b ≠ 0`), and `D g = c * stepQ kind g` (`c ∈ F`),
  then `x` is **transcendental** over `F(g)`.
  Note: `prim` and `expInt` invoke `uniformization_at_zero_simple` at `z = x`, while
  `lambertLike` invokes it at `z = g` (distinct local embeddings!).
-/

namespace TwoBodyProof

open HahnSeries LaurentSeries
open scoped PowerSeries LaurentSeries

/-- **B14 (transfer of constant ratio to local Laurent derivative):**
Given `δ : FieldDerivation L` vanishing on `F ≤ L` with `δ g = stepQ kind g` and
`δ x = h * Rtarget a b x`, and any embedding `ι : L →+* k⸨X⸩` sending `F` into constant series
`C (φ _)`, we have `targetLocal (φ a) (φ b) (ι x) = C (φ h) * (laurentDeriv k (ι g) / stepQ kind (ι g))`. -/
theorem transfer_relative_to_local
    {L k : Type*} [Field L] [CharZero L] [Field k]
    (F : Subfield L) (δ : FieldDerivation L) (kind : StepKind)
    {a b h x g : L} (haF : a ∈ F) (hbF : b ∈ F) (hhF : h ∈ F)
    (hx0 : x ≠ 0) (hden : a * x ^ 2 + x - b ≠ 0)
    (hq0 : stepQ kind g ≠ 0) (hg1 : kind = .lambertLike → 1 + g ≠ 0)
    (hδF : ∀ z ∈ F, δ z = 0)
    (hδg : δ g = stepQ kind g)
    (hδx : δ x = h * Rtarget a b x)
    (hx_alg : IsAlgebraic (subfieldAdjoin F g) x)
    (φ : F →+* k) (ι : L →+* k⸨X⸩)
    (hιF : ∀ z : F, ι z.1 = HahnSeries.C (φ z)) :
    targetLocal (φ ⟨a, haF⟩) (φ ⟨b, hbF⟩) (ι x) =
      HahnSeries.C (φ ⟨h, hhF⟩) * (laurentDeriv k (ι g) / stepQ kind (ι g)) := by
  have hmap_Q : ι (stepQ kind g) = stepQ kind (ι g) := by
    cases kind with
    | prim => simp [stepQ]
    | expInt => simp [stepQ]
    | lambertLike => simp [stepQ, map_div₀, map_add, map_one]
  have hιQ0 : ι (stepQ kind g) ≠ 0 := (map_ne_zero ι).mpr hq0
  let lam : k⸨X⸩ := laurentDeriv k (ι g) / ι (stepQ kind g)
  let d₁ : RelDerivation ι := RelDerivation.compRight (laurentDeriv k) ι
  let d₂ : RelDerivation ι := (RelDerivation.compLeft ι δ).smul lam
  have hd_eq_Fg : ∀ y ∈ subfieldAdjoin F g, d₁ y = d₂ y := by
    intro y hy
    have hle : subfieldAdjoin F g ≤ (d₁.sub d₂).kerSubfield := subfieldAdjoin_le
      (fun z hz => by
        change d₁ z - d₂ z = 0
        have h1 : d₁ z = 0 := by
          change laurentDeriv k (ι z) = 0
          rw [hιF ⟨z, hz⟩, laurentDeriv_C]
        have h2 : d₂ z = 0 := by
          change lam * ι (δ z) = 0
          rw [hδF z hz, map_zero, mul_zero]
        rw [h1, h2, sub_self])
      (by
        change d₁ g - d₂ g = 0
        have h2 : d₂ g = laurentDeriv k (ι g) := by
          change (laurentDeriv k (ι g) / ι (stepQ kind g)) * ι (δ g) = _
          rw [hδg, div_mul_cancel₀ _ hιQ0]
        rw [h2]; exact sub_self _)
    exact sub_eq_zero.mp (hle hy)
  have hd_x : d₁ x = d₂ x :=
    algebraic_derivation_unique d₁ d₂ (subfieldAdjoin F g) hd_eq_Fg hx_alg
  change laurentDeriv k (ι x) = lam * ι (δ x) at hd_x
  rw [hδx, map_mul] at hd_x
  have hSR : ι (Starget a b x) * ι (Rtarget a b x) = 1 := by
    rw [← map_mul, Starget_mul_Rtarget hx0 hden, map_one]
  have hmap_S : ι (Starget a b x) = Starget (HahnSeries.C (φ ⟨a, haF⟩)) (HahnSeries.C (φ ⟨b, hbF⟩)) (ι x) := by
    simp only [Starget, map_sub, map_add, map_inv₀, map_div₀, map_pow, hιF ⟨a, haF⟩, hιF ⟨b, hbF⟩]
  have hιh : ι h = HahnSeries.C (φ ⟨h, hhF⟩) := hιF ⟨h, hhF⟩
  unfold targetLocal
  rw [← hmap_S, hd_x, hιh]
  calc ι (Starget a b x) * (lam * (HahnSeries.C (φ ⟨h, hhF⟩) * ι (Rtarget a b x)))
      = HahnSeries.C (φ ⟨h, hhF⟩) * lam * (ι (Starget a b x) * ι (Rtarget a b x)) := by ring
    _ = HahnSeries.C (φ ⟨h, hhF⟩) * lam := by rw [hSR, mul_one]
    _ = HahnSeries.C (φ ⟨h, hhF⟩) * (laurentDeriv k (ι g) / stepQ kind (ι g)) := by
          dsimp only [lam]; rw [hmap_Q]

/-- **B15–B16 (One-Step Obstruction Theorem, unconditional):**
If `F` contains all constants of `D` and is `D`-stable (`BaseOK D F`), `a, b ∈ constants D`
are both nonzero, `x` and `g` are both transcendental over `F`, `D x = Rtarget a b x`,
and `D g = c * stepQ kind g` with `c ∈ F`, then `x` is transcendental over `F(g)`. -/
theorem one_step_obstruction
    {Ω : Type*} [Field Ω] [CharZero Ω]
    (D : FieldDerivation Ω) (F : Subfield Ω) (hF : D.BaseOK F)
    (kind : StepKind) {a b c x g : Ω}
    (ha : a ∈ D.constants) (hb : b ∈ D.constants)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc : c ∈ F)
    (hx : ¬ IsAlgebraic F x) (hg : ¬ IsAlgebraic F g)
    (hODE_x : D x = Rtarget a b x)
    (hODE_g : D g = c * stepQ kind g) :
    ¬ IsAlgebraic (subfieldAdjoin F g) x := by
  intro hx_alg
  let Fg := subfieldAdjoin F g
  let L := subfieldAdjoin Fg x
  have : CharZero L := RingHom.charZero L.subtype
  have hx0 : x ≠ 0 := transcendental_ne_zero F hx
  have hg0 : g ≠ 0 := transcendental_ne_zero F hg
  have hg1 : 1 + g ≠ 0 := transcendental_one_add_ne_zero F hg
  have haF : a ∈ F := hF.1 ha
  have hbF : b ∈ F := hF.1 hb
  have hden : a * x ^ 2 + x - b ≠ 0 := by
    intro h0
    refine hx ⟨Polynomial.C ⟨a, haF⟩ * Polynomial.X ^ 2 + Polynomial.X - Polynomial.C ⟨b, hbF⟩, ?_, ?_⟩
    · intro hP0
      have := congrArg (fun Q => Q.coeff 1) hP0
      simp [Polynomial.coeff_X] at this
    · simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact h0
  -- Obtain commuting relative derivation `δ` on `L` and nonzero constant `h ∈ D.constants` (B06–B09).
  obtain ⟨δ, h, hh_const, hh0, hδF, hδg, hδx⟩ :=
    exists_relative_derivation_constant_ratio D F hF kind ha hb hc hx hg hx_alg hODE_x hODE_g
  have hhF : h ∈ F := hF.1 hh_const
  -- Package subfields and elements inside `L`.
  have hF_le_L : F ≤ L := le_trans (le_subfieldAdjoin F g) (le_subfieldAdjoin Fg x)
  let FL : Subfield L := subOfLe hF_le_L
  let aL : L := ⟨a, hF_le_L haF⟩
  let bL : L := ⟨b, hF_le_L hbF⟩
  let hL : L := ⟨h, hF_le_L hhF⟩
  let xL : L := ⟨x, mem_subfieldAdjoin_self Fg x⟩
  let gL : L := ⟨g, le_subfieldAdjoin Fg x (mem_subfieldAdjoin_self F g)⟩
  have hFL_g_eq : subfieldAdjoin FL gL = subOfLe (le_subfieldAdjoin Fg x) := by
    apply le_antisymm
    · exact subfieldAdjoin_le (fun z hz => le_subfieldAdjoin F g hz)
        (mem_subfieldAdjoin_self F g)
    · intro y hy
      let T : Subfield Ω := (subfieldAdjoin FL gL).map L.subtype
      have hle : Fg ≤ T := subfieldAdjoin_le
        (fun z hz => ⟨⟨z, hF_le_L hz⟩, le_subfieldAdjoin FL gL hz, rfl⟩)
        ⟨gL, mem_subfieldAdjoin_self FL gL, rfl⟩
      rcases hle hy with ⟨u, hu, huy⟩
      have : u = y := Subtype.ext huy
      rwa [← this]
  have hxL_alg_g : IsAlgebraic (subfieldAdjoin FL gL) xL := by
    rw [hFL_g_eq]
    exact isAlgebraic_subOfLe (le_subfieldAdjoin Fg x) xL hx_alg
  have htrans_lift : ∀ (yL : L), ¬ IsAlgebraic F yL.1 → ¬ IsAlgebraic FL yL := by
    intro yL hy ⟨P, hP0, hPy⟩
    let e : FL →+* F := {
      toFun := fun z => ⟨z.1.1, z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
    }
    have he_inj : Function.Injective e := fun _ _ huv =>
      Subtype.ext (Subtype.ext (congrArg (fun t : F => t.1) huv))
    refine hy ⟨P.map e, ?_, ?_⟩
    · intro h0
      apply hP0
      refine Polynomial.ext fun i => he_inj ?_
      have hi := congrArg (fun Q => Q.coeff i) h0
      simpa [Polynomial.coeff_map, Polynomial.coeff_zero] using hi
    · have hev : ∀ Q : Polynomial FL, Polynomial.aeval yL.1 (Q.map e) = (Polynomial.aeval yL Q : L).1 := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add Q₁ Q₂ ih₁ ih₂ =>
          rw [Polynomial.map_add, _root_.map_add, _root_.map_add]
          exact congrArg₂ (· + ·) ih₁ ih₂
        | monomial n c =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
          rfl
      rw [hev P, hPy]; rfl
  have hxL_trans : ¬ IsAlgebraic FL xL := htrans_lift xL hx
  have hgL_trans : ¬ IsAlgebraic FL gL := htrans_lift gL hg
  have htransfer : ∀ (k : Type _) [Field k] (φ : FL →+* k) (ι : L →+* k⸨X⸩),
      (∀ z : FL, ι z.1 = HahnSeries.C (φ z)) →
      targetLocal (φ ⟨aL, haF⟩) (φ ⟨bL, hbF⟩) (ι xL) =
        HahnSeries.C (φ ⟨hL, hhF⟩) * (laurentDeriv k (ι gL) / stepQ kind (ι gL)) := by
    intro k _ φ ι hιF
    exact transfer_relative_to_local FL δ kind haF hbF hhF
      (fun h => hx0 (congrArg Subtype.val h))
      (fun h => hden (congrArg Subtype.val h))
      (fun h => stepQ_ne_zero_of_transcendental F kind hg (by
        cases kind <;> simpa [stepQ, gL] using congrArg Subtype.val h))
      (fun _ h => hg1 (congrArg Subtype.val h))
      (fun z hz => Subtype.ext (hδF z.1 hz))
      (Subtype.ext (by cases kind <;> simpa [stepQ, gL] using hδg))
      (Subtype.ext (by simpa [Rtarget, aL, bL, hL, xL] using hδx))
      hxL_alg_g φ ι hιF
  have hgen_g : subfieldAdjoin (subfieldAdjoin FL gL) xL = ⊤ := by
    rw [hFL_g_eq]; exact subfieldAdjoin_subOfLe_top Fg x
  have hgen_x : subfieldAdjoin (subfieldAdjoin FL xL) gL = ⊤ := by
    rw [← subfieldAdjoin_comm]; exact hgen_g
  -- B15: Three separate contradictions.
  cases kind with
  | prim =>
    -- Apply B11 at `z = xL` (`ord (ι xL) > 0`).
    have hgL_alg_x : IsAlgebraic (subfieldAdjoin FL xL) gL :=
      mutual_algebraicity FL hxL_trans hgL_trans hxL_alg_g
    obtain ⟨k, _, _, _, φ, ι, hιF, hordX⟩ :=
      uniformization_at_zero_simple FL xL hxL_trans gL hgL_alg_x hgen_x
    have heq := htransfer k φ ι hιF
    simp only [stepQ, div_one] at heq
    have hb_ne : φ ⟨bL, hbF⟩ ≠ 0 := (map_ne_zero φ).mpr (fun h => hb0 (congrArg (fun t => t.1.1) h))
    have hX_ne : ι xL ≠ 0 := (map_ne_zero ι).mpr (fun h => hx0 (congrArg Subtype.val h))
    obtain ⟨_, hres_ne, _, _⟩ := targetLocal_at_zero hb_ne hX_ne hordX
    rw [heq, laurentRes_C_mul, laurentRes_deriv_zero, mul_zero] at hres_ne
    exact hres_ne rfl
  | expInt =>
    -- Apply B11 at `z = xL` (`ord (ι xL) > 0`).
    have hgL_alg_x : IsAlgebraic (subfieldAdjoin FL xL) gL :=
      mutual_algebraicity FL hxL_trans hgL_trans hxL_alg_g
    obtain ⟨k, _, _, _, φ, ι, hιF, hordX⟩ :=
      uniformization_at_zero_simple FL xL hxL_trans gL hgL_alg_x hgen_x
    have heq := htransfer k φ ι hιF
    simp only [stepQ] at heq
    have hb_ne : φ ⟨bL, hbF⟩ ≠ 0 := (map_ne_zero φ).mpr (fun h => hb0 (congrArg (fun t => t.1.1) h))
    have hX_ne : ι xL ≠ 0 := (map_ne_zero ι).mpr (fun h => hx0 (congrArg Subtype.val h))
    have hG_ne : ι gL ≠ 0 := (map_ne_zero ι).mpr (fun h => hg0 (congrArg Subtype.val h))
    obtain ⟨_, _, hcoeff_ne, hj⟩ := targetLocal_at_zero hb_ne hX_ne hordX
    rw [heq, coeff_C_mul, coeff_logDeriv_eq_zero_of_le_neg_two hG_ne hj, mul_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  | lambertLike =>
    -- Apply B11 at `z = gL` (`ord (ι gL) > 0`) — DISTINCT embedding from `z = xL`!
    obtain ⟨k, _, _, _, φ, ι, hιF, hordG⟩ :=
      uniformization_at_zero_simple FL gL hgL_trans xL hxL_alg_g hgen_g
    have heq := htransfer k φ ι hιF
    have ha_ne : φ ⟨aL, haF⟩ ≠ 0 := (map_ne_zero φ).mpr (fun h => ha0 (congrArg (fun t => t.1.1) h))
    have hb_ne : φ ⟨bL, hbF⟩ ≠ 0 := (map_ne_zero φ).mpr (fun h => hb0 (congrArg (fun t => t.1.1) h))
    have hh_ne : φ ⟨hL, hhF⟩ ≠ 0 := (map_ne_zero φ).mpr (fun h => hh0 (congrArg (fun t => t.1.1) h))
    have hX_ne : ι xL ≠ 0 := (map_ne_zero ι).mpr (fun h => hx0 (congrArg Subtype.val h))
    have hG_ne : ι gL ≠ 0 := (map_ne_zero ι).mpr (fun h => hg0 (congrArg Subtype.val h))
    have hG1_ne : 1 + ι gL ≠ 0 := by
      have : 1 + ι gL = ι (1 + gL) := by simp
      rw [this]
      exact (map_ne_zero ι).mpr (fun h => hg1 (congrArg Subtype.val h))
    -- Simplify `RHS = C h * (G' + G' / G)`.
    have hrhs : laurentDeriv k (ι gL) / stepQ .lambertLike (ι gL) =
        laurentDeriv k (ι gL) + laurentDeriv k (ι gL) / ι gL := by
      simp only [stepQ]
      field_simp [hG_ne, hG1_ne]
      ring
    rw [hrhs] at heq
    apply targetLocal_no_simple_pole ha_ne hb_ne hX_ne
    rw [heq]
    constructor
    · rw [laurentRes_C_mul, laurentRes_add, laurentRes_deriv_zero, zero_add,
        laurentRes_logDeriv hG_ne]
      have hm_ne : ((ι gL).order : k) ≠ 0 := by exact_mod_cast (ne_of_gt hordG)
      exact mul_ne_zero hh_ne hm_ne
    · intro j hj
      rcases psToL_of_order_nonneg (le_of_lt hordG) with ⟨p, hp⟩
      rw [coeff_C_mul, coeff_add, coeff_logDeriv_eq_zero_of_le_neg_two hG_ne hj, add_zero,
        hp, laurentDeriv_psToL, coeff_psToL_of_neg _ (by omega), mul_zero]

end TwoBodyProof
