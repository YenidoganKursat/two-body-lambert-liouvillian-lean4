  -- B15: Three separate contradictions.
  cases kind with
  | prim =>
    -- Apply B11 at `z = xL` (`ord ((*@$\iota$@*) xL) > 0`).
    have hgL_alg_x : IsAlgebraic (subfieldAdjoin FL xL) gL :=
      mutual_algebraicity FL hxL_trans hgL_trans hxL_alg_g
    obtain (*@$\langle$@*)k, _, _, _, (*@$\varphi$@*), (*@$\iota$@*), h(*@$\iota$@*)F, hordX(*@$\rangle$@*) :=
      uniformization_at_zero_simple FL xL hxL_trans gL hgL_alg_x hgen_x
    have heq := htransfer k (*@$\varphi$@*) (*@$\iota$@*) h(*@$\iota$@*)F
    simp only [stepQ, div_one] at heq
    have hb_ne : (*@$\varphi$@*) (*@$\langle$@*)bL, hbF(*@$\rangle$@*) (*@$\neq$@*) 0 := (map_ne_zero (*@$\varphi$@*)).mpr (fun h => hb0 (congrArg (fun t => t.1.1) h))
    have hX_ne : (*@$\iota$@*) xL (*@$\neq$@*) 0 := (map_ne_zero (*@$\iota$@*)).mpr (fun h => hx0 (congrArg Subtype.val h))
    obtain (*@$\langle$@*)_, hres_ne, _, _(*@$\rangle$@*) := targetLocal_at_zero hb_ne hX_ne hordX
    rw [heq, laurentRes_C_mul, laurentRes_deriv_zero, mul_zero] at hres_ne
    exact hres_ne rfl
  | expInt =>
    -- Apply B11 at `z = xL` (`ord ((*@$\iota$@*) xL) > 0`).
    have hgL_alg_x : IsAlgebraic (subfieldAdjoin FL xL) gL :=
      mutual_algebraicity FL hxL_trans hgL_trans hxL_alg_g
    obtain (*@$\langle$@*)k, _, _, _, (*@$\varphi$@*), (*@$\iota$@*), h(*@$\iota$@*)F, hordX(*@$\rangle$@*) :=
      uniformization_at_zero_simple FL xL hxL_trans gL hgL_alg_x hgen_x
    have heq := htransfer k (*@$\varphi$@*) (*@$\iota$@*) h(*@$\iota$@*)F
    simp only [stepQ] at heq
    have hb_ne : (*@$\varphi$@*) (*@$\langle$@*)bL, hbF(*@$\rangle$@*) (*@$\neq$@*) 0 := (map_ne_zero (*@$\varphi$@*)).mpr (fun h => hb0 (congrArg (fun t => t.1.1) h))
    have hX_ne : (*@$\iota$@*) xL (*@$\neq$@*) 0 := (map_ne_zero (*@$\iota$@*)).mpr (fun h => hx0 (congrArg Subtype.val h))
    have hG_ne : (*@$\iota$@*) gL (*@$\neq$@*) 0 := (map_ne_zero (*@$\iota$@*)).mpr (fun h => hg0 (congrArg Subtype.val h))
    obtain (*@$\langle$@*)_, _, hcoeff_ne, hj(*@$\rangle$@*) := targetLocal_at_zero hb_ne hX_ne hordX
    rw [heq, coeff_C_mul, coeff_logDeriv_eq_zero_of_le_neg_two hG_ne hj, mul_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  | lambertLike =>
    -- Apply B11 at `z = gL` (`ord ((*@$\iota$@*) gL) > 0`) --- DISTINCT embedding from `z = xL`!
    obtain (*@$\langle$@*)k, _, _, _, (*@$\varphi$@*), (*@$\iota$@*), h(*@$\iota$@*)F, hordG(*@$\rangle$@*) :=
      uniformization_at_zero_simple FL gL hgL_trans xL hxL_alg_g hgen_g
    have heq := htransfer k (*@$\varphi$@*) (*@$\iota$@*) h(*@$\iota$@*)F
    have ha_ne : (*@$\varphi$@*) (*@$\langle$@*)aL, haF(*@$\rangle$@*) (*@$\neq$@*) 0 := (map_ne_zero (*@$\varphi$@*)).mpr (fun h => ha0 (congrArg (fun t => t.1.1) h))
    have hb_ne : (*@$\varphi$@*) (*@$\langle$@*)bL, hbF(*@$\rangle$@*) (*@$\neq$@*) 0 := (map_ne_zero (*@$\varphi$@*)).mpr (fun h => hb0 (congrArg (fun t => t.1.1) h))
    have hh_ne : (*@$\varphi$@*) (*@$\langle$@*)hL, hhF(*@$\rangle$@*) (*@$\neq$@*) 0 := (map_ne_zero (*@$\varphi$@*)).mpr (fun h => hh0 (congrArg (fun t => t.1.1) h))
    have hX_ne : (*@$\iota$@*) xL (*@$\neq$@*) 0 := (map_ne_zero (*@$\iota$@*)).mpr (fun h => hx0 (congrArg Subtype.val h))
    have hG_ne : (*@$\iota$@*) gL (*@$\neq$@*) 0 := (map_ne_zero (*@$\iota$@*)).mpr (fun h => hg0 (congrArg Subtype.val h))
    have hG1_ne : 1 + (*@$\iota$@*) gL (*@$\neq$@*) 0 := by
      have : 1 + (*@$\iota$@*) gL = (*@$\iota$@*) (1 + gL) := by simp
      rw [this]
      exact (map_ne_zero (*@$\iota$@*)).mpr (fun h => hg1 (congrArg Subtype.val h))
    -- Simplify `RHS = C h * (G' + G' / G)`.
    have hrhs : laurentDeriv k ((*@$\iota$@*) gL) / stepQ .lambertLike ((*@$\iota$@*) gL) =
        laurentDeriv k ((*@$\iota$@*) gL) + laurentDeriv k ((*@$\iota$@*) gL) / (*@$\iota$@*) gL := by
      simp only [stepQ]
      field_simp [hG_ne, hG1_ne]
      ring
    rw [hrhs] at heq
    apply targetLocal_no_simple_pole ha_ne hb_ne hX_ne
    rw [heq]
    constructor
    (*@$\cdot$@*) rw [laurentRes_C_mul, laurentRes_add, laurentRes_deriv_zero, zero_add,
        laurentRes_logDeriv hG_ne]
      have hm_ne : (((*@$\iota$@*) gL).order : k) (*@$\neq$@*) 0 := by exact_mod_cast (ne_of_gt hordG)
      exact mul_ne_zero hh_ne hm_ne
    (*@$\cdot$@*) intro j hj
      rcases psToL_of_order_nonneg (le_of_lt hordG) with (*@$\langle$@*)p, hp(*@$\rangle$@*)
      rw [coeff_C_mul, coeff_add, coeff_logDeriv_eq_zero_of_le_neg_two hG_ne hj, add_zero,
        hp, laurentDeriv_psToL, coeff_psToL_of_neg _ (by omega), mul_zero]

