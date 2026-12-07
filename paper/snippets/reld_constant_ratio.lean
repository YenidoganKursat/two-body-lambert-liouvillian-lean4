  -- B09: `hL = Starget aL bL xL * (*@$\delta$@*) xL` satisfies `DL hL = 0` and `hL (*@$\neq$@*) 0`.
  have hxL0 : xL (*@$\neq$@*) 0 := fun h => hx0 (congrArg Subtype.val h)
  have hdenL : aL * xL ^ 2 + xL - bL (*@$\neq$@*) 0 := fun h => hden (congrArg Subtype.val h)
  have hDL_x : DL xL = Rtarget aL bL xL := Subtype.ext (by
    simpa [DL, Rtarget, aL, bL, xL] using hODE_x)
  let hL : L := Starget aL bL xL * (*@$\delta$@*) xL
  have hDL_a : DL aL = 0 := Subtype.ext ha
  have hDL_b : DL bL = 0 := Subtype.ext hb
  have h(*@$\delta$@*)_a : (*@$\delta$@*) aL = 0 := Subtype.ext (h(*@$\delta$@*)_F a haF)
  have h(*@$\delta$@*)_b : (*@$\delta$@*) bL = 0 := Subtype.ext (h(*@$\delta$@*)_F b hbF)
  have hS_prod : Starget aL bL xL * DL xL = 1 := by
    rw [hDL_x]
    exact Starget_mul_Rtarget hxL0 hdenL
  have h(*@$\delta$@*)_prod : (*@$\delta$@*) (Starget aL bL xL) * DL xL + Starget aL bL xL * (*@$\delta$@*) (DL xL) = 0 := by
    rw [(*@$\leftarrow$@*) (*@$\delta$@*).leibniz, hS_prod, (*@$\delta$@*).map_one]
  have hDL_hL : DL hL = 0 := by
    simp only [hL, DL.leibniz, hDL_(*@$\delta$@*)x]
    have hsub : Starget aL bL xL * (*@$\delta$@*) (DL xL) = -((*@$\delta$@*) (Starget aL bL xL) * DL xL) :=
      eq_neg_of_add_eq_zero_right h(*@$\delta$@*)_prod
    rw [hsub, map_Starget DL hDL_a hDL_b hxL0, map_Starget (*@$\delta$@*) h(*@$\delta$@*)_a h(*@$\delta$@*)_b hxL0]
    ring
  have hhL_ne : hL (*@$\neq$@*) 0 := mul_ne_zero (Starget_ne_zero hxL0 hdenL) h(*@$\delta$@*)x_ne
  refine (*@$\langle$@*)(*@$\delta$@*), hL.1, congrArg Subtype.val hDL_hL, fun h => hhL_ne (Subtype.ext h),
    h(*@$\delta$@*)_F, h(*@$\delta$@*)_g, ?_(*@$\rangle$@*)
  have heq : (*@$\delta$@*) xL = hL * Rtarget aL bL xL := by
    simp only [hL]
    calc (*@$\delta$@*) xL = 1 * (*@$\delta$@*) xL := (one_mul _).symm
      _ = (Starget aL bL xL * Rtarget aL bL xL) * (*@$\delta$@*) xL := by rw [Starget_mul_Rtarget hxL0 hdenL]
      _ = Starget aL bL xL * (*@$\delta$@*) xL * Rtarget aL bL xL := by ring
  simpa [Rtarget, aL, bL, xL] using congrArg Subtype.val heq

