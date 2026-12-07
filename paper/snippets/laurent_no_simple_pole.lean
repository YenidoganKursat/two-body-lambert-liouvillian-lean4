/-- **B13 (at a unit `X.order = 0`):** `targetLocal a b X` has zero residue (in fact is regular). -/
theorem targetLocal_at_unit (a b : k) {X : k(*@$(\!($@*)X(*@$)\!)$@*)} (hX : X (*@$\neq$@*) 0) (h0 : X.order = 0) :
    laurentRes (targetLocal a b X) = 0 := by
  rw [targetLocal_decomp a b hX, laurentRes_add, laurentRes_add,
    laurentRes_C_mul, laurentRes_C_mul, laurentRes_deriv_zero, laurentRes_deriv_zero,
    mul_zero, mul_zero, zero_add, zero_add, laurentRes_logDeriv hX, h0, Int.cast_zero]

/-- **B13 (no simple pole):** For `a, b (*@$\in$@*) k*` and `X (*@$\neq$@*) 0`, `targetLocal a b X` never has a
simple pole (`res (*@$\neq$@*) 0` together with `coeff j = 0` for all `j (*@$\le$@*) -2`). -/
theorem targetLocal_no_simple_pole [CharZero k] {a b : k} (ha : a (*@$\neq$@*) 0) (hb : b (*@$\neq$@*) 0)
    {X : k(*@$(\!($@*)X(*@$)\!)$@*)} (hX : X (*@$\neq$@*) 0) :
    (*@$\neg$@*) (laurentRes (targetLocal a b X) (*@$\neq$@*) 0 (*@$\wedge$@*)
       (*@$\forall$@*) j : (*@$\mathbb{Z}$@*), j (*@$\le$@*) -2 (*@$\to$@*) (targetLocal a b X).coeff j = 0) := by
  rintro (*@$\langle$@*)hres, hno(*@$\rangle$@*)
  rcases lt_trichotomy X.order 0 with hneg | h0 | hpos
  (*@$\cdot$@*) obtain (*@$\langle$@*)hc, hj(*@$\rangle$@*) := targetLocal_at_pole ha hX hneg
    exact hc (hno _ hj)
  (*@$\cdot$@*) exact hres (targetLocal_at_unit a b hX h0)
  (*@$\cdot$@*) obtain (*@$\langle$@*)_, _, hc, hj(*@$\rangle$@*) := targetLocal_at_zero hb hX hpos
    exact hc (hno _ hj)

end LaurentCalculus
