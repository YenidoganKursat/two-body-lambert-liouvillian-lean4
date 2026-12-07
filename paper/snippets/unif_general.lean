/-- **B11 (`uniformization_at_zero`, general finite-extension form):**
Same statement for an arbitrary `FiniteDimensional (subfieldAdjoin F z) L` (using the
primitive element theorem in characteristic zero). -/
theorem uniformization_at_zero.{u} {L : Type u} [Field L] [CharZero L]
    (F : Subfield L) (z : L) (hz : (*@$\neg$@*) IsAlgebraic F z)
    [FiniteDimensional (subfieldAdjoin F z) L] :
    (*@$\exists$@*) (k : Type u) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k)
      ((*@$\varphi$@*) : F (*@$\to$@*)+* k) ((*@$\iota$@*) : L (*@$\to$@*)+* k(*@$(\!($@*)X(*@$)\!)$@*)),
      ((*@$\forall$@*) a : F, (*@$\iota$@*) a.1 = HahnSeries.C ((*@$\varphi$@*) a)) (*@$\wedge$@*)
      0 < ((*@$\iota$@*) z).order := by
  have : CharZero (subfieldAdjoin F z) := RingHom.charZero (subfieldAdjoin F z).subtype
  obtain (*@$\langle$@*)w, hw_gen(*@$\rangle$@*) := Field.exists_primitive_element (subfieldAdjoin F z) L
  have hw_alg : IsAlgebraic (subfieldAdjoin F z) w :=
    (Algebra.IsIntegral.isIntegral w).isAlgebraic
  have hgen : subfieldAdjoin (subfieldAdjoin F z) w = (*@$\top$@*) := by
    rw [subfieldAdjoin_eq_adjoin_toSubfield, hw_gen]
    rfl
  exact uniformization_at_zero_simple F z hz w hw_alg hgen

