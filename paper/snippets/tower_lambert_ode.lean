/-- **B04 (Lambert W differential relation):** If `g` and `e` satisfy `g * e = h` and
`D e = e * D g` (i.e. `g = W(h)` and `e = exp(g)`), with `h (*@$\neq$@*) 0` and `1 + g (*@$\neq$@*) 0`, then
`D g = (D h / h) * (g / (1 + g))`. Note: division by `g` is NOT even required! -/
theorem lambert_w_ode (D : FieldDerivation (*@$\Omega$@*)) {g e h : (*@$\Omega$@*)}
    (hW : g * e = h) (hexp : D e = e * D g) (hh : h (*@$\neq$@*) 0) (hg1 : 1 + g (*@$\neq$@*) 0) :
    D g = (D h / h) * stepQ .lambertLike g := by
  have h1 : D h = e * (1 + g) * D g := by
    rw [(*@$\leftarrow$@*) hW, D.leibniz, hexp]; ring
  have h2 : g * D h = h * (1 + g) * D g := by
    calc g * D h = g * (e * (1 + g) * D g) := by rw [h1]
      _ = (g * e) * (1 + g) * D g := by ring
      _ = h * (1 + g) * D g := by rw [hW]
  simp only [stepQ]
  field_simp [hh, hg1]
  linear_combination h2.symm

