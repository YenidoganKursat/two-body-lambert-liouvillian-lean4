/-- **Main Theorem B (inductive form, B17--B19, UNCONDITIONAL):**
Let `((*@$\Omega$@*), D)` be a characteristic-zero differential field, `a, b (*@$\in$@*) D.constants` with `a (*@$\neq$@*) 0`
and `b (*@$\neq$@*) 0`, and `x (*@$\in$@*) (*@$\Omega$@*)` with `x (*@$\neq$@*) 0`, `a * x^2 + x - b (*@$\neq$@*) 0`, and
`D x = x^2 / (a * x^2 + x - b)`.
Then for **every** finite Lambert--Liouvillian tower `F` (`Reachable D F`), `x` is
**transcendental** over `F` (`(*@$\neg$@*) IsAlgebraic F x`). -/
theorem target_transcendental_over_reachable
    (D : FieldDerivation (*@$\Omega$@*)) {a b x : (*@$\Omega$@*)} {F : Subfield (*@$\Omega$@*)}
    (ha : a (*@$\in$@*) D.constants) (hb : b (*@$\in$@*) D.constants)
    (ha0 : a (*@$\neq$@*) 0) (hb0 : b (*@$\neq$@*) 0)
    (hx0 : x (*@$\neq$@*) 0) (hden : a * x ^ 2 + x - b (*@$\neq$@*) 0)
    (hODE : D x = Rtarget a b x)
    (hReach : Reachable D F) :
    (*@$\neg$@*) IsAlgebraic F x := by
  induction hReach with
  | base =>
    -- Base case over `D.constants`: `D x = Rtarget a b x (*@$\neq$@*) 0`, so `x` is transcendental (B02a).
    have hDx0 : D x (*@$\neq$@*) 0 := by rw [hODE]; exact Rtarget_ne_zero hx0 hden
    exact D.not_isAlgebraic_constants_of_ne_zero hDx0
  | @next F(*@$_1$@*) G(*@$_1$@*) hRF hstep ih =>
    cases hstep with
    | alg halg =>
      -- Algebraic step: transitivity of algebraicity (B18).
      intro hx_alg
      exact ih (isAlgebraic_trans_subfield halg.1 halg.2 hx_alg)
    | gen kind g c hc hG _ hDg =>
      rw [hG]
      by_cases hg_alg : IsAlgebraic F(*@$_1$@*) g
      (*@$\cdot$@*) -- Degenerate generator `g` already algebraic over previous field (B18 / T4).
        intro hx_alg
        apply ih
        refine isAlgebraic_trans_subfield (le_subfieldAdjoin F(*@$_1$@*) g) ?_ hx_alg
        intro z hz
        rcases exists_aeval_of_mem_subfieldAdjoin_algebraic F(*@$_1$@*) hg_alg hz with (*@$\langle$@*)p, rfl(*@$\rangle$@*)
        exact (isIntegral_aeval_poly hg_alg.isIntegral p).isAlgebraic
      (*@$\cdot$@*) -- Transcendental generator `g`: apply one-step obstruction B16.
        exact one_step_obstruction D F(*@$_1$@*) (baseOK_of_reachable hRF) kind
          ha hb ha0 hb0 hc ih hg_alg hODE hDg

