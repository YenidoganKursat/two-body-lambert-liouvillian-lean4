/-- **Main Theorem C (`all_order_derivative_closure`, (*@\S{}@*)I.3 & (*@\S{}@*)III.2):**
On any open collision-free set `J (*@$\subseteq$@*) (*@$\mathbb{R}$@*)`, if `r, v : (*@$\mathbb{R}$@*) (*@$\to$@*) E` solve the Newtonian two-body ODE
`r' = v`, `v' = (-(*@$\mu$@*) / (*@$\|$@*)r(*@$\|$@*)(*@$^3$@*)) (*@$\cdot$@*) r` with energy constant `K = (*@$\|$@*)v t(*@$\|$@*)(*@$^2$@*) - 2(*@$\mu$@*) / (*@$\|$@*)r t(*@$\|$@*)`, then for
**every** `n : (*@$\mathbb{N}$@*)` and every `t (*@$\in$@*) J`, the standard physical `n`-th derivative `iteratedDeriv n r t`
satisfies:
`iteratedDeriv n r t = A_n((*@$\mu$@*), K, u(t), P(t)) (*@$\cdot$@*) r t + B_n((*@$\mu$@*), K, u(t), P(t)) (*@$\cdot$@*) v t`
with `A_n, B_n (*@$\in$@*) (*@$\mathbb{Z}$@*)[(*@$\mu$@*), K, u, P]`. -/
theorem main_theorem_C_iteratedDeriv
    {r v : (*@$\mathbb{R}$@*) (*@$\to$@*) E} {J : Set (*@$\mathbb{R}$@*)} (hJ : IsOpen J) {mu K : (*@$\mathbb{R}$@*)}
    (hne : (*@$\forall$@*) t (*@$\in$@*) J, r t (*@$\neq$@*) 0)
    (hr : (*@$\forall$@*) t (*@$\in$@*) J, HasDerivAt r (v t) t)
    (hv : (*@$\forall$@*) t (*@$\in$@*) J, HasDerivAt v ((-mu / (*@$\|$@*)r t(*@$\|$@*) ^ 3) (*@$\cdot$@*) r t) t)
    (hK : (*@$\forall$@*) t (*@$\in$@*) J, (*@$\|$@*)v t(*@$\|$@*) ^ 2 - 2 * mu / (*@$\|$@*)r t(*@$\|$@*) = K) :
    (*@$\forall$@*) (n : (*@$\mathbb{N}$@*)), (*@$\forall$@*) t (*@$\in$@*) J,
      iteratedDeriv n r t =
        TwoBodyPoly.evalReal mu K (1 / (*@$\|$@*)r t(*@$\|$@*)) (@inner (*@$\mathbb{R}$@*) E _ (r t) (v t)) (TwoBodyPoly.A n) (*@$\cdot$@*) r t +
        TwoBodyPoly.evalReal mu K (1 / (*@$\|$@*)r t(*@$\|$@*)) (@inner (*@$\mathbb{R}$@*) E _ (r t) (v t)) (TwoBodyPoly.B n) (*@$\cdot$@*) v t := by
  let u : (*@$\mathbb{R}$@*) (*@$\to$@*) (*@$\mathbb{R}$@*) := fun (*@$\tau$@*) => 1 / (*@$\|$@*)r (*@$\tau$@*)(*@$\|$@*)
  let P : (*@$\mathbb{R}$@*) (*@$\to$@*) (*@$\mathbb{R}$@*) := fun (*@$\tau$@*) => @inner (*@$\mathbb{R}$@*) E _ (r (*@$\tau$@*)) (v (*@$\tau$@*))
  have hu : (*@$\forall$@*) t (*@$\in$@*) J, HasDerivAt u (-(P t * u t ^ 3)) t := fun t ht =>
    hasDerivAt_inv_norm_twoBody (hr t ht) (hne t ht)
  have hP : (*@$\forall$@*) t (*@$\in$@*) J, HasDerivAt P (K + mu * u t) t := fun t ht => by
    have h := hasDerivAt_radialMomentum_twoBody (hr t ht) (hv t ht) (hne t ht)
    rw [hK t ht] at h
    convert h using 1
    simp [u, div_eq_mul_inv]
  intro n
  induction n with
  | zero =>
    intro t _
    simp [iteratedDeriv_zero, TwoBodyPoly.A_zero, TwoBodyPoly.B_zero]
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev_eq : iteratedDeriv n r =(*@$^f$@*)[nhds t]
        (fun (*@$\tau$@*) => TwoBodyPoly.evalReal mu K (u (*@$\tau$@*)) (P (*@$\tau$@*)) (TwoBodyPoly.A n) (*@$\cdot$@*) r (*@$\tau$@*) +
                  TwoBodyPoly.evalReal mu K (u (*@$\tau$@*)) (P (*@$\tau$@*)) (TwoBodyPoly.B n) (*@$\cdot$@*) v (*@$\tau$@*)) :=
      Filter.eventuallyEq_of_mem (hJ.mem_nhds ht) ih
    rw [hev_eq.deriv_eq]
    have hA := TwoBodyPoly.hasDerivAt_evalReal (hu t ht) (hP t ht) (TwoBodyPoly.A n)
    have hB := TwoBodyPoly.hasDerivAt_evalReal (hu t ht) (hP t ht) (TwoBodyPoly.B n)
    have hd : HasDerivAt
        (fun (*@$\tau$@*) => TwoBodyPoly.evalReal mu K (u (*@$\tau$@*)) (P (*@$\tau$@*)) (TwoBodyPoly.A n) (*@$\cdot$@*) r (*@$\tau$@*) +
                  TwoBodyPoly.evalReal mu K (u (*@$\tau$@*)) (P (*@$\tau$@*)) (TwoBodyPoly.B n) (*@$\cdot$@*) v (*@$\tau$@*))
        ((TwoBodyPoly.evalReal mu K (u t) (P t) (TwoBodyPoly.D (TwoBodyPoly.A n)) (*@$\cdot$@*) r t +
          TwoBodyPoly.evalReal mu K (u t) (P t) (TwoBodyPoly.A n) (*@$\cdot$@*) v t) +
         (TwoBodyPoly.evalReal mu K (u t) (P t) (TwoBodyPoly.D (TwoBodyPoly.B n)) (*@$\cdot$@*) v t +
          TwoBodyPoly.evalReal mu K (u t) (P t) (TwoBodyPoly.B n) (*@$\cdot$@*) ((-mu / (*@$\|$@*)r t(*@$\|$@*) ^ 3) (*@$\cdot$@*) r t))) t :=
      ((hA.smul (hr t ht)).add (hB.smul (hv t ht))).congr_deriv (by abel)
    rw [hd.deriv]
    rw [TwoBodyPoly.A_succ, TwoBodyPoly.B_succ]
    simp only [map_sub, map_add, map_mul, map_pow, TwoBodyPoly.evalReal_vMu, TwoBodyPoly.evalReal_vU]
    have hinv3 : -mu / (*@$\|$@*)r t(*@$\|$@*) ^ 3 = -(mu * u t ^ 3) := by
      simp only [u]; field_simp [norm_ne_zero_iff.mpr (hne t ht)]
    rw [hinv3, smul_smul, sub_smul, add_smul]
    module

