  have hH_trans : (*@$\forall$@*) F : Subfield (*@$\Omega$@*), Reachable D F (*@$\to$@*) (*@$\neg$@*) IsAlgebraic F H := fun F hRF =>
    target_transcendental_over_reachable Dy ha_const hb_const ha0 hb0 hH hden hODE
      (reachable_rescale h(*@$\alpha$@*)_const h(*@$\alpha$@*)0 hRF)
  have h(*@$\rho$@*)_trans : (*@$\forall$@*) F : Subfield (*@$\Omega$@*), Reachable D F (*@$\to$@*) (*@$\neg$@*) IsAlgebraic F (*@$\rho$@*) := by
    intro F hRF h(*@$\rho$@*)_alg
    let F(*@$\rho$@*) := subfieldAdjoin F (*@$\rho$@*)
    have hRF(*@$\rho$@*) : Reachable D F(*@$\rho$@*) := reachable_adjoin_algebraic hRF h(*@$\rho$@*)_alg
    have hcF(*@$\rho$@*) : D.constants (*@$\le$@*) F(*@$\rho$@*) := constants_le_of_reachable hRF(*@$\rho$@*)
    have hH_alg : IsAlgebraic F(*@$\rho$@*) H :=
      H_isAlgebraic_of_rho_mem (hcF(*@$\rho$@*) hRc) (hcF(*@$\rho$@*) hKc) (hcF(*@$\rho$@*) hkc) (hcF(*@$\rho$@*) hmuc) (hcF(*@$\rho$@*) hpc)
        (mem_subfieldAdjoin_self F (*@$\rho$@*)) hlead hquad
    exact hH_trans F(*@$\rho$@*) hRF(*@$\rho$@*) hH_alg
  have h(*@$\rho$@*)_not_mem : (*@$\forall$@*) F : Subfield (*@$\Omega$@*), Reachable D F (*@$\to$@*) (*@$\rho$@*) (*@$\notin$@*) F := fun F hRF hmem =>
    h(*@$\rho$@*)_trans F hRF (isAlgebraic_algebraMap ((*@$\langle$@*)(*@$\rho$@*), hmem(*@$\rangle$@*) : F))
  have hr_no : (*@$\neg$@*) (*@$\forall$@*) i : Fin 3, (*@$\exists$@*) F : Subfield (*@$\Omega$@*), Reachable D F (*@$\wedge$@*) r i (*@$\in$@*) F := by
    intro hall
    rcases hall 0 with (*@$\langle$@*)F(*@$_0$@*), hR(*@$_0$@*), hr(*@$_0$@*)(*@$\rangle$@*)
    rcases hall 1 with (*@$\langle$@*)F(*@$_1$@*), hR(*@$_1$@*), hr(*@$_1$@*)(*@$\rangle$@*)
    rcases hall 2 with (*@$\langle$@*)F(*@$_2$@*), hR(*@$_2$@*), hr(*@$_2$@*)(*@$\rangle$@*)
    let F := (F(*@$_0$@*) (*@$\sqcup$@*) F(*@$_1$@*)) (*@$\sqcup$@*) F(*@$_2$@*)
    have hRF : Reachable D F := reachable_sup (reachable_sup hR(*@$_0$@*) hR(*@$_1$@*)) hR(*@$_2$@*)
    have hm0 : r 0 (*@$\in$@*) F := (le_sup_left : F(*@$_0$@*) (*@$\sqcup$@*) F(*@$_1$@*) (*@$\le$@*) F) ((le_sup_left : F(*@$_0$@*) (*@$\le$@*) F(*@$_0$@*) (*@$\sqcup$@*) F(*@$_1$@*)) hr(*@$_0$@*))
    have hm1 : r 1 (*@$\in$@*) F := (le_sup_left : F(*@$_0$@*) (*@$\sqcup$@*) F(*@$_1$@*) (*@$\le$@*) F) ((le_sup_right : F(*@$_1$@*) (*@$\le$@*) F(*@$_0$@*) (*@$\sqcup$@*) F(*@$_1$@*)) hr(*@$_1$@*))
    have hm2 : r 2 (*@$\in$@*) F := (le_sup_right : F(*@$_2$@*) (*@$\le$@*) F) hr(*@$_2$@*)
    have hsq_mem : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 (*@$\in$@*) F :=
      F.add_mem (F.add_mem (F.pow_mem hm0 2) (F.pow_mem hm1 2)) (F.pow_mem hm2 2)
    have h(*@$\rho$@*)_alg : IsAlgebraic F (*@$\rho$@*) := by
      refine (*@$\langle$@*)Polynomial.X ^ 2 - Polynomial.C (*@$\langle$@*)r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2, hsq_mem(*@$\rangle$@*), ?_, ?_(*@$\rangle$@*)
      (*@$\cdot$@*) intro h0
        have := congrArg (fun Q => Q.coeff 2) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, (*@$\downarrow$@*)reduceIte, Polynomial.coeff_C,
          show (2 : (*@$\mathbb{N}$@*)) (*@$\neq$@*) 0 by decide, sub_zero, Polynomial.coeff_zero] at this
        exact one_ne_zero this
      (*@$\cdot$@*) simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        exact sub_eq_zero.mpr hnorm
    exact h(*@$\rho$@*)_trans F hRF h(*@$\rho$@*)_alg
  have hv_no : (*@$\neg$@*) (*@$\forall$@*) i : Fin 3, (*@$\exists$@*) F : Subfield (*@$\Omega$@*), Reachable D F (*@$\wedge$@*) v i (*@$\in$@*) F := by
    intro hall
    apply hr_no
    intro i
    rcases hall i with (*@$\langle$@*)Fi, hRi, hvi(*@$\rangle$@*)
    exact (*@$\langle$@*)subfieldAdjoin Fi (r i), reachable_adjoin_prim hRi hvi (hDr i),
      mem_subfieldAdjoin_self Fi (r i)(*@$\rangle$@*)
  have hacc_no : (*@$\neg$@*) (*@$\forall$@*) i : Fin 3, (*@$\exists$@*) F : Subfield (*@$\Omega$@*), Reachable D F (*@$\wedge$@*) acc i (*@$\in$@*) F := by
    intro hall
    apply hv_no
    intro i
    rcases hall i with (*@$\langle$@*)Fi, hRi, hai(*@$\rangle$@*)
    exact (*@$\langle$@*)subfieldAdjoin Fi (v i), reachable_adjoin_prim hRi hai (hDv i),
      mem_subfieldAdjoin_self Fi (v i)(*@$\rangle$@*)
  exact (*@$\langle$@*)hH_trans, h(*@$\rho$@*)_trans, h(*@$\rho$@*)_not_mem, hr_no, hv_no, hacc_no(*@$\rangle$@*)

