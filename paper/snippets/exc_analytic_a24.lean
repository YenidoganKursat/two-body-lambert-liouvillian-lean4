  let e : ((*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*)) (*@$\simeq$@*)L[(*@$\mathbb{R}$@*)] ((*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*)) :=
    { toFun := fun v => (v.1, (*@$\alpha$@*) * v.1 + (*@$\beta$@*) * v.2)
      invFun := fun w => (w.1, (w.2 - (*@$\alpha$@*) * w.1) / (*@$\beta$@*))
      map_add' := fun u v => by ext; rfl; dsimp; ring
      map_smul' := fun c v => by ext; rfl; dsimp; ring
      left_inv := fun (*@$\langle$@*)u, v(*@$\rangle$@*) => by ext; rfl; dsimp; field_simp [h(*@$\beta$@*)_ne]; ring
      right_inv := fun (*@$\langle$@*)u, w(*@$\rangle$@*) => by ext; rfl; dsimp; field_simp [h(*@$\beta$@*)_ne]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hfderiv_eq : fderiv (*@$\mathbb{R}$@*) (*@$\Phi$@*) (0, s(*@$_0$@*)) = e.toContinuousLinearMap := by
    have h(*@$\Phi$@*)_fd : HasFDerivAt (*@$\Phi$@*) (ContinuousLinearMap.fst (*@$\mathbb{R}$@*) (*@$\mathbb{R}$@*) (*@$\mathbb{R}$@*) |>.prod
        (fderiv (*@$\mathbb{R}$@*) (fun q : (*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*) => F q.1 q.2) (0, s(*@$_0$@*)))) (0, s(*@$_0$@*)) :=
      (hasFDerivAt_fst ((*@$\mathbb{k}$@*) := (*@$\mathbb{R}$@*)) (E := (*@$\mathbb{R}$@*)) (F := (*@$\mathbb{R}$@*))).prodMk hF_fd.hasFDerivAt
    rw [h(*@$\Phi$@*)_fd.fderiv]
    apply ContinuousLinearMap.ext
    rintro (*@$\langle$@*)u, v(*@$\rangle$@*)
    ext
    (*@$\cdot$@*) rfl
    (*@$\cdot$@*) have hdecomp : (u, v) = u (*@$\cdot$@*) ((1 : (*@$\mathbb{R}$@*)), (0 : (*@$\mathbb{R}$@*))) + v (*@$\cdot$@*) ((0 : (*@$\mathbb{R}$@*)), (1 : (*@$\mathbb{R}$@*))) := by
        ext <;> simp
      change (fderiv (*@$\mathbb{R}$@*) (fun q : (*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*) => F q.1 q.2) (0, s(*@$_0$@*))) (u, v) = (*@$\alpha$@*) * u + (*@$\beta$@*) * v
      rw [hdecomp, map_add, map_smul, map_smul, hFs]
      simp only [(*@$\alpha$@*), smul_eq_mul]; ring
  have hstrict : HasStrictFDerivAt (*@$\Phi$@*) e.toContinuousLinearMap (0, s(*@$_0$@*)) := by
    rw [(*@$\leftarrow$@*) hfderiv_eq]; exact h(*@$\Phi$@*)_an.hasStrictFDerivAt
  let H := hstrict.toOpenPartialHomeomorph (*@$\Phi$@*)
  have hmem_src : (0, s(*@$_0$@*)) (*@$\in$@*) H.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hsymm_an : AnalyticAt (*@$\mathbb{R}$@*) H.symm (0, (*@$\Delta$@*)t) := by
    rcases h(*@$\Phi$@*)_an with (*@$\langle$@*)p, hp(*@$\rangle$@*)
    have h1 : (continuousMultilinearCurryFin1 (*@$\mathbb{R}$@*) ((*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*)) ((*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*))) (p 1) = e.toContinuousLinearMap :=
      hp.hasFDerivAt.unique hstrict.hasFDerivAt
    have hp1 : p 1 =
        (continuousMultilinearCurryFin1 (*@$\mathbb{R}$@*) ((*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*)) ((*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*))).symm e.toContinuousLinearMap := by
      rw [(*@$\leftarrow$@*) h1]
      exact ((continuousMultilinearCurryFin1 (*@$\mathbb{R}$@*) ((*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*)) ((*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*))).symm_apply_apply (p 1)).symm
    have hser := H.hasFPowerSeriesAt_symm hmem_src hp hp1
    have hH0 : H (0, s(*@$_0$@*)) = (0, (*@$\Delta$@*)t) := h(*@$\Phi$@*)0
    rw [hH0] at hser
    exact hser.analyticAt
  have hsymm0 : H.symm (0, (*@$\Delta$@*)t) = (0, s(*@$_0$@*)) := by
    rw [(*@$\leftarrow$@*) h(*@$\Phi$@*)0]
    exact H.left_inv hmem_src
  refine (*@$\langle$@*)fun q => (H.symm q).2, analyticAt_snd.comp hsymm_an, by simp [hsymm0], ?_(*@$\rangle$@*)
  have hrho_cont : Continuous (fun q : (*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*) => rho q.1 q.2) :=
    (continuous_const.add (continuous_const.mul continuous_univS_joint)).add
      (((continuous_const.mul continuous_fst).add continuous_const).mul continuous_univC_joint)
  have hmem_tgt : (0, (*@$\Delta$@*)t) (*@$\in$@*) H.target := by
    rw [(*@$\leftarrow$@*) h(*@$\Phi$@*)0]; exact H.map_source hmem_src
  have hrho_ev : (*@$\forall$@*)(*@$^f$@*) q : (*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*) in (*@$\mathcal{N}$@*) (0, (*@$\Delta$@*)t), 0 < rho (H.symm q).1 (H.symm q).2 := by
    have hcont_comp : ContinuousAt (fun q : (*@$\mathbb{R}$@*) (*@$\times$@*) (*@$\mathbb{R}$@*) => rho (H.symm q).1 (H.symm q).2) (0, (*@$\Delta$@*)t) :=
      hrho_cont.continuousAt.comp hsymm_an.continuousAt
    exact hcont_comp.eventually (isOpen_Ioi.mem_nhds (by simpa [hsymm0] using h(*@$\beta$@*)_pos))
  filter_upwards [H.open_target.mem_nhds hmem_tgt, hrho_ev] with q hq hposq
  have hrinv : (*@$\Phi$@*) (H.symm q) = q := H.right_inv hq
  have hfst : (H.symm q).1 = q.1 := by simpa [(*@$\Phi$@*)] using congrArg Prod.fst hrinv
  have hsnd : F (H.symm q).1 (H.symm q).2 = q.2 := by simpa [(*@$\Phi$@*)] using congrArg Prod.snd hrinv
  rw [hfst] at hsnd hposq
  exact (*@$\langle$@*)hsnd, hposq(*@$\rangle$@*)

