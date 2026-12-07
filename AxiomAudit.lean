import TwoBodyProof

/-!
# Axiom Audit for TwoBodyProof

Run with `lake env lean AxiomAudit.lean` to inspect every axiom depended on by every main
theorem and critical lemma. Only standard Lean core axioms (`propext`, `Classical.choice`,
`Quot.sound`) are permitted — NO `sorryAx`, NO custom axioms.
-/

-- Critical Algebra Lemmas (B01–B16)
#print axioms TwoBodyProof.algebraic_derivation_unique
#print axioms TwoBodyProof.FieldDerivation.stable_of_isAlgebraic
#print axioms TwoBodyProof.extend_derivation_simple_algebraic
#print axioms TwoBodyProof.mutual_algebraicity
#print axioms TwoBodyProof.exists_relative_derivation_constant_ratio
#print axioms TwoBodyProof.uniformization_at_zero_simple
#print axioms TwoBodyProof.uniformization_at_zero
#print axioms TwoBodyProof.laurentRes_deriv_zero
#print axioms TwoBodyProof.laurent_logDeriv_decomp
#print axioms TwoBodyProof.targetLocal_at_zero
#print axioms TwoBodyProof.targetLocal_no_simple_pole
#print axioms TwoBodyProof.transfer_relative_to_local
#print axioms TwoBodyProof.one_step_obstruction

-- Central Theorem B (B04, B17–B19)
#print axioms TwoBodyProof.lambert_w_ode
#print axioms TwoBodyProof.target_transcendental_over_reachable
#print axioms TwoBodyProof.target_not_mem_reachable
#print axioms TwoBodyProof.target_transcendental_over_base_var
#print axioms TwoBodyProof.main_theorem_B_finite_tower
#print axioms TwoBodyProof.main_theorem_B_mathlib_derivation

-- Analytic Bridge & Sharp Exceptions (B20–B23)
#print axioms TwoBodyProof.log_inverse_iff_target_ode
#print axioms TwoBodyProof.expression_to_tower
#print axioms TwoBodyProof.expression_not_eq_target
#print axioms TwoBodyProof.analytic_ode_solution_not_in_tower
#print axioms TwoBodyProof.analytic_log_inverse_not_in_tower
#print axioms TwoBodyProof.sharp_exception_b_zero
#print axioms TwoBodyProof.sharp_exception_a_zero
#print axioms TwoBodyProof.sharp_exception_both_zero
#print axioms TwoBodyProof.coalesced_critical_points_still_obstructed

-- Main Theorem A & Exceptions (A01–A29)
#print axioms TwoBodyProof.universal_norm_identity
#print axioms TwoBodyProof.univS_sq_eq
#print axioms TwoBodyProof.TwoBodyIVP.norm_candQ_eq
#print axioms TwoBodyProof.TwoBodyIVP.hasDerivAt_invS
#print axioms TwoBodyProof.TwoBodyIVP.hasDerivAt_physR
#print axioms TwoBodyProof.TwoBodyIVP.hasDerivAt_physV
#print axioms TwoBodyProof.TwoBodyIVP.unique_and_maximal
#print axioms TwoBodyProof.hyperfunction_clock_equation
#print axioms TwoBodyProof.zero_energy_cardano_solution
#print axioms TwoBodyProof.tendsto_univ_K_zero
#print axioms TwoBodyProof.zero_energy_clock_implicit_limit
#print axioms TwoBodyProof.analyticAt_univS_joint
#print axioms TwoBodyProof.analyticAt_invS
#print axioms TwoBodyProof.analyticAt_physR_physV_physA
#print axioms TwoBodyProof.zero_energy_clock_analytic_implicit
#print axioms TwoBodyProof.circular_orbit_exact
#print axioms TwoBodyProof.radial_invariant
#print axioms TwoBodyProof.global_collision_free_of_hSq_pos
#print axioms TwoBodyProof.collision_local_asymptotic
#print axioms TwoBodyProof.absolute_two_body_positions

-- Main Theorem C (C01–C04)
#print axioms TwoBodyProof.main_theorem_C_iteratedDeriv
#print axioms TwoBodyProof.TwoBodyPoly.table_C04_6
#print axioms TwoBodyProof.physical_jerk_formula
#print axioms TwoBodyProof.physical_snap_formula

-- Main Theorem D (D01–D08)
#print axioms TwoBodyProof.canonical_ab_eq_neg_quarter_eccSq
#print axioms TwoBodyProof.lrl_eccentricity_norm_sq
#print axioms TwoBodyProof.eccSq_eq_zero_iff
#print axioms TwoBodyProof.main_theorem_D_abstract
#print axioms TwoBodyProof.main_theorem_D_physical_3D
#print axioms TwoBodyProof.single_parameter_hyperfunction_reduction
