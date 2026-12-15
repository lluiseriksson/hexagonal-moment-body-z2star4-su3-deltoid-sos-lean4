import Envelope8

/-!
# Full Axiom Audit for `Envelope8` (M4 Paper #8)

Every main theorem across all seven modules MUST depend ONLY on standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`, ZERO `Lean.ofReduceBool` / `native_decide`).
-/

-- Module 1 & 2: Free-product Z_2^{*4} engine, Clifford twist, reflection bridge
#print axioms Envelope8.full5_hex6_cert_sound_perBlockZ
#print axioms Envelope8.cliffordTwist_isInv
#print axioms Envelope8.cliffordTwist_M2
#print axioms Envelope8.cliffordTwist_M3
#print axioms Envelope8.covReflection4_isInv
#print axioms Envelope8.covReflection4_hex_block_diag
#print axioms Envelope8.cell_hex_linear_of_pointwise

-- Theorem 1: Exact Hexagonal Joint Moment Body M_4(Z_2^{*4}) = H_4 & Corollaries
#print axioms Envelope8.cert_H4_edge3_bound
#print axioms Envelope8.cert_H4_edge2_bound
#print axioms Envelope8.hexagon_forward_inclusion
#print axioms Envelope8.hexagon_six_vertices_realized
#print axioms Envelope8.inv_rational_convex_comb
#print axioms Envelope8.alpha_max_u_infty_eq_16_9
#print axioms Envelope8.hexagon_strictly_improves_paper6_parabola
#print axioms Envelope8.two_inv_4d_su3_exact_closure
#print axioms Envelope8.hexagon_convex_avg

-- Theorem 2: Exact SU(3) Spectral-Deltoid Four-Square Theorem & U(128) Refutation
#print axioms Envelope8.su3_deltoid_four_squares
#print axioms Envelope8.su3_deltoid_nonneg
#print axioms Envelope8.su3_deltoid_eq_iff
#print axioms Envelope8.su3_deltoid_angles_nonneg
#print axioms Envelope8.su3_trace_lb_angles
#print axioms Envelope8.su3_matrix_eigen_angles
#print axioms Envelope8.su3_matrix_deltoid_nonneg
#print axioms Envelope8.su3_matrix_trace_lb
#print axioms Envelope8.u128_violates_su3_deltoid

-- Theorem 3: Breaking the Two-Invariant Barrier (-70921/6912) to > -10.10 & Separation > +6.49
#print axioms Envelope8.cert_SU3_3inv_bound
#print axioms Envelope8.cert_SU3_3inv_envelope
#print axioms Envelope8.su3_4d_floor_breaks_u128
#print axioms Envelope8.su3_4d_separation_gt_649
#print axioms Envelope8.four_cell_su3_floor_breaks_u128
#print axioms Envelope8.four_cell_su3_deltoid_nonneg
#print axioms Envelope8.four_cell_su3_trace_lb
#print axioms Envelope8.four_cell_su3_matrix_floor_breaks_u128

-- Theorem 4: Sharp Three-Invariant Non-Abelian SU(2) Obstruction Witness
#print axioms Envelope8.twistField_in_SU2
#print axioms Envelope8.twistField_plaq_mean
#print axioms Envelope8.twistField_hex_trace_all
#print axioms Envelope8.twistField_hex_mean
#print axioms Envelope8.pythagorean_triple_unit
#print axioms Envelope8.pythagorean_witness_bounds
#print axioms Envelope8.pythagorean_witness_matrix_bounds
#print axioms Envelope8.exact_cubic_root_obstruction
#print axioms Envelope8.exact_cubic_root_matrix_obstruction
