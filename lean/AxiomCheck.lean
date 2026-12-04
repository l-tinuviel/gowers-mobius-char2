/-
  Axiom & zero-sorry audit script for all flagship theorems of GowersMobius (Paper A).
  Run with `lake env lean AxiomCheck.lean`.
-/
import GowersMobius

#print axioms GowersMobius.cauchy_schwarz_int
#print axioms GowersMobius.sq_sum_le_length_mul_sum_sq
#print axioms GowersMobius.sum_pair_full_group
#print axioms GowersMobius.sum_sq_subgroup_avg
#print axioms GowersMobius.single_step_subgroup_domination
#print axioms GowersMobius.gowers_subgroup_domination
#print axioms GowersMobius.u3_n4_rational_chain
#print axioms GowersMobius.hasAddDegLe_iterDiff
#print axioms GowersMobius.affine_hom_of_deg_le_one
#print axioms GowersMobius.nonclassical_phase_reduces_to_two_torsion
#print axioms GowersMobius.single_bit_z4_deg_two
#print axioms GowersMobius.recombine_even_odd
#print axioms GowersMobius.derivChar2_eq_oddPart_sq
#print axioms GowersMobius.frob_sq_add
#print axioms GowersMobius.polyFrobSq_add
#print axioms GowersMobius.polyMul_self_eq_polyFrobSq
#print axioms GowersMobius.oddPart_add_square
#print axioms GowersMobius.char2_square_mod_pi_sq
#print axioms GowersMobius.common_kernel_gcd_reduction
#print axioms GowersMobius.signIndicatorProd_exact
#print axioms GowersMobius.gram_schur_inequality
#print axioms GowersMobius.bw_linearity_obstruction_product
