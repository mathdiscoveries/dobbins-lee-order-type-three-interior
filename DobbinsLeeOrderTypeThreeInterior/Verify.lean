/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DobbinsLeeOrderTypeThreeInterior

/-!
# Axiom Verification Audit for `DobbinsLeeOrderTypeThreeInterior`

Prints the Lean 4 kernel axioms used by each explicitly listed public `theorem` and `lemma`
declaration across the implementation modules of `DobbinsLeeOrderTypeThreeInterior`
(48 explicitly listed public theorems and lemmas; excluding compiler-generated auxiliary
theorems such as `*.eq_1` and the calibration suite in `Sanity.lean`). A clean audit must show ONLY Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or any custom axiom.
-/

-- ChirotopeTheory.lean (22 public theorems and lemmas)
#print axioms DobbinsLeeOrderTypeThreeInterior.grassmann_plucker_det
#print axioms DobbinsLeeOrderTypeThreeInterior.affine_circuit_det
#print axioms DobbinsLeeOrderTypeThreeInterior.orientDet_swap12
#print axioms DobbinsLeeOrderTypeThreeInterior.orientDet_swap23
#print axioms DobbinsLeeOrderTypeThreeInterior.orientDet_reflect
#print axioms DobbinsLeeOrderTypeThreeInterior.alt_self_12
#print axioms DobbinsLeeOrderTypeThreeInterior.alt_self_23
#print axioms DobbinsLeeOrderTypeThreeInterior.alt_self_13
#print axioms DobbinsLeeOrderTypeThreeInterior.alt_swap12
#print axioms DobbinsLeeOrderTypeThreeInterior.alt_swap23
#print axioms DobbinsLeeOrderTypeThreeInterior.alt_cycle1
#print axioms DobbinsLeeOrderTypeThreeInterior.alt_cycle2
#print axioms DobbinsLeeOrderTypeThreeInterior.alt_swap13
#print axioms DobbinsLeeOrderTypeThreeInterior.alt_simple_range
#print axioms DobbinsLeeOrderTypeThreeInterior.threeTermGP_implies_generalGP
#print axioms DobbinsLeeOrderTypeThreeInterior.threeTermGP_implies_exchangeB2
#print axioms DobbinsLeeOrderTypeThreeInterior.hullExtreme_not_triangleInterior
#print axioms DobbinsLeeOrderTypeThreeInterior.triangleInterior_not_covectorExtreme
#print axioms DobbinsLeeOrderTypeThreeInterior.hull_covector_extreme
#print axioms DobbinsLeeOrderTypeThreeInterior.hull_all_plus_covector
#print axioms DobbinsLeeOrderTypeThreeInterior.realizes_threeTermGP
#print axioms DobbinsLeeOrderTypeThreeInterior.realizes_acyclic

-- U0095Axioms.lean (16 public theorems and lemmas)
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095Chi_matches_str
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095SortedSign_pm1
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_alternating
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_simple
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_threeTermGP
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_acyclic
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_hull_edge
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_hull_pred_edge
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_generalGP
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_exchangeB2
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_all_plus_covector
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_is_simple_abstract_order_type
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_interior_9
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_interior_10
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_interior_11
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_extreme_and_interior

-- Certificate.lean (4 public theorems and lemmas)
#print axioms DobbinsLeeOrderTypeThreeInterior.absDetTriple_sort3
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_not_realizable
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095_mirror_not_realizable
#print axioms DobbinsLeeOrderTypeThreeInterior.dobbins_lee_question_4_5_false

-- NearMiss.lean (6 public theorems and lemmas)
#print axioms DobbinsLeeOrderTypeThreeInterior.orientDet_nearMiss_eq_cast
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095Neighbour_alternating
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095Neighbour_simple
#print axioms DobbinsLeeOrderTypeThreeInterior.u0095Neighbour_all_plus_covector
#print axioms DobbinsLeeOrderTypeThreeInterior.nearMiss_realizes_neighbour
#print axioms DobbinsLeeOrderTypeThreeInterior.nearMiss_agrees_except_9_10_11
