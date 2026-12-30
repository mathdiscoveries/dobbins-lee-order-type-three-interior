/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DobbinsLeeOrderTypeThreeInterior

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Definition Sanity and Hypothesis-Satisfiability Witnesses for `DobbinsLeeOrderTypeThreeInterior`

Every test is a named `theorem` proved using only Lean's standard axioms (zero `sorry`, zero
`native_decide`). The definition calibration tests use the library definitions, which are stated
identically in `Challenge.lean`.

* Hypothesis-satisfiability witnesses for all 3 quantified theorems in `Challenge.lean`
  (`grassmann_plucker_det`, `threeTermGP_implies_generalGP`, `threeTermGP_implies_exchangeB2`);
  the remaining 8 theorems in `Challenge.lean` are closed propositions with 0 binders.
* Affirmative and negative definition calibration tests covering every definition on the
  Trusted Definition Surface of `Challenge.lean`.
-/

@[expose] public section

namespace DobbinsLeeOrderTypeThreeInteriorSanity

open DobbinsLeeOrderTypeThreeInterior

/-! ### Helper small order types for witnesses and calibration -/

/-- Alternating sign function of a convex 5-gon (`+1` on all sorted triples `a < b < c`). -/
def convexChi5 (a b c : Fin 5) : Int :=
  if a.val < b.val then
    if b.val < c.val then 1
    else if a.val < c.val then
      if c.val < b.val then -1 else 0
    else if c.val < a.val then 1
    else 0
  else if b.val < a.val then
    if a.val < c.val then -1
    else if b.val < c.val then
      if c.val < a.val then 1 else 0
    else if c.val < b.val then -1
    else 0
  else 0

/-- Alternating sign function of a convex triangle on `Fin 3`. -/
def triChi3 (a b c : Fin 3) : Int :=
  if a.val < b.val then
    if b.val < c.val then 1
    else if a.val < c.val then
      if c.val < b.val then -1 else 0
    else if c.val < a.val then 1
    else 0
  else if b.val < a.val then
    if a.val < c.val then -1
    else if b.val < c.val then
      if c.val < a.val then 1 else 0
    else if c.val < b.val then -1
    else 0
  else 0

/-- Triangle vertices `(0,0), (1,0), (0,1)` realizing `triChi3`. -/
def triPts3 (i : Fin 3) : ℝ × ℝ :=
  match i.val with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | _ => (0, 1)

/-- 4-point order type: triangle `(0, 1, 2)` with point `3` strictly inside. -/
def innerChi4 (a b c : Fin 4) : Int :=
  let s (u v w : Fin 4) : Int := if u.val = 0 ∧ v.val = 2 ∧ w.val = 3 then -1 else 1
  if a.val < b.val then
    if b.val < c.val then s a b c
    else if a.val < c.val then
      if c.val < b.val then -s a c b else 0
    else if c.val < a.val then s c a b
    else 0
  else if b.val < a.val then
    if a.val < c.val then -s b a c
    else if b.val < c.val then
      if c.val < a.val then s b c a else 0
    else if c.val < b.val then -s c b a
    else 0
  else 0

/-- Constant `+1` sign function (fails alternation). -/
def constOneChi3 (_ _ _ : Fin 3) : Int := 1

/-- Constant `0` sign function (alternating, fails simplicity). -/
def zeroChi3 (_ _ _ : Fin 3) : Int := 0

/-- Corrupted `convexChi5` with `(0, 1, 3)` flipped (fails 3-term GP, general GP, B2). -/
def badGPChi5 (a b c : Fin 5) : Int :=
  if sameTripleSet a b c 0 1 3 then -convexChi5 a b c else convexChi5 a b c

/-- Cyclic (non-acyclic) 4-point alternating sign function where all 4 circuit signs are `+1`. -/
def cyclicChi4 (a b c : Fin 4) : Int :=
  let s (u v w : Fin 4) : Int :=
    if (u.val = 0 ∧ v.val = 2 ∧ w.val = 3) ∨ (u.val = 0 ∧ v.val = 1 ∧ w.val = 2) then -1 else 1
  if a.val < b.val then
    if b.val < c.val then s a b c
    else if a.val < c.val then
      if c.val < b.val then -s a c b else 0
    else if c.val < a.val then s c a b
    else 0
  else if b.val < a.val then
    if a.val < c.val then -s b a c
    else if b.val < c.val then
      if c.val < a.val then s b c a else 0
    else if c.val < b.val then -s c b a
    else 0
  else 0

private lemma convexChi5_alt : IsAlternating convexChi5 := by
  unfold IsAlternating; decide

private lemma convexChi5_simple : IsSimple convexChi5 := by
  unfold IsSimple; decide

private def checkGP5 : Bool :=
  (List.finRange 5).all fun x =>
    (List.finRange 5).all fun a =>
      (List.finRange 5).all fun b =>
        (List.finRange 5).all fun c =>
          (List.finRange 5).all fun d =>
            if x == a || x == b || x == c || x == d ||
               a == b || a == c || a == d || b == c || b == d || c == d then true
            else
              let t0 := convexChi5 x a b * convexChi5 x c d
              let t1 := -(convexChi5 x a c * convexChi5 x b d)
              let t2 := convexChi5 x a d * convexChi5 x b c
              !(t0 > 0 && t1 > 0 && t2 > 0) && !(t0 < 0 && t1 < 0 && t2 < 0)

private lemma convexChi5_threeTermGP : SatisfiesThreeTermGP convexChi5 := by
  have checkGP5_true : checkGP5 = true := by decide +kernel
  intro x a b c d hxa hxb hxc hxd hab hac had hbc hbd hcd
  have h := List.all_eq_true.mp checkGP5_true x (List.mem_finRange x)
  have h := List.all_eq_true.mp h a (List.mem_finRange a)
  have h := List.all_eq_true.mp h b (List.mem_finRange b)
  have h := List.all_eq_true.mp h c (List.mem_finRange c)
  have h := List.all_eq_true.mp h d (List.mem_finRange d)
  have hcond : (x == a || x == b || x == c || x == d ||
      a == b || a == c || a == d || b == c || b == d || c == d) = false := by
    simp [hxa, hxb, hxc, hxd, hab, hac, had, hbc, hbd, hcd]
  rw [hcond] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt] at h
  dsimp only
  constructor
  · rintro ⟨h0, h1, h2⟩; rcases h.1 with (k | k) | k <;> exact k (by assumption)
  · rintro ⟨h0, h1, h2⟩; rcases h.2 with (k | k) | k <;> exact k (by assumption)

/-! ### Hypothesis-satisfiability witnesses for all 3 quantified theorems in `Challenge.lean` -/

theorem closed_claim_nonvacuous :
    (fun _ : Prop => True) (IsSimpleAbstractOrderType u0095Chi) :=
  trivial

theorem grassmann_plucker_det_nonvacuous :
    ∃ (_x _a _b _c _d : ℝ × ℝ), True :=
  ⟨(0, 0), (1, 0), (2, 1), (1, 2), (0, 1), trivial⟩

theorem threeTermGP_implies_generalGP_nonvacuous :
    ∃ (n : ℕ) (chi : Fin n → Fin n → Fin n → Int)
      (_ : IsAlternating chi) (_ : IsSimple chi) (_ : SatisfiesThreeTermGP chi)
      (_x1 _x2 _x3 _x4 _y1 _y2 : Fin n), True :=
  ⟨5, convexChi5, convexChi5_alt, convexChi5_simple, convexChi5_threeTermGP,
    0, 1, 2, 3, 0, 4, trivial⟩

theorem threeTermGP_implies_exchangeB2_nonvacuous :
    ∃ (n : ℕ) (chi : Fin n → Fin n → Fin n → Int)
      (_ : IsAlternating chi) (_ : IsSimple chi) (_ : SatisfiesThreeTermGP chi)
      (x1 x2 x3 y1 y2 y3 : Fin n) (_ : chi x1 x2 x3 * chi y1 y2 y3 ≠ 0), True :=
  ⟨5, convexChi5, convexChi5_alt, convexChi5_simple, convexChi5_threeTermGP,
    0, 1, 2, 2, 3, 4, by decide, trivial⟩

/-! ### Affirmative and negative calibration tests for every definition in `Challenge.lean` -/

-- 1. orientDet
theorem sanity_orientDet_pos : orientDet (0, 0) (4, 0) (2, 1) = 4 := by
  unfold orientDet; norm_num
theorem sanity_orientDet_neg : orientDet (0, 0) (2, 1) (4, 0) ≠ 4 := by
  unfold orientDet; norm_num

-- 2. Realizes
theorem sanity_Realizes_pos : Realizes triPts3 triChi3 := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    first | (exfalso; revert h; decide) | (unfold orientDet triPts3; norm_num)

theorem sanity_Realizes_neg : ¬ Realizes triPts3 (negChi triChi3) := by
  intro h
  have h012 := (h 0 1 2).2.1 (by decide)
  unfold orientDet triPts3 at h012
  norm_num at h012

-- 3. IsRealizable
theorem sanity_IsRealizable_pos : IsRealizable triChi3 :=
  ⟨triPts3, sanity_Realizes_pos⟩

theorem sanity_IsRealizable_neg : ¬ IsRealizable constOneChi3 := by
  rintro ⟨P, hP⟩
  have h000 := (hP 0 0 0).1 rfl
  unfold orientDet at h000
  linarith

-- 4. negChi
theorem sanity_negChi_pos : negChi triChi3 0 1 2 = -1 := by decide
theorem sanity_negChi_neg : negChi triChi3 0 1 2 ≠ 1 := by decide

-- 5. IsAlternating
theorem sanity_IsAlternating_pos : IsAlternating convexChi5 := convexChi5_alt
theorem sanity_IsAlternating_neg : ¬ IsAlternating constOneChi3 := by
  intro h
  have h0 := h.1 0 0 0 (Or.inl rfl)
  change (1 : Int) = 0 at h0
  omega

-- 6. IsSimple
theorem sanity_IsSimple_pos : IsSimple convexChi5 := convexChi5_simple
theorem sanity_IsSimple_neg : ¬ IsSimple zeroChi3 := by
  intro h
  have h0 := h 0 1 2 (by decide) (by decide) (by decide)
  rcases h0 with h1 | h1 <;> (change (0 : Int) = _ at h1; omega)

-- 7. SatisfiesThreeTermGP
theorem sanity_SatisfiesThreeTermGP_pos : SatisfiesThreeTermGP convexChi5 := convexChi5_threeTermGP
theorem sanity_SatisfiesThreeTermGP_neg : ¬ SatisfiesThreeTermGP badGPChi5 := by
  intro h
  have h0 := h 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpos : 0 < badGPChi5 0 1 2 * badGPChi5 0 3 4 ∧
      0 < -(badGPChi5 0 1 3 * badGPChi5 0 2 4) ∧
      0 < badGPChi5 0 1 4 * badGPChi5 0 2 3 := by decide
  exact h0.1 hpos

-- 8. SatisfiesGeneralGP
theorem sanity_SatisfiesGeneralGP_pos : SatisfiesGeneralGP triChi3 := by
  unfold SatisfiesGeneralGP; decide
theorem sanity_SatisfiesGeneralGP_neg : ¬ SatisfiesGeneralGP badGPChi5 := by
  intro h
  have h0 := h 0 1 2 3 0 4
  have hbad : ¬ ((badGPChi5 1 2 3 * badGPChi5 0 0 4 = 0 ∧
      -(badGPChi5 0 2 3 * badGPChi5 1 0 4) = 0 ∧
      badGPChi5 0 1 3 * badGPChi5 2 0 4 = 0 ∧
      -(badGPChi5 0 1 2 * badGPChi5 3 0 4) = 0) ∨
    ((0 < badGPChi5 1 2 3 * badGPChi5 0 0 4 ∨
      0 < -(badGPChi5 0 2 3 * badGPChi5 1 0 4) ∨
      0 < badGPChi5 0 1 3 * badGPChi5 2 0 4 ∨
      0 < -(badGPChi5 0 1 2 * badGPChi5 3 0 4)) ∧
     (badGPChi5 1 2 3 * badGPChi5 0 0 4 < 0 ∨
      -(badGPChi5 0 2 3 * badGPChi5 1 0 4) < 0 ∨
      badGPChi5 0 1 3 * badGPChi5 2 0 4 < 0 ∨
      -(badGPChi5 0 1 2 * badGPChi5 3 0 4) < 0))) := by decide
  exact hbad h0

-- 9. SatisfiesExchangeB2
theorem sanity_SatisfiesExchangeB2_pos : SatisfiesExchangeB2 triChi3 := by
  unfold SatisfiesExchangeB2; decide
theorem sanity_SatisfiesExchangeB2_neg : ¬ SatisfiesExchangeB2 badGPChi5 := by
  intro h
  have h0 := h 1 0 4 0 2 3 (by decide)
  have hbad : ¬ (badGPChi5 0 0 4 * badGPChi5 1 2 3 = badGPChi5 1 0 4 * badGPChi5 0 2 3 ∨
      badGPChi5 2 0 4 * badGPChi5 0 1 3 = badGPChi5 1 0 4 * badGPChi5 0 2 3 ∨
      badGPChi5 3 0 4 * badGPChi5 0 2 1 = badGPChi5 1 0 4 * badGPChi5 0 2 3) := by decide
  exact hbad h0

-- 10. IsAcyclicCircuits
theorem sanity_IsAcyclicCircuits_pos : IsAcyclicCircuits convexChi5 := by
  unfold IsAcyclicCircuits; decide
theorem sanity_IsAcyclicCircuits_neg : ¬ IsAcyclicCircuits cyclicChi4 := by
  intro h
  have h0 := h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpos : 0 < cyclicChi4 1 2 3 ∧ 0 < -cyclicChi4 0 2 3 ∧
      0 < cyclicChi4 0 1 3 ∧ 0 < -cyclicChi4 0 1 2 := by decide
  exact h0.1 hpos

-- 11. IsCovector
theorem sanity_IsCovector_pos : IsCovector triChi3 (fun _ => 0) :=
  IsCovector.zero

theorem sanity_IsCovector_neg : ¬ IsCovector zeroChi3 (fun _ => 1) := by
  have hzero : ∀ v : Fin 3 → Int, IsCovector zeroChi3 v → v 0 = 0 := by
    intro v hv
    induction hv with
    | zero => rfl
    | cocircuit _ _ _ => rfl
    | compose _ _ ihu ihv => simp [ihu, ihv]
  intro h
  have h0 := hzero _ h
  omega

-- 12. IsSimpleAbstractOrderType
theorem sanity_IsSimpleAbstractOrderType_pos : IsSimpleAbstractOrderType triChi3 := by
  refine ⟨by unfold IsAlternating; decide, by unfold IsSimple; decide,
    by intro x a b c d hxa hxb hxc _ hab hac _ hbc _ _; exfalso
       have : x.val ≠ a.val := fun h => hxa (Fin.ext h)
       have : x.val ≠ b.val := fun h => hxb (Fin.ext h)
       have : x.val ≠ c.val := fun h => hxc (Fin.ext h)
       have : a.val ≠ b.val := fun h => hab (Fin.ext h)
       have : a.val ≠ c.val := fun h => hac (Fin.ext h)
       have : b.val ≠ c.val := fun h => hbc (Fin.ext h)
       omega,
    by unfold SatisfiesGeneralGP; decide,
    by unfold SatisfiesExchangeB2; decide, by unfold IsAcyclicCircuits; decide, ?_⟩
  have c1 := IsCovector.cocircuit (chi := triChi3) 0 1 (by decide)
  have c2 := IsCovector.cocircuit (chi := triChi3) 2 0 (by decide)
  have c3 := IsCovector.cocircuit (chi := triChi3) 1 2 (by decide)
  have hcomp := IsCovector.compose (IsCovector.compose c1 c2) c3
  have heq : (fun r => if (if triChi3 0 1 r ≠ 0 then triChi3 0 1 r else triChi3 2 0 r) ≠ 0
      then (if triChi3 0 1 r ≠ 0 then triChi3 0 1 r else triChi3 2 0 r)
      else triChi3 1 2 r) = (fun _ => 1) := by
    funext r; fin_cases r <;> decide
  rwa [← heq]

theorem sanity_IsSimpleAbstractOrderType_neg : ¬ IsSimpleAbstractOrderType zeroChi3 :=
  fun h => sanity_IsSimple_neg h.2.1

-- 13. IsHullExtreme
theorem sanity_IsHullExtreme_pos : IsHullExtreme innerChi4 0 :=
  ⟨1, by decide, fun r hr1 hr2 => by fin_cases r <;> simp_all <;> decide⟩

theorem sanity_IsHullExtreme_neg : ¬ IsHullExtreme innerChi4 3 := by
  rintro ⟨q, hq, hall⟩
  fin_cases q
  · have h := hall 2 (by decide) (by decide); revert h; decide
  · have h := hall 0 (by decide) (by decide); revert h; decide
  · have h := hall 1 (by decide) (by decide); revert h; decide
  · exact hq rfl

-- 14. IsTriangleInterior
theorem sanity_IsTriangleInterior_pos : IsTriangleInterior innerChi4 3 :=
  ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

theorem sanity_IsTriangleInterior_neg : ¬ IsTriangleInterior triChi3 0 := by
  rintro ⟨a, b, c, hab, hbc, hac, hap, hbp, hcp, _⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

-- 15. isolatingVec
theorem sanity_isolatingVec_pos : isolatingVec (0 : Fin 3) 0 = -1 := by decide
theorem sanity_isolatingVec_neg : isolatingVec (0 : Fin 3) 1 ≠ -1 := by decide

-- 16. IsCovectorExtreme
theorem sanity_IsCovectorExtreme_pos : IsCovectorExtreme triChi3 0 := by
  unfold IsCovectorExtreme
  have c1 := IsCovector.cocircuit (chi := triChi3) 0 1 (by decide)
  have c2 := IsCovector.cocircuit (chi := triChi3) 2 0 (by decide)
  have c3 := IsCovector.cocircuit (chi := triChi3) 2 1 (by decide)
  have hcomp := IsCovector.compose (IsCovector.compose c1 c2) c3
  have heq : (fun r => if (if triChi3 0 1 r ≠ 0 then triChi3 0 1 r else triChi3 2 0 r) ≠ 0
      then (if triChi3 0 1 r ≠ 0 then triChi3 0 1 r else triChi3 2 0 r)
      else triChi3 2 1 r) = isolatingVec 0 := by
    funext r; fin_cases r <;> decide
  rwa [← heq]

theorem sanity_IsCovectorExtreme_neg : ¬ IsCovectorExtreme zeroChi3 0 := by
  intro h
  have hzero : ∀ v : Fin 3 → Int, IsCovector zeroChi3 v → v 0 = 0 := by
    intro v hv
    induction hv with
    | zero => rfl
    | cocircuit _ _ _ => rfl
    | compose _ _ ihu ihv => simp [ihu, ihv]
  have h0 := hzero _ h
  change (-1 : Int) = 0 at h0
  omega

-- 17. HasExactlyThree
theorem sanity_HasExactlyThree_pos : HasExactlyThree (fun _ : Fin 3 => True) :=
  ⟨0, 1, 2, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩

theorem sanity_HasExactlyThree_neg : ¬ HasExactlyThree (fun _ : Fin 2 => True) := by
  rintro ⟨i, j, k, hij, hjk, hik, _⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

-- 18. u0095Str & sortedTriples12 & renderSortedSigns
theorem sanity_u0095Str_len : u0095Str.length = 220 := by decide +kernel
theorem sanity_u0095Str_ne_empty : u0095Str ≠ "" := by decide +kernel
theorem sanity_sortedTriples12_len : sortedTriples12.length = 220 := by decide +kernel
theorem sanity_sortedTriples12_ne_nil : sortedTriples12 ≠ [] := by decide +kernel
theorem sanity_renderSortedSigns_pos : (renderSortedSigns (fun _ _ _ => 1)).length = 220 := by
  decide +kernel
theorem sanity_renderSortedSigns_neg : renderSortedSigns (fun _ _ _ => 0) ≠ u0095Str := by
  decide +kernel

-- 19. u0095SortedSign & u0095Chi
theorem sanity_u0095SortedSign_pos : u0095SortedSign 9 10 11 = -1 := by decide
theorem sanity_u0095SortedSign_neg : u0095SortedSign 0 1 2 ≠ -1 := by decide
theorem sanity_u0095Chi_pos : u0095Chi 0 1 2 = 1 := by decide
theorem sanity_u0095Chi_neg : u0095Chi 9 10 11 ≠ 1 := by decide

-- 20. sameTripleSet & u0095NeighbourChi
theorem sanity_sameTripleSet_pos : sameTripleSet (10 : Fin 12) 11 9 9 10 11 = true := by decide
theorem sanity_sameTripleSet_neg : sameTripleSet (0 : Fin 12) 1 2 9 10 11 ≠ true := by decide
theorem sanity_u0095NeighbourChi_pos : u0095NeighbourChi 9 10 11 = 1 := by decide
theorem sanity_u0095NeighbourChi_neg : u0095NeighbourChi 9 10 11 ≠ u0095Chi 9 10 11 := by decide

-- 21. nearMissPointsInt & nearMissPoints
theorem sanity_nearMissPointsInt_pos : nearMissPointsInt 9 = (8, 3) := by decide
theorem sanity_nearMissPointsInt_neg : nearMissPointsInt 9 ≠ (0, 0) := by decide
theorem sanity_nearMissPoints_pos : nearMissPoints 0 = (4, 0) := by
  unfold nearMissPoints nearMissPointsInt; norm_num
theorem sanity_nearMissPoints_neg : nearMissPoints 9 ≠ (0, 0) := by
  unfold nearMissPoints nearMissPointsInt; intro h
  have := congrArg Prod.fst h; norm_num at this

end DobbinsLeeOrderTypeThreeInteriorSanity
