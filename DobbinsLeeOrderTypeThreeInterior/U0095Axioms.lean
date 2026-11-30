/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DobbinsLeeOrderTypeThreeInterior.ChirotopeTheory

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Verification of S1 (`u0095_16551` Axioms, Extreme Points, and Interior Points)

Pure-kernel proofs of:
* `u0095Chi_matches_str`: exact match with the 220-character sign string `u0095_16551`.
* `u0095_is_simple_abstract_order_type` (S1a): alternation, simplicity, 3-term GP
  (all 3,960 instances), general 4-term GP, full chirotope exchange (B2), circuit
  acyclicity (all 495 4-subsets), and all-plus covector.
* `u0095_extreme_and_interior` (S1b): exact agreement of all three definitions of
  extreme (`0..8`) and interior (`9, 10, 11`) points.
-/

@[expose] public section

namespace DobbinsLeeOrderTypeThreeInterior

/-! ### Exact string match -/

/-- Claim C0: `u0095Chi` restricted to sorted triples reproduces `u0095Str` character-for-character. -/
theorem u0095Chi_matches_str : renderSortedSigns u0095Chi = u0095Str := by
  decide +kernel

/-! ### Alternation and simplicity of `u0095Chi` -/

theorem u0095SortedSign_pm1 (a b c : Fin 12) :
    u0095SortedSign a b c = 1 ∨ u0095SortedSign a b c = -1 := by
  revert a b c; decide

theorem u0095_alternating : IsAlternating u0095Chi := by
  unfold IsAlternating; decide

theorem u0095_simple : IsSimple u0095Chi := by
  intro a b c hab hbc hac
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have h3 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  unfold u0095Chi
  split_ifs
  · exact u0095SortedSign_pm1 a b c
  · rcases u0095SortedSign_pm1 a c b with h | h <;> simp [h]
  · omega
  · exact u0095SortedSign_pm1 c a b
  · omega
  · rcases u0095SortedSign_pm1 b a c with h | h <;> simp [h]
  · exact u0095SortedSign_pm1 b c a
  · omega
  · rcases u0095SortedSign_pm1 c b a with h | h <;> simp [h]
  · omega
  · omega

/-! ### Sorting symmetry for 3-term GP and circuit acyclicity -/

private def gpAt (chi : Fin 12 → Fin 12 → Fin 12 → Int) (x a b c d : Fin 12) : Prop :=
  let t0 := chi x a b * chi x c d
  let t1 := -(chi x a c * chi x b d)
  let t2 := chi x a d * chi x b c
  ¬ (0 < t0 ∧ 0 < t1 ∧ 0 < t2) ∧ ¬ (t0 < 0 ∧ t1 < 0 ∧ t2 < 0)

private lemma gpAt_swap_ab {chi : Fin 12 → Fin 12 → Fin 12 → Int} (halt : IsAlternating chi)
    {x a b c d : Fin 12} (h : gpAt chi x a b c d) : gpAt chi x b a c d := by
  unfold gpAt at h ⊢
  have e0 : chi x b a * chi x c d = -(chi x a b * chi x c d) := by rw [alt_swap23 halt]; ring
  have e1 : -(chi x b c * chi x a d) = -(chi x a d * chi x b c) := by ring
  have e2 : chi x b d * chi x a c = -(-(chi x a c * chi x b d)) := by ring
  rw [e0, e1, e2]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact h.2 ⟨by omega, by omega, by omega⟩
  · rintro ⟨h0, h1, h2⟩; exact h.1 ⟨by omega, by omega, by omega⟩

private lemma gpAt_swap_bc {chi : Fin 12 → Fin 12 → Fin 12 → Int} (halt : IsAlternating chi)
    {x a b c d : Fin 12} (h : gpAt chi x a b c d) : gpAt chi x a c b d := by
  unfold gpAt at h ⊢
  have e0 : chi x a c * chi x b d = -(-(chi x a c * chi x b d)) := by ring
  have e1 : -(chi x a b * chi x c d) = -(chi x a b * chi x c d) := rfl
  have e2 : chi x a d * chi x c b = -(chi x a d * chi x b c) := by rw [alt_swap23 halt x b c]; ring
  rw [e0, e1, e2]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact h.2 ⟨by omega, by omega, by omega⟩
  · rintro ⟨h0, h1, h2⟩; exact h.1 ⟨by omega, by omega, by omega⟩

private lemma gpAt_swap_cd {chi : Fin 12 → Fin 12 → Fin 12 → Int} (halt : IsAlternating chi)
    {x a b c d : Fin 12} (h : gpAt chi x a b c d) : gpAt chi x a b d c := by
  unfold gpAt at h ⊢
  have e0 : chi x a b * chi x d c = -(chi x a b * chi x c d) := by rw [alt_swap23 halt x c d]; ring
  have e1 : -(chi x a d * chi x b c) = -(chi x a d * chi x b c) := rfl
  have e2 : chi x a c * chi x b d = -(-(chi x a c * chi x b d)) := by ring
  rw [e0, e1, e2]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact h.2 ⟨by omega, by omega, by omega⟩
  · rintro ⟨h0, h1, h2⟩; exact h.1 ⟨by omega, by omega, by omega⟩

private lemma gpAt_of_sorted {chi : Fin 12 → Fin 12 → Fin 12 → Int} (halt : IsAlternating chi)
    {x : Fin 12}
    (hsorted : ∀ a b c d : Fin 12,
      a.val < b.val → b.val < c.val → c.val < d.val →
      x ≠ a → x ≠ b → x ≠ c → x ≠ d → gpAt chi x a b c d) :
    ∀ a b c d : Fin 12,
      x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → gpAt chi x a b c d := by
  -- Sort 4 distinct Fin 12 elements using bubble swaps (at most 6 swaps)
  have step_sort3 : ∀ a b c d : Fin 12,
      a.val < b.val → a.val < c.val → a.val < d.val →
      x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      b ≠ c → b ≠ d → c ≠ d → gpAt chi x a b c d := by
    intro a b c d hab hac had hxa hxb hxc hxd hbc hbd hcd
    have hbc' : b.val < c.val ∨ c.val < b.val := Nat.lt_or_gt_of_ne (fun h => hbc (Fin.ext h))
    have hbd' : b.val < d.val ∨ d.val < b.val := Nat.lt_or_gt_of_ne (fun h => hbd (Fin.ext h))
    have hcd' : c.val < d.val ∨ d.val < c.val := Nat.lt_or_gt_of_ne (fun h => hcd (Fin.ext h))
    rcases hbc' with h1 | h1 <;> rcases hbd' with h2 | h2 <;> rcases hcd' with h3 | h3
    · exact hsorted a b c d hab h1 h3 hxa hxb hxc hxd
    · exact gpAt_swap_cd halt (hsorted a b d c hab h2 h3 hxa hxb hxd hxc)
    · omega
    · exact gpAt_swap_cd halt (gpAt_swap_bc halt (hsorted a d b c had h2 h1 hxa hxd hxb hxc))
    · exact gpAt_swap_bc halt (hsorted a c b d hac h1 h2 hxa hxc hxb hxd)
    · omega
    · exact gpAt_swap_bc halt (gpAt_swap_cd halt (hsorted a c d b hac h3 h2 hxa hxc hxd hxb))
    · exact gpAt_swap_bc halt (gpAt_swap_cd halt (gpAt_swap_bc halt (hsorted a d c b had h3 h1 hxa hxd hxc hxb)))
  intro a b c d hxa hxb hxc hxd hab hac had hbc hbd hcd
  have hab' : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h))
  have hac' : a.val < c.val ∨ c.val < a.val := Nat.lt_or_gt_of_ne (fun h => hac (Fin.ext h))
  have had' : a.val < d.val ∨ d.val < a.val := Nat.lt_or_gt_of_ne (fun h => had (Fin.ext h))
  have hbc' : b.val < c.val ∨ c.val < b.val := Nat.lt_or_gt_of_ne (fun h => hbc (Fin.ext h))
  have hbd' : b.val < d.val ∨ d.val < b.val := Nat.lt_or_gt_of_ne (fun h => hbd (Fin.ext h))
  have hcd' : c.val < d.val ∨ d.val < c.val := Nat.lt_or_gt_of_ne (fun h => hcd (Fin.ext h))
  -- Move the minimum of {a, b, c, d} to the first position
  by_cases ha : a.val < b.val ∧ a.val < c.val ∧ a.val < d.val
  · exact step_sort3 a b c d ha.1 ha.2.1 ha.2.2 hxa hxb hxc hxd hbc hbd hcd
  · by_cases hb : b.val < a.val ∧ b.val < c.val ∧ b.val < d.val
    · exact gpAt_swap_ab halt (step_sort3 b a c d hb.1 hb.2.1 hb.2.2 hxb hxa hxc hxd hac had hcd)
    · by_cases hc : c.val < a.val ∧ c.val < b.val ∧ c.val < d.val
      · exact gpAt_swap_bc halt (gpAt_swap_ab halt
          (step_sort3 c a b d hc.1 hc.2.1 hc.2.2 hxc hxa hxb hxd hab had hbd))
      · have hd : d.val < a.val ∧ d.val < b.val ∧ d.val < c.val := by omega
        exact gpAt_swap_cd halt (gpAt_swap_bc halt (gpAt_swap_ab halt
          (step_sort3 d a b c hd.1 hd.2.1 hd.2.2 hxd hxa hxb hxc hab hac hbc)))

/-- Fast boolean checker for all 330 sorted 4-subsets at fixed pivot `x : Fin 12`. -/
def checkGPAtPivot (x : Fin 12) : Bool :=
  (List.finRange 12).all fun a =>
    if a == x then true else
    (List.finRange 12).all fun b =>
      if b == x || !(a.val < b.val) then true else
      (List.finRange 12).all fun c =>
        if c == x || !(b.val < c.val) then true else
        (List.finRange 12).all fun d =>
          if d == x || !(c.val < d.val) then true else
          let t0 := u0095Chi x a b * u0095Chi x c d
          let t1 := -(u0095Chi x a c * u0095Chi x b d)
          let t2 := u0095Chi x a d * u0095Chi x b c
          !(t0 > 0 && t1 > 0 && t2 > 0) && !(t0 < 0 && t1 < 0 && t2 < 0)

private lemma checkGPAtPivot_0 : checkGPAtPivot 0 = true := by decide
private lemma checkGPAtPivot_1 : checkGPAtPivot 1 = true := by decide
private lemma checkGPAtPivot_2 : checkGPAtPivot 2 = true := by decide
private lemma checkGPAtPivot_3 : checkGPAtPivot 3 = true := by decide
private lemma checkGPAtPivot_4 : checkGPAtPivot 4 = true := by decide
private lemma checkGPAtPivot_5 : checkGPAtPivot 5 = true := by decide
private lemma checkGPAtPivot_6 : checkGPAtPivot 6 = true := by decide
private lemma checkGPAtPivot_7 : checkGPAtPivot 7 = true := by decide
private lemma checkGPAtPivot_8 : checkGPAtPivot 8 = true := by decide
private lemma checkGPAtPivot_9 : checkGPAtPivot 9 = true := by decide
private lemma checkGPAtPivot_10 : checkGPAtPivot 10 = true := by decide
private lemma checkGPAtPivot_11 : checkGPAtPivot 11 = true := by decide

private lemma checkGPAtPivot_all (x : Fin 12) : checkGPAtPivot x = true := by
  fin_cases x
  · exact checkGPAtPivot_0
  · exact checkGPAtPivot_1
  · exact checkGPAtPivot_2
  · exact checkGPAtPivot_3
  · exact checkGPAtPivot_4
  · exact checkGPAtPivot_5
  · exact checkGPAtPivot_6
  · exact checkGPAtPivot_7
  · exact checkGPAtPivot_8
  · exact checkGPAtPivot_9
  · exact checkGPAtPivot_10
  · exact checkGPAtPivot_11

theorem u0095_threeTermGP : SatisfiesThreeTermGP u0095Chi := by
  intro x
  apply gpAt_of_sorted u0095_alternating
  intro a b c d hab hbc hcd hxa hxb hxc hxd
  have hchk := checkGPAtPivot_all x
  unfold checkGPAtPivot at hchk
  have ha := List.all_eq_true.mp hchk a (List.mem_finRange a)
  have hax : (a == x) = false := beq_false_of_ne hxa.symm
  rw [hax] at ha; simp only [Bool.false_eq_true, ↓reduceIte] at ha
  have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
  have hbx : (b == x || !decide (a.val < b.val)) = false := by
    simp [hxb.symm, hab]
  rw [hbx] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb
  have hc := List.all_eq_true.mp hb c (List.mem_finRange c)
  have hcx : (c == x || !decide (b.val < c.val)) = false := by
    simp [hxc.symm, hbc]
  rw [hcx] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
  have hd := List.all_eq_true.mp hc d (List.mem_finRange d)
  have hdx : (d == x || !decide (c.val < d.val)) = false := by
    simp [hxd.symm, hcd]
  rw [hdx] at hd; simp only [Bool.false_eq_true, ↓reduceIte] at hd
  unfold gpAt
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, gt_iff_lt] at hd
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases hd.1 with (h | h) | h <;> exact h (by assumption)
  · rintro ⟨h0, h1, h2⟩
    rcases hd.2 with (h | h) | h <;> exact h (by assumption)

/-! ### Circuit acyclicity on all 495 4-subsets -/

private def acyclicAt (chi : Fin 12 → Fin 12 → Fin 12 → Int) (a b c d : Fin 12) : Prop :=
  let s1 := chi b c d
  let s2 := -chi a c d
  let s3 := chi a b d
  let s4 := -chi a b c
  ¬ (0 < s1 ∧ 0 < s2 ∧ 0 < s3 ∧ 0 < s4) ∧ ¬ (s1 < 0 ∧ s2 < 0 ∧ s3 < 0 ∧ s4 < 0)

private lemma acyclicAt_swap_ab {chi : Fin 12 → Fin 12 → Fin 12 → Int} (halt : IsAlternating chi)
    {a b c d : Fin 12} (h : acyclicAt chi a b c d) : acyclicAt chi b a c d := by
  unfold acyclicAt at h ⊢
  rw [alt_swap12 halt a b d, alt_swap12 halt a b c]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact h.2 ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact h.1 ⟨by omega, by omega, by omega, by omega⟩

private lemma acyclicAt_swap_bc {chi : Fin 12 → Fin 12 → Fin 12 → Int} (halt : IsAlternating chi)
    {a b c d : Fin 12} (h : acyclicAt chi a b c d) : acyclicAt chi a c b d := by
  unfold acyclicAt at h ⊢
  rw [alt_swap12 halt b c d, alt_swap23 halt a b c]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact h.2 ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact h.1 ⟨by omega, by omega, by omega, by omega⟩

private lemma acyclicAt_swap_cd {chi : Fin 12 → Fin 12 → Fin 12 → Int} (halt : IsAlternating chi)
    {a b c d : Fin 12} (h : acyclicAt chi a b c d) : acyclicAt chi a b d c := by
  unfold acyclicAt at h ⊢
  rw [alt_swap23 halt b c d, alt_swap23 halt a c d]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact h.2 ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact h.1 ⟨by omega, by omega, by omega, by omega⟩

/-- Fast boolean checker for all 495 sorted 4-subsets `a < b < c < d` in `Fin 12`. -/
def checkAcyclic495 : Bool :=
  (List.finRange 12).all fun a =>
    (List.finRange 12).all fun b =>
      if !(a.val < b.val) then true else
      (List.finRange 12).all fun c =>
        if !(b.val < c.val) then true else
        (List.finRange 12).all fun d =>
          if !(c.val < d.val) then true else
          let s1 := u0095Chi b c d
          let s2 := -u0095Chi a c d
          let s3 := u0095Chi a b d
          let s4 := -u0095Chi a b c
          !(s1 > 0 && s2 > 0 && s3 > 0 && s4 > 0) &&
          !(s1 < 0 && s2 < 0 && s3 < 0 && s4 < 0)

private lemma checkAcyclic495_true : checkAcyclic495 = true := by decide

theorem u0095_acyclic : IsAcyclicCircuits u0095Chi := by
  have hsorted : ∀ a b c d : Fin 12,
      a.val < b.val → b.val < c.val → c.val < d.val → acyclicAt u0095Chi a b c d := by
    intro a b c d hab hbc hcd
    have hchk := checkAcyclic495_true
    unfold checkAcyclic495 at hchk
    have ha := List.all_eq_true.mp hchk a (List.mem_finRange a)
    have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
    have hba : (!decide (a.val < b.val)) = false := by simp [hab]
    rw [hba] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb
    have hc := List.all_eq_true.mp hb c (List.mem_finRange c)
    have hcb : (!decide (b.val < c.val)) = false := by simp [hbc]
    rw [hcb] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
    have hd := List.all_eq_true.mp hc d (List.mem_finRange d)
    have hdc : (!decide (c.val < d.val)) = false := by simp [hcd]
    rw [hdc] at hd; simp only [Bool.false_eq_true, ↓reduceIte] at hd
    unfold acyclicAt
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, gt_iff_lt] at hd
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases hd.1 with ((h | h) | h) | h <;> exact h (by assumption)
    · rintro ⟨h1, h2, h3, h4⟩
      rcases hd.2 with ((h | h) | h) | h <;> exact h (by assumption)
  have step3 : ∀ a b c d : Fin 12,
      a.val < b.val → a.val < c.val → a.val < d.val →
      b ≠ c → b ≠ d → c ≠ d → acyclicAt u0095Chi a b c d := by
    intro a b c d hab hac had hbc hbd hcd
    have hbc' := Nat.lt_or_gt_of_ne (fun h => hbc (Fin.ext h))
    have hbd' := Nat.lt_or_gt_of_ne (fun h => hbd (Fin.ext h))
    have hcd' := Nat.lt_or_gt_of_ne (fun h => hcd (Fin.ext h))
    rcases hbc' with h1 | h1 <;> rcases hbd' with h2 | h2 <;> rcases hcd' with h3 | h3
    · exact hsorted a b c d hab h1 h3
    · exact acyclicAt_swap_cd u0095_alternating (hsorted a b d c hab h2 h3)
    · omega
    · exact acyclicAt_swap_cd u0095_alternating (acyclicAt_swap_bc u0095_alternating (hsorted a d b c had h2 h1))
    · exact acyclicAt_swap_bc u0095_alternating (hsorted a c b d hac h1 h2)
    · omega
    · exact acyclicAt_swap_bc u0095_alternating (acyclicAt_swap_cd u0095_alternating (hsorted a c d b hac h3 h2))
    · exact acyclicAt_swap_bc u0095_alternating (acyclicAt_swap_cd u0095_alternating
        (acyclicAt_swap_bc u0095_alternating (hsorted a d c b had h3 h1)))
  intro a b c d hab hac had hbc hbd hcd
  have hab' := Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h))
  have hac' := Nat.lt_or_gt_of_ne (fun h => hac (Fin.ext h))
  have had' := Nat.lt_or_gt_of_ne (fun h => had (Fin.ext h))
  have hbc' := Nat.lt_or_gt_of_ne (fun h => hbc (Fin.ext h))
  have hbd' := Nat.lt_or_gt_of_ne (fun h => hbd (Fin.ext h))
  have hcd' := Nat.lt_or_gt_of_ne (fun h => hcd (Fin.ext h))
  by_cases ha : a.val < b.val ∧ a.val < c.val ∧ a.val < d.val
  · exact step3 a b c d ha.1 ha.2.1 ha.2.2 hbc hbd hcd
  · by_cases hb : b.val < a.val ∧ b.val < c.val ∧ b.val < d.val
    · exact acyclicAt_swap_ab u0095_alternating (step3 b a c d hb.1 hb.2.1 hb.2.2 hac had hcd)
    · by_cases hc : c.val < a.val ∧ c.val < b.val ∧ c.val < d.val
      · exact acyclicAt_swap_bc u0095_alternating (acyclicAt_swap_ab u0095_alternating
          (step3 c a b d hc.1 hc.2.1 hc.2.2 hab had hbd))
      · have hd : d.val < a.val ∧ d.val < b.val ∧ d.val < c.val := by omega
        exact acyclicAt_swap_cd u0095_alternating (acyclicAt_swap_bc u0095_alternating
          (acyclicAt_swap_ab u0095_alternating (step3 d a b c hd.1 hd.2.1 hd.2.2 hab hac hbc)))

/-! ### Hull edges, extreme points, interior points, and all-plus covector -/

/-- Cyclic hull successor on `{0, ..., 8}` (`0 → 1 → ... → 8 → 0`). -/
def hullSucc9 (p : Fin 12) : Fin 12 :=
  match p.val with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 8 | 8 => 0
  | _ => p

/-- Cyclic hull predecessor on `{0, ..., 8}` (`0 ← 1 ← ... ← 8 ← 0`). -/
def hullPred9 (p : Fin 12) : Fin 12 :=
  match p.val with
  | 0 => 8 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 7
  | _ => p

theorem u0095_hull_edge (p : Fin 12) (hp : p.val < 9) :
    hullSucc9 p ≠ p ∧ ∀ r : Fin 12, r ≠ p → r ≠ hullSucc9 p → u0095Chi p (hullSucc9 p) r = 1 := by
  revert p hp; decide

theorem u0095_hull_pred_edge (p : Fin 12) (hp : p.val < 9) :
    hullPred9 p ≠ p ∧ hullPred9 p ≠ hullSucc9 p ∧
    ∀ r : Fin 12, r ≠ hullPred9 p → r ≠ p → u0095Chi (hullPred9 p) p r = 1 := by
  revert p hp; decide

theorem u0095_generalGP : SatisfiesGeneralGP u0095Chi :=
  threeTermGP_implies_generalGP u0095Chi u0095_alternating u0095_simple u0095_threeTermGP

theorem u0095_exchangeB2 : SatisfiesExchangeB2 u0095Chi :=
  threeTermGP_implies_exchangeB2 u0095Chi u0095_alternating u0095_simple u0095_threeTermGP

theorem u0095_all_plus_covector : IsCovector u0095Chi (fun _ => 1) := by
  have hnext := u0095_hull_edge 0 (by decide)
  have hprev := u0095_hull_pred_edge 0 (by decide)
  exact hull_all_plus_covector u0095_alternating hprev.1 hnext.1.symm hprev.2.1 hnext.2 hprev.2.2

/-- Theorem 1 (S1a): `u0095_16551` is a valid simple abstract order type on `Fin 12`. -/
theorem u0095_is_simple_abstract_order_type : IsSimpleAbstractOrderType u0095Chi :=
  ⟨u0095_alternating, u0095_simple, u0095_threeTermGP, u0095_generalGP,
   u0095_exchangeB2, u0095_acyclic, u0095_all_plus_covector⟩

theorem u0095_interior_9 : IsTriangleInterior u0095Chi 9 :=
  ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

theorem u0095_interior_10 : IsTriangleInterior u0095Chi 10 :=
  ⟨0, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

theorem u0095_interior_11 : IsTriangleInterior u0095Chi 11 :=
  ⟨0, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Theorem 2 (S1b): all three definitions of extreme/interior agree on `u0095_16551`,
    giving extreme points `0..8` and exactly 3 interior points `9, 10, 11`. -/
theorem u0095_extreme_and_interior :
    (∀ p : Fin 12,
      (IsHullExtreme u0095Chi p ↔ p.val < 9) ∧
      (IsCovectorExtreme u0095Chi p ↔ p.val < 9) ∧
      (IsTriangleInterior u0095Chi p ↔ 9 ≤ p.val)) ∧
    HasExactlyThree (IsTriangleInterior u0095Chi) ∧
    HasExactlyThree (fun p => ¬ IsHullExtreme u0095Chi p) ∧
    HasExactlyThree (fun p => ¬ IsCovectorExtreme u0095Chi p) := by
  have hall : ∀ p : Fin 12,
      (IsHullExtreme u0095Chi p ↔ p.val < 9) ∧
      (IsCovectorExtreme u0095Chi p ↔ p.val < 9) ∧
      (IsTriangleInterior u0095Chi p ↔ 9 ≤ p.val) := by
    intro p
    by_cases hp : p.val < 9
    · have hnext := u0095_hull_edge p hp
      have hprev := u0095_hull_pred_edge p hp
      have hext : IsHullExtreme u0095Chi p := ⟨hullSucc9 p, hnext.1, hnext.2⟩
      have hcov : IsCovectorExtreme u0095Chi p :=
        hull_covector_extreme u0095_alternating hprev.1 hnext.1.symm hprev.2.1 hnext.2 hprev.2.2
      have hnotint : ¬ IsTriangleInterior u0095Chi p :=
        hullExtreme_not_triangleInterior u0095_alternating u0095_simple u0095_threeTermGP hext
      exact ⟨⟨fun _ => hp, fun _ => hext⟩, ⟨fun _ => hp, fun _ => hcov⟩,
        ⟨fun h => absurd h hnotint, fun h => by omega⟩⟩
    · have hint : IsTriangleInterior u0095Chi p := by
        have h911 : p = 9 ∨ p = 10 ∨ p = 11 := by
          rcases p with ⟨v, hv⟩
          dsimp only at hp
          have : v = 9 ∨ v = 10 ∨ v = 11 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases h911 with rfl | rfl | rfl
        · exact u0095_interior_9
        · exact u0095_interior_10
        · exact u0095_interior_11
      have hnotext : ¬ IsHullExtreme u0095Chi p := fun he =>
        hullExtreme_not_triangleInterior u0095_alternating u0095_simple u0095_threeTermGP he hint
      have hnotcov : ¬ IsCovectorExtreme u0095Chi p :=
        triangleInterior_not_covectorExtreme u0095_alternating u0095_simple u0095_generalGP hint
      exact ⟨⟨fun h => absurd h hnotext, fun h => absurd h hp⟩,
        ⟨fun h => absurd h hnotcov, fun h => absurd h hp⟩,
        ⟨fun _ => by omega, fun _ => hint⟩⟩
  have hge9 : ∀ x : Fin 12, 9 ≤ x.val ↔ (x = 9 ∨ x = 10 ∨ x = 11) := by
    intro x; fin_cases x <;> decide
  refine ⟨hall, ?_, ?_, ?_⟩
  · refine ⟨9, 10, 11, by decide, by decide, by decide, fun x => ?_⟩
    rw [(hall x).2.2, hge9]
  · refine ⟨9, 10, 11, by decide, by decide, by decide, fun x => ?_⟩
    dsimp only; rw [(hall x).1, not_lt, hge9]
  · refine ⟨9, 10, 11, by decide, by decide, by decide, fun x => ?_⟩
    dsimp only; rw [(hall x).2.1, not_lt, hge9]

end DobbinsLeeOrderTypeThreeInterior
