/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DobbinsLeeOrderTypeThreeInterior.U0095Axioms

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Near-Miss Integer Control and Neighbour Realizability (Theorems 5 and 6)

Pure-kernel proofs that the 12 explicit integer points `nearMissPoints`:
* realize the 1-sign-flipped neighbour `u0095NeighbourChi` exactly on all 220 triples,
  and `u0095NeighbourChi` is itself a valid simple abstract order type (`nearMiss_realizes_neighbour`);
* agree with `u0095Chi` on 219 of 220 sorted triples, disagreeing exclusively on `(9, 10, 11)`
  where `orientDet = +6` while `u0095Chi 9 10 11 = -1` (`nearMiss_agrees_except_9_10_11`).
-/

@[expose] public section

namespace DobbinsLeeOrderTypeThreeInterior

/-- Exact integer orientation determinant. -/
def orientDetInt (p q r : Int × Int) : Int :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

theorem orientDet_nearMiss_eq_cast (a b c : Fin 12) :
    orientDet (nearMissPoints a) (nearMissPoints b) (nearMissPoints c) =
    (orientDetInt (nearMissPointsInt a) (nearMissPointsInt b) (nearMissPointsInt c) : ℝ) := by
  unfold orientDet orientDetInt nearMissPoints
  push_cast
  rfl

/-- Boolean checker verifying that `nearMissPointsInt` matches `u0095NeighbourChi`
    on all 220 sorted triples `0 ≤ a < b < c < 12`. -/
def checkNearMiss220 : Bool :=
  sortedTriples12.all fun t =>
    let d := orientDetInt (nearMissPointsInt t.1) (nearMissPointsInt t.2.1) (nearMissPointsInt t.2.2)
    let s := u0095NeighbourChi t.1 t.2.1 t.2.2
    (s == 1 && d > 0) || (s == -1 && d < 0)

private lemma checkNearMiss220_true : checkNearMiss220 = true := by decide +kernel

private lemma orientDetInt_self_12 (a c : Int × Int) : orientDetInt a a c = 0 := by
  unfold orientDetInt; ring
private lemma orientDetInt_self_23 (a b : Int × Int) : orientDetInt a b b = 0 := by
  unfold orientDetInt; ring
private lemma orientDetInt_self_13 (a b : Int × Int) : orientDetInt a b a = 0 := by
  unfold orientDetInt; ring
private lemma orientDetInt_swap12 (a b c : Int × Int) : orientDetInt b a c = -orientDetInt a b c := by
  unfold orientDetInt; ring
private lemma orientDetInt_swap23 (a b c : Int × Int) : orientDetInt a c b = -orientDetInt a b c := by
  unfold orientDetInt; ring
private lemma orientDetInt_cycle1 (a b c : Int × Int) : orientDetInt b c a = orientDetInt a b c := by
  unfold orientDetInt; ring
private lemma orientDetInt_cycle2 (a b c : Int × Int) : orientDetInt c a b = orientDetInt a b c := by
  unfold orientDetInt; ring
private lemma orientDetInt_swap13 (a b c : Int × Int) : orientDetInt c b a = -orientDetInt a b c := by
  unfold orientDetInt; ring

private lemma sameTripleSet_symm12 {n : ℕ} (a b c p q r : Fin n) :
    sameTripleSet b a c p q r = sameTripleSet a b c p q r := by
  unfold sameTripleSet; cases a == p <;> cases a == q <;> cases a == r <;>
    cases b == p <;> cases b == q <;> cases b == r <;>
    cases c == p <;> cases c == q <;> cases c == r <;> rfl

private lemma sameTripleSet_symm23 {n : ℕ} (a b c p q r : Fin n) :
    sameTripleSet a c b p q r = sameTripleSet a b c p q r := by
  unfold sameTripleSet; cases a == p <;> cases a == q <;> cases a == r <;>
    cases b == p <;> cases b == q <;> cases b == r <;>
    cases c == p <;> cases c == q <;> cases c == r <;> rfl

theorem u0095Neighbour_alternating : IsAlternating u0095NeighbourChi := by
  refine ⟨?_, ?_⟩
  · intro a b c h
    unfold u0095NeighbourChi
    rw [u0095_alternating.1 a b c h]
    split_ifs <;> rfl
  · intro a b c
    unfold u0095NeighbourChi
    constructor
    · rw [sameTripleSet_symm12, u0095_alternating.2 a b c |>.1]; split_ifs <;> ring
    · rw [sameTripleSet_symm23, u0095_alternating.2 a b c |>.2]; split_ifs <;> ring

theorem u0095Neighbour_simple : IsSimple u0095NeighbourChi := by
  intro a b c hab hbc hac
  unfold u0095NeighbourChi
  rcases u0095_simple a b c hab hbc hac with h | h <;> split_ifs <;> simp [h]

private lemma mem_sortedTriples12 {a b c : Fin 12} (hab : a.val < b.val) (hbc : b.val < c.val) :
    (a, b, c) ∈ sortedTriples12 := by
  unfold sortedTriples12
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  exact ⟨a, b, c, by simp [hab, hbc]⟩

private lemma nearMiss_sorted_sign {a b c : Fin 12} (hab : a.val < b.val) (hbc : b.val < c.val) :
    (u0095NeighbourChi a b c = 1 ∧ 0 < orientDetInt (nearMissPointsInt a) (nearMissPointsInt b) (nearMissPointsInt c)) ∨
    (u0095NeighbourChi a b c = -1 ∧ orientDetInt (nearMissPointsInt a) (nearMissPointsInt b) (nearMissPointsInt c) < 0) := by
  have h := List.all_eq_true.mp checkNearMiss220_true (a, b, c) (mem_sortedTriples12 hab hbc)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt] at h
  exact h

private lemma nearMiss_realizes_neighbour_aux : Realizes nearMissPoints u0095NeighbourChi := by
  intro a b c
  rw [orientDet_nearMiss_eq_cast]
  have step : ∀ p q r : Fin 12,
      (u0095NeighbourChi p q r = 1 →
        0 < orientDetInt (nearMissPointsInt p) (nearMissPointsInt q) (nearMissPointsInt r)) ∧
      (u0095NeighbourChi p q r = -1 →
        orientDetInt (nearMissPointsInt p) (nearMissPointsInt q) (nearMissPointsInt r) < 0) ∧
      (u0095NeighbourChi p q r = 0 →
        orientDetInt (nearMissPointsInt p) (nearMissPointsInt q) (nearMissPointsInt r) = 0) := by
    intro p q r
    by_cases hpq : p = q
    · subst hpq
      have h0 := u0095Neighbour_alternating.1 p p r (Or.inl rfl)
      have d0 := orientDetInt_self_12 (nearMissPointsInt p) (nearMissPointsInt r)
      exact ⟨fun h => by omega, fun h => by omega, fun _ => d0⟩
    by_cases hqr : q = r
    · subst hqr
      have h0 := u0095Neighbour_alternating.1 p q q (Or.inr (Or.inl rfl))
      have d0 := orientDetInt_self_23 (nearMissPointsInt p) (nearMissPointsInt q)
      exact ⟨fun h => by omega, fun h => by omega, fun _ => d0⟩
    by_cases hpr : p = r
    · subst hpr
      have h0 := u0095Neighbour_alternating.1 p q p (Or.inr (Or.inr rfl))
      have d0 := orientDetInt_self_13 (nearMissPointsInt p) (nearMissPointsInt q)
      exact ⟨fun h => by omega, fun h => by omega, fun _ => d0⟩
    have h1 := Nat.lt_or_gt_of_ne (fun h => hpq (Fin.ext h))
    have h2 := Nat.lt_or_gt_of_ne (fun h => hqr (Fin.ext h))
    have h3 := Nat.lt_or_gt_of_ne (fun h => hpr (Fin.ext h))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · rcases nearMiss_sorted_sign h1 h2 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · omega
    · have hs := nearMiss_sorted_sign h3 h2
      rw [alt_swap23 u0095Neighbour_alternating p r q, orientDetInt_swap23]
      rcases hs with ⟨h, d⟩ | ⟨h, d⟩ <;> exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have hs := nearMiss_sorted_sign h3 h1
      rw [alt_cycle1 u0095Neighbour_alternating r p q, orientDetInt_cycle1 (nearMissPointsInt r)]
      rcases hs with ⟨h, d⟩ | ⟨h, d⟩ <;> exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have hs := nearMiss_sorted_sign h1 h3
      rw [alt_swap12 u0095Neighbour_alternating q p r, orientDetInt_swap12]
      rcases hs with ⟨h, d⟩ | ⟨h, d⟩ <;> exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have hs := nearMiss_sorted_sign h2 h3
      rw [alt_cycle2 u0095Neighbour_alternating q r p, orientDetInt_cycle2 (nearMissPointsInt q)]
      rcases hs with ⟨h, d⟩ | ⟨h, d⟩ <;> exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · omega
    · have hs := nearMiss_sorted_sign h2 h1
      rw [alt_swap13 u0095Neighbour_alternating r q p, orientDetInt_swap13 (nearMissPointsInt r)]
      rcases hs with ⟨h, d⟩ | ⟨h, d⟩ <;> exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
  have h := step a b c
  refine ⟨fun h1 => Int.cast_pos.mpr (h.1 h1),
    fun hm1 => Int.cast_lt_zero.mpr (h.2.1 hm1),
    fun h0 => by rw [h.2.2 h0]; norm_num⟩

theorem u0095Neighbour_all_plus_covector : IsCovector u0095NeighbourChi (fun _ => 1) := by
  have hnext : ∀ r : Fin 12, r ≠ 0 → r ≠ 1 → u0095NeighbourChi 0 1 r = 1 := by
    intro r hr1 hr2; fin_cases r <;> simp_all <;> decide
  have hprev : ∀ r : Fin 12, r ≠ 8 → r ≠ 0 → u0095NeighbourChi 8 0 r = 1 := by
    intro r hr1 hr2; fin_cases r <;> simp_all <;> decide
  exact hull_all_plus_covector u0095Neighbour_alternating (by decide) (by decide) (by decide) hnext hprev

/-- Theorem 5 (Control 1): `nearMissPoints` realizes the 1-sign-flipped neighbour `u0095NeighbourChi`,
    which is itself a valid simple abstract order type. -/
theorem nearMiss_realizes_neighbour :
    Realizes nearMissPoints u0095NeighbourChi ∧ IsSimpleAbstractOrderType u0095NeighbourChi := by
  have hreal := nearMiss_realizes_neighbour_aux
  have hgp := realizes_threeTermGP hreal u0095Neighbour_simple
  have hgen := threeTermGP_implies_generalGP u0095NeighbourChi u0095Neighbour_alternating u0095Neighbour_simple hgp
  have hb2 := threeTermGP_implies_exchangeB2 u0095NeighbourChi u0095Neighbour_alternating u0095Neighbour_simple hgp
  have hacyc := realizes_acyclic hreal u0095Neighbour_simple
  exact ⟨hreal, u0095Neighbour_alternating, u0095Neighbour_simple, hgp, hgen, hb2, hacyc,
    u0095Neighbour_all_plus_covector⟩

/-- Theorem 6 (Control 2): `nearMissPoints` agrees with `u0095Chi` on 219 of 220 sorted triples,
    disagreeing exclusively on `(9, 10, 11)` (`det = +6` vs `-1`). -/
theorem nearMiss_agrees_except_9_10_11 :
    (∀ a b c : Fin 12, sameTripleSet a b c 9 10 11 = false →
      (u0095Chi a b c = 1 → 0 < orientDet (nearMissPoints a) (nearMissPoints b) (nearMissPoints c)) ∧
      (u0095Chi a b c = -1 → orientDet (nearMissPoints a) (nearMissPoints b) (nearMissPoints c) < 0) ∧
      (u0095Chi a b c = 0 → orientDet (nearMissPoints a) (nearMissPoints b) (nearMissPoints c) = 0)) ∧
    orientDet (nearMissPoints 9) (nearMissPoints 10) (nearMissPoints 11) = 6 ∧
    u0095Chi 9 10 11 = -1 := by
  refine ⟨?_, ?_, by decide⟩
  · intro a b c hne
    have h := nearMiss_realizes_neighbour_aux a b c
    have heq : u0095NeighbourChi a b c = u0095Chi a b c := by
      unfold u0095NeighbourChi
      rw [hne]
      rfl
    rwa [heq] at h
  · unfold orientDet nearMissPoints nearMissPointsInt
    norm_num

end DobbinsLeeOrderTypeThreeInterior
