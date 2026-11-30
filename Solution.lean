/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Basic.Real.Basic
import DobbinsLeeOrderTypeThreeInterior

/-!
# Palomar Solution Module for `dobbins-lee-order-type-three-interior`

Proves all 11 compared theorems of `Challenge.lean` with exact kernel-`Expr` identity,
delegating to the verified pure-kernel library `DobbinsLeeOrderTypeThreeInterior`.
-/

@[expose] public section

namespace DobbinsLeeOrderTypeThreeInteriorChallenge

/-- Twice the signed area (orientation determinant) of three points `p, q, r ∈ ℝ²`:
    `[pqr] = (q₁ - p₁)(r₂ - p₂) - (q₂ - p₂)(r₁ - p₁)`. -/
def orientDet (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- A configuration `P : Fin n → ℝ × ℝ` realizes a sign assignment `chi` when
    every triple's orientation determinant has the prescribed sign (`+1`, `-1`, or `0`). -/
def Realizes {n : ℕ} (P : Fin n → ℝ × ℝ) (chi : Fin n → Fin n → Fin n → Int) : Prop :=
  ∀ a b c : Fin n,
    (chi a b c = 1 → 0 < orientDet (P a) (P b) (P c)) ∧
    (chi a b c = -1 → orientDet (P a) (P b) (P c) < 0) ∧
    (chi a b c = 0 → orientDet (P a) (P b) (P c) = 0)

/-- Realizability of a sign assignment `chi` by a planar point configuration in `ℝ²`. -/
def IsRealizable {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) : Prop :=
  ∃ P : Fin n → ℝ × ℝ, Realizes P chi

/-- Negated (mirror-image) sign assignment `-chi`. -/
def negChi {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) : Fin n → Fin n → Fin n → Int :=
  fun a b c => -chi a b c

/-- Chirotope axiom (B1): `chi` vanishes on repeated arguments and changes sign
    under adjacent transpositions. -/
def IsAlternating {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) : Prop :=
  (∀ a b c : Fin n, (a = b ∨ b = c ∨ a = c) → chi a b c = 0) ∧
  (∀ a b c : Fin n, chi b a c = -chi a b c ∧ chi a c b = -chi a b c)

/-- Simplicity (uniformity): `chi` takes values in `{+1, -1}` on all triples of
    pairwise distinct elements. -/
def IsSimple {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) : Prop :=
  ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → (chi a b c = 1 ∨ chi a b c = -1)

/-- Three-term Grassmann–Plücker sign condition on all 5-tuples of distinct elements. -/
def SatisfiesThreeTermGP {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) : Prop :=
  ∀ x a b c d : Fin n,
    x ≠ a → x ≠ b → x ≠ c → x ≠ d →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    let t0 := chi x a b * chi x c d
    let t1 := -(chi x a c * chi x b d)
    let t2 := chi x a d * chi x b c
    ¬ (0 < t0 ∧ 0 < t1 ∧ 0 < t2) ∧ ¬ (t0 < 0 ∧ t1 < 0 ∧ t2 < 0)

/-- General four-term Grassmann–Plücker sign condition on all 6-tuples `(x₁,x₂,x₃,x₄,y₁,y₂)`. -/
def SatisfiesGeneralGP {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) : Prop :=
  ∀ x1 x2 x3 x4 y1 y2 : Fin n,
    let t1 := chi x2 x3 x4 * chi x1 y1 y2
    let t2 := -(chi x1 x3 x4 * chi x2 y1 y2)
    let t3 := chi x1 x2 x4 * chi x3 y1 y2
    let t4 := -(chi x1 x2 x3 * chi x4 y1 y2)
    (t1 = 0 ∧ t2 = 0 ∧ t3 = 0 ∧ t4 = 0) ∨
    ((0 < t1 ∨ 0 < t2 ∨ 0 < t3 ∨ 0 < t4) ∧ (t1 < 0 ∨ t2 < 0 ∨ t3 < 0 ∨ t4 < 0))

/-- Full rank-3 chirotope exchange axiom (B2). -/
def SatisfiesExchangeB2 {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) : Prop :=
  ∀ x1 x2 x3 y1 y2 y3 : Fin n,
    chi x1 x2 x3 * chi y1 y2 y3 ≠ 0 →
    chi y1 x2 x3 * chi x1 y2 y3 = chi x1 x2 x3 * chi y1 y2 y3 ∨
    chi y2 x2 x3 * chi y1 x1 y3 = chi x1 x2 x3 * chi y1 y2 y3 ∨
    chi y3 x2 x3 * chi y1 y2 x1 = chi x1 x2 x3 * chi y1 y2 y3

/-- Circuit acyclicity on all 4-subsets `{a, b, c, d}`. -/
def IsAcyclicCircuits {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) : Prop :=
  ∀ a b c d : Fin n,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    let s1 := chi b c d
    let s2 := -chi a c d
    let s3 := chi a b d
    let s4 := -chi a b c
    ¬ (0 < s1 ∧ 0 < s2 ∧ 0 < s3 ∧ 0 < s4) ∧ ¬ (s1 < 0 ∧ s2 < 0 ∧ s3 < 0 ∧ s4 < 0)

/-- Covector lattice of `chi`: inductive closure of zero and cocircuits under composition. -/
inductive IsCovector {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) : (Fin n → Int) → Prop where
  | zero : IsCovector chi (fun _ => 0)
  | cocircuit (p q : Fin n) (hpq : p ≠ q) : IsCovector chi (fun r => chi p q r)
  | compose {u v : Fin n → Int} :
      IsCovector chi u → IsCovector chi v →
      IsCovector chi (fun r => if u r ≠ 0 then u r else v r)

/-- A simple abstract order type (uniform rank-3 acyclic chirotope) on `Fin n`. -/
def IsSimpleAbstractOrderType {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) : Prop :=
  IsAlternating chi ∧
  IsSimple chi ∧
  SatisfiesThreeTermGP chi ∧
  SatisfiesGeneralGP chi ∧
  SatisfiesExchangeB2 chi ∧
  IsAcyclicCircuits chi ∧
  IsCovector chi (fun _ => 1)

/-- Hull-edge definition of extremality. -/
def IsHullExtreme {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) (p : Fin n) : Prop :=
  ∃ q : Fin n, q ≠ p ∧ ∀ r : Fin n, r ≠ p → r ≠ q → chi p q r = 1

/-- Triangle-containment definition of interiority. -/
def IsTriangleInterior {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) (p : Fin n) : Prop :=
  ∃ a b c : Fin n,
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a ≠ p ∧ b ≠ p ∧ c ≠ p ∧
    chi a b p = chi a b c ∧ chi b c p = chi a b c ∧ chi c a p = chi a b c

/-- Sign vector isolating element `p` (`-1` on `p`, `+1` on every `r ≠ p`). -/
def isolatingVec {n : ℕ} (p : Fin n) : Fin n → Int :=
  fun r => if r = p then -1 else 1

/-- Covector-isolation definition of extremality. -/
def IsCovectorExtreme {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) (p : Fin n) : Prop :=
  IsCovector chi (isolatingVec p)

/-- Predicate asserting that `P` holds on exactly three elements of `Fin n`. -/
def HasExactlyThree {n : ℕ} (P : Fin n → Prop) : Prop :=
  ∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ∀ x : Fin n, P x ↔ (x = i ∨ x = j ∨ x = k)

/-- Exact 220-character sign string `u0095_16551` on all sorted triples `0 ≤ a < b < c < 12`. -/
def u0095Str : String :=
  "++++++++++++++++++++++++-++++++-+++++--+++--++------++++++++++++++++++++++++++++++--+++--++------++++++++++++++++++++++++++--++------+++++++++++++++++++++++--+-----++++++++++++++++-----++++++++++++---+++++++---+++++++++-"

/-- All 220 sorted triples `(a, b, c)` in `Fin 12` with `a < b < c` in lexicographic order. -/
def sortedTriples12 : List (Fin 12 × Fin 12 × Fin 12) :=
  (List.finRange 12).flatMap fun a =>
    (List.finRange 12).flatMap fun b =>
      (List.finRange 12).filterMap fun c =>
        if a.val < b.val ∧ b.val < c.val then some (a, b, c) else none

/-- Render the signs of `chi` on `sortedTriples12` as a 220-character string. -/
def renderSortedSigns (chi : Fin 12 → Fin 12 → Fin 12 → Int) : String :=
  String.ofList (sortedTriples12.map fun t =>
    if chi t.1 t.2.1 t.2.2 = 1 then '+' else if chi t.1 t.2.1 t.2.2 = -1 then '-' else '0')

/-- Sign of `u0095_16551` on sorted triples `0 ≤ a < b < c < 12` (49 `-1` entries, 171 `+1`). -/
def u0095SortedSign (a b c : Fin 12) : Int :=
  match a.val, b.val, c.val with
  | 0, 3, 9 => -1
  | 0, 4, 9 => -1
  | 0, 5, 9 | 0, 5, 10 => -1
  | 0, 6, 9 | 0, 6, 10 => -1
  | 0, 7, 9 | 0, 7, 10 | 0, 7, 11 => -1
  | 0, 8, 9 | 0, 8, 10 | 0, 8, 11 => -1
  | 1, 5, 9 | 1, 5, 10 => -1
  | 1, 6, 9 | 1, 6, 10 => -1
  | 1, 7, 9 | 1, 7, 10 | 1, 7, 11 => -1
  | 1, 8, 9 | 1, 8, 10 | 1, 8, 11 => -1
  | 2, 6, 9 | 2, 6, 10 => -1
  | 2, 7, 9 | 2, 7, 10 | 2, 7, 11 => -1
  | 2, 8, 9 | 2, 8, 10 | 2, 8, 11 => -1
  | 3, 7, 10 | 3, 7, 11 => -1
  | 3, 8, 10 | 3, 8, 11 => -1
  | 3, 9, 10 | 3, 9, 11 => -1
  | 3, 10, 11 => -1
  | 4, 8, 10 | 4, 8, 11 => -1
  | 4, 9, 10 | 4, 9, 11 => -1
  | 4, 10, 11 => -1
  | 5, 9, 10 | 5, 9, 11 => -1
  | 5, 10, 11 => -1
  | 6, 9, 10 | 6, 9, 11 => -1
  | 6, 10, 11 => -1
  | 9, 10, 11 => -1
  | _, _, _ => 1

/-- Alternating extension of `u0095SortedSign` to all ordered triples `(a, b, c) ∈ (Fin 12)³`. -/
def u0095Chi (a b c : Fin 12) : Int :=
  if a.val < b.val then
    if b.val < c.val then u0095SortedSign a b c
    else if a.val < c.val then
      if c.val < b.val then -u0095SortedSign a c b else 0
    else if c.val < a.val then u0095SortedSign c a b
    else 0
  else if b.val < a.val then
    if a.val < c.val then -u0095SortedSign b a c
    else if b.val < c.val then
      if c.val < a.val then u0095SortedSign b c a else 0
    else if c.val < b.val then -u0095SortedSign c b a
    else 0
  else 0

/-- Boolean test checking whether `(a, b, c)` is a permutation of `(p, q, r)`. -/
def sameTripleSet {n : ℕ} (a b c p q r : Fin n) : Bool :=
  (a == p && b == q && c == r) || (a == q && b == r && c == p) || (a == r && b == p && c == q) ||
  (a == q && b == p && c == r) || (a == p && b == r && c == q) || (a == r && b == q && c == p)

/-- The one-sign-flipped neighbour of `u0095Chi`, differing exclusively on permutations
    of `(9, 10, 11)`. -/
def u0095NeighbourChi (a b c : Fin 12) : Int :=
  if sameTripleSet a b c 9 10 11 then -u0095Chi a b c else u0095Chi a b c

/-- Explicit 12 integer near-miss coordinates realizing 219 of 220 sorted triples of `u0095_16551`. -/
def nearMissPointsInt (i : Fin 12) : Int × Int :=
  match i.val with
  | 0 => (4, 0)
  | 1 => (7, 0)
  | 2 => (10, 1)
  | 3 => (11, 6)
  | 4 => (11, 10)
  | 5 => (2, 10)
  | 6 => (1, 8)
  | 7 => (0, 4)
  | 8 => (1, 1)
  | 9 => (8, 3)
  | 10 => (5, 5)
  | _ => (2, 5)

/-- The 12 integer near-miss points embedded in `ℝ²`. -/
def nearMissPoints (i : Fin 12) : ℝ × ℝ :=
  ((nearMissPointsInt i).1, (nearMissPointsInt i).2)

private theorem covector_to_challenge {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    {v : Fin n → Int} (h : DobbinsLeeOrderTypeThreeInterior.IsCovector chi v) :
    IsCovector chi v := by
  induction h with
  | zero => exact .zero
  | cocircuit p q hpq => exact .cocircuit p q hpq
  | compose _ _ ih1 ih2 => exact .compose ih1 ih2

private theorem covector_from_challenge {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    {v : Fin n → Int} (h : IsCovector chi v) :
    DobbinsLeeOrderTypeThreeInterior.IsCovector chi v := by
  induction h with
  | zero => exact .zero
  | cocircuit p q hpq => exact .cocircuit p q hpq
  | compose _ _ ih1 ih2 => exact .compose ih1 ih2

private theorem covector_iff {n : ℕ} {chi : Fin n → Fin n → Fin n → Int} {v : Fin n → Int} :
    IsCovector chi v ↔ DobbinsLeeOrderTypeThreeInterior.IsCovector chi v :=
  ⟨covector_from_challenge, covector_to_challenge⟩

/-- `u0095Chi` restricted to sorted triples reproduces `u0095Str` character-for-character. -/
theorem u0095Chi_matches_str : renderSortedSigns u0095Chi = u0095Str :=
  DobbinsLeeOrderTypeThreeInterior.u0095Chi_matches_str

/-- Exact 3-term Grassmann–Plücker determinant identity in `ℝ²`. -/
theorem grassmann_plucker_det (x a b c d : ℝ × ℝ) :
    orientDet x a b * orientDet x c d -
    orientDet x a c * orientDet x b d +
    orientDet x a d * orientDet x b c = 0 :=
  DobbinsLeeOrderTypeThreeInterior.grassmann_plucker_det x a b c d

/-- For uniform alternating rank-3 sign functions, 3-term GP implies general 4-term GP. -/
theorem threeTermGP_implies_generalGP {n : ℕ} (chi : Fin n → Fin n → Fin n → Int)
    (halt : IsAlternating chi) (hsimp : IsSimple chi) (hgp : SatisfiesThreeTermGP chi) :
    SatisfiesGeneralGP chi :=
  DobbinsLeeOrderTypeThreeInterior.threeTermGP_implies_generalGP chi halt hsimp hgp

/-- For uniform alternating rank-3 sign functions, 3-term GP implies full exchange B2. -/
theorem threeTermGP_implies_exchangeB2 {n : ℕ} (chi : Fin n → Fin n → Fin n → Int)
    (halt : IsAlternating chi) (hsimp : IsSimple chi) (hgp : SatisfiesThreeTermGP chi) :
    SatisfiesExchangeB2 chi :=
  DobbinsLeeOrderTypeThreeInterior.threeTermGP_implies_exchangeB2 chi halt hsimp hgp

/-- `u0095_16551` is a valid simple abstract order type on `Fin 12`. -/
theorem u0095_is_simple_abstract_order_type : IsSimpleAbstractOrderType u0095Chi := by
  have h := DobbinsLeeOrderTypeThreeInterior.u0095_is_simple_abstract_order_type
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    covector_to_challenge h.2.2.2.2.2.2⟩

/-- All three definitions of extreme/interior agree on `u0095_16551`, giving extreme points
    `0..8` and exactly 3 interior points `9, 10, 11`. -/
theorem u0095_extreme_and_interior :
    (∀ p : Fin 12,
      (IsHullExtreme u0095Chi p ↔ p.val < 9) ∧
      (IsCovectorExtreme u0095Chi p ↔ p.val < 9) ∧
      (IsTriangleInterior u0095Chi p ↔ 9 ≤ p.val)) ∧
    HasExactlyThree (IsTriangleInterior u0095Chi) ∧
    HasExactlyThree (fun p => ¬ IsHullExtreme u0095Chi p) ∧
    HasExactlyThree (fun p => ¬ IsCovectorExtreme u0095Chi p) := by
  have h := DobbinsLeeOrderTypeThreeInterior.u0095_extreme_and_interior
  refine ⟨fun p => ⟨(h.1 p).1, covector_iff.trans (h.1 p).2.1, (h.1 p).2.2⟩,
    h.2.1, h.2.2.1, ?_⟩
  rcases h.2.2.2 with ⟨i, j, k, hij, hjk, hik, hall⟩
  exact ⟨i, j, k, hij, hjk, hik, fun x => (not_congr covector_iff).trans (hall x)⟩

/-- `u0095_16551` is not realizable by any 12 points in `ℝ²`. -/
theorem u0095_not_realizable : ¬ IsRealizable u0095Chi :=
  DobbinsLeeOrderTypeThreeInterior.u0095_not_realizable

/-- The mirror image `-u0095_16551` is also not realizable in `ℝ²`. -/
theorem u0095_mirror_not_realizable : ¬ IsRealizable (negChi u0095Chi) :=
  DobbinsLeeOrderTypeThreeInterior.u0095_mirror_not_realizable

/-- Negative answer to Dobbins and Lee (2024), Question 4.5 (`arXiv:2206.01253v2`). -/
theorem dobbins_lee_question_4_5_false :
    ¬ (∀ (n : ℕ) (chi : Fin n → Fin n → Fin n → Int),
        IsSimpleAbstractOrderType chi →
        HasExactlyThree (IsTriangleInterior chi) →
        HasExactlyThree (fun p => ¬ IsHullExtreme chi p) →
        HasExactlyThree (fun p => ¬ IsCovectorExtreme chi p) →
        IsRealizable chi) := by
  intro hall
  exact u0095_not_realizable
    (hall 12 u0095Chi u0095_is_simple_abstract_order_type
      u0095_extreme_and_interior.2.1
      u0095_extreme_and_interior.2.2.1
      u0095_extreme_and_interior.2.2.2)

/-- `nearMissPoints` realizes the 1-sign-flipped neighbour `u0095NeighbourChi`,
    which is itself a valid simple abstract order type. -/
theorem nearMiss_realizes_neighbour :
    Realizes nearMissPoints u0095NeighbourChi ∧ IsSimpleAbstractOrderType u0095NeighbourChi := by
  have h := DobbinsLeeOrderTypeThreeInterior.nearMiss_realizes_neighbour
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    covector_to_challenge h.2.2.2.2.2.2.2⟩

/-- `nearMissPoints` agrees with `u0095Chi` on 219 of 220 sorted triples,
    disagreeing exclusively on `(9, 10, 11)` (`det = +6` vs `-1`). -/
theorem nearMiss_agrees_except_9_10_11 :
    (∀ a b c : Fin 12, sameTripleSet a b c 9 10 11 = false →
      (u0095Chi a b c = 1 → 0 < orientDet (nearMissPoints a) (nearMissPoints b) (nearMissPoints c)) ∧
      (u0095Chi a b c = -1 → orientDet (nearMissPoints a) (nearMissPoints b) (nearMissPoints c) < 0) ∧
      (u0095Chi a b c = 0 → orientDet (nearMissPoints a) (nearMissPoints b) (nearMissPoints c) = 0)) ∧
    orientDet (nearMissPoints 9) (nearMissPoints 10) (nearMissPoints 11) = 6 ∧
    u0095Chi 9 10 11 = -1 :=
  DobbinsLeeOrderTypeThreeInterior.nearMiss_agrees_except_9_10_11

end DobbinsLeeOrderTypeThreeInteriorChallenge
