/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DobbinsLeeOrderTypeThreeInterior.Defs

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Theory of Uniform Rank-3 Chirotopes and Realizability

Pure-kernel proofs of:
* `grassmann_plucker_det`: the exact 3-term Grassmann–Plücker determinant identity in `ℝ²`.
* `threeTermGP_implies_generalGP`: for uniform alternating rank-3 maps, 3-term GP implies
  general 4-term GP (via reorientation and 3-cycle-free 4-tournaments).
* `threeTermGP_implies_exchangeB2`: 3-term GP implies full chirotope exchange axiom (B2).
* `hullExtreme_not_triangleInterior`, `triangleInterior_not_covectorExtreme`,
  `hull_covector_extreme`, `hull_all_plus_covector`: equivalence machinery connecting
  hull edges, triangles, and covectors.
* `realizes_threeTermGP` and `realizes_acyclic`: every simple realizable sign assignment
  automatically satisfies 3-term GP and circuit acyclicity.
-/

@[expose] public section

namespace DobbinsLeeOrderTypeThreeInterior

/-! ### Determinant identities in `ℝ²` -/

/-- Lemma A: exact 3-term Grassmann–Plücker determinant identity in `ℝ²`. -/
theorem grassmann_plucker_det (x a b c d : ℝ × ℝ) :
    orientDet x a b * orientDet x c d -
    orientDet x a c * orientDet x b d +
    orientDet x a d * orientDet x b c = 0 := by
  unfold orientDet
  ring

/-- Four-point affine circuit identity in `ℝ²`: `[bcd] - [acd] + [abd] - [abc] = 0`. -/
theorem affine_circuit_det (a b c d : ℝ × ℝ) :
    orientDet b c d - orientDet a c d + orientDet a b d - orientDet a b c = 0 := by
  unfold orientDet
  ring

/-- Swapping the first two points negates `orientDet`. -/
theorem orientDet_swap12 (p q r : ℝ × ℝ) : orientDet q p r = -orientDet p q r := by
  unfold orientDet; ring

/-- Swapping the last two points negates `orientDet`. -/
theorem orientDet_swap23 (p q r : ℝ × ℝ) : orientDet p r q = -orientDet p q r := by
  unfold orientDet; ring

/-- Reflecting points across the horizontal axis negates `orientDet`. -/
theorem orientDet_reflect (p q r : ℝ × ℝ) :
    orientDet (p.1, -p.2) (q.1, -q.2) (r.1, -r.2) = -orientDet p q r := by
  unfold orientDet; ring

/-! ### Basic alternation helpers -/

theorem alt_self_12 {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (a c : Fin n) : chi a a c = 0 :=
  halt.1 a a c (Or.inl rfl)

theorem alt_self_23 {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (a b : Fin n) : chi a b b = 0 :=
  halt.1 a b b (Or.inr (Or.inl rfl))

theorem alt_self_13 {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (a b : Fin n) : chi a b a = 0 :=
  halt.1 a b a (Or.inr (Or.inr rfl))

theorem alt_swap12 {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (a b c : Fin n) : chi b a c = -chi a b c :=
  (halt.2 a b c).1

theorem alt_swap23 {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (a b c : Fin n) : chi a c b = -chi a b c :=
  (halt.2 a b c).2

theorem alt_cycle1 {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (a b c : Fin n) : chi b c a = chi a b c := by
  rw [alt_swap23 halt b a c, alt_swap12 halt a b c, neg_neg]

theorem alt_cycle2 {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (a b c : Fin n) : chi c a b = chi a b c := by
  rw [← alt_cycle1 halt c a b]

theorem alt_swap13 {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (a b c : Fin n) : chi c b a = -chi a b c := by
  rw [alt_swap12 halt b c a, alt_cycle1 halt a b c]

theorem alt_simple_range {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (hsimp : IsSimple chi) (a b c : Fin n) :
    chi a b c = 0 ∨ chi a b c = 1 ∨ chi a b c = -1 := by
  by_cases hab : a = b
  · exact Or.inl (halt.1 a b c (Or.inl hab))
  · by_cases hbc : b = c
    · exact Or.inl (halt.1 a b c (Or.inr (Or.inl hbc)))
    · by_cases hac : a = c
      · exact Or.inl (halt.1 a b c (Or.inr (Or.inr hac)))
      · exact Or.inr (hsimp a b c hab hbc hac)

/-! ### Reorientation preserves alternation, simplicity, and 3-term GP -/

/-- Reorientation of `chi` by a sign function `σ : Fin n → Int`. -/
def reorient {n : ℕ} (chi : Fin n → Fin n → Fin n → Int) (σ : Fin n → Int) :
    Fin n → Fin n → Fin n → Int :=
  fun a b c => σ a * σ b * σ c * chi a b c

private lemma pm1_mul_pm1 {x y : Int} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private lemma pm1_sq {x : Int} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> decide

private lemma reorient_alt {n : ℕ} {chi : Fin n → Fin n → Fin n → Int} {σ : Fin n → Int}
    (halt : IsAlternating chi) : IsAlternating (reorient chi σ) := by
  refine ⟨?_, ?_⟩
  · intro a b c h
    unfold reorient
    rw [halt.1 a b c h, mul_zero]
  · intro a b c
    unfold reorient
    constructor
    · rw [alt_swap12 halt a b c]; ring
    · rw [alt_swap23 halt a b c]; ring

private lemma reorient_simple {n : ℕ} {chi : Fin n → Fin n → Fin n → Int} {σ : Fin n → Int}
    (hsimp : IsSimple chi) (hσ : ∀ u, σ u = 1 ∨ σ u = -1) : IsSimple (reorient chi σ) := by
  intro a b c hab hbc hac
  unfold reorient
  exact pm1_mul_pm1 (pm1_mul_pm1 (pm1_mul_pm1 (hσ a) (hσ b)) (hσ c)) (hsimp a b c hab hbc hac)

private lemma reorient_threeTermGP {n : ℕ} {chi : Fin n → Fin n → Fin n → Int} {σ : Fin n → Int}
    (hgp : SatisfiesThreeTermGP chi) (hσ : ∀ u, σ u = 1 ∨ σ u = -1) :
    SatisfiesThreeTermGP (reorient chi σ) := by
  intro x a b c d hxa hxb hxc hxd hab hac had hbc hbd hcd
  have hbase := hgp x a b c d hxa hxb hxc hxd hab hac had hbc hbd hcd
  have hε : σ a * σ b * σ c * σ d = 1 ∨ σ a * σ b * σ c * σ d = -1 :=
    pm1_mul_pm1 (pm1_mul_pm1 (pm1_mul_pm1 (hσ a) (hσ b)) (hσ c)) (hσ d)
  have hxx : σ x * σ x = 1 := pm1_sq (hσ x)
  have ht0 : reorient chi σ x a b * reorient chi σ x c d =
      (σ a * σ b * σ c * σ d) * (chi x a b * chi x c d) := by
    unfold reorient
    calc
      σ x * σ a * σ b * chi x a b * (σ x * σ c * σ d * chi x c d)
          = (σ x * σ x) * (σ a * σ b * σ c * σ d) * (chi x a b * chi x c d) := by ring
      _ = 1 * (σ a * σ b * σ c * σ d) * (chi x a b * chi x c d) := by rw [hxx]
      _ = (σ a * σ b * σ c * σ d) * (chi x a b * chi x c d) := by ring
  have ht1 : -(reorient chi σ x a c * reorient chi σ x b d) =
      (σ a * σ b * σ c * σ d) * (-(chi x a c * chi x b d)) := by
    unfold reorient
    calc
      -(σ x * σ a * σ c * chi x a c * (σ x * σ b * σ d * chi x b d))
          = (σ x * σ x) * (σ a * σ b * σ c * σ d) * (-(chi x a c * chi x b d)) := by ring
      _ = 1 * (σ a * σ b * σ c * σ d) * (-(chi x a c * chi x b d)) := by rw [hxx]
      _ = (σ a * σ b * σ c * σ d) * (-(chi x a c * chi x b d)) := by ring
  have ht2 : reorient chi σ x a d * reorient chi σ x b c =
      (σ a * σ b * σ c * σ d) * (chi x a d * chi x b c) := by
    unfold reorient
    calc
      σ x * σ a * σ d * chi x a d * (σ x * σ b * σ c * chi x b c)
          = (σ x * σ x) * (σ a * σ b * σ c * σ d) * (chi x a d * chi x b c) := by ring
      _ = 1 * (σ a * σ b * σ c * σ d) * (chi x a d * chi x b c) := by rw [hxx]
      _ = (σ a * σ b * σ c * σ d) * (chi x a d * chi x b c) := by ring
  dsimp only
  rw [ht0, ht1, ht2]
  rcases hε with h1 | hm1
  · rw [h1]; simpa using hbase
  · rw [hm1]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact hbase.2 ⟨by omega, by omega, by omega⟩
    · rintro ⟨h0, h1, h2⟩; exact hbase.1 ⟨by omega, by omega, by omega⟩

/-! ### General 4-term Grassmann–Plücker from 3-term GP -/

/-- Helper predicate for a single 4-term GP instance. -/
private def fourTermMixed (t1 t2 t3 t4 : Int) : Prop :=
  (t1 = 0 ∧ t2 = 0 ∧ t3 = 0 ∧ t4 = 0) ∨
  ((0 < t1 ∨ 0 < t2 ∨ 0 < t3 ∨ 0 < t4) ∧ (t1 < 0 ∨ t2 < 0 ∨ t3 < 0 ∨ t4 < 0))

private lemma fourTermMixed_pair_cancel {a : Int} : fourTermMixed a (-a) 0 0 := by
  unfold fourTermMixed
  by_cases ha : a = 0
  · subst ha; left; decide
  · right; constructor <;> omega

private lemma fourTermMixed_neg {t1 t2 t3 t4 : Int} (h : fourTermMixed t1 t2 t3 t4) :
    fourTermMixed (-t1) (-t2) (-t3) (-t4) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨hp, hn⟩
  · left; omega
  · right; constructor <;> omega

private lemma fourTermMixed_perm_12 {t1 t2 t3 t4 : Int} (h : fourTermMixed t1 t2 t3 t4) :
    fourTermMixed t2 t1 t3 t4 := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨hp, hn⟩
  · left; exact ⟨h2, h1, h3, h4⟩
  · right; constructor <;> omega

private lemma fourTermMixed_perm_13 {t1 t2 t3 t4 : Int} (h : fourTermMixed t1 t2 t3 t4) :
    fourTermMixed t3 t2 t1 t4 := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨hp, hn⟩
  · left; exact ⟨h3, h2, h1, h4⟩
  · right; constructor <;> omega

private lemma fourTermMixed_perm_14 {t1 t2 t3 t4 : Int} (h : fourTermMixed t1 t2 t3 t4) :
    fourTermMixed t4 t2 t3 t1 := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨hp, hn⟩
  · left; exact ⟨h4, h2, h3, h1⟩
  · right; constructor <;> omega

private lemma generalGP_at_y1_eq_x1 {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (hsimp : IsSimple chi) (hgp : SatisfiesThreeTermGP chi)
    {x1 x2 x3 x4 y2 : Fin n}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (hx1y2 : x1 ≠ y2) :
    fourTermMixed
      (chi x2 x3 x4 * chi x1 x1 y2)
      (-(chi x1 x3 x4 * chi x2 x1 y2))
      (chi x1 x2 x4 * chi x3 x1 y2)
      (-(chi x1 x2 x3 * chi x4 x1 y2)) := by
  have ht1 : chi x2 x3 x4 * chi x1 x1 y2 = 0 := by rw [alt_self_12 halt, mul_zero]
  rw [ht1]
  by_cases hy22 : y2 = x2
  · rw [hy22]
    have ht2 : -(chi x1 x3 x4 * chi x2 x1 x2) = 0 := by rw [alt_self_13 halt, mul_zero, neg_zero]
    have ht4 : -(chi x1 x2 x3 * chi x4 x1 x2) = -(chi x1 x2 x4 * chi x3 x1 x2) := by
      rw [alt_cycle2 halt x1 x2 x4, alt_cycle2 halt x1 x2 x3]; ring
    rw [ht2, ht4]
    have h := @fourTermMixed_pair_cancel (chi x1 x2 x4 * chi x3 x1 x2)
    rcases h with ⟨h1, h2, _, _⟩ | ⟨hp, hn⟩
    · left; omega
    · right; constructor <;> omega
  · by_cases hy23 : y2 = x3
    · rw [hy23]
      have ht3 : chi x1 x2 x4 * chi x3 x1 x3 = 0 := by rw [alt_self_13 halt, mul_zero]
      have ht4 : -(chi x1 x2 x3 * chi x4 x1 x3) = -(-(chi x1 x3 x4 * chi x2 x1 x3)) := by
        rw [alt_cycle2 halt x1 x3 x4, alt_swap12 halt x1 x2 x3]; ring
      rw [ht3, ht4]
      have h := @fourTermMixed_pair_cancel (-(chi x1 x3 x4 * chi x2 x1 x3))
      rcases h with ⟨h1, h2, _, _⟩ | ⟨hp, hn⟩
      · left; omega
      · right; constructor <;> omega
    · by_cases hy24 : y2 = x4
      · rw [hy24]
        have ht4 : -(chi x1 x2 x3 * chi x4 x1 x4) = 0 := by rw [alt_self_13 halt, mul_zero, neg_zero]
        have ht3 : chi x1 x2 x4 * chi x3 x1 x4 = -(-(chi x1 x3 x4 * chi x2 x1 x4)) := by
          rw [alt_swap12 halt x1 x2 x4, alt_swap12 halt x1 x3 x4]; ring
        rw [ht4, ht3]
        have h := @fourTermMixed_pair_cancel (-(chi x1 x3 x4 * chi x2 x1 x4))
        rcases h with ⟨h1, h2, _, _⟩ | ⟨hp, hn⟩
        · left; omega
        · right; constructor <;> omega
      · have h3 := hgp x1 x2 x3 x4 y2 h12 h13 h14 hx1y2 h23 h24 (Ne.symm hy22) h34 (Ne.symm hy23) (Ne.symm hy24)
        have hu0 : chi x1 x2 x3 * chi x1 x4 y2 = -(chi x1 x2 x3 * chi x4 x1 y2) := by
          rw [alt_swap12 halt x4 x1 y2]; ring
        have hu1 : -(chi x1 x2 x4 * chi x1 x3 y2) = chi x1 x2 x4 * chi x3 x1 y2 := by
          rw [alt_swap12 halt x3 x1 y2]; ring
        have hu2 : chi x1 x2 y2 * chi x1 x3 x4 = -(chi x1 x3 x4 * chi x2 x1 y2) := by
          rw [alt_swap12 halt x2 x1 y2]; ring
        have hp2 : -(chi x1 x3 x4 * chi x2 x1 y2) = 1 ∨ -(chi x1 x3 x4 * chi x2 x1 y2) = -1 := by
          have := pm1_mul_pm1 (hsimp x1 x3 x4 h13 h34 h14) (hsimp x2 x1 y2 (Ne.symm h12) hx1y2 (Ne.symm hy22))
          rcases this with h | h <;> simp [h]
        have hp3 : chi x1 x2 x4 * chi x3 x1 y2 = 1 ∨ chi x1 x2 x4 * chi x3 x1 y2 = -1 :=
          pm1_mul_pm1 (hsimp x1 x2 x4 h12 h24 h14) (hsimp x3 x1 y2 (Ne.symm h13) hx1y2 (Ne.symm hy23))
        have hp4 : -(chi x1 x2 x3 * chi x4 x1 y2) = 1 ∨ -(chi x1 x2 x3 * chi x4 x1 y2) = -1 := by
          have := pm1_mul_pm1 (hsimp x1 x2 x3 h12 h23 h13) (hsimp x4 x1 y2 (Ne.symm h14) hx1y2 (Ne.symm hy24))
          rcases this with h | h <;> simp [h]
        dsimp only at h3
        rw [hu0, hu1, hu2] at h3
        right
        rcases hp2 with h2 | h2 <;> rcases hp3 with h3' | h3' <;> rcases hp4 with h4 | h4
        · exfalso; exact h3.1 ⟨by omega, by omega, by omega⟩
        · constructor <;> omega
        · constructor <;> omega
        · constructor <;> omega
        · constructor <;> omega
        · constructor <;> omega
        · constructor <;> omega
        · exfalso; exact h3.2 ⟨by omega, by omega, by omega⟩

/-- Source-vertex lemma for a 3-cycle-free tournament on 4 elements. -/
private lemma tournament4_has_source
    (r : Fin 4 → Fin 4 → Int)
    (hanti : ∀ i j, r j i = -r i j)
    (hpm : ∀ i j, i ≠ j → (r i j = 1 ∨ r i j = -1))
    (hno3 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ (r i j = 1 ∧ r j k = 1 ∧ r k i = 1)) :
    ∃ p : Fin 4, ∀ q : Fin 4, q ≠ p → r p q = 1 := by
  -- Record the edge signs and split on which of 1, 2 and 3 are beaten by 0
  have h12 := hpm 1 2 (by decide)
  have h23 := hpm 2 3 (by decide)
  have h31 := hpm 3 1 (by decide)
  have h01 := hpm 0 1 (by decide)
  have h02 := hpm 0 2 (by decide)
  have h03 := hpm 0 3 (by decide)
  have h10 : r 1 0 = -r 0 1 := hanti 0 1
  have h20 : r 2 0 = -r 0 2 := hanti 0 2
  have h30 : r 3 0 = -r 0 3 := hanti 0 3
  have h21 : r 2 1 = -r 1 2 := hanti 1 2
  have h32 : r 3 2 = -r 2 3 := hanti 2 3
  have h13 : r 1 3 = -r 3 1 := hanti 3 1
  by_cases c01 : r 0 1 = 1 <;> by_cases c02 : r 0 2 = 1 <;> by_cases c03 : r 0 3 = 1
  · refine ⟨0, fun q hq => ?_⟩; fin_cases q <;> first | exact absurd rfl hq | assumption
  · -- 0 beats 1, 2; 3 beats 0 -> 3 must beat 1 and 2 else 3-cycle
    refine ⟨3, fun q hq => ?_⟩
    have hr30_1 : r 3 0 = 1 := by omega
    have hr31_1 : r 3 1 = 1 := by
      rcases h31 with h | h
      · exact h
      · exfalso; exact hno3 0 1 3 (by decide) (by decide) (by decide) ⟨c01, by omega, hr30_1⟩
    have hr32_1 : r 3 2 = 1 := by
      rcases h23 with h | h
      · exfalso; exact hno3 0 2 3 (by decide) (by decide) (by decide) ⟨c02, h, hr30_1⟩
      · omega
    fin_cases q <;> first | exact absurd rfl hq | assumption
  · -- 0 beats 1, 3; 2 beats 0 -> 2 is source
    refine ⟨2, fun q hq => ?_⟩
    have hr20_1 : r 2 0 = 1 := by omega
    have hr21_1 : r 2 1 = 1 := by
      rcases h12 with h | h
      · exfalso; exact hno3 0 1 2 (by decide) (by decide) (by decide) ⟨c01, h, hr20_1⟩
      · omega
    have hr23_1 : r 2 3 = 1 := by
      rcases h23 with h | h
      · exact h
      · exfalso; exact hno3 0 3 2 (by decide) (by decide) (by decide) ⟨c03, by omega, hr20_1⟩
    fin_cases q <;> first | exact absurd rfl hq | assumption
  · -- 0 beats 1; 2 and 3 beat 0 -> winner of (2,3) is source
    have hr20_1 : r 2 0 = 1 := by omega
    have hr30_1 : r 3 0 = 1 := by omega
    rcases h23 with hr23_1 | hr23_m1
    · refine ⟨2, fun q hq => ?_⟩
      have hr21_1 : r 2 1 = 1 := by
        rcases h12 with h | h
        · exfalso; exact hno3 0 1 2 (by decide) (by decide) (by decide) ⟨c01, h, hr20_1⟩
        · omega
      fin_cases q <;> first | exact absurd rfl hq | assumption
    · refine ⟨3, fun q hq => ?_⟩
      have hr32_1 : r 3 2 = 1 := by omega
      have hr31_1 : r 3 1 = 1 := by
        rcases h31 with h | h
        · exact h
        · exfalso; exact hno3 0 1 3 (by decide) (by decide) (by decide) ⟨c01, by omega, hr30_1⟩
      fin_cases q <;> first | exact absurd rfl hq | assumption
  · -- 0 beats 2, 3; 1 beats 0 -> 1 is source
    refine ⟨1, fun q hq => ?_⟩
    have hr10_1 : r 1 0 = 1 := by omega
    have hr12_1 : r 1 2 = 1 := by
      rcases h12 with h | h
      · exact h
      · exfalso; exact hno3 0 2 1 (by decide) (by decide) (by decide) ⟨c02, by omega, hr10_1⟩
    have hr13_1 : r 1 3 = 1 := by
      rcases h31 with h | h
      · exfalso; exact hno3 0 3 1 (by decide) (by decide) (by decide) ⟨c03, h, hr10_1⟩
      · omega
    fin_cases q <;> first | exact absurd rfl hq | assumption
  · -- 0 beats 2; 1 and 3 beat 0 -> winner of (1,3) is source
    have hr10_1 : r 1 0 = 1 := by omega
    have hr30_1 : r 3 0 = 1 := by omega
    rcases h31 with hr31_1 | hr31_m1
    · refine ⟨3, fun q hq => ?_⟩
      have hr32_1 : r 3 2 = 1 := by
        rcases h23 with h | h
        · exfalso; exact hno3 0 2 3 (by decide) (by decide) (by decide) ⟨c02, h, hr30_1⟩
        · omega
      fin_cases q <;> first | exact absurd rfl hq | assumption
    · refine ⟨1, fun q hq => ?_⟩
      have hr13_1 : r 1 3 = 1 := by omega
      have hr12_1 : r 1 2 = 1 := by
        rcases h12 with h | h
        · exact h
        · exfalso; exact hno3 0 2 1 (by decide) (by decide) (by decide) ⟨c02, by omega, hr10_1⟩
      fin_cases q <;> first | exact absurd rfl hq | assumption
  · -- 0 beats 3; 1 and 2 beat 0 -> winner of (1,2) is source
    have hr10_1 : r 1 0 = 1 := by omega
    have hr20_1 : r 2 0 = 1 := by omega
    rcases h12 with hr12_1 | hr12_m1
    · refine ⟨1, fun q hq => ?_⟩
      have hr13_1 : r 1 3 = 1 := by
        rcases h31 with h | h
        · exfalso; exact hno3 0 3 1 (by decide) (by decide) (by decide) ⟨c03, h, hr10_1⟩
        · omega
      fin_cases q <;> first | exact absurd rfl hq | assumption
    · refine ⟨2, fun q hq => ?_⟩
      have hr21_1 : r 2 1 = 1 := by omega
      have hr23_1 : r 2 3 = 1 := by
        rcases h23 with h | h
        · exact h
        · exfalso; exact hno3 0 3 2 (by decide) (by decide) (by decide) ⟨c03, by omega, hr20_1⟩
      fin_cases q <;> first | exact absurd rfl hq | assumption
  · -- 1, 2, 3 all beat 0 -> pick source among {1, 2, 3}
    have hr10_1 : r 1 0 = 1 := by omega
    have hr20_1 : r 2 0 = 1 := by omega
    have hr30_1 : r 3 0 = 1 := by omega
    rcases h12 with hr12_1 | hr12_m1
    · rcases h31 with hr31_1 | hr31_m1
      · refine ⟨3, fun q hq => ?_⟩
        have hr32_1 : r 3 2 = 1 := by
          rcases h23 with h | h
          · exfalso; exact hno3 1 2 3 (by decide) (by decide) (by decide) ⟨hr12_1, h, hr31_1⟩
          · omega
        fin_cases q <;> first | exact absurd rfl hq | assumption
      · refine ⟨1, fun q hq => ?_⟩
        have hr13_1 : r 1 3 = 1 := by omega
        fin_cases q <;> first | exact absurd rfl hq | assumption
    · have hr21_1 : r 2 1 = 1 := by omega
      rcases h23 with hr23_1 | hr23_m1
      · refine ⟨2, fun q hq => ?_⟩; fin_cases q <;> first | exact absurd rfl hq | assumption
      · refine ⟨3, fun q hq => ?_⟩
        have hr32_1 : r 3 2 = 1 := by omega
        have hr31_1 : r 3 1 = 1 := by
          rcases h31 with h | h
          · exact h
          · exfalso; exact hno3 3 2 1 (by decide) (by decide) (by decide) ⟨hr32_1, hr21_1, by omega⟩
        fin_cases q <;> first | exact absurd rfl hq | assumption

/-- Core 6-distinct-elements step: 3-term GP forbids all 4 terms of general GP having the same sign. -/
private lemma generalGP_six_distinct {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (hsimp : IsSimple chi) (hgp : SatisfiesThreeTermGP chi)
    {x1 x2 x3 x4 y1 y2 : Fin n}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (h1y1 : x1 ≠ y1) (h2y1 : x2 ≠ y1) (h3y1 : x3 ≠ y1) (h4y1 : x4 ≠ y1)
    (h1y2 : x1 ≠ y2) (h2y2 : x2 ≠ y2) (h3y2 : x3 ≠ y2) (h4y2 : x4 ≠ y2)
    (hy12 : y1 ≠ y2) :
    fourTermMixed
      (chi x2 x3 x4 * chi x1 y1 y2)
      (-(chi x1 x3 x4 * chi x2 y1 y2))
      (chi x1 x2 x4 * chi x3 y1 y2)
      (-(chi x1 x2 x3 * chi x4 y1 y2)) := by
  have hp1 := pm1_mul_pm1 (hsimp x2 x3 x4 h23 h34 h24) (hsimp x1 y1 y2 h1y1 hy12 h1y2)
  have hp2 : -(chi x1 x3 x4 * chi x2 y1 y2) = 1 ∨ -(chi x1 x3 x4 * chi x2 y1 y2) = -1 := by
    rcases pm1_mul_pm1 (hsimp x1 x3 x4 h13 h34 h14) (hsimp x2 y1 y2 h2y1 hy12 h2y2) with h | h <;> simp [h]
  have hp3 := pm1_mul_pm1 (hsimp x1 x2 x4 h12 h24 h14) (hsimp x3 y1 y2 h3y1 hy12 h3y2)
  have hp4 : -(chi x1 x2 x3 * chi x4 y1 y2) = 1 ∨ -(chi x1 x2 x3 * chi x4 y1 y2) = -1 := by
    rcases pm1_mul_pm1 (hsimp x1 x2 x3 h12 h23 h13) (hsimp x4 y1 y2 h4y1 hy12 h4y2) with h | h <;> simp [h]
  by_contra hbad
  -- Since each term is ±1 and not mixed, all four terms equal a common sign s ∈ {1, -1}
  have hsame : ∃ s : Int, (s = 1 ∨ s = -1) ∧
      chi x2 x3 x4 * chi x1 y1 y2 = s ∧
      -(chi x1 x3 x4 * chi x2 y1 y2) = s ∧
      chi x1 x2 x4 * chi x3 y1 y2 = s ∧
      -(chi x1 x2 x3 * chi x4 y1 y2) = s := by
    unfold fourTermMixed at hbad
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;>
      rcases hp3 with h3 | h3 <;> rcases hp4 with h4 | h4
    · exact ⟨1, Or.inl rfl, h1, h2, h3, h4⟩
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exfalso; apply hbad; right; constructor <;> omega
    · exact ⟨-1, Or.inr rfl, h1, h2, h3, h4⟩
  rcases hsame with ⟨s, hs, ht1, ht2, ht3, ht4⟩
  -- Reorient x1, x2, x3, x4 so that chi' x_i y1 y2 = 1
  let σ : Fin n → Int := fun u =>
    if u = x1 ∨ u = x2 ∨ u = x3 ∨ u = x4 then chi u y1 y2 else 1
  have hσ : ∀ u, σ u = 1 ∨ σ u = -1 := by
    intro u
    dsimp [σ]
    split_ifs with h
    · rcases h with h | h | h | h <;> rw [h]
      · exact hsimp x1 y1 y2 h1y1 hy12 h1y2
      · exact hsimp x2 y1 y2 h2y1 hy12 h2y2
      · exact hsimp x3 y1 y2 h3y1 hy12 h3y2
      · exact hsimp x4 y1 y2 h4y1 hy12 h4y2
    · exact Or.inl rfl
  have hσy1 : σ y1 = 1 := by
    dsimp [σ]; split_ifs with h
    · exfalso; rcases h with h | h | h | h
      · exact h1y1 h.symm
      · exact h2y1 h.symm
      · exact h3y1 h.symm
      · exact h4y1 h.symm
    · rfl
  have hσy2 : σ y2 = 1 := by
    dsimp [σ]; split_ifs with h
    · exfalso; rcases h with h | h | h | h
      · exact h1y2 h.symm
      · exact h2y2 h.symm
      · exact h3y2 h.symm
      · exact h4y2 h.symm
    · rfl
  let chi' := reorient chi σ
  have halt' : IsAlternating chi' := reorient_alt halt
  have hsimp' : IsSimple chi' := reorient_simple hsimp hσ
  have hgp' : SatisfiesThreeTermGP chi' := reorient_threeTermGP hgp hσ
  have hchi'_y : ∀ u, (u = x1 ∨ u = x2 ∨ u = x3 ∨ u = x4) → chi' u y1 y2 = 1 := by
    intro u hu
    have hσu : σ u = chi u y1 y2 := by dsimp [σ]; split_ifs; rfl
    have hpmu : chi u y1 y2 = 1 ∨ chi u y1 y2 = -1 := by
      rcases hu with h | h | h | h <;> rw [h]
      · exact hsimp x1 y1 y2 h1y1 hy12 h1y2
      · exact hsimp x2 y1 y2 h2y1 hy12 h2y2
      · exact hsimp x3 y1 y2 h3y1 hy12 h3y2
      · exact hsimp x4 y1 y2 h4y1 hy12 h4y2
    change σ u * σ y1 * σ y2 * chi u y1 y2 = 1
    rw [hσu, hσy1, hσy2, mul_one, mul_one]
    exact pm1_sq hpmu
  have hσ1 : σ x1 = chi x1 y1 y2 := by dsimp [σ]; simp
  have hσ2 : σ x2 = chi x2 y1 y2 := by dsimp [σ]; simp
  have hσ3 : σ x3 = chi x3 y1 y2 := by dsimp [σ]; simp
  have hσ4 : σ x4 = chi x4 y1 y2 := by dsimp [σ]; simp
  let s' : Int := σ x1 * σ x2 * σ x3 * σ x4 * s
  have hs' : s' = 1 ∨ s' = -1 :=
    pm1_mul_pm1 (pm1_mul_pm1 (pm1_mul_pm1 (pm1_mul_pm1 (hσ x1) (hσ x2)) (hσ x3)) (hσ x4)) hs
  have hc1 : chi' x2 x3 x4 = s' := by
    change σ x2 * σ x3 * σ x4 * chi x2 x3 x4 = σ x1 * σ x2 * σ x3 * σ x4 * s
    rw [← ht1, ← hσ1]
    have hsq := pm1_sq (hσ x1)
    calc
      σ x2 * σ x3 * σ x4 * chi x2 x3 x4
          = (σ x1 * σ x1) * (σ x2 * σ x3 * σ x4 * chi x2 x3 x4) := by rw [hsq]; ring
      _ = σ x1 * σ x2 * σ x3 * σ x4 * (chi x2 x3 x4 * σ x1) := by ring
  have hc2 : chi' x1 x3 x4 = -s' := by
    change σ x1 * σ x3 * σ x4 * chi x1 x3 x4 = -(σ x1 * σ x2 * σ x3 * σ x4 * s)
    rw [← ht2, ← hσ2]
    have hsq := pm1_sq (hσ x2)
    calc
      σ x1 * σ x3 * σ x4 * chi x1 x3 x4
          = (σ x2 * σ x2) * (σ x1 * σ x3 * σ x4 * chi x1 x3 x4) := by rw [hsq]; ring
      _ = -(σ x1 * σ x2 * σ x3 * σ x4 * -(chi x1 x3 x4 * σ x2)) := by ring
  have hc3 : chi' x1 x2 x4 = s' := by
    change σ x1 * σ x2 * σ x4 * chi x1 x2 x4 = σ x1 * σ x2 * σ x3 * σ x4 * s
    rw [← ht3, ← hσ3]
    have hsq := pm1_sq (hσ x3)
    calc
      σ x1 * σ x2 * σ x4 * chi x1 x2 x4
          = (σ x3 * σ x3) * (σ x1 * σ x2 * σ x4 * chi x1 x2 x4) := by rw [hsq]; ring
      _ = σ x1 * σ x2 * σ x3 * σ x4 * (chi x1 x2 x4 * σ x3) := by ring
  have hc4 : chi' x1 x2 x3 = -s' := by
    change σ x1 * σ x2 * σ x3 * chi x1 x2 x3 = -(σ x1 * σ x2 * σ x3 * σ x4 * s)
    rw [← ht4, ← hσ4]
    have hsq := pm1_sq (hσ x4)
    calc
      σ x1 * σ x2 * σ x3 * chi x1 x2 x3
          = (σ x4 * σ x4) * (σ x1 * σ x2 * σ x3 * chi x1 x2 x3) := by rw [hsq]; ring
      _ = -(σ x1 * σ x2 * σ x3 * σ x4 * -(chi x1 x2 x3 * σ x4)) := by ring
  -- Tournament on {x1, x2, x3, x4} seen from y1 has no 3-cycle
  let X : Fin 4 → Fin n := fun i =>
    match i.val with
    | 0 => x1
    | 1 => x2
    | 2 => x3
    | _ => x4
  have hX_inj : ∀ i j : Fin 4, i ≠ j → X i ≠ X j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [X] at hij ⊢ <;> first
      | exact absurd rfl hij
      | assumption
      | exact Ne.symm (by assumption)
  have hX_y1 : ∀ i : Fin 4, X i ≠ y1 := by intro i; fin_cases i <;> assumption
  have hX_y2 : ∀ i : Fin 4, X i ≠ y2 := by intro i; fin_cases i <;> assumption
  have hX_cy : ∀ i : Fin 4, chi' y1 y2 (X i) = 1 := by
    intro i
    rw [alt_cycle1 halt' (X i) y1 y2]
    fin_cases i
    · exact hchi'_y x1 (Or.inl rfl)
    · exact hchi'_y x2 (Or.inr (Or.inl rfl))
    · exact hchi'_y x3 (Or.inr (Or.inr (Or.inl rfl)))
    · exact hchi'_y x4 (Or.inr (Or.inr (Or.inr rfl)))
  have hsrc := tournament4_has_source (fun i j => chi' y1 (X i) (X j))
    (fun i j => alt_swap23 halt' y1 (X i) (X j))
    (fun i j hij => hsimp' y1 (X i) (X j) (Ne.symm (hX_y1 i)) (hX_inj i j hij) (Ne.symm (hX_y1 j)))
    (fun i j k hij hjk hik ⟨h1, h2, h3⟩ => by
      have hgp3 := hgp' y1 y2 (X i) (X j) (X k) hy12 (Ne.symm (hX_y1 i)) (Ne.symm (hX_y1 j)) (Ne.symm (hX_y1 k))
        (Ne.symm (hX_y2 i)) (Ne.symm (hX_y2 j)) (Ne.symm (hX_y2 k))
        (hX_inj i j hij) (hX_inj i k hik) (hX_inj j k hjk)
      dsimp only at hgp3
      rw [hX_cy i, hX_cy j, hX_cy k] at hgp3
      have hki' : -(chi' y1 (X i) (X k)) = 1 := by rw [← alt_swap23 halt', h3]
      exact hgp3.1 ⟨by rw [h2]; decide, by omega, by rw [h1]; decide⟩)
  rcases hsrc with ⟨p, hp⟩
  fin_cases p
  · -- Source is x1: apply 3-term GP of chi' at pivot x1 on (y1, x2, x3, x4)
    have e2 : chi' x1 y1 x2 = -1 := by
      have h : chi' y1 x1 x2 = 1 := hp 1 (by decide)
      rw [alt_swap12 halt' y1 x1 x2, h]
    have e3 : chi' x1 y1 x3 = -1 := by
      have h : chi' y1 x1 x3 = 1 := hp 2 (by decide)
      rw [alt_swap12 halt' y1 x1 x3, h]
    have e4 : chi' x1 y1 x4 = -1 := by
      have h : chi' y1 x1 x4 = 1 := hp 3 (by decide)
      rw [alt_swap12 halt' y1 x1 x4, h]
    have hfin := hgp' x1 y1 x2 x3 x4 h1y1 h12 h13 h14 (Ne.symm h2y1) (Ne.symm h3y1) (Ne.symm h4y1) h23 h24 h34
    dsimp only at hfin
    rw [e2, e3, e4, hc2, hc3, hc4] at hfin
    rcases hs' with h | h <;> rw [h] at hfin
    · exact hfin.1 ⟨by decide, by decide, by decide⟩
    · exact hfin.2 ⟨by decide, by decide, by decide⟩
  · -- Source is x2: apply 3-term GP of chi' at pivot x2 on (y1, x1, x3, x4)
    have e1 : chi' x2 y1 x1 = -1 := by
      have h : chi' y1 x2 x1 = 1 := hp 0 (by decide)
      rw [alt_swap12 halt' y1 x2 x1, h]
    have e3 : chi' x2 y1 x3 = -1 := by
      have h : chi' y1 x2 x3 = 1 := hp 2 (by decide)
      rw [alt_swap12 halt' y1 x2 x3, h]
    have e4 : chi' x2 y1 x4 = -1 := by
      have h : chi' y1 x2 x4 = 1 := hp 3 (by decide)
      rw [alt_swap12 halt' y1 x2 x4, h]
    have h214 : chi' x2 x1 x4 = -s' := by rw [alt_swap12 halt', hc3]
    have h213 : chi' x2 x1 x3 = s' := by rw [alt_swap12 halt', hc4, neg_neg]
    have hfin := hgp' x2 y1 x1 x3 x4 h2y1 (Ne.symm h12) h23 h24 (Ne.symm h1y1) (Ne.symm h3y1) (Ne.symm h4y1) h13 h14 h34
    dsimp only at hfin
    rw [e1, e3, e4, hc1, h214, h213] at hfin
    rcases hs' with h | h <;> rw [h] at hfin
    · exact hfin.2 ⟨by decide, by decide, by decide⟩
    · exact hfin.1 ⟨by decide, by decide, by decide⟩
  · -- Source is x3: apply 3-term GP of chi' at pivot x3 on (y1, x1, x2, x4)
    have e1 : chi' x3 y1 x1 = -1 := by
      have h : chi' y1 x3 x1 = 1 := hp 0 (by decide)
      rw [alt_swap12 halt' y1 x3 x1, h]
    have e2 : chi' x3 y1 x2 = -1 := by
      have h : chi' y1 x3 x2 = 1 := hp 1 (by decide)
      rw [alt_swap12 halt' y1 x3 x2, h]
    have e4 : chi' x3 y1 x4 = -1 := by
      have h : chi' y1 x3 x4 = 1 := hp 3 (by decide)
      rw [alt_swap12 halt' y1 x3 x4, h]
    have h324 : chi' x3 x2 x4 = -s' := by rw [alt_swap12 halt', hc1]
    have h314 : chi' x3 x1 x4 = s' := by rw [alt_swap12 halt', hc2, neg_neg]
    have h312 : chi' x3 x1 x2 = -s' := by rw [alt_cycle2 halt', hc4]
    have hfin := hgp' x3 y1 x1 x2 x4 h3y1 (Ne.symm h13) (Ne.symm h23) h34 (Ne.symm h1y1) (Ne.symm h2y1) (Ne.symm h4y1) h12 h14 h24
    dsimp only at hfin
    rw [e1, e2, e4, h324, h314, h312] at hfin
    rcases hs' with h | h <;> rw [h] at hfin
    · exact hfin.1 ⟨by decide, by decide, by decide⟩
    · exact hfin.2 ⟨by decide, by decide, by decide⟩
  · -- Source is x4: apply 3-term GP of chi' at pivot x4 on (y1, x1, x2, x3)
    have e1 : chi' x4 y1 x1 = -1 := by
      have h : chi' y1 x4 x1 = 1 := hp 0 (by decide)
      rw [alt_swap12 halt' y1 x4 x1, h]
    have e2 : chi' x4 y1 x2 = -1 := by
      have h : chi' y1 x4 x2 = 1 := hp 1 (by decide)
      rw [alt_swap12 halt' y1 x4 x2, h]
    have e3 : chi' x4 y1 x3 = -1 := by
      have h : chi' y1 x4 x3 = 1 := hp 2 (by decide)
      rw [alt_swap12 halt' y1 x4 x3, h]
    have h423 : chi' x4 x2 x3 = s' := by rw [alt_cycle2 halt', hc1]
    have h413 : chi' x4 x1 x3 = -s' := by rw [alt_cycle2 halt', hc2]
    have h412 : chi' x4 x1 x2 = s' := by rw [alt_cycle2 halt', hc3]
    have hfin := hgp' x4 y1 x1 x2 x3 h4y1 (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) (Ne.symm h1y1) (Ne.symm h2y1) (Ne.symm h3y1) h12 h13 h23
    dsimp only at hfin
    rw [e1, e2, e3, h423, h413, h412] at hfin
    rcases hs' with h | h <;> rw [h] at hfin
    · exact hfin.2 ⟨by decide, by decide, by decide⟩
    · exact hfin.1 ⟨by decide, by decide, by decide⟩

/-- Lemma B: for uniform alternating rank-3 sign functions, 3-term GP implies general 4-term GP. -/
theorem threeTermGP_implies_generalGP {n : ℕ} (chi : Fin n → Fin n → Fin n → Int)
    (halt : IsAlternating chi) (hsimp : IsSimple chi) (hgp : SatisfiesThreeTermGP chi) :
    SatisfiesGeneralGP chi := by
  intro x1 x2 x3 x4 y1 y2
  change fourTermMixed _ _ _ _
  by_cases hy12 : y1 = y2
  · subst hy12; left; simp [alt_self_23 halt]
  by_cases h12 : x1 = x2
  · subst h12
    have h3 : chi x1 x1 x4 * chi x3 y1 y2 = 0 := by rw [alt_self_12 halt, zero_mul]
    have h4 : -(chi x1 x1 x3 * chi x4 y1 y2) = 0 := by rw [alt_self_12 halt, zero_mul, neg_zero]
    rw [h3, h4]; exact fourTermMixed_pair_cancel
  by_cases h13 : x1 = x3
  · subst h13
    have h2 : -(chi x1 x1 x4 * chi x2 y1 y2) = 0 := by rw [alt_self_12 halt, zero_mul, neg_zero]
    have h4 : -(chi x1 x2 x1 * chi x4 y1 y2) = 0 := by rw [alt_self_13 halt, zero_mul, neg_zero]
    have h3 : chi x1 x2 x4 * chi x1 y1 y2 = -(chi x2 x1 x4 * chi x1 y1 y2) := by
      rw [alt_swap12 halt x1 x2 x4]; ring
    rw [h2, h4, h3]
    exact fourTermMixed_perm_13 (fourTermMixed_perm_12 (fourTermMixed_perm_13 fourTermMixed_pair_cancel))
  by_cases h14 : x1 = x4
  · subst h14
    have h2 : -(chi x1 x3 x1 * chi x2 y1 y2) = 0 := by rw [alt_self_13 halt, zero_mul, neg_zero]
    have h3 : chi x1 x2 x1 * chi x3 y1 y2 = 0 := by rw [alt_self_13 halt, zero_mul]
    have h4 : -(chi x1 x2 x3 * chi x1 y1 y2) = -(chi x2 x3 x1 * chi x1 y1 y2) := by
      rw [alt_cycle1 halt x1 x2 x3]
    rw [h2, h3, h4]
    have h := @fourTermMixed_pair_cancel (chi x2 x3 x1 * chi x1 y1 y2)
    rcases h with ⟨a, b, _, _⟩ | ⟨hp, hn⟩
    · left; omega
    · right; constructor <;> omega
  by_cases h23 : x2 = x3
  · subst h23
    have h1 : chi x2 x2 x4 * chi x1 y1 y2 = 0 := by rw [alt_self_12 halt, zero_mul]
    have h4 : -(chi x1 x2 x2 * chi x4 y1 y2) = 0 := by rw [alt_self_23 halt, zero_mul, neg_zero]
    rw [h1, h4]
    have h := @fourTermMixed_pair_cancel (chi x1 x2 x4 * chi x2 y1 y2)
    rcases h with ⟨a, b, _, _⟩ | ⟨hp, hn⟩
    · left; omega
    · right; constructor <;> omega
  by_cases h24 : x2 = x4
  · subst h24
    have h1 : chi x2 x3 x2 * chi x1 y1 y2 = 0 := by rw [alt_self_13 halt, zero_mul]
    have h3 : chi x1 x2 x2 * chi x3 y1 y2 = 0 := by rw [alt_self_23 halt, zero_mul]
    have h2 : -(chi x1 x3 x2 * chi x2 y1 y2) = -(-(chi x1 x2 x3 * chi x2 y1 y2)) := by
      rw [alt_swap23 halt x1 x3 x2]; ring
    rw [h1, h3, h2]
    have h := @fourTermMixed_pair_cancel (-(chi x1 x2 x3 * chi x2 y1 y2))
    rcases h with ⟨a, b, _, _⟩ | ⟨hp, hn⟩
    · left; omega
    · right; constructor <;> omega
  by_cases h34 : x3 = x4
  · subst h34
    have h1 : chi x2 x3 x3 * chi x1 y1 y2 = 0 := by rw [alt_self_23 halt, zero_mul]
    have h2 : -(chi x1 x3 x3 * chi x2 y1 y2) = 0 := by rw [alt_self_23 halt, zero_mul, neg_zero]
    rw [h1, h2]
    have h := @fourTermMixed_pair_cancel (chi x1 x2 x3 * chi x3 y1 y2)
    rcases h with ⟨a, b, _, _⟩ | ⟨hp, hn⟩
    · left; omega
    · right; constructor <;> omega
  -- Helper: swapping y1 and y2 negates all four terms
  have swap_y : ∀ a b c d u v : Fin n,
      fourTermMixed
        (chi b c d * chi a v u) (-(chi a c d * chi b v u))
        (chi a b d * chi c v u) (-(chi a b c * chi d v u)) →
      fourTermMixed
        (chi b c d * chi a u v) (-(chi a c d * chi b u v))
        (chi a b d * chi c u v) (-(chi a b c * chi d u v)) := by
    intro a b c d u v h
    have h' := fourTermMixed_neg h
    have e1 : -(chi b c d * chi a v u) = chi b c d * chi a u v := by rw [alt_swap23 halt a u v]; ring
    have e2 : -(-(chi a c d * chi b v u)) = -(chi a c d * chi b u v) := by rw [alt_swap23 halt b u v]; ring
    have e3 : -(chi a b d * chi c v u) = chi a b d * chi c u v := by rw [alt_swap23 halt c u v]; ring
    have e4 : -(-(chi a b c * chi d v u)) = -(chi a b c * chi d u v) := by rw [alt_swap23 halt d u v]; ring
    rw [e1, e2, e3, e4] at h'
    exact h'
  -- Overlap cases for y1, y2 with {x1, x2, x3, x4}
  by_cases h1y1 : x1 = y1
  · subst h1y1; exact generalGP_at_y1_eq_x1 halt hsimp hgp h12 h13 h14 h23 h24 h34 hy12
  by_cases h1y2 : x1 = y2
  · subst h1y2
    exact swap_y _ _ _ _ _ _ (generalGP_at_y1_eq_x1 halt hsimp hgp h12 h13 h14 h23 h24 h34 (Ne.symm hy12))
  by_cases h2y1 : x2 = y1
  · subst h2y1
    have h := generalGP_at_y1_eq_x1 halt hsimp hgp (Ne.symm h12) h23 h24 h13 h14 h34 hy12
    have h' := fourTermMixed_neg (fourTermMixed_perm_12 h)
    have e1 : -(-(chi x2 x3 x4 * chi x1 x2 y2)) = chi x2 x3 x4 * chi x1 x2 y2 := by ring
    have e2 : -(chi x1 x3 x4 * chi x2 x2 y2) = -(chi x1 x3 x4 * chi x2 x2 y2) := rfl
    have e3 : -(chi x2 x1 x4 * chi x3 x2 y2) = chi x1 x2 x4 * chi x3 x2 y2 := by rw [alt_swap12 halt x1 x2 x4]; ring
    have e4 : -(-(chi x2 x1 x3 * chi x4 x2 y2)) = -(chi x1 x2 x3 * chi x4 x2 y2) := by rw [alt_swap12 halt x1 x2 x3]; ring
    rw [e1, e2, e3, e4] at h'; exact h'
  by_cases h2y2 : x2 = y2
  · subst h2y2
    have h := generalGP_at_y1_eq_x1 halt hsimp hgp (Ne.symm h12) h23 h24 h13 h14 h34 (Ne.symm hy12)
    have h' := fourTermMixed_neg (fourTermMixed_perm_12 h)
    have e1 : -(-(chi x2 x3 x4 * chi x1 x2 y1)) = chi x2 x3 x4 * chi x1 x2 y1 := by ring
    have e3 : -(chi x2 x1 x4 * chi x3 x2 y1) = chi x1 x2 x4 * chi x3 x2 y1 := by rw [alt_swap12 halt x1 x2 x4]; ring
    have e4 : -(-(chi x2 x1 x3 * chi x4 x2 y1)) = -(chi x1 x2 x3 * chi x4 x2 y1) := by rw [alt_swap12 halt x1 x2 x3]; ring
    rw [e1, e3, e4] at h'; exact swap_y _ _ _ _ _ _ h'
  by_cases h3y1 : x3 = y1
  · subst h3y1
    have h := generalGP_at_y1_eq_x1 halt hsimp hgp (Ne.symm h13) (Ne.symm h23) h34 h12 h14 h24 hy12
    have e2 : -(chi x3 x2 x4 * chi x1 x3 y2) = chi x2 x3 x4 * chi x1 x3 y2 := by rw [alt_swap12 halt x2 x3 x4]; ring
    have e3 : chi x3 x1 x4 * chi x2 x3 y2 = -(chi x1 x3 x4 * chi x2 x3 y2) := by rw [alt_swap12 halt x1 x3 x4]; ring
    have e4 : -(chi x3 x1 x2 * chi x4 x3 y2) = -(chi x1 x2 x3 * chi x4 x3 y2) := by rw [alt_cycle2 halt x1 x2 x3]
    rw [e2, e3, e4] at h
    rcases h with ⟨a, b, c, d⟩ | ⟨hp, hn⟩
    · left; exact ⟨b, c, a, d⟩
    · right; constructor <;> omega
  by_cases h3y2 : x3 = y2
  · subst h3y2
    have h := generalGP_at_y1_eq_x1 halt hsimp hgp (Ne.symm h13) (Ne.symm h23) h34 h12 h14 h24 (Ne.symm hy12)
    have e2 : -(chi x3 x2 x4 * chi x1 x3 y1) = chi x2 x3 x4 * chi x1 x3 y1 := by rw [alt_swap12 halt x2 x3 x4]; ring
    have e3 : chi x3 x1 x4 * chi x2 x3 y1 = -(chi x1 x3 x4 * chi x2 x3 y1) := by rw [alt_swap12 halt x1 x3 x4]; ring
    have e4 : -(chi x3 x1 x2 * chi x4 x3 y1) = -(chi x1 x2 x3 * chi x4 x3 y1) := by rw [alt_cycle2 halt x1 x2 x3]
    rw [e2, e3, e4] at h
    apply swap_y
    rcases h with ⟨a, b, c, d⟩ | ⟨hp, hn⟩
    · left; exact ⟨b, c, a, d⟩
    · right; constructor <;> omega
  by_cases h4y1 : x4 = y1
  · subst h4y1
    have h := generalGP_at_y1_eq_x1 halt hsimp hgp (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) h12 h13 h23 hy12
    have h' := fourTermMixed_neg h
    have e2 : -(-(chi x4 x2 x3 * chi x1 x4 y2)) = chi x2 x3 x4 * chi x1 x4 y2 := by rw [alt_cycle2 halt x2 x3 x4]; ring
    have e3 : -(chi x4 x1 x3 * chi x2 x4 y2) = -(chi x1 x3 x4 * chi x2 x4 y2) := by rw [alt_cycle2 halt x1 x3 x4]
    have e4 : -(-(chi x4 x1 x2 * chi x3 x4 y2)) = chi x1 x2 x4 * chi x3 x4 y2 := by rw [alt_cycle2 halt x1 x2 x4]; ring
    rw [e2, e3, e4] at h'
    rcases h' with ⟨a, b, c, d⟩ | ⟨hp, hn⟩
    · left; exact ⟨b, c, d, a⟩
    · right; constructor <;> omega
  by_cases h4y2 : x4 = y2
  · subst h4y2
    have h := generalGP_at_y1_eq_x1 halt hsimp hgp (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) h12 h13 h23 (Ne.symm hy12)
    have h' := fourTermMixed_neg h
    have e2 : -(-(chi x4 x2 x3 * chi x1 x4 y1)) = chi x2 x3 x4 * chi x1 x4 y1 := by rw [alt_cycle2 halt x2 x3 x4]; ring
    have e3 : -(chi x4 x1 x3 * chi x2 x4 y1) = -(chi x1 x3 x4 * chi x2 x4 y1) := by rw [alt_cycle2 halt x1 x3 x4]
    have e4 : -(-(chi x4 x1 x2 * chi x3 x4 y1)) = chi x1 x2 x4 * chi x3 x4 y1 := by rw [alt_cycle2 halt x1 x2 x4]; ring
    rw [e2, e3, e4] at h'
    apply swap_y
    rcases h' with ⟨a, b, c, d⟩ | ⟨hp, hn⟩
    · left; exact ⟨b, c, d, a⟩
    · right; constructor <;> omega
  exact generalGP_six_distinct halt hsimp hgp h12 h13 h14 h23 h24 h34
    h1y1 h2y1 h3y1 h4y1 h1y2 h2y2 h3y2 h4y2 hy12

/-- Lemma C: for uniform alternating rank-3 sign functions, 3-term GP implies full exchange B2. -/
theorem threeTermGP_implies_exchangeB2 {n : ℕ} (chi : Fin n → Fin n → Fin n → Int)
    (halt : IsAlternating chi) (hsimp : IsSimple chi) (hgp : SatisfiesThreeTermGP chi) :
    SatisfiesExchangeB2 chi := by
  have hgen := threeTermGP_implies_generalGP chi halt hsimp hgp
  intro x1 x2 x3 y1 y2 y3 hne
  have h4 := hgen x1 y1 y2 y3 x2 x3
  dsimp only at h4
  have hprod_range : ∀ a b c d e f : Fin n,
      chi a b c * chi d e f = 0 ∨ chi a b c * chi d e f = 1 ∨ chi a b c * chi d e f = -1 := by
    intro a b c d e f
    rcases alt_simple_range halt hsimp a b c with h | h | h <;>
      rcases alt_simple_range halt hsimp d e f with k | k | k <;> simp [h, k]
  have hr0 := hprod_range x1 x2 x3 y1 y2 y3
  have hr1 := hprod_range y1 x2 x3 x1 y2 y3
  have hr2 := hprod_range y2 x2 x3 y1 x1 y3
  have hr3 := hprod_range y3 x2 x3 y1 y2 x1
  have ht1 : chi y1 y2 y3 * chi x1 x2 x3 = chi x1 x2 x3 * chi y1 y2 y3 := mul_comm _ _
  have ht2 : -(chi x1 y2 y3 * chi y1 x2 x3) = -(chi y1 x2 x3 * chi x1 y2 y3) := by ring
  have ht3 : chi x1 y1 y3 * chi y2 x2 x3 = -(chi y2 x2 x3 * chi y1 x1 y3) := by
    rw [alt_swap12 halt y1 x1 y3]; ring
  have ht4 : -(chi x1 y1 y2 * chi y3 x2 x3) = -(chi y3 x2 x3 * chi y1 y2 x1) := by
    rw [alt_cycle1 halt x1 y1 y2]; ring
  rw [ht1, ht2, ht3, ht4] at h4
  rcases h4 with ⟨h0, _, _, _⟩ | ⟨hp, hn⟩
  · exact absurd h0 hne
  · rcases hr0 with h0 | h0 | h0
    · exact absurd h0 hne
    · -- target = +1, so some negated term is < 0, hence that term = +1
      rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2 <;>
        rcases hr3 with h3 | h3 | h3 <;> omega
    · -- target = -1, so some negated term is > 0, hence that term = -1
      rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2 <;>
        rcases hr3 with h3 | h3 | h3 <;> omega

/-! ### Extreme vs. interior equivalence machinery -/

/-- For any uniform alternating 3-term GP chirotope, hull-extremality precludes triangle interiority. -/
theorem hullExtreme_not_triangleInterior {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (hsimp : IsSimple chi) (hgp : SatisfiesThreeTermGP chi)
    {p : Fin n} (hext : IsHullExtreme chi p) : ¬ IsTriangleInterior chi p := by
  rintro ⟨a, b, c, hab, hbc, hac, hap, hbp, hcp, h1, h2, h3⟩
  rcases hext with ⟨q, hqp, hqall⟩
  have hs := hsimp a b c hab hbc hac
  by_cases hqa : q = a
  · rw [hqa] at hqall
    have hqb := hqall b hbp hab.symm
    have hqc := hqall c hcp hac.symm
    have habp : chi a b p = 1 := by rw [alt_cycle1 halt p a b, hqb]
    have hcap : chi c a p = -1 := by rw [alt_swap12 halt a c p, alt_swap23 halt a p c, alt_swap12 halt p a c, hqc, neg_neg]
    omega
  by_cases hqb : q = b
  · rw [hqb] at hqall
    have hqa' := hqall a hap hab
    have hqc := hqall c hcp hbc.symm
    have habp : chi a b p = -1 := by rw [alt_swap23 halt a p b, alt_swap12 halt p a b, alt_swap23 halt p b a, hqa', neg_neg]
    have hbcp : chi b c p = 1 := by rw [alt_cycle1 halt p b c, hqc]
    omega
  by_cases hqc : q = c
  · rw [hqc] at hqall
    have hqa' := hqall a hap hac
    have hqb' := hqall b hbp hbc
    have hbcp : chi b c p = -1 := by rw [alt_swap23 halt b p c, alt_swap12 halt p b c, alt_swap23 halt p c b, hqb', neg_neg]
    have hcap : chi c a p = 1 := by rw [alt_cycle1 halt p c a, hqa']
    omega
  -- q ∉ {a, b, c}: apply 3-term GP at pivot p on (q, a, b, c)
  have hpqa := hqall a hap (Ne.symm hqa)
  have hpqb := hqall b hbp (Ne.symm hqb)
  have hpqc := hqall c hcp (Ne.symm hqc)
  have hgp3 := hgp p q a b c hqp.symm hap.symm hbp.symm hcp.symm hqa hqb hqc hab hac hbc
  dsimp only at hgp3
  have hpbc : chi p b c = chi a b c := by rw [alt_cycle2 halt b c p, h2]
  have hpac : chi p a c = -chi a b c := by rw [alt_swap23 halt p c a, alt_cycle2 halt c a p, h3]
  have hpab : chi p a b = chi a b c := by rw [alt_cycle2 halt a b p, h1]
  rw [hpqa, hpqb, hpqc, hpbc, hpac, hpab] at hgp3
  rcases hs with h | h <;> rw [h] at hgp3
  · exact hgp3.1 ⟨by decide, by decide, by decide⟩
  · exact hgp3.2 ⟨by decide, by decide, by decide⟩

/-- Circuit–covector orthogonality: if `p` lies inside triangle `(a, b, c)`, then
    `isolatingVec p` cannot be a covector of `chi`. -/
theorem triangleInterior_not_covectorExtreme {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) (hsimp : IsSimple chi) (hgen : SatisfiesGeneralGP chi)
    {p : Fin n} (hint : IsTriangleInterior chi p) : ¬ IsCovectorExtreme chi p := by
  rcases hint with ⟨a, b, c, hab, hbc, hac, hap, hbp, hcp, h1, h2, h3⟩
  have hs := hsimp a b c hab hbc hac
  -- Invariant satisfied by every covector v: either v vanishes on {a,b,c,p},
  -- or one of (v a, v b, v c, -v p) equals -1.
  have hinv : ∀ v : Fin n → Int, IsCovector chi v →
      (v a = 0 ∧ v b = 0 ∧ v c = 0 ∧ v p = 0) ∨
      (v a = -1 ∨ v b = -1 ∨ v c = -1 ∨ v p = 1) := by
    intro v hv
    induction hv with
    | zero => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | cocircuit u w _ =>
      have h4 := hgen a b c p u w
      dsimp only at h4
      have hva := alt_simple_range halt hsimp u w a
      have hvb := alt_simple_range halt hsimp u w b
      have hvc := alt_simple_range halt hsimp u w c
      have hvp := alt_simple_range halt hsimp u w p
      have e1 : chi b c p * chi a u w = chi a b c * chi u w a := by
        rw [h2, alt_cycle2 halt u w a]
      have e2 : -(chi a c p * chi b u w) = chi a b c * chi u w b := by
        rw [alt_swap12 halt c a p, h3, alt_cycle2 halt u w b]; ring
      have e3 : chi a b p * chi c u w = chi a b c * chi u w c := by
        rw [h1, alt_cycle2 halt u w c]
      have e4 : -(chi a b c * chi p u w) = -(chi a b c * chi u w p) := by
        rw [alt_cycle2 halt u w p]
      rw [e1, e2, e3, e4] at h4
      rcases hs with h | h <;> rw [h] at h4
      · rcases h4 with ⟨z1, z2, z3, z4⟩ | ⟨_, hneg⟩
        · left; dsimp only; omega
        · right; dsimp only
          rcases hva with ha | ha | ha <;> rcases hvb with hb | hb | hb <;>
            rcases hvc with hc | hc | hc <;> rcases hvp with hp' | hp' | hp' <;>
            simp [ha, hb, hc, hp'] at hneg ⊢
      · rcases h4 with ⟨z1, z2, z3, z4⟩ | ⟨hpos, _⟩
        · left; dsimp only; omega
        · right; dsimp only
          rcases hva with ha | ha | ha <;> rcases hvb with hb | hb | hb <;>
            rcases hvc with hc | hc | hc <;> rcases hvp with hp' | hp' | hp' <;>
            simp [ha, hb, hc, hp'] at hpos ⊢
    | compose _ _ ihu ihv =>
      rcases ihu with ⟨za, zb, zc, zp⟩ | hhit
      · rcases ihv with ⟨va, vb, vc, vp⟩ | vhit
        · left; simp [za, zb, zc, zp, va, vb, vc, vp]
        · right; simp [za, zb, zc, zp]; exact vhit
      · right
        rcases hhit with ha | hb | hc | hp'
        · left; simp [ha]
        · right; left; simp [hb]
        · right; right; left; simp [hc]
        · right; right; right; simp [hp']
  intro hcov
  have h := hinv (isolatingVec p) hcov
  unfold isolatingVec at h
  simp [hap, hbp, hcp] at h

/-- If `p` has hull predecessor `q'` and hull successor `q`, then `isolatingVec p` is a covector. -/
theorem hull_covector_extreme {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) {q' p q : Fin n}
    (hq'p : q' ≠ p) (hpq : p ≠ q) (hq'q : q' ≠ q)
    (hnext : ∀ r : Fin n, r ≠ p → r ≠ q → chi p q r = 1)
    (hprev : ∀ r : Fin n, r ≠ q' → r ≠ p → chi q' p r = 1) :
    IsCovectorExtreme chi p := by
  have hc1 := IsCovector.cocircuit (chi := chi) p q hpq
  have hc2 := IsCovector.cocircuit (chi := chi) q' p hq'p
  have hc3 := IsCovector.cocircuit (chi := chi) q' q hq'q
  have hcomp := IsCovector.compose (IsCovector.compose hc1 hc2) hc3
  have heq : (fun r => if (if chi p q r ≠ 0 then chi p q r else chi q' p r) ≠ 0
      then (if chi p q r ≠ 0 then chi p q r else chi q' p r)
      else chi q' q r) = isolatingVec p := by
    funext r
    unfold isolatingVec
    by_cases hrp : r = p
    · rw [hrp]
      have h1 : chi p q p = 0 := alt_self_13 halt p q
      have h2 : chi q' p p = 0 := alt_self_23 halt q' p
      have h3 : chi q' q p = -1 := by
        rw [alt_swap23 halt q' p q, hprev q hq'q.symm hpq.symm]
      simp [h1, h2, h3]
    · simp only [hrp, ↓reduceIte]
      by_cases hrq : r = q
      · rw [hrq]
        have h1 : chi p q q = 0 := alt_self_23 halt p q
        have h2 : chi q' p q = 1 := hprev q hq'q.symm hpq.symm
        simp [h1, h2]
      · have h1 : chi p q r = 1 := hnext r hrp hrq
        simp [h1]
  unfold IsCovectorExtreme
  rw [← heq]
  exact hcomp

/-- If `p` has hull predecessor `q'` and hull successor `q`, then the all-plus vector is a covector. -/
theorem hull_all_plus_covector {n : ℕ} {chi : Fin n → Fin n → Fin n → Int}
    (halt : IsAlternating chi) {q' p q : Fin n}
    (hq'p : q' ≠ p) (hpq : p ≠ q) (hq'q : q' ≠ q)
    (hnext : ∀ r : Fin n, r ≠ p → r ≠ q → chi p q r = 1)
    (hprev : ∀ r : Fin n, r ≠ q' → r ≠ p → chi q' p r = 1) :
    IsCovector chi (fun _ => 1) := by
  have hc1 := IsCovector.cocircuit (chi := chi) p q hpq
  have hc2 := IsCovector.cocircuit (chi := chi) q' p hq'p
  have hc3 := IsCovector.cocircuit (chi := chi) q q' hq'q.symm
  have hcomp := IsCovector.compose (IsCovector.compose hc1 hc2) hc3
  have heq : (fun r => if (if chi p q r ≠ 0 then chi p q r else chi q' p r) ≠ 0
      then (if chi p q r ≠ 0 then chi p q r else chi q' p r)
      else chi q q' r) = (fun _ => 1) := by
    funext r
    by_cases hrp : r = p
    · rw [hrp]
      have h1 : chi p q p = 0 := alt_self_13 halt p q
      have h2 : chi q' p p = 0 := alt_self_23 halt q' p
      have h3 : chi q q' p = 1 := by
        rw [alt_cycle2 halt q' p q, hprev q hq'q.symm hpq.symm]
      simp [h1, h2, h3]
    · by_cases hrq : r = q
      · rw [hrq]
        have h1 : chi p q q = 0 := alt_self_23 halt p q
        have h2 : chi q' p q = 1 := hprev q hq'q.symm hpq.symm
        simp [h1, h2]
      · have h1 : chi p q r = 1 := hnext r hrp hrq
        simp [h1]
  rw [← heq]
  exact hcomp

/-! ### Realizability implies 3-term GP and circuit acyclicity -/

/-- Every simple realizable sign assignment satisfies 3-term Grassmann–Plücker. -/
theorem realizes_threeTermGP {n : ℕ} {P : Fin n → ℝ × ℝ} {chi : Fin n → Fin n → Fin n → Int}
    (hreal : Realizes P chi) (hsimp : IsSimple chi) : SatisfiesThreeTermGP chi := by
  intro x a b c d hxa hxb hxc hxd hab hac had hbc hbd hcd
  have hid := grassmann_plucker_det (P x) (P a) (P b) (P c) (P d)
  have sgn_mul : ∀ u v w p q r : Fin n, u ≠ v → v ≠ w → u ≠ w → p ≠ q → q ≠ r → p ≠ r →
      (0 < chi u v w * chi p q r → 0 < orientDet (P u) (P v) (P w) * orientDet (P p) (P q) (P r)) ∧
      (chi u v w * chi p q r < 0 → orientDet (P u) (P v) (P w) * orientDet (P p) (P q) (P r) < 0) := by
    intro u v w p q r huv hvw huw hpq hqr hpr
    rcases hsimp u v w huv hvw huw with h1 | h1 <;>
      rcases hsimp p q r hpq hqr hpr with h2 | h2
    · have d1 := (hreal u v w).1 h1; have d2 := (hreal p q r).1 h2
      exact ⟨fun _ => mul_pos d1 d2, fun h => by rw [h1, h2] at h; omega⟩
    · have d1 := (hreal u v w).1 h1; have d2 := (hreal p q r).2.1 h2
      exact ⟨fun h => by rw [h1, h2] at h; omega, fun _ => mul_neg_of_pos_of_neg d1 d2⟩
    · have d1 := (hreal u v w).2.1 h1; have d2 := (hreal p q r).1 h2
      exact ⟨fun h => by rw [h1, h2] at h; omega, fun _ => mul_neg_of_neg_of_pos d1 d2⟩
    · have d1 := (hreal u v w).2.1 h1; have d2 := (hreal p q r).2.1 h2
      exact ⟨fun _ => mul_pos_of_neg_of_neg d1 d2, fun h => by rw [h1, h2] at h; omega⟩
  have m0 := sgn_mul x a b x c d hxa hab hxb hxc hcd hxd
  have m1 := sgn_mul x a c x b d hxa hac hxc hxb hbd hxd
  have m2 := sgn_mul x a d x b c hxa had hxd hxb hbc hxc
  constructor
  · rintro ⟨h0, h1, h2⟩
    have d0 := m0.1 h0
    have d1 := m1.2 (by omega)
    have d2 := m2.1 h2
    linarith
  · rintro ⟨h0, h1, h2⟩
    have d0 := m0.2 h0
    have d1 := m1.1 (by omega)
    have d2 := m2.2 h2
    linarith

/-- Every simple realizable sign assignment is circuit-acyclic. -/
theorem realizes_acyclic {n : ℕ} {P : Fin n → ℝ × ℝ} {chi : Fin n → Fin n → Fin n → Int}
    (hreal : Realizes P chi) (hsimp : IsSimple chi) : IsAcyclicCircuits chi := by
  intro a b c d hab hac had hbc hbd hcd
  have hid := affine_circuit_det (P a) (P b) (P c) (P d)
  have h1 := hsimp b c d hbc hcd hbd
  have h2 := hsimp a c d hac hcd had
  have h3 := hsimp a b d hab hbd had
  have h4 := hsimp a b c hab hbc hac
  constructor
  · rintro ⟨s1, s2, s3, s4⟩
    have d1 : 0 < orientDet (P b) (P c) (P d) := (hreal b c d).1 (by omega)
    have d2 : orientDet (P a) (P c) (P d) < 0 := (hreal a c d).2.1 (by omega)
    have d3 : 0 < orientDet (P a) (P b) (P d) := (hreal a b d).1 (by omega)
    have d4 : orientDet (P a) (P b) (P c) < 0 := (hreal a b c).2.1 (by omega)
    linarith
  · rintro ⟨s1, s2, s3, s4⟩
    have d1 : orientDet (P b) (P c) (P d) < 0 := (hreal b c d).2.1 (by omega)
    have d2 : 0 < orientDet (P a) (P c) (P d) := (hreal a c d).1 (by omega)
    have d3 : orientDet (P a) (P b) (P d) < 0 := (hreal a b d).2.1 (by omega)
    have d4 : 0 < orientDet (P a) (P b) (P c) := (hreal a b c).1 (by omega)
    linarith

end DobbinsLeeOrderTypeThreeInterior
