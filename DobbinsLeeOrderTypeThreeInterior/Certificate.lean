/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DobbinsLeeOrderTypeThreeInterior.U0095Axioms

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Biquadratic Final Polynomial Certificate and Non-Realizability (S2, S2-Mirror, S3)

Pure-kernel verification of the 31-inequality biquadratic final polynomial
`data/certificate.bfp` in the companion paper (formerly `data/u0095_16551.bfp`, SHA-256
`b686f605f5766e59d617009ce0f915a1b92aaa4a323109835e150de49cd4d205`)
proving:
* `u0095_not_realizable` (S2): `¬ IsRealizable u0095Chi`
* `u0095_mirror_not_realizable` (S2-Mirror): `¬ IsRealizable (negChi u0095Chi)`
* `dobbins_lee_question_4_5_false` (S3): negative answer to Dobbins & Lee Question 4.5.
-/

@[expose] public section

namespace DobbinsLeeOrderTypeThreeInterior

/-! ### Odd-sign strict dominance over `ℝ` -/

private lemma odd_sign_gt_of_sum_zero {t0 t1 t2 : ℝ} {s0 s1 s2 : Int}
    (hsum : t0 + t1 + t2 = 0)
    (h0 : (s0 = 1 → 0 < t0) ∧ (s0 = -1 → t0 < 0))
    (h1 : (s1 = 1 → 0 < t1) ∧ (s1 = -1 → t1 < 0))
    (h2 : (s2 = 1 → 0 < t2) ∧ (s2 = -1 → t2 < 0))
    (hodd : (s0 = 1 ∧ s1 = -1 ∧ s2 = -1) ∨ (s0 = -1 ∧ s1 = 1 ∧ s2 = 1)) :
    (0 < |t1| ∧ |t1| < |t0|) ∧ (0 < |t2| ∧ |t2| < |t0|) := by
  rcases hodd with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩
  · have p0 := h0.1 r0; have n1 := h1.2 r1; have n2 := h2.2 r2
    rw [abs_of_pos p0, abs_of_neg n1, abs_of_neg n2]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have n0 := h0.2 r0; have p1 := h1.1 r1; have p2 := h2.1 r2
    rw [abs_of_neg n0, abs_of_pos p1, abs_of_pos p2]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Canonical sorted triples and absolute determinant invariance -/

/-- Sort three indices in `Fin 12` into nondecreasing order. -/
def sort3 (a b c : Fin 12) : Fin 12 × Fin 12 × Fin 12 :=
  if a.val ≤ b.val then
    if b.val ≤ c.val then (a, b, c)
    else if a.val ≤ c.val then (a, c, b)
    else (c, a, b)
  else
    if a.val ≤ c.val then (b, a, c)
    else if b.val ≤ c.val then (b, c, a)
    else (c, b, a)

/-- Lexicographic comparison on `Fin 12 × Fin 12 × Fin 12` for `insertSorted` /
    `sortTriples`. -/
def tripleLe (u v : Fin 12 × Fin 12 × Fin 12) : Bool :=
  if u.1.val ≠ v.1.val then decide (u.1.val ≤ v.1.val)
  else if u.2.1.val ≠ v.2.1.val then decide (u.2.1.val ≤ v.2.1.val)
  else decide (u.2.2.val ≤ v.2.2.val)

/-- Absolute orientation determinant indexed by a triple in `Fin 12`. -/
def absDetTriple (P : Fin 12 → ℝ × ℝ) (t : Fin 12 × Fin 12 × Fin 12) : ℝ :=
  |orientDet (P t.1) (P t.2.1) (P t.2.2)|

theorem absDetTriple_sort3 (P : Fin 12 → ℝ × ℝ) (a b c : Fin 12) :
    |orientDet (P a) (P b) (P c)| = absDetTriple P (sort3 a b c) := by
  unfold absDetTriple sort3
  split_ifs
  · rfl
  · rw [orientDet_swap23, abs_neg]
  · rw [orientDet_swap23, orientDet_swap12, neg_neg]
  · rw [orientDet_swap12, abs_neg]
  · rw [orientDet_swap12, orientDet_swap23, neg_neg]
  · rw [orientDet_swap12, orientDet_swap23, orientDet_swap12, neg_neg, abs_neg]

/-! ### Certificate representation and the 31 lines of `certificate.bfp` -/

/-- One line `1 x a b c d big small` of a biquadratic final polynomial certificate. -/
structure CertLine where
  x : Fin 12
  a : Fin 12
  b : Fin 12
  c : Fin 12
  d : Fin 12
  big : Fin 3
  small : Fin 3

/-- The two sorted brackets corresponding to term `k ∈ {0, 1, 2}` of a certificate line. -/
def lineTermPair (L : CertLine) (k : Fin 3) :
    (Fin 12 × Fin 12 × Fin 12) × (Fin 12 × Fin 12 × Fin 12) :=
  match k.val with
  | 0 => (sort3 L.x L.a L.b, sort3 L.x L.c L.d)
  | 1 => (sort3 L.x L.a L.c, sort3 L.x L.b L.d)
  | _ => (sort3 L.x L.a L.d, sort3 L.x L.b L.c)

/-- Check that `L.big` is the unique odd-signed term among `(T0, T1, T2)` under `chi`
    and `L.small ≠ L.big`. -/
def certLineOk (chi : Fin 12 → Fin 12 → Fin 12 → Int) (L : CertLine) : Bool :=
  let s0 := chi L.x L.a L.b * chi L.x L.c L.d
  let s1 := -(chi L.x L.a L.c * chi L.x L.b L.d)
  let s2 := chi L.x L.a L.d * chi L.x L.b L.c
  let oddOk :=
    match L.big.val with
    | 0 => (s0 == 1 && s1 == -1 && s2 == -1) || (s0 == -1 && s1 == 1 && s2 == 1)
    | 1 => (s1 == 1 && s0 == -1 && s2 == -1) || (s1 == -1 && s0 == 1 && s2 == 1)
    | _ => (s2 == 1 && s0 == -1 && s1 == -1) || (s2 == -1 && s0 == 1 && s1 == 1)
  (L.big != L.small) && oddOk

/-- The exact 31-line biquadratic final polynomial `data/certificate.bfp` in the companion paper
    (formerly `data/u0095_16551.bfp`). -/
def u0095Cert : List CertLine :=
  [ ⟨7, 0, 1, 3, 5, 1, 2⟩,
    ⟨9, 0, 1, 10, 11, 2, 1⟩,
    ⟨2, 0, 3, 4, 8, 1, 0⟩,
    ⟨0, 2, 3, 6, 9, 0, 2⟩,
    ⟨0, 2, 4, 8, 10, 2, 0⟩,
    ⟨7, 0, 2, 5, 6, 1, 2⟩,
    ⟨2, 0, 5, 9, 11, 1, 0⟩,
    ⟨5, 0, 2, 9, 11, 0, 1⟩,
    ⟨10, 0, 2, 6, 9, 1, 0⟩,
    ⟨0, 3, 5, 6, 9, 1, 0⟩,
    ⟨3, 0, 5, 7, 9, 0, 1⟩,
    ⟨6, 0, 4, 7, 11, 1, 0⟩,
    ⟨11, 0, 4, 6, 9, 0, 2⟩,
    ⟨0, 4, 6, 10, 11, 0, 2⟩,
    ⟨8, 0, 4, 10, 11, 1, 0⟩,
    ⟨11, 0, 5, 9, 10, 1, 2⟩,
    ⟨9, 0, 8, 10, 11, 1, 2⟩,
    ⟨1, 3, 5, 7, 10, 0, 2⟩,
    ⟨1, 3, 5, 9, 10, 2, 0⟩,
    ⟨7, 1, 3, 9, 10, 0, 2⟩,
    ⟨9, 1, 4, 5, 11, 2, 1⟩,
    ⟨9, 2, 3, 4, 5, 1, 0⟩,
    ⟨2, 3, 4, 7, 8, 1, 2⟩,
    ⟨2, 3, 4, 7, 9, 2, 1⟩,
    ⟨7, 2, 3, 5, 6, 1, 2⟩,
    ⟨9, 2, 6, 10, 11, 2, 1⟩,
    ⟨7, 3, 4, 5, 6, 1, 2⟩,
    ⟨4, 5, 6, 7, 11, 1, 2⟩,
    ⟨11, 4, 5, 8, 10, 0, 1⟩,
    ⟨11, 4, 6, 7, 9, 2, 0⟩,
    ⟨9, 7, 8, 10, 11, 2, 1⟩ ]

/-- The two sorted triples on the `big` side of each line of `cert`, in one flat list
    (62 entries for the 31 lines of `u0095Cert`). -/
def bigTriples (cert : List CertLine) : List (Fin 12 × Fin 12 × Fin 12) :=
  cert.flatMap fun L =>
    let p := lineTermPair L L.big
    [p.1, p.2]

/-- The two sorted triples on the `small` side of each line of `cert`, in one flat list
    (62 entries for the 31 lines of `u0095Cert`). -/
def smallTriples (cert : List CertLine) : List (Fin 12 × Fin 12 × Fin 12) :=
  cert.flatMap fun L =>
    let p := lineTermPair L L.small
    [p.1, p.2]

/-! ### Soundness of one certificate line and product cancellation -/

private lemma real_term_sign {P : Fin 12 → ℝ × ℝ} {chi : Fin 12 → Fin 12 → Fin 12 → Int}
    (hreal : Realizes P chi) (u1 u2 u3 v1 v2 v3 : Fin 12) :
    (chi u1 u2 u3 * chi v1 v2 v3 = 1 →
      0 < orientDet (P u1) (P u2) (P u3) * orientDet (P v1) (P v2) (P v3)) ∧
    (chi u1 u2 u3 * chi v1 v2 v3 = -1 →
      orientDet (P u1) (P u2) (P u3) * orientDet (P v1) (P v2) (P v3) < 0) := by
  have h1 := hreal u1 u2 u3
  have h2 := hreal v1 v2 v3
  constructor
  · intro h
    have hcases : (chi u1 u2 u3 = 1 ∧ chi v1 v2 v3 = 1) ∨ (chi u1 u2 u3 = -1 ∧ chi v1 v2 v3 = -1) := by
      have ha : chi u1 u2 u3 ∣ 1 := ⟨chi v1 v2 v3, h.symm⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ha) with ha1 | ham1
      · left; exact ⟨ha1, by rw [ha1, one_mul] at h; exact h⟩
      · right; exact ⟨ham1, by rw [ham1] at h; omega⟩
    rcases hcases with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · exact mul_pos (h1.1 a1) (h2.1 b1)
    · exact mul_pos_of_neg_of_neg (h1.2.1 a1) (h2.2.1 b1)
  · intro h
    have hcases : (chi u1 u2 u3 = 1 ∧ chi v1 v2 v3 = -1) ∨ (chi u1 u2 u3 = -1 ∧ chi v1 v2 v3 = 1) := by
      have ha : chi u1 u2 u3 ∣ 1 := ⟨-chi v1 v2 v3, by linarith⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ha) with ha1 | ham1
      · left; exact ⟨ha1, by rw [ha1, one_mul] at h; exact h⟩
      · right; exact ⟨ham1, by rw [ham1] at h; omega⟩
    rcases hcases with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · exact mul_neg_of_pos_of_neg (h1.1 a1) (h2.2.1 b1)
    · exact mul_neg_of_neg_of_pos (h1.2.1 a1) (h2.1 b1)

private lemma certLine_ineq {P : Fin 12 → ℝ × ℝ} {chi : Fin 12 → Fin 12 → Fin 12 → Int}
    (hreal : Realizes P chi) (L : CertLine) (hok : certLineOk chi L = true) :
    let bp := lineTermPair L L.big
    let sp := lineTermPair L L.small
    0 < absDetTriple P sp.1 * absDetTriple P sp.2 ∧
    absDetTriple P sp.1 * absDetTriple P sp.2 < absDetTriple P bp.1 * absDetTriple P bp.2 := by
  let t0 : ℝ := orientDet (P L.x) (P L.a) (P L.b) * orientDet (P L.x) (P L.c) (P L.d)
  let t1 : ℝ := -(orientDet (P L.x) (P L.a) (P L.c) * orientDet (P L.x) (P L.b) (P L.d))
  let t2 : ℝ := orientDet (P L.x) (P L.a) (P L.d) * orientDet (P L.x) (P L.b) (P L.c)
  have hsum : t0 + t1 + t2 = 0 := by
    have hg := grassmann_plucker_det (P L.x) (P L.a) (P L.b) (P L.c) (P L.d)
    dsimp only [t0, t1, t2]; linarith
  have h0 := real_term_sign hreal L.x L.a L.b L.x L.c L.d
  have h1_raw := real_term_sign hreal L.x L.a L.c L.x L.b L.d
  have h1 : (-(chi L.x L.a L.c * chi L.x L.b L.d) = 1 → 0 < t1) ∧
            (-(chi L.x L.a L.c * chi L.x L.b L.d) = -1 → t1 < 0) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h1_raw.2 (by omega); dsimp only [t1]; linarith
    · have := h1_raw.1 (by omega); dsimp only [t1]; linarith
  have h2 := real_term_sign hreal L.x L.a L.d L.x L.b L.c
  have habs0 : |t0| = absDetTriple P (sort3 L.x L.a L.b) * absDetTriple P (sort3 L.x L.c L.d) := by
    dsimp only [t0]; rw [abs_mul, absDetTriple_sort3, absDetTriple_sort3]
  have habs1 : |t1| = absDetTriple P (sort3 L.x L.a L.c) * absDetTriple P (sort3 L.x L.b L.d) := by
    dsimp only [t1]; rw [abs_neg, abs_mul, absDetTriple_sort3, absDetTriple_sort3]
  have habs2 : |t2| = absDetTriple P (sort3 L.x L.a L.d) * absDetTriple P (sort3 L.x L.b L.c) := by
    dsimp only [t2]; rw [abs_mul, absDetTriple_sort3, absDetTriple_sort3]
  unfold certLineOk at hok
  simp only [Bool.and_eq_true, bne_iff_ne] at hok
  rcases hok with ⟨hne, hodd⟩
  rcases L with ⟨x, a, b, c, d, big, small⟩
  fin_cases big <;> fin_cases small
  · exact absurd rfl hne
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hodd
    have hd := odd_sign_gt_of_sum_zero hsum h0 h1 h2 hodd
    simpa [lineTermPair, ← habs0, ← habs1] using hd.1
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hodd
    have hd := odd_sign_gt_of_sum_zero hsum h0 h1 h2 hodd
    simpa [lineTermPair, ← habs0, ← habs2] using hd.2
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hodd
    have hsum' : t1 + t0 + t2 = 0 := by linarith
    have hd := odd_sign_gt_of_sum_zero hsum' h1 h0 h2 hodd
    simpa [lineTermPair, ← habs1, ← habs0] using hd.1
  · exact absurd rfl hne
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hodd
    have hsum' : t1 + t0 + t2 = 0 := by linarith
    have hd := odd_sign_gt_of_sum_zero hsum' h1 h0 h2 hodd
    simpa [lineTermPair, ← habs1, ← habs2] using hd.2
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hodd
    have hsum' : t2 + t0 + t1 = 0 := by linarith
    have hd := odd_sign_gt_of_sum_zero hsum' h2 h0 h1 hodd
    simpa [lineTermPair, ← habs2, ← habs0] using hd.1
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hodd
    have hsum' : t2 + t0 + t1 = 0 := by linarith
    have hd := odd_sign_gt_of_sum_zero hsum' h2 h0 h1 hodd
    simpa [lineTermPair, ← habs2, ← habs1] using hd.2
  · exact absurd rfl hne

private lemma cert_prod_lt {P : Fin 12 → ℝ × ℝ} {chi : Fin 12 → Fin 12 → Fin 12 → Int}
    (hreal : Realizes P chi) :
    ∀ cert : List CertLine, cert ≠ [] → cert.all (certLineOk chi) = true →
      0 < ((smallTriples cert).map (absDetTriple P)).prod ∧
      ((smallTriples cert).map (absDetTriple P)).prod <
      ((bigTriples cert).map (absDetTriple P)).prod
  | [], hne, _ => absurd rfl hne
  | [L], _, hall => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hall
    have hL := certLine_ineq hreal L hall
    simpa [smallTriples, bigTriples] using hL
  | L :: L' :: rest, _, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hL := certLine_ineq hreal L hall.1
    have ih := cert_prod_lt hreal (L' :: rest) (List.cons_ne_nil _ _)
      (by simp only [List.all_cons, Bool.and_eq_true]; exact hall.2)
    have hs : ((smallTriples (L :: L' :: rest)).map (absDetTriple P)).prod =
        (absDetTriple P (lineTermPair L L.small).1 * absDetTriple P (lineTermPair L L.small).2) *
        ((smallTriples (L' :: rest)).map (absDetTriple P)).prod := by
      simp [smallTriples, mul_assoc]
    have hb : ((bigTriples (L :: L' :: rest)).map (absDetTriple P)).prod =
        (absDetTriple P (lineTermPair L L.big).1 * absDetTriple P (lineTermPair L L.big).2) *
        ((bigTriples (L' :: rest)).map (absDetTriple P)).prod := by
      simp [bigTriples, mul_assoc]
    rw [hs, hb]
    exact ⟨mul_pos hL.1 ih.1, mul_lt_mul'' hL.2 ih.2 (le_of_lt hL.1) (le_of_lt ih.1)⟩

private def insertSorted (x : Fin 12 × Fin 12 × Fin 12) :
    List (Fin 12 × Fin 12 × Fin 12) → List (Fin 12 × Fin 12 × Fin 12)
  | [] => [x]
  | y :: ys => if tripleLe x y then x :: y :: ys else y :: insertSorted x ys

private def sortTriples : List (Fin 12 × Fin 12 × Fin 12) → List (Fin 12 × Fin 12 × Fin 12)
  | [] => []
  | x :: xs => insertSorted x (sortTriples xs)

private lemma insertSorted_perm (x : Fin 12 × Fin 12 × Fin 12) :
    ∀ l, List.Perm (insertSorted x l) (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertSorted
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (insertSorted_perm x ys)).trans (List.Perm.swap x y ys)

private lemma sortTriples_perm : ∀ l, List.Perm (sortTriples l) l
  | [] => List.Perm.refl _
  | x :: xs => (insertSorted_perm x (sortTriples xs)).trans (List.Perm.cons x (sortTriples_perm xs))

private lemma u0095Cert_all_ok : u0095Cert.all (certLineOk u0095Chi) = true := by decide

private lemma u0095Cert_balanced :
    sortTriples (smallTriples u0095Cert) = sortTriples (bigTriples u0095Cert) := by
  decide +kernel

/-- Theorem 3 (S2): `u0095_16551` is not realizable by any 12 points in `ℝ²`. -/
theorem u0095_not_realizable : ¬ IsRealizable u0095Chi := by
  rintro ⟨P, hreal⟩
  have hlt := (cert_prod_lt hreal u0095Cert (by decide) u0095Cert_all_ok).2
  have hperm : List.Perm (smallTriples u0095Cert) (bigTriples u0095Cert) :=
    (sortTriples_perm (smallTriples u0095Cert)).symm.trans
      (u0095Cert_balanced ▸ sortTriples_perm (bigTriples u0095Cert))
  have heq : ((smallTriples u0095Cert).map (absDetTriple P)).prod =
      ((bigTriples u0095Cert).map (absDetTriple P)).prod :=
    (hperm.map (absDetTriple P)).prod_eq
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- Corollary 3a (S2-Mirror): the mirror image `-u0095_16551` is also not realizable in `ℝ²`. -/
theorem u0095_mirror_not_realizable : ¬ IsRealizable (negChi u0095Chi) := by
  rintro ⟨P, hreal⟩
  apply u0095_not_realizable
  refine ⟨fun i => ((P i).1, -(P i).2), fun a b c => ?_⟩
  have h := hreal a b c
  unfold negChi at h
  rw [orientDet_reflect]
  refine ⟨fun h1 => ?_, fun hm1 => ?_, fun h0 => ?_⟩
  · have := h.2.1 (by omega); linarith
  · have := h.1 (by omega); linarith
  · have := h.2.2 (by omega); linarith

/-- Theorem 4 (S3): negative answer to Dobbins & Lee Question 4.5 (`arXiv:2206.01253v2`). -/
theorem dobbins_lee_question_4_5_false :
    ¬ (∀ (n : ℕ) (chi : Fin n → Fin n → Fin n → Int),
        IsSimpleAbstractOrderType chi →
        HasExactlyThree (IsTriangleInterior chi) →
        HasExactlyThree (fun p => ¬ IsHullExtreme chi p) →
        HasExactlyThree (fun p => ¬ IsCovectorExtreme chi p) →
        IsRealizable chi) := by
  intro hall
  have h1 := u0095_is_simple_abstract_order_type
  have h2 := u0095_extreme_and_interior
  exact u0095_not_realizable (hall 12 u0095Chi h1 h2.2.1 h2.2.2.1 h2.2.2.2)

end DobbinsLeeOrderTypeThreeInterior
