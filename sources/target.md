# A simple abstract order type with exactly 3 interior points and no planar realization

This file states the mathematics that the package proves. The numbering is that of the companion
paper, *Dobbins-Lee Q4.5: 12-pt 3-interior non-realizable order type*. The proofs are written out
in `sources/statements.md`, Section 3.

## The question

M. G. Dobbins and S. Lee, *Inscribable order types*, `arXiv:2206.01253v2`, Section 4.3, p. 25
(journal edition: Discrete & Computational Geometry 72 (2024), 704–727,
DOI `10.1007/s00454-023-00591-0`), ask:

> **Question 4.5.** Are all simple abstract order types with exactly 3 interior points realizable?

The question number is that of the arXiv version. The answer is no.

## Definitions

Throughout, `n` is a natural number, the labels are the elements of `Fin n = {0, …, n-1}`, and a
sign function is a map `χ` from ordered triples of labels to the integers.

- **Orientation.** For `p, q, r ∈ ℝ²`,
  `[pqr] = (q₁ - p₁)(r₂ - p₂) - (q₂ - p₂)(r₁ - p₁)`.
- **Realization.** A map `P : Fin n → ℝ²` realizes `χ` if, for every ordered triple `(a, b, c)`,
  `χ(a,b,c) = 1` implies `[P_a P_b P_c] > 0`, `χ(a,b,c) = -1` implies `[P_a P_b P_c] < 0`, and
  `χ(a,b,c) = 0` implies `[P_a P_b P_c] = 0`. A sign function is realizable if some `P` realizes it.
- **Alternating.** `χ(a,b,c) = 0` whenever two of the arguments are equal, and
  `χ(b,a,c) = χ(a,c,b) = -χ(a,b,c)` for all `a, b, c`.
- **Simple.** `χ(a,b,c) ∈ {1, -1}` for all pairwise distinct `a, b, c`. An alternating and simple
  sign function therefore takes only the values `-1`, `0` and `1`.
- **Three-term Grassmann–Plücker condition.** For all pairwise distinct `x, a, b, c, d`, the numbers
  `χ(x,a,b)χ(x,c,d)`, `-χ(x,a,c)χ(x,b,d)` and `χ(x,a,d)χ(x,b,c)` are neither all positive nor all
  negative.
- **General four-term Grassmann–Plücker condition.** For all `x₁, x₂, x₃, x₄, y₁, y₂`, repetitions
  allowed, the numbers `χ(x₂,x₃,x₄)χ(x₁,y₁,y₂)`, `-χ(x₁,x₃,x₄)χ(x₂,y₁,y₂)`,
  `χ(x₁,x₂,x₄)χ(x₃,y₁,y₂)` and `-χ(x₁,x₂,x₃)χ(x₄,y₁,y₂)` are all zero, or at least one is positive
  and at least one is negative.
- **Exchange axiom (B2).** For all `x₁, x₂, x₃, y₁, y₂, y₃` with
  `χ(x₁,x₂,x₃)χ(y₁,y₂,y₃) ≠ 0`, at least one of `χ(y₁,x₂,x₃)χ(x₁,y₂,y₃)`,
  `χ(y₂,x₂,x₃)χ(y₁,x₁,y₃)` and `χ(y₃,x₂,x₃)χ(y₁,y₂,x₁)` equals `χ(x₁,x₂,x₃)χ(y₁,y₂,y₃)`.
- **Circuit acyclicity.** For all pairwise distinct `a, b, c, d`, the numbers `χ(b,c,d)`,
  `-χ(a,c,d)`, `χ(a,b,d)` and `-χ(a,b,c)` are neither all positive nor all negative.
- **Covectors.** The smallest set of functions from labels to integers that contains the zero
  function and every cocircuit `r ↦ χ(p,q,r)` with `p ≠ q`, and that is closed under the composition
  `(u ∘ v)(r) = u(r)` if `u(r) ≠ 0`, and `v(r)` otherwise.
- **Simple abstract order type.** A sign function that is alternating and simple, satisfies the
  three-term condition, the general four-term condition, (B2) and circuit acyclicity, and has the
  constant function `1` as a covector.
- **Hull-extreme.** `p` is hull-extreme if there is `q ≠ p` with `χ(p,q,r) = 1` for every `r`
  different from `p` and `q`.
- **Covector-extreme.** `p` is covector-extreme if the function with value `-1` at `p` and `1` at
  every other label is a covector.
- **Triangle-interior.** `p` is triangle-interior if there are pairwise distinct `a, b, c`, all
  different from `p`, with `χ(a,b,p) = χ(b,c,p) = χ(c,a,p) = χ(a,b,c)`.

## The example

`χ⋆` is the alternating sign function on the 12 labels `0, …, 11` that has the value `-1` on these
49 increasing triples and `1` on the other 171:

- `(0,3,9)`, `(0,4,9)`, `(0,5,9)`, `(0,5,10)`, `(0,6,9)`, `(0,6,10)`, `(0,7,9)`, `(0,7,10)`,
  `(0,7,11)`, `(0,8,9)`, `(0,8,10)`, `(0,8,11)`;
- `(1,5,9)`, `(1,5,10)`, `(1,6,9)`, `(1,6,10)`, `(1,7,9)`, `(1,7,10)`, `(1,7,11)`, `(1,8,9)`,
  `(1,8,10)`, `(1,8,11)`;
- `(2,6,9)`, `(2,6,10)`, `(2,7,9)`, `(2,7,10)`, `(2,7,11)`, `(2,8,9)`, `(2,8,10)`, `(2,8,11)`;
- `(3,7,10)`, `(3,7,11)`, `(3,8,10)`, `(3,8,11)`, `(3,9,10)`, `(3,9,11)`, `(3,10,11)`;
- `(4,8,10)`, `(4,8,11)`, `(4,9,10)`, `(4,9,11)`, `(4,10,11)`;
- `(5,9,10)`, `(5,9,11)`, `(5,10,11)`, `(6,9,10)`, `(6,9,11)`, `(6,10,11)`, `(9,10,11)`.

Its neighbour `χ'⋆` is obtained from `χ⋆` by changing the sign on `(9,10,11)` and its permutations
and nowhere else.

The points `Q_0, …, Q_11` are, in this order, `(4,0)`, `(7,0)`, `(10,1)`, `(11,6)`, `(11,10)`,
`(2,10)`, `(1,8)`, `(0,4)`, `(1,1)`, `(8,3)`, `(5,5)`, `(2,5)`.

## Main results

**Theorem 1.** `χ⋆` is a simple abstract order type on the labels `0, …, 11`.

**Theorem 2.** For every label `p` of `χ⋆`: `p` is hull-extreme if and only if `p < 9`, `p` is
covector-extreme if and only if `p < 9`, and `p` is triangle-interior if and only if `p ≥ 9`. Hence,
under each of the three definitions, exactly the 9 labels `0, …, 8` are extreme and exactly the 3
labels `9, 10, 11` are interior.

**Theorem 3.** No map from the 12 labels to `ℝ²` realizes `χ⋆`.

**Corollary 4.** No map from the 12 labels to `ℝ²` realizes `-χ⋆`.

**Theorem 5.** It is false that every simple abstract order type with exactly 3 interior points is
realizable in `ℝ²`, with "interior" taken as triangle-interior, as not hull-extreme or as not
covector-extreme. It stays false when all three counts are required to be 3 together.

## Supporting results

**Proposition 6.** The signs of `χ⋆` on the 220 triples `0 ≤ a < b < c < 12` in lexicographic order,
written as `+` and `-`, are the 220-character string printed in `sources/statements.md`, Section 1.

**Lemma 7.** For all `x, a, b, c, d ∈ ℝ²`, `[xab][xcd] - [xac][xbd] + [xad][xbc] = 0`.

**Lemma 8.** For every `n`, an alternating and simple sign function on `n` labels that satisfies the
three-term Grassmann–Plücker condition satisfies the general four-term condition.

**Lemma 9.** For every `n`, an alternating and simple sign function on `n` labels that satisfies the
three-term Grassmann–Plücker condition satisfies the exchange axiom (B2).

**Proposition 10.** The points `Q_0, …, Q_11` realize `χ'⋆`, and `χ'⋆` is a simple abstract order
type.

**Proposition 11.** On every ordered triple of labels that is not a permutation of `(9,10,11)`, the
points `Q_0, …, Q_11` have the orientation that `χ⋆` prescribes. On `(9,10,11)` their determinant is
`6`, while `χ⋆(9,10,11) = -1`.
