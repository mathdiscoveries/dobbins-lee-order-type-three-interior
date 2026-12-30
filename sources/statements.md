# A 12-Point Non-Realizable Simple Abstract Order Type with Exactly 3 Interior Points

**Slug:** `dobbins-lee-order-type-three-interior` (`DobbinsLeeOrderTypeThreeInterior`)
**Target Question:** M. G. Dobbins and S. Lee, *"Inscribable Order Types"*, *Discrete & Computational Geometry* 72 (2024) 704–727, DOI `10.1007/s00454-023-00591-0`, `arXiv:2206.01253v2` (27 Oct 2023), Section 4.3, p. 25:
> **Question 4.5.** Are all simple abstract order types with exactly 3 interior points realizable?

**Answer:** **No** (as printed in `arXiv:2206.01253v2`), witnessed by the explicit 12-point simple abstract order type `u0095_16551` and its 31-inequality biquadratic final polynomial certificate `data/certificate.bfp` in the companion paper (formerly `data/u0095_16551.bfp`).

---

## 1. Definitions and Data

Let $n \ge 3$ and let $E = \{0, 1, \dots, n-1\}$. For three points $p = (p_1, p_2)$, $q = (q_1, q_2)$, $r = (r_1, r_2) \in \mathbb{R}^2$, their **orientation determinant** is
$$[pqr] := (q_1 - p_1)(r_2 - p_2) - (q_2 - p_2)(r_1 - p_1) = \det \begin{pmatrix} p_1 & q_1 & r_1 \\ p_2 & q_2 & r_2 \\ 1 & 1 & 1 \end{pmatrix}.$$
A point configuration $P : E \to \mathbb{R}^2$ **realizes** a sign assignment $\chi : E^3 \to \{-1, 0, 1\}$ if for all $a, b, c \in E$:
- $\chi(a,b,c) = +1 \implies [P(a) P(b) P(c)] > 0$,
- $\chi(a,b,c) = -1 \implies [P(a) P(b) P(c)] < 0$, and
- $\chi(a,b,c) = 0 \implies [P(a) P(b) P(c)] = 0$.

A sign assignment $\chi : E^3 \to \{-1, 0, 1\}$ is a **simple abstract order type** (uniform rank-3 acyclic chirotope) if:
1. **(B1) Alternating:** $\chi(a,b,c) = 0$ whenever two arguments coincide, and $\chi(b,a,c) = \chi(a,c,b) = -\chi(a,b,c)$.
2. **Simple (uniform):** $\chi(a,b,c) \in \{+1, -1\}$ whenever $a, b, c$ are pairwise distinct.
3. **3-Term Grassmann–Plücker:** for any five pairwise distinct elements $x, a, b, c, d \in E$, the three products $\chi(x,a,b)\chi(x,c,d)$, $-\chi(x,a,c)\chi(x,b,d)$, and $\chi(x,a,d)\chi(x,b,c)$ are neither all strictly positive nor all strictly negative.
4. **(B2) Full Rank-3 Chirotope Exchange:** for all $x_1, x_2, x_3, y_1, y_2, y_3 \in E$ with $\chi(x_1,x_2,x_3)\chi(y_1,y_2,y_3) \ne 0$, at least one of $\chi(y_1,x_2,x_3)\chi(x_1,y_2,y_3)$, $\chi(y_2,x_2,x_3)\chi(y_1,x_1,y_3)$, or $\chi(y_3,x_2,x_3)\chi(y_1,y_2,x_1)$ equals $\chi(x_1,x_2,x_3)\chi(y_1,y_2,y_3)$.
5. **General 4-Term Grassmann–Plücker:** for all $x_1, x_2, x_3, x_4, y_1, y_2 \in E$, the four products $\chi(x_2,x_3,x_4)\chi(x_1,y_1,y_2)$, $-\chi(x_1,x_3,x_4)\chi(x_2,y_1,y_2)$, $\chi(x_1,x_2,x_4)\chi(x_3,y_1,y_2)$, and $-\chi(x_1,x_2,x_3)\chi(x_4,y_1,y_2)$ are either all zero or include both a strictly positive and a strictly negative value.
6. **Acyclic:** for all pairwise distinct $a, b, c, d \in E$, the four circuit signs $\chi(b,c,d)$, $-\chi(a,c,d)$, $\chi(a,b,d)$, $-\chi(a,b,c)$ are neither all strictly positive nor all strictly negative; equivalently, the all-plus sign vector $(+, \dots, +)$ belongs to the covector lattice generated from $\{0\}$ and the cocircuits $r \mapsto \chi(p,q,r)$ ($p \ne q$) under composition $(u \circ v)(r) = u(r)$ if $u(r) \ne 0$ else $v(r)$.

For a sign assignment $\chi$ on $E$, three standard combinatorial notions carry "extreme" and "interior" from point configurations to abstract order types:
- **Hull edge:** $p$ is *hull-extreme* if there exists $q \ne p$ such that $\chi(p,q,r) = +1$ for all $r \notin \{p, q\}$.
- **Triangle containment:** $p$ is *triangle-interior* if there exist pairwise distinct $a, b, c \in E \setminus \{p\}$ such that $\chi(a,b,p) = \chi(b,c,p) = \chi(c,a,p) = \chi(a,b,c)$.
- **Isolating covector:** $p$ is *covector-extreme* if the sign vector $v_p$ with $v_p(p) = -1$ and $v_p(r) = +1$ for all $r \ne p$ is a covector of $\chi$.

### The Sign Assignment `u0095_16551`

The 220-character sign string `u0095_16551` (file `data/signs.str` in the companion paper, formerly `data/u0095_16551.str`, SHA-256 `6e56b1b6d368d008baaf5b3d1de24e5ea617f1876fa1f2dd4dc97a70ee475480`) lists the signs of all $\binom{12}{3} = 220$ sorted triples $0 \le a < b < c \le 11$ in lexicographic order (171 `+` and 49 `-`):
```text
++++++++++++++++++++++++-++++++-+++++--+++--++------++++++++++++++++++++++++++++++--+++--++------++++++++++++++++++++++++++--++------+++++++++++++++++++++++--+-----++++++++++++++++-----++++++++++++---+++++++---+++++++++-
```
Equivalently, $\chi = \mathrm{u0095\_16551}$ is the unique alternating function on $\{0,\dots,11\}^3$ taking value $-1$ on the 49 sorted triples:
- $a = 0$: $(0,3,9)$, $(0,4,9)$, $(0,5,9)$, $(0,5,10)$, $(0,6,9)$, $(0,6,10)$, $(0,7,9)$, $(0,7,10)$, $(0,7,11)$, $(0,8,9)$, $(0,8,10)$, $(0,8,11)$
- $a = 1$: $(1,5,9)$, $(1,5,10)$, $(1,6,9)$, $(1,6,10)$, $(1,7,9)$, $(1,7,10)$, $(1,7,11)$, $(1,8,9)$, $(1,8,10)$, $(1,8,11)$
- $a = 2$: $(2,6,9)$, $(2,6,10)$, $(2,7,9)$, $(2,7,10)$, $(2,7,11)$, $(2,8,9)$, $(2,8,10)$, $(2,8,11)$
- $a = 3$: $(3,7,10)$, $(3,7,11)$, $(3,8,10)$, $(3,8,11)$, $(3,9,10)$, $(3,9,11)$, $(3,10,11)$
- $a = 4$: $(4,8,10)$, $(4,8,11)$, $(4,9,10)$, $(4,9,11)$, $(4,10,11)$
- $a = 5$: $(5,9,10)$, $(5,9,11)$, $(5,10,11)$
- $a = 6$: $(6,9,10)$, $(6,9,11)$, $(6,10,11)$
- $a = 9$: $(9,10,11)$

and value $+1$ on the remaining 171 sorted triples $a < b < c$.

---

## 2. Formal Statements of Main Results

The statements below correspond verbatim to the theorems formalized and verified in `DobbinsLeeOrderTypeThreeInterior`.

This file and the docstrings of the Lean proof files label the 11 results in their own way. `formalization.yaml`, `sources/target.md` and `sources/claims.md` use the companion paper's numbers:

| Label here | Companion paper | Lean theorem |
|---|---|---|
| Claim C0 | Proposition 6 | `u0095Chi_matches_str` |
| Lemma A | Lemma 7 | `grassmann_plucker_det` |
| Lemma B | Lemma 8 | `threeTermGP_implies_generalGP` |
| Lemma C | Lemma 9 | `threeTermGP_implies_exchangeB2` |
| Theorem 1 | Theorem 1 | `u0095_is_simple_abstract_order_type` |
| Theorem 2 | Theorem 2 | `u0095_extreme_and_interior` |
| Theorem 3 | Theorem 3 | `u0095_not_realizable` |
| Corollary 3a | Corollary 4 | `u0095_mirror_not_realizable` |
| Theorem 4 | Theorem 5 | `dobbins_lee_question_4_5_false` |
| Theorem 5 | Proposition 10 | `nearMiss_realizes_neighbour` |
| Theorem 6 | Proposition 11 | `nearMiss_agrees_except_9_10_11` |

### Claim C0 (Exact String Representation)
Restricting the alternating sign function u0095Chi to all 220 sorted triples 0 <= a < b < c < 12 in lexicographic order reproduces the exact 220-character sign string u0095_16551 character-for-character.

### Lemma A (Three-Term Grassmann–Plücker Determinant Identity)
For every five points x, a, b, c, d in R^2, the orientation determinants satisfy the exact algebraic identity orientDet x a b * orientDet x c d - orientDet x a c * orientDet x b d + orientDet x a d * orientDet x b c = 0.

### Lemma B (Three-Term GP Implies General Four-Term GP for Uniform Alternating Rank-3 Maps)
For every n and every alternating simple sign function chi on Fin n, if chi satisfies the three-term Grassmann-Plucker condition on all five-tuples of distinct elements, then chi satisfies the general four-term Grassmann-Plucker condition on all six-tuples in Fin n.

### Lemma C (Three-Term GP Implies Full Chirotope Exchange B2 for Uniform Alternating Rank-3 Maps)
For every n and every alternating simple sign function chi on Fin n, if chi satisfies the three-term Grassmann-Plucker condition on all five-tuples of distinct elements, then chi satisfies the full rank-3 chirotope exchange axiom B2 on all ordered pairs of triples in Fin n.

### Theorem 1 (S1a: Valid Simple Abstract Order Type)
The 12-point sign assignment u0095Chi is a simple abstract order type on Fin 12: it is alternating, nonzero on all triples of distinct elements, satisfies the three-term Grassmann-Plucker condition, the general four-term Grassmann-Plucker condition, the full rank-3 chirotope exchange axiom B2, and circuit acyclicity on all 4-subsets, and has the all-plus sign vector as a covector.

### Theorem 2 (S1b: Exact Classification of Extreme and Interior Points)
In u0095Chi, all three combinatorial definitions of extreme and interior points agree on every element p of Fin 12: p is hull-extreme if and only if p < 9, p is covector-extreme if and only if p < 9, and p is triangle-interior if and only if p >= 9; consequently u0095Chi has exactly 9 extreme points (0 through 8) and exactly 3 interior points (9, 10, and 11).

### Theorem 3 (S2: Non-Realizability of `u0095_16551` over $\mathbb{R}^2$)
The simple abstract order type u0095Chi is not realizable by any configuration of 12 points in R^2.

### Corollary 3a (S2-Mirror: Non-Realizability of the Mirror Image)
The negated mirror-image sign assignment negChi u0095Chi is also not realizable by any configuration of 12 points in R^2.

### Theorem 4 (S3: Negative Answer to Dobbins–Lee Question 4.5)
It is false that every simple abstract order type on Fin n with exactly 3 interior points (under each of the three equivalent definitions: triangle containment, absence of a hull edge, and absence of an isolating covector) is realizable in R^2.

### Theorem 5 (Control 1: Exact Integer Realization of the One-Sign-Flipped Neighbour)
The explicit 12 integer points (4,0), (7,0), (10,1), (11,6), (11,10), (2,10), (1,8), (0,4), (1,1), (8,3), (5,5), (2,5) realize the one-sign-flipped neighbour u0095NeighbourChi (obtained from u0095Chi by negating only the triple (9,10,11) and its permutations) exactly on all triples, and u0095NeighbourChi is itself a valid simple abstract order type.

### Theorem 6 (Control 2: 219-of-220 Near-Miss Agreement on `u0095_16551`)
The explicit 12 integer points nearMissPoints agree in orientation sign with u0095Chi on every triple other than permutations of (9,10,11), while on (9,10,11) the orientation determinant equals +6 whereas u0095Chi assigns -1.

---

## 3. Proofs

### 3.1 Proof of Lemmas B and C (3-Term GP $\implies$ General 4-Term GP $\implies$ Exchange B2)

Let $\chi : (\mathrm{Fin}\ n)^3 \to \{-1, 0, 1\}$ be alternating, simple, and satisfy 3-term GP.

**Step 1 (General 4-term GP).** Fix $x_1, x_2, x_3, x_4, y_1, y_2 \in \mathrm{Fin}\ n$. Set
$$T_1 = [x_2 x_3 x_4][x_1 y_1 y_2], \quad T_2 = -[x_1 x_3 x_4][x_2 y_1 y_2], \quad T_3 = [x_1 x_2 x_4][x_3 y_1 y_2], \quad T_4 = -[x_1 x_2 x_3][x_4 y_1 y_2].$$
- If $y_1 = y_2$, all four terms are $0$.
- If any two of $x_1, x_2, x_3, x_4$ coincide, say $x_1 = x_2$, then $T_3 = T_4 = 0$ while $T_2 = -T_1$, so either all terms are $0$ or $T_1$ and $T_2$ have opposite signs. (The same cancellation holds for every duplicate pair among $x_1,x_2,x_3,x_4$.)
- If $x_1, x_2, x_3, x_4$ are pairwise distinct and $y_1 \ne y_2$, consider whether $\{y_1, y_2\} \cap \{x_1, x_2, x_3, x_4\} \ne \emptyset$. If both $y_1, y_2 \in \{x_1,x_2,x_3,x_4\}$, two terms vanish and the remaining two have opposite signs? Wait: if $y_1 = x_1, y_2 = x_2$, then $T_1 = T_2 = 0$, $T_3 = [x_1 x_2 x_4][x_3 x_1 x_2] = [x_1 x_2 x_4][x_1 x_2 x_3]$ and $T_4 = -[x_1 x_2 x_3][x_4 x_1 x_2] = -[x_1 x_2 x_3][x_1 x_2 x_4] = -T_3$, exact cancellation! If exactly one of $y_1, y_2$ lies in $\{x_1,x_2,x_3,x_4\}$, say $y_1 = x_1$, then $T_1 = 0$ and the remaining three terms $T_2, T_3, T_4$ all share pivot $x_1$ and form a single 3-term Grassmann–Plücker instance on pivot $x_1$ and $\{y_2, x_2, x_3, x_4\}$, hence cannot all share a sign!
- Finally, if all six elements $x_1, x_2, x_3, x_4, y_1, y_2$ are pairwise distinct, suppose for contradiction that $T_1 = T_2 = T_3 = T_4 = s \in \{-1, +1\}$. Reorient the four elements $x_i$ by $\sigma(x_i) := \chi(x_i, y_1, y_2) \in \{-1, +1\}$ and set $\sigma(z) := 1$ for $z \notin \{x_1, x_2, x_3, x_4\}$; define $\chi'(u,v,w) := \sigma(u)\sigma(v)\sigma(w)\chi(u,v,w)$. Then $\chi'$ remains alternating, simple, and satisfies 3-term GP; moreover $\chi'(x_i, y_1, y_2) = +1$ for $i = 1,2,3,4$, while all four reoriented terms equal $s' := \sigma(x_1)\sigma(x_2)\sigma(x_3)\sigma(x_4) s \in \{-1,+1\}$, giving
$$\chi'(x_2,x_3,x_4) = s', \quad \chi'(x_1,x_3,x_4) = -s', \quad \chi'(x_1,x_2,x_4) = s', \quad \chi'(x_1,x_2,x_3) = -s'.$$
For any three distinct $u, v, w \in \{x_1,x_2,x_3,x_4\}$, the 3-term GP condition for $\chi'$ at pivot $y_1$ on $(y_2, u, v, w)$ uses $\chi'(y_1, y_2, u) = \chi'(u, y_1, y_2) = +1$, yielding the three signs $\chi'(y_1, v, w)$, $-\chi'(y_1, u, w) = \chi'(y_1, w, u)$, and $\chi'(y_1, u, v)$. Thus the tournament $u \prec v \iff \chi'(y_1, u, v) = +1$ on the 4-element set $\{x_1,x_2,x_3,x_4\}$ has no directed 3-cycle, and hence possesses a source element $p_0$ with $\chi'(y_1, p_0, p_k) = +1$ for the remaining three elements $p_1, p_2, p_3$. Permuting $(x_1,x_2,x_3,x_4)$ to $(p_0,p_1,p_2,p_3)$ multiplies all four circuit signs by the permutation sign $\tau \in \{-1,+1\}$, giving $\chi'(p_0, p_2, p_3) = -\tau s'$, $\chi'(p_0, p_1, p_3) = \tau s'$, $\chi'(p_0, p_1, p_2) = -\tau s'$. Applying 3-term GP for $\chi'$ at pivot $p_0$ to $(y_1, p_1, p_2, p_3)$ then produces three terms equal to $(-1)(-\tau s') = \tau s'$, $-(-1)(\tau s') = \tau s'$, and $+(-1)(-\tau s') = \tau s'$, all equal to $\tau s'$ — contradiction.

**Step 2 (Exchange B2).** Given $\chi(x_1,x_2,x_3)\chi(y_1,y_2,y_3) \ne 0$, apply general 4-term GP to $(x_1, y_1, y_2, y_3)$ and $(x_2, x_3)$. The first term is $T_1 = \chi(y_1,y_2,y_3)\chi(x_1,x_2,x_3) \ne 0$, while by alternation the remaining three terms are $T_2 = -\chi(y_1,x_2,x_3)\chi(x_1,y_2,y_3)$, $T_3 = -\chi(y_2,x_2,x_3)\chi(y_1,x_1,y_3)$, and $T_4 = -\chi(y_3,x_2,x_3)\chi(y_1,y_2,x_1)$. Since not all nonzero terms share the sign of $T_1$, at least one of $T_2, T_3, T_4$ has sign $-T_1$, so its negation equals $T_1$. $\blacksquare$

### 3.2 Proof of Theorems 1 and 2 (S1a and S1b)

1. By direct exhaustive verification over all $12 \times \binom{11}{4} = 3{,}960$ five-element instances and all $\binom{12}{4} = 495$ four-subsets, `u0095Chi` satisfies 3-term GP and circuit acyclicity. By Lemmas B and C, it automatically satisfies general 4-term GP (71,280 instances) and full chirotope exchange B2 (1,742,400 ordered basis pairs, as well as all $12^6 = 2{,}985{,}984$ tuples of Fukuda–Miyata–Moriyama axiom (c)).
2. For each $p \in \{0, \dots, 8\}$, let $q = (p+1) \bmod 9$ and $q' = (p+8) \bmod 9$. Direct check confirms $\chi(p, q, r) = +1$ for all $r \notin \{p, q\}$ and $\chi(q', p, r) = +1$ for all $r \notin \{q', p\}$, establishing that every $p \in \{0,\dots,8\}$ is hull-extreme with cyclic hull $0 \to 1 \to \dots \to 8 \to 0$.
3. Composing the cocircuits $u_1 = \chi(p,q,\cdot)$, $u_2 = \chi(q',p,\cdot)$, and $u_3 = \chi(q',q,\cdot)$ yields $v_p = (u_1 \circ u_2) \circ u_3$ with $v_p(p) = \chi(q',q,p) = -\chi(q',p,q) = -1$ and $v_p(r) = +1$ for all $r \ne p$; hence every $p \in \{0,\dots,8\}$ is covector-extreme. Similarly $(u_1 \circ u_2) \circ \chi(q, q', \cdot) = (+,\dots,+)$ proves the all-plus sign vector is a covector.
4. For every uniform 3-term GP chirotope, hull-extremality precludes triangle containment: if $\chi(p,q,r) = +1$ for all $r \notin \{p,q\}$ and $p$ lies inside triangle $(a,b,c)$ ($\chi(a,b,p)=\chi(b,c,p)=\chi(c,a,p)=\chi(a,b,c)=s$), then either $q \in \{a,b,c\}$ (immediate alternation contradiction) or $q \notin \{a,b,c\}$ (3-term GP at pivot $p$ on $(q,a,b,c)$ gives all three terms equal to $s$, contradiction). Thus none of $0, \dots, 8$ is triangle-interior.
5. Conversely, explicit witnesses show $9 \in \triangle(0,1,3)$, $10 \in \triangle(0,2,5)$, and $11 \in \triangle(0,4,7)$ are triangle-interior (with 33, 51, and 33 enclosing triangles respectively). By Step 4, none of $9, 10, 11$ is hull-extreme. Moreover, by circuit–covector orthogonality (proved by structural induction on covector composition using general 4-term GP), if $p$ lies in triangle $(a,b,c)$, every covector $v$ satisfies either $v(a)=v(b)=v(c)=v(p)=0$ or $v(a)=-1 \lor v(b)=-1 \lor v(c)=-1 \lor v(p)=+1$, which forbids $v_p$; hence none of $9, 10, 11$ is covector-extreme. $\blacksquare$

### 3.3 Proof of Theorem 3, Corollary 3a, and Theorem 4 (S2, S2-Mirror, S3)

Suppose $P : \mathrm{Fin}\ 12 \to \mathbb{R}^2$ realizes `u0095Chi`. For any five points $x, a, b, c, d \in \mathrm{Fin}\ 12$, Lemma A gives
$$T_0 + T_1 + T_2 = 0, \qquad T_0 = [xab][xcd], \quad T_1 = -[xac][xbd], \quad T_2 = [xad][xbc].$$
Whenever the three signs of $T_0, T_1, T_2$ (determined solely by `u0095Chi`) have a unique odd-signed term $T_{\mathrm{big}}$ and two opposite-signed terms $T_{\mathrm{small}}, T_{\mathrm{other}}$, all nonzero, it follows immediately that $|T_{\mathrm{big}}| = |T_{\mathrm{small}}| + |T_{\mathrm{other}}| > |T_{\mathrm{small}}| > 0$.

The 31-line biquadratic final polynomial certificate `data/certificate.bfp` in the companion paper (formerly `data/u0095_16551.bfp`, SHA-256 `b686f605f5766e59d617009ce0f915a1b92aaa4a323109835e150de49cd4d205`) specifies 31 quintuples $(x; a, b, c, d)$ with multiplicity $1$, each forcing a strict inequality $|T_{\mathrm{big}}| > |T_{\mathrm{small}}| > 0$:

| Line | $x$ | $(a,b,c,d)$ | Signs $(T_0, T_1, T_2)$ | `big` | `small` | Strict inequality |
|---:|---:|---|---|---:|---:|---|
| 1 | 7 | (0,1,3,5) | $+ - +$ | $T_1$ | $T_2$ | $\|[7,0,3][7,1,5]\| > \|[7,0,5][7,1,3]\|$ |
| 2 | 9 | (0,1,10,11) | $- - +$ | $T_2$ | $T_1$ | $\|[9,0,11][9,1,10]\| > \|[9,0,10][9,1,11]\|$ |
| 3 | 2 | (0,3,4,8) | $- + -$ | $T_1$ | $T_0$ | $\|[2,0,4][2,3,8]\| > \|[2,0,3][2,4,8]\|$ |
| 4 | 0 | (2,3,6,9) | $- + +$ | $T_0$ | $T_2$ | $\|[0,2,3][0,6,9]\| > \|[0,2,9][0,3,6]\|$ |
| 5 | 0 | (2,4,8,10) | $- - +$ | $T_2$ | $T_0$ | $\|[0,2,10][0,4,8]\| > \|[0,2,4][0,8,10]\|$ |
| 6 | 7 | (0,2,5,6) | $+ - +$ | $T_1$ | $T_2$ | $\|[7,0,5][7,2,6]\| > \|[7,0,6][7,2,5]\|$ |
| 7 | 2 | (0,5,9,11) | $- + -$ | $T_1$ | $T_0$ | $\|[2,0,9][2,5,11]\| > \|[2,0,5][2,9,11]\|$ |
| 8 | 5 | (0,2,9,11) | $- + +$ | $T_0$ | $T_1$ | $\|[5,0,2][5,9,11]\| > \|[5,0,9][5,2,11]\|$ |
| 9 | 10 | (0,2,6,9) | $- + -$ | $T_1$ | $T_0$ | $\|[10,0,6][10,2,9]\| > \|[10,0,2][10,6,9]\|$ |
| 10 | 0 | (3,5,6,9) | $- + -$ | $T_1$ | $T_0$ | $\|[0,3,6][0,5,9]\| > \|[0,3,5][0,6,9]\|$ |
| 11 | 3 | (0,5,7,9) | $- + +$ | $T_0$ | $T_1$ | $\|[3,0,5][3,7,9]\| > \|[3,0,7][3,5,9]\|$ |
| 12 | 6 | (0,4,7,11) | $+ - +$ | $T_1$ | $T_0$ | $\|[6,0,7][6,4,11]\| > \|[6,0,4][6,7,11]\|$ |
| 13 | 11 | (0,4,6,9) | $- + +$ | $T_0$ | $T_2$ | $\|[11,0,4][11,6,9]\| > \|[11,0,9][11,4,6]\|$ |
| 14 | 0 | (4,6,10,11) | $+ - -$ | $T_0$ | $T_2$ | $\|[0,4,6][0,10,11]\| > \|[0,4,11][0,6,10]\|$ |
| 15 | 8 | (0,4,10,11) | $+ - +$ | $T_1$ | $T_0$ | $\|[8,0,10][8,4,11]\| > \|[8,0,4][8,10,11]\|$ |
| 16 | 11 | (0,5,9,10) | $- + -$ | $T_1$ | $T_2$ | $\|[11,0,9][11,5,10]\| > \|[11,0,10][11,5,9]\|$ |
| 17 | 9 | (0,8,10,11) | $+ - +$ | $T_1$ | $T_2$ | $\|[9,0,10][9,8,11]\| > \|[9,0,11][9,8,10]\|$ |
| 18 | 1 | (3,5,7,10) | $- + +$ | $T_0$ | $T_2$ | $\|[1,3,5][1,7,10]\| > \|[1,3,10][1,5,7]\|$ |
| 19 | 1 | (3,5,9,10) | $+ + -$ | $T_2$ | $T_0$ | $\|[1,3,10][1,5,9]\| > \|[1,3,5][1,9,10]\|$ |
| 20 | 7 | (1,3,9,10) | $+ - -$ | $T_0$ | $T_2$ | $\|[7,1,3][7,9,10]\| > \|[7,1,10][7,3,9]\|$ |
| 21 | 9 | (1,4,5,11) | $+ + -$ | $T_2$ | $T_1$ | $\|[9,1,11][9,4,5]\| > \|[9,1,5][9,4,11]\|$ |
| 22 | 9 | (2,3,4,5) | $+ - +$ | $T_1$ | $T_0$ | $\|[9,2,4][9,3,5]\| > \|[9,2,3][9,4,5]\|$ |
| 23 | 2 | (3,4,7,8) | $+ - +$ | $T_1$ | $T_2$ | $\|[2,3,7][2,4,8]\| > \|[2,3,8][2,4,7]\|$ |
| 24 | 2 | (3,4,7,9) | $- - +$ | $T_2$ | $T_1$ | $\|[2,3,9][2,4,7]\| > \|[2,3,7][2,4,9]\|$ |
| 25 | 7 | (2,3,5,6) | $+ - +$ | $T_1$ | $T_2$ | $\|[7,2,5][7,3,6]\| > \|[7,2,6][7,3,5]\|$ |
| 26 | 9 | (2,6,10,11) | $+ + -$ | $T_2$ | $T_1$ | $\|[9,2,11][9,6,10]\| > \|[9,2,10][9,6,11]\|$ |
| 27 | 7 | (3,4,5,6) | $+ - +$ | $T_1$ | $T_2$ | $\|[7,3,5][7,4,6]\| > \|[7,3,6][7,4,5]\|$ |
| 28 | 4 | (5,6,7,11) | $+ - +$ | $T_1$ | $T_2$ | $\|[4,5,7][4,6,11]\| > \|[4,5,11][4,6,7]\|$ |
| 29 | 11 | (4,5,8,10) | $+ - -$ | $T_0$ | $T_1$ | $\|[11,4,5][11,8,10]\| > \|[11,4,8][11,5,10]\|$ |
| 30 | 11 | (4,6,7,9) | $+ + -$ | $T_2$ | $T_0$ | $\|[11,4,9][11,6,7]\| > \|[11,4,6][11,7,9]\|$ |
| 31 | 9 | (7,8,10,11) | $- - +$ | $T_2$ | $T_1$ | $\|[9,7,11][9,8,10]\| > \|[9,7,10][9,8,11]\|$ |

Since $|[pqr]|$ is invariant under permutation of $(p,q,r)$, multiplying all 31 strict inequalities yields a strict inequality between two products of 62 positive absolute determinants. Tallying sorted triples shows that exactly 60 distinct triples occur: 58 with exponent $1$ on both sides, and two — $(0,9,11)$ and $(4,6,11)$ — with exponent $2$ on both sides (total degree 62 per side). Thus the two products are equal to the same positive real number $M$, yielding $M > M$, a contradiction.

For Corollary 3a (mirror image), reflecting a realization $P$ across the horizontal axis $(x, y) \mapsto (x, -y)$ negates every orientation determinant, turning a realization of $-\chi$ into a realization of $\chi$, contradiction. Theorem 4 follows immediately by instantiating the universal quantifier with $n = 12$ and $\chi = \mathrm{u0095Chi}$ using Theorems 1, 2, and 3. $\blacksquare$

### 3.4 Proof of Theorems 5 and 6 (Near-Miss Integer Control)

Evaluating the 220 exact integer determinants of the 12 points
$$0:(4,0),\ 1:(7,0),\ 2:(10,1),\ 3:(11,6),\ 4:(11,10),\ 5:(2,10),\ 6:(1,8),\ 7:(0,4),\ 8:(1,1),\ 9:(8,3),\ 10:(5,5),\ 11:(2,5)$$
matches `u0095Chi` on 219 of 220 sorted triples, failing exclusively at $(9,10,11)$ where $[(8,3),(5,5),(2,5)] = (-3)(2) - (2)(-6) = +6 > 0$ while `u0095Chi(9,10,11) = -1`. Consequently, these 12 points realize the one-sign-flipped neighbour `u0095NeighbourChi` exactly on all triples, proving that `u0095_16551` lies at Hamming distance $1$ from a realizable simple abstract order type. On these coordinates, both sides of the 31-line product equal the exact 91-digit integer $1228155318041922372363075243473276492021766295357545555264968683774436966400000000000000000$, and exactly the 5 lines involving the triple $(9,10,11)$ (lines 2, 16, 17, 26, and 31) fail. $\blacksquare$

