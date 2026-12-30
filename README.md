# Dobbins-Lee Q4.5: 12-pt 3-interior non-realizable order type

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/dobbins-lee-order-type-three-interior
- **Repository:** https://github.com/mathdiscoveries/dobbins-lee-order-type-three-interior
- **License:** Apache-2.0
- **Lean coverage:** Main results: 5 of 5 in Lean (100%); abstract claims: 6 of 6 in Lean (100%); 11 compared theorems in `Challenge.lean` / `Solution.lean` (`Challenge.lean` holds 11 intentional Palomar Comparator specification `sorry` placeholders, while `Solution.lean` re-exports `DobbinsLeeOrderTypeThreeInterior` directly; `48` explicitly listed public theorems and lemmas are verified locally in `DobbinsLeeOrderTypeThreeInterior/Verify.lean`, while public definitions and structures are not queried by `#print axioms`; `Solution.lean` and the audited library contain `zero sorry`, `zero native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only).

## Summary

This package formalizes the explicit 12-point simple abstract order type `u0095_16551` on `Fin 12` and proves:

1. `u0095_16551` is a valid simple abstract order type (alternating, simple, 3-term and general 4-term Grassmann–Plücker, full chirotope exchange axiom B2, circuit-acyclic, and containing the all-plus covector).
2. Under all three standard definitions (hull-edge extremality, covector isolation, and triangle containment), `u0095_16551` has 9 extreme points (`0..8`) and exactly 3 interior points (`9, 10, 11`).
3. Neither `u0095_16551` nor its mirror image `-u0095_16551` is realizable by points in $\mathbb{R}^2$, certified in the Lean kernel by a 31-inequality biquadratic final polynomial with exact 62-factor cancellation across 60 distinct sorted triples.
4. Question 4.5 of M. G. Dobbins and S. Lee (`arXiv:2206.01253v2`, Section 4.3, p. 25, read in full) has a negative answer. Ziegler, Anderson and Knauer report in §3.4 of *Oriented Matroids Today* (version 4, <https://www.combinatorics.org/files/Surveys/ds4/ds4v4-2024.pdf>) that Scheucher announced a 12-point example without a biquadratic final polynomial; its interior-point count is unspecified, and we claim no priority.
5. As a hypothesis-satisfiability and sharpness control, 12 explicit integer points realize the 1-sign-flipped neighbour `u0095NeighbourChi` and agree with `u0095_16551` on 219 of 220 sorted triples, disagreeing solely at `(9, 10, 11)` (`det = +6` vs `-1`).

## Build and Check

```bash
lake build
lake env lean DobbinsLeeOrderTypeThreeInterior/Verify.lean
lake env lean DobbinsLeeOrderTypeThreeInterior/Sanity.lean
lake comparator --inadvisably-no-sandbox --config comparator.json
```

Informal statements for the 11 compared declarations are in `sources/statements.md` (`sources_sha256` in `DobbinsLeeOrderTypeThreeInterior/receipt.json` and `DobbinsLeeOrderTypeThreeInterior/fidelity.json` is the combined SHA-256 of the Lean source files listed in `per_file_sha256`, distinct from `sources/statements.md`).

## Prior Work and Antecedents

- **Jürgen Richter-Gebert and Günter M. Ziegler**, *"Oriented matroids"* (`https://doi.org/10.1201/9781315119601`, `https://portal.fis.tum.de/en/publications/oriented-matroids/`) — Chapter 6 (Section 6.2.3) read in full via the editor-hosted PDF. Standard reference for chirotope sign axioms, planar orientation determinants, Grassmann–Plücker relations, and realizability; Lemma `grassmann_plucker_det` proves the planar three-term determinant identity. For alternating, simple (uniform) rank-3 sign functions, `threeTermGP_implies_generalGP` and `threeTermGP_implies_exchangeB2` prove that the three-term condition implies the general four-term condition and the exchange axiom (B2), respectively.
- **Jürgen Bokowski and Jürgen Richter**, *"On the finding of final polynomials"* (`https://doi.org/10.1016/S0195-6698(13)80052-2`) — Full text of the author manuscript read. Definition 2.2 and Lemma 2.1 give the balanced-product criterion showing non-realizability whenever paired biquadratic inequalities have equal bracket multisets across both sides. Theorem `u0095_not_realizable` adapts this criterion using the companion paper's specific 31-line certificate `u0095Cert` and formalizes the resulting contradiction directly in `DobbinsLeeOrderTypeThreeInterior/Certificate.lean`.
- **Komei Fukuda, Hiroyuki Miyata, and Sonoko Moriyama**, *"Complete enumeration of small realizable oriented matroids"* (`https://arxiv.org/abs/1204.0645`) — Extended author version `arXiv:1204.0645v2` and 2010 CCCG proceedings paper read in full (all definition numbering follows `arXiv:1204.0645v2`). Adapts Definition 2.1(c)'s sign-implication exchange formulation (converted to the uniform equality axiom `SatisfiesExchangeB2` in `Defs.lean` and verified in Lemma `threeTermGP_implies_exchangeB2`) and uniformity (Definition 2.2).
- **Michael Gene Dobbins and Seunghun Lee**, *"Inscribable order types"* (`https://arxiv.org/abs/2206.01253`; journal edition *Discrete & Computational Geometry* 72 (2024), 704–727, `https://doi.org/10.1007/s00454-023-00591-0`, paywalled and not read) — Poses Question 4.5 (`arXiv:2206.01253v2`, Section 4.3, p. 25, read in full; question numbering follows arXiv v2). Theorem `dobbins_lee_question_4_5_false` answers Question 4.5 in the negative via `u0095_16551`. Scheucher announced a 12-point non-realizable uniform rank-3 oriented matroid without a biquadratic final polynomial (reported in *Oriented Matroids Today* DS4 v4, Section 3.4); no priority is claimed over that announcement.
- **Komei Fukuda, Sonoko Moriyama, and Hiroki Nakayama**, *"Every non-Euclidean oriented matroid admits a biquadratic final polynomial"* (`https://arxiv.org/abs/math/0510500`) — Existence and historical background on biquadratic final polynomials; the specific balanced-product criterion adapted in u0095_not_realizable is from Bokowski and Richter (1990) applied to the companion paper's 31 certificate rows.
- **Günter Rote**, *"NumPSLA: an experimental research tool for pseudoline arrangements and order types"* (`https://arxiv.org/abs/2503.02336`) — Background enumeration of abstract order types by number of points and convex-hull size (1,683,531 types on 12 points with 9 extreme points); uniqueness and minimality are not claimed in this package.
- **V. Koshelev and A. Koshka**, *"Combinatorial Geometry of Erdős–Szekeres Type Problems: SAT/ASP Modeling and Linear Subreduction"* (`https://arxiv.org/abs/2604.20120`, 2026) — a neighbouring result: SAT/ASP models of signotopes, with a general remark that non-realizable signotopes appear from 9 points; no example tied to interior points.
- **Günter M. Ziegler, Laura Anderson, and Kolja Knauer**, *"Oriented matroids today"* (`https://doi.org/10.37236/25`, *Electronic Journal of Combinatorics*, Dynamic Survey DS4, fourth version, 2024; `https://www.combinatorics.org/files/Surveys/ds4/ds4v4-2024.pdf`) — Full text of version 4 read (Section 3.4, pp. 11–12); reports the 11-element biquadratic-certificate threshold and Scheucher's unreferenced 12-element announcement without a biquadratic final polynomial.
- **Jürgen Bokowski and Bernd Sturmfels**, *"Computational Synthetic Geometry"* (`https://doi.org/10.1007/BFb0089253`, *Lecture Notes in Mathematics* 1355, Springer, 1989) — Paywalled monograph (DOI metadata and secondary literature checked only); historical background on final polynomials, not used in the Lean proof.
- **Oswin Aichholzer and Hannes Krasser**, *"Abstract order type extension and new results on the rectilinear crossing number"* (`https://doi.org/10.1145/1064092.1064108`, *Proc. 21st Annual Symposium on Computational Geometry*, ACM, 2005, 91–98) — Full text of SoCG author copy read (Section 2, Table 1); classification of realizable order types through 11 points.
- **Oswin Aichholzer and Hannes Krasser**, *"Abstract order type extension and new results on the rectilinear crossing number"* (`https://doi.org/10.1016/j.comgeo.2005.07.005`, *Computational Geometry* 36, 2007, 2–15) — Full text of expanded author manuscript read (Table 2); hull-size realizable order-type counts for 6 to 11 points compared against Rote's abstract counts.
- Xavier Goaoc, Emo Welzl, "Convex Hulls of Random Order Types" ([arXiv:2003.08456](https://arxiv.org/abs/2003.08456)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar mechanical checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
