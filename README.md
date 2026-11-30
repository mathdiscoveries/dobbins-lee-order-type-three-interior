# Negative Resolution of Dobbins–Lee Question 4.5 (`dobbins-lee-order-type-three-interior`)

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/dobbins-lee-order-type-three-interior
- **Repository:** https://github.com/mathdiscoveries/dobbins-lee-order-type-three-interior
- **License:** Apache-2.0
- **Lean coverage:** Main results: 5 of 5 in Lean (100%); abstract claims: 6 of 6 in Lean (100%); 11 compared theorems in `Challenge.lean` / `Solution.lean` (`zero sorry`, `zero native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).

## Summary

This package formalizes the explicit 12-point simple abstract order type `u0095_16551` on `Fin 12` and proves:

1. `u0095_16551` is a valid simple abstract order type (alternating, simple, 3-term and general 4-term Grassmann–Plücker, full chirotope exchange axiom B2, circuit-acyclic, and containing the all-plus covector).
2. Under all three standard definitions (hull-edge extremality, covector isolation, and triangle containment), `u0095_16551` has 9 extreme points (`0..8`) and exactly 3 interior points (`9, 10, 11`).
3. Neither `u0095_16551` nor its mirror image `-u0095_16551` is realizable by points in $\mathbb{R}^2$, certified in the Lean kernel by a 31-inequality biquadratic final polynomial with exact 62-factor cancellation across 60 distinct sorted triples.
4. Question 4.5 of M. G. Dobbins and S. Lee (`arXiv:2206.01253v2`, Section 4.3, p. 25; journal version *Discrete Comput. Geom.* 72 (2024) unread `[to check]`) has a negative answer. Ziegler, Anderson and Knauer report in §3.4 of *Oriented Matroids Today* (version 4, <https://www.combinatorics.org/files/Surveys/ds4/ds4v4-2024.pdf>) that Scheucher announced a 12-point example without a biquadratic final polynomial; its interior-point count is unspecified, and we claim no priority.
5. As a non-vacuity and sharpness control, 12 explicit integer points realize the 1-sign-flipped neighbour `u0095NeighbourChi` and agree with `u0095_16551` on 219 of 220 sorted triples, disagreeing solely at `(9, 10, 11)` (`det = +6` vs `-1`).

## Build and Check

```bash
lake build
lake env lean DobbinsLeeOrderTypeThreeInterior/Verify.lean
lake comparator --inadvisably-no-sandbox --config comparator.json
```

## Provenance and Review Status

Generated and checked by AI research agents built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
