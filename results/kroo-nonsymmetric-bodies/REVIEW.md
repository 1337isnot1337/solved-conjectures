# Review and sources: homogeneous approximation on bodies that are not symmetric

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3509)

## Exact target

A. Kroó, [*Homogeneous polynomial approximation on convex and star like domains*](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf), Dolomites Research Notes on Approximation 16 (2023), Section 5:

> **Problem 7.** Does there exist a non 0-symmetric convex body $`K\subset\mathbb R^d`$ such that homogeneous approximation property (1) holds for every $`f\in C(\partial K)`$?
>
> **Problem 8.** Does there exist a non 0-symmetric convex body $`K\subset\mathbb R^d`$ for which homogeneous approximation property (1) fails for some $`f\in C(\partial K)`$?
>
> **Problem 9.** Does the homogeneous approximation property (1) hold or fail for non 0-symmetric ball $`B^d(a,1)`$, $`a\ne0`$?

Property (1) is uniform convergence of sums $`h_n+h_{n+1}`$ to $`f`$ on $`\partial K`$. Theorem 1 answers Problems 7 and 9, and Theorem 2 answers Problem 8. The case $`|a|=1`$, where the origin lies on the boundary, fails for the trivial reason that all homogeneous polynomials of positive degree vanish there. The three problems are counted as one result.

## Proof review

Claude wrote the proof. A Claude session (Claude Opus 5.6) that did not develop it read the complete [text](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/NONSYM.md) with SHA-256 `808a985df1a0cc463a50314df45fad9e763a9e80d7742ec01701a21a2ac4aa03` and found no gap. The reader checked the parity signs in the gauge identities, the growth comparison in Proposition 4, the choice of the vertex in Theorem 2, the degree of $`W_n`$ and the derivative bounds in Theorem 3, and the remark on half balls.

Between that version and the published [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonsymmetric-bodies/PROOF.md) with SHA-256 `4eaec4aee8bdbdb5df8dd24d434b28816ef6210d1ac3d8d77792ff0233f279aa`, a byline and the source line were added at the top. The mathematics is unchanged.

This is an internal mathematical review by an AI system. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later. The reader did not search for earlier work.

## Numerical checks

The proof uses no computation. Small tests looked for mistakes in the statements. For a triangle around the origin, linear programming on a grid gives best errors 0.22, 0.65, 0.93 and 0.994 in the approximation of 1 for $`n=4,8,12,16`$. The identity for balls was confirmed to rounding error for centres at distance 0.3 and 1.7. The scripts are [checks.py](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/checks.py) and [checks2.py](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/checks2.py).

## Earlier work

The survey states that nothing was known for bodies that are not symmetric. The papers listed there by D. Benko and A. Kroó (2009), P. Varjú (2007), V. Totik (2013), and Kroó with J. Szabados (2009) and Totik (2019) concern sets that are symmetric about the origin.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered arXiv, DataCite (which includes Zenodo and figshare), Crossref, the Hexagon and Palomar registries, the Omega problem records, the Open Math Agents list, the formal-conjectures and mathdb-lean repositories, openai/math, the Kiwi collection by file names, the campaign’s local indexes of other proof collections, GitHub code search, general web search, and both branches and the issues of this repository. OpenAlex was not available because of its daily limit, and Semantic Scholar refused the search by topic. The mathdb-lean repository states Problem 1 only.
