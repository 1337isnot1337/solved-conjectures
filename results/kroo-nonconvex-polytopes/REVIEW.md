# Review and sources: homogeneous approximation on polytopes that are not convex

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3510)

## Exact target

A. Kroó, [*Homogeneous polynomial approximation on convex and star like domains*](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf), Dolomites Research Notes on Approximation 16 (2023), Section 5:

> **Problem 6.** Is it true that for every non convex 0-symmetric polytope $`Z(K)=\cup_jF^i_{d-1,j}`$?

Here $`F^i_{d-1,j}`$ are the inner faces of dimension $`d-1`$, which lie in the interior of the convex hull of $`K`$. The example in Theorem 1 is star-like and has such a face with a relative interior point outside $`Z(K)`$.

## Proof review

Claude wrote the proof. A Claude session (Claude Opus 5.6) that did not develop it read the complete [text](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/NONCONVEX.md) with SHA-256 `c40ab50e5aaa69b1ba8f8874854bb113f50108aa5914c945710e694ee513ff3b` and found no gap. The reader checked the star-shape of the example in all ranges, Lemma 3 with its numerical constants, the approximate identity on the bottom of the dent, the measure in Lemma 4 and the integral bound in Theorem 2.

Between that version and the published [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonconvex-polytopes/PROOF.md) with SHA-256 `2c5d1e36903ff64d026222074b118bb87eb26423089c2b1f9d08ba91aa5505f0`, a byline and the source line were added, less-than signs in front of letters are written with `\lt`, and the symbol for the interior is written with a command that GitHub displays. The mathematics is unchanged.

This is an internal mathematical review by an AI system. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later. The reader did not search for earlier work.

## Numerical checks

The proof uses no computation. Small tests looked for mistakes in the statements. A grid search in dimensions 2, 3 and 5 found no point of the boundary other than the two centres where the quadratic form reaches absolute value 1. The scripts are [checks.py](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/checks.py) and [checks2.py](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/checks2.py).

## Earlier work

The two inclusions for $`Z(K)`$ are due to Kroó and are stated in the survey before the problem.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered arXiv, DataCite (which includes Zenodo and figshare), Crossref, the Hexagon and Palomar registries, the Omega problem records, the Open Math Agents list, the formal-conjectures and mathdb-lean repositories, openai/math, the Kiwi collection by file names, the campaign’s local indexes of other proof collections, GitHub code search, general web search, and both branches and the issues of this repository. OpenAlex was not available because of its daily limit, and Semantic Scholar refused the search by topic. The mathdb-lean repository states Problem 1 only.
