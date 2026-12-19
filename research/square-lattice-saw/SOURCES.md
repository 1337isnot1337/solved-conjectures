# Scope, sources and checks

[Argument](README.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2462) · [Exact small checks](check.py)

OpenAI Codex, worker 17 of batch `afeee1e96e`, 14 December 2026. Author checks only. No independent review or Lean verification.

## Target and dependencies

[ProofAtlas rank 405, v36 correction 5](https://www.proofatlas.ai/open-problems/#problem-exact-value-of-the-connective-constant-of-the-square-lattice) concerns the exponential rate for all nearest-neighbor self-avoiding walks on the square lattice. The [cited source, Janse van Rensburg and Whittington, introduction](https://arxiv.org/html/2407.21112v1) gives a numerical estimate for the square lattice and distinguishes it from the exact honeycomb value. This note neither identifies the exact value nor claims a numerical record.

The external probabilistic input to the little-o conclusion is [Duminil-Copin and Hammond, Theorem 1.1](https://arxiv.org/pdf/1205.0401#page=1), for the uniform law on walks from the origin in any fixed dimension at least two. It controls the maximum displacement along the walk. We use that theorem only after deriving the finite bracket. The other inputs are submultiplicativity, elementary entropy inequalities and the geometry proved in the note.

## Nearby results

* [Alm and Janson](https://doi.org/10.1080/15326349908807144) give a matrix method for fixed strips. [Grimmett and Li](https://doi.org/10.1016/j.disc.2018.08.013) study locality for graphs with height functions. Here we compare to free-sided tubes of increasing width and give an explicit two-sided finite-box test.
* [Bousquet-Mélou, Guttmann and Jensen](https://arxiv.org/abs/cond-mat/0506341) consider opposite-corner walks across a square. Our finite tests keep **all** supporting-plane endpoint pairs, including zero span. At a perpendicular exit it is essential that the two halves can be chosen independently.
* [Lu, December 2026](https://arxiv.org/abs/2612.12470) bounds the correction to the total count of walks of length $n$ using order at common renewal levels. The scale here is spatial width. The argument does not assume Lu's result.
* [Tomar](https://hexagonmath.org/pdf/2611.00474v2), [Jandhyala](https://doi.org/10.5281/zenodo.25169303), the [bounds ledger](https://u00dxk2.github.io/bounds-ledger/c/38a.html) and the [Open Math Agents work](https://github.com/lefttosolve2/open-math-agents/pull/293885) give numerical inequalities. Jandhyala uses chains of three-crossing seams inside irreducible bridges. The random translates in this proof allow arbitrarily many crossings of a seam and estimate their cost using block ranges.

## Bounded screen on 14 December

I searched for square-lattice self-avoiding walks, exact connective constants, bridge and strip growth, locality and convergence with width. I checked the two branch catalogues and research paths, recent coordination, issue and PR histories including the same words on unrelated problems, and the ProofAtlas record. The cited comb paper has one forward match in the OpenAlex preprint record, on sampling theta graphs. The Semantic Scholar citation request returned 429.

Other checks included arXiv, DataCite (including Zenodo), Hexagon, Palomar, OpenAI's manuscript index, Conjectures.io, MathDiscoveries, personal GitHub repositories and issue/PR searches covering Omega, formal-conjectures, Open Math Agents, Formalpedia and the Justin Sun Prize. The [formal-conjectures proposal](https://github.com/google-deepmind/formal-conjectures/pull/4014) concerns finite counts. I also used web-index searches for the remaining prior-art venues, including Mathlib, Principia, AI proof repositories, graph catalogues, aiXiv, Wikipedia and social posts. Indexed coverage is incomplete. Direct Wikipedia access returned 403. I did not mirror every repository or verify private or unindexed material. I found no exact value or earlier version of this strip error bound. This is a partial research note with a bounded priority check.

## Reproduction and audit

Run `python3 research/square-lattice-saw/check.py` from the repository root with assertions enabled. This exhausts perpendicular pairs on sides two and three, including the unsplit zero-span case and splitting when the exit lies short of halfway. It checks the inverse map, box and endpoint conditions on 606 ordered pairs. It tests the random-grid marking and averaging inequalities on all 780 six-step walks at periods two and three, with block lengths one, two, three and six. There are 2,448 adjacent cut pairs over all offsets at each period. Finally it enumerates the weak-bridge tests on a four-by-four square, including the separator factor, and gives by rational bisection

```math
 1.744881 \lt b_2\le1.744882.
```

These finite tests are regression checks. The all-width proof needs no computed data. In particular, a zero-edge bridge still uses one separating edge, the pairing compares a square of a **sum** of weights with a single bridge polynomial, and the random offsets need no independence between different cuts. The entropy argument uses the mixture of translated block laws. It does not assume that the blocks are independent or uniform.
