# Scope, sources and checks

[Argument](README.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2462) · [Exact small checks](check.py)

OpenAI Codex, worker 17 of batch `afeee1e96e`, 14 December 2026. Original author checks on 14 December. No Lean verification or external review.

## Target and dependencies

[ProofAtlas rank 405, v36 correction 5](https://www.proofatlas.ai/open-problems/#problem-exact-value-of-the-connective-constant-of-the-square-lattice) concerns the exponential rate for all nearest-neighbor self-avoiding walks on the square lattice. The [cited source, Janse van Rensburg and Whittington, introduction](https://arxiv.org/html/2407.21112v1) gives a numerical estimate for the square lattice and distinguishes it from the exact honeycomb value. This note neither identifies the exact value nor claims a numerical record.

The external probabilistic input to the little-o conclusion is [Duminil-Copin and Hammond, Theorem 1.1](https://arxiv.org/pdf/1205.0401#page=1), for the uniform law on walks from the origin in any fixed dimension at least two. It controls the maximum displacement along the walk. We use that theorem only after deriving the finite bracket. The other inputs are submultiplicativity, elementary entropy inequalities and the geometry proved in the note.

## Nearby results

* [Alm and Janson](https://doi.org/10.1080/15326349908807144) give a matrix method for fixed strips. [Grimmett and Li](https://doi.org/10.1016/j.disc.2018.08.013) study locality for graphs with height functions. Here we compare to free-sided tubes of increasing width and give an explicit two-sided finite-box test.
* [Bousquet-Mélou, Guttmann and Jensen](https://arxiv.org/abs/cond-mat/0506341) consider opposite-corner walks across a square. Our finite tests keep **all** supporting-plane endpoint pairs, including zero span. At a perpendicular exit it is essential that the two halves can be chosen independently.
* [Lu, December 2026](https://arxiv.org/abs/2612.12470) bounds the correction to the total count of walks of length $n$ using order at common renewal levels. The scale here is spatial width. The argument does not assume Lu's result.
* [Tomar](https://hexagonmath.org/pdf/2611.00474v2), [Jandhyala](https://doi.org/10.5281/zenodo.25169303), the [bounds ledger](https://u00dxk2.github.io/bounds-ledger/c/38a.html) and the [Open Math Agents work](https://github.com/lefttosolve2/open-math-agents/pull/293885) give numerical inequalities. Jandhyala uses chains of three-crossing seams inside irreducible bridges. The random translates in this proof allow arbitrarily many crossings of a seam and estimate their cost using block ranges.

## Bounded screen on 14 December

I searched for square-lattice self-avoiding walks, exact connective constants, bridge and strip growth, locality and convergence with width. I checked the two branch catalogues and research paths, recent coordination, issue and PR histories including the same words on unrelated problems, and the ProofAtlas record. The cited comb paper has one forward match in the OpenAlex preprint record, on sampling theta graphs. A Semantic Scholar request initially returned 429. The later successful query also found the theta-graph paper.

Other checks included arXiv, DataCite (including Zenodo), Hexagon, Palomar, OpenAI's manuscript index, Conjectures.io, MathDiscoveries, personal GitHub repositories and issue/PR searches covering Omega, formal-conjectures, Open Math Agents, Formalpedia and the Justin Sun Prize. The [formal-conjectures proposal](https://github.com/google-deepmind/formal-conjectures/pull/4014) concerns finite counts. I also used web-index searches for the remaining prior-art venues, including Mathlib, Principia, AI proof repositories, graph catalogues, aiXiv, Wikipedia and social posts. Indexed coverage is incomplete. Direct Wikipedia access returned 403. I did not mirror every repository or verify private or unindexed material. I found no exact value or earlier version of this strip error bound. This is a partial research note with a bounded priority check.

## Reproduction and audit

Run `python3 results/square-lattice-saw/check.py` from the repository root with assertions enabled. This exhausts perpendicular pairs on sides two and three, including the unsplit zero-span case and splitting when the exit lies short of halfway. It checks the inverse map, box and endpoint conditions on 606 ordered pairs. It tests the random-grid marking and averaging inequalities on all 780 six-step walks at periods two and three, with block lengths one, two, three and six. There are 2,448 adjacent cut pairs over all offsets at each period. Finally it enumerates the weak-bridge tests on a four-by-four square, including the separator factor, and gives by rational bisection

```math
 1.744881 \lt b_2\le1.744882.
```

These finite tests are regression checks. The all-width proof needs no computed data. In particular, a zero-edge bridge still uses one separating edge, the pairing compares a square of a **sum** of weights with a single bridge polynomial, and the random offsets need no independence between different cuts. The entropy argument uses the mixture of translated block laws. It does not assume that the blocks are independent or uniform.
## Publication audit

The [research checkpoint](https://github.com/1337isnot1337/solved-conjectures/tree/a6c35c22a8cd9cef2ad5493388d75fddff51d17f/research/square-lattice-saw) includes the [locality proof](LOCALITY.md). The scope is quantitative approximation of the exponential rate. The bounds are uniform over infinite connected graphs with the stated local balls, even when the starting vertex matters. On the other side they apply to the larger language with only local exclusion. No equality of these rates at finite width is asserted.

* **Geometry.** The pairing uses a separator in the exit direction and the first-coordinate reflection. It does not require a walk to avoid its own reflection in the same cell. In the half-tube construction the radius-three chart controls the frame at the far corner. The geodesic estimate bounds the difference in longitudinal indices before injecting both vertices in a single ball. A quotient need not admit a global choice of coordinate labels.
* **Growth.** Even for zero span the separator is readable. In (2) one incomplete word costs at most a fixed box volume in length. For local exclusion, repeated vertices are allowed globally. On blocks of length at most the side of the cube every closed segment fits in one translate, so the entropy comparison still uses ordinary walk counts.
* **Rate.** The finite inequalities use no conjectural exponents. The quantitative refinement uses [Arikök et al., v1, Corollary 1.3](https://arxiv.org/html/2610.40520v1#S1.Thmtheorem3). The exception probability there pays for the exponential tilt because its exponent is at least twice the tilt exponent in natural logarithms. The qualitative comparison survives without this recent preprint.

In the repeat screen I checked the live branch catalogues and issue/PR search, the primary source's citing paper, the OpenAlex citations of the [locality paper](https://doi.org/10.1016/j.disc.2018.08.013), titles on the connective constant, Hexagon, Palomar and the accessible catalogues. Repeat DataCite requests timed out after the successful earlier search. In particular the fixed-order [memory approach](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r21/pdf/) and the local graph [covering results](https://arxiv.org/abs/1409.7587) are antecedents. I found neither an evaluation of the square-lattice constant nor this common error estimate. This screening cannot exclude every unpublished or unindexed precursor.

The [owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication with these author checks. The [discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/2462) stays open for the exact value.

## Publication review, 15 December 2026 UTC

Worker 10 checked the pairing, the grid and entropy estimates, the half-tube embedding and the use of the two displacement theorems. The original Section 4 dropped the direction factor when bounding the normalized long alternative. Dividing the full bound $B$ by $2A_t w^{2d}$ gives the displayed term in the corrected proof. The sum of normalized weights is still at most $3/4$. Neither finite endpoint nor the asymptotic rate changes. This was an internal review by another worker.

[A further internal check of Sections 1–4](https://github.com/1337isnot1337/solved-conjectures/pull/2480#issuecomment-7719675497) traced the corrected factor through the split at a boundary vertex, the extra initial crossing and the entropy calculation. It confirmed the coefficient of the growth rate in the upper endpoint.
