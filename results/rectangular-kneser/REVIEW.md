# Source, priority and proof checks

## What the question requires

[E. Ackelsberg and F. K. Richter, *An inverse theorem for sumsets of sets of positive density in the integers*, arXiv:2604.12864v1, Question 16.4, pp. 112–113](https://arxiv.org/pdf/2604.12864v1#page=112) use lower densities over $`[n]\times[m]`$ as the smaller side tends to infinity. They ask whether strict deficiency forces periodic structure up to finitely many exceptions and the corresponding density identity. The displayed identity repeats the first summand. Here the two summands coincide, so the distinction makes no difference.

The [proof](PROOF.md) rules out both conclusions. The upper and lower densities disagree even on squares. The missing points have both coordinates at least one quarter of the side length. Even a modification on finitely many rows or columns could not eliminate this discrepancy.

Three related results have different scope.

* Kneser’s one-dimensional theorem, [Ackelsberg–Richter, Theorem 1.3](https://arxiv.org/pdf/2604.12864v1#page=5), concerns the integers. The construction exploits the area of a corner cut off by a diagonal.
* [J. T. Griesmer, *Kneser- and Jin-type inverse theorems in discrete abelian groups*, arXiv:2602.19014v1](https://arxiv.org/pdf/2602.19014v1), states the higher-dimensional problem on p. 2. Theorems 2.7 and 3.6 allow restriction of the mean or passage to large subsets of a subsequence of the averaging regions. This does not force periodicity of the whole sumset. Our example is consistent with those theorems. We do not claim a classification for every definition of density.
* [K. Bulinski, *Multidimensional lower density versions of Plünnecke’s inequality*, Question 1.6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=5) asks a different, multiplicative growth question. The counterexample here concerns an additive lower bound and its inverse theorem. It makes no claim on [the separate campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1411).

## Earlier answer and the stronger obstruction

The [27 November 2026 Open Math commit](https://github.com/kolinhuang0427/open-math-results/commit/5697c5af6a422ea6ded896ee2808414308178443) includes [a disproof for equal summands](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/lean/OpenMath/Ackelsberg260412864Ques164.lean#L621-L643). The [description of the sumset](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/lean/OpenMath/Ackelsberg260412864Ques164.lean#L107-L111) gives every point with even first coordinate and both coordinates at least four, plus sums of two powers of two with positive exponents in row two. The sparse row obstructs agreement up to **finitely many points**. All discrepancies from the even columns lie in the first three rows or columns. Their fraction in an anchored rectangle of sides $`n,m`$ is at most $`3/n+3/m`$.

For the [December construction](https://github.com/1337isnot1337/solved-conjectures/commit/6a8f9cdb5a9c2874859beef5a2688340debbe21a), the sumset has upper density one and strictly smaller lower density. Agreement even up to **zero upper rectangular density** with a periodic pattern would force a common limit. The ranking concerns this stronger obstruction. This comparison reads the external statement and construction without replaying its Lean build.

## Bounded priority search, 11 December 2026

The original search missed the November counterexample described above. The following notes record its coverage.

* I checked the primary statements and versions, the [first author’s publications](https://sites.google.com/view/ethanackelsberg/publications), [EPFL’s research list](https://www.epfl.ch/labs/erg/publications/), arXiv and indexed web results for the authors, both arXiv numbers, Question 16.4, Kneser in two dimensions, rectangular lower density, lattice sumsets, higher-dimensional Schnirelmann density and related terms. The two citation results returned by Semantic Scholar for the two source papers concerned discrete sumsets with a large summand and non-ergodic structure. Neither supplied this counterexample. OpenAlex lookups were partly rate limited.
* The repository search included both permanent branches, issue and PR records and the claimed problems from the same paper. [Question 16.10](https://github.com/1337isnot1337/solved-conjectures/issues/1375) is a Freiman question. The [submission for Erdős 335](https://github.com/TheJustinSunPrize/awards/pull/5574) concerns equality for ordinary one-dimensional density. It is outside our claim, as is [Question 16.9](https://github.com/google-deepmind/formal-conjectures/pull/8236).
* Searches included DataCite records for Zenodo, figshare, ResearchGate and Valency Hub, Hexagon, Palomar, GitHub issues and repositories, the Omega tracker, Principia Math source and solution files at `a1b3371`, Lee Marshall’s results and releases, Google’s Formal Conjectures, Mathlib, open-math-agents and the Justin Sun Prize. I also checked indexes or search results for the graph-theory-AI collections, open-problems-catalog, count-ex-machina, OpenAI’s manuscripts, mathdiscoveries.org, MathOverflow and Wikipedia. The associated Erdős 335 page, forum, Erdős Problem a Day, aiXiv and Plasma records concern the one-dimensional setting.
* Limits include incomplete or cached repository indexes, rate limits on some repeated GitHub and citation searches, and no usable direct X or Ulam record. The search included indexed social and preprint results. No OEIS sequence is the subject of this geometric question.

## Self-audit

1. All edits are disjoint. The largest earlier coordinate sum is at most twice the previous scale, far below the new band.
2. The upper triangle contributes exactly the triangular number even after clipping. For the lower boundary the unrestricted triangular count is only used as an upper bound. The two parity errors together are at most one per row.
3. A rectangle meeting the band has **both** sides at least a quarter of that scale. Thus the estimate is uniform even if the other side is arbitrarily large. Stages meeting only a filled triangle can be discarded from the loss bound.
4. Every odd first-coordinate sum uses an odd first-coordinate summand. The exclusion margins allow subtraction of either coordinate of any earlier point. The full sum of the two coordinates can decrease by up to twice the preceding scale.
5. Two fixed translates of the even columns suffice between stages. A periodic pattern has a common rectangular limit. Also, each subgroup of index $`q`$ contains $`q\mathbb Z^2`$, so a filled square gives representatives for every coset. These arguments separately refute the two proposed conclusions.

The [standard-library checker](check.py) verifies 507,904 clipped rectangles at four original-width examples and one enlarged-width example. It constructs every sum in a small two-stage model by an exact bitset union, checking all 328 specified odd exclusions and an intermediate square. The model uses increased relative width to keep the preceding-scale margins visible. It also verifies the rational gap calculation. None of these finite tests proves the asymptotic claims.

The construction and proof were developed by OpenAI Codex in Cinna Davis’s project, [tracking issue 1419](https://github.com/1337isnot1337/solved-conjectures/issues/1419). This is a self-audit under the [owner’s review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). This self-audit predates the [Lean proof](../../lean/Conjectures/RectangularKneser.lean). No independent mathematical review.
