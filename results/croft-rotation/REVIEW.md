# Review and sources for Croft’s rotation question

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3227)

## Exact targets

Barnabás Janzer, *Rotation inside convex Kakeya sets*, [arXiv:2209.09728v2](https://arxiv.org/pdf/2209.09728v2), Discrete & Computational Geometry 73 (2025), 149–176.

- [Question 1.1](https://arxiv.org/pdf/2209.09728v2#page=2) is Croft’s question, credited to a personal communication of 2019.
- [Question 5.1](https://arxiv.org/pdf/2209.09728v2#page=24) asks for convex bodies $`S`$ and $`K`$ in $`\mathbb R^3`$ such that $`K`$ is $`S`$-Kakeya and two copies of $`S`$ in $`K`$ cannot be rotated into each other. Janzer expected such an example to exist. The [first proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/croft-rotation/PROOF.md) gives one for every $`d\ge3`$.
- [Question 5.2](https://arxiv.org/pdf/2209.09728v2#page=24) asks for a compact convex set in dimension $`d\ge3`$, other than a segment or a ball, for which copies can always be rotated into each other. The [second proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/croft-rotation/BALLS-ON-A-LINE.md) gives a family for every $`d\ge2`$.

The same questions are [Questions 9.2 and 9.3](https://arxiv.org/pdf/2310.18163v1#page=19) of *A collection of open problems in celebration of Imre Leader’s 60th birthday*. That text also asks which of the two behaviours is more common, what happens for flat discs and cubes, and for a classification. These remain open here.

For $`d=2`$ and $`d\ge4`$ Croft’s question was settled by Janzer. The new part of the first proof is $`d=3`$. The case of segments in the second proof is Janzer’s Theorem 1.2. The case of a segment plus a ball follows from it in one line.

## Proof review of the counterexample

Two Claude sessions that took no part in the work each read the whole [research version](https://github.com/1337isnot1337/solved-conjectures/blob/3285fa7eda053ff35ed39f047caa476ac89eb9bf/research/croft-kakeya-rotation/PROOF.md) (Git blob `0db9f021271af3d2e1311c206e33f4e91ba12f5e`) and found no gap. Both redid the constants by hand. They checked these points.

- The value of $`s_n`$, the four properties of the profile and every range of the angle in Lemma 1.
- The case near the opposite pole in Lemma 2, where the two angles change roles.
- The gradient formula, its Lipschitz bound across the poles and the convexity of $`S`$.
- The equivalence of inequality (5) with the constraints defining $`K`$, and the sign that makes the copy fit at the one critical index.
- The contact points and the averaging step in Lemma 4, and the final continuity argument.

One of them compared the statement with Question 5.1 and Janzer’s definitions. The published text differs from the reviewed version only in the third closing remark, which now refers to the companion proof.

## Proof review of the second theorem

A Claude session that took no part in the work read the whole [research version](https://github.com/1337isnot1337/solved-conjectures/blob/6157661170f1e9a9a23594ca53d96540d14ecdb0/research/croft-kakeya-rotation/BALLS-ON-A-LINE.md) (Git blob `59f1591df0869a9ace29a17e07febbfeb9c9a224`) and found no gap. It checked these points.

- The derivation of (3) and (5), the sign that makes the subgradient a positive multiple of the axis, and the size of the cap in (6).
- The continuity of the path in Lemma 1 at every parameter, including those where infinitely many arcs accumulate.
- The constants, the compactness and the packing count in Lemma 2, also for $`d=3`$.
- The case $`d=2`$, equal start and end axes, the lift to $`SO(d)`$ and the closing remark.

It did not compare the statement with Janzer’s wording. The published text differs from the reviewed version only in link targets and in the typesetting of the interior operator.

These are internal mathematical reviews by AI systems. The proofs have not been refereed. A [Lean formalization](FORMALIZATION.md) of both was added later.

## Computation

A [program](https://github.com/1337isnot1337/solved-conjectures/blob/3285fa7eda053ff35ed39f047caa476ac89eb9bf/research/croft-kakeya-rotation/check_counterexample.py) tests the counterexample in dimension three for one explicit profile, with 60 digits. It compares the exact support function of $`S`$ with the half-spaces defining $`K`$ for $`3\le n\le9`$ at sampled axes, and checks the convexity of $`S`$ and the contact points. It needs `mpmath`, takes about one minute and reported no failure on 27 December 2026. It is a cross-check and not part of the proof.

## Earlier work

Searches on 27 December 2026 covered arXiv, the papers citing Janzer’s article in Semantic Scholar, Hexagon, OpenAlex, DataCite, GitHub, the openai/math index, the web and this collection. None gave an answer to Question 5.1 or 5.2. A [public catalogue of open problems](https://github.com/10m-u/open-problems-catalog/blob/HEAD/problems/mathematics/combinatorics-graph-theory-part-4.md) that lists both questions (Q5012 and Q5013) found no answer in its review of 13 October 2026. This is a bounded search and does not rule out unindexed work.
