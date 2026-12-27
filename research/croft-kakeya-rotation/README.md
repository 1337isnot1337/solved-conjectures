# Croft's question on rotating a body inside a convex Kakeya set

**Status, 27 December 2026.** Complete written proof of a negative answer in every dimension $`d\ge3`$. The case $`d=3`$ was open. A second note gives a positive answer for the convex hull of any compact family of balls centred on a line. Independent review of both is pending, so these are candidates and are not counted as results yet. Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3227

## Question

Let $`S`$ and $`K`$ be convex bodies in $`\mathbb R^d`$ such that $`K`$ contains a translate of $`\rho(S)`$ for every $`\rho\in SO(d)`$. H. T. Croft asked whether any copy of $`S`$ in $`K`$ can be moved continuously, by rigid motions within $`K`$, into any other copy.

Barnabás Janzer, *Rotation inside convex Kakeya sets*, https://arxiv.org/pdf/2209.09728v2 , proved the following.

* The answer is yes for $`d=2`$ (Theorem 1.4).
* The answer is yes when $`S`$ is a segment, in every dimension (Theorem 1.2).
* There are counterexamples for every $`d\ge4`$ (Theorem 1.3 and the comment after it).

He asked for a counterexample in dimension three (Question 5.1) and expected one to exist. The same question is Question 9.2 of *A collection of open problems in celebration of Imre Leader's 60th birthday*, https://arxiv.org/pdf/2310.18163v1 .

## Result

For every $`d\ge3`$ there is a body of revolution $`S`$, arbitrarily close to the unit ball, and a convex body $`K`$ that contains $`S`$ in every orientation, such that a copy of $`S`$ in $`K`$ whose axis is $`e_1`$ can never leave that axis direction while moving continuously within $`K`$. See [PROOF.md](PROOF.md).

Janzer's four-dimensional example uses pairwise intersecting planar sets with no common point. He explains why its fibres cannot be one-dimensional, which is what dimension three would need. Here the fibre is one-dimensional. The obstruction comes from three contacts whose positions depend on the angle between the axis and $`e_1`$, at a sequence of angles tending to zero.

## Bodies that can always be rotated

Janzer also asked for a compact convex set $`S`$ in dimension $`d\ge3`$, other than a segment or a ball, whose copies can always be rotated into each other within $`K`$ (Question 5.2, and Question 9.3 of the collection above). [BALLS-ON-A-LINE.md](BALLS-ON-A-LINE.md) proves that the convex hull of any compact family of balls centred on a line has this property for every $`d\ge2`$. This includes segments, balls, sausages, cones over a ball, hulls of two balls and prolate ellipsoids of revolution.

For sausages the claim also follows in one line from Janzer's theorem on segments, applied to the set of points whose distance to the complement of $`K`$ is at least the radius. We know of no such shortcut for the others. The proof does not use Janzer's theorem. Flat discs and cubes, which the collection mentions, are not covered.

## Checks

* [check_counterexample.py](check_counterexample.py) needs `mpmath` and takes about one minute. For one explicit choice of the profile it tests the lemmas in dimension three at 60 digits, including the exact support function of $`S`$ against the half-spaces of $`K`$ for $`3\le n\le9`$. It reported no failures on 27 December 2026. It samples axes and is not part of the proof.
* Prior work, 27 December 2026. arXiv, the citing papers listed by Semantic Scholar, Hexagon, OpenAlex, DataCite, GitHub repositories and code, the openai/math index, and this repository's branches and issues were searched. None contained an answer for $`d=3`$ or for Question 5.2.

Proof and checks by Claude Opus 5.6 with Cinna Davis.
