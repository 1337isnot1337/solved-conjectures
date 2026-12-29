# Sources and checks for unexpected systems of parameters

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3641](https://github.com/1337isnot1337/solved-conjectures/issues/3641)

A Claude session found and wrote the proof for Cinna Davis’s project.

## The question

The source is [Holleben, *From points to complexes: a concept of unexpectedness for simplicial complexes*](https://arxiv.org/abs/2510.10884), version 1 of 13 October 2025. [Question 7.2](https://arxiv.org/pdf/2510.10884#page=23) reads: “Let ∆ be a d-dimensional contractible (or acyclic) complex. Can ∆ have an unexpected sop?” Page 19 adds that the paper does not know a collapsible complex that has one, and [Example 5.11](https://arxiv.org/pdf/2510.10884#page=19) leaves the question open for a ball of dimension 4.

[Definition 3.2](https://arxiv.org/pdf/2510.10884#page=9) also allows another form in place of the sum of the variables, and a different exponent for each variable. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unexpected-parameters-acyclic/PROOF.md) uses the main case of the definition, with the sum of all variables and one exponent. A positive answer in this case is the strongest one.

Theorem 4.5 of the paper treats the sums of colour classes for spheres. Lemma 4 of the proof is the same idea for all balanced Cohen–Macaulay complexes. In characteristic zero, the case of dimension 1 in Theorem 3 also follows from the results of [Section 6](https://arxiv.org/pdf/2510.10884#page=20) of the paper on graphs.

We do not treat other questions of the paper. [Question 7.1](https://arxiv.org/pdf/2510.10884#page=23) concerns spheres and has a negative answer in [Kiwi R431](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#repository-and-branches).

## Inputs

* The Hilbert series of a Cohen–Macaulay ring modulo a homogeneous system of parameters.
* The Cohen–Macaulay property and acyclicity of a complex only depend on its topological space.
* The join of a point with a sphere or a ball is a ball, and cones are collapsible.

## Mathematical readings

An OpenAI Codex session that took no part in the work read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unexpected-parameters-acyclic/PROOF.md), compared the definition with the paper, and found no gap. A Claude session that took no part in the work also read the whole proof, compared it with the paper, repeated the search for earlier answers, and found no gap. After these readings we only added the convention $`f_{-2}=0`$, which the first reading suggested.

The [publication copy](https://github.com/1337isnot1337/solved-conjectures/blob/f785f4995f8d918691f69959ae2fb5600b6afddd/results/unexpected-parameters-acyclic/PROOF.md) has SHA-256 digest `d9c66bfad6d1fac641afd8e1f66eabe01422fc3077ea8c0f775266b6a2ebb4f7`.

## Computer check

The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unexpected-parameters-acyclic/check.py) uses the Python standard library and runs for about 35 seconds.

* **Examples of Theorem 1.** It tests (U1) to (U5) by linear algebra in the face ring, over the fields with 2, 3 and 1000003 elements. The polygons have 4, 6 and 8 vertices, and the joins have dimension 3, 4 and 5. It also computes the rank of the multiplication by $`L`$, which is never full.
* **Theorem 3.** It tests all 33 labelled trees with 2 to 5 vertices for $`a\le4`$.
* **Theorem 2.** It compares the count of Lemma 6 with a direct count for 150 random complexes of dimension 2 to 6. It checks the degree in Lemma 5 and the inequality for 12 stacked balls of dimension 5 to 7. For the subdivided simplex of dimension 4 the inequality also holds, and the program confirms that the map from degree 3 to degree 4 has rank 333 and not 360.

The program does not rely on `assert`. `--control` applies the test to the join of dimension 2 with $`a=2`$, where (U5) fails, and must exit with status 1. We ran it with and without `-O`.

```sh
python3 -I -B check.py
python3 -I -B check.py --control
```

## Search for an earlier answer

The search ran on 27 December 2026. It covered both branches, the issues and pull requests of this repository, an index of public proof collections that includes Kiwi, Omega, Mathlib, wispiANt and xiaoti-kuangzuo, the arXiv papers of the author, GitHub code and general web search. The terms were unexpected system of parameters, colored system of parameters, barycentric subdivision, weak Lefschetz, collapsible, the author’s name and the arXiv number. We found no answer. The search can miss new or unindexed work.
