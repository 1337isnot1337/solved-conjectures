# Review and sources for bodies with symmetric projections

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3264)

## Exact target

[Question 1.1 of Myroshnychenko, Ryabogin and Saroglou, *On convex bodies with rotationally symmetric planar projections*](https://arxiv.org/abs/2609.27192v1), version 1 of 23 September 2026. The definitions of a complete group and of a complete symmetry of a projection are those of the source. In particular the group may depend on the subspace, and translations are allowed.

The source answers the question for $`j=2`$. Its Theorem 1.2 proves that $`q`$-fold symmetry with $`q\ge4`$ in every plane forces a ball, and its Theorem 5.4 gives bodies that are not balls with 3-fold symmetry in every plane. The case $`K=-K`$ was settled in the 2016 paper. [Theorem 1](PROOF.md) answers the question for all $`j`$ with $`3\le j\le n-1`$.

[Question 4.6 of the 2016 paper](https://arxiv.org/abs/1611.09443) asks the same for all projections of a body in $`\mathbb R^n`$, $`n\ge3`$. The answer is no for $`n=3`$ by the example in the 2026 paper and yes for $`n\ge4`$ by Theorem 1. Question 4.8 of the 2016 paper, on affine images of completely symmetric sets, is not addressed.

## Proof review

Claude wrote the proof. A separate Claude session that did not develop it read the complete argument in the version with SHA-256 `f33748cc786b83b50dbcb44e65df693d9f0b4ca6c2871627a26dc3d1f948069b` and found no gap. It checked these points.

- The derivatives and signs in Lemmas 1 to 4.
- Lemma 5, including transitivity on the joint eigenspaces and the one-dimensional case.
- Proposition 6, including both expansions, the choice of $`\delta`$, the sign for either sign of $`\mu`$ and the uniformity of the error terms.
- Lemma 7, including the splitting of the conjugating maps, the injectivity argument and the linearity of $`A`$.
- Proposition 8, all five steps. It repeated the calculation of equations (4) and (5) and the parity argument.
- The reduction to hyperplanes and Section 6.

It did not check the literature, the wording of the source or the checker.

A separate Codex session read the same version, compared the statement with Question 1.1 and also found no gap. It checked the use of Theorem 1.9 for the even part, Proposition 6 with moving maximum points, the bound on the conjugating maps in Lemma 7, the error terms and both cases in Proposition 8, and the regularity used in Section 6. It did not run the checker or assess priority. It suggested the word “locally” before “Lipschitz” in the proof of Proposition 6 and a second reference for the theorem of Montgomery and Zippin. Both are included.

The published proof differs from that version in the author line, the layout of the claim in Step 2 of Proposition 8, the size of two pairs of brackets, four small changes of wording, one added reference and two links in the list of sources. These are internal mathematical reviews by AI systems. The proof has not been refereed. It was [formalized in Lean](FORMALIZATION.md) after these readings.

## Computation

The proof does not depend on the [checker](check.py). It tests three things in about a second.

- The derivative formula of Lemma 2 for a random odd polynomial on the three-dimensional sphere, against finite differences.
- The equation of Lemma 7 and equation (1) for the planar example $`x_1x_2x_3`$ of the source.
- Equation (3) for nine groups acting on the vertices of a simplex. The linear system has no solution for the seven groups with at least four vertices. These include groups of order 21 and 55 for case (B). It has a solution for the two groups of the triangle.

## Earlier work

- The 2016 paper proves the statement for functions and bodies whose symmetry has a fixed centre. The proof here uses its Theorem 1.9 for the even part of the support function.
- Google DeepMind has a [Lean formalization](https://github.com/google-deepmind/formal-papers-2026/blob/main/arxiv/2609.27192/README.md) of the 2026 paper. It covers the results of that paper, including the counterexample for $`j=2`$, and does not treat $`j\ge3`$ for bodies without a centre of symmetry.
- Yuji Onoda, [*Four circular shadows and a sharp volume bound*](https://hexagonmath.org/abs/2612.02754v1) (December 2026), studies the bodies in the exceptional case. It considers planar projections only.
- The theorem of [Montgomery and Zippin](https://doi.org/10.1090/S0002-9904-1942-07699-3) on nearby subgroups and the injectivity of the spherical Radon transform are standard.

## Search for earlier resolutions

No earlier answer for $`j\ge3`$ was found on 27 December 2026. The search covered the papers that Semantic Scholar lists as citing the two source papers, arXiv listings of the three authors, DataCite (which includes Zenodo and figshare), general web search, GitHub code, repositories and issues for both arXiv identifiers and the author names, the Omega tracker, Principia, open-math-agents, Kiwi, AFTD, the Hexagon and Palomar registries, the campaign’s local indexes of other proof collections, and both branches and the issues of this repository.
