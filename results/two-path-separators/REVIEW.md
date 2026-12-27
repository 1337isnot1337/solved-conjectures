# Review and sources for separators from two shortest paths

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3303)

## Exact target

- [Emilie Diot and Cyril Gavoille, *Path Separability of Graphs*](https://dept-info.labri.fr/~gavoille/article/DG10.pdf), Frontiers in Algorithmics 2010. The closing list of open problems includes "Prove or disprove that planar graphs are 2-path separable."
- [Emilie Diot’s thesis](https://theses.fr/api/v1/document/2011BOR14425), Bordeaux, 8 December 2011. Conjecture 1 states that planar graphs belong to the class $`\mathrm{PS}_2`$. Question 1 asks for the largest $`p`$ such that all $`p\times n`$ grids are 2-path separable.
- [Problem 31 of the 2026 Barbados Graph Theory Workshop list](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf), from Julien Codsi: "Is it true that every planar graph has a balanced separator (where no remaining component has more than half the number of vertices) that is the union of two shortest paths?"

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/two-path-separators/PROOF.md) disproves the conjecture and answers the workshop question in the negative. For Question 1 it shows only that the largest $`p`$ is finite. Problem 31 also asks how many shortest paths are needed for graphs without a given minor. That part is not addressed.

## Proof review

Claude wrote the proof. An OpenAI Codex session that did not take part in developing it read all of it on 27 December 2026 at [research commit c06b0c4b](https://github.com/1337isnot1337/solved-conjectures/blob/c06b0c4bd61a7b1a688da14e00f01d55953dc95a/research/two-path-separators/PROOF.md), Git blob `293e82c73f48b066fcbfae939332f7f87c2500c7`, and found no gap in Theorem 1. It checked these points.

- The order in which the subdivision, the number of leaves and the sequence of graphs are chosen, and the limits of the two paths.
- Why a part of the second path that leaves the first one must have length $`\pi`$, and why there is no further such part.
- The sum of angles in Lemma 6 and the region $`T`$ where its two definitions meet.
- Both kinds of second path, the degree argument on the annulus, and the cost of passing around an end of the first path.
- The signs in (6) to (9) and the use of oddness at the end.

The reader suggested three clarifications. They are in the present text, Git blob `b1c8e11fb900193101eacbb6946b030c53b43c09`. Lemma 8(a) gives the length of one curve exactly, Lemma 8(c) says how the leaves are drawn, and Section 6 covers a point seen exactly opposite the first path. The argument is unchanged. The same reader then read the three additions and confirmed that they match the suggestions. The reader did not search for earlier work and did not check the quoted statements of other papers.

There is no Lean proof and no external refereeing.

## Numerical checks

The proof does not depend on computation. Two short programs were used to look for mistakes in signs and constants.

- For $`f=x_1x_2x_3+\frac15(x_1^5+x_2^5+x_3^5)`$ the part of $`\psi_r`$ of frequencies 3 and 5 had amplitude above 0.015 at each of 3003 sampled points $`r`$. This agrees with Lemma 1.
- The expansion in Lemma 9 and formula (6) agreed with direct computation at 20,000 random configurations near a point and its antipode. The inequality $`e\ge c_1\rho\varphi^2`$ in the proof of Lemma 6 held with $`c_1=0.1`$ for 200,000 random triangles.

## Results used

- The planar three-path theorem of Thorup (Journal of the ACM, 2004) is quoted only for comparison.
- Corollary 2 uses Theorem 2 of Diot and Gavoille, that the class is closed under minors, and the grid theorem of Robertson and Seymour.
- Lemma 5 uses Janiszewski’s theorem on compact sets that do not separate the sphere.

## Earlier work

Searches on 27 December 2026 covered arXiv, Crossref, DataCite, HAL, theses.fr, the papers that Semantic Scholar lists as citing Abraham and Gavoille or Diot and Gavoille, general web search, several public proof collections, and both branches and the issues of this repository. None of them gave an answer to the question. OpenAlex was not available because of its rate limit.

- [Diot and Gavoille, 2009 note](https://hal.science/hal-00408228) and the 2011 thesis call the question open. They prove that several classes of planar graphs are 2-path separable.
- [A 2026 paper on geodesic treewidth](https://arxiv.org/abs/2607.02098) studies a different parameter.
- [A December 2026 paper on path separators for minor-free graphs](https://arxiv.org/abs/2612.36862) states only the bound with two thirds for two paths in planar graphs.

A result that uses other words for the same question could have been missed.
