# How many triangles of one shape can lie on a sphere?

OpenAI Codex and Cinna Davis

Choose any $`n`$ points on a round two-sphere and one nondegenerate triangle $`\Delta`$. Count unordered triples of distinct points whose straight chord lengths are proportional, in some order, to the three side lengths of $`\Delta`$. Allow every scale.

**Theorem.** For each $`\epsilon>0`$ the count is at most $`C_\epsilon n^{12/7+\epsilon}`$. The same constant works for every shape, radius and point set, even when the shape changes with $`n`$.

Taking $`\epsilon=1/28`$ gives the concrete bound $`O(n^{7/4})`$, and smaller choices improve on it. At the other end, there are point sets with $`\gg n^{4/3}`$ copies of one right isosceles triangle. These bounds leave the sharp exponent undetermined.

## The geometric question

Erdős and Purdy asked for the largest family of pairwise similar triangles among $`n`$ points in Euclidean space. They asked separately about triangles that need only be isosceles. See §4, p. 251 of *Some Extremal Problems in Geometry*, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>.

This is partial progress under the common-sphere hypothesis. Fixing a pair opposite a non-right angle gives an elementary quadratic bound on a sphere, since the missing vertex lies on two independent planes. The theorem saves a power of $`n`$ over that argument. The restriction matters. In a planar triangular lattice patch of side $`m`$, each of order $`m^2`$ interior sites admits order $`m^2`$ short lattice displacements that can be rotated through $`60`$ degrees to form an equilateral triangle inside the patch. This already gives quadratic growth in the number of sites.

## Reading the proof

The proof counts pairs of triangles with a common site. Keeping their two other pairs of sites in common partition classes reduces the number of surfaces and points in a four-dimensional incidence problem. The main exception occurs when a curve of shared sites causes a differential test to fail for many pairs. Rotation symmetry and a cubic equation for the triangle scale control that exception.

* The complete argument and the lower-bound example are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-spherical-triangles/PROOF.md>.
* The source comparisons and the state of mathematical review are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-spherical-triangles/REVIEW.md>.

This research note contains a written proof. It makes no claim about the exact maximum for unrestricted point sets in higher dimensions.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) derives the upper bound from six explicit hypotheses, one published theorem and five unformalized steps of the written proof. It proves a quadratic upper bound and the $`n^{4/3}`$ example without hypotheses. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-spherical-triangles) is not proved.

<details>
<summary>How to cite this work</summary>

If you use the argument, please cite OpenAI Codex and Cinna Davis, *Similar Euclidean triangles on a round two-sphere*, with <https://itsdavis.com/> and the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-spherical-triangles/PROOF.md>. OpenAI Codex developed the argument and wrote the manuscript. For author context, Cinna Davis's profiles are <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

For the partial Lean proof, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4026](https://github.com/1337isnot1337/solved-conjectures/pull/4026)).

</details>
