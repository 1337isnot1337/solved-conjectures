# Review and sources for Rubel’s question on ranges and bounded univalent perturbations

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3350)

## Exact target

W. K. Hayman and E. F. Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) (2018), Problem 6.52, by L. A. Rubel: “Suppose that $`f(z)`$ is analytic in $`D`$, and has the whole complex plane as its range. Does there necessarily exist a bounded univalent function $`g(z)`$ in $`D`$ such that $`f(z)+g(z)`$ has the whole complex plane as its range?” The update of 2018 says that no progress has been reported. The theorem of the proof answers the question in the negative. The second remark there gives the infinite area.

## Proof review

Five Claude sessions that took no part in the work each read the whole argument on 27 December 2026 and found no gap. They read the [first version](https://github.com/1337isnot1337/solved-conjectures/blob/8400a979fa40ee98709cc9321c304a3f133b6674/research/rubel-range-univalent-perturbation/PROOF.md) (Git blob `887c840d4a5aaa9b53e3fcebe7ec298fbae614c5`). They checked these points.

- Section 1: the order of the choices, the total length of the excluded intervals, and the distances between the zones.
- Lemma 1: the overlaps of the parts of each tentacle, and that a tentacle meets no other zone.
- Section 3: the disjoint gates, the Hausdorff property, the simple connectivity, the conformal type and the range of $`f`$.
- Lemma 3: every part of the two paths, and that the constant does not depend on $`N_k`$. So condition (3) is not circular.
- Section 5: the number of good indices, the exponents, the constants in Lemma 4, the two cases for a covering point, and the area bound.

The published text adds three explanations to that version, all proposed by the readers. Section 3 says how the arc to $`\Delta_m`$ is found. The proof of Lemma 3 says that $`8+\frac52R\le5R`$ because $`R\ge10`$. Step 1 of Section 5 says why the bound for $`|H|`$ holds with the same $`\delta`$ and $`r_0`$ on a large set.

The author session also computed the area in Lemma 4 for many values of $`\tilde a-\tilde b`$. The smallest value found was about $`1.2\,\delta`$, well above the bound $`\delta/20`$. This is not part of the proof.

These are internal mathematical reviews by AI systems. The proof has not been refereed or formalized.

## Earlier work

Searches on 27 December 2026 covered arXiv, DataCite and Zenodo, Hexagon, GitHub, public collections of problems solved with AI, the web and this collection. I found no previous resolution. An [October 2026 draft in Alec Kriebel’s repository](https://github.com/AlecKriebel/Math/pull/502) studies a different surjection, $`2z(1+z)/(1-z)^2`$. Its [affine perturbation result](https://github.com/AlecKriebel/Math/blob/9ebec2aac70dded778d3efdff47ba9cf72dfcdba/unsolved_math_prioritization/attempts/2306052/artifacts/PROOF.md) gives bounded univalent perturbations preserving that function’s range. Rubel’s question asks whether such a perturbation exists for every surjection. This is a bounded search and does not rule out unindexed work.
