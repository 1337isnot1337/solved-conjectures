# The sharp triangle area ratio of Erdős, Purdy and Straus

OpenAI Codex and Cinna Davis · 26 December 2026

**Among $`n\ge6`$ distinct points in the plane, not all on one line, the largest triangle has area at least $`\lfloor(n-1)/2\rfloor`$ times the smallest positive triangle area.** Collinear triples are allowed. Two parallel rows of equally spaced points, with the same spacing and sizes differing by at most one, attain the bound for every $`n`$.

For example, with eleven or twelve points the factor is five. Six consecutive integer points on one line and five or six on a parallel line give positive areas proportional to the gaps $`1,2,3,4,5`$. No arrangement can bring the largest and smallest positive areas closer in ratio.

## Which cases does this cover?

Erdős, Purdy and Straus gave the two rows and conjectured the formula for all $`n>5`$ immediately after (1.1) on p. 45 of *On a problem in combinatorial geometry* (1982), <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=1>. Their Theorem 2.1 proves it for $`n>37`$, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=2>.

The six-point case follows from elementary triangulation and the classical bound of Sas. The seven-point proof by lacon909-afk also settles eight by deletion, <https://github.com/lacon909-afk/seven-point-triangle-area-ratio/blob/44e1d4ac4c30813fac7acb0c6916622ab2e7b3a8/SevenPointAreaRatio.tex>. Ryan O’Keeffe announced the sharp result at nine and ten, <https://doi.org/10.5281/zenodo.25361715>. Our proof includes these cases and covers the remaining range **11 through 37**, including configurations with extra points on the sides of the convex hull.

## Which sets attain the minimum?

Write $`k=\lfloor(n-1)/2\rfloor`$ for $`n\ge6`$. Up to invertible affine maps, take $`k+1`$ consecutive integer points on $`y=0`$ and the other points on $`y=1`$, with consecutive gaps at least one and span at most $`k`$. For even $`n`$ both rows have unit spacing. For odd $`n`$ the gaps on the shorter row determine the affine class up to reversal.

The only other possibilities are a regular hexagon with its center at seven points and the square $`3\times3`$ grid at nine. Erdős, Purdy and Straus described the row spacings and gave both examples on p. 51, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=7>. Their Theorem 2.1 already gives even uniqueness from 38 points on, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=2>. The companion proof *Equality in the triangle area ratio of Erdős, Purdy and Straus* shows that this list is exhaustive for every $`n\ge6`$.

## How the proof works

Triangulate the hull around a largest triangle. Counting the triangles inside and outside separately forces many points onto the boundary. Those points may be concentrated on a few straight sides. We bound the number of intervals on a side by the area of a strip next to it whose interior contains no points of the set. At a corner, the two adjacent interval counts give a lower bound on the area of the triangle formed by the full sides.

A cube-root inequality in Dawid Trela’s proof of Proposition 4.1, <https://arxiv.org/pdf/2611.33233#page=6>, limits how large these corner triangles can be together. Combining the bounds leaves a pentagon. The last case has seven points and two sides carrying three points apiece.

## Proof and checks

* Written proof with the geometric inequalities and all small cases, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-straus-areas/PROOF.md>
* Classification of all sets attaining the bound, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-straus-areas/EQUALITY.md>
* Sources, checks on the argument and scope of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-straus-areas/REVIEW.md>

OpenAI Codex developed the argument combining the boundary counts with the corner areas and wrote the proof. The proof is unrefereed. It uses no computer enumeration. Lean verifies only part of it, as described below.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the upper bound for every $`n\ge3`$. It proves the sharp bound and classifies equality for six points and for sets of $`n\ge6`$ points with at least $`\lfloor(n-1)/2\rfloor+1`$ on one line. Both general theorems still depend on `OddGeneralPosition`, an unproved statement about sets of odd cardinality. The written proofs also have separate formalization goals, each a statement with a proof placeholder.

[erdos-purdy-straus-triangle-area-ratio](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-straus-triangle-area-ratio) · [erdos-purdy-straus-equality](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-straus-equality)

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The sharp triangle area ratio of Erdős, Purdy and Straus*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-purdy-straus-areas>. Please credit the conjecture, construction and large-order theorem to Erdős, Purdy and Straus, and credit the specific earlier results used. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
