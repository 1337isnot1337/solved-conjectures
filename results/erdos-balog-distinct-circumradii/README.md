# The minimum number of distinct circumradii

OpenAI Codex and Cinna Davis · 26 December 2026

How few distinct circumradii can $`n`$ points in the plane determine? Assume the points do not all lie on one line or all lie on one circle. Count each radius once, using only noncollinear triples.

**For all sufficiently large $`n`$, the regular $`(n-1)`$-gon with its center is optimal except when $`6\mid n`$.** In that case, start with a regular $`n`$-gon, delete a vertex and add the center. This saves exactly one radius.

## The minimum and all configurations attaining it

Put $`m=n-1=6q+j`$ with $`0\le j\le5`$. Take the center of a regular $`N`$-gon and **any** $`m`$ of its vertices. The table lists the least possible supporting polygon orders for the minimizers. A multiple of a supporting order also works for the same configuration. There are no other minimizers for sufficiently large $`n`$.

| $`j`$ | Vertices omitted, $`N-m`$ | Minimum number of radii |
|---|---|---|
| 0 | 0 | $`3q-1`$ |
| 1 | 0, 1, 2 | $`3q+1`$ |
| 2 | 0, 1 | $`3q+1`$ |
| 3 | 0 | $`3q+1`$ |
| 4 | 0, 2 | $`3q+2`$ |
| 5 | 1 | $`3q+2`$ |

The count depends on which angles the chosen vertices make at the center. More than half the vertices suffice to realize every angular difference. Antipodal vertices and the center are collinear, and vertices a third of a turn apart give the same circumradius with the center as three outer vertices do. The resulting minimum is

```math
\min_{N\ge m}\left(\left\lceil\frac N2\right\rceil-\mathbf 1_{3\mid N}\right).
```

**Structure.** For each fixed $`B>0`$ and all sufficiently large $`n`$ depending on $`B`$, a set with at most $`Bn`$ radii has $`n-1`$ points on a circle and the remaining point at its center, or all but one or two points on a line. Two points off the line must be reflections across it.

**Stability.** For large $`n`$, fewer than $`3m/4-1`$ radii force the center and $`m`$ vertices of a regular polygon of order below $`3m/2`$. In particular, at most $`(1/2+o(1))n`$ radii force all but $`o(n)`$ vertices of the polygon to be present. The proof also gives the exact minimum when we exclude the center with vertices of any single regular polygon. It is attained by selecting vertices from two regular polygons on the same circle with an irrational turn between them and adding the center.

## Which question?

Erdős asks about relaxing general position after defining $`h(n)`$ on p. 3 of *Some problems on elementary geometry* (1975), <https://users.renyi.hu/~p_erdos/1975-41.pdf#page=2>. He explicitly excludes only wholly concyclic sets there. With that condition alone, collinear sets give zero. The two global exclusions above are Balog's formulation, recorded in Brass, Moser and Pach, *Research Problems in Discrete Geometry*, §6.2, Problem 5, p. 273, <https://doi.org/10.1007/0-387-29929-7_7>. Elekes proved linear order of growth, <https://doi.org/10.1556/sscmath.40.2003.1-2.17>.

Individual collinear triples and concyclic quadruples are allowed here. Erdős Problem 831 forbids both, <https://www.erdosproblems.com/831>. Its general-position minimum and the small orders in Balog's problem are outside this result. The proof gives no numerical cutoff.

## Proof and review

* The proof derives the inverse theorem, counts the radii and classifies the extremizers. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-balog-distinct-circumradii/PROOF.md>
* The review checks the source wording, earlier work on distances, the unrestricted unit-circle theorem and the equality cases. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-balog-distinct-circumradii/REVIEW.md>

OpenAI Codex developed the argument and checked it in separate review passes. The proof uses the unrestricted bound from ThVerg’s project for Erdős Problem 104. [Epoch AI](https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-long-trajectory/b68p-seq-e104-whdfr7opnptbfl90/Erdos104.erdos_104/Submission/Spec.lean#L27-L47) had already reported the same $`o(n^2)`$ bound on 10 December 2026. It counts distinct unit circles through at least three points. [Sources for both proofs](REVIEW.md) The circumradius result is a written proof without external refereeing.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the minimum and classifies all minimizers for sufficiently large $`n`$, assuming the subquadratic bound for unit circles from Erdős Problem 104. The polygon counts are unconditional. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-balog-radii-minimum) groups the statements from this paper.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The minimum number of distinct circumradii*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-balog-distinct-circumradii>. Please credit Erdős and Balog for the questions and Elekes for the linear bound. The review identifies the unit-circle proofs and the earlier arguments about distances on a circle. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
