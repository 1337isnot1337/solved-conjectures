# Complements of bounded-degree graphs are rigid in high dimension

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3433)

Place the vertices of a graph at generic points of $`\mathbb R^d`$ and make every edge a rigid bar. The graph is *generically $`d`$-rigid* if the resulting framework cannot be deformed. Let $`\mathop{\mathrm{rig}}(G)`$ be the largest $`d\le n-1`$ for which the $`n`$-vertex graph $`G`$ is generically $`d`$-rigid. The complete graph has $`\mathop{\mathrm{rig}}(K_n)=n-1`$. How much is lost if a graph $`F`$ of small maximum degree is removed?

| Question | Status here |
| --- | --- |
| Haslegrave, Michaeli and Nixon, [Conjecture 1.7](https://arxiv.org/pdf/2609.05058v1#page=3): if $`\Delta(F)\le D(n)=o(n)`$, then $`\mathop{\mathrm{rig}}(\overline F)=(1-o(1))n`$ uniformly | **Proved** |
| Krivelevich, Lew and Michaeli, [Conjecture 1](https://arxiv.org/pdf/2412.14364v1#page=2): minimum degree at least $`\max\{\frac{n+d}2-1,2d-\frac{d(d+1)}n\}`$ implies generic $`d`$-rigidity | Proved if $`n+d`$ is odd, if $`d\lt\frac7{16}n`$, if $`d\ge\frac{n-1}2`$, and if the minimum degree is at least $`n-5`$. Open for $`n+d`$ even, $`\frac7{16}n\le d\le\frac n2-1`$ and minimum degree exactly $`\frac{n+d}2-1`$ |
| Haslegrave, Michaeli and Nixon, [Conjecture 1.3](https://arxiv.org/pdf/2609.05058v1#page=2): regular graphs of degree at least $`\frac{3n-6}4`$ are rigid in every dimension that the edge count allows | Proved except for degree exactly $`\frac{3n-6}4`$ with $`n\ge18`$ |

The first statement follows from an explicit bound. If $`\Delta(F)\le D`$ with $`D\ge1`$, then

```math
\mathop{\mathrm{rig}}(\overline F)\ge n-1-\max\left(2D,\left\lceil\sqrt{nD+\tfrac14}-\tfrac12\right\rceil\right).
```

For $`D`$-regular graphs $`F`$ with $`n\ge4D-1`$ this is an equality, because Maxwell's edge count gives the same upper bound.

**Earlier special case.** [Xiaojian Zeng’s September manuscript](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-B65-P04/source/manuscript/main.tex#L91-L101) gives the exact rigidity dimension when $`F`$ consists entirely of disjoint triangles and four-cycles. It also uses symmetric products and a dimension count by matrix rank. Our bound allows arbitrary components and growing maximum degree. [Comparison of the hypotheses and methods](REVIEW.md#earlier-special-case)

## Idea of the proof

Put $`k=n-1-d`$. The complement of $`F`$ is generically $`d`$-rigid exactly when the symmetric products $`b_i\odot b_j`$, one for each edge $`ij`$ of $`F`$, are linearly independent for generic vectors $`b_1,\dots,b_n`$ in $`\mathbb R^k`$. A dependence is a nonzero symmetric matrix $`W`$ that is supported on the edges of $`F`$ and satisfies $`B^{\mathsf T}WB=0`$.

For a fixed $`W`$ of rank $`\rho`$ the codimension of the set of such $`B`$ is easy to compute. So it is enough that the matrices of rank $`\rho`$ supported on $`F`$ form a set of at most this dimension. A simple count of entries gives $`D\rho`$ and already proves Conjecture 1.7. The other results need the sharper bound $`D\rho(1-\frac\rho{2n})`$. Its proof looks at the tangent space at a generic matrix $`W`$, splits the vertex set according to the kernel of $`W`$, and estimates a rank from below by a trace.

## Verification

The [proof](PROOF.md) is written and has passed [independent internal reviews](REVIEW.md).

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves Theorem 1, its corollaries and all the lemmas using infinitesimal rigidity at algebraically independent coordinates. The equivalence with rigidity for generic frameworks is outside the formalization.

A [finite check](check_rigidity.py) compares the two dimension counts for all parameters with $`k\le24`$, proves independence for 300 sample graphs, and tests the main inequality on 400 matrices. It does not prove the theorem. From the repository root, with Python 3.10 or later, run

```sh
python3 -I -B results/bounded-degree-complement-rigidity/check_rigidity.py
```

The theorem is used in the proof that [random graphs are rigid in almost every dimension that their number of edges allows](../random-graph-rigidity/README.md).
