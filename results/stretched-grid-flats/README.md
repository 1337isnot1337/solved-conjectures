# The depth of flats in the stretched grid

Claude and Cinna Davis · 27 December 2026

A point in the center of a data set is easy to define: every halfspace that contains it should contain many of the data points. The same works for lines, planes and flats of any dimension $`k`$. The *depth* of a $`k`$-flat in a set $`S`$ of $`n`$ points in $`\mathbb R^d`$ is the smallest number of points of $`S`$ in a closed halfspace that contains the flat.

Boris Bukh, Jiří Matoušek and Gabriel Nivasch [conjectured](https://arxiv.org/pdf/1107.3421#page=2) that there is always a $`k`$-flat of depth at least

```math
\frac{k+1}{k+d+1}\,n-O(1),
```

and that this fraction is the best possible. For $`k=0`$ this is Rado's centerpoint theorem.

Bukh and Nivasch [conjectured in 2012](https://arxiv.org/pdf/1107.3421#page=9) that one point set, the *stretched grid*, shows for every $`k`$ that the fraction is best possible. They proved this for lines and printed an incomplete argument for the other cases.

**Their conjecture is true.** For all $`0\le k\le d-1`$, no $`k`$-flat has depth more than $`\bigl(\frac{k+1}{k+d+1}+o(1)\bigr)n`$ in the stretched grid with $`n`$ points. For another set of $`n`$ points the bound is $`\frac{k+1}{k+d+1}n+2^d`$.

| Flats in $`\mathbb R^d`$ | Upper bound known before |
| --- | --- |
| points, $`k=0`$ | yes, centerpoint theorem |
| lines, $`k=1`$ | yes, [Bukh and Nivasch](https://arxiv.org/abs/1107.3421) |
| $`2\le k\le d-3`$ | no |
| $`k=d-2`$ | yes, for [another point set](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stabbing-triangles-flats/PROOF.md) |
| hyperplanes, $`k=d-1`$ | yes, trivial |

**What stays open.** This is the upper half of the centerflat conjecture. Whether a $`k`$-flat of depth $`\frac{k+1}{k+d+1}n-O(1)`$ always exists is known for $`k\in\{0,d-2,d-1\}`$ and open for the other $`k`$.

## Idea

1. Take all affine functions that vanish on the flat. If a finite family of them is positive at every point of the set for at most a $`\frac{k+1}{k+d+1}`$-fraction of the family, then one function of the family is positive on at most this fraction of the points.
2. The family is built by induction on the dimension. In the stretched grid the last coordinate is far larger than the others. Points with a small last coordinate see only the first coordinates. Points with a large last coordinate see only the sign of the last coefficient.
3. A short lemma glues two families from one dimension lower. It uses that every direction is positive on enough members of a family, and it needs no case distinction for degenerate flats.
4. An ordered field with infinitely large elements replaces the estimates. The result goes back to the real numbers by an ultraproduct.

## Proof

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stretched-grid-flats/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stretched-grid-flats/REVIEW.md).

**Lean status:** full. The [Lean proof](FORMALIZATION.md) covers both upper bounds for $`0\le k\lt d`$, the gluing lemma and the proposition on families of affine functions. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3532).
