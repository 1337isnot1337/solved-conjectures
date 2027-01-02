# Lean formalization of the triangle counts in even dimensions

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof in [#4027](https://github.com/1337isnot1337/solved-conjectures/pull/4027) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-triangle-shapes/PROOF.md).

Every statement of the theorem in §1 of the [proof](PROOF.md) is proved in Lean, together with the equality cases of §5, the table of §6 and the classification of §10. No published theorem is assumed. The equilateral formulas of Clemen, Dumitrescu and Liu are proved as well. The general statements hold for $`d=2r\ge6`$ and all sufficiently large $`n`$, where the threshold depends only on $`r`$. The exceptional cases and the table concern dimension six.

## Definitions

`triangleCount S scales a b c` counts the unordered noncollinear triples of the finite set `S` whose side lengths are $`ta,tb,tc`$ in some order with $`t`$ in `scales`. The scale may change from triple to triple. Congruence uses the scale set `{1}` and similarity uses `Set.Ioi 0`. Points lie in `EuclideanSpace ℝ (Fin d)`.

`IsClassMaximum d n scales v p` says that $`v`$ is the largest count over all targets $`0\lt a\le b\le c\lt a+b`$ and all sets of $`n`$ points, and that every target reaching $`v`$ is equilateral when `p` holds and nonequilateral when `p` fails.

`rigidScore n u` and `regularScore n u` are the formulas $`R`$ and $`A`$ for the sizes `u`. `balanced r n` is the size vector $`\mathbf b`$. The theorem `balanced_entries` counts its entries: for $`n=2rb+2c+e`$ with $`0\le c\lt r`$ and $`e\le1`$ there are $`r-c-e`$ entries $`2b`$, $`e`$ entries $`2b+1`$ and $`c`$ entries $`2b+2`$.

## The two maxima

`eventual_maxima_in_even_dimensions` gives integers $`C,A,S`$ with these properties.

* $`C`$ and $`A`$ are the maxima of the two scores over all partitions of $`n`$ into $`r`$ parts, and both are reached at $`\mathbf b`$.
* $`C`$ is the congruence maximum and only equilateral triangles reach it.
* $`A`$ is the largest number of equilateral triangles of arbitrary sizes.
* $`S`$ is the similarity maximum. Only equilateral triangles reach it when $`S=A`$, and no equilateral triangle reaches it otherwise.
* $`C\lt S`$, and $`S=A`$ for $`r\ge4`$.
* For $`r=3`$ and every representation $`n=12k+\sigma j`$ with $`0\le j\le6`$ and $`\sigma=\pm1`$, we have $`S>A`$ exactly when $`1\le j\le3`$ and $`k`$ is composite. In that case, with $`m=4k`$ and $`p`$ the least prime factor of $`k`$,

```math
S=m^3+(6+\sigma j)m^2+4\sigma jm+\mathbf1_{j=3}(4-2\sigma)-16p.
```

## The optimal point sets

`extremizers_on_circles` shows that every set reaching the congruence or similarity maximum lies on $`r`$ circles with a common center in mutually perpendicular planes.

`congruent_equilateral_equality` and `similar_equilateral_equality` list all optimal sets for equilateral triangles, the first for any prescribed side length and the second for arbitrary sizes. The circles have equal radii, which the side length determines in the first theorem, and the sizes are $`\mathbf b`$ up to order. On each circle the points outside full squares form one run of at most three consecutive vertices of a square. For arbitrary sizes, $`4f`$ points in full squares must also contain $`\lfloor f/3\rfloor`$ full regular twelve-gons, and when $`f\equiv2\pmod3`$ every point of the run lies in an inscribed equilateral triangle of the set. Both theorems are equivalences. `scores_eq` states separately that $`\mathbf b`$ is the only best size vector up to order.

## The exceptional cases

`exceptional_cases` treats $`n=12k+\sigma j`$ with $`1\le j\le3`$ and $`k`$ composite in dimension six.

* The optimal squared sides are, up to scale, $`2,1+t,1+t`$ with $`t=(1+\cos\alpha)/(1-\cos\alpha)`$ and $`\alpha=2\pi i/(4p)`$. The integer $`i`$ runs over $`1\le i\lt(2p/\pi)\arccos(-1/3)`$ with $`i\ne p`$.
* The number of optimal shapes is $`\lfloor(2p/\pi)\arccos(-1/3)\rfloor-1`$. A shape is recorded by the two ratios of its ordered sides.
* Two optimal point sets are similar exactly when their shapes agree. Similarity is given by a `DilationEquiv` of the whole space, so reflections are allowed.
* The number of optimal point sets up to similarity is the same.

`exceptional_shapes_unbounded` shows that for every bound there are arbitrarily large $`n`$ with at least that many optimal shapes. The proof uses $`k=p^2`$.

## The table of sizes

`minimizers_table` proves the list of minimizing vectors and minimum costs in §6 for all integer deviations. `score_expansion` proves the expansion of the score in powers of $`4k`$. `minimizers_ties` checks the constant terms in the table, the equality of the internal terms for tied vectors and the strict winner for either sign.

## Scope

The thresholds in $`n`$ are not explicit. Odd dimensions and even dimensions below six are not covered, as in the written proof.

[Lean source](../../lean/Conjectures/ErdosPurdyTriangleShapes.lean)
