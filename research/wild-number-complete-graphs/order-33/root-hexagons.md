# Tight hexagons through a prescribed root

In a one-factorization of $`K_{34}`$, fix a vertex $`z`$. Two colours form a **tight pair** if their union consists of seven alternating squares and one hexagon. On the 33 colours form a graph $`G_z`$, retaining just the tight pairs whose hexagon contains $`z`$.

**Theorem.** Each edge of $`G_z`$ has at most **four common neighbours**, and four is attained. The graph has at most **272 edges**. For the total number $`T`$ of tight pairs, the total number $`S`$ of alternating squares and the [rooted triple counts](README.md#two-bounds-for-the-winning-fraction) $`m,n_2`$, we have

```math
 2T+3m+n_2\le2128,\qquad 2S+3m+n_2\le8464.
```

For instance, $`m\ge471`$ implies $`T\le357`$ and $`S\le3525`$, improving the [uniform bounds](dense-pairs.md) at these roots. At $`m=528`$ the bounds become 272 and 3440. The graph separates the two tight types in the [rooted cycle calculation](cycles.py). These inequalities do not require the frame estimates or establish a new range of winning partitions.

## A common neighbour is determined by one of four choices

Write $`a(x)`$ for the mate of $`x`$ in colour $`a`$ and $`X_{ab}`$ for the hexagon of a tight pair. Fix an edge $`ab`$ of $`G_z`$ and a common neighbour $`c`$. The [intersection theorem](../WildTightInteraction.lean) for $`X_{ab},X_{ac},X_{bc}`$ gives pairwise intersection sizes $`6-2i`$ and triple intersection size $`6-3i`$ for the same nonnegative integer $`i`$. All three contain $`z`$, so $`i\le1`$.

* If $`c(z)\in X_{ab}`$, it avoids $`z,a(z),b(z)`$. Only three points remain and the edge from $`z`$ to any one of them determines its colour.
* Otherwise $`i=1`$, since for $`i=0`$ the hexagons coincide and all three matchings preserve their common vertex set. Each colour preserves the four-point intersection of the two hexagons carrying it. It therefore has an edge inside the [common three points](../WildNearTriangle.lean), since at most one of those points can be matched to the fourth. The three edges are different and form a triangle. The $`c`$-edge avoids $`z`$, so its ends must be $`a(z),b(z)`$. Its colour is forced.

## From triangles to edges

The book theorem of Edwards and independently Khadžiivanov and Nikiforov gives the edge bound, since $`4\lt33/6`$. See [Conlon, Fox and Sudakov, p. 2](https://www.its.caltech.edu/~dconlon/books-vs-triangles.pdf#page=2). Here is the direct count used in [the Lean proof](../WildRootBook.lean).

For adjacent $`x,y`$ put $`l_{xy}=d_x+d_y-33`$ and let $`c_{xy}`$ count common neighbours. Inclusion-exclusion gives $`l_{xy}\le c_{xy}\le4`$. Consequently

```math
 4l_{xy}\le c_{xy}(l_{xy}+3),
```

since $`(4-c_{xy})l_{xy}\le(4-c_{xy})c_{xy}\le3c_{xy}`$ for integral $`c_{xy}\ge0`$. In a triangle the three degrees sum to at most $`33+3\cdot4=45`$ by counting the union of the three neighbourhoods and their pairwise intersections. Thus the three terms $`l_{xy}+3`$ sum to at most zero. Sum the displayed inequality over ordered edges and group the right side by oriented triangles. Dividing by four gives

```math
 0\ge\sum_x(2d_x^2-33d_x)\ge 33\sum_x d_x-33\cdot544.
```

The last inequality uses $`(d_x-16)(d_x-17)\ge0`$ for integer degrees. Hence at most 272 unordered edges occur.

If $`R`$ counts squares through $`z`$, then $`T\le e(G_z)+R`$. Now use [the histogram identity](../WildSupportSquares.lean) $`2R+n_2=3(528-m)`$ and [the square bound](../WildTightSquares.lean) $`S\le3168+T`$ to obtain both inequalities in the theorem.

## An edge with four common neighbours

In [the example](../WildRootHexagonExample.lean), colours 0 and 1 alternate around the hexagon on vertices 0 through 5 and on seven squares elsewhere. At root 0 the edge between these two colours has common neighbours 2, 3, 4 and 5. Their mates of 0 are 2, 4, 14 and 3 respectively. Colour 4 pairs 1 with 5, realizing the forced external case. There are just nine tight pairs in this example, all through 0 on a hexagon. This example only attains the bound on common neighbours.

## A root with all 528 triples distinct

The upper endpoint for the number of distinct triples also occurs. Take the cyclic factorization on $`\mathbb Z/33\mathbb Z`$ and a point at infinity. Colour $`a`$ pairs infinity with $`a`$ and pairs each other $`x`$ with $`2a-x`$. Swap the two colours around the cycle containing 0, first for the pair $`(0,3)`$ and then for $`(1,22)`$. The first cycle consists of infinity and the multiples of three. The second consists of the finite points congruent to 0 or 2 modulo three.

At root 11 the [second example](../WildRootHexagonExample.lean) checks that the two walks of length two in opposite colour orders end at different points for every pair. Hence $`R=0`$, and $`528-m\le R`$ gives $`m=528`$. This verifies that the support hypothesis is attainable. It makes no claim of equality in either inequality.

## Reproduction and sources

From the repository's `lean/` directory, with the pinned Mathlib built, run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_root_hexagons.sh
python3 -B ../research/wild-number-complete-graphs/order-33/root_hexagons.py
```

The [script](../verify_root_hexagons.sh) compiles 35 modules with warnings fatal, checks two statements and nine axiom lists, then runs `leanchecker`. [WildRootHexagons](../WildRootHexagons.lean) proves the root and support bounds. The example checks a full one-factorization in the kernel, using commutation at a point to detect squares. The [independent Python check](root_hexagons.py) decodes the same certificate, rebuilds its first six matchings, traces all 528 alternating cycle decompositions and checks the conclusions at all 34 roots. It also constructs the second example by walking the two cycles and directly counts the distinct triples at 11.

This extends the [order-33 work](audit.md#earlier-work) on [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). It reuses the tight-pair geometry and the packed matching construction from [#3979](https://github.com/1337isnot1337/solved-conjectures/pull/3979) and [WildExchangeExample](../WildExchangeExample.lean). The [earlier work](audit.md#earlier-work) records the contributions of @aadrianvv, Cinna Davis, Krystian Boruszewski and @joint_wild. Clear1nsight used OpenAI Codex for this extension.

A bounded search on 1 January 2027 checked both repository branches, issues and PRs, the [source paper](https://arxiv.org/abs/2610.22142), [Boruszewski's project](https://github.com/NOELOO6/wild-number), GitHub code by source identifier, DataCite and Hexagon. The [large odd multiple result](https://github.com/rainwangphy/aftd/blob/9994e8dfdc93e241cd0943a2faf9c399d8f4b684/lean/AFTD/Kb/Tcs/WildNumberCompleteGraphLargeOddMultipleThreeEq.lean) assumes $`n=3q`$ with $`q\ge100001`$. I found no previous rooted book bound for these factorizations or full resolution at orders 33 and 34.
