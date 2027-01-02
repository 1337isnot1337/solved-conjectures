# Lean formalization of strong colorability at fixed partition width

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4042](https://github.com/1337isnot1337/solved-conjectures/pull/4042).

The Lean module proves every theorem of the [main page](README.md), the [local sampling note](LOCAL.md), the [packing note](PACKING.md) and the [palette note](AUDIT.md), with no extra hypothesis. No published theorem is assumed. The strong colorability conjecture, which asks for exactly $2d$ colors at width $2d$, remains open and is not claimed.

[Lean source](../../lean/Conjectures/StrongColorability.lean), with the submodules in the folder `lean/Conjectures/StrongColorability`. All names below are in the namespace `StrongColorability`.

## Definitions

- `Fits k d G part` says that the finite simple graph `G` has maximum degree at most $d$ and that every part has at most $k$ vertices. The partition is a function `part` from the vertices to a finite index type, and the parts are its preimages. Empty parts and edges inside parts are allowed.
- `joined G part` is the graph `G` with a clique added on every part. Its proper colorings are the strong colorings of `G`. The degree bound refers to `G`, before the cliques are added.
- `F k d` is the largest chromatic number of `joined G part` over all `G` and `part` with `Fits k d G part`. `F_isGreatest` proves that this maximum exists, by a greedy coloring with at most $k+d$ colors. `F_le_iff` proves that `F k d ≤ n` holds exactly when $n$ colors always suffice. The definition uses types in the lowest universe, and `colorable_F` extends the bound to finite vertex types in every universe and arbitrary index types.
- `IsPIT G part T` says that `T` is a partial independent transversal: an independent set with at most one vertex in every part.
- `ball P r v` is the set of vertices within distance $r$ of `v` in the graph `P`, and `prob μ A` is the probability of `A` for independent inputs with the laws `μ j`.

## The value of F

`F_asymptotic` is the main theorem. There is a function $o$ of $k$ alone that tends to $0$, such that for all integers $`1\le d\le k`$

```math
\max\{k,2d\}\le F(k,d)\le(1+o(k))\max\{k,2d\}.
```

`F_bounds` is the same statement with an explicit error. For every $`\rho\gt0`$ there is a $k_0$ such that the upper bound holds with $\rho$ in place of $o(k)$ for all $`k\ge k_0`$ and all $`1\le d\le k`$. `F_le` is the upper bound for all $k$ and $d$ with $`\max\{k,2d\}`$ sufficiently large, without the condition $`d\le k`$.

`lower_example` gives the matching examples for $`d\le k`$. Two parts of $k$ vertices are joined by a complete bipartite graph between $d$ vertices of each. This graph satisfies `Fits k d`, and each of its strong colorings has at least $`\max\{k,2d\}`$ colors.

`F_two_mul` is the case of width $2d$. It proves $`F(2d,d)\ge2d`$ for every $d$ and $`F(2d,d)=2d+o(d)`$. `F_two_mul_eq_iff` says that $`F(2d,d)=2d`$ holds exactly when $2d$ colors always suffice at width $2d$, which is the open conjecture for degree $d$. The small values $`F(k,0)=k`$ and $`F(1,1)=2`$ are `F_zero` and `F_one_one`.

## Local sampling

`local_sampling` is the theorem of the local sampling note. Let $`\epsilon\gt0`$ and $`0\lt\delta\lt1`$. There are integers $s,R,M$ that depend only on $\epsilon$ and $\delta$. Let a finite graph of maximum degree at most $d$ have parts of at least $b$ vertices, with $`b\gt0`$ and $`b\ge(2+\epsilon)d`$. Then there are $M$ random partial independent transversals with these properties.

1. The random inputs are independent, and each sits at a vertex. Whether a vertex is selected depends only on the inputs within distance $R$ of it in the graph with the cliques on the parts.
2. In each of the $M$ distributions, a set of $\ell$ vertices is selected with a probability at most $`(s/b)^\ell`$.
3. The average over the $M$ distributions of the probability that a vertex is selected is exactly $`(1-\delta)/b_i`$, where $b_i$ is the size of its part.

The written theorem takes $b$ to be the smallest part size and asks for $b$ to be large. The Lean theorem holds for every $`b\gt0`$ with the stated inequality.

The intermediate bounds are also proved. `int_rule` is the bound for bounded integer weights, display (1) of the note, and `real_rule` is the bound for arbitrary nonnegative weights, display (3). Both are stated for graphs on `ι × Fin s`, with one part for every index, and for a coloring of the parts in which equal colors are far apart. `color_rule` takes random colors instead. `picked_expectation` is the bound for the sampled graph, display (4), with the factor $`(1-\alpha)(1-\beta)`$ for two separate errors. It assumes the conclusion of `color_rule` for the given rule and a large sample size. `sampled_rule` is the same bound with the rule supplied, no such assumption and the factor $`(1-\alpha)^2`$.

## Packing and the extra palette

`packing` is the theorem of the packing note. Let $`\epsilon\gt0`$ and $`0\lt\eta\lt1`$, let $k$ be sufficiently large in terms of $\epsilon$ and $\eta$, and let $`k\ge(2+\epsilon)d`$. For every graph and partition with `Fits k d G part` there is a set $U$ with at most $\eta k$ vertices in every part and in every neighborhood, and the graph outside $U$ has a strong coloring with at most $`(1-\eta/4)k`$ colors. Parts with fewer than $k$ vertices are covered.

`packing_extra` is the observation at the end of that note: at most $`2\eta k+1`$ further colors complete this to a strong coloring of the whole graph, for the given partition.

`extra_palette` is the refined statement of the palette note. Let $`0\lt\rho\lt1`$ and let $`b=\max\{k,2d\}`$ be sufficiently large. Every graph and partition with `Fits k d G part` has a strong coloring with at most $`(1+\rho)b`$ colors in which every part and every neighborhood has fewer than $\rho b/3$ vertices with a color beyond the first $b$.

## Differences from the written proof

The statements are those of the notes, and the proof follows the same plan with finite replacements for some steps.

- The moves of the local search are made for all parts of one color at once, and the color is random. The notes use continuous random priorities.
- A sample of a part consists of $s$ independent uniform vertices, with repetitions. The notes sample without replacement.
- The weights are rounded at random to a finite grid to make the selection probabilities continuous. The notes add continuous noise.
- The bounded difference inequality has a weaker constant in the exponent.

The fixed point theorem comes from `Conjectures.TreeTreewidthGrids.FixedPoint`, and the finite probability spaces and the general local lemma come from `Conjectures.PropertyBProb`.

## Not covered

The finite diagnostic [check.py](check.py) and its counts are not formalized. The comparisons with the literature in the notes are not mathematical claims of the module.
