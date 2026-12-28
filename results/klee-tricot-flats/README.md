# Tiles with small normal cones need not contain large flats

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

A round cylinder can be cut into bounded pieces inside a tiling of space without creating a single corner. This disproves the "at most" version of a [conjecture of Victor Klee and Claude Tricot from 1987](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0277/LOG_0026.pdf) (Math. Ann. 277, p. 324).

**This is not the printed sentence.** The paper prints that each tile contains a flat of codimension $`\geqq s`$. That statement is trivially true, because a single point is such a flat. We read the inequality as a misprint for $`\leqq s`$, and the result is about this version only. The two cases that the authors call known give codimension at most $`s`$. The correction is our inference, and we know of no published erratum.

Here a tiling is a covering of a space by closed convex sets with nonempty, pairwise disjoint interiors. At a boundary point $`p`$ of a tile $`C`$, let $`\mathrm{supp}_pC`$ be the cone of all linear functionals whose maximum on $`C`$ is attained at $`p`$. It has dimension 1 at a smooth point, 2 on an edge of a cube in $`\mathbb R^3`$, and 3 at a corner. Klee and Tricot proved that a countable tiling with only smooth points consists of parallel slabs. With "at least" corrected to "at most", their conjecture for general $`s`$ is this:

> If all cones $`\mathrm{supp}_pC`$ in a countable tiling of a complete metric linear space $`X`$ have dimension at most $`s`$, then each tile contains a flat of codimension at most $`s`$.

For $`s=2`$ and $`X=\mathbb R^3`$ this says that in a tiling without corners every tile contains a line.

**The "at most" version is false for every $`s\ge2`$.** It holds exactly when $`s=1`$ or when $`X`$ has at most $`s`$ linearly independent continuous linear functionals. In particular it fails for every $`s\ge2`$ in $`\mathbb R^d`$ with $`d\gt s`$ and in every infinite-dimensional Banach space.

## The counterexample in three dimensions

1. Take a round disc $`G`$ in the plane and fill the rest of the plane with countably many squares. The squares get smaller and smaller towards the disc. (Klee and Tricot mention this step themselves.)
2. Multiply everything by a line. This gives square columns and one round column.
3. Cut only the round column, by the horizontal planes at integer heights. The pieces $`G\times[n,n+1]`$ are bounded, so they contain no line.

The square columns have edges but no corners. A piece of the round column has two circular rims, and there the cone has dimension 2. It has no corner, because the disc is smooth.

Repeating the idea in higher dimensions makes the gap grow. For every $`s\ge2`$ there is a countable tiling of $`\mathbb R^{s(s+1)/2}`$ in which all cones have dimension at most $`s`$ and some tiles are bounded. The "at most" version would allow bounded tiles only up to dimension $`s`$.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/klee-tricot-flats/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/klee-tricot-flats/REVIEW.md).

**Scope.** The "at most" version is true for locally finite tilings of $`\mathbb R^d`$, as they note. In the counterexample infinitely many squares accumulate at the disc. It stays open whether some weaker bound holds, for example whether every tile contains a flat of codimension at most 3 when $`s=2`$.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3753) with Claude Opus 5.6.

**Lean status:** full. Every numbered result is [proved in Lean](FORMALIZATION.md), including the case $`s=1`$. The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3453).
