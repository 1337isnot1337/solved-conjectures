# The first factor in the Planar Graph Product Structure Theorem

Claude and Cinna Davis · 27 December 2026

The Planar Graph Product Structure Theorem says that every planar graph $`G`$ is contained in a strong product $`H\boxtimes P\boxtimes K_3`$, where $`H`$ is a planar graph of treewidth at most $`3`$ and $`P`$ is a path. [Kevin Hendrey and David Wood](https://arxiv.org/abs/2502.01927) showed in 2025 that $`P`$ can be short, and asked how small $`H`$ can be. The path $`P`$ divides $`G`$ into layers, so $`H`$ cannot be much smaller than the largest layer. The path-partition-width $`\mathrm{ppw}(G)`$ measures how small the largest layer can be.

> **[Conjecture 27](https://arxiv.org/pdf/2502.01927#page=18).** There is an integer $`c\ge1`$ such that for any integers $`n,k,b\ge1`$ with $`n\le kb`$, every $`n`$-vertex planar graph $`G`$ with treewidth at most $`k`$ and path-partition-width at most $`b`$ is contained in $`H\boxtimes P\boxtimes K_c`$ for some planar graph $`H`$ with treewidth at most $`3`$ and $`|V(H)|\le b`$ and some path $`P`$ with $`|V(P)|\le k`$.

**The conjecture is false, even for trees $`G`$.** For every $`c`$ and arbitrarily large $`b`$ there is a tree $`G`$ with path-partition-width at most $`b`$ such that every planar graph $`H`$ with $`G`$ contained in $`H\boxtimes P\boxtimes K_c`$ has at least

```math
\frac{b\log_2b}{504\,c^2}
```

vertices. This holds for paths $`P`$ of any length and without a condition on the treewidth of $`H`$.

## Idea

1. Take $`m`$ small trees with $`b=4^m`$ vertices each and join their roots by a path. The $`i`$-th tree has $`2^i`$ hubs, and each hub has about $`b/2^i`$ leaves. Every small tree is one layer.
2. A small tree has diameter at most $`4`$, so it meets only a few layers of the product. Its $`2^i`$ hubs therefore need of the order of $`2^i`$ different vertices of $`H`$, each of degree of the order of $`b/2^i`$.
3. This holds for all $`m`$ scales in the same graph $`H`$. Each scale adds of the order of $`b`$ to the sum of the degrees. So $`H`$ has at least of the order of $`b\log b`$ edges, but a planar graph with $`b`$ vertices has fewer than $`3b`$.

## Proof and review

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/product-structure-size-of-h/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/product-structure-size-of-h/REVIEW.md).
- [Exact checks of the tree and the constants](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/product-structure-size-of-h/check.py). The proof does not depend on them.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3763) with Claude Opus 5.6.

**Lean status:** full. The theorem and the disproof of the conjecture are [formalized in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3567).
