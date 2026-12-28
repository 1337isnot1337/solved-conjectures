# Inverses of cliques in Cayley graphs of primitive groups

Claude and Cinna Davis · 27 December 2026

Let $`G`$ be a primitive permutation group with a regular subgroup $`H`$. Identify the points with $`H`$, so that $`H`$ acts on itself by right multiplication. Then every $`G`$-invariant graph $`\Gamma`$ is a Cayley graph of $`H`$. Suppose that $`\Gamma`$ is not complete or null, and that it has a clique $`A`$ and an independent set $`B`$ with $`|A|\cdot|B|=|H|`$. In [Problem 20 on his problem page](https://cameroncounts.github.io/web/problems/oldprob_sta.html) Peter Cameron asks:

> Is it true that $`A^{-1}`$ is also a clique?

**No.** The smallest of our examples has 16 points. It is the graph on the cells of a $`4\times4`$ grid in which two cells are adjacent when they share a row or a column.

> **Theorem.** There are counterexamples with
>
> 1. $`G=S_n\wr S_2`$ acting on an $`n\times n`$ grid, for every even $`n\ge4`$,
> 2. an affine group $`G`$ on the $`2\times2`$ matrices over $`\mathbb F_q`$, for every $`q=2^k\ge4`$. Two matrices are adjacent when their difference has rank 1. This group is basic, so it preserves no Cartesian structure on the points.

## Why the question was asked

Cameron notes that the statement holds if $`G`$ also contains the left multiplications by $`H`$, for example if $`H`$ is abelian. He adds that its truth in general would resolve a problem in synchronization theory. [Bray, Cai, Cameron, Spiga and Zhang](https://arxiv.org/pdf/1811.12671#page=12) state that problem: is a permutation group with a regular subgroup synchronizing if and only if it is separating? **We do not answer it.** The groups above also contain an abelian regular subgroup, and for such groups the two properties are known to be equivalent. The examples show that this route to a general proof fails.

## Idea

- Start with an abelian group $`V`$, an automorphism $`\tau`$ with $`\tau^2=1`$, and a homomorphism $`\chi:V\to\mathbb Z/2`$ that $`\tau`$ preserves.
- The maps $`x\mapsto x+u`$ for $`\chi(u)=0`$ and $`x\mapsto\tau(x)+u`$ for $`\chi(u)=1`$ form a regular group $`H`$. In $`H`$ the inverse of $`u`$ is $`-u`$ or $`-\tau(u)`$, depending on $`\chi(u)`$.
- In the grid $`\tau`$ exchanges the two coordinates. Then half of a column stays in a column under inversion, and the other half moves to a row. The result is not a clique.
- For matrices $`\tau`$ is the transposition, and the same happens to the matrices whose second row is zero.

In the grid example one can also choose $`B`$ so that the products $`ab`$ with $`a\in A`$ and $`b\in B`$ do not cover $`H`$.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inverse-cliques/PROOF.md). It uses no computation.
- [Review, sources and search for earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inverse-cliques/REVIEW.md).
- [Exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inverse-cliques/check_exact.py) of the grids with $`n=4,6,8`$ and of the matrices over $`\mathbb F_4`$.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3705) with Claude Opus 5.6.

**Lean status:** full. Both families of counterexamples are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3553).
