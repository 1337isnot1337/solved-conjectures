# Bermond–Thomassen: repairing tournament-completion arcs through a reservoir

**Source update, 29 December 2026.** [Jiangdong Ai and Xiangjie Yi](https://arxiv.org/abs/2612.36586) report the degree threshold $`2k-1`$ for all $`k\ge10^{9000}`$, allowing cycles of any length. Their theorem leaves smaller values of $k$ to separate arguments.

**Status: conditional structural partial.** Direct written self-audit only; no independent review, formalization, or priority claim.

## Finite repair lemma

Let $`D`$ be a finite oriented graph, and suppose its undirected graph $`M`$ of missing pairs is bipartite, with parts $`A,B`$. Let $`Z`$ be a reserved vertex set and form a tournament $`T`$ on $`V(D)\setminus Z`$ by orienting every surviving missing pair from $`A`$ to $`B`$. Suppose every such artificial arc $`u\to v`$ has at least $`L`$ distinct witnesses $`z\in Z`$ with genuine arcs $`u\to z\to v`$. Let $`\mu`$ be the matching number of $`M`$, and suppose $`T`$ has $`t`$ disjoint directed triangles. Then $`D`$ has at least
```math
t-\max\{0,\mu-L\}
```
disjoint directed cycles; each has length three or four.

A directed triangle in $`T`$ contains at most one artificial arc: any two artificial arcs in the triangle would meet, and at their common vertex they would both point out if the vertex is in $`A`$, or both in if it is in $`B`$. The number $`b`$ of altered triangles is at most $`\mu`$, since their artificial pairs are vertex-disjoint. Select $`\min(b,L)`$ altered triangles and repair their artificial arcs greedily, each with a distinct witness in $`Z`$. Each request has at least $`L`$ choices and there are at most $`L`$ requests. Every repaired triangle becomes a genuine directed 4-cycle, and reserves were disjoint from all triangle vertices. Together with the $`t-b`$ unaltered triangles, this gives $`t-\max(0,b-L)`$ cycles, proving the guarantee.

## Exact degree in a growing-order range

Fix constants $`0<p<1`$, $`\beta>0`$, $`\alpha>3/2`$ and $`\rho\ge0`$. Put $`\gamma=2(1-p)/\alpha`$. If
```math
\gamma\gt1,\qquad \rho\lt \gamma-1+p\beta,
```
there is $`c>0`$ such that the following holds for all sufficiently large $`k`$. Let $`D`$ have order $`n\le e^{ck}`$ and minimum out-degree at least $`2k-1`$. Assume $`M`$ is bipartite with the specified parts $`A,B`$, has matching number at most $`\rho k`$, and for every missing pair $`u\in A,v\in B`$ at least $`\beta k`$ vertices of $`D`$ support a genuine path $`u\to z\to v`$. Then $`D`$ has $`k`$ disjoint directed cycles of length three or four. The allowed order grows exponentially, and the degree threshold is the original exact one.

To prove it choose a small constant $`s>0`$ so that $`\gamma-s>1`$, $`p\beta-s>0`$ and $`\rho<\gamma-1+p\beta-2s`$. Use $`t=\lfloor(\gamma-s)k\rfloor`$ and $`L=\lfloor(p\beta-s)k\rfloor`$. Reserve each vertex independently with probability $`p`$, except one fixed vertex kept in the core. For each vertex consider any fixed $`2k-1`$ of its genuine out-neighbors. Their expected retained count is at least $`(1-p)(2k-1)`$. For each missing pair consider a fixed set of $`\lceil\beta k\rceil`$ of its bridge vertices; the expected reserved count is at least $`p(\lceil\beta k\rceil-1)`$. The two targets are respectively $`\alpha t\le 2(1-p)k-\alpha s k`$ and $`L\le p\beta k-sk`$. They lie a positive linear distance below the respective means when $`k`$ is large. Hoeffding's inequality thus bounds each failure probability by $`e^{-c_0k}`$ for a constant $`c_0>0`$ depending only on the parameters. There are at most $`n+n^2`$ constraints, so choosing $`c<c_0/3`$ gives simultaneous success with positive probability.

On such a core, completing preserves at least $`\alpha t`$ genuine original out-neighbors at each core vertex. The tournament theorem gives $`t`$ disjoint directed triangles for large $`k`$. The finite repair lemma applies; its result is at least $`k`$ since $`t\ge k`$ and $`t+L-\mu\ge k`$ for all large $`k`$, by the fixed strict inequalities that absorb rounding. For example, $`p=1/5`$, $`\beta=9/5`$, $`\alpha=151/100`$ and $`\rho=2/5`$ satisfy the two inequalities. This exceeds the coefficient $`1/3`$ from [discarding altered triangles without repairing them](bermond-thomassen-tournament-completion.md), under the additional bipartition and bridge assumptions. No optimality of the repair range is claimed.

## Relation to known work

[Bang-Jensen, Bessy and Thomassé, Theorem 1.3](https://www.lirmm.fr/~bessy/publis/bt.pdf) supply the asymptotic tournament triangle packing, and the sampling uses a standard bounded-independent-variable concentration bound. The matching charge is the preceding completion lemma. A bounded source search did not establish priority for the directed two-edge repair bound and its explicit conditional application. The proof does not construct bridge reservoirs for arbitrary digraphs, does not address failure of bipartiteness of the missing pairs, and does not resolve the full conjecture.
