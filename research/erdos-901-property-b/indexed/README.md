# Indexed constructions for Property B and asymmetric lists

OpenAI Codex and Cinna Davis, 26 December 2026

A list of edges is **indexed** here if a deterministic algorithm computes a table from the parameters and then decodes an arbitrary edge from its record number and that table. The input never includes a coloring. Each record counts toward the bound, even if another record gives the same edge. All the constructions below use polynomially many stored bits and polynomial bit cost per query. We measure the time to construct the tables separately.

## Two colors and half-sets

[A construction for Property B with polynomial-time access to each edge](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/EXPLICIT.md) gives the following two guarantees for sufficiently large $`k`$. In the first, every two-coloring has a monochromatic edge. In the second, every set of at least half the vertices contains an edge. All edges have size $`k`$.

| Number of vertices | Records for two colors | Records for half-sets |
| --- | --- | --- |
| $`\Theta(k^2)`$ | $`2^k k^{5+o(1)}`$ | $`2^k k^{6+o(1)}`$ |
| $`\Theta_\varepsilon(k^2/\log k)`$ | $`2^k k^{5+\varepsilon}`$ | $`2^k k^{6+\varepsilon}`$ |

The second row holds for each fixed $`\varepsilon>0`$. Setup takes $`2^{O_\varepsilon(k/\log k)}`$ bit operations. [Trading record count for preprocessing time](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/PREPROCESSING.md) gives explicit intermediate choices. For instance, $`2^{k^{16/17+o(1)}}`$ setup gives record exponents $`90/17`$ and $`106/17`$ in place of 5 and 6 on $`\Theta(k^2)`$ vertices.

Dev D. Goyal proved polynomial overhead and polynomial access after preprocessing in Theorems 1 and 3 of <https://doi.org/10.5281/zenodo.25143688>, with record exponents $`7+o(1)`$ and $`8+o(1)`$. His Theorem 4 gives exponent $`28/3+o(1)`$ for half-sets on $`\Theta(k^2)`$ vertices and $`28/3+\varepsilon`$ at the smaller order. We group whole columns and estimate the variance in choosing tables. The resulting bounds reduce the powers of $`k`$. Goyal's Theorem 2 gives a different guarantee, with zero setup and $`2^{k+O((\log k)^2)}`$ records. All the bounds here require setup.

## Unequal lists on one palette

For list lengths $`a,b`$ put $`K=\max(a,b)`$. For each rational $`0\lt z\lt1`$ we construct two families $`A,B`$ on the same palette. Every red-blue coloring of the palette has an all-red member of $`A`$ or an all-blue member of $`B`$. Equivalently, the lists on the two sides of the corresponding complete bipartite graph admit no proper list coloring. For each fixed $`\gamma>0`$ we achieve

```math
 |A|z^a,\quad |B|(1-z)^b \ \le K^{O_\gamma(1)}
 \qquad\text{on}\qquad
 \Theta_\gamma\!\left(a+b+\frac{ab}{\log K}\right)
 \quad\text{colors}.
```

The palette order is necessary even without an algorithmic restriction. Setup takes $`2^{O_\gamma(K^\gamma)}`$ bit operations plus polynomial work in $`K`$ and the input length. All bounds are uniform in $`z`$ and the ratio of the list lengths. At $`a=b=k`$ the underlying single-density construction also gives a half-set cover with $`2^k k^{O_\gamma(1)}`$ records on $`\Theta(k^2/\log k)`$ points.

[Indexed list obstructions on a common palette of optimal order](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/COMMON-PALETTE.md) proves the equal-length result and constructs the basic cover. [Unequal list lengths and covers on a prescribed palette](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/UNEQUAL.md) controls the loss for an arbitrary prescribed palette and proves the displayed bounds. [More than two classes on the same palette](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/MANY.md) extends this to $`q`$ labels, with each point receiving exactly $`t`$ of them. The palette order for polynomially bounded $`q`$ and equal rank $`k`$ is $`k+(q-t)k^2/(t\log k)`$. The extremes $`t=1`$ and $`t=q-1`$ include noncolorable hypergraphs and list assignments on complete multipartite graphs.

## Scope

Erdős and Lovász, p. 610 of <https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2>, ask about the unrestricted number of edges. The classical random upper bound $`O(k^2 2^k)`$ is smaller than the record counts here. For the connection to list coloring see Erdős, Rubin and Taylor, pp. 128–129 of <https://users.renyi.hu/~p_erdos/1980-07.pdf#page=4>. Neither <https://www.erdosproblems.com/901> nor <https://www.erdosproblems.com/629> is resolved by these constructions.

OpenAI Codex developed the constructions and independently [checked the written arguments](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/indexed/REVIEW.md). These proofs have no Lean verification.
