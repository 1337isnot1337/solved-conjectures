# The Jünger–Reinelt–Pulleyblank conjecture on connected edge partitions

Claude and Cinna Davis · 27 December 2026

An *s-partition* of a graph divides its edges into connected pieces with $`s`$ edges each. One final piece may be smaller. In 1985 [Jünger, Reinelt and Pulleyblank](https://doi.org/10.1002/jgt.3190090416) proved that every 4-edge-connected graph has an $`s`$-partition for every $`s`$. For 3-edge-connected graphs they proved it for $`s\le4`$. The [conjecture](https://arxiv.org/pdf/2612.40746v1#page=1) attributed to them says that 3-edge-connected graphs also have $`s`$-partitions for every $`s`$.

**The conjecture is false.** For every $`s\ge53868`$ there is a simple 3-connected cubic graph with $`267s`$ edges that cannot be divided into connected pieces with $`s`$ edges.

## The idea

Take a cubic bipartite graph $`B`$ with classes $`A`$ and $`C`$. Replace every vertex in $`C`$ by a block. A block has three ports, one for each neighbour in $`A`$, and two large hubs. Every port is joined to both hubs. The hubs have a little less than $`s`$ edges each.

- No hub is large enough for a piece of its own. A piece inside a block has to join the two hubs through a port, and it blocks this port. So the rest of the block can be reached through at most two of its three ports.
- A piece that leaves its block has to pass through a vertex of $`A`$. Such a vertex has only three edges, so only one piece can pass through it.
- The sizes are chosen so that nearly all of these possibilities have to be used. All blocks have to be linked to each other, because the edge counts of a smaller group of blocks never add up to a multiple of $`s`$.

Together these conditions force a connected subgraph of $`B`$ in which all but at most four vertices have degree two. This is almost a Hamiltonian cycle. There are 3-connected cubic bipartite graphs without Hamiltonian cycles, such as the [Ellingham–Horton graph](https://doi.org/10.1016/0095-8956%2883%2990046-1) with $`54`$ vertices. If $`B`$ contains five copies of it, each with one vertex removed, then one copy would get a Hamiltonian cycle. This is a contradiction.

## Scope

- The result refutes the conjecture for every $`s\ge53868`$. It says nothing about $`5\le s<53868`$. The bound is not optimized.
- For 2-edge-connected graphs, counterexamples for every $`s\ge4`$ are due to [Barát, Blázsik, Máčajová and Mazák](https://arxiv.org/abs/2612.40746v1). They use blocks with two terminals and two branches. Ours have three terminals and two branches.

## Proof and review

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/connected-edge-partitions/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/connected-edge-partitions/REVIEW.md).
- [Check of the graphs and the arithmetic](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/connected-edge-partitions/check.py), Python standard library only.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3728) with Claude Opus 5.6.

**Lean status:** full. The theorem is [proved in Lean](FORMALIZATION.md), including the fact that the Ellingham–Horton graph has no Hamiltonian cycle. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3561).
