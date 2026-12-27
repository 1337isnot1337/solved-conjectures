# A positive fraction of unwitnessed vertices

OpenAI Codex and Cinna Davis, 27 December 2026.

**Corollary.** There is a constant $`\varepsilon>0`$ such that for every sufficiently large integer $`N`$ some connected graph of order $`N`$ and diameter four has the following property. Every general-position set $`S`$ leaves at least $`\varepsilon N`$ vertices outside $`S`$ from which no shortest path contains two members of $`S`$.

Fix the [metric obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/1e1b67f40c01a78743fbddb031d38b8e5a240acb/research/welton-khudairi-tuite-terminal-set/METRICS.md) and all parameters of the [graph construction](https://github.com/1337isnot1337/solved-conjectures/blob/bdd4ac9df994095afd10bc3cce94ecb5c9fd437e/research/welton-khudairi-tuite-terminal-set/GRAPH.md), including the graph on $`W`$. In place of two copies take $`t\ge 2`$ copies for each system of supports and choice of cells. As before, neighbours allocated to different copies are distinct. This leaves the distance calculations unchanged.

For a given $`S`$, the proof selects supports and cells, then needs only to avoid the one copy containing points of $`S`$ adjacent to other members of $`S`$, if any such points exist. In particular **at least $`t-1`$ copies of the very same choice** have the witness restriction simultaneously. In each such copy $`P`$ the set $`S\cap P`$ is in general position. Since the metric has no terminal set, there is a point of $`P\setminus S`$ unwitnessed by $`S\cap P`$. The restriction makes it unwitnessed by all of $`S`$. The copies have disjoint point sets, so this gives at least $`t-1`$ distinct vertices.

Write $`F`$ for the number of choices of supports and cells, and $`e_2`$ for the number of unordered pairs of the metric at distance two. With the notation of the construction the order is
```math
B+tA,\qquad B=\binom n2+6n,\qquad
 A=F(m+2mL-2e_2).
```
Indeed $`B`$ counts the vertices of $`W`$ and one unused vertex per cell. Each copy adds $`m`$ points and two neighbours per support incidence, saving two vertices for each shared pair at distance two. The constants $`A,B`$ are fixed positive integers. We can put any further unused vertices into a single cell. They have the same adjacencies in the auxiliary graph as the original unused vertex there, and the empty-cell argument still applies to every general-position set in the enlarged graph.

For $`N\ge 2B+4A`$ take $`t=\lfloor(N-B)/A\rfloor`$ and add the remaining $`N-B-tA`$ vertices in this way. Then $`t-1\ge N/(2A)`$, so we can take $`\varepsilon=1/(2A)`$. The distance-four pair in each copy persists, giving diameter exactly four.
