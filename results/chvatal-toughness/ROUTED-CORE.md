# Chvátal's toughness conjecture: non-universal core routing

**Scope.** Let a finite $t$-tough graph have an independent cut $S$ with uniformly attached clique components $C_i$, as in the [independent-cut lifting model](INDEPENDENT-CUT-HYPERTREES.md). A label is a vertex of $S$ and sees a component if adjacent to it. Partition the component indices into a core $K$ of at least two nonsingleton cliques and a set of satellites. Suppose two spanning trees on $K$ are given whose edges each use one physical separator label seeing both endpoints; all labels in their union $R$ are distinct. Write $d_j$ for the sum of their degrees at core index $j$ and $m_j=|C_j|$.

Call a label blocked if it is in $R$ or sees at least two satellites. Assume each satellite sees at most $\rho$ blocked labels, and that each label sees at most $a$ singleton satellites. Set $\gamma=t-\rho\ge2$, $\lambda=t-a\ge2$, and set
```math
h_j=\left\lceil 2m_j/\gamma\right\rceil .
```
If every core index satisfies
```math
d_j+h_j\le 2\bigl(m_j-\lceil m_j/\lambda\rceil\bigr),
```
then the original graph is Hamiltonian. There is no universal core adjacency assumption, no bound on label rank among the core components, and no minimum satellite order. The supplied core trees and bounded satellite exposure are real restrictions. This is not the unrestricted conjecture, and no priority or independent review is asserted.

**1. Route two incidences for each satellite.** Use a directed network with demand two from the source into each satellite, arcs into unblocked labels it sees, a unit capacity per label, arcs onward into every core component that label sees, and capacity $h_j$ from each core to the sink. Labels not touching any core can simply carry no flow. For any sets $U$ of satellites and $V\subseteq K$, let $L(U,K-V)$ count the unblocked labels seeing a satellite in $U$ and a core outside $V$. The standard split-label min-cut computation gives full flow if and only if
```math
L(U,K-V)+\sum_{j\in V}h_j\ge 2|U|
```
for all $U,V$. In detail, with $U$ and $V$ the satellites and cores on the source side, a label crossing between them and the other side must pay its unit split edge. All other labels can be placed to avoid a charge. The other paid arcs are exactly two per satellite outside $U$ and $h_j$ per core in $V$.

For $U\ne\varnothing$, delete the cliques in $V$, all blocked labels incident to $U$, and all $L(U,K-V)$ labels. A remaining label incident to $U$ sees just one satellite and no remaining core. Therefore each satellite in $U$ remains in its own different component. If $V\ne K$ there is also a surviving core group; if $V=K$ and $|U|\ge2$ there are already at least two groups. Except for $V=K,|U|=1$, toughness yields
```math
m(V)+L(U,K-V)+\rho|U|\ge t|U|.
```
Since $\gamma\ge2$, the claimed flow inequality follows by multiplying by $2/\gamma$ and using both the definition of $h_j$ and unit label capacities. In the exceptional case $\sum_{j\in K}h_j\ge2$ as each of at least two cores has positive capacity. The empty $U$ case is immediate. Integral flow chooses two distinct labels per satellite, each assigned to a core it actually sees. The two cores need not coincide.

**2. Parity-correct on the core.** Use the first supplied core tree and both routed incidences of each satellite. This is a connected multigraph across all indices in which each satellite has even degree two. The odd-degree indices are therefore entirely in the core, and there are an even number of them. Add the subset of the second core tree whose odd-degree set is exactly that set (select a tree edge if one of its shores has odd prescribed parity). The resulting Euler backbone is connected, uses each label at most once, and has degree at most $d_j+h_j$ at the core and two at each satellite. Thus each core retains at least $\lceil m_j/\lambda\rceil$ loop slots, each nonsingleton satellite retains at least half its order, and only a singleton satellite has zero residual capacity.

**3. Allocate remaining labels and lift.** For any nonempty collection $X$ of unused labels, deleting their neighboring cliques isolates them and leaves at least two surviving components (all of $S$ survives). The total order paid by toughness is at least $t|X|$; the neighboring singleton cliques account for at most $a|X|$. The neighboring nonsingletons therefore contribute at least $\lambda|X|$ order, and their residual loop slots sum to at least $|X|$ as $\lambda\ge2$. Hall allocates each remaining label as a loop; the Euler criterion then lifts to an original Hamilton cycle.

**Non-universal example.** Take three core cliques of order 90 and one satellite clique of order two. Put six labels on each of the three core pairs and six on the pair joining the satellite to just the first core, all labels seeing exactly the indicated two cliques. This graph is 3-tough. If a cut removes an entire core clique, its cost is at least 90 and at most 28 groups could survive (24 labels and four remaining clique groups at most). If no core clique is gone, the exact clique partition test sees only the support or the core triangle; no label is left isolated by the satellite deletion alone. A partition into $p\ge2$ parts crosses at least $6(p-1)\ge3p$ labels, since each support edge has six copies. Partial clique deletions do not affect incidences. Two disjoint labelled core paths qualify as the reserved trees, with no satellite label blocked. Every core misses some labels, so the earlier [universal-core theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b648de7b193848d0e2a0b169cbe47f78c0cddf70/research/chvatal-toughness/UNIVERSAL-CORE.md) does not apply. Here the theorem with $t=3$ does.

The global mechanism differs from choosing two labels to send a satellite to one common hub: the integral flow may split the pair, and a reserved parity tree absorbs that choice. [Replay](check_routed_core.py) checks 350 literal network min-cuts and 200 parity lifts, including 187 input families with no universally seen core vertex. The finite checks do not substitute for the written proof.
