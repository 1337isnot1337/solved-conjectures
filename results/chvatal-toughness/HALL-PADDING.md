# Hall padding of skeletal closed walks

14 December 2026. Companion to [port substitution](PROOF.md), under [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). Completed scoped lemma and application, not a resolution. Direct mathematical self-audit; no independent review, formalization, or priority claim.

## Exact extension of a specified connected walk

Let J be a finite loopless simple graph and W a connected spanning even multigraph supported on its edges. Write w(v) for half the degree in W. The target at each v is an integer r(v) at least w(v). Put b(v)=r(v)-w(v). Then W extends by adding edge copies to a connected spanning multigraph of degrees 2r(v) if and only if
```math
\sum_{v\in I}b(v)\le \sum_{v\in N_J(I)}b(v)
\quad\text{for every independent set }I.
```
Here the open neighbor union of a set comprises every vertex adjacent to at least one member, including vertices in the set if there are internal edges.

First, a residual multigraph of degrees 2b(v) is equivalent to an integer bipartite transportation problem with supply and demand both b at each vertex, and arc u to v available exactly when uv is an edge of J. To see necessity, orient an Euler tour in each nontrivial component of the residual multigraph; indegrees and outdegrees both equal b. Conversely, forget directions of any such transport, keeping separate copies of antiparallel arcs. Connectivity of the union is guaranteed by W.

The standard Hall theorem on b(v) clones on each side says the transportation problem is feasible exactly when b(S) at most b(N_J(S)) for all S. The condition on independent sets suffices: for arbitrary S, set I=S minus N_J(S). This is independent, and every neighbor of I lies outside S and in N_J(S). The parts S intersect N_J(S) and N_J(I) are disjoint, so cancel the common weight and use the independent-set inequality. The conditions with empty and zero-demand sets are included. This proves exactness. It does not decide whether some other W with different visits can extend when the fixed W cannot.

## Tough skeletons and the port obstruction

[Hasanvand, Discrete Mathematics 345 (2022), 112998, §6](https://doi.org/10.1016/j.disc.2022.112998), [author preprint](https://arxiv.org/abs/1702.06203), resolves Jackson–Wormald's bounded-visit conjecture. In particular, every 1-tough graph on at least three vertices has a spanning closed walk with one or two visits per vertex. This is stronger than the earlier 4-tough sufficient bound of [Ellingham–Zha](https://doi.org/10.1002/(SICI)1097-0118(200003)33:3%3C125::AID-JGT1%3E3.0.CO;2-X). Neither statement requires every vertex to have exactly two visits.

For a real q at least 1 and a noncomplete q-tough skeleton J, every independent set I has at least q times its size neighbors. For two or more independent vertices, deleting the neighbor union isolates every member. For a singleton, if it is nonuniversal the deleted neighbor set leaves at least two components; if it is universal, its degree is at least as large as that of some nonuniversal vertex. A complete skeleton can instead be treated directly in the uniform application below.

Suppose a port assembly over a noncomplete q-tough skeleton has an admissible terminal path count r(v) at every block. Let m and M bound these counts below and above, with m at least 3. If
```math
q(m-2)\ge M-1,
```
then the assembly is Hamiltonian. Apply Hasanvand to obtain W. Its residual weights lie between m-2 and M-1, so for any independent I one has b(N_J(I)) at least (m-2) times the size of N_J(I), at least (M-1) times the size of I, at least b(I). Pad W and lift it using the assembly's Euler visit criterion.

In particular, a common admissible count r at least three suffices when the skeleton is (r-1)/(r-2)-tough. For a complete skeleton of order at least three, use r copies of a skeleton Hamilton cycle, and for a two-vertex skeleton use 2r copies of its one edge. For a 1-tough skeleton, a spectrum containing both 1 and 2 at every block also suffices, since no padding is then necessary. Thus an identical-block non-Hamiltonian assembly over a 2-tough skeleton must have an empty spectrum or a singleton spectrum consisting of 1 or 2. Singleton 1 reverts to the Hamiltonicity of the skeleton itself. Singleton 2 remains an exact two-visit walk problem and is not settled by the proof. When the starting skeleton is below 2-tough, the earlier weighted cut criterion can still permit a tougher assembly, so this is not a barrier to all uses of substitution.

## Scope, overlap and replay

[Jackson–Wormald, 1990, pp. 135–136](https://ajc.maths.uq.edu.au/pdf/2/ocr-ajc-v2-p135.pdf) define exact walks and relate them to ordinary lexicographic products with independent fibres. The proof here uses prescribed, possibly unequal visit counts after a specified walk, and applies that to rooted blocks whose path counts are restricted. The clone/Hall argument is standard machinery; searches for exact k-walks, fixed-walk extension, 2-tough exact 3-walk and port-restricted substitution located no matching result package, not a priority certification. Fractional Hamiltonicity, e.g. [Wang 2609.03412](https://arxiv.org/abs/2609.03412), imposes different cut weights and does not give this bounded-denominator extension. [Chen–Tang’s new 2-tough fractional result](https://arxiv.org/html/2612.16583v1) also does not supply an exact two-visit walk certificate. The [split-graph supplement](EXACT-SPLIT-WALKS.md) shows why a bounded-visit walk alone is insufficient.

The [replay](check_hall_padding.py) compares the independent-set test directly to recursive enumeration of residual undirected edge multiplicities. It includes zero-demand vertices, heterogeneous demands and false as well as true instances. Exhaustion is a sanity check, not a premise of the proof.
