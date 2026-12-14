# Chvátal's toughness conjecture: degree-bounded quotient trees

**Scope.** In the independent-cut model of [uniformly attached clique components](INDEPENDENT-CUT-HYPERTREES.md), assume each separator vertex sees at most two components. No restriction is placed on the topology or order of the support. If the original graph is 3-tough and every clique has at least three vertices, it is Hamiltonian. If it is 4-tough, there is no lower bound on clique size (see the final section). More generally, with toughness $t\ge2$ and clique sizes $m_i$, it suffices that
```math
f_i=2(m_i-\lceil m_i/t\rceil)+1,\qquad f_i-2\ge 2m_i/t
```
for every index. In particular any fixed $t>2$ works for clique sizes above a constant depending only on $t$, not on the number of components. This is a conditional theorem toward Chvátal's conjecture, not a resolution; no independent mathematical review or priority claim.

**Exact partition cuts.** Let $Q$ have one multiedge per two-component separator label, and omit the one-component labels for now. For an index set $D$, let $m(D)=\sum_{i\in D}m_i$ and let $z(D)$ be the number of labels whose entire neighborhood of indices lies in $D$. Thus $z(D)\ge e_Q(D)$, counting parallel edges. For a partition $\Pi$ of the remaining indices into $p$ parts, put $x=e_{Q-D}(\Pi)$. Deleting all cliques indexed by $D$ and just these $x$ crossing labels leaves at least $p+z(D)$ components: each part contains a surviving clique, no surviving label bridges parts, and the $z(D)$ labels are isolated. Hence whenever $p+z(D)\ge2$,
```math
m(D)+x\ge t(p+z(D)).
```
These cut inequalities also characterize $t$-toughness in this model. For any actual deletion, discard partial deletions within surviving cliques (the remaining clique/label incidences are unchanged). Partition the surviving indices by the true surviving component groups that contain cliques; any crossing label was deleted. The only other components are isolated surviving labels with all their neighbor cliques deleted, numbering at most $z(D)$. When there are at least two actual components, the displayed partition inequality therefore pays for the deletion. The empty partition covers the case of no surviving clique.

**Degree-bounded two-tree packing.** In [Hasanvand, *Spanning tree-connected subgraphs with small degrees*](https://arxiv.org/html/2205.05044), Theorems 2.16 and 4.3, use the multigraph parameter
```math
\Omega_2(J)=\max_\Pi \bigl(2|\Pi|-e_J(\Pi)\bigr),
```
with the empty graph value zero. Hasanvand's criterion, with empty prescribed factor, gives a spanning subgraph of $Q$ containing two edge-disjoint spanning trees and with degree at most $f_i$ if
```math
\Omega_2(Q-D)\le 2+\sum_{i\in D}(f_i-4)+\Omega_2(Q[D])
```
for every $D$. The singleton partition on $D$ bounds the right side below by $2+\sum_{i\in D}(f_i-2)-e_Q(D)$.

For a partition of $Q-D$ into $p\ge2$ parts, the toughness inequality shows
```math
2p-x\le (2/t)m(D)-2z(D)-(1-2/t)x
       \le (2/t)m(D)-2e_Q(D).
```
This is bounded by the asserted right side by the hypothesis on $f_i$. It remains to pay for the trivial partition, whose value is two (or zero for the empty graph). We have $e_Q(D)\le m(D)/t$: if $Q-D$ is nonempty and $e_Q(D)>0$, the full clique deletion leaves one outside group and at least $e_Q(D)$ isolated labels; if $D$ is all indices it isolates every separator vertex, and there are at least two by toughness of the original independent cut. If $e_Q(D)=0$ the bound is immediate. Thus the asserted right side is at least two. This proves all the degree-bounded packing inequalities.

**Parity and physical lift.** Take one spanning tree and add the unique subset of the second tree whose odd-degree set is the odd-degree set of the first tree. The result is a connected even backbone, of visit count at most $\lfloor f_i/2\rfloor=m_i-\lceil m_i/t\rceil$ at each clique. Assign all remaining separator labels as loops. For any nonempty collection $X$ of unused labels, deleting the cliques they touch isolates $X$ and leaves at least two components in total because every separator vertex survives and the separator has at least two vertices. Toughness pays at least $t|X|$ in total clique size. The remaining loop capacity at each clique is at least $m_i/t$, so Hall applied to capacity copies assigns all the labels. Expand the resulting Euler tour by the earlier lift to obtain an actual Hamilton cycle.

For $t=3$ the elementary inequality on $f_i$ holds at $m_i=3,4,5$ and then increases in slack by two under $m_i\mapsto m_i+3$. For $t=4$ it holds at $m_i=2,3,4,5$ and slack increases by four under $m_i\mapsto m_i+4$. For any $t>2$ the linear term $2(1-2/t)m_i$ dominates the ceiling loss. The argument uses rank two in identifying physical crossing labels with literal multiedges; a general hyperedge has no fixed pair that necessarily crosses every needed partition. That simultaneous trimming, or a degree-bounded hypergraphic substitute, remains a genuine gap.

[Exact replay](check_bounded_quotient.py) compared 432 literal compressed vertex deletion checks with partition tests and independently found Euler lifts in all 78 qualifying bounded-size instances.
## Removing the clique-size bound at toughness four

All clique sizes, including one, are allowed in the same rank-two model at $t=4$. For a singleton clique use degree cap $f_i=3$; for a larger clique choose $f_i=2(m_i-\lceil m_i/3\rceil)+1$. The degree-packing part of the proof above only needs $f_i-2\ge m_i/2$ (the connection to loop reserve is used later). This holds for a singleton and for $m_i=2,3,4$ by direct substitution, and for larger sizes by increasing $m_i$ in steps of three, which raises $f_i-2$ by four and $m_i/2$ by only one and a half. Thus the same degree-bounded two-tree theorem produces a connected even backbone. A singleton is visited exactly once, and every larger clique has at least $m_i/3$ slots remaining.

Any separator label has degree at least eight: deleting its full neighbor set isolates it and leaves at least one other separator vertex. As it sees at most two cliques, it cannot touch two singleton cliques and cannot see a singleton alone. For a nonempty set $X$ of unused labels, the sum of the sizes of their neighboring singleton cliques is therefore at most $|X|$. Deleting all neighboring cliques costs at least $4|X|$ as previously, so the neighboring larger cliques alone have total size at least $3|X|$. Their residual capacity of at least a third suffices by Hall. This completes the physical lift at toughness four without any minimum clique-size assumption. The use of rank two is essential both for the cut-to-packing comparison and for this particular singleton charge.
