# Chvátal's toughness conjecture: unbounded seams with local port load

**Exact conditional statement.** Let a finite $t$-tough graph have a vertex cut $S$ leaving clique receivers $C_i$ of order $m_i$. Ordinary isolated labels of $G[S]$ are complete to one or two receivers and see no others. All other vertices of $S$ belong to disjoint connected segments; each segment attaches completely to its one receiver and no others. Edges between segments are individual seams, and all seam ends within any segment are distinct. Every segment has a Hamilton cycle and remains nonempty and connected after removing all its seam ends. For a segment $A$, let $d_A$ be its number of seam ends. Suppose for some $\eta\ge0$ that $t\ge6(1+\eta)$ and every receiver satisfies the local excess budget
```math
w_i=\sum_{\text{segments }A\text{ received by }i}(d_A-t/2)^+\le \eta m_i .
```
Then the graph is Hamiltonian. Neither the number of receivers touched by a separator component nor an individual segment's seam degree is bounded by a constant. The excess budget grows with receiver order; an arbitrary number of low-degree segments can use the same receiver. This is a structured theorem and not Chvátal's unrestricted conjecture. No independent review or priority claim.

**1. Real cuts bound the split quotient.** Put one physical edge for each seam joining distinct receiver indices, and one for each ordinary isolated label with two receivers, in a multigraph $Q$. Write $D$ for deleted receiver indices, $m(D)$ for their total order, $w(D)$ for their total excess, $Z$ for the number of their attached segments and $z$ for the number of ordinary labels with all neighbors in $D$. For a partition of the remaining receivers into $p$ parts let $x$ count crossing quotient edges. Delete the cliques of $D$, all seam ends of the $Z$ segments, and one separator vertex at each crossing ordinary label or seam. This costs at most $m(D)+(t/2)Z+w(D)+x$. Each of the $Z$ segment interiors and $z$ labels is isolated, and no surviving connection crosses the partition. Therefore whenever $p+Z+z\ge2$,
```math
m(D)+w(D)+x\ge tp+(t/2)Z+tz .
```
In particular for $p\ge2$, $2p-x\le 2(m(D)+w(D))/t-2z$. For trivial partitions we also have $z\le(m(D)+w(D))/t$: if $z>0$ and there is a surviving receiver, it gives the second group; if no receivers survive, then $Z+z\ge2$. The latter follows since a lone segment cannot attach to every one of at least two receivers, and a lone ordinary label contradicts the toughness inequality on deleting $S$.

**2. Preserve proportional spare degree.** Split $D$ into segment receivers $D_P$ and ordinary-only receivers $D_O$. In the partition formula for $\Omega_2(Q[D])$, take singleton parts at $D_O$ and one part for $D_P$ if nonempty. Every seam between deleted receivers lies inside $D_P$, and every paid crossing edge comes from an ordinary label counted by $z$. The right side of [Hasanvand's two-tree criterion](BOUNDED-QUOTIENT-TREES.md) is therefore at least
```math
2+\sum_{i\in D_P}(f_i-4)+\sum_{i\in D_O}(f_i-2)-z .
```
Choose $f_i=2(m_i-\lceil 2(1+\eta)m_i/t\rceil)+1$ at segment receivers. At an ordinary-only receiver of order at least two choose $f_i=2(m_i-\lceil m_i/(t-1)\rceil)+1$, and at an ordinary-only singleton use three. Every segment-receiving clique has $m_i\ge9$: isolating any one segment interior by its own ports and its receiver costs $m_i+d_A\ge2t$, while $d_A\le t/2+\eta m_i$. Hence at those receivers
```math
f_i-4\ge 2m_i-4(1+\eta)m_i/t-5\ge2(1+\eta)m_i/t
```
by $t\ge6(1+\eta)$ and $m_i\ge9$. The ordinary caps satisfy $f_i-2\ge m_i/2\ge2m_i/t$ as in the [toughness-four seam proof](SEAM-SEPARATOR.md). Thus the displayed criterion pays for every nontrivial partition and, by the separate bound on $z$, also pays at least two for the trivial partition. Take one of the two disjoint spanning trees and the parity-correcting subset of the other. This connected even backbone leaves a spare slot count of at least $2(1+\eta)m_i/t$ at a segment receiver, and at least $m_i/(t-1)$ at an ordinary-only nonsingleton.

**3. Assign the real paths and loops.** If a segment has selected seams, cut its Hamilton cycle immediately before each selected port, in cyclic order. This gives vertex-disjoint arms covering the segment, exactly one starting at each selected port. Uniform incidence connects each arm's other end to its receiver. Joining two arms at a selected seam realizes the quotient edge. A segment with no selected seam becomes one loop demand via a spanning path. For a set of unused demands with $s$ segments and $u$ ordinary labels, deleting its eligible cliques and the $s$ segments' seam ports isolates at least $s+u$ groups. If there is exactly one such group, a lone segment demand leaves another receiver intact, and a lone ordinary label leaves other separator vertices intact. Thus the $t$-toughness inequality applies. Writing $M_P,M_O$ for the neighboring segment and ordinary-only nonsingleton orders, a singleton can only be seen by ordinary labels and can occur at most once per ordinary label. Hence
```math
(1+\eta)M_P+M_O\ge (t/2)s+(t-1)u .
```
The segment subset alone similarly gives $(1+\eta)M_P\ge (t/2)s$. Because $2/t\ge1/(t-1)$, the sum of free loop capacities is at least $s+u$. Hall assigns all loops and the physical Euler tour yields the Hamilton cycle. The connected remainder hypothesis is used solely in the paid cut; Hamiltonicity of the whole segment is used solely for cutting out real disjoint arms.

This yields a rank-independent model with nonclique separator segments and unbounded topology, subject to a quantified local seam-load and receiver structure. The proof does not assert that an arbitrary sufficiently tough graph admits this partition.
