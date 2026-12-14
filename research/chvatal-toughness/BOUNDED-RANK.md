# Chvátal's toughness conjecture: bounded-rank separator lifting

**Exact conditional result.** Fix an integer $r\ge2$. In the uniformly attached clique model of [independent-cut lifting](INDEPENDENT-CUT-HYPERTREES.md), suppose each separator label sees at most $r$ components, and each clique has at least 23 vertices. If the original graph is $t$-tough with $t\ge6\binom r2$, it is Hamiltonian. The number of components and the topology of the support are unrestricted. The smaller rank-two thresholds, including singleton cliques at toughness four, are in [bounded quotient trees](BOUNDED-QUOTIENT-TREES.md). No independent review or priority claim; this does not settle the unrestricted conjecture.

**1. Distribute each label over all its pairs.** Let $c=\binom r2$, $k=6$, and choose a positive integer $L$ divisible by every $\binom j2$ for $2\le j\le r$. A label seeing $j\ge2$ indices supplies exactly $L$ separate edges in a multigraph $K$: $L/\binom j2$ copies of each pair, all retaining the same original label. A one-neighbor label supplies no edge. For a set $D$ of deleted clique indices, write $m(D)$ for their total original order. For a partition of the surviving indices into $p\ge2$ parts, let $x$ count labels touching two or more surviving parts. Deleting those labels and the cliques in $D$ separates the $p$ parts, hence $tp\le m(D)+x$. At least $Lx/c$ edges of $K-D$ cross the partition, since each crossing label gives at least one pair of surviving vertices in different parts. In particular
```math
kLp-e_{K-D}(\Pi)\le (kL/t)m(D),
```
since $t\ge kc$. Thus Hasanvand's partition parameter satisfies
```math
\Omega_{kL}(K-D)\le \max\{kL,(kL/t)m(D)\}.
```

**2. Pack many trees with bounded degrees, fractionally respecting labels.** In [Hasanvand, Theorems 2.16 and 4.3](https://arxiv.org/html/2205.05044), set the number of trees to $kL$ and demand cap $L(2k+\lceil k m_i/t\rceil)$ at each clique index $i$. With the empty prescribed factor, the criterion's right side is at least $kL+(kL/t)m(D)$ for every $D$, because subtracting twice the number of trees from each cap leaves at least $kLm_i/t$. It follows that $K$ contains $kL$ edge-disjoint spanning trees whose union obeys these caps. Partition the trees into $L$ batches of $k$. Each batch is a base of the union of $k$ graphic matroids on the multiedges of $K$: it is a union of $k$ forests with the maximum possible total size $k(d-1)$, where $d$ is the number of indices. The average of the batch incidence vectors lies in that matroid's base polytope. For each label its total average is at most one (there were only $L$ edges with that label, and no edge appears twice). For each index $i$ its average incident degree is at most $2k+\lceil k m_i/t\rceil$.

**3. Round with slack, then restore distinct labels exactly.** Apply the [Király–Lau–Singh degree-bounded matroid basis theorem](https://real.mtak.hu/19505/1/kiraly_lau_singh_final.pdf) to the label and incident-edge upper bounds of that fractional base, in its upper-bounds-only form, with zero objective. Every edge belongs to exactly two vertex constraint sets and one label constraint set, so the additive bound $\Delta-1$ is two. The resulting matroid base has $k$ edge-disjoint spanning trees, at most three edges of each label, and degree at most $2k+\lceil k m_i/t\rceil+2$ at $i$.

For any partition into $p$ parts, the rounded base has at least $k(p-1)$ crossing edges. These carry at least $k(p-1)/3=2(p-1)$ distinct labels. This suffices to retain two spanning trees with no repeated label **using only the allowed rounded pairs**. Here are the rank details. On the rounded ground set $E$, intersect the two-fold graphic union with the partition matroid allowing one edge per label. For $A\subseteq E$, the first rank is
```math
r_2(A)=\min_\Pi\{2(d-|\Pi|)+e_A(\Pi)\}.
```
This is the [matroid union rank formula](https://dwest.web.illinois.edu/pubs/matrunc.pdf) specialized to graphic matroids. In the union formula one may use components of an edge subset as parts for one inequality, or take all edges of $A$ internal to the parts for the other. For each partition $\Pi$, the sum of $e_A(\Pi)$ and the label rank of $E\setminus A$ is at least the number of distinct crossing labels of $E$: a crossing label not counted in $A$ has an allowed edge in the complement. By the crossing bound, $r_2(A)$ plus that complementary rank is always at least $2(d-1)$. [Edmonds's matroid intersection theorem](https://ir.cwi.nl/pub/10149/10149D.pdf) therefore supplies two spanning trees with one edge per label. Their degree bound is no larger than the rounded base's. In particular, the proof does not assume an exact degree-bounded matroid intersection rounding theorem; temporary collisions were allowed, then discarded by an ordinary unweighted intersection.

**4. Parity and spare ports.** Keep one of these trees and a parity-correcting subset of the other to obtain a connected even backbone with distinct labels. Each clique has at most
```math
(2k+\lceil k m_i/t\rceil+2)/2\le k+3/2+(k/2t)m_i
```
visits. At $k=12$, $t\ge12$, $m_i\ge36$, this is at most $m_i-m_i/t$; the limiting calculation is $23(1-4/6)>15/2$. Hence every clique has at least $m_i/t$ spare loop slots. For any nonempty set of unused labels, deleting all the cliques they touch isolates those labels and leaves at least two components (the independent cut has at least two labels). Toughness pays at least $t$ times the number of those labels in total deleted clique order. Hall's theorem assigns each unused label a loop using the spare slots, and the exact Euler lift gives a Hamilton cycle of the original graph.

The argument deliberately separates three costs: the factor $\binom r2$ for retaining possible crossings after deletion, the bounded label multiplicity incurred by rounding, and the physical loop reserve. Removing dependence on rank, or replacing the uniformly attached cliques by arbitrary components with actual restricted ports, is not justified by this proof.

[Exact replay](check_bounded_rank.py) compares the distinct-label partition criterion with literal two-tree searches in 280 small labelled multigraphs (215 positive) and cross-checks 180 rational split-cut inequalities. These tests do not substitute for the written matroid or rounding arguments.
