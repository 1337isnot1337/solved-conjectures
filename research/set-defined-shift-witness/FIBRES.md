# Induced shifts and cuts of a graph with a vertex partition

OpenAI Codex and Cinna Davis, 27 December 2026.

This is a partial result on [Adenwalla, Braunfeld, Hons, Sylvester and Zamaraev, Conjecture 1.11](https://arxiv.org/pdf/2607.23754v2#page=8), tracked in [issue 1864](https://github.com/1337isnot1337/solved-conjectures/issues/1864). All chromatic numbers of digraphs use the underlying graph. All graphs are finite.

Take a simple graph $P$ with at least one edge and a map $\pi$ of its vertices onto a linearly ordered set $U$. Require each fibre of $\pi$ to be independent. Write $n=|U|$. A binary map $x$ on $V(P)$ gives a graph $G_x$ on $U$. Include $\pi(p)\pi(q)$ for every edge $pq$ of $P$ with $x(p)\ne x(q)$. Ignore repetitions. Put
$$
 K=\max_x\chi(G_x).
$$

Orient each edge $pq$ of $P$ from the smaller fibre to the larger one. Make a digraph $D$ on these oriented edges by putting
$$
 (p,q)\longrightarrow (r,s)
 \quad\text{if and only if}\quad
 \pi(q)=\pi(r)\ \text{and}\ q\ne r .
$$
This uses the four entries $(\pi(p),p,\pi(q),q)$ and one fixed Boolean test of cross-equalities. The order is used only to choose the tuples. The underlying graph is triangle-free. Indeed the starting fibres strictly increase along a directed path, and two out-neighbours of one vertex have the same starting fibre. Restricting to an induced subdigraph just removes edges from $P$, with empty fibres discarded if desired.

**Results.** Let $u$ be the largest chromatic number of an induced shift digraph in $D$. Symmetrized shifts of chromatic number greater than one are impossible since $D$ is acyclic.

1. We have $K\le4^u$ and $u\le K^2+2$.
2. On any family with bounded $K$, boundedness of $\chi(D)$ is equivalent to the existence of constants $a,b$ such that one can delete at most $a$ vertices of $P$ from each fibre and colour the remainder with $b$ colours.
3. If every neighbourhood in $P$ has independence number at most $s$, this deletion property holds with $a=\lceil 2\log_2 K\rceil$ and $b=2Ks+1$. Thus the conjecture holds for these classes, for each fixed $s$.
4. For unrestricted $P$ we get $\chi(D)=O_K(1+\log\log n)$.

In particular the following question has no reference to digraphs. A negative answer would disprove Conjecture 1.11 by taking the hereditary closure of the resulting family of $D$. A positive answer would settle this four-coordinate test. The question remains open here.

> If projecting every cut to the parts gives a graph of chromatic number at most $K$, can one make $P$ boundedly colourable by deleting boundedly many vertices from each part, with both bounds depending only on $K$?

## 1. Reading shifts from cuts

For a given $x$, take those edges with bits $0,1$ in their oriented order. Keep just one per projected pair. The corresponding induced digraph is a shift digraph on increasing pairs of fibres. At any concatenation, the middle vertices of $P$ have different bits, so the inequality test always succeeds. If this shift digraph uses $u$ colours, colour each fibre by the set of colours of the pairs starting there. On a retained pair its colour belongs to the first set and not the second. This gives at most $2^u$ colours. Do the same for the bits $1,0$ and take the product. This proves $K\le4^u$.

Conversely let an edge set $F$ induce a shift digraph in $D$. Two vertices of a shift digraph with a common out-neighbour have identical out-neighbourhoods, since the second entries of their pairs must coincide.

Call a vertex of $P$ mixed if it has both an incoming and an outgoing edge of $F$. A fibre has at most two mixed vertices. Indeed if $p,q,r$ are three such vertices, take incoming edges at $p$ and $q$. Both have an outgoing edge at $r$ as a common successor in $D[F]$, but only the second has the outgoing edge at $p$ as a successor.

Give the mixed vertices in each fibre distinct codes 1 and 2. Use 3 for vertices with only outgoing edges and 4 for those with only incoming edges of $F$. Isolated vertices can be ignored. The edges with unequal codes project into the union of two cut graphs, by encoding the four codes with two bits. Colour their starting fibres by the product of these two colourings. This colours the corresponding vertices of $D[F]$ with at most $K^2$ colours. An edge with equal codes must have code 1 or 2 at both ends. Edges with the same constant code form an independent set in $D[F]$, since at a shared fibre the vertices with that code must be identical. Two more colours suffice.

## 2. A deletion criterion

Suppose $D$ has a proper $q$-colouring. For each of these colours mark the vertices of $P$ that have both an incoming and an outgoing edge of the colour. There is at most one such vertex per fibre for each colour. Otherwise an incoming edge at one and an outgoing edge at the other would form a monochromatic arc. Delete all marked vertices. On the remaining graph, record at each fibre the set of colours of edges starting there. Along an edge of colour $i$ its starting fibre records $i$ and its ending fibre cannot record $i$. An outgoing edge of colour $i$ in the latter fibre would either give a monochromatic arc or meet the incoming edge at a marked vertex. The remaining graph, even after projection, is $2^q$-colourable.

For the converse write $A$ for the deleted set. Within each fibre give its at most $a$ vertices in $A$ distinct codes from $[a]$. Give the other vertices the $b$ codes of a proper colouring of $P-A$, disjoint from $[a]$. Edges with unequal codes project into the union of $\lceil\log_2(a+b)\rceil$ cut graphs. As in Section 1, the starting fibre colours suffice for all such edges. Equal codes at both ends are possible only in $[a]$, and each fixed equal code gives an independent set in $D$. Hence
$$
 \chi(D)\le K^{\lceil\log_2(a+b)\rceil}+a.                 \tag{1}
$$

## 3. Counting the free bits

For every $W\subseteq V(P)$ there exists a colouring $f:\pi(W)\to[K]$ such that at most $2|\pi(W)|\log_2 K$ vertices of $W$ lie on edges of $P[W]$ having equal fibre colours.

To see this, associate to $f$ the graph $R_f$ on $W$ consisting just of the edges with equal fibre colours. A bit assignment to $W$ is compatible with $f$ precisely when it is constant on each connected component of $R_f$. If $m_f$ vertices are nonisolated, this leaves at most $|W|-m_f/2$ free bits. Every bit assignment extends to $V(P)$ and admits some such $f$, by the definition of $K$. Counting the assignments with all $K^{|\pi(W)|}$ possible maps proves the claim.

Another consequence will be useful. The number of components of $R_f$ is at most $K\alpha(P[W])$, since one representative from each component of a given colour forms an independent set in $P[W]$. Thus the same count gives
$$
 |W|\le |\pi(W)|\log_2 K + K\alpha(P[W]).                \tag{2}
$$

## 4. Bounded neighbourhood independence

Repeatedly consider the set $W$ of remaining vertices, starting with all of $P$. If some nonempty fibre has at most $a=\lceil2\log_2 K\rceil$ remaining vertices, put them all in $A$ and remove them. This happens at most once per fibre.

Otherwise (2) gives $\alpha(P[W])>|W|/(2K)$. Take a maximum independent set $I$ in $P[W]$. Every vertex outside $I$ has at most $s$ neighbours in $I$, so the sum of degrees on $I$ is at most $s(|W|-|I|)$. Some vertex in $I$ has degree at most $2Ks$. Remove that vertex without putting it in $A$. These individual removals in reverse order give a greedy $(2Ks+1)$-colouring of $P-A$. Apply (1).

## 5. An order bound without a neighbourhood hypothesis

Set $d=\lceil4\log_2 K\rceil$. Apply the first assertion of Section 3 with $W$ the union of the remaining fibres. In at least half these fibres, at most $d$ vertices lie on an edge with equal fibre colours. Put all these fibres in one group and remove them. The subgraph on the group can be made $K$-colourable by deleting at most $d$ vertices per fibre, using the colouring $f$ of that round. The process gives at most $L=1+\lfloor\log_2 n\rfloor$ groups.

Use (1) for edges with both fibres in one group. The palette can be reused across groups since such edges from different groups have no common fibre. For an edge going between groups, record the first bit distinguishing their group numbers and the value of that bit at its starting fibre. A successor with the same record is impossible, because it starts in the group where this edge ends. Consequently
$$
 \chi(D)\le K^{\lceil\log_2(d+K)\rceil}+d+2\lceil\log_2 L\rceil .
$$

## Scope and checks

The earlier [ordered triple construction](https://github.com/1337isnot1337/solved-conjectures/blob/3be8e58a0bbe4a26735e8b85a73fd23f220a894f/research/set-defined-shift-witness/README.md) uses both single and opposite arcs. The test here uses only single arcs. An induced shift can contain missing transitions in the given representation, which is why the mixed-vertex argument is needed even for the upper bound in Section 1. The two tests each give a possible route to a counterexample. We have no reduction from the general conjecture to either test.

Author checks cover repeated projected pairs, the common-successor condition, the two different roles of mixed vertices in Sections 1 and 2, the counts including isolates, the order of deletions and both directions of arcs between groups. This is a written research note without independent review or formal verification.
