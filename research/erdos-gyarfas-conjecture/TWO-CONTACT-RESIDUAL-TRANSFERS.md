# Four transfers at a two-contact residual component

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** This is a structural continuation of the [residual-contact checkpoint](EXCEPTIONAL-EAR-RESIDUAL-CONTACTS.md). It applies at arbitrary graph order; it does not bound the residual connector lengths above or resolve the conjecture. Direct written audit; no independent review or priority claim.

Contract the exterior matching and direct each nonmatching arc from the first color (outgoing vertex of a block) to the second (incoming vertex). Reserve the long rim path. Choose the five unit-capacity paths between the remaining macro ports to minimize their total arc count in the contraction, with no restriction on the bijection between sources and sinks. A directed path using $k$ nonmatching arcs between two exterior blocks runs in the physical graph from the outgoing end of its initial block to the incoming end of its final block, and has length $2k-1$. Matching edges in between are included.

## 1. The optimal used digraph is acyclic

The arcs of the **five unreserved paths**, without the fixed rim path, form a directed acyclic graph $F$. A directed cycle in their union could be deleted while keeping every exterior balance and every macro source and sink. The remaining unit flow decomposes into five paths, with a strictly smaller arc count, contradicting optimality. In particular two paths cannot meet in one order on one path and the reverse order on the other.

More generally, let $u,v$ be two contacts in one residual component, and let $u\to v$ have a directed path of $d$ arcs in $F$ (it can change from one selected path to another at a shared block). Any directed residual path from $u$ to $v$ has at least $d$ arcs. Subtract the used path and add the residual path: capacities are respected, the macro sources and sinks do not change, and a shorter connector would give a better flow. If the residual component has only these two contacts, a simple backward connector of $e$ arcs gives an actual simple alternating cycle of length $2(d+e)$ with the selected $u\to v$ path. No other block can occur in both pieces. Hence $d+e$ cannot be a power of two. This extends the same-route gate to reachability in the whole selected flow.

## 2. Incomparable contacts have four physical transfers

Suppose the residual component has exactly two contacts $u,v$, incomparable in $F$, and they occur on two of the five unreserved paths. Label those paths $A\to B$ and $C\to D$, of odd lengths $s,t$. Let $i$ be the position of $u$ and $j$ the position of $v$ along the paths, counting exterior blocks starting at one. Let a simple directed residual connector $u\to v$ have $e$ arcs. Its internal blocks do not occur on any selected path. A used prefix ending at $u$ and a used suffix starting at $v$ cannot share any block, since that would give $v\leadsto u$ in $F$; the reverse choice likewise would give $u\leadsto v$. This yields the following simple physical paths, all having interior outside the macro:

| Macro endpoints | Transfer length |
| --- | --- |
| $A,D$ | $t+2(i+e-j)$ |
| $C,B$ | $s+2(j+e-i-1)$ |
| $A,C$, if the two prefixes do not meet | $2(i+j+e-1)$ |
| $B,D$, if the two suffixes do not meet | $s+t+2(e-i-j)$ |

For example the prefix from $A$ to the outgoing vertex of $u$ has length $2i$, the connector to the incoming vertex of $v$ has length $2e-1$, and the suffix from there to $D$ has length $t-2j+1$. The other mixed transfer uses the incoming end of $v$ on the prefix from $C$ (length $2j-1$) and the outgoing end of $u$ on the suffix to $B$ (length $s-2i$). The table follows by adding the same four partial lengths in the indicated pairings. Each physical path can be tested against **every** simple macro return on its endpoints, not only against the direct rim arc. Its two macro endpoints occur only at the ends of the transfer.

If the prefixes do meet, take their last common block $x$. Their order of common blocks agrees by acyclicity. Write $\alpha,\beta$ for the two directed distances from $x$ to $u,v$ along the respective routes. The outgoing vertex of $x$ forks into two internally disjoint arms. These arms join the connector in a simple cycle of length $2(\alpha+\beta+e-1)$: the arms have respective lengths $2\alpha$ and $2\beta-1$, and the connector has length $2e-1$. If the suffixes meet, take their first common block $y$ and count $\alpha,\beta$ in arcs from $u,v$ to $y$. Now the incoming vertex of $y$ closes the two arms, whose lengths are $2\alpha-1$ and $2\beta$; the cycle has the same formula. Thus overlap does not invalidate a test: it replaces a same-color macro transfer with a local cycle test.

The component is balanced, so a connector also exists in the reverse direction. Whenever forward and reverse connectors of $e,f$ arcs are chosen:
- If $e$ and $f$ have the same parity, **both** mixed macro pairs $A,D$ and $C,B$ realize both odd residues modulo four. For example the two lengths for $A,D$ are $t+2(i-j+e)$ and $t+2(i-j+f-1)$.
- If $e$ and $f$ have different parities, any same-color transfer between disjoint prefixes or suffixes realizes both even residues. With a shared prefix or suffix, the corresponding two local cycles differ by two modulo four, so one is four-divisible. This alone does not make it a power of two or conformal.

No mutual disjointness of the two residual connectors is assumed. Each transfer and each local cycle uses only one connector at a time.

## 3. The internal cut already has two flexible pairs

Under the unrestricted vertex-minimum assumption, a cubic bipartite candidate has no two-edge cut: take the smaller shore and apply the bipartite two-copy splice in [the four-port residue proof](https://github.com/1337isnot1337/solved-conjectures/blob/c5ec47d83d26720e6463a80a892908440a3435d3/results/erdos-gyarfas-abelian-covers/FOUR-PORT-RESIDUES.md). This splice uses a smaller graph in the full class, not necessarily bipartite. Bridgelessness is discussed by [Ducoffe–Dumitru](https://arxiv.org/html/2609.28594v1#S2). Accordingly a two-contact residual component has an exact four-edge ambient cut: there are four selected incidences at its two blocks, and any selected arc connecting those blocks would consume two incidences internally, leaving at most two cut edges, impossible in a 3-edge-connected graph. Its four inner ports are the distinct vertices of the two contact matching edges.

Even without the minimality and size assumptions, the internal port pairs crossing from one contact to the other have at least two flexible members. The two mixed pairs are flexible if $e,f$ have the same parity: one uses the direct connector of length $2e-1$ and the reverse connector extended by both contact matching edges, length $2f+1$. The other pair exchanges $e,f$. If the parities differ, both same-color pairs are flexible: extend either connector by just one matching edge to obtain lengths $2e$ and $2f$. Both path constructions are simple because the connectors' interiors avoid either contact block. This is stronger for this matched two-contact geometry than the general four-port result, and does not use its small-shore residue conclusion.

The unproved step is a mechanism forcing one of these transfers to an **exact** power-of-two closing length. Other remaining cases include residual components with three or more contacts and contact with the reserved rim route. The prior comparison with the general four-port splice is an attribution, not a claim of priority.
