# A balanced cycle through many marks, avoiding one edge

12 December 2026, eg08. Partial result for [Erdős #64](https://github.com/1337isnot1337/solved-conjectures/issues/296). The application is to the parity of simultaneous physical length choices. There is no conclusion here about the position of a power of two.

Assign each edge of a graph a label in $`\mathbb Z/2\mathbb Z`$. A path or cycle has label the sum of its edge labels. A cycle is balanced if its label is zero. No assumption is made on the labels.

**Claim.** Let $G$ be finite, simple, cubic and 3-edge-connected. Specify an edge $f$ and mark $t\ge1$ vertices other than its ends. Some balanced simple cycle in $G-f$ contains at least

```math
                       t^{4/5}/100
```

marked vertices. In particular this applies to even cycles when all labels are one.

We use [Liu, Yu and Zhang, Theorem 1.1](https://arxiv.org/pdf/1708.08865#page=2) in a 3-edge-connected cubic graph. For $w$ marked vertices there is a simple cycle through a given pair of distinct edges with at least $w^{4/5}$ marks for adjacent edges and at least $c w^{4/5}$ marks in general, where $c=1/(8^{4/5}-6^{4/5})>1/2$. Their vertex weights here are indicators. For a graph with two vertices and three parallel edges use the two prescribed edges themselves. Auxiliary multigraphs allow two-edge cycles. One consequence we frequently use is that to **avoid** one edge with the adjacent-pair bound, it suffices to require the other two edges at one end.

## A window with two possible defects

We need an unsigned observation. Suppose $H$ is a connected bridgeless loopless subcubic multigraph with $w\ge1$ marked vertices, all trivalent. Suppose two vertices $x,y$, possibly the same, satisfy the following condition.

* Every two-edge cut with marks on both sides separates $x$ from $y$.

Then for any specified edge $e$ there is a cycle avoiding $e$ with at least $c(w/4)^{4/5}$ marks.

**Removing unmarked sides.** While a two-edge cut has an unmarked shore, replace this shore and the two cut edges by one edge joining the retained ends. A two-edge cut has connected shores by bridgelessness. The retained ends are distinct. If they coincided, an additional edge from their common vertex to the retained side would be a bridge, and if that side were just the vertex it could not contain a trivalent mark. Degrees at surviving vertices are unchanged. Every cut lifts by putting the deleted side with one particular retained end. This preserves bridgelessness and the condition on $x,y$, projecting any deleted $x$ or $y$ to that same retained end. If $e$ is removed, forbid the replacement edge. A cycle lifts by choosing a simple route through the replaced shore if used, so avoidance is preserved. Each operation reduces the order.

Now the graph is cubic, since a bivalent vertex would be an unmarked shore. Every remaining two-edge cut separates $x$ from $y$.

**The pieces form a path.** Orient the shores by taking the side containing $x$. Any two such sides are nested. Otherwise their two differences are nonempty and both omit $x,y$. Each has boundary at least two and the sum of their boundaries is at most the sum of the original two cut sizes by the cut inequality for differences. Both differences therefore give two-edge cuts, a contradiction. Distinct two-edge cuts cannot share an edge, since their symmetric difference would be a two-edge cut failing to separate $x,y$.

Split at all these cuts in their nested order. A split replaces the other side by an edge joining the two cut ends, called a virtual edge, on **each** side. Both pairs of ends are distinct by cubicity and bridgelessness. The two capped graphs are bridgeless cubic graphs. Every two-edge cut in one lifts, and no such cut uses a new virtual edge, since its lift would share a cut edge with the split. All remaining cuts are retained on one side or the other by nesting and edge disjointness. Thus we obtain a path of 3-edge-connected cubic pieces. Equivalently their vertex sets are the successive layers of the nested cuts. Intermediate pieces have two virtual edges and end pieces one, with none required if there was no split. The weights add without duplication. Two cycles using corresponding virtual edges glue into a single simple cycle by removing these edges and restoring the two real edges. The two paths so joined have disjoint vertex sets.

**Scoring marks.** First suppose $e$ lies inside one piece. If this piece has at least $w/2$ marks, use the adjacent-pair bound there avoiding $e$. Extend along every used virtual edge, taking a cycle through its mate in the next piece, and continue outwards. Otherwise take a cycle in that piece through all its virtual edges, avoiding $e$. This is possible since deleting $e$ leaves a bridgeless connected subcubic graph, hence a 2-connected graph. Two distinct prescribed edges of such a graph are on a common cycle, for instance by subdividing them and using the two-vertex cycle property. The two-vertex multigraph case is immediate. In every other piece use Liu–Yu–Zhang through the virtual edges, specifying any extra distinct edge when just one is required. Glue along the path. The total number of marks is at least $c(w/2)^{4/5}$ by subadditivity of the power.

If $e$ belongs to a splitting cut, choose the half of the path with at least $w/2$ marks and forbid its new end virtual edge representing this cut. The preceding argument in that half gives $c(w/4)^{4/5}$ marks. No part of the omitted half is needed. This proves the observation.

## Localizing all connections of an unbalanced cycle

Write $A=G-f$, which is bridgeless and 2-connected. Every two-edge cut of $A$ separates the ends of $f$. There is a balanced cycle through any **one** marked vertex $v$. Join its three neighbors by a minimal tree in $A-v$. The three routes from $v$ to the median of these neighbors along the three incident edges and the tree are internally disjoint. Two have the same label.

Assume the claim fails. Take by the adjacent-pair bound a cycle $C$ in $A$ with $p\ge t^{4/5}$ marks. It is unbalanced, and every balanced cycle in $A$ has fewer than $t^{4/5}/100\le p/100$ marks. By the preceding paragraph $p>100$. Put $r=\lfloor p/100\rfloor$.

For a path joining two distinct vertices of $C$, otherwise disjoint from $C$ and using no edge of $C$, exactly one of the two arcs of $C$ closes it to a balanced cycle. That arc has at most $r$ marks counting both ends, and the path has the same label as the arc. We call it the short arc. The other arc has more than $r$ marks, so the choice depends only on the two ends.

A bridge of $C$ here means a chord, or a component of $A-V(C)$ with its edges to $C$. Call the vertices of $C$ touched by the bridge its contacts. There are at least two distinct contacts by 2-connectivity. Each pair in one bridge has a short arc. All these arcs lie in a single interval of $C$ with at most $2r$ marks. Indeed fix a contact and take the union of short arcs to it in the two directions. This union is a proper path and has at most $2r$ marks. For any two contacts in it the intervening subpath must be their short arc since the other arc has at least $p-2r$ marks. Use this union as the support of the bridge.

Each bridge is balanced internally in the sense that every cycle off $C$ in it is balanced. Otherwise two disjoint paths from an unbalanced cycle there to $C$ exist by 2-connectivity. Truncate at the boundary of each cycle so that the interiors avoid both. They give two paths between the same contacts with opposite labels, which is impossible.

Call an edge of $C$ a gap if it belongs to no short arc. There are at most two gaps. Three would divide $C$ into three nonempty parts with no bridge joining distinct parts. Assign each bridge to its part. Each of the three parts so enlarged would have boundary two in $A$, whereas one of them misses both ends of $f$.

## Cutting out a balanced portion

Partition the vertices of $C$ into two contiguous parts by cutting two edges so the parts contain $`\lfloor p/2\rfloor`$ and $`\lceil p/2\rceil`$ marks. Split also at all gaps. Of the resulting at most four intervals, one interval $Q$ owns at least $w\ge t/4$ marks, where each off-cycle mark is assigned to one arbitrary contact of its bridge and each on-cycle mark to itself. Retain just these $w$ marks. For clarity, all sizes of arcs and extensions below are measured in the **original $p$ marks of $C$**, ignoring the assignments.

Enlarge $Q$ in each direction as far as possible, crossing no gap and adding at most $4r$ marks in that direction. The result is a proper path $J$ since $`\lceil p/2\rceil+8r\lt p`$. Keep $J$ and all bridges with support wholly contained in $J$. Add a new edge $e$ between the ends of $J$, forming $H$. The path has at least one edge. Indeed $w>1$, and if a single vertex owns several marks, some bridge touches it and has at least one other contact on a short arc from it. Every bridge touching $Q$ is retained. So is every bridge touching a short arc that contains an edge of $Q$. To see this, a short arc adds at most $r$ marks beyond the interval it meets, and the entire support of a bridge meeting that arc adds at most another $2r$. Neither crosses a gap. These enlargements fit in the buffer.

Every marked vertex retained in $H$ is trivalent. Edges at retained off-cycle marks have all been kept. Every contact edge at a marked vertex of $Q$ is kept, with $e$ replacing a missing cycle incidence at an end if needed. Neither end of $f$ carried a mark. The graph $H$ is bridgeless. In any retained bridge, an edge not itself on an internal cycle must have contacts on both sides of its removal, as otherwise it was a cut edge of $A$. The closed path $J+e$ connects those contacts.

All cycles in $H-e$ are balanced. Assign vertex labels along $J$ so each edge label is the sum of its endpoint labels. In each retained bridge the labels extend consistently, since all internal cycles are balanced and all paths between contacts off $C$ have the label of the short arc, which lies in $J$. For a chord this is just its own label. Summing around a cycle proves the assertion.

It remains to check the two-edge cuts required by the observation. Project each end of $f$ outside $H$ to the first vertex of $J$, leaving ends inside $H$ fixed. Consider any two-edge cut of $H$ separating retained marks.

* If $J+e$ is on one side, every vertex on the opposite side is internal to a retained bridge. All its incident edges in $A$ survive. This cut therefore separates the projected ends, by the two-edge cut property of $A$.
* Otherwise both cut edges are on $J+e$ and every bridge stays on one side. Since retained marks were assigned to $Q$, the cut must split $Q$. Some cut edge lies inside $Q$ and is covered by a short arc. The corresponding bridge is retained. The other cut edge must lie on that arc too, or the two contacts would be separated. In particular neither cut edge is $e$. The vertices of $J$ strictly between the cut edges, together with their attached bridges, have no missing incidences in $A$, by the buffer property. They form a shore of the same two-edge cut in $A$, away from both ends of $J$. Again the projected ends are separated.

The observation now gives a cycle in $H-e$ with at least

```math
                 c(w/4)^{4/5}\ge c(t/16)^{4/5}>t^{4/5}/100
```

marks. It is balanced in $A$, the desired contradiction.

## Finite checks and comparison

[Checker](check_eg08_parity.py), Python 3.14.6 and NetworkX 3.7. Pipe in the concatenation of `nauty-geng -cq -d3 -D3 N` for even $N$ from four through twelve, as graph6. I used eg16's existing lists. For each 3-connected input and each forbidden edge, set labels to zero on a spanning tree after deletion and enumerate the remaining signs. This suffices since adding a vertex potential at both ends of each edge preserves every cycle sum. Enumerate all simple cycles avoiding the edge. Take the family of their balanced vertex masks projected off the two endpoints, close it downward, then add one mark at a time in every possible way. The first layer reaching a marked set records exactly the minimum number missed by any balanced cycle. The script also compares this bitset operation to the direct definition for every pair of masks on up to four coordinates.

The research-host run covered 78 graphs, 1,308 forbidden-edge choices, 73,320 signings up to switching for those choices and 68,938,488 cases including all nonempty marked sets. The minimum of the maximum number hit on order twelve for $t=1,\ldots,10$ was respectively $1,1,2,2,2,3,3,4,4,5$. The claim passed. The threshold in the theorem demands only one mark at these small orders, so the computation gives no large-order verification of the window proof.

The routing problem here differs from the [compatible loss argument of eg09](https://github.com/1337isnot1337/solved-conjectures/blob/805471269b796d129a775a22efb10b38f3ed515a/research/erdos-gyarfas-conjecture/CIRCUMFERENCE-RESIDUES.md), which concerns changes from a given route, and from the [same-parity length comparison of EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/e155a5d33448fb81bd477a235b8a9efe9bbf1197/Research/Erdos64/work/astra63/parity_gap.md). The unsigned prescribed-edge bound used above is due to Liu, Yu and Zhang. The [spine note](EG08-SPINE.md#checks-and-overlap) records the common source screen. Additional searches on 12 December 2026 included [DataCite](https://api.datacite.org/dois?query=%22even%20circumference%22%20%22cubic%20graph%22), [Crossref](https://api.crossref.org/works?query.bibliographic=longest%20balanced%20cycles%20signed%20graph%20positive%20cycle%20vertex%20weighted%20circumference%20cubic), [Hexagon](https://hexagonmath.org/api/v1/works?q=signed%20graphs), [Zenodo](https://zenodo.org/api/records?q=metadata.title%3A%22balanced%20cycles%22), [OpenAIRE](https://api.openaire.eu/search/publications?keywords=%22long%20even%20cycle%22&format=json), GitHub issues on [signed graphs and balanced cycles](https://github.com/search?q=%223-connected%22+%22balanced+cycles%22+%22signed+graph%22&type=issues), [formal conjectures](https://github.com/google-deepmind/formal-conjectures/pulls?q=circumference+3-connected), the Omega tracker and the [Erdős 64 project history](https://github.com/EvanDashRust/Conjecture-Killers/tree/e155a5d33448fb81bd477a235b8a9efe9bbf1197/Research/Erdos64). GitHub code searches hit shared rate limits, and material outside the indexed collections may have been missed. No priority claim, independent mathematical review or Lean work.
