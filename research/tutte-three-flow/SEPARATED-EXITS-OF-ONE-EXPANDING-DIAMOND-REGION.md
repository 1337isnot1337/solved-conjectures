# Full ternary boundary at separated exits of one expanding diamond region

A diamond region has two input slots and two output slots per diamond. Internal arcs join output slots to input slots. It has $n\ge2$ diamonds and $t$ external inputs and outputs. The distance between sites below is undirected distance in the internal incidence graph. All boundary assignments are ternary, may contain zeros, and must have equal total input and output.

**If the region is strongly connected with undirected edge expansion $h>0$, every balanced word extends when all but at most one of its nonzero exits have owners pairwise farther apart than $O_h(t+\log\log(3n))$.** The incoming currents are arbitrary. If both directed boundaries of every smaller shore have size at least $b$ times its order, the required separation is only $O_b(\log(2t)+\log\log(3n))$. The formulas below give an explicit integer threshold and a deterministic construction. Each conclusion concerns a single region. [Physical lifting from disjoint exit cycles](EVERY-STRONG-DIAMOND-REGION-EXPANDS-ITS-TERNARY-BOUNDARY.md#a-one-pass-test-using-directed-cycles-through-the-exits).

In particular take **any** four-edge-connected four-regular undirected $h$-expander on $n$ vertices, with any Eulerian orientation. Open $t$ distinct arcs chosen uniformly at random. Each opened arc produces an exposed output at its tail and an exposed input at its head. For some $\alpha(h)>0$, when $1\le t\le n^{\alpha(h)}$ the resulting single region is strongly connected and realizes **all** $3^{2t-1}$ balanced words with probability at least $1-O_h(n^{-1/2})$. For $t=n^{o(1)}$ the failure probability is at most $n^{-1+o(1)}$. Simple triangle-free hosts give physical diamond assemblies with distinct native triangle banks: distinct diamonds share at most one site, and a triangle using three different diamonds would project to a triangle in the host.

## Routing short disjoint directed cycles

For a stronger geometric formulation suppose the strongly connected digraph has indegrees and outdegrees at most two. Choose an integer $a\ge1$ and $b>0$ such that
```math
   \min\{|\delta^+(U)|,|\delta^-(U)|\}\ge b|U|
                  \qquad (a\le |U|\le n/2).
```
We may decrease $b$ to at most two. For $k\ge1$ designated sites define the following integers, using logarithms to base $g=1+b/4$:
```math
\begin{aligned}
 L&=2(a+\lceil\log_g n\rceil+2),&
 A&=\max\{a,\lceil4kL/b\rceil\},
 \\ r&=a+\lceil\log_g A\rceil+1,&
 B&=\max\{A,\lceil4(kL+2k\,3^r)/b\rceil\},
 \\ s&=r+\lceil\log_g B\rceil+1,& R&=r+s+2 .
\end{aligned}
```
If the $k$ sites have pairwise distance at least $R$, there are vertex-disjoint directed cycles, one through each, each of length at most $L$.

Process the sites in any order. Forbid the already chosen cycles and the closed undirected radius-$`r`$ balls of all **later** designated sites. Earlier cycles avoided the current site's radius-$`r`$ ball. Their combined order is at most $kL$. The other protected balls have at most $`2k\,3^r`$ vertices altogether by the degree-four bound. In each direction grow a breadth-first ball from the current site in the remaining graph. If $U$ is the current ball, deleting $M$ vertices removes at most $2M$ arcs of a given direction from its boundary. When $a\le |U|\le n/2$ and $|U|\ge4M/b$, at least $b|U|/2$ arcs reach available new vertices. Each such new vertex has at most two arcs in the relevant direction. Thus one step increases the ball size by a factor of at least $g$.

Up to depth $r$ the ball meets no forbidden site, so strong connectivity first gives an increase of at least one per step until size $a$ or more than half the graph. It then grows by factor $g$. By depth $r$ it has reached size $A$ unless it has already passed half the graph. Through depth $s$ the other protected balls are too far away to intervene, since the centers have distance at least $r+s+2$. Only the earlier cycles need charging. The size at depth $r$ suffices to keep factor $g$, reaching size $B$ by depth $s$ unless half the graph was passed earlier. The size $B$ pays for both kinds of forbidden vertices, so the factor continues afterward. In particular each directional ball passes half the graph by depth $a+\lceil\log_g n\rceil+1$: after the initial additive steps the same factor applies at every scale.

The two balls have a common vertex other than their root whenever $n$ is even or at least one vertex is forbidden. In the remaining odd case both could first meet only at their root, but one additional step in the undeleted strong digraph then gives another intersection. Follow a forward path to that vertex and a backward path home. Erasing repeated internal segments yields a simple directed cycle through the root of length at most $L$. This completes the induction. No optimization over a collection of cycles is required.

For $a=1$ the formula gives $R=O_b(\log(2k)+\log\log(3n))$. More generally $R=O_b(a+\log(2k)+\log\log(3n))$, by taking logarithms of $L,A$ and then $B$. In the original incidence digraph with undirected edge expansion $h$, summing the two slot counts shows that the difference between the two directed boundary sizes of any shore has absolute value at most $t$. Thus one may take $a=\max(1,\lceil2t/h\rceil)$ and $b=h/4$. Apply the packing to every live exit except a possible last one; zero or one live exit already extends.

## Consequence for a physical minimum

Contract the physical diamond vertices of the chosen region in a simple quintic minimum, take any three-flow of the smaller contraction and restore the deleted edges outside the chosen diamonds with arbitrary nonzero currents. Assign each nonzero site demand to an exposed spine if one is available. At each remaining active physical site choose any one of its exposed ears. A diamond in a nontrivial strong region has an internal outgoing arc and therefore has at most one exposed ear. Distinct active sites consequently give distinct exit owners. Let $\ell$ be their number. If $\ell\le2$ the contraction already lifts. Otherwise compute $R$ with $k=\ell-1$ and form a graph on the chosen owners joining pairs of distance less than $R$.

**In a minimum, this graph has two disjoint edges or a triangle, for every choice of ears and every contracted flow.** If all its edges had one common endpoint, omit that owner's exit. The other owners are sufficiently separated, giving a rooted cycle packing and restoring the full flow. The same argument works with no close pairs. A simple graph whose nonempty edge set is pairwise intersecting is a star or contains a triangle. Thus this is a necessary local obstruction inside the individual strong region, including when its order is arbitrarily large. It does not exclude graphs with clustered exits. [Physical site allocation and the Hall obstruction](EVERY-STRONG-DIAMOND-REGION-EXPANDS-ITS-TERNARY-BOUNDARY.md#a-one-pass-test-using-directed-cycles-through-the-exits).

## Opening arcs of an Eulerian expander

Let the host be loopless and measure distance between two opened arcs by the minimum host distance between their endpoint sets. Put $r_0=\lceil4/h\rceil$. Suppose distinct opened arcs have distance at least $2r_0+1$. The degree condition and Eulerian orientation give each direction exactly half the original boundary on every shore, hence at least $\max(2,h|U|/2)$ on a nonempty smaller shore. We claim that after the openings **each direction still has at least $h|U|/4$ arcs**.

First take a shore connected in the original graph. With zero or one opened crossing arc, loss in either direction is at most half the original directed boundary by four-edge connectivity. If $j\ge2$ crossings were opened, their $j$ distinct endpoints inside $U$ have disjoint radius-$`r_0`$ balls in the induced graph on $U$. Each ball contains at least $r_0+1$ sites along a path toward another such endpoint. Hence $j\le |U|/(r_0+1)\le h|U|/4$. Apply the result to each original connected component of an arbitrary smaller shore and sum. In particular the remaining digraph is strongly connected. Distances can only increase when internal arcs are opened.

Use $a=1,b=h/4$ and the routing threshold $R$ for $k=t$ to cover all exits at once. Separation by $d=\max(2r_0+1,R)$ in the host suffices for the resulting region to realize every balanced word. For any given host arc, at most $`16\,3^d`$ other arcs have an endpoint at distance less than $d$ from its endpoints. There are $2n$ arcs, so a union bound gives failure probability at most
```math
                  \min\!\left(1,\binom{t}{2}\frac{16\,3^d}{2n-1}\right).
```
Since $d=O_h(\log(2t)+\log\log(3n))$, the bound is $O_h(t^{C_h}\log^{C_h}(3n)/n)$ for a constant $C_h$. Taking any sufficiently small fixed $\alpha(h)>0$ gives the claimed $O_h(n^{-1/2})$ bound. Every construction uses the ordinary digraph of the host and the five actual edges of each diamond. The finite replay checks 1,328,362 cut comparisons on all 39,202 smaller nonempty shores of a four-by-four torus, including shores of half the order. On 22 openings of four-by-four and five-by-five tori, the explicitly found cycle packings lift all 17,010 balanced boundary words. These examples use the cycles found by search directly. [Exact cut, directed-cycle and native assignment checks](verify_separated_diamond_exits.py).
