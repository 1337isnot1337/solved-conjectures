# Cycle lengths in stretched rail strips with bounded skew

**Status:** unranked structural partial for [Erdős–Gyárfás](https://www.erdosproblems.com/64), [tracking issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Complete author proof for the specified corridors. No priority claim, independent mathematical review, or resolution of the general conjecture.

A **stretched rail strip** consists of disjoint indexed sites on finitely many rails. Consecutive sites of each rail are joined by a vertical path of positive integer length; interiors of all these paths are pairwise disjoint and avoid every site. A rung is a single edge between sites on different rails at the same index. Rung sets may be arbitrary, including partial matchings or empty levels. Other edges of the ambient graph are ignored. Let Aₓ(i) be the distance along rail x from level 0 to level i. Assume the clock of one reference rail A(i) has increments in [1,K], and the pairwise differences |Aₓ(i)−Aᵧ(i)|≤D for all rails and levels. The vertical paths may have different lengths; the condition is on **cumulative** skew, not equality of seam lengths.

## The infinite theorem

Suppose the strip is one-sided infinite and consider the graph on rail labels of rung edges occurring infinitely often. Take a connected component J with at least three rails. Suppose that levels containing at least one rung of this component eventually have bounded gaps. These hypotheses hold for any such component in a full-rung-matching strip after removing the finite prefix of nonrecurrent rung edges.

For every unordered recurrent rung xy retain each parity label
`1 + Aₓ(i) − Aᵧ(i) mod 2` that occurs infinitely often for that rung. The label is independent of the direction modulo two. Call this signed rail graph **balanced** if there is a potential b from the rails to the bits such that every retained label on xy equals b(x)+b(y) modulo two. If balanced, the tail on this component is bipartite and contains simple cycles of **every sufficiently large even length**. If unbalanced, it contains simple cycles of **every sufficiently large length**, even and odd. In particular both cases force an actual power-of-two cycle. A finite bipartite version with explicit conditions appears below.

## 1. Physical length and even return budgets

Start at a rung on level 0, relabeling the chosen tail origin if necessary. If clocks are re-zeroed after a discarded prefix, use twice the former skew bound when needed; the change of parity labels is a vertex-potential switch, which does not change balance. Follow two tracks on its two rails. At any internal level allow at most one track to use one rung from an occupied to a vacant rail. Between levels both tracks advance. Sites and path interiors then give two disjoint simple physical paths, even if the physical vertical lengths differ. At a terminal rung near or above the preparation segment they form a single simple cycle. If the terminal rails at index n are u,v, and the moves are x→y at levels i, the cycle length is

```math
A_u(n)+A_v(n)+2+
\sum_{x\to y\,\text{at }i} (1+A_x(i)-A_y(i)).
```

To verify it, telescope each vertical segment along its own rail, then collect the start and end clock terms on both sides of a horizontal move. The lower and upper rung contribute two; start clocks are zero. The hypothetical move cost in parentheses may be negative, but the formula counts a physical cycle of positive length.

A **two-edge return budget** has a particularly robust meaning. Fix an initial occupied rail x and vacant rail y. If xy occurs at two levels j<k with the same value of Aₓ−Aᵧ, move x→y at j and y→x at k, and leave the other track alone. Both paths are disjoint and the occupied pair returns to its original rails. The length formula gives exactly **two extra edges** compared with just waiting along both rails. The actual vertical paths traveled can vary. Disjoint time intervals of this kind can each be used or skipped, giving every even supplement up to twice their number.

## 2. Choosing terminal pairs and using the two parity cases

The ordinary two-token graph on a connected rail component with v rails is connected. To see it, along a rail-graph path do adjacent transpositions in order and then back excluding the last edge; omitting swaps of equal occupancies implements an occupied-vacant endpoint exchange. At most two exchanges suffice between any two pair states. Thus a shortest state path has at most d=binom(v,2)−1 moves. Each finite prescribed sequence of moves, with any designated recurrent edge-parity types, can be run in order by waiting for their successive occurrences. For each possible terminal edge choose some such path from the initial pair; the number of possible terminal pairs is finite. Fix one route for each and then wait on its terminal rails. For all levels after the latest completed route, every available terminal rung in the chosen component has a witness with at most d moves outside the return budgets or parity adjustment. Every base length L(n) satisfies

```math
|L(n)-2A(n)|\le M_0= 2+2D+d(1+D).
```

The first two terms bound the end-rung contribution and terminal clock differences; skew bounds each apparent move cost even when its time changes.

In the **balanced** case the coloring at site (x,i) is Aₓ(i)+b(x) modulo two. Extend it along vertical paths. Every retained rung type joins opposite colors, so after discarding the finitely many other types all cycles constructed in the component are even.

In the **unbalanced** case there is a cycle of rail edges with odd total label, allowing a 2-cycle if the same rung has both labels. This follows by assigning a potential along a spanning tree and finding an edge that violates it. If the odd-label cycle leaves a rail outside, one token can follow the cycle while the other waits outside it; this also handles parallel opposite labels. If the cycle uses every rail, put the two tokens on its rails and use each directed edge of the cycle once, in a legal order. At a vertex initially occupied require its departure before its arrival, and at a vacant one require arrival before departure. These precedence constraints form an acyclic orientation of the edge-dependency cycle, since there is at least one vertex of each type. Their topological order moves a token into a hole at each step and returns the occupied set to itself. The total label is odd. Route to this configuration and back, choosing the same retained type on each forward move and its reverse, so their contributions have even sum. The resulting optional return from the initial pair uses at most 2d+v moves and has **odd** apparent cost. Run it at chosen finite times before the terminal routes; skipping it keeps the initial pair identical. Its cost may be signed, but has absolute value at most (2d+v)(1+D).

## 3. Filling exact lengths despite clock gaps

Choose J_gap bounding the gaps between available terminal levels. Let M=M₀ in the balanced case and M=M₀+(2d+v)(1+D) in the unbalanced case. Prepare B=K·J_gap+M independent two-edge return budgets before the optional parity return and the terminal routes. This is possible: pick a recurrent edge crossing the original occupied/vacant boundary; it exists by connectivity and v≥3. Its integer clock difference lies in a finite interval, so one exact difference recurs infinitely often. Pair successive selected occurrences into ordered disjoint intervals. This preparation is not circular: d,D,K and the resulting uniform overhead M were fixed before any route times were chosen.

For any sufficiently late terminal level n choose one available rung. In the unbalanced case choose to use or skip the prepared odd return so that the baseline cycle has the desired parity; in the balanced case all baselines are even. In either case `|L(n)−2A(n)|≤M`. Along the increasing sequence of terminal levels the baselines tend to infinity and can jump upward by at most 2K·J_gap+2M=2B. They need not be monotone. For any target length of the chosen parity beyond the first baseline, take the level just before the first baseline **strictly exceeding** the target. Its deficit is an even nonnegative integer at most 2B. Spend exactly half the deficit in two-edge returns. All return/route intervals were separated in time, so the resulting graph cycle is still simple.

## 4. A finite certificate with only local mixing and partial rungs

For the finite bipartite case let v≥3, Q=binom(v,2), d=Q−1, M=2+2D+d(1+D), and choose a positive upper bound J_gap on consecutive terminal-level gaps. Put B=K·J_gap+M and t=2(v−2)(2D+1). At the lower level take any rung. Suppose that after it there are at least B(t+1)+Q disjoint consecutive interior windows, **each of whose rung union is connected on the same v rails**. There need not be a rung at every preparation level, nor a perfect matching anywhere. Following those windows, let terminal levels a=n₁<…<nⱼ=b have usable rungs, and gaps at most J_gap. Then every even integer in

```math
[,2A(a)+M, 2A(b)-M,)
```

occurs as a simple cycle length, whenever the interval is nonempty. In particular it contains a power of two if 2A(b)−M is strictly greater than twice the lower endpoint 2A(a)+M.

For each group of t+1 mixing windows choose a crossing rung from the original pair to its complement (possible by connectivity of the union). Its type consists of its oriented endpoint pair and its integer clock difference. There are at most t types, so two distinct windows in the group share one. Use those levels for one optional two-edge return; the groups are disjoint. After these B groups, use the last Q mixing windows to route. The family of reachable unordered pair states grows monotonically by waiting. If it does not grow over one full connected window, it is closed under every static token move in that window’s union and hence is all Q states. It cannot grow over all Q windows since it started nonempty. To bound move counts, for each pair remember an earliest discovery and choose a predecessor from the previous level when it was first discovered. Tracing backwards strictly decreases discovery time, and never revisits a pair. Thus at most Q−1 horizontal moves suffice for each terminal pair. This argument uses **actual** reachable sets, not merely an abstract path that might use rung edges in the wrong order. With a bipartite graph all baseline cycles are even; the same bounded jump and return-budget proof applies in the stated interval.

## Limits, attribution, and checks

Bounded vertical edge lengths alone do not give this result without mixing. A two-rail ladder with every vertical step subdivided to length two has only cycle lengths 4d+2, d≥1: every simple cycle crosses every separator between its two endlevels on both rails, so only the end rungs are used. The example has degree-two internal vertices, not minimum degree three. A general minimum counterexample is not shown to contain a bounded-skew corridor with the required mixing or recurrent component. The new proof is a transfer criterion when rails have already been found, rather than an embedding theorem or a proof of Erdős–Gyárfás.

Token connectivity is classical ([Fabila-Monroy et al.](https://users.monash.edu/~davidwo/papers/TokenGraphs-arXiv.pdf); [Fernandes et al.](https://arxiv.org/abs/2410.20189)). Signed balance and signed token graphs are established subjects ([Harary](https://doi.org/10.1307/mmj/1028989917); [On token signed graphs](https://doi.org/10.1007/s10801-025-01416-4)). The temporal proof here uses integer clock cancellation to buy exact even length changes and implements an odd signed return with real disjoint paths. [Full rail strips](https://github.com/1337isnot1337/solved-conjectures/blob/c3c15562934d07d58c7bdcd075880e92c005fb9d/research/erdos-gyarfas-conjecture/FULL-RAIL-STRIP-CYCLES.md) instead use unit vertical edges. [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594), [Tranquilli](https://arxiv.org/abs/2608.02675), and [MathLab](https://hexagonmath.org/pdf/2612.01080v1) have different hypotheses and conclusions. No earlier equivalent bounded-skew transfer was identified in this bounded search. The [replay](verify_stretched_rail_strip.py) checks actual expanded cycles, unequal seam clocks, even and signed-odd returns, and finite partial-rung mixing.

A [terminal-clock extension](RAIL-TERMINAL-CLOCKS.md) removes global skew in an infinite corridor when its designated end clocks and local return opportunities obey separate conditions. [Unequal-rate replay](verify_rail_terminal_clocks.py).
