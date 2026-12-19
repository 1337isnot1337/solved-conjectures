# A metric estimate for bridges of a longest line

Research note for [Erdős–Gyárfás, issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296), worker eg17, 12 December 2026 UTC. Written candidate, no independent review or formal verification. The metric estimate is finite. The application uses the written local results identified in [the longest-cycle rooting argument](EG17-CYCLE-ROOTS.md).

## The estimate

Let $P=(p_i)$ be a simple path or double ray in a simple 3-connected graph $G$. Suppose every simple path from $p_i$ to $p_j$ with interior off $P$ has length at most $|j-i|$. This holds for a longest path between specified terminals. Let $H$ be a finite component of $G-V(P)$ with first and last contacts $p_0,p_N$ on $P$ after shifting indices. Write $m$ for the number of edges between $H$ and $P$. Let

* $d$ be the length of a shortest $p_0$–$`p_N`$ path through $H$ with interior in $H$,
* $r$ be the length of a shortest such passage allowing intermediate visits to $p_i$ for $0\lt i\lt N$, using only edges of $H$ and its edges to $P$.

Then

```math
                 r\le d,\qquad 2d+r\le N+O(m).
```

One may take $N+4m+8$ on the right. All degrees are unrestricted. The distinction between $d$ and $r$ is important. The closing route must miss the inside of the line segment. A route **replacing** a segment can revisit its discarded sites.

### Through a single block

Take neighbours $x,y$ in $H$ of $p_0,p_N$ minimizing $D=\mathop{\mathrm{dist}}_H(x,y)=d-2$. If $D=0$ the claim follows at once. Otherwise follow the block chain from $x$ to $y$, including bridges as two-site blocks. The first and last sites of a chain block are denoted by $a,b$. Its length contribution $l$ is their distance inside it. Place the blocks as consecutive intervals $[s,e]$ of lengths $l$ in $[0,D]$. These lengths sum to $D$, since every $x$–$`y`$ path goes through the chain, and shortest passages concatenate.

There are at most $m-1$ bridge blocks along this chain. Deleting these bridges splits $H$ into one more component than the number of deletions. Each resulting component must touch $P$. For the intermediate ones otherwise deleting the at most two neighbouring bridge ends outside the component isolates it. The end components contain $x$ or $y$.

For every nonbridge block select one **representative** $u$, a neighbour in $H$ of some $p_t$, projecting to $z$ in the block other than $a,b$. Projection means the point itself in the block, or the unique vertex where its off-block part attaches. Such a choice exists because deleting $a,b$ cannot isolate any remaining part of the block from $P$. Record the row

```math
 (t,s,e,A,B),\qquad A=\mathop{\mathrm{dist}}_H(u,a),\quad B=\mathop{\mathrm{dist}}_H(u,b).
```

In particular $|A-B|\le l$. There is a simple path from $u$ to $a$ of length at least $l+B$ and one to $b$ of length at least $l+A$, using just the branch of $u$ and the block.

To prove this, take a cycle in the block through $a,b$ whose interior off these two vertices meets the component of $z$ after their deletion. If only one component remains, use any such cycle through $a,b$. Otherwise each component touches both vertices by 2-connectivity, so use one arc through the component of $z$ and one through a different component. Start at $u$, go through $z$ and reach the cycle first at a point other than $a,b$, avoiding these two until contact. To finish at $a$, pass through $b$ along the arc containing the contact and then traverse the other arc back to $a$. Up to $b$ the path costs at least $B$ and the other arc costs at least $l$. Interchange the two ends for the second assertion.

### Reading the estimates in path order

For orientation, suppose no two edges to $P$ land at the same site. Project the ordered contact list onto a given block. Longest simple path length is a metric. Indeed attach a third site to a longest path by a stem first meeting it at one point. The two resulting paths to that third site together have at least the original length. The projected list begins at $a$, ends at $b$ and visits $z$. By this triangle inequality and the two arc comparisons inside the block (start at $z$), the sum of longest lengths between consecutive projections is at least $3l$ for every nonbridge block. A bridge contributes at least one. For any consecutive contacts the block contributions add, since those with distinct projections lie on their own block chain and the choices concatenate at cutvertices. Adding the two contact edges per gap pays for the at most $m-1$ bridges. Thus $N\ge 3D$ in this case.

Repeated contacts at the same site preclude this argument. The next steps treat them without changing the order on $P$ or counting a closed walk as a simple path.

### Rows for repeated contacts

Include an initial row $(0,0,0,0,0)$ at $x$ and a final row $(N,D,D,0,0)$ at $y$. We will also need

* a row of label $q\ne 0$ starting at coordinate zero,
* a row of label $v\ne N$ ending at coordinate $D$.

For the first take the first block with ends $x,b$. In $`G-\{p_0,b\}`$ the vertex $x$ still reaches $P$. Follow a path to its first contact. This gives either an eligible representative inside the first block, or a contact whose neighbour $u$ projects to $x$. In the latter case add a row at coordinate zero with $A=B=\mathop{\mathrm{dist}}_H(x,u)$, after the initial row. This works also for a bridge first block. Use the reversed construction at $y$, putting any additional row before the final row. If there is just one nonbridge block and it is the whole chain, choose a representative projecting strictly inside with label other than $0,N$ if possible. Otherwise some contact with a different label projects to one of the ends, since the deletion of $p_0,p_N$ cannot isolate $H$. This gives one of the two required rows at that end, and the construction for the opposite end is free to use the single interior representative. Thus we never need two rows in the interior of one block.

List all rows in block order. Put $L_i=s_i-A_i$, $R_i=e_i+B_i$ for row $i$. For two different rows $i$ before $j$ with distinct labels $t_i,t_j$, we have

```math
     |t_i-t_j|\ge R_j-L_i,\qquad |t_i-t_j|\ge R_i-L_j .
```

Indeed use the long path towards the right end of the earlier block and towards the left end of the later one, joined by the intervening block passages. The result is simple by the block decomposition, with a singleton allowed at a shared endpoint. For a row of zero extent just use its stem. Two rows at the same end coordinate consist of the end itself and at most one extra stem. The two contact edges turn this into a path with interior in $H$, so the assumed length bound gives the first inequality, even with two edges to spare. The second follows from $|A_i-B_i|\le e_i-s_i$ and its counterpart at $j$, since $s_j\ge e_i$.

For each occurring label $t$ take its first row $i$ and last row $j$ in block order. Use the interval

```math
 I_t=[L_i,R_j],\quad W_t=R_j-L_i,\quad C_t=(L_i+R_j)/2,
 \qquad J_t=[s_i,e_j].
```

Write $V$ for the sum of the positive **drops** of $C_t$ between consecutive occurring labels in increasing order. The preceding comparison for the opposite endpoints of any two $I_t$ gives

```math
 |t-t'|\ \ge\ (W_t+W_{t'})/2+|C_t-C_{t'}| \qquad(t\ne t').
```

Since $I_0$ starts at zero and $I_N$ ends at $D$, summation gives

```math
 N\ge D+\sum_{0\lt t\lt N} W_t+2V. \tag{1}
```

Only occurring labels are summed. For an interior label $t$ the amount $W_t$ pays for the extent of $J_t$ and an alternative walk between its ends of cost at most $A_i+B_j+2$. Here the extra two edges will be accounted for separately. Follow a shortest route to the first representative, go through $p_t$ to the last one and continue along a shortest route to the far end. The route may temporarily repeat sites. No edge of $P$ is used, and no extreme contact is visited.

### Paying for the end labels

Put $J_0=[0,L]$ and $J_N=[R,D]$. We have $C_0\ge L$ and $C_N\le R$. Indeed for the last row of label zero the representative is itself a neighbour of $p_0$. Its route to $y$ via the right end of its block has length $B_j+D-e_j\ge D$ by choice of $x,y$. Thus $B_j\ge e_j=L$. The other end is symmetric.

Write $T=\sum_{0\lt t\lt N} W_t+2V$. We show that this budget suffices to cover all nonbridge block intervals by intervals on $[0,D]$, paying both their extent and the cost of a walk between their ends (apart from the extra two edges just described per used label). An interval given twice its extent uses the original geodesic as its walk.

If $q=v$ the common label is interior and $J_q$ covers the full chain. Otherwise $W_q\ge 2C_q$ and $W_v\ge2(D-C_v)$ for interior $q,v$, since $J_q$ begins at zero and $J_v$ ends at $D$. In these last inequalities count the available width as zero for $q=N$ or $v=0$. The inequalities still hold, since then $R=0$ or $L=D$, respectively.

If $L>R$, we have $C_0>C_N$ and $V\ge C_v-C_q$. If $v$ occurs before $q$ in label order, use the drop between them. Otherwise use the sum of the drops from $0$ to $q$ and from $v$ to $N$. Hence $T\ge 2D$ and the whole geodesic suffices.

Suppose $L\le R$. Keep all the interior $J_t$. If $L>0$, then $q$ is interior, since $q=N$ would imply $R=0$. If $J_q$ does not already cover $[0,L]$, replace it by $[0,L]$ using $2L$ units. This enlarges the covered set, and the extra cost is at most $2\max(0,L-C_q)$. Likewise for $R\lt D$, replace $J_v$ by $[R,D]$ if needed with extra cost at most $2\max(0,C_v-R)$. These extra costs together are at most $2V$. The first charges only downward variation at heights below $L$, since $C_0\ge L$, and the second only heights above $R$, since $C_N\le R$. They cannot charge the same portion of a drop. This covers the end intervals too.

### One physical shortcut

Add intervals for any uncovered bridges, paying twice their length. The total extent plus total walk cost in the cover is at most $T+2m+2(m-1)$, counting also the two contact edges per used label. To see why overlaps are harmless, think of each walk as a directed edge from the left to the right end of its interval. On a block of length $l$ covered $k$ times add $k-1$ copies of its geodesic directed backwards. Every cut between consecutive chain sites has net flow one towards the right. The directed edges therefore contain a walk from $x$ to $y$ of length at most the sum of the walk costs plus the total covered extent minus $D$. Use the physical walks, prepend and append the extreme contact edges, and erase loops. This gives

```math
 r\le T+4m-D,\qquad
 2d+r\le D+T+4m+4\le N+4m+4 ,
```

as claimed. We use only this upper bound on a physical shortest path. The covering walks themselves need not be simple.

## Consequence for fixed treewidth and degree

**Claim, using the cited written routing inputs.** Fix maximum degree $\Delta$ and treewidth $w$. There are constants $L,c_0,\epsilon>0$ depending only on those bounds with the following property. Suppose a finite connected simple graph satisfying the two bounds has a longest cycle or a longest path between specified terminals on $c\ge c_0$ vertices. Suppose after deleting at most two vertices, every component of a disconnected remainder meets a given set $D_0$ of at most $\epsilon c$ sites. Then the graph contains at least $\epsilon c$ vertex-disjoint simple dyadic cycles of length at most $L$.

In particular this applies to all sufficiently large 3-connected graphs at the fixed bounds, with $D_0$ empty. Unbounded order implies unbounded diameter by bounded degree, and a cycle through a diametral pair has at least twice their distance. No effective order threshold or exclusion of smaller orders is implied.

Suppose otherwise. For $j\to\infty$ take $L=j$, $c_0=j$ and $\epsilon=1/j^2$. A maximal packing hits all dyadics of length at most $j$ at a vertex cost at most $c/j$. Apply [the uniform longest-cycle or longest-path limit](EG17-CYCLE-ROOTS.md), including its sparse exception version. This gives a one-ended 3-connected dyadic-free graph of the same degree and width bounds, with one stationary unit double ray $P=(p_i)$. Every component off $P$ is finite. The length bound of the metric estimate holds. We work on an ergodic component of the shift along $P$, adjoining invariant tie labels where choices are needed. We use stationarity only along the line.

### A supply of intervals

For each component $H$ off $P$ take the closed index interval between its first and last contacts. Also take the interval of every nonconsecutive chord of $P$, with $d=r=1$ and $m=2$. Use only one interval per component or chord. There are intervals covering every given finite central segment with both ends arbitrarily far away. Indeed the two remote tails join outside that segment by one-endedness, and a step between successive contacts with $P$ crosses the segment.

Along any sequence of intervals containing zero with spans $N\to\infty$, we have $m=o(N)$ almost surely. For an integer $h$ mark the indices incident with some component or chord of span at least $h$. The probability that the origin is marked decreases to zero by finiteness of every component and bounded degree. By the two one-sided ergodic averages this bounds the upper density along any such intervals for each fixed $h$. Each index pays at most $\Delta$ incidences. Take $h\to\infty$. Each bounded set of indices meets only finitely many components **at their contacts**, so the endpoints of these growing enclosing intervals escape in both directions.

Define $\eta$ as the liminf of $r/N$ over enclosing intervals as $N\to\infty$. This value is invariant under shifting the origin and so is constant almost surely. The estimate gives $0\le\eta\le 1/3$. Choose a sequence of enclosing intervals with $r/N\to\eta$ and, after extraction, $d/N\to\gamma$. Then

```math
                  \eta\le\gamma,\qquad 2\gamma+\eta\le1.
```

### Attaining the interior lengths

Fix any sufficiently small $\delta>0$. In each sufficiently large enclosing interval of the chosen sequence, use an outside closing path of length $c'$ through its component, or the chord itself. We claim that every even integer in

```math
             [\,c'+(\eta+\delta)N,\ c'+(1-\delta)N\,]
```

is attained by a physical simple cycle. The same internal choices work for any such closing path. Here are details of the interval selection and exact adjustment, adapting [EvanDashRust's two-scale construction](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/StationarySpineShortcuts.md).

Call an interval cheap if $r\le(\eta+\alpha)N$ for a small fixed $\alpha>0$. Almost surely every gap of the line is under arbitrarily long cheap intervals. Given a fixed integer $k$ we can choose $k$ bounded bands of spans, each covering at least $1-\alpha$ of the gaps in stationary mean by cheap intervals. Indeed prescribe a lower bound, take the upper bound sufficiently large by monotone convergence, then take the next lower bound larger than $2k/\alpha$ times the preceding upper bound plus $2k/\alpha$. All bands are fixed before using the growing outside interval. Denote the largest permitted span by $M$.

Reserve a fixed bounded central part of $P$ for exact adjustments as follows. By the physical peripheral collar argument in [the spine proof](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/StationarySpineShortcuts.md) and [CollaredPeripheralQuotient](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/CollaredPeripheralQuotient.md), some bounded path menu recurs with positive frequency along the line. Its difference gcd is two if the ambient graph is bipartite and one otherwise. Include the first-to-last line segment of the collar as a further option. Shield all indices of that segment and all contacts of every off-line component meeting the collar. These are finite sets. By countability and stationarity, one fixed bound on the whole shield and one fixed menu work at positive frequency. We can choose any fixed number of disjoint such shields, taking their interval hulls. Their physical supports do not interfere. Reserve enough copies to get an interval of width greater than $2M+4$ in their sum, of step two in the bipartite case and one otherwise. For example, take differences from the minimum and use a fixed nonnegative combination for each reachable residue modulo one positive difference, then add repetitions of that difference. The number of copies may depend on $M$ but does not grow with $N$. Include the entire reserve in a single fixed central interval. For large $N$ the outside component misses these supports.

Select cheap intervals inside the closing interval from the largest band down, avoiding the reserve and the two closing endpoints. Exclude intervals sharing even an endpoint with an earlier choice. In each band take a longest remaining interval and repeat to exhaustion. Each interval of span $l$ removes intervals whose union lies in at most $3l$ unit gaps. For each band the initial coverage inside the closing interval is at least $(1-\alpha)N-o(N)$ by ergodicity and bounded endpoint losses. If earlier choices cover $b$ gaps, discarding intervals meeting them loses at most $b+\alpha N$ gaps. Indeed each earlier choice costs additionally at most twice the present maximum span plus two, and their number is at most $N$ divided by the smallest earlier span. Thus the new covered total is at least

```math
                  b+\frac{(1-2\alpha)N-b-o(N)}{3}.
```

By taking $\alpha$ small and then $k$ large, the uncovered fraction can be made arbitrarily small. Take both parameters to give coverage at least $(1-\delta/3)N$ with $\alpha\lt \delta/3$.

The paths of length $r$ replace their private line intervals independently. They can visit discarded interior points of $P$. Distinct intervals use different off-line components or chords, and the shields protect the adjustment paths. There is no crossing of supports with the closing path. All choices therefore yield simple cycles. Each saving is at most $M$ and in a bipartite graph is even. Adding these optional savings one at a time to the reserved interval leaves no gaps of its step. In the bipartite case every cycle is even. The total available saving is at least $(1-\eta-\alpha)(1-\delta/3)N$. The reserve changes the top and bottom by bounded amounts only. This proves the claim.

### The borderline and the second rooting

With $c'=d$ the endpoint ratio of the attainable interval exceeds two for small enough $\delta$ and large enough $N$ whenever $\gamma+2\eta\lt 1$. This supplies a power of two of length tending to infinity. Since $\eta\le\gamma$ and $2\gamma+\eta\le1$, the only remaining case is

```math
                    \gamma=\eta=1/3 .
```

Here we need an additional outside closing path. Its normalized cost should be strictly between $1/3$ and $1$. We show that such a choice exists along a subsequence, with both inequalities bounded away from equality.

The enclosing objects are now actual nonempty components. Form the finite graph consisting of $H$, its two extreme contact sites, and all edges from $H$ to those two sites. Let $Q$ be a longest path between those sites in this graph with length $b$. Then $d\le b\le N$. The graph has the same fixed degree and treewidth bounds. It is dyadic-free as a subgraph of the limiting physical graph. Mark the two extreme sites and all neighbours in $H$ of any site on $P$. There are at most $m+2=o(b)$ marks. A component after deleting at most two sites which misses all marks would be cut off from the rest of the ambient 3-connected graph, impossible. Thus the sparse exception version of [the longest-path limit](EG17-CYCLE-ROOTS.md) applies a second time. This uses **only** the preceding reduction to one line and finite exterior components, independently of the metric estimate and of the claim now being proved.

A stationary limit along $Q$ has a finite strictly shortening detour somewhere. A chord suffices. Otherwise take a finite component off the new line. It contacts at least three distinct line sites by 3-connectivity. Choose a tree inside it with three contact edges to these sites as leaf edges, trimmed to three arms. The three lengths between pairs of tips cannot all equal the corresponding line spans. In line order, the sum of the first two tree lengths exceeds the third by twice the positive middle arm, whereas the two consecutive spans sum to the entire span. Since no path exceeds its span, some path is strictly shorter.

Consequently some bounded radius and bounded span witness a shortening beginning at the uniform line root with positive probability. This follows by stationarity and countable union over indices and bounds. The finite test transfers to a positive proportion of sites of $Q$ on a subsequence. Greedily choose a linear number of the resulting shortcuts with disjoint closed line intervals and disjoint physical supports. At fixed radius and degree the conflict count per site is bounded, since both the line segment and the detour lie in its bounded ball. Their savings are positive bounded integers and can be taken independently.

Pass to a further subsequence with $b/N\to\beta$. If $1/3\lt\beta\lt1$ use $Q$ itself. The case $\beta=1/3$ is impossible since linearly many unit savings would contradict $d/N\to1/3$. If $\beta=1$, apply shortcuts up to a fixed sufficiently small positive fraction of $N$ in total savings, overshooting by at most a bounded amount. This gives the desired second closing cost $c'$ with $c'/N\to\theta$ strictly between $1/3$ and $1$.

For the shortest and this second closure the two normalized attainable ranges, before the arbitrarily small endpoint losses, are

```math
           [2/3,4/3]\qquad\text{and}\qquad [\theta+1/3,\theta+1].
```

They overlap strictly and their combined endpoint ratio is strictly larger than two. Choose $\delta$ small enough to preserve both strict inequalities. The ranges consist of all even integers in the corresponding actual intervals. They contain a power of two for large $N$, the last contradiction.

### Scope

The conclusion rules out a **growing sequence** with the stated simultaneous degree, width, sparse boundary and sparse short-dyadic properties. It supplies neither a finite cutoff nor the conjecture at all orders. The treewidth bound in [the initial note](EG17-WIDTH.md) grows with size, so it does not by itself meet the fixed-width hypothesis used here.

### A linear number of short disjoint cycles

Fix the upper bounds $\Delta,w$ on degree and treewidth. Subject to the written inputs in [the rooting note](EG17-CYCLE-ROOTS.md), there are constants $\epsilon>0$, $L$ and $n_0$ with the following consequence. A finite **connected** simple graph of order $n\ge n_0$ within these bounds contains at least $\epsilon n$ vertex-disjoint dyadic cycles of length at most $L$ if it has a set $D$ of at most $\epsilon n$ sites satisfying the sparse exception condition. In particular this holds for 3-connected graphs, taking $D$ empty. As in the rooting note, whenever deleting at most two sites leaves a disconnected graph, every remaining component must contain a member of $D$.

Here is a useful first consequence in units of the specified-terminal longest path length. For each **fixed** $r$ there is an $s$ such that with $|D|\le r$ and order at least $s$ we obtain one dyadic cycle. Otherwise take a sequence of arbitrarily large counterexamples to this assertion within the fixed bounds. Use endpoints realizing their diameters, which diverge by bounded degree. Then the longest paths between these endpoints have orders tending to infinity and the exceptional counts are negligible compared with those orders. The sequence is excluded above. This use of the preliminary bound needs no information on $s$ as a function of $r$.

Apply the [decomposition cutting argument](EG17-CYCLE-ROOTS.md) with mass one on **every** vertex and threshold $M\ge 4(w+1)$, to be fixed later. Delete the two end bags of every cut, at cost $|Z|\le A n/M$ for a constant $A$ depending only on $w$. Each component $U$ of $G-Z$ has at most $M$ vertices. Give it the inherited marks in $D$ and mark every site touching $Z$. This is a valid exceptional set. Indeed a component after at most two deletions which contains none of these marks has no edge out of $U$ and must be a whole component in the original graph after those deletions. A second part left in $U$ contradicts the assumption on $D$.

Take $n\ge M$ and $|D|\le n/M$. There are at most $1+\Delta |Z|$ components by connectivity, and the sum of their mark counts is at most $|D|+\Delta |Z|$. Thus each count is at most $Bn/M$ for $B=1+\Delta A$, where the two counts here are the number of components and the total number of marks. Components with more than $r=\lceil 8B\rceil$ marks cover at most $n/8$ vertices. Those of order below $s=s(r)$ cover at most $sBn/M$ vertices. Now fix $M$ so large that the latter quantity and $|Z|$ are each at most $n/8$. At least $n/2$ vertices lie in qualifying components. Extract one dyadic from each, giving the conclusion with $L=n_0=M$ and $\epsilon=1/(2M)$.

It follows also that for fixed $\Delta,w$ in a sufficiently large **3-connected** graph of maximum degree $\Delta$ and arbitrary width one must either find linearly many such short disjoint dyadics or delete a linear number of vertices to bring the width down to $w$. Indeed delete $X$ attaining that width, use $|X|\le n/(2M)$, and perform the same bag cuts on each remaining component. The total removed including $X$ is at most $(A+1)n/M$. Choose $B=1+\Delta(A+1)$ at the outset. Use just the neighbours of the total removed set as marks.

The proof does not give a computable dependence of the cut threshold on width. For instance, a deletion lemma with loss $n/K^a$ to order at most $K$ for some $0\lt a\lt1$ cannot simply be substituted into this argument. Setting the allowed width equal to $K$ first would require information about $M(\Delta,K)$.

## Checks and overlap, 12 December 2026 UTC

* [Finite checker](eg17_shortcuts.py), Python with NetworkX 3.7, run as `python3 research/erdos-gyarfas-conjecture/eg17_shortcuts.py`. On connected graph-atlas representatives through six sites the script enumerated 76,203 orders of distinct attachment vertices up to reversal satisfying the relevant deletion condition. It checked the bound on $3D$ by enumerating longest paths. In 60,000 additional synthetic block chains (seed 170064) it computed the minimum label span by pair comparisons and an actual shortest route by identifying equal internal labels, allowing zero attachment-edge costs for this test. All satisfied the corresponding inequality without bridge or attachment-edge losses. There were 44,338 strictly shorter routes and 3,260 equalities. These checks test the finite inequalities. They do not certify the limiting argument or the imported results.
* [Chartrand, Johns and Tian, Detour Distance in Graphs](https://doi.org/10.1016/S0167-5060(08)70381-9) is prior work on the longest-path metric. [Briański et al.](https://arxiv.org/abs/2211.11410) bound treedepth by circumference for 2-connected graphs. [Rautenbach and Sereni](https://iti.mff.cuni.cz/series/2013/590.pdf) study transversals meeting every longest path or cycle. The estimate here concerns ordered contacts with a **single** spine, including several incidences at one site and two different permissions for shortcuts.
* The [EvanDashRust log](https://github.com/EvanDashRust/Conjecture-Killers/tree/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push) already supplies stationary shortcuts at finite mean, invariant line arguments, bounded-pathwidth results, and extensive work on three-pole substitutions. See in particular [PrunedThreePoleTransit](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/PrunedThreePoleTransit.md) and the source links in [the rooting note](EG17-CYCLE-ROOTS.md). Here the outside components need not be three-poles, their sizes can have infinite mean at a marked site, and the second application of the rooting argument addresses the limiting one-third equality. Recent path commits checked through [e5b90fb5c3](https://github.com/EvanDashRust/Conjecture-Killers/commit/e5b90fb5c3) address the detour margin for two-terminal graphs. On GitHub searched `StationarySpineShortcuts`, `Erdos64 / treewidth / double ray`, `longest cycle / bridge / treewidth` and `dyadic / 3-connected / pathwidth`. Several calls were rate-limited, including a retry of `detour distance / cycles`. No exhaustive code coverage is asserted.
* Additional searches at [Hexagon Math](https://hexagonmath.org/api/v1/works?q=detour%20distance&per_page=100) included `longest path metric`, `detour distance`, `detour metric`, `longest cycles cubic`, `pathwidth conjecture`, `stationary line`, `cycle transversal`, `block tree`, `3-connectivity` and `unimodular random graph`. [DataCite](https://api.datacite.org/dois?query=%22power%20of%20two%22%20%22treewidth%22%20%22cycle%22), [Zenodo](https://zenodo.org/api/records?q=%22detour%20distance%22%20%22circumference%22), [OpenAIRE](https://api.openaire.eu/search/publications?keywords=%22unimodular%22%20%22longest%20path%22&format=json) and [Crossref](https://api.crossref.org/works?query.title=detour%20distance%20circumference) queries combined `detour distance / circumference`, `detour metric / cycle length`, `3-connected / longest cycle / path lengths`, `longest cycle / outside components`, `power of two / treewidth / cycle`, `unimodular / longest path` and `3-connected / detour distance`. These were bounded searches with several empty, noisy or unreadable result sets. The repeated [Tröger record](https://doi.org/10.5281/zenodo.24579634) concerns specific low widths. The related records and the flaw in a claimed absolute-width deduction are discussed in [the first note](EG17-WIDTH.md). No claim of priority or of a complete literature audit is made.

## Interaction with the simultaneous separator work

The terminal loss here is measured in units of **longest path or cycle length**. In particular [eg05's fragmentation estimate](https://github.com/1337isnot1337/solved-conjectures/blob/752e579d5b3b8596d22ec48c1039d9f8285c4c50/research/erdos-gyarfas-conjecture/VARIABLE-EXPANSION-CUTS.md) has a physical-order term which can dominate that length. A balanced split alone gives no two disjoint longitudinal passages between its boundaries. In the two-ended limit of the rooting note the ordered regions do give such passages, unlabelled pairing, actual caps, the parity identity and a finite mean joining cost. These meet the hypotheses of [eg16's ordered passage estimate](https://github.com/1337isnot1337/solved-conjectures/blob/f411632b58859b7c2aba3f929b75f249e1c90120/research/erdos-gyarfas-conjecture/EG16-DYADIC-ENTROPY.md) on finite strings by grouping a menu with a neighbouring anchor and charging fixed joins. The one-ended proof above only needs individually enclosing intervals plus a family of disjoint private replacements within each. It does not infer that every pair of replacements has a private closure.

[eg10's two-passage bound](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md) gives a sharper leading constant for the connected four-port formulation. Its order parameter counts piece sizes. The cost comparison in the limit uses actual connecting paths, since whole omitted regions need not have finite mean size. For a finite application keep the bounded connected pieces and just the two physical joins between each consecutive pair. This gives an order bound by the total cost plus a constant per piece.
