# Exact paths one edge longer than distance

12 December 2026 UTC · [Erdős #64](https://www.erdosproblems.com/64) · [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/296) · [Search record](ENDPOINT-ROTATIONS-AUDIT.md)

These are written partial results, self-checked, without independent review or Lean. They impose conditions at one length scale. They leave open the existence of an arbitrary minimum-degree-three counterexample.

## Two vertices suffice

Let $s,t$ be vertices at distance $d\ge 2$ in a finite simple graph. Set $p=d+1$. If there is no simple cycle of length $2p$, some set of at most **two internal vertices** meets every simple $s,t$ path of length exactly $p$.

There is a stronger statement about the step numbers at which those vertices occur. Make a directed graph with states $(v,0),(v,1)$ at each vertex $v$, using the distance from $s$ as its layer. Along physical edges allow steps increasing the layer by one in the same state index, or preserving the layer and changing the index from zero to one. Call the latter step a jump. Only paths from $(s,0)$ to $(t,1)$ are of interest.

Every length-$`p`$ path in question gains one layer per step except for one jump, since the total loss from the maximum gain is one. Conversely each directed path between these states projects to a simple physical path of the correct length. The step number at an internal state is its layer plus its index.

Either two or fewer internal states meet all directed paths, or **all** jumps on these paths lie on one physical triangle. The latter alternative requires three vertices of degree at least four, pairwise adjacent. Thus it is excluded, for example, when high vertices are independent.

### Three directed paths

By directed vertex Menger it suffices to analyze three internally state-disjoint paths. Call them tracks. Every pair has a common internal physical vertex, since otherwise their union gives a $2p$-cycle. Each such contact involves exactly two tracks, one after its jump and one before. Contacts of two tracks with distinct jump layers occur between these layers inclusively. For equal jump layers, the head of one jump must be the tail of the other. Jump tails at the same layer are distinct and so are their heads.

Suppose first that we can order the tracks $1,2,3$ by nondecreasing jump layer so every contact of $i$ and $j$ with $i\lt j$ occurs after the jump of $i$ and before that of $j$. Process the union in layer order, including jumps in this order within a layer. A vertex where a jump arrives is processed after the arrival, and one where a jump leaves is processed before departure. This is feasible since any dependencies within a layer come only from directed horizontal edges, with shared head-to-tail contacts ordered as specified. At the source and sink allow two paths to use the common vertex.

Follow two routes simultaneously, starting on distinct tracks. Their current pair of tracks is one of $12,13,23$. When the jump of an occupied track occurs, charge one. At a contact between tracks $i,j$ both cannot be occupied, since we want disjoint interiors. If exactly one is occupied, continue along either outgoing track there. The possible charges for each of the two surviving pairs thus become the union of the preceding possibilities for those two pairs. This describes genuine path segments. A vertex used in one of the routes can never be encountered again after it has been processed.

Immediately after the first jump, the three pairs $12,13,23$ have charges $1,1,0$ respectively. Until the middle jump every contact is of type $12$ or $13$ and at least one occurs, since tracks 1 and 2 meet. After the first such contact exactly two pairs are possible and **each** admits charges zero and one. This persists at every further contact before the middle jump, since the two allowed pairs after any contact intersect the preceding two as sets of choices.

From the sink backwards the same argument, with the order reversed, gives two pairs just after the middle jump, each admitting suffix charges zero and one. There is a pair available on both sides of the jump. If it uses track 2, choose the two other charges to add to one. Otherwise choose them both equal to one. This gives two internally disjoint physical routes with two jumps **in total**. Each route rises $d$ layers, so together they form a simple cycle of length $2d+2$, a contradiction.

If two jumps in the same layer traverse one edge in opposite directions, the third jump must have a different layer. Indeed a third track jumping there could meet neither without reusing a state. Reverse the entire diagram if necessary so that the third track jumps earlier, calling it track 1. It meets both later tracks before their jumps, away from the two ends of the swapped edge since their output states there are occupied. The same two-pair argument just before the swap gives a surviving pair containing 1 with charge one. Continue it along track 1 and one of the two later tracks, taking just the latter jump. There are no subsequent contacts and the same contradiction follows. Reversing the diagram here merely reverses the layer order and exchanges the indices.

The only remaining case has all jumps at one layer. Their distinct tails, distinct heads and pairwise contacts require a directed triangle. This layer is strictly between zero and $d$. Each of its three vertices has neighbors one layer below and one layer above as well as its two triangle neighbors.

### Why all jumps are then confined

Fix such a triple. For any other directed path $P$, keep its jump. Splice on a prefix from an original track at the last common index-zero state before or at the tail of this jump, and a suffix from an original track at the first common index-one state at or after its head. The source and sink are available for these choices. The result uses at most one of the three original pre-jump portions and one of the three post-jump portions, apart from the terminals. Both unused incoming portions and both unused outgoing portions can still be paired across the triangle. Two subsets of size two of the three triangle vertices admit a bijection avoiding fixed points. Both orientations of each edge are available as jumps.

We have produced another internally state-disjoint triple. It too must use a triangle. Two of its jumps already use edges of the original triangle and cannot be opposite orientations of the same edge. They therefore determine the triangle, so the jump of $P$ lies on it. Any two triangle vertices now give the claimed ordinary transversal. In the initial state-cut alternative, simply project the cut onto physical vertices.

## What avoiding every edge costs

Suppose at least one length-$`p`$ path exists and no physical edge is on all of them. Then at least one of the following holds.

1. All length-$`p`$ paths go through a fixed internal vertex at the same step number. It has degree at least four.
2. There is a simple odd cycle through $s$ and a simple odd cycle through $t$ with sum of lengths at most $2p$.

In the first alternative, the possible incoming and outgoing edges at that state are disjoint. Each side has at least two options by edge avoidance. If the first alternative fails, directed Menger gives two internally state-disjoint tracks. They must have physical contact. Let $a,b$ be the least and greatest layers of internal contact. At a first contact their prefixes of lengths $a,a+1$ give a simple odd cycle. Similarly their suffixes at a last contact give a simple odd cycle of length $2(d-b)+1$. Their sum is $2p-2(b-a)$. If contacts are tied in a layer they can only be a swapped edge, and either contact gives two internally disjoint prefixes and two internally disjoint suffixes there.

When the graph is subcubic, the first alternative is impossible. In the second, $a=b$ then requires a swapped edge. Indeed a unique contact would require degree four, since sharing an incident edge would give either a second contact or a shared state next to a terminal.

## Sharpness even in subcubic graphs

For every power $p\ge 8$ set $h=p/2-1$. Join $s$ to $x,m$ by paths of lengths $1,h$ respectively, and join $x$ to $m$ by a path of length $h$. Make a reflected copy on $t,z,n$ respectively. Add the edge $mn$ and an $x,z$ path of length $p-2$. All subdividing vertices are private.

The two local cycles have length $p-1$. A remaining cycle uses both links and independently chooses the short or long connection on either side, giving lengths $2p-3,2p-2,2p-1$. So there is no dyadic cycle. The distance between $s,t$ is $p-1$. The routes of length $p$ via $mn$ use precisely one of the two detours through $x$ or $z$. The route via $xz$ of length $p$ uses both unit edges. These three routes have no common internal vertex. This also attains the odd-cycle sum $2p-2$ with distinct contact layers. The many bivalent vertices prevent this control from being a counterexample to Erdős–Gyárfás.

## Consequence for the minimum two-terminal reduction

Use the [minimum of EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/UnrestrictedPoleCuts.md). Among nonempty finite simple graphs with no dyadic cycle and total deficiency

```math
\sum_v \max(0,3-\deg v) \le 2
```

minimize order, then size. A negative answer to Erdős #64 would supply an eligible graph. The minimum $H$ is connected, since otherwise a component works. It has no leaf, since the other vertices would have degree at least three and deleting it would work. It has exactly two bivalent terminals $s,t$. With none one could delete an edge, with one one could delete the bivalent vertex. Each neighbor of a terminal is cubic when the terminals have distance at least three, since otherwise deleting that terminal works.

Assume their distance is $p-1$ where $p\ge4$ is a power of two. Then the following alternatives hold at arbitrary interior degrees.

* There is a dyadic terminal path of length at least $2p$.
* There are odd cycles through the two terminals whose lengths sum to at most $2p$.
* There is an obligatory vertex of degree at least four at a fixed step on every dyadic terminal path. The two segments on either side have lengths at least four, and one is geodesic of length at least five.

Indeed, [the edge avoidance argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/GeodesicBottleneckAudit.md) identifies $s,t$ to a single vertex $w$ of degree four in a smaller simple graph of minimum degree at least three. One can delete any one edge, or one at $w$ and one at a different high vertex. The total deficiency is still at most two. A forced dyadic cycle must lift to a dyadic terminal path, as all other cycles already occur in $H$. Unless the first alternative holds, every such path has length $p$.

Apply the preceding edge-avoidance dichotomy. At an obligatory state $v$ a side segment of length one or two is unique by simplicity and square exclusion. Length three is impossible too. Starting at the terminal on this side, delete one of its edges at $w$. With a fixed remaining first edge, every three-edge route to $v$ has the same last edge by square exclusion. Delete that edge at $v$ as well to obtain a contradiction. One side is geodesic since the state fixes the side containing the jump. If the geodesic side has length four and has no obligatory edge, directed edge Menger in its shortest-path layers gives two edge-disjoint geodesics. An internal intersection can only be in the middle layer and would give a square. Without one we get an octagon. This proves the alternatives.

In particular, at distance **seven**, a path of dyadic length at least sixteen is forced unless two terminal odd cycles have length sum at most sixteen. In the subcubic case the third alternative is impossible at every scale.

### Distance three always forces a dyadic path of length at least eight

Suppose otherwise. Two odd cycles of length sum at most eight force a triangle at a terminal, say on $s,a,b$. Call the neighbors of $t$ vertices $c,e$. The edges between $`\{a,b\}`$ and $`\{c,e\}`$ form a nonempty matching by distance and square exclusion. Assume one is $ac$.

If also $be$ is present, then $ce$ is absent by square exclusion. The cubic degrees of $a,b$ imply that all four-edge terminal paths use $ab$, impossible. Otherwise write $y$ for the remaining neighbor of $b$. It is outside these six vertices, and $yc$ would make the square $abyca$. A four-edge path avoiding $sb$ requires $ce$. A four-edge path avoiding $ac$ requires $ye$. Now each of $s,a,b,t,c,e$ has its entire neighborhood in this seven-vertex set, and only $b,e$ among them meet $y$. Deleting the six leaves a nonempty graph with total deficiency at most two, since $y$ had degree at least three. This again violates minimality.

These conclusions do not rule out terminal paths much longer than the distance. That is the obstruction to applying this single-scale analysis to the full conjecture.
