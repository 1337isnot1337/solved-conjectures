# Meyniel’s conjecture

## Research checkpoint: exact universal first-turn sampling threshold

Let \(J\) range over finite connected simple graphs with unit metric edges, with visible endpoint pursuit and a first-turn deadline. Write \(X_a=(S_aJ)^{ap}\) for the mesh game with factor \(a\) and integer metric jump \(p\). For any \(k\ge1\) and **\(p\ge2\)**, the smallest universal mesh factor deciding whether \(k\) cops can capture on their first turn in the metric game is **\(2k\)**. In fact, all larger factors also decide it, and there are false positives at every smaller factor. For \(p=1\) the upper bound improves to \(2k-1\) when \(k\ge2\); no matching general lower bound at \(p=1\) is asserted here. This is not an unlimited-play result or a resolution of Meyniel.

### Upper bound: only interior starts use offset gaps

If all \(k\) cops start in edge interiors and dominate the mesh, every seed vertex lies within \(p\) of one of them. Some endpoint of that cop's edge is at seed distance at most \(p-1\) from the vertex, because the remaining local offset is strictly positive. Moving each cop to the midpoint of its edge therefore covers the entire half-interval of every edge incident with each seed vertex, starting from that vertex. Thus the whole metric graph is covered. This argument does not require a fine mesh.

If some cop starts at a seed vertex, there are at most \(k-1\) interior cops and at most \(2k-1\) gaps in the symmetric list of their offsets together with 0 and 1. For \(a\ge2k\) there is a gap of width at least \(2/a\); the symmetric empty-gap rounding from the [previous checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/16904ab9553a1a96867a24a6952400719e9b7c9b/research/meyniel-first-turn-mesh-threshold.md) applies. Recall the reason: on an edge not containing a cop, covering every mesh vertex requires the endpoint reach lengths \(L,R\) to satisfy \(L+R\ge1-1/a\); each reach is 0, 1, or the complement of an interior cop's endpoint offset. The symmetric rounding never reverses a slack comparison of width at most \(1/a\) since the cuts cross gaps of width at least \(2/a\). It converts the slack coverage inequality into \(H(L)+H(R)\ge1\). Vertices remain covered, and edges containing cops remain covered by those cops. For a continuous cover implying a mesh cover, the previous argument (round to an even mesh and use matched-refinement monotonicity for odd factors) still applies.

For the \(p=1\), \(a=2k-1\) improvement, the same proof works unless there is no gap of width \(2/a\). Then all mesh offsets occur, every interior offset is contributed exactly once, and the midpoint separates two consecutive samples. Use just the midpoint cut, rounding to 0 or 1. A coverage inequality can fail only if both reaches are \((k-1)/a\): they are below the cut, their sum is at least \((a-1)/a\), and both are grid values. The witness for either reach is the cop at endpoint offset \(k/a\), unique by the no-gap count. Since \(p=1\), the integer seed distance on a partial reach is zero. Thus both endpoints of the target edge would have to be the same seed endpoint of the same cop, impossible for a simple graph. No inequality fails.

### Sharp lower bound for \(p\ge2\)

For \(k\ge2\), put \(I=k-1\). Construct a hub with \(k+1\) pendant paths of length \(p\), a separate stem of length \(L=2pI+1\), and a cycle of length \(2p-1\) attached at the far end of the stem. All lengths are numbers of unit edges. This is simple because \(p\ge2\). One of \(k\) covering cops must be at the hub: the \(k+1\) pendant leaves are pairwise distance \(2p\), and the unique point within \(p\) of any two such leaves is the hub.

Project the other \(I\) cop positions onto the stem by sending off-stem positions to their attachment point (hub or far junction). If these cops plus the hub cover the metric graph, the radius-\(p\) intervals of the projected centers cover the entire stem: the projection does not increase the distance from any center to any point on the stem. The gap between consecutive projected centers, starting from the hub, cannot exceed \(2p\). Thus the farthest projected center is at most \(2pI<L\); no center lies on the cycle. Every ball reaching the cycle then enters from its junction, and the union there reaches at most \(p-1\) from the junction, since every cop is at least \(1\) away. The cycle has a point at distance \(p-1/2\) from the junction, a contradiction.

At mesh factor \(a=2I+1=2k-1\), keep one cop at the hub and put cop \(i\) at stem coordinate \(i(2p+1/a)\) for \(1\le i\le I\). Consecutive coverage intervals along the stem leave no mesh vertex uncovered, because their center spacing is \(2p+1/a\). The last center is still on the stem, and its reach measured from the far junction is
\[
p-1+I/a = p-\tfrac12-\tfrac1{2a}.
\]
That is exactly the farthest mesh distance on the cycle from the junction, since \(a(2p-1)\) is odd. Hub, arms, stem and cycle are all covered. Earlier factors are false positives on the same graph by deadline-preserving monotonicity. When \(k=1\), the simple cycle \(C_{2p+1}\) gives the factor-one false positive, also for \(p=1\). Thus the \(p\ge2\) threshold \(2k\) is exact.

Audit: the lower bound uses ordinary free placement, not designated starting edges. The pendant leaves force the hub, the interval projection is only a necessary condition on the stem, and the cycle check uses the metric versus mesh antipode explicitly. Arithmetic for the discrete construction was checked for all \(2\le k,p\le30\) (841 parameter pairs).

### Prior art and status

The continuous starting-position problem is facility covering; see [Hartmann, Lendl and Woeginger](https://link.springer.com/article/10.1007/s10107-021-01646-x) for midpoint discretization and two-ended coverage. The result here identifies the sampling threshold where *mesh* domination forces metric domination, and gives a free-placement construction meeting it. Priority not established. [Erde v2](https://arxiv.org/abs/2611.36721v2) remains a weak-bound result, not the square-root conjecture. Self-audited research only; independent review and main-publication checks were not performed.
