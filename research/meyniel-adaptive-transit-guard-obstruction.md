# Meyniel's conjecture: adaptive and static transit guards

2026-12-27 research checkpoint. Self-audited, not independently reviewed. This extends the [shortcut-and-spur law](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8122626600) for one confined guard, not a lower bound on unrestricted pursuit or a resolution of Meyniel. No priority claim.

## Adaptivity does not enlarge the shortcut-and-spur regime

Keep that checkpoint's notation: a guard path of length \(L>2p\) between \(a,b\), an outside corridor of length \(M>2p\) between the same anchors, and endpoint spurs. Consider the following stronger strategy class. The guard must be ready to capture next turn after any simple length-at-most-\(p\) robber path visiting the guard path. Until such a reply occurs, the guard's position at the end of each cop turn remains on the guard path. It may depend on the whole history, and the guard may capture a robber immediately after a reply outside the guard path rather than being required to track it. A guarantee is required from an appropriate ready guard position for **every** initial outside robber location. The guarantee concerns holding the guard, not whether one cop can acquire that initial position from an arbitrary start.

The exact law of the previous checkpoint still decides feasibility. One direction is immediate: its static selection is a strategy. For the converse, if the law fails then there are corridor positions \(x\) at distance \(u\le p\) from \(a\), and \(x'\) at distance \(v\le p\) from \(b\), such that
\[
A+p d < L-B,\qquad
A=\max(u,p-\ell_a),\quad B=\max(v,p-\ell_b),\quad
d=\left\lceil\frac{M-u-v}{p}\right\rceil .
\]
At \(x\) any ready guard has coordinate at most \(A\); at \(x'\) any ready guard needs coordinate at least \(L-B\), by the exact readiness lists. From \(x\) the robber follows the outside corridor to \(x'\) in \(d\) moves, using a first move of exactly \(p\) if \(d\ge2\), and otherwise moving directly to \(x'\). Such a sequence exists by the value of \(d\). After the first move all robber endpoints have corridor distance greater than \(p\) from \(a\): if \(d\ge2\) this is \(u+p\) initially; if \(d=1\) the first endpoint is at distance \(M-v>p\).

A single cop starting at most at \(A\) can increase its coordinate by at most \(p\) per move while it remains on the guard path, because any host-powered move between path positions is an intrinsic jump of length at most \(p\) (the alternate corridor is longer than \(2p\)). Thus before any cop reply to the \(d\) designated outside moves it is at most at \(A+(d-1)p<L-B-p<L-p\). No such reply can capture off the path: entry into the outside corridor must be via \(a\) or \(b\), and each route would cost more than \(p\), via \(a\) because of the robber's new coordinate, via \(b\) because of the guard's old coordinate. After the final outside move and the guard's update, the cop still cannot reach coordinate \(L-B\). The robber now takes a transit reply witnessing failed readiness at \(x'\). This argument does not assume the guard's updates form a static map.

I checked the adaptive statement separately by greatest-fixed-point iteration on the finite safety game for all \(2\le p\le6\), \(2p+1\le L,M\le3p+1\), and spur lengths in \([0,p]\). Initial states had to be ready for all simple transit replies, enumerated directly; an outside jump was allowed to succeed for the guard by immediate capture or by moving to a surviving on-path position. The adaptive test matched the static threshold in all 4,659 cases. This verifies a family, not a claim that capture never helps an adaptive guard in other hosts.

## Two general list-selection tests when tracking every move is required

These tests apply to a related, simpler tracking certificate. Let \(X\) be a connected outside-move graph, \(R\) a connected guard graph, and \(J_x\) a nonempty set of admissible guard positions at \(x\in X\). The guard is to track every \(X\)-edge by an intrinsic \(R\)-move of distance at most \(p\), ending at a position in the new list. Here **immediate capture does not substitute for tracking**. Two classes admit a complete pair test:
\[
d_R(J_x,J_y)\le p\,d_X(x,y)\quad\text{for all }x,y .
\]
Necessity holds even for a history-dependent guard starting ready at every \(x\): follow a shortest walk in \(X\) from \(x\) to \(y\); the total traveled distance is at most \(p\,d_X(x,y)\) between witnesses in the two lists.

**Ball-intersection lists in a Helly graph.** Suppose \(R\) is graph-ball Helly and each list is an intersection of balls \(B_R(c,r)\). Build a weighted auxiliary graph on \(X\) and a disjoint copy of all guard vertices. An \(X\)-edge has length \(p\), each pair of guard vertices has an edge of length their intrinsic distance, and each ball constraint on a list at \(x\) attaches \(x\) to its center by an edge of length its radius. An empty family of constraints can be replaced by a ball of radius \(\operatorname{diam}R\). Zero lengths are allowed; the resulting shortest-distance function is a pseudometric. For an excursion between guard anchors going through \(X\), if the first and last \(X\) vertices are \(x,y\) and the ball centers are \(c,c'\) with radii \(r,r'\), the pair test gives
\[
d_R(c,c')\le r+d_R(J_x,J_y)+r'\le r+p\,d_X(x,y)+r'.
\]
Choose an attaining pair of list points for the first inequality. Thus every excursion is no shorter than the intrinsic distance; the identity on guard vertices is nonexpansive in the auxiliary metric. Extend it one vertex at a time using graph-ball Helly: every pair of the balls centered at already assigned images with radii equal to distances to the next vertex intersects by the existing Lipschitz bounds, hence all do. Edge constraints then give a static list selection with the desired tracking.

**Subtree lists in a tree.** This does not require the subtrees to be intersections of balls. Define \(Q_x=\bigcap_y N_{p d_X(x,y)}(J_y)\), where \(N_j\) is the closed distance-\(j\) neighborhood in the tree. The enlarged sets are subtrees and pairwise intersect by the list-distance test and triangle inequality on \(X\); subtrees are Helly, so \(Q_x\ne\varnothing\), and \(Q_x\subseteq J_x\). For \(u\in Q_x\), the ball of radius \(p d_X(x,z)\) around \(u\) intersects every enlarged subtree defining \(Q_z\). Indeed, the distance from \(u\) to \(J_y\) is at most \(p d_X(x,y)\le p d_X(x,z)+p d_X(z,y)\). Helly gives a point of \(Q_z\) within that radius. Reversing \(x,z\) gives Hausdorff distance at most \(p d_X(x,z)\). Root the guard tree at a fixed vertex and choose the nearest-to-root point of each \(Q_x\). This operation does not increase Hausdorff distance: of two such top points pick one not below the other (or the higher one on a common branch); its distance to the other subtree is at least their mutual distance because every vertex of that subtree lies below its own top point. Hence the top-point map is a valid static selection.

These list tests apply when their list and movement hypotheses actually hold; an arbitrary transit guard need not have convex or ball-intersection lists. The adaptive result for the two-corridor family uses a separate argument allowing direct capture and is not inferred from the general pair test.

## Prior art and scope

The extension step follows the classical [Aronszajn–Panitchpakdi hyperconvex extension principle](https://msp.org/pjm/1956/6-3/pjm-v6-n3-p02-p.pdf). [Bonato et al.](https://arxiv.org/pdf/1308.2839) provide the ordinary retract/path-guard antecedent. Targeted searches about adaptive guards and convex-list path tracking did not establish priority. [Erde v2](https://arxiv.org/html/2611.36721v2) concerns weak Meyniel, not the full square-root conjecture.
