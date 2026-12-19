# Bounding the planar four-star brace retract

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** This is a structural partial following the [disjoint-star brace result](DISJOINT-STAR-BRACE-RETRACT.md), not an independent review or a resolution. No priority claim.

Use the four-star case of that result: the simple bipartite matching-covered graph $K$ is cubic except for four degree-two vertices with pairwise disjoint stars, all conformal cycles have length two modulo four, and contracting the four stars and simplifying gives a planar brace $B$. Write $d$ for the number of parallel pairs simplified. If $K$ has no 4-, 8- or 16-cycle, then $K$ has at most $290-48d$ vertices. This bound does not presume a search restricted to those orders.

## Face budget

As before, the four split vertices have degree four before simplification, all other degrees are three, and the lost parallel pairs are disjoint among the split vertices. Write $D=4-2d$ for the total excess of degrees of $B$ above three and let $n$ be its order. Since $B$ is a simple brace of order at least six, its plane embedding is 3-connected and faces meet properly. If $B$ has fewer than six vertices, the asserted bound is immediate.

Choose a representative for each doubled edge. The determinant sign correction in §4 of the preceding note works even after choosing these representatives: each matching of $B$ first lifts with the chosen edges and then through each contracted star. Every facial cycle has a simple lift of length two modulo four, using the length-two internal path at a split vertex when its entering and leaving edges use different leaves. This uses the same facial parity argument as before, not any claim that the face itself is conformal. A cubic split vertex after simplification has two transitions between leaf groups in its rotation; a degree-four split vertex has at most four. Thus if $t$ is the total number of transitions then $t\le16-4d$. The sum of the lifted face lengths is $3n+D+2t$ and the number of faces is $(n+D)/2+2$. Every lifted face has length at least six. Summing the excess above six, the total is
```math
2t-2D-12\le12-4d.
```

In particular there are at most $3-d$ faces with lift length greater than six, because each extra length is a multiple of four. At most $16-2d$ faces meet a split vertex (use the sum of the split degrees). Call a face *bad* if it belongs to either category. There are at most $19-3d$ bad faces, and the sum over bad faces of their lengths in $B$ is at most six times their count plus $12-4d$, since lifting never shortens a cycle.

## Finding an untouched four-face patch

A bad face together with all of its edge-neighbors occupies at most one plus its boundary length faces. Thus their union over all bad faces covers at most $7(19-3d)+12-4d=145-25d$ faces. If $B$ has more faces than that, there is a face $x$ such that neither it nor any of its edge-neighbors is bad. In particular $x$ and all its neighbors are actual hexagons and all of their vertices are untouched ordinary cubic vertices of $K$.

Use the dual of the 3-connected embedding. The six neighbors of $x$ are distinct and form a cyclic hexagon of consecutive adjacencies, because the endpoints of the edges bounding $x$ have degree three. All additional edges among these six neighbors are mutually noncrossing chords drawn on the other side of that hexagon from $x$. Complete those chords to a triangulation of the hexagon and choose an ear vertex $w$; in the neighbor graph it is adjacent only to its two cyclic neighbors. Two consecutive vertices $y,z$ in the remaining three-vertex run are therefore not adjacent to $w$. The triangle $x,y,z$ is facial in the dual, so the three primal hexagons form a disk meeting pairwise along the three spokes at one primal vertex. The primal face for $w$ shares the one edge with $x$, and no vertex with $y$ or $z$: at their ordinary cubic vertices any other face touching a vertex would share an edge. These four hexagons consequently have a simple disk boundary of length $4\cdot6-2\cdot4=16$. This cycle uses unchanged edges of $K$.

The absence of length 16 forces at most $145-25d$ faces. Substituting $(n+D)/2+2$ gives $n\le282-48d$. Expanding the four stars restores eight vertices, proving the asserted bound. The proof gives no boundedness for overlapping stars or when the simple retract is not a brace.
