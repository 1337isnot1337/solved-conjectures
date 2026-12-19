# Sharper planar bound for the isolated-center brace case

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** This improves the [four-star planar bound](PLANAR-FOUR-STAR-BRACE-BOUND.md) from 290 to **134** vertices when the simple isolated-center retract is a brace. Combined with the [214-vertex decomposition bound](ISOLATED-CENTER-DECOMPOSITION-BOUND.md) and the [adjacent-center exclusion](NO-ADJACENT-UNMARKED-CENTERS.md), every surviving nontrivial allowed component of the two-mark chain has order at most **214**. This is a structural partial, with direct self-audit only and no independent review or priority claim.

Assume throughout that the physical component has four isolated centers, no 4-, 8- or 16-cycle, and no conformal cycle of length divisible by four. The simple retract $B$ is a brace; it is planar by the [isolated-center brace theorem](ISOLATED-CENTER-BRACE-RETRACT.md).

If some stars overlap then $B$ has at most three split vertices and degree excess at most four. The sharpened planar count in §5 of the decomposition proof only uses these facts, the clean 16-cycle patch and planar 3-connectivity. It gives at most 96 vertices in $B$, and thus at most 104 in the physical component. We may therefore assume that the four stars are pairwise disjoint. If $B$ has order below six the conclusion is automatic.

## 1. Local facial restrictions

Retain a representative for each parallel pair. The physical lift of every face has length two modulo four by the local signed determinant transfer and planar Kasteleyn parity, as in [§4 of the disjoint-star proof](DISJOINT-STAR-BRACE-RETRACT.md). Let $d$ be the number of deleted parallel copies; there are $2d$ cubic split vertices and $4-2d$ degree-four split vertices, with $0\le d\le2$. The degree excess of $B$ is $4-2d$. Let $h$ count its degree-four split vertices whose leaf groups interleave in rotation. The total number of leaf-group transitions is $8+2h$: a cubic split or a non-interleaved degree-four split gives two, while an interleaved split gives four. By Euler's formula the total excess of the lifted facial lengths above six is therefore $4(h+d-1)$. Each long lift (length greater than six) uses at least four units of that excess.

For zero deleted copies, every interleaved split $x$ must be incident to a long lifted face. Otherwise no face at $x$ can use any second split transition: each already gains two at $x$ and lifts to six. In particular $x$ has no other split neighbor, since for a spoke to another split at least one incident face switches there. Hence the four faces at $x$ are squares, with all four neighbors ordinary cubic. The squares form a fan with an eight-rim and their exits all on the majority color, so that fan is a tight shore in $B$. Its complement must be a single vertex. Each rim corner then has degree three by simplicity (it had two rim edges and at most one edge to the complement), so none is split. All three other split vertices would have to be the single exterior vertex, impossible.

Also every ordinary neighbor of an interleaved split lies on a long lifted face: if its three face lifts are hexagons, their shared radial paths have lengths one at ordinary or non-interleaved far ends and three at interleaved far ends. The overlap is exactly these three paths by proper face intersections and disjoint stars. The outer boundary has length twelve minus four for each interleaved far end, giving eight or four (there are at most two opposite-color split vertices). Finally an edge between two interleaved splits belongs to two distinct long faces, and an edge between an interleaved and non-interleaved split belongs to at least one long face, just by the transitions at its ends.

## 2. At least two long faces touch the roots when no copies are deleted

The excess formula and the preceding fan argument already rule out $h=0,1$. If $h=2$, there is exactly one long face $F$ (physical length ten), and both interleaved roots lie on it. Each has at least two ordinary neighbors (there are just two other roots of the opposite color). Every such neighbor lies on $F$; since facial cycles of a simple 3-connected planar graph are induced, each interleaved root has exactly two ordinary neighbors and its other two neighbors must be roots. There is no edge between interleaved roots since that would need two long faces. Thus both interleaved roots are joined to both non-interleaved roots. All four joining edges belong to $F$, by the adjacent-split observation above. They already form a square, leaving no ordinary neighbors on $F$, a contradiction.

If $h=3$ and only one long face $F$ meets any interleaved root, it contains all three. They are independent since an edge between two would need two long faces touching them. If $F$ has physical length ten then its unexpanded length is at most four and cannot include three independent vertices. If $F$ has physical length fourteen it uses all eight units of excess, so it is the only long face. Each interleaved root has at most one special neighbor (the unique non-interleaved root); its at least three ordinary neighbors would all be on $F$, again contradicting that $F$ is induced. Thus at least two long faces meet split vertices.

If $h=4$ and only one long face meets any split, it contains four independent interleaved roots. Its unexpanded boundary has length at least eight and it gains at least eight, hence its lift has length at least sixteen. The excess budget is twelve, and the lift is two modulo four, so the only possibility is length eighteen and no other long face. Again an induced facial cycle cannot contain each split and its four ordinary neighbors. Thus for $d=0$ at least two long faces touch splits, and at most one long face avoids all four splits.

## 3. Counting the bad dual neighborhood

Call a face bad if it touches any split vertex or its lift is long. Every other face is an unchanged hexagon in the physical graph. Let $e$ be the number of simple edges between the four split vertices and $u$ the number of entirely split facial squares. The entirely split faces can only be squares, and $u\le1$ by proper face intersections. If $u=1$ then $e=4$. Otherwise, on a boundary meeting $j$ split vertices there are at most $j-1$ edges joining splits (unless its entire boundary is split). Summing the face incidences, and accounting for that exception, shows that the number of faces meeting splits is at most $16-2d-2e+u$.

If there are $b$ bad faces, their total unexpanded boundary length equals $6b-(12+2D)$ with $D=4-2d$, since every other face is hexagonal and Euler gives curvature $12+2D$. At least $16-2d-e$ distinct edges are incident to the splits and each such edge is between two bad faces. The union of the bad faces and their edge-neighbors therefore contains at most
```math
7b-(12+2D)-2(16-2d-e)
```

faces. If $B$ has more faces, the usual [unchanged four-hexagon patch](PLANAR-FOUR-STAR-BRACE-BOUND.md) gives a 16-cycle, which is forbidden.

- For $d=0$ there is at most one long face disjoint from splits, so $b\le17-2e+u$. The neighborhood bound is at most $67-12e+7u\le67$. Euler gives at most 126 vertices in $B$, and restoring eight gives 134.
- For $d=1$ there are at most two long lifts by the excess formula (at most two degree-four roots remain), so $b\le16-2e+u$. Here $e\ge1$. The neighborhood bound is at most $68-12e+7u\le56$. Euler and restoration give at most 114 original vertices.
- For $d=2$ there is at most one long lift, so $b\le13-2e+u$, with $e\ge2$. The neighborhood bound is at most $55-12e+7u\le31$. Euler and restoration give at most 66 original vertices.

The theorem bounds a component, not the length of a chain of these components, and the surviving bounded configurations are not classified.
