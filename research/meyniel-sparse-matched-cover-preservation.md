# Meyniel's conjecture: how sparsely can the matched cover be built?

Research checkpoint, 2026-12-27, self-audited and not independently reviewed. This concerns exact preservation of the host power in the [one-extra-cop transfer](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8120096489), not a proof or counterexample to Meyniel. No priority claim.

Write \(M_S(G)\) for the ordinary bipartite double cover of a connected base graph \(G\) supplemented by vertical copy edges only at \(s\in S\). Write \(M(G)=M_{V(G)}(G)\). Equality of powers below means equality as graphs on these already labeled vertices, which automatically preserves all pursuit outcomes and deadlines. This is stronger than equality of cop numbers; the minimum edge sets for the latter need not agree.

## The exact parity-and-distance rule

For \(x,y\) with \(d=d_G(x,y)\le p-1\), call the pair critical if there is no \(x\)-to-\(y\) walk in \(G\) of length at most \(p\) whose parity is opposite to \(d\). Then
\[
M_S(G)^p=M(G)^p
\quad\Longleftrightarrow\quad
\forall\text{ critical }(x,y),\ \exists s\in S:\ d_G(x,s)+d_G(s,y)\le p-1.
\]
Pairs with \(x=y\) are included. If \(G\) is bipartite then every pair of distance at most \(p-1\) is critical.

Indeed, shortest horizontal lifts supply phase parity \(d\bmod2\) whenever \(d\le p\). The full matching also supplies the opposite parity exactly for \(d\le p-1\). If that opposite parity is not supplied by a horizontal lift, every short enough lift must use a vertical edge at some \(s\). Splitting the projected walk there bounds the sum of base distances by the number of horizontal edges, at most \(p-1\). Conversely concatenate two shortest base paths via such an \(s\). If their total length has the desired parity, lift them horizontally; otherwise insert one vertical step at \(s\). Either route has length at most \(p\). The critical-pair tests cover all possible missing adjacencies.

## High girth: just hit long enough paths

Let \(p\ge3\), \(\delta(G)\ge2\), and \(\operatorname{girth}(G)\ge2p-2\) (odd girth is not needed separately). Then preservation holds exactly when \(S\) meets every simple path of length \(p-2\). Equivalently, every component of \(G-S\) is a tree of diameter at most \(p-3\), with isolated vertices allowed.

For necessity, any length-\((p-2)\) simple path is the unique geodesic between its ends: a different path of equal or shorter length would create a cycle of length at most \(2p-4\). An opposite-parity walk of length at most \(p\) would have length at most \(p-1\); joining it to the geodesic gives an odd closed walk of length at most \(2p-3\), which contains an odd cycle no longer than itself. The pair is therefore critical. The sum in the exact rule can only be \(p-2\) or \(p-1\). The latter would itself supply the forbidden opposite-parity walk, and equality with the shortest distance puts \(s\) on the unique geodesic.

For sufficiency, consider any shortest \(x\)-to-\(y\) path of length \(\ell\le p-1\). If \(\ell=p-1\), hit its length-\((p-2)\) prefix. If \(\ell\le p-2\), extend the path at both ends to length \(p-2\), with each extension of length at most \(\lceil(p-2-\ell)/2\rceil=\lfloor(p-1-\ell)/2\rfloor\). A nonbacktracking extension can be chosen since the minimum degree is two, and no such extension can repeat a vertex since the final length is less than the girth. For a zero-length path, after extending one side choose the other side without repeating its first edge at the original vertex. Any selected \(s\) on the extended path has distance at most that extension bound to the original path; therefore the sum is at most \(\ell+2\lfloor(p-1-\ell)/2\rfloor\le p-1\). This meets every critical ellipse. Finally a cycle in \(G-S\) would contain a path of length \(p-2\), so forbidding these paths is equivalent to the forest diameter condition. In particular \(p=4\) here gives deletion to a dissociation set (induced maximum degree at most one).

## Cubic preservation already captures Vertex Cover

On any connected triangle-free \(G\) with at least two vertices, \(M_S(G)^3=M(G)^3\) exactly when \(S\) is a vertex cover. An edge has no opposite-parity walk of length at most three (it would need a length-two walk, a triangle), so both endpoints yield a critical pair. Its ellipse of budget two consists only of the endpoints, again since a shared neighbor would form a triangle. Conversely every shortest path of length one or two meets a vertex cover. For a same-vertex pair, every vertex is within distance one of the cover, since the graph has no isolates. The exact rule applies.

In particular deciding whether at most \(k\) vertical edges suffice for *exact cube preservation* is NP-complete even on connected triangle-free bases. Given a connected Vertex Cover instance, replace each old edge \(uv\) by a length-three path \(u,a,b,v\), with private interiors. This gives a connected triangle-free graph and increases the minimum cover by exactly the number \(m\) of old edges: if the old endpoints cover an edge, one extra interior suffices; conversely, an arbitrary cover on the subdivision uses at least one interior per corridor and at least two if neither old endpoint is chosen. Add one endpoint to the projected old cover for each such uncovered old edge, using no more than the cover size minus \(m\). Vertex Cover can be restricted to connected instances by adjoining a universal vertex (and if necessary adding isolated vertices first so any cover not using the new vertex is larger than the requested budget). Verification of the cube is polynomial. This statement does not assert hardness for bipartite bases or for preserving just the cop number.

## Trees and the exact path cost

On a tree, the ellipse for a pair \(x,y\) is the subtree at distance at most \(\lfloor(p-1-d(x,y))/2\rfloor\) from its unique connecting path. This follows from \(d(x,s)+d(y,s)=d(x,y)+2d(s,P_{xy})\). A minimum vertex set hitting all such subtrees can be found greedily and has size equal to the maximum number of pairwise disjoint required subtrees. Root the tree, repeatedly select an unhit subtree whose top (vertex nearest the root) is deepest, put its top in \(S\), and remove all subtrees hit there. Any unhit subtree intersecting the selected one contains its top: the two tops are ancestors of a shared vertex, and the other's top cannot be deeper than the selected top. So the subtrees selected in successive iterations are disjoint, giving the matching lower bound.

For \(P_n\) and \(p\ge2\), put \(L=p-1,\ R=\lfloor L/2\rfloor+1\). The minimum number of vertical edges is
\[
1+\max\!\left(0,\left\lceil\frac{n-2R+1}{L}\right\rceil\right).
\]
Indeed the untruncated ellipses are intervals of \(L\) or \(L+1\) vertices, and all intervals of \(L\) vertices occur (take pair distance \(L-1\)). If an interval hits the boundary through clipping, it contains the corresponding endpoint interval of length \(\min(n,R)\); these endpoint intervals themselves occur for the same-vertex pair at the endpoint. Thus a hitting set must hit both endpoint intervals and have gap at most \(L\) between successive chosen positions, with first and last positions at most \(R\) away from their respective boundaries when counted inclusively. Conversely those requirements hit every ellipse (if \(n<L\), only the endpoint requirements matter). Choose the first position as far right as allowed, then enough jumps of length at most \(L\) to reach the right endpoint interval. The displayed count follows. At \(p=1\), every vertical edge must remain.

## Audit and prior art

The critical-ellipse rule matched direct BFS in the three cover constructions (unmatched, partially matched, and fully matched) on all 3,230 connected labeled graph/exponent/matching tests with base order at most four and \(1\le p\le5\). The high-girth criterion also matched all 6,832 cycle/exponent/matching tests on cycle lengths 4–10 satisfying its girth hypothesis.

[Bonato–Cushman–Marbach](https://cdm.ucalgary.ca/article/download/77299/58834#page=16) study the ordinary double cover and already provide the standard bipartite reduction. The dissociation-set language is standard; see [Orlovich et al.](https://doi.org/10.1016/j.dam.2011.04.023). [Erde v2](https://arxiv.org/html/2611.36721v2) concerns weak Meyniel, not the square-root bound. Targeted searches for parity-preserving sparse vertical matchings and graph powers did not settle priority.
