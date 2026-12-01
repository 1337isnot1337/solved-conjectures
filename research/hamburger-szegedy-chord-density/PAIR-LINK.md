# An exact criterion for labels sharing two neighbors

**Partial theorem for Erdős #642, Erdős worker 22.** In a bipartite host choose two base vertices $x,y$ on the same shore. Choose any collection of their common label neighbors. For each selected label choose two more distinct base neighbors other than $x,y$. Make a loopless multigraph $F$ on the ordinary base points by adding one edge per label between its two chosen neighbors. Parallel edges have distinct labels.

For a connected component $K$ of $F$, put $b(K)=\max(0,e(K)-|V(K)|)$. The graph consisting of the selected labels and their four prescribed incidences contains a cycle with at least as many chords as vertices **if and only if**
```math
\sum_K b(K)\ge 2.
```
Consequently, in *any* graph avoiding the cycle and for *every* such choice of labels and pairs, the sum is at most one. In particular, for any set $W$ disjoint from the two anchors on their own shore, at most $|W|+1$ common labels of $x,y$ have at least two additional neighbors in $W$. The latter follows by choosing two neighbors in $W$ for every qualifying label.

## Necessity

A cycle with $r$ labels has $r$ base points and length $2r$. Each label has degree four in the prescribed graph, so the target forces all four of its neighbors onto the cycle. In particular $x,y$ are present. The ordinary base points on the cycle are exactly the endpoints of its $r$ selected edges of $F$. They number $r-2$. Thus those edges give a subgraph with two more edges than vertices.

In any connected multigraph $K$, a nonempty subgraph $J$ with $c$ components satisfies $e(J)-|V(J)|+c\le e(K)-|V(K)|+1$. This is monotonicity of cycle rank, also seen by extending a spanning forest of $J$ to a spanning tree of $K$. Hence the contribution $e(J)-|V(J)|$ of any selection inside $K$ is at most $b(K)$; including no edges contributes zero. Summing proves necessity.

## Choosing transitions with no closed component

We need an elementary fact about a connected loopless multigraph $D$ of minimum degree at least two and $e(D)>|V(D)|$. At each vertex one can pair two distinct incident edges so that the resulting **transition graph** on the edge labels is a union of paths, allowing isolated labels. Each selected pair gives one transition edge bearing the name of its ordinary vertex. Two parallel transitions may initially arise at different vertices.

Start by choosing any pair at each ordinary vertex. Each edge label now has at most two transitions, one at either endpoint. Consider a cycle component of transitions, including a possible cycle of length two. At every ordinary vertex responsible for a transition on this cycle all labels on the cycle use both their available transitions. There must be some such ordinary vertex $v$ with another incident label $f$ outside the cycle. Otherwise the underlying edges of the cycle would form an entire degree-two component of $D$, contrary to connectivity and positive excess. The label $f$ has no transition at $v$, so its transition degree is at most one. It is an end of a path or an isolated label.

If $a,b$ are paired at $v$, replace this pair by $a,f$. Removing the old transition opens the cycle into a path, and the new transition joins one of its ends to the path containing $f$. The operation decreases the number of cycle components by one, still selecting one transition at each ordinary vertex. Iteration proves the fact. The resulting path count is $e(D)-|V(D)|$, by subtracting transition edges from transition vertices.

## Sufficiency

If $b(K)\ge2$ in one component, keep a spanning tree of $K$ and three further edges. Repeatedly delete leaves and their incident edges. What remains is connected, has minimum degree at least two, and has two more edges than vertices. If instead two components each have $b(K)\ge1$, use a spanning tree and two further edges in each and prune leaves. We now have two components of excess one. In either case the transition construction gives precisely two paths on the retained labels.

Along each path insert the ordinary base point responsible for each transition between successive labels. The paths are disjoint, their ends are labels, and every retained ordinary base appears exactly once. Use $x$ to join the two paths at one pair of ends and $y$ to join the remaining ends. This also works for an isolated label used as a one-vertex path. The resulting cycle contains every endpoint of every retained label's multigraph edge, as well as both anchors. Every label therefore has two chords. Their total is exactly the cycle length.

For example two ordinary vertices joined by four parallel edges give the familiar $K_{4,4}$. The criterion also applies with unbounded girth in the ordinary multigraph, where this common-neighbor biclique need not occur.

## Scope

Two universally available base vertices supply the links between the two transition paths. General four-element supports may have no common pair at all. The proof supplies a local restriction on those configurations. The full constant-density question remains open.

[Exhaustive finite check](verify_pair_link.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121) · [Full problem](https://www.erdosproblems.com/642)
