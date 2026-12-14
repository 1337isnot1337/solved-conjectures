# Rotation–matching closure across a separator

14 December 2026. [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390), continuation of [separator attachment](SEPARATOR-ATTACHMENTS.md). Written self-audit, no independent review or priority claim. This is an integral Hamiltonicity criterion with a prescribed low-chromatic complement, not a solution of the unrestricted conjecture.

## Statement

Let G be a finite simple graph on at least three vertices and let S be a clique in G. If G-S is k-colorable and G is (3k-1)-tough, where k is a positive integer, then G is Hamiltonian. S need not itself be a cutset. The k=1 bound is not sharp: the known split-graph threshold is 3/2.

The proof uses a path-cover rotation lemma independent of toughness or the clique hypothesis. Put H=G-S and choose a spanning vertex-disjoint path cover P_0 of H with the minimum possible number of paths, then maximize the number of terminal slots assigned to distinct adjacent vertices of S over all minimum covers. An ordinary endpoint has one slot and a singleton path has two. If some terminal slot remains unassigned, there is a nonempty R contained in V(H) with
```math
\lvert N_G(R)\setminus R\rvert\le 2\lvert R\rvert-1.
```
More precisely, external neighbors in H are neighbors of R along edges of the initial path cover, and the S-neighbor union is bounded by the number of initial matched slots at R.

## Marked endpoint proof

Mark one unassigned slot. In the following operations all other unassigned slots are left unassigned and the set of assigned separator vertices stays unchanged. The marked vertex may also have another slot if it is on a singleton path.

1. **Separator exchange.** If the mark is at v and v sees a separator vertex s currently assigned to another slot w, assign s to the marked slot and transfer the mark to w. An available unassigned s adjacent to a mark would contradict maximality.
2. **Path rotation.** If the mark is at endpoint v and x is adjacent to v in H, add vx and remove an incident old path edge xy so that y acquires the marked slot and v loses just its marked slot. If x is internal to a different path, one can remove either edge at x: this joins the marked path to one fragment of the other path, leaving the other fragment as a path. If x and v are on the same path, remove the edge at x in the direction toward v, whenever it is not already vx. In that case the rotation reverses the prefix. If x was the other endpoint of that same path, adding vx closes it temporarily and deleting xy reopens it, leaving x an endpoint. If x is on another path and is itself an endpoint, one could merge paths, violating the minimum cover size; this cannot occur. If vx is already a path edge at v, its other end x is already an original path neighbor of that marked vertex whenever needed below.

In every used path rotation all unmarked slots persist at their physical vertices, including match assignments, since only v loses one and y gains one. A newly created singleton just acquires a second slot. All used rotations preserve the path count: the different-path internal pivot produces two paths; the same-path pivot produces one. Thus maximality and minimality continue to apply in every reachable state.

Let R consist of vertices supporting a mark reachable by finitely many such operations. At least the first marked vertex belongs to R. Every changed path edge touches R: the added edge has tail v, and the removed edge has y as its new mark. Hence any initial path edge with both ends outside R remains present in all states. Also, the path degree at a vertex outside R never changes.

Now let x in H outside R neighbor a reachable marked vertex v. If x, in that reachable state, lies on a different path, it must be internal, so use a rotation to make a current path neighbor y of x a mark. If x lies on the same path, rotate, again creating a mark y adjacent to x along the current path, unless vx is already a path edge, in which case take y=v. The other-endpoint case uses the cycle opening operation above. To deduce that x has a neighbor in R along an initial path edge, suppose not: all initial path edges at x then have both endpoints outside R and persist, and the path degree of x is invariant, so these *are all* current path edges at x. This contradicts the existence of the current neighbor y in R. Consequently the H-boundary of R is contained in its initial path-edge neighbor set.

If s is adjacent to a vertex of R, consider a state marking one such neighbor. By the separator exchange, s is assigned, and its current partner lies in R. An initially assigned port whose partner lies outside R never changes its assignment: the first reassignment would make that partner reachable. An initially unassigned port is never newly assigned in a permitted exchange. It follows that every such s was initially assigned to a slot at R. So there are at most the initial matched slots at R.

At each vertex the initial path degree plus the slot count is two. Sum at vertices of R, using at least one initially unassigned slot there. The boundary in H is at most the degree sum and the boundary in S is at most the matched slot count, proving the bound.

## Applying toughness

We may assume G noncomplete and H nonempty. For any nonempty independent set I of G, |N_G(I)| is at least t|I| in a t-tough G: for two or more members removing the neighbor union isolates all members. A nonuniversal singleton is isolated from at least one surviving nonneighbor, and a universal singleton has at least the degree of a nonuniversal vertex. If there were an unassigned terminal slot, take an independent subset I of R with size at least |R|/k. Its neighbors outside R lie in the proved boundary and inside R they lie in R minus I. Thus
```math
t\lvert I\rvert
\le\lvert N_G(I)\rvert
\le 3\lvert R\rvert-\lvert I\rvert-1
\le(3k-1)\lvert I\rvert-1,
```
a contradiction. Therefore all slots match distinct actual vertices of S. They turn each path of H into a path between distinct separator vertices. Link them and all unused separator vertices cyclically using edges of the clique. This is a Hamilton cycle. The complete graph and H empty are immediate.

## Refinement by counting terminal vertices

The sufficient threshold above improves to the positive root of
```math
t=3(k-1)+6/(t+1).
```
In particular the bipartite-complement threshold from this proof is at most 1+sqrt(10), rather than 5. This is still a condition on a prescribed clique complement, not a toughness threshold for arbitrary graphs.

For the proof retain the notation of an unmatched state. Let r=|R|, let s be the number of initial slots at R, let u be the number of initially unassigned slots there (so u≥1), and let a be the independence number of G[R]. Two terminals of different paths in a minimum path cover cannot be adjacent, since they would merge the paths. Hence the initial ordinary terminals in R induce at most a matching, and singleton terminals have no terminal neighbors. Choose all the singleton terminals and at least half the ordinary terminals. This gives s≤2a, with a singleton counted twice in s. The earlier boundary bound gives (t+1)a≤3r−1.

Now sum the independent-neighborhood lower bounds over the k colour classes of R (empty classes contribute zero). A vertex of R can be counted in at most k−1 internal color-neighborhoods. An exterior vertex of H is likewise counted at most k−1 times because H is properly k-colored. The H-boundary bound is at most 2r−s. A separator vertex can be counted in at most k colors and the S-boundary bound is at most s−u. Therefore
```math
tr\le (k-1)r+(k-1)(2r-s)+k(s-u)
=3(k-1)r+s-ku.
```
Combining with s≤2a≤(6r−2)/(t+1) gives a strict contradiction at or above the stated root. This bound uses only the proper colouring of H and terminal-slot information; it does not require any singleton-free covering assumption.

## Attribution and exact scope

[Pósa’s rotation technique](https://doi.org/10.1016/0012-365X(76)90068-6) is the starting operation; here the active endpoint is tracked jointly with reassignment at a separator and can move between paths of a minimum cover. [Kratsch–Lehel–Müller](https://doi.org/10.1016/0012-365X(95)00190-8) already gives the sharper split-graph special case. [Shan](https://arxiv.org/abs/2611.12519) works with dense nearly regular graphs via robust linkages, and [Chen–Fan–Liu](https://arxiv.org/abs/2612.05315) require an induced matching prohibition. Searches for tough graphs with a clique and bipartite complement, terminal path-cover rotations and related clique separators located no matching general graph class theorem, but priority is not certified. The criterion has not established that a general tough graph has a clique with this kind of complement.
