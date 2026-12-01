# Closing a dense path into a chord-rich cycle

**Partial theorem for Erdős #642.** If a finite simple graph has a path on $p$ vertices whose vertex set spans at least $6p$ edges, the graph contains a cycle with at least as many chords as vertices. In particular the Hamburger–Szegedy bound holds for all graphs having a Hamiltonian path. The path may have nonadjacent ends and the graph need not be 2-connected.

Call a graph *admissible* if every cycle has fewer chords than vertices. We prove the contrapositive by covering the edges on a given path with short intervals. Throughout, interval endpoints are positions on the path, and the size of an interval counts both endpoints.

## One cut

Fix two consecutive nonempty intervals of a path, with a cut between them. Consider any nonempty family of edges crossing the cut between the two intervals. Write $a$ for their leftmost endpoint, $d$ for their rightmost endpoint and $L=d-a+1$. In an admissible graph the entire interval from $a$ through $d$ spans at most $3L$ edges.

If $ad$ is an edge, the spanning path of this interval closes into a cycle when $L\ge3$. The interval then spans at most $2L-1$ edges. For $L=2$ it spans one.

Otherwise take crossing edges $ac$ and $bd$ achieving the two extremes. Their order is $a < b < c < d$. The path from $a$ through $d$, together with these two edges, is a theta graph with branch vertices $b,c$. Its three internally disjoint branches run directly along the path from $b$ to $c$, via $a$, and via $d$. Its three cycles are the unions of the three possible pairs of branches. Each pair of vertices of the interval belongs to at least one common cycle. Thus each edge outside the theta graph on those vertices is a chord of at least one of the three cycles.

The theta graph has $L+1$ edges and each is on two of its three cycles. The sum of their lengths is $2(L+1)$. Each cycle has at most its length minus one chords. Hence the interval spans at most
```math
(L+1)+2(L+1)-3=3L
```
edges. The argument allows either extreme edge to have endpoints next to a branch vertex. In the theta case both extreme edges skip at least one path vertex.

## The sweep along the path

Number the path vertices from $1$ to $p$. Start with the singleton block $B_0$ at vertex 1 and let $r_0=1$. As long as $r_i<p$, put $r_{i+1}$ equal to the largest index adjacent to any index at most $r_i$. The next path edge ensures strict advance. Let $B_{i+1}$ consist of indices from $r_i+1$ through $r_{i+1}$.

Every edge going from the prefix through $r_i$ to its right starts in $B_i$. Indeed, a vertex in an earlier block would already have reached that right endpoint when $r_i$ was defined. Every such edge ends in $B_{i+1}$ by maximality. Apply the one-cut bound with all these crossing edges. Their rightmost endpoint is $r_{i+1}$. If their leftmost endpoint is $a_i$, the interval from $a_i$ through $r_{i+1}$ contains every edge whose larger endpoint belongs to $B_{i+1}$, including those entirely within that block.

This interval is contained in $B_i\cup B_{i+1}$. Summed over all cuts, its sizes total at most $2p-|B_0|-|B_t|$, where $B_t$ is the final block. The first block has no internal edge. For $p\ge2$ we obtain
```math
e(G[V(P)])\le 3(2p-|B_0|-|B_t|)\le 6p-6.
```
The singleton case is immediate.

## What remains

A positive answer to the following sufficient condition would settle the full conjecture. Does some absolute average degree force a path whose vertex set spans at least six edges per vertex? The sweep proves that it is enough to find such a path, with no extra closing edge or expansion hypothesis. The degree of the host alone does not say how many edges stay on a specific path.

[Problem and sources](https://www.erdosproblems.com/642) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121) · [Exhaustive interval check](verify_traceable.py)
