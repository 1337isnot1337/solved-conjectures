# Three classes of midpoints

This gives a deterministic case of the $5/9$ lower bound in [Erdős 757](https://www.erdosproblems.com/757). It allows arbitrary permutations of the midpoint labels between successive layers. The [earlier random construction](switching.md) requires a local separation test but has no three-class hypothesis.

## Statement

On an $n$-point $(4,5)$-set, join the ends of each three-term progression by an edge and label it by its midpoint. Call this graph $G$. By the [pair-sum argument](switching.md), labels are distinct and deleting a set that meets every progression leaves a Sidon set.

Suppose the maximum degree in $G$ is at most two and each point has a grade modulo three. Require both ends of every progression to have grade one more than its midpoint. Count the odd cycles $o$, the paths of odd **order** $p$ (including isolated points), and the isolated points $z$ in $G$. There is a Sidon subset of size at least

```math
\frac{5n+p+z-o}{9}.
```

In particular, $5n/9$ holds whenever $o\le p+z$. The grading is a restriction. The argument only needs that the edges have distinct labels of the prescribed grades.

## An independent set with additional constraints

Start with a simple graph on $q$ vertices of maximum degree two. Add $r$ constraints. Each joins two disjoint cliques of the starting graph, each of size one or two. It forbids selecting any vertex of the first together with any vertex of the second. An independent set respecting all constraints has size at least $(q-r)/3$.

**Proof.** Form a multigraph with a vertex for each starting component and an edge for each constraint. Include loops when both sides are in the same component. Process each connected part of this multigraph separately.

Assign different incident constraints to all the odd cycles of the starting graph in this part, with one possible exception. Indeed, if the part has a path or even cycle as a vertex, root a spanning tree there and use parent edges for odd cycles. If every vertex is an odd cycle and there is a multigraph cycle, use its edges cyclically, then attach the remaining vertices by a rooted forest. This includes loops and parallel pairs. If every vertex is an odd cycle and the part is a tree, leave the root unassigned.

On each odd cycle, choose an independent set of size half its order rounded down, avoiding the whole side of its assigned constraint in the cycle. This is possible by deleting two consecutive vertices containing that side, leaving a path of odd order. If a root is unassigned, choose any maximum independent set there. In the all-odd tree case every constraint has now been respected and at least a third of all vertices have been chosen.

Otherwise take a maximum independent set in each remaining path or even cycle too. Write $t$ for the number of odd cycles in the part, and $q',r'$ for its vertex and constraint counts in the original problem. We have selected $s\ge(q'-t)/2$ vertices. Each of the remaining $r'-t$ constraints rules out at most one pair among them, since each side is a clique. A graph on $s$ vertices with at most $e$ edges has an independent set of size at least $(2s-e)/3$. Indeed, retain each vertex that comes before all its neighbors in a uniform random order and sum

```math
\frac{1}{d+1}\ge\frac{4-d}{6}
```

over the degrees $d$. This inequality is equivalent to $(d-1)(d-2)\ge0$ and uses integrality. Taking $e=r'-t$ proves the claim after summing over parts.

## Replacing pairs of labels by one point

Choose a cyclic order $A,B,C$ of the grades, so an edge in $B$ has label in $A$. Write $a,b,c$ for their sizes. Begin a transversal of the progressions with a minimum vertex cover of $G[A]$, of size $s$, and every point of $B$. This meets every progression. There are $r_0\le a-s$ edges in $G[B]$ whose labels have not been taken. Denote their set by $U$. We may drop points of $B$ as long as we never drop both ends of any edge of $U$ and we provide for any affected edges in $G[C]$.

Make the following list of possible moves.

- For each degree-two point of $G[C]$, drop the two labels of its incident edges and take this point in return.
- For each point of $B$ that labels no edge, list two copies of the move dropping this point alone. We can use at most one copy. The duplication is for counting.

Every move saves exactly one point. Join moves if they drop a common point of $B$. Each point occurs in at most two moves. These are the copies of a single deletion or the moves at the degree-two ends of its labelled edge. The move graph thus has maximum degree at most two. If $m_C$ is the number of edges and $z_C$ the number of isolated points in $G[C]$, the number of moves is

```math
q=2m_C-c+z_C+2(b-m_C)=2b-c+z_C.
```

For an edge $xy$ of $U$, the cliques of moves dropping $x$ and $y$ might intersect. A move in the intersection must be deleted. There is at most one such move, since two distinct edges of $G[C]$ share at most one point. Connect the remaining moves on the two sides if both exist. They are the two neighbors of the deleted move. This replacement preserves maximum degree two, even for simultaneous deletions. More explicitly, each added edge at a surviving vertex replaces an edge from it to a deleted neighbor, and a deleted move drops just one forbidden pair. Ignore repeated edges. Each such constraint has now been fully enforced at the cost of one vertex.

The other constraints with nonempty sides join disjoint cliques. The preceding lemma therefore gives at least $(q-r_0)/3$ compatible moves. Their dropped labels are all different. Every affected progression with ends in $C$ is met by the replacement point, and every edge of $U$ retains at least one end. Thus the transversal has size at most

```math
s+b-\frac{q-r_0}{3}
\le \frac{n+2s-z_C}{3}.
```

For each path, matching consecutive points gives a lower bound on its minimum vertex cover and taking alternate points attains it. On a cycle the cover number is half the length rounded up, since the complement has no consecutive points. Hence $2s=a+o_A-p_A$, using the counts restricted to $A$. Average the last bound over the three choices of starting grade. The minimum transversal has size at most $(4n+o-p-z)/9$, as claimed.

See [integer examples](layers.md) and [finite checks](grading_check.py).
