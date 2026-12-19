# Degree-five extension by marking single arcs

Let every vertex of a finite loopless digraph have indegree and outdegree five, with no repeated arcs. A digon is a pair of opposite arcs. A single arc is one whose reverse is absent. Let $h(v)$ count digons at $v$. Choose some single arcs to mark. Let $r(v)$ and $s(v)$ count the marked outgoing and incoming arcs at $v$.

**Theorem.** There is a majority three-coloring if

```math
s(v)\ \ge\ 1-h(v)+2r(v)
```

at every vertex. In particular a vertex on no digon can be supplied by a marked single arc from a vertex on at least three digons, or by a marked directed path with internal vertices on at least two digons, provided the whole system of paths meets the displayed inequalities.

The [Lean proof](../../lean/Conjectures/MajorityRegular/Marked.lean) establishes this criterion for ordinary three-coloring. Taking no marks covers every five-regular digraph in which each vertex belongs to at least one digon.

**Proof.** Count monochromatic unordered adjacent pairs, omitting the marked single arcs. Among the minima choose a starting coloring $g$ minimizing the number of monochromatic digons and then the number of monochromatic marked arcs. The number of counted neighbors of $v$ is

```math
10-h(v)-r(v)-s(v)\ \le\ 3(3-r(v)).
```

At any minimum the number matching the current color cannot exceed the other two color counts. Hence there are at most $3-r(v)$ counted matches. At an actual bad vertex all $r(v)$ marked successors must match, exactly $3-r(v)$ counted successors match, no unmarked single predecessor matches, and every other color gives the same primary cost. All these statements follow since at least three outgoing matches are needed and the three counts must sum to the displayed number. In fact $r(v)\le2$ everywhere, since $h(v)+s(v)\le5$ and $h(v)+s(v)\ge1+2r(v)$.

Starting from $g$, permit a bad vertex to move to any different color in its palette of two colors omitting $g(v)$. A moving vertex of a hypothetical reachable nonempty closed walk alternates between its two palette colors. A directed cycle of initially monochromatic single arcs cannot consist entirely of such moving vertices. The first vertex $z$ on that cycle to change would have a matching single predecessor $u$. If the arc $u\to z$ is unmarked this is impossible. If marked, $u$ cannot subsequently leave its initial color since $z$ never returns to that color, and all marked successors must match at a departure. The rule always has an available alternative at a bad vertex, and it preserves the primary minimum at each move.

Let $H$ consist of the vertices moving on that closed walk and the arcs between those with equal palettes, including marked arcs. Counting the actual outgoing matches over one departure from each palette color gives at least six occurrences. A fixed successor or a moving successor with a different palette can supply at most one occurrence. Thus every moving vertex has at least one successor in $H$. If it has only one then this successor matches at every departure, since we may pair any departure with one from the other color.

For any moving vertex $v$ we have $h(v)+s(v)=1+2r(v)$, since equality in the displayed degree bound is necessary at its departure. We also have $h(v)\le5-r(v)$ since only single arcs are marked. These imply $h(v)\le3$ in all cases. For $r=0$ there is at most one digon. For $r=1$ there are at most three. For $r\ge2$ the latter bound follows directly from the second inequality.

### Restrictions at the starting coloring

No moving vertex has two monochromatic digons at $g$. Otherwise $r\ge1$, and the two digons meet the entire counted match bound $3-r$, forcing $r=1$ and equality. Thus both alternatives preserve the primary minimum. One of them avoids all digon neighbors, since at most one remaining digon must be avoided. This contradicts the second choice at $g$. Hence digons in $H$ form a matching.

If $v$ has a digon in $H$ then $v$ has at most two successors in $H$. Otherwise it was bad at $g$, so all $r$ marked successors match there and both alternatives preserve the primary minimum. If either avoids every digon neighbor we improve the second criterion. Hence $h=3$ and its digon neighbors have three distinct colors. This leaves two cases. If $r=1$ then $s=0$, and either alternative removes its one monochromatic marked arc without creating another. If $r=2$ then $s=2$, and some alternative matches at most one marked predecessor, while removing both marked outgoing matches. Both cases contradict the third choice at $g$.

### Excluding a closed walk

The subgraph of single arcs in $H$ is acyclic by the first-departure argument. A sink $u$ of this subgraph has just one successor in $H$, its digon partner $v$. Immediately after $u$ leaves color $a$, vertex $v$ still has color $a$ and must itself leave before the next departure of $u$, since $u$ can depart only while matching $v$. Hence $v$ leaves each of its two colors while mismatching $u$ on at least one occasion. Across these two departures $u$ supplies no matches, at most one other successor in $H$ can supply two, and the remaining successors supply at most one each. This gives at most five occurrences in total, a contradiction.

Thus a nonempty closed walk is impossible and the process terminates with a majority coloring.
