# A frozen pseudoforest bisection under single-vertex exchanges

**Partial obstruction, November 29, 2026.** There is a simple,
5-edge-connected, 5-regular graph with a pseudoforest bisection of
matching deficiency one from which **no** single-vertex exchange preserves
pseudoforests. Thus a repair theorem allowing only such exchanges is false,
even without a bound on sequence length and without requiring monotonic
improvement. A simultaneous two-for-two exchange succeeds. This does not
disprove Tutte's conjecture. Priority for this obstruction is unestablished.

## Construction

Use vertices $`a_0,\ldots,a_{12},b_0,\ldots,b_{12}`$.
On each side put the four triangles on consecutive triples
$`(0,1,2),(3,4,5),(6,7,8),(9,10,11)`$; vertex 12 is isolated within
its side. Add the following cross edges, interpreting subscripts modulo
three only where explicitly written:

- For $`0\le i\le4`$, add
  $`a_i b_{6+(i\bmod3)}`$, $`a_i b_{9+(i\bmod3)}`$,
  $`a_{6+(i\bmod3)}b_i`$ and $`a_{9+(i\bmod3)}b_i`$.
- Add $`a_5b_5,a_5b_8,a_5b_{11},a_8b_5,a_{11}b_5`$.
- For $`0\le i\le4`$, add $`a_{12}b_i`$ and $`a_i b_{12}`$.
- For $`6\le i\le11`$, add $`a_i b_i`$.

There are 26 vertices and 65 distinct edges. The graph is invariant under
interchanging the two sides. Every triangle vertex has two internal and
three cross edges, and each of the two remaining vertices has five cross
edges. Hence it is simple and 5-regular.

The exact checker supplies five edge-disjoint paths from $a_{12}$ to each
other vertex and independently verifies every path against the displayed
edge set. Every nontrivial cut separates the root from one of those
vertices and therefore meets five distinct path edges. Since the root has
degree five, the edge connectivity is exactly five. This finite
connectivity certificate uses integer arithmetic and no external package.

## Why every single-vertex exchange fails

The displayed bisection consists on each side of four unicyclic components
and one isolated tree component. There is no edge $`a_{12}b_{12}`$.
Its tree-component contact graph has one vertex on each side and no edge,
so its matching deficiency is one and its orientation section is zero.

Consider an exchange of $a_u$ with $b_v$.

First suppose $`5\le u\le11`$. This vertex has one cross neighbor in
each of three distinct opposing triangles, and no edge to $b_{12}$.
If $b_v$ is a neighbor, its deletion removes the only attachment to that
triangle, leaving attachments to two intact triangles. If it is not a
neighbor, its deletion breaks at most one of the three triangles, again
leaving at least two intact ones attached to $a_u$. Thus inserting $a_u$
merges two cycles in one component. The new side is not a pseudoforest.

If $u=12$, deleting $b_v$ leaves at least four of its cross edges.
All their endpoints belong to original triangles. Among the components
that these edges attach to, at most one has become a tree by deletion of
$b_v$; the others are unicyclic. If there are $r$ surviving edges and
$t$ attached tree components, the component after adding $a_{12}$ has
cycle rank $`r-t\ge4-1=3`$. This exchange also fails.

It remains that $`0\le u\le4`$. Such a vertex meets $b_{12}$ and one
vertex in each of the triangles $`(b_6,b_7,b_8)`$ and
$`(b_9,b_{10},b_{11})`$. Unless $`6\le v\le11`$, both triangles
stay intact and become joined through $a_u$, again violating the
pseudoforest condition. But when $`6\le v\le11`$, the already proved
first case, with the sides interchanged, shows that moving $b_v$ into the
other side fails. This exhausts all exchanges.

## A larger move and reproducibility

Simultaneously exchange $`\{a_0,a_6\}`$ with $`\{b_0,b_6\}`$.
Both resulting induced graphs have two tree components and two unicyclic
components. The resulting section has exactly **64 orientations**.
The checker obtains this both from the tree-component permanent formula
and an independent constrained tensor contraction. Thus the graph does
have a 3-flow; the frozen state obstructs only the proposed repair moves.

```sh
python3 research/tutte-three-flow/frozen_exchange.py
```

[The checker](frozen_exchange.py) also verifies all 169 single-vertex
exchanges directly. The construction and the immobility argument above
explain why they all fail, rather than relying only on their enumeration.
Any general section-selection theorem must allow larger simultaneous
moves, permit temporary failure of the pseudoforest condition, or use
information that is not retained by this reconfiguration system.
