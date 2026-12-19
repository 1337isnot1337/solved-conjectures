# Finite five-flow cores at bounded carving width

Every bridgeless multigraph of carving width at most seven has a nowhere-zero five-flow by Kochol’s hereditary girth theorem and the structural argument below. The state calculation independently certifies width five. For each fixed width $`w`$ a finite boundary-state saturation decides whether any counterexample of width at most $`w`$ exists. An explicit order bound depending only on $`w`$ follows by replacing repeated states on a path of the decomposition tree. The width of general bridgeless graphs is unbounded.

A carving decomposition places the vertices at the leaves of a binary tree. Each tree edge separates two vertex sets, and its width counts the physical edges joining them. Subdivide one tree edge to obtain a root with two children. Every proper node now describes its descendant vertex set and the sockets where that set meets its complement. Loops can be deleted and freely restored with nonzero current; parallel edges remain separate. The one-vertex case is immediate. [Definition of carving width](https://doi.org/10.1016/j.dam.2013.02.036).

## An explicit order bound

Fix a nowhere-zero $`\mathbb Z_6`$-flow on a bridgeless graph, which exists by [Seymour's six-flow theorem](https://doi.org/10.1016/0095-8956(81)90058-7). At each node record its arity $`j`$, the ordered tuple of the outward six-flow currents, and the exact projective $`\mathbb F_5`$ support in that same port order. At arity zero the latter records just existence. For $`j\ge1`$ the number of projective conserved words is
```math
            m_j=(4^j+4(-1)^j)/20 .
```
Indeed the number $`a_j`$ of ordered conserved words satisfies $`a_1=0`$ and $`a_{j+1}=4^j-a_j`$, and each projective orbit contains four words. Thus one upper bound for the total number of states is
```math
              N(w)=2+\sum_{j=1}^w5^j\,2^{m_j}.
```
One may order the ports by their six-flow values and break ties arbitrarily. This replaces $`5^j`$ by $`\binom{j+4}{4}`$, an upper bound for the number of six-flow histograms.

Suppose two nodes on one root-to-leaf path have the same state. Replace the strict ancestor's entire fragment by the descendant fragment, matching the two ordered interfaces. Every exterior now sees exactly the same five-flow support, and the recorded six-flow glues to its old exterior values. The graph stays bridgeless, component by component. Inside the inserted subtree the number of cut edges at each node stays the same, since each of its old sockets has one outside edge after replacement. At every retained node outside this subtree either the whole replacement lies on one side or that node is disjoint from it, so the unchanged exterior attachment ends give the same widths as before.

The result has fewer vertices. If it lacks a five-flow, at least one component lacks one. To restrict the decomposition to that component, delete the other leaves and suppress unary nodes. Each remaining cut is the restriction of an original cut and cannot have increased width. Thus a least-order counterexample **within the width bound** has no repeated state on such a path. Its rooted tree has depth at most $`N(w)-1`$, with at most $`2^{N(w)-1}`$ leaves. This gives an explicit finite size bound. The earlier [fixed-interface immersion result](ROOTED-IMMERSION-AND-EXACT-REPLACEMENT-AT-A-FIVE-FLOW-BOUNDARY.md) required no width bound inside the fragment and gave no numerical order bound.

## Saturating the boundary states

Start with the single-vertex star for each degree from zero through $`w`$. Its possible words for either group are precisely the conserved nonzero words at that degree. The leaf cut bounds the degree in the loopless graph. To join two child fragments choose any matching between a subset of the left sockets and a subset of the right sockets. Match equal and opposite currents on each new edge, and retain the combined ordered tuple on the remaining sockets if their total number is at most $`w`$. Permit arbitrary port relabellings. Every such construction gives a tree decomposition of width at most $`w`$, and every decomposed graph is obtained this way: its edges are first joined at the least common ancestor of their endpoints.

For efficiency, key a state by the arity and its exact five-flow support $`P`$. Store as its value the set of all six-words witnessed with that $`P`$. Different six-words may use different fragments. To propagate a particular six-word it suffices to choose one witnessing fragment for each child; the parent five-support depends only on the two child five-supports and the matching. Thus taking unions of six-words at a key is exact. A closed key with empty five-support and a witnessed empty six-word certifies a counterexample; a fixed point without that key certifies the whole width class.

The [standard-library verifier](verify_carving_five_flow_states.py) represents the sets of conserved ordered words by bit masks. A cycle and an adjacent interchange generate the port permutations. This reduces all matching patterns to matching one ordered suffix with an opposite ordered prefix. Both child orderings are processed whenever a key gains witnesses. One-port states have no conserved nonzero word. An already closed flowable component can be omitted without changing any other support.

The exact fixed point at width five has the following sizes. No closed nonflowable key is reachable.

| Open ports | Distinct five-flow supports | Support and six-word pairs |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 0 | 0 |
| 2 | 1 | 5 |
| 3 | 1 | 20 |
| 4 | 7 | 420 |
| 5 | 48 | 16,760 |

For testing counterexample existence one could also retain only inclusion-minimal five-supports at each ordered six-word. Substituting a reachable smaller support preserves the six-word and can only shrink the parent five-support under every matching. A reachable empty closed five-support therefore survives such pruning. The width-five certificate above keeps the full reachable state space.

## A structural proof through width seven

Kochol proved that a least-order bridgeless five-flow counterexample in any graph class closed under subgraphs and homeomorphisms has girth at least seven. For $`w\ge2`$ use the class of graphs of carving width at most $`w`$ and total maximum degree at most $`w`$, counting loops twice. This contains every loop-deleted input of carving width at most $`w`$. Deleting vertices or edges restricts a decomposition. To subdivide an edge, put the new leaf beside one endpoint. Old cuts away from that leaf preserve their widths; the two individual leaves have width at most $`w`$ by the total degree bound, including when subdividing a loop. Suppressing a degree-two vertex and restricting the tree cannot increase a cut: every replacement edge crossing the cut came from a path that crossed it. Thus the class satisfies Kochol's hypotheses. A least counterexample is connected and has minimum degree at least three by bridgelessness and degree-two suppression. [Kochol, Theorem 2](https://emis.de/ft/15813#page=2).

In a graph of minimum degree three and girth at least seven, the only bank of width at most seven on six through ten vertices is an induced seven-cycle. To check this, a forest on $`s`$ vertices has boundary at least $`s+2`$. Otherwise let $`C`$ be a shortest cycle in the bank. It is chordless and each outside vertex has at most one neighbor on it, as two neighbors would give a shorter cycle. When $`C`$ has length seven, exterior vertices meeting $`C`$ are independent. Adjacent vertices meeting $`C`$ would give a cycle of length at most six, using a path of length at most three on $`C`$ (also when their attachment is shared). Therefore on eight or nine vertices there are at most $`s`$ edges: equality beyond $`s`$ would require two adjacent exterior vertices both meeting the seven-cycle. At order ten there are at most eleven edges. Indeed twelve edges would require a seven-cycle and a three-vertex exterior tree with all three vertices meeting that cycle. Cycles of length at least eight leave at most two exterior vertices and give the same bounds. The degree sum now gives boundary at least eight for $`s=8,9,10`$. An induced seven-cycle of width at most seven has exactly one outside edge at every vertex.

A graph of minimum degree three and girth seven or more has at least 22 vertices, since the first three distance layers from a vertex contain at least $`3,6,12`$ distinct vertices. In a rooted carving decomposition of width seven take a first bank with more than seven vertices, with both children of size at most seven. If both children have size at most five, their union has eight through ten vertices and is excluded by the preceding bound. Otherwise one child is a seven-cycle $`C`$. Outside $`C`$, each vertex has at most one neighbor on $`C`$ and the vertices that do have such a neighbor are independent. A vertex with no neighbor on $`C`$ cannot be adjacent to three of these marked vertices: their distinct attachments to $`C`$ include two at distance at most two, giving a cycle of length at most six.

If the other child is a forest of order at most five, let $`h`$ count its edges to $`C`$. For the parent width to be at most seven, twice $`h`$ must be at least the width of the forest child. In some tree component of order $`b`$ the number of marked vertices must then be at least $`(b+2)/2`$. When $`b\le5`$ this is impossible. A component containing only marks is an isolated vertex, and otherwise at most one vertex is unmarked and would have to join at least three distinct marks. If the other child is a second seven-cycle, the parent width bound requires at least four joining edges. Two have consecutive attachments on the first cycle, since its independence number is three. Their distinct partners are at distance at most three on the second cycle, again giving a cycle of length at most six. This excludes the decomposition and proves the width-seven flow theorem.

The girth and degree criterion is sharp. The cubic McGee graph has girth seven and a Hamiltonian cycle on $`0,\dots,23`$ whose extra neighbors have offsets $`12,7,-7`$ repeated modulo 24. The following three disjoint eight-cycles form the three branches at a central carving node:
```math
 (0,23,16,17,10,9,8,1),\quad
 (2,3,15,14,7,6,18,19),\quad
 (4,5,22,21,20,13,12,11).
```
Bisect each cycle into consecutive four-vertex paths, then bisect each path. Its carving width is eight. Thus stronger evidence than just minimum degree three and girth seven is needed to treat width eight by this route. [McGee's girth-seven construction](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B6AF32607F85BC1B3D1159BE3F0A601E/S0008439500050463a.pdf/a-minimal-cubic-graph-of-girth-seven.pdf) and [the Hamiltonian encoding](https://mathworld.wolfram.com/McGeeGraph.html).

## A global minimum has carving width at least seventeen

A globally smallest cubic counterexample has girth at least eleven by Kochol. It therefore has at least $`1+3(1+2+4+8+16)=94`$ vertices. In a rooted carving tree take a lowest node with at least 25 vertices. Its order $`s`$ lies between 25 and 48. If its cut has width at most sixteen, then its internal average degree is at least $`3-16/s`$. For an induced graph of girth at least eleven and average degree at least $`1+x`$, the irregular Moore bound gives
```math
                s\ge M(x)=1+(1+x)(1+x+x^2+x^3+x^4).
```
In the range used below $`x>1`$; deleting vertices of degree at most one if needed leaves a nonempty subgraph of at least the same average degree. [Kochol's global girth bound](https://doi.org/10.1016/j.jctb.2009.12.001) and [Alon, Hoory and Linial's irregular Moore bound](https://doi.org/10.1007/s003730200002).

When $`s=25`$ the cubic cut has odd width, so it has width at most fifteen. But $`M(7/5)=85217/3125>25`$. For $`26\le s\le48`$, set $`x=2-16/s`$. The necessary inequality becomes $`(2-x)M(x)\le16`$. The derivative of its left side is $`2+4x+6x^2+8x^3-6x^5`$, with just one positive root by Descartes' rule and the signs at zero and infinity. It follows that the minimum on $`[18/13,5/3]`$ occurs at an endpoint. The endpoint values are $`78276784/4826809`$ and $`11771/729`$, both greater than sixteen. This contradiction proves the global lower bound. The girth-eleven input applies to a global minimum; the class-wide result above uses the hereditary girth-seven theorem.
