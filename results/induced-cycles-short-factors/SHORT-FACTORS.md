# The induced-cycle conjecture for factors of triangles and squares

**Theorem.** Let $G$ be a finite connected simple cubic graph having a spanning 2-factor consisting of triangles and squares, with chords allowed. Then
```math
c_{\rm ind}(G)\ge |V(G)|/2.
```
Equality holds precisely for the [joined three-square examples](TIGHT-FAMILY.md). In particular, a single triangle in the given 2-factor forces **strict** inequality. For disconnected graphs apply the theorem to each component.

This is a partial result toward [Henning, Joos, Löwenstein and Sasse, Conjecture 1](https://arxiv.org/pdf/1406.0606#page=15), tracked at [#933](https://github.com/1337isnot1337/solved-conjectures/issues/933). The source gives a stronger bound for claw-free cubic graphs. We treat mixtures of triangles and squares without assuming claw-freeness, connectivity after edge deletion, or any condition on how the cycles are matched.

The number $`c_{\rm ind}`$ is the maximum size of a vertex set inducing a union of cycles. Contract each factor cycle to a vertex to obtain a multigraph $R$. The remaining edges are a perfect matching in $G$. Their ends in $R$ are called ports, each port representing a different original vertex. Keep the cyclic order of the ports. A loop takes up two ports and is possible only across a square diagonal.

## A balanced coloring lemma

Let $H$ be a connected bridgeless multigraph with degrees in $`\{2,3,4\}`$. A coloring of its edges red and blue is admissible if each vertex has even red degree and each degree-four vertex has red degree two. Then there is a probability distribution on admissible colorings giving every edge red probability $1/2$. **Any specified admissible coloring can be included with positive probability** in such a distribution.

If all degrees are four, use an alternating Euler coloring and its swap with equal probabilities, or use the specified coloring and its swap.

Otherwise split off the degree-four vertices successively. At a vertex $v$ pair its four ports, remove the vertex and join the incident edges along each pair. With a loop, pair each loop port to a different nonloop port, replacing the traversal of the loop by a single edge between the remaining ends. This keeps the graph connected and bridgeless. At most one of the three pairings is thereby excluded. If a coloring is specified, insist throughout that originally incident edges paired at a split have different colors in that coloring. There are two pairings between differently colored ports, so at least one is available at each step.

For clarity about later splits, a current edge is a path or trail of original edges with colors alternating at the already paired ports. The two colors visible at its ends need not agree. The pairing condition always concerns the colors visible at the current vertex. Thus even for a current loop we can meet the condition.

Here is the cut argument for a vertex without a loop. In a bad split a nonempty proper subset of the other vertices has cut size at most one after splitting. Before splitting, each of its two sides in $H-v$ must have cut size at least two in $H$. If the partition has $l$ crossing edges in $H-v$, then $l\le1$. Each side has at least one port from $v$. The number of split pairs crossing must be zero, since a single crossing would require $l=0$ and hence two ports on each side, forcing an even number of crossings. Thus the sides have two ports each and only the pairing within the sides can be bad.

There is at most one such partition of the four ports. If $H-v$ is disconnected, it has two components with two ports each, and a cut of size at most one in it leaves at least one component intact. If it is connected, the cuts of size one are bridge cuts. Two such cuts cannot cross in all four regions, whereas different two-against-two partitions of the ports would do so. This proves the split assertion. No split discards a circuit of edges without any remaining end.

At termination the remaining connected bridgeless graph has degrees two and three. A color bit at one end of each edge determines the bit at the other end by adding, modulo two, the number of paired transitions along that edge. These shifts have even total since each split made two transitions. Requiring an even sum of the incident bits at each remaining vertex is therefore consistent. Indeed, after moving the shifts to the right the incidence equations have right sides summing to zero. Choose arbitrary bits off a spanning tree, then solve from its leaves inward. This works for loops as well, whose two variable occurrences cancel.

Use the uniform distribution on the solutions. Every remaining edge is on a cycle, possibly a loop or a parallel pair. Toggling the bits on that cycle is a bijection interchanging the two choices on the edge. Consequently every original edge has red probability $1/2$. Alternation gives exactly two red ports at each split vertex. A specified coloring respected by the splits is among the solutions. This proves the lemma.

## Lifting a coloring

Delete the bridges of $R$ and work in one connected component $H$ of what remains. Call the ports on edges of $H$ live. Each vertex has live degree zero, two, three or four. The zero case is an isolated vertex and has the empty coloring. Use the lemma in every other case. In reserving ports for the later bridge choices we allow at most one distinguished nonlive port $p$ in this component.

Select the red ports. At an active triangle (two red ports), these are adjacent. At an active square with adjacent red ports they too are adjacent. For an active square with opposite red ports, select also one of its other two ports as a middle vertex. The following rule avoids all blue matching edges between selected vertices.

* Use a nonlive middle vertex whenever possible, avoiding $p$ if required. At a square with two nonlive choices this is always possible.
* The remaining squares needing a middle vertex have two live blue ports, except possibly the square containing $p$ if it has only one live blue port and $p$ is forbidden. Select one live blue port at each. The blue edges at these squares form paths and cycles when followed through the squares with two such ports. Orient cycles cyclically and paths consistently, starting at the exceptional square if present. Select the outgoing port at each square still needing a middle vertex. A path may end at a port with no selection requested. The exceptional square has only one live blue port, so it cannot occupy both ends of a path.

In this description one can equivalently split each vertex with no request into separate terminal ports before orienting the paths. Each blue edge has at most one selected end, including a loop. Every selected red port has one internal neighbor and its red matching edge. Every middle vertex has two internal neighbors. Inactive factor cycles are left empty for now. This realizes an induced union of cycles within the component.

If $L$ denotes the number of live ports, the expected number of red ports is $L/2$. In the absence of bridges this already proves the bound.

## Bridges give strict inequality

Root the tree of bridge components at either end of a bridge, treating the other side separately. In a side on $n$ original vertices with root port $p$ at the cut, let $a$ be the optimum with $p$ avoided and $m$ the unrestricted optimum. We prove
```math
a\ge (n-1)/2,\qquad m\ge(n+1)/2.
```
Each side has odd order by summing degrees. For a leaf side at least one inequality will be strict.

Assume the inequalities for the child sides with orders $`n_1,\ldots,n_b`$. For a selection in the top component let $s$ count selected live ports and $t$ indicate selection of $p$. At the $i$-th child bridge an unselected top port allows at least $`(n_i+1)/2`$ vertices below. A selected top port itself contributes one and still allows $`(n_i-1)/2`$ below. No bridge has two selected ends. Thus the total is at least
```math
s+t+\sum_i (n_i+1)/2
=(n-1)/2+(s-L/2)+t.
```
Use the lifting rule avoiding $p$. Some coloring gives $`s\ge L/2`$, proving the first inequality. If any such choice has $`s\gt L/2`$, the second follows too, since $L$ is even.

In the remaining case every coloring in the support has exactly $L/2$ red ports and no live middle vertex is needed or used by the rule avoiding $p$. Indeed the red count alone has mean $L/2$. We show how to get a gain of at least one in the formula.

* If the component has no live ports, select its entire factor cycle including $p$.
* If the cycle of $p$ has three live ports, it is a square. At live degree three each of the three possible red pairs has probability $1/4$ by the three edge marginals and even parity. In particular the opposite pair occurs. Avoiding $p$ then uses a live middle vertex, contradicting the remaining case.
* At live degree two the red pair occurs with probability $1/2$. If the two live ports are opposite on a square, take that coloring and use $p$ as middle vertex instead of the other nonlive port.
* Otherwise the two live ports are adjacent on a triangle or square. Use a coloring in which they are blue. The entire factor cycle of $p$ can be added. There is no loop between its live ports by simplicity, and no live blue port elsewhere is selected. The gain in $s+t$ is three.

For a leaf with only the parent bridge, the port $p$ is either on a square with three live ports or on a triangle with two. Thus either $a$ already exceeds its bound or the last case makes $m$ strictly larger than its bound. This proves the induction. Choose a bridge incident with a leaf of the component tree. Combining the two sides with one root avoided, using whichever of the two inequalities is strict at the leaf, proves strict inequality for $G$.

## Strictness with triangles in the bridgeless case

Suppose $R$ is bridgeless and some vertex has degree three. Assume for contradiction that equality holds. The coloring lemma and lifting rule show that **every** admissible coloring has exactly half the ports red and **no** square has opposite red ports in any admissible coloring. Indeed any specified coloring occurs with positive probability in a distribution with the right marginals. An opposite pair gives a strict gain in the expectation, and a nonconstant red count would have to exceed its mean somewhere.

Use the [two-edge cut decomposition](SQUARES.md#separating-the-two-edge-cuts) on $R$. That argument for the classes uses only the lower cut bound two. For a class $A$, every outside component attaches with two edges. Replace it by a marked edge, getting $K$ on $A$ with no cut of size below three. The two boundary edges have equal color in every admissible coloring by red parity. Every admissible coloring of $K$ extends to $R$, since the lemma on $R$ supplies either common color on each boundary and the outside components are disjoint. This argument uses the marginal probabilities, without needing a color swap at degree three.

### A class cannot mix the two degrees

Suppose $K$ has both degrees three and four. Fix a degree-four vertex $v$. Split all other degree-four vertices, keeping every cut of size at least three. We justify this version of splitting next.

At a split vertex $w$ there is no loop because the cut at $w$ has size at least three. A pairing that produces a cut of size below three must pair within two sets of two ports separated by a cut of size at most two in $K-w$. Indeed one or three ports on a side require at least two original crossings away from $w$ and give another from the split. Zero or four ports cannot cause a deficit.

If all three pairings were bad, choose a witnessing cut for each. For two witnesses the four intersections each contain one port, so each region has boundary at least two in $K-w$. The sum of these boundaries is at least eight. It is at most twice the sum of the two cut sizes, which is at most eight. Hence no edge crosses both cuts. This holds for every pair of witnesses. Now partition by all three witnesses. The four regions containing a port each require boundary at least two, but no edge between regions can join two of these four. Any two ports are separated by two of the three witnesses. Thus at least eight distinct edges cross the partition, whereas the three cut sizes sum to at most six. This contradiction proves the required splitting property at each step.

In the resulting graph deletion of $v$ leaves a connected graph, since distinct components would each require three of its four ports. All remaining vertices other than $v$ have degree three. Prescribe red on an opposite pair at $v$, blue on the other pair. Solve the same shifted incidence equations as in the coloring lemma at the other vertices. The sum condition holds because the four prescribed bits sum to zero modulo two and the total shift is even. Connectivity after deletion gives a solution. Lifting the splits gives a forbidden opposite pair. Thus every class containing a triangle consists entirely of triangles.

### A triangle class permits a change in the red count

There is a triangle class $A$ for which at most one component of $R-A$ contains any triangle. If the triangles lie in one class this is immediate. Otherwise choose an inclusion-minimal side $X$ of a two-edge cut having triangles on both sides. All triangles in $X$ are in a single class. If two were separated, let $Y$ be a separating side avoiding a fixed triangle outside $X$. The intersection and union of $X,Y$ are nonempty proper sets. Submodularity forces both to have cut size two, contradicting minimality of $X$ via its intersection with $Y$. The class $A$ of these triangles is contained in $X$, and the connected complement of $X$ contains all other triangles.

For this $A$, the graph $K$ is cubic and has no cut smaller than three. It has a cycle avoiding the one marked edge leading to other triangles, if present. Deleting that edge leaves a connected bridgeless graph, and a nonempty cubic graph with this cut bound has at least two vertices and at least three edges. Use two colorings of $K$, one with no red edges and the other with just the cycle red. Extend both to $R$, keeping the same choice on the possible outside component with triangles. Every other outside vertex is a square and always contributes two red ports. The red count therefore changes, a contradiction.

This proves strictness whenever the factor contains a triangle. For factors consisting solely of squares, the [square-factor classification](SQUARES.md) gives exactly the stated equality family.

## Checks and limits

Run `python3 -B check_short_factors.py` and `python3 -B check_squares.py` in this directory. The [mixed check](check_short_factors.py) uses the [cycle-space optimizer](check_squares.py) on the original cubic graph. It generates all size orders through four blocks with at least one triangle, numbering new blocks in discovery order and rotating their first ports to zero. On 12 December 2026 it checked 1,119 connected matching patterns allowing isomorphic repetitions, including 63 with a bridge. It directly enumerated vertex subsets on both sides of every bridge in those patterns, checked the rooted bounds and compared the resulting combination to the whole-graph optimum. Further tests cover branching bridge trees and two placements of a pair of bridges on a square.

The proof is written, with no Lean verification. The short-cycle factor hypothesis is essential to this argument. The unrestricted conjecture remains open.
