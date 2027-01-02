# Maximum cuts on a pentagon of failed path reconnections

Choose a four-edge-connected three-flow counterexample of minimum vertex order and minimize its edge bipartization number $`\tau`$ among counterexamples of that order. Suppose it is quintic and an induced three-vertex path has four-edge-connected exterior. If the graph of failed path reconnections contains a pentagon, every maximum cut of the original graph has the following properties.

- If both path edges are monochromatic, all eleven socket owners have the opposite color to the three path vertices. The path is an entire three-vertex component of its color class. In particular no three-vertex subpath of a monochromatic component of order at least four has such a failure pentagon.
- If exactly one path edge is monochromatic, denote the common color of its two vertices by plus. The remaining vertex is an endpoint. Each of its two socket pairs has strictly more plus-colored owners than the indicator that the distinguished socket owner is plus. If the distinguished owner is plus, all four external edges at the remaining endpoint cross the cut. If it is minus, each pair at that endpoint contains at least one crossing edge.
- If both path edges cross the cut, give the endpoint color the name plus. The socket pair attached to the middle vertex has the largest number of plus owners among the five pairs, allowing ties.

Here the pentagon specifies the distinguished singleton $`z`$ and five pairs $`P_0,\ldots,P_4`$ in cyclic order. Every failed path has two whole pairs at each endpoint and the singleton and remaining pair at its middle. The five prescribed failures use every consecutive union $`P_i\cup P_{i+1}`$ as an endpoint and each $`\{z\}\cup P_i`$ as a middle set. [Conditional isolation of every failed reconnection](SMALLER-CAP-CERTIFICATES-OUTSIDE-THE-FAILED-PETERSEN-GRAPH.md).

## Comparing the same-order graphs

All reconnections of the path are four-edge-connected. A cut splitting the exterior already has four edges there. A nonempty shore within the three path vertices induces a forest and has quintic boundary at least five. Each failed reconnection is therefore another counterexample of the same order, and its minimum number of monochromatic edges over all two-colorings is at least $`\tau`$.

Fix any maximum cut of the original graph and freeze the colors of its exterior vertices. Let $`c`$ count the original monochromatic edges among the eleven socket edges and the two path edges. In coloring any of the five failed reconnections, the number of monochromatic edges counted on those same thirteen positions must be at least $`c`$, or the total would fall below $`\tau`$.

For either choice of a color $`s`$, let $`n_s`$ count all its socket owners, $`p_i(s)`$ count its owners in $`P_i`$, and $`z_s`$ be one or zero according to whether the singleton owner has color $`s`$. The minimum local cost over all colorings of all five failed paths is
```math
 \min_{s\in\{+,-\}}
 \min\left\{
  2+n_s,\,
  5+n_s-2\max_i(p_i(s)+p_{i+1}(s)),\,
  3+n_s-2\bigl(z_s+\max_i p_i(s)\bigr)
 \right\}.
```
This quantity is at least $`c`$. For the first term color all three new vertices $`s`$. For the second, give two vertices color $`s`$ and the opposite color to an endpoint. The single monochromatic path edge and the four sockets at that endpoint give local cost $`5+n_s-2a`$ if $`a`$ of those four owners have color $`s`$. Maximizing $`a`$ over the possible endpoints gives the stated term. Placing the opposite color at the middle instead gives zero monochromatic path edges and local cost $`3+n_s-2a`$, where $`a`$ counts color $`s`$ at the three middle sockets. These possibilities exhaust the colorings.

When all original path vertices have color $`s`$, the cost is $`2+n_s`$. Comparison with the third term gives $`2(z_s+\max_i p_i(s))\le1`$. Hence no socket owner has color $`s`$, proving the first conclusion. When the opposite-color vertex is an endpoint, write $`P_u,P_v`$ for its two pairs. The comparison now gives
```math
       p_u(s)+p_v(s)\ge1+z_s+\max_i p_i(s).
```
This forces each of $`p_u(s),p_v(s)`$ to be at least $`1+z_s`$. When the opposite-color vertex is the middle with remaining pair $`P_j`$, the comparison instead gives $`p_j(s)\ge\max_i p_i(s)`$, proving the third conclusion.

Thus a violation in an optimal coloring excludes a pentagon on this exterior. The same-order comparison can leave all 15 Petersen reconnections tied. For instance when all eleven exterior owners have one color, every reconnection has local minimum cost two, obtained by coloring its three path vertices oppositely to the owners. This comparison leaves the original flow unresolved in that configuration.

## Switching two vertices in a tied maximum cut

There is a further restriction even when the original path is monochromatic and all eleven sockets have the opposite color. Call a vertex saturated if two of its incident edges are monochromatic. Three monochromatic incidences are impossible in a maximum cut at a quintic vertex, because flipping that vertex strictly reduces the monochromatic count.

All five prescribed failed paths have the same optimum $`\tau`$ in this situation. Indeed the same exterior coloring, extended monochromatically across each path, has the original cost two on its thirteen incident edges. Every socket edge crosses the cut, so the monochromatic degrees of its exterior owners are independent of this choice of failed path. Every new middle vertex $`b`$ is saturated. Two saturated owners $`q,r`$ in its middle triple must be adjacent in the ordinary exterior whenever they are distinct.

To prove this, suppose $`q,r`$ are nonadjacent. Flipping either $`b`$ or $`q`$ alone increases the monochromatic count by one. Simultaneously flipping them changes the count by $`2-2j`$, where $`j\ge1`$ is the number of crossing edges between $`b`$ and $`q`$. Those edges continue to cross. Optimality forces $`j=1`$ and the new coloring is another maximum cut. But $`r`$ now gains a monochromatic edge to $`b`$ without losing any to $`q`$, giving at least three, a contradiction.

Thus when all eleven owners are distinct and pairwise nonadjacent, every triple $`\{z\}\cup P_i`$ has at most one saturated owner. A saturated distinguished owner leaves all other ten owners unsaturated. Otherwise each of the five pairs contains at most one saturated owner. The stated owner separation holds if the original graph is simple of girth at least six: two incidences on the same owner would make a cycle of length at most four through the deleted path, and an edge between two owners would give one of length at most five.
