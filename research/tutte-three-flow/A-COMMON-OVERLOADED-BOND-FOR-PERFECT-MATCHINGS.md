# A common overloaded bond for perfect matchings

Let $`G`$ be a connected loopless quintic multigraph. If $`G`$ has no nowhere-zero three-flow, then for **every family of perfect matchings with bipartite union** there is a single bond $`K`$ such that
```math
        3|K\cap M|\ \ge\ |K|+2
        \qquad\text{for every perfect matching }M
        \text{ of the union}.
```
Every pair of perfect matchings has bipartite union, including pairs with common edges. Both shores of the bond have at least two independent cycles. In a four-edge-connected quintic counterexample, at least five distinct bonds are required to witness all pairs. In a five-edge-coloring the ten unordered pairs of colors require ten distinct bonds. These conclusions concern unbounded graphs directly. They impose no upper bound on the widths of the witnessing bonds.

## A common cut for a bipartite union

Fix a nonempty family and let $`F`$ be its union. Choose a proper sign assignment $`s_v\in\{1,-1\}`$ on its vertices. A perfect matching of $`F`$ pairs opposite signs, so $`\sum_v s_v=0`$. For every vertex set $`X`$ we have
```math
   \left|\sum_{v\in X}s_v\right|
       \le |\delta_G(X)\cap M|
       \qquad (M\text{ any perfect matching of }F).
```
An orientation of $`G`$ with divergence $`3s_v`$ exists if and only if $`3|\sum_{v\in X}s_v|\le |\delta_G(X)|`$ on every cut. Indeed the target outdegrees $`(5+3s_v)/2`$ are integral and sum to the number of edges. Assigning each edge to its tail with these vertex quotas is a bipartite matching problem. The lower Hall inequalities on a shore require its quota sum to be at least its number of internal edges, which becomes the stated cut inequality on taking both shores. Such an orientation gives an actual ternary flow with all oriented currents one.

If a sign assignment fails, there is a violating bond. Take a violating shore with positive sign sum. A component of that shore also violates with positive sum by additivity of the sum and cut size. If its complement is disconnected, take a complementary component that violates with negative sum. The other complementary components all attach to the original connected shore, so the resulting cut is a bond. Both quantities in the strict cut violation have the parity of the shore order, giving the gap of two.

For either connected shore of order $`v`$, let $`h`$ denote the number of vertices of its less frequent sign and let $`\beta`$ be its cycle rank. Its cut width $`d`$ satisfies $`d=3v+2-2\beta`$. The violation gives $`d+2\le3(v-2h)`$, hence $`\beta\ge3h+2`$. In particular both shores are bicyclic or have higher cycle rank. Every pair of perfect matchings can be used because a common edge is an isolated component of their union and the remaining components are even alternating cycles. One also gets the cut inequality for every matching obtained by switching independently on any collection of these cycles. The one-matching case is the [earlier matching contraction bound](SIMULTANEOUS-MATCHING-CONTRACTIONS-AND-SMALL-BONDS.md#the-perfect-matching-specialization-and-its-limitation).

This also gives a sufficient condition that permits the witnessing matching to vary with the cut. If some spanning bipartite union $`F`$ has, on every bond with both shores of cycle rank at least two, at least one perfect matching using at most one third of its edges, then $`G`$ has a three-flow.

## The nonzero permanent for a disjoint pair

Suppose $`M,N`$ are disjoint. Remove $`M`$ to get a quartic exterior $`H`$ with a socket for every endpoint, and pair its sockets according to $`M`$. Every component of $`H`$ has even order because $`N`$ is a perfect matching. Orient $`H`$ with odd outdegree and write its integer divergence as $`2s_v`$, where $`s_v\in\{1,-1\}`$. The matching can be restored exactly when $`s_u-s_v`$ is nonzero modulo three for every $`uv\in M`$. Each of these row forms, up to the factor two, is a signed sum of exterior edge currents. Give the two endpoints of each matching row opposite coefficients. For any oriented edge in $`N`$ its two endpoint incidence coefficients are also opposite. Restrict this row-by-edge matrix $`B`$ to the $`N`$ columns. If $`c`$ is the number of alternating cycles of $`M\cup N`$, counting parallel-edge digons, then
```math
                      |\mathrm{per}(B)|=2^c .
```
Here $`B`$ uses the integer coefficients of the difference of divergences. On an alternating cycle with $`\ell\ge2`$ rows there are two choices of matching term. Their signs agree because the product of all incidence entries is $`(-1)^\ell(-1)^\ell=1`$, once from the row endpoint signs and once from the column incidence signs. A digon gives a single entry of magnitude two. Multiplying across components gives the formula. Thus sign cancellation modulo three is impossible in this square permanent at any girth. Other sets of columns can still yield the same character on physical orientations of $`H`$. [Character expansion and the physical cut test](PARITY-ORIENTATIONS-AND-A-NONZERO-TREE-CONTRACTION-ON-A-QUARTIC-EXTERIOR.md#distinguishing-the-characters-on-edges).

## How many distinct bonds are needed

In a four-edge-connected quintic graph, every odd shore has an odd cut of width at least five. The constant edge vector $`1/5`$ is therefore a convex combination of perfect matchings by Edmonds' perfect matching polytope theorem. Use this combination as a probability distribution. For a fixed bond of width $`d`$, the expected matching count is $`d/5`$. The probability $`p`$ that the matching is overloaded on this bond, meaning that it uses more than $`d/3`$ edges, satisfies
```math
                  p\le\frac{3d}{5(d+2)}\lt\frac35 .
```
Here the two-unit parity gap holds for the matching count as well. On an odd cut of width five every matching in the support uses exactly one edge. [Edmonds' perfect matching polytope theorem](https://theory.stanford.edu/~jvondrak/MATH233B-2017/lec5.pdf).

Suppose four bonds witness every matching pair in the support, allowing repetitions of a bond if fewer than four suffice. Record for each matching the set of indices on which it is overloaded. These subsets of four indices are pairwise intersecting; each individual index has probability strictly below $`3/5`$. No singleton can occur, since its index would be present everywhere. Some two-element set occurs, since the expected size is below $`12/5`$. If there were only one such set, its probability would exceed $`3/5`$ by the same expected-size bound. There are therefore at least two distinct pairs.

An intersecting family of distinct pairs on four indices forms a star or a triangle. In the triangle every recorded set contains at least two of its three indices, giving one index probability at least $`2/3`$. In a star of two pairs every recorded set contains a leaf: the only set of size at least two avoiding both leaves is the pair of the center and the unused index, which would add a third pair. Sets omitting the center contain both leaves. Thus the sum of the two leaf probabilities is at least two minus the center probability, impossible when all three are below $`3/5`$. For a star of three pairs, a set omitting the center contains all three leaves, and a set containing the center contains at least one leaf. The leaf probabilities then sum to at least three minus twice the center probability, which exceeds $`9/5`$. This also contradicts their bounds. Thus at least five distinct bonds witness all matching pairs.

For a proper five-edge-coloring the colors are disjoint perfect matchings. A bond can overload at most two colors, since three counts exceeding a third of its width would exceed its total width. Each of the ten pairs requires a separate doubly overloaded bond. The issue left by these bounds is whether a bipartite union of matchings can always avoid a common overloaded bond, or otherwise realize a sign assignment satisfying every cut.
