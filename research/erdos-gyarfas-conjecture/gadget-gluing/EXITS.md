# Paths with third contacts on a tree level

**Research draft, 12 December 2026.** This gives consecutive lengths from a long path with third contacts, and a necessary separation for short returns when contacts are missing. No general resolution of [Erdős #64](https://www.erdosproblems.com/64), no independent review and no formal verification. See [the source screen](SOURCES.md) and [checks](exits.py).

## Different labels at a prescribed distance

Consider a simple bipartite graph with parts $`X,Y`$ and a simple path

```math
x_0,y_1,x_1,\ldots,y_s,x_s
```

in the indicated parts. Suppose $`s\ge1`$ and each displayed $`y_i`$ has at least three neighbors in $`X`$. Let $`U`$ be the union of all their neighborhoods. Give the vertices in $`U`$ labels, using at least two distinct labels.

**Path lemma.** For every integer $`1\le k\le 1+\lfloor s/5\rfloor`$, there is a simple path of length $`2k`$ whose endpoints in $`U`$ have different labels. Only the displayed $`y_i`$ and their neighbors are needed.

Equivalently, a Berge path of length $`s`$ in hyperedges of size at least three gives Berge paths with differently labelled endpoints of all these lengths $`k`$, for every nonconstant labeling of the union of the hyperedges. Hyperedges may intersect arbitrarily. This does not require an incidence cycle, a chord or an average-degree bound.

**Proof.** Suppose every such path of length $`2k`$ has equally labelled ends. Write $`c_i`$ for the label of $`x_i`$. Then $`c_{j+k}=c_j`$ whenever both indices are in the path. For $`k=1`$, all neighbors of each $`y_i`$ have the same label and consecutive neighborhoods intersect, a contradiction. So take $`k\ge2`$, $`s\ge5k-5`$.

Fix $`2k-1\le i\le s-2k+2`$. We show $`c_{i-1}=c_i`$. Choose a third neighbor $`w`$ of $`y_i`$.

- If $`w`$ lies off the path, start at $`w`$, pass through $`y_i`$ to $`x_i`$ and go right for $`k-1`$ more pairs of edges. This gives the label $`c_{i+k-1}=c_{i-1}`$ at $`w`$. Going the other way gives $`c_{i-k}=c_i`$.
- If $`w=x_j`$ lies on the path, it is in one of the two segments on $`x_0,\dots,x_{i-2}`$ or $`x_{i+1},\dots,x_s`$. Each spans at least $`2k-3`$ pairs of edges. In the segment containing $`w`$ one direction from it therefore has at least $`k-1`$ pairs. Start at either $`x_{i-1}`$ or $`x_i`$, go through $`y_i`$ to $`w`$, then take those $`k-1`$ pairs. Both simple paths end at the same vertex and have length $`2k`$.

There are at least $`k-1`$ consecutive such indices $`i`$. Thus $`k`$ consecutive labels agree, and periodicity makes the entire sequence constant. Any neighbor of a displayed $`y_i`$ outside the path also gets that label, by starting there and taking the longer available direction through $`y_i`$. This contradicts the labeling of $`U`$.

## Tree gluing and last layers

Suppose all of $`X`$ is at one depth of a rooted tree, and the $`y_i`$ are outside its vertex set. Write $`h`$ for the height above $`U`$ of its lowest common ancestor. Label $`U`$ by the first branches below this ancestor. Closing the paths from the lemma by tree paths of length $`2h`$ gives **every** cycle length

```math
2(h+k),\qquad 1\le k\le 1+\lfloor s/5\rfloor .
```

The closures are simple because the tree paths have all internal vertices strictly above the terminal level. In a dyadic-free graph, for $`P`$ the least power of two strictly greater than $`h`$,

```math
s\lt 5(P-h-1)\le5(h-1).
```

For a connected bipartite graph of minimum degree at least three, choose a vertex of eccentricity $`R`$ and consider the graph between the last two breadth-first levels. Every last-level vertex has at least three neighbors on the preceding level. Use the breadth-first tree truncated there. Any simple path in these two levels, after removing at most one endpoint from each end, has the required form with $`h\le R-1`$ if a pair of edges remains. Even a single last-level vertex with its neighbors gives such a pair. Consequently a counterexample requires $`R\ge3`$ by the case $`h=1`$. Every simple path in these two levels has length at most $`10(R-2)`$ by the displayed strict inequality, the integrality of $`s`$ and the two possible extra edges.

## Short returns instead of third contacts

Keep the alternating path, now without assuming the third neighbors. Let $`X`$ be any set of terminals at the same depth containing all $`x_i`$, with labels given by a common ancestor at height $`h`$. Let $`k\ge2`$ satisfy $`h+k=2^a`$ for some integer $`a`$. In a dyadic-free host the label sequence has period $`k`$ on its domain.

Suppose $`c_{i-1}\ne c_i`$. There cannot be a simple path from $`y_i`$ to $`X`$ of length $`2k-1`$ avoiding $`x_{i-1},x_i`$ and the tree above the terminal level. Prepending either of the two edges out of the avoided neighbors gives two paths of length $`2k`$. At least one closes through the ancestor to a dyadic.

For $`2k-1\le i\le s-2k+2`$ this excludes all of the following shorter returns. Start at $`y_i`$ and take an internally off-path route of length $`b`$ to a different path vertex other than $`x_{i-1},x_i`$. Avoid the tree above the terminal level. The route must have the parity of the path distance between its ends, as is automatic in a bipartite host. Then $`b\ge2k`$. Otherwise the endpoint lies in one of the two remaining path segments after deleting $`x_{i-1},y_i,x_i`$. Each segment has at least $`4k-5`$ edges. One direction along that segment extends the route by $`2k-1-b`$ steps to a vertex of $`X`$, a contradiction.

In a bipartite host the sets of off-path vertices within distance $`k-1`$ of two distinct such $`y_i`$, using only routes avoiding other path vertices and the tree above the terminal level, must be disjoint. An intersection would give a return of length at most $`2k-2`$.

## Varying depths along a cycle

There is also a direct interval argument for a cycle $`v_0,\ldots,v_{L-1},v_0`$ of tree leaves whose depths $`a_i`$ measured from their lowest common ancestor change by exactly one at every step. Choose a consecutive pair in different first branches and orient the cycle so $`a_0=t`$, $`a_1=t+1`$. Every even length from $`2t+2`$ through $`2t+L`$ occurs.

Indeed, $`j+t+a_j`$ runs from the lower to the upper endpoint as $`j`$ goes from one to $`L`$ with $`v_L=v_0`$. Its increments are zero or two. For each $`j`$ start at $`v_0`$ or $`v_1`$ in a different branch from $`v_j`$, follow the cycle forward to $`v_j`$, and close through the ancestor. Either permitted start gives exactly $`j+t+a_j`$. For $`j=1,L`$ the other start is forced, keeping the paths simple.

None of these arguments supplies a long enough path or cycle in general. In particular many separated last-level stars meet the local restrictions, and earlier levels can have vertices with only two neighbors on the preceding level.

## Example checks

Run `python3 exits.py` here. For $`s=5k-5`$ it adds each possible individual third contact or short return in turn at each tested central index. It enumerates actual simple paths of length $`2k`$ between terminals and joins their endpoints in an equivalence relation. It checks that the two neighbors of the selected center become equivalent. For the varying-depth argument the script separately checks the available lengths for all 8,787 cyclic sequences of increments through length sixteen with a marked upward step. These arithmetic and finite graph checks are supplementary.

| Target half-length | Single contacts | Returns of length at least two |
| --- | --- | --- |
| 2 | 5 | 8 |
| 3 | 20 | 72 |
| 4 | 45 | 252 |
| 5 | 80 | 608 |
| 6 | 125 | 1200 |
