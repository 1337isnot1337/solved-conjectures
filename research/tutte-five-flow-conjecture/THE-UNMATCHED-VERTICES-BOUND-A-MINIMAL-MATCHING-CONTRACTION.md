# The unmatched vertices bound a minimal matching contraction

Let $`G`$ be a smallest bridgeless cubic graph without a five-flow. Let $`M`$ be a nonempty matching such that $`Q=G/M`$ admits a circular flow of value strictly below five, and restoring any one edge of $`M`$ raises the circular flow number to at least five. Write $`k=|V(G)|-2|M|`$ for the number of unmatched vertices. Let $`B_w`$ be the explicit order-independent bound for the number of bonds of width at most $`w`$ separating a given pair of physical vertices in $`G`$. Then

```math
 w=1+\left\lfloor\frac{5k+4}{6}\right\rfloor,\qquad
 8|M|\le k B_w,\qquad |V(G)|\le k(1+B_w/4).                         \tag{UM1}
```

The bound holds even when the circular flow number of $`Q`$ approaches five. Each marked edge has two distinct bounded bonds for the count, both containing that edge alone from $`M`$. The terminal pairs used to count them depend only on the signs of the unmatched vertices in a single strict orientation. [Explicit terminal-bond bound](CONTRACTION-MINORS-FOR-ALL-SMALL-TERMINAL-BONDS.md). [Strict contractions and individual split values](BOUNDED-TREE-COMPONENTS-IN-A-MINIMAL-CIRCULAR-CONTRACTION.md).

## Two physical cut bounds for each marked edge

This step applies to any simple three-edge-connected cubic graph with the same matching and restoration hypotheses. Give the edges of $`Q`$ an orientation supporting a real circulation strictly between one and four. Allow its ordinary currents to vary in the closed box $`[1,4]`$. Every circulation lifts uniquely to an ordinary real circulation on $`G`$ by assigning the missing currents on $`M`$ in fixed directions. At each four-valent contracted vertex the orientation has two edges in each direction. Indeed, with a one-against-three split, one of the two original endpoints owns two majority arcs. Their two strict currents sum to a number strictly between two and three, since the third majority current exceeds one and the single minority current is below four. Its signed value restores the edge strictly modulo five, contradicting the hypothesis. Here and below a strict modular flow on a restored graph gives a circular flow below five by the integral rounding in (FC1).

Temporarily assign $`5/2`$ to every ordinary arc. At the two endpoints of each $`e\in M`$ one common current $`c_e\in\{-5,0,5\}`$ balances both vertices, by the two-in two-out property. At each unmatched vertex $`v`$ the divergence of this assignment is $`(5/2)\sigma_v`$, where $`\sigma_v=1`$ for two arcs out and $`-1`$ for one arc out. There are $`k/2`$ of each sign since divergences sum to zero. For a shore $`S`$ write $`\sigma(S)`$ for its sum of unmatched signs.

Write $`z_e=x_e-c_e`$ for the deviation of a lifted current from this central assignment. The projection of the closed circulation box onto $`z_e`$ is a nondegenerate integral-endpoint interval inside $`[-1,1]`$. Indeed the local interval from either endpoint alone is $`[-3,3]`$, since its two ordinary currents deviate from $`5/2`$ by at most $`3/2`$. The strict-restoration argument of (FC1) confines the entire projection to a translate of $`[-1,1]`$ by a multiple of five. Only the central translate can meet the local interval. An ordinary cycle through $`e`$ gives a nonconstant direction when restricted to the contracted graph, and network integrality gives integer extrema. Write the interval as $`[-j_-,j_+]`$. Each $`j_\pm`$ is zero or one and their sum is one or two.

In $`G/(M-\{e\})`$, delete $`e`$ and use the remaining ordinary network. A shore $`S`$ separating the two ends uses $`m`$ ordinary crossing edges. On lifting $`S`$ back to the physical vertices its only crossing in the matching is $`e`$. Write $`\epsilon=1`$ if $`e`$ points out of $`S`$ and $`-1`$ if it points in. Conservation after subtracting the central assignment gives the upper cut bound

```math
 2\epsilon z_e\le3m-5\sigma(S).
```

The minimum of this upper bound for either direction is attained at a physical bond and equals twice the corresponding $`j`$. To see this, start at a strictly feasible ordinary circulation on $`Q`$ lifted to its current on $`e`$. To increase this current one sends flow back between the split ends using the ordinary residual capacities, and to decrease it one reverses the demand. The cut formula above subtracts the current already used from exactly these capacities. Minimum-cut equality gives the required extremum. Both residual directions of every ordinary edge have positive capacity at this reference, and the ordinary network is connected by bridgelessness. Thus a minimum terminal cut has connected shores. Undoing the other contractions preserves connectedness on both sides. Consequently for each of the two directions there is a bond with

```math
 2j=3m-5\sigma(S),\qquad m\equiv-j\pmod5,\qquad \sigma(S)\ge2.       \tag{UM2}
```

Indeed $`m\ge2`$ by physical three-edge connectivity, and the congruence then gives $`m\ge4`$. A singleton endpoint has $`m=2`$, so neither witness is its star. The two bonds cannot coincide. On complementary sides of the same cut the two upper bounds before doubling sum to $`3m`$, whereas $`j_++j_-\le2`$.

Since $`\sigma(S)\le k/2`$, (UM2) bounds each physical width $`1+m`$ by $`w`$ from (UM1). Pair the positive unmatched vertices bijectively with the negative ones in any fashion. At least $`\sigma(S)\ge2`$ of these pairs are separated by each witness. The $`2|M|`$ witnesses are all distinct since each contains its own matching edge alone. Their incidences with the $`k/2`$ terminal pairs are at least $`4|M|`$ and at most $`(k/2)B_w`$, proving (UM1).

## Stability of the restored currents at a fixed circular value

For any circular $`r`$-flow on $`Q`$ with $`2\le r<5`$, orient positively and scale by $`5/r`$. Every ordinary arc has slack at least $`\eta=5/r-1`$ in both directions. If the two bonds have ordinary widths $`m_+,m_-`$, the residual cuts give

```math
 \eta m_+\le j_+-z_e,\qquad \eta m_-\le j_-+z_e .
```

In particular $`4\eta\le 1-|z_e|`$, so $`r\ge4`$. In the original scale the inverse currents $`y_e`$ of this **same flow** all satisfy

```math
 \mathrm{dist}(y_e,r\mathbb Z)\le r-4.                          \tag{UM3}
```

At $`r=4`$ they vanish modulo four simultaneously. At any fixed $`r<5`$ at least one of the two bonds per edge has $`m\le r/(5-r)`$ by adding the two inequalities. Counting just that witness gives $`4|M|\le k B_{1+\lfloor r/(5-r)\rfloor}`$.

The two extremal cuts also restrict the physical edges across their intersections. Take both shores to contain the tail of $`e`$, complementing the lower witness from (UM2). An ordinary edge from their intersection directly to the outside of their union would contribute opposite directional residual capacities to the two bounds. These sum to three on that edge alone, but the two complete capacities sum to $`j_++j_-\le2`$. Thus $`e`$ is the only edge joining these opposite regions.

If $`r<13/3`$, both bonds have physical width five. In fact an endpoint $`j=0`$ would give one $`m\ge5`$ and the other $`m\ge4`$ with $`9\eta\le1`$, impossible here. Both ordinary widths are then four modulo five. If either were at least nine, $`13\eta\le2`$ would be necessary.

Assume in addition that the cyclic edge connectivity is at least six. Choose a tree shore of each of the two five-bonds. It has three vertices by cubic degree counting. One is an endpoint of $`e`$, and the other two are unmatched sites of the same sign by $`|\sigma(S)|=2`$. Among the unmatched vertices, same-sign adjacency is a matching. Three same-sign sites spanning a two-edge path would have ordinary boundary at most five in $`Q`$. The strict flow on that cut, when measured from the central assignment, requires $`5|\sigma(S)|<3|\delta_Q S|`$, which excludes such a path.

Let $`p`$ count unmatched vertices with a same-sign unmatched neighbor. At most $`4(p/2)`$ candidate three-vertex shores contain an adjacent same-sign pair, since at most four other incidences leave this pair. In every other candidate the marked endpoint is the middle of the path. Its two ordinary edges join the two unmatched sites and determine that candidate uniquely, because its third edge is its matching edge. These middle vertices use two distinct unmatched-to-matched incidences each, of which there are at most $`3k-p`$. Thus

```math
 2|M|\le2p+(3k-p)/2\le3k,\qquad |V(G)|\le4k.                         \tag{UM4}
```

This last bound needs no vertex minimality. The gap-independent bound (UM1) uses vertex minimality through the terminal-bond count. A minimal strict matching contraction always exists in a hypothetical smallest counterexample. Start with a perfect matching, supplied by Petersen’s theorem. Its contraction is Eulerian and thus has a two-flow. Minimize the matching by inclusion while keeping the contracted circular flow number below five. The missing step for an absolute order bound is to find such a minimal matching with uniformly bounded $`k`$.
