# The two cuts that can defeat a punctured three-flow

In a quintic graph a bisection assigns signs $`\sigma(v)\in\{-1,1\}`$ with total zero. It passes a cut if $`3|\sigma(S)|\le|\delta S|`$, where $`\sigma(S)=\sum_{v\in S}\sigma(v)`$. A bisection passing all bonds gives an orientation with integer divergence $`3\sigma`$, hence a nowhere-zero three-flow. The orientation criterion also works on graphs of degrees three and five. Call a family of physical cuts **refuting** if every bisection fails at least one member. Failure of the common circular order in the [odd-cut pairing theorem](PAIRING-THE-ODD-VERTICES-ACROSS-MINIMUM-ODD-CUTS.md) alone does not establish this hypothesis.

## Two opposite signs at a missing edge

Let $`G`$ be a loopless multigraph of minimum cut at least three, all of whose degrees are three or five. Let $`e=uv`$ be a physical edge for which $`G-e`$ has a nowhere-zero ternary flow. Write this flow as a unit orientation $`D`$. Each endpoint has divergence zero because its remaining degree is two or four. All other divergences are $`+3`$ or $`-3`$ and sum to zero. Keep their signs and assign opposite signs at $`u,v`$ in the two possible ways to obtain bisections $`\sigma^+,\sigma^-`$, with the superscript giving the sign at $`u`$.

**If both bisections fail on a family of cuts, two distinct members of widths congruent to one modulo three single out the original edge.** More precisely, orient their shores $`S,R`$ toward $`u`$, away from $`v`$. All punctured boundary edges point out of $`S`$ or into $`R`$, respectively, and

```math
 E_G\bigl(S\cap R,\ V(G)\setminus(S\cup R)\bigr)=\{e\}. \tag{PD1}
```

Indeed, a cut on which the endpoints have the same membership retains its divergence from $`D`$ and passes both bisections. For a separating cut of width $`c`$ orient its shore toward $`u`$. Its divergence $`d`$ in $`D`$ is a multiple of three in the integer sequence $`-(c-1),-(c-3),\ldots,c-1`$. On adding three, failure is possible exactly at $`d=c-1`$, when the new divergence is $`c+2`$. On subtracting three, failure is possible exactly at $`d=1-c`$. In particular $`c\equiv1\pmod3`$. A single cut cannot fail in both ways. An edge of $`G-e`$ joining the two cells in (PD1) would have to point in opposite directions on the two cuts. No restriction on edges between the other two opposite cells is needed.

Count each cut only once up to complement. Given the family, retain its $`k`$ cuts of width congruent to one modulo three. For each pair, inspect both pairs of opposite cells and record the physical edge whenever a pair has exactly one edge between its cells. This records at most $`2\binom{k}{2}`$ edges. **At every unrecorded edge admitting a punctured flow, every punctured flow supplies at least one bisection passing the whole family.** Evaluate the two bisections directly to find one. If $`P`$ is the set of all edges admitting such a puncture, a refuting family must therefore satisfy

```math
 |P|\le k(k-1),\qquad
 2|P|\le \sum_{\substack{S\text{ retained}}}|\delta S| . \tag{PD2}
```

The second inequality counts two distinct cut incidences at each edge of $`P`$. The local constant in the first inequality is attained. In $`K_4`$ the three two-against-two cuts refute all bisections. Every edge is private since suppressing both degree-two vertices after deletion leaves three parallel edges. Each pair of cuts singles out two opposite edges.

In a quintic graph of globally minimum order among all four-edge-connected graphs without a three-flow, every edge admits a puncture. Contract it, use a three-flow of the smaller four-edge-connected graph and unfold. A nonzero discrepancy would restore the edge, so the other edges already give a flow on its deletion. Parallel edges becoming loops under contraction can be retained with arbitrary nonzero currents. Thus (PD2) gives $`k(k-1)\ge5n/2`$ and total retained width at least $`5n`$ for $`n=|V(G)|`$. In particular every list with $`k(k-1)<5n/2`$ is jointly satisfiable, regardless of the other widths or the cyclic orders of the cuts. Applying this to all physical bonds would prove a three-flow if an edge escaped (PD1). The argument allows the whole bond family to record every edge.

## Two bounded physical shores at the same edge

Assume now that the globally vertex-minimum graph is simple and quintic. Fix a width $`w`$ and suppose its bonds of width at most $`w`$ refute every bisection. Each of the two witnesses from (PD1) has a connected induced subgraph with at least two independent cycles on **each** shore. In fact, on either shore $`A`$ of a failed cut of width $`c`$ we have $`c+2\le3|A|`$, by total balance. Consequently $`2|E(G[A])|=5|A|-c\ge2|A|+2`$.

Use the uniform bound $`B_w`$ for the number of bonds of width at most $`w`$ separating a fixed pair in a minimum graph. A bond with both shores of order at least $`M`$ separates at least $`Mn/2`$ unordered pairs, so there are at most $`B_w(n-1)/M`$ such bonds. If $`M>n/2`$ there are none. [Rooted bound (TB1) and pair count (TB2)](BOUNDED-CONTRACTION-MINORS-FOR-TERMINAL-BONDS.md).

For any $`\varepsilon>0`$ take $`M=\lfloor wB_w/\varepsilon\rfloor+1`$. Outside fewer than $`\varepsilon n`$ physical edges, **both witnesses at the same edge have a smaller shore of order less than $`M`$**, for every starting puncture orientation and every choice of its failed width-bounded bonds. Indeed, all bonds with both shores large together contain at most $`wB_w(n-1)/M`$ edges. The union of the two small shores and the rooted edge is connected and has at most $`2M`$ vertices. Marking the two shores and retaining their incident edges as ports records both cut boundaries. The two small shores may overlap or coincide in part.

Taking $`\varepsilon=1`$ gives a positive linear number of such rooted fragments. Greedily keep fragments with mutually disjoint and nonadjacent vertex sets. For any retained fragment, the root of every discarded fragment lies within distance $`4M+1`$ of its root. Maximum degree five bounds the number of discarded rooted edges by a constant depending only on $`w`$. Only finitely many rooted types of this bounded size occur, including the marked shores and ports. Thus one type occurs on a positive linear number of pairwise nonadjacent disjoint vertex sets. Identical copies have identical boundary supports. Rewiring two holes by matching corresponding ports would require every resulting pair of traces to lie in that support. The cut witnesses do not establish this extension property.

There is also a positive high-girth consequence. If the girth is $`g`$, both shores of every failed bond contain at least $`g`$ vertices. Counting just the retained bonds failed by some edge puncture, their total width is at most $`wB_w(n-1)/g`$ and at least $`5n`$ by the two incidences at each edge. Therefore **at girth $`g\ge wB_w/5`$ there is a single bisection passing every bond of width at most $`w`$**. The wider bonds remain to be tested.

The [finite verifier](verify_private_cut_diagonals.py) enumerates unit orientations of punctures, checks every rejected cut and each pair of opposite failures, and checks every subfamily of cuts in the sharp tetrahedral example.
