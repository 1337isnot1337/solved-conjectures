# Circular flows on the original three-flow obstruction

Every globally vertex-minimum four-edge-connected multigraph without a nowhere-zero three-flow has a **circular $`7/2`$-flow on the original graph**. The result allows arbitrary vertex degrees. In a simple quintic minimum the same construction gives a circular flow of index at most $`3+(3+o(1))/\log_2 g`$ at large girth $`g`$, with independent choices of linearly many vertex divergences. The bounds concern the graph before any contraction. The earlier [single-edge contraction theorem](CYCLE-REVERSALS-AND-FOUR-EDGE-CONNECTED-REWIRINGS.md) gives index exactly three after contraction.

## The exact parameter of a puncture orientation

In a connected loopless multigraph let $`c(S)=|\delta S|`$, and write $`\partial`$ for outgoing minus incoming. A circular $`r`$-flow is an orientation with a conserved real current in $`[1,r-1]`$ on every edge. For a candidate unit-orientation divergence $`b\in\mathbb Z^{V(G)}`$ with sum zero and $`b(v)\equiv d_G(v)\pmod2`$, a compatible circular $`r`$-flow, $`r>2`$, exists precisely when

```math
                    r|b(S)|\le (r-2)c(S)\quad\text{for every bond}.       \tag{PC1}
```

Here a bond has both shores connected. To pass from bonds to all cuts, start from a violating shore oriented to have positive signed excess. Component additivity gives a connected violating shore. Each complementary component has connected complement, and the excess on the connected shore is the sum of the opposite-signed excesses of those complementary components. One supplies a violating bond. The weaker inequalities $`|b(S)|\le c(S)`$ give an orientation with outdegrees $`(d_G+b)/2`$ by integral assignment of a tail to each edge. In that orientation (PC1) says the number of arcs leaving each shore is at most $`r-1`$ times the number entering, and conversely. These are precisely the interval-circulation inequalities. At $`r=p/q`$ integer capacities give a circulation with values in $`[q,p-q]`$ before division by $`q`$. [Jaeger, *Balanced valuations and flows in multigraphs*](https://doi.org/10.1090/S0002-9939-1976-0427156-5).

Suppose the minimum cut is at least three and $`H=G-e`$, $`e=uv`$, has a nowhere-zero ternary flow. Orient $`H`$ along that flow, representing its currents by $`+1`$. Let $`a=\partial D/3`$. Form the two candidate vectors

```math
                         b_\pm=a\pm(\mathbf1_u-\mathbf1_v).             \tag{PC2}
```

Both satisfy the required sum and parity, including at vertices of degree exceeding five. All shores with both endpoints on the same side pass (PC1) at $`r=3`$. For a separating shore oriented toward $`u`$, the puncture divergence is a multiple of three lying between $`-(c-1)`$ and $`c-1`$ in steps of two. After adding three, failure occurs exactly at $`c-1`$, with new divergence $`c+2`$. After subtracting three, failure occurs exactly at $`1-c`$, with the same absolute new divergence. In particular, every failed bond has width $`1\bmod3`$. The two choices require opposite saturations, so no bond fails both. [The physical cut pair in degrees three and five](PRIVATE-DIAGONALS-IN-A-REFUTING-FAMILY-OF-THREE-FLOW-CUTS.md).

For either $`b`$, if no bond fails, (PC1) gives a three-flow. Otherwise write $`m=3j+1`$ for the minimum width of a failed bond. The largest ratio $`|b(S)|/c(S)`$ on bonds is exactly $`(m+2)/(3m)`$, since on failed bonds this ratio decreases with width and all other ratios are at most $`1/3`$. Hence the smallest circular parameter compatible with this particular $`b`$ is

```math
                       r(b)=\frac{3m}{m-1}=3+\frac1j.                   \tag{PC3}
```

It is computable from a single directed $`u`$–$`v`$ minimum cut for each completion. On $`H=G-e`$, put capacity one on each arc of $`D`$ and capacity $`|E(G)|+1`$ on its reverse. A cut below that prohibitive capacity has all its puncture arcs leaving. A smallest such cut has both shores connected: deleting a component away from $`u`$ or adding one away from $`v`$ preserves the saturation and strictly reduces the cut. Its capacity is $`m-1`$ for $`b_+`$. Reverse $`D`$ for the other test. The conditional optimum is sharp even on dipoles. On $`3j+1`$ parallel edges point all $`3j`$ edges of a puncture in the same direction and take the completion that increases its divergence.

## A seven-halves flow and its signs

For a four-edge-connected graph and a fixed private edge $`e`$ as above, suppose at most one four-bond contains $`e`$. At least one completion passes that bond, and all other possible failures have width at least seven. Equation (PC3) gives a $`7/2`$-flow. If $`e`$ is on no four-bond, both completions work for every private orientation there.

This applies at every edge of a globally vertex-minimum four-edge-connected graph without a three-flow. Contract the edge and unfold a three-flow of the smaller graph: a nonzero discrepancy would restore the original edge, so a puncture flow exists. Any parallel edges turned into loops can retain nonzero currents. The minimum has minimum degree at least five and its at most two four-bonds have disjoint boundaries. Thus the construction applies at every edge, with both signs available outside at most eight edges. [Structure of all four-bonds in the minimum](TWO-COPIES-OF-A-MISSING-FOUR-PORT-TYPE.md#every-original-four-cut-is-within-one-vertex-of-a-bisection).

There is a version without minimum-order hypotheses. Suppose the graph is four-edge-connected, has minimum degree at least five, and every edge admits a ternary puncture. If there is a four-cut, take an inclusion-minimal shore among the nonempty shores of all four-cuts. No four-cut splits it: nested cuts would give a smaller shore, and crossing cuts give a smaller four-cut corner by submodularity and minimum width four. This shore is connected and contains at least two vertices. An internal edge therefore avoids every four-cut. If there are no four-cuts take any edge. In either case both completions at the chosen edge give $`7/2`$-flows.

In a simple quintic minimum put $`s=\max(0,\lceil(n-6)/33\rceil)`$. At each edge some fixed $`s`$ ordinary vertices allow every joint choice of signs in $`a`$ across the puncture orientations. Completion preserves their entries in $`b`$, so at least $`2^s`$ distinct physical modulo-seven flows use only the residues $`\{\pm2,\pm3\}`$. Indeed two signed integer $`(7,2)`$-flows $`f,f'`$ reducing to the same residue flow satisfy $`\mathrm{sgn}(f)-\mathrm{sgn}(f')=2(f-f')/7`$ edge by edge. Their unit divergences therefore agree. The same identity holds with $`p`$ in place of seven for signed integer $`(p,q)`$-flows. [Independent puncture signs (VS1)](INDEPENDENT-VERTEX-SIGNS-IN-EVERY-REALIZED-QUINTIC-TRACE.md#every-edge-of-a-critical-quintic-graph). A hypothetical counterexample may be chosen simple and quintic by minimizing first vertices and then edges. [Splitting reduction](REMOTE-WALLS-IN-A-MINIMUM-OBSTRUCTION.md#choosing-the-minimum-graph).

## Improving the physical parameter with the girth

In the simple quintic minimum let the girth be $`g`$ and fix $`4\le w\le g`$. Each shore $`A`$ of a failed bond is connected and contains a cycle: on it $`c+2\le3|b(A)|\le3|A|`$, whence $`2|E(G[A])|=5|A|-c\ge2|A|+2`$. If the width is at most $`w`$, then $`|A|\ge g\ge w`$ and the same identity gives $`|E(G[A])|\ge2|A|`$. Removing vertices of current degree at most two leaves a nonempty subgraph of minimum degree at least three. Otherwise the removal would discard fewer than $`2|A|`$ edges, since the last vertex discards none. A breadth-first tree to depth $`\lfloor(g-1)/2\rfloor`$ has no repeated vertices in that subgraph. In particular each shore has at least $`M=2^{\lfloor(g-1)/2\rfloor}`$ vertices.

Write $`B_w`$ for the uniform maximum number of physical bonds through width $`w`$ separating a given pair of vertices, using the bound $`\log B_w=O(w2^w)`$ in (TB1). A bond with at least $`M`$ vertices on both sides separates at least $`Mn/2`$ pairs. Summing over pairs and then over its at most $`w`$ edges shows that at most

```math
                         w B_w(n-1)2^{-\lfloor(g-1)/2\rfloor}          \tag{PC4}
```

physical edges can belong to any bond that fails through width $`w`$ for **any** puncture completion. If $`M>n/2`$ there is no such bond. At every edge outside this set, every puncture orientation gives both completions with circular parameter at most $`3+1/\lceil w/3\rceil`$, by (PC3) and $`3j+1>w`$. Each completion retains the independent sign choices. [Bounded rooted-bond count (TB1–TB2)](BOUNDED-CONTRACTION-MINORS-FOR-TERMINAL-BONDS.md).

For large $`g`$ take $`w=\lfloor\log_2 g-2\log_2\log_2 g\rfloor`$. Then $`w2^w=o(g)`$ and (PC4) is at most $`n2^{-(1/2-o(1))g}`$. This proves the stated original-graph index bound uniformly in the order. It gives a circular flow at an explicit rational parameter above three. An exact ternary repair still requires controlling larger saturated cuts.

## Two directed tests on the physical seven-flow

One may test a particular $`(7,2)`$-flow for an ordinary ternary lift without keeping its original integer orientation. Orient its residues to be $`+2`$ on a set $`P`$ and $`+3`$ on the complement $`Q`$. Put $`a=\partial P`$, $`b=\partial Q`$ and $`\gamma=(a-2b)/7`$, integral by conservation modulo seven. Either of two elementary integral transshipments is sufficient for an actual three-flow:

* On $`P`$, find a unit-capacity subflow of divergence $`2\gamma`$. With its indicators $`x`$, the integer currents $`2-7x`$ on $`P`$ and $`-4`$ on $`Q`$ conserve and all survive reduction modulo three.
* On $`Q`$, find a unit-capacity subflow of divergence $`-\gamma`$. With its indicators $`y`$, use $`-1`$ on $`P`$ and $`2-7y`$ on $`Q`$. These currents conserve and survive reduction modulo three.

In a graph without a three-flow both tests must fail for **every** such seven-flow. Each failure has a physical bond witness by component additivity of the transshipment slack, even though one color has zero capacity. Let $`p^+,p^-,q^+,q^-`$ be the numbers of the indicated arcs leaving and entering its shore. With a suitable choice of shore in each case, the two bounds are

```math
 \begin{aligned}
  4(q^--q^+)&\ge5p^++2p^-+7 &&\text{for a failure on }P,
      \\ p^--p^+&\ge5q^++2q^-+7 &&\text{for a failure on }Q .
 \end{aligned}                                                        \tag{PC5}
```

They are necessarily different bonds. The former requires $`p^++p^-<2(q^++q^-)`$, the latter $`p^++p^->2(q^++q^-)`$. In a quintic graph $`|\gamma(v)|\le1`$ and its support consists exactly of the odd-degree vertices of $`P`$, by reduction modulo two. Both transshipments can fail on a particular seven-flow of a four-edge-connected graph that admits a three-flow. Join a four-edge dipole and a seven-edge dipole at one vertex. In reference directions along this two-link path use the signed residues $`(2,-3,-3,-3)`$ on the first link and seven copies of $`-2`$ on the second. The two end cuts separately violate (PC5)'s underlying capacity tests. Each dipole admits a ternary flow independently. Whether some seven-flow on every hypothetical minimum avoids at least one obstruction remains open. The [standalone verifier](verify_original_circular_puncture.py) compares (PC3) with cut ratios for 6,000 completions, constructs integral circulations, and checks both tests on 2,463 physical seven-flows.
