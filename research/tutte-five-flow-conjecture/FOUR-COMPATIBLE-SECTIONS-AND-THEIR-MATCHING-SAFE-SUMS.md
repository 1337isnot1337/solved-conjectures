# Four compatible partial five-flows for every factor

Let $`G`$ be a finite simple cyclically four-edge-connected cubic graph, $`F`$ any spanning 2-factor and $`M`$ its complementary matching. There is a subset $`U\subseteq M`$ and there are four integral flows $`f_1,\ldots,f_4`$ with the following properties. All four are nonzero on $`F`$ and have magnitude one on $`M\setminus U`$. Each edge of $`U`$ has magnitude two in exactly one flow and is zero in the other three. On each factor edge the four currents belong to the same two-element set, either $`\{1,3\}`$ or $`\{2,4\}`$, in its cyclic orientation. The construction requires no bound on $`|U|`$. There are four explicit linear combinations that are nonzero on **every** matching edge. Testing each after adding the factor circuits requires only the residues seen on each circuit.

## Choosing the marks and decomposing one circulation

Contract the circuits of $`F`$ to form the multigraph $`Q`$. If it has more than one vertex, every nontrivial cut of $`Q`$ has width at least four, since both original shores contain factor circuits. Summing these widths over a partition into $`t\ge2`$ parts gives at least $`2t`$ crossing edges. Thus $`Q`$ has two edge-disjoint spanning trees. On the first tree choose the unique join of the vertices corresponding to odd factor circuits. Let its edges be $`U`$. The second tree ensures that $`H=G-U`$ stays connected. With only one circuit take $`U`$ empty. The number of odd circuits is even since a cubic graph has even order. [Nash-Williams's tree-packing theorem](https://doi.org/10.1112/jlms/s1-36.1.445).

There is an even subgraph $`Z`$ of $`G`$ containing every edge in $`U`$. Add to $`U`$ the join of its endpoints in a spanning tree of $`H`$. Orient each circuit of $`Z`$ and write $`g_e\in\{0,1,-1\}`$ for this integer circulation. The construction below applies to **any** parity-compatible $`U`$ and even subgraph containing it, without a connectivity assumption on $`H`$. A choice of centers $`c_e=2,3`$ along each oriented factor circuit changes at exactly the vertices outside $`V(U)`$. This is consistent because the number of such vertices on each circuit is even. Either phase on each circuit is allowed. [The unit-capacity section](THE-ENTIRE-FLOW-SECTION-WITH-LIGHT-MATCHING-EDGES.md).

Orient the marked edges as in $`g`$ so that their reference coefficient is $`+1`$. Use the following intervals for the physical currents, using a coordinate $`0\le x_e\le1`$ on each edge.
```math
 y_e=c_e-1+2x_e\quad(e\in F),\qquad
 j_e=-1+2x_e\quad(e\in M\setminus U),\qquad
 j_e=2x_e\quad(e\in U).                                               \tag{FS1}
```
Physical conservation gives an ordinary incidence system $`\partial x=d`$ with integer $`d`$. At an unmarked site the change of center and the light matching incidence both have odd parity. At a marked site the centers agree and the marked lower bound is zero. This verifies integrality after division by two. The feasible physical current that is $`5/2+g_e/2`$ on the factor and $`g_e/2`$ on the matching has $`4x`$ integral. Its factor values lie between two and three, inside both center intervals.

For completeness, if $`X`$ is an integral point in $`m`$ times this network polytope, select one integral solution of $`\partial x=d`$ with
```math
  \max(0,X_e-m+1)\le x_e\le\min(1,X_e).
```
The real choice $`X/m`$ is feasible. Ordinary integral network flow gives an integral choice, and $`X-x`$ meets the bounds for the other $`m-1`$ copies. Apply this successively at $`m=4`$. The four resulting integral physical flows have edge totals $`10+2g_e`$ on $`F`$ and $`2g_e`$ on $`M`$. On a marked edge exactly one copy therefore carries two. On a light matching edge the four signs include both directions. All four are ordinary conserved partial five-flows.

## Four combinations that cover the entire matching

Reduce currents modulo five. Then $`\sum_i f_i=2g`$ everywhere. Put $`h_i=f_i+2g`$, which gives coefficient two to $`f_i`$ and one to the other three sheets. On $`U`$ the value is $`2g_e`$ or $`4g_e`$. On a light edge it is a signed unit plus one of $`0,2,-2`$. Neither expression can vanish.

The complete factor-edge calculation is as follows. Signs of $`g_e`$ are taken along the cyclic orientation of the factor.

| Center | $`g_e`$ | Values of $`h_i(e)`$ across the four sheets |
| --- | --- | --- |
| 2 | 0 | 1 once, 3 three times |
| 3 | 0 | 2 three times, 4 once |
| 2 | 1 | 0 four times |
| 3 | $`-1`$ | 0 four times |
| 2 | $`-1`$ | 1 twice, 4 twice |
| 3 | 1 | 1 twice, 4 twice |

Indeed the number of upper-end choices at an edge is fixed by the total $`10+2g_e`$. Thus all four combinations have the **same** zero set before adding circuit currents. On a circuit with no zero the flow already works. If all its unused edges $`e\notin Z`$ have center two, or there are no such edges, the residue two is absent, so adding three along the circuit works. If all its unused edges have center three, adding two works. These repairs are independent on distinct factor circuits.

This gives a signed graph test with no bound on the number of odd circuits. Retain only those factor circuits on which unused edges have both centers. For fixed reference phases and reference orientations of $`Z`$, draw one incidence edge per common physical edge of a retained factor circuit $`C`$ and a circuit $`D`$ of $`Z`$. Label it $`(2c_e^0-5)g_e^0`$. A sign $`a_C`$ flips the factor phase and a sign $`b_D`$ reverses the circuit of $`Z`$. To protect every overlap on every retained circuit the exact equations are
```math
               a_C b_D=(2c_e^0-5)g_e^0.                                \tag{FS2}
```
They have a solution exactly when the label product on every cycle in this bipartite multigraph is positive. Propagate signs from a root in each component. Parallel incidences count separately. The property of being a retained circuit is invariant under phase reversal. If (FS2) is consistent, **each of the four combinations yields a nowhere-zero five-flow** after the independent repairs above. In a counterexample every such choice of $`F,U,Z`$ must therefore exhibit a negative cycle on retained circuits.

There is a separate one-error repair. Use (FS2) on *all* factor circuits and suppose one can satisfy all its incidences except possibly one physical edge per connected component of $`H`$. Use a single integral section zero on all of $`U`$, available by rounding the constant factor current $`5/2`$ with zero matching current. On the exceptional edge prescribe the factor endpoint giving a nonzero value after adding $`2g`$. Either endpoint can be realized individually. To see this, direct the unit switch arc of each $`H`$ edge from its rounded value toward its other value (the physical change has size two). The difference toward the strictly interior real solution is a strictly positive circulation on all these arcs. Each arc lies on a directed circuit, so its switch can be made whenever required. Different components can switch independently. On a satisfied overlap both permitted values remain nonzero after translation by $`2g`$, whether or not the section belongs to the four-copy decomposition. This gives a five-flow in the one-error case as well.

## What a failed search in the four-dimensional span certifies

For a fixed tuple, let $`p_e=(f_1(e),\ldots,f_4(e))`$. For any coefficient vector $`\lambda\in\mathbb F_5^4`$, the linear combination extends to a nowhere-zero flow by adding independent factor constants exactly when
```math
 \lambda\cdot p_e\ne0\quad(e\in M),\qquad
 \{\lambda\cdot p_e:e\in C\}\ne\mathbb F_5
                     \quad\text{for every factor circuit }C.            \tag{FS3}
```
For the second condition the negative of an omitted residue is an admissible constant. A zero coefficient vector already vanishes on the matching. Scaling by a common nonzero scalar preserves the test. There are 156 projective choices, of which 64 have all coordinates nonzero. If all four sheets own marks, a zero coordinate is immediately excluded. A failed projective choice is certified by one matching edge or by five edges on one factor circuit realizing the five residues. Thus at most 780 sampled physical edges, with their rows, circuit memberships and the failed coefficient choices, certify failure of the whole fixed span. For the 64 all-nonzero choices at most 320 suffice. For the four matching-safe combinations alone, four circuits and twenty edges suffice. These counts are independent of graph order, oddness, and the number of marked edges. Changing the four-tuple or the even subgraph can change the answer.

One can also vary the decomposition while seeking one successful $`h_i`$. Fix the constants on the factor circuits. Compute $`X=4x`$ from (FS1). For one sheet impose $`\max(0,X_e-3)\le x_e\le\min(1,X_e)`$. On each factor edge discard the endpoint choices that would give zero after adding $`2g`$ and the specified circuit constant. Every remaining interval is empty, a singleton, or the full binary interval. A single integral network feasibility test decides existence; any successful sheet extends to a four-tuple by the same decomposition. This avoids enumerating individual four-tuples for fixed constants. The open step is proving that some choice succeeds for every graph.

The quantifier over the decomposition matters even when all the other choices are fixed. There is a cyclically five-edge-connected 240-vertex cover of the Petersen graph with two decompositions of exactly the same aggregate current, with the same $`F,U,Z`$ and phases. For one decomposition, 152 projective choices already fail on the matching and the remaining four exhaust all five residues on a pentagon. For the other decomposition a combination with coefficients $`(2,1,1,1)`$ and circuit shifts gives a five-flow. [Both decompositions on the same graph](A-FOUR-SHEET-SPAN-CAN-MISS-EVERY-ORDINARY-FIVE-FLOW.md).

## The cut test for any number of compatible sections

The number of sections required for prescribed directions also has an exact cut characterization. Keep a fixed phase, choose a reference integral section zero on $`U`$, and direct each edge of $`H`$ in the direction of the change to its other permitted value. Call this directed graph $`D`$. A section with marks zero or two in their prescribed directions is precisely a zero-one circulation on $`D`$ together with one arc for each oriented mark. Selecting an arc makes a physical change of two along it. This bijection uses the reference section to identify the unselected endpoint of each binary interval.

Let $`u^-(S),u^+(S)`$ count marks entering and leaving a shore, and let $`d_D^+(S)`$ count ordinary switch arcs leaving. For $`m\ge1`$ there are $`m`$ such sections covering every marked edge at least once if and only if
```math
       u^-(S)\le m\bigl(d_D^+(S)+u^+(S)\bigr)
                              \qquad\text{for every }S.                 \tag{FS4}
```
If each mark must be covered **exactly once**, the criterion is $`u^-(S)-u^+(S)\le m d_D^+(S)`$ on every shore. Give the ordinary arcs lower bound zero and upper bound $`m`$. Give marked arcs lower bound one and upper bound $`m`$ for (FS4), or upper bound one for exact coverage. The circulation cut condition compares the incoming lower bounds with the outgoing upper bounds. Its integral solution decomposes as above into $`m`$ zero-one circulations. Thus a nonvanishing product of several partial sections and a single section nonzero on all marks have distinct, testable cut thresholds. The oriented even subgraph used in (FS1) achieves exact coverage with four, simultaneously for every factor phase.

The replay constructs the four sections in all 996 prescribed even-subgraph and phase cases on the triangular and square prisms. It compares (FS4) and its exact-coverage version against independent support enumeration in 880 direction, phase and multiplicity cases. In 136 of these, at-least-once coverage succeeds and exact coverage fails. It also includes a Petersen example where two sheets cover every mark but their entire projective pencil fails (FS3), while the full four-tuple succeeds. [Exact physical replay](verify_four_compatible_sections.py).
