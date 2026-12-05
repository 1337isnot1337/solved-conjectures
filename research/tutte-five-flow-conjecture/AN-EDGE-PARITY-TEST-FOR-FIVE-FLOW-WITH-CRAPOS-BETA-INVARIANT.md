# An edge parity test for five-flow using Crapo's beta invariant

Let $`G`$ be a connected bridgeless simple cubic graph of girth at least five. For an edge $`e`$ write $`\beta_e=\beta(G-e)`$ for Crapo's beta invariant of the cycle matroid. For two adjacent edges $`e,f`$ perform either of the two crossed claw reconfigurations at their common vertex, keeping its third branch fixed, and call the resulting graph $`Q`$. **If $`G`$ has no nowhere-zero five-flow, then**
```math
 12\mid\beta_e,\qquad
 2\beta(Q)\equiv\beta_e+\beta_f\pmod{24}
```
for every edge, every turn, and both reconfigurations. Thus any failure certifies a five-flow on the original graph using only ordinary graph polynomials. The criterion can detect a graph whose every single-edge deletion already satisfies the earlier 144-divisibility bound and still has no four-flow.

Equivalently give each edge the bit $`b_e=\beta_e/12\bmod2`$. Each crossed graph must have $`6\mid\beta(Q)`$, and its bit $`\beta(Q)/6\bmod2`$ must equal $`b_e+b_f`$. These turn bits are the differences of the edge bits on the line graph. They have even sum round every cycle of turns, including a shortest physical cycle. The statement also specifies which bit to expect at each individual turn.

## Passing from flow counts to the polynomial at one

Let $`\Phi_K(q)`$ denote the flow polynomial. It is the characteristic polynomial of the bond matroid; its derivative at one is $`\beta(K)`$ up to sign, since the beta invariant is unchanged by matroid duality here. [Oxley, *On Crapo's Beta Invariant for Matroids*](https://www.math.lsu.edu/~oxley/Crapos-beta-invariant.pdf).

If a bridgeless graph admits an integer four-flow with one allowed zero it has a five-flow. Orient the nonzero edges by their positive values and orient the remaining edge arbitrarily. In a cut of width $`d`$ at most one edge was zero. Conservation with values one to three forces at least $`\lceil(d-1)/4\rceil`$ occupied arcs in each direction. This is at least $`d/5`$ for $`d\ge5`$, and is at least one for $`2\le d\le4`$. By the integral circulation cut criterion the chosen orientation admits values in $`[1,4]`$. A modular four-flow gives an integer four-flow on its support by Tutte's equivalence. [Circulation criterion for orienting zeros](ORIENTING-THE-ZEROS-OF-A-PARTIAL-FOUR-FLOW-ACROSS-ALL-BONDS.md).

Consequently, in a failure both $`G-e`$ and $`Q`$ have zero flow counts at orders one through four. For $`Q`$ a four-flow would pull back with at most one zero on the two crossed spokes, since the fixed pair sum is nonzero and the three original pair sums total zero. The same argument works in the group of order four. Put
```math
 P(q)=(q-1)(q-2)(q-3)(q-4),\qquad R_K(q)=\Phi_K(q)/P(q).
```
For these graphs $`R_K`$ has integer coefficients, including the case of an identically zero flow polynomial. Use $`P(5)=24`$ and $`P'(1)=-6`$. The induced four-vertex path with middle edge $`e`$ gives $`\Phi_{G-e}(5)=144g_e`$ for an integer $`g_e\ge0`$. This includes a deleted graph with no five-flow. The single-claw identity gives $`\Phi_Q(5)=72(g_e+g_f)`$. [The path-face divisor](GRAPHIC-PATH-FACE.md#consequence-for-a-hypothetical-counterexample). [The claw reconnection identity](SIMULTANEOUS-CLAW-RECONNECTIONS-OF-OPTIMAL-FIVE-FLOWS.md).

Reducing $`R_{G-e}(1)\equiv R_{G-e}(5)=6g_e\bmod4`$ gives $`12\mid\beta_e`$ and $`\beta_e/12\equiv g_e\bmod2`$, regardless of the derivative sign. Similarly $`R_Q(1)\equiv R_Q(5)=3(g_e+g_f)\bmod2`$. This proves the turn congruence. The simpler identity that the numbers $`\Phi_{G-e}(5)/24`$ have common parity adds no restriction to the known 144 divisor, which already makes them all even.

For a connected graph on $`n`$ vertices the residues can also be computed directly from proper vertex colorings. Let $`s_k`$ count partitions of the vertices into $`k`$ nonempty independent sets. Its chromatic polynomial is $`\sum_k s_k(q)_k`$ in falling factorials. For the graphs in question the cycle matroid's characteristic polynomial is the chromatic polynomial divided by $`q`$, and the chromatic polynomial vanishes at one. Hence
```math
 \beta(K)\equiv(-1)^n (s_2-s_3+2s_4-6s_5)\pmod{24}.
```
Indeed the derivative of $`(q)_k`$ at one is $`(-1)^{k-2}(k-2)!`$ for $`k\ge2`$, so all $`k\ge6`$ terms vanish modulo 24. This computes the test independently of any flow count at five.

## A graph on which the turn test gives a five-flow

Join three cubic graphs in a chain by deleting one vertex on each side of an interface and matching their three former incident edges. The end factors are the flower snark $`J_5`$ and an eighteen-vertex Blanuša snark $`B`$. The middle factor is the Heawood graph with two nonadjacent seam vertices. For complete labels and exact construction see the verifier. The result $`X`$ is a bridgeless cubic graph on 48 vertices, of girth five. Indeed the factors are three-edge-connected, and each remaining factor is connected after the one or two seam vertices are removed (the middle factor is three-vertex-connected). A cycle crossing a seam uses two of its edges; replacing either factor after deleting a site cannot shorten the connection between two of the neighbors below three edges when its original girth is at least five. A five-cycle in the flower factor survives. The graph has cyclic three-cuts.

No single-edge deletion of $`X`$ admits a four-flow. One of the two end snarks always retains all three seam currents nonzero, even when the deleted edge belongs to the other seam. The seam currents sum to zero, so capping them would give a four-flow on that snark. It follows also that none of the shared-pair reconnections admits a four-flow: its return to the original would have at most one zero.

The ordinary five-flow counts of the three factors, in the order flower, Heawood, Blanuša, are $`16200,1692,6240`$. For a cubic vertex sum, the full count is the product of the two counts divided by twelve. Indeed the twelve ordered nonzero balanced three-port words over $`\mathbb F_5`$ have equal mass: their only zero-sum partition is the whole triple. The rule still applies to deletion of an internal edge away from the removed vertex. For deletion of a seam wire the corresponding count is the product of the two constituent single-edge-deletion counts divided by four, since the two remaining seam currents are opposite. Both formulas give actual flows by gluing.

Every edge deletion in each factor has positive five-flow count divisible by 24. The verifier checks positivity and absence of a three-flow on every deletion. The polynomial on such a deletion has the factors $`(q-1)(q-2)`$ because some cubic site remains; its quotient has the same parity at five and three. Its value at three is zero, so its value at five is even. Thus its five-flow count is a multiple of 24. The intact factor multipliers at a seam are $`1350,141,520`$, respectively. Multiplying the appropriate factors shows that **every** deletion in $`X`$ has positive count divisible by 144. For example, the internal-edge multiplier on the flower is $`141\cdot520`$, divisible by six, and that on the Blanuša factor is $`1350\cdot141`$, also divisible by six. For a seam wire the two single-edge factors already contribute a multiple of $`24^2/4=144`$.

In the labelled Blanuša factor the edges $`e=(12,13)`$ and $`f=(13,18)`$ survive away from the seam. Their local deletion counts are $`3120,3240`$. The two corresponding $`g`$ values in $`X`$ are therefore $`130\cdot31725`$ and $`135\cdot31725`$, of opposite parity. Independently, direct color counting on the 48-vertex graph gives
```math
 \big(\beta(X-e),\beta(X-f)\big)\equiv(0,12)\pmod{24},
 \qquad
 \big(\beta(Q_1),\beta(Q_2)\big)\equiv(0,0)\pmod{24}.
```
Thus either turn detects a five-flow. The factor product also gives a positive count on $`X`$ directly. The example shows that the turn constraint does not follow from the polynomial roots and the individual deletion divisors. Whether cyclic six-edge-connectivity and the other structural properties of a minimum force a violated turn remains open. [Exact physical flows and independent graphic beta computation](verify_claw_beta_congruences.py).
