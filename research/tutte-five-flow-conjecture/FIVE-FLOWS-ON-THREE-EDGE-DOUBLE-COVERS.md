# A five-flow on three pair covers forces one on the triple cover

Let G be a finite graph and choose three distinct edges $`e_1,e_2,e_3`$. Form a double cover by taking two copies of the vertices. Each unshifted edge stays on its own sheet, and each shifted edge joins opposite sheets. **If the three covers obtained by shifting each pair of the chosen edges admit nowhere-zero five-flows, then the cover obtained by shifting all three admits one.** The three edges can be chosen anywhere in the graph.

## Joining two six-port tensors

Orient the chosen edges. Open them and let $`T(x,y)`$ count completions when the currents on the tail and head halves are respectively the triples x and y, measured in the original directions. The six outward values are $`(x,-y)`$. All six entries are nonzero residues modulo five. The number of five-flows on the triple-shifted cover is exactly
```math
         \sum_{x,y}T(x,y)T(y,x).                                      \tag{TC1}
```
After assigning currents to the shifted edges, the two copies of the opened graph have independently prescribed reverse boundary data. The nonnegative summands count disjoint sets of modular flows. Existence of a nowhere-zero modular five-flow is equivalent to integral five-flow existence. [Modular and integral flows](https://arxiv.org/abs/math/0309331).

For $`j=1,2,3`$ write $`A_j`$ for the sum of T over rows with $`x_j=y_j`$, normalized by fixing the first outward current to one. Global multiplication by each nonzero residue is a bijection on completions. A flow on the double cover shifting the two edges other than $`e_j`$ restricts on either sheet to one of these rows. Thus all three sums are positive under the hypotheses.

## An exact six-port calculation

For every partition of the six positions into blocks of size at least two, take the indicator that the sum on every block vanishes. These 41 functions span a space containing every six-port graph tensor. Indeed, use inclusion–exclusion on zero ordinary currents. Once the allowed internal edges are fixed, a flow with prescribed boundary exists exactly when the boundary sum vanishes on every connected component. In that case the number of unrestricted internal flows is a power of five independent of the boundary values. A component with one port gives zero on the nonzero alphabet. [Six-port partition functions](GRAPHIC-PATH-FACE.md#conventions-and-the-finite-linear-certificates).

**Linear lemma.** For every real linear combination T of the 41 partition functions, disjoint support of $`T(x,y)`$ and $`T(y,x)`$ forces at least one of $`A_1,A_2,A_3`$ to vanish. The coefficients and the values of T may have either sign.

The [exact integer checker](verify_three_edge_cover.py) implements the following finite proof. A normalized row is a six-tuple of nonzero residues with sum zero and first entry one. There are 205 rows. Swapping the first triple with the last and renormalizing induces reversal in TC1, since the simultaneous negative sign cancels on normalization. This involution has 19 fixed rows and 93 two-element orbits. Each row value is a linear form on the 41 partition coefficients. The three sums are formed in these original coordinates.

Disjoint reverse support forces every fixed row to vanish and requires at least one zero in each remaining orbit. Require all three sums to be nonzero. Impose zero equations by variable elimination. For an imposed equation with coefficient vector h and nonzero pivot $`h_p`$, replace each functional f on the other coordinates by
```math
                 (h_p f_j-f_p h_j)_{j\ne p}.
```
This is its restriction to the hyperplane scaled by $`h_p`$. For subsequent zero tests, one can divide each resulting integer vector by the gcd of its entries and normalize its sign. Equal primitive vectors now have the same zero condition.

If the two members of an orbit become proportional, both must vanish. If one is required to be nonzero, its partner must vanish. Otherwise choose a functional in a remaining pair. In one branch impose its vanishing. In the other require it to be nonzero and impose vanishing of every partner. A branch closes when a required functional vanishes or is forced to vanish. Each nontrivial restriction removes one variable. With the supplied ordering, all 1,618 nodes are accounted for and every branch closes. This proves the lemma with arbitrary-precision integer arithmetic. It supplies a positive summand of TC1 for the actual graph.

## All twists on minimum cyclic cuts of size six and seven

Choose a cubic bridgeless five-flow counterexample first of minimum order and then of minimum cyclic edge connectivity p. Fix a minimum cyclic cut and let S be the subset of its labels shifted in a double cover, with every edge outside the cut unshifted. Interchanging sheet names over one entire shore replaces S by its complement. The [two-label exchange theorem](TWO-LABEL-EXCHANGES-AT-A-MINIMUM-CYCLIC-CUT.md#five-flows-on-cyclic-covers-with-two-shifted-edges) gives a flow when two labels shift. The result above gives a flow when three shift. With no shifts the cover is two copies of the counterexample. With just one shifted edge, conservation on either sheet forces the currents on its two exposed halves to coincide, and closing that sheet would give a flow on the original graph.

For $`p=6`$ or $`p=7`$ this classifies all choices of S. The cover has a five-flow exactly when
```math
                 2\le |S|\le p-2 .
```
At larger p the argument settles every case in which S or its complement has size at most three. The remaining cases and a common trace on the original graph are open.

The need to test all three pairs already occurs on two disjoint ordinary cycles joined by a bridge. Mark two edges on the first cycle and one on the second. When each cycle has an odd number of its edges shifted, its lift is a single cycle. Orient the two lifted bridges oppositely between the two lifted cycles and give them current two. On each cycle direct both arcs from the incoming bridge to the outgoing bridge with current one. This is a nowhere-zero three-flow. When one cycle has even shift parity, it lifts to two cycles, each attached to the rest by a single bridge. Thus two of the three pair covers flow, while the triple cover has a bridge.

## Why the same contractions can vanish on every odd number of sheets

A cyclic cover shifting the three edges together by one sheet has count $`\mathrm{tr}(T^L)`$ in degree L. The two-sheet theorem therefore gives flows in every even degree by pullback. For odd degrees the six-port linear conditions admit the following explicit obstruction.

For a triple x of nonzero field elements let $`n(x)`$ count its unordered pairs with sum zero. On rows with equal triple sums set
```math
 T_0(x,y)=(2-n(x))n(y)-\det\big(\boldsymbol1_{x_i=y_j}\big)_{1\le i,j\le3},
```
and set the entries to zero when the sums differ. This belongs to the six-port partition space. Each summand of $`n(y)`$ tests that one pair vanishes and the other four positions sum to zero. Each product of one opposite-pair test in x and one in y leaves the two remaining values equal by total balance. Each permutation term of the determinant connects three pairs of labels.

The only possible counts are zero, one and two. Count one is equivalent to the three entries being distinct. In that case the triple consists of an opposite pair and its remaining entry t, which equals the total. For each nonzero t the six such triples are permutations of $`(t,2t,-2t)`$. The determinant is supported only when y permutes a distinct x. There its sign is the permutation sign. Consequently the entries of $`T_0`$ are nonnegative. A positive transition strictly increases n, except at level one, where it goes exactly to the three permutations of the opposite parity with weight two. A closed walk stays at level one, and each of the four possible totals contributes a weighted complete bipartite graph with parts of size three. Its two nonzero eigenvalues are six and minus six. Thus for every positive integer L,
```math
                  \mathrm{tr}(T_0^L)=4\big(6^L+(-6)^L\big).
```

All three matched-coordinate sums are positive. One can fix any coordinate of a distinct triple and transpose the other two. The tensor also pairs positively with every reconnection that joins a pair of labels within each shore and joins the two remaining labels across the shores. Put t on the unmatched positions and choose the ordering of the opposite pairs so that the permutation is odd. Hence these positivity tests and all six-port partition identities together permit vanishing in every odd degree, even as the even-degree counts grow exponentially. Whether an actual graph in the minimum-counterexample setting can have this behavior remains open.
