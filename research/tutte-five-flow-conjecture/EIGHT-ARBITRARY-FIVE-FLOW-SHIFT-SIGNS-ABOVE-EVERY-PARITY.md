# Eight arbitrary five-flow shift signs above every parity

Let $`G`$ be a connected simple cubic graph of girth $`g\ge11`$. At each vertex choose one exceptional incidence in the conserved $`\mathbb F_5`$ row $`(1,1,-2)`$. Across oriented edge $`uv`$ the outward value at $`v`$ is $`-2^{h_e}`$ times that at $`u`$. Rescaling vertex rows changes $`h`$ by a gradient. Choose a spanning tree and normalize $`h`$ to vanish on it. Fix **all** chord parities $`\pi=h\bmod 2`$ and a lift $`h_0`$ of $`\pi`$. Write $`s=(h-h_0)/2`$ for the remaining binary sign class in chord coordinates. Every parity fiber has positive mass. [Cubic rows and the positive parity count](FIVE-FLOWS-ON-EXPONENTIALLY-MANY-CYCLIC-COVERS.md#local-cubic-choices-and-the-parity-count).

**Any $`k`$ independent binary linear tests of $`s`$ realize all $`2^k`$ answers whenever**
```math
                   (2^k-1)(7/12)^g<1 .
```
In particular this holds for any eight at girth eleven. The tests may involve intersecting circuits of any lengths. More generally take any number of subspaces of tests, each satisfying the displayed dimension bound. Take the union of the physical circuit supports of the tests in each subspace. If those vertex sets are pairwise at distance at least ten, **one choice of cubic rows realizes every simultaneous prescription**. Each such joint section has conditional probability at least
```math
       \prod_j 2^{-k_j}\bigl(1-(2^{k_j}-1)(7/12)^g\bigr),
```
where $`k_j`$ are the dimensions. A single subspace has no separation condition. If the graph is cyclically six-edge-connected, groups of eight independent tests admit every simultaneous answer already at pairwise distance two.

## The character at an arbitrary binary parity

Tests are indexed by binary even edge sets $`C`$, whose components are disjoint circuits in a cubic graph. Let $`m=|E(C)|=|V(C)|`$, let $`c`$ be its number of circuits, and set $`t=|\delta_G(V(C))|`$. Write the parity cochain as edge signs $`\eta_e=(-1)^{\pi_e}`$ using zero on the spanning tree. For a graph $`J`$ with the indicated edge signs let $`Z_J`$ be the average, over independent uniform spins $`\sigma_v=\pm1`$, of the positive product $`\prod_{uv\in E(J)}(1-\eta_{uv}\sigma_u\sigma_v/3)`$. Angle brackets denote expectation normalized by this product's mass.

If some circuit $`A`$ of $`C`$ has $`\prod_{e\in A}\eta_e=-1`$, the conditional Fourier coefficient $`b_\pi(C)=\mathbb E[(-1)^{\langle C,s\rangle}\mid\pi]`$ is zero. Otherwise flip vertex signs on $`V(C)`$ to make every $`\eta_e`$ on $`C`$ positive, multiplying each incident edge sign by the vertex sign. Denote the new signing by $`\eta'`$. For $`J=G-E(C)`$, the coefficient is
```math
 b_\pi(C)=\epsilon\,2^c(-1/3)^m
     \frac{Z_J(\eta')}{Z_G(\eta')}
     \left\langle\prod_{A\subseteq C} K_A(\sigma)\right\rangle_{J,\eta'},
 \qquad K_A(\sigma)=\mathop{\mathrm{Re}}\prod_{v\in A}(1+i\sqrt{15}\,\sigma_v),
```
where the product is over circuit components and $`\epsilon=\pm1`$ depends on the lift $`h_0`$. When orienting each $`A`$ and writing $`\widetilde C`$ for that integral circulation, $`\epsilon=i^{-\langle\widetilde C,h_0\rangle}`$. Its exponent is even here.

Indeed, in the [parity-zero coefficient expansion](NEGATIVE-SIGN-CORRELATIONS-AT-THE-UNTWISTED-FIVE-FLOW.md#exact-coefficient-above-parity-zero), the order-four lifts of $`C`$ differ by twice binary cycles $`F`$. Conditioning on $`\pi`$ adds the factor $`\prod_{e\in F}\eta_e`$. The two starting odd currents on each $`A`$ give identical local products since their successive change factors alternate between conjugates. Toggling $`F`$ by $`A`$ interchanges these starting values. Thus an odd parity on $`A`$ gives cancellation. Otherwise changing $`\eta`$ by a vertex flip preserves its value on every $`F`$. With the positive signs on $`C`$, all remaining factors simply replace the exterior couplings $`-1/3`$ by $`-\eta'_e/3`$ in that expansion. Using the oriented lift instead of the binary sign itself contributes exactly $`\epsilon`$. These phases multiply for disjoint groups of circuits. A nonzero $`\pi`$ therefore has a circuit test whose two signs are exactly equiprobable. Convolution by this one-bit law has rank one although both sections have positive mass.

## The estimate persists with the exterior spins fixed

For one subspace let $`S`$ be its support vertex set and $`R`$ all vertices at distance at most four from $`S`$. Fix an arbitrary spin assignment outside $`R`$. Keep factors on edges within $`R`$ and those leaving it, using the fixed spins at their outer ends. Local partition functions use uniform spin averages in $`R`$. The vertex flips just used can be chosen inside $`S`$, so they preserve the local full partition mass even with these pins. For each $`C`$ in the subspace define its local contribution by the same signed numerator divided by this local full mass, assigning zero in the odd-circuit case. These contributions are real, and the empty character contributes one.

In $`J=G-E(C)`$ each marked site has only one remaining physical edge. Condition first on the unmarked spins. A site whose neighbor is unmarked has spin mean of magnitude $`1/3`$. A surviving edge joining two marked sites admits the exact factorization
```math
  1-\eta'xy/3=\tfrac12\sum_{z=\pm1}(1+zx/\sqrt3)(1-\eta'zy/\sqrt3).
```
Conditioning also on these independent auxiliary edge signs makes all marked spins independent with means of magnitude $`1/\sqrt3`$ on the paired sites. There are $`t`$ unpaired sites. In each $`K_A`$ the complex factor after conditional expectation thus has modulus $`\sqrt{8/3}`$ at an unpaired site or $`\sqrt6`$ at a paired one. Taking the absolute value after conditional integration bounds the product of the circuit kernels by $`(\sqrt6)^m(2/3)^t`$.

Restore each deleted edge $`uv`$ in any order in the same local partition function. Before restoration $`u,v`$ are at distance at least $`g-1`$, or disconnected. Their radius-four balls in the current graph are disjoint nonadjacent trees: an edge between the balls would yield a path of length at most nine, and a cycle in a ball would yield a cycle of length at most nine. Both balls lie in $`R`$. Condition on all spins outside the two balls, making their root spins independent. Each root has degree at most two before restoration, and all other free sites have at most two forward incidences. Set
```math
 b_0=1,\qquad b_{j+1}=\frac{2b_j/3}{1+(b_j/3)^2}.
```
A child of bias at most $`b_j`$ sends a field of magnitude at most $`\mathop{\mathrm{atanh}}(b_j/3)`$ to its parent. Two such fields give the stated bias bound. Starting with the pinned sites beyond radius four gives a root bias of magnitude at most $`b_5`$. The increment to the partition function is the factor $`1-\eta'_{uv}\langle\sigma_u\sigma_v\rangle/3\ge a`$, where $`a=1-b_5^2/3`$. This holds under any original exterior pinning and independently of the edge signs.

The magnitude of the local normalized contribution is consequently at most
```math
 2^c\left(\frac{\sqrt{2/3}}a\right)^m(2/3)^t
       \le L^m(2/3)^t,\qquad L=2^{1/g}\sqrt{2/3}/a .
```
At $`g=11`$ one has $`L^3<2/3`$ and $`L<7/8`$. These persist for larger girth. They are rational comparisons after taking the 22nd power, using $`L^{22}=4(2/3)^{11}/a^{22}`$ at eleven. [Exact constants and signed character checks](verify_projected_shift_characters.py).

## Charging internal branch vertices to a shortest circuit

The graph induced by $`V(C)`$ has minimum degree two. Its $`t`$ degree-two sites each contribute the factor $`L(2/3)`$ in the last estimate, and its degree-three sites each contribute $`L`$. Take a shortest circuit of the induced graph, of length $`h\ge g`$. It has no chord. Each degree-three site $`v`$ on it has one neighbor $`w`$ outside the circuit. The depth-two off-circuit branches of distinct such sites are disjoint and do not return to the circuit. An intersection would give an off-circuit path of length at most four between two circuit sites, closing with a shorter arc into a cycle of length at most $`4+\lfloor h/2\rfloor<h`$. A short return within one branch would violate girth as well.

If $`w`$ has degree two, its weight $`L(2/3)`$ supplies a factor of at most $`2/3`$. If $`w`$ has degree three, its weight and those of its two off-circuit children together give at most $`L^3<2/3`$. These disjoint charges give each degree-three site of the circuit the factor missing from its own weight. All remaining weights are at most one. Every nonempty character thus has local magnitude at most $`(2L/3)^h<(7/12)^g`$.

For several subspaces their radius-four regions are disjoint and nonadjacent. With spins outside the regions pinned, the full signed Ising weights factor into a positive exterior weight and the separate region masses. In the numerator for a character from their direct sum the kernels, circuit flips and scalar phases also factor by region. If any component has odd parity the associated term vanishes. Therefore after Fourier inversion the conditional section probability is the positive exterior average of the product of the local inverted sums. In a region of dimension $`k`$, the empty term is one and the other $`2^k-1`$ terms have magnitude below $`(7/12)^g`$. This gives the claimed product bound. With just one subspace the same argument averages over the exterior of its own region.

## Eight tests per region without a four-step buffer

Suppose now that $`G`$ is also cyclically six-edge-connected. Arbitrarily many support sets at pairwise distance at least two may each carry **eight** independent tests with every simultaneous answer realized. The single-region case already follows from the eight-test theorem. With at least two nonempty regions, use each support set as its own region and fix the exterior spins. Every site of a region lies on a circuit in its support, so at most one of its incident edges has a permanently pinned neighbor.

Before restoring $`uv`$, keep the two root spins and their free neighbors, and pin all other spins. The resulting stars are disjoint and nonadjacent because the girth is at least eleven. A free neighbor sends a bias contribution of magnitude at most $`(3/5)/3=1/5`$: after deleting the root, at most two pinned spins act on it, giving bias at most $`3/5`$. A pinned neighbor contributes at most $`1/3`$. Each root has at most two current neighbors, with at most one permanently pinned, so its absolute bias is at most $`(1/3+1/5)/(1+1/15)=1/2`$. Conditional independence bounds the absolute root correlation by $`1/4`$. Each restored edge thus increases its partition mass by a factor at least $`11/12`$.

Let $`L_0=2^{1/11}(12/11)\sqrt{2/3}<1`$. The magnitude bound becomes $`L_0^m(2/3)^t`$. A nonempty character contains a circuit, and another region supplies a circuit in its complement, giving $`t\ge6`$. For $`m\ge20`$ and $`t\ge12`$ the bound is at most $`L_0^{20}(2/3)^{12}<1/255`$. If $`m\ge20`$ and $`t\le11`$, the induced graph on $`V(C)`$ has minimum degree two and average degree $`d=3-t/m\ge3-11/m`$. The irregular Moore bound gives
```math
               m\ge 1+d\sum_{i=0}^4(d-1)^i .
```
Starting from $`m\ge20`$, three substitutions on the right successively give $`m\ge31,47,60`$. Now $`L_0^{60}(2/3)^6<1/255`$. For a disconnected induced graph apply the bound to a component of at least the overall average degree. [Alon, Hoory and Linial, Theorem 1](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf).

For $`m<20`$ there is a single chordless circuit. Two circuits use at least 22 vertices, and a chord splits one circuit into two whose lengths sum to $`m+2\ge22`$. Condition on all spins off this circuit in the region. Upon deleting its own edges, all its spins are independent with biases $`\pm1/3`$. When restoring the circuit, its conditional denominator is the expectation of $`\prod_{uv\in C}(1-\sigma_u\sigma_v/3)`$. This is minimized when all biases have the same sign. Indeed, expand each factor as $`(2/3)(1+\mathbf1_{\sigma_u\ne\sigma_v})`$. Each edge subset requests alternating spins on its path components. On a component of $`n`$ sites the probability is $`3^{-n}(2^j+2^{n-j})`$, where $`j`$ counts sites at which one of the two alternating words agrees with the preferred sign. Identical preferred signs make $`j`$ as close to $`n/2`$ as possible on every path simultaneously. For a whole even circuit the same reasoning applies, and a whole odd circuit contributes zero.

At identical biases the denominator is the trace of the $`m`$th power of the matrix with rows $`(4,8)/9`$ and $`(4,2)/9`$. Its eigenvalues are $`p=(3+\sqrt{33})/9`$ and $`n=(3-\sqrt{33})/9`$. The absolute conditional numerator is at most $`2(\sqrt{8/27})^m`$ from the independent spin biases. Since $`p>97/100`$ and $`|n|/p<1/3`$, the ratio is at most
```math
       \frac{2(\sqrt{8/27}/(97/100))^{11}}{1-3^{-11}}<1/255 .
```
Integrating the pointwise bound over the spins off the circuit preserves it. Thus none of the three ranges allows the 255 nonempty terms in an eight-dimensional region to cancel the constant term. Factorization gives simultaneous positivity for all the regions.

## Ordinary currents on a prescribed subgraph

At zero parity take $`h_0=0`$. Suppose the cycle space of a prescribed subgraph $`T`$ is generated by subspaces satisfying either separation theorem above. Requiring all their signs to vanish makes the shift exact on $`T`$. Integrating it on each connected component and rescaling the corresponding rows then makes the currents opposite on every edge of $`T`$, while retaining conservation and nonzero values at every socket. In particular, when $`T`$ is spanning and connected, every possible remaining sign mismatch is confined to $`E(G)\setminus E(T)`$. Bridges of $`T`$ can be included regardless of length.

For a single binary direction, both target values can even be attained with the same pair of allowed exceptional incidences at every vertex. Take one successful row assignment for each sign and at each vertex allow both of the incidences appearing in those two assignments, filling a repeated choice arbitrarily. The higher-dimensional section results allow the local lists to vary across assignments.

## A genuine obstruction invisible to every projection of bounded rank

Take a simple cubic graph with arbitrarily large girth and cyclic edge connectivity from the bipartite three-generator Cayley construction. It has an ordinary five-flow by its bipartite orientation and a perfect matching. Prescribe zero parity and a full shift equal to two on one nonbridge edge and zero elsewhere, taking that edge outside the normalization tree. No conserved nonzero row assignment can attain the requested shift: summing the vertex equations cancels all other edges and leaves twice the edge's nonzero current. Nevertheless its projection on **every** subspace of rank $`k`$ satisfying the theorem is attainable. Thus the minimum rank capable of detecting this particular impossible target is unbounded in the family. [High-girth cyclically connected cubic Cayley graphs](FULL-SIX-PORT-SUPPORT-WITH-VANISHING-FLOW-AGREEMENT.md#joining-different-cells-at-cyclic-width-six).

In a smallest counterexample the all-zero target itself is absent. The theorem forces testing more than eight arbitrary sign equations to witness this by one linear projection at girth eleven. It also rules out a witness consisting of any number of separated groups of this type. A dimension-independent obstruction specific to the all-zero target, or a proof of its attainment on the entire graph, remains open. [Girth of a global minimum](FINITE-FIVE-FLOW-CORES-AT-BOUNDED-CARVING-WIDTH.md#a-global-minimum-has-carving-width-at-least-seventeen).
