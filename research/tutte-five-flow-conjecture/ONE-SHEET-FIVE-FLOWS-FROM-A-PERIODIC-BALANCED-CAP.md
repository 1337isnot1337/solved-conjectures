# One-sheet five-flows from a periodic balanced cap

Open any three distinct edges of a finite graph. Keep their labels and call $`Z`$ the number of nowhere-zero $`\mathbb F_5`$-flows after restoring the original three wires. A different closure puts one end of each edge at one cubic cap and the other three ends at another. There are four unordered choices for this split. Let $`B`$ be the largest of their four flow counts and suppose $`B>0`$.

**If every communicating component of the balanced transfer at a maximizing split has period greater than one, the original graph has at least $`4B/33`$ five-flows.** The same bound holds if, in all the flows of the maximizing cap, one prescribed input exceptional label determines the output exceptional label. These tests apply to a single graph and to any ordered sequence of fragments treated as one open graph. The number $`4/33`$ is attained on the space of nonnegative six-port partition tensors.

In a smallest counterexample, with ties broken by minimum cyclic edge connectivity, every three marked edges on a minimum cyclic cut have a positive maximizing cap. Its transfer must have an aperiodic component and its three exceptional labels have uniformly positive two-step transition probabilities. The argument below gives a lower bound $`4/225`$ on every one of the nine probabilities. Aperiodicity allows a return after several steps and leaves the one-step case open.

## Four physical cap closures on the same graph

Write the six outward half-edge currents as $`(x,-y)`$ with $`x,y\in(\mathbb F_5^\times)^3`$. Reversing a marked edge interchanges its two outward coordinates. The original wire test remains $`x_j=y_j`$ on all three labeled pairs. A cap closure requires that the three currents placed on its first side sum to zero, which by conservation suffices for its other side. Reversing every edge exchanges the caps. From a chosen split the other three counts $`B_i`$ are therefore obtained by reversing edge $`i`$ alone. All are evaluated on the same physical boundary response.

A nonzero balanced triple is a permutation of $`(a,a,-2a)`$. Its exceptional label is the position of $`-2a`$. The twelve-state balanced transfer, divided by its common row sum, is doubly stochastic and commutes with simultaneous multiplication by nonzero scalars. Its projection onto the exceptional labels is a three-state doubly stochastic matrix $`H`$. Given input exceptional label $`i`$, let $`H_{ij}`$ be the probability of output label $`j`$. Define $`Q_{ij}=BH_{ij}/3`$ using the count of the chosen split in place of $`B`$ when it is not maximizing. This counts cap flows with those exact exceptional labels. [Uniform balanced marginals](A-FINITE-TRANSFER-CORE-AND-NONVANISHING-FOR-RINGS-OF-SIX-PORT-GRAPHS.md#the-uniform-marginals)

For any split with count $`B`$, the following inequalities hold on the original graph:
```math
 12Q_{ii}\le5Z+3B,\qquad
 180Q_{ij}\le66Z+38B+7(B_i+B_j)\quad(i\ne j).
```
In particular, if $`Z=0`$ and the split attains the maximum, $`H_{ii}\le3/4`$ and $`H_{ij}\le13/15`$ for $`i\ne j`$. A deterministic exceptional label forces $`Z\ge B/5`$ if fixed and $`Z\ge4B/33`$ if moved, independently of the other rows of the transfer. In a failing graph, each entry of $`H^2`$ is at least $`(1-13/15)^2`$. Indeed any row and column are probability vectors with entries at most $`m=13/15`$. The minimum of their dot product is reached at a pair of extreme points of this capped probability simplex. These are permutations of $`(m,1-m,0)`$, whose smallest dot product is $`(1-m)^2`$. Because scalar multiplication is transitive on the signed amplitudes for any given label, multiplication of the projected label matrices computes the actual exceptional-label probabilities along two copies.

## A one-step support test

The period of an irreducible nonnegative matrix is the gcd of the lengths of its closed walks. Every communicating component of a finite doubly stochastic matrix is closed and decomposes into cyclic subclasses of equal size. One step sends each subclass into the next. When all periods exceed one, this gives a partition of the twelve states and a permutation of its subclasses without any fixed subclass. Both commute with the scalar action. The **support** of the physical matrix lies in the relation that allows all transitions from each subclass to its image. Its actual probabilities within those allowed blocks can be arbitrary.

The [class enumeration for cyclic repetitions](A-PRIMITIVE-CURRENT-CLASS-FOR-CYCLIC-REPETITIONS-OF-THREE-WIRES.md#projective-partition-identities-for-the-remaining-limits) gives the 682 possible relations. It partitions the three exceptional labels according to the orbit of their subclasses under the scalar group of order four. An orbit has one, two or four phases, and each member label has an offset in those phases. Every equivariant size-preserving map on the subclasses lifts to a permutation of the three labels with a separate scalar shift at each. Retaining just the inclusion-maximal relations gives 46; simultaneous relabeling of the three paired wires and exchange of both banks leave 15 types. These are relations on a fixed alphabet, independent of the order or connectivity of the graph.

The [exact certificate](verify_one_sheet_periodic_cap.py) gives $`6Z\ge B`$ for thirteen of the types. A fourteenth gives $`9Z\ge B`$ and forces $`2B_j\ge5B`$ for one reversed edge, so a positive maximizing split cannot have that support. The last type allows only one output exceptional label for each input, following a three-cycle. On this type, for each reversed edge,
```math
                    33Z+7B_j\ge11B .
```
At a maximizing split this implies $`33Z\ge4B`$. Together these three estimates prove the one-sheet theorem.

More generally, if two different positive splits both have only periodic components, then $`Z\ge\min(B,B')/9`$. Indeed either one admits a non-rotation maximal relation and supplies that bound, or both rotate the labels. In the latter case the stronger certificate $`3Z\ge B+B'`$ holds for either relative direction of rotation. Thus in a failing graph at most one positive cap split can have only periodic components.

At a nonmaximizing periodic split with $`Z=0`$ the sole remaining case is quite specific. The exceptional labels rotate and, in the order of amplitude ratios $`1,3,-1,2`$, the probabilities conditional on *any* input label equal
```math
 \left(a,\frac{1+a}{4},\frac{1-3a}{2},\frac{1+a}{4}\right),
 \qquad 0\le a\le\frac13 .
```
The equality of the three rows of ratio probabilities, the equality of the two switched probabilities and the identity $`p_{-1}+2p_1-2p_3=0`$ are linear relations on the allowed balanced rows once the wire rows are zero. Together with row sum one these give the formula. Ratios $`2,-2`$ and at least one of $`1,-1`$ occur at every label. In one full rotation of the labels the possible products of ratios consequently have two values whose quotient generates the group of order four. In its Cayley transition chain, differences of two reachable one-step products generate the whole group, so the return chain on each label is irreducible and aperiodic. For example, in three consecutive full rotations one may choose either of those two products each time, giving all four amplitudes. The twelve-state transfer therefore has one component of period exactly three. Its other three cap counts are all at least $`11B/7`$.

## Positivity on every triple of a minimum cyclic cut

Let $`D_j`$ count assignments on the opened graph satisfying just the $`j`$th wire equality and still nowhere zero everywhere. A further inequality on the six-port response gives
```math
           15Z+3\sum_{\text{four splits}}B_s\ \ge\ 2\sum_{j=1}^3D_j.
```
In a smallest counterexample with the cyclic-connectivity tie-break, take any three edges of a minimum cyclic cut. Restoring just wire $`j`$ gives the two-edge opening at the remaining labels $`u,v`$. By the two-label exchange theorem every pair of distinct ordered nonzero two-currents with the same total then has the same positive count $`C_{uv}`$. There are four ordered pairs in the zero-total group and three in each of the four other groups. Thus $`D_j=(4\cdot3+4\cdot3\cdot2)C_{uv}=36C_{uv}`$. Since $`Z=0`$, the maximizing split has $`B\ge 6(C_{12}+C_{13}+C_{23})>0`$. The aperiodic-component and label-mixing conclusions therefore apply to every such marked triple. [Exact two-label exchange theorem](TWO-LABEL-EXCHANGES-AT-A-MINIMUM-CYCLIC-CUT.md#reconnecting-the-two-labels-forces-the-entire-four-port-response)

## Verifying the inequalities

Use one representative per scalar orbit of conserved outward words by setting the first coordinate to one. There are 205 such words. The physical count vector is nonnegative and belongs to the span of the 41 indicators for partitions of the six positions into blocks of size at least two, imposing zero current sum on each block. This follows by inclusion–exclusion on internal edges set to zero. Each unnormalized count above is four times its sum over projective words. [Six-port partition representation](AN-ORDINARY-FIVE-FLOW-FROM-TWO-THIRDS-AGREEMENT-ON-A-THREE-WIRE-CLOSURE.md#exact-identities-in-the-partition-space)

For each inequality the verifier subtracts a nonnegative integer combination of word rows from a positive integer multiple of the proposed functional. Exact integer elimination verifies that the difference lies in the span of rows forced to vanish by the support restriction. The unrestricted inequalities have zero difference. Coefficients are listed once per orbit of the symmetries preserving that restriction and functional. The verifier also supplies an integral nonnegative vector in the partition span attaining $`33Z=4B`$ with $`B>0`$ maximal and a rotating label relation. Sharpness here concerns the abstract nonnegative partition space. No graph realization of the extremal vector is required.
