# Which full three-flow boundary supports can a quintic graph realize?

A $`p`$-port fragment is a graph with $`p`$ named half-edges. A port sign is its outward contribution to the divergence of its owner. The full support consists of all tuples in $`\{1,-1\}^p`$ that extend to a nowhere-zero $`\mathbb F_3`$ flow. Reversal preserves the support, and summing the vertex equations forces every supported tuple to have coordinate sum zero in $`\mathbb F_3`$.

**These two conditions suffice.** Every reversal-invariant subset $`R`$ of the balanced tuples is the full support of a connected simple fragment in which every internal vertex has degree five, counting ports. If $`p\ge1`$ and $`m=|R|/2`$, one can construct the fragment from the table $`R`$ with $`O((p+1)(m+1))`$ vertices. Conversely some supports require $`\Omega(2^p/p)`$ vertices in every simple quintic realization. Thus an arbitrary interior admits an exact replacement of order $`O(p2^p)`$ for feasibility under all labelled exterior gluings, with optimal exponential rate. The [boundary matroid](TRIANGLE-PACKING-GENUS-AND-BIPARTITE-BOUNDARY-MATROID.md) encodes the smaller class with prescribed divergences on a bipartite remainder.

## Selecting one of the prescribed sign patterns

Suppose $`p\ge1`$ and $`R`$ is nonempty. Choose one representative $`s^0,\ldots,s^{m-1}`$ per reversal pair. All operations are in $`\mathbb F_3`$, and every variable takes a nonzero value. Choose a reference sign $`A`$ and signs $`B_1,\ldots,B_{m-1}`$. Say that $`i`$ is active when $`B_i=-A`$. Enforce at most one active index by joining the $`B_i`$ in a binary tree. A gate with inputs $`L,R'`$ and output $`T`$ imposes

```math
 T=L+R'-A .
```

Two inactive inputs give $`T=A`$, one active input gives $`T=-A`$, and two active inputs would give zero. Requiring the outputs nonzero, including the root, allows precisely zero or one active leaf. Every allowed choice uniquely fixes the gate outputs. For fewer than two leaves no gate is needed.

For port $`j`$ let $`D_j=\{i\ge1:s^i_j\ne s^0_j\}`$. At one equation vertex prescribe its outward port sign $`x_j`$ by

```math
 x_j=s^0_j\left(A+\sum_{i\in D_j}(B_i-A)\right).             \tag{FM1}
```

An empty active set gives $`As^0`$, and a single active $`i`$ gives $`As^i`$. Each of these tuples fixes $`A`$ and the active choice uniquely because the representatives belong to distinct reversal pairs.

## Turning repeated variables into actual graph edges

At an equation vertex realize each nonzero coefficient as a socket with the corresponding sign, so the sum of the outward socket values and any physical port must vanish. For FM1 use the equation with coefficient $`+1`$ on its physical port. For every binary gate include both its equation and its negative as separate vertices. For each $`i\ge1`$ include one vertex with four signed sockets $`A,-A,B_i,-B_i`$. Its equation is identically satisfied and connects $`B_i`$ to $`A`$ even when the tree has only one leaf.

For each auxiliary variable the equation sockets have total signed coefficient zero modulo three. The two gate copies cancel, as do the sockets at each four-socket vertex. In the output equations $`\sum_j s_j^0=0`$, and for each $`i`$ the sum of $`s^0_j`$ over positions where $`s^i`$ differs from $`s^0`$ is zero. The latter follows by subtracting the two balanced tuple sums and dividing by $`-2`$ in $`\mathbb F_3`$. Thus the coefficients cancel separately for the reference and for each selector.

For a variable with $`h`$ sockets of coefficients $`\epsilon_1,\ldots,\epsilon_h`$, build a tree with port pattern $`(-\epsilon_1,\ldots,-\epsilon_h)`$ and its reversal as its only two orientations at the ports. Ignore an unused variable. A single socket cannot occur. For $`h=2`$ the required signs are opposite, and a degree-two vertex suffices. For $`h\ge3`$ choose two equal signs and replace them by one sign opposite to either. This decreases $`h`$ by one and preserves a zero sum modulo three. Given the smaller tree, attach a trivalent vertex at the replaced port, with two new outward ports. At a trivalent vertex all three outward contributions are equal, so these ports have exactly the original desired signs, relative to every other port. This induction realizes both patterns, uniquely for each, with $`h-1`$ internal vertices.

Glue these tree ports to the corresponding equation sockets by ordinary edges. Looking outward from the equation vertex reverses the tree sign, as required. Every flow now gives a consistent value to each variable and satisfies the gate and output equations; each permitted assignment supplies a flow. The raw fragment is connected: the four-socket vertices join every selector to $`A`$, each gate joins its output to $`A`$, and each physical port equation contains a nonzero auxiliary coefficient (evaluate it at the all-inactive assignment). In fact this raw fragment has exactly one extension per supported tuple. It has $`O((p+1)(m+1))`$ vertices and sockets in total, since there are fewer than $`m`$ gates and each output equation has at most $`m+1`$ sockets, including its port.

## Making the fragment simple and quintic

At any equation vertex of degree $`k\ge6`$, split off three incidences onto a new vertex and join the two parts by two parallel edges. The new degrees are five and $`k-1`$. For degree four split one incidence from three, again joining the parts by two edges, to obtain degrees three and five. At either split, any prescribed total transfer in $`\mathbb F_3`$ is the sum of two nonzero values. Thus conservation at the original vertex is equivalent to extension across its split. Repeat until the remaining degrees are two, three and five. There are at most as many splits as original incidences. Subdivide every internal edge once, preserving its transmitted sign and making the graph simple. The construction before subdivision was loopless. Subdivide each physical half-edge once as well, so the final port owners are all distinct.

The following two closed graphs have flows and have degree five away from a single root. The first has root degree two: subdivide an edge of $`K_6`$ and take the new vertex as root. To see that $`K_6`$ has a flow, divide its vertices into two triples, orient their two triangles cyclically, and direct all edges between triples from the first to the second. The second graph has root degree three: start with $`K_{3,3}`$ oriented from one side to the other and attach a fresh copy of the first graph at every vertex except the root, identifying only the attachment vertex. The flow on each attached closed graph has zero divergence there.

Identify the root of the first graph with each degree-three vertex, and the root of the second with each degree-two vertex. This makes the final fragment simple and quintic. Summing conservation over all nonroot vertices of a pad shows that its contribution at the root always vanishes. Conversely its own flow extends every old flow. All these operations preserve connectedness, labels and exact support, and increase size by at most a constant factor times the previous number of vertices and sockets. The final regularization can change extension counts.

For empty $`R`$, start with one port owner carrying all $`p`$ ports and one internal edge to a portless leaf. Summing conservation on the leaf side precludes every flow. Apply the same splitting and subdivision; give any remaining degree-one vertex two copies of the rooted degree-two pad. This gives a connected simple quintic fragment of order $`O(p+1)`$, also when $`p=0`$. For the feasible empty boundary take $`K_6`$ itself.

## Size and scope under gluing

For $`p\ge1`$ the number of reversal pairs of balanced tuples is

```math
 b_p=\frac{2^p+2(-1)^p}{6}.
```

Indeed the three-character filter for zero sum gives $`(2^p+2(-1)^p)/3`$ tuples, and reversal has no fixed point. All $`2^{b_p}`$ supports are realizable. On $`n`$ labelled vertices and $`p`$ labelled ports, at most $`n^p(n+1)^{5n}`$ descriptions are needed for simple graphs of maximum degree five, by assigning port owners and listing up to five neighbours per vertex using a padding symbol. Summing this bound up to $`N`$ gives at most $`N^{p+1}(N+1)^{5N}`$ descriptions. If all supports had representatives of order at most $`N\le2^p`$, comparison of logarithms would give $`b_p\le(p+1+5N)(p+1)`$, whence $`N=\Omega(2^p/p)`$. For $`N>2^p`$ the lower bound holds directly. Conversely the construction gives $`O(p2^p)`$ vertices even for the largest supports.

Gluing a labelled exterior reverses its port signs, so positivity of the full contraction is preserved exactly. If the original support is unknown it can be obtained by finite enumeration; the size bound is on the replacement after its support has been determined. For example, at four ports choose the singleton projective pattern with the first two ports outward. Glue two copies after permuting the second copy to a different projective pattern. This yields a connected simple closed quintic graph with no three-flow. The pads can sit behind two- and three-edge cuts. Hence this replacement does not preserve four-edge connectivity, and it cannot be substituted directly in the minimum-counterexample argument. Extra restrictions on the boundary support of such a minimum must use hypotheses beyond simple quintic structure and connectivity. [Support and exterior gluing](TENSOR-SECTIONS.md#open-boundary-sections-and-gluing).
