# The flow count on double covers and dense negative even subgraphs

Let $`G`$ be a connected simple quintic graph of order $`n`$ and girth $`g`$. Connected nonempty even subgraphs will be counted on their used vertices. For such a subgraph $`P`$, write $`a(P),b(P)`$ for its numbers of degree-two and degree-four vertices, $`s=a+b`$ for its order and $`\ell=a+2b`$ for its size. Put $`w(P)=(-1/5)^a(-3/5)^b`$. The following consequences of the [exact binary cycle sum](BINARY-CYCLE-SUMS-AND-ORDER-THREE-SYMMETRIES-OF-THE-GLOBAL-FLOW-COUNT.md) apply to arbitrary base graphs of the stated girth.

- To force an actual ordinary three-flow, it suffices to control the total negative weight through each vertex. At sufficiently large girth a failed graph must have, through some single vertex, constant aggregate exponentially weighted mass of **odd-order** connected even subgraphs with more than a quarter of their vertices of degree four. Every such subgraph has order at least $`(3/2)^{\lfloor(g-1)/2\rfloor}`$.
- Over all binary signatures the normalized second moment of the count is at most $`\exp(n(2/25+o(1))^g)`$, with $`o(1)\to0`$ uniformly as $`g\to\infty`$. In particular for $`g\ge(1+\varepsilon)\log_{25/2}n`$ and fixed $`\varepsilon>0`$, all but a vanishing fraction of the connected double covers have at least $`(1-o(1))(5/2^{3/2})^n`$ actual three-flows.
- At sufficiently large girth every prescription of $`k`$ independent cycle signatures occurs among the incidence markings whenever $`2^k-1<5^g`$. This statement has no order requirement.

## Controlling only the negative weights

Let $`\mu=(5/2^{3/2})^n`$. The cycle sum gives $`F_G(3)/\mu`$ as the sum over collections of vertex-disjoint connected even subgraphs of the product of their activities $`w(P)`$. Suppose for some $`\lambda>0`$ that
```math
   \sum_{P\ni v,\ w(P)<0}
      |w(P)|e^{\lambda(s(P)-1)}\le 1-e^{-\lambda}
                   \qquad (v\in V(G)).
```
Then $`F_G(3)\ge \mu e^{-\lambda n}>0`$. To prove this, write $`Z_-(U)`$ for the same sum allowing only negative activities and only subgraphs contained in $`U`$. Induction gives $`Z_-(U)\ge e^{-\lambda}Z_-(U\setminus\{v\})>0`$. Indeed the collections using $`v`$ pick one $`P\ni v`$ and contribute $`w(P)Z_-(U\setminus V(P))`$. The inductive inequalities give $`Z_-(U\setminus V(P))\le e^{\lambda(s(P)-1)}Z_-(U\setminus\{v\})`$, and the hypothesis gives the claimed lower bound. Now expand over the choices of disjoint positive-activity subgraphs. Every such term has a positive factor times $`Z_-`$ on the remaining vertices, and the empty choice alone gives $`e^{-\lambda n}`$.

## Counting physical Euler tours through an edge

Fix an oriented first edge and a length $`\ell`$. Extend this edge as a random trail, choosing uniformly among unused incident edges and stopping if no edge is available. For every connected even support $`P`$ containing that edge, pair the incident edges in one of three ways at each of its $`b`$ degree-four vertices. With the unique pairing elsewhere, this gives a partition into closed trails. Each trail contains a cycle, so there are at most $`\ell/g`$ trails. When several occur, two of them meet at a degree-four vertex by connectivity; changing its pairing joins them. Every pairing system is therefore within $`\lfloor\ell/g\rfloor`$ switches of a single-tour system. A ball of that radius has at most
```math
 \sum_{j\le\ell/g}\binom bj2^j
   \le e^{\eta_g\ell},\qquad
 \eta_g=H(1/g)+(\log2)/g=O((\log g)/g),
```
where $`H(x)=-x\log x-(1-x)\log(1-x)`$ and the sum is over nonnegative $`j`$. There are thus at least $`3^be^{-\eta_g\ell}`$ single-tour systems. Each gives a different trail starting with the specified oriented edge, with probability at least $`4^{-a}8^{-b}`$. A first visit allows four further edges and a second visit allows two. At the initial vertex its first departure was fixed, and it has at most three possibilities if a further departure is needed. Events for different supports or single-tour systems of this fixed length are disjoint. Consequently
```math
       \sum_{P\ni e,\ |E(P)|=\ell}4^{-a}(3/8)^b\le e^{\eta_g\ell}.
```

For the unsigned count take $`\lambda=1/40`$. The ratio of $`|w(P)|e^{\lambda(s-1)}`$ to the summand in this bound is at most $`e^{\lambda s}(4/5)^s2^b`$. When $`b\le s/4`$, its base per vertex is at most $`e^{1/40}(4/5)2^{1/4}<1`$. Since $`s\le\ell\le2s`$, summation over $`\ell\ge g`$ shows that all these activities together contribute $`o(1)`$ at each initial edge, uniformly in $`n`$. The same holds at each vertex by summing over its five edges.

It follows that for sufficiently large $`g`$ any failure of the ordinary three-flow has a vertex where
```math
 \sum_{\substack{P\ni v,\ s(P)\ {\rm odd}\\ b(P)>s(P)/4}}
       |w(P)|e^{(s(P)-1)/40}>\tfrac12(1-e^{-1/40}).
```
Here odd order is exactly the negative sign. These supports have average degree $`2+2b/s>5/2`$. The irregular Moore bound gives $`s\ge (3/2)^{\lfloor(g-1)/2\rfloor}`$. Since each individual weighted term is at most $`((3/5)e^{1/40})^s`$, the displayed sum requires at least $`\tfrac12(1-e^{-1/40})(5e^{-1/40}/3)^{(3/2)^{\lfloor(g-1)/2\rfloor}}`$ distinct supports through that vertex. [Alon, Hoory and Linial, *The Moore bound for irregular graphs*](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf).

## The second moment and the gain from closing a trail

A binary signature reverses the endpoint compatibility rule on specified edges. Signatures modulo cuts form the group dual to the binary cycle space. Equivalently a signature $`\tau`$ gives the two-sheeted cover in which a lifted edge changes sheets precisely when its signature is one; adding a cut relabels the sheets at vertices. Covers are counted up to isomorphism over the fixed base, with the uniform distribution on signature classes. The signature count $`F_\tau`$ is the number of ordinary ternary flows there that change sign under the deck involution. In equivariant reference directions an assignment on the first sheet determines opposite currents on its deck translates. At a twisted edge the two endpoint currents, read at their chosen first-sheet vertices, now have the same outward sign. The local one-exceptional-incidence rule at each vertex still holds. The trivial signature gives $`F_G(3)`$.

The [character formula](BINARY-CYCLE-SUMS-AND-ORDER-THREE-SYMMETRIES-OF-THE-GLOBAL-FLOW-COUNT.md#the-binary-character-calculation) for $`F_\tau/\mu`$ has coefficient $`(-1/5)^{v_2}(-3/5)^{v_4}`$ at each even subgraph $`Y`$, with its usual pairing character $`(-1)^{|\tau\cap Y|}`$. The mean is one. By orthogonality, the normalized second moment is the sum over all even subgraphs of $`25^{-v_2}(9/25)^{v_4}`$. Dropping disjointness between components bounds this moment by $`\exp(\sum_P|w(P)|^2)`$.

For each fixed initial edge the sum of squared activities of connected supports containing it is at most $`(2/25+o(1))^g`$. To see this divide its terms by the trail weights $`4^{-a}(3/8)^b`$. The ratio is $`(4/25)^a(24/25)^b\le(24/25)^{\ell/2}`$. For $`\ell>g^2`$, the trail estimate therefore gives a total at most $`O(q^{g^2})`$ for one absolute $`q<1`$ and all sufficiently large $`g`$.

For $`g\le\ell\le g^2`$, the irregular Moore bound applied to the support gives $`(1+2b/s)^{\lfloor(g-1)/2\rfloor}\le s\le g^2`$, so $`b\le h_g\ell`$ for some $`h_g=O((\log g)/g)`$. Put $`j=\lfloor(g-1)/2\rfloor`$. After revealing the first $`\ell-j`$ edges of a successful tour, there is at most one possible $`j`$-edge continuation back to its starting vertex. Such a trail segment is a simple path by girth, and two distinct paths of that length with the same ends would contain a cycle of length at most $`2j<g`$. On any successful continuation there are four choices on each first arrival and two on a second arrival, with the one possible return to the initial vertex allowing three. Its conditional probability is at most $`4^{-j}2^{h_g\ell+1}`$, since at most $`b`$ used vertices can require a second departure. If the unique path would fail the support conditions, the conditional probability of success is zero. This improves the right-hand side of the tour estimate by a factor $`4^{-j}2^{h_g\ell+1}`$ on this length range.

The activity ratio here is $`(4/25)^\ell((24/25)/(4/25)^2)^b`$. Combining the last two estimates and summing the geometric bound from $`\ell=g`$ gives $`4^{-j}(4/25+o(1))^g=(2/25+o(1))^g`$, as asserted. Summing over all edges and absorbing constant factors into the base yields the stated second moment. For arbitrary $`g\to\infty`$, Cauchy–Schwarz already gives a fraction at least $`\tfrac14\exp(-n(2/25+o(1))^g)`$ of classes with $`F_\tau\ge\mu/2`$. Under the stronger girth/order hypothesis the variance is $`o(1)`$, and Chebyshev's inequality gives the claimed concentration. Every nontrivial class gives a connected cover. Concentration across classes alone does not control the single trivial class.

## Prescribing cycle signatures

For sufficiently large $`g`$, the largest absolute value of a nonconstant Fourier coefficient is exactly $`5^{-g}`$. A shortest cycle attains it. A connected even support with a degree-four vertex has at least $`2g`$ edges: split a closed Euler tour at such a repeated vertex into two nonempty closed trails. If $`\ell\le g^2`$, the Moore bound above yields $`|w(P)|=5^{-\ell}15^b\le(1/5+o(1))^\ell<5^{-g}`$ at these lengths. For $`\ell>g^2`$, use $`|w(P)|\le(3/5)^{\ell/2}`$. Disconnected supports multiply their component coefficients.

Uniform independent choices of the marked incidence at each vertex induce the signature distribution with probabilities proportional to $`F_\tau`$: each compatible marking yields exactly two opposite flows. Prescribing its pairings with $`k`$ independent binary cycles fixes an affine class of codimension $`k`$. Averaging the Fourier expansion on that class leaves only the $`2^k`$ characters in the span of the prescriptions. Therefore the probability of **every** such prescription differs from $`2^{-k}`$ by at most $`2^{-k}(2^k-1)5^{-g}`$. Positivity follows in the asserted range without assuming anything about the other signatures.

[The exact verifier](verify_cycle_signature_flow_counts.py) enumerates incidence markings, independent signed currents and physical Euler circuits on three quintic graphs. It compares every Fourier coefficient and checks the covering-ball inequality for each connected even support.
