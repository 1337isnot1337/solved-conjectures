# The parity rank of root matchings on a singly marked cut

Fix a proposed odd-exponent bank in a cubic graph. In the [singly marked cut criterion](THE-SINGLY-MARKED-CUT-OF-A-CUBIC-FIVE-FLOW.md#the-mark-orientations-and-one-parity-labelled-perfect-matching), its crossing graph $`D`$ is a pseudoforest. Each tree component needs one root matched to the root of a different tree by an ordinary edge. Let $`J`$ be this root multigraph, with edge labels $`\ell(e)`$ and target in the binary vector space $`W`$ of that criterion. Suppose $`J`$ has a reference perfect matching $`M_0`$. Write $`\ell(M)`$ for a sum of labels and translate all matching gains by $`\ell(M_0)`$, translating the target to $`y`$ as well. Define
```math
 L=\mathop{\mathrm{span}}_{\mathbb F_2}
        \{\ell(M)+\ell(M_0):M\text{ a perfect matching of }J\},
 \qquad r=\dim L.
```
If $`y\notin L`$ the cut cannot be realized. When $`r\le1`$ this is the only obstruction, since the attainable gains contain zero and span $`L`$.

For arbitrary $`r`$, at most $`r`$ matching components suffice to preserve the attainable gains for **all** targets at once. The remaining components may keep their reference matching. This preserves support; the number of matchings in a fiber can change. A physical calculation of the relevant rank and a sufficient condition for support on the entire affine space follow below.

## Computing the rank on physical crossing trees

Discard root edges lying in no perfect matching. The connected components $`J_i`$ of the remaining graph are independent: every global perfect matching is the union of one perfect matching in each $`J_i`$, and all such unions are possible. Each $`J_i`$ is matching covered. This includes a forced two-vertex component. Let $`F`$ be the physical forest consisting of the edges of the tree components of $`D`$, and $`H`$ be the graph of all allowed physical ordinary edges, before the crossing trees are contracted. Take the same vertex set in $`F,H`$ and $`F\cup H`$, allowing isolated vertices. Let $`P`$ be the multigraph on the components of $`H`$ formed by retaining the individual edges of $`F`$ and contracting $`H`$. Keep loops and parallel edges; an isolated vertex contributes no cycles. Write $`Z(P)`$ for its binary cycle space, with coordinates on the physical edges of $`F`$.

For an even edge set $`C`$ of the allowed root graph, the sum of its unprojected path labels is the unique set $`\lambda(C)\subseteq F`$ whose odd-degree physical vertices are the odd-degree vertices of the copies of $`C`$ in $`H`$. Indeed the reference-root contributions cancel at each tree, and a tree has a unique prescribed-parity edge set whenever its terminal count is even. Consequently
```math
                         \lambda(Z(J))=Z(P)
```
with $`J`$ here and below restricted to allowed edges. In one direction $`\lambda(C)`$ has even boundary count in each $`H`$ component. Conversely, given $`z\in Z(P)`$, use paths in each $`H`$ component to choose an ordinary edge set $`C`$ with physical boundary $`\partial z`$. At each crossing tree the number of its odd physical endpoints is even, so $`C\in Z(J)`$ and $`\lambda(C)=z`$. The kernel before projection consists precisely of the physical cycles in $`H`$. In particular
```math
                     \beta(P)=\beta(J)-\beta(H),
 \qquad \beta(X)=|E(X)|-|V(X)|+c(X).
```

Let $`Z_U`$ be the span of the cycle indicators of unicyclic crossing components and let $`B(G)`$ be the physical binary cut space. The rank visible after projecting *all* root cycles is
```math
 r_0=\beta(P)-
    \dim\bigl(Z(P)\cap(B(G)+Z_U)\bigr).
```
Every space here is specified by physical tree paths, vertex stars and cycle bases. Thus $`r_0`$ is computed by binary elimination without enumerating perfect matchings. An allowed edge can be recognized by finding a matching after fixing that edge.

The actual rank $`r`$ equals $`r_0`$ when every allowed component of $`J`$ is bipartite. More generally let $`b_i`$ count bricks in a tight-cut decomposition of $`J_i`$ and $`p_i`$ count those with underlying simple graph Petersen. Then
```math
       \max\{0,r_0-\textstyle\sum_i(b_i+p_i)\}\le r\le r_0 .
```
Indeed differences from $`M_0`$ span the alternating circuit space in each component. Every matching difference splits into disjoint alternating circuits and each reference-alternating circuit can itself be toggled. Lovász's binary matching-space theorem gives codimension $`b_i+p_i`$ for this space inside $`Z(J_i)`$. A linear map cannot increase the codimension of a projected subspace. The bipartite case has no brick. For a component with exactly one brick, which is not Petersen, the alternating space is exactly the even-cardinality subspace of $`Z(J_i)`$, since that subspace has codimension one and contains all the differences. These descriptions can be applied separately to each $`J_i`$. [Lovász's matching lattice](https://doi.org/10.1016/0095-8956(87)90021-9) and [the binary matching-space dimension, Theorems 1.1 and 2.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r9/pdf/).

When $`D`$ is a forest and every ordinary edge is allowed, $`P`$ is the contraction of all ordinary components. The physical cuts supported on $`F`$ are exactly the cuts of $`P`$. The rank $`r_0`$ then equals the rank of the ordinary dot product restricted to $`Z(P)`$: the lost space $`Z(P)\cap B(P)`$ is the binary bicycle space. From any cycle basis with rows $`C`$ one obtains $`r_0=\mathop{\mathrm{rk}}_{\mathbb F_2}(CC^{\mathsf T})`$. This distinguishes the rank relevant to matching choices from the dimension of the full physical cohomology.

## Representative components and simultaneous nonvanishing

Let $`A_i\subseteq L`$ be the gains attainable by changing the reference matching on $`J_i`$ alone. Each contains zero and the total support is the sumset $`\sum_i A_i`$. For a subspace $`U\subset L`$ define $`e(U)`$ to be the number of indices with $`A_i\not\subseteq U`$. The following condition guarantees every gain in $`L`$:
```math
                       e(U)\ge r-\dim U
                      \quad\text{for every proper }U\subset L.
```
The vector-matroid form of Rado's partial transversal theorem gives $`r`$ independent actual gains from distinct components under this condition. Indeed its minimum formula for the maximum independent transversal size is the minimum of $`\dim\mathop{\mathrm{span}}(\bigcup_{i\in I} A_i)+|\{j:j\notin I\}|`$ over index subsets $`I`$. This equals $`\min_U(\dim U+e(U))`$, using the span for one direction and taking all sets contained in $`U`$ for the other. The chosen components have a physical matching for each chosen gain and also their reference matching. Choosing independently between these two states realizes every binary combination. Eligibility of each component for the subspace test depends only on $`\mathop{\mathrm{span}}A_i`$. For bipartite components the preceding path calculation supplies all these spans and their intersections by linear algebra. [Rado's partial transversal formula](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Schrijver-41%3AMatIntersection.pdf#page=3).

This full-span criterion gives a multiplicity bound as well. Fix the selected set $`I`$ of $`r`$ components, pick two realizing matchings on each (one reference choice and one independent gain), and allow arbitrary matchings on all other components. Whatever their combined gain, exactly one choice of the $`r`$ binary switches achieves the target. Thus every gain in $`L`$ is achieved by at least $`\prod_{i\notin I}\#\mathrm{PM}(J_i)`$ global matchings. Multiplying by the constant count of cycle directions and high-bit lifts from the physical cut criterion gives the same uniform lower bound, with that factor, on each physical parity fiber.

The same argument proves the representative bound even if the condition fails. Induct on $`r`$, with no components needed at rank zero. If the condition holds retain the $`r`$ selected components. Otherwise choose a proper $`U`$ with $`e(U)<r-\dim U`$. Retain the $`e(U)`$ escaping components in full. The other factors have supports in $`U`$, and by induction at most $`\dim U`$ of them preserve their entire sumset. All components together therefore have the same sumset as a subfamily of at most $`r`$ components. This works for any finite subsets containing zero in a binary vector space. The bound is sharp for independent one-dimensional factors. When the target is in the affine span but absent, this proof supplies a proper subspace across which fewer than its codimension many independent components can move.

A second bound applies inside the retained components. Every attainable target has a witness using at most $`r`$ mutually vertex-disjoint alternating circuits of the root graph, even when it has only one matching-covered component. Start with a realizing matching and decompose its difference from $`M_0`$ into disjoint reference-alternating circuits. Delete any nonempty subcollection whose gains sum to zero. The remaining circuit gains are linearly independent and their union still has the required gain. This statement concerns the number of circuit changes. Their lengths can grow with graph order.

For fixed $`r`$, recording the supports of the representative components gives a finite abstract description of all achievable targets: at most $`r`$ factors, each a subset of a space with $`2^r`$ elements. If every $`A_i`$ spans at most one dimension, every $`A_i`$ equals its span and the target test is simply $`y\in L`$, with no bound on the number of components or on $`r`$. The physical rank tests above can certify this hypothesis without enumerating matching choices when the allowed components are bipartite.

## Facial changes and surface genus

Suppose the connected physical graph has a cellular embedding in a closed connected surface of Euler genus $`\gamma`$, allowing nonorientable surfaces. Let $`\partial^*z`$ record the binary intersection of an edge vector $`z`$ with the boundary walks of all faces, counting traversals with multiplicity. Cuts have zero facial evaluation. On $`\mathbb F_2^E/B(G)`$ the kernel of $`\partial^*`$ is the first cohomology of the surface, of dimension $`\gamma`$. Equivalently the face boundary span has dimension $`f-1`$ for $`f`$ faces, and Euler's formula gives the remaining dimension $`\gamma`$.

Let $`U`$ be the span of the unicyclic indicators modulo the physical cut space, of dimension $`q`$, and let $`q_f=\dim\partial^* U`$. Facial evaluation induces a map from $`W`$ after taking the quotient by $`\partial^* U`$ on its target. Its kernel has dimension $`\gamma-q+q_f`$, since $`q-q_f`$ of the topological directions were already removed by cycle reversals. If $`a`$ is the rank of the induced facial changes of all projected root cycles, then
```math
                         r\le r_0\le a+\gamma-q+q_f .
```
All quantities on the right use the embedding, crossing cycles and allowed-edge graph. Replacing all root cycles by actual matching differences gives the same upper bound for $`r`$ with their possibly smaller facial rank. Thus if all faces have invariant matching parity up to unicyclic reversals, at most $`\gamma`$ matching components need ever vary. On the sphere a reference matching alone then decides the prescribed cut. On the projective plane the affine-span test is exact because the residual rank is at most one. More generally, if all facial changes have representatives supported on the same $`k`$ face coordinates, at most $`k+\gamma`$ components suffice. The facial rank can grow in fixed genus; the hypothesis controls this additional contribution.

## Testing a fixed cut in bounded parity dimension

A standard Pfaffian evaluation also tests the support without enumerating matchings when the computed rank bound is small. Take $`L_0`$ to be the span of all projected root-cycle gains, of dimension $`r_0`$. Reject a translated target outside $`L_0`$. Apply a linear projection $`W\to L_0`$ that fixes $`L_0`$ to the individual edge labels. It preserves every matching gain relative to $`M_0`$. Choose coordinates in $`L_0`$ and assign a separate variable $`x_e`$ to each root edge. For each of the $`2^{r_0}`$ binary characters evaluate the Pfaffian of the skew Tutte matrix with edge weights $`x_e`$ times the character of the projected label, summing parallel edges. Fourier inversion, with the reference label shift, gives for each relative gain a signed polynomial. Its distinct perfect matchings give distinct squarefree monomials with unit coefficients. The polynomial is nonzero exactly for the attainable gains.

Specializing all $`x_e`$ independently and uniformly in an odd prime field of order $`p`$ gives a one-sided test. An unsupported target is never reported. The probability of missing at least one supported target is at most $`2^{r_0}|V(J)|/(2p)`$ by the polynomial identity bound and a union bound. Thus the number of Pfaffian evaluations is bounded by the parity rank, and their size is the root graph order. If the top coefficient for a target is nonzero at these numerical weights, expanding along one vertex and repeating recovers a matching: at least one incident edge leaves a nonzero shifted coefficient on the remaining vertices. This supplies a verifiable physical witness. The exact hafnian count in the original criterion does not require randomization.

These results do not bound $`r`$ uniformly on smallest five-flow counterexamples or prove that a particular cut has its target in the attainable support. The [exact checker](verify_root_matching_parity_rank.py) compares the physical rank formula with complete matching differences, and checks the all-target reduction for collections of binary gains.
