# Pairing ternary minorities on prescribed double covers

Every prescribed connected double cover of a simple four-edge-connected quintic graph has connected four-sheet refinements carrying two nowhere-zero three-flows. They change sign under distinct characters of the deck group. Above each base vertex their minority incidences use distinct physical labels. If the base has order $`n`$ and girth $`g`$, there are at least $`2^{n-\lfloor 2n/g\rfloor}-1`$ such refinements up to equivalence over the labeled base. Every refinement constructed here is four-edge-connected. One may also protect the outgoing incidence of any directed two-factor at every site, keeping it out of both minorities.

A separate criterion gives a flow on a **specified** elementary abelian cover. It suffices that its remaining binary cycle tests have at most $`|X|`$ independent members supported on each induced subgraph $`G[X]`$. Every cover missing at most the degree-four Moore bound in homology dimensions meets this criterion.

The construction determines the exact two-copy support even with arbitrary single forbidden incidences. The [two-wire test on a deficient bisection](TWO-BOUNDARY-WIRES-THAT-REPAIR-A-DEFICIENT-BISECTION.md) seeks one flow downstairs. Here the two supported signings are selected together on the entire physical graph.

## The exact support of two choices

Let $`G`$ be a connected loopless quintic multigraph with $`n`$ vertices, $`m=5n/2`$ labeled edges and binary signature space $`Q=\mathbb F_2^{E(G)}/\mathrm{cut}(G)`$. A ternary unit orientation has four equal outward signs and one opposite sign at every vertex. Choose one incidence per vertex as minority. For an edge $`uv`$, let $`p_{uv}`$ be the sum modulo two of its two selection indicators. Writing the local majority signs as bits $`s_v`$, the two outward bits differ by $`s_u+s_v+p_{uv}`$. Thus the signature of this choice is $`[1+p]\in Q`$, the edge mismatch relative to an ordinary orientation. The signature zero gives precisely ordinary three-flows after choosing the majority signs. At each vertex independently allow all five incidences or forbid one specified incidence. Let $`S\subseteq Q`$ be the resulting signature support.

Split every vertex with a forbidden incidence into a degree-four vertex on its allowed incidences and a leaf on the forbidden one. Keep unrestricted vertices intact. Let $`C_1,\ldots,C_h`$ be the edge sets of the components of this split graph having only degree-four vertices. They are disjoint even subgraphs of the original graph, so dot product with each $`C_i`$ is well defined on $`Q`$. Then
```math
 S+S=\mathrm{span}(S+S)
 =\{t\in Q:\langle t,C_i\rangle=0\ (1\le i\le h)\}.                 \tag{DC1}
```

Every choice uses exactly one incidence at each vertex of a closed component. Consequently the difference of two signature representatives has even sum on its edges. The $`h`$ equations are independent since the nonempty even edge sets are disjoint.

For sufficiency choose an edge-bit representative of $`t`$. Assign a bit to each end of each edge so that their sum is the chosen bit on that edge. Require the bits to split equally at each degree-four vertex and as equally as possible at each odd vertex of the split graph. In a component with odd vertices, attach a temporary hub by one edge to each odd vertex. An Euler circuit cut at its visits to the hub partitions the original edges into open trails with precisely one unpaired end at each odd vertex. Assign either starting bit to each trail, propagate the prescribed sum across each edge and opposite bits across each internal transition. This balances all paired incidences. In an all-even component use one Euler circuit. Its length is twice its number of vertices, so the alternating-transition rule closes exactly when the sum of the prescribed edge bits is even, as in (DC1).

On restoring a forbidden singleton to its four-site, the minority two among the resulting five bits are both allowed. At an unrestricted site the minority side also has size two. Give its two labels to the two selections in either order, independently at each site. Their incidence indicators sum to the original bits up to complementing whole vertices, hence their signatures sum to $`t`$. In particular the two selections can differ at every vertex. For a directed spanning two-factor, forbid the outgoing factor incidence at each site. Every four-site touches a leaf along its incoming factor edge, so $`h=0`$. Every four-edge-connected quintic graph has such a factor: the uniform edge vector $`1/5`$ belongs to the perfect matching polytope since each odd cut has odd width at least five. Removing a perfect matching leaves a four-regular graph, which decomposes into two-factors. [Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*](https://doi.org/10.6028/jres.069B.013).

## How many common signatures are realized?

For the two labels just selected at each site, split that site into its pair and its complementary triple, independently of the previous splitting. Let $`J`$ denote this physical graph with $`2n`$ vertices, $`m`$ edges and $`c`$ components. Swapping the two labels at a site adds the class of their two-edge indicator to both signatures. All swaps commute. They produce an affine subspace in $`S\cap(t+S)`$ of dimension
```math
                    d=n+1-c\ \ge\ n+1-\lfloor 2n/g\rfloor .            \tag{DC2}
```

Indeed the dual of $`Q`$ is the binary cycle space of $`G`$. An even edge set kills all swap vectors exactly when it uses both or neither of the paired edges at every site. The other three incidences then also have even parity. Thus the annihilator is exactly the cycle space of $`J`$, of dimension $`m-2n+c`$. Subtract from $`m-n+1`$. Every component of $`J`$ contains a cycle because it has minimum degree two. Such a cycle projects to an edge-nonrepeating closed walk of $`G`$ and has length at least $`g`$, with parallel edges counted as a cycle of length two. Across all components there are $`2n`$ vertices. Both signatures remain realized by disjoint local selections throughout the flat.

## Ordinary flows upstairs and the cut bound

For a signature $`a`$, join the lift of $`u`$ in sheet $`i`$ to the lift of $`v`$ in sheet $`i+a_{uv}`$ for every edge $`uv`$. Vertex switches merely relabel the two sheets. If $`a\in S`$, select majority bits giving mismatch exactly $`a`$. Negate all outward signs on the second sheet. The ends of every lifted edge now have opposite signs and every lifted vertex has ternary sum zero. Conversely a nowhere-zero flow changing sign under the sheet interchange gives exactly such a signing downstairs. The double cover is connected precisely when $`a\ne0`$, by testing the voltages of the fundamental cycles of a spanning tree. The same construction with voltages in $`\mathbb F_2^k`$ is connected precisely when the $`k`$ coordinate classes in $`Q`$ are independent. Changing their basis gives an equivalent covering over $`G`$; conversely closed-walk lifting recovers their common kernel and hence their span. [Malnič, Marušič and Potočnik, *Elementary abelian covers of graphs*](https://doi.org/10.1023/B:JACO.0000047294.42633.25).

Let $`t\ne0`$ satisfy (DC1). For each $`a`$ in the flat (DC2), both $`a`$ and $`a+t`$ give full flows. Remove $`0,t`$ if present. The plane spanned by $`a,t`$ defines a connected Klein-four cover over the prescribed double cover $`t`$. Pull back the two flows from its quotients $`a,a+t`$. They transform under distinct nontrivial characters and retain different minority labels at every site. A plane containing $`t`$ accounts for at most two choices of $`a`$. This gives at least $`2^{d-1}-1`$ distinct planes and thus the claimed number of refinements. Their flows do not establish a flow invariant under the full deck group, which is the remaining descent needed on $`G`$.

More generally, for any connected regular elementary abelian cover with deck group $`\mathbb F_2^k`$, $`k\ge1`$, over a connected graph of edge-connectivity $`\lambda`$,
```math
                \lambda(\widetilde G)\ge\min\{\lambda,2k\}.             \tag{DC3}
```

To prove it, intersect a nontrivial shore with the fiber at each base vertex. An edge between fibers of different shore cardinalities contributes at least their difference in absolute value. If the cardinalities are nonconstant, one nontrivial threshold shore in the base already costs at least $`\lambda`$. Otherwise the sizes are constant and strictly between zero and $`2^k`$. Call a base edge defective if its voltage fails to transport one local subset to the other. Each such edge contributes at least two crossings. If the full width is below $`\lambda`$, removing the $`j`$ defective edges leaves the base connected. There is at least one defective edge since the cover is connected. A spanning tree of the remaining base also spans the original. Deleting $`j`$ fundamental cycle generators reduces the rank of their voltage span by at most $`j`$. Thus the remaining monodromy subgroup has size at least $`2^{\max(0,k-j)}`$. The local subsets are invariant under that subgroup and, since the group is abelian, their transports are unions of cosets of the same subgroup. Equal-size unequal unions differ in at least two cosets. The full cut therefore has width at least $`2j\,2^{\max(0,k-j)}\ge2k`$, as claimed.

## A flow on a specified elementary abelian cover

Allow all five incidences at each site. Let $`W\le Q`$ denote the span of the independent voltage coordinates of a given connected elementary abelian cover, with the zero space allowed for the base graph itself. Write $`T=W^\perp`$ in the even edge space and $`h=\dim T`$. A signature in $`W`$ supplies an ordinary three-flow on this particular cover: a nonzero signature pulls back from its double quotient, and the zero signature pulls back from the base.

There is a sufficient condition that refers directly to physical induced subgraphs:
```math
         \dim\big(T\cap Z_1(G[X];\mathbb F_2)\big)\le |X|
                     \qquad(X\subseteq V(G)).                           \tag{DC4}
```

In fact (DC4) is equivalent to the existence of $`h`$ independent minority switches in $`Q/W`$ at distinct sites. For a site $`v`$ take as candidate vectors the images of all two-edge indicators at $`v`$. The annihilator in $`T`$ of all candidates outside $`X`$ consists of even edge sets taking one common bit on all five incidences of each outside vertex. Since five is odd, that bit must be zero. This gives exactly the space on the left of (DC4). Thus the outside candidates have rank $`h-\dim(T\cap Z_1(G[X]))`$. The independent transversal rank formula gives $`h`$ representatives if and only if this rank plus $`|X|`$ is at least $`h`$ for every $`X`$. Equivalently, when $`h\le n`$, adjoin $`n-h`$ independent dummy vectors in new dimensions as choices at every vertex and apply the full independent transversal theorem. If $`h>n`$, (DC4) already fails at the entire vertex set. [Independent representatives and a direct proof of the rank inequalities](LAYER-REPAIR-BY-PHYSICAL-MINORITY-SWITCHES.md).

For each selected candidate use either of its two physical incidences as minority; choose one arbitrary minority at the other sites. Independent binary switches now fill the entire $`Q/W`$. In particular the zero coset is realized, giving the claimed flow. More generally every prescribed coset is reached by at least $`5^{n-h}`$ literal choices: first choose at each of the $`n-h`$ other sites, then use the unique combination of the independent switches. This counts actual minority selections downstairs and does not require a new cover for each selection.

If (DC4) fails, some $`X`$ has $`|X|<h`$ and induced cycle rank greater than $`|X|`$. A connected component $`D`$ of this induced subgraph has cycle rank greater than its order, hence $`|E(D)|\ge2|V(D)|`$. In a simple graph of girth $`g`$ the irregular Moore bound at average degree four gives $`|V(D)|\ge M(4,g)`$, where
```math
    M(4,2r)=2\sum_{i=0}^{r-1}3^i,\qquad
    M(4,2r+1)=1+4\sum_{i=0}^{r-1}3^i .
```

One can first iteratively remove vertices of degree at most two while retaining a nonempty subgraph of average degree at least four. Consequently **every** specified elementary abelian cover with $`h\le M(4,g)`$ has an ordinary three-flow. This is a sufficient bound; the independent-switch criterion need not be necessary for a flow. The full set of cycle tests of a quintic base graph has dimension $`3n/2+1`$, so this criterion alone cannot certify descent to the base. [Alon, Hoory and Linial, *The Moore bound for irregular graphs*](https://doi.org/10.1007/S003730200002).

The [finite verifier](verify_paired_minority_signatures.py) compares literal minority choices with (DC1), constructs the affine flats and reconstructs the two flows on a Klein-four cover. It tests (DC3) directly on covers with parallel edges and compares (DC4) with all physical minority assignments on sixty specified quotients.
