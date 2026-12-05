# No nonnegative symmetric edge-color tensor counts five-flows

Fix any girth threshold $`g`$. There is no finite alphabet and no symmetric, entrywise nonnegative real tensor $`A_{ijk}`$ for which every connected simple three-edge-connected cubic graph $`G`$ of girth at least $`g`$ satisfies

```math
      F_G(5)= \sum_{\gamma:E(G)\to [d]}
                  \prod_{v\in V(G)} A_{\gamma(e_v)\gamma(f_v)\gamma(h_v)} .
\tag{1}
```

Here $`e_v,f_v,h_v`$ are the three incident edges. An edge in (1) has one common label at its two ends, and the same symmetric tensor is used at every vertex. In the usual current count the two outward labels on an edge are negatives of one another. The obstruction also holds under cyclic four-edge connectivity, as a separate hypothesis. Cyclic connectivity above four, orientation-dependent gates and models that only test existence remain possible.

Edge-color models for group-valued flow weight enumerators also arise from the discrete Fourier transform. [Goodall, *Edge colouring models for the Tutte polynomial and related graph invariants*](https://arxiv.org/abs/0707.2297)

## Two transfers determined by the actual flow counts

Let $`V`$ be the sum-zero subspace of $`\mathbb R^5`$, and put $`u_a=e_a-\mathbf 1/5`$. Contracting the following Euclidean tensor along edges by the identity gives exactly $`F_G(5)`$.

```math
       T=\sqrt 5\sum_{a=1}^{5}u_a^{\otimes 3}.
\tag{2}
```

Indeed the additive-character expansion of vertex conservation gives $`5^{-n}`$ times a sum over vertex labels, with one factor $`5\mathbf1_{a=b}-1`$ per edge. Since $`G`$ is cubic, the factors $`\sqrt5`$ in (2) give the required $`5^{|E|-n}`$ when the edges use $`u_a\cdot u_b=\mathbf1_{a=b}-1/5`$. Also $`\sum_a u_a u_a^{\mathsf T}=I_V`$.

First assume that (1) holds on all connected loopless bridgeless cubic multigraphs. For any candidate let

```math
       M_{ij}=\sum_{k,l} A_{ikl}A_{jkl}.
\tag{3}
```

This is the two-ended transfer of two cubic vertices joined by two edges. For (2) it is $`3I_V`$, since the matrix with entries $`(u_a\cdot u_b)^2`$ is $`(3/5)I+\mathbf1\mathbf1^{\mathsf T}/25`$. Closing a cycle of $`r`$ such transfers gives a connected loopless bridgeless graph for $`r\ge2`$. The true counts at $`r=2,3,4`$ give $`\mathop{\mathrm{tr}} M^r=4\cdot3^r`$. Hence $`\mathop{\mathrm{tr}}(M^2(M-3I)^2)=0`$. Since $`M`$ is symmetric, its only eigenvalues are zero and three, and the second moment gives rank four.

The projection $`M/3`$ is entrywise nonnegative. On each nonzero connected block of its positive-entry support, the Perron eigenvalue one is simple and every other eigenvalue is zero. Thus it has an orthonormal image basis of four nonnegative vectors with disjoint supports. Since (3) is a Gram matrix, a vector orthogonal to its image annihilates the first tensor leg, and by symmetry every leg. Restricting $`A`$ to this basis preserves all contractions and all entries remain nonnegative. In this basis $`M=3I_4`$.

Set $`(A_s)_{ij}=A_{sij}`$ and $`L=\sum_s A_s\otimes A_s`$. The two strands of $`L`$ describe the sides of a ladder, and the summed index describes its rung. Its $`r`$th trace is the count on the ordinary $`r`$-prism. Closing with a transposition of the two strands gives the twisted prism. Both closures are connected, loopless and bridgeless for $`r\ge2`$, allowing parallel edges at $`r=2`$. The difference of their counts, divided by two, is the $`r`$th trace of $`L`$ restricted to the alternating square, since $`L`$ commutes with interchange of the two factors.

For the physical tensor (2), acting on real four-dimensional matrices, the same transfer is

```math
             L(Z)=5\sum_a(u_a^{\mathsf T}Zu_a)u_a u_a^{\mathsf T}-Z.
\tag{4}
```

This follows by expanding $`\sum_s T_s ZT_s`$, using $`u_a\cdot u_b=\mathbf1_{a=b}-1/5`$ for the summed rung and $`\sum_a u_a u_a^{\mathsf T}=I_V`$ on both sides of $`Z`$. On the alternating square all the scalars $`u_a^{\mathsf T}Zu_a`$ vanish. The three difference traces for $`r=2,3,4`$ are therefore $`6(-1)^r`$. For the candidate restriction $`L_-`$ this gives $`\mathop{\mathrm{tr}}(L_-^2(L_-+I)^2)=0`$. It is symmetric and has dimension six, and the second moment is six. Thus $`L_-=-I`$.

Take the diagonal entry at the normalized alternating tensor on two different colors $`i,j`$. This gives

```math
       -1=\sum_s \bigl(A_{sii}A_{sjj}-A_{sij}^2\bigr).
\tag{5}
```

All entries of $`A`$ are nonnegative, so $`\sum_s A_{sij}^2\ge1`$ for each $`i\ne j`$. The three other labels at a fixed $`i`$ exhaust the budget $`M_{ii}=3`$ in (3). Hence $`A_{sii}=0`$ for every $`s,i`$. Only triples of distinct labels remain. Any two distinct three-element subsets of four labels share a pair. If both triples had positive weight, their shared pair would contribute positively to an off-diagonal entry of $`M`$, contradicting $`M=3I_4`$. A single triple cannot involve all four labels, which contradicts the positive fourth diagonal entry.

## Cyclic four-edge connectivity

The same impossibility holds on all connected simple cyclically four-edge-connected cubic graphs. Here the ordinary prisms of length at least four are already in the class. If both rail cycles split, their internal boundaries cost four edges. If just one splits at width at most three, at most one rung crosses, so only a single site can differ from the constant rail. Two constant rails on opposite sides cost at least four.

Suppose a nonnegative tensor counts this class. The ordinary prisms of lengths four through ten give the corresponding power traces of $`L`$. In (4) the five vectors $`u_a u_a^{\mathsf T}`$ have Gram matrix $`(3/5)I+\mathbf1\mathbf1^{\mathsf T}/25`$. The physical spectrum is $`3`$ once at $`I_V`$, $`2`$ four times and $`-1`$ eleven times. Consequently the candidate satisfies

```math
         \mathop{\mathrm{tr}}\bigl(L^4(L-3I)^2(L-2I)^2(L+I)^2\bigr)=0 .
```

Every summand over its real eigenvalues is nonnegative. The only possible eigenvalues are therefore $`0,3,2,-1`$ and the traces of powers four through six determine the three nonzero multiplicities by a Vandermonde system. It follows that $`3^{-k}L^k`$ converges to the projection onto a single unit matrix $`W`$, with the Frobenius inner product on matrices.

The candidate $`L`$ is entrywise nonnegative and commutes with transposition. Its simple top eigenspace therefore has an entrywise nonnegative symmetric $`W`$ (choose a nonnegative Perron vector, add its transpose and normalize). Also $`L`$ maps positive semidefinite matrices to positive semidefinite matrices by its Kraus formula $`Z\mapsto\sum_s A_s Z A_s`$. The projection of $`I`$ on $`W`$ is nonzero. Otherwise $`3^{-k}L^k(I)`$ would tend to zero, and applying the positive maps $`3^{-k}L^k`$ to $`-CI\preceq W\preceq CI`$ for large $`C`$ would force $`W=0`$.

In fact $`W`$ has a factorization $`BB^{\mathsf T}`$ with $`B`$ entrywise nonnegative. Matrices of this form constitute a closed cone: those of trace one are the convex hull of the compact set of $`bb^{\mathsf T}`$ with $`b\ge0`$ and $`\|b\|=1`$. The cone contains $`I`$ and is preserved by $`L`$ since all the $`A_s`$ are nonnegative. The limit of $`3^{-k}L^k(I)`$ is a positive multiple of $`W`$. For the physical tensor the normalized limiting matrix is $`I_V/2`$.

Now take any connected loopless bridgeless cubic multigraph $`G`$. Create two sites $`v,v'`$ for each original vertex. For each old edge $`uv`$ insert its own $`k`$-rung ladder with rail endpoints $`u,u'`$ and $`v,v'`$. Distinct ladders share only original endpoint sites. This produces a simple cubic graph even when $`G`$ has parallel edges. It is cyclically four-edge-connected for $`k\ge4`$, as follows.

* If a cut of width at most three separates $`v,v'`$, each of their three disjoint rail paths requires one crossing. All the other edges retain the same bank at both ends. The old graph $`G-v`$ is connected: if it were disconnected, bridgelessness would require at least two incidences to each component. All other site pairs and their rails are therefore on one bank. The rungs force all internal sites of the three $`v`$ rails onto that bank too, leaving a singleton.
* Otherwise assign to each old site the bank of its two copies. An old edge whose endpoints have opposite banks costs at least two crossings within its ladder. Indeed the rails have same-bank ends and hence even cut counts. If both rail counts are zero, all $`k`$ rungs cross. A nonconstant assignment crosses at least two old edges by bridgelessness. Therefore all old endpoint sites are on the same bank. Any cycle in the opposite bank would lie inside a single ladder and use vertices on both rails. Each used rail would cross at least twice between its exterior endpoints, again costing four.

Divide the enlarged counts by $`3^{k|E(G)|}`$ and pass to the limit. Each ladder decouples into one copy of $`W`$ at each of its two ends. The enlarged count therefore tends after normalization to the square of the contraction on $`G`$ with edge matrix $`W`$. The physical limit is $`2^{-2|E(G)|}F_G(5)^2`$. Both contractions are nonnegative, so with edge matrix $`2W`$ the candidate reproduces $`F_G(5)`$. Folding an entrywise nonnegative factor of $`2W`$ into each incident vertex gives a finite symmetric nonnegative model with equality wires on every connected loopless bridgeless cubic multigraph. The first part excludes exactly this.

There is a finite certificate independent of the proposed alphabet size. In the spectrum just determined the orthogonal projector onto the top eigenspace is exactly

```math
            P=\frac{L^4(L-2I)(L+I)}{324}
              =\frac{L^6-L^5-2L^4}{324}.
```

For each calibration multigraph in the first part, insert this projector on every old edge of the doubled construction. Expanding by multilinearity requires only ladders of lengths four, five or six, chosen independently on the edges. All enlarged graphs are cyclically four-edge-connected by the cut argument. Agreement on just these graphs and the seven ordinary prisms would give agreement on the projector contraction and hence the excluded nonnegative model on the original calibration graphs. These multigraphs have at most eight sites and twelve edges, so each enlarged graph has at most $`2\cdot8+2\cdot6\cdot12=160`$ sites.

The ladders contain cyclic four-edge cuts. This last argument leaves the higher cyclic connectivity required of the smallest hypothetical counterexample as an additional source of information.

## Three-edge connectivity and prescribed girth

Choose a finite connected bipartite cubic graph $`H`$ of girth at least $`g`$. One construction starts at the cube and repeatedly takes the finite connected cover defined by the kernel of the mod-two homology map on the fundamental group. A closed nonbacktracking walk of length at most the old girth can only be a shortest circuit. Such a circuit has nonzero mod-two homology and does not close in this cover. The covers stay bipartite and cubic. By decomposition into three perfect matchings they are bridgeless. Each has a five-flow by directing its matching edges from one bipartition class to the other with current two and directing all other edges oppositely with current one.

Choose $`H`$ vertex-transitive: all automorphisms of the cube lift at each characteristic homology cover, and the deck group acts transitively on a fiber. A connected simple vertex-transitive cubic graph is three-edge-connected. Indeed, if its minimum cut had width at most two, a minimum-size bank among all minimum cuts would have at least three sites. Its different translates are disjoint by intersection/union uncrossing (it has at most half the sites). They form a partition preserved by the automorphism group, so every site of a bank has the same positive number of neighbors outside. This forces width at least three.

Delete a vertex of $`H`$ to obtain a three-port fragment. Its physical tensor is a scalar multiple of (2). Indeed the space of $`S_5`$-invariant trilinear tensors on $`V`$ has dimension one. Extend by projection to $`\mathbb R^5`$ and write the invariant entries as a combination of indicators requiring equality within each block of a partition, allowing equality between different blocks. These span the invariant functions by inclusion–exclusion. Upon restriction to three sum-zero vectors every term with a singleton block vanishes. Only the all-equal tensor survives. Closing with (2) gives $`F_H(5)>0`$, so the scalar is positive.

Inflate each site of each simple cyclically four-edge-connected calibration graph by this same three-port fragment. Three-edge connectivity is preserved at each replacement. To see this, in a cut of width at most two, restoring the removed vertex in a nonconstant side by the majority of its three port labels costs at most one. If both constituent sides are nonconstant they would each already cost at least two internal edges, impossible. If one side is constant, contraction back to its vertex gives the same width in the other three-edge-connected graph. Each new cycle either remains in a fragment or passes between two distinct ports, which in the punctured graph are at least $`g-2`$ apart, together with at least two joining edges. The resulting graphs are simple, three-edge-connected and have girth at least $`g`$.

Average independently over all permutations of the three attachments at each old vertex. In the physical model this is already one symmetric scalar multiple of (2). In a proposed uniform nonnegative model the average gives a symmetric nonnegative tensor. Dividing by the positive scalar would reproduce every calibration count, contrary to the preceding finite certificate. The interfaces here have size three, so this high-girth strengthening and the cyclic-four conclusion have distinct hypotheses.

This restriction complements the [signed expansion by Klein flows](COUNTING-FIVE-FLOWS-FROM-THE-ZERO-STARS-OF-KLEIN-FLOWS.md). The [exact verifier](verify_klein_zero_star_transform.py) computes the prism and double-edge transfer counts by edge-subset inclusion–exclusion.
