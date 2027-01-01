# Uniform-fiber equitable quotients: exact reconstruction for trees and unicyclic components

1 January 2027. Research checkpoint for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This replaces a small-contrast sufficient condition by its exact local quotient characterization and extends reconstruction of named equitable quotients to arbitrary cell sizes, rooted uniform-fiber trees, and decorated cycles. It includes a spectral inversion theorem needing no weighted-pattern budget once the quotient is known. No general resolution, independent review, formal verification, or priority claim.

## 1. Input and terminology

Assume the ordinary vertex deck determines a named equitable partition: its class sizes $m_C$ and the quotient entries $b_{CD}=|N(v)\cap D|$ for every $v\in C$. In particular, all deck mates have this same partition data. It can be certified, for example, by the weighted profile algebra in [ORDINARY-WEIGHTED-PROFILE-ALGEBRA.md](ORDINARY-WEIGHTED-PROFILE-ALGEBRA.md). The earlier [equitable response-pair note](EQUITABLE-PAIR-CLASSES-SIGNED-CYCLE-RECONSTRUCTION.md) also gives a weighted edge/variance test for an equitable full-walk-class partition when twice its number of classes is at most the graph order. No general claim that the full walk partition is equitable is required.

Let $H$ be the simple graph on the named classes with an edge $CD$ precisely when the cross-class adjacency block is neither empty nor complete; call these the mixed edges. Internal class blocks are separately specified by their quotient diagonal. Between different connected components of $H$ all cross blocks are saturated (empty or complete), so their individual labels can be assembled independently. This is a graph on classes and need not be a component graph of the original graph.

## 2. Exact characterization of small contrast

Call an equitable class $C$ small contrast if every distinct pair $a,b\in C$ differs in adjacency to at most two vertices outside $\{a,b\}$. Equivalently the variance quantity in [the previous switching note](ORDINARY-EQUITABLE-CONTRAST-SWITCHING.md) is at most one. A singleton satisfies this vacuously.

**Proposition.** For a nonsingleton class, small contrast holds exactly under one of the following quotient-local conditions:

1. $C$ is isolated in $H$, and its internal regular graph is empty, complete, a perfect matching, the complement of a perfect matching, or a five-cycle.
2. $C$ has exactly one mixed neighbor $D$ in $H$, its internal block is empty or complete, and $b_{CD}=1$ or $b_{CD}=m_D-1$.

Here the first condition is recognizable just from class size and degree, since each listed regular graph is uniquely determined by its order and degree.

Proof. First suppose some cross block $CD$ is mixed. Its rows cannot all be identical, since equitability on $D$ would then require every column to be either identically zero or identically one with the same column sum. For two vertices of $C$ with different row sets in $D$, equal row degree forces at least two differences in $D$, so small contrast forbids every additional difference elsewhere. In particular the two vertices are twins in the induced graph on $C$ (same adjacency outside their pair), and have the same row to every other class. Vertices with identical row sets in $D$ can be compared through one with another row set. Twin equivalence in an undirected graph is transitive: for three distinct vertices in two twin relations, the adjacencies among the triple agree by symmetry, and every other coordinate agrees by transitivity of equality. Thus all vertices of $C$ are internal twins and agree to every other external class. Internal adjacency is consequently all or nothing, and $D$ is the sole mixed neighbor.

The distinct row sets in $D$, all of size $b=b_{CD}$, form a clique of the Johnson graph (any two differ on exactly two positions). The elementary star/top dichotomy says they share a common $(b-1)$-set or all lie in one $(b+1)$-set. For completeness choose two distinct rows $R\cup\{x\},R\cup\{y\}$ with $|R|=b-1$. Every third row at distance at most one from each either contains $R$ or is contained in $R\cup\{x,y\}$. A row of the first type using an element outside that union and a row of the second type omitting an element of $R$ differ on four positions, so the two strict types cannot coexist. In the first alternative, any nonempty $R$ would yield some full columns and some partial columns, contradicting equal column sums. Hence $b=1$. In the second alternative the union must exhaust $D$, since otherwise some zero columns contrast with positive ones. Hence $b=m_D-1$. This also handles $b=1$ or $m_D-1$ directly. Repeated row sets do not alter the argument. The converse is immediate from the two possible row differences in the sole mixed block.

If $C$ has no mixed neighbor, only the internal regular graph matters. Put $m=m_C$ and, by complementing this internal graph if necessary, take its degree $d\le(m-1)/2$. For one vertex $v$ partition the other vertices into neighbors $N$ of size $d$ and nonneighbors $M$ of size $m-d-1\ge d$. Any $w\in N$ has at least $d-2$ common neighbors with $v$, since outside their pair the two degree-$d$ neighbor sets have size $d-1$ and differ at most twice. So $w$ has at most one neighbor in $M$. Any $w\in M$ has at least $d-1$ neighbors in $N$ by the same argument for nonadjacent vertices. Therefore

$$(m-d-1)(d-1)\le e(N,M)\le d.$$

For $d\ge2$, this forces $d\le2$ and then $m=5$ when $d=2$. The only simple 2-regular graph on five vertices is the five-cycle. For $d=0,1$ the graph is empty or a perfect matching. The listed graphs and their complements do satisfy the pair condition, including the small orders.

The Johnson clique dichotomy is classical, e.g. Shuldiner–Oldford, [arXiv:2208.12710v1](https://arxiv.org/abs/2208.12710). The list in the isolated case is the familiar list of regular unigraphs; we gave the direct proof needed for the stronger pair property. Thus the previous one-sided small-contrast test in the fully equitable setting does not actually require spectral moments to recognize a small-contrast cell: its quotient data suffice. The previous finite-motif condition for general named, possibly nonequitable margins is a different result.

## 3. Uniform-fiber rooted forest assembly

For an oriented mixed edge from parent $C$ to child $D$, suppose

$$b_{DC}=1\quad\hbox{or}\quad b_{DC}=m_C-1.$$

Use the first description whenever both apply. In the first case the actual cross block encodes a function $f_{DC}:D\longrightarrow C$ by the unique neighbor of each child vertex. In the second it encodes the unique **nonneighbor**. Biregularity implies that this map has constant nonzero fiber size $t_{DC}=m_D/m_C$, an integer. Its adjacency matrix from child to parent is respectively the binary function matrix $F$ or $J-F$. These are called uniform-fiber edges below; their sign (actual neighbor or nonneighbor) is fixed by the quotient.

**Forest theorem.** Suppose every component of $H$ is a tree, with a chosen root class such that:
- every edge oriented away from the root is a uniform-fiber edge;
- each nonroot internal block is empty or complete;
- the root internal regular graph is determined up to isomorphism by its order and degree (in particular one of the regular unigraphs listed above).

Then the ordinary graph is reconstructible from the given ordinary deck.

Indeed choose a root isomorphism between any two realizations of the same quotient. For each child, pair its fibers above corresponding parent vertices by arbitrary bijections, possible since their sizes agree. This yields a class bijection respecting the mixed block (or its complement) and the child's complete/empty internal block. Proceed along the tree until every class is matched. All other blocks are saturated, hence respected. This proves uniqueness of the entire graph up to class-preserving isomorphism, not merely uniqueness within a family that might fail recognizability. All hypotheses refer to the class sizes and quotient data shared by every ordinary-deck mate.

In particular the theorem allows chains and branching trees with unbounded depth or number of children, and arbitrary integer expansion of class sizes along edges. It does not need each nonroot class to be small contrast. The special case of all class sizes equal and all mixed blocks matchings or their complements is the elementary spanning-tree label normalization for graph lifts, with possible clique internal fibers; see the covering literature below.

## 4. Unicyclic mixed components and monodromy

Allow also unicyclic components of $H$. On the unique cycle assume all classes have the same size $m\ge2$, each mixed cycle block is a perfect matching or the complement of a perfect matching, and every internal block in the whole component is empty or complete. The edges outside the cycle are directed away from the cycle and are uniform-fiber edges as above.

Choose a cyclic orientation and one exceptional cycle edge. Relabel the $m$ vertices of each cycle class so that the chosen matching (or matching of nonedges) on all other cycle edges is the identity. The exceptional matching now represents one permutation $P\in S_m$. Up to class-preserving isomorphism the only unknown is its conjugacy class. In fact a simultaneous permutation of the labels at all cycle vertices conjugates $P$, and conversely any isomorphism preserving the normalized identity matchings gives this simultaneous permutation. All pendant trees of uniform-fiber edges extend such a class isomorphism by Section 3.

Suppose the class indicators have known positive-root profile expressions of costs $\gamma_C$, as in the preceding notes. For the $L$ classes $C_1,\ldots,C_L$ around the cycle, take a closed pattern of $j$ laps, marking each successive position by its class and demanding an edge or nonedge according to the selected matching. There is exactly one continuation from each vertex at each step because the core blocks are signed matchings. The count of this pattern, allowing repeated images, is precisely $\operatorname{tr}(P^j)$, independent of labels. The count is determined when

$$j\sum_{C\text{ on cycle}}\gamma_C<n.$$

Indeed expand the attached rooted profiles, expand nonedge factors by inclusion-exclusion, and use Rutz's weighted homomorphism lemma with every position positive. Consecutive classes are different, so the nonedge restriction is exactly the complement within that cross block, not a loop condition. There is no injectivity requirement in this lap pattern. A repeated vertex after some laps is intended.

For a permutation of $m$ letters, the fixed-point counts of powers for $1\le j\le\lfloor m/2\rfloor$ determine its cycle type. At each length $j$, subtract the contributions of the proper divisors to get $j$ times the number of $j$-cycles. Among the remaining letters there can be at most one cycle of larger length, and its length is the remaining number of letters. Thus a sufficient ordinary reconstruction condition for any mixture of the forest and unicyclic components is the preceding strict budget for $j=\lfloor m/2\rfloor$ on every unknown cycle. This works separately for named cycles, not just for a multiset of their types. There is no bound on class size, forest branching or cycle length apart from the explicit cost test.

The next section removes this lap-count budget if only one unresolved unicyclic component remains, or under a separation condition for multiple components.

## 5. Spectral inversion of a decorated unicyclic component

Use the ordinary Euclidean contrast subspace $K_C=\mathbf1_C^\perp$ on each class, and let $K=\bigoplus_C K_C$. The full characteristic polynomial and named equitable quotient give the residual polynomial $p_K=p_G/p_B$ as in the preceding note. Saturated cross blocks vanish on $K$, so its characteristic polynomial factors by the mixed components. Forest components and unicyclic components already decoded by Section 4 can be constructed from their quotient and removed as known factors. We now give an independent exact inverse for a single remaining unicyclic component.

### Orthogonal decomposition of the attached trees

On a uniform-fiber edge $C\to D$ with fiber size $t$, the function matrix $F$ satisfies $F^\top F=tI$. Thus $L_{DC}=F/\sqrt t$ is an isometric inclusion of $K_C$ into $K_D$. The residual adjacency from $C$ to $D$ is precisely $+\sqrt t\,L_{DC}$ or $-\sqrt t\,L_{DC}$ according to the sign of the block, because the all-ones matrix vanishes on contrasts. The reverse block is its transpose. We have an orthogonal splitting

$$K_D=L_{DC}K_C\oplus W_D,\qquad \dim W_D=m_D-m_C.$$

The transpose kills $W_D$. A clique or empty internal block acts as the scalar $\alpha_D=-1$ or $0$ on all of $K_D$. Propagate the above splitting down each rooted tree. For each basis vector of $W_D$, propagate it by the isometric inclusions into every descendant of $D$. Its copies at the descendant classes, including itself at $D$, span an invariant subspace. The upward edge from $D$ vanishes by $L_{DC}^\top W_D=0$; all descendant edge actions are the signed scalar weights $\pm\sqrt t$ between copies, and diagonal actions are $\alpha$. Different seed basis vectors at the same class or at different birth classes produce orthogonal subspaces, since the inclusions preserve inner products and the new birth spaces are orthogonal to the incoming image. The dimension count at each class is exactly $\dim K_D=(m_C-1)+(m_D-m_C)$ recursively. This accounts for every mode except those propagated from the cycle contrasts.

Hence every off-cycle class $D$ contributes the characteristic polynomial of the scalar weighted tree on its descendant subtree, with diagonal $\alpha$ and signed weights $\pm\sqrt t$, to the power $m_D-m_C$. These factors are entirely known from the quotient and independent of the particular fiber functions or monodromy. Divide them out.

### The scalar phase polynomial

Normalize the cycle as in Section 4. The permutation on the exceptional edge is an orthogonal operator on its $m$-dimensional coordinate space, preserves the constants, and acts unitarily on the complexification of $K_C$. For each eigenvalue $\lambda$ of this residual permutation (with multiplicity), propagate its normalized eigenvector along the identity cycle matchings and into each attached tree by the isometries. The resulting invariant subspace has one coordinate per class of the component. It is represented by a Hermitian matrix $Z_\lambda$: diagonal $\alpha_C$, off-cycle weights $\pm\sqrt t$, cycle weights $\pm1$, and the exceptional cycle edge weighted by $\pm\lambda$ in one direction and $\pm\lambda^{-1}$ in the reverse direction. All sign and magnitude data except the phase are known. The remaining spectrum is the union of these scalar mode spectra for the $m-1$ residual eigenvalues. This is the rank-changing-tree analogue of the standard lift spectral decomposition.

Let $S\in\{1,-1\}$ be the product of the signed weights on the unique core cycle. Let $T(z)$ be the characteristic polynomial of the scalar matrix on the forest outside the core (delete every core class), with $T=1$ if empty. There is an exact identity

$$\det(zI-Z_\lambda)=F(z)-S T(z)(\lambda+\lambda^{-1}),$$

where $F(z)=\det(zI-Z_1)+2 S T(z)$ is known and monic of degree equal to the number of classes in this component.

To verify it use the determinant permutation expansion. A term using the exceptional edge in both directions has phase product one; a term using it in neither is independent of the phase too. A term using it exactly once must have a directed cycle of length at least three containing that edge. The underlying simple class graph is unicyclic, so it must be the unique whole core cycle in one of its two orientations. The sign of an $L$-cycle permutation and the $L$ negative offdiagonal factors in $zI-Z_\lambda$ give a total negative sign, leaving $-S\lambda$ or $-S\lambda^{-1}$. The other vertices can contribute exactly the determinant $T(z)$, since the cycle vertices have already been used. This proves the identity with no orientation or missing-edge ambiguity. In particular all polynomials are computable in an exact field (indeed the off-cycle square-root weights enter determinants only through squares).

After dividing out the known tree-born factors, let $D(z)$ be the remaining polynomial for this component. Then

$$D(z)=\prod_{\lambda\text{ on residual}}(F(z)-ST(z)(\lambda+\lambda^{-1})).$$

Writing $Y(z)=F(z)/(ST(z))$ gives

$$\frac{D(z)}{(ST(z))^{m-1}}=R(Y(z)),\qquad
R(y)=\prod_{\lambda\text{ on residual}}(y-\lambda-\lambda^{-1}).$$

The substitution of $Y(z)$ in a polynomial is injective: $Y$ is nonconstant, with growth $z^L/S$ at infinity, and the different powers of $Y$ have different leading Laurent orders. Thus the monic degree-$m-1$ polynomial $R$ is **uniquely recovered** by exact coefficient comparisons or linear algebra. There is no lap-count budget here; only the named quotient and ordinary characteristic polynomial were used.

Finally, write $q=\lambda+\lambda^{-1}$. The polynomials $C_j(q)$ defined by $C_0=2,C_1=q,C_{j+1}=qC_j-C_{j-1}$ satisfy $C_j(q)=\lambda^j+\lambda^{-j}$. A permutation has the same trace for positive and negative powers (both count fixed points); its subtracted constant mode contributes one in either direction. Therefore

$$\operatorname{tr}(P^j)=1+\frac12\sum_{R(q)=0} C_j(q),$$

with roots counted with multiplicity. Recover the trace sums from the known $R$ by Newton identities, or directly over its splitting field. The cycle type follows by Section 4. The exceptional permutation is thus determined up to conjugacy, which suffices for class-preserving graph isomorphism. This argument includes repeated eigenvalues and multiple constant eigenvectors of a permutation with many cycles: only the one-dimensional all-ones mode is removed.

**Spectral reconstruction theorem.** Under Section 3's tree hypotheses and Section 4's unicyclic hypotheses for all mixed components, if at most one unicyclic component has unknown cycle type after the permitted lap-count tests, the whole graph is determined by its ordinary deck and the reconstructed named equitable quotient, without any global spectral width bound or remaining lap-cost limit.

## 6. A spectral separation test for several unresolved cycles

For each unresolved component $i$, use the known $Y_i(z)$ just obtained, with Laurent growth $z^{L_i}/S_i$ and unknown monic $R_i$ of degree $m_i-1$. After removing known factors and dividing by the known powers of $S_iT_i$, the full residual data determine the product

$$\prod_i R_i(Y_i(z)).$$

This product does not always distinguish named components with identical phase functions, so individual inversion cannot simply be asserted. Here is one sufficient injectivity criterion.

Suppose the finite sets

$$\{L_i,2L_i,\ldots,\lfloor m_i/2\rfloor L_i\}$$

are pairwise disjoint over the unresolved components. For two distinct proposed monodromy types at component $i$, the first differing fixed-point count of positive powers occurs at some $k_i\le\lfloor m_i/2\rfloor$, by the cycle-type recovery argument. The power sums of the residual values $q$ first differ at exactly the same index: $C_j(q)$ is monic of degree $j$ for $j\ge1$, with lower terms of degree less than $j$, so the trace identity proves this inductively. The monic polynomials $R_i,R'_i$ thus have a Laurent ratio at infinity in $y$ beginning at order $y^{-k_i}$ with nonzero coefficient. This follows either by Newton identities on their leading coefficients or the formal logarithm of their ratio. Substituting $y=Y_i(z)$ gives a Laurent ratio beginning with $z^{-k_iL_i}$ with nonzero coefficient. If several components differ, only the unique smallest of the indices $k_iL_i$ contributes to the lowest nonconstant product coefficient, by disjointness. It cannot cancel. Hence the product data separate all tuples of monodromy types under this condition. The graph is determined.

The one-unknown theorem is the simplest special case; other combinations of phase functions may also be separable but are not established by this test. Without a separation condition or sufficient local counts, assigning types to several named cycles is an unresolved ambiguity in this method.

## 7. Prior art and scope audit

- Shuldiner–Oldford, [The Clique Structure of Johnson Graphs, arXiv:2208.12710v1](https://arxiv.org/abs/2208.12710), is primary prior art for the row-set dichotomy. The regular-unigraph family and degree-sequence structure are classical, cf. Tyshkevich and [Tyshkevich's graph decomposition and the distinguishing numbers of unigraphs](https://www.sciencedirect.com/science/article/pii/S0012365X25001001); no novelty claim for that list. Section 2 proves its needed equivalence to small contrast under the additional equitable-block structure.
- Dalfó–Fiol–Pavlíková–Širáň, [Spectra and eigenspaces of arbitrary lifts of graphs, DOI 10.1007/s10801-021-01049-3, Sections 1–2](https://link.springer.com/article/10.1007/s10801-021-01049-3), give the established permutation-voltage formulation, credit Gross–Tucker and earlier lift characteristic-polynomial results, and give an eigenspace decomposition. Matchings along spanning trees and residual monodromy are classical. We use a direct decomposition allowing unequal uniform fibers off the cycle, complemented blocks, and complete internal blocks. The inverse step uses the deck-known named quotient and the single-cycle affine phase determinant, rather than claiming a new general lift spectrum theorem.
- Previous repository work on [equitable size-two signed cycles](EQUITABLE-PAIR-CLASSES-SIGNED-CYCLE-RECONSTRUCTION.md) permits more complicated signed interaction supports in that special setting. The result here is different: a forest/unicyclic class graph with **arbitrary** class sizes and integer uniform-fiber ratios, and exact monodromy inversion without a distinctness or lap-count budget for a single remaining cyclic component.
- Rutz's [pinned 28 Dec manuscript, weighted counts lemma](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex) is the primary weighted-motif input of Section 4; Section 5 uses only the ordinary-deck characteristic polynomial and quotient. The general all-distinct theorem is not used or independently assessed.
- Direct targeted prior-art searches for equitable reconstruction, Johnson cliques, unigraphs, permutation-voltage and lift spectra found the component methods above. No verified identical combined reconstruction theorem was located, which is a bounded result and not evidence of priority.
- Audit: complement signs are fixed by the quotient, with a deterministic convention in the two-element case. A mixed edge has nonzero, nonfull margins in both directions. Uniform fiber size is an integer forced by equal column sums, not an extra assumption about alignment. For the spectral proof $K$ is the unweighted Euclidean contrast space, clique and saturated-block actions are exact, and tree-born factors are separated before the phase inverse. Cycle length is at least three (the class graph is simple), the exceptional-edge phase expansion has exactly the two oriented full-cycle contributions, and $Y$ is nonconstant. The permutation cycle counts retain all fixed points including the constant-mode correction. The presence of a deck-recognizable partition and the stated quotient structural conditions are essential; unrestricted Kelly–Ulam remains open.


### Exact arithmetic illustration of the phase decomposition

A direct integer-matrix self-check used five named classes of sizes $(m,m,m,2m,4m)$ with internal clique only on classes 2 and 4 (one-based indexing). The core classes 1–2 use a matching, 2–3 its complement, 3–1 the exceptional matching with permutation $P$. Classes 1–4 use a uniform two-to-one neighbor function, 4–5 its two-to-one nonneighbor function, and the saturated 2–5 block is complete. All other cross blocks are empty. The two-to-one functions send zero-based child index $i$ to $\lfloor i/2\rfloor$. The code verified all labelled quotient margins before comparing characteristic polynomials using integer traces of powers and Newton identities. For this example $S=-1$ and
$$F(z)=z^5+2z^4-6z^3-8z^2+7z+2,\qquad T(z)=z^2+z-2.$$
The full characteristic polynomial, computed independently from the actual adjacency matrix versus the product of quotient, tree-born, and phase factors above, agreed coefficient by coefficient in all four checks: $m=3$, $P$ a 3-cycle or a transposition (order 27); $m=4$, $P$ a 4-cycle or two transpositions (order 36). The respective residual $q$ multisets are $(-1,-1),(2,-2),(0,-2,0),(2,-2,-2)$. These checks include a signed core, signed unequal expansion edge, two tree births, and a saturated join. They are finite illustrations of the general determinant identity, not an empirical proof or an additional conjecture solved by checking cases.
