# Exact BEC packing with exceptional dense target neighborhoods

**Status:** A structural consequence of one-sided target discrepancy and an exact-product packing theorem with a source alternative. It allows dense target neighborhoods without a pointwise bound at every target. Direct written self-audit; no independent mathematical review, Lean verification, refereeing or priority claim. Unrestricted Bollobás–Eldridge–Catlin remains open.

Keep the caps and degree-centered oriented upper-cut hypothesis of the [upper-cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/2230ffd6a2a244e6559356b30d2e5cbe17f00fd0/research/bec-exact-packing-upper-cut-hosts.md), and assume at least a fixed positive fraction of target vertices have degree at least b/2. Do not assume anything about their neighborhood densities. Any high target vertex is called exceptional if the graph on its neighborhood has edge density above one half.

**Structural claim.** All exceptional vertices have at least a fixed positive fraction of b neighbors in one set U of size $`o(\gamma^6 n)`$. In particular the number of exceptional vertices is $`o(\gamma^6 n)`$.

**Packing consequence.** Suppose, in addition, a fixed positive fraction of source vertices have degree at least a/2 and have neighborhood edge density at most one half. Then H and F pack at the exact degree product, even if some target neighborhoods are cliques. Only the positive fraction of sparse high source neighborhoods is required; the other high source neighborhoods can be arbitrary. The full source maximum cap is still a.

## Dense small regions under a one-sided cut bound

Fix $`s=\lceil\gamma^2 n\rceil`$ and use the upper discrepancy estimate for both cut sides of size s, with error $`\rho=o(\gamma^2)`$. Let $`U\subseteq V(F)`$ have size $`u\le s`$. Choose W and T independently and uniformly among size-s supersets of U. These test sets may overlap, as allowed in the upper-cut hypothesis. Their common mean indicator is

~~~math
v=p\mathbf1+(1-p)\mathbf1_U,\qquad p=(s-u)/(n-u).
~~~

Let $`B=A_F-\mathbf1 d_F^{\mathsf T}/n`$ be the degree-centered matrix. Since $`\mathbf1^{\mathsf T}B=0`$ and $`B\mathbf1=d_F-\overline d_F\mathbf1`$, independence gives the expected discrepancy $`v^{\mathsf T}Bv`$. If the oriented internal edge count on U is at least $`cbu`$ for a fixed c>0, then

~~~math
v^{\mathsf T}Bv\ge (1-p)^2 cbu - bu(u/n+p)\ge cbu/2
~~~

for large n, since $`p,u/n=O(\gamma^2)`$. The upper estimate for each sample gives $`v^{\mathsf T}Bv\le \rho b s^2/n`$, and so any such dense U must have size $`O_c(\rho s^2/n)=o(\gamma^6n)`$. If the deficit error was expressed as a real number of either sign, it can be replaced by its nonnegative part without weakening the implication.

Start U empty. While some exceptional high vertex has at most $`b/100`$ neighbors already in U, add its whole neighborhood. Its neighborhood size is at least b/2, and its oriented internal count is at least $`(b/2)(b/2-1)/2`$. At most $`2b^2/100`$ such incidences involve previously selected vertices. Each step adds at least $`b^2/20`$ new internal incidences for large n and at most b vertices. Hence throughout the union has oriented internal count at least $`b|U|/20`$. The first time it could exceed s/2 its size would be at most $`s/2+b\le s`$, since $`b\le n/a=o(s)`$. That contradicts the small-region conclusion. Thus the greedy procedure stops with $`|U|\le s`$, actually $`o(\gamma^6n)`$. Every exceptional vertex has at least $`b/100`$ neighbors in U, including the selected centers whose entire neighborhoods were added. Since target degrees are at most b, there are at most $`100|U|`$ exceptional vertices. This proves the structural claim.

## Packing with a sparse-neighborhood alternative on the source

Use the two auxiliary matrices and the fixed-repeat argument of the [spectral theorem](https://github.com/1337isnot1337/solved-conjectures/blob/efe8377640a62981e6752f0d66afbc0547d22d84/research/bec-exact-packing-spectral-hosts.md), with two changes. Do not augment H: the required positive fraction of high rows is supplied by the source assumption, and augmentation is unnecessary. For a high-high cell use exactly two contributors as before, but call the pair compatible if its source pair is nonadjacent **or** its target image pair is nonadjacent. In either event the pair is nonadjacent in the tentative conflict graph. Conditional on exactly two hits, each of the source and target unordered pairs is uniform in its corresponding neighborhood. Thus the good-cell probability remains bounded below by an absolute positive constant whenever either neighborhood has density at most one half.

Every high row has linearly many potential columns with sparse neighborhoods, because a positive fraction of targets are high and only $`o(\gamma^6 n)`$ are exceptional. Every high column has linearly many potential rows with sparse neighborhoods by the source assumption. The exactly-two counts therefore have linear expectations for all high rows and columns. The same permutation exposure bounds and local-minimum fixing prove simultaneous pointwise reserves. Allowing a source nonedge in the good-cell test does not change the increment supports: a transposition changes an indicator only if a swapped source vertex neighbors the row and at least one swapped image neighbors the column. The label pair of source contributors, like the target pair, stays unchanged everywhere else. Conditional on the tentative map, each status change still contributes only in its own source-neighbor by target-neighbor rectangle. The same two operator-norm bounds hold.

For an eligible residual cut in which at least half the rows and half the columns are high, only $`o(\gamma^6n)`$ columns can be exceptional. So a positive fraction of the cut cells are high-high with sparse **target** neighborhoods. On these cells the good-matrix expectation is bounded below, independent of how many sparse source neighborhoods lie in this particular cut. The concentrated repeat matrix thus gives the required $`\Omega(\gamma^2)`$ cut reserve. The degree-centered prefix calculation of the upper-cut theorem bounds raw multiplicity on all cuts; if either half of the rows or half of the columns are low, it already gives a constant deficit. The exact same [Kim–Liu rotation](https://arxiv.org/html/2612.10346v1) now completes a packing.

## An exact-degree witness

At even $`a=b`$, $`n=b^2+2b`$, take as target a disjoint $`K_{b+1}`$ and a $`(b-2)`$-regular strongly spectral circulant on the remaining $`m=n-(b+1)`$ vertices, with centered norm $`O(\sqrt{b\log n})`$. All target degrees are high and its clique vertices are exceptional. The old circulant's cut estimate, restricted to its two cut sides, uses the factor $`|W\cap V(F_0)|/m`$ instead of $`|W|/n`$; the difference in the upper bound is at most $`O(b/n)`$ in units of $`(b/n)|W||T|`$, since $`n-m=b+1`$. The spectral error on any eligible cut is $`o(\gamma^2)`$ in the same units. The clique contributes at most $`b(b+1)`$ extra incidences on any cut, also $`o(\gamma^2)(b/n)|W||T|`$ at balanced degrees and the tested sizes. This proves the specified upper discrepancy. The graph fails the earlier universal local sparsity hypothesis, since clique vertices have complete neighborhoods.

For example a source formed by $`K_{b+1}`$ and a b-regular strongly spectral circulant on the remaining m vertices meets the positive-fraction source hypothesis, has actual degree cap b, and is not triangle-free. Its local sparsity on the large component follows from its own norm by the same induced-edge estimate as in the spectral theorem. Both actual caps attain BEC equality. The theorem of course also handles arbitrary sources meeting its stated sparse-neighborhood fraction, not just this example.

## What remains

The upper-cut hypothesis alone gives the pointwise reserve at every high row and every nonexceptional high column, as long as H has a positive fraction of high rows (which can be arranged by augmentation if no source-sparsity conclusion is needed). It gives large-cut reserves regardless of source neighborhood sparsity. For unrestricted sources the only missing part of this method is individual candidate degree at the exceptional columns, unless some other way protects or packs them. The size bound alone does not make these columns an independent-set-sized obligation, so the above does not silently absorb them.

The audit checked the independence in the superset calculation, the oriented edge charges in the greedy union, both contributor supports for the combined good-cell predicate, and preservation of exact degree product. The matrix and rotation tools are credited to Huang–Tropp and Kim–Liu as in the spectral proof.
