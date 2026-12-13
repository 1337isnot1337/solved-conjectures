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

## Near-clique columns form disjoint small blocks

A more specific structural fact identifies the high columns for which the source-alternative proof is most useful. Fix $`0<\varepsilon\le1/100`$ and call a target vertex deep if its degree is at least $`(1-\varepsilon)b`$ and its neighborhood has edge density at least $`1-\varepsilon^2`$. There are pairwise disjoint blocks covering all deep vertices, each of order between $`(1-2\varepsilon)b`$ and $`(1+4\varepsilon)b`$, in which every block vertex has at most $`7\varepsilon b`$ neighbors outside its own block. The union of the blocks has size $`o(\gamma^6n)`$ under the same upper-cut hypothesis.

For a deep vertex u let $`C_u`$ consist of the neighbors v which miss at most $`\varepsilon b`$ other vertices of $`N_F(u)`$. The bound on missing ordered incidences gives $`|C_u|\ge(1-2\varepsilon)b`$. Each vertex in $`C_u`$ has at least $`(1-3\varepsilon)b`$ neighbors in $`N_F(u)`$ for large n (absorbing the additive one). If $`C_u\cap C_w`$ is nonempty, a common core vertex has at least that many neighbors in both neighborhoods. Its degree is at most b, so the neighborhoods intersect in at least $`(1-6\varepsilon)b`$ vertices, and the core intersection has size at least $`(1-8\varepsilon)b`$. This implies transitivity of meeting: if both $`C_u`$ and $`C_w`$ meet $`C_v`$, each intersection with $`C_v`$ has size greater than half of $`|C_v|`$, so $`C_u`$ meets $`C_w`$. The relation on deep vertices is reflexive and symmetric as well, and partitions them into classes $`K_i`$.

For each class choose a representative $`v_i`$ and let $`C_i=C_{v_i}`$. These representative cores are pairwise disjoint. A deep vertex u in $`C_i`$ must belong to $`K_i`$: it has at least $`(1-3\varepsilon)b`$ neighbors in $`N_F(v_i)`$, so $`N_F(u)`$ meets $`N_F(v_i)`$ in at least this many vertices, and removing the noncore sets still leaves a common core point. Thus $`D_i=C_i\cup K_i`$ are pairwise disjoint. Every u in $`K_i`$ has at least $`(1-7\varepsilon)b`$ neighbors in $`C_i`$, because $`N_F(u)`$ and $`N_F(v_i)`$ intersect in at least $`(1-6\varepsilon)b`$ vertices and the latter loses at most $`\varepsilon b`$ outside its core. Meanwhile, vertices of $`C_i`$ each have at most $`3\varepsilon b`$ neighbors outside $`N_F(v_i)`$. Double counting the edges from $`C_i`$ to $`K_i\setminus N_F(v_i)`$ gives at most $`4\varepsilon b`$ such exceptional centers. Hence

~~~math
(1-2\varepsilon)b\le |D_i|\le(1+4\varepsilon)b.
~~~

Each core vertex has at most $`4\varepsilon b`$ neighbors outside $`C_i`$ and each class vertex at most # Exact BEC packing with exceptional dense target neighborhoods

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

## Near-clique columns form disjoint small blocks

A more specific structural fact identifies the high columns for which the source-alternative proof is most useful. Fix $`0<\varepsilon\le1/100`$ and call a target vertex deep if its degree is at least $`(1-\varepsilon)b`$ and its neighborhood has edge density at least $`1-\varepsilon^2`$. There are pairwise disjoint blocks covering all deep vertices, each of order between $`(1-2\varepsilon)b`$ and $`(1+4\varepsilon)b`$, in which every block vertex has at most $`7\varepsilon b`$ neighbors outside its own block. The union of the blocks has size $`o(\gamma^6n)`$ under the same upper-cut hypothesis.

For a deep vertex u let $`C_u`$ consist of the neighbors v which miss at most $`\varepsilon b`$ other vertices of $`N_F(u)`$. The bound on missing ordered incidences gives $`|C_u|\ge(1-2\varepsilon)b`$. Each vertex in $`C_u`$ has at least $`(1-3\varepsilon)b`$ neighbors in $`N_F(u)`$ for large n (absorbing the additive one). If $`C_u\cap C_w`$ is nonempty, a common core vertex has at least that many neighbors in both neighborhoods. Its degree is at most b, so the neighborhoods intersect in at least $`(1-6\varepsilon)b`$ vertices, and the core intersection has size at least $`(1-8\varepsilon)b`$. This implies transitivity of meeting: if both $`C_u`$ and $`C_w`$ meet $`C_v`$, each intersection with $`C_v`$ has size greater than half of $`|C_v|`$, so $`C_u`$ meets $`C_w`$. The relation on deep vertices is reflexive and symmetric as well, and partitions them into classes $`K_i`$.

For each class choose a representative $`v_i`$ and let $`C_i=C_{v_i}`$. These representative cores are pairwise disjoint. A deep vertex u in $`C_i`$ must belong to $`K_i`$: it has at least $`(1-3\varepsilon)b`$ neighbors in $`N_F(v_i)`$, so $`N_F(u)`$ meets $`N_F(v_i)`$ in at least this many vertices, and removing the noncore sets still leaves a common core point. Thus $`D_i=C_i\cup K_i`$ are pairwise disjoint. Every u in $`K_i`$ has at least $`(1-7\varepsilon)b`$ neighbors in $`C_i`$, because $`N_F(u)`$ and $`N_F(v_i)`$ intersect in at least $`(1-6\varepsilon)b`$ vertices and the latter loses at most $`\varepsilon b`$ outside its core. Meanwhile, vertices of $`C_i`$ each have at most $`3\varepsilon b`$ neighbors outside $`N_F(v_i)`$. Double counting the edges from $`C_i`$ to $`K_i\setminus N_F(v_i)`$ gives at most $`4\varepsilon b`$ such exceptional centers. Hence

~~~math
(1-2\varepsilon)b\le |D_i|\le(1+4\varepsilon)b.
~~~

Each core vertex has at most $`4\varepsilon b`$ neighbors outside $`C_i`$ and each class vertex 7\varepsilon b`$ outside # Exact BEC packing with exceptional dense target neighborhoods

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

## Near-clique columns form disjoint small blocks

A more specific structural fact identifies the high columns for which the source-alternative proof is most useful. Fix $`0<\varepsilon\le1/100`$ and call a target vertex deep if its degree is at least $`(1-\varepsilon)b`$ and its neighborhood has edge density at least $`1-\varepsilon^2`$. There are pairwise disjoint blocks covering all deep vertices, each of order between $`(1-2\varepsilon)b`$ and $`(1+4\varepsilon)b`$, in which every block vertex has at most $`7\varepsilon b`$ neighbors outside its own block. The union of the blocks has size $`o(\gamma^6n)`$ under the same upper-cut hypothesis.

For a deep vertex u let $`C_u`$ consist of the neighbors v which miss at most $`\varepsilon b`$ other vertices of $`N_F(u)`$. The bound on missing ordered incidences gives $`|C_u|\ge(1-2\varepsilon)b`$. Each vertex in $`C_u`$ has at least $`(1-3\varepsilon)b`$ neighbors in $`N_F(u)`$ for large n (absorbing the additive one). If $`C_u\cap C_w`$ is nonempty, a common core vertex has at least that many neighbors in both neighborhoods. Its degree is at most b, so the neighborhoods intersect in at least $`(1-6\varepsilon)b`$ vertices, and the core intersection has size at least $`(1-8\varepsilon)b`$. This implies transitivity of meeting: if both $`C_u`$ and $`C_w`$ meet $`C_v`$, each intersection with $`C_v`$ has size greater than half of $`|C_v|`$, so $`C_u`$ meets $`C_w`$. The relation on deep vertices is reflexive and symmetric as well, and partitions them into classes $`K_i`$.

For each class choose a representative $`v_i`$ and let $`C_i=C_{v_i}`$. These representative cores are pairwise disjoint. A deep vertex u in $`C_i`$ must belong to $`K_i`$: it has at least $`(1-3\varepsilon)b`$ neighbors in $`N_F(v_i)`$, so $`N_F(u)`$ meets $`N_F(v_i)`$ in at least this many vertices, and removing the noncore sets still leaves a common core point. Thus $`D_i=C_i\cup K_i`$ are pairwise disjoint. Every u in $`K_i`$ has at least $`(1-7\varepsilon)b`$ neighbors in $`C_i`$, because $`N_F(u)`$ and $`N_F(v_i)`$ intersect in at least $`(1-6\varepsilon)b`$ vertices and the latter loses at most $`\varepsilon b`$ outside its core. Meanwhile, vertices of $`C_i`$ each have at most $`3\varepsilon b`$ neighbors outside $`N_F(v_i)`$. Double counting the edges from $`C_i`$ to $`K_i\setminus N_F(v_i)`$ gives at most $`4\varepsilon b`$ such exceptional centers. Hence

~~~math
(1-2\varepsilon)b\le |D_i|\le(1+4\varepsilon)b.
~~~

Each core vertex has at most $`4\varepsilon b`$ neighbors outside $`C_i`$ and each class vertex C_i`$. Thus every block has internal minimum degree at least $`(1-7\varepsilon)b`$ on class vertices and at least $`(1-4\varepsilon)b`$ on core vertices. 

Any union of these blocks has oriented internal count at least $`(1-7\varepsilon)b`$ times its order. If the total union were larger than s/2, a first prefix exceeding s/2 would have size at most $`s/2+(1+4\varepsilon)b\le s`$, contradicting the small-region bound. Thus the whole union is within s and the same bound makes its size $`o(\gamma^6n)`$. This reduction does not yet pack the blocks. In particular they can have order larger than b+1, and nonzero interblock edges prevent a direct independent-color assignment without more work.

## All-residual pointwise reserves can fail at an unfixed clique

The missing exceptional-column step is not a consequence of a better concentration bound for the same method. At $`a=b`$, $`n=b^2+2b`$, let H be b cliques of order b+1 and one clique of order b. Take the target in the equality witness above, with isolated clique Q of order b+1. After **any** legal partial placement leaving some $`u\in Q`$ unfixed, there is a residual bijection under which u has at most $`2b+1`$ candidate source vertices.

Indeed fixed preimages of $`Q\setminus\{u\}`$ must occupy distinct source cliques. Let k be their number, D the number of source cliques having no remaining vertex, and $`k_D\le D`$ the number of those k preimages in depleted cliques. There are $`b+1-D`$ source cliques with remaining vertices, of which $`k-k_D`$ already have a selected preimage. When filling the $`b-k`$ remaining positions of $`Q\setminus\{u\}`$, choose one source vertex from each unrepresented live clique for as long as possible. If there are surplus slots, fill them arbitrarily. At most

~~~math
\max\{0,(b+1-D)-(k-k_D)-(b-k)\}\le1
~~~

live clique is unrepresented. Finish the residual bijection arbitrarily. In any represented source clique a candidate for u must avoid adjacency to every preimage of $`Q\setminus\{u\}`$. There can be at most one such candidate in that clique, namely the preimage itself if it is still a remaining source and is unique in its clique. At most b represented cliques can contribute, plus at most b+1 vertices of an unrepresented clique. This proves the upper bound. In particular if almost all positions are still free, order-$`\gamma^2n`$ candidacy at every column for **all** residual bijections is impossible until Q has been protected or fully assigned. This is not nonpacking.

The almost-clique block argument above is related to the dense/sparse decompositions of [Harris, Schneider and Su](https://arxiv.org/abs/1603.01486), especially their common-neighbor criterion. Here the extra conclusion is the small **total** size forced by one-sided degree-centered cut control, and the packing proof uses the source-neighborhood alternative separately.

## What remains

The upper-cut hypothesis alone gives the pointwise reserve at every high row and every nonexceptional high column, as long as H has a positive fraction of high rows (which can be arranged by augmentation if no source-sparsity conclusion is needed). It gives large-cut reserves regardless of source neighborhood sparsity. For unrestricted sources the only missing part of this method is individual candidate degree at the exceptional columns, unless some other way protects or packs them. The size bound alone does not make these columns an independent-set-sized obligation, so the above does not silently absorb them.

The audit checked the independence in the superset calculation, the oriented edge charges in the greedy union, both contributor supports for the combined good-cell predicate, and preservation of exact degree product. The matrix and rotation tools are credited to Huang–Tropp and Kim–Liu as in the spectral proof.
