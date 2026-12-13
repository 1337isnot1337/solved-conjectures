# Exact BEC packing with attached dense islands

**Status:** A deterministic host-class theorem at the exact Bollobás–Eldridge–Catlin product, with arbitrary capped source and no global lower expansion requirement. The target may contain dense small islands with a fixed positive fraction of the degree cap in attachments to a sparse-neighborhood core. Direct written self-audit. No independent mathematical review, Lean verification, external refereeing or priority claim. The unrestricted conjecture remains open.

## Setup and statement

Keep the degree regime and degree-centered oriented cut estimate of the [upper-cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/2230ffd6a2a244e6559356b30d2e5cbe17f00fd0/research/bec-exact-packing-upper-cut-hosts.md): $`a\le b`$, $`a\ge(\log n)^{14}`$, $`ab\ge n/2`$, $`(a+1)(b+1)\le n+1`$, and for every fixed q>0 an error $`\rho=o(\gamma^2)`$ such that for all target sets W,T of size at least $`q\gamma^2n`$,

~~~math
e_{\mathrm{ord}}(W,T)\le
\frac{|W|}{n}\sum_{u\in T}d_F(u)+\rho\frac{b}{n}|W||T|.
~~~

The scale $`\gamma`$ can be any fixed positive constant multiple of $`1/\log n`$; below take $`\gamma=1/[16(D+1)]`$ and $`D=\lceil4\log(2n)\rceil`$.

Suppose the target has an island union I, of order $`L=o(\gamma^2n)`$, partitioned into at most a islands of order at most b+1, with no edges between different islands. Their internal edges are unrestricted. Each target has at most $`\theta b`$ neighbors across the core–island cut, for a sufficiently small fixed $`\theta>0`$. In the core at least a fixed positive fraction $`\nu`$ of targets have internal degree at least b/2; each such target's internal neighborhood has density at most one half. Then H and F pack for large n. No source neighborhood condition or source-side attachment bound is assumed.

## Prepacking and weighted legal fixing

First augment H within cap a by maximal edge addition. This leaves at most a vertices below cap, so its average degree is $`(1-o(1))a`$. By [Hajnal–Szemerédi equitable coloring](https://www.renyi.hu/~miki/SimSzemSurvey.pdf), H has an equitable coloring with a+1 independent classes. At the exact product there are at least a classes of size at least b+1, since $`n\ge(a+1)(b+1)-1`$. Use a different such class to prepack each island. This is legal because the assigned source vertices within each island are independent and there are no edges between islands.

Write m=n-L for the core order and use a uniform tentative bijection of the remaining source and core target sets. At least half the source vertices have internal degree at least a/2 for large n: deleting the source preimages of I subtracts at most $`2aL`$ from the ordered edge count. A remaining placement is illegal on the static board if it creates a conflict with a prepacked pair. In each row there are at most $`a\theta b`$ illegal placements, because each prepacked image contributes at most $`\theta b`$ target neighbors outside I. In each column there are also at most $`a\theta b`$, because each previously placed neighbor contributes at most a source neighbors. Thus the forbidden-board fraction on each side is at most $`\sigma=2\theta`$ for large n.

Apply the [legal-board uniform-marginal fixing](https://github.com/1337isnot1337/solved-conjectures/blob/400e1b6b842d4ebb717b32fd58381105e41f6d5bf/research/bec-fixed-relative-degree-interfaces.md). For clarity, the marginal matrix M from a uniform legal perfect matching has entries between $`1/(4m)`$ and $`2/m`$ on allowed pairs and zero elsewhere. After taking provisional local priority minima in the internal conflict graph C, thin a provisional vertex x with probability $`\gamma m M_{x,\phi(x)}(d_C(x)+1)`$. The tentative internal product is at most $`(1+o(1))m`$, giving $`\Delta(C)\le D`$ with high probability. The thinning is bounded by one half, uses only legal entries, and has averaged marginal $`\gamma`$ on each side. The usual conditional-mean exposure and dependency-color estimates give, with $`\epsilon=\zeta\gamma^2`$, fixed-count tolerances $`\epsilon a,\epsilon b,\epsilon m`$. Include all original source and target neighborhoods into the core, also for vertices already prepacked. The constant $`\zeta`$ can be arbitrarily small. For a compatible pair of legal contributors the conditional joint fixing probability is at least $`(\gamma/4)^2`$, by the local-minimum common-neighbor comparison and the lower bound on M.

## Legal good cells on all large cuts

Call a core row or column high if its internal degree is at least half its cap. Use the good-cell matrix of the [spectral proof](https://github.com/1337isnot1337/solved-conjectures/blob/efe8377640a62981e6752f0d66afbc0547d22d84/research/bec-exact-packing-spectral-hosts.md), requiring additionally that both proposed contributor entries are legal on the static board. Without this extra requirement each high-high cell has probability bounded below of exactly two contributors with nonadjacent target images. We bound the loss from legality in aggregate, **not** by assuming each high-high cell retains a positive expectation.

For any original core cut S,T put $`g_y=|N_H(y)\cap S|`$ for each core source y, and $`f_v=|N_F(v)\cap T|`$ for each core target v. The expected number of illegal single contributions to cells of this cut under the uniform tentative map is

~~~math
\frac{1}{m}\sum_v w_v f_v,\qquad
w_v=\sum_{y:\,yv\text{ illegal}} g_y .
~~~

Since each illegal column has at most $`\sigma m`$ entries and each illegal row at most $`\sigma m`$, we have $`w_v\le\sigma ma`$ and $`\sum_v w_v\le\sigma ma|S|`$. If both S and T are of eligible order, saturation at the largest $`|S|`$ coordinates of f, followed by the oriented upper-cut estimate, gives expected illegal contributions at most

~~~math
\sigma a|S|\left(\frac{\sum_{u\in T}d_F(u)}{n}
+\rho\frac{b|T|}{n}\right)\le \sigma(1+\rho)|S||T|.
~~~

Each good cell lost to an illegal contributor is counted in this bound. When at least half the rows and half the columns of the cut are high, its unfiltered expectation is a fixed multiple of $`|S||T|`$. Taking $`\theta`$ sufficiently small leaves a fixed positive proportion in the legal-good expectation. For a single high row against the entire target core, the same loss is at most $`\sigma ab`$ directly using the illegal row caps and $`f_v\le b`$. For a single high column the symmetric estimate uses the illegal column caps and $`g_y\le a`$. Thus the expected legal-good count is linear in n in each high row and column, since there are fixed positive fractions of high rows and of high columns.

The two matrix concentration steps of the spectral proof apply unchanged to these filtered cells. A tentative transposition can affect legality only in the same rectangle of neighboring rows and columns as the unfiltered good cells. Conditional on the tentative map, a fixing-status change alters the unmasked fixed-repeat matrix only on the contributor rectangle. Thus the same support projection bounds and [Huang–Tropp matrix concentration](https://tropp.caltech.edu/papers/HT21-Poincare-Inequalities.pdf) give repeat credit $`\Omega(\gamma^2|S||T|)`$ uniformly on all eligible residual cuts where at least half the rows and columns are high. The earlier pointwise exposure bounds and localized priority influence apply to the single-row and single-column counts too. The weighted fixing keeps the necessary conditional joint probability, and a cell's opposite endpoint can remain free by failure of its own independent thinning flag. This gives pointwise repeat reserves $`\Omega(\gamma^2n)`$ for all high rows and columns.

## Completion and the effect of the prepacked vertices

For any residual bijection the pointwise raw prohibition budget is at most $`(1-\gamma+\epsilon)ab`$ on each side, counting neighbors in I and in the core. For any image or preimage, the tested degrees into the remaining sides are bounded by the conditional fixing estimate, while the prepacked coordinates never move. The residual order is $`(1-\gamma)m+O(\epsilon m)`$; the loss L is $`o(\gamma^2n)`$. Low columns have total original degree at most $`(1/2+\theta)b`$, hence a linear reserve. For a low row x, core source neighbors contribute at most $`(1-\gamma+\epsilon)b`$ each, and island source neighbors contribute at most $`((1-\gamma)\theta+\epsilon)b`$ each, since their images have at most $`\theta b`$ core neighbors. With at most a/2 core neighbors and at most a total, this also gives a linear reserve. The high repeat counts absorb the smaller raw error, so minimum candidate degree is $`\Omega(\gamma^2 n)`$.

On large cuts with mainly high rows and columns, use the full raw multiplicity estimate of the upper-cut theorem on the full permutation extending the prepacked and fixed placements. It is at most $`(1+\rho)|S||T|`$, and the fixed-repeat norm estimate supplies the cut reserve. When at least half the columns are low, their original mean degree is bounded away from b, and the degree-centered term alone gives a constant reserve.

When at least half the rows are low in **internal** degree, split the raw cut into contributions from H-neighbors in the core and prepacked H-neighbors. The core weights sum to at most $`3a|S|/4`$ and are each at most a, so their saturation bound is at most $`(3/4)(1+\rho)|S||T|`$. For the prepacked part the weights are supported on I and bounded by a, giving raw count at most $`a\sum_{v\in I}f_v`$. Pad I to a set W of size $`\lceil q\gamma^2 n\rceil`$ in the original target, for a sufficiently small fixed q. This is possible because $`L=o(\gamma^2n)`$. Nonnegativity and the cut estimate give

~~~math
a\sum_{v\in I}f_v\le
a e_{\mathrm{ord}}(W,T)\le(1+\rho)|W||T|.
~~~

For $`|S|\ge c_1\gamma^2n`$ and q small relative to $`c_1`$, this is at most $`|S||T|/8`$. Thus low-row cuts also have constant candidate reserve without any source-side cut bound. The [Kim–Liu rotation](https://arxiv.org/html/2612.10346v1) gives a residual packing on the board respecting both the island prepacking and the later fixing. This proves the theorem.

## Example and limits

At balanced equality take even $`a=b`$, $`n=b^2+2b`$, and t a small even fixed fraction of b. Use one island clique of order $`b+1-t`$, and a $`(b-t)`$-regular strongly spectral circulant on the remaining core. Give every island vertex t core neighbors using t matchings into the larger core, so every core vertex receives at most t island edges. Island degree is exactly b and the global cap is respected. This changes only $`O(b^2)`$ incidences relative to the core graph and a zero extension; on eligible cuts it negligibly changes the original degree-centered upper estimate. More explicitly the order adjustment in the core mean costs relative $`O(b/n)`$, the core spectral error is $`o(\gamma^2)`$ in the cut-density units, and $`O(b^2)`$ edge changes cost $`O(b/(\gamma^4 n))=o(\gamma^2)`$ in those units. All core neighborhoods are sparse, whereas an island vertex has a clique on almost all its neighbors. The theorem packs every source of cap a, including an a-regular source at actual equality. The earlier universal-local-sparsity hypothesis does not cover this family, and the island is attached rather than an isolated component.

The result does not yet cover arbitrary near-clique blocks from the structural decomposition: those blocks may exceed b+1 and have edges to one another. The new proof steps are the saturation bound on **expected illegal** contributions, and the separate control of prepacked-source contributions in low-core-row cuts. The written audit checked that all cut tests use the original target order, that the pointwise high classifications use internal degrees, that saturation uses almost no loss in the exact product, and that the auxiliary matrix supports survive the legality filter. No independent review, Lean, or priority claim.
