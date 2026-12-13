# Pair-only robust cuts for exact BEC packing

**Status:** Packing theorem at the exact Bollobás–Eldridge–Catlin degree product under explicit structural hypotheses. Extends the [robust-cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/ec06a2b79b13b48ea6ca13ec75cef7d7a87bb814/research/bec-exact-packing-robust-common-neighborhood-cuts.md) by removing the relative triple-codegree condition inside every large cut. The remaining global triple bound is retained. Direct written self-audit only. No independent review, Lean certification, priority claim, or unrestricted solution.

## The theorem

Let H and F have n vertices and degree caps a and b. As before assume $`n/2\le ab`$ and $`(a+1)(b+1)\le n+1`$. Fix positive $`\xi`$ and take $`(\log n)^{10}\le a\le n^{1/3-\xi}`$. In F suppose every distinct pair has global common-neighborhood size between $`b^2/(2n)`$ and $`2b^2/n`$ and every distinct triple has at most $`2b^3/n^2`$ common neighbors.

Set $`\eta=(\log n)^{-5}`$ and $`m=\lceil a^2(\log n)^{18}\rceil`$. For every set T of at least $`\eta n`$ vertices, suppose there is an exceptional set $`E_T`$ of at most $`3m+1`$ vertices such that:
- each vertex v outside $`E_T`$ has at most $`(1+\eta)b|T|/n`$ neighbors in T;
- each distinct pair outside $`E_T`$ has at least $`b^2|T|/(2n^2)`$ common neighbors in T.

Then H and F pack for large n. As in the earlier theorem, there is no mean-degree requirement on H. The complement of such an F is therefore universal for all n-vertex source graphs under the stated cap. Compared to the earlier result, the robust triples are not assumed, the exception budget has smaller dependence on a, and the upper range grows from below $`n^{1/6}`$ to below $`n^{1/3}`$.

## Candidacy minima and the multiplicity budget

Augment H within degree cap a as in the earlier proof: vertices still below a after greedy augmentation form a clique of size at most a, so the augmented mean is at least $`3a/4`$ for large n. Apply the [one-round pointwise theorem](https://github.com/1337isnot1337/solved-conjectures/blob/f7b546bd83e215a1709f108b9c9902375a16a7e6/research/bec-one-round-uniform-residual-candidacy.md) to the augmentation and F. Its upper degree requirement holds, since $`a\le n^{1/3-\xi}`$. Retain the clean partial fixing, the remaining sides X,U of size h, and $`\gamma=1/[2(\lceil4\log(2n)\rceil+1)]`$. All candidate degrees are at least $`c_0\gamma^2 n`$ for any residual bijection, for an absolute $`c_0>0`$. The construction also gives $`h=(1-\gamma+O(\gamma^2))n`$ and, for each source x of degree at least $`a/2`$, between $`\gamma a/3`$ and $`2\gamma a`$ fixed-neighbor images $`Y_x`$.

Fix an arbitrary residual bijection and cut $`S\subseteq X,T\subseteq U`$ with each size at least $`c_1\gamma^2n`$, for a fixed positive constant $`c_1`$. Let $`S_\ell`$ be the rows of degree less than $`a/2`$. Use the same summation over occurrences of H-neighbors as in the earlier theorem: nonexceptional images cost at most $`(1+\eta)b|T|/n`$ per occurrence, while the at most $`3m+1`$ exceptional images cost in total at most $`(3m+1)ab\le(3m+1)n`$. Thus total conflict multiplicity on the cut is at most
$`(1+\eta)(|S|-|S_\ell|/2)|T|+(3m+1)n.`$
Here $`(3m+1)n=o(\gamma^3|S||T|)`$, since $`m=o(\gamma^7n)`$. Also $`\eta=o(\gamma^3)`$. If at least half of S is low, simply subtract multiplicity from the number of entries to obtain a fixed positive candidate density.

## A quadratic estimate that uses only global triples

Otherwise let $`S_h=S\setminus S_\ell`$ and retain only images $`Y'_x=Y_x\setminus E_T`$ of the fixed neighbors of each high row. As before, each removed image loses at most $`a^2`$ pairs across the rows. For large n,
$`\sum_{x\in S_h}\binom{|Y'_x|}{2}\ge\frac{\gamma^2 a^2 |S_h|}{72}.`$
Put $`Z_{xu}=|N_F(u)\cap Y'_x|`$ and $`P_j=\sum_{x\in S_h,u\in T}\binom{Z_{xu}}j`$ for j equal to 2 and 3. The lower pair bound in T and the upper triple bound in the **whole target** give
$`P_2\ge\frac{\gamma^2 |S_h||T|}{576},
\qquad
P_3\le\frac83\gamma^3 n |S_h|.`$
The first inequality uses $`ab\ge n/2`$. The second follows by bounding each $`|Y'_x|`$ by $`2\gamma a`$ and using $`ab\le n`$.

For an integer $`z\ge2`$ there is the identity
$`\frac{\binom z2^2}{z-1}=\binom z2+\tfrac32\binom z3.`$
Cauchy–Schwarz therefore gives the overlap reserve
$`\sum_{x\in S_h,u\in T}(Z_{xu}-1)_+
\ge\frac{P_2^2}{P_2+\tfrac32 P_3}.`$
The right side is increasing in $`P_2`$ and decreasing in $`P_3`$. By the displayed estimates it is at least a constant multiple of
$`\frac{\gamma^2 |T|}{|T|+\gamma n}\,|S_h||T|.`$
Since $`|T|\ge c_1\gamma^2 n`$ and $`|S_h|\ge |S|/2`$, this is $`\Omega(\gamma^3|S||T|)`$. Overlap counted from the fixed placements is also overlap in the full conflict multiplicity. Using the identity $`\mathbf1_{\{z=0\}}=1-z+(z-1)_+`$ and the preceding multiplicity budget, the candidate graph has density at least $`c_2\gamma^3`$ for some fixed positive $`c_2`$ on every such cut, for every residual bijection.

## Rotation with different cut size and density parameters

The proof of [Kim–Liu Lemma 9.7](https://arxiv.org/html/2612.10346v1) works with a minimum-degree fraction $`\sigma`$ and a possibly smaller cut-density bound $`\rho`$ on cuts with both sides larger than $`\sigma h/2`$. It suffices that
$`\Delta(H[X])+1\le\min\{\sigma h/4,\rho\sigma h/4\}.`$
Indeed, in a residual bijection minimizing the number of bad vertices, take a bad vertex x. Its candidate target set and the candidate source set of its current image both have size at least $`\sigma h`$. Transfer target vertices to source indices via the current bijection as necessary, and discard the closed H-neighborhood of x from both sets. Both sizes are still above $`\sigma h/2`$. Between these sets the cut guarantee gives more candidate pairs than the number with coincident or H-adjacent source indices, because the latter number is at most $`(\Delta(H[X])+1)`$ times the size of the first set. Choose one remaining pair and rotate the three image assignments. All three new placements were candidates before the rotation and the three source vertices are pairwise nonadjacent. No new conflict appears, and x stops being bad. This contradicts minimality unless the residual bijection packs along the fixed-vertex candidate board.

Use $`\sigma=\min(c_0,1)\gamma^2`$, $`c_1=\min(c_0,1)/4`$, and $`\rho=c_2\gamma^3`$. Then $`h\ge n/2`$ aligns the cut condition, and the size inequality follows from $`a=o(\gamma^5n)`$. This proves packing. The rotation is the published one; only the two numerical parameters have been decoupled.

## Infinite examples at equality

Choose even a,b and put $`n=ab+a+b`$ in the stated range. Arbitrarily large parameters can approach the upper exponent from below by taking b to grow as a fixed power of a greater than two, with the power chosen for the given $`\xi`$. Start F as $`G(n,p)`$ with $`p=(b-100\sqrt{b\log n})/(n-1)`$. It has all degrees below b and within $`O(\sqrt{b\log n})`$ of b with probability tending to one, and all global pair and triple counts are $`(1+o(1))b^k/n^{k-1}`$ for k equal to 2,3. These statements follow from Chernoff, since the smallest common-neighborhood mean is $`\Omega(n^{3\xi})`$.

For any large T, demand the slightly stronger singleton upper threshold $`(1+\eta/2)b|T|/n`$, and the stated pair lower threshold. As in the earlier proof, a matching of m bad pairs, or m distinct bad singletons, would give m independent deviating counts after excluding all tuple vertices from T. Indeed their edge sets to the remaining targets are disjoint. For pairs the excluded set is $`o(|T|)`$, so a bad lower pair remains a constant-factor lower deviation relative to the outside expectation. For singletons the excluded set has size at most $`2m=o(\eta b|T|/n)`$, since $`a^3(\log n)^{28}=o(n)`$, so a bad upper singleton remains a relative deviation of order $`\eta`$. Chernoff gives exponents of order at least $`m p^2|T|`$ for pairs and $`m p|T|\eta^2`$ for singletons. These dominate $`n\log n`$, whereas the logarithm of the number of T and witness lists is $`O(n+m\log n)`$. Consequently one can rule out all such witnesses simultaneously. The union of maximal disjoint families of bad pairs and bad singletons contains at most $`3m`$ vertices and covers every bad tuple for each T.

Increase the degree of one designated vertex v to b by choosing the additional neighbors uniformly from its nonneighbors. This can be done since the original other degrees are all below b. Include v in every exceptional set; cut properties on nonexceptional tuples survive, with an extra possible neighbor v absorbed by the singleton slack. The global lower pair bound cannot worsen. For upper global counts, tuples not containing v gain at most one common neighbor. For a tuple containing v and one or two other vertices, added neighbors hit the common neighborhood of those other vertices. Conditional on the initial F, this is a hypergeometric variable from a sample of size $`O(\sqrt{b\log n})`$. Its mean for a k-tuple is $`o(b^k/n^{k-1})`$ by the original upper global bounds and $`b=o(n)`$. The standard binomial upper tail for sampling without replacement shows the probability it adds more than $`b^k/(4n^{k-1})`$ is $`\exp(-\Omega(b^k/n^{k-1}))`$ for k equal to 2 or 3. A union bound therefore gives a choice preserving the upper global bounds. The new maximum is exactly b. An a-regular H gives actual degree-product equality with both maxima growing.

## Audit and attribution

The proof uses the existing three-image rotation of [Kim–Liu v1, §13](https://arxiv.org/html/2612.10346v1). The new argument is the quadratic reserve using only global triple control, together with the exact-equality realization at this broader exponent. The audit checked the Cauchy–Schwarz zero cases, the cut size versus density parameters, the exceptional-pair loss, the disjoint tuple witnesses, and the finite-population adjustment at the designated vertex. The examples do not assert priority for random graph universality; see [Ferber–Nenadov](https://arxiv.org/abs/1707.07914v1) for related random universality. No earlier proof with these precise deterministic cut conditions was verified in the bounded review. The unrestricted conjecture remains open.
