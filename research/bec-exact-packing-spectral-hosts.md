# Exact BEC packing for strongly spectral hosts

**Status:** A deterministic host-class theorem at the exact Bollobás–Eldridge–Catlin degree product. It requires a centered spectral bound on one input but no lower two-hit, codegree, local clustering or block-partition hypothesis. Direct written self-audit; no independent mathematical review, Lean, refereeing or priority claim. This is not a resolution of unrestricted BEC.

## Theorem

Let H and F be simple graphs of order n, with degree caps $`a\le b`$, $`a\ge(\log n)^{14}`$, $`ab\ge n/2`$, and $`(a+1)(b+1)\le n+1`$. Let $`A_F`$ be the adjacency matrix of F and J the all-ones matrix. Suppose

~~~math
\|A_F-(b/n)J\|=o\!\left(b(\log n)^{-4}\right).
~~~

Then H and F pack for all sufficiently large n. The small-o hypothesis is uniform along the family of instances in question. In particular the smaller degree may tend to infinity and the product may attain equality. The conclusion holds simultaneously for every source of cap a against such a fixed target.

The [earlier pointwise theorem](https://github.com/1337isnot1337/solved-conjectures/blob/65ec2a86fc6de677b9ab93600e18f09a3f9f9eac/research/bec-spectral-pointwise-reserves.md) left a robust lower cut assumption. The [matching-lift example](https://github.com/1337isnot1337/solved-conjectures/blob/fb79dcc0998d18c3bfccf826c9c6a1e2c5aa6036/research/bec-spectral-two-hit-obstructions.md#a-stronger-lift-obstruction-exceptional-budget-nearly-n) shows that assumption does not follow from any spectral estimate at the scale used here. Instead we obtain the repeats on all cuts of the fixed placement by concentrating two matrices in operator norm. There is no union bound over cuts.

## Setup and pointwise bounds

Augment H within cap a until its average degree is at least $`3a/4`$, as in the pointwise theorem. Call a row high when its H-degree is at least a/2 and a column high when its F-degree is at least b/2. Put $`D=\lceil4\log(2n)\rceil`$ and $`\gamma=1/[2(D+1)]`$. Write $`\Lambda=\|A_F-(b/n)J\|`$. The vector degree bound gives at most $`4n(\Lambda/b)^2=o(\gamma^8n)`$ low columns. A high column's neighborhood has edge density $`o(1)`$, because its size k is at least b/2 and its ordered internal edge count is at most $`(b/n)k^2+\Lambda k`$.

A uniform tentative bijection $`\phi`$ has conflict graph C of maximum degree at most D with high probability. Fix the local priority minima on C after independent thinning with the probabilities $`\gamma(d_C(v)+1)`$. A vertex thus has conditional marginal $`\gamma`$, and the fixed placements form a partial packing. The pointwise theorem's proof before its cut step shows that with high probability over the tentative map, and then with conditional probability tending to one over priorities and flags, this procedure gives the neighborhood count controls, remaining order $`h=(1-\gamma+O(\gamma^2))n`$, and minimum degree at least $`c_0\gamma^2 n`$ in the candidacy board for **every** residual bijection. That proof needs neither of the two lower expansion assumptions. It uses exactly-two contributors for each high row and for each high column, counts repeats whose opposite endpoints remain unfixed, and uses the raw-degree deficit for low rows and columns. We keep all those events and add the matrix bounds below.

## The tentative good-cell matrix

Define $`G_\phi(x,u)`$ to be one if x and u are both high, exactly two H-neighbors of x are mapped by $`\phi`$ into the F-neighborhood of u, and the images of those two neighbors are nonadjacent in F. Set other entries to zero. In a high-high cell the probability of exactly two hits is bounded below by an absolute positive constant by the hypergeometric term, since the two degrees have product between n/8 and n and are both $`o(n)`$. Conditional on exactly two, the images form a uniform pair in the target neighborhood, so the nonedge condition keeps at least half the probability for large n. Thus $`\mathbb EG_\phi(x,u)\ge c`$ on every high-high cell for an absolute $`c>0`$.

Use [Huang–Tropp, Theorem 2.7](https://tropp.caltech.edu/papers/HT21-Poincare-Inequalities.pdf), with self-adjoint dilation for a rectangular matrix. For a reversible chain with scalar Poincaré constant one, the theorem bounds the deviation in operator norm by $`O(\log n)\sqrt v`$ with probability tending to one in dimension $`2n`$, if the matrix carré du champ has norm at most v everywhere. The carré du champ is half the sum of the squared matrix increments weighted by the jump rates.

On permutations use transposition rate $`1/n`$ per unordered pair. Its Poincaré constant is one, as in [Kim–Liu, Lemma 12.4 and Appendix B](https://arxiv.org/html/2612.10346v1). Swapping the images of v,w changes G only in the rectangle with row set $`N_H(v)\cup N_H(w)`$ and column set $`N_F(\phi(v))\cup N_F(\phi(w))`$. A cell outside the row set cannot have a changed contributor; a cell outside the column set sees neither swapped image. The increment entries have magnitude at most one. Hence the squared dilation of the increment is bounded in positive-semidefinite order by $`4ab`$ times the direct sum of coordinate projections onto these row and column sets, using the Frobenius norm bound and the supports. For a fixed row x, at most $`a(n-1)`$ unordered swaps have a row set containing x, by picking a vertex in its H-neighborhood. For a fixed column u the same count is at most $`b(n-1)`$, since the preimages of its F-neighbors have cardinality at most b. After the factor $`1/(2n)`$ in the carré du champ, the variance proxy is therefore $`O(ab^2)=O(nb)`$, uniformly in the current permutation. Huang–Tropp gives

~~~math
\|G_\phi-\mathbb EG_\phi\|=O(\sqrt{nb}\log n)
~~~

with high probability. Intersect with the tentative-map events of the pointwise proof.

## Fixed contributors on all cuts

Condition on such a tentative map. Let $`Z(x,u)`$ be one if $`G_\phi(x,u)=1`$ and both contributors become fixed. Do **not** impose that either endpoint x or u remains unfixed in defining this matrix. We will use its entries only on the remaining sides. In any good cell the two contributors are nonadjacent in C. As shown in the pointwise proof, the common-neighbor priority comparison and independent thinning imply joint fixing probability at least $`\gamma^2`$. Thus, entrywise, $`\mathbb E[Z\mid\phi]\ge\gamma^2 G_\phi`$.

Apply the same matrix concentration theorem to the product of priorities and flags, with independent resampling at rate one per coordinate. This is the product process in [Huang–Tropp, Section 2.7.3](https://tropp.caltech.edu/papers/HT21-Poincare-Inequalities.pdf). It has scalar Poincaré constant one by Efron–Stein, is reversible for the product law, and its carré du champ is half the sum of the expected squared resampling increments. The coordinates can be continuous for the priorities: in this bounded-rate jump process the formula follows by the one-jump expansion for bounded measurable functions. The matrices here are bounded.

Changing one flag changes at most the status of its own vertex. Changing priority at v can change statuses only for vertices in $`N_C[v]`$, a set of size at most $`D+1`$. If a good cell changes in Z, at least one of its two contributors has changed status. Assign each changed cell to one of those changed contributors, so the whole increment is a sum of at most $`D+1`$ matrices. The part assigned to contributor w lies in $`N_H(w)\times N_F(\phi(w))`$ and has entries of magnitude at most one. Its squared dilation is bounded by $`ab`$ times the corresponding direct sum of support projections.

For any k self-adjoint matrices, the square of their sum is at most k times the sum of their squares in positive-semidefinite order, by applying Cauchy–Schwarz to their actions on a vector. Use this with $`k\le D+1`$ to bound each priority increment. In the sum over all priority coordinates, contributor w occurs in at most $`D+1`$ such neighborhoods; it occurs once in the flag bounds. Finally, a row belongs to at most a of the contributor row supports, and a column to at most b of the contributor column supports. The variance proxy is consequently $`O((D+1)^2 ab^2)=O(D^2nb)`$, uniform over all the priorities and flags for the given tentative map. Thus with conditional probability tending to one,

~~~math
\|Z-\mathbb E[Z\mid\phi]\|=O(D\sqrt{nb}\log n).
~~~

This is compatible with all pointwise fixing events from the preceding theorem.

Take any cut $`S\subseteq X,T\subseteq U`$ of the remaining sides, each of size at least $`c_1\gamma^2n`$ for a fixed positive $`c_1`$. If at least half of S are high, then at least half of T are high for large n. Therefore $`\mathbb EG_\phi`$ has cut sum at least $`c|S||T|/4`$ on these actual sets; this means the deterministic entrywise expectation matrix evaluated on the realized cut, not expectation conditional on that cut. The first matrix bound gives cut sum at least $`c|S||T|/8`$ for $`G_\phi`$, since $`O(\sqrt{nb}\log n)=o(\gamma^2n)`$. The second matrix bound and conditional entrywise mean give cut sum $`\Omega(\gamma^2|S||T|)`$ for Z. Indeed $`b\le n/a`$, and the lower bound on a ensures $`D\sqrt{nb}\log n=o(\gamma^4 n)`$. Both norm comparisons hold for all rectangles, even those depending on the fixing or the residual bijection. Every cell counted by Z on $`S\times T`$ has a repeat from two fixed contributors, hence survives as a repeat under **all** residual bijections.

## The rotation

For an arbitrary residual bijection extend it by the fixed placements to a full permutation P. On an eligible cut its raw conflict multiplicity is $`\mathbf1_S^{\mathsf T}A_H P A_F\mathbf1_T`$. Its constant part is at most $`|S||T|`$ since $`ab\le n`$, and if at least half of S are low it is at most $`3|S||T|/4`$. Its centered part has absolute value at most $`a\Lambda\sqrt{|S||T|}=o(\gamma^2|S||T|)`$. For cuts with at least half high rows, subtract the repeats supplied by Z from the raw multiplicity to bound the number of distinct prohibited cells. Low-row cuts already leave a constant reserve. Hence every eligible cut has candidate density at least $`c_2\gamma^2`$ for an absolute $`c_2>0`$.

Apply [Kim–Liu Lemma 9.7](https://arxiv.org/html/2612.10346v1) with $`\delta`$ a sufficiently small positive constant times $`\gamma^2`$, using the pointwise reserve and the cut bound with $`c_1`$ chosen small enough. The degree requirement holds because $`a\le\sqrt n=o(\gamma^4 n)`$ and $`h\asymp n`$. The lemma packs the residual graphs along the board respecting all fixed placements. This completes the proof.

## Equality witness and scope

For even $`a=b`$ and $`n=ab+a+b`$, the [regular random matching lift](https://github.com/1337isnot1337/solved-conjectures/blob/fb79dcc0998d18c3bfccf826c9c6a1e2c5aa6036/research/bec-spectral-two-hit-obstructions.md#a-stronger-lift-obstruction-exceptional-budget-nearly-n) has centered norm $`O(\sqrt{b\log n})`$ with high probability, so at least one such host meets this theorem. It has many seed sets with no double-hit destinations at all and fails the preceding robust-cut hypothesis even if one enlarges its exceptional budget to any sublinear size. The present proof nonetheless packs it against **every** source of cap a, with actual BEC equality for an a-regular source. This illustrates that the result is not merely a reformulation of the earlier lower tests.

The prior inputs are Huang–Tropp's matrix concentration and Kim–Liu's scaled transposition chain and rotation. Kim–Liu's [v1](https://arxiv.org/html/2612.10346v1) settles fixed slack and exact large order with a bounded degree; [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) also treats the latter regime. [Bollobás–Janson–Scott](https://arxiv.org/html/1408.6354v2) give random-host packing against fixed opponents, distinct from this deterministic sufficient condition against every capped source. A bounded review did not identify a prior full BEC resolution and does not establish priority for this restricted result.

The self-audit checked the normalization of the transposition jump rates, both diagonal support counts, the contributor partition under a single status change, the omission of residual masks until taking cuts, the logarithmic error scales, and the arbitrary-residual rotation. No result is asserted for hosts lacking the large-scale spectral hypothesis.
