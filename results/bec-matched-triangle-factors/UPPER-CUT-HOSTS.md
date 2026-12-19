# Exact BEC packing from one-sided upper cut discrepancy

**Status:** A deterministic host-class packing theorem at the exact BEC product. It strictly extends the centered spectral theorem in the same growing-degree regime, by admitting linear-degree defects that violate its spectral bound. Direct written self-audit; no independent mathematical review, Lean certification, refereeing or priority claim. Unrestricted Bollobás–Eldridge–Catlin remains open.

## Theorem

Retain the graph orders and degree caps of the [exact spectral theorem](EXACT-SPECTRAL-HOSTS.md): $`a\le b`$, $`a\ge(\log n)^{14}`$, $`ab\ge n/2`$, and $`(a+1)(b+1)\le n+1`$. Use its fixing scale $`\gamma=1/[2(\lceil4\log(2n)\rceil+1)]`$. For some fixed $`\nu>0`$, assume at least $`\nu n`$ target vertices have degree at least b/2, and that every such vertex has neighborhood edge density at most one half.

Write $`d_F(u)`$ for the degree of target u. For every fixed q>0 assume a uniform error $`\rho_n=o(\gamma^2)`$ such that for every $`W,T\subseteq V(F)`$, not necessarily disjoint, with sizes at least $`q\gamma^2n`$,

~~~math
e_{\mathrm{ord}}(W,T)\le
\frac{|W|}{n}\sum_{u\in T}d_F(u)
+\rho_n\frac{b}{n}|W||T|.
~~~

Here $`e_{\mathrm{ord}}(W,T)=\mathbf1_W^{\mathsf T}A_F\mathbf1_T`$ counts oriented adjacency incidences. Then H and F pack for all sufficiently large n. The assumption is only an upper cut estimate, with actual target degrees in its mean term. No lower two-hit, minimum cut, or pair-codegree condition is added.

The original spectral theorem implies these hypotheses. In fact $`\|A_F-(b/n)J\|=\Lambda=o(b\gamma^4)`$ gives almost all degrees at least b/2 and the local density bound. Also

~~~math
\left\| \frac{1}{n}\mathbf1 d_F^{\mathsf T}-(b/n)J\right\|\le\Lambda
~~~

by applying $`A_F-(b/n)J`$ to $`\mathbf1`$, so the centered matrix for the displayed cut hypothesis has norm at most $`2\Lambda`$. Cauchy–Schwarz at the stated cut sizes supplies the uniform error.

## Proof

Use the exact spectral theorem's source augmentation, tentative bijection, and local-minimum fixing. Its good-cell expectation for each high-high cell needs only the degree bounds and that a uniform pair in each high target neighborhood is a nonedge with probability at least one half. Its simultaneous pointwise estimates require only a positive fraction of high columns, now at least $`\nu`$, and at least half of source rows high after augmentation. The variable concentration and all pointwise raw-degree bounds are otherwise unchanged. In particular the residual candidate minimum is at least $`c_0\gamma^2n`$ for a fixed $`c_0>0`$ depending on $`\nu`$.

The two matrix concentration bounds for the tentative good-cell matrix and the fixed-contributor matrix also use only their local support and degree caps. Under a single transposition the same affected rectangle bounds the squared change, and under a priority or flag change only the affected contributors matter. Therefore, on every eligible residual cut S,T of size at least a fixed positive multiple of $`\gamma^2n`$ on each side, if at least half of the rows and half of the columns are high, there are $`\Omega(\gamma^2|S||T|)`$ repeat cells. These repeats come from fixed placements, hence survive every residual bijection. This part uses the norm concentration of the two *random auxiliary matrices*, not a spectral assumption on the host adjacency.

It remains to bound the raw multiplicity on such a cut for any residual bijection. Extend the bijection by the fixed placements to a permutation P. The weights

~~~math
w=\mathbf1_S^{\mathsf T}A_H P
~~~

are nonnegative, each at most a, with sum at most $`a m_S`$ for $`m_S=|S|-|S_{\mathrm{low}}|/2`$. Put $`f=A_F\mathbf1_T`$. The maximum of $`w\cdot f`$ under those constraints fills the largest coordinates of f up to a first; transferring weight from a lower coordinate to a higher one cannot decrease the sum. The first $`\lfloor m_S\rfloor`$ coordinates make a target set of size at least a fixed positive multiple of $`\gamma^2n`$, since $`m_S\ge |S|/2`$. Its mean is at most $`\sum_{u\in T}d_F(u)/n+\rho_n b|T|/n`$ by the upper cut hypothesis. Any next coordinate is no larger than the prefix mean. Hence even after allowing the fractional final weight, the raw multiplicity is bounded by

~~~math
w\cdot f\le a m_S
\left(\frac{\sum_{u\in T}d_F(u)}{n}+\rho_n\frac{b|T|}{n}\right).
~~~

At the exact degree product this is at most $`(1+\rho_n)|S||T|`$. It has a fixed positive deficit if at least half the rows are low, by the bound on $`m_S`$; it also has a fixed positive deficit if at least half the columns are low, because their mean degree in T is then at most $`3b/4`$. Otherwise the matrix repeat count gives a positive candidate density of order $`\gamma^2`$ after subtracting repetitions. This proves the required cut bound uniformly over residual bijections. The [Kim–Liu rotation lemma](https://arxiv.org/html/2612.10346v1) now completes the packing exactly as in the spectral proof.

## Exact equality beyond the spectral hypothesis

Take even $`a=b`$, $`n=b^2+2b`$, and t even with $`t/b`$ a sufficiently small fixed positive fraction, for example about one tenth. Start with a $`(b-t)`$-regular symmetric circulant $`F_0`$ of centered norm $`O(\sqrt{b\log n})`$, using the earlier random-steps construction. Plant a complete bipartite graph between disjoint sets A,B of size t, adding only the missing edges. Choose B outside the base neighborhood of one designated vertex of A, so that vertex attains degree b. No vertex exceeds b and every vertex has degree at least $`b-t`$.

For any target neighborhood of size k, the old edges contribute at most $`((b-t)/n)k^2+O(k\sqrt{b\log n})`$ ordered incidences, by the base norm. The planted edges contribute at most $`2t^2`$. Since $`k\ge b/2`$, the neighborhood density is at most $`o(1)+8(t/b)^2+o(1)`$, less than one half. On any eligible cut the added upper error is at most $`2t^2`$ incidences, since the increase in the column mean is nonnegative and can only help the upper inequality. The base already satisfies the cut estimate with norm $`O(\sqrt{b\log n})`$, and each extra term divided by $`(b/n)|W||T|`$ is $`O(n t^2/(b\gamma^4 n^2))=o(\gamma^2)`$. Thus the enlarged host condition holds.

The centered norm of the final adjacency around $`(b/n)J`$ is nevertheless $`\Omega(t)`$. Test it against the two unit planted indicators. The number of old A-to-B edges is at most $`((b-t)/n)t^2+O(t\sqrt{b\log n})`$, while the final count is exactly $`t^2`$. Equivalently, the final centered bilinear form is $`t-bt/n`$, positive and of order t. Therefore the previous $`o(b/\log^4 n)`$ spectral hypothesis fails. Taking an a-regular source gives actual product equality and the new theorem packs it, as well as every other source with the same cap.

## Audit and scope

The new step is the weighted prefix bound for the raw prohibition matrix; the planted example also independently witnesses strictness of the broader input class. Checked that overlapping cuts use oriented counts, that the prefix meets the assumed size even for low rows, and that low columns reduce the actual degree-centered term. The auxiliary-matrix concentration and rotation are those of the spectral packing proof, crediting Huang–Tropp and Kim–Liu. No independent review, Lean, or priority claim.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/2230ffd6a2a244e6559356b30d2e5cbe17f00fd0/research/bec-exact-packing-upper-cut-hosts.md). See the [verification audit](AUDIT.md#spectral-host-packing).
