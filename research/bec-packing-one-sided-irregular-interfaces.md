# Exact BEC packing across one-sided irregular interfaces

**Status:** A deterministic exact-product packing theorem for a restricted target class. It allows interface degrees to vary by a fixed fraction of the full cap. This is partial progress on Bollobás–Eldridge–Catlin, not a resolution. Direct written self-audit; no independent mathematical review, Lean verification, or priority claim.

## Statement

Retain the global degree regime, fixed number of comparable blocks, local source caps and four local host conditions of the [finite biregular block theorem](https://github.com/1337isnot1337/solved-conjectures/blob/5c1fd8ab64e39febd246c70b1112bb42d8f14d75/research/bec-finite-biregular-interface-blocks.md). In particular the graphs have order n and caps a,b, the block orders are m_i (each at least a fixed positive fraction of n), and the local source cap d_i is $`(1+O(\sqrt{\log n/a}))am_i/n`$. Write B_i for the degree cap inside target block V_i. Assume $`B_i\ge(1-\theta)b`$ and that the total degree outside a vertex's block is at most $`\theta b`$, for a sufficiently small fixed $`\theta>0`$. The total degree of every target vertex remains at most b.

Order the blocks. For j<i, let $`s_{ji}=\max_{v\in V_j}|N_F(v)\cap V_i|`$, and for $`u\in V_i`$ put $`c_{ji}(u)=|N_F(u)\cap V_j|`$. Replace biregularity by the two budget inequalities

~~~math
B_i+\sum_{j\lt i}\frac{m_j}{m_i}s_{ji}\le b,\qquad
B_i+\max_{u\in V_i}\sum_{j\lt i}c_{ji}(u)\le b.
~~~

Let $`K_{ji}`$ be the zero-one matrix of the interface with rows in $`V_j`$ and columns in $`V_i`$. Use the column-centered condition

~~~math
E_{ji}=K_{ji}-\mathbf1_{m_j} c_{ji}^{\mathsf T}/m_j,
\qquad a\|E_{ji}\|=o(\gamma_i^4m_i),
~~~

where $`\gamma_i=1/[16(D_i+1)]`$ and $`D_i=\lceil4\log(2m_i)\rceil`$. Then H and F pack for sufficiently large n at the exact global BEC product.

In particular, an interface may be regular **only on its earlier side**. In that case $`s_{ji}`$ is its earlier-side degree, and $`(m_j/m_i)s_{ji}`$ is the average of $`c_{ji}`$. Set the interior cap to b minus the largest **total** exterior degree in the current block. Both budget inequalities follow from this choice and the average bound, with no separate maximum charged for each incoming interface. The later-side degree vectors may have substantial variation.

## Proof

Use the source partition and internal augmentation from the finite block theorem. They give at most $`d_j`$ source neighbors in class j for any source vertex, and average internal degree at least $`3d_i/4`$ in class i. Write $`\xi=\max_i|d_i n/(am_i)-1|`$. Then $`\xi=o(\gamma_i^2)`$ for every i, since all block orders are comparable and $`a\ge(\log n)^{14}`$. The local product $`d_iB_i/m_i`$ lies between positive constants, $`d_i\le B_i`$ for large n, and $`d_i=O(\sqrt{m_i})`$.

Pack the classes in order. At stage i, forbid each placement conflicting with an already packed class. The number forbidden in any row is at most $`\sum_{j<i}d_js_{ji}`$; in any column it is at most $`d_i\theta b`$. By the first budget and $`ab\le n`$, the row bound is at most $`(1+\xi)\theta m_i`$, and the column bound is at most the same. Thus the allowed board has the minimum degree required for the [weighted fixing argument](https://github.com/1337isnot1337/solved-conjectures/blob/400e1b6b842d4ebb717b32fd58381105e41f6d5bf/research/bec-fixed-relative-degree-interfaces.md). Its proof uses the maximum forbidden row and column fractions, not their exact values. In particular the probability that k tested target preimages are all illegal is at most $`(q/(m_i-k+1))^k`$, where q is the maximum forbidden column size. The source and target simultaneous fixed-count tests can include all exterior neighborhoods into this block, as in the finite block theorem. Therefore we obtain a legal set of fixed entries, positive row and column repetition reserves of order $`\gamma_i^2m_i`$, and neighborhood count errors at most $`\epsilon_i d_i`$ or $`\epsilon_i b`$ with $`\epsilon_i=\zeta\gamma_i^2`$. Here $`\zeta>0`$ is a sufficiently small constant. The residual order is $`(1-\gamma_i+O(\epsilon_i))m_i`$.

For any residual bijection, each row has raw prohibition multiplicity at most

~~~math
(1-\gamma_i)\left(d_iB_i+\sum_{j\lt i}d_js_{ji}\right)+\epsilon_i b\sum_{j\le i}d_j
\le (1-\gamma_i+o(\gamma_i^2)+O(\epsilon_i))m_i.
~~~

In a column, at most b target neighbors contribute, with at most $`(1-\gamma_i+\epsilon_i)d_i`$ remaining source neighbors per contributor, including preimages from the earlier classes. This gives the same order bound. The existing repetition reserves yield a positive multiple of $`\gamma_i^2m_i`$ candidates at high rows and high columns. A row with internal degree below $`d_i/2`$ has a linear reserve from saving at least $`(1-\gamma_i)d_i B_i/2`$. A column of internal degree below $`B_i/2`$ has at most $`B_i/2+\theta b`$ contributing target neighbors, and so also has a linear reserve. No inequality comparing each individual current column's degree with the earlier-side maximum is needed.

For cuts $`S,T`$ of residual rows and targets of size at least a fixed positive multiple of $`\gamma_i^2m_i`$, internal multiplicity has the usual local singleton estimate. The contribution from each preceding class j is the cut sum of $`A_{ij}P_jK_{ji}`$, with $`A_{ij}`$ the source adjacency across these classes and $`P_j`$ the previously fixed packing. The rank-one part is at most $`d_j|S|\sum_{u\in T}c_{ji}(u)/m_j`$, since each source row has at most $`d_j`$ neighbors in class j. The centered part has absolute value at most $`a\|E_{ji}\|\sqrt{|S||T|}`$, because $`\|A_{ij}\|\le a`$ and $`P_j`$ is a permutation. In total, the centered errors are $`o(\gamma_i^2|S||T|)`$. Combine the singleton part with the rank-one terms using the second budget: before the singleton slack and error, their normalized sum is at most

~~~math
(1+\xi)\frac{a}{n}
\left(B_i+\frac{1}{|T|}\sum_{u\in T}\sum_{j\lt i}c_{ji}(u)\right)
\le 1+o(\gamma_i^2).
~~~

The proof of the cut reserve now carries over: if at least half the rows have internal degree below $`d_i/2`$, the internal singleton bound alone improves the displayed budget by a constant. Otherwise the two-hit condition gives repeat credit in at least a third of all rows, avoiding its collective exceptional set. Those repetitions are entirely internal, hence are also repetitions in the combined count. The pointwise and cut reserves and the local degree bound meet [Kim–Liu Lemma 9.7](https://arxiv.org/html/2612.10346v1), which completes this block on its legal board. For the first block the prior sums are empty and the same argument uses a complete placement board. Every cross-class conflict is checked when the later class is packed.

## An irregular equality family

Take a=b through multiples of four and $`n=ab+a+b=2m`$, so m is even. Let t be a small fixed positive fraction of b, rounded. Split the earlier block into two halves, and distinguish one half of the later block. From each earlier half to the distinguished later half use a bipartite t-regular circulant with centered norm $`O(\sqrt{t\log m})`$, as in the [spectral-interface construction](https://github.com/1337isnot1337/solved-conjectures/blob/122d6b6104747a8723239f46bf482e57e493e161/research/bec-packing-spectral-interfaces.md). The other later half gets no cross edges. The earlier vertices all have external degree t, whereas the later degrees are 2t and zero on the two halves. Subtracting the actual column means produces the vertical stack of the two centered matrices, padded with zero columns, of norm at most the square root of the sum of their squared norms. Thus the column-centered condition holds.

Choose internal caps $`b-t`$ and $`b-2t`$. The earlier balanced binomial construction works at these caps with the same two-hit tests because the local raw products remain close to one. In the earlier block attain its cap at one vertex, so the total maximum degree is exactly b; the later degree bound also holds. Use an a-regular source to attain exact product equality. The fixed target partition is outside the biregular theorem, with linear variation in later-side degrees. Moreover centering at the uniform density cannot replace column centering here: applied to the sign vector that is positive on the distinguished half and negative on the other, the uniformly centered matrix has norm at least t. In this family $`at`$ is of order m, so the old spectral error scale fails.

## Rectangular upper discrepancy suffices

The small operator norm is also optional. For each fixed q>0 assume there is an error $`\lambda_i=o(\gamma_i^2)`$, uniform over the finitely many earlier j and all tested rectangles, such that for all $`W\subseteq V_j,T\subseteq V_i`$ with both $`|W|\ge q\gamma_i^2m_j`$ and $`|T|\ge q\gamma_i^2m_i`$,

~~~math
\frac{e_F(W,T)}{|W||T|}
\le \frac{\sum_{u\in T}c_{ji}(u)}{m_j|T|}+\frac{\lambda_i}{a}.
~~~

This follows from the original norm condition by Cauchy–Schwarz but is strictly weaker. Both original degree budgets are unchanged.

For fixed S,T in the cut argument, the vector $`w=\mathbf1_S^{\mathsf T}A_{ij}P_j`$ has nonnegative entries bounded by $`d_i`$ and total at most $`d_j|S|`$. Put $`f=K_{ji}\mathbf1_T`$. The maximum of $`w\cdot f`$ under these constraints fills the largest coordinates of f to $`d_i`$ first. This follows by transferring weight from a lower coordinate to a higher one, with no decrease. Write $`L=\min\{m_j,\lfloor d_j|S|/d_i\rfloor\}`$. Because $`d_j/d_i=(1+o(1))m_j/m_i`$ and S has size at least a fixed positive multiple of $`\gamma_i^2m_i`$, the top L coordinates meet the rectangular cutoff for a suitably small fixed q. Their average is at most $`\sum_{u\in T}c_{ji}(u)/m_j+(\lambda_i/a)|T|`$. The next coordinate, if present, is no greater than that average. The saturated coordinates and a possible fractional remainder consequently give

~~~math
w\cdot f\le d_j|S|\left(\frac{\sum_{u\in T}c_{ji}(u)}{m_j}+\frac{\lambda_i}{a}|T|\right).
~~~

This also covers $`L=m_j`$, since the sum of weights is then at most $`d_im_j\le d_j|S|`$. The error is $`o(\gamma_i^2|S||T|)`$ after summing over earlier j. This is precisely the required cut estimate, without any assumption on lower discrepancy or on small rectangles. All fixing and pointwise steps are unchanged.

**Exact-degree examples that violate the norm bound.** Start with an equal-block t-regular circulant interface $`K_0`$ with centered norm $`O(\sqrt{t\log m})`$, and add all missing edges between sets of size k in the two blocks. Take $`a=b`$, $`n=2m=ab+a+b`$, and t,k small fixed positive fractions of b, rounded. Each interface degree is at most $`t+k`$. Choose the right-hand planted set disjoint from the base neighbors of one vertex x in the left-hand planted set. Then x attains $`t+k`$. Give the blocks internal cap $`b-t-k`$, attained at x by the binomial construction and adjustment above. Both degree budgets hold, including the maximum-incoming budget. An a-regular source and this target attain the exact BEC product.

On each eligible rectangle the extra upper discrepancy from the edit is at most $`k^2`$ edges, since all new column means are nonnegative increments. After density normalization and multiplication by a this is $`O(a k^2/(\gamma_i^4m^2))=o(\gamma_i^2)`$ at balanced degrees. Yet the column-centered perturbation tested on the two unit planted indicators has bilinear form at least

~~~math
k-O(tk/m+\sqrt{t\log m})-k^2/m.
~~~

Indeed at most $`tk^2/m+O(k\sqrt{t\log m})`$ base entries are present in the planted rectangle, and subtracting the new column means costs at most $`k^2/m`$ on these indicators. The old centered term loses at most another $`O(\sqrt{t\log m})`$. The new centered matrix therefore has norm $`\Omega(k)`$, violating the original norm hypothesis. A dense edit on a small part of an interface can break the operator test even while it has negligible effect on every cut used by the packing proof.

## Removing local clustering on the dense legal board

There is a second extension. Retain the degree budgets and assume the upper rectangular discrepancy bound on the smaller scale $`|W|\ge q\gamma_i^3m_j`$ and $`|T|\ge q\gamma_i^3m_i`$ for every fixed q>0, still with error $`\lambda_i=o(\gamma_i^2)`$. For example, the stronger norm estimate $`a\|E_{ji}\|=o(\gamma_i^5m_i)`$ supplies this. The local neighborhood-density bound can then be dropped in every block. Keep only the upper singleton, global two-hit and robust lower two-hit tests inside each block. The same conclusion holds. The required cut scale is smaller because the pointwise column reserve drops by one factor of $`\gamma_i`$.

### A legal-pair count without losing the rare compatible pairs

Suppress the block index and use local order m, source cap d, interior target cap B, and fixing scale $`\gamma`$. The local product $`dB/m`$ is at least a fixed positive constant and at most $`1+o(\gamma^3)`$. Let $`\kappa`$ be the fixed two-hit constant. For a near-cap vertex u, with internal degree $`k\ge(1-2\kappa\gamma)B`$, write $`\beta`$ for the fraction of nonedges among unordered pairs in its internal neighborhood. Then $`\beta\ge\kappa\gamma`$ for large m: the [no-clustering two-hit incidence argument](https://github.com/1337isnot1337/solved-conjectures/blob/830de4be9dcebab8ea4454f222bca11c2ccc0a3e/research/bec-balanced-two-hit-without-local-clustering.md) gives

~~~math
\ell[B-(1-\beta)(k-1)]\ge \kappa\gamma^2m.
~~~

Indeed for each $`\ell`$-subset of the neighborhood, at most B of its double-hit targets are inside that neighborhood, and $`B=o(\gamma^2m)`$. Averaging the resulting exterior incidences proves the displayed bound. Since $`\ell\le\gamma d/8`$ and $`dB\le2m`$, the bracket is at least $`4\kappa\gamma B`$. Its upper bound is $`(3\kappa\gamma+\beta)B`$, including the additive one for large m.

A constant forbidden-board fraction cannot be subtracted from the resulting order-$`\gamma`$ compatible-pair count. Instead fix a nonedge pair v,w in the internal neighborhood of u, in one fixed order. Count triples (x,y,z) where x is a high source row and y,z are distinct neighbors of x, with y allowed at v and z allowed at w. After source augmentation there are at least m/2 high rows, each of degree at least d/2, so the unrestricted number of triples is at least $`md^2/9`$ for large m. For each of the two prescribed columns at most $`2\theta m`$ preimages are illegal. Each such vertex appears in the designated position of at most $`d^2`$ triples: choose the incident row and then its other neighbor. For sufficiently small fixed $`\theta`$ the number of allowed triples is at least $`md^2/20`$ **for each nonedge pair**, independently of $`\beta`$.

With the tentative uniform permutation, each allowed triple has probability $`1/[m(m-1)]`$ of assigning y to v and z to w. Given those assignments, the probability that no other neighbor of x maps to the internal neighborhood of u is bounded below by a positive constant. This follows by drawing the remaining at most d images without replacement and multiplying their avoidance probabilities, since $`k/m=o(1)`$ and $`dk=O(m)`$. The successful events for the same row are disjoint: exactly two neighbors are proposed in this neighborhood, and the target pair was oriented once. Summing over the $`\beta\binom{k}{2}`$ pairs proves an expectation at least $`c\beta m`$ for the number of rows having exactly two contributors, both legal, whose target images are nonadjacent. Here c>0 is fixed because $`k\asymp B`$ and $`dB\asymp m`$. These contributors are distinct and nonadjacent in the tentative conflict graph.

The count depends only on the uniformly sampled inverse images of the k neighbors. A transposition in the exposure can change at most 2d rows, those adjacent to either exchanged source index. The bounded-difference exponent for falling below half the lower bound on the expectation is $`\Omega(\beta^2m^2/(d^2 B))=\Omega(\gamma^2m/d)`$. A union bound gives all near-cap columns simultaneously, together with the earlier initial-map tests. This uses no independence between legal entries and compatible pairs.

### Completion and witnesses

In the weighted fixing step every such compatible contributor pair is jointly fixed with probability at least $`(\gamma/4)^2`$. The row itself remains unfixed whenever its own independent thinning flag fails. The earlier squared-influence estimate $`O((D+1)^2(m+d^2B))`$ applies unchanged. With a union bound at deviation comparable to $`\gamma^3m`$, every near-cap column has reserve $`\Omega(\gamma^3m)`$. The degree and size tests now use $`\epsilon=\zeta\gamma^3`$ for a small fixed $`\zeta>0`$; the minimum exponent $`\Omega(\gamma^6 d/D^2)`$ still dominates $`\log n`$ by the global lower bound on a and the comparable block sizes.

Columns below the near-cap threshold need no pair count. The second degree budget gives at most $`B+\max\sum_{j<i}c_{ji}`$ potential neighbors at a column, so lowering its internal contribution by $`2\kappa\gamma B`$ saves order $`\gamma m`$ in available rows, even for the largest incoming degree. Source-row reserves remain unchanged. Thus the minimum candidate degree is $`\Omega(\gamma^3m)`$. Test cuts at the corresponding $`\gamma^3m`$ scale. The singleton exceptional error remains $`o(\gamma^2|S||T|)`$ since $`(J+1)dB=O(Jm)`$ with $`J=o(\gamma^8m)`$. The two-hit cut reserve still has density $`\Omega(\gamma^2)`$; the bad-row count $`O(Md)`$ is negligible on these cuts. The same vector saturation bound applies with the new rectangular cutoff. Use the rotation lemma with parameter a sufficiently small constant times $`\gamma^3`$, then iterate.

The planted dense interface from the preceding example still satisfies the stronger rectangular condition: replace $`\gamma^4`$ in its perturbation density calculation by $`\gamma^6`$, which is harmless at balanced degrees. One can simultaneously violate the former local clustering condition. In one interior, plant a clique C of size $`\lceil0.8B\rceil`$. On each edge outside C use independent probability $`(B-100\sqrt{B\log m})/(m-1)`$. For each edge from C to its complement use independent probability

~~~math
\frac{B-(|C|-1)-100\sqrt{B\log m}}{m-|C|}.
~~~

For large balanced orders these probabilities lie between $`B/(8m)`$ and $`B/(m-1)`$. Every degree is at most B with high probability by the degree margin and Chernoff bounds; vertices of C already have degree at least $`|C|-1`$. Every such vertex has neighborhood density at least $`\binom{|C|-1}{2}/\binom{B}{2}>1/2`$ for large m.

For the local upper singleton test, charge C to the exceptions and dominate the random edges by the binomial graph of probability $`(B-100\sqrt{B\log m})/(m-1)`$. The usual witness bound on half the exception budget applies, and $`|C|=o(J)`$ at balance. For either two-hit test discard C as a possible destination. Given disjoint Y,T with eligible T, at least $`(1-o(1))|T|`$ destinations remain. Each has an independent probability at least $`\binom{\ell}{2}(B/(8m))^2(1-B/(m-1))^{\ell-2}`$ of exactly two neighbors in Y. For the equality example with t,k sufficiently small this lower bound exceeds $`4\kappa\gamma^2`$ for all large m: use $`dB/m\ge0.8`$, $`\ell\ge\gamma d/9`$, and $`\ell B/m=o(1)`$. The same single-set and disjoint-witness Chernoff estimates as before give both local two-hit tests. Keep the untouched earlier interior attaining cap at the designated interface vertex, so both actual graph caps attain equality. The new theorem permits, in the same exact-degree family, a dense planted interface that breaks the norm hypothesis and an interior that breaks the local clustering hypothesis.

The pointwise improvement uses a count over rows for each fixed pair of target labels. This differs from discarding all illegal contributors after finding compatible pairs, which gives no usable bound at order $`\gamma`$.

## Audit and prior art

The new steps are separate degree budgets for row maxima and cut averages, centering by actual incoming degrees, and an upper-discrepancy criterion derived by sorting saturated source cut weights. Checked matrix orientation, legal-board budgets, coefficient cancellation, and both equality constructions. The no-clustering audit also checked admissible triples for each target pair, disjointness of exact-two events, injective exposure, and the planted-clique witnesses. The uniform-marginal and rotation inputs build on Kim–Liu; their v1, Section 14.3, still separates the unrestricted exact case with both degrees growing from the results proved there. [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) also treats the large-order bounded-degree exact regime. [Győri–Kostochka–McConvey–Yager](https://doi.org/10.1016/j.disc.2016.03.001) is prior work on list packing. The specific sufficient host conditions here do not cover arbitrary irregular interfaces; a bounded source check does not establish priority.
