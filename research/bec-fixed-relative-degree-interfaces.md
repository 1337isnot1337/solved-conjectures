# Exact BEC packing across interfaces of fixed relative degree

**Status:** An exact-product packing theorem for two expanding blocks joined by a spectrally controlled regular interface of degree a fixed positive fraction of the target cap. Direct written self-audit. No independent review, Lean, priority claim, or unrestricted BEC resolution.

The [earlier spectral transfer](https://github.com/1337isnot1337/solved-conjectures/blob/122d6b6104747a8723239f46bf482e57e493e161/research/bec-packing-spectral-interfaces.md) charges every forbidden placement to a small board budget. Here the board can forbid a fixed fraction of entries. The key is a uniform-marginal fixing rule supported on the board, and complementary internal and external degree caps whose total, after fixing, remains at the exact product scale.

## Statement

Let the two graphs have order $`n=2m`$, source cap a and target cap b, with

~~~math
(\log n)^{14}\le a\le b,\qquad 0.9n\le ab,\qquad (a+1)(b+1)\le n+1.
~~~

Split the target F into equal blocks $`F_1,F_2`$ of order m. Let $`b_0=b-t`$, and assume the induced maximum degrees are at most $`b_0`$ while the interface is bipartite t-regular with matrix $`K=(t/m)J+E`$. Here $`t/b`$ lies between two fixed positive constants $`\vartheta_0,\vartheta_1`$, with $`\vartheta_1`$ sufficiently small absolutely. Put

~~~math
d=\left\lceil a/2+10\sqrt{a\log n}+10\log n\right\rceil,\qquad
D=\lceil4\log(2m)\rceil,\qquad \gamma=1/[16(D+1)].
~~~

Assume $`d\|E\|=o(\gamma^4m)`$. In each induced target block, require the four host conditions of the [balanced two-hit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/50aeb35671bce9fe02a57ac7d70532cf0d417a3d/research/bec-exact-packing-balanced-two-hit-expansion.md), at local order m, source cap d, target cap $`b_0`$, and the fixing scale $`\gamma`$ specified here. All its other definitions, including the two-hit test set size and exception budgets, use these local parameters. Then H and F pack for large n.

## A source split and the dense placement board

A uniform equal partition $`X_1,X_2`$ of the source has, with high probability, at most d neighbors of every source vertex in **each** part, by the hypergeometric upper tail and a union bound. Fix such a partition. Augment each induced source graph within cap d so it has average degree at least $`3d/4`$, by making the vertices still below cap a clique as in the earlier proof. This does not add any cross edges. The augmented graph still has at most d neighbors of any source vertex in either part. Also $`db/m\le1+o(\gamma^2)`$ since $`a\ge(\log n)^{14}`$ and the exact global product holds.

Pack the first source class against its target block by the balanced theorem, with no external restrictions yet. Indeed $`d b_0/m`$ is bounded below by one half, and the fixed fractional reduction $`t/b\ge\vartheta_0`$ makes $`(d+1)(b_0+1)\le m+1`$ eventually. The smaller constant multiple of $`1/\log m`$ used for the host test scale is valid in the proof of that theorem: its inequalities use only its stated two-hit tests and uniform marginal at the chosen scale, with fixed positive constants, and logarithmic concentration dominates the required union bounds.

For the second block let L be the board forbidding entries that conflict with already placed first-block vertices. Each row and column is missing at most dt entries, using the degree bounds into each source class and the interface degree. Thus L has minimum degree at least $`(1-\vartheta)m`$ for a fixed small $`\vartheta`$ (as small as needed by choosing $`\vartheta_1`$).

## Uniform marginal weights on the legal board

There is a doubly stochastic matrix M supported on L, with every allowed entry between $`1/(4m)`$ and $`2/m`$ for small fixed $`\vartheta`$ and large m. Take the marginal matrix of a uniform perfect matching of L, which exists by its minimum degree. To bound an allowed entry xu above, consider any matching containing it. Swapping its assignments at x and a vertex y gives a matching not containing xu for at least $`(1-2\vartheta)m-1`$ choices of y, since both new entries must be allowed. The inverse swap is unique in the resulting matching. For the lower bound, given a matching not containing xu, let y be the preimage of u and let v be the image of x. There are at least $`(1-2\vartheta)m-2`$ other vertices z for which the rotation assigning x to u, y to the old image of z, and z to v uses legal entries. A resulting matching containing xu has at most $`m^2`$ predecessors under this operation, one for each choice of y,z. Counting proves the two bounds.

Use a uniform tentative map $`\phi`$ of the second source block, without conditioning it to be legal on L. Its conflict graph C inside the block has maximum degree at most D with high probability, by the same hypergeometric tail as before. Given this map, select the local minima of independent priorities on C, and retain a provisional vertex x with independent probability

~~~math
\gamma m M_{x,\phi(x)}(d_C(x)+1).
~~~

This is at most one half by the M upper bound. Its conditional marginal for fixing x is $`\gamma m M_{x,\phi(x)}`$. Thus every fixed entry is legal and the fixed set has no internal conflict. Averaging over the tentative map gives uniform marginal $`\gamma`$ on both sides.

## Simultaneous neighborhood tests and local overlap

For any predetermined set of source indices of size at most d, the conditional expected fixed count is $`\gamma`$ times the sum of the values $`mM_{x,\phi(x)}`$ on that set. The sum has mean the set size, and transposition coupling gives a conditional range bound at most 4 while exposing images of the tested indices. The inverse permutation gives the same result for target tests of size at most b. Hence with high probability all such tested conditional means differ from $`\gamma`$ times their set sizes by at most $`\epsilon d/2`$ or $`\epsilon b/2`$, respectively, with $`\epsilon=\zeta\gamma^2`$ for a small fixed $`\zeta>0`$. Include neighborhoods of vertices from **both** blocks intersected with the current block, and include the whole second side. The exponents are of order at least $`\gamma^2\min(d,b)`$ for the degree tests.

Conditional on this tentative map, the local-minimum indicators retain the dependency coloring by at most $`D^2+1`$ colors even with nonuniform thinning. The same Hoeffding–Hölder estimate therefore gives simultaneous actual fixed-count errors $`\epsilon d,\epsilon b,\epsilon m`$. For every test set of targets with two hits from any fixed-size Y, its conditional expected fixed fraction is at most $`2\gamma`$. The global two-hit condition and the same dependency estimate imply at least half of all such test sets remain unfixed, using a union bound over the at most $`m^\ell`$ choices of Y. Thus each high source row has its previous fixed-neighbor two-hit reserve.

For high targets in the second block we also need many exactly-two rows with **both proposed entries legal** and with their contributor pair nonadjacent in C. As before the conditioned degree sampling gives at least $`3\tau m`$ exactly-two rows, for an absolute $`\tau>0`$, and at least $`\tau m/2`$ have contributors nonadjacent in C by the local clustering condition and transposition concentration. The number of tentative illegal entries with targets in a prescribed high target's neighborhood is at most $`\varepsilon_0b`$ simultaneously for small fixed $`\varepsilon_0`$: for any k specified targets the probability that all their preimages are illegal is at most $`(dt/(m-k+1))^k`$. Union bound over subsets, using $`\vartheta_1`$ sufficiently small relative to $`\varepsilon_0`$. Each removed contributor spoils at most d exactly-two rows, so for $`\varepsilon_0`$ sufficiently small there remain at least $`\tau m/4`$ compatible rows with both entries legal. These initial-map events and the conditional-mean events hold jointly with high probability.

For each retained compatible contributor pair, joint fixing has probability at least $`(\gamma/4)^2`$: the provisional selections are positively correlated by the common-neighbor comparison, and each legal marginal is at least $`\gamma/4`$. The affected source row remains unselected whenever its independent thinning flag fails, which has probability at least one half and is independent of these two selections. The localized squared-influence bound from the balanced theorem, with contributor set $`\phi^{-1}(N_{F_2}(u))`$, now gives simultaneous overlap reserve $`\Omega(\gamma^2 m)`$ for high columns, since the failure exponent is $`\Omega(m/(d D^6))`$. High rows have reserve of the same order by the preceding two-hit argument.

## All residual bijections and the exact product

Write X,U for the remaining second-block sides, of size $`h=(1-\gamma+O(\epsilon))m`$. For any residual map, a row's internal source neighbors contribute at most $`d[(1-\gamma)b_0+\epsilon b]`$ prohibited targets as a crude sum. Its first-block neighbors contribute at most $`d[(1-\gamma)t+\epsilon b]`$ because the external target neighborhoods were also included in the fixed-count tests. Thus the total raw budget is at most $`(1-\gamma)db+2\epsilon db`$. A column has internal and external target-neighbor counts totaling at most b. Each preimage, even in the first class, has at most $`(1-\gamma+\epsilon)d`$ neighbors in X by the source tests, so its raw budget is at most $`(1-\gamma+\epsilon)db`$. Both budgets are at most $`h+O(\epsilon m)+o(\gamma^2m)`$. The overlap reserves handle high rows and columns. For low source rows the internal term saves a positive constant fraction since $`b_0`$ is close to b, and low target columns have a positive linear reserve by their reduced internal degree and the small interface degree. Hence minimum candidate degree is a positive multiple of $`\gamma^2m`$.

For large cuts, internal multiplicity uses the singleton upper estimate of the expanding block, paying an $`o(\gamma^2|S||T|)`$ exceptional error. The external multiplicity equals a cut sum of $`B P K`$, with B the source adjacency to the first class and P its completed permutation. The main term is at most $`dt|S||T|/m`$ and the error at most $`d\|E\|\sqrt{|S||T|}=o(\gamma^2|S||T|)`$ at cut sizes at least a fixed positive multiple of $`\gamma^2m`$. Combined with the internal main term at most $`db_0(1+\eta)|S||T|/m`$, this is at most $`(1+o(\gamma^2))|S||T|`$. If at least half of S are low internal rows the smaller internal degrees give constant deficit directly. Otherwise the fixed-neighbor two-hit cut condition in the second block gives $`\Omega(\gamma^2|S||T|)`$ repeat credit on the high rows, by the same collective exception budget as in the balanced proof. This supplies the cut bound for all residual maps. The candidate board also forbids every first-block conflict, and the fixed entries in the second block obey it. Apply [Kim–Liu Lemma 9.7](https://arxiv.org/html/2612.10346v1) to finish.

## Exact balanced examples

Take $`a=b`$ even, $`n=ab+a+b`$, and choose $`t`$ to be a small fixed fraction of b, rounded. Each interior may be constructed by the balanced random-host argument using degree cap $`b_0`$ and source cap d. Its hypotheses in the probability calculation require only local raw product bounded by a constant and at least $`m/2`$, which holds. Give the interiors actual maximum degree $`b_0`$ by the usual adjustment. For the interface take the regular bipartite circulant of the [spectral-interface construction](https://github.com/1337isnot1337/solved-conjectures/blob/122d6b6104747a8723239f46bf482e57e493e161/research/bec-packing-spectral-interfaces.md) with $`\|E\|=O(\sqrt{t\log m})`$. Then $`d\|E\|=o(\gamma^4m)`$. The total target maximum is exactly b, attained at a vertex with interior degree $`b_0`$, and an a-regular source gives actual product equality. The interface is now of order b, not polylogarithmically smaller.

## Audit and attribution

Kim–Liu supply the original uniform-marginal viewpoint and rotation lemma. [Győri–Kostochka–McConvey–Yager](https://doi.org/10.1016/j.disc.2016.03.001) give the earlier list-packing model; the legal-board claim here is restricted and does not replace their results. The audit checked two-way matching counts for the fractional weights, test-set concentration under a nonuniform conditional marginal, preservation of contributor pairs after board restrictions, and the complementary internal/interface budgets for all residual bijections. No unrestricted conclusion, independent review, or priority claim.
