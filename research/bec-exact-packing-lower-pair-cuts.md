# Exact BEC packing with only lower pair-neighborhood cuts

**Status:** Packing theorem at the exact Bollobás–Eldridge–Catlin degree product under explicit deterministic hypotheses. Removes all global codegree upper bounds and all triple-neighborhood assumptions from the [earlier pair-cut result](https://github.com/1337isnot1337/solved-conjectures/blob/52445c7b8bf2a3e4ebebe67e3b2f5e2aced2adb/research/bec-exact-packing-pair-only-cuts.md), and extends the smaller degree range below the square root. Direct written self-audit; no independent review, Lean, priority claim, or unrestricted BEC resolution.

## Statement

Let H and F have n vertices and maximum degrees at most a and b, respectively, with
$`n/2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix positive $`\xi`$ and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$. Put $`\eta=(\log n)^{-6}`$ and $`m=\lceil a^2(\log n)^{18}\rceil`$. Suppose F satisfies both of these conditions:

1. For every T of size at least $`\eta n`$, there is a set $`E_T`$ of at most $`3m+1`$ vertices such that each vertex v outside it has at most $`(1+\eta)b|T|/n`$ neighbors in T, and any distinct pair outside it has at least $`b^2|T|/(2n^2)`$ common neighbors in T.
2. For every u of degree at least $`b/2`$, the graph induced by $`N_F(u)`$ has edge density at most one half.

Then H and F pack for all sufficiently large n. In particular, such a host complement is universal for all source graphs under the stated cap. Infinite examples have exact degree-product equality with both actual maximum degrees growing. Condition 2 is used to exclude two tentative contributors that are already in conflict, not to bound common-neighborhood sizes above.

## A tentative map of uniformly bounded multiplicity

Augment H by adding edges between pairs of nonadjacent vertices of degree below a until no such pair remains. The vertices still of degree below a constitute a clique of size at most a, so the augmented average degree is at least $`3a/4`$ for sufficiently large n. It suffices to pack this augmentation. Henceforth H denotes the augmented graph.

Put $`D=\lceil4\log(2n)\rceil`$ and $`\gamma=1/[2(D+1)]`$. A uniform tentative bijection $`\phi`$ satisfies, simultaneously for all x,u,
$`|\phi(N_H(x))\cap N_F(u)|\le D`$
with probability tending to one. Indeed for a fixed pair this count has a hypergeometric law of mean at most $`ab/n\le1`$, and its upper tail at D is at most $`(\mathrm e/D)^D`$ by the union bound over D-element subsets of the source neighborhood. In particular the resulting conflict graph C has maximum degree at most D.

Fix one exceptional set $`E_0`$ for the entire target. Uniformly over x, the tentative image of its neighborhood contains at most $`\gamma a/12`$ vertices of $`E_0`$ with probability tending to one. Again use a hypergeometric upper tail and a union bound: the mean is at most $`a(3m+1)/n=o(\gamma a)`$, and the threshold grows faster than $`\log n`$.

For any u with degree at least $`b/2`$, call a row good if it has exactly two tentative hits in $`N_F(u)`$ and the two corresponding source vertices are nonadjacent in C. One can require a fixed positive fraction of good rows for every such u. Here are the details of the only modification to the [one-round pointwise proof](https://github.com/1337isnot1337/solved-conjectures/blob/b71391b2180a0a76415d214d88515bc69c43bb79/research/bec-one-round-uniform-residual-candidacy.md). At least half the source rows have degree at least $`a/2`$, and each has probability at least $`1/(512\mathrm e)`$ of exactly two hits by its hypergeometric formula. For $`\tau=1/(4096\mathrm e)`$, there are at least $`3\tau n`$ exactly-two rows except with probability $`\exp(-\Omega(n^2/(a^2b)))`$, using transposition bounded differences of $`2a`$ when exposing the inverse image of $`N_F(u)`$. Now condition on this inverse-image set. Each exactly-two pair whose source vertices are adjacent has probability at most one half to map to a target edge, by condition 2. The expected bad count is at most half the total exactly-two count. Exchanging two images in the conditioned bijection changes the bad count by at most $`2a`$, since each exchanged source vertex belongs to at most a contributing pairs counted by rows. With the same exponential error bound the bad count is at most that conditional expectation plus $`\tau n`$. This leaves at least $`\tau n/2`$ good rows. A union bound over u permits all three properties of the tentative map simultaneously, as $`n^2/(a^2b)\ge b`$.

## One fixing and a two-sided pointwise reserve

Use the pointwise proof's local-minimum fixing rule: take independent continuous priorities, provisionally select each vertex if its priority is smaller than all its C-neighbors' priorities, and independently keep a provisional vertex y with probability $`\gamma(d_C(y)+1)`$. This produces a partial packing A, with each vertex fixed with marginal $`\gamma`$. Write X and U for the remaining sides of size h. Let $`\epsilon=\zeta\gamma^3`$ for a sufficiently small fixed positive $`\zeta`$.

The pointwise proof's concentration argument applies unchanged with this smaller tolerance. Its dependency graph has a coloring with at most $`D^2+1`$ colors, so the size and neighborhood counts have tail exponent at least the square of the deviation divided by a constant times # Exact BEC packing with only lower pair-neighborhood cuts

**Status:** Packing theorem at the exact Bollobás–Eldridge–Catlin degree product under explicit deterministic hypotheses. Removes all global codegree upper bounds and all triple-neighborhood assumptions from the [earlier pair-cut result](https://github.com/1337isnot1337/solved-conjectures/blob/52445c7b8bf2a3e4ebebe67e3b2f5e2aced2adb/research/bec-exact-packing-pair-only-cuts.md), and extends the smaller degree range below the square root. Direct written self-audit; no independent review, Lean, priority claim, or unrestricted BEC resolution.

## Statement

Let H and F have n vertices and maximum degrees at most a and b, respectively, with
$`n/2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix positive $`\xi`$ and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$. Put $`\eta=(\log n)^{-6}`$ and $`m=\lceil a^2(\log n)^{18}\rceil`$. Suppose F satisfies both of these conditions:

1. For every T of size at least $`\eta n`$, there is a set $`E_T`$ of at most $`3m+1`$ vertices such that each vertex v outside it has at most $`(1+\eta)b|T|/n`$ neighbors in T, and any distinct pair outside it has at least $`b^2|T|/(2n^2)`$ common neighbors in T.
2. For every u of degree at least $`b/2`$, the graph induced by $`N_F(u)`$ has edge density at most one half.

Then H and F pack for all sufficiently large n. In particular, such a host complement is universal for all source graphs under the stated cap. Infinite examples have exact degree-product equality with both actual maximum degrees growing. Condition 2 is used to exclude two tentative contributors that are already in conflict, not to bound common-neighborhood sizes above.

## A tentative map of uniformly bounded multiplicity

Augment H by adding edges between pairs of nonadjacent vertices of degree below a until no such pair remains. The vertices still of degree below a constitute a clique of size at most a, so the augmented average degree is at least $`3a/4`$ for sufficiently large n. It suffices to pack this augmentation. Henceforth H denotes the augmented graph.

Put $`D=\lceil4\log(2n)\rceil`$ and $`\gamma=1/[2(D+1)]`$. A uniform tentative bijection $`\phi`$ satisfies, simultaneously for all x,u,
$`|\phi(N_H(x))\cap N_F(u)|\le D`$
with probability tending to one. Indeed for a fixed pair this count has a hypergeometric law of mean at most $`ab/n\le1`$, and its upper tail at D is at most $`(\mathrm e/D)^D`$ by the union bound over D-element subsets of the source neighborhood. In particular the resulting conflict graph C has maximum degree at most D.

Fix one exceptional set $`E_0`$ for the entire target. Uniformly over x, the tentative image of its neighborhood contains at most $`\gamma a/12`$ vertices of $`E_0`$ with probability tending to one. Again use a hypergeometric upper tail and a union bound: the mean is at most $`a(3m+1)/n=o(\gamma a)`$, and the threshold grows faster than $`\log n`$.

For any u with degree at least $`b/2`$, call a row good if it has exactly two tentative hits in $`N_F(u)`$ and the two corresponding source vertices are nonadjacent in C. One can require a fixed positive fraction of good rows for every such u. Here are the details of the only modification to the [one-round pointwise proof](https://github.com/1337isnot1337/solved-conjectures/blob/b71391b2180a0a76415d214d88515bc69c43bb79/research/bec-one-round-uniform-residual-candidacy.md). At least half the source rows have degree at least $`a/2`$, and each has probability at least $`1/(512\mathrm e)`$ of exactly two hits by its hypergeometric formula. For $`\tau=1/(4096\mathrm e)`$, there are at least $`3\tau n`$ exactly-two rows except with probability $`\exp(-\Omega(n^2/(a^2b)))`$, using transposition bounded differences of $`2a`$ when exposing the inverse image of $`N_F(u)`$. Now condition on this inverse-image set. Each exactly-two pair whose source vertices are adjacent has probability at most one half to map to a target edge, by condition 2. The expected bad count is at most half the total exactly-two count. Exchanging two images in the conditioned bijection changes the bad count by at most $`2a`$, since each exchanged source vertex belongs to at most a contributing pairs counted by rows. With the same exponential error bound the bad count is at most that conditional expectation plus $`\tau n`$. This leaves at least $`\tau n/2`$ good rows. A union bound over u permits all three properties of the tentative map simultaneously, as $`n^2/(a^2b)\ge b`$.

## One fixing and a two-sided pointwise reserve

Use the pointwise proof's local-minimum fixing rule: take independent continuous priorities, provisionally select each vertex if its priority is smaller than all its C-neighbors' priorities, and independently keep a provisional vertex y with probability $`\gamma(d_C(y)+1)`$. This produces a partial packing A, with each vertex fixed with marginal $`\gamma`$. Write X and U for the remaining sides of size h. Let $`\epsilon=\zeta\gamma^3`$ for a sufficiently small fixed positive $`\zeta`$.

The pointwise proof's concentration argument applies unchanged with this smaller tolerance. Its dependency graph has a coloring with at most $`D^2+1`$ colors, so the size and neighborhood counts have tail exponent at least the square (D^2+1)`$ and the original set size. Since $`\gamma^6\min(a,b)/D^2\gg\log n`$, we can arrange simultaneously that $`|h-(1-\gamma)n|\le\epsilon n`$, and every source and target neighborhood retains all but its expected fixed count up to errors $`\epsilon a`$ and $`\epsilon b`$ respectively. For each pair outside $`E_0`$, at least half of its common neighbors remain in U. This uses the same concentration bound for sets of size at least $`b^2/(2n)`$, whose exponent dominates $`\log n`$ because $`b^2/n\ge n^{2\xi}/4`$.

For a row x of degree at least $`a/2`$, its fixed-neighbor image set $`Y_x`$ has size from $`\gamma a/3`$ to $`2\gamma a`$. Remove the images in $`E_0`$, leaving at least $`\gamma a/4`$ images. Their pairs have at least $`b^2/(4n)`$ common neighbors in U. For any integer $`0\le z\le D`$,
$`(z-1)_+\ge \frac{2}{D}\binom z2.`$
It applies to the multiplicity from these fixed-neighbor images at each target because they are a subset of the tentative images. Therefore repeated prohibitions give an overlap reserve on the row of at least
$`\frac{2}{D}\cdot\frac{\gamma^2a^2}{64}\cdot\frac{b^2}{4n}
\ge \frac{\gamma^3 n}{256}.`$

For a high-degree column u, use the good rows from the selected tentative map. For each, its two nonadjacent contributors in C are jointly fixed with probability at least $`\gamma^2`$ by the conditional priority argument in the pointwise proof: a shared neighbor compared with two priorities clears their maximum with probability at least the product of the separate clearing probabilities. Also the source row x remains unfixed if its independent thinning flag fails, with probability at least one half; x is neither contributor. Thus the expected number of remaining rows of multiplicity at least two in this column is at least $`\tau\gamma^2n/4`$. Changing one priority affects at most $`D+1`$ fixed statuses, of which each can change this statistic by at most $`a+1`$. The 2n independent priorities and flags give failure probability $`\exp(-\Omega(n/(a^2D^6)))`$ for a decrease of half its expected lower bound. Since $`a\le n^{1/2-\xi}`$, a union bound over columns proves simultaneous overlap reserve at least $`\tau\gamma^2 n/8`$ for the high-degree columns, jointly with the other requirements.

Now extend the fixed placements by **any** residual bijection. Each neighbor of a row has a target F-neighborhood in U of size at most $`(1-\gamma+\epsilon)b`$, and correspondingly each target neighbor contributes at most $`(1-\gamma+\epsilon)a`$ source possibilities in X. So the raw lower bound for every row or column is at worst $`h-(1-\gamma+\epsilon)ab\ge-2\epsilon n`$. Add the above repeated-prohibition reserves on high rows and columns; low ones already have a positive linear lower bound since their degree is below half the cap. Taking $`\zeta`$ small gives minimum candidate degree $`c_0\gamma^3n`$ for an absolute positive $`c_0`$, uniformly over residual maps.

## The same reserve on all large cuts

For $`S\subseteq X,T\subseteq U`$ with both sizes at least $`c_1\gamma^3 n`$ for a fixed positive $`c_1`$, the argument of the [earlier robust-cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/76376b3b89805a71e6c2fdf19c83f49297ba4bcd/research/bec-exact-packing-robust-common-neighborhood-cuts.md) bounds full multiplicity by
$`(1+\eta)(|S|-|S_\ell|/2)|T|+(3m+1)n,`$
where the low-degree rows form $`S_\ell`$. The error terms relative to $`|S||T|`$ are $`o(\gamma^3)`$, because $`m=o(\gamma^9 n)`$. If the low rows form at least half the cut, this leaves positive constant candidate density without overlap.

Otherwise high rows form at least half. Remove fixed neighbor images in $`E_T`$ from their sets. The number of retained pairs summed over the high rows is at least $`\gamma^2 a^2 |S_h|/72`$, by the same $`a^2`$ loss per exceptional image and $`m=o(\gamma^2 |S_h|)`$. Each pair has at least $`b^2|T|/(2n^2)`$ common neighbors in T. The bounded-multiplicity inequality from the pointwise argument gives a cut overlap reserve at least
$`\frac{2}{D}\cdot\frac{\gamma^2 a^2|S_h|}{72}\cdot\frac{b^2|T|}{2n^2}
\ge \frac{\gamma^3|S||T|}{288},`$
using $`D\le1/(2\gamma)`$, $`ab\ge n/2`$ and $`|S_h|\ge |S|/2`$. Every counted repeat is in the full conflict multiplicity, regardless of the residual bijection. Adding this reserve to number of entries minus raw multiplicity gives candidate density at least # Exact BEC packing with only lower pair-neighborhood cuts

**Status:** Packing theorem at the exact Bollobás–Eldridge–Catlin degree product under explicit deterministic hypotheses. Removes all global codegree upper bounds and all triple-neighborhood assumptions from the [earlier pair-cut result](https://github.com/1337isnot1337/solved-conjectures/blob/52445c7b8bf2a3e4ebebe67e3b2f5e2aced2adb/research/bec-exact-packing-pair-only-cuts.md), and extends the smaller degree range below the square root. Direct written self-audit; no independent review, Lean, priority claim, or unrestricted BEC resolution.

## Statement

Let H and F have n vertices and maximum degrees at most a and b, respectively, with
$`n/2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix positive $`\xi`$ and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$. Put $`\eta=(\log n)^{-6}`$ and $`m=\lceil a^2(\log n)^{18}\rceil`$. Suppose F satisfies both of these conditions:

1. For every T of size at least $`\eta n`$, there is a set $`E_T`$ of at most $`3m+1`$ vertices such that each vertex v outside it has at most $`(1+\eta)b|T|/n`$ neighbors in T, and any distinct pair outside it has at least $`b^2|T|/(2n^2)`$ common neighbors in T.
2. For every u of degree at least $`b/2`$, the graph induced by $`N_F(u)`$ has edge density at most one half.

Then H and F pack for all sufficiently large n. In particular, such a host complement is universal for all source graphs under the stated cap. Infinite examples have exact degree-product equality with both actual maximum degrees growing. Condition 2 is used to exclude two tentative contributors that are already in conflict, not to bound common-neighborhood sizes above.

## A tentative map of uniformly bounded multiplicity

Augment H by adding edges between pairs of nonadjacent vertices of degree below a until no such pair remains. The vertices still of degree below a constitute a clique of size at most a, so the augmented average degree is at least $`3a/4`$ for sufficiently large n. It suffices to pack this augmentation. Henceforth H denotes the augmented graph.

Put $`D=\lceil4\log(2n)\rceil`$ and $`\gamma=1/[2(D+1)]`$. A uniform tentative bijection $`\phi`$ satisfies, simultaneously for all x,u,
$`|\phi(N_H(x))\cap N_F(u)|\le D`$
with probability tending to one. Indeed for a fixed pair this count has a hypergeometric law of mean at most $`ab/n\le1`$, and its upper tail at D is at most $`(\mathrm e/D)^D`$ by the union bound over D-element subsets of the source neighborhood. In particular the resulting conflict graph C has maximum degree at most D.

Fix one exceptional set $`E_0`$ for the entire target. Uniformly over x, the tentative image of its neighborhood contains at most $`\gamma a/12`$ vertices of $`E_0`$ with probability tending to one. Again use a hypergeometric upper tail and a union bound: the mean is at most $`a(3m+1)/n=o(\gamma a)`$, and the threshold grows faster than $`\log n`$.

For any u with degree at least $`b/2`$, call a row good if it has exactly two tentative hits in $`N_F(u)`$ and the two corresponding source vertices are nonadjacent in C. One can require a fixed positive fraction of good rows for every such u. Here are the details of the only modification to the [one-round pointwise proof](https://github.com/1337isnot1337/solved-conjectures/blob/b71391b2180a0a76415d214d88515bc69c43bb79/research/bec-one-round-uniform-residual-candidacy.md). At least half the source rows have degree at least $`a/2`$, and each has probability at least $`1/(512\mathrm e)`$ of exactly two hits by its hypergeometric formula. For $`\tau=1/(4096\mathrm e)`$, there are at least $`3\tau n`$ exactly-two rows except with probability $`\exp(-\Omega(n^2/(a^2b)))`$, using transposition bounded differences of $`2a`$ when exposing the inverse image of $`N_F(u)`$. Now condition on this inverse-image set. Each exactly-two pair whose source vertices are adjacent has probability at most one half to map to a target edge, by condition 2. The expected bad count is at most half the total exactly-two count. Exchanging two images in the conditioned bijection changes the bad count by at most $`2a`$, since each exchanged source vertex belongs to at most a contributing pairs counted by rows. With the same exponential error bound the bad count is at most that conditional expectation plus $`\tau n`$. This leaves at least $`\tau n/2`$ good rows. A union bound over u permits all three properties of the tentative map simultaneously, as $`n^2/(a^2b)\ge b`$.

## One fixing and a two-sided pointwise reserve

Use the pointwise proof's local-minimum fixing rule: take independent continuous priorities, provisionally select each vertex if its priority is smaller than all its C-neighbors' priorities, and independently keep a provisional vertex y with probability $`\gamma(d_C(y)+1)`$. This produces a partial packing A, with each vertex fixed with marginal $`\gamma`$. Write X and U for the remaining sides of size h. Let $`\epsilon=\zeta\gamma^3`$ for a sufficiently small fixed positive $`\zeta`$.

The pointwise proof's concentration argument applies unchanged with this smaller tolerance. Its dependency graph has a coloring with at most $`D^2+1`$ colors, so the size and neighborhood counts have tail exponent at least the square of the deviation divided by a constant times # Exact BEC packing with only lower pair-neighborhood cuts

**Status:** Packing theorem at the exact Bollobás–Eldridge–Catlin degree product under explicit deterministic hypotheses. Removes all global codegree upper bounds and all triple-neighborhood assumptions from the [earlier pair-cut result](https://github.com/1337isnot1337/solved-conjectures/blob/52445c7b8bf2a3e4ebebe67e3b2f5e2aced2adb/research/bec-exact-packing-pair-only-cuts.md), and extends the smaller degree range below the square root. Direct written self-audit; no independent review, Lean, priority claim, or unrestricted BEC resolution.

## Statement

Let H and F have n vertices and maximum degrees at most a and b, respectively, with
$`n/2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix positive $`\xi`$ and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$. Put $`\eta=(\log n)^{-6}`$ and $`m=\lceil a^2(\log n)^{18}\rceil`$. Suppose F satisfies both of these conditions:

1. For every T of size at least $`\eta n`$, there is a set $`E_T`$ of at most $`3m+1`$ vertices such that each vertex v outside it has at most $`(1+\eta)b|T|/n`$ neighbors in T, and any distinct pair outside it has at least $`b^2|T|/(2n^2)`$ common neighbors in T.
2. For every u of degree at least $`b/2`$, the graph induced by $`N_F(u)`$ has edge density at most one half.

Then H and F pack for all sufficiently large n. In particular, such a host complement is universal for all source graphs under the stated cap. Infinite examples have exact degree-product equality with both actual maximum degrees growing. Condition 2 is used to exclude two tentative contributors that are already in conflict, not to bound common-neighborhood sizes above.

## A tentative map of uniformly bounded multiplicity

Augment H by adding edges between pairs of nonadjacent vertices of degree below a until no such pair remains. The vertices still of degree below a constitute a clique of size at most a, so the augmented average degree is at least $`3a/4`$ for sufficiently large n. It suffices to pack this augmentation. Henceforth H denotes the augmented graph.

Put $`D=\lceil4\log(2n)\rceil`$ and $`\gamma=1/[2(D+1)]`$. A uniform tentative bijection $`\phi`$ satisfies, simultaneously for all x,u,
$`|\phi(N_H(x))\cap N_F(u)|\le D`$
with probability tending to one. Indeed for a fixed pair this count has a hypergeometric law of mean at most $`ab/n\le1`$, and its upper tail at D is at most $`(\mathrm e/D)^D`$ by the union bound over D-element subsets of the source neighborhood. In particular the resulting conflict graph C has maximum degree at most D.

Fix one exceptional set $`E_0`$ for the entire target. Uniformly over x, the tentative image of its neighborhood contains at most $`\gamma a/12`$ vertices of $`E_0`$ with probability tending to one. Again use a hypergeometric upper tail and a union bound: the mean is at most $`a(3m+1)/n=o(\gamma a)`$, and the threshold grows faster than $`\log n`$.

For any u with degree at least $`b/2`$, call a row good if it has exactly two tentative hits in $`N_F(u)`$ and the two corresponding source vertices are nonadjacent in C. One can require a fixed positive fraction of good rows for every such u. Here are the details of the only modification to the [one-round pointwise proof](https://github.com/1337isnot1337/solved-conjectures/blob/b71391b2180a0a76415d214d88515bc69c43bb79/research/bec-one-round-uniform-residual-candidacy.md). At least half the source rows have degree at least $`a/2`$, and each has probability at least $`1/(512\mathrm e)`$ of exactly two hits by its hypergeometric formula. For $`\tau=1/(4096\mathrm e)`$, there are at least $`3\tau n`$ exactly-two rows except with probability $`\exp(-\Omega(n^2/(a^2b)))`$, using transposition bounded differences of $`2a`$ when exposing the inverse image of $`N_F(u)`$. Now condition on this inverse-image set. Each exactly-two pair whose source vertices are adjacent has probability at most one half to map to a target edge, by condition 2. The expected bad count is at most half the total exactly-two count. Exchanging two images in the conditioned bijection changes the bad count by at most $`2a`$, since each exchanged source vertex belongs to at most a contributing pairs counted by rows. With the same exponential error bound the bad count is at most that conditional expectation plus $`\tau n`$. This leaves at least $`\tau n/2`$ good rows. A union bound over u permits all three properties of the tentative map simultaneously, as $`n^2/(a^2b)\ge b`$.

## One fixing and a two-sided pointwise reserve

Use the pointwise proof's local-minimum fixing rule: take independent continuous priorities, provisionally select each vertex if its priority is smaller than all its C-neighbors' priorities, and independently keep a provisional vertex y with probability $`\gamma(d_C(y)+1)`$. This produces a partial packing A, with each vertex fixed with marginal $`\gamma`$. Write X and U for the remaining sides of size h. Let $`\epsilon=\zeta\gamma^3`$ for a sufficiently small fixed positive $`\zeta`$.

The pointwise proof's concentration argument applies unchanged with this smaller tolerance. Its dependency graph has a coloring with at most $`D^2+1`$ colors, so the size and neighborhood counts have tail exponent at least the square (D^2+1)`$ and the original set size. Since $`\gamma^6\min(a,b)/D^2\gg\log n`$, we can arrange simultaneously that $`|h-(1-\gamma)n|\le\epsilon n`$, and every source and target neighborhood retains all but its expected fixed count up to errors $`\epsilon a`$ and $`\epsilon b`$ respectively. For each pair outside $`E_0`$, at least half of its common neighbors remain in U. This uses the same concentration bound for sets of size at least $`b^2/(2n)`$, whose exponent dominates $`\log n`$ because $`b^2/n\ge n^{2\xi}/4`$.

For a row x of degree at least $`a/2`$, its fixed-neighbor image set $`Y_x`$ has size from $`\gamma a/3`$ to $`2\gamma a`$. Remove the images in $`E_0`$, leaving at least $`\gamma a/4`$ images. Their pairs have at least $`b^2/(4n)`$ common neighbors in U. For any integer $`0\le z\le D`$,
$`(z-1)_+\ge \frac{2}{D}\binom z2.`$
It applies to the multiplicity from these fixed-neighbor images at each target because they are a subset of the tentative images. Therefore repeated prohibitions give an overlap reserve on the row of at least
$`\frac{2}{D}\cdot\frac{\gamma^2a^2}{64}\cdot\frac{b^2}{4n}
\ge \frac{\gamma^3 n}{256}.`$

For a high-degree column u, use the good rows from the selected tentative map. For each, its two nonadjacent contributors in C are jointly fixed with probability at least $`\gamma^2`$ by the conditional priority argument in the pointwise proof: a shared neighbor compared with two priorities clears their maximum with probability at least the product of the separate clearing probabilities. Also the source row x remains unfixed if its independent thinning flag fails, with probability at least one half; x is neither contributor. Thus the expected number of remaining rows of multiplicity at least two in this column is at least $`\tau\gamma^2n/4`$. Changing one priority affects at most $`D+1`$ fixed statuses, of which each can change this statistic by at most $`a+1`$. The 2n independent priorities and flags give failure probability $`\exp(-\Omega(n/(a^2D^6)))`$ for a decrease of half its expected lower bound. Since $`a\le n^{1/2-\xi}`$, a union bound over columns proves simultaneous overlap reserve at least $`\tau\gamma^2 n/8`$ for the high-degree columns, jointly with the other requirements.

Now extend the fixed placements by **any** residual bijection. Each neighbor of a row has a target F-neighborhood in U of size at most $`(1-\gamma+\epsilon)b`$, and correspondingly each target neighbor contributes at most $`(1-\gamma+\epsilon)a`$ source possibilities in X. So the raw lower bound for every row or column is at worst $`h-(1-\gamma+\epsilon)ab\ge-2\epsilon n`$. Add the above repeated-prohibition reserves on high rows and columns; low ones already have a positive linear lower bound since their degree is below half the cap. Taking $`\zeta`$ small gives minimum candidate degree $`c_0\gamma^3n`$ for an absolute positive $`c_0`$, uniformly over residual maps.

## The same reserve on all large cuts

For $`S\subseteq X,T\subseteq U`$ with both sizes at least $`c_1\gamma^3 n`$ for a fixed positive $`c_1`$, the argument of the [earlier robust-cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/76376b3b89805a71e6c2fdf19c83f49297ba4bcd/research/bec-exact-packing-robust-common-neighborhood-cuts.md) bounds full multiplicity by
$`(1+\eta)(|S|-|S_\ell|/2)|T|+(3m+1)n,`$
where the low-degree rows form $`S_\ell`$. The error terms relative to $`|S||T|`$ are $`o(\gamma^3)`$, because $`m=o(\gamma^9 n)`$. If the low rows form at least half the cut, this leaves positive constant candidate density without overlap.

Otherwise high rows form at least half. Remove fixed neighbor images in $`E_T`$ from their sets. The number of retained pairs summed over the high rows is at least $`\gamma^2 a^2 |S_h|/72`$, by the same $`a^2`$ loss per exceptional image and $`m=o(\gamma^2 |S_h|)`$. Each pair has at least $`b^2|T|/(2n^2)`$ common neighbors in T. The bounded-multiplicity inequality from the pointwise argument gives a cut overlap reserve at least
$`\frac{2}{D}\cdot\frac{\gamma^2 a^2|S_h|}{72}\cdot\frac{b^2|T|}{2n^2}
\ge \frac{\gamma^3|S||T|}{288},`$
using $`D\le1/(2\gamma)`$, $`ab\ge n/2`$ and $`|S_h|\ge |S|/2`$. Every counted repeat is in the full conflict multiplicity, regardless of the residual bijection. Adding this reserve to number of entries minus raw multiplicity gives \gamma^3/576`$ for large n.

Take $`\delta=\min\{c_0,1/500\}\gamma^3`$ and $`c_1=\min\{c_0,1/500\}/4`$. Since $`h\ge n/2`$ all cuts required by [Kim–Liu Lemma 9.7](https://arxiv.org/html/2612.10346v1) are covered; its pointwise and maximum-degree conditions hold as well. Its existing three-image rotation lemma finishes the packing.

## Exact-equality examples in the enlarged range

Take even a,b with $`n=ab+a+b`$, and choose b growing as an appropriate fixed power of a greater than one, so the smaller cap is in the stated range. Start F with binomial edges of probability $`p=(b-100\sqrt{b\log n})/(n-1)`$. With probability tending to one all degrees are below b and within $`O(\sqrt{b\log n})`$ of b; all pair codegrees are $`O(b^2/n)`$ since $`b^2/n`$ grows polynomially. Thus every high-degree vertex has induced neighborhood density $`o(1)`$.

For every large T define bad pairs by failure of the lower pair threshold, and bad singletons by exceeding $`(1+\eta/2)b|T|/n`$. A specified matching of m bad pairs entails m independent lower deviations after deleting the pair endpoints from T. Their common-neighborhood counts into the remaining targets are independent binomial variables, with means asymptotic to $`b^2|T|/n^2`$ because $`m=o(|T|)`$. Its probability is at most $`\exp(-\Omega(m p^2 |T|))`$.

For m bad singletons, instead sum their **full** neighbor counts into T without deleting their vertices. This sum is a weighted sum of independent binomial edge indicators with coefficients at most two, and mean at most $`mp|T|`$. If all m singletons are bad it exceeds that mean by at least $`\eta mb|T|/(3n)`$. The usual bounded-variables Chernoff bound gives probability at most $`\exp(-\Omega(m p|T|\eta^2))`$; the double coefficient changes only the absolute constant. Both exponents dominate $`n\log n`$ in the stated range (for singletons it is of order at least $`an`$). The log of the number of T and witness lists is $`O(n+m\log n)`$. A union bound rules out both kinds of witnesses for every T. Take the endpoints of maximal disjoint families of each kind as exceptions, at most $`3m`$ vertices.

Increase one designated vertex's degree to b by adding missing edges there, with every other vertex still of degree at most b. Add the designated vertex to each exceptional set. Lower pair counts only increase. For all other vertices the upper singleton count increases by at most one, which is absorbed by the slack in the threshold. For local neighborhood density, the original neighborhood had $`o(b^2)`$ edges, and augmenting any neighborhood adds at most $`O(\sqrt{b\log n})`$ members and at most that many graph edges. This changes the induced edge count by $`o(b^2)`$. So the local density condition survives. The final F has maximum degree exactly b and the theorem applies to every source graph under cap a, including regular sources for which the actual degree product is exactly n plus one.

## Audit and attribution

This proof uses [Kim–Liu v1](https://arxiv.org/html/2612.10346v1)'s published rotation lemma, and the local-minimum and two-sided accounting proved in the linked pointwise note. The new step is to bound all tentative multiplicities first; this lets lower pair counts supply repeated prohibitions without any triple estimates. The audit checked the all-pairs hypergeometric union bound, the exception set for the full target, conditional good-row concentration, the two endpoint masks, lower pair contributions across arbitrary cuts, singleton witnesses with edge weights at most two, and the exact degree adjustment. No priority is asserted for a random universality phenomenon; see [Ferber–Nenadov](https://arxiv.org/abs/1707.07914v1). The general BEC conjecture remains open.
