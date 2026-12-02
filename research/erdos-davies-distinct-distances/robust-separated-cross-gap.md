# Robust separated cross-distance gap

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The previous [explicit gap](explicit-separated-cross-gap.md) required a palette covering **every** cross edge. This note treats partial palettes. The constants are not optimized.

**Theorem.** Let $`A,B`$ have $`m\ge101`$ points each, with no repeated length within any cross row or column. Let $`r,s`$ be their diameters and $`L`$ their centroid separation. If $`(r+s)/L\le 5\cdot10^{-5}`$, then no palette of at most $`(1+10^{-6})m`$ exact lengths covers at least $`(1-10^{-12})m^2`$ cross edges.

### Shared labels, not exceptional labels

Use squared lengths. Suppose every pin misses the proposed palette $`P`$ on at most $`h`$ edges in the current block. For two rows of length $`b`$, each has $`b-h`$ or more distinct labels from $`P`$. Their intersection contains at least $`2b-2h-|P|`$. Thus the fraction of unmatched entries is at most
```math
\theta_b=(|P|-b+2h)/b .
```
Use $`\theta_a`$ for columns of length $`a`$. Matching all shared labels shows that for any real function on the full squared-length interval, the difference of its row averages is at most $`\theta_b`$ times its oscillation there. This includes values on edges outside $`P`$: they need not belong to any small palette. Consequently the row and column means oscillate by at most $`\theta_b D,\theta_a D`$, where $`D`$ is the squared range of **all edges** in the block. In the exact decomposition $`d_{pq}=\alpha_p+\beta_q-L^2-2u\cdot v`$, the mixed term has zero mean in each row and column. In particular
```math
D\le(\theta_a+\theta_b)D+4rs
```
with the current subcell diameters $`r,s`$. The same matching argument with $`d\mapsto |d-c|`$, first with a fixed row center and then with the true center, gives row mean absolute deviation oscillation at most $`2\theta_b D`$.

### Passing to a regular block

Write $`M`$ for the original population. Delete on each side the vertices with more than $`10^{-6}M`$ original edges outside $`P`$; the total number of bad edges allows at most $`10^{-6}M`$ deletions per side. Trim to a common size $`k\ge(1-10^{-6})M`$, so $`k\ge100`$, and put $`h=10^{-6}M<2\cdot10^{-6}k`$. Further restriction never increases the **absolute** missing-edge budget $`h`$ of any remaining pin. We have $`|P|\le(1+3\cdot10^{-6})k`$. The new centroid separation is at least $`L-r-s`$, so the new ratio $`\lambda`$ of the sum of diameters to separation is at most $`10^{-4}`$.

Hereafter use the diameters $`r,s`$ and centroid separation of the regular block. Its full squared range satisfies $`D\le 8rs`$ by the shared-label estimate with $`\theta_k<7\cdot10^{-6}`$. In the proof of the [pinned-deviation inequalities](near-saturated-cross-blocks.md#2-centered-mean-absolute-deviations), use $`\theta_k`$ in place of the original slack fraction. This substitution is valid in every occurrence: mean oscillations cost at most $`\theta_k D`$, and comparing deviations costs at most $`2\theta_k D`$ by matching. Hence the longitudinal offsets are at most $`\lambda r/2,\lambda s/2`$, respectively, and the two transverse mean inequalities hold with $`H\le16\theta_k+\lambda^2/2<0.001600005`$.

### No collapse, even with missing edges

Use the [asymmetric trim](explicit-separated-cross-gap.md#1-asymmetric-trimming-forces-nonnegligible-transverse-means). If one normalized transverse mean is at most $`0.006`$, say in $`A`$, retain at least $`0.90k`$ points $`A'`$ of diameter $`r'\le(0.12+\lambda)r`$. Take $`B'`$ of minimum diameter $`s'`$ among subsets of size $`\lfloor0.75k\rfloor\ge0.74k`$. The shared-label coefficients for the two populations now sum to at most
```math
\frac{1.000007-0.74}{0.74}+\frac{1.000007-0.90}{0.90}<0.47 .
```
The full squared range $`D'`$ in the trimmed block is therefore less than $`8r's'`$. The set $`P'`$ of palette labels realized in that block has at least $`0.90k-h`$ entries, by a column. At any pin of the original regular block, at most $`h+|P\setminus P'|<0.101k`$ cross edges miss $`P'`$. Thus the two $`A`$-diameter pins see at least $`0.798k`$ common points in $`B`$ with both squared lengths in the interval of width $`D'`$. The same two-pin inverse as before bounds their diameter by $`(1+3\lambda)D'/r<s'`$, contrary to the definition of $`B'`$. In particular both normalized transverse means exceed $`0.006`$.

### No dimers, even with missing edges

Now the [iteration and two-band separation](explicit-separated-cross-gap.md#2-the-pinned-deviations-force-two-narrow-balanced-lobes) apply verbatim to the full squared distance matrix. Their prerequisites are the longitudinal bound, the bound on $`H`$, and oscillation of the sum of the row-only and column-only terms at most $`2\theta_k D\le0.0016rs`$; no assumption about the number of distinct exceptional labels is needed. The result is four lobes of size at least $`0.49k`$ and diameter at most $`0.01`$ of their cell diameter, with disjoint numerical bands for the same-sign and opposite-sign pairs. Each band contains at least $`0.49k-h`$ labels of $`P`$ by any row into its corresponding lobe. Since the bands are disjoint, each contains at most $`0.510005k`$ labels of $`P`$.

Trim all lobes to the same population $`j\ge0.49k`$. For any resulting lobe pair the two mean-oscillation bounds hold with coefficient
```math
\theta_j\le\frac{0.510005k+2h}{0.49k}-1<0.05,
```
using only the portion of $`P`$ in its band. The [two-receiver inequality](cross-palette-dimer-obstruction.md#1-two-receiver-directions-below-the-three-halves-threshold) depends on the slack solely through the two mean oscillations: if they are at most $`\theta_j D`$, its proof applies with $`\epsilon=\theta_j`$. Swap the original regular cells if necessary to take $`r\le s`$, choose one source lobe in $`A`$ and both receiver lobes in $`B`$. As in the explicit proof the receiver determinant is $`\kappa\ge0.9s/L`$, the new centroid distances exceed $`0.99L`$, and the source diameter is at most $`0.01r\le \kappa\min L_j/8`$. The inequality's right side is at most
```math
\frac{8}{0.9s/L}\,\frac{2(0.05)(0.01s)}{0.9(0.99L)}<0.01,
```
contrary to its left side of one. This proves the robust gap.

### What it rules out and what remains

In any sequence of equally populated separated cells with $`(r+s)/L\to0`$ and $`m\to\infty`$, palettes of size $`m+o(m)`$ leave a fixed positive fraction of the edges uncovered, even when the omitted edges generate arbitrarily many different lengths. This closes the gap between full and almost-full local saturation. The coarse synchronization lemma only supplies $`O(m)`$ common labels on a positive fraction of edges, not $`m+o(m)`$ labels on $`1-o(1)`$. No global near-floor improvement or proof of #657 follows.
