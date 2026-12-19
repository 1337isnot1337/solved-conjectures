# Bollobás–Eldridge–Catlin: cap-ratio-free asymmetric packing without a degree-population bound

**Status:** Proved an exact structured BEC theorem at arbitrary growing cap ratios. One graph has open-neighborhood defect below the half-cap bound; the other is additively near-regular with any fixed linear neighborhood defect. No degree gap, moderate-population condition, mean-deficit condition, part counts or supplied partition. At all orders satisfying the exact product threshold. Direct written self-audit only; no independent review, Lean, priority claim or unrestricted resolution.

Let H and F have degree caps plus one $`A,B`$, both sufficiently large, and order $`n\ge AB-1`$. In H each open neighborhood misses at most $`\rho A`$ unordered pairs for fixed $`0\le\rho<1/2`$. In F every vertex has degree at least $`B-1-D`$ and at most $`B-1`$, and every open neighborhood misses at most $`CB`$ pairs, for fixed $`C,D`$. Then H and F pack. This removes cap comparability from the [one-orientation theorem](bec-asymmetric-no-moderate-population.md).

## Recognition and bounded-order offsets

Recognize H by the [half-cap pivot theorem](bec-half-cap-neighborhood-defect.md), yielding regular part orders $`m_i\in[\kappa A,A]`$, at most one small special part, and small weighted exterior exposures. Recognize F by the [bounded-error theorem](bec-bounded-error-recognition.md), yielding orders $`B+t_j`$ with $`|t_j|\le w`$ and fixed exterior maximum E. Only F supplies pair pins, and the only H pins are the special-row labels. Parameters $`\kappa`$ and the exposure tolerance can be chosen independently of the ratio.

If $`n\ge A(B+w)`$, the simple grid gives packing as in the one-orientation proof. Otherwise put $`\delta=n-AB`$, so $`-1\le\delta<Aw`$. H count $`P=B+p`$ has $`p\ge0`$, and F count Q satisfies

~~~math
Q=A+O(1+A/B),\qquad Q/A=1+o(1).
~~~

Indeed $`(AB-1)/(B+w)\le Q\le n/(B-w)<A(B+w)/(B-w)`$. Write $`d_i=A-m_i`$, $`U=\sum_j(t_j)_+`$ and $`D_F=\sum_j(t_j)_-`$. Their identities are $`\sum_i d_i=Ap-\delta`$ and $`U-D_F=n-BQ`$. Book all U nominal F pairs, one per selected doubled cell. The target's deletion demands are $`c_j=p+(t_j)_-`$ and a column with double cells has demand p.

## Row quotas and balanced F carrier exposures

Use the row formulas of the [one-orientation theorem](bec-asymmetric-no-moderate-population.md): if $`Q=A+z\ge A`$, give row i a double quota $`f_i`$ and deletion demand $`d_i+z+f_i`$. If $`Q=A-q<A`$, start with $`f_i^0=(q-d_i)_+`$ doubles and $`b_i=(d_i-q)_+`$ deletions. The baseline sum $`B_0=\sum_i b_i`$ satisfies $`B_0\le pQ`$ by $`(d_i-q)_+\le(Q/A)d_i`$ and $`\delta\ge-1`$. Add $`pQ-B_0`$ ordinary tokens and $`D_F`$ deficit tokens. Each token adds one double and one deletion in its row, so the ordinary layer of row demands sums to $`pQ`$. Moreover $`U=Bq+\delta+D_F\ge Bq-1`$ in this case, and the total double demand is U. The H special row gets no pairs or tokens.

If p is above a fixed threshold, allocate the extra objects evenly over regular H rows. If p is bounded, use only regular rows with $`d_i\le L_1(1+A/B)`$ for a fixed sufficiently large $`L_1`$. At least half the H rows are eligible because $`\sum_i d_i\le Ap+1`$ and $`P\ge B`$. Increase $`L_1`$ to include every row having $`f_i^0>0`$. For bounded p we call these rows light. The maximum row double quota S, using separate equitable allocation of the two kinds of tokens in the lower-count case, satisfies

~~~math
S=O(1+U/B)=O(1+A/B)=o(A).
~~~

In the lower-count case, if deficit tokens number no more than the number of eligible rows, assign them to distinct eligible rows; otherwise allocate them with per-row load at most $`1+2D_F/B`$. In the upper-count case with bounded U, use distinct eligible rows. When $`z=0`$, $`\delta=-1`$ and $`p=0`$, avoid the unique deficit-one row. When $`z=0`$, $`\delta=-1`$ and $`p=1`$ with a special row, use zero-deficit regular rows if there are at least U.

To realize the quotas, if $`U<B/4`$ then $`Q\ge A`$ (otherwise $`U\ge B-1`$). Choose distinct eligible rows for all pairs. For $`U\ge B/4`$, use the [load-balanced fixed-size swap lemma](https://github.com/1337isnot1337/solved-conjectures/blob/8469e0208f7918630b17ba9bf96964394e0401b6/results/bec-matched-triangle-factors/BOUNDED-ERROR-NO-CAP-RATIO.md). The F pair-object conflict degree is at most $`w+2E`$ and there are no forbidden assignments. Since $`SB=O(U)`$, the ordinary swap exclusions are $`o(U)`$ and a fixed load bound on the number of incidences from F pins in each H carrier into each original F part can be enforced with the same proof. In the distinct-carrier case that load is automatically bounded by $`2E`$. This is how the potentially growing count S ceases to affect the unary pin bound.

## Deletion cuts

For a subset of k H rows, with F double cells excluded, unrestricted capacity before exclusions is $`kQ`$ when $`k\le p`$, and $`pQ+T_k`$ when $`k>p`$, where

~~~math
T_k=\sum_j\min\{k-p,(t_j)_-\}.
~~~

In the latter range $`T_k\ge \min(k-p,D_F)`$ and $`T_k\ge D_F/w`$ (take $`w\ge1`$). Exclusions cost at most $`Sk`$. If $`k\ge p+w`$ all capacity is available. For $`1\le k\le p`$, regular rows have at least $`\kappa A`$ of slack from Q before bounded-in-relative-size extra loads; the one special row contributes at most Q, and it has no exclusions when alone. Thus the $`kQ`$ cuts work using $`S=o(A)`$. When $`p<k<p+w`$ and p is above a fixed threshold in terms of $`\kappa,w`$, the margin

~~~math
(k-1)\kappa A-(k-p)Q-2Sk
~~~

is positive. This proves these cuts exactly as before: $`k-p<w`$, $`Q=A(1+o(1))`$, and $`S=o(A)`$. No bound on $`A/B`$ was used.

In the remaining range p and k are bounded. If a selected row carries a double it is light, and its deletion demand is $`O(1+A/B)=o(A)`$: use the light bound, bounded p, $`|Q-A|=O(1+A/B)`$ and the load estimate. Let $`\ell`$ be the number of carriers in the selected subset. Exclusions cost nothing when $`\ell\le k-p`$, since they only touch positive columns of demand p. If $`\ell>k-p`$, at most $`p-1`$ noncarrier rows contribute, hence row demand at most $`(p-1)Q+o(A)`$, which is below $`pQ-Sk`$. It remains to prove the cuts with $`\ell\le k-p`$.

- **Lower count.** Selected ordinary deletion demand is at most $`pQ`$ by its total. If the deficit tokens are distinct, their selected contribution is at most $`\min(\ell,D_F)\le T_k`$. Otherwise $`D_F`$ exceeds the number of eligible rows, at least $`B/2`$ up to a fixed rounding loss. The selected token contribution is then $`O(kD_F/B)=o(D_F)`$ and is at most $`T_k`$ for large B.
- **Upper count.** The excess of selected row demand over $`pQ`$ is at most $`(k-p)z-\delta+\sum_{\rm selected} f_i`$. Since k is bounded, this is at most $`c(1+z+U/B)-\delta`$ for a fixed c. If this bound is positive, use $`\delta=U+Bz-D_F`$ to obtain $`U+Bz\le 2(D_F+c)`$ for large B. The excess is then at most $`c+1+2c(D_F+c)/B`$. For $`D_F`$ above a sufficiently large fixed threshold this fits $`T_k\ge D_F/w`$. For bounded $`D_F`$, the positive-bound case has $`z=0`$ and bounded U as B grows. Use the selected distinct carrier rows, so the excess is at most $`\ell-\delta`$. If $`\delta\ge0`$ this is at most $`\min(k-p,D_F)`$ since $`U=\delta+D_F`$. At $`\delta=-1`$ and $`\ell<k-p`$, use $`T_k\ge\ell+1`$ since $`D_F=U+1`$. Finally let $`\delta=-1`$ and $`\ell=k-p`$ (exactly p noncarrier rows). If at least one of these p rows is regular, then saving $`\kappa A`$ from its maximum deficit pays for the light carriers. For $`p=0`$, the only carriers used are zero-deficit rows and demand is $`\ell\le T_k`$. If $`p=1`$ and the sole noncarrier is special, either the carriers have zero deficit or fewer than U regular rows have zero deficit. In the latter case $`\sum_{\rm regular} d_i\ge P-1-U=\Omega(B)`$; this sum equals $`m_{\rm special}+1`$. Thus the special row has a growing saving versus A while the bounded number of carrier deficits is $`O(1+A/B)`$ in general. For this endpoint choose the carrier rows with **smallest deficits** among regular rows. The sum of deficits in any selected group of at most U chosen carriers is at most $`U(m_{\rm special}+1)/(P-1)`$. For large B this is at most $`m_{\rm special}`$ (if $`m_{\rm special}\ge1`$), so base deficit in the subset is at most A. The total demand then fits $`A+T_k`$. This last choice preserves lightness by the averaging bound for the U smallest regular deficits.

Integral bipartite flow gives a deletion graph avoiding all double cells. Pins from every F carrier are independent in F and the H special row can be pinned in distinct opposite columns.

## Weighted packing at an arbitrary ratio

For H the only pins are special labels, at most one per F column; all H unary and weighted exterior charges are small by [half-cap extraction](bec-half-cap-neighborhood-defect.md). For F the free pools are $`B-O(1)`$, and the balanced load ensures that a fixed free position sees $`O(1/B)`$ unary mass from adjacent F pins in its H carrier. A fixed free F label has at most E exterior neighbors and each pinned one forbids at most two positions in a row, so its unary mass is also $`O(1/B)`$. A simple singleton or an F-nonedge double excludes all internal–internal collisions. Mixed collisions with exterior pins are removed by the unary bans and independence.

For an exterior–exterior collision at a fixed anchor, sum first over any pinned label at the other position. If it is an F pin, there are at most E choices, each prescribing a position whose H exterior free-neighbor weight is small. If it is an H pin, sum instead over the F free neighbor labels (at most E): the original F part of each contains at most one H pin, so the total is $`O(E/B)`$. If both other labels are free, use the product of the two exterior free-neighbor sums and at most two shared positions per label pair. No position is doubly pinned. These uniform coordinate bounds give the [canonical injection pin argument](bec-asymmetric-no-moderate-population.md) without any ratio condition.

The [small-clique exception recognition](bec-half-cap-bad-clique-number.md) can replace the strict H defect condition: require an arbitrary fixed linear envelope on all H neighborhoods and sufficiently small linear clique number in the subgraph of vertices above the half-cap defect bound. Its proof gives exactly the same cap-sized pivot partition and exposures; all subsequent steps here depend only on those outputs.

**Audit and attribution.** Checked the integer lower-count baseline, the deficit-token dispersion when $`A/B`$ grows, the one exceptional row cut with smallest-deficit carriers, the swap load with unbounded carrier counts, and both one-pin probability directions. Original conjecture: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin; compare [Kim–Liu](https://arxiv.org/html/2612.10346v1) for unrestricted asymptotic and bounded-cap exact packing. No unrestricted or priority claim.
