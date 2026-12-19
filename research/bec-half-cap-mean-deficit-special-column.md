# BEC: a mean-deficit certificate with a pinned small column

**Status:** Written research proof of a structured exact packing criterion. Direct self-audit; no independent mathematical review, Lean verification, priority claim, or resolution of unrestricted BEC.

Fix a constant $`0\le\rho<1/2`$ and a constant $`C\ge0`$. Let H and F be graphs of order $`n\ge AB-1`$, with maximum degrees at most $`A-1`$ and $`B-1`$. Suppose every open neighborhood in H misses at most $`\rho A`$ pairs, and every open neighborhood in F misses at most $`CB`$ pairs. For sufficiently large A and B, a sufficient condition for packing is

~~~math
\mathcal D_F:=\sum_{v\in V(F)}(B-1-d_F(v))\ge K(n+B^2)
~~~

for a constant K depending only on the defect bounds. This replaces the target population at a fixed fractional degree gap in [the arbitrarily unequal-cap hybrid](bec-half-cap-arbitrary-cap-ratio-moderate.md) by a mean-degree condition. It applies when all target deficits are sublinear in B but the mean is sufficiently large. It does not subsume that hybrid: its old population certificate can sometimes provide the required part surplus with a smaller total deficit.

## Recognition and the budget

Use [half-cap recognition](bec-half-cap-neighborhood-defect.md) for H and the fixed-threshold F [pivot extraction](bec-near-clique-pivot-no-degree-gap.md). Use fixed core threshold, stopping scale $`\mu B`$, and satellite scale $`\lambda d`$ as in the cited constructions. Regular H parts have size in $`[\kappa_H A,A]`$; there is at most one H special remainder. F extracted parts have size in $`[\kappa_F B,B+u]`$, for fixed u, and at most $`JB`$ internal missing pairs for fixed J. This last bound follows from the pivot neighborhood defect and the constant number of satellite vertices per part. Pivot labels have at most b later neighbors; every label has at most $`\lambda B+b'`$ earlier neighbors, and every residual label has at most $`\mu B`$ residual neighbors. Group the residual into chunks of order $`\lfloor B/2\rfloor`$, with the terminal nonempty chunk special only if it has size below $`cB`$ for a fixed small positive c. Lower $`\kappa_F`$ if necessary to cover all ordinary chunks. No special part is absorbed. For $`n\ge A(B+u)`$ the simple grid with its special–special cell forbidden applies exactly as in [the one-sided proof](bec-half-cap-one-sided-cap-ratio.md). Hence assume $`-1\le\delta=n-AB<Au`$.

Write $`s_j`$ for the F sizes, and let Q count all F parts, including the special one when present. On an extracted part of size s, the degree-deficit contribution is at most $`s(B-s)+2JB\le B(B-s)_++2JB`$. On a residual part of size at most $`B/2`$, even $`s(B-1)\le B(B-s)`$. As in [the mean-deficit argument](bec-mean-degree-deficit-part-budget.md), the sum of oversizes $`U=\sum_j(s_j-B)_+`$ is at most $`un/B`$. Consequently for fixed $`C_0`$ we have

~~~math
\mathcal D_F\le B(BQ-n)+C_0n\le B^2(Q-A)+C_0n+B .
~~~

Under the stated certificate, $`z=Q-A\ge K_0(1+A/B)`$ for any prescribed fixed $`K_0`$ by increasing K. Indeed $`n/B^2\ge A/B-1/B^2`$. Also $`Q\le 2A/\kappa_F+1`$ for large caps. This count needs neither a separated-degree population nor a deep-underfull part suitable for absorption.

## Protect the pinned cells

Use the same disjoint complement pairs for the oversized columns, and the same batch-injection local lemma from the [unequal-cap proof](bec-half-cap-arbitrary-cap-ratio-moderate.md). All pairs are extracted labels. Impose its adjacency, same-column, per-label, and per-regular-column incidence bounds. The per-label bound applies to residual labels as well, because they follow every extracted part; the incidence condition need not be imposed on the special column. Lowering the required set of incidence coordinates cannot increase the local lemma charges. The deterministic pair load is $`S=\lceil U/R_0\rceil=O(1+A/B)=o(A)`$, where $`R_0`$ is the number of eligible regular H rows. It is at least $`B-1`$.

If F has a special column of size s, preassign its labels to distinct regular H rows, one per row. For a residual label, at most $`\lambda B+b'`$ carrier rows contain any already booked pair endpoint adjacent to that label: each endpoint is earlier and lives in just one row. Greedily avoid those rows and the fewer than $`cB`$ rows used by other special labels. With $`c+\lambda<1/2`$, an eligible row remains. In any H row, all F pins form an independent set, including the extra single pin. Protect the s chosen special-column cells from deletion. If both sides have special parts, predelete their one intersection cell, where there is no pair or special pin. H special labels will be pinned later at the surviving distinct columns of their row.

## Verify the deletion cuts

Let $`P=B+p`$ be the H count and $`m_i`$ its sizes. The original deletion demands are $`Q-m_i+f_i`$ for row i and $`p+(B-s_j)_+`$ for column j, with pair count $`f_i\le S`$. From each incident demand subtract one for the predeleted intersection if present. A pair cell is unavailable for further deletion; in a positive column there are at most u such cells. All other unavailable cells are the protected special-column cells and the predeleted cell. Demands are nonnegative, equal in total, and each revised row demand is at least $`z-1\ge1`$.

For k selected rows with $`k\le p`$, unrestricted capacity is $`kQ`$. Reducing the special demand by one does not affect this formula because $`B-s\ge2`$ for the special column. Pair and special pin exclusions cost at most $`(S+1)`$ per selected regular row; the predelete costs at most one more if the H special row is selected, offset by its one unit of demand already satisfied. Each selected regular row has saving at least $`\kappa_H A-S`$; the sole special row has no pin exclusion and fits by itself. Thus these cuts hold.

For $`k>p`$ put $`q=k-p`$ and $`R=(1-\kappa_F)B`$. If $`q\ge R`$, all ordinary columns have their full demands available: ordinary underfull columns have deficit at most R, and the positive columns lose at most u positions. The special column, if any, has exactly its revised demand in deletable cells globally. Its loss on restricting to the selected rows is at most the number $`P-k`$ of omitted rows. Those omitted rows have at least that much demand together, proving the cut.

For $`0<q<R`$, the unrestricted capacity before processing the special cell is at least $`pQ+qD_{\rm reg}/R`$, where $`D_{\rm reg}`$ is the sum of ordinary column deficits. If there is a special column, subtract its deficit $`B-s`$ from $`U+Bz-\delta`$ to obtain $`D_{\rm reg}`$; otherwise the subtraction is zero. Exclusions and the predelete together lower this capacity by at most $`(S+1)k+1`$: in the predeleted column both the demand and available count drop by at most one, and the minimum therefore drops by at most one. Selected row demand is at most each of $`pQ+qz-\delta+Sk`$ and $`kQ-(k-1)\kappa_H A+Sk`$, just as in the unequal-cap proof. The first gives the margin

~~~math
q\left(\frac{\kappa_F z-1}{1-\kappa_F}\right)-(2S+1)k-2 .
~~~

Here $`q(B-s)/R\le q/(1-\kappa_F)`$, and $`\delta(1-q/R)\ge-1`$. This suffices for $`q\ge\varepsilon k`$ using a sufficiently large $`K_0`$, with fixed $`\varepsilon=\kappa_H\kappa_F/32`$. For $`q<\varepsilon k`$ use the second bound and drop the $`qD_{\rm reg}/R`$ gain. Then $`(k-1)\kappa_H A-qQ-(2S+1)k-1>0`$ for large caps, using $`k\ge2`$, $`Q\le 2A/\kappa_F+1`$, and $`S=o(A)`$. Integral flow therefore constructs the grid.

## Complete the random filling

Pin the H special labels and permute the free regular labels independently. No position has two opposite pins. There are still at most $`2u`$ F pair pins per regular F column, and no two F pins in an H row are adjacent. The regular-pool estimates in the unequal-cap proof are unchanged for pair pins. The only new charges come from the fixed special F labels, as follows.

- At a fixed position permitting a free regular F label, the H carrier contains at most one special F pin. Any such residual pin has degree at most $`(\lambda+\mu)B+b'`$ overall. To normalize its incidence into regular pools, for extracted pools use the earlier-degree bound divided by at least $`\mu B/2-O(1)`$; for regular residual pools use the residual-degree bound divided by at least $`cB`$. The additional unary position charge is therefore $`O(\lambda/\mu+\mu/c)+o(1)`$.
- At a fixed free F label, an extracted label has at most b neighbors among the special residual labels, and a residual label has at most $`\mu B`$. Each such pin forbids at most two positions in the fixed label's own column. For an extracted free pool the added normalized charge is $`o(1)`$; for a residual free pool it is $`O(\mu/c)`$.
- In the both-exterior estimate, a different H row has at most one extra F pin, so the per-row candidate bound $`2t+b`$ increases to $`2t+b+1`$. Normalize by the small H exterior weight exactly as for booked pairs. When the anchor carries the special F pin and the other F label is free, sum over its regular free-neighbor pools with the first bullet's earlier/residual bounds. When both F labels are special pins in the same column, the collision must use an H exterior edge, and each candidate H row has at most one such label; this is charged to the same H exterior weight. If the other H label is pinned in a regular F column, it still occurs only once in that column; no H label is pinned in the special F column. Same-carrier pins are independent by the greedy placement, and internal–internal conflicts remain excluded by the oriented doubles.

Choose c fixed, then $`\mu`$ small relative to c, then $`\lambda`$ small relative to $`\mu`$ and the regular incidence tolerance. Choose t, then the H exterior tolerance, then $`K_0,K`$, and finally the two cap thresholds. The sum of all canonical probability charges can thus meet the unchanged strict local lemma budget. This yields the packing.

**Audit and attribution.** The extra special column requires two different cut estimates: small cuts charge at most one protected cell per row; large cuts charge the missing deletions to omitted row demand. Greedy pinning uses the residual label's earlier-neighbor bound before exposing any free permutations. The mean certificate pays for the new surplus without assuming a subcap absorber exists. This is a direct self-audit. Original BEC: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. [Kim–Liu, arXiv v1](https://arxiv.org/html/2612.10346v1) prove asymptotic BEC and the large-order exact bounded-cap result; `14.3 records Kun's announcement, not an accessible complete exact proof checked here. This is a narrower theorem, with no claim of priority.
