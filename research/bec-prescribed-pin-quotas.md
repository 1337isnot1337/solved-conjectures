# Exact BEC with individually prescribed pair loads

**Status.** Structured theorem, directly self-audited. No independent mathematical review, Lean verification, priority claim, or general BEC resolution.

Fix $`0<c\le1`$ and an integer $`u\ge1`$. There is a sufficiently small # Exact BEC with individually prescribed pair loads

**Status.** Structured theorem, directly self-audited. No independent mathematical review, Lean verification, priority claim, or general BEC resolution.

Fix $`0<c\le1`$ and an integer $`u\ge1`$. \lambda>0`$ such that for any fixed bounds # Exact BEC with individually prescribed pair loads

**Status.** Structured theorem, directly self-audited. No independent mathematical review, Lean verification, priority claim, or general BEC resolution.

Fix $`0<c\le1`$ and an integer $`u\ge1`$. b,b'\ge0`$ there is an # Exact BEC with individually prescribed pair loads

**Status.** Structured theorem, directly self-audited. No independent mathematical review, Lean verification, priority claim, or general BEC resolution.

Fix $`0<c\le1`$ and an integer $`u\ge1`$. \varepsilon>0`$ with the following property for all sufficiently large caps # Exact BEC with individually prescribed pair loads

**Status.** Structured theorem, directly self-audited. No independent mathematical review, Lean verification, priority claim, or general BEC resolution.

Fix $`0<c\le1`$ and an integer $`u\ge1`$. A,B`$. Let $`H,F`$ have order $`n\ge AB-1`$ and maximum degrees at most $`A-1,B-1`$, respectively. Suppose:
- The source $`H`$ has $`P=B+p`$ parts of orders $`m_i\in[cA,A]`$. Each vertex has at most $`\varepsilon A`$ neighbors outside its part. There is no balance condition and no upper bound on $`P/B`$.
- The target $`F`$ has an ordered partition into $`Q`$ parts of orders $`B+t_j`$ with $`0\le t_j\le u`$. Each vertex has at most $`\lambda B+b'`$ neighbors in earlier parts and at most $`b`$ neighbors in later parts.
- Either $`p=0`$ or $`p\ge\lceil4u/c\rceil`$.

Then $`H,F`$ pack. In contrast to the [balanced-source theorem](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/BALANCED-SOURCE-ROWS.md), source part orders can vary by a linear amount without an excess-dependent balance requirement. In exchange, every target part must be at least cap-sized and satisfy the supplied directed interface bounds. In the parameter choices below, take $`\lambda`$ small given $`c,u`$; fix $`b,b'`$; choose the pin multiplicity threshold and then choose $`\varepsilon`$ sufficiently small. Neither cap lower threshold depends on the other cap.

## Prescribe the row loads

In a part of order $`B+t_j`$, the complement has minimum degree at least $`t_j`$, and hence contains a matching of size $`t_j`$ for large $`B`$. Indeed, if a maximum matching has size less than $`t_j`$, take two unmatched vertices. They are nonadjacent and all their neighbors are matched. Each matched edge accounts for at most two incidences to the two unmatched vertices, or the matching can be augmented. This contradicts their minimum degrees.

Take these matchings as pair objects, with total $`U=\sum_j t_j=n-BQ`$. Write $`d=(A-Q)_+`$ and $`G=\max(d,\lceil U/P\rceil)`$. We prescribe a number $`g_i`$ of pair objects per row with
~~~math
(m_i-Q)_+\le g_i\le G,\qquad \sum_i g_i=U.
~~~
The lower bounds sum to at most $`U`$. When $`Q\ge A`$ they vanish. Otherwise $`(m_i-Q)_+\le d\,m_i/A`$, and $`U-dn/A=Q(n/A-B)\ge-Q/A`$; this is greater than minus one at the only potentially negative order, $`n=AB-1`$. The integral sum of lower bounds therefore fits. The upper bounds have sum at least $`U`$ and dominate each lower bound. Finally $`G=O(1+A/B)`$: $`d\le uQ/B+1/B`$ when $`d>0`$, hence $`d\le uA/B+1`$, and $`U/P\le uQ/P\le uA/B`$ because $`BQ\le n\le PA`$.

If $`U=0`$ there are no pins. If $`0<U<B-1`$, then $`d=0`$ by $`n\ge AB-1`$, and $`G=1`$. Assign objects arbitrarily to the designated distinct rows. Their incoming weighted load at any target part is small by the vertex interface bounds. In all other cases $`U\ge B-1`$ and $`G\le3U/B`$: use $`Bd\le U+1`$ when $`d>0`$ and $`P\ge B`$.

## Permute into row bins of unequal sizes

There are $`U`$ named slots, with $`g_i`$ in row $`i`$. Assign the objects to these slots by one uniform random bijection. For any forbidden subset of $`h\ge2`$ objects all sharing a row, forbid the canonical events prescribing all possible injections of that subset into one row. The event probability is $`1/(U)_h\le(\mathrm e/U)^h`$: the geometric mean of the $`h`$ largest factors of $`U!`$ is at least the geometric mean of all $`U`$ factors, and $`U!\ge(U/\mathrm e)^U`$. Give such an event weight $`(2\mathrm e/U)^h`$.

Let $`R=U/G\ge B/3`$ and $`a=2\mathrm e`$. For any individual object in a forbidden subset of size $`h`$, the subset contributes at most $`a^h/R^{h-1}`$ to its domain charge, using the upper bound $`UG^{h-1}`$ on the number of assignments. Use this as a surrogate rather than relying on equal bin sizes. At a fixed named slot, sum instead over the distinguished object assigned to that slot. For each distinguished object and each incident forbidden subset there are at most $`G^{h-1}`$ assignments into that row. Thus the total range charge is at most the average of the surrogate domain charges, even at a slot in a largest bin.

The forbidden subsets are those of the [directional pin proof](https://github.com/1337isnot1337/solved-conjectures/blob/7ed67f8ef07f20f2c827d39a9d7a01fefca3480c/results/bec-matched-triangle-factors/HALF-CAP-UNBALANCED-MODERATE.md). For completeness:
- Forbid pairs of objects from the same target part or whose endpoints have an edge. The object conflict degree is at most $`u+2(\lambda B+b'+b)`$, so its surrogate charge is $`O(\lambda)+o(1)`$.
- At each target vertex forbid $`t+1`$ neighbors among earlier pair objects in any row. There are at most $`\lambda B+b'`$ candidates per vertex and an object belongs to at most $`2b`$ such lists. For an incident object in a list of length $`M`$, the contribution from forbidden subsets of size $`h`$ is at most $`a(a\mathrm e M/(R(h-1)))^{h-1}`$. Choose the fixed $`t`$ large enough after $`b,b'`$; the total is small. Later pin neighbors contribute at most $`b`$ additional endpoints.
- At a target part of size $`s`$ split the objects into the two directions and into dyadic weight classes $`[w,2w)`$ according to number of incidences into that part. In the earlier-pin direction the maximum weight is $`2b`$ and the total weight is at most $`s(\lambda B+b')`$. In the later-pin direction the maximum is $`2(\lambda B+b')`$ and the total is at most $`bs`$. If a class contains $`M_w`$ objects, forbid subsets of size $`h=1+\lceil C_1M_w/R+10+\sqrt{s/w}\rceil`$, with $`C_1\ge4a\mathrm e`$. The contribution at an object in that class is $`o(1/B)`$: for $`w\lt\sqrt B`$ the base is at most $`1/4`$ with exponent $`\Omega(B^{1/4})`$, and for $`w\ge\sqrt B`$ only the later direction occurs for sufficiently large $`B`$, with base $`O(B^{-1/2})`$ and exponent at least 10. Each object is incident with at most $`2B`$ parts. The incidences from booked pins in one row to a part are at most $`O(\sum_x a_x/R+w_{\max}+\sqrt{s w_{\max}})`$ in each direction, by summing $`2w(h-1)`$ geometrically; here $`a_x`$ is the incidence weight of object $`x`$. Dividing by $`s\ge B`$ gives $`O(\sqrt\lambda+\lambda)+o(1)`$. The constants in this last $`O(\cdot)`$ multiplying the $`\lambda`$ terms do not depend on $`b,b'`$.

These charges may be made at most $`1/8`$ per coordinate by choosing the constants as stated. The [Lu–Székely canonical-event graph](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) is a lopsided dependency graph, and each event on $`h`$ objects touches $`2h`$ coordinates. As all weights are at most $`1/2`$, the product of the factors $`1-x`$ over its neighbors is at least $`\exp(-h/2)\ge2^{-h}`$. The lopsided lemma gives an assignment with exact row counts, independent target pins in each row, bounded per-vertex pin-neighbor multiplicity in a row, and small weighted pin exposure into each ordinary target part.

## Deletions and packing

Begin with a single position in each row-column cell and add one where a pair is pinned. Delete $`r_i=Q+g_i-m_i`$ ordinary singles in row $`i`$ and $`p`$ in every column. The row demands sum to $`pQ`$, are nonnegative by the quotas, and are at most $`Q`$ since $`G=o(A)`$ and $`m_i\ge cA`$. Booked cells are unavailable for deletion. A row has at most $`G`$ booked cells, and a column at most $`u`$.

If $`p=0`$, no deletions are needed. Otherwise for a cut of $`k`$ rows, when $`k\le p`$ the capacity is at least $`kQ-kG`$; demand is at most $`k(Q+G-cA)`$, which fits. For $`k\ge p+u`$, every column still offers its full demand $`p`$, so the cut holds. In the middle range the capacity is at least $`pQ-kG`$. Subtracting the demand bound leaves at least
~~~math
kcA-2kG-(k-p)Q.
~~~
In this range $`Q/k\le PA/(Bk)\le A(1/B+1/p)`$ using $`k>p`$ and $`n\le PA`$. Therefore $`(k-p)Q\le kcA/2`$ once $`B\ge4u/c`$ and $`p\ge\lceil4u/c\rceil`$. The remaining margin covers $`2kG`$. Integral flow now restores all margins.

Fill the remaining target positions independently within each target part, and all source positions independently within each row. The weighted conflict calculation in the linked directional proof applies: there are no source pins, source free-pool sizes are at least $`cA`$, target free-pool sizes are at least $`B-u`$, and weighted free exterior degrees are at most $`\varepsilon/c`$ on the source and $`\lambda+o(1)`$ on the target. Target caps on per-label pin-neighbor multiplicity and per-row incidence are those just proved. In the small-$`U`$ case each row has at most one pair, so one pin object contributes at most $`2(\lambda B+b'+b)`$ incidences to a part, and the multiplicity is at most two. Same-row pins are independent, and a double contains a target nonedge. Thus the canonical conflict charges are small uniformly after reducing $`\varepsilon`$, as in that filling argument. This gives the desired packing.

## Audit and provenance

The unequal-bin range charge uses a distinguished object at a particular named slot; it is not inferred from row symmetry. Integer rounding at order $`AB-1`$ is used only in the quota total. No bound on $`P/B`$ is used in the deletion cuts. The proof does not yet cover underfilled target parts or the small positive $`p`$ interval excluded in the statement; it also does not recognize the source partition. These are scope restrictions of the proof, not claimed packing obstructions.

The BEC problem is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. The earlier repository results and [Kim–Liu v1](https://arxiv.org/html/2612.10346v1) were checked for scope. Their asymptotic theorem and exact bounded-smaller-degree result do not by their statements imply this growing-cap exact-threshold theorem. They cite [Kun's earlier large-order announcement](https://www.math.princeton.edu/events/proof-bollobas-catlin-eldridge-conjecture-2009-12-10t193012); no complete manuscript was verified. The unrestricted conjecture remains open in this campaign.

## Extension: no restriction on the number of source parts

The theorem also holds throughout the omitted interval $`1\le p\lt\lceil4u/c\rceil`$, with all the remaining hypotheses unchanged. There is thus no restriction on the number of source parts other than the degree and size feasibility conditions.

Let $`L`$ be the $`p`$ smallest source rows, breaking ties by row name, and set $`g_i=(m_i-Q)_+`$ on $`L`$. Choose the remaining quotas on the $`B`$ other rows within $`[(m_i-Q)_+,G]`$, where now $`G=\lceil U/B\rceil`$. The earlier lower-bound-sum proof is unchanged; $`G\ge d`$ since $`Bd\le U+1`$ when $`d>0`$. To reach the required total, the $`B`$ remaining rows alone provide upper capacity $`BG\ge U`$. For this interval $`P/B\le2`$ once the caps are large, so $`G\le1+uQ/B\le1+2uA/B=o(A)`$. The same permutation lemma applies if $`U\ge B-1`$ since $`G\le3U/B`$; otherwise $`G\le1`$, as before. The filling estimates are unchanged.

In the deletion flow, only $`p<k\lt p+u`$ needs a new check. The cases $`k\le p`$ and $`k\ge p+u`$ already hold for these quotas. If $`G=0`$, no doubles are excluded and the middle cut offers all $`pQ`$ slots. Otherwise let $`j`$ be the number of low rows (rows of $`L`$) in the selected set of $`k`$ rows, and write $`q=k-p>0`$.

1. If some low row has $`r_i<G`$, its order is greater than $`Q-G`$, since $`r_i=(Q-m_i)_+`$ for each low row. Therefore every row outside $`L`$ has order greater than $`Q-G`$ and demand at most $`2G`$. Each low row has demand at most $`Q-c_* A`$, with $`c_*=\min(c,1/3)`$ and $`Q\ge n/(B+u)\ge A/2`$ for large caps. The cut demand is at most $`j(Q-c_*A)+2kG\le pQ-pc_*A+2kG`$. Its capacity is at least $`pQ-kG`$. Since $`k\le(1+u)p`$ and $`G=o(A)`$, the demand fits.
2. If every low row has $`r_i\ge G>0`$, then all low rows have quota zero. In column $`j'`$ write $`x_{j'}`$ for the number of excluded doubles in the cut. There are at most $`v=k-j`$ eligible rows in which those doubles can lie, so $`0\le x_{j'}\le v`$ and $`\sum_{j'}x_{j'}\le vG`$. Relative to full demand $`p`$, the column capacity loss is $`(x_{j'}-q)_+`$. Since $`v-q=p-j\ge0`$ and $`v>0`$,
~~~math
\sum_{j'}(x_{j'}-q)_+
\le \frac{v-q}{v}\sum_{j'}x_{j'}
\le (p-j)G .
~~~
The $`p-j`$ omitted low rows each have demand at least $`G`$, so the selected demand is at most $`pQ-(p-j)G`$ and fits. This argument does not require probabilistic spreading between a cut and its complement once the quotas have been fixed.

All deletion cuts therefore hold, for every positive $`p`$. The result still excludes underfilled target parts and still requires the two supplied partitions and their interface bounds. In particular, this does not resolve unrestricted BEC.

## Extension: no source part-size lower bound

The source partition may in fact have arbitrary positive part orders at most $`A`$, with the same uniform bound on every vertex's exterior degree. Fix $`c=1/4`$ for the construction. Concatenate the parts smaller than $`cA`$ into successive groups, ending a group as soon as it reaches $`cA`$. Every such group has order below $`2cA`$ and all but at most one reach $`cA`$. Keep larger parts unaltered. No exterior degree increases. Call the one row of order below $`cA`$, if present, special. If coarsening leaves exactly $`B`$ rows, then $`n\ge AB-1`$ forces all row orders to be $`A`$ except for at most one order $`A-1`$; no row is special. Thus assume there is one special row and $`p\ge1`$.

Since $`Q\ge A/2`$ at large caps, the special row has lower quota zero. Leave it ineligible for target pins. For $`p\ge\lceil8u/c\rceil`$ use the original quota construction with $`G=\max(d,\lceil U/(P-1)\rceil)`$, assigning quotas to the $`P-1\ge B`$ regular rows. We still have $`G=O(1+A/B)`$, because $`Q/(P-1)\le PA/[B(P-1)]\le2A/B`$. For $`1\le p\lt\lceil8u/c\rceil`$, use the preceding low-row construction, with this larger fixed cutoff. The special row is low and automatically gets zero. The lower-quota sum and the pin permutation estimates hold in both cases. If $`U=0`$ use no pins.

For cuts with $`k\le p`$, the loss of capacity from $`kQ`$ is at most the sum of the selected quotas. The demand fits because $`m_i\ge2g_i`$ in each selected row, including the special row with quota zero. Cuts with $`k\ge p+u`$ still have capacity $`pQ`$. For large $`p`$ in the middle range, the demand savings from row sizes are at least $`(k-1)cA`$ instead of $`kcA`$. The margin is at least $`(k-1)cA-2kG-(k-p)Q`$. Here $`k\ge2`$, and $`(k-p)Q\le kcA/4`$ since $`B,p\ge8u/c`$. The remaining margin covers $`2kG`$ for large caps.

For the small-$`p`$ middle cuts, the second case of the previous argument is unchanged. In its first case, any low row with $`r_i<G`$ is regular, because the special row has demand $`Q-m_i\ge A/4>G`$. Hence $`p\ge2`$. The orders of all non-low rows are still larger than $`Q-G`$, giving demand at most $`2G`$ per non-low row. Every selected low regular row has demand at most $`Q-cA`$. The special low row can have demand up to $`Q`$. If all $`p`$ low rows are selected, then at least $`p-1`$ of them are regular and the baseline margin is at least $`(p-1)cA`$. If fewer than $`p`$ are selected the baseline margin is at least $`Q`$. Either margin covers the total $`3kG`$ of non-low demand and potential blocked capacity, because both $`p`$ and $`k`$ are bounded in this middle range and $`G=o(A)`$. This proves all cuts.

Fill the special source row by pinning its labels arbitrarily to its retained singleton positions. Each target column contains at most one such source pin, and no position has pins from both graphs. The regular source pools still have size at least $`cA`$. A source special pin has exterior free-neighbor weight at most $`\varepsilon/c`$; at each free source label the number of adjacent source pins divided by its own free pool size is also at most $`\varepsilon/c`$. Thus the source pins satisfy the same anchored unary and mixed collision conditions as the pinned remainder in the [directional proof](https://github.com/1337isnot1337/solved-conjectures/blob/7ed67f8ef07f20f2c827d39a9d7a01fefca3480c/results/bec-matched-triangle-factors/HALF-CAP-UNBALANCED-MODERATE.md#grid-cuts-and-random-filling). For target pins the previously proved bounded pin multiplicity and small normalized incidence apply. No small source pool is randomized, no booked target cell meets the special row, and no other part of the filling calculation changes. This finishes the extension.

**Combined scope.** The source only needs a supplied partition into parts of order at most $`A`$ with exterior degree at most $`\varepsilon A`$; the number and sizes of the parts are unrestricted. The target still needs the supplied ordered partition with each part in $`[B,B+u]`$ and the stated earlier/later bounds. The lower bound on target part orders is not removed.
