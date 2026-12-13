# Overflow-sensitive simple grids for exact BEC

**Status.** Written structural packing criterion and automatic near-half-cap consequence. Direct self-audit only; no independent mathematical review, Lean verification, priority claim, or unrestricted resolution.

Let $`H,F`$ have order $`AB-1`$ and degree caps $`A-1,B-1`$. Suppose their partitions have ordinary row sizes in $`[m,A+u]`$ and ordinary column sizes in $`[l,B+w]`$, where $`0<m<A`$, $`0<l<B`$, with at most one smaller special part in each graph. Let $`P_0,Q_0`$ be the ordinary counts and $`p=P_0-B`$, $`q=Q_0-A`$. Let $`U,V`$ be the respective **total** positive size deviations from $`A,B`$, over all the pieces. Define the following sufficient conditions:
```math
q\ge u,\qquad p\ge w+V/m,\qquad
(mp+U+1)(lq+V+1)\ge (A-m)(B-l)(U+V+1).
```
Then there is a simple grid with the prescribed margins and with the special intersection forbidden. Under the usual small weighted exterior and pinned-remainder hypotheses, this gives a packing. In particular it is sufficient for the product $`pq`$ to dominate $`U+V+1`$ times $`(A-m)(B-l)/(ml)`$, along with the two individual count conditions. Unlike the [uniform interval criterion](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/INTERVAL-SIMPLE-GRID.md), the product requirement charges actual overflow volume, not the nominal cap expansion across the full grid. One may apply the test with the sides exchanged.

## Flow at the crossing

For a subset of $`k\le P_0`$ rows, its demand is at most
```math
H(k)=\min(Ak+U,\ n-(P_0-k)m),\qquad n=AB-1.
```
The first bound accounts for all row overflows; the second uses at least $`P_0-k`$ omitted ordinary rows. The unrestricted column capacity is $`G(k)=\sum_j\min(k,s_j)`$, where $`s_j`$ includes every ordinary or special column size. It is concave for real $`k`$. For $`k\le l`$, ignore the special column entirely if present. The $`Q_0`$ ordinary columns supply $`Q_0k\ge(A+u)k`$, covering the demand even if the special cell is unavailable. For integer $`k>l`$ forbidding the special cell does not change capacity: the special column has integral size less than $`l`$ and at least $`k-1`$ available cells within the cut.

For $`k\ge B+w`$ capacity is $`n`$. For $`B\le k<B+w`$ the total shortfall from $`n`$ is at most $`V`$ since any column's excess over $`k`$ is at most its excess over $`B`$. The omitted ordinary demand is at least $`(P_0-k)m\ge V`$. Thus only $`l<k<B`$ needs checking. Since $`H`$ is affine on either side of its one crossing and $`G`$ is concave, it suffices to check the crossing if it lies in that interval. The interval endpoints have already been checked for the unrestricted inequality, and the special intersection causes no loss inside this interval.

At the crossing $`k_0=B-t`$, the two bounds on row demand agree, whence
```math
(A-m)t=mp+U+1.
```
For each column, clip its size at $`B`$ and account for its overflow separately. The original unmet capacity at $`k_0`$ is at most the clipped unmet capacity plus that overflow. Apply the secant bound for $`(z-k_0)_+`$ on $`[l,B]`$ to all ordinary clipped sizes. The special column contributes no unmet capacity because its order is below $`l`$. Since the clipped total is $`n-V`$, dropping the subtraction of the special-column order only weakens the upper bound, giving
```math
n-G(k_0)\le V+\frac{n-V-Q_0l}{B-l}\,t
 =V+\left(A-\frac{lq+V+1}{B-l}\right)t .
```
The omitted source bound is $`m(p+t)`$. Using the crossing identity, the difference between this bound and the last expression is
```math
\frac{lq+V+1}{B-l}\,t-(U+V+1).
```
It is nonnegative by the assumed product. Thus all cuts hold; if there is a cut with $`k>P_0`$ it is the full source set including the one special row, and then each column supplies its entire degree. Integral flow realizes the grid.

The filling may use the [weighted simple grid with pinned remainders](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/HALF-CAP-NEIGHBORHOOD-DEFECT.md#packing-the-recognized-pieces): pin the tiny labels, one per opposite part, with no overlap at the forbidden intersection, and randomize the ordinary parts. The flow result does not itself assume graph adjacency information; the stated weighted hypotheses are used in filling.

## Automatic consequence near the half-cap endpoint

For a clean symmetric consequence take comparable $`A,B`$ with fixed ratio bound and fix $`0\le\tau\lt1/2`$. Suppose the source and target neighborhood defects are at most $`A/2,B/2`$ respectively at vertices above sufficiently small fixed positive degree fractions. Let $`M_H,M_F`$ count vertices above those cutoffs whose defects exceed $`\tau A,\tau B`$, respectively. Let $`d_H^*,d_F^*`$ be the mean losses below the degree caps $`A-1,B-1`$. For sufficiently large comparable caps, a sufficient condition for exact packing at $`n=AB-1`$ is
```math
d_H^*,d_F^*\ge K,\qquad d_H^*d_F^*\ge K(1+M_H/A+M_F/B)
```
with a sufficiently large fixed $`K`$. No partition is supplied. If the high-defect populations are only of order the respective caps, fixed mean deficits suffice on both sides; this use of the endpoint does not require either bad set to have small clique number.

To verify, run the [degree-truncated pivot extraction](https://github.com/1337isnot1337/solved-conjectures/blob/a79372e1d6957446d2a96ed8ae68094e7339f8e1/research/bec-half-cap-sharp-bad-clique.md#truncating-the-vertexwise-hypotheses). It supplies positive fractional ordinary floors, weighted exterior bounds and at most one tiny residual per side. Every oversized part is extracted, is above the degree cutoff, and has size exactly one beyond cap by [sharp overflow at the half-cap boundary](https://github.com/1337isnot1337/solved-conjectures/blob/be9b087832e20d512ad053ba8bed8403fff99959/research/bec-sharp-pivot-overflow.md#boundary-rigidity). In the matching/path case all its vertices, and in the two-hub case all but $`O(1)`$ of its vertices, have neighborhood defect greater than $`\tau`$ times the cap, by the [sharp bad-clique proof](https://github.com/1337isnot1337/solved-conjectures/blob/a79372e1d6957446d2a96ed8ae68094e7339f8e1/research/bec-half-cap-sharp-bad-clique.md#recognition-at-the-sharp-half-cap-endpoint). As pieces are disjoint, this yields $`U=O(M_H/A)`$ and $`V=O(M_F/B)`$. Also $`V=O(A)`$ without any bound on $`M_F`$, so $`V/m`$ is bounded under cap comparability. The [mean-deficit count](https://github.com/1337isnot1337/solved-conjectures/blob/9400eb2b908795e86d5228370dc22f75c46b2af1/research/bec-two-sided-average-deficit.md#count-parts-using-total-degree-deficit) gives $`p=\Omega(d_H^*)`$ and $`q=\Omega(d_F^*)`$ when both deficits exceed a fixed constant. The displayed hypotheses now give the individual and product conditions with $`u=w=1`$. Weighted filling follows from the same extracted/residual interface estimates.

The same automatic criterion holds with both neighborhood envelopes increased to $`(1/2+\xi)A,(1/2+\xi)B`$ for sufficiently small fixed $`\xi>0`$ depending on $`\tau`$. Take $`\xi<1/6`$, so the overflow bound is still one. In each oversized piece the [robust bad-vertex count](https://github.com/1337isnot1337/solved-conjectures/blob/a79372e1d6957446d2a96ed8ae68094e7339f8e1/research/bec-half-cap-sharp-bad-clique.md#robust-form-just-above-half) bounds its nonbad population by $`2\xi A/(1/2+\xi-\tau)+O(\sqrt A)`$ (or the same at cap $`B`$). Choose $`\xi`$ so that the coefficient is less than $`1/2`$. Thus a fixed positive fraction of each oversized piece is bad, which still gives $`U=O(M_H/A)`$ and $`V=O(M_F/B)`$. The remainder of the flow and filling proof is unchanged.

**Audit and sources.** The clipped capacity uses the true overflow $`V`$ once and only once, and the row envelope uses the true overflow $`U`$ rather than a per-row increase. The boundary $`k=B`$ is checked separately; the product comparison is used only at the interior crossing. The automatic consequence relies on disjoint oversized pieces, not a bound on the clique number or density of the entire bad-vertex set. The graph-packing conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin; degree realization follows [Ryser](https://doi.org/10.4153/CJM-1957-044-3) and the filling uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). The [joint routing proof](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/JOINT-ROUTING-LINEAR-PROFILES.md) addresses nominal counts with different layout and interface conditions. [Kim–Liu v1](https://arxiv.org/html/2612.10346v1) establishes general asymptotic packing and a bounded-cap exact class. No check established priority or a full exact resolution.

## Sharp order of the overflow term for the simple-grid method

There are actual graph inputs at the half-cap endpoint with no simple incidence grid for their prescribed partitions when the surplus product is smaller than the total overflow. This is not a graph-packing obstruction.

Take a large odd cap parameter $`L`$, positive integers $`p\to\infty`$ with $`p^2=o(L)`$, and integers $`U=o(L)`$ with $`U\ge2p`$ and $`2U+1>(p+1)^2`$. Use the identical order profiles on the two sides. The total count is $`L+p`$. Of these parts, $`2p`$ have order $`(L-1)/2`$ and one more has order $`L-(U+1-p)`$. The remaining $`k=L-p-1`$ parts are high: exactly $`U`$ have size $`L+1`$ and the rest have size $`L`$. The underfill sum is $`pL+U+1`$, so the order is $`L^2-1`$. On each side use a clique in every part of size at most $`L`$, and a clique minus a perfect matching in each size-$`L+1`$ part, with no edges between parts. The degree cap is $`L-1`$ and every neighborhood misses at most $`(L-1)/2`$ pairs. The minimum part size is $`(L-1)/2`$, and the excess part counts on both sides are $`p`$.

Select the $`k`$ high source rows. Their demand is $`kL+U`$. Every high target column contributes $`k`$ to the simple cut, and every low column has size at most $`k`$ since $`U\ge2p`$. The total low mass is $`(p+1)L-1-U`$. Consequently demand exceeds capacity by
```math
kL+U-\bigl(k^2+(p+1)L-1-U\bigr)=2U+1-(p+1)^2>0.
```
No simple grid exists. The combined overflow is $`2U`$, of the same order as $`p^2`$ when $`U`$ is just above $`(p+1)^2/2`$. For these order profiles $`m=l=(L-1)/2`$, and the sufficient product bound in the positive-surplus regime approaches $`p^2\ge2U+1`$ as $`L`$ grows with $`p^2=o(L)`$. Thus its scale and leading ratio in this regime cannot be improved for simple grids in general. A solution in the failing regime needs doubled cells or a different partition, not a stronger simple cut estimate for these same parts.
