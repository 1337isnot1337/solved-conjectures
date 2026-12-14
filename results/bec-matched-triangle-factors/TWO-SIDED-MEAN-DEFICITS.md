# Exact BEC from two-sided mean degree deficits

**Status.** Written exact-threshold theorem for a structured two-sided class. Direct self-audit only; no independent mathematical review, Lean verification, priority claim, or unrestricted resolution.

Fix $`C_H,C_F\ge0`$. There is a constant $`K`$ such that for sufficiently large $`A,B`$, the following holds. The graphs $`H,F`$ have common order $`n\ge AB-1`$, maximum degrees at most $`A-1,B-1`$, and every open neighborhood in the two graphs misses at most $`C_H A,C_F B`$ unordered pairs, respectively. Define their mean deficits below the degree caps by
```math
d_H^*=A-1-\frac{2|E(H)|}{n},\qquad
d_F^*=B-1-\frac{2|E(F)|}{n}.
```
If
```math
d_H^*\ge K(1+A/B),\qquad d_F^*\ge K(1+B/A),\qquad
d_H^*d_F^*\ge K(A+B),
```
then $`H,F`$ pack at the BEC threshold. In particular, when both caps are comparable to $`L`$, mean deficits of order $`\sqrt L`$ on both sides suffice under these local defect envelopes. The theorem does not need a supplied partition, a bound on the cap ratio, a half-cap bound on either graph, or any population with a fixed fractional degree loss.

## Count parts using total degree deficit

Apply [original-pivot recognition](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/PIVOT-RECOGNITION-NO-DEGREE-GAP.md) to $`H`$, with small stopping fraction $`\mu_H`$ and still smaller satellite fraction $`\lambda_H`$. The proof allows these two choices independently. Each extracted part has size in $`[\mu_H A/2,A+u]`$ for an integer constant $`u`$, at most $`K_1 A`$ internal missing pairs, and all vertices within an extracted part have linear internal degree (the satellites have at least $`\lambda_H\mu_H A`$ neighbors in the core). The number of extracted parts is $`O(n/A)`$. Group the residual vertices into pools of size $`\lfloor A/2\rfloor`$ and at most one shorter pool. A nonempty short pool of size below $`A/4`$ is special. Every ordinary residual pool has size at least $`A/4`$. Let $`P`$ be the total count and $`P_0`$ the ordinary count.

For an extracted piece $`W`$ of size $`w`$, the sum of the original full-graph degree deficits on its vertices is at most
```math
w(A-w)+2e(\overline{H[W]})\le A(A-w)_+ +2K_1A .
```
This uses $`\deg_H(x)\ge\deg_{H[W]}(x)`$, so edges outside the piece only help the inequality. On a residual piece (including the special one), the deficit sum is at most $`Aw\le A(A-w)`$ because $`w\le A/2`$. On adding the inequalities,
```math
n d_H^* \le A\sum_W(A-|W|)_+ +O(n).
```
The overflows sum to at most $`u`$ times the number of extracted pieces, hence $`O(n/A)`$. Subtract these overflows from the positive underfills to obtain $`AP-n`$. Dropping at most one special piece from the count gives
```math
P_0\ \ge\ n/A+(n/A^2)(d_H^*-K_2)-1
```
for a fixed $`K_2`$ determined by the extraction. The same construction on $`F`$ gives total count $`Q`$, ordinary count $`Q_0`$, cap overshoot $`v`$, and
```math
Q_0\ \ge\ n/B+(n/B^2)(d_F^*-K_3)-1.
```
The argument measures volume of underfills, not merely count of parts that are substantially smaller than the cap.

### Extracted pieces also have bounded absolute exterior degree

This refinement of the pivot estimates is useful independently of the count argument. For a vertex $`x`$ in an extracted piece, let $`h`$ be its number of neighbors in earlier extracted pieces and $`d_{\mathrm{in}}`$ its number of neighbors in its own piece. An earlier vertex has at most the fixed bound $`b`$ on its neighbors in all later pieces together, so the missing pairs between these two disjoint groups in $`N(x)`$ number at least $`h(d_{\mathrm{in}}-b)`$. Because $`d_{\mathrm{in}}\ge\lambda_H\mu_H A`$, this gives $`h=O(1)`$. The same forward bound already gives $`O(1)`$ later neighbors of $`x`$. Thus every extracted vertex has only $`O(1)`$ exterior neighbors, regardless of its full degree. If $`x`$ is residual and $`d_R(x)`$ is its degree inside the whole residual graph, the same counting gives $`h(d_R(x)-b)\le C_H A`$. The possible linear exterior degrees are confined to the residual, where the extraction already provides $`h\le\lambda_H A+O(1)`$ and $`d_R(x)\le\mu_H A`$. The two assertions hold symmetrically on $`F`$.

## A simple incidence grid, including two possible tiny parts

Let $`M=A+u`$, $`N=B+v`$ be the upper size bounds. Let $`m=\min(\mu_H/2,1/4)A`$ and $`l=\min(\mu_F/2,1/4)B`$ be lower bounds for ordinary sizes; take the extraction constants small and the caps large as above. Define
```math
r=P_0-N,\qquad s=Q_0-M,\qquad \sigma=MN-n.
```
For now take $`\sigma\ge0`$, $`r,s\ge0`$, and assume the [interval-grid condition](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/INTERVAL-SIMPLE-GRID.md)
```math
(rm+\sigma)(sl+\sigma)\ \ge\ (M-m)(N-l)\sigma .
```
The use of ordinary counts in these formulas, even when the degree sums include special rows or columns, is justified next. Forbid the intersection cell if both graphs have a special part.

For a row cut of size $`k\le P_0`$, at least $`P_0-k`$ ordinary rows are omitted, so the demand is at most $`H(k)=\min(kM,n-(P_0-k)m)`$. The unrestricted capacity is $`G(k)=\sum_j\min(k,\beta_j)`$ with $`\beta_j`$ the target sizes. For $`k\le l`$ ignore the entire special column if present. Ordinary columns alone give $`Q_0 k\ge Mk`$; this handles any forbidden-cell loss. If $`k>l`$, even the removal of the special intersection has no effect: when there is a special column its size is strictly below $`l`$, and at least $`k-1`$ cells are eligible in it for an integer cut.

For completeness the usual crossing argument works on $`[0,P_0]`$. The unrestricted capacity is concave, with endpoints zero and $`n`$, since $`P_0\ge N`$. The upper demand envelope is affine on each side of its crossing $`k_0=(n-P_0m)/(M-m)`$. If the crossing is outside this interval the endpoint comparison alone suffices. At a crossing $`k_0\le l`$ the ordinary column argument applies to the unrestricted capacity as well. At $`k_0\ge N`$ all column demand is available. At $`l\lt k_0\lt N`$, the special column has no unmet capacity. The secant on each ordinary column therefore gives
```math
n-G(k_0)\le
\frac{n-Q_0 l}{N-l}(N-k_0).
```
Here replacing the ordinary total by $`n`$ is only an upper bound. Substitute $`N-k_0=(rm+\sigma)/(M-m)`$ and $`n-H(k_0)=m(rM+\sigma)/(M-m)`$; the displayed product condition is precisely sufficient. Concavity on both linear intervals proves the unrestricted cuts. The only further integer cut if $`P>P_0`$ is the full cut $`k=P`$, where every column supplies its degree even with the one forbidden cell. Integral bipartite flow realizes the grid.

## Verify the sufficient bounds and fill it

If $`AB-1\le n\le MN`$, then $`n\le2AB`$ for large caps and $`\sigma=O(A+B)`$. From the count estimates, choosing the constants in the degree hypotheses sufficiently large gives
```math
r\ge \tfrac14(B/A)d_H^*,\qquad s\ge \tfrac14(A/B)d_F^* .
```
For example, in the first estimate use $`n/A\ge B-1/A`$, $`n/A^2\ge 3B/(4A)`$, and take $`d_H^*\ge 4K_2+C_0(1+A/B)`$ for a sufficiently large fixed $`C_0`$. Then $`d_H^*-K_2\ge3d_H^*/4`$ and the unused margin absorbs $`v+1+1/A`$. The second estimate is symmetric. Now $`rs\ge d_H^*d_F^*/16`$. Because $`(M-m)(N-l)/(ml)`$ is bounded in terms of the fixed parameters, the product hypothesis implies $`rs\,ml\ge(M-m)(N-l)\sigma`$, hence the interval condition.

If $`n>MN`$, no degree-deficit estimate is needed for the grid. We have $`P\ge N`$ and $`Q\ge M`$; if there is a special column, actually $`Q_0\ge M`$ because otherwise the total size cannot reach $`MN`$. For $`k<N`$, the unrestricted capacity is at least $`kn/N>kM`$; for $`k\ge N`$, it is $`n`$. In the only cuts where forbidding the special intersection could reduce capacity, namely $`k`$ no larger than the special column size, ignore that column and use $`Q_0 k\ge Mk`$. This completes the grid in this case too.

Pin the special-row and special-column labels to their grid positions. The forbidden intersection ensures no position has pins of both graphs, and each ordinary opposite part sees at most one such pin. Randomize the regular positions independently in their own parts. For every vertex the normalized weight of earlier extracted neighbors is $`O(\lambda_H/\mu_H)+o(1)`$ in $`H`$, since all those pools have order at least $`\mu_H A/2`$. Later neighbors of an extracted vertex number $`O(1)`$ in total. Residual-to-residual normalized weight into ordinary pools is $`O(\mu_H)`$ since their sizes are at least $`A/4`$. For a free label, its neighbors in the tiny special pool have count $`O(1)`$ if extracted and at most $`\mu_H A`$ if residual, so the same unary scale applies. The estimates for $`F`$ are identical at cap $`B`$. Therefore the [weighted simple-grid packing with pinned remainders](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/HALF-CAP-NEIGHBORHOOD-DEFECT.md#packing-the-recognized-pieces) applies: it uses the simple layout and normalized interfaces, not the upper part sizes relative to the degree caps. Pick $`\mu_H,\mu_F`$ small and the corresponding satellite fractions smaller still. The injection local lemma avoids edge overlaps. This fixes the extraction parameters before the choice of $`K`$.

## Audit and scope

The missing-deficit count uses internal degrees to upper-bound the original degree deficits and subtracts all bounded overshoots before deducing the part count. In the flow argument ordinary counts are used on both sides so a tiny special pool never supplies artificial capacity. The graph coloring or packing step randomizes no tiny pool. The sufficient mean-deficit conditions are not necessary, and this route does not settle the case of two near-regular inputs with both local envelopes above the half-cap bound.

Original conjecture: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. The degree cuts use bipartite degree realization in the sense of [Ryser](https://doi.org/10.4153/CJM-1957-044-3); packing uses the [Lu–Székely injection lemma](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). The structured mean-deficit theorem was compared with [Kim–Liu v1](https://arxiv.org/html/2612.10346v1), which gives the general asymptotic and bounded-smaller-cap exact results, and reports [Kun's large-order announcement](https://www.math.princeton.edu/events/proof-bollobas-catlin-eldridge-conjecture-2009-12-10t193012) without a verified full manuscript. The repository’s earlier interval-grid proof starts with supplied part counts; the new count proof makes the hypothesis local plus degree-average and removes the special-pool input restriction. No priority claim is made.
