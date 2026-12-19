# Exact BEC: a source-row imbalance budget

**Status.** Structured extension to [the balanced-source-row theorem](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/BALANCED-SOURCE-ROWS.md). Direct written self-audit only; no independent mathematical review, Lean verification, priority claim, or unrestricted BEC resolution.

Fix $`C\ge0`$ and $`L>1`$. There are constants $`c_0,\varepsilon>0`$ such that the following holds for all sufficiently large $`A,B`$. Let $`H,F`$ have the same order $`n\ge AB-1`$ and maximum degrees at most $`A-1,B-1`$, respectively. Assume:
- Every open neighborhood in $`F`$ misses at most $`CB`$ unordered pairs.
- The source $`H`$ has a partition into $`P=B+p`$ rows, with $`1\le p`$ and $`P\le LB`$. Their sizes $`m_i`$ are at most $`A`$. Every source vertex has at most $`\varepsilon A`$ neighbors outside its row.
- The rows satisfy $`1+\max_i\lvert m_i-n/P\rvert\le c_0 pA/B`$.

Then $`H,F`$ pack. Thus a fixed positive fractional excess of source rows permits a fixed linear imbalance in their sizes. As in the balanced theorem, no cap ratio, target part count, or moderate-degree population is required. The statement only applies when its imbalance budget is nonempty; it does not replace the balanced theorem at $`p=0`$ or when $`pA/B`$ is very small.

## Pin preparation

Use exactly the target extraction and batch injection of the linked theorem, including its pinning of the short terminal pool. For constants $`0<\gamma\le1/8`$ and integral $`u\ge1`$ from that construction, the $`Q`$ ordinary parts have sizes $`s_j`$ between $`\gamma B`$ and $`B+u`$. The special pool has size $`h<B/8`$ or is absent. Oversized pieces have $`s_j-B`$ complement pairs each, giving $`U\le uQ`$ pair objects. Assign these and the $`h`$ special singleton objects in batches of $`P`$. The pin bounds and pin independence are unchanged: the batch lemma does not use any source row orders. The row counts $`g_i`$ of objects differ by at most one and are at most $`S=\lceil(U+h)/P\rceil`$. In particular $`Q\ge(n-h)/(B+u)\ge A/2`$ and $`Q\le n/(\gamma B)\le LA/\gamma`$, so $`S/A\to0`$ as both caps tend to infinity, uniformly in their ratio.

## Deletion flow with unbalanced demands

Start with one slot per ordinary cell, add the booked pair slots, and place special pins in a separate column. The demands to delete ordinary singles are $`r_i=Q+g_i-m_i`$ in row $`i`$ and $`d_j=p+(B-s_j)_+`$ in column $`j`$. They share total $`D=PQ+U+h-n`$. The allowable graph has all ordinary cells except doubled cells; these occur only in columns of demand $`p`$, with at most $`u`$ in a column and at most $`S`$ in a row. Write

~~~math
\eta=\frac{\min(p,\gamma B)}{P},\qquad
\beta=\frac{\min(\gamma,1/(2(1+u)))}{L},\qquad
e=1+\max_i\lvert m_i-n/P\rvert .
~~~

We may choose $`c_0=\min(\gamma/L,\beta)/(16L)`$. Then $`e\le Q\min(\eta,\beta)/4`$: indeed $`p/B\le L`$, $`P\le LB`$, and $`\eta\ge\gamma p/(L^2 B)`$. Every $`d_j`$ lies in $`[p,P-\gamma B]`$, so $`D/P`$ lies in $`[\eta Q,(1-\eta)Q]`$. Since each $`g_i`$ differs from its mean by at most one, each $`r_i`$ differs from $`D/P`$ by at most $`e`$. Consequently the integer demands are between zero and $`Q`$. For any $`k`$ rows, their demand is at most $`kD/P+e\min(k,P-k)`$: use the upper bound on the selected rows or the lower bound on the omitted rows.

Without exclusions, a column of demand $`d`$ has cut capacity $`\min(k,d)`$. Its excess over the proportional share $`kd/P`$ is $`k(1-d/P)`$ if $`k\le d`$, and $`d(1-k/P)`$ otherwise. Each of these is at least $`\eta\min(k,P-k)`$. For $`k\ge p+u`$ the excluded doubles do not reduce capacity: every affected column still has at least $`p`$ eligible cells in the cut. Hence the unrestricted excess covers the row discrepancy for these cuts, including $`k=P`$.

For $`1\le k\lt p+u`$, every ordinary column's excess is at least $`\beta k`$. If $`k\le d`$, use $`1-d/P\ge\gamma/L`$. Otherwise use $`d\ge p`$, $`k\le(1+u)p`$, and $`P-k\ge B-u\ge B/2`$. The excluded cells can remove at most $`kS`$ in total. Since $`Q\ge A/2`$ and $`S=o(A)`$, take the caps large enough that $`S\le\beta Q/2`$. The excess $`\beta kQ`$ then covers both $`kS`$ and the discrepancy, which is at most $`ke\le\beta kQ/4`$. All bipartite demand cuts hold. Integral flow therefore deletes only allowable singles and leaves the prescribed row and column sizes.

## Filling and audit

The row sizes are at least $`A/(3L)`$ for large caps: their mean is at least $`(AB-1)/(LB)`$, and the deviation is bounded by $`c_0L A`$. Use the same independent row and column permutations and the same canonical-injection local lemma as in the linked theorem. The uniform source exposure bound becomes $`3L\varepsilon`$ instead of $`2L\varepsilon`$; choose $`\varepsilon`$ smaller if needed. The flow altered no pins or doubles. The target exposure, same-row pin independence, and cross-row pin multiplicity bounds are exactly those of the base construction. This concludes the structured packing claim.

The key audit checks are the complement-side bound on row discrepancy, zero capacity loss at $`k=p+u`$, and the stronger small-cut margin that pays for forbidden doubles even as $`p/B`$ tends to zero. The proof does not assume that the row sizes and pin loads can be aligned; it works for every assignment satisfying the established pin properties. The dependence on positive excess is used in both cut estimates and is not claimed to be necessary for packing.

Attribution: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin for BEC; [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) for the injection lemma. [Kim–Liu v1](https://arxiv.org/html/2612.10346v1), especially §§1 and 14.3, distinguishes their asymptotic result and bounded-smaller-degree exact result from the growing-degree exact problem. The original paper, latest source, matching public catalogue entries, and recent coordination comments were checked for overlap with this extension; no priority claim is made. The full conjecture remains open here.

A registry cross-check found an apparent false positive: [Thesis](https://thsis.org/problems/paper-bollobas-eldridge-catlin-conjecture) displays solved variants, but the [exact Left to Solve entry](https://lefttosolve.com/p/BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture) still has an open reduction step. [Open Proof Network](https://openproofnetwork.org/problems/bollobas-eldridge-catlin-conjecture/) shows a statement placeholder, not a proof. Kim–Liu also report Kun's 2009 large-order announcement without a manuscript; this remains a priority caveat, not a verified proof readback.
