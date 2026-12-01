# Checking the full range of three-block size ratios

**Erdős #217, issue #1188. Partial obstruction, not a solution to the full conjecture.**

Here a *separated partition* means that every distance occurring between two blocks is exclusive to that pair of blocks. The [earlier three-block bound](cluster-isosceles-budget.md) assumes that the blocks have nearly equal sizes. The certificate below rules out three blocks of arbitrary sizes for $n\ge10000$. Together with the [four-block exclusion](separated-cluster-bands.md), this rules out every separated partition into at least three blocks in that range. In particular it applies to arbitrarily unbalanced tight clusters around three centers with distinct intercenter distances.

## Stronger counting constraint

For a distance graph on a block with at most $s$ vertices and degree sum $D$ on that block, the number of isosceles triples with apex in the block is at least
~~~math
H(D,s)=\max(0,D-s,2D-3s).
~~~
Indeed, each degree $d$ between zero and three satisfies $\binom{d}{2}\ge 0,d-1,2d-3$. Summing gives the three lower bounds. No four concyclic points gives the degree cap. No three collinear points bounds each base's total number of apices by two, by the perpendicular bisector. For a separated partition, all bases are within blocks. In particular do not pool the base budgets across blocks: in a cross class between $i$ and $j$, the term $H(D,s_j)$ is charged against bases *in* block $i$.

Use mass coordinates $a\ge b\ge c$ with sum one, and denote their actual block sizes by $s_i$. The smallest-block rank budget gives $c\ge(2-3/n)/11$. With $n\ge 10000$ this implies $c\ge 0.18$ and $b\le0.41$. For a box in the $(c,b)$ coordinates, write $l_i,h_i$ for valid lower and upper bounds on $s_i/n$. The program prunes order-inconsistent boxes, and also boxes whose minimum possible number of cross edges, divided by $n^2$, exceeds $4.5h_b^2+1.5h_b/10000$. The latter is valid since all cross ranks are at most $3bn$.

## Outer linear relaxation on a box

Write $N=10000$ and divide $[0,1]$ into $B=64$ equal bins. Represent each rank $j=1,\ldots,n-1$ by its interval $[(j-1)/n,j/n)$, splitting it across bins at any bin boundary. For a bin with left endpoint $L$, the normalized actual rank $j/n$ on its assigned intervals lies between $L$ and $U=L+1/B+1/N$. Assign the bin's amounts to four categories: internal or one of three cross pairs. Their sum in any bin is at most $1/B$. Their total across bins is at least $1-1/N$. For a cross pair $ij$, its sum of rank mass (assigned amount times $j/n$) is precisely $s_i s_j/n^2$, bracketed by the sums using $L$ and $U$ and the products of the block bounds. The category is absent from bins with $L>3\min(h_i,h_j)$. For the internal category keep the edge mass $E_i$ in each block separately. Their sum in a bin is bracketed by $L$ and $U$ times the internal amount, and each $E_i$ is at most $3h_i/2$ times the internal amount. Their column totals across bins are bracketed using
~~~math
\frac{l_i^2}{2}-\frac{h_i}{2N}\le
\frac{s_i(s_i-1)}{2n^2}\le \frac{h_i^2}{2}.
~~~

For each block $i$, bound the total isosceles cost against its bases by $h_i^2$. A cross category $ij$ contributes at least its assigned amount times $H(L,h_j)$ to that budget. For the internal category of amount $u$, its contribution in block $i$ is at least each of $0$, $2E_i-h_i u$, and $4E_i-3h_i u$. Use just one of those three affine bounds in each bin: zero for $L<1/2$, the middle bound for $1/2\le L<3/4$, and the last bound otherwise. Dropping the other two inequalities is a relaxation, not an assumption about how internal edges are distributed. All variables in this relaxation lie in $[0,1/B]$; for the internal edge masses this uses actual normalized ranks at most one.

## Exact rejection of a box

Given rational inequalities $Ax\le b$ and nonnegative integer weights $w$ on their rows, any feasible vector in $[0,1/B]$ would satisfy
~~~math
\frac{1}{B}\sum_k \min(0,(w^TA)_k)\le w^T A x\le w^T b.
~~~
Thus the first quantity strictly greater than the last is an exact infeasibility certificate. The [checker](band_interval.py) uses a floating-point LP solver only to propose integer row weights, then checks the displayed comparison using rational arithmetic. Failure to obtain or verify weights causes subdivision, never rejection. The starting box covers all sorted triples meeting the smallest-block bound. The program fails if any branch is still unresolved at its depth limit. Run `python band_interval.py` with SciPy installed; every rejection other than direct order and rank-budget pruning is checked by the rational inequality above.

## Limits

The calculation says nothing about three clusters whose intercenter distances coincide, about two clusters, or about arbitrary planar crescents with no separated partition. It does not use or imply a heredity assumption. The next test is whether the same per-base inequalities can handle admissible apex sets when several block pairs share a band.

Problem statement: [Erdős #217](https://www.erdosproblems.com/217).
