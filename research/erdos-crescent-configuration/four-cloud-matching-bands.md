# A four-cloud obstruction even when diagonal cross bands coincide

**Erdős #217, issue #1188. Partial obstruction.** The [three-block result](three-band-certificate.md) excludes fully separated distance types. This argument allows collisions between opposite (vertex-disjoint) cloud pairs. In the two-by-two fine-scale regime of the [quadratic profile calculation](second-order-strip-profiles.md), it forces an equality between cross profiles sharing a row or column, not merely some equality.

## Four-block bound

Partition a crescent into four nonempty blocks of sizes $s_1,s_2,s_3,s_4$ and let $m=n/4$. Suppose short internal distances do not occur on cross-block edges. For every cross distance, suppose the set of block pairs on which it occurs is a matching. In particular each point sees all neighbors of that length in at most one other block. Say a pair is *exclusive* if all distances it realizes between its blocks occur only on edges between those two blocks.

The partition is impossible under either of these conditions:

1. All four sizes are $m$.
2. Each size differs from $m$ by at most $m/4$, and two vertex-disjoint pairs are exclusive.

To prove this, let $I$ count all pinned isosceles triples. Every base is inside one block by the matching hypothesis. A base has at most two apices by no three collinear. Therefore
~~~math
I\le \sum_i s_i(s_i-1).
~~~
A rank $j$ with edges supported on at most $W$ vertices contributes at least $(2j-W)_+$ pinned triples. Indeed, sum $\binom{d}{2}\ge d-1$ over the vertices of positive degree. For all ranks use $W=n$, giving the baseline
~~~math
I\ge\sum_{j=1}^{n-1}(2j-n)_+\ge n^2/4-n/2=4m^2-2m.
~~~
The second inequality follows from convexity and the unit-step trapezoid rule on the interval from zero to $n$. This already exceeds the upper bound $4m^2-4m$ in case 1.

In case 2 each exclusive pair supports a rank on at most $2.5m$ vertices. For such a rank $j>1.5m$, the gain over baseline is at least $j/3$: up to $2m$ use $2j-2.5m\ge j/3$; thereafter the gain is $1.5m\ge j/3$ since $j<n=4m$. For disjoint pairs, relabel them $12,34$. Their ranks are disjoint and their sum is the number of edges between the corresponding pairs of blocks, satisfying
~~~math
s_1s_2+s_3s_4
=\frac{(s_1+s_2)^2+(s_3+s_4)^2-(s_1-s_2)^2-(s_3-s_4)^2}{4}
\ge (15/8)m^2.
~~~
For the last inequality, the two block-pair sums add to $4m$, and each absolute within-pair size difference is at most $m/2$. The ranks at most $1.5m$ contribute at most $(9/8)m^2+0.75m$ in edge mass. Thus the two bands together add a gain at least $m^2/4-m/4$. The resulting lower bound $4.25m^2-2.25m$ exceeds the upper bound $4.25m^2-4m$, which follows by expanding $\sum s_i^2$ around $m$.

## Application to quadratic profiles

Consider two separated coarse clusters, each lying in one strip of width $O(R^2/D)$ as in the profile note. Suppose each coarse side splits into two fine clouds, so the four blocks have uniform profile limits $A_1,A_2,B_1,B_2$. On each side the two limiting transverse coordinates differ, and suppose the two absolute transverse gaps on the two sides are unequal. Then the intra-side cloud pairs are two disjoint exclusive pairs: their physical distances divided by $R$ approach two different nonzero numbers, whereas within-cloud distances are $o(R)$ and inter-side distances are asymptotic to $D$.

For the four inter-side pairs use the limiting squared-distance profiles
~~~math
F_{ij}=2(X_{B_j}-X_{A_i})+(Y_{B_j}-Y_{A_i})^2.
~~~
If neither row and neither column has equal entries, any equal values among these four profiles can only occur on disjoint pairs. Distinct limiting values give disjoint exact bands for sufficiently large sizes. Thus the matching hypothesis above applies, allowing even equality on both diagonals. When the four sizes lie within 25% of equal sizes, the result forces equality in some row or column.

The same conclusion holds with $o(n)$ arbitrary outliers if the relative size deviations are bounded by a fixed constant $\delta<1/4$. Count only good-good edges. If $\ell_j$ edges of old rank $j$ are lost, the baseline and each exclusive-band lower bound involving that rank drop by at most $2\ell_j$. The remaining bases still lie in the four blocks, and the total lost edge count is $o(n^2)$. The two exclusive pairs among good points still supply at least $(15/8)m^2-o(n^2)$ of original rank mass. The previous lower bound therefore loses at most $o(n^2)$, while the upper bound has quadratic coefficient $4+4\delta^2<4.25$. This yields an asymptotic contradiction as before.

The identity
~~~math
F_{11}+F_{22}-F_{12}-F_{21}
=-2(Y_{A_1}-Y_{A_2})(Y_{B_1}-Y_{B_2})
~~~
is nonzero. Thus the required equality can occur in at most one row and at most one column. If it occurs in both a row and a column, exactly three entries of the matrix are equal. Equivalently, equality in a row determines the transverse coordinate of that row's apex profile from the two profiles on the opposite side.

The elementary inequalities were checked on 34,125 integer block-size partitions.

## Scope

The row or column equality is a necessary second-order degeneracy in this restricted four-cloud model. The proof cannot handle repeated bands sharing a cloud, equal intra-side gaps in the unbalanced case, or configurations without this macroscopic cluster structure. It does not resolve [Erdős #217](https://www.erdosproblems.com/217).
