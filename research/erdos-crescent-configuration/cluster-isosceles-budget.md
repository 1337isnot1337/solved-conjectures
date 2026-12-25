# An isosceles budget for distance bands

**Erdős #217, issue #1188. Partial obstruction.** The preceding [rank budget](separated-cluster-bands.md) admits partitions into three blocks. The following excludes three nearly equal blocks provided their cross distances separate by block pair. More generally, it gives a second test when distances between disjoint pairs of centers coincide.

## Pin count with repeated center distances

Suppose all the cross distances are divided into disjoint bands, with each band reserved for its own collection of block pairs. No cross distance occurs inside a block. Suppose each band graph on the blocks is a matching. This allows repeated intercenter distances, as long as they do not occur on two pairs sharing a center, and the blocks are sufficiently tight that numerically different bands remain disjoint.

Count pinned isosceles triples: an apex and an unordered pair of neighbors at equal distance from it. All their bases are inside individual blocks. For a within-block length this is immediate; for a cross length it follows because the apex's block can have only one neighboring block in that band graph. Each base has at most two apices, since its perpendicular bisector is a line and the point set has no three collinear points. Thus the total number of pinned triples is at most $\sum_i s_i(s_i-1)$, where $s_i$ are the block sizes.

For a distance of rank $j$, let $W$ be an upper bound on the number of vertices which can be incident to its edges. Its pinned triples number at least $`(2j-W)_+`$, where $`x_+=\max(x,0)`$. In fact $\binom{d}{2}\ge d-1$ for every positive degree $d$, and the degrees sum to $2j$. We may take $W=n$ for internal distances and the sum of the endpoint block sizes of the band graph for cross distances. If one knows the ranks assigned to a particular band, this bound can be applied for each of them. Unlike the previous vertex-cover bound on a single rank, the isosceles budget constrains all bands simultaneously.

For band graphs that are not matchings, form the auxiliary graph $H$ on blocks, with $ij$ an edge when $i$ and $j$ have a common neighbor in any one band graph. Then the same counting gives the more general upper bound

~~~math
\sum_i s_i(s_i-1)+2\sum_{ij\in E(H)} s_i s_j.
~~~
Each allowed cross-block base is counted only once in $H$, even if it comes from several bands. The per-rank lower bound using incident vertices remains unchanged. This bound makes explicit where equal center distances at a shared center weaken the argument.

## Three nearly equal blocks

Let $n=3m$, with $m$ allowed to be nonintegral, and suppose all three block sizes lie in $[0.99m,1.01m]$. Assume every cross distance is exclusive to one pair of blocks. Then the partition is impossible for a crescent of any size.

The sum of two block sizes is at most $2.01m$. The lower bound for each cross rank is therefore at least $f(j)-0.01m$, where $`f(j)=2(j-m)_+`$; that for each internal rank is $`g(j)=(2j-3m)_+`$. Start by counting every rank at the reference cost $f(j)$ and subtract the savings for internal ranks and the cross correction. Convexity of $f$ on $[0,n]$ gives, by the trapezoid upper bound for its integral,

~~~math
\sum_{j=1}^{n-1} f(j)\ge \int_0^n f(x)\,dx - (f(0)+f(n))/2
=4m^2-2m.
~~~
The cross correction is at most $0.01m(n-1)<0.03m^2$.

For internal ranks the saving $h(j)=f(j)-g(j)$ equals zero up to $m$, then equals $2(j-m)$ up to $1.5m$, and equals $m$ thereafter. In particular $h(j)/j\le 2/3$, and it is at most $5/8$ outside the window $[1.4m,1.6m]$. All internal ranks sum to the number of internal edges; by the block-size bounds this is at most $1.501m^2$. Indeed the deviations from $m$ sum to zero and have squared sum at most $0.0003m^2$. The sum of ranks in the window, internal or not, is at most $1.6m(0.2m+1)$. Thus

~~~math
\sum_{j\ {\rm internal}}h(j)
\le (5/8)(1.501m^2)+(1/24)(1.6m)(0.2m+1)
<0.952m^2+m/15.
~~~
It follows that there are more than $3.018m^2-(31/15)m$ pinned triples. But the same-block base bound is at most $3.0003m^2-3m$. This is a contradiction for every positive $m$.

## Checks and remaining gap

As a separate integer check, one can assign ranks to internal or cross lengths by dynamic programming. Keep just the internal edge total and minimize the isosceles cost with cross contribution $(2j-W)_+$, using $W$ equal to the largest sum of two block sizes. This relaxes the requirement to allocate cross ranks to their actual three bands. The relaxation already rejects all 50 eligible sorted tuples for sizes 3 through 150. For the unbalanced tuple (56, 26, 18), it gives 2858 against a budget of 4036, so the relaxed test is inconclusive there. The core of the check is:

```python
def least_cost(n, internal_edges, cross_support):
    inf = n**3
    dp = [0] + [inf]*internal_edges
    for j in range(1, n):
        f = max(0, 2*j-cross_support)
        g = max(0, 2*j-n)
        for k in range(internal_edges, -1, -1):
            dp[k] = min(dp[k]+f, dp[k-j]+g if k >= j else inf)
    return dp[internal_edges]
```
 The theorem also does not apply to an isosceles triple of centers with a shared cross band: that case can create bases between two blocks. Neither a partition with disjoint bands nor a restriction on its imbalance is known for an arbitrary crescent.

For the problem statement see [Erdős #217](https://www.erdosproblems.com/217). For background on counting pinned isosceles triangles by bisectors see [Pach and Tardos](https://www.renyi.hu/~pach/publications/isosceles.pdf).
