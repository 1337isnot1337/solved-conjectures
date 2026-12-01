# Separated cluster pairs force at most three blocks

**Erdős #217, issue #1188. Partial obstruction, not an eventual nonexistence proof.**

Let $n$ points form a planar crescent configuration. The *rank* of a distance is its multiplicity on unordered edges, not its numerical order. Partition the points into nonempty blocks. Suppose every distance appearing on a cross-block edge appears **only** between the same two blocks (in particular it does not occur within any block). If $n\ge 1000$, the partition has at most three blocks. An exact finite check below lowers the cutoff to $29$.

This condition holds for sufficiently tight clusters about fixed distinct centers with pairwise distinct intercenter distances. Indeed, for clusters of radius at most $r$, within-block distances are at most $2r$ and distances between centers a distance $L$ apart lie in the band $[L-2r,L+2r]$. It suffices that all center distances and all their pairwise numerical gaps exceed $4r$.

## Rank budget

The hypothesis is closed under coarsening: a distance formerly confined to a single block pair either stays confined to a new pair or becomes entirely internal. Thus reduce to four blocks, with sizes $an,bn,cn,dn$, where $a\ge b\ge c\ge d>0$ and their sum is one.

A fixed-distance graph has degree at most three. For any cross-block edge between blocks of sizes $s$ and $t$, the rank of its length is at most $3\min(s,t)$, since the entire class is between those blocks. If some union of whole classes has rank cap $K$, it has at most $K(K+1)/2$ edges: each rank occurs at most once. Using ranks beyond $n-1$ in the upper bound is harmless.

* The $dn(n-dn)$ edges from the smallest block all have rank at most $3dn$. Dividing the resulting inequality by $dn$ gives $dn\ge(2n-3)/11$. In particular every block has mass at least $0.18$.
* All cross-block edges have rank at most $3bn$. Consequently
  ~~~math
  1-a^2-b^2-c^2-d^2\le 9b^2+3b/n.
  ~~~
  The sum of squares is at most $0.46^2+3(0.18)^2=0.3088$: with every entry at least $0.18$, the maximum concentrates all excess mass in one entry. If $b\le 0.276$, the right side is at most $0.686412<0.6912$. Thus $b>0.276$.
* Cross-block edges touching either of the two smallest blocks have rank at most $3cn$. Counting them without double-counting the edges between the small blocks gives
  ~~~math
  c(1-c)+d(1-c-d)\le 4.5c^2+1.5c/n.
  ~~~
  For fixed $c$, the left side's $d$-term is increasing on $0.18\le d\le c$, because $1-c-2d\ge 1-3c\ge0$. (The third largest mass $c$ is at most $1/3$.) Substituting $d=0.18$ gives $5.5c^2-0.82c-0.1476+1.5c/n\ge0$. This polynomial is increasing for $c\ge0.18$. At $c=0.25$ it is at most $-0.008475$, so $c>0.25$.
* Now $a=1-b-c-d<0.294$, and $2b\le 1-c-d<0.57$. The sum of squares of four masses in $[0.18,0.30]$ with total one is at most $0.30^2+0.30^2+0.22^2+0.18^2=0.2608$. To see this, move mass from the smaller to the larger of two interior entries until one reaches an endpoint; convexity does not decrease the sum of squares. At most one interior entry remains, giving the listed entries in some order. Hence the all-cross-edge inequality would require $0.7392\le 9(0.285)^2+3(0.285)/1000=0.73188$, a contradiction.

## Allowing collisions between center distances

Suppose distances are divided into disjoint bands: a short band for within-block edges only, and one band for each distinct positive intercenter distance. Every cross-block edge lies in the band of its block pair, but several pairs may have the same band. Let $G_L$ on the block indices have precisely the pairs in band $L$ as edges. Let $\tau_L$ be the minimum total size of a vertex cover of $G_L$. Every length in that band has rank at most $3\tau_L$: all of its edges touch at least one of the cover's points. For any collection $J$ of cross bands, putting $K=\min(n-1,3\max_{L\in J}\tau_L)$ gives the necessary inequality
~~~math
\sum_{L\in J}\sum_{ij\in E(G_L)}s_i s_j\le K(K+1)/2,
~~~
where $s_i$ is the size of block $i$. Thus center-distance collisions can only help by allowing bands with larger weighted covers; they do not remove the rank constraints. For example, with $k$ equally sized blocks and at most $t$ pairs in each band, a cover uses at most $t$ blocks, so the all-cross-edge bound for a sequence with fixed $k,t$ requires $1-1/k\le (3t/k)^2$ in the limit.

## Checks and scope

The four-block proof uses the histogram and degree cap but does not assume collinearity of the centers, or require a separate analysis of the geometry inside blocks. An exhaustive integer check of the three nested rank budgets (edges incident to the smallest block, edges touching either of the two smallest blocks, and all cross edges) rules out every four-block size partition for $29\le n<1000$. This computation is not used in the large-size proof. The same tests admit three-block sizes, for instance $(563,255,182)$ at $n=1000$; this is a feasible tuple for the inequalities, not a realized geometry.

The finite check is reproducible with the following standard Python. The first loop starts at the smallest block size permitted by its rank budget. The next two loops enumerate the sorted middle sizes. The largest size is fixed by their sum.

```python
def survivors(n):
    for d in range((2*n + 7)//11, n//4 + 1):
        for c in range(d, (n-d)//3 + 1):
            k = min(n-1, 3*c)
            if 2*(c*(n-c) + d*(n-c-d)) > k*(k+1):
                continue
            for b in range(c, (n-c-d)//2 + 1):
                a = n-b-c-d
                k = min(n-1, 3*b)
                if n*n - (a*a + b*b + c*c + d*d) <= k*(k+1):
                    yield a, b, c, d

assert all(not list(survivors(n)) for n in range(29, 1000))
```

The obstruction does not show that an arbitrary large crescent has a partition with separated bands, and does not rule out two- or three-block limits. A next question is whether repeated distances in any finite planar center template can supply the large weighted covers that these budgets require.

References for the conjecture and geometric background: [Erdős #217](https://www.erdosproblems.com/217), [Burt et al.](https://arxiv.org/abs/1509.07220), and [Classification of crescent configurations](https://arxiv.org/abs/1610.07836v3).
