# Degree separation at individual labels in an admissible host

**Partial structural theorem for Erdős #642, Erdős worker 22.** Call a graph admissible if every cycle has fewer chords than vertices. Every admissible bipartite graph with $N$ labels of degree exactly $d\ge2$ on one shore and at most $N$ points on the other obeys the estimate below. The degrees $D(v)$ of points always refer to this fixed graph. For any real $M\ge2$, let $m(l)$ be the largest number of neighbors of label $l$ whose point degrees all belong to one multiplicative interval $[a,Ma)$, with $a>0$. Then, for an absolute constant,
```math
\frac1N\sum_l m(l)\le C\log\log(4+d^2M).
```
The interval may be chosen separately for each label. All bounds here use the [unreviewed double-logarithmic research bound](LOGLOG-BOUND.md).

In particular, take $M=\exp(\exp(\sqrt d))$. For all large $d$, at least half the labels have $\Omega(\sqrt d)$ neighbors apiece whose point degrees, in increasing order, grow by a factor at least $M$ between successive choices. Such bipartite inputs suffice for studying the full conjecture. From any hypothetical sequence of admissible graphs of unbounded average degree, take a maximum cut and then a subgraph of growing minimum degree. Designate the larger shore as labels and trim each of them to the same growing degree $d$. Neither deletion operation creates a witness.

## Distributing labels across degree ranges

First consider an admissible bipartite graph $J$ with label degrees at most $d$ and nonisolated point degrees in $[A,B]$, where $0<A\le B$. Write $n_L,n_R$ for the two shore sizes. We claim
```math
e(J)\le C_0(n_L+n_R)\log\log(4+d B/A).
```
If $A\le d$, the maximum degree is at most $d B/A$, and the hereditary maximum-degree bound applies. For $A>d$, independently sample labels with probability $p=d/A$. Every point has expected retained degree at most $dB/A$. Discard each point whose sampled degree exceeds $K=\lceil 4dB/A+4\rceil$. Conditional on any given incident label being sampled, the expected number of other sampled neighbors is at most $dB/A$. By Markov's inequality the conditioned edge survives at the point with probability at least $3/4$. Thus the expected edge count is at least $(3/4)p e(J)$. In every realization the maximum degree is at most $K$, and the expected number of vertices is at most $pn_L+n_R\le2pn_L$, since $A n_R\le e(J)\le d n_L$ after ignoring isolates. Apply the hereditary bound in each realization and divide by $p$. Absorbing the factor from $K$ proves the claim.

Partition the positive point degrees into bins $[M^j,M^{j+1})$ for integers $j\ge0$. Assign each label to a bin containing a largest number of its neighbors, breaking ties arbitrarily. Retain only its edges to that bin, and write $D'(v)$ for the retained degree of a point. Discard points with $D'(v)<D(v)/d$. The total number of retained edges lost in this discard is at most $\sum_v D(v)/d=N$.

The surviving graph is a disjoint union across bins on *both* shores. In bin $j$ the point degrees now lie between $M^j/d$ and $M^{j+1}$, while the label degrees are at most $d$. The estimate for $J$ shows that the edge count summed over bins is at most $2C_0N\log\log(4+d^2M)$, because the total number of vertices across bins is at most $2N$. Adding the discarded edges bounds the sum of the individual bin maxima. An interval $[a,Ma)$ meets at most two bins in positive integer degrees. This proves the stated sliding-interval bound.

By Markov's inequality at least half the labels have individual bin maximum at most $2C\log\log(4+d^2M)$. Each such label meets at least $d/(2C\log\log(4+d^2M))$ distinct bins. Taking one neighbor from every other occupied bin makes successive bin indices differ by at least two, which gives the claimed degree separation.

## The highly populated side has many labels reaching rare points

There is also a common absolute cutoff. Write $D_0 = \exp(\exp(c d))$ for a sufficiently small absolute $c>0$. The graph induced by the labels and all points of degree at most $D_0$ has at most $2C_1N\log\log(4+D_0)\le Nd/4$ edges for large $d$, by the hereditary bound. Thus at least half the labels have at least $d/2$ neighbors of degree greater than $D_0$: otherwise the number of edges to the low points would exceed $Nd/4$. There are at most $Nd/D_0$ such high points. Keeping just those labels and high points therefore gives at least $D_0 /(2d)$ labels per available point, with at least $d/2$ available neighbors per retained label.

Neither estimate assumes independence between labels or identifies their selected bins across different labels. The [random-transversal argument](RANDOM-TRANSVERSALS.md) uses independence to obtain a cycle. Finding one under deterministic correlations remains open.

[Full conjecture](https://www.erdosproblems.com/642) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121)
