# How many negative neighborhood sums could matter?

The [reflected examples](paired-squares.md) give negative grouped contributions even after imposing the [local frequency tests](patterns.md). They have a long forced row. We can exclude all such rows at once, and exclude even an arbitrary exponentially large list of closed neighborhoods at each component size. This gives a necessary multiplicity condition on any return to uniqueness.

Use the [main notation](README.md) and let

```math
 \gamma=-\tfrac1{13}\log(1-\eta^5)>0 .
```

**Theorem.** In the signed sum in the integral criterion apply all the previous exclusions, including the local pattern tests. One may also impose the following restrictions at the cost of another bounded additive error in the integral.

1. For sufficiently large $k$, the largest solid square in $C$ has side between $c\sqrt{\log k}$ and $C_1\sqrt{\log k}$. The upper bound holds even for its closed neighborhood. In either axial direction the longest straight segment of sites in the closed neighborhood has at most $C_1\log k$ sites.
2. At each size $k$ discard any collection of at most $\exp(\gamma k/2)$ translation classes of closed neighborhoods.

The constants can be chosen using only $[a,b]$. The lists may depend measurably on $n,s,k$. Keep the full nonnegative field sum as before.

**Consequence.** Suppose there are multiple Gibbs states at $e^a$ and a unique one at $e^b$. For every fixed $K$ and all sufficiently large even $n$, at some $s\in[a,b]$ and some common size $k>K$ there must be **more than** $\exp(\gamma k/2)$ translation classes of closed neighborhoods with strictly negative grouped scores. For this assertion impose restriction 1 and all previous shape tests, and group by size and neighborhood up to translation. The score of a group is the expectation of the sum over its components of

```math
 k\delta\,\mathbf 1_{k|\delta|>L}+h' k^2.
```

In particular, the obstruction from square attachments cannot by itself account for a loss of order. A bound on the number of negative groups would suffice, even if some are strictly negative.

## Uniform estimates

Work with a component rooted at $x$ of size $k$ and condition on both exteriors of the ball of radius $2k+10$ about $x$. All field comparisons here are for $|t|\le h_n(s)$, freezing the tests at the parameters of evaluation. Write $S=N[C]$. For any prescribed set $T$ of $u$ sites required to lie in $S$, the conditional probability of this requirement together with the rooted size is at most

```math
 e^{-\gamma u}.
```

Indeed $S$ must lie within distance $k$ of $x$, so consider only $T$ in this ball. Greedily pack at least $u/13$ sites of $T$ with pairwise distance at least three. A ball of radius two has at most 13 sites. The resulting closed radius-one balls are disjoint and contained in the conditioning domain. Each must contain a disagreement. Even conditional on all the other sites, all vertices of one such ball are vacant in both samples with probability at least $\eta^5$ by successively exposing at most five sites. Iterating proves the bound.

To exclude long segments or squares, apply this to the first $\lceil A_0\log k\rceil$ sites of a segment or to a square of side $\lceil\sqrt{A_0\log k}\rceil$, with $A_0=12/\gamma$. If an indicated length exceeds the torus side, such a segment or square with distinct sites does not occur. There are $O(k^2)$ possible initial sites and three types. This costs $O(k^{-10})$ in conditional probability. The lower bound on the solid square in $C$ already follows from the pattern test at the largest tested side by taking the whole window as pattern and reducing $c$ to absorb rounding.

For a listed neighborhood use $T=S$ in the sense of prescribing its entire translated set. Only sizes between $k$ and $5k$ are possible. Each translation class has at most $5k$ translates containing $x$. A union bound over the list costs at most $5k\exp(-\gamma k/2)$.

To transfer either estimate use the root observable equal to $\delta$ on the discarded event at size $k$ and zero elsewhere, including the earlier tests if desired. It is supported in the conditioning ball. It changes sign under odd translation along with the root, since we discard whole translation classes. As in the [thin-component proof](README.md#removing-thin-components-of-arbitrary-size), a conditional probability bound $p_k$ costs $O(m k^3 p_k)$ per root in the expectation difference between fields $h$ and $-h$. Both bounds above are summable with this weight. The signed expectation removed is therefore $O(Vm)$, as required.

## Proof of the consequence

If the assertion fails along a subsequence, at every $s$ and every size $k>K$ on that subsequence list all negative groups. The lists are measurable since the tori are finite and all comparisons use continuous functions or threshold tests. Remove their signed terms using restriction 2. Removing the signed terms for $k\le K$ costs a bounded error as well, by the same root estimate with $p_k=1$ for these finitely many sizes. Every remaining group has nonnegative score, and unused field terms are nonnegative. This gives a uniform lower bound on the original integrals, contradicting the [endpoint criterion](README.md#a-criterion-involving-only-the-remaining-signed-terms).

The multiplicity condition is necessary only. The bound does not determine the signs or the combined probability weights of the remaining groups.
