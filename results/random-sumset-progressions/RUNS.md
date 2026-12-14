# The run law with polynomially many expected holes

Let $N$ be prime, $q=N^{-1/2+o(1)}$, and $b=1-\delta=N^{-o(1)}$, where $\delta$ is the exact probability a sum is missing. Suppose $H=N\delta\ge N^\eta$ for some fixed $\eta>0$. Put $\kappa=-\log b$. For every integer $1\le k\le N$ set

```math
 \mu_k=\tfrac12 N(N-1)\delta b^k .
```

Then uniformly in $k$,

```math
 \Pr(M\lt k)=\exp(-\mu_k)+o(1).
```

The fixed square-root and fixed logarithmic cases of this argument are due to [Talia](https://projectdiderot.com/papers/5d057251-728d-4e8b-924e-f2970a01c19d). We work with arbitrary varying $b$, including $b\to0$. We need the bounds for near misses as well as for exact multiples of $\log N$ because the factor between consecutive means can diverge.

## 1. Events and typical tuples

First take any sequence of $k$ such that $\mu_k=N^{o(1)}$, with $\log\mu_k=o(\log N)$ of either sign. Then

```math
 \kappa k=\log(N(N-1)\delta/2)+o(\log N),\qquad
 k\to\infty,\qquad k\delta=O(\log N),\qquad
 k=O(N^{1-\eta}\log N).
```

Here $\kappa\ge\delta$ and $\kappa=o(\log N)$. Choose one step $d$ from each nonzero opposite pair. For $x\in\mathbb F_N$ count the event that $x$ is missing and the $k$ points $x+i d$, $1\le i\le k$, are present. Call the latter set the run and $x$ the anchor. Write $Z$ for the number of these events. Except when there are no holes, $Z>0$ is equivalent to $M\ge k$. The exception has probability $o(1)$ by the two-hole estimate in [Occupancy, Section 1](OCCUPANCY.md) and Chebyshev's inequality, since the hole count has variance at most $H+H^2 N^{-1/2+o(1)}$.

Fix a factorial moment order $r$. By [Occupancy, Section 2](OCCUPANCY.md), a tuple of $r$ distinct events with $a$ distinct anchors and union of runs of size $w$ has joint probability

```math
 (1+o(1))\,\delta^a b^w
```

uniformly, unless an anchor lies in a run, in which case the probability is zero. Call the former tuples compatible. It suffices to sum these weights over compatible tuples.

Put $D=(\log N)^2$. Call a pair strong if the runs intersect in at least two points and in more than $k/D$ points. For independent uniform choices of two events from the index set, the expected intersection size is $k^2/N$. The probability of a strong pair is at most $Dk/N=o(1)$. The probability that an anchor lies in the other run is $k/N$, and equality of anchors has probability $1/N$.

Consider tuples with no strong pair. When $k\ge D$ the pairwise overlaps are at most $k/D$. Their total effect on the weight is a factor at most $\exp(O_r(\kappa k/D))=1+o(1)$. If $k\lt D$ the overlaps are at most one. The possible factor is $b^{-O_r(1)}=N^{o(1)}$, and the fraction of tuples with any overlap is $O_r(k^2/N)=N^{-1+o(1)}$. These estimates suffice when the anchors are distinct. For $a\lt r$ the fraction with $a$ distinct anchors is $O_r(N^{a-r})$ and the extra weight factor is $\delta^{a-r}$. Their product is $O_r(H^{a-r})$, still negligible after multiplication by $N^{o(1)}$. Thus the no-strong-pair sum is $(1+o(1))\mu_k^r$.

## 2. Counting a large intersection

Two compatible distinct events with the same step have disjoint runs. Otherwise one anchor lies in the other run. For distinct chosen steps $d,d'$ the index pairs of common points lie in a translate of

```math
 \Lambda=\{(i,j)\in\mathbb Z^2:i d=j d'\pmod N\}.
```

Let $t$ be the minimum nonzero maximum-coordinate norm in $\Lambda$. Then $2\le t\le 2\sqrt N$. The lower bound uses $d'\ne\pm d$ and the upper bound follows by pigeonholing a square of more than $N$ integer points into the $N$ cosets. A shortest vector $v$ is primitive since any common divisor of its coordinates would be smaller than $N$ and invertible modulo $N$. Both coordinates are nonzero.

For points of the translate in the $k$-by-$`k`$ index box, the determinants with $v$ lie in one residue class modulo $N$ and in a real interval of length at most $2tk$. Each determinant value gives a line with at most $1+k/t$ integer points. Hence the overlap is at most

```math
 (1+2tk/N)(1+k/t)
 \le 1+k/t+O(k/\sqrt N+k^2/N)
 \le (1/2+o(1))k .
```

A strong pair has $t=O(D)$. For $k\ge 4D$ this follows from the first upper bound expanded on the second line, since $k/N\ll1/D$ with ratio tending to zero. For smaller $k$ subtract two distinct common index pairs. Thus for each first step only $O(D^2)$ choices of the second step are possible, by counting the coordinate pairs of a short vector. At any fixed second step the sum of overlap sizes over translations is $k^2$. Hence at most $kD$ translations are possible for a strong pair.

## 3. Exceptional tuples

Start a tuple with a specified strong pair. For fixed first event, the second has at most $O(D^2 kD)$ choices with a new anchor, and $O(D^2)$ with the old one. It contributes at least $(1/2-o(1))k$ new positive tests. Its total multiplicative cost in the sum of weights is therefore at most

```math
 O(D^2(1+\delta kD))\,b^{(1/2-o(1))k}
 \le N^{-(1+\eta)/2+o(1)}.
```

Every further event costs at most $N^{o(1)}$ in total. Indeed if strong with an earlier one the same counting bound without the power of $b$ is polylogarithmic. Otherwise it overlaps the preceding union by $O_r(\max(1,k/D))$ points. The total weight factor, summing separately over known and new anchors, is at most

```math
 O_r(N^2\delta+N)\, b^k
 \exp\big(O_r(\kappa\max(1,k/D))\big)=N^{o(1)} .
```

Reordering so that one strong pair comes first costs only a bounded factor. The first event contributes $\mu_k$. Thus the entire strong-pair sum is $o(\mu_k^r)$, including when $\mu_k$ tends to zero subpolynomially.

This proves the falling factorial moment estimate $(1+o(1))\mu_k^r$. If $\mu_k$ tends to a positive finite value, the Bonferroni inequalities give the stated zero probability. If $\mu_k\to0$ use the first moment. If $\mu_k\to\infty$ use the first two moments and Chebyshev's inequality. A subsequence argument covers oscillation.

Finally, outside the range $1/\log N\le\mu_k\le\log N$, compare by monotonicity with the first index having $\mu_k\le1/\log N$ or the last having $\mu_k\ge\log N$, as appropriate. Those indices exist for large $N$ since $N\kappa\ge H$ and $\kappa=o(\log N)$. They still satisfy $\log\mu_k=o(\log N)$ since one step changes it by $\kappa$. This proves uniformity.
