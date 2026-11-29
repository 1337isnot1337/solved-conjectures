# Positive density of simultaneous logarithmic margins at every fixed window size

For each positive integer $R$ there are $c_R,d_R>0$ such that, for every sufficiently large $X$, a proportion at least $d_R$ of the primes $p_n\in[X,2X]$ satisfy

```math
p_{n+i}+p_{n-i}-2p_n>c_R\log X\qquad(1\le i\le R).
```

Here the proportion is among primes, and both constants may depend on the full window size. The argument also yields the simultaneous negative inequalities with the same interpretation. The unbounded window in [Erdős #454](https://www.erdosproblems.com/454) remains outside this conclusion.

## Limits of the local gap process

Choose $p_n$ uniformly from the primes of $[X,2X]$. Consider the two-sided adjacent gaps about $n$, each divided by $\log X$. Far enough to the left that a prime index would be undefined one may set the corresponding coordinate to zero. Each fixed coordinate has bounded first moment uniformly for large $X$: sum its gaps by telescoping and use the prime number theorem. The laws are tight in the countable product of nonnegative half-lines, by coordinatewise tightness. Take any weak limit along a subsequence tending to infinity. It is shift invariant because shifting the center index by one changes the sample of indices at only two endpoints. The limit has a finite mean gap by truncation and Fatou's inequality.

For this limit the left and right partial sums of gaps have the same almost-sure slope $v$, the conditional expectation of the gap given the invariant sigma field, by the two-sided ergodic theorem. Thus almost surely the two-sided path $S_j$ obtained by summing gaps with $S_0=0$ has $S_j-vj=o(|j|)$ at both ends.

## A sieve estimate excluding exact ties in the limit

Fix $i\ge1$. We show that $S_i+S_{-i}-2S_0$ has no atom at zero. For $T\ge1$ the chance that either of the two prime distances from the original center exceeds $T\log X$ is $O_i(1/T)$ by the first-moment bound. In the remaining event let $a,b$ denote the left and right distances. An absolute normalized margin at most $\delta$ forces $|b-a|\le\delta\log X$.

For fixed positive $a,b\le T\log X$, the uniform upper-bound sieve for the three translates $0,a,a+b$ gives at most

```math
C\frac{X}{(\log X)^3}G(a)G(b)G(a+b),\qquad
G(h)=\prod_{p\mid h}(1+C/p)
```

prime triples in this range, for a sufficiently large absolute $C$ and $X$ sufficiently large for fixed $T$. This follows from the usual sieve product since every prime outside the divisors of $ab(a+b)$ sees three different translates. The finitely many primes up to three are absorbed into the constant; an inadmissible tuple has no triples in this large range. [Uniform Selberg sieve bound, Lemma 2 of A power lower bound for runs of distinct prime gaps](https://www.ulam.ai/research/erdos852.pdf)

For every fixed $k$, $G(h)^k$ has bounded mean on initial intervals. Expand by squarefree divisors and use the convergent product with local factors $1+((1+C/p)^k-1)/p$. Hölder's inequality now bounds the sum of $(G(a)G(b)G(a+b))^2$ over $a,b\le U$ by $O(U^2)$, since each sum $a+b$ occurs at most $U$ times. By Cauchy–Schwarz the sum of the unsquared weights on the diagonal band is $O(U\sqrt{U(1+\delta\log X)})$ for $U=\lfloor T\log X\rfloor$. Dividing the sieve count by the number of sampled primes bounds the probability by $O_i(1/T)+O_T(\sqrt\delta)+o_T(1)$. Applying the weak-convergence open-set inequality to an open band, then taking $\delta$ down to zero and $T$ to infinity, excludes an atom at zero. By stationarity and countability, almost surely no finite symmetric difference at any site ties exactly.

## A deterministic minimum argument

Let $F_j=S_j-vj=o(|j|)$. Fix $R$. Suppose that at every site $j$ at least one of its first $R$ symmetric differences is strictly negative. For $|j|\le R$ choose a negative witness at each site. For sufficiently small $\epsilon>0$ all these finitely many witnesses remain negative after adding $\epsilon|j|$ to $F_j$. At sites $|j|>R$ the added function is affine throughout the window, so a negative witness persists there as well. But $F_j+\epsilon|j|$ tends to positive infinity at both ends and attains a minimum. Its symmetric differences at that site are all nonnegative, a contradiction. There is consequently a site with all first $R$ differences nonnegative. In the limiting gap process they are strictly positive by the no-ties result. Applying the same reasoning to $-F$ gives a site with all differences strictly negative.

By stationarity the probability of the positive event at the origin is positive: otherwise the countable union over all sites would have probability zero. Finally, if there were no uniform constants in the stated theorem, one could take $X_j\to\infty$ along which the proportion with all margins above $(\log X_j)/j$ is less than $1/j$. A weakly convergent subsequence would then give probability zero for every fixed strictly positive threshold at the origin, by the open-set inequality. Their countable union contradicts the result just proved. This also explains why no quantitative dependence on $R$ is asserted.
