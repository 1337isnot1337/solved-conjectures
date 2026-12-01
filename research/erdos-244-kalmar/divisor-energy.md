# The divisor sum retained by the prime-pair sieve

Let $K,D,X,u_i$ and $\delta_X$ be as in the [inverse-cover lemma](inverse-cover.md). Write $w(d,r)$ for the total mass of the indices in the class $r$ modulo $d$ under a probability vector $w$ on the indices. Consider the minimum

```math
M=\min_w\left(K\sum_i w_i^2+
     \sum_{\substack{d\le D\\d\ {\rm squarefree}}}
       \frac{1}{d}\sum_{r\bmod d}w(d,r)^2\right).
```

For each compact interval of bases the same prime-pair estimate and Cauchy–Schwarz argument give $\delta_X\gg_{A,B}1/M$. Indeed the diagonal second moment is at most $\pi(X)\sum_iw_i^2$, and the factor $K$ has the order of $\log X$. For different shifts use the short-divisor bound and sum the squared class masses exactly. This criterion retains the reciprocal weight of each modulus that a power-law cover discards.

### A certificate applying to every index

Define the local divisor kernel for integers $h$, including zero, by

```math
J_D(h)=\sum_{\substack{d\le D,\ d\mid h\\d\ {\rm squarefree}}}1/d .
```

Choose a minimizing probability $w$. For each index $i$ its potential satisfies

```math
K w_i+\sum_jw_jJ_D(u_i-u_j)\ \ge\ M.
```

To prove this, differentiate the energy on the segment from $w$ toward the probability concentrated on $i$ at its starting endpoint. The derivative is twice the left side minus twice the energy at $w$, and is nonnegative by minimality.

Equivalently $1/M$ is the least squared cost of nonnegative coefficients $a_i,b_{d,r}$ satisfying

```math
 a_i+\sum_d b_{d,u_i\bmod d}\ge1\quad\hbox{for every }i,
 \qquad {\rm cost}=\frac1K\sum_i a_i^2+
               \sum_d d\sum_{r\bmod d} b_{d,r}^2 .
```

The potential gives a feasible family by setting $a_i=Kw_i/M$ and $b_{d,r}=w(d,r)/(dM)$. Its cost is exactly $1/M$. For the reverse inequality, multiply the covering constraints by $w_i$, sum, and apply weighted Cauchy–Schwarz. The result is $`1\le\sqrt{M\,{\rm cost}}`$. All sums over $d$ here are over the same squarefree moduli through $D$.

### Concentration near a common list of shifts

If the base is a counterexample, then along the bad cutoffs $M\to\infty$. All but $O(K/M)$ indices satisfy $K w_i\le M/4$. For each of those indices the mean of $J_D(u_i-u_j)$ with $j$ drawn from $w$ is at least $3M/4$. In this mean the term $j=i$ costs at most $[M/(4K)](1+\log D)=o(M)$. Every kernel value is bounded by $H=1+\log D$. It follows that, for all sufficiently large $K$, a random $j$ has $j\ne i$ and $J_D(u_i-u_j)\ge M/4$ with probability at least $M/(4H)$.

Sample $\lceil 4H/\sqrt M\rceil$ indices independently from $w$. The expected fraction of indices missed by all distinct qualifying samples is at most $O(1/M)+\exp(-\sqrt M)$. Some sample list therefore covers $K-o(K)$ indices. Its size is $o(\log K)$. For each covered $i$ at least one listed $j\ne i$ has

```math
\prod_{p\mid u_i-u_j}(1+1/p)\ \ge\ J_D(u_i-u_j)\ \ge\ M/4 .
```

The same weighted list must work across all the covered indices. This necessary condition for a specific base can be substantially more restrictive than finding a single modulus with a short multiplicative orbit. The argument gives no converse from a list of large pair products to zero prime-sumset density.
