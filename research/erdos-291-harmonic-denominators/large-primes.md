# A larger range free of cancellation primes for almost all indices in logarithmic density

For $n\ge2$ let $P(n)$ be the largest prime divisor of $q_n=L_n/d_n$, with $P(n)=1$ when $q_n=1$. The pointwise estimate $P(n)\ll n/\log n$ follows from the size of a harmonic numerator and Shiu's leading-digit criterion. The following estimate replaces the single power of the logarithm by almost two on a set of logarithmic density one.

**Theorem.** For any positive function $f$ tending to infinity,
```math
P(n)\le \frac{n f(n)}{(\log n)^2}
```
on a set of logarithmic density one. More quantitatively, for all sufficiently large $T$ and every $1\le D\le T^2$, the measure of real $t\in[T,2T]$ such that $n=\lfloor e^t\rfloor$ has a cancellation prime $p$ with $n/p\le D$ is $O(D/T)$, with an absolute implied constant.

**Proof.** Throughout this block $p\ge n/T^2>\sqrt{n}$ for sufficiently large $T$. Thus $p$ has exponent one in $L_n$. Its leading digit is $d=\lfloor n/p\rfloor\le D$. By Shiu's criterion $p\mid u_d$, the reduced numerator of $H_d$. Also $\log p\ge T/2$. The bound $\log u_d\ll d$ follows from $u_d\le L_d H_d$, Chebyshev's bound $\log L_d=O(d)$, and $H_d\le 1+\log d$. Therefore for a given $d$ there are at most $O(d/T)$ different eligible primes, by taking their product. For each such pair the integers $n$ lie in $[dp,(d+1)p)$, a cell of logarithmic length $\log(1+1/d)\le1/d$. The endpoints are integers, so taking $n=\lfloor e^t\rfloor$ gives exactly this length before restriction to the block. Summing over $d\le D$ gives $O(D/T)$.

If the displayed bound on $P(n)$ fails, then $n/P(n)\le4T^2/F_T$, where $F_T$ is the infimum of $f(n)$ over $e^T-1\le n\le e^{2T}$. We have $F_T\to\infty$. Once $F_T\ge4$, the block estimate shows that the exceptional proportion of $[T,2T]$ is $O(1/F_T)$ (it is zero if the digit bound is below one). Summing dyadic blocks in logarithmic time and using the [integer-weight comparison](log-density.md) proves the assertion.

## Remaining range for equality

For every fixed finite set $S$ of primes there is a set of positive lower logarithmic density on which no member of $S$ divides $q_n$. To see this, return near phase zero for all the bases, then use a fixed small positive time shift so all leading digits are one. The resulting relatively open set in the compact flow closure has positive Haar measure. The finite-family convergence is proved in the [logarithmic-density note](log-density.md). Fixed-prime good windows also appear in [earlier work](https://github.com/lefttosolve2/open-math-agents/pull/173648).

Removing a set of logarithmic density zero from these simultaneous good windows preserves positive lower logarithmic density. Hence one can avoid any fixed list of small primes and *simultaneously* all primes larger than $n f(n)/(\log n)^2$ on a positive-lower-logarithmic-density set. A second choice is to start with the positive-lower-logarithmic-density set that avoids the compulsory digit $p-1$ in all odd prime bases, as established in [the answer to Guan's question](https://mathoverflow.net/a/372455). That set too survives removal of our exceptional indices. Neither argument excludes the remaining intermediate prime divisors.
