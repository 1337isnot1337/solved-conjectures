# The divisor increment has its normal logarithmic size on every orbit

Let $h(n)=n+\tau(n)$ and let $v_2(k)$ be the exponent of 2 in $k$. Fix $0<\delta<1$ and $\epsilon>0$. Let $X^\delta\le H\le X$ and let $V$ consist of the values of any one orbit in $[X,X+H)$, provided that orbit starts at or below $X$. Write $L=\log X$ and $\ell=\log L$. Except at $O_{\epsilon,\delta}(|V|/\log \ell)$ of its visited integers, both estimates hold:

```math
 \left|\frac{\log\tau(n)}{\ell}-\log2\right|\le\epsilon,
 \qquad
 \left|\frac{v_2(\tau(n))}{\ell}-1\right|\le\epsilon .
```

The exceptional proportion goes to zero uniformly over the choice of orbit. Thus a divisor count on a trajectory has the usual logarithmic order in *iterate time*. An orbit may sample a sparse subset of the integers, so the ambient normal order alone does not prove this. The result bounds the time taken to cross an interval from above and constrains the gaps of any two orbits that never meet.

## Which increments a short segment can use

The standard divisor bound gives $\max_{n\le3X}\tau(n)=X^{o(1)}$. The total of the increments starting in $V$ is $H+O(X^{o(1)})$ by telescoping at the entry and exit. Shiu's short-interval estimate gives $\sum_{X\le n\lt X+H}\tau(n)^2\ll_\delta HL^3$. Cauchy–Schwarz therefore gives $|V|\gg_\delta H/L^3$. In particular at most $O(H/L^6)$ visited integers have an increment larger than $L^6$. [Passage bound and Shiu's hypotheses](orbit-passage.md) · [Shiu, Theorem 1](https://doi.org/10.1515/crll.1980.313.161)

Take $u=\lceil30\ell\rceil$ and $y=u+1$. At all but $O_\delta(HL^{-10})$ integers in the interval every prime exponent is below $u$. Count multiples of $p^u$ to bound the exceptions by $H\sum_{p\ge2}p^{-u}+O((3X)^{1/u})$. Away from these exceptions every prime factor of the divisor count is at most $y$. Let $S$ consist of all such smooth positive integers at most $L^6$. Then $\log |S|\ll \ell/\log \ell$. Indeed with $b=1/\log y$ use the bound $|S|\le L^{6b}\prod_{p\le y}(1-p^{-b})^{-1}$. In the logarithm the primes up to $\sqrt y$ cost $O(\sqrt y\log\log y)$ and the remaining primes cost $O(y/\log y)$ by Chebyshev's bound.

## Retaining a range of prime divisors

Put $Z=X^{1/\ell^2}$ and let $W(n)$ count the distinct primes dividing $n$ in $L^8\lt p\le Z$. For each fixed $\eta>0$, except at $O_{\eta,\delta}(HL^{-10})$ integers in the interval, the following estimates hold:

```math
 0\le \omega(n)-W(n)\le\eta \ell,\qquad
 0\le \omega(n)-\omega_1(n)\le\eta \ell,\qquad
 0\le \log\tau(n)-(\log2)\omega(n)\le\eta \ell .
```

Here $\omega_1$ counts primes with exponent exactly one. For the first estimate apply Shiu to the multiplicative function $r^{\omega(n)-W(n)}$ for fixed $r>1$. Its prime value is 1 inside the retained range and $r$ outside. The omitted reciprocal-prime sum up to $3X$ is $O(\log \ell)$ by Mertens, so the mean is $O_{r,\delta}(\ell^{O_r(1)})$. All growth constants in Shiu's hypotheses are uniform in the cutoffs, since this function is bounded above by $r^{\omega(n)}$. For the second and third estimates use $r^{\omega(n)-\omega_1(n)}$ and $(\tau(n)/2^{\omega(n)})^{\log r}$ respectively. Both have prime value 1 and meet the same subpolynomial growth and prime-power hypotheses, giving bounded means. Markov's inequality, with $r$ sufficiently large depending on $\eta$, gives all three power savings. The inequalities $\omega_1(n)\le v_2(\tau(n))\le\log\tau(n)/\log2$ will transfer estimates for $W$ to the two quantities of interest.

## Many atypical sites at fixed offsets

For every fixed $0<\eta<1$ there is a $c_\eta>0$ as follows. Take any fixed $m$ distinct nonnegative offsets $a_i\le L^7$ and average over integers $X\le n\lt X+H$. The proportion for which *all* $W(n+a_i)\ge(1+\eta)\ell$ is $O_{m,\eta,\delta}(L^{-mc_\eta})$. The same bound holds when all $W(n+a_i)\le(1-\eta)\ell$.

Write $N=\sum_i W(n+a_i)$. Each retained prime divides at most one of these translates, since it exceeds every nonzero difference. The $m$ permitted residues give local probability $m/p$ and total mean in the independent model $\mu=m(\ell+O(\log \ell))$. For any fixed $C$ and moment order $j\le C\ell$, counting residue classes by the Chinese remainder theorem compares $\mathbb E\binom Nj$ to the elementary symmetric sum of the independent probabilities with error $O((mZ)^j/H)$, uniform in the offsets. This is $X^{-\delta+o(1)}$ even after summing through $C\ell$. The symmetric sum is at most $\mu^j/j!$.

For the upper tail take $j=\lfloor m\eta \ell/2\rfloor$. On $N\ge m(1+\eta)\ell$, divide the moment bound by $\binom{\lceil m(1+\eta)\ell\rceil}{j}$. The resulting main term is at most $(\mu/(m(1+\eta)\ell-j))^j$, which decays like $\exp(-c_\eta m \ell)$ for sufficiently small $c_\eta>0$.

For the lower tail take $r=1-\eta$. The even Bonferroni truncation of $(1-(1-r))^N$ through $2\lceil C\ell\rceil$ gives $\mathbb E r^N\le\exp(-(1-r)\mu)+O(L^{-B})$ for any fixed $B$, choosing $C$ large in terms of $B,m$. Indeed in the independent model the difference between adjacent truncations is at most $\mu^{2\lceil C\ell\rceil+1}/(2\lceil C\ell\rceil+1)!$, and the exact independent expectation is at most $\exp(-(1-r)\mu)$. The previous residue-class estimate controls the comparison. Markov's inequality at $N\le m(1-\eta)\ell$ gives main exponent $-m[\eta+(1-\eta)\log(1-\eta)]+o(1)$ as a power of $L$. The bracket is strictly positive. Taking $B$ large proves the claimed bound.

## Applying the count to adaptively visited integers

Choose $\eta$ small in terms of $\epsilon$, and then fix $m$ so that $mc_\eta>8$. Split the $|V|$ consecutive starting vertices on the orbit into disjoint blocks of $K=\lfloor c\log \ell\rfloor$ vertices, leaving fewer than $K$ at the end. Choose the absolute constant $c>0$ sufficiently small that $|S|^K\le L$ for all large $X$. Discard blocks containing an increment above $L^6$, a prime exponent at least $u$, or an exception to any of the three ambient estimates. Their combined size is $O_{\eta,\delta}(KH/L^6)$, which is $o(|V|/K)$.

In each remaining block the offsets from its first vertex are successive partial sums of $K-1$ members of $S$, hence distinct and below $L^7$. There are at most $|S|^{K-1}$ lists to inspect and at most $K^m$ choices of $m$ positions per list. The preceding joint estimate thus bounds the number of possible first vertices for blocks containing either $m$ high or $m$ low values of $W$ by $O_{m,\eta,\delta}(H L^{1-mc_\eta}K^m)$. Even charging $K$ visited vertices per such block costs $o(|V|/K)$. This union over integer offsets is taken before choosing the trajectory.

In all other blocks at most $2m-2$ sites fall outside $(1\pm\eta)\ell$ for $W$. At their remaining sites the three ambient estimates imply $\log\tau(n)=(\log2)\ell+O(\eta \ell)$ and $v_2(\tau(n))=\ell+O(\eta \ell)$ with absolute constants. Including the incomplete block proves the theorem.

## Consequences for crossing times and disjoint races

For every $\epsilon>0$, $|V|\ll_{\epsilon,\delta} H/L^{\log2-\epsilon}$, since a proportion tending to one of the positive increments are at least $L^{\log2-\epsilon}$ and the increments sum to $H+O(X^{o(1)})$. This is an upper bound on passage time. The exceptional large steps can still affect its mean.

For fixed $0<\epsilon<1$, set $Q=2^{\lfloor(1-\epsilon)\ell\rfloor}$. Along every orbit the fraction of steps that change the residue modulo $Q$ is $O_{\epsilon,\delta}(1/\log\ell)$. Hence for any $k=o(\log\ell)$, a proportion tending to one of the segments of $k$ steps lie entirely in a single residue class modulo $Q$, by counting the segments that contain each change.

Consider two disjoint orbits in the race that always advances the smaller current vertex. Above both starting values, the successive smaller vertices $p_i$ enumerate the sorted union of the two orbits. For their gaps $g_i$ one has $g_{i+1}=|\tau(p_i)-g_i|$ and hence $\tau(p_i)\le g_i+g_{i+1}$. In every interval of heights covered by the theorem, the fraction of race moves with *both* gaps below $L^{\log2-\epsilon}/2$ is $O_{\epsilon,\delta}(1/\log \ell)$. In particular at least $1/2-O_{\epsilon,\delta}(1/\log \ell)$ of the gaps exceed or equal this threshold, up to one endpoint move. Li proved syndetic recurrence of gaps exceeding each fixed threshold. Here the threshold grows with height and the proportion has an absolute positive lower limit. None of these frequency estimates forces the exact equality $g_i=\tau(p_i)$ required for a merger. [Li, Lemma 9.1 and Corollaries 10.7–10.8](https://arxiv.org/abs/2606.17926)
