# Simultaneous prime-factor bounds

This proves the auxiliary assertion (3)–(4) for the [counting theorem](counting-test.md). We use natural logarithms. Suppose $`h_j\ge0`$ and

```math
 \sum_j e^{-(h_j+C)^2/2}\lt\infty
```

for some $`C\ge0`$. Put $`X=2^n`$ and $`T=\log n`$. Write $`\Omega(b;y)`$ for the number of prime factors of $`b`$ up to $`y`$ with multiplicity.

**Lemma.** There exist $`L`$, $`B>L`$, $`D`$, $`\beta>0`$ and an integer $`j_0`$ such that, for every sufficiently large $`n`$, at least $`\beta X`$ odd $`b\in(X/2,X]`$ satisfy all three bounds

```math
 \begin{aligned}
 \Omega(b)&\ge T+B\sqrt T,
 \\ |\Omega(b;2^m)-\log m|&\le D\sqrt T
 &&(1\le m\le n),
 \\ \Omega(b;2^m)&\le \log m+(h_j+L)\sqrt{\log m}
 &&(m\le n,\ 2^j\le\log m\lt2^{j+1},\ j\ge j_0).
 \end{aligned}
```

## Independent prime valuations

Take independent geometric random variables $`G_p`$ indexed by primes, with $`\Pr(G_p\ge r)=p^{-r}`$ for $`r=0,1,\ldots`$. Write

```math
 W(t)=\sum_{p\le 2^{\exp(t)}}(G_p-1/(p-1)),\qquad t\ge0.
```

By Mertens' estimate for reciprocal primes the sum of the means up to this cutoff is $`t+O(1)`$, as is the variance of $`W(t)`$. Uniformly for $`0\le\lambda\le 1/4`$,

```math
 \log\mathbb E\exp(\lambda W(t))
 =\tfrac12\lambda^2(t+O(1))+O(\lambda^3(t+1)).
 \tag{5}
```

Indeed the individual centered log moment generating function is $`\log(1-1/p)-\log(1-e^\lambda/p)-\lambda/(p-1)`$. Its second derivative at zero is $`p/(p-1)^2`$ and its third derivative is $`O(1/p)`$ throughout the indicated interval.

Given any $`\epsilon>0`$, Kolmogorov's maximal inequality for these centered independent sums gives, for large enough $`D_0=D_0(\epsilon)`$ and $`T\ge1`$,

```math
 \Pr\left(\sup_{0\le t\le T}|W(t)|>D_0\sqrt T\right)\lt\epsilon .
 \tag{6}
```

For the upper bound with a varying threshold, put $`R=2^j`$ and $`u=\min(h_j+C+2,R^{1/8})`$. Divide $`[R,2R]`$ into $`O(u^2)`$ intervals $`[a,b]`$ of ratio at most $`1+u^{-2}`$. If $`W(t)>u\sqrt t`$ anywhere in such an interval, a partial sum up to time $`b`$ exceeds $`u\sqrt a`$. The exponential of the partial sums is a nonnegative submartingale for positive parameter. Its maximal inequality and (5), with $`\lambda=u\sqrt a/b`$, give probability at most

```math
 \exp\big(-u^2a/(2b)+O(\lambda^2+\lambda^3 b)\big)
 \ll e^{-u^2/2}.
```

Here $`\lambda\le 1/4`$ for all large $`j`$, and $`u^3/\sqrt R`$ is bounded. This argument uses only finitely many primes in each interval. The probabilities sum over all intervals and $`j`$, since

```math
 u^2e^{-u^2/2}
 \ll e^{-(h_j+C)^2/2}+R^{1/4}e^{-R^{1/4}/2}.
```

By taking $`j_0`$ large enough, the probability of any violation of $`W(t)\le(h_j+C+2)\sqrt t`$ for $`t\in[2^j,2^{j+1})`$ and $`j\ge j_0`$ is therefore below $`\epsilon`$.

## Transfer to integers

Let $`b`$ now be uniform on $`[1,X]\cap\mathbb N`$ and put $`y=X^{1/T^2}`$. Denote by $`d`$ the factor of $`b`$ consisting of all primes at most $`y`$, with their full multiplicities. The expectation of $`\log d`$ is at most $`\sum_{p\le y}\log p/(p-1)\ll\log y`$ by Chebyshev's bound and partial summation. Thus $`d>X^{1/2}`$ has probability $`o(1)`$.

For $`d_0\le X^{1/2}`$ supported on these primes, we have

```math
 \Pr(d=d_0)\ll \frac1{d_0}\prod_{p\le y}(1-1/p).
 \tag{7}
```

The right side, before the constant, is exactly the probability of the corresponding valuation vector in the independent model. To prove (7), count integers up to $`V=X/d_0\ge X^{1/2}`$ avoiding all primes at most $`y`$. Truncate inclusion–exclusion at the even integer $`r=2\lceil 50T\rceil`$ for an upper bound. Replacing floors costs at most $`(r+1)y^r=X^{o(1)}`$. The truncated main term differs from $`V\prod_{p\le y}(1-1/p)`$ by at most

```math
 V\sum_{\ell>r}\frac{(\sum_{p\le y}1/p)^\ell}{\ell!}
 \ll V e^{-2T}.
```

Indeed the reciprocal sum is at most $`2T`$ for large $`T`$, so the first term is at most $`(2eT/(r+1))^{r+1}`$ and the tail decreases geometrically. Both errors are negligible relative to $`V/\log y`$. Mertens' product theorem proves (7).

It follows that any exceptional event on the primes up to $`y`$ with independent probability at most $`\epsilon`$ affects at most $`O(\epsilon)+o(1)`$ of the integers. Apply this to the two maximal bounds stopped at $`t_y=\log(\log_2 y)=T-2\log T`$. For larger cutoffs the expected number of additional prime factors is at most $`\sum_{y\lt p\le X}1/(p-1)=O(\log T)`$. Thus with probability $`1-o(1)`$ there are at most $`T^{1/3}`$ additional factors.

For clarity, the varying boundary can jump at an endpoint $`2^j`$. To cover cutoffs just beyond $`y`$, apply the same independent estimates to the process **frozen** at $`t_y`$, namely $`W(\min(t,t_y))`$, on the entire interval $`[0,T]`$. For an interval $`[a,b]`$ the event still requires a crossing of $`u\sqrt a`$ by a partial sum up to time $`b`$, so exactly the same upper estimate holds. These frozen events depend only on the small primes. The corresponding means are $`\min(t,t_y)+O(1)`$. For $`t\ge t_y`$ their difference from $`t`$ is $`O(\log T)`$ and the extra $`T^{1/3}`$ factors cost $`o(\sqrt t)`$. Enlarging $`j_0`$ to absorb the bounded errors at earlier times, we obtain both upper and absolute bounds of the lemma with $`L=C+4`$ and $`D=D_0+2`$, outside a proportion $`O(\epsilon)+o(1)`$. The constant in this probability bound is absolute.

## Keeping a positive fraction at the last cutoff

Choose $`B=L+1`$. By the classical Erdős–Kac theorem for $`\Omega`$, the proportion among all $`b\le X`$ that lie in $`(X/2,X]`$, are odd, and satisfy $`\Omega(b)\ge T+B\sqrt T`$, tends to

```math
 \frac1{4\sqrt{2\pi}}\int_B^\infty e^{-v^2/2}\,dv>0.
```

In fact the same normal tail applies at $`X,X/2,X/4`$ since $`\log\log(X/c)=T+O(1)`$ for each fixed $`c`$. Subtract the lower half and also subtract the even contribution using $`\Omega(2b)=1+\Omega(b)`$. Choosing $`\epsilon`$ small compared with this fixed positive limit, and then choosing $`D_0,j_0`$ as above, leaves a positive fraction $`\beta`$. This proves the lemma.
