# How many singular values of the forward affine walk can be large?

Fix an odd prime $`p`$, a multiplier $`x\ne0`$, and an integer time $`t\ge1`$. Let $`s_t(h)`$ be the time-$`t`$ singular value indexed by $`h\in\mathbb F_p`$ for the two permutations $`z\mapsto xz`$ and $`z\mapsto xz+1`$ with equal weights. Let $`b`$ be the largest number of positions among $`1,x,\ldots,x^{t-1}`$ on which all binary subset sums are distinct. At uniform frequency $`h`$ define

```math
 V(h)=\frac{\ln s_t(h)}t+\ln2-\frac{\ln2}{p}.
```

It has mean zero. With absolute constants $`c,C>0`$, for $`0\lt\delta\le1`$,

```math
 \Pr(V\ge\delta)\le
    \exp\left(-\frac{c\delta^2 b}{\ln^2(2/\delta)}\right),
 \qquad
 \Pr(V\le-\delta)\le
    \frac C\delta\exp\left(-c(\delta^2 b)^{1/3}\right).                \tag{1}
```

These are bounds at each multiplier, including the exceptional multipliers in the finite-field question. For $`t\asymp\ln p`$ and multiplicative order at least $`t`$, the known all-prime lower bound on $`b`$ gives an exponent of at least $`c_\delta t(\ln\ln t/\ln t)^3`$ in the upper tail. A positive constant times $`t`$ at one fixed threshold $`s_t(h)\ge e^{-a t}`$, $`a>0`$, would suffice for exponential binary growth over the same primes and multipliers. In fact the collision probability is the mean of $`s_t(h)^2`$. It is at most the upper-tail fraction plus $`e^{-2at}`$. [Dissociation bound at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width) · [Gaussian bulk of the logarithmic spectrum](the-logarithmic-fourier-spectrum-of-binary-power-sums-in-a-prime-cycle.md)

There is an equivalence at one fixed numerical threshold. Let $`Y_t`$ count the distinct binary sums. On any family with $`t\to\infty`$, the following two properties are equivalent, after adjusting the uniform positive constants.

- $`Y_t\ge e^{\gamma t}`$ for some $`\gamma>0`$.
- The fraction of singular values at least $`2^{-t/2}`$ is at most $`e^{-\sigma t}`$ for some $`\sigma>0`$.

For the forward implication choose the lexicographically first binary word for each sum. If these representatives realize every pattern on a set of positions, all its binary sums are distinct. Otherwise a colliding pattern in one representative could be replaced by an earlier pattern on the same positions. The Sauer–Shelah bound therefore gives $`Y_t\le\sum_{j=0}^b\binom tj`$. Exponential support forces $`b\ge c_\gamma t`$, so (1) gives the stated fraction with, for example, $`\delta=(\ln2)/4`$ at sufficiently large primes. The support condition forces the primes to grow. Conversely, the mean squared singular value is at most $`e^{-\sigma t}+2^{-t}`$ and at least $`1/Y_t`$ by Cauchy–Schwarz. The same argument works for every fixed threshold $`e^{-a t}`$ with $`0\lt a\lt\ln2`$. Each implication is pointwise in the multiplier after changing the exponent, preserving the allowed exceptional-prime counts. [Binary representatives and the Sauer–Shelah bound](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md#one-return-probability-at-exactly-the-word-length)

## Exponential moments of a bounded approximation

Write $`\zeta=e^{2\pi i/p}`$, $`g(h)=\ln|1+\zeta^h|`$ and $`g_r(h)=\ln|1+r\zeta^h|`$ for $`0\lt r\lt1`$. The Fourier weighted shift gives $`s_t(h)=2^{-t}\prod_{j=0}^{t-1}|1+\zeta^{h x^j}|`$. The respective means of $`g`$ and $`g_r`$ are $`\mu=(\ln2)/p`$ and $`\mu_r=\ln(1+r^p)/p`$ by multiplying over all $`p`$th roots of unity.

For an integer $`k`$ prime to $`p`$, put $`S_k(h)=\sum_{j=0}^{t-1}\cos(2\pi k h x^j/p)`$. For every real $`u`$ one has

```math
 \mathbb E_h e^{u S_k(h)}
       \le \exp\left(\frac{t(2t-1)u^2}{2b}\right).                   \tag{2}
```

Indeed, translate a largest dissociated set of indices by every shift from $`1-t`$ to $`t-1`$ and intersect with $`[0,t)`$. The resulting $`2t-1`$ lists are dissociated and cover each position exactly $`b`$ times. For a list of size $`m`$, the chord bound $`e^{uy}\le\cosh(u)+y\sinh(u)`$ on $`[-1,1]`$ bounds its exponential moment by $`(\cosh u)^m`$. Each nonconstant term in the expanded product integrates to zero by dissociation. Apply Hölder over the lists, then use $`\ln\cosh u\le u^2/2`$.

The cosine coefficients of $`g_r`$ before reduction are $`(-1)^{k+1}r^k/k`$ for $`k\ge1`$. The multiples of $`p`$ give exactly the constant $`\mu_r`$. The sum of the absolute coefficients of the other harmonics is at most $`L=-\ln(1-r)`$. By convexity of the exponential with weights proportional to the absolute coefficients, (2) applies to their signed combination with moment parameter enlarged by at most $`L`$. Thus for $`U_r=t^{-1}\sum_j g_r(hx^j)-\mu_r`$ and $`a>0`$,

```math
   \max\{\Pr(U_r\ge a),\Pr(U_r\le-a)\}
          \le \exp\left(-\frac{b a^2}{4L^2}\right).                  \tag{3}
```

## Comparing the two tails

Put $`c_r=\ln(2/(1+r))`$. For every point $`z`$ on the unit circle, $`(1+r)|1+z|\le2|1+rz|`$ by squaring. Hence $`D_r=g_r+c_r-g`$ is nonnegative with mean $`\mu_r+c_r-\mu\le c_r`$. For $`r=1-\delta/2`$ we have $`c_r\le\delta/3`$, so $`V\ge\delta`$ implies $`U_r\ge2\delta/3`$. This proves the first inequality of (1).

For the lower tail write $`W=t^{-1}\sum_j D_r(hx^j)`$. Then $`V=U_r+\mathbb E W-W`$. If $`V\le-\delta`$, then $`U_r\le-\delta/2`$ or $`W\ge\delta/2`$. Markov's inequality bounds the latter probability by $`2c_r/\delta`$. Set $`R=\max(1,(\delta^2b)^{1/3})`$ and $`r=1-e^{-R}`$. Now $`L=R`$, $`c_r\le e^{-R}`$, and (3) proves the second inequality of (1), enlarging the absolute constant for $`\delta^2b\le1`$.

## A lower-tail obstruction even with independent binary sums

Take $`x=3`$ and $`t\to\infty`$ with $`t\le(\ln p)/(3\ln3)`$. The integer binary sums in base three are distinct and all lie below $`p`$, so $`b=t`$. Nevertheless, for each fixed $`0\lt\delta\le1`$,

```math
                        \Pr(V\le-\delta)\ge e^{-C_\delta\sqrt t}.       \tag{4}
```

Indeed, if $`|h/p-1/2|\le 3^{-m}/(2\pi)`$ for the representative $`0\le h\lt p`$, then $`|1+\zeta^{3^j h}|\le3^{j-m}`$ for $`0\le j\lt m`$, since every $`3^j`$ is odd. The remaining log factors are at most $`\ln2`$. Thus their total is at most $`t\ln2-m(m+1)(\ln3)/2`$. Take $`m=\lceil\sqrt{2t(\ln2+\delta)/\ln3}\rceil`$, which is below $`t`$ eventually. The frequency interval contains a fraction $`\gg3^{-m}`$ of all residues because $`p3^{-m}\to\infty`$. This proves (4). The asymmetric tails matter for the graph problem because only large singular values can increase the collision probability.
