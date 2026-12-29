# How one half-circle records binary power-sum growth

Let $`p`$ be an odd prime, $`x\ne0`$ a residue, $`n=\lceil\log_2 p\rceil`$, and $`q`$ the order of $`x`$. In one turn around its multiplicative cycle write down whether each least absolute residue lies in the central half of the field. Count the starts of uninterrupted runs of length $`n`$ in that half:

```math
 R_p(x)=\frac1q\#\{0\le j\lt q:\ \|x^{j+i}/p\|\le1/4\text{ for every }0\le i\lt n\}.
```

The distance is to the nearest integer. The following single-word assertion is equivalent to Lehmer's conjecture. There exists $`\delta>0`$ such that the primes carrying any $`x`$ with $`q\ge p^{1/3}`$ and $`R_p(x)>p^{-\delta}`$ have density zero among the primes. The exponent $`1/3`$ can be replaced by any fixed $`0<\gamma<1/2`$. The cycle in this test always contains $`1`$. Uniform power decay of this run frequency in the stated prime-density sense remains open.

There are two direct ways to compute the statistic. If the times outside the central half have successive cyclic gaps $`g`$, then $`qR_p(x)=\sum_g(g-n)_+`$ whenever there is at least one such time. Each gap contains $`g-1`$ consecutive central entries. Equivalently, the half-circle words at the two seeds $`h=x^j`$ and $`2h`$ agree at every one of the $`n`$ sites exactly at the counted starts. This follows from $`\sin(4\pi t)=2\sin(2\pi t)\cos(2\pi t)`$ since no orbit entry for an odd prime is at a boundary. For $`x=2`$ a central run would double the least absolute residue as an ordinary integer on every transition. Its initial magnitude would then be at most $`p/2^{n+1}<1`$, so $`R_p(2)=0`$.

There is also a self-adjoint graph test on this same cycle. Put Dirichlet boundary conditions at every index outside the central half. On the remaining indices use $`Lf(j)=f(j)-(f(j-1)+f(j+1))/2`$ with zero boundary values. Let $`N_p(x)`$ be the number of its eigenvalues at most $`1-\cos(\pi/(n+1))`$, counted with multiplicities and divided by the original cycle length $`q`$. A gap $`g`$ gives a path with $`g-1`$ interior vertices. Its sine modes have eigenvalues $`1-\cos(k\pi/g)`$, $`1\le k\lt g`$. Consequently

```math
 qN_p(x)=\sum_g\left\lfloor\frac{g}{n+1}\right\rfloor,
 \qquad N_p(x)\le R_p(x)\le(n+1)N_p(x).                               \tag{*}
```

The inequalities follow by dividing each $`g`$ by $`n+1`$ with remainder. For the orders $`q\ge p^\gamma`$ there are boundary indices at every sufficiently large prime, by the interval discrepancy estimate below. Since $`n+1=p^{o(1)}`$, one can replace $`R_p(x)`$ by $`N_p(x)`$ in the conjecturally equivalent assertion, adjusting the positive exponent. Thus it suffices to control the proportion of low Dirichlet eigenvalues at this one explicit threshold.

## A finite comparison in the additive group

For any list of nonzero jumps $`a_1,\ldots,a_n`$ in $`\mathbb F_p`$, let $`Y_Q`$ count the sums with digits from zero through $`Q-1`$, write $`Y=Y_2`$, and let $`b`$ be the largest number of sites on which all binary sums are distinct. For a uniform $`U\in\mathbb F_p`$ put $`Z_i=\mathbf1_{[0,1/2)}(Ua_i/p\bmod 1)`$, and let $`H=H(Z_1,\ldots,Z_n)`$ be Shannon entropy in nats. Let $`\mu`$ be any seed law and $`\beta=\max_{k\ne0}|\mathbb E_\mu e^{2\pi i k U/p}|`$. The central-run probability $`R_\mu=\Pr_\mu(\max_i\|Ua_i/p\|\le1/4)`$ satisfies, for every integer $`1\le r\le b`$,

```math
 e^{-2H}-\beta\ \le\ R_\mu\ \le\ (1+2^r\beta)e^{-c_*r},
 \qquad c_*=\frac{\ln 2\,\ln(3/2)}{\ln6}.                           \tag{1}
```

For the lower bound observe which quarter contains every phase. Its two binary digits are the half-circle observations at $`U`$ and $`2U`$, so its joint entropy is at most $`2H`$. Some joint cell $`A`$ therefore has size at least $`p e^{-2H}`$. For every difference of two seeds in $`A`$, all phases have distance at most $`1/4`$ from zero. The function $`g(h)=|A\cap(A+h)|/|A|`$ is supported on these differences, lies between zero and one, and has nonnegative Fourier coefficients of sum one. Its constant coefficient is $`|A|/p`$. Averaging it against $`\mu`$ proves the lower bound. The same proof with $`k`$ successive doublings gives a lower bound $`e^{-kH}-\beta`$ for the central radius $`2^{-k}`$.

For the upper bound choose $`r`$ dissociated jumps. On a prescribed word of cosine signs $`s_i\in\{-1,1\}`$, put $`u_i=s_i\cos(2\pi Ua_i/p)\in[0,1]`$. Two nonnegative Riesz products on the chosen sites have respective factors $`1+u_i`$ and $`1-\tfrac12\cos(4\pi Ua_i/p)=3/2-u_i^2`$. Each product has constant coefficient one by dissociation, also after doubling the jumps. Each has Fourier coefficient one-norm at most $`2^r`$. For $`v=\ln3/\ln6`$ the concave function $`v\ln(1+u)+(1-v)\ln(3/2-u^2)`$ equals $`c_*`$ at both endpoints of $`[0,1]`$. The geometric mean of the two products with weights $`v,1-v`$ is therefore at least $`e^{c_*r}`$ on the word. Hölder bounds its $`\mu`$-mean by $`1+2^r\beta`$. This proves (1) and the same upper bound for **every** prescribed cosine word. For sine signs change the second factor to $`1+\tfrac12\cos(4\pi Ua_i/p)`$. At zero either sine-sign convention satisfies the inequality. In particular $`H\ge c_* b`$ for uniform seeds.

## Entropy costs at most the size of a wider digit box

With $`h_2`$ the binary entropy in nats, for every integer $`Q\ge3`$,

```math
 H\le \ln Y_Q+n h_2\!\left(\frac{\pi}{2(Q+1)}\right),\qquad
 c_*b\le H\ll b\ln(2n/b).                                             \tag{2}
```

To see the first inequality, take the square root $`f`$ of the sum law for independent digits with probabilities proportional to $`\sin^2(\pi(j+1)/(Q+1))`$. It is a unit vector supported on $`Y_Q`$ points. At each jump $`a_i`$ it has affinity defect $`1-\langle f,\tau_{a_i}f\rangle\le\pi^2/(2(Q+1)^2)`$, by projecting the sine vector of the path. Give an independent Fourier frequency $`V`$ mass $`|\widehat f(V)|^2/p`$, with the unnormalized transform. Each mass is at most $`Y_Q/p`$, so the mutual information between $`U`$ and $`U+V`$ is at most $`\ln p-H(V)\le\ln Y_Q`$. Parseval and $`1-\cos(2\pi t)\ge8\|t\|^2`$ give $`\mathbb E\|Va_i/p\|\le\pi/(4(Q+1))`$. Given $`V`$, the probability that the half-circle bit under the uniform start changes at site $`i`$ is exactly $`2\|Va_i/p\|`$, by counting the symmetric difference of two translates of a half interval. Encode the true bits using the noisy start and the bit errors. Subadditivity of conditional entropy gives (2). For the last bound use $`Y_Q\le Y(Q-1)^b`$, $`Y\le(\mathrm e n/b)^b`$, and $`Q=\max(3,\lceil n/b\rceil)`$. [Digit-box support and individual translation energies](how-binary-dissociation-controls-the-size-of-every-wider-digit-box.md)

For a seed law of Fourier bias $`\beta`$ the same information bound holds. Each crossing probability increases by at most $`O(\beta\ln(2p))`$ since an interval has normalized Fourier coefficient one-norm $`O(\ln(2p))`$. Thus if $`\beta\le p^{-c}`$ and $`n\asymp\ln p`$, the entropy upper bound $`O(b\ln(2n/b))`$ persists. The sine-word upper probability bound with $`r=\min(b,\lfloor c\log_2(p)/2\rfloor)`$ supplies the corresponding entropy lower bound $`\gg_c b-O(1)`$. This applies on every coset of $`\langle x\rangle`$ when $`q\ge p^\gamma`$, and even to starts in any interval of at least $`p^\gamma`$ consecutive points of that orbit, by the one-base exponential-sum estimate. [Bourgain, Theorem 3.2](https://www.numdam.org/item/10.1016/j.crma.2004.06.013.pdf#page=5)

In particular the unconditional dissociated-rank lower bound gives, at every sufficiently large prime and every $`q\ge p^\gamma`$,

```math
 R_p(x)\le \exp\!\left[-c_\gamma n\left(\frac{\ln\ln n}{\ln n}\right)^3\right].      \tag{3}
```

Indeed the exponent without $`c_\gamma`$ is a lower bound for $`b`$ up to an absolute factor at this width. Truncate the independent mask at a sufficiently small fixed multiple of $`\ln p`$ for (1). The same upper bound applies to the frequency of every prescribed half-circle word on every such orbit. [All-prime rank estimate at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## Which primes the single-cycle test needs

Use $`a_i=x^{i-1}`$. With uniform seeds (1) and (2) give, for every prime and multiplier, $`-\ln R_\mu\asymp n`$ precisely at positive binary growth rate $`\ln Y\asymp n`$ along a family with fixed positive rate bounds. Indeed $`2^b\le Y\le(\mathrm e n/b)^b`$. With a uniform seed on the actual cycle the same positive-rate equivalence holds whenever $`q\ge p^\gamma`$ and $`n\asymp\ln p`$, in the sense that positive binary rate implies $`R_\mu\le p^{-c'}`$, and arbitrarily small binary rate forces arbitrarily small $`-\log_p R_\mu`$ for large $`p`$. The upper bound uses truncation of $`r`$ as above. The lower bound uses $`e^{-2H}-p^{-c}`$, taking the entropy rate sufficiently small in terms of $`c`$.

If Lehmer holds, the logarithmic-width finite-field theorem with, for example, exceptional count $`O(X^{1/2})`$ gives a uniform positive binary rate at every mark of order at least $`p^\gamma`$ outside density-zero primes. The preceding estimates prove the asserted cycle bound there. [Finite-field formulation, Theorem 4(c)](https://arxiv.org/pdf/1810.13363#page=3)

Conversely, if Lehmer fails, choose a nontorsion algebraic unit $`\alpha`$ with $`\ln M(\alpha)`$ as small as desired. At any reduction of $`\alpha`$, $`\ln Y\le n\ln M(\alpha)+O_\alpha(\ln(2n))`$ by counting algebraic-integer endpoints in the archimedean box of the embeddings. A positive density of primes split completely in its splitting field. In a dyad $`X<p\le2X`$, a prime where some reduction has order at most $`(2X)^\gamma`$ divides a nonzero norm $`N(\alpha^j-1)`$ for $`j\le(2X)^\gamma`$. The sum of the logarithms of their absolute values is $`O_\alpha(X^{2\gamma})`$, so deleting these primes preserves that positive density for $`\gamma<1/2`$. At the remaining primes, (2) makes $`2H/\ln p`$ as small as desired by the initial choice of unit. Apply the lower bound in (1) on the cycle containing $`1`$ with its power-saving Fourier bias. For every candidate $`\delta>0`$, this produces a positive density of primes with $`R_p(x)>p^{-\delta}`$. This proves the converse. [Archimedean count and split-prime argument](https://arxiv.org/pdf/1810.13363#page=4)
