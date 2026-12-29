# Consecutive divisors of the middle binomial coefficient have positive lower density

**Written partial theorem, December 2026.** The [original questions](transfer-audit.md) ask for arbitrary lengths. The result here concerns **two** sites, with a density conclusion. No independent mathematical review or formalization has taken place.

Write $`B(m)=\binom{2m}m`$. Following Pomerance call $`m`$ a governor if $`m\mid B(m)`$. Put $`A(n)=(n+1)(n+2)`$.

**Theorem.** The set $`\mathcal E`$ of positive integers $`n`$ satisfying all four conditions

```math
n+1\mid B(n+1),\qquad n+2\mid B(n+2),\qquad
((n+2)!)^2\mid (2n)!,\qquad A(n)\mid B(n+2)
```

has positive lower natural density. More explicitly, on any sequence of logarithmic windows $`Y\lt m\le X`$ with $`Y\ge1`$ and $`X/Y\to\infty`$,

```math
\liminf \frac{\sum_{Y\lt n\le X,\ n\in\mathcal E}1/n}
                 {\sum_{Y\lt n\le X}1/n}
\ \ge\ \tfrac14\rho(5)^2>0. \tag{1}
```

Here $`\rho`$ denotes Dickman's function. The bound in (1) is for logarithmic averages. The argument gives no such numerical lower bound for ordinary averages.

The third assertion is the case $`k=2`$ of [Erdős #727](https://www.erdosproblems.com/727). The fourth is the case $`k=1`$ of [Erdős #396](https://www.erdosproblems.com/396), at $`N=n+2`$. The advance claimed is positive density. Land's [quadratic construction](https://github.com/beetree/math_erdos_727/tree/2c0f2bbbbba46f82011a232233bd0c852c197439) addresses infinitude through three shifts. [Ford and Konyagin](https://arxiv.org/abs/1909.03903) prove a density theorem for powers at one site.

## How to read the proof

The [carry transfer](dilation-transfer.md) gives the elementary steps and explains the role of fourth moments. Pouly’s later product law and Dickman’s estimate supply its joint smoothness hypothesis. Here we establish all the inputs actually needed for two sites. The [prime-slope theorem](stable-slopes.md), using the [roots lemma](prime-roots.md), controls mixed moments for a large set of prime multipliers. An upper bound for additive quadruples of primes allows these qualitative limits to be used in a Fourier maximum. The final step avoids making any joint distribution assumption about digits at two different sites.

## Smooth pairs

Put $`S(m)=\mathbf{1}_{P^+(m)\le m^{1/5}}`$ and $`\sigma=\rho(5)`$, taking $`S(m)=0`$ for nonpositive arguments. This set is stable and has the required uniform distribution in short intervals by [Tao and Teräväinen, Section 6, proof of Theorem 1.2](https://arxiv.org/abs/1904.05096), applied to $`Q_{0,1/5}`$. Equality at the upper threshold can differ only at fifth powers. We work on an arbitrary sequence of windows as in (1). Pass to a subsequence realizing the lower limit in (1) and then to one supporting the joint limiting process in the prime-slope theorem. Use $`\mathbb E`$ for process expectations and $`\mathbb E_{Y,X}`$ for the finite logarithmic average.

We need

```math
\mathbb E S(m)S(m+1)=\sigma^2. \tag{2}
```

This is the two-site logarithmic Dickman law. To see the assertion directly for our windows, apply (3) of the [prime-slope proof](stable-slopes.md) to the two centered functions with shifts zero and one and $`A=1`$. The coprime average there is zero. For each fixed modulus, split into residue classes and apply the mean ergodic theorem for that power of the shift, using that the centered function has zero rational projection. Partial summation gives the same result with logarithmic weights. The marginal is $`\sigma`$, proving (2). Compare [Teräväinen, Theorem 1.14](https://arxiv.org/abs/1710.01195).

## A sieve bound

For $`P\ge3`$, the number of ordered primes in $`[P,2P)`$ satisfying $`p_1+p_2=p_3+p_4`$ is

```math
O(P^3/(\log P)^4). \tag{3}
```

We include a proof so the needed saving is explicit. Sieve the triples $`(x,y,z)`$ in this box by divisibility of $`D=xyz(x+y-z)`$. For primes $`\ell\ge7`$ the fraction $`g(\ell)`$ of triples modulo $`\ell`$ with $`\ell\mid D`$ is $`4/\ell+O(\ell^{-2})`$, by the four distinct planes and their pairwise intersections. Also $`1/\ell\le g(\ell)\le4/\ell`$. Extend $`g`$ multiplicatively to squarefree numbers with these prime factors. For $`d\le P`$ in this support the number of triples with $`d\mid D`$ is $`P^3 g(d)+O(P^2d)`$, by counting each residue class.

Let $`Z=P^{1/20}`$. All the weights below have squarefree support as above and indices at most $`Z`$. With $`\lambda_1=1`$, the square $`(\sum_{d\mid D}\lambda_d)^2`$ majorizes the prime quadruple indicator, since all four primes exceed $`Z`$. Set $`h(\ell)=g(\ell)/(1-g(\ell))`$, extended multiplicatively, and $`H=\sum_{d\le Z}h(d)`$. Then

```math
\sum_{d,e}\lambda_d\lambda_e g([d,e])
=\sum_r\frac1{h(r)}\left(\sum_{r\mid d}g(d)\lambda_d\right)^2
```

by expanding $`1/g((d,e))`$ over divisors of the greatest common divisor. Choose the inner sums to be $`\mu(r)h(r)/H`$ with $`\mu`$ the Möbius function. Inversion on multiples gives $`\lambda_1=1`$ and $`|\lambda_d|\le 1/g(d)\le d`$. The main term is $`P^3/H`$, and the total error is $`O(P^2 Z^6)`$.

Finally $`H\gg(\log Z)^4`$. In the Euler product over $`7\le\ell\le Z^\eta`$, with small fixed $`\eta>0`$, the total weight is $`\prod(1+h(\ell))\asymp_\eta(\log Z)^4`$ by Mertens' theorem. Under weights normalized to probability, the mean of $`\log d`$ is $`\sum g(\ell)\log\ell\le4\eta\log Z+O(1)`$ by the weighted prime reciprocal estimate. Choose $`\eta<1/8`$. At least half the weight is on $`d\le Z`$ for large $`Z`$. This proves (3).

## The Fourier maximum for a single other site

Use [the prime-slope theorem](stable-slopes.md) with $`r=4`$ and all shifts $`j`$, for both $`j=1`$ and $`j=-1`$, taking the intersection of the good sets of primes. For a fixed dyadic $`P`$ and any subset $`I`$ of good primes in $`[P,2P)`$, set

```math
U_p(t)=S(pt+j)-\sigma,\qquad
Z_t(\alpha)=\sum_{p\in I}p^{-1} U_p(t)e(p\alpha).
```

The limiting expectations of products of four $`U_p`$ at distinct primes in the block are bounded in absolute value by $`\epsilon_P\to0`$, uniformly over those choices. Integrate the fourth power of $`|Z_t|`$ over the circle. The surviving terms satisfy the additive equation in (3). Terms with a repeated prime number only $`O(P^2)`$, since an equality within a quadruple leaves at most two positions free. Consequently

```math
\mathbb E\int_0^1 |Z_t(\alpha)|^4\,d\alpha
\ll P^{-2}+\frac{\epsilon_P}{P(\log P)^4}.
```

As in the carry transfer, the square of the polynomial has at most $`4P+1`$ Fourier coefficients. Cauchy–Schwarz and Parseval thus give

```math
\mathbb E\sup_\alpha |Z_t(\alpha)|
\ll P^{-1/4}+\frac{\epsilon_P^{1/4}}{\log P}.
```

These are expectations on the limiting process. For each fixed block the maximum is a bounded function of finitely many binary coordinates, so the finite-window expectations converge as well. Sum over dyadic blocks up to $`B`$, using the triangle inequality, and restore the exceptional primes at cost at most their reciprocal sum. Since $`R_B=\sum_{p\le B}1/p\sim\log\log B`$, this gives

```math
\lim_{B\to\infty}\frac1{R_B}
\limsup_{X/Y\to\infty}\mathbb E_{Y,X}\sup_\alpha
\left|\sum_{2\lt p\le B}p^{-1} U_p(t)e(p\alpha)\right|=0. \tag{4}
```

The inner limit superior is taken along our fixed subsequence. Indeed the dyadic sum of $`\epsilon_P^{1/4}/\log P`$ is $`o(\log\log B)`$ by splitting at any fixed large block. This is why no rate of convergence was needed in the ergodic argument.

## Applying the carry estimates

For clarity we detail how (4) removes the unproved moment hypothesis. For $`d\ge2`$, $`0\lt a\lt b<1/d`$ and fixed nonzero $`(\ell_2,\ldots,\ell_d)\in\mathbb Z^{d-1}`$, use

```math
Q(m)=\{q\text{ prime}: q\mid m,\ m^a\lt q\le m^b\},\qquad
\theta_q(m)=\sum_{h=2}^d \ell_h m/q^h .
```

For either $`j=\pm1`$ we claim

```math
\mathbb E_{Y,X} S(m) S(m+j)
     \sum_{q\in Q(m)}e(\theta_q(m))\longrightarrow0. \tag{5}
```

Insert $`\sum_{2\lt p\le B}\mathbf{1}_{p\mid m}/R_B`$ at cost $`O_a(R_B^{-1/2})`$ in limiting upper absolute value by counting multiples. Substitute $`m=pt`$ and use stability of $`S,Q`$ for fixed $`p`$. The change of endpoints costs $`o(1)`$ for fixed $`B`$. The phase becomes $`p\theta_q(t)`$. Split $`S(pt+j)=\sigma+U_p(t)`$. The term with $`U_p`$ tends to zero by (4) and $`|Q(t)|\le1/a`$. For the constant part apply Cauchy–Schwarz over $`(t,q)`$. Before division by $`R_B`$ the resulting bound in the limit superior is

```math
\sigma \log(b/a)\left(\sum_{2\lt p\le B}p^{-2}\right)^{1/2}.
```

Indeed the cross terms for distinct primes vanish by (1) of the [carry transfer](dilation-transfer.md), and the mean number of primes in $`Q`$ tends to $`\log(b/a)`$. Both ordinary estimates pass to all our windows by partial summation. Letting $`B`$ grow proves (5).

Now work on the event $`S(n+1)S(n+2)=1`$. At each site $`m=n+1,n+2`$, apply the box approximation of (4) in the [carry transfer](dilation-transfer.md), using (5) for its nonconstant modes. Thus a simple prime divisor in band $`m^{1/(d+1)}\lt q\le m^{1/d}`$ has its failure indicator bounded above in the sum by a box whose weighted mean is obtained by replacing it by $`2^{1-d}`$ up to $`o(1)`$. Work first with finitely many bands, truncating the upper endpoints as in that proof. The very small primes have a vanishing limiting cost as the number of bands grows. Large repeated prime factors and the fixed-prime exceptional sets have density zero. All the ordinary upper-density error bounds there pass to these windows by partial summation. The sum of the replacement weights at either site on this event is at most $`6/16`$ by the deterministic logarithm bound in that proof, since $`d\ge5`$. With (2), a union bound gives

```math
\sigma^2(1-2\cdot6/16)=\sigma^2/4
```

as a lower bound for the logarithmic mean of simultaneous governorship. The endpoint identities in the same proof give both additional divisibilities outside a set of ordinary density zero. This proves (1).

Finally, if the lower natural density were zero, take $`X`$ along a sequence with $`M=|\mathcal E\cap[1,X]|=o(X)`$. Put $`Y=\sqrt{X(M+1)}`$. Then $`X/Y\to\infty`$ but the numerator of (1) is at most $`M/Y=o(1)`$. This contradicts (1).
