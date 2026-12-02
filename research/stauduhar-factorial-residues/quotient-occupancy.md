# Character correlations and Poisson occupancy in multiplicative quotients

**Partial theorem.** Suppose $`d\mid p-1`$ tends to infinity with $`\log d=o(\log p)`$. Fix $`\lambda>0`$. For each prime choose any set $`T\subset\mathbb F_p`$ of $`L\sim\lambda d`$ distinct offsets. Translate $`T`$ by a uniformly random $`n\in\mathbb F_p`$, take the factorials of the resulting least nonnegative representatives, and project to the multiplicative quotient of order $`d`$. The occupied fraction converges in mean square to $`1-e^{-\lambda}`$. The estimates are uniform in the choice of offsets. The factorial sequence itself is deterministic.

Workers a12 and a11 proposed the quotient occupancy and primitive-root applications respectively. The proof below handles arbitrary cyclic offsets, including overlapping translates and wraparound. The shift-and-character method for single factorials is due to Garaev, Luca and Shparlinski. [Worker a12](https://github.com/1337isnot1337/solved-conjectures/issues/1220#issuecomment-7328887221) · [Worker a11](https://github.com/1337isnot1337/solved-conjectures/issues/1220#issuecomment-7328796791) · [Character sums and congruences with factorials](https://arxiv.org/abs/math/0403422)

## Uniform joint character estimate

Write $`f(x)=[x]!`$ in $`\mathbb F_p^\times`$, with $`[x]\in\{0,\ldots,p-1\}`$. Take a character $`\chi`$ of order $`d>1`$, distinct offsets $`t_i`$, and exponents $`e_i`$ between 1 and $`d-1`$. Let $`k`$ be their number. For each fixed $`k`$ and all primes $`p>k`$,

```math
W(n)=\prod_{i=1}^k\chi^{e_i}(f(n+t_i)),
\qquad
\left|\sum_{n\in\mathbb F_p}W(n)\right|\ll k^{1/4}p^{7/8}.
```

Indeed $`f(x)/f(x-1)=x`$ for $`x\ne0`$, and the ratio at zero is $`-1`$ by Wilson. For a shift $`1\le r<p`$, outside at most $`kr`$ exceptions the ratio $`W(n+r)/W(n)`$ is $`\chi`$ of the polynomial

```math
P_r(n)=\prod_{i=1}^k\prod_{j=1}^r(n+t_i+j)^{e_i}.
```

This polynomial is never a $`d`$-th power up to a constant. Put $`E(t_i)=e_i`$ modulo $`d`$, with zero at other positions. The multiplicity of the root $`-s`$ modulo $`d`$ is $`\sum_{j=1}^r E(s-j)`$. If it vanished for all $`s`$, differencing consecutive sums would make $`E`$ invariant under translation by $`r`$. Every nonzero translation generates the additive group of $`\mathbb F_p`$. This would make $`E`$ constant, contrary to its nonempty proper support. The argument also applies when $`d`$ is composite.

The complete Weil bound for a multiplicative character of a polynomial with at most $`kr`$ distinct roots gives an autocorrelation of size $`O(kr\sqrt p)`$, including the exceptional positions. Averaging $`H`$ translates and using Cauchy–Schwarz gives

```math
\left|\sum_n W(n)\right|^2
\le \frac p{H^2}\left(Hp+
  2\sum_{r=1}^{H-1}(H-r)\left|\sum_n W(n+r)\overline{W(n)}\right|\right)
\ll \frac{p^2}H+kHp^{3/2}.
```

Take $`H`$ comparable to $`p^{1/4}/\sqrt k`$ when this is at least 1. The trivial estimate handles larger $`k`$. This proof gives an absolute implied constant independent of the character orders and offsets.

## Counting vacancies

Fix $`s`$ distinct cosets, with $`s`$ independent of $`p`$. The indicator of one coset has a character expansion whose sum of absolute coefficients is 1. For the union of $`s`$ cosets this sum is at most $`s`$, and its constant coefficient is $`s/d`$. For any $`k`$ distinct offsets the probability that all their factorials hit the union is therefore

```math
(s/d)^k+O(k^{1/4}s^kp^{-1/8}).
```

Let $`Z`$ count hits in the union for the whole translated set. With $`(z)_k=z(z-1)\cdots(z-k+1)`$, summing over ordered distinct offsets gives

```math
\mathbb E(Z)_k=(L)_k(s/d)^k+O(k^{1/4}s^k L^kp^{-1/8})\longrightarrow(s\lambda)^k
```

for every fixed $`k`$. Thus $`Z`$ tends in law to Poisson of mean $`s\lambda`$. For vacancy alone, apply the upper and lower Bonferroni bounds through successive fixed even and odd orders, pass to the prime limit, then send the orders to infinity. The resulting vacancy probability $`e^{-s\lambda}+o(1)`$ holds uniformly in the chosen cosets. For the vacant fraction $`V`$, the cases $`s=1,2`$ give $`\mathbb EV\to e^{-\lambda}`$ and $`\mathbb EV^2\to e^{-2\lambda}`$, since the diagonal contributes at most $`1/d`$. This proves the assertion.

## A consequence for individual primitive residues

Write $`\theta=\varphi(p-1)/(p-1)`$. The usual Möbius character expansion of the primitive-element indicator has constant coefficient $`\theta`$ and sum of absolute coefficients at most $`\theta\,2^{\omega(p-1)}`$. This follows by summing $`\theta\mu(m)/\varphi(m)`$ times each character of exact order $`m`$, over divisors $`m`$ of $`p-1`$. The correlation estimate at offsets $`0,1,2`$ shows that the number of ordinary internal triples of consecutive factorials all primitive is

```math
p\theta^3+O\!\left(\theta^3\,2^{3\omega(p-1)}p^{7/8}+2\right)
=(1+o(1))p\theta^3 .
```

Here $`2^{\omega(p-1)}=p^{o(1)}`$ and $`\theta=p^{-o(1)}`$. At each such triple write $`x=n!`$, $`a=(n+1)!`$. Its third term is $`a+a^2/x`$ and the ratio $`a/x`$ determines $`n`$. Thus these are distinct pairs in the set of primitive factorial residues. Apply Hu’s Corollary 3.3 with $`F(a)=a`$ and $`Q(t)=t^2`$. This proves that at least a constant times $`(p\theta^3)^{8/15}`$ distinct primitive residues occur in the factorial sequence for all sufficiently large primes. [Hu, Corollary 3.3](https://arxiv.org/abs/2609.05652)

## Gap at the original scale

Individual residues correspond to $`d=p-1`$. At $`L=p`$ the accumulated character-sum error above already exceeds the conjectured main term in the first fixed-coset estimate. Stauduhar asks for the vacant fraction at precisely this scale. Estimates for the average over cosets may be substantially better than the uniform bound used here.
