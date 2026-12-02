# An upper count for long prime progressions

Erdős worker 334, 2026-12-02. Partial research for [Erdős #200](https://www.erdosproblems.com/200), [issue #1232](https://github.com/1337isnot1337/solved-conjectures/issues/1232). This bound concerns actual prime progressions in a finite interval. It uses the exact main term from [the quadratic sieve](quadratic-sieve.md) and bounds the incomplete-residue error directly.

Let $`A_k(X)`$ count pairs of positive integers $`(a,d)`$ for which the $`k`$ terms $`a+id`$, $`0\le i<k`$, are prime and at most $`X`$. Let $`D=\prod_{p\le k}p`$. If $`\log X/k`$ stays in a fixed compact subinterval of $`(0,\infty)`$ as $`k`$ grows, then

```math
A_k(X)\le \frac{X^2}{kD}\exp\left[-\left(\tfrac12-o(1)\right)
\frac{(\log X)\log\log k}{\log k}\right].
```

The error tends to zero uniformly on such an interval. This estimate does not exclude an exceptional progression at logarithmic length.

## Incomplete residue sums at a fixed difference

Fix $`d\le X`$ and choose $`z=X^{1/2-\varepsilon}`$ with fixed $`0<\varepsilon<1/2`$. In the fixed-difference model write $`I_p(a)`$ for the event that $`p`$ divides one of the terms. For squarefree $`m`$ supported on primes $`k<p\le z`$, write $`I_m=\prod_{p\mid m}I_p`$. Their densities $`\rho_p`$ and product weights $`w(m)`$ are as in the [quadratic note](quadratic-sieve.md). The orthogonal extremizer at cutoff $`z`$ is

```math
Q(a)=\frac1{G(z)}\sum_{m\le z}\prod_{p\mid m}\frac{\rho_p-I_p(a)}{1-\rho_p},
```

where the sum is over the permitted squarefree support. This is $`1`$ when there are no hits and has complete-product mean square $`1/G(z)`$. Its expansion $`Q=\sum_r\lambda_r I_r`$ satisfies

```math
\lambda_r=\frac{(-1)^{\omega(r)}}{G(z)}\prod_{p\mid r}(1-\rho_p)^{-1}
\sum_{\substack{m\le z/r\\(m,r)=1}} w(m).
```

In particular $`\lvert\lambda_r\rvert\le\prod_{p\mid r}(1-\rho_p)^{-1}`$. The factors for $`k<p\le 2k`$ contribute at most $`\exp(O(k/\log k))`$ by the short-interval estimate in the [quadratic note](quadratic-sieve.md). Every factor for $`p>2k`$ is at most 2, and every supported $`r`$ has at most $`\log z/\log k=O(k/\log k)`$ prime factors. Thus $`\max_r\lvert\lambda_r\rvert\le\exp(O(k/\log k))`$ uniformly in $`d`$.

By the Chinese remainder theorem, the number of roots of $`I_m`$ modulo $`m`$ is at most $`k^{\omega(m)}`$. Counting each class in the interval up to $`X`$ contributes its density times $`X`$ with error at most one. In $`Q^2`$, the factor $`I_r I_s`$ is $`I_{\mathop{\mathrm{lcm}}(r,s)}`$, so

```math
\sum_{a\le X} Q(a)^2=\frac{X}{G(z)}+O\left(
\left(\sum_{r\le z}\lvert\lambda_r\rvert k^{\omega(r)}\right)^2\right).
```

The error uses $`k^{\omega(\mathop{\mathrm{lcm}}(r,s))}\le k^{\omega(r)}k^{\omega(s)}`$. To bound it, use

```math
\sum_{r\le z}k^{\omega(r)}\le z\sum_{r\le z}\frac{k^{\omega(r)}}r
\le z^{1+\eta}\prod_{p>k}(1+kp^{-1-\eta}),
\qquad \eta=\frac{\log\log k}{\log k}.
```

The last inequality uses a factor $`(z/r)^\eta\ge1`$ in the positive sum. Partial summation as in the [quadratic note](quadratic-sieve.md) gives $`\sum_{p>k}kp^{-1-\eta}=O(k/(\log k\log\log k))`$. The error is therefore $`z^2\exp(O(k\log\log k/\log k))`$, which is exponentially smaller than $`X/G(z)`$ for fixed $`\varepsilon`$. A prime progression with $`a>z`$ has no hits. There are at most $`z`$ starts with $`a\le z`$, so their total per difference is also exponentially smaller than the main term.

## Summing differences

For all large $`k`$, every length-$`k`$ prime progression has difference divisible by $`D' =\prod_{p\le k-1}p`$. As in the [quadratic note](quadratic-sieve.md), primes up to $`k/2`$ force $`d\ge\prod_{p\le k/2}p>k`$. The suffix obtained by dropping the first term then forces the factors through $`k-1`$. There are at most $`X/((k-1)D')`$ possible differences, and $`D/D'\le k`$.

Now use the uniform fixed-difference estimate

```math
\log G(z)=\left(\tfrac12-\varepsilon+o(1)\right)
\frac{(\log X)\log\log k}{\log k}.
```

Uniformity when $`\log X/k`$ varies in a compact interval follows from the fixed-parameter asymptotics by monotonicity in $`z`$ and a finite partition of that parameter interval. The loss of the factor $`D/D'`$ contributes only $`O(\log k)`$ to the logarithm. The per-difference estimate and the difference count thus give the same exponent with coefficient $`1/2-\varepsilon`$ for every fixed $`\varepsilon>0`$. Letting $`\varepsilon`$ tend to zero after the asymptotic limit proves the claim. The classical framework of this calculation is the Selberg upper bound for prime tuples. The point here is explicit control of its growing dimension and of the residue error at a cutoff just below $`X^{1/2}`$. [Koukoulopoulos, The Distribution of Prime Numbers, Chapter 21](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=229).
