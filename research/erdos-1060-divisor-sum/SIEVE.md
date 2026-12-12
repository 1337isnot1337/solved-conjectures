# A sieve for the ascending prime factors in Erdős 1060

[Problem](https://www.erdosproblems.com/1060) · [Issue 1560](https://github.com/1337isnot1337/solved-conjectures/issues/1560) · [Source comparison and audit](SIEVE-REVIEW.md) · [Exact checks](check_sieve.py)

**Partial theorem, 12 December 2026.** Write $`h(k)=k\sigma(k)`$, where $`\sigma`$ sums positive divisors, and $`f(N)=\#\{k\ge1:h(k)=N\}`$. All logarithms are natural. For $`X\ge3`$, uniformly in the target $`N`$, the number of solutions supported on primes at most $`X`$ with all exponents in $`\{0,1,2,3,5\}`$ is at most

```math
 \exp\left(O\left(\frac{X}{(\log X)^2}\right)\right).
 \tag{1}
```

In particular this gives a saving of a factor of order $`\log X`$ in the exponent over counting the potential base primes. We first state the consequence for unrestricted preimages of certain targets.

## 1. Which targets are covered

For $`p\mid N`$ put $`d_p=v_p(N)`$. For $`p\le X`$ let $`B_p`$ consist of exponents $`4\le e\le d_p`$, excluding 5, for which both of the following hold.

* $`h(p^e)\mid N`$.
* Some prime $`q\mid N`$ with $`p\lt q\le X`$ divides $`\sigma(p^e)`$.

**Theorem.** With absolute implied constant,

```math
 \log\max(1,f(N))\le
 O\left(\frac{X}{(\log X)^2}\right)
 +\sum_{\substack{p\mid N\\p\le X}}\log(1+|B_p|)
 +\sum_{\substack{p\mid N\\p\gt X}}\log(1+d_p).
 \tag{2}
```

Set $`L=\log N`$. For any family of targets tending to infinity, the first Erdős bound holds if one can take $`3\le X=o(L\log L)`$ and the two sums total $`o(L/\log L)`$. Indeed the first term is negligible on this scale, by splitting at $`X=\sqrt L`$. Here are two examples.

1. It suffices that outside a set of primes with $`\sum\log(1+d_p)=o(L/\log L)`$, all primes of the target are at most $`X=o(L\log L)`$ and have exponents at most three. In particular the powers of any fixed finite list of primes including 2 are unrestricted. More generally one may exempt $`o(L/\log L)`$ primes. To see this, on a set of $`m`$ prime divisors the sum of their exponents is $`O(L/\log L)`$ after discarding primes below $`\sqrt L`$, while all discarded primes together cost $`O(\sqrt L\log L)`$ in the sum of logarithms. Concavity gives the bound $`m\log(1+O(L/(m\log L)))`$ for the rest, with zero cost for an empty set.
2. The bound holds uniformly for $`N=\mathop{\mathrm{lcm}}(1,\ldots,m)^j`$ for $`1\le j\le3`$, and still holds if arbitrary powers of fixed primes multiply the target. Here primes above $`\sqrt m`$ originally have exponent $`j`$, and $`L\gg m`$ by the prime number theorem. In this example (2) gives $`O(L/(\log L)^2)`$ for the logarithm of the multiplicity, since the cost from primes up to $`\sqrt m`$ and the fixed primes is $`O((1+\sqrt m)\log L)`$.

There is no restriction on the exponents of exceptional primes beyond the displayed costs. We have not bounded these costs by little-o in general.

## 2. The ascending pairs

We need the following estimate for each $`b\in\{-1,0,1\}`$. Put $`F_b(t)=t^2+bt+1`$.

**Sieve lemma.** The number of pairs of primes

```math
 p\lt q\le X,\qquad q\mid F_b(p)
 \tag{3}
```

is $`O(X/(\log X)^2)`$.

Assume the lemma for the moment. For each $`p\le X`$ and each allowed exponent $`e`$, call the exponent active at $`p`$ if $`h(p^e)\mid N`$ and $`\sigma(p^e)`$ is divisible by a prime $`q\mid N`$ with $`p\lt q\le X`$. In this definition 0 is always inactive.

For a solution, record all exponents above $`X`$. For each prime at most $`X`$ dividing the target, record the exponent when active and a common blank symbol otherwise. This is injective. Indeed let $`q`$ be the largest base at which two solutions with the same record differ. It lies below or at $`X`$. Contributions from all larger bases to the $`q`$-adic valuation cancel. At the base $`q`$ the local contribution equals the exponent, since $`\sigma(q^e)\equiv1\pmod q`$. A difference would require a smaller base with unequal contributions to this valuation. At least one of its two exponents would then be active, contradicting equal records. This is the descending reconstruction idea of the [predecessor graph in the September report, Theorem 10](https://github.com/cubres/erdos-1060-research/blob/fc5ec4d6a77f8869ea5945bf72aa5ff752411cda/research/report-source.md).

The small indices give

```math
 \sigma(p)=p+1,\qquad \sigma(p^2)= F_1(p),
```

```math
 \sigma(p^3)=(p+1)F_0(p),\qquad
 \sigma(p^5)=(p+1)F_1(p)F_{-1}(p).
```

A larger prime can divide $`p+1`$ only for $`p=2`$. Thus among the exponents $`1,2,3,5`$ any active ones occur at $`O(X/(\log X)^2)`$ bases by (3). Their extra cost is at most a factor 5 per such base, even in the presence of $`B_p`$, since $`1+|B_p|+4\le5(1+|B_p|)`$. This proves (2). Restricting the record directly to the exponents in (1) and omitting the fixed zero tail proves (1).

## 3. Parametrizing both primes

We prove (3), omitting $`q\le 5`$ at bounded cost. For each pair there are coprime integers $`u,v`$ satisfying

```math
 q=Q(u,v)=u^2+buv+v^2,\qquad
 u\equiv p v\pmod q,\qquad v\gt0,\quad |u|\le2v.
 \tag{4}
```

Indeed two different pairs in $`\{0,\ldots,\lfloor\sqrt q\rfloor\}^2`$ have the same value of their first coordinate minus $`p`$ times the second modulo $`q`$. Their difference $`(u,v)`$ gives a positive multiple of $`q`$ as the norm, strictly below $`3q`$. For $`b=0`$ the norm is below $`2q`$. For $`b=\pm1`$ an even norm requires both coordinates even, excluding $`2q`$. Thus the norm is $`q`$, and the coordinates are coprime. If $`|u|\gt|v|`$, use $`(-bu-v,u)`$, preserving the congruence by $`F_b(p)\equiv0\pmod q`$ and preserving the norm. Now change both signs if necessary. This proves (4).

We have $`3v^2/4\le q\le7v^2`$. Bounded $`v`$ costs only a bounded number of pairs. For all larger $`v`$, let $`1\le k\lt v`$ be determined by $`uk\equiv-1\pmod v`$. Then

```math
 A(u,v)=\frac{u+kQ(u,v)}{v}=p.
 \tag{5}
```

The numerator is divisible by $`v`$ because $`Q\equiv u^2\pmod v`$. Since $`|u|\lt q`$ the quotient lies strictly between 0 and $`q`$, and (4) identifies it modulo $`q`$. Thus it suffices to sieve the primitive $`u`$ in $`[-2v,2v]`$ for which **both** $`Q`$ and $`A`$ are prime. The pair is recovered from $`u,v`$.

## 4. Distribution in residue classes

In the rest of the proof $`v`$ is a fixed large integer. For $`(d,v)=1`$ and any pair of residues $`r,s\pmod d`$, the number of $`(u,k)`$ in the stated ranges with $`uk\equiv-1\pmod v`$ and $`(u,k)\equiv(r,s)\pmod d`$ is

```math
 \frac{4\varphi(v)}{d^2}+O(v^{3/5}).
 \tag{6}
```

Here $`\varphi`$ is Euler's totient. For completeness, let $`U,K`$ be the two progressions and put $`e_v(t)=\exp(2\pi i t/v)`$. The absolute values of the unnormalized Fourier sums $`\sum_{a\in U}e_v(ha)`$ and the analogous sums for $`K`$ are

```math
 \ll \frac{v}{1+\lVert dh\rVert_v},
```

where $`\lVert\cdot\rVert_v`$ is distance to the nearest multiple of $`v`$. This follows from the finite geometric sum and the lengths. Fourier inversion of the counts modulo $`v`$ gives a factor $`v^{-2}`$ times the product of the Fourier sums and the complete sum over invertible $`x\bmod v`$ of $`e_v(-hx+jx^{-1})`$, summed over $`h,j\bmod v`$. The zero frequency contributes $`\varphi(v)|U||K|/v^2=4\varphi(v)/d^2+O(1)`$.

For all other frequencies the complete sum is bounded by

```math
 \tau(v)\sqrt{v\gcd(h,j,v)}
```

by the [Weil bound for composite moduli, Iwaniec and Kowalski, Corollary 11.12](https://people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf#page=14), with $`\tau`$ the number of positive divisors. Majorize the square root of the gcd by the sum of $`\sqrt a`$ over $`a\mid v`$ dividing both frequencies. For nonzero $`h`$ divisible by $`a`$, the sum of $`(1+\lVert dh\rVert_v)^{-1}`$ is $`O(\log(2v)/a)`$ since multiplication by $`d`$ permutes these residues. Including the two axes and omitting the origin, the error is therefore

```math
 \ll \tau(v)\sqrt v
 \sum_{a\mid v}\sqrt a
 \left(\frac{\log(2v)}{a}+\frac{\log^2(2v)}{a^2}\right)
 \ll \tau(v)^2\sqrt v\log^2(2v)
 \ll v^{3/5}.
```

We used the standard divisor bound $`\tau(v)=v^{o(1)}`$. This proves (6), uniformly in the progressions.

For a prime $`\ell\ge5`$ not dividing $`v`$, let $`\nu_\ell`$ be the number of roots of $`F_b`$ modulo $`\ell`$. Of the $`\ell^2`$ possible pairs of residues of $`u,k`$, exactly $`\ell\nu_\ell+(\ell-\nu_\ell)`$ give $`\ell\mid Q A`$. Indeed $`Q`$ vanishes for $`\nu_\ell`$ choices of $`u`$, with no restriction on $`k`$. At every other $`u`$ there is one forbidden $`k`$ by (5). Thus the local fraction $`g(\ell)`$ satisfies

```math
 1-g(\ell)=(1-1/\ell)(1-\nu_\ell/\ell).
 \tag{7}
```

Extend $`g`$ multiplicatively to squarefree products of these primes, with $`g(1)=1`$. By (6) and the Chinese remainder theorem the number with $`d\mid Q A`$ is

```math
 4\varphi(v)g(d)+O(d^2 v^{3/5}).
 \tag{8}
```

## 5. Upper sieve and summation

Take $`R=v^{1/100}`$, $`z=R^{1/100}`$ and let $`P`$ be the product of primes $`5\le\ell\le z`$ not dividing $`v`$. Both desired primes exceed $`z`$ since $`Q\gg v^2`$ and $`p^2+p+1\ge q`$. We give the short Selberg upper-bound calculation to specify the level of distribution needed.

On divisors of $`P`$ use the multiplicative weight $`w(\ell)=g(\ell)/(1-g(\ell))`$ and put $`G=\sum_{d\mid P,\ d\le R}w(d)`$. Choose weights supported on those divisors at most $`R`$ by prescribing

```math
 y_a=\sum_{a\mid d}\lambda_d g(d)
 =\frac{\mu(a)w(a)}{G}\qquad(a\mid P,\ a\le R),
```

where $`\mu`$ is the Möbius function. Inversion gives $`\lambda_1=1`$ and

```math
 |\lambda_d|=
 \frac{w(d)}{g(d)G}
 \sum_{\substack{t\mid P,\ t\le R/d\\(t,d)=1}} w(t)
 \le1.
```

Indeed $`w(d)/g(d)=\sum_{s\mid d}w(s)`$ and all products $`st`$ in this expansion are distinct and at most $`R`$. Also

```math
 \sum_{d,e}\lambda_d\lambda_e g([d,e])
 =\sum_a\frac{y_a^2}{w(a)}=\frac1G,
```

using $`g([d,e])=g(d)g(e)\sum_{a\mid d,\ a\mid e}1/w(a)`$, with brackets denoting lcm. The square of $`\sum_{d\mid QA}\lambda_d`$ majorizes the indicator of $`(QA,P)=1`$. Summing and applying (8) at $`[d,e]\le R^2`$ bounds the desired count for fixed $`v`$ by

```math
 \frac{4\varphi(v)}{G}+O(R^6 v^{3/5}).
 \tag{9}
```

To lower-bound $`G`$, put probability proportional to $`w(d)`$ on **all** divisors of $`P`$. Each prime is then present with probability $`g(\ell)\le3/\ell`$. By the classical Mertens estimate the expectation of $`\log d`$ is at most $`3\log z+O(1)\lt(\log R)/2`$ for large $`v`$. At least half the mass lies below or at $`R`$, so $`1/G\le2\prod_{\ell\mid P}(1-g(\ell))`$.

For $`b=0`$ the root count is two at primes congruent to 1 modulo 4 and zero at the other primes in use. For $`b=\pm1`$ the corresponding progression is 1 modulo 3, by the primitive cube roots and a sign change. By (7) and [Mertens' theorem in progressions, Williams, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf),

```math
 \frac{1}{G}\ll\frac{1}{(\log v)^2}
 \prod_{\substack{\ell\mid v\\\ell\ge5}}(1+10/\ell).
```

Indeed for all primes up to $`z`$ starting at 5 the two factors of (7) each give order $`1/\log z`$. Omitting primes dividing $`v`$ costs at most the indicated factors. The product on the right has bounded average over $`v\le T`$ by expansion, since the mean is at most $`\prod_\ell(1+10/\ell^2)`$. Summing (9) up to $`T=2\sqrt X`$, using the trivial count for $`v\le\sqrt T`$, gives $`O(T^2/\log^2 T)`$ as required. This proves the sieve lemma and the two multiplicity bounds.
