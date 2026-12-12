# The composite denominators in Erdős–Graham problem 312

**Reduction, 11 December 2026.** This is a reduction. The bound for unrestricted prime multiplicities is open here.

For a finite multiset $`A`$ of positive integers write

```math
 M(A)=\sum_{n\in A}\frac1n,\qquad
 \Delta(A)=1-\max_{S\subseteq A,\ M(S)\le1} M(S).
```

Subsets respect multiplicities. Write $`P^-(n)`$ and $`P^+(n)`$ for the least and greatest prime factors of $`n\ge2`$. All constants below are absolute. Logarithms are natural.

## Main estimate

Let $`x`$ be sufficiently large, set $`N=e^x`$, and suppose that the multiset $`C`$ has distinct denominator support in $`[2,N)`$ with multiplicities $`1\le m_n\le P^-(n)`$. If no subsum lies in $`(1-1/N,1]`$, then

```math
 \sum_{n\ \mathrm{composite}}\frac{m_n}{n}
 +\sum_{p\ \mathrm{prime}}\min\left(\frac{m_p}{p},\frac{\log p}{x}\right)
 \ll x . \tag{1}
```

Sums only range over the support. In particular, the contribution of **all** composite denominators after compression has the size required by the exponential conjecture.

[Samuel Korsky, v2](https://arxiv.org/pdf/2607.04157v2), Sections 2–5, gives the compression, random subsum and Fourier comparison behind this proof. His Lemma 2 uses the maximum divisor count at a single integer and multiplies by the length of a frequency window. Here we count divisors in the whole window, fixing the cofactor of the largest prime first. Once the cofactor exceeds the window length it can hit at most one integer there. Near its upper limit the cofactor must also be rough or smooth in a precise sense. Both savings matter.

## Consequences for the question

Suppose $`\Delta(A)>0`$. Remove an optimal subsum. Every remaining denominator is strictly below $`1/\Delta(A)`$, since it would otherwise fit into the gap. Replace any $`p`$ copies of $`n`$, for $`p`$ prime dividing $`n`$, by one copy of $`n/p`$ until no such move is possible. Each move reduces the number of terms, preserves mass, and lets every new subsum lift to a subsum of the original multiset. A 1 would contradict the positive gap. Thus $`m_n\lt P^-(n)`$ in the result.

Take $`x=\max(x_0,\log(1/\Delta(A)))`$, with $`x_0`$ a sufficiently large absolute constant. The compressed remainder satisfies (1). Consequently

```math
 M(A)\le 1+O(x)+
 \sum_{\substack{p\ \mathrm{prime}\\m_p/p>(\log p)/x}}\frac{m_p}{p}.
 \tag{2}
```

In particular the full problem is equivalent to its restriction to prime denominators. Indeed, an exponential bound on prime multisets forces the last sum in (2) to be $`O(x)`$, since its subsums lift. The converse is immediate. To see that the original size qualification causes no difficulty, if a prime multiset has mass $`L>2`$, apply the prime assertion with $`K=L/2`$ after padding with arbitrarily many primes of arbitrarily small total reciprocal mass. Delete the padding from the resulting subsum and let that mass tend to zero. This gives $`\Delta\le e^{-cL/2}`$. Conversely $`M(A)\ll x`$ gives the desired strict exponential inequality for large $`K`$ after decreasing the constant. For bounded $`K>1`$ the gap is at most $`1/2`$ by taking the first partial sum reaching $`1/2`$ when no denominator is 1.

The same conclusion holds unconditionally for composite multisets satisfying the multiplicity bound before compression. Just remove an optimal subsum and apply (1) directly, without combining terms. With unrestricted multiplicities a composite can compress to a prime, so the distinction is necessary for this argument.

## A weighted frequency test

We give the details to specify exactly what is needed from the Fourier argument. Let $`B`$ be a sufficiently large absolute constant. Suppose

```math
 Bx\le \ell\le 2N,\qquad n\ge2\ell,\qquad m_n\ge n/\ell
 \quad (n\in E),
```

where $`E`$ is a subset of the support. Give its members weights $`0<w_n\le1`$ and put $`W=\sum_{n\in E}w_n`$. There are fixed constants $`A_0>0`$ and $`\eta>0`$ for which, with $`R=A_0\sqrt{\ell x}`$,

```math
 W\le 8\ell\max_{n\in E}w_n
 +2\sup_{\eta\ell/(2\pi)\le z\le N^3/(2\pi)}
 \sum_{\substack{n\in E\\ \mathrm{dist}(z,n\mathbb Z)\le R}} w_n .
 \tag{3}
```

The empty case is understood to have zero mass. Choose $`B`$ after $`A_0,\eta`$ so that $`R\le\eta\ell/(4\pi)`$ and $`R\le\ell`$. In particular every integer in a window in (3) is positive and below $`N^3`$ for large $`x`$.

**Proof.** Suppose (3) fails. Set

```math
 r_n=\lfloor n/\ell\rfloor,\qquad
 G=\sum_{n\in E}w_n r_n/n,\qquad \theta_n=2w_n/G .
```

Then $`W/(2\ell)\le G\le W/\ell`$, $`\theta_n\le1/2`$ and $`2\ell\le\sum\theta_n\le4\ell`$. Independently for each denominator, with probability $`\theta_n`$ use a uniformly chosen number of copies from $`0,\ldots,r_n`$ and otherwise use none. The sum $`X=\sum Y_n`$ has mean 1. Each summand is bounded by $`1/\ell`$. Its variance is between $`\theta_n(r_n/n)^2/8`$ and $`\theta_n(r_n/n)^2`$, by conditioning on activation. Thus $`\sigma^2=\mathrm{Var}(X)\asymp1/\ell`$.

Write $`\psi(t)=\mathbb E e^{it(X-1)}`$. For $`|t|\le\eta\ell`$,

```math
 \left|\psi(t)-e^{-\sigma^2t^2/2}\right|
 \ll \frac{|t|^3}{\ell^2}e^{-c_1t^2/\ell}.
 \tag{4}
```

Indeed, a centered summand with variance $`v_n`$ has third absolute moment at most $`v_n/\ell`$. Its characteristic function is $`1-v_nt^2/2+O(v_n|t|^3/\ell)`$. Since $`v_n\le1/\ell^2`$, taking the logarithm preserves this error for small fixed $`\eta`$. Summing gives a remainder $`O(\sigma^2|t|^3/\ell)`$, bounded in modulus by $`\sigma^2t^2/4`$ on reducing $`\eta`$. Exponentiation gives (4).

For $`\eta\ell\le |t|\le N^3`$ set $`z=|t|/(2\pi)`$ and $`d_n=\mathrm{dist}(z,n\mathbb Z)`$. The modulus of the factor from $`n`$ is at most

```math
 \exp\left(-c_2\theta_n\min(1,d_n^2/\ell^2)\right).
```

In fact for $`d=2\pi d_n/n\in[0,\pi]`$ the average $`F`$ of $`e^{ijd}`$ over $`0\le j\le r_n`$ satisfies $`1-\Re F\gg\min(1,r_n^2 d^2)`$. For $`r_n d\le2\pi`$ use $`1-\cos(jd)\gg j^2d^2`$ for the first half of the indices. For $`r_nd>2\pi`$ use the geometric series bound $`|F|\le\pi/((r_n+1)d)\lt1/2`$. Now $`|1-\theta_n+\theta_n F|^2\le1-\theta_n(1-\Re F)`$ and $`r_n/n\ge1/(2\ell)`$.

Failure of (3) places more than half the weight outside $`d_n\le R`$. There the activation probabilities sum to at least $`\ell`$. Hence $`|\psi(t)|\le\exp(-c_2R^2/\ell)\le N^{-3}`$ on this whole frequency range by choosing $`A_0`$ large.

For completeness take the tent $`g(y)=\max(0,1-2|y+1/2|)`$, with $`|\widehat g(u)|\ll(1+u^2)^{-1}`$ by integrating its two linear pieces. Fourier inversion compares $`\mathbb E g(N(X-1))`$ to the same expectation for a Gaussian of mean 1 and variance $`\sigma^2`$. The Gaussian expectation is $`\asymp\sqrt{\ell}/N`$ since $`\ell\le2N`$. The error is bounded by

```math
 \frac{1}{2\pi N}\int_{\mathbb R}
 |\widehat g(t/N)|\,|\psi(t)-e^{-\sigma^2t^2/2}|\,dt
 \ll \frac1N+\frac1{N^3}+\frac1{N^2}
       +\frac{\sqrt{\ell}}{N}e^{-c_3\ell}.
```

The first term integrates (4), the next two use the large-frequency estimate and the tent tail beyond $`N^3`$, and the last bounds the Gaussian tail. The expectation is positive for large $`x`$, contradicting the gap. This proves (3).

## Small individual contributions

Put $`L=Bx`$. For all denominators with $`m_n/n\lt1/L`$ take the unique dyadic scale $`\ell=2^j L`$, $`j\ge1`$, such that

```math
 1/\ell\le m_n/n\lt 2/\ell.
```

The support restriction gives $`\ell\lt 2N`$. The terms with $`n\lt2\ell`$ cost at most 4 in mass per scale. Apply (3) to the others with weights 1. We must bound the number in the window. Each integer $`q\le N^3`$ has $`O(x/\log x)`$ distinct prime factors since the product of the first $`k`$ primes is at least $`(k+1)!`$. Thus primes alone cost $`O(Rx/\log x)`$ in count.

Write each composite denominator as $`n=ap`$ with $`p=P^+(n)`$. The hypotheses imply

```math
 2\le a\le\ell,\qquad P^+(a)\le p,\qquad P^-(a)\ge m_n\ge ap/\ell .
 \tag{5}
```

For fixed $`a`$, at most $`1+2R/a`$ integers $`q`$ in the window are divisible by $`a`$. For each such integer $`p`$ must divide $`q/a`$. The part from $`2R/a`$ in this bound, summed over **all** $`a`$, is

```math
 O\left(\frac{R x\log(2\ell)}{\log x}\right).
 \tag{6}
```

For the part from 1 let $`y=\log\ell`$ and $`U=\exp(y^{3/4})`$.

* Cofactors $`a\le\ell/y^2`$ cost $`O(\ell x/y^2)`$ by the crude bound of $`O(x)`$ primes per integer.
* If $`p\le U`$, all prime factors of $`a`$ are at most $`U`$. There are $`O(\ell/y^2)`$ such integers, again giving $`O(\ell x/y^2)`$.
* Otherwise $`a>\ell/y^2`$ and $`p>U`$. By (5) every prime factor of $`a`$ exceeds $`U/y^2`$. There are $`O(\ell/y^{1/2})`$ such cofactors. The integer $`q/a`$ has at most $`3x/\log U`$ prime factors above $`U`$. This costs $`O(\ell x/y^{5/4})`$.

Here are details of the elementary smooth and rough counts. For the smooth count put $`s=1-1/\log U`$. Rankin's bound gives

```math
 \#\{2\le a\le\ell:P^+(a)\le U\}
 \le \ell^s\prod_{p\le U}(1-p^{-s})^{-1}
 \ll \ell\exp(-y^{1/4})(\log U)^{O(1)} .
```

Indeed $`p^{-s}\le e/p`$ on this range, so the product bound follows from the Mertens estimate for the prime harmonic sum. For the rough count write $`V=U/y^2`$. For each rough $`a>1`$ remove one largest prime factor, leaving $`b\le\ell/V`$ with all factors above $`V`$ or $`b=1`$. By the Chebyshev bound the number of choices for the removed prime is $`O(\ell/(b\log V))`$. The sum of $`1/b`$ is at most $`\prod_{V\lt p\le\ell}(1-1/p)^{-1}\ll\log\ell/\log V`$ by Mertens' product estimate. Thus the count is $`O(\ell y/(\log V)^2)=O(\ell/y^{1/2})`$.

Multiply (3) by $`2/\ell`$. The total mass at this scale is at most

```math
 O\left(1+\frac{x}{(\log\ell)^{5/4}}
          +x\sqrt{\frac{x}{\ell}}\frac{\log(2\ell)}{\log x}\right).
```

There are $`O(x)`$ scales. The middle term sums to $`O(x)`$ by convergence of the series with exponent $`5/4`$. The last does too, by geometric decay in $`j`$ even with the factor $`1+j/\log x`$.

## Large individual contributions

For composites with $`m_n/n\ge1/L`$ the bound $`m_n\le\sqrt n`$ implies $`n\le L^2`$. Their total mass is at most $`\sum_{n\le L^2}n^{-1/2}=O(x)`$.

For primes with $`m_p/p\ge1/L`$, those below $`2L`$ cost $`O(x)`$. Use (3) with $`\ell=L`$ on the rest, setting $`w_p=\min(m_p/p,(\log p)/x)`$. Each integer in the window contributes at most $`\sum_{p\mid q}(\log p)/x\le3`$. The window length is $`O(x)`$, and $`8L\max w_p\le8L`$. This proves (1).
