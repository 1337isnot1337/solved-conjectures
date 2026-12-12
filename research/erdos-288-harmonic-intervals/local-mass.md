# An almost constant prime count in long upper intervals

Consider two separated positive integer intervals $`[a,b]`$ and $`[c,d]`$, with $`b\lt c`$ and

```math
\sum_{n=a}^{b}\frac1n+\sum_{n=c}^{d}\frac1n\in\mathbb Z.
```

Write $`L=d-c+1`$ and $`B=\log b`$. For each upper term $`m`$ let $`N_m`$ count its distinct prime divisors above $`L`$. Along any sequence of solutions with $`b\to\infty`$ and

```math
\eta=\frac{b}{L B^2}\longrightarrow 0,
```

let $`k`$ be the nearest integer to $`\pi(b)/L`$. Then

```math
\sum_{m=c}^{d}\lvert N_m-k\rvert\ll\frac{b}{B^2},
\qquad
\lvert\pi(b)-kL\rvert\ll\frac{b}{B^2},
\qquad
\log(c/L)=kB+O(k).
```

In particular $`k\to\infty`$, the rounding is unambiguous for large $`b`$, and all but $`o(L)`$ upper terms have exactly $`k`$ such primes. In that last conclusion one can even count just the primes exceeding $`2b/B`$. The constants are absolute. The integer sum and both lengths may vary.

This gives a restriction on the **number** of prime factors, even though this number grows. The total logarithmic mass alone allows mixtures of two consecutive counts in positive proportions. See the [source audit](SOURCES.md) for the prior work on logarithmic mass, congruences and scale separation. The theorem leaves the finiteness question open.

## Scales

Put $`h=b/(LB)`$, so $`\eta=h/B`$. By [scale separation](scale-separation.md), $`h\to\infty`$ and $`\log d\sim hB`$. In our range $`h=o(B)`$, $`L\gt\sqrt b`$ and $`\log L\sim B`$. Every upper term divides $`\Lambda_b=\mathop{\mathrm{lcm}}(1,\dots,b)`$ by [Nayak, Theorem 4.2](https://drive.google.com/file/d/1xPjdOaIAuM9qoAhc9JXTzGLpzybF8arc/view). In particular the primes counted by $`N_m`$ occur just once, both in $`m`$ and throughout the upper block. Write

```math
S_m=\{p\gt L:p\text{ prime},\ p\mid m\},
\qquad
P_m=\prod_{p\in S_m}p,\qquad r_m=m/P_m,
\qquad
D_m=\sum_{p\in S_m}\log(b/p).
```

We have $`N_m\ll h`$ by size. Also

```math
\sum_m D_m\le\sum_{p\le b}\log(b/p)
=\int_2^b\pi(t)\frac{dt}{t}\ll b/B=Lh.
```

Here and below, sums over $`m`$ run over the upper block. The small-prime parts satisfy

```math
\log(L!)\le\sum_m\log r_m\le\log(L!)+B\pi(L)
=L\log L+O(L).
```

Indeed for each prime $`p\le L`$ the number of multiples of $`p^i`$ in the block differs from $`\lfloor L/p^i\rfloor`$ by zero or one. At each such prime the possible excess over its valuation in $`L!`$ is at most $`B/\log p`$. We use the prime number theorem only in standard estimates.

Define $`x=\log(c/L)/B`$. The identity

```math
(N_m-x)B=\log(L/r_m)+D_m+\log(m/c)
```

now yields

```math
\frac1L\sum_m N_m=x+O(\eta),\qquad
N_m-x\le 1+(D_m+1)/B.
```

We used $`0\le\log(m/c)\le1`$. Moreover every prime $`2b/B\lt p\le b`$ occurs in the upper block for large $`b`$, by Nayak's Theorem 12.1. Indeed $`a\le(e^{-1}+o(1))b`$, the lower block contains a multiple of $`p`$, and the sum of the reciprocals of its corresponding multipliers has numerator at most $`(1+\log B)\Lambda_{\lfloor B/2\rfloor}\lt p`$ by the prime number theorem. Thus its residue cannot vanish. As $`L\lt 2b/B`$ eventually,

```math
0\le\pi(b)-\sum_m N_m\le\pi(2b/B)\ll b/B^2,
\qquad \pi(b)/L=x+O(\eta).
```

## A positive rational for each upper term

Define $`K_m=\max_{p\in S_m}\lfloor b/p\rfloor`$, interpreted as zero for the empty set, and $`\Lambda_0=1`$. For $`p\in S_m`$ put $`T_p=\sum_{a\le ip\le b}1/i`$ over positive integers $`i`$. Then

```math
\mathop{\mathrm{lcm}}(r_m,\Lambda_{K_m})
\left(\frac1m+\sum_{p\in S_m}\frac{T_p}{p}\right)
\quad\text{is a positive integer.}
```

In fact for each $`p\in S_m`$ the parentheses include exactly all terms whose denominators are divisible by $`p`$, and no lower denominator has two primes above $`L`$. The remaining terms of the original integer sum have denominators prime to $`p`$. Thus $`p`$ cancels from the parentheses. All other denominators divide the displayed least common multiple. For the top half alone with upper length two the associated identity is [Nayak, Theorem 14.4](https://drive.google.com/file/d/1xPjdOaIAuM9qoAhc9JXTzGLpzybF8arc/view).

For any real $`1\le K\le B`$ with $`K_m\le K`$, each such $`p`$ exceeds $`b/(K+1)`$. Hence the parentheses are at most

```math
\frac{1+O(h(K+1)(1+\log K))}{b}.
```

Since $`\log\Lambda_{\lfloor K\rfloor}\ll K`$, positivity forces

```math
\log r_m\ge B-O(K+\log(2h)).
```

Consequently there is an absolute constant $`C\ge 1`$ such that

```math
K_m\le K\quad\Longrightarrow\quad
(N_m-x)B\le C(K+\log(2h))+D_m.
```

The number of exceptions to the hypothesis is at most $`\pi(b/K)\ll Lh/K`$. Each exception consumes a different prime above $`L`$ and below $`b/K`$.

## Rounding without a logarithmic loss

Choose a sufficiently large fixed $`A`$ and take $`K=Ah`$. The exception estimate and the bound on $`\sum_m D_m`$ show that at least three quarters of the terms satisfy both $`K_m\le Ah`$ and $`D_m\le Ah`$. Thus

```math
N_m\le x+C_1\eta\qquad
\text{for at least }3L/4\text{ terms}
```

with an absolute $`C_1`$. Next take $`K=B/(8C)`$. Apart from $`O(L\eta)`$ terms, $`K_m\le K`$ and $`D_m\le B/8`$, so $`N_m-x\le 1/2`$ for large $`b`$. On the exceptional terms use $`N_m-x\le 1+(D_m+1)/B`$. This gives

```math
\sum_{N_m-x\gt1/2}(N_m-x)\ll L\eta.
```

Let $`q=\lfloor x+1/2\rfloor`$. Every count greater than $`q`$ exceeds $`x+1/2`$, so $`\sum_m(N_m-q)_+\ll L\eta`$, where $`v_+=\max(v,0)`$. Comparing with the mean gives $`x\le q+O(\eta)`$. If $`q\gt x+C_1\eta`$, at least three quarters of the counts are at most $`q-1`$, so the mean is at most $`q-3/4+O(\eta)`$. This contradicts $`x\ge q-1/2`$ for sufficiently small $`\eta`$. Hence $`x=q+O(\eta)`$. Subtraction from the mean now gives $`\sum_m(q-N_m)_+\ll L\eta`$ as well.

Since $`\pi(b)/L=x+O(\eta)`$, its nearest integer is $`q=k`$ and $`k\sim h`$. This proves all three assertions. Changing the cutoff from $`L`$ to $`2b/B`$ loses at most $`\pi(2b/B)=O(L\eta)`$ prime occurrences in total.
