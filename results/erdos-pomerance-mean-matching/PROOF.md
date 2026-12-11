# The average length of a divisibility matching

Paul Erdős and Carl Pomerance ask for a fixed logarithmic power in the mean of their matching function in [§5, page 158, after Theorem 6](https://math.dartmouth.edu/~carlp/PDF/matching.pdf#page=12). We use their half-open interval convention. Write $`L=\mathrm{lcm}(1,\ldots,n)`$ and let $`f(n,m)`$ be the least integer $`h`$ for which there are **distinct** integers

```math
m \lt x_d \le m+h,\qquad d\mid x_d \qquad (1\le d\le n).
```

Adding $`L`$ to every representative shows that the length is periodic in $`m`$ with period $`L`$. Below, $`m`$ is uniform over a period, all logarithms are natural, and $`\log_j`$ denotes the $`j`$-fold iterated logarithm.

## Theorem

For all sufficiently large $`n`$,

```math
n(\log n)^{1-o(1)}
\ \le\ \frac{1}{L}\sum_{m=1}^L f(n,m)
\ \ll\ n(\log n)^2\frac{\log_2 n}{\log_3 n}.
```

More precisely, for every fixed $`\varepsilon>0`$ the probability that the length is at most $`n(\log n)^{1-\varepsilon}`$ tends to zero. For every fixed $`A>0`$ the upper bound holds outside a set of probability $`O_A(n^{-A})`$, with a constant depending on $`A`$ in the bound on the length.

The upper estimate answers the conjecture affirmatively, for instance with exponent three. The two exponents in the displayed bounds do not coincide. The [prime mean](PRIMES.md) behaves differently.

## 1. Encoding the requested divisor

An integer is $`n`$-rough here if it has no prime factor at most $`n`$. The integer 1 qualifies. If $`y_d`$ is such an integer, the product $`d y_d`$ determines $`d`$. Indeed, the product of all prime powers in its factorization with primes at most $`n`$ is precisely $`d`$, including multiplicities.

For an integer $`H\ge1`$, search for an $`n`$-rough integer among

```math
\lfloor m/d\rfloor+1,\ldots,\lfloor m/d\rfloor+H.
```

If this succeeds for each $`d`$, the products are distinct and lie in $`(m,m+nH]`$. There is no need to make the searches independent of one another.

For this argument sample $`m`$ uniformly from $`0,\ldots,L^2-1`$. This leaves the law of $`f`$ unchanged. For each fixed $`d`$, the quotient $`\lfloor m/d\rfloor`$ is uniform on $`0,\ldots,L^2/d-1`$. The primorial $`P=\prod_{p\le n}p`$ divides $`L^2/d`$ since $`P\mid L`$ and $`d\mid L`$. Thus the Chinese remainder theorem makes the forbidden residue classes of the search indices independent and uniform, one per prime through $`n`$. Using just one period for this quotient calculation could lose a prime dividing $`d`$.

## 2. The probability that the search fails

We use a random sieve estimate of Banks, Ford and Tao. We spell out its inputs because the sieve has a second scale, unrelated to the position of our interval.

Take integer $`y`$ large. From the integers in $`[0,y]`$ delete one independent uniform residue class for each prime up to $`w`$, and denote the remaining count by $`S_w`$. Put

```math
w_1=(y/\log y)^{1/2},\qquad w_5=y^8,\qquad
W_y=\min S_{w_1},
```

where the minimum is over every choice of the early classes. In [*Large prime gaps and probabilistic models*, v3](https://arxiv.org/pdf/1908.08613v3), equations (1.11)–(1.12) give

```math
W_y \gg \frac{y\log_2 y}{(\log y)^2}.
```

Their [Corollary 6.2, page 30](https://arxiv.org/pdf/1908.08613v3#page=30) applies when $`W_y\log y`$ lies between two fixed positive multiples of $`(\log X)^2`$, as in (5.2). Choose $`X=\exp(\sqrt{W_y\log y})`$ so the two quantities agree. Conditional on the early classes, except with probability $`O(X^{-100})`$, it gives

```math
\left|S_{w_5}-S_{w_1}/16\right|
\ll \frac{\log_4 X}{\log_3 X} S_{w_1}.
```

In particular $`S_{w_5}\ge W_y/32`$ for large $`y`$ outside this exceptional event. We use a theorem about independent residue classes. No conjecture about prime gaps is needed.

For the remaining primes we give the short argument. Suppose $`s`$ sites survive and every remaining prime exceeds $`y`$. If $`q`$ is the product of $`1-1/p`$ over these primes, the probability that all sites are deleted is at most $`(1-q)^s`$. This is immediate with no primes left or no sites. For the induction step remove the class for the first prime $`p`$. It hits exactly one site with probability $`s/p`$ and otherwise misses all sites. If $`r`$ is the product for the later primes, the induction bound is

```math
(1-r)^s+\frac{s}{p}r(1-r)^{s-1}
\le (1-r+r/p)^s=(1-q)^s.
```

The inequality keeps the first two terms of a binomial expansion, with zeroth powers equal to one.

Now set

```math
y=\left\lceil C(\log n)^2\frac{\log_2 n}{\log_3 n}\right\rceil,
\qquad H=y+1.
```

Here $`C\ge1`$ is fixed, $`y^8\lt n`$ eventually, and $`W_y\log y\gg C(\log n)^2`$ with an absolute implied constant for sufficiently large $`n`$. This follows from $`\log y\sim2\log_2 n`$ and $`\log_2 y\sim\log_3 n`$. For $`w_5\lt p\le n`$, Mertens' product theorem gives $`q\gg\log y/\log n`$. The probability of no survivor among the $`H`$ search positions for a fixed divisor is therefore at most

```math
O\!\left(\exp(-100\sqrt{W_y\log y})\right)
+\exp\!\left(-c\,\frac{W_y\log y}{\log n}\right)
```

for some absolute $`c>0`$. Choosing $`C`$ sufficiently large in terms of $`A`$ makes this $`O_A(n^{-A-1})`$. A union bound over $`d`$ proves the upper-tail assertion. For every start, even an exceptional one, $`f(n,m)\le n^2`$ by giving each divisor its own consecutive block of length $`n`$. Taking $`A=2`$ proves the asserted mean upper bound.

## 3. A lower bound using weighted divisors

Give each squarefree $`d\in(n/2,n]`$ weight $`w(d)=r^{\omega(d)}`$, where $`\omega`$ counts distinct prime divisors. All other divisors get weight zero. Write

```math
T=\log_2 n,\qquad r=\sqrt T,\qquad
K=\left\lceil 3T/\log T\right\rceil,\qquad
W=\sum_{d\le n} w(d).
```

A matching must place total weight $`W`$. A single position $`x`$ can take at most $`B(x)=\max_{d\mid x,\,d\le n}w(d)`$. We will show that for a uniform position modulo $`L`$,

```math
\mathbb E B(x)\le \frac{W}{n}\,(\log n)^{-1+o(1)}.
```

The choice of growing weights is useful here. Omitting many primes from a divisor loses a large factor in weight. Omitting few primes leaves few possibilities on average.

### Total weight

We first prove

```math
W/n\ge \exp\big((r-1)T-o(T)\big).
```

Put $`z=n^{1/(10r)}`$. On squarefree products $`a`$ of primes $`r\lt p\le z`$, assign mass $`r^{\omega(a)}/a`$. Its total $`Z`$ satisfies, by Mertens' sum theorem,

```math
\log Z=\sum_{r\lt p\le z}\log(1+r/p)
\ge r\sum_{r\lt p\le z}\frac1p
      -O\!\left(r^2\sum_{j\gt r}j^{-2}\right)
\ge rT-O(r\log r).
```

Here $`\log_2 z=T-\log(10r)`$. Under the normalized mass the expected logarithm of $`a`$ is

```math
\sum_{r\lt p\le z}\frac{r\log p}{p+r}
\le r(\log z+O(1))=(1/10+o(1))\log n.
```

Thus at least half the mass has $`a\le\sqrt n`$. For each such $`a`$, append a prime $`p\in(n/(2a),n/a]`$. There are $`\gg n/(a\log n)`$ choices by the prime number theorem, uniformly since $`n/a\ge\sqrt n`$. This is the unique prime above $`z`$ in the resulting product for large $`n`$. Hence $`W\gg nrZ/\log n`$, which gives the claim since $`r\log r=o(T)`$.

### Capacity at one position

Let $`b`$ be the product of the distinct primes through $`n`$ dividing $`x`$. For squarefree $`b\mid P`$ its exact probability is

```math
\frac{1}{\varphi(b)}\prod_{p\le n}(1-1/p).
```

This follows directly from independent residues. The outer product is $`\asymp 1/\log n`$. Since only squarefree divisors have positive weight, $`B(x)=B(b)`$.

In the sum of $`B(b)/\varphi(b)`$ over $`b\mid P`$, discard zero terms and choose a maximizing divisor $`d`$ for each remaining $`b`$. If at least $`K`$ primes of $`b`$ are missing from $`d`$, the contribution is at most

```math
r^{-K}\prod_{p\le n}\left(1+\frac{r}{p-1}\right)
\le \exp\big(rT-3T/2+O(r)\big)=o(W/n).
```

We used $`\sum_{p\le n}1/(p-1)=T+O(1)`$ and $`K\log r\ge3T/2`$.

Otherwise write $`b=de`$ with $`\gcd(d,e)=1`$ and $`\omega(e)\lt K`$. Summing over all eligible pairs and then dropping the coprimality restriction in the separated sum gives an upper bound

```math
\left(\sum_{d\le n}\frac{w(d)}{\varphi(d)}\right)
\sum_{0\le j\lt K}\frac{1}{j!}
\left(\sum_{p\le n}\frac{1}{p-1}\right)^j
\le \frac{W}{n}\exp(o(T)).
```

Indeed, $`d/\varphi(d)\ll T`$ for $`d\le n`$, by Mertens' product up to $`\log n`$ and the bound $`\omega(d)\le \log n/\log 2`$ for larger primes. Also $`d>n/2`$ on the support. The logarithm of the truncated exponential sum is $`O(\log K+K\log(e(T+O(1))/K))=o(T)`$, by the factorial bound $`j!\ge(j/e)^j`$. Multiplication by the outer product proves the capacity estimate.

Finally $`f(n,m)\le h`$ implies $`\sum_{j=1}^h B(m+j)\ge W`$. Each summand has the same expectation, regardless of dependence. By Markov's inequality,

```math
\Pr(f(n,m)\le h)\le \frac{h}{n}(\log n)^{-1+o(1)}.
```

Taking $`h=\lfloor n(\log n)^{1-\varepsilon}\rfloor`$ proves the lower tail and the mean lower bound.
