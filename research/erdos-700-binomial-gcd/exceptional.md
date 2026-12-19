# A power saving for the exceptional set in Erdős–Szekeres #700(iii)

For composite $`n`$, write

```math
D(n)=\max_{1\lt k\le n/2}\frac{n}{\gcd(n,\binom nk)}.
```

[The question of Erdős and Szekeres](https://static.renyi.hu/~p_erdos/1978-46.pdf#page=3) asks whether $`D(n)\gg_A(\log n)^A`$ for every fixed $`A>0`$. The following bounds how many integers could fail such a bound, even among integers with small prime factors.

**Theorem.** Fix $`b>1`$, $`A>0`$ and positive constants $`C_0,C_1`$. Put $`L=\log X`$, $`Y=C_0 L^b`$ and $`\sigma=1-1/b`$. There is a constant $`c=c(b,A)>0`$ such that

```math
\#\left\{n\le X:\ n\ \text{composite},
            P^+(n)\le Y,\ D(n)\le C_1 L^A\right\}
\ll_{b,A,C_0,C_1} X^{\sigma-c},
\tag{1}
```

where $`P^+(n)`$ is the largest prime divisor. The full set of $`Y`$-smooth integers up to $`X`$ has size $`X^{\sigma+o(1)}`$. This comparison is proved below.

**Corollary.** For every $`A>1`$ and $`C>0`$, there is $`c(A)>0`$ such that

```math
\#\{n\le X:\ n\ \text{composite},\ D(n)\le C(\log n)^A\}
\ll_{A,C} X^{1-1/A-c(A)}.
\tag{2}
```

Indeed, if $`n`$ has at least two prime divisors, each exact prime-power component is at most $`D(n)`$ by [the single-prime argument](digits.md#necessary-small-digits-on-a-putative-exceptional-sequence). Thus (1) applies with $`b=A`$ and $`C_0=C_1=C`$. Composite prime powers have $`D(n)\ge\sqrt n`$ and contribute at most $`C^2L^{2A}`$ integers.

The exponent saving in (2) is relative to the smooth-number bound that follows from testing one prime at a time. It does not rule out an infinite exceptional sequence.

### A stronger form with many small indices

Take any fixed integer $`t>\max(1,2A/b)`$. The proof also gives the following uniform assertion. For **any** positive integer $`W`$, among $`Y`$-smooth integers $`n\le X`$ coprime to $`W`$, all but $`O(X^{\sigma-c})`$ have at least

```math
\gg \left(\frac{L}{(\log Y)^2}\right)^t
```

distinct indices $`k`$ satisfying

```math
1\lt k\le\min(n/2,Y^{B+1}),\qquad
\frac{Wn}{\gcd(Wn,\binom{Wn}{k})}>C_1 L^A.
```

Here $`B,c`$ may depend on $`b,A,t`$. All estimates are independent of $`W`$. This bounds the number of exceptions separately for each multiplier, with no assertion that a single exceptional set works for all multipliers. Taking $`W=1`$ and choosing $`t`$ in terms of $`b,A`$ gives (1).

## 1. When large digits suffice

Use the [simultaneous digit theorem](digits.md) with this $`t`$, $`a=1`$ and $`\eta=1/(2b)`$. Let $`B,\delta`$ be the resulting constants, decreasing $`\delta`$ to be less than one if necessary.

Fix $`1/2\lt u\lt1`$ to be chosen near one, and set $`Z=Y^u`$. For $`Y`$-smooth $`n\le X`$ coprime to $`W`$ consider the following restriction at a prime $`p\mid n`$ in $`[Z,Y]`$.

```math
\text{some base-}p\text{ digit of }Wn
\text{ in positions }1,\ldots,B\text{ is smaller than }p^{1-\delta}.
\tag{3}
```

Suppose $`n`$ has $`\gg L/\log Y`$ prime divisors in this range **failing** (3). Some dyadic interval $`[P,2P]`$, $`P\ge Z/2`$, contains a set $`S`$ of $`\gg L/(\log Y)^2`$ such primes. Its cardinality exceeds $`P^\eta`$ for large $`X`$. Apply the simultaneous digit theorem to $`Wn`$. For a proportion $`1-o(1)`$ of the ordered $`t`$-tuples in $`S`$ it gives one index $`k\le Y^{B+1}`$ retaining every prime in the tuple. Their product is at least $`P^t>C_1L^A`$. Since $`n\ge P^{|S|}`$, these indices are at most $`n/2`$. Each index is divisible by all primes of its tuple. It can have only $`O_B(1)`$ distinct prime factors at least $`Z`$ by its size, so the number of tuples using the same index is $`O_{B,t}(1)`$. This proves the desired multiplicity for these integers.

## 2. Testing many digit restrictions at once

We use [Bourgain, Theorem 2, p. 351](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf#page=3), for arbitrary moduli. Given $`\gamma>0`$, there are $`\epsilon,\tau>0`$ and a positive integer $`R`$ such that the following holds for large $`q`$. Let $`\mathcal A_i\subset\mathbb Z/q\mathbb Z`$ for $`1\le i\le R`$. Suppose every fiber of every $`\mathcal A_i`$ under reduction modulo $`q_1\mid q`$ with $`q_1>q^\epsilon`$ has size less than $`q_1^{-\gamma}|\mathcal A_i|`$. Then for $`\gcd(v,q)=1`$,

```math
\left|\mathbb E_{x_i\in\mathcal A_i}
      e^{2\pi i v x_1\cdots x_R/q}\right|\le q^{-\tau}.
\tag{4}
```

Here and below the averages are uniform and independent. Take $`\gamma=\sigma/(40B)`$ and put

```math
s=\left\lfloor\frac{L}{10(R+2)\log Y}\right\rfloor,\qquad
h=\lfloor s/8\rfloor.
```

Fix a product $`d`$ of $`s`$ distinct primes in $`[Z,Y]`$, and any integer $`r\ge1`$ with $`\gcd(Wr,d)=1`$. Let $`\mathcal A`$ consist of all products of $`h`$ distinct primes from $`[Z,Y]`$ not dividing $`d`$. For $`x_1,\ldots,x_R`$ chosen from $`\mathcal A`$, set

```math
n=drx_1\cdots x_R.
```

We claim the proportion satisfying (3) for **every** prime dividing $`d`$ is at most $`Y^{-\lambda s}`$, where $`\lambda=\min(\tau,\delta)/8`$. The constants are independent of $`u`$ in $`(1/2,1)`$ with $`u`$ fixed as $`X`$ grows.

For each $`p\mid d`$ pick a position $`j_p\in[1,B]`$ for its small digit. The test is that

```math
\frac{d}{p}Wr x_1\cdots x_R\bmod p^{j_p}
\ \in\ [0,\lceil p^{1-\delta}\rceil p^{j_p-1}).
\tag{5}
```

Indeed the tested digit of $`Wn`$ is the digit in position $`j_p-1`$ of $`Wn/p`$. Expand each interval indicator on the additive group modulo $`p^{j_p}`$. Its constant coefficient is at most $`2p^{-\delta}`$, and the sum of the absolute values of its normalized Fourier coefficients is $`O_B(\log Y)`$. For the latter, the geometric series bounds the coefficient of frequency $`m`$ by $`1/(2|m|)`$ for $`0\lt |m|\le p^{j_p}/2`$, using least absolute representatives.

Call a prime active in a term of the expansion if its local frequency is nonzero. Terms with fewer than $`s/2`$ active primes contribute at most

```math
2^s(2Y^{-\delta/2})^{s/2}(O_B(\log Y))^s
=Y^{-\delta s/4+o(s)}
```

in absolute value, even bounding each exponential average by one.

For the other terms, reduce the combined frequency to $`v/q`$ in lowest terms. Each active prime contributes a positive power of itself to $`q`$. Its multiplier $`(d/p)Wr`$ is a unit at $`p`$, and all other denominators are coprime to $`p`$. Consequently

```math
Y^{s/4}\le q\le Y^{Bs},\qquad q\ \text{has only prime factors dividing }d.
\tag{6}
```

Since the elements of $`\mathcal A`$ are at most $`Y^h\lt q`$, they give distinct residues modulo $`q`$. We verify the fiber condition needed for (4). Let $`N`$ be the number of available primes, so $`N=Y^{1+o(1)}`$ by the prime number theorem, and $`|\mathcal A|=\binom Nh`$. For $`q_1\mid q`$ with $`q_1>q^\epsilon`$, put

```math
l=\min\left(h,\left\lfloor\frac{\log q_1}{\log Y}\right\rfloor\right).
```

For large $`X`$, (6) gives $`l\ge(\log q_1)/(12B\log Y)`$. In a given fiber, fix the smallest $`h-l`$ prime factors of a product. They are units modulo $`q_1`$. The remaining product is determined modulo $`q_1`$, is positive and at most $`q_1`$, and therefore is determined as an integer. Unique factorization determines its prime factors. The fiber proportion is at most

```math
\frac{\binom N{h-l}}{\binom Nh}
\le \left(\frac{h}{N-h}\right)^l
=Y^{(-\sigma+o(1))l}
\lt q_1^{-\gamma}.
```

This used $`h=Y^{1/b+o(1)}`$. We may apply (4) with every $`\mathcal A_i=\mathcal A`$. The resulting contribution is at most $`Y^{-\tau s/4}(O_B(\log Y))^s`$. The $`B^s`$ choices of the positions in (5) cost only $`Y^{o(s)}`$. Combining the two ranges proves the claim.

## 3. Counting the factorizations

Choose $`u`$ so close to one that, with $`\sigma'=1-1/(bu)`$,

```math
0\lt\sigma'\lt\sigma,\qquad
b(1-2\sigma')\lt1,\qquad
(1-u)\sigma(1+R)\lt\lambda/2.
\tag{7}
```

All choices determining $`R,\lambda`$ preceded this choice of $`u`$.

For fixed $`w>1`$ and $`z\asymp L^w`$, at $`\alpha=1-1/w`$ we have

```math
\prod_{p\le z}(1-p^{-\alpha})^{-1}
=\exp(o(L)).
\tag{8}
```

Indeed its logarithm is $`O_\alpha(\sum_{p\le z}p^{-\alpha})=O_\alpha(z^{1-\alpha}/\log z)`$ by partial summation. Weighting positive integers up to $`X`$ by $`(X/n)^\sigma`$ and applying (8) at $`z=Y`$ yields the smooth-number upper bound $`X^{\sigma+o(1)}`$. For the matching lower bound take products of $`\lfloor L/\log Y\rfloor`$ different primes up to $`Y`$. The binomial coefficient counting these is $`X^{\sigma+o(1)}`$ by the prime number theorem and Stirling's formula.

**Few primes occurring once.** First count integers with fewer than $`m_0=(R+2)s`$ primes in $`[Z,Y]`$ occurring to exponent exactly one. Weight by $`(X/n)^{\sigma'}`$. The Euler product for smaller primes contributes $`X^{o(1)}`$ by (8) at $`z=Z`$. The product permitting only exponent zero or exponents at least two at the larger primes has logarithm at most $`O_{\sigma'}(\sum_{p\le Y}p^{-2\sigma'})=o(L)`$ by (7). The primes occurring once contribute at most

```math
\sum_{m\le m_0}\frac{(O_{\sigma'}(Y^{1-\sigma'}))^m}{m!}
\le X^{(\sigma-\sigma')/10+o(1)}.
```

Indeed one may take a fixed positive constant in the numerator, the summands then increase through $`m_0`$ since $`1-\sigma'>1/b`$, and $`m_0\sim L/(10\log Y)`$. Stirling's formula gives the displayed exponent. The total count in this case is at most $`X^{\sigma'+(\sigma-\sigma')/10+o(1)}`$.

**Many primes occurring once.** Suppose there are at least $`m_0`$ such primes. If fewer than $`s`$ of these satisfy (3), Section 1 gives the required indices since $`m_0-s\gg L/\log Y`$. We count the case where we can choose $`s`$ such primes satisfying (3). Use them for $`d`$, so $`\gcd(W,d)=1`$. From the other primes occurring once choose $`R`$ disjoint groups of size $`h`$, giving the $`x_i`$. The remaining factor $`r`$ is $`Y`$-smooth and coprime to $`d`$. Every integer under consideration has at least one such representation.

Write $`m=s+Rh`$. For the upper bound allow repetitions between the groups, independently of $`r`$, while keeping $`d`$ coprime to $`r`$ and all $`x_i`$. For each $`d,r`$ apply the proportion bound of Section 2. The count of possible $`d`$ is at most $`\binom{\pi(Y)}s\le Y^{(\sigma+o(1))s}`$ and likewise $`|\mathcal A|\le Y^{(\sigma+o(1))h}`$. Weight by $`(X/n)^\sigma`$ and bound $`(d x_1\cdots x_R)^{-\sigma}\le Y^{-u\sigma m}`$ before summing. Using (8) for the sum over $`r`$, this gives at most

```math
X^{\sigma+o(1)}Y^{(1-u)\sigma m-\lambda s+o(s)}
\le X^{\sigma+o(1)}Y^{-\lambda s/2}
=X^{\sigma-\lambda/(20(R+2))+o(1)}.
```

Both exponents are strictly less than $`\sigma`$. Taking, for example, the smaller of $`(\sigma-\sigma')/3`$ and $`\lambda/(40(R+2))`$ for $`c`$ proves the stronger assertion and hence (1).
