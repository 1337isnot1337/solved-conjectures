# How many shifted power windows cover a prime cycle?

Let $`0<a<1`$ and $`C>0`$ be fixed. Let $`x`$ have multiplicative order $`q\ge p^a`$ modulo a prime $`p`$. At a width $`1\le n\le C\ln p`$, let $`A`$ be the binary subset sums of the powers with exponents from $`0`$ to $`n-1`$, and put $`Y=|A|`$. The sums in a window starting at $`t`$ form $`x^t A`$. Exponents are taken modulo $`q`$.

Write $`k`$ for the minimum number of pairwise disjoint length-$`n`$ windows whose combined binary sums give every residue. At all sufficiently large primes,

```math
 L\ \le k\ \le L+\lceil\log_2 L\rceil+O_a(1),
 \qquad L=\left\lceil\frac{\ln p}{\ln Y}\right\rceil .                \qquad (1)
```

One may also require the starts to be all the subset sums of $`s`$ offsets, with all $`2^s`$ windows disjoint. The least such $`s`$ satisfies

```math
 \left\lceil\log_2\frac{\ln p}{\ln Y}\right\rceil
 \ \le s\ \le\left\lceil\log_2\frac{\ln p}{\ln Y}\right\rceil+O_a(1). \qquad (2)
```

For (2), only one stride and a bounded number of other offsets need to be chosen at an individual multiplier. The stride produces a progression of starts. The other offsets translate this entire progression. There is also one ordered list of offsets per prime whose prefixes attain (2) simultaneously for every eligible multiplier and width. Its entries can all be chosen before the multipliers are examined. Each conclusion uses binary digits at distinct exponent sites.

## A random stride amplifies the original window

Write $`H=\langle x\rangle`$ and $`m=\lceil\ln q/\ln Y\rceil`$. Choose $`D`$ uniformly modulo $`q`$, so $`r=x^D`$ is uniform on $`H`$. Define $`B_r=A+rA+\cdots+r^{m-1}A`$, and let $`\mu_r`$ be the law of this sum with independent uniform choices from $`A`$. Two distinct tuples of choices can collide only if $`r`$ is a root of a nonzero polynomial of degree at most $`m-1`$. Thus

```math
 \mathbb E_r\sum_z\mu_r(z)^2
 \le Y^{-m}+\frac{m-1}{q}\le\frac mq .                               \qquad (3)
```

Cauchy–Schwarz bounds $`1/|B_r|`$ by this collision probability. The probability that $`|B_r|\lt\sqrt q`$ is therefore at most $`m/\sqrt q`$. The calculation also covers $`m=1`$.

Round the progression length up to $`M=2^{\lceil\log_2m\rceil}`$. Its starts are $`jD`$ for $`0\le j<M`$ and are precisely the subset sums of $`D,2D,\ldots,(M/2)D`$, using the empty generator list for $`M=1`$. Two different windows intersect only if $`dD`$ equals a residue represented by an integer of absolute value below $`n`$ for some $`1\le d<M`$. For each residue the congruence has at most $`\gcd(d,q)\le d`$ solutions for $`D`$. The probability of any intersection is $`O(nM^2/q)`$. Both error bounds tend to zero, since $`Y\ge2`$, $`M=O(\ln p)`$ and $`q\ge p^a`$. Fix a stride passing both tests.

## A bounded number of translations fills the field

Let $`\nu`$ be the uniform law on $`B_r`$, and write $`\widehat\nu(\xi)=\sum_z\nu(z)\exp(2\pi i\xi z/p)`$. The subgroup exponential-sum estimate gives a constant $`b=b(a)>0`$ such that the mean of every nonprincipal additive character on $`H`$ has absolute value at most $`p^{-b}`$ for large $`p`$. Apply it to differences of independent uniform points in $`B_r`$. For every $`\xi\ne0`$,

```math
 \mathbb E_{h\in H}|\widehat\nu(\xi h)|^2
 \le |B_r|^{-1}+p^{-b}\le p^{-a/2}+p^{-b}.                           \qquad (4)
```

The exponent is uniform in the initial window and in its number of sums. [Bourgain, Glibichuk and Konyagin on subgroup exponential sums](https://doi.org/10.1112/S0024610706022721)

Choose $`J`$ independent uniform offsets $`t_i`$ modulo $`q`$. For some $`c=c(a)>0`$, equation (4) and Cauchy–Schwarz give $`\mathbb E|\widehat\nu(\xi x^{t_i})|\le p^{-c}`$. The convolution of the $`J`$ dilated laws has expected sum of absolute nonprincipal Fourier coefficients at most $`p^{1-cJ}`$. Fix $`J>2/c`$. With probability tending to one this sum is strictly below one. Fourier inversion then gives positive probability at every residue. Each of these $`J`$ copies uses only the first $`m`$ windows in its translated progression.

Include all the starts

```math
          jD+\sum_{i\in I}t_i,\qquad 0\le j\lt M,\quad I\subseteq\{1,\ldots,J\}.
```

The starts with $`I`$ a singleton already include the windows giving full coverage. For the same $`I`$ the windows are disjoint by the stride test. For two different subsets, the difference of their outer sums is uniform modulo $`q`$ because some offset occurs with coefficient $`1`$ or $`-1`$. Summing the intersection probabilities over the pairs costs $`O_a(nM^2/q)=o(1)`$. Thus the entire family is disjoint and covers the field with probability tending to one over the two successive choices. It uses $`M2^J`$ windows and $`\log_2 M+J`$ generators. Conversely any $`k`$ windows give at most $`Y^k`$ distinct sums. This proves (2) and the lower bound in (1).

## A shared list of offsets for all multipliers and widths

Fix $`p`$ and choose inner offsets independently and uniformly modulo $`p-1`$. At a mark $`x`$ of order $`q`$ each offset induces a uniform scalar in $`H`$. Set $`K=(a/8)\ln p`$ and start with $`B=A`$. Whenever $`|B|\lt e^K`$, accept an offered offset $`D`$ if the map $`(b,c)\mapsto b+x^D c`$ is injective on $`B^2`$. If it fails then $`x^D=(b-b')/(c'-c)`$ for two choices with $`c'\ne c`$. Conditional on the previous offers, the probability of failure is thus at most $`|B|^4/q\le p^{-a/2}`$. On acceptance, replace $`B`$ with $`B+x^D B`$. Its size squares exactly. Set

```math
 \ell(x,n)=\max\!\left(0,\left\lceil\log_2\frac{K}{\ln Y}\right\rceil\right).
```

After $`\ell(x,n)`$ acceptances the resulting subset of the inner cube has at least $`e^K`$ distinct endpoints. If $`\ell=0`$ use $`A`$ itself. For each pair $`x,n`$ the chance of needing more than $`\ell+J_0`$ offers is at most $`\binom{\ell+J_0}{J_0+1}p^{-a(J_0+1)/2}`$. Indeed that many failures before stopping contain a prescribed set of $`J_0+1`$ failures, each obeying the conditional bound above. Choose a fixed $`J_0>6/a`$. Since $`\ell=O(\ln\ln p)`$, the probability of any failure among $`O_C(p\ln p)`$ pairs tends to zero.

Conditional on the successful inner selections, draw $`J_1`$ fresh uniform outer offsets modulo $`p-1`$, the same for all pairs. Apply (4) to the uniform law on each pair's chosen $`B`$ with $`|B|\ge p^{a/8}`$. The expected sum of absolute nonprincipal coefficients after these $`J_1`$ dilations is at most $`p^{1-c_aJ_1}`$ at each pair, for $`c_a>0`$. Choose $`c_aJ_1>4`$. Markov's inequality and a union bound imply simultaneous full coverage with probability tending to one. These windows fit in the cube whose bits are the outer offsets and the first $`\ell(x,n)+J_0`$ inner offers. A rejected offer can simply be omitted from all the representations.

For disjointness, inspect the largest such cube using $`J_1+J_0+\max_{x,n}\ell(x,n)`$ independent offsets. It has $`O_a(\ln p)`$ windows. For a fixed order $`q\mid p-1`$ the difference between any two distinct labeled subset sums of the offsets is uniform modulo $`q`$, because some offset has coefficient $`\pm1`$. The probability of any overlap at width $`\lfloor C\ln p\rfloor`$ is $`O_{a,C}((\ln p)^3/q)`$. It is enough to sum this over the divisors $`q\ge p^a`$ of $`p-1`$, because the overlap condition depends only on $`q`$. The elementary divisor bound $`\tau(p-1)=p^{o(1)}`$ makes this probability tend to zero. This disjointness calculation uses the unconditional distribution of all the offered offsets. Intersect its good event with the simultaneous coverage event.

List the outer offsets first and the inner offers in order. With probability tending to one, at each pair full coverage occurs by the prefix of length $`J_1+J_0+\ell(x,n)`$. Any covering prefix at that pair must have length at least $`\lceil\log_2(\ln p/\ln Y)\rceil`$. Thus the same ordered list gives (2) with an additive constant depending only on $`a`$ at every pair. In particular, the length of the prefix needed by a mark measures its original number of binary sums.

## Covering with close to the minimum number of windows

We may take $`0<b<1`$ in (4). When $`Y>p^{b/2}`$, equation (2) gives $`k=O_a(1)`$. Suppose $`Y\le p^{b/2}`$ and choose $`s_0=L+10`$ independent uniform starts in the exponent cycle. On each translated copy of $`A`$ use its uniform law. For the resulting convolution $`\omega`$, the fraction $`u`$ of missing residues satisfies

```math
 u\le\sum_{\xi\ne0}|\widehat\omega(\xi)|^2,\qquad
 \mathbb E u\le p(Y^{-1}+p^{-b})^{s_0}\le 2Y^{-10}.
```

The first bound follows from Parseval applied to the difference from the uniform law, including every missing point. The second uses (4) with $`A`$ in place of $`B_r`$. Indeed $`s_0=O(\ln p)`$, and $`(1+Yp^{-b})^{s_0}\le2`$ for large $`p`$. Intersections among these windows have probability $`O(ns_0^2/q)=o(1)`$. Markov's inequality therefore gives disjoint initial windows with $`u\le8Y^{-10}`$.

Let $`E`$ be the set still missing. Adding a window with scalar $`h=x^t`$ allows the choices $`0`$ and $`h`$, so the next missing set lies in $`E\cap(E+h)`$. Average this intersection over $`h\in H`$. Fourier inversion of the autocorrelation of $`1_E`$ and the subgroup character bound give

```math
 \mathbb E_{h\in H}\frac{|E\cap(E+h)|}{p}
 \le u^2+p^{-b}u(1-u).
```

While the number of starts used is at most $`3L+O_a(1)`$, the fraction of forbidden next starts is $`O_a(n(L+1)/q)=o(1)`$. The average over permissible starts is at most twice the displayed bound since the intersections are nonnegative. We can thus choose a disjoint window giving $`u'\le4u^2`$ when $`u\ge p^{-b}`$, and $`u'\le4p^{-b}u`$ once $`u\le p^{-b}`$. Initially $`4u\le32Y^{-10}\le Y^{-5}`$. While the first regime persists, $`4u`$ is at most squared at each step. By $`\lceil\log_2 L\rceil`$ steps it has fallen below $`p^{-b}`$ since $`L\ln Y\ge\ln p`$. In the second regime $`O_a(1)`$ steps suffice to give $`u\lt1/p`$, hence exact coverage. The number of starts used obeys the assumed bound throughout, proving (1). In particular $`k/L\to1`$ along every sequence with $`L\to\infty`$.

## One ordering of individual windows at logarithmic widths

Fix $`0<c<C`$. At every sufficiently large prime, a single ordered list of individual starts attains full coverage within

```math
                    L+\lceil\log_2 L\rceil+O_{a,c}(1)
```

entries simultaneously for every $`c\ln p\le n\le C\ln p`$ and every $`x`$ of order at least $`p^a`$. Independent uniform starts modulo $`p-1`$ have this property with probability tending to one. The information bound $`L`$ still applies to each individual prefix. This ordering concerns individual windows. The preceding shared cube instead counts the offsets generating its starts.

Put $`\delta=\min(b/40,c\ln(2)/2)`$. For $`Y>p^\delta`$ a fixed number of initial independent windows covers with failure probability at most $`p^{-3}`$ at each pair. This follows from (4) for $`A`$ by multiplying expected absolute Fourier coefficients. A union bound handles these pairs. For $`Y\le p^\delta`$ use $`L+40`$ initial windows. The preceding Parseval estimate gives $`\mathbb E u\le2Y^{-40}`$, so $`u\le Y^{-25}`$ except with probability at most $`2Y^{-15}`$. At each later independent start the conditional expectation of $`u'`$ is at most $`u^2+p^{-b}u`$. Except with conditional probability at most $`Y^{-8}`$ we have $`u'\le Y^8(u^2+p^{-b}u)`$, also valid deterministically when $`u=0`$. While $`u\ge p^{-b}`$, the quantity $`2Y^8u`$ is then at most squared, starting at most $`Y^{-16}`$. Once $`u\le p^{-b}`$, the next step costs a factor at most $`2Y^8p^{-b}\le p^{-b/2}`$. The previous count of steps applies, with failure probability $`O_a((1+\ln\ln p)Y^{-8})`$ per pair.

There are few pairs requiring this latter bound. Group them by $`T\le Y<2T`$ for dyadic integers $`T`$, and put $`t=\lceil\log_2(8T)\rceil`$. Then $`t\le n`$ for large $`p`$. At every multiplier occurring in this group, two independent fair length-$`t`$ words collide with probability at least $`1/(2T)`$, while identical words contribute at most $`1/(8T)`$. Sum the nonidentical collision probabilities over every nonzero multiplier in the field. Each pair of distinct words gives a nonzero polynomial of degree below $`t`$, so the sum is at most $`t-1`$. Consequently at most $`(8/3)T(t-1)`$ multipliers can occur in this group. Every nonzero new jump increases the support size by at least one until it fills the prime field, since a proper nonempty set cannot be invariant under that translation. Thus $`Y\ge n+1`$ for these widths and $`T\gg_c\ln p`$. Multiplying the group count by $`O_C(\ln p)`$ widths and summing the failure bounds over dyadic $`T`$ now costs $`o(1)`$.

Finally the longest prefix uses $`O_{a,c}(\ln p)`$ independent starts. Two different starts have a uniform difference modulo each $`q\mid p-1`$. The same divisor sum used for the cubes makes every relevant prefix disjoint with probability tending to one. All these estimates concern the same random list, so they give simultaneous coverage.

## The single-window question

At $`n=\lceil\log_2p\rceil`$ a bounded value of $`s`$ forces a fixed positive power of $`p`$ distinct sums on the original window by (2). For any fixed $`0<a<1/2`$, a common bound outside a set of primes of relative density zero for all marks of order at least $`p^a`$ would imply Lehmer's conjecture. Indeed, if units of arbitrarily small positive $`\ln M(\alpha)`$ exist, fix one such unit. The native window has at most $`O_\alpha(n^{[\mathbb Q(\alpha):\mathbb Q]}M(\alpha)^n)`$ sums by counting in the archimedean embedding lattice. Reduction cannot increase this count. A positive density of primes split completely in its normal closure, and the reductions have order greater than $`p^a`$ there after omitting a density-zero set. Hence (2) makes $`s`$ arbitrarily large on positive-density sets as the unit varies. Conversely the published logarithmic-width finite-field theorem implies a uniform positive power bound for these orders outside a density-zero set if Lehmer holds. Its degree convention changes the number of binary digits by at most one, with a factor of at most two in the count. [Finite-field criterion, Theorem 4 and Lemma 6](https://doi.org/10.19086/da.8306)

The original high-order window has at least $`\exp(c n(\ln\ln n/\ln n)^3)`$ sums unconditionally at this width for large $`n`$. It follows from (2) that $`O_a(\ln\ln n)`$ offset generators always suffice. Proving a bound independent of $`n`$ on the required primes is the remaining step. [Dissociated positions in the logarithmic window](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)
