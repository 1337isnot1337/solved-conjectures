# When one uninterrupted return detects a double root

Put $`n=\lceil\log_2p\rceil`$ and let $`\mathcal H_p`$ be the multipliers of order greater than $`\sqrt p`$ in $`\mathbb F_p^\times`$. At each $`x`$ follow the value and derivative of a signed binary word, starting at zero. One step is $`(v,w)\mapsto(xv+d,v+xw)`$, where $`d`$ is the difference of two independent fair bits. Write $`f_j(x)`$ for the probability of the **first positive return** to $`(0,0)`$ at time $`j`$. Lehmer's conjecture is equivalent to the existence of $`\eta>0`$ such that, on a set of primes of relative density one,

```math
                  \sum_{x\in\mathcal H_p} f_n(x)\le p^{-\eta}.        \tag{1}
```

This tests one coefficient of the first-return amplitude at the prescribed original width. Let the transition matrix on columns, with the origin as the port, have block rows $`(d_0,b)`$ and $`(c,K)`$. For $`F_x(z)=\sum_{j\ge1}f_j(x)z^j`$ and $`n\ge2`$ one has

```math
        [z^n]F_x(z)=bK^{n-2}c
                 =\frac1n[\omega^1]\mathrm{Tr}(D_{x,\omega}^{\,n}).  \tag{2}
```

The phase-tagged matrix $`D_{x,\omega}`$ multiplies each arrival at the origin by $`\omega`$. A traced path counted by the coefficient of $`\omega`$ has exactly one visit on its cyclic list of $`n`$ sites. Rooting at that visit gives a first-return path. Conversely, each rooted path gives $`n`$ choices of the time origin, preserving its probability. The coincident start and endpoint count once. The term $`bK^{n-2}c`$ leaves the port on its first step and returns on its last. [The phase-feedback determinant](a-phase-at-the-origin-detects-nontrivial-double-roots.md)

The $`n`$ phases with $`\omega^n=1`$ recover this coefficient exactly by weighting the traces by $`\bar\omega`$ and averaging. Only the power one among $`0,\ldots,n`$ survives. In each trace retain only eigenvalues $`|\lambda|>1/16`$, with algebraic multiplicity. The total absolute error in (1)'s left side after the normalization in (2) is at most $`p^3 16^{-n}/n\le1/(np)`$. This counts at most $`p^2`$ eigenvalues at each of fewer than $`p`$ marks and uses the trace identity for powers of any complex matrix.

Every first return of length $`n\ge2`$ uses a nonzero word. At its endpoint the word and its derivative both vanish. Thus the sum in (1) is at most the expected number of eligible double roots of a nonzero word. The density-one double-root estimate gives (1) under Lehmer. The converse requires an excursion of this **exact** length with no earlier return. [Double roots at the original width](what-a-double-root-in-the-original-prime-cycle-says-about-binary-growth.md)

## The first-return rate at a fixed algebraic unit

Let $`P`$ be the minimal polynomial of a nontorsion algebraic unit $`\alpha`$, with degree $`d`$ and logarithmic Mahler measure $`H<(\ln2)/4`$. In $`R=\mathbb Q[T]/(P^2)`$ put $`\beta=T\bmod P^2`$. Starting from zero, at each step multiply by $`\beta`$ and add the signed digit. An endpoint $`W(\beta)`$ is zero precisely when $`W(\alpha)=W'(\alpha)=0`$. Write $`u_j,f_j`$ for its return and first-return probabilities. Let $`g`$ be the first $`j\ge2`$ with $`f_j>0`$ and let $`\lambda_g`$ solve $`(1-e^{-\lambda_g})^2=e^{-g\lambda_g}`$ with $`\lambda_g>0`$. Then

```math
 \begin{aligned}
 h&=\lim_{j\to\infty}-j^{-1}\ln u_j\le 2H,\qquad g\ge2d+1,
 \\ h&\le h_F=\lim_{j\to\infty}-j^{-1}\ln f_j\le h+\lambda_g,
 \qquad \lambda_g\ll\frac{\ln(2g)}{g}.
 \end{aligned}                                                        \tag{3}
```

The limit for $`u_j`$ follows from concatenation. For $`k=1,2`$, the value and derivative of a binary polynomial $`W(T^k)`$ at $`\alpha`$ determine $`W(\beta^k)`$. The embedding bounds for its two coordinates give at most $`j^{O_P(1)}e^{2kjH}`$ endpoints at width $`j`$. Each product of sufficiently small fixed cells in all embeddings contains at most one algebraic integer by its integral norm. Cauchy–Schwarz gives $`h\le2H`$ at $`k=1`$. At $`k=2`$ fewer than $`2^j`$ endpoints for large $`j`$ give a nonzero signed return. Any nontrivial return polynomial at $`\beta`$ is a multiple of $`P^2`$, of degree at least $`2d`$. [Counting the value and derivative](when-a-random-signed-difference-has-a-repeated-algebraic-factor.md#the-native-exponential-rate-and-lehmers-conjecture)

Two strict excursions of lengths $`a,b\ge2`$ can be joined with one digit overlapping. By sign symmetry half the pairs have opposite digits at the join. Replace those digits by zero. The joined path stays nonzero there, at the first nonzero state of the second excursion. The first $`a-1`$ digits determine the original last digit of the first excursion, so the map is injective at fixed lengths. A zero digit has weight $`1/2`$, replacing two digits of weight $`1/4`$. Thus $`f_{a+b-1}\ge4f_af_b`$.

Choose a shortest nonzero signed return at $`\beta^2`$ and interleave zero digits between its successive digits. This is a strict excursion at $`\beta`$ of length $`a`$ because its intervening steps multiply a nonzero state by the unit $`\beta`$. Its ends have digit pairs $`(e,0)`$ and $`(0,b)`$, where $`e,b\in\{\pm1\}`$. Joining two copies with a choice of sign gives length $`2a-1`$. Overlapping their last and first two digits instead gives length $`2a-2`$. The two states at the join are $`e-b\beta^{-1}`$ and $`\beta e`$, both nonzero already after projection to $`\mathbb Q(\alpha)`$ since $`\alpha\ne\pm1`$. The adjusted lengths $`j-1`$ with $`f_j>0`$ and $`j\ge2`$ are closed under addition and contain two consecutive positive integers. They therefore contain every sufficiently large integer. Supermultiplicativity of $`4f_{j+1}`$ on those lengths gives $`h_F=\inf_{j\ge2:f_j>0}[-\ln(4f_j)/(j-1)]`$. Indeed, for each supported adjusted length, divide an arbitrary large length into copies of it and a bounded supported remainder. Also $`h_F\ge h`$ since $`f_j\le u_j`$. [The scalar first-return splice and consecutive lengths, (7)–(9)](how-many-states-recognize-a-binary-collision-in-a-given-order.md#the-exact-first-meeting-rate-at-one-fixed-algebraic-source)

If $`\Delta=h_F-h>0`$, renewal gives $`\sum_{j\ge1}f_j e^{hj}=1`$. Indeed the first-return series converges beyond $`e^h`$. A value less than one there would give convergence of the ordinary return series beyond its radius $`e^h`$, and a value larger than one would give a pole before that radius. Now $`f_1=1/2`$ and $`f_j\le e^{-(j-1)h_F}/4`$ for $`j\ge g`$. The geometric tail gives

```math
          (4e^{-h}-2)(1-e^{-\Delta})\le e^{-(g-1)\Delta}.             \tag{4}
```

The right side divided by $`1-e^{-\Delta}`$ decreases with $`\Delta`$ and equals $`e^{\lambda_g}-1`$ at $`\Delta=\lambda_g`$. Since $`g\ge3`$, one has $`e^{\lambda_g}-1\le e^{\lambda_3}-1<4/5`$, by testing $`e^{-\lambda}=5/9`$ in the defining equation. But $`4e^{-h}-2\ge2\sqrt2-2>4/5`$. This proves (3). Its elementary order estimate follows by testing $`4\ln(2g)/g`$ as an upper bound for $`\lambda_g`$.

## The leading rate at small measure

Set $`D_s=\sum_{j\in\mathbb Z}e^{-j^2/(2s^2)}`$ and $`A=2H\exp[-\pi^2/(4\mathrm e H)]`$. With absolute constants, as $`H\to0`$ through nontorsion units,

```math
                   |h_F-2H|\ll A.                                      \tag{5}
```

For a positive integer $`t`$, choose $`k=te`$ with $`e=[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$. Starting at $`k=t`$ and replacing $`k`$ by $`t[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$ gives a divisibility chain bounded by $`td`$. Write $`Q_k`$ for the minimal polynomial of $`\alpha^k`$. Counting conjugates gives $`\ln M(Q_k)=tH`$. The root $`\alpha`$ of $`Q_k(T^k)`$ is simple by differentiation. Consequently $`z=Q_k(\beta^k)`$ is a unit multiple of $`P(\beta)`$ in $`R`$, and its annihilator is the ideal $`(z)`$. The minimal polynomial of $`\beta^k`$ is $`Q_k^2`$. The elements $`1,\beta,\ldots,\beta^{e-1}`$ are linearly independent over $`\mathbb Q[\beta^k]`$. Indeed, reducing a relation modulo $`(z)`$ shows that each coefficient is divisible by $`z`$ in that subalgebra, by independence over the residue field $`\mathbb Q(\alpha^k)`$. The sum with the divided coefficients lies in the annihilator of $`z`$. Reducing again shows that every original coefficient is divisible by $`z^2=0`$.

Split the $`N`$ sites into residue classes modulo $`k`$. In the Haar integral for $`u_N`$, apply Hölder to $`t`$ groups of $`e`$ consecutive classes. Within each group the $`e`$ lattices of powers form a direct sum by the independence just proved, so the Haar integral factors. The reflected Gaussian estimate applies to a class of length $`l`$ with polynomial $`Q_k^2`$. The Gaussian characteristic function with $`\sigma^2=t/2`$ majorizes $`|\cos(\pi y)|^{2t}`$. The integral of the Gaussian product counts integer relations with Gaussian weights. Each relation is $`Q_k^2`$ times an integral cofactor. Reflecting its inside roots preserves the circle modulus of $`Q_k^2`$ and gives it constant coefficient of modulus $`e^{2tH}`$. Summing over the cofactor coefficients successively bounds the integral by $`D_\tau^{(l-2d/e)_+}/D_\sigma^l`$, where $`\tau=\sigma e^{-2tH}`$. This follows by retaining the cofactor pivot coordinates and using that a translated Gaussian sum is largest at zero. Class lengths differ by at most one. Multiplication of the bounds gives

```math
 -\ln u_N\ge\frac Nt\ln\frac{D_\sigma}{D_\tau}
                 +\min(2d,N/t)\ln D_\tau.                              \tag{6}
```

[The finite reflected Gaussian estimate, (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

Take $`t`$ nearest to $`1/(4H)`$. Poisson summation gives $`t^{-1}\ln(D_\sigma/D_\tau)\ge2H-O(A)`$, since $`2\pi^2\tau^2=\pi^2/(4\mathrm e H)+O(1)`$ and $`t^{-1}=O(H)`$. To bound $`h_F-h`$, apply the finite-rank renewal argument with its measure and dimension parameters replaced by $`2H,2d`$. Its inputs are (6), the independence of the first $`2d`$ power-basis bits, the absence of nonsingleton returns at lengths at most $`2d`$, and the cofinite splice established above. Dobrowolski's inequality gives $`dH^2\to\infty`$. The argument thus gives $`0\le h_F-h\ll A[\ln(2d)+1/H]/[d\ln(1/H)]=o(A)`$. Together with $`h\le2H`$ this proves (5). [Finite-rank renewal proof, (4)–(5)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#first-returns-at-the-same-algebraic-unit)

## What a reduction preserves

At every sufficiently large prime marking $`P(x)=0`$, **all** the prefix tests through $`n`$ agree with the native tests. For a signed polynomial $`V`$ of degree below $`n`$, the absolute norm of each nonzero $`V(\alpha)`$ or $`V'(\alpha)`$ is at most $`n^{2d}e^{nH}<p`$. A nonzero coordinate therefore cannot vanish under the marked reduction. Zero coordinates always reduce to zero. Apply this to the Horner polynomial of each prefix, including the terminal one. Consequently $`f_n(x)=f_n`$ exactly, including the requirement on every earlier time. On these reductions $`f_n(x)=p^{-h_F/\ln2+o_P(1)}`$.

Each fixed $`P`$ has an eligible root at a positive proportion of primes in every sufficiently large dyadic interval. Hence along these primes the sum in (1) is at least $`\exp[-(2H+\lambda_g+o_P(1))n]`$. If Lehmer fails one can choose $`H\to0`$, and then $`d\to\infty`$ by finiteness at bounded degree and measure. Thus $`g\to\infty`$ and $`2H+\lambda_g\to0`$. For a proposed exponent $`\eta`$, fix such a source with $`2H+\lambda_g<\eta\ln2`$. Its positive dyadic prime proportions intersect any density-one set arbitrarily far out, contradicting (1). The single uninterrupted coefficient already supplies the obstruction at those primes. [High-order reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## The aggregate cost of a repeated factor above a small measure

Let $`\mathcal E_n(h)`$ be the event that a nonzero length-$`n`$ signed difference has a repeated irreducible factor of logarithmic Mahler measure at least $`h`$. There are absolute constants $`C,h_0>0`$ such that for every $`n`$ and $`0<h\le h_0`$,

```math
 \Pr(\mathcal E_n(h))\le C\exp\!\left[-n\left(2h-C h e^{-\pi^2/(4\mathrm e h)}\right)\right].                 \tag{7}
```

At a measure attained by a fixed unit with $`2h<\ln 2`$, counting the possible values and derivatives gives a probability lower bound of $`\exp[-(2h+o(1))n]`$. [Repeated-factor bounds and native lower estimate, (1) and (4)](when-a-random-signed-difference-has-a-repeated-algebraic-factor.md)

It suffices to treat $`nh\ge1`$. Set $`D=\lceil4nh\rceil`$. The coefficients of the signed difference modulo two are independent fair bits. For $`d\le(n-1)/2`$, the remainder modulo any specified monic square of degree $`2d`$ is uniform by the first $`2d`$ digits. There are $`2^d`$ choices for its monic square root. Thus all repeated native factors with degree at least $`D`$ have total probability at most $`\sum_{d\ge D}2^{-d}=2^{1-D}`$, and $`4\ln2>2`$. The first and last nonzero coefficients of the native difference have absolute value one, so every irreducible divisor of positive logarithmic measure can be taken to be a monic unit polynomial.

Choose a small absolute $`a_0>0`$ and fix a height interval $`a\le H(P)<2a`$ with $`h\le a\le a_0`$. For all its factors of degree $`d<D`$ we have $`d\le5na`$. Use the finite rank bound for squared factors (6) with the same stride parameter $`t`$ nearest to $`1/(4a)`$ throughout the interval. The leading theta ratio increases with $`H(P)`$, so it is bounded below by its value at $`a`$. With $`\sigma^2=t/2`$, Poisson summation gives

```math
 \frac1t\ln\frac{D_{\sigma}}{D_{\sigma e^{-2ta}}}
 \ge f(a),\qquad f(a)=2a-Ca e^{-\pi^2/(4\mathrm e a)} .
```

Indeed $`\pi^2t e^{-4ta}=\pi^2/(4\mathrm e a)+O(a)`$. Throughout the interval the rank term is at least $`c d\ln(1/a)`$, since $`\min(2d,n/t)\gg d`$ and $`\sigma e^{-2tH(P)}\gg a^{-1/2}`$. The uniform Dubickas–Konyagin bound counts at most $`\exp[C_1 da+C_1\sqrt d]`$ possible factors per degree. Taking $`a_0`$ small leaves a summable factor $`e^{-d}`$ in each degree. The probability from the interval is therefore at most $`C e^{-nf(a)}`$. [Dubickas and Konyagin, inequality (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4)

Decreasing $`a_0`$ gives $`f'(a)\ge1`$ throughout. Sum over $`a=2^i h\le a_0`$, using $`nh\ge1`$. The sum is at most $`C e^{-nf(h)}`$. The previous repeated-factor estimate at the fixed threshold $`a_0`$ contributes $`Cn e^{-c a_0 n}`$, which this bound absorbs upon taking $`h_0`$ sufficiently smaller than $`c a_0`$. When $`nh<1`$ the probability bound one suffices after increasing $`C`$.
