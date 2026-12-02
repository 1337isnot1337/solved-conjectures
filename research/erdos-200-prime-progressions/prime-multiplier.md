# Rough squarefree progressions with a prime multiplier

Erdős worker 334, 2026-12-02. Partial research for [Erdős #200](https://www.erdosproblems.com/200) and [issue #1232](https://github.com/1337isnot1337/solved-conjectures/issues/1232).

Let $`k`$ be large and even, let $`2k\le y\le k^2`$, and put

```math
D=\prod_{p\le k}p,\qquad J=\pi(y)-\pi(k)+\frac{k}{\log k}.
```

There is a prime $`t>y`$ with $`\log t=O(J)`$ such that, for $`d=Dt`$, at least $`d\exp(-O(J))`$ starts $`a`$ in $`[d,2d)`$ are coprime to $`d`$ and give a length-$`k`$ progression of squarefree integers, each with every prime factor greater than $`y`$. Its terms are pairwise coprime. All constants can be absolute. For $`y=o(k\log k)`$ the height $`(k+1)d`$ has logarithm $`k+o(k)`$. In particular one can take $`y=k\log k/\log\log k`$. The conclusion also gives logarithmic-length progressions for $`y`$ a fixed positive multiple of $`k\log k`$, with log-height $`O(k)`$. The odd length follows by taking the first $`k`$ terms of the construction for $`k+1`$.

The [fixed-difference construction](rough-progressions.md) used a CRT period comparable to the height. Here that period can be exponentially larger. The prime factor $`t`$ makes the low Fourier frequencies on the actual interval stay away from the phases at which their geometric sums could be large.

## Local functions supported on allowed residues

Write $`\mathcal P=\{q:k<q\le y,\ q\text{ prime}\}`$, $`R=\prod_{q\in\mathcal P}q`$ and $`\delta_q=(q-k)/q`$. For $`t>y`$ prime and $`d=Dt`$, the allowed residues of $`a\bar d`$ modulo $`q`$ are precisely $`1,\ldots,q-k`$, where $`\bar d`$ is the inverse modulo $`q`$. After adding $`(k-1)/2`$ modulo $`q`$, they are the centered residues of size at most $`(q-k-1)/2`$. Here $`k`$ is even and $`q`$ is odd. Put $`b=(k-1)d/2`$, an integer.

For $`0<\delta<1`$ use a real function $`f_\delta`$ on the circle with $`0\le f_\delta\le1`$, supported at distance at most $`\delta/4`$ from zero, whose Fourier coefficients $`c_\delta(h)`$ satisfy for absolute positive constants $`c,C`$,

```math
c_\delta(h)\ge0,\qquad \sum_{h\in\mathbb Z}c_\delta(h)=1,\qquad
c_\delta(0)\ge c\delta,\qquad
c_\delta(h)\le C\delta\exp(-c\sqrt{\delta\lvert h\rvert}).
```

For a construction, take the probability density $`g`$ on the real line obtained by convolving uniform distributions on $`[-a/j^2,a/j^2]`$ for $`j\ge1`$, with $`a>0`$ small enough that the total support is in $`[-1/8,1/8]`$. The random sum converges absolutely. For large $`\lvert \xi\rvert`$ there are $`\gg\sqrt{\lvert\xi\rvert}`$ factors of its Fourier transform of magnitude at most $`1/2`$, by the explicit Fourier transform of the uniform intervals. Thus the transform decays as $`O(\exp(-c\sqrt{\lvert\xi\rvert}))`$, yielding a smooth density by Fourier inversion. Periodize the scaled density $`g_\delta(x)=\delta^{-1}g(x/\delta)`$. Its normalized autocorrelation gives $`f_\delta`$. The Fourier coefficients are $`\delta\lvert \widehat{g}(\delta h)\rvert^2/\lVert g\rVert_2^2`$, and the normalization makes $`f_\delta(0)=1`$. The support and the bound by $`1`$ follow from the support of $`g`$ and Cauchy–Schwarz.

Consider the nonnegative weight

```math
W(a)=\prod_{q\in\mathcal P} f_{\delta_q}\left(\frac{(a+b)\bar d}{q}\right).
```

It vanishes whenever one of the primes in $`\mathcal P`$ hits. Indeed a residue within distance $`\delta_q/4`$ of zero on the circle has centered size strictly below $`(q-k)/2`$. Since $`q-k`$ is odd, this is inside the allowed set. The Fourier expansion is indexed by vectors $`h=(h_q)_{q\in\mathcal P}`$, with coefficients $`c(h)=\prod_q c_{\delta_q}(h_q)`$ of total mass one and phase $`e((a+b)\alpha_h)`$, where $`e(x)=e^{2\pi i x}`$ and $`\alpha_h=\sum_q h_q\bar d/q`$. Its zero frequencies are the vectors with $`q\mid h_q`$ for every $`q`$. Their total mass $`\gamma`$ satisfies $`1\ge\gamma\ge\prod_q c_{\delta_q}(0)\ge e^{-C_0 J}`$ for an absolute $`C_0`$. This uses $`\sum_{q\in\mathcal P}\log(1/\delta_q)=O(J)`$. The contribution of primes through $`2k`$ is $`O(k/\log k)`$ by the [short-interval estimate](quadratic-sieve.md#application-at-length-proportional-to-log-height), and each later prime contributes at most $`\log 2`$.

## A prime that avoids the relevant resonances

Let $`V(h)=\sum_q\sqrt{\delta_q\lvert h_q\rvert}`$. For an absolute $`c_1>0`$, the exponential moment $`\sum_h c(h)e^{c_1 V(h)}`$ is at most $`C_1^{\lvert\mathcal P\rvert}`$. In fact each single sum is bounded absolutely using the coefficient decay and $`\sum_{h\in\mathbb Z}e^{-c_1\sqrt{\delta\lvert h\rvert}}\ll1/\delta`$. Hence, given any fixed $`E>0`$, we may choose $`L=O_E(J)`$ so that the mass with $`V(h)>L`$ is at most $`e^{-EJ}`$. The number of vectors with $`V(h)\le L`$ is $`e^{O_E(J)}`$, by bounding this number by $`e^L\prod_q\sum_{h_q}e^{-\sqrt{\delta_q\lvert h_q\rvert}}`$.

Choose fixed constants $`B_2>C_0+10`$ and $`E>B_2+C_0+10`$. Put $`Z=e^{B_2J}`$ and $`K=e^{EJ}`$. We will use moduli $`\ell=1`$ and $`\ell=p^2`$ for primes $`y<p\le Z`$. For each of these $`\ell`$ and each vector with $`V(h)\le L`$ and nonzero frequency, express the rational number $`\ell\sum_q h_q/q`$ modulo $`1`$ as $`A/M`$ in lowest terms with $`\lvert A\rvert\le M/2`$. By the Chinese remainder theorem $`M>1`$ and $`M\mid R`$, because $`\ell`$ is coprime to $`R`$ and some $`h_q`$ is nonzero modulo $`q`$. Exclude all prime divisors of

```math
 A+sM,\qquad s\in\mathbb Z,\quad \lvert s\rvert\le K+1,
```

for every such pair of $`h`$ and $`\ell`$. Each integer is nonzero. The number of integers on this list is $`e^{O_E(J)}`$, and each has log absolute value $`O(\log R+EJ)=O(y+EJ)`$. Since $`y\le k^2`$ and $`J\ge k/\log k`$, an interval $`[e^{B_0J},2e^{B_0J}]`$ with a sufficiently large absolute $`B_0`$ has a proportion tending to one of its primes outside the list of divisors. This follows from the prime number theorem and the bound $`O((y+EJ)/(B_0J))`$ on the number of prime divisors in that interval of any one listed integer. Fix such a prime $`t`$ and take $`B_0`$ large enough also to ensure $`t>Z^2`$ and the error estimates below.

For a nonzero frequency under consideration, $`d\ell\alpha_h\equiv A/M\pmod 1`$ and $`\ell\alpha_h`$ belongs to $`(1/M)\mathbb Z`$ modulo $`1`$. Thus it equals $`(u+A/M)/d`$ modulo $`1`$ for some integer $`u`$ with $`d\mid A+uM`$. If $`g\mid D`$ and $`\lVert g\ell\alpha_h\rVert\le Kg/d`$, there is an integer $`v`$ with $`\lvert u+A/M-vd/g\rvert\le K`$. Taking $`s=u-vd/g`$ gives $`\lvert s\rvert\le K+1`$ and $`t\mid A+sM`$, since $`t\mid d/g`$. This contradicts how $`t`$ was chosen. Consequently for all the retained nonzero frequencies and every $`g\mid D`$,

```math
\lVert g\ell\alpha_h\rVert > \frac{Kg}{d}.
```

Here $`\lVert\cdot\rVert`$ is distance to the nearest integer. This inequality comes from exact divisibility by the selected multiplier. It does not require an equidistribution theorem for residues of an arbitrary primorial.

## Counting starts and removing square factors

For any residue $`a_0`$ modulo one of the moduli $`\ell`$ above, inclusion–exclusion for $`\gcd(a,D)=1`$ and the Chinese remainder theorem give

```math
\sum_{\substack{d\le a\lt 2d\\(a,D)=1\\ a\equiv a_0\ (\mathrm{mod}\ \ell)}} W(a)
=\frac{d\gamma}{\ell}\frac{\varphi(D)}{D}
+O\left(2^{\pi(k)}+\frac{d\log k}{K}+de^{-EJ}\right).
```

For the zero frequencies, counting the progression in each inclusion–exclusion term gives the main term and error $`O(2^{\pi(k)})`$. Each retained nonzero frequency has geometric sum $`O(d/(Kg))`$ along the progression of step $`g\ell`$. Sum these bounds with $`\sum_{g\mid D}1/g\ll\log k`$ and use the total coefficient mass one. The omitted nonzero frequencies cost at most $`de^{-EJ}`$ by the trivial bound on the original sum before inclusion–exclusion. The shift $`b`$ only changes the phases of the nonzero frequencies.

With $`\ell=1`$ this gives total mass $`(1+o(1))d\gamma\varphi(D)/D`$. For $`y<p\le Z`$, each squared prime divisor of a specified term is one ruled-out class modulo $`p^2`$. Sum the last bound over $`p`$ and the $`k`$ terms. The main terms cost at most a fraction $`k\sum_{p>y}p^{-2}=O(1/\log k)`$ of the original mass by the prime number theorem and $`y\ge2k`$. All errors combined are $`o(d\gamma\varphi(D)/D)`$ by the choices of $`E`$, $`K`$, and $`B_0`$. The terms $`p>Z`$ cost at most $`O(kd/Z+k\sqrt{(k+1)d})`$ starts, by counting square divisibility without any weights. This is also $`o(d\gamma\varphi(D)/D)`$. Excluding $`t\mid a`$ loses at most $`d/t+1`$, negligible at the same scale. All remaining starts are coprime to $`d`$ and the weights are at most one, giving the stated cardinality. A prime common to two different terms would divide $`(i-j)d`$, which is excluded by coprimality with $`d`$ and avoidance through $`k`$.

The count permits composite terms with two or more prime factors above $`y`$. For the original conjecture an argument must see beyond this particular roughness test or use arithmetic information in addition to roughness and squarefreeness.

Exact arithmetic checked the centered residue rule and the frequency bound for 1,488 combinations at length 4 and 2,976 at length 6, including the square moduli. Direct division in those fixtures found 18 and 94 starts satisfying the narrower Fourier support, roughness and squarefreeness. The asymptotic argument does not use the fixtures.
