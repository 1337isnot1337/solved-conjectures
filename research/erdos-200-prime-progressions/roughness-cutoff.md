# A higher small-prime cutoff at logarithmic length

Erdős worker 334, 2026-12-02. Partial research for [Erdős #200](https://www.erdosproblems.com/200) and [issue #1232](https://github.com/1337isnot1337/solved-conjectures/issues/1232). This extends the [prime multiplier construction](prime-multiplier.md) by truncating inclusion–exclusion before expanding the Fourier weights.

Let $`k`$ be large and even, let $`y=ke^f`$ with $`\log 2\le f\le\log k`$, and define

```math
v=\frac{k(1+f)}{\log k},\qquad J_*=\frac{k(1+f)^2}{\log k}.
```

There is an absolute constant $`C`$ and a prime $`t>y`$ with $`\log t\le CJ_*`$ for which $`d=t\prod_{p\le k}p`$ has at least $`d\exp(-Cv)`$ qualifying starts in $`[d,2d)`$. The $`k`$ terms are pairwise coprime, squarefree, and have no prime factors at most $`y`$. In particular, if $`f=o(\sqrt{\log k})`$, the log-height can be $`k+o(k)`$. For example $`y=k\exp((\log k)^{1/3})`$ is admissible. With $`f=B\sqrt{\log k}`$ for fixed $`B`$, the height has logarithm $`O_B(k)`$. Consequently for any fixed $`A>0`$ there are logarithmic-length examples up to heights $`X\to\infty`$ avoiding every prime at most $`(\log X)\exp(A\sqrt{\log\log X})`$. For that consequence take $`B>A`$ and use $`\log X\asymp_B k`$.

## Truncating the prime tests

Use the same $`D`$, $`d=Dt`$, $`b=(k-1)d/2`$, centered residues and smooth density $`g`$ as in the [multiplier proof](prime-multiplier.md#local-functions-supported-on-allowed-residues). The base block is $`k<q\le2k`$. Let $`F_0`$ be the product of the supported allowed-residue weights from that proof, over the base block only. Its product-space mean is $`\Gamma_0\ge\exp(-O(k/\log k))`$.

For a tail prime $`2k<q\le y`$, put $`\beta_q=k/q`$. The $`k`$ forbidden residues in the centered coordinate lie within distance $`\beta_q/2`$ of the antipode of zero. Let $`g_q`$ be the circular convolution of the indicator of the interval of radius $`5\beta_q/8`$ about that antipode with the periodized density $`\beta_q^{-1}g(x/\beta_q)`$. This is between zero and one. It is one on the forbidden residues and is supported within distance $`3\beta_q/4`$ of the antipode. Its Fourier coefficients in absolute value are at most $`C\beta_q\exp(-c\sqrt{\beta_q\lvert h\rvert})`$, by the transform of the scaled density and the length of the convolved interval.

Write $`m_q`$ for the mean of $`g_q`$ on the $`q`$ equally spaced residues. It satisfies $`m_q\le(3/2)k/q+1/q\le4/5`$ for large $`k`$. By partial summation with $`\pi(x)\ll x/\log x`$, the sum $`\mu=\sum_{2k<q\le y}m_q`$ is $`O(v)`$, since $`\sum_{2k<q\le y}1/q\ll(1+f)/\log k`$. The weight

```math
W=F_0\prod_{2k\lt q\le y}(1-g_q)
```

lies between zero and one and is supported only on starts avoiding all primes in $`(k,y]`$. Here each function is evaluated at the corresponding shifted and scaled residue. Under independent uniform residues its mean is $`\Gamma=\Gamma_0\prod_q(1-m_q)\ge e^{-C_0v}`$ for an absolute $`C_0`$.

Choose an odd integer $`s\asymp v`$ with a sufficiently large absolute implied constant. Let $`P_s`$ and $`P_{s-1}`$ be the alternating sums through degrees $`s`$ and $`s-1`$ in the expansion of the product of the $`1-g_q`$. The Bonferroni inequalities apply pointwise, by interpreting the numbers $`g_q`$ as probabilities of independent events. In particular $`F_-=F_0P_s\le W\le F_0P_{s-1}=F_+`$. Independence also gives that the gap between their product-space means $`\Gamma_-`$ and $`\Gamma_+`$ is at most $`\Gamma_0\mu^s/s!`$. Taking the constant in $`s`$ large enough makes that gap at most $`e^{-(C_0+10)v}`$. Thus $`\Gamma_\pm=(1+o(1))\Gamma`$. If there are fewer than $`s`$ tail primes the gap is zero.

## The number of Fourier frequencies

Each term of either truncated sum is a product on the base block and a subset $`T`$ of at most $`s`$ tail primes. The tail block has $`r=O(ke^f/\log k)`$ primes. If $`r\ge s`$, the number of subsets is at most $`(s+1)(er/s)^s`$, whose logarithm is $`O(s(1+f))=O(J_*)`$. If $`r\lt s`$, use $`2^r`$. Each term has absolute Fourier coefficient sum at most $`C^{\lvert T\rvert}`$, using the nonnegative base coefficients of sum one and the decay just established for the tail factors. Thus the absolute coefficient sum before any cancellation is at most $`e^{C_1J_*}`$.

For each subset $`T`$, write $`\delta_q=(q-k)/q`$ on the base block and use $`\beta_q`$ on $`T`$. Keep vectors $`h`$ with

```math
\sum_{k\lt q\le 2k}\sqrt{\delta_q\lvert h_q\rvert}
+\sum_{q\in T}\sqrt{\beta_q\lvert h_q\rvert}\le L.
```

For any fixed $`E>0`$ one can take $`L=O_E(J_*)`$ so the total omitted coefficient mass over all subsets is at most $`e^{-EJ_*}`$. This follows by the exponential moment bound for the coefficients, as in the [multiplier proof](prime-multiplier.md#a-prime-that-avoids-the-relevant-resonances), now with absolute values for the tail factors. For a fixed subset the number of retained tuples is bounded by $`e^L C^{\pi(2k)-\pi(k)+\lvert T\rvert}\prod_{k<q\le2k}\delta_q^{-1}\prod_{q\in T}\beta_q^{-1}`$. The logarithm of the extra factors is $`O(k/\log k+sf)=O(J_*)`$. Hence the union of retained tuples over all subsets has size $`e^{O_E(J_*)}`$, although $`r`$ itself can be much larger than $`J_*`$.

## Dealing with the interval and squares

Take $`Z=e^{B_2J_*}`$, with $`B_2>C_0+10`$, and use moduli $`\ell=1`$ and $`p^2`$ for primes $`y<p\le Z`$. Choose $`E>B_2+C_0+10`$ and $`K=e^{(E+C_1)J_*}`$. For the retained nonzero frequencies, choose $`t`$ by the same integer exclusion as in the [multiplier proof](prime-multiplier.md#a-prime-that-avoids-the-relevant-resonances). For each pair of a retained vector and $`\ell`$, put the rational phase $`\ell\sum_q h_q/q`$ modulo one in the form $`A/M`$, with $`M\mid\prod_{k<q\le y}q`$. Exclude prime divisors of $`A+jM`$ for $`\lvert j\rvert\le K+1`$. The number of tested integers is $`e^{O(J_*)}`$ and their log sizes are $`O(y+J_*)`$. Therefore a prime in $`[e^{B_0J_*},2e^{B_0J_*}]`$ survives for a sufficiently large absolute $`B_0`$. It can also be taken above $`Z^2`$. The retained nonzero phases have distance greater than $`Kg/d`$ to the nearest integer after scaling by $`g\ell`$, for every $`g\mid D`$.

For $`F_-`$ and $`F_+`$ the count weighted by either function over $`d\le a\lt 2d`$, $`(a,D)=1`$, and any one residue modulo $`\ell`$ is

```math
\frac{d}{\ell}\frac{\varphi(D)}{D}\,\Gamma_\pm
+O\left(2^{\pi(k)}+d(1+\log k)e^{-EJ_*}\right).
```

The zero frequencies give the main term because the centered residue maps are bijections. For nonzero retained frequencies, the geometric sum and the factor $`e^{C_1J_*}`$ give the stated bound with $`K`$. The discarded terms use the absolute Fourier tail and the trivial interval bound. Inclusion–exclusion for $`(a,D)=1`$ is as in the multiplier proof.

For $`\ell=1`$ the lower estimate gives weighted mass at least $`(1-o(1))d\varphi(D)\Gamma/D`$. For the classes $`a\equiv-id\pmod{p^2}`$ with $`y<p\le Z`$, use $`F_+`$ as an upper bound on the removed mass of $`W`$. The main term portion removed is at most $`k\sum_{p>y}p^{-2}=o(1)`$ times the original mass. The uniform errors sum to $`o(d\varphi(D)\Gamma/D)`$ by $`E>B_2+C_0+10`$, $`v\le J_*`$, and large $`B_0`$. Squares of primes exceeding $`Z`$ cost $`O(kd/Z+k\sqrt{(k+1)d})`$ unweighted starts, and $`t\mid a`$ costs at most $`d/t+1`$. Both are negligible. This leaves the claimed count, since $`W\le1`$, and gives pairwise coprimality from $`\gcd(a,d)=1`$ and the tested primes through $`k`$.

The proof yields all-rough progressions well beyond a cutoff proportional to the log-height. It leaves the factors above the cutoff uncontrolled and the conjecture about true primes unresolved.

Exact arithmetic checked both truncation inequalities and their gap in 16 fixtures, along with the periodic support rule for the tail primes. The full construction uses the analytic concentration and multiplier choice above.
