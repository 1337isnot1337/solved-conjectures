# Adding the large singular frequencies of the forward affine walk

At an odd prime $`p`$ fix $`x\ne0`$ and a positive integer $`t`$. The forward walk applies $`z\mapsto xz`$ or $`z\mapsto xz+1`$ with equal probabilities. Its time-$`t`$ singular values are indexed by the residues. Define

```math
 s(h)=\prod_{i=0}^{t-1}|\cos(\pi hx^i/p)|,\qquad
 T_a=\{h:s(h)\ge e^{-at}\},\qquad
 a_k=\int_{-1/2}^{1/2}-\ln\cos(\pi u/k)\,du\quad(k\ge2).
```

Write $`kT_a`$ for the sums of $`k`$ frequencies in $`T_a`$, allowing repetitions and zero. For $`k=2`$ this is also the difference set, by symmetry. In that case $`a_2=\ln2-2G/\pi=0.11002\ldots`$, where $`G`$ is Catalan's constant. In general $`a_k=\pi^2/(24k^2)+O(k^{-4})`$, by Taylor expansion.

Let $`b`$ be the largest number of positions among $`1,x,\ldots,x^{t-1}`$ having all binary sums distinct. The following bounds concern the full set of sums, including every choice of their summands.

1. Fix $`0\lt\eta\lt1`$. For all sufficiently large primes depending only on $`\eta`$, every $`t,x`$ and every integer $`k\ge2`$ satisfy

```math
       |kT_{(1-\eta)a_k}|/p\le \exp(-c\eta^2 b)                       \tag{1}
```

   with an absolute $`c>0`$. For each fixed $`k`$ and $`0\lt a\lt a_k`$ a uniform exponential saving in $`|kT_a|/p`$ is equivalent to a uniform exponential lower bound on the number of distinct binary sums, at the same multipliers. This includes $`t\asymp\ln p`$ with the exceptional-prime counts in Lehmer's finite-field formulation.

2. At the boundary $`a=a_k`$, uniformly for $`t\to\infty`$, $`t\le C\ln p`$, $`\mathop{\mathrm{ord}}_p(x)>2t`$ and every $`k\ge2`$,

```math
                     |kT_{a_k}|/p\le \tfrac12+o_C(1).                 \tag{2}
```

3. For every fixed $`k\ge2`$ and $`a>a_k`$ there is a fixed integer $`B\ge2`$ such that at every sufficiently large prime, with $`x=B\bmod p`$ and $`t=\lfloor\ln p/(2\ln B)\rfloor`$, all $`2^t`$ binary sums are distinct and

```math
                     |kT_a|/p\ge1-\exp(-c_{k,a}t).                   \tag{3}
```

Thus the boundary separates two assertions even when the binary list is fully independent. Statement (3) uses a logarithmic width constant chosen with the threshold.

## A necessary inequality for every representation

Use $`\|u\|`$ for distance to the nearest integer, and let $`f_k(u)=-k^2\ln\cos(\pi\|u\|/k)`$. Suppose $`d=h_1+\cdots+h_k`$ with $`h_j\in T_a`$. At site $`i`$, the sum of the distances $`\|h_jx^i/p\|`$ is at least $`\|d x^i/p\|`$. Since $`-\ln\cos(\pi v)`$ is increasing and convex on $`[0,1/2)`$, Jensen's inequality at each site and the $`k`$ membership bounds give

```math
               \frac1t\sum_{i=0}^{t-1} f_k(d x^i/p)\le k^2a .          \tag{4}
```

Write $`A_k=k^2a_k`$ and expand $`f_k(u)=A_k+\sum_{m\ge1}c_m\cos(2\pi m u)`$. On the positive half interval the derivative starts at zero and $`f_k''(u)=\pi^2\sec^2(\pi u/k)\le2\pi^2`$. Integrating twice gives

```math
 c_m=\frac{(-1)^m f_k'(1/2)-\int_0^{1/2} f_k''(u)\cos(2\pi m u)\,du}
                 {\pi^2m^2}.
```

In particular $`(-1)^m c_m\ge0`$ and $`|c_m|\le2/m^2`$ uniformly in $`k`$. The finite grid mean $`A_{k,p}`$ differs from $`A_k`$ by $`O(p^{-2})`$, summing the harmonics divisible by $`p`$.

For each $`p\nmid m`$ the normalized cosine sum $`S_m(d)=t^{-1}\sum_{0\le i\lt t}\cos(2\pi mdx^i/p)`$, with uniform $`d`$, satisfies $`\mathbb E e^{vS_m}\le\exp(v^2/b)`$ for real $`v`$. To see this, cover the positions by the $`2t-1`$ translates of a largest dissociated index set, clipped to the original window. Every index occurs $`b`$ times. On one clipped set the chord bound $`e^{vy}\le\cosh v+y\sinh v`$ gives a moment at most $`(\cosh v)^{\#\mathrm{sites}}`$ by character orthogonality. Apply Hölder across translates. By convexity of the exponential with weights proportional to $`|c_m|`$, the centered average in (4) consequently has moment at most $`\exp(C v^2/b)`$ for an absolute $`C`$. Since $`A_k\ge\pi^2/24`$ from $`-\ln\cos u\ge u^2/2`$, the lower deviation in (4) at $`a=(1-\eta)a_k`$ proves (1). [Cosine moment proof](how-many-singular-values-of-the-forward-affine-walk-can-be-large.md#exponential-moments-of-a-bounded-approximation)

For the equivalence let $`Y`$ be the number of binary sums and $`J=p^{-1}\sum_h s(h)^2`$ their collision probability. Exponential growth of $`Y`$ forces $`b\gg t`$ by applying Sauer–Shelah to the lexicographically least representatives. Conversely $`0\in T_a`$, so

```math
                \frac1Y\le J\le |kT_a|/p+e^{-2at}.
```

Together with (1) these comparisons preserve the prime-counting quantifiers after adjusting exponents. The all-prime rank bound at $`t\asymp\ln p`$, order at least $`t`$, gives an exponent $`\gg_\eta t(\ln\ln t/\ln t)^3`$ in (1). A uniform positive rate over the eligible multipliers outside the allowed exceptional primes is open. [Binary representatives and rank](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md#one-return-probability-at-exactly-the-word-length) · [All-prime rank bound](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## A nondegenerate fluctuation at the boundary

Normalize the centered sum in (4) by $`\sqrt t`$ instead of $`t`$. Every harmonic with $`p\nmid m`$ has normalized norm $`1/\sqrt2`$ in mean square, since the $`t`$ site frequencies are distinct up to sign at the stated order. The first cosine coefficient dominates the sum of the magnitudes of all later coefficients by an absolute margin. Indeed $`f_k(u)-\pi^2u^2/2`$ on the centered half interval is even and convex, so its first cosine coefficient is nonpositive by the same integration formula. The first coefficient of the periodic quadratic alone is $`-1/2`$. Also

```math
 \sum_{m\ge1}|c_m|= f_k(1/2)-A_k
       \le 2\ln2-\pi^2/24\lt1 .
```

Here $`f_k(1/2)\le f_2(1/2)`$ because $`(-\ln\cos v)/v^2`$ increases on $`(0,\pi/2)`$, by the identity $`(-\ln\cos v)/v^2=\int_0^1(1-u)\sec^2(uv)\,du`$. The reverse triangle inequality now bounds the centered norm below by $`(1-2\ln2+\pi^2/24)/\sqrt2>0`$.

For any fixed harmonic cutoff the normalized centered sum is asymptotically Gaussian at its own variance by the bounded-harmonic moment argument for geometric powers. This also applies to varying bounded coefficients by taking convergent subsequences at fixed cutoff. Briefly, minimal vanishing blocks of a prescribed size and harmonic coefficients have $`O_{C,R,j}(t)`$ placements for cutoff $`R`$ and block size $`j`$. Pair blocks give Wick's moments and the terms with larger blocks contribute $`o(1)`$. The centered terms beyond $`R`$ have norm $`O(1/R)`$, uniformly by the individual norm and absolute coefficient bounds. Hence the same Gaussian approximation applies to the full sum, whose variance stays between two positive absolute constants. The change of grid mean shifts its center by $`O(\sqrt t/p^2)`$. The probability that (4) holds at equality of the threshold parameter is therefore $`1/2+o_C(1)`$, proving (2). [Bounded-harmonic Gaussian moments and the prime-field hypotheses](the-logarithmic-fourier-spectrum-of-binary-power-sums-in-a-prime-cycle.md#gaussian-moments-at-bounded-harmonic-degree)

## Realizing sums above the boundary

Fix $`a>a_k`$ and choose a sufficiently large integer base $`B`$ depending on $`k,a`$. The integer binary sums of $`1,B,\ldots,B^{t-1}`$ are distinct and lie below $`B^t\le\sqrt p`$. Thus $`b=t`$. By the same two-sided moment estimate, outside a fraction $`\exp(-c_{k,a}t)`$ of the residues $`d`$ one has

```math
        \frac1{tk^2}\sum_{i=0}^{t-1} f_k(dB^i/p)\le (a+a_k)/2.
```

For each of these $`d`$, let $`y_i`$ be the centered representative of $`d B^i/p`$ modulo one divided by $`k`$. Choose $`w\in[0,1)`$ whose first $`t`$ base-$`B`$ digits in order are $`\lfloor B\{y_i\}\rfloor`$, with braces denoting fractional part. Then $`\|B^iw-y_i\|\le1/B`$. Round $`pw`$ to the nearest integer $`h`$. At all sites the phase of $`h`$ is within $`e=1/B+B^t/p`$ of $`y_i`$ modulo one. The phase of $`d-(k-1)h`$ is within $`(k-1)e`$ of the same $`y_i`$. All $`|y_i|\le1/(2k)`$. On a fixed neighborhood of that interval $`-\ln|\cos(\pi u)|`$ has bounded derivative. Choose $`B`$ large enough that both average losses increase by less than $`(a-a_k)/2`$ for all sufficiently large primes. Then $`h,d-(k-1)h\in T_a`$. Using $`k-1`$ copies of $`h`$ proves (3).
