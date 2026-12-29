# First passage at individual angular dilations in the five-term prime trace family

For prime $`d\ge7`$ take $`S_d=X^{2d}-X^{d+1}-X^d-X^{d-1}+1`$, of degree $`n=2d`$. Write $`h=\log M(S_d)`$, $`D=\log|\mathrm{disc}(S_d)|/(2n)`$ and $`L=D/(2h)`$. Then $`h`$ tends to a positive constant below the logarithm of the plastic number, $`D=\tfrac12\log d+O(1)`$, and the normalized discriminant defect tends to $`2/\varphi>1`$. For each root $`z_i`$ freeze its radius at $`r_i=\exp(-L|\log|z_i||)`$. Consider the same statistic on actual angular dilations as in the all-signature initial-run theorem, here with $`K=1`$:

```math
 F_1(v)=\frac1{2n}\sum_{j=1}^{16n}\frac{e^{-j/(4n)}}j
 \left(\sum_i r_i^{2j}
       -\left|\sum_i r_i^j e^{2ivj\arg z_i}\right|^2\right).
```

Let $`T_d`$ be the first positive integer $`v`$ with $`F_1(v)<D/3`$. It is finite for all sufficiently large $`d`$ by the angular density theorem, since a positive fraction of this family's roots occur in nonreal off-circle quadruples. [All-signature theorem](an-initial-run-on-the-actual-angular-torus-in-every-reciprocal-signature.md). [Root parametrization and normalized discriminant](the-limiting-discriminant-of-the-five-term-prime-trace-family.md).

* For every fixed $`A>0`$, the relative density of primes $`d`$ for which $`T_d>A D`$ is one.
* There are infinitely many primes $`d`$ with $`T_d\asymp D`$. In particular this occurs whenever $`d-1`$ or $`d+1`$ has an even divisor between $`C\log d`$ and $`C'\log d`$ for sufficiently large fixed $`C`$ and any fixed $`C'\ge C`$.

Thus a fixed upper bound on $`T_d/D`$ fails for the individual frozen rotations, even subject to a normalized discriminant defect bounded away from one and Mahler measure below the plastic number. This family has bounded defect and positive limiting logarithmic measure.

## The sampled Fourier coefficients

Use the two functions $`B(x),\psi(x)`$ and the angular cells $`x_s=2\pi s/d`$ of the root parametrization. The arithmetical initial run already covers $`2v\le L`$. It suffices for the first assertion to consider $`m=2v`$ in $`[c\log d,C_1\log d]`$ with fixed positive constants, so $`\lambda=L/m`$ ranges in a compact subinterval of $`(0,\infty)`$. For $`\ell=mj`$ set $`u=\ell/d`$, let $`k`$ be a closest nonnegative integer to $`u`$, and set $`e=\ell-kd`$. Define the normalized sum $`H_{m,j}=n^{-1}\sum_i r_i^j e^{imj\arg z_i}`$. Uniformly in the stated ranges,

```math
 H_{m,j}
 =\frac1d\sum_{s=0}^{d-1}e^{ie x_s}f_u(x_s)+O(u/d),\qquad
 f_u(x)=e^{-\lambda u B(x)}\cos(u\psi(x)).
```

In fact $`\log|z_{s,\pm}|=\mathrm{Re}(w_{s,\pm})/d`$ and $`\arg z_{s,\pm}=x_s+\mathrm{Im}(w_{s,\pm})/d`$ modulo $`2\pi`$. The error in each of the two logarithmic profiles $`w_{s,\pm}`$ is $`O(1/d)`$. The exponential amplitude is bounded by one and Lipschitz in its nonnegative exponent. The two opposite phases give the cosine.

The variation of $`f_u`$ is $`O(u)`$ because $`B,\psi`$ have bounded variation. For $`0<|e|\le d/2`$, summation by parts on the grid bounds the grid mean by $`O(u/|e|)`$. In particular when $`k=0`$ it is $`O(1/d)`$, since then $`e=ud`$. If $`k\ge1`$ the ordinary integral Fourier coefficient of $`f_u`$ at any integer frequency has absolute value $`O(k^{-1/2})`$, uniformly in $`\lambda`$ in the specified compact subinterval. On the arc $`\cos x\le1/2`$ one has $`B=0`$ and

```math
 \psi''(x)=-
 \frac{1+\cos x(1/2+\cos x)}{2\sin^3\psi(x)} .
```

Its absolute value is bounded below by $`15/32`$ throughout the interior. The second derivative test for oscillatory integrals therefore bounds each exponential with phase $`\pm u\psi(x)+ex`$ by $`O(u^{-1/2})`$, first on closed interior subintervals and then up to the endpoints by taking limits. On the other arc $`B(x)\gg\sqrt{\mathrm{dist}(x,\{\pm\pi/3\})}`$ and integration of the absolute value is $`O_\lambda(u^{-2})`$ for $`u\ge1/2`$. The integral-to-grid error is $`O((u+|e|)/d)`$ by the variation bound for the whole integrand. [Second derivative estimate, Stein, *Harmonic Analysis*, Chapter VIII](https://press.princeton.edu/books/paperback/9780691032160/harmonic-analysis).

## Only finitely many resonances can cause first passage on this scale

Let $`E_m=n\sum_{j\le16n}|H_{m,j}|^2/j`$. The contribution from $`k=0`$ is $`O(\log d/d)`$. For $`k\ge1`$ the range is $`k\le 33m`$ and $`n/j\ll m/k`$. The frequencies in a fixed group use distinct integers $`e\equiv-kd\pmod m`$, with $`|e|\le d/2`$. The squared uniform profile error $`O((u/d)^2)`$ contributes $`O(m^2\log d/d)`$ to the whole bound for $`E_m`$ by the elementary square-sum inequality.

Fix an integer $`K_0\ge2`$ and put $`T=\log^2(2m)`$. For each $`k\ge K_0`$, split at $`|e|=kT`$. In the near range each squared grid mean is $`O(1/k)`$: the integral-to-grid error $`O(kT/d)`$ is smaller than $`k^{-1/2}`$ for this logarithmic range of $`m`$. The number of eligible $`e`$ is $`O(1+kT/m)`$. The total near-range energy is at most

```math
 C\sum_{K_0\le k\le 33m}\frac{m}{k^2}
           \left(1+\frac{kT}{m}\right)
       \ll \frac{m}{K_0}+T\log(2m).
```

For the far range the grid bound $`O(k/|e|)`$ applies. Summing squares along one progression gives $`O(k^2((kT)^{-2}+(mkT)^{-1}))`$ at each $`k`$ before the weight $`O(m/k)`$. The resulting energy is $`O(m\log(2m)/T^2+m/T)=o(m)`$. For the finitely many $`1\le k<K_0`$, fix an integer $`E_0\ge1`$. If none of their frequencies has $`|e|\le E_0`$, the same progression estimate using cutoff $`E_0`$ bounds their total energy by $`O_{K_0}(m/E_0^2+1/E_0)`$. The constants in these bounds can depend on the fixed range for $`m/\log d`$.

Given any $`\epsilon>0`$, first take $`K_0`$ and then $`E_0`$ sufficiently large. If no $`m`$ in the stated range divides any of the finitely many numbers $`kd+e`$ with $`1\le k<K_0`$, $`|e|\le E_0`$, we have $`E_m\le\epsilon\log d`$ for all those $`m`$, for sufficiently large $`d`$. The positive diagonal in $`F_1`$ is at least $`(1/2-o(1))\log d`$: all $`|\log|z_i||\ll1/d`$, so for $`j\le d/(\log d)^2`$ both $`r_i^{2j}`$ and the exponential cutoff are $`1-o(1)`$ uniformly. The negative part is at most $`E_m/2`$. Choosing $`\epsilon`$ small ensures $`F_1(m/2)>D/3`$.

## A divisor window for a fixed linear form in a prime

For fixed integers $`k\ge1,e`$ and constants $`0<c<C`$, a relative proportion $`o(1)`$ of primes $`d\in[X,2X]`$ have a divisor of $`kd+e`$ in $`[c\log X,C\log X]`$. For $`e=0`$ such a divisor would divide $`k`$ once $`d>C\log X`$. The proof for $`e\ne0`$ uses only the prime number theorem in progressions of logarithmic modulus. In the special case of a shifted prime, Ford's divisor-interval theorem gives a more precise estimate. [Ford's estimate, Theorem 1.3 in Koukoulopoulos](https://arxiv.org/abs/0905.0163).

Write $`y=C\log X`$, $`U=\log\log y`$ and let $`\omega_{\le y}`$ count distinct prime divisors up to $`y`$. For a uniform prime $`d\in[X,2X]`$, its value on $`kd+e`$ is $`(1+o(1))U`$ in probability. Indeed for $`q\le y`$ prime with $`q\nmid ke`$ the divisibility probability is $`1/(q-1)`$ up to a uniform error smaller than any prescribed negative power of $`\log X`$. The same holds for the two-prime probabilities with the product of the two local factors, by Siegel–Walfisz. Hence the mean is $`U+O(1)`$ and the variance $`O(U)`$. Primes dividing $`ke`$ affect the count by $`O_{k,e}(1)`$.

Among the prospective divisors $`m\in[c\log X,C\log X]`$ the ones with $`\omega(m)<0.8U`$ have total weight $`\sum 1/\varphi(m)=o(1)`$. The Turán–Kubilius inequality makes their unweighted fraction $`o(1)`$. Weighted Cauchy–Schwarz gives the same conclusion since the mean square of $`m/\varphi(m)`$ is bounded: expand its Euler product on squarefree divisors and use the convergence of $`\prod_q(1+(((1-1/q)^{-2}-1)/q))`$. For the other candidates the sum of the weights is $`O(1)`$ by the same bound.

For a fixed $`m`$, divisibility $`m\mid kd+e`$ either is impossible for large primes $`d`$, or picks out one reduced class modulo $`m/\gcd(m,k)`$. Its probability is $`O_k(1/\varphi(m))`$ uniformly. Within this class, the count of primes $`q\le y`$, $`q\nmid mke`$ dividing the cofactor $`(kd+e)/m`$ still has mean $`(1+o(1))U`$ and variance $`O(U)`$ uniformly in $`m`$. Apply the same one- and two-prime comparisons, now in moduli at most $`y^3`$, dividing by the mass of the conditioning class. The omitted reciprocals at primes dividing $`m`$ sum to $`o(U)`$: below $`(\log y)^2`$ use Mertens' estimate, and above it use $`\omega(m)\le\log y/\log2`$. Thus the probability that some nonexceptional dividing $`m`$ has cofactor count below $`0.8U`$ is $`O_k(1/U)\sum_m1/\varphi(m)=o(1)`$. Otherwise that divisor contributes at least $`0.8U`$ prime factors and its cofactor another $`0.8U`$ disjoint ones. This contradicts the typical upper bound $`1.4U`$ for the whole linear form. Taking a finite union proves the required absence of resonances; summing dyadic intervals gives the asserted relative prime density.

## Resonant primes with first passage on the discriminant scale

Conversely let an even integer $`m\mid d-1`$ or $`m\mid d+1`$ satisfy $`m\ge C\log d`$, and use just $`j=(d\pm1)/m`$ with the appropriate sign. The same grid formula has $`e=\pm1`$, $`u=1+O(1/d)`$ and $`\lambda=L/m\ll1/C`$. Its normalized sum differs by $`O(1/C+1/d)`$ from

```math
 I=\frac1{2\pi}\int_0^{2\pi}\cos x
                    \min(1,1/2+\cos x)\,dx >1/4.
```

In fact the coefficient of $`1/2+\cos x`$ is $`1/2`$, and clipping removes at most $`1/6`$, since the clipped arc has relative length $`1/3`$ and the excess is at most $`1/2`$. The imaginary part vanishes by symmetry. For large fixed $`C`$ the normalized sum has absolute value at least $`1/5`$. Its single weighted square in $`F_1(m/2)`$ costs at least $`c_0 m`$ with an absolute $`c_0>0`$. The entire positive diagonal is at most $`\tfrac12\log d+O(1)`$. Thus the indicated dilation crosses the threshold for sufficiently large $`C`$. Choose primes $`d\equiv1\pmod{2b}`$ in $`[\exp(b/A_0),2\exp(b/A_0)]`$ with $`b`$ tending to infinity and a sufficiently large fixed $`A_0`$. Siegel–Walfisz guarantees their existence, and $`m=2b`$ has the required size. The initial-run theorem gives $`T_d\gg D`$ because $`h`$ has a positive finite limit. This proves the second assertion.
