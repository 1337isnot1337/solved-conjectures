# Averaging reflected counts over prime cycle lengths

Let $`H`$ be a monic irreducible integer polynomial of degree $`d\ge2`$, with nonzero roots and logarithmic Mahler measure $`m=\log M(H)>0`$. At a prime length $`\ell`$, write $`R_\ell=|\mathop{\mathrm{Res}}(H,\Phi_\ell)|`$. The number of primes for which
```math
                 \log R_\ell<\tfrac12(\ell-1)m
```
is $`O(d+d/[m\log(2d)])`$, with an absolute effectively computable constant. In particular it is $`O(d\log^2(2d)/(\log\log(3d))^3)`$. For reciprocal $`H`$ and odd $`\ell`$, $`R_\ell`$ is the square of the maximal reflected count of the canonical zero-sum coloring problem, allowing all alphabet sizes. If alphabets must be coprime to $`\ell`$, this interpretation holds whenever $`\ell\nmid H(1)`$. [Reflection counts](reflection-sections-of-cyclic-signed-coloring-tensors.md). [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401).

For any nonconstant monic integer polynomial $`F\ne X^{\deg F}`$, of degree $`D`$, with $`F(1)\ne0`$, the length $`k`$ of an initial sequence of equal absolute cyclic resultants satisfies
```math
 \left|\mathop{\mathrm{Res}}(F,X^j-1)\right|=|F(1)|\quad(1\le j\le k)
 \quad\Longrightarrow\quad
 k\ll D\frac{\log^3(2D)}{(\log\log(3D))^3}.
```
Stewart's 2012 Corollary 2 gives an upper bound here with a fourth power of $`\log(2D)`$. His proof and Silverman's earlier work use separation of primitive roots of unity. Stewart's sequel bounds the exceptions to relative exponential growth over *all* indices and gives an effective polynomial cutoff. We use that cutoff and a truncated exponential moment over *prime* indices. [Stewart, Theorem 2 and Corollary 2](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa155-4-05.pdf). [Stewart, sequel, Theorems 1.1–1.2](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf). [Silverman, exceptional units and Mahler measure](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-26/issue-3/Small-Salem-Numbers-Exceptional-Units-and-Lehmers-Conjecture/10.1216/rmjm/1181072040.full).

There are also irreducible signed Salem polynomials strictly below the plastic number whose prime-length sections consist entirely of the zero coloring on any prescribed finite initial interval. Another sequence has exactly Lehmer's zero-sum coloring operator on every cycle in the interval, including composite lengths. These constructions are given below.

## A uniform estimate on a dyadic interval of primes

Let $`\mathcal P_X`$ be the primes in $`[X,2X)`$, $`X\ge3`$. For $`0<|z|\le1`$, define $`b_\ell(z)=\max(0,-\log|\Phi_\ell(z)|)`$, allowing infinity at a zero. For each fixed $`A>0`$ there are absolute constants depending only on $`A`$, $`c_A>0`$ and $`C_A`$, such that
```math
 \frac1{|\mathcal P_X|}\sum_{\ell\in\mathcal P_X}
 \exp\!\left(c_A\min\big\{b_\ell(z),A\log(2X)\big\}\right)\le C_A.
```
Write $`z=|z|\exp(2\pi i\theta)`$. If $`|\Phi_\ell(z)|<t`$ for sufficiently small $`t>0`$, then $`|z^\ell-1|\le2t`$. The principal logarithm $`w=\log(z^\ell)`$ satisfies $`|w|\le3t`$, so the angular distance from $`\theta`$ to some $`j/\ell`$ on the circle is at most $`Ct/\ell`$. This fraction is nonzero modulo one. Indeed otherwise $`z=\exp(w/\ell)`$, and $`|(e^w-1)/(e^{w/\ell}-1)|\ge\ell/4`$, by the power series at zero, including its limit at $`w=0`$. Since $`\ell`$ is prime, the fraction has denominator $`\ell`$. Distinct such fractions from $`\mathcal P_X`$ have circle distance at least $`1/(4X^2)`$. Consequently at most $`1+CXt`$ primes in the interval can satisfy the test.

We also need an estimate at less extreme distances. Uniformly for $`(\log X)^{-2}\le t\le t_0`$, with $`t_0>0`$ a sufficiently small constant,
```math
 \frac{\#\{\ell\in\mathcal P_X:|\Phi_\ell(z)|\lt t\}}{|\mathcal P_X|}
                  \ll t^{1/4}.
```
Here and below bounded $`X`$ are absorbed by changing absolute constants. Put $`T=\log X`$. For each integer $`1\le h\le T^4`$ approximate $`h\theta`$ by a reduced $`a_h/q_h`$, where $`q_h\le X/T^{40}`$ and $`|h\theta-a_h/q_h|\le 2T^{40}/(q_hX)`$, by Dirichlet approximation with denominator cutoff $`\lfloor X/T^{40}\rfloor`$. The approximation is also within $`q_h^{-2}`$. If all these denominators exceed $`T^{40}`$, Vaughan's estimate for a logarithmically weighted prime sum, uniformly up to $`y\in[X,2X]`$, gives
```math
 \left|\sum_{p\le y}(\log p)e^{2\pi i h\theta p}\right|
 \ll T^4\left(Xq_h^{-1/2}+X^{4/5}+\sqrt{Xq_h}\right)\ll XT^{-15}.
```
Partial summation and $`|\mathcal P_X|\asymp X/T`$ bound the normalized unweighted prime sums by $`O(T^{-15})`$. Erdős–Turán's discrepancy inequality with cutoff $`\lfloor T^4\rfloor`$ now bounds the fraction with $`\|\ell\theta\|\le Ct`$ by $`O(t+T^{-3})`$, enough in this range. [Vinogradov–Vaughan and Erdős–Turán bounds, Lemmas 3.13 and 3.17](https://doi.org/10.1112/plms.12520).

Otherwise $`\theta=a/q+\beta`$ with $`(a,q)=1`$, $`q\le T^{44}`$ and $`B=|\beta|X\le 2T^{40}`$, by dividing one of the approximations by $`h`$ and reducing the fraction. Every tested prime is coprime to $`q`$ once $`X`$ is large. For a fixed reduced residue $`r\bmod q`$, the points $`u\in[X,2X]`$ satisfying $`\|ar/q+\beta u\|\le Ct`$ form $`O(1+B)`$ intervals. On intervals of length $`v\ge\sqrt X`$, Brun–Titchmarsh bounds the count of primes in the class by $`O(v/(\varphi(q)\log X))`$. All shorter intervals over all classes together contain at most $`O(q(1+B)(1+\sqrt X))`$ integers, which contributes $`O(T^{-3})`$ to the normalized count. [Montgomery–Vaughan, the Brun–Titchmarsh bound](https://doi.org/10.1112/S0025579300004708).

If $`B\ge\sqrt t`$, the admissible continuous length in any class is $`O(Xt(1+B^{-1}))=O(X\sqrt t)`$. If $`B<\sqrt t`$ and $`q>1`$, a contributing class has $`\|ar/q\|\le C'\sqrt t`$, which requires $`q\gg t^{-1/2}`$. Inclusion-exclusion for integers coprime to $`q`$ bounds the fraction of such classes by $`O(\sqrt t+2^{\omega(q)}/\varphi(q))=O(t^{1/4})`$. The elementary bound $`2^{\omega(q)}/\varphi(q)\ll q^{-1/2}`$ follows by multiplying the prime-power factors, since $`2\sqrt p/(p-1)\le1`$ for $`p\ge7`$. Finally if $`q=1`$ and $`B<\sqrt t`$, the only possible nearest integer to $`\ell\theta`$, after subtracting $`a\ell`$, is zero. The nonzero-fraction test excludes this case. These bounds prove the claimed fraction estimate.

To integrate the tail, for $`u\le2\log T`$ the fraction with $`b_\ell(z)>u`$ is $`O(e^{-u/4})`$, increasing the constant for bounded $`u`$. For $`2\log T\le u\le A\log(2X)`$ the primitive-fraction spacing gives $`O((T/X)+Te^{-u})`$. Integrating these estimates against $`c_A e^{c_Au}\,du`$, with $`0<c_A<\min(1/4,1/(2A))`$, proves the exponential moment.

## How many primes lose half the expected logarithm?

For each root $`\alpha`$ of $`H`$, use $`z=\alpha`$ when $`|\alpha|\le1`$ and $`z=\alpha^{-1}`$ otherwise, counting multiplicity. The reciprocity of $`\Phi_\ell`$ gives the exact identity
```math
       \log R_\ell=(\ell-1)m+\sum_z\log|\Phi_\ell(z)|.
```
By Stewart's Theorem 1.1 in the sequel cited above, every prime that loses at least half the expected logarithm is at most $`C d^4`$, uniformly in $`H`$. For $`d\le\ell\le Cd^4`$ remove those primes for which some $`b_\ell(z)>12\log(2\ell)+C_0`$, where $`C_0`$ is a sufficiently large absolute constant. At most one prime is removed per folded root: the associated fractions are within $`O(e^{-C_0}\ell^{-13})`$ of its angle, while distinct denominators up to $`Cd^4`$ give separation at least $`C^{-2}d^{-8}`$. The reciprocity of $`H`$, when present, reduces the number of distinct tests to $`d/2`$, since inverse pairs have equal folded absolute cyclotomic values.

On a dyadic interval starting at $`X\ge d`$, every unremoved deficient prime at most $`Cd^4`$ now has
```math
  \sum_z\min\{b_\ell(z),\,A\log(2X)\}\ \ge\ \tfrac12(X-1)m
```
for a fixed absolute $`A`$ chosen to dominate the removal threshold throughout the interval. Jensen's inequality gives $`\exp(c_A\sum_z v_z/d)\le d^{-1}\sum_z e^{c_Av_z}`$ for the truncated summands $`v_z`$. The exponential moment and Markov's inequality therefore bound the number of these primes by $`C|\mathcal P_X|\exp(-c mX/d)`$. Sum over $`X=2^j d`$. Since $`|\mathcal P_X|\ll X/\log(2d)`$ and $`\sum_{j\ge0}2^j d\,\exp(-c m2^j)\ll d/m`$, the total is $`O(d/[m\log(2d)])`$. Adding the removed primes and those below $`d`$ proves the global count.

For a finite detection bound the same local moment argument needs no theorem on logarithmic forms. Discard for each folded root its worst prime in $`\mathcal P_X`$. All its remaining values of $`b_\ell(z)`$ are at most $`\log(CX)`$ by primitive-fraction spacing. Thus as soon as $`X\ge C\max\{d\log(2d),d/m\}`$, at least half of the primes in $`[X,2X)`$ have $`\log R_\ell\ge(\ell-1)m/2`$. If the prescribed coloring uses any signed multiples of a reciprocal $`H`$, its kernels contain the canonical kernel, even at primes where the other factors survive. For $`m\le1`$, excluding the primes dividing $`H(1)`$ costs at most $`O((d+m)/\log X)`$ in the interval, since $`|H(1)|\le 2^d e^m`$. Increasing $`C`$ leaves a positive proportion of prime lengths with the stated lower bound at admissible alphabets.

If all the first $`k`$ absolute cyclic resultants of $`F`$ coincide and $`F(1)\ne0`$, factorization of $`X^j-1`$ over its cyclotomic divisors shows by induction that $`|\mathop{\mathrm{Res}}(F,\Phi_j)|=1`$ for $`2\le j\le k`$. Every irreducible factor of positive measure inherits these unit resultants. For such a factor of degree at least two, apply the finite detection bound and Dobrowolski’s theorem. For a linear factor of positive measure, $`X-a`$ with $`|a|\ge2`$, one has $`\Phi_3(a)\ge3`$. The resulting upper bound on $`k`$ is the claimed $`O(D\log^3(2D)/(\log\log(3D))^3)`$. If all factors have measure one, Kronecker gives at least one cyclotomic factor other than $`X-1`$ by the hypotheses. For its order $`n`$, $`\varphi(n)\le D`$ implies $`n\ll D\log\log(3D)`$ by the classical lower bound for Euler's totient. Its $`n`$-th cyclic resultant vanishes.

## Excluding specified prime divisors on the same lengths

Suppose $`H=X^e Q(X+X^{-1})`$ is reciprocal of degree $`2e`$, and write $`n_\ell=\sqrt{R_\ell}`$ for odd prime lengths. Fix a rational prime $`p`$. When $`\ell\ne p`$ and $`p\mid n_\ell`$, $`Q\bmod p`$ has an irreducible factor with a root $`t=z+z^{-1}`$, where $`z`$ has exact order $`\ell`$. If this factor has degree $`f`$, then $`z^{p^f}`$ solves the same quadratic over $`\mathbb F_p(t)`$ as $`z`$, so $`p^f\equiv\pm1\bmod\ell`$. In particular $`f\log p\ge\log(\ell-1)`$. One irreducible factor of $`Q\bmod p`$ cannot serve two different lengths, since both lifts of $`t`$ have the same order and Frobenius preserves it. This works also at primes dividing the discriminant of $`Q`$. Thus the sum of the degrees assigned to all such lengths for a fixed $`p`$ is at most $`e`$. [Prime-order test in the reflected quotient](reflection-sections-of-cyclic-signed-coloring-tensors.md#counting-both-reflection-sections).

For any finite set of rational primes $`S`$, the number of prime lengths $`\ell\in[X,2X)`$ for which some $`p\in S`$ divides $`n_\ell`$ is at most
```math
        \frac{e+1}{\log(X-1)}\sum_{p\in S}\log p .
```
The first $`e`$ accounts for $`\ell\ne p`$, and the last unit allows $`\ell=p`$. In particular Chebyshev's bound $`\sum_{p\le Y}\log p\ll Y`$ shows that only $`O(eY/\log X)`$ lengths can see any prime up to $`Y`$. Combine this with the finite detection estimate. For $`X\ge C\max\{d\log(2d),d/m\}`$, a positive absolute fraction of prime lengths satisfy both
```math
             \log n_\ell\ge(\ell-1)m/4,\qquad
             p>cX/e\quad\text{for every prime }p\mid n_\ell ,
```
with absolute $`c>0`$. For bounded $`m`$ one can also exclude $`\ell\mid H(1)`$ as above, so the whole order can be recovered at an alphabet coprime to the cycle length.

## Short prime windows with no nonzero coloring

Let $`f=X^3-X-1`$, let $`\vartheta>1`$ be its real root, and set
```math
 f^*(X)=1-X^2-X^3,\qquad
 P_n(X)=\frac{X^n f(X)-f^*(X)}{X-1}.
```
These are the Coxeter polynomials $`E_{n+2}`$. For $`n\ge8`$, their noncyclotomic factor is Salem and their cyclotomic factor depends only on $`n+2\bmod360`$. In particular $`P_n`$ itself is irreducible Salem for $`n\equiv8\bmod360`$, since $`P_8`$ is Lehmer's polynomial. The coefficients of $`P_n`$ are in $`\{-1,0,1\}`$ for $`n\ge8`$, by division in the displayed formula. Its exterior root is below $`\vartheta`$ and tends to $`\vartheta`$: at $`\vartheta`$ the numerator equals $`-f^*(\vartheta)>0`$, while at each fixed $`1<x<\vartheta`$ it is negative for large $`n`$. Thus these are genuine reciprocal irreducibles with subplastic measure. [Gross, Hironaka and McMullen, Theorem 1.1 and Corollary 1.2](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf).

Fix $`Y\ge7`$. Take $`n\equiv8\bmod360`$ and $`n\equiv1\bmod\ell`$ for every prime $`5<\ell\le Y`$. For such $`\ell`$ and a primitive $`\ell`$-th root $`\zeta`$, evaluation gives
```math
                 P_n(\zeta)=P_1(\zeta)=(1+\zeta)(1+\zeta+\zeta^2).
```
Both factors are units, by taking norms of the ratios $`(1-\zeta^2)/(1-\zeta)`$ and $`(1-\zeta^3)/(1-\zeta)`$. At length three use $`n\equiv2\bmod3`$ and $`P_2=\Phi_5`$. At length five use $`n\equiv3\bmod5`$ and $`P_3=(X+1)(X^4+1)`$. At length two $`P_n(-1)=1`$. Thus convolution by $`P_n`$ on the augmented prime cycle admits only the zero coloring at **every** prime length up to $`Y`$, over every modulus. Indeed the additive module for that kernel is $`\mathbb Z[\zeta]/(P_n(\zeta))=0`$. The Chinese remainder theorem permits such $`n`$ in $`[360T,720T]`$ with $`T=\prod_{5<\ell\le Y}\ell`$. The prime number theorem gives $`\log(n+2)=(1+o(1))Y`$.

There is a second obstruction covering all lengths and all fractions of colorings. Put $`n=8+\mathop{\mathrm{lcm}}(360,1,\ldots,\lfloor Y\rfloor)`$. For every $`2\le j\le Y`$ the difference
```math
        P_n-P_8=X^8 f(X)\frac{X^{n-8}-1}{X-1}
```
is divisible by $`1+\cdots+X^{j-1}`$. Consequently the two convolution operators agree on every zero-sum coloring at length $`j`$, over every modulus. Their symmetric and antisymmetric kernels agree as sets. Again $`\log\deg P_n=(1+o(1))Y`$, but $`M(P_n)\to\vartheta>M(P_8)`$. Thus even the full operators on this growing window cannot determine the asymptotic rate uniformly in the degree. The question of a uniform positive Mahler gap remains open.

[Exact Coxeter, augmented-cycle and Frobenius checks](verify_prime_cycle_averaging.gp).
