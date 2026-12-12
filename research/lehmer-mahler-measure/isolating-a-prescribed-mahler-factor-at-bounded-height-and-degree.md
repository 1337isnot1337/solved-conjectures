# Isolating a prescribed Mahler factor at bounded height and degree

Fix $`1<B<2`$. Let $`P`$ be a prescribed monic irreducible integer polynomial of degree $`d`$ and logarithmic Mahler measure $`0<m=\log M(P)\le\log B`$. There exist two integer polynomials whose gcd has precisely one noncyclotomic factor, the given $`P`$, with multiplicity one. The first polynomial is signed, of degree $`O(d\log(2d))`$. The second has height and degree bounded simultaneously by
```math
 O(1+m\log\log(3d)),\qquad
 O\!\left(d\,\frac{\log^4(2d)}{(\log\log(3d))^3}\right).
```
The implied constants depend only on $`B`$. For each fixed $`0<\eta<\pi/6`$, both polynomials can be signed at the same degrees if $`d`$ is sufficiently large and $`m\log\log d\le\pi/6-\eta`$. More generally, along any sequence with $`m\to0`$, the second height can be taken to be $`\max(1,\lceil(6/\pi+\eta)m\log\log d\rceil)`$ for every fixed $`\eta>0`$ and all sufficiently large $`d`$. The argument applies across reciprocal signatures. A uniform positive lower bound for $`m`$ remains open.

The quantitative step is to remove all divisors of excessive *total* measure in one word collision, then control every remaining divisor through the projections of a single Gaussian transition. We also give a one-collision alternative using fixed independent integer digits. [Finite binary fibers and the scalar feedback estimate](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md).

## Initial signed multiple and conditional collisions

The input has constant term $`\pm1`$, since $`M(P)<2`$. A lattice count shows that words of length $`N\ge d`$ with digits of absolute value at most $`L\ge1`$ have at most
```math
                 e^{Nm}(C L N)^d
```
distinct residues modulo $`P`$, with absolute $`C`$. Here each embedding coordinate of a word value at a root $`\alpha`$ is bounded by $`L N\max(1,|\alpha|^N)`$. The cells of the power-basis lattice add at most $`d\max(1,|\alpha|^N)`$ to these radii, and its covolume is at least $`2^{-d/2}`$. Since $`m\le\log B<\log 2`$, two binary words agree modulo $`P`$ with $`N=O(d\log(2d))`$. Subtract them, strip an initial monomial, and normalize the leading sign. This gives a signed monic unit multiple $`U`$ of degree $`d_0=O(d\log(2d))`$. [Power-basis lattice count](recovering-small-mahler-factors-from-bounded-digit-relations.md#bounding-the-degree-needed-to-isolate-the-reciprocal-factor).

Fix a lower bound $`0<\delta\le m`$ for the positive logarithmic measures of all monic irreducible factors of $`U`$. We use at least the following uniform value
```math
            \delta=c\left(\frac{\log\log(3d)}{\log(2d)}\right)^3
```
for a sufficiently small $`c>0`$. The constant can depend on the fixed ceiling. Indeed every factor has degree at most $`d_0`$, and the finitely many small degrees can be absorbed by reducing $`c`$. A larger verified lower bound, up to the least of the positive factor measures, improves the length estimates below. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401).

For any law of a word $`W`$, write $`Y=W\bmod P`$. Conditional on $`Y`$, draw $`W'`$ independently from its fiber law. If $`P\mid D`$ and $`Z=W\bmod D`$, then
```math
 \Pr(D\mid W-W')
 =\sum_y\frac{\sum_{z\mapsto y}\Pr(Z=z)^2}{\Pr(Y=y)}
 \le |\mathop{\mathrm{supp}}Y|\,\max_z\Pr(Z=z).
```
Only positive-probability $`y`$ enter this sum. The same word pair can therefore avoid many divisors, including powers of irreducible polynomials.

For independent uniform binary words every length-$`N`$ atom modulo a monic unit polynomial of log measure $`s`$ has probability at most $`e^{-NI(s)}`$, where $`I`$ increases concavely from zero to $`\log2`$ and $`I(s)=s-\tfrac23s^2+O(s^3)`$ at zero. Choose $`S_B`$ with $`I(S_B)>\log B`$, and put $`C_B=S_B/\log B`$ and $`\kappa_B=I(S_B)/\log B-1>0`$. Concavity gives $`I(C_B m)\ge (1+\kappa_B)m`$. Test all monic divisors $`D`$ of $`U`$ with $`P\mid D`$ and $`m(D)\ge C_Bm`$. There are at most $`2^{d_0}`$, since $`j+1\le2^j`$ for each multiplicity $`j\ge1`$. The sum of their failure probabilities is at most
```math
             2^{d_0}(C N)^d e^{-N\kappa_B m}.
```
For $`N=O(d\log(2d)/\delta)`$ we can make this less than one. Choose a resulting signed difference $`V_0`$. The actual monic gcd $`F=\gcd(U,V_0)`$ satisfies $`m\le s=m(F)<C_Bm`$, even if many small noncyclotomic factors remain. If the list is empty, $`V_0=U`$ works. [Finite binary fiber estimate](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber).

## One projected feedback law for every divisor

Let $`F`$ be any monic unit polynomial of degree $`n`$ with $`m(F)=s>0`$. Its real stable companion acts on the quotient by its monic strictly contracting factor $`F_-`$, retaining multiplicities. In normalized coordinates its matrix $`A`$ and unit cyclic vector $`v`$ satisfy
```math
 |\det A|=e^{-s},\qquad AA^{\mathsf T}=I-(1-e^{-2s})vv^{\mathsf T}.
```
The scalar feedback construction supplies a probability transition $`y\mapsto Ay+h(2k-L)v`$, $`k\in\{0,\ldots,L\}`$, such that standard Gaussian measure $`\gamma`$ is sent to a measure at most $`(1+\varepsilon)\gamma`$. For $`0<s\le S`$ it gives
```math
 \varepsilon\le C_S(1+h^{-1})\exp\!\left(-\frac{\pi L}{2(e^s-1)}\right),
 \qquad h^2=\frac{\pi e^{-s}(1-e^{-s})}{L}.
```
Use the integer indices $`k\in\{0,\ldots,L\}`$ in reverse chronological order as the coefficients of $`W`$. The constant part of the physical shifts depends only on the length. [Multilevel routing and its measurable kernel](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#several-consecutive-digits).

Write $`r=\deg F_-`$. Start with $`\gamma`$ conditioned on the ball $`B`$ of radius $`\sqrt{2r}`$ about zero. This ball has mass at least one half by Markov's inequality. The resulting law of $`W`$ satisfies, simultaneously for every monic $`D\mid F`$,
```math
  \max_z\Pr(W\bmod D=z)
    \le 2e^r(1+\varepsilon)^N e^{-Nm(D)}.
```
Indeed the canonical quotient from $`\mathbb R[X]/F_-`$ to $`\mathbb R[X]/D_-`$ intertwines multiplication by $`X`$. In normalized coordinates identify the target with the orthogonal complement of the kernel and write $`\Pi`$ for orthogonal projection and $`A_D`$ for the induced map. Then $`|\det A_D|=e^{-m(D)}`$. For any fixed residue modulo $`D`$, the projected translation of the starting point after $`N`$ steps is fixed up to the term $`A_D^N\Pi y_0`$. In fact the translation depends affinely on $`\Pi W(A)v`$, which is determined by this residue since $`D(A_D)=0`$. Consequently terminal points on that event project into one translate of $`A_D^N\Pi B`$. The entire terminal law is at most $`2(1+\varepsilon)^N\gamma`$, and its projection satisfies the same domination by the standard projected Gaussian. In projection dimension $`k`$, the product of the peak Gaussian density and the volume of $`\Pi B`$ is $`r^{k/2}/\Gamma(1+k/2)\le e^r`$. For this last bound integrate the Gaussian on the ball using its density there divided by its peak, which is at least $`e^{-r}`$. This proves the simultaneous estimate. The word law may depend on the full $`F`$, but it is the same for all its divisors.

Return to the actual gcd $`F`$. If $`F/P`$ has only cyclotomic factors we are done. Otherwise choose $`L=O(1+m\log\log(3d))`$ to ensure $`\log(1+\varepsilon)\le\delta/2`$. Indeed $`m\le s<C_Bm\le S_B`$, so the expression for $`\varepsilon`$ is at most $`C\exp(-c_1 L/m)`$ with constants depending only on $`B`$. Each noncyclotomic irreducible $`J\mid F/P`$ gives a divisor $`PJ`$ of log measure at least $`m+\delta`$. The conditional collision bound for this one law, summed over at most $`d_0`$ choices, is at most
```math
          2d_0 e^{d_0}(C L N)^d e^{-N\delta/2}.
```
Take $`N=O(d\log(2d)/\delta)`$ with a sufficiently large constant. The difference $`V_1=W-W'`$ has height at most $`L`$, is divisible by $`P`$, and avoids every $`PJ`$, including $`P^2`$ if present. The choice of $`N`$ in both stages follows from $`\delta^{-1}\ll\log^3(2d)`$ and $`L\ll1+\log\log(3d)`$.

To produce two polynomials, use $`U`$ and $`V_0+X^kV_1`$ with the two blocks disjoint. For each nontorsion root $`z`$ of $`U/P`$, at least one of $`(V_0/P)(z),(V_1/P)(z)`$ is nonzero. If both are nonzero, at most one exponent $`k`$ cancels the sum, since all powers of $`z`$ are distinct. Thus some $`k`$ among $`d_0+1`$ consecutive integers above $`\deg V_0`$ works. The degree is $`O(d\log(2d)/\delta)`$ and the height at most $`L`$. If $`V_0=0`$, the pair $`U,V_1`$ already suffices. This proves the bounds for the prescribed factor.

For the near-one height constant, test divisors in the binary step starting at $`\sigma=m+4m^2+\delta/4`$. Since $`\delta\le m`$, the expansion of $`I`$ gives $`I(\sigma)\ge m+\delta/8`$ for all sufficiently small $`m`$. This gives $`s<\sigma`$ at the same degree bound. An extra factor now implies $`\delta\le s-m<4m^2+\delta/4`$, hence $`s=m+O(m^2)`$. Put $`L=\max(1,\lceil(6/\pi+\eta)m\log\log d\rceil)`$. In the feedback exponent, $`e^s-1=m(1+O(m))`$, and the prefactor is $`O(1+\sqrt{L/m})`$. Its logarithm is $`o(L/m)`$ as $`m\to0`$. Therefore $`\varepsilon\le(\log d)^{-3-c_\eta}`$ for some $`c_\eta>0`$ and large $`d`$, which is less than $`\delta/2`$. For the signed version under $`m\log\log d\le\pi/6-\eta`$, take $`L=1`$ in the same estimate.

## A single pair using fixed independent integer digits

For fixed $`S>0`$ and an integer $`K\ge1`$, put $`a_0=e^{-S}`$, $`b_0^2=2\pi a_0/K`$. Draw the integer $`j\in[-K,K]`$ with probability proportional to $`\exp(-b_0^2j^2/2)`$, independently at each step. This single digit law gives, for every monic unit polynomial of log measure $`s>0`$ and every word length $`N`$,
```math
 \max_z\Pr(W\bmod F=z)\le
 \exp\!\left(-N\min(s,S)\,[1-C_S K e^{-\pi a_0 K}]\right).
```
For $`s\le S`$, set $`a=e^{-s}`$, $`b=b_0/a`$, $`\rho=\sqrt{1-a^2}`$ and $`\Theta_K(u)=\sum_{|j|\le K}e^{-u^2j^2/2}`$. The auxiliary law $`q_j=e^{-b^2j^2/2}/\Theta_K(b)`$ satisfies $`\sum q_j e^{zbj}\le e^{z^2/2}`$. For the untruncated lattice this follows by completing the square and applying Poisson summation, since the periodized Gaussian is maximal at a lattice point. Conditioning on $`|j|\le K`$ can only reduce the expectation of $`\cosh(zbj)`$. The actual digit law is proportional to $`q_j e^{\rho^2 b^2j^2/2}`$. Translate $`Ay`$ by $`a\rho bjv`$. Dividing the one-step mixture density by the standard Gaussian gives at most $`1/(a Z)`$, where $`Z=\Theta_K(b_0)/\Theta_K(b)`$, by the auxiliary exponential-moment bound. After $`N`$ steps evaluate the density at the center of any fixed atom's translated Gaussian to bound its mass by $`Z^{-N}`$. If $`s>S`$, reuse the shifts for $`a_0`$. The scalar input density is at most $`e^{s-S}`$ times its counterpart at $`S`$, so the atom bound at $`S`$ is preserved.

For completeness,
```math
 \log Z=\int_{b_0}^{b_0/a}\frac{\sum_{|j|\le K}(uj)^2e^{-u^2j^2/2}}
                                   {\Theta_K(u)}\,\frac{du}{u}.
```
On this interval $`2\pi^2/u^2`$ and $`(uK)^2/2`$ are both at least $`X=\pi a_0 K`$. For the infinite lattice Poisson summation and differentiation bound the deficit of its normalized second moment from one by $`C_S K e^{-X}`$. Indeed the deficit is $`4x\sum_{j\ge1}j^2e^{-xj^2}/(1+2\sum_{j\ge1}e^{-xj^2})`$ with $`x=2\pi^2/u^2\asymp_S K`$. Truncation removes second moment at most $`C_S\sqrt K e^{-X}`$ after normalization. For $`uK\ge\sqrt2`$, bound the unnormalized tail by $`(2/u)\int_{uK}^\infty t^2 e^{-t^2/2}\,dt`$ and use the infinite normalizing mass at least $`\sqrt{2\pi}/u`$. Since dividing the retained numerator by the smaller truncated normalizer only increases it, the same lower bound holds for the truncated normalized second moment. The remaining bounded $`K`$ are absorbed in $`C_S`$. Integrating proves the claim.

Take $`S=m+\delta`$, bounded above by $`2\log 2`$, or use any fixed larger ceiling with the scalar comparison at $`m+\delta`$. The constants can consequently be absolute. With $`K=O(1+\log(1+m/\delta))`$, the loss at $`m+\delta`$ is at most $`\delta/2`$. Every competitor $`PJ\mid U`$ with $`J`$ noncyclotomic has $`m(PJ)\ge m+\delta`$. The conditional pair estimate and the lattice bound now directly give a single difference of two words of length $`O(d\log(2d)/\delta)`$, each sampled with these fixed independent digits before conditioning. Its height is at most $`2K`$. Its gcd with $`U`$ has noncyclotomic part exactly $`P`$, simple. This version dispenses with the intermediate gcd and the final concatenation.
