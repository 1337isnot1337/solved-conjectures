# The critical delay mass in growing Salem degree

Fix $`0<\rho<1/6`$, and put
```math
 f(T)=T^3-T-1,\qquad f^*(T)=T^3 f(1/T),\qquad G_j(T)=T^j f(T)-f^*(T).
```
For $`j\ge8`$ write $`G_j=C_jP_j`$ where $`C_j`$ is the cyclotomic part, including $`T-1`$, and $`P_j`$ the minimal polynomial of the Salem root $`\alpha_j`$. Write $`d=\deg P_j`$, $`H=\ln\alpha_j`$, and $`\theta`$ for the plastic number, the real root of $`f`$. The Coxeter polynomial of index $`j+2`$ is $`G_j/(T-1)`$. Its factor classification gives $`d=j+O(1)`$ and $`C_j`$ from a fixed list of squarefree polynomials depending only on $`j\bmod360`$. Their roots have orders dividing 360. Also $`\alpha_j\to\theta`$ from below. [Gross, Hironaka and McMullen, Theorem 1.1 and Corollaries 1.2–1.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=2)

At any prime reduction $`x`$ of $`\alpha_j`$ call $`h\ne0`$ inside when $`\|h/p\|\le\rho`$. Consecutive exits on the orbit $`h\mapsto xh`$ delimit gaps. Let $`G`$ be the length of the gap containing a uniform nonzero field element, assigning the beginning exit to that gap. Put $`L=\lfloor\ln p/H\rfloor`$. For each fixed $`j`$ the real Abel coefficient $`\mathcal A_j`$ exists with both normalizations
```math
 \mathcal A_j
  =\lim_{p\to\infty} \frac{2\mathbb E e^{HG}}{L^2}
  =\lim_{s\uparrow H}(H-s)^2\lim_{p\to\infty}\mathbb E e^{sG}.           \tag{1}
```
The prime limits run over reducing primes and are uniform in the choice of root for this fixed source. In this order of limits,
```math
 \ln\mathcal A_j=-\tfrac12 d\ln d
          +d\big[1+\ln(\rho\sqrt\pi\,\theta)\big]+O_\rho(\ln d).         \tag{2}
```
Thus the coefficient of the divergent moment can lose a factor of order $`\exp[-(d/2)\ln d+O_\rho(d)]`$ on actual irreducible Salem inputs at one fixed opening. Their critical parameters tend to $`\ln\theta>0`$. The calculation gives no sequence of Mahler measures tending to one. The common opening is also a valid one for testing binary growth: at any fixed $`\rho<1/4`$ the compact Fourier lower test and the dissociated cosine upper test apply. [Collision mass in a fixed arc](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md) · [Time-delay identity and binary-width criterion](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#the-exponential-moment-needed-at-the-binary-width)

## All periodic contributions at the common opening

Fix $`j`$, put $`P=P_j,C=C_j`$, let $`J=360`$ and write $`S`$ for the forward shift on $`J`$-periodic real sequences. Define $`V_C=\ker C(S)`$ there and $`\Lambda_C=V_C\cap\mathbb Z^J`$. The neutral conjugates of $`\alpha=\alpha_j`$ are $`\omega_1,\bar\omega_1,\ldots,\omega_m,\bar\omega_m`$ with $`m=(d-2)/2`$. Their arguments, together with one in turns, are rationally independent. Indeed, if a product of powers of the chosen $`\omega_i`$ is a root of unity, conjugate one chosen factor to $`\alpha`$. Only its reciprocal could go to $`\alpha^{-1}`$ and the reciprocal was omitted. All other factors still have absolute value one, forcing that exponent to vanish. Consequently the neutral orbit is dense and equidistributed on the full torus on each residue class modulo $`J`$.

For a $`t`$-site surviving segment take its centered phases $`v_i`$. Every complete $`G_j`$ recurrence sum is integral with absolute value at most $`6\rho<1`$. Thus the sequence of integer carries $`P(S)v`$ obeys $`C`$, as long as the windows fit. For $`t\ge d+\deg C`$ it is the restriction of a unique $`c\in\Lambda_C`$, since $`C`$ divides $`T^J-1`$ and is monic with unit constant term. For $`t\ge d+J`$ there are only finitely many possible $`c`$ at fixed $`j`$, since $`\|c\|_\infty\le\rho\|P\|_1`$. Set $`b=P(S)^{-1}c`$ in $`V_C`$, where the inverse exists because $`P,C`$ are coprime. Subtracting $`b`$ leaves a real homogeneous $`P`$ trajectory. Distinct carry sequences give disjoint sets of starts at those widths.

The finite-field count for a given $`c`$ uses a translate of the trace-dual lattice $`I^\vee`$, where $`I=\ker(\mathbb Z[\alpha]\to\mathbb F_p)`$. Specifically the phases have the form $`b_i+\mathop{\mathrm{Tr}}(\xi\alpha^i)`$. To realize the translate, choose a real trace functional whose first $`d`$ values cancel $`b_i`$. Its resulting phase sequence is integral by its integer carries. Adding $`I^\vee`$ gives exactly all initial field characters modulo one, and the first $`d`$ centered phases select a unique representative on a surviving segment. Scale the expanding coordinate of $`\xi`$ by $`\alpha^{t-1}`$. The lattice covolume is $`D_0e^{(t-1)H}/p`$ for $`D_0=2^{-m}/\sqrt{|\mathrm{disc}\,P|}`$. Its separation and covering radius are comparable to $`(e^{tH}/p)^{1/d}`$ with fixed-source constants. This follows from the nonzero ideal norm bound and Minkowski's second theorem. [Trace lattice and its covering radius](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#the-exponential-rate-at-a-fixed-algebraic-unit)

Write $`U_i(z)=2\Re\sum_{k=1}^m z_k\omega_k^i`$. Along $`t\to\infty`$ with $`t-1\equiv r\pmod J`$ and $`\omega^{t-1}\to w`$, the scaled survivor body for this carry sequence has limiting constraints on $`(a,z,e)\in\mathbb R\times\mathbb C^m\times\mathbb R`$,
```math
 |a\alpha^{-i}+U_i(z)+b_i|\le\rho,\qquad
 |e\alpha^{-i}+U_{-i}(wz)+b_{r-i}|\le\rho\qquad(i\ge0).                 \tag{3}
```
Call this body $`B_b(w,r)`$. The middle sites imply $`2\sum_k|z_k|+\|b\|_\infty\le\rho`$, by density on each residue class. This inequality already follows by taking limits in the left constraints. To justify volume convergence, invert the Vandermonde matrix on the first and last $`d`$ sites to bound all scaled coordinates at fixed $`j,b`$. In the middle after discarding $`K`$ sites from both ends the real-place terms are $`O_{j,b}(\alpha^{-K})`$. The maximal absolute finite trace therefore converges uniformly on bounded sets to the maximum of the two suprema in (3), by first keeping $`K`$ fixed and then sending it to infinity. When $`\|b\|_\infty<\rho`$, zero is strictly interior and these convex sets converge in volume. When $`\|b\|_\infty\ge\rho`$, the limiting feasible set is empty or has $`z=0`$ and hence has measure zero. These arguments give continuous limiting volumes in $`w`$, also for the degenerate case. Counts on translates of a lattice of vanishing mesh have the same volume limit after multiplication by the covolume: Voronoi cells squeeze the set between its outer and inner parallel neighborhoods. For a limiting body of measure zero the outer neighborhoods suffice.

It follows that the field survivor fraction at $`t\to\infty`$, $`\ln p-tH\to\infty`$ equals $`e^{-tH}`$ times
```math
 a_j(\omega^{t-1},(t-1)\bmod J)+o_j(1),\qquad
 a_j(w,r)=\frac{\alpha}{D_0}\sum_{c\in\Lambda_C}\mathrm{vol}\,B_{P(S)^{-1}c}(w,r).
```
Only $`\|b\|_\infty<\rho`$ contributes positive volume, so all contributing templates satisfy the carry bound. Removing the zero start costs $`o(e^{-tH})`$ in this range. Let $`\bar a_j`$ denote the mean of $`a_j`$ over the torus and the $`J`$ residues. The maximum gap is $`L+O_j(1)`$: the central template supplies a nonzero start at $`L-O_j(1)`$, and all finitely many bounded bodies together have $`O_j(1)`$ starts at $`L`$ by lattice separation. A whole surviving nonzero cycle would give an actual periodic phase sequence annihilated by $`G_j`$, hence by $`C`$ since $`P`$ has no roots of unity. Its period divides $`J`$, which requires $`x^J=1`$ and excludes only finitely many reducing primes by the norm of $`\alpha^J-1`$. Every additional site in a run then provides another distinct start at width $`L`$.

The gap-count identity expresses the moment as a sum of survivor fractions, with weights $`2e^{st}[t(\cosh s-1)+\sinh s]`$ for $`t\ge1`$ and boundary term $`e^s`$. The survivor fraction is $`O_j(e^{-Ht})`$ uniformly through the cutoff, by the lattice packing estimate. At $`s=H`$ any fixed terminal or initial strip contributes $`o_j(L^2)`$, and the normalized remaining sum averages the continuous function $`a_j`$. In the subcritical limit at fixed $`s<H`$ near $`H`$, each fixed-width survivor fraction has a prime limit: on the first $`d`$ phases all fixed nonzero Fourier characters have zero mean eventually, since nonzero native values of degree below $`d`$ have nonzero integral norm. Subsequent phases are determined modulo one by the recurrence and all single-site boundary sets have Haar measure zero. The exponential upper bound permits passage to the limit in the sum. As $`s\uparrow H`$, Abel averaging of $`t e^{(s-H)t}`$ gives the same mean $`\bar a_j`$. In both averages this follows first for characters, by summation by parts, and then by uniform approximation. Thus (1) equals $`(2\cosh H-2)\bar a_j`$. [Exact gap summation](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#the-leading-coefficient-of-the-exponential-moment)

## The volume in growing dimension

Define
```math
 A_j=4\rho^d\pi^m\alpha\sqrt{|\mathrm{disc}\,P|}/(d-2)! .
```
For a template with $`r_b=\rho-\|b\|_\infty>0`$, the neutral coordinates belong to the complex ball $`2\sum|z_i|\le r_b`$. Its volume is $`(2\pi)^m(r_b/2)^{2m}/(2m)!`$ by polar integration. Given $`z`$, each real coordinate lies in an interval of length at most $`2\rho`$, by its index-zero constraint. Thus the volume contribution, including $`\alpha/D_0`$, is at most $`A_j(r_b/\rho)^{d-2}`$.

Along each residue class of $`j\bmod360`$, the space $`V_C`$ and its integer lattice are fixed. The operator $`P_j(S)/j`$ on that space converges to an invertible operator $`B`$ whose eigenvalues at $`C(\zeta)=0`$ are $`\zeta^{j-1}f(\zeta)/C'(\zeta)`$. This follows by evaluating $`G_j'(\zeta)/C'(\zeta)`$. In particular $`d\|P_j(S)^{-1}c\|_\infty\to\|B^{-1}c\|_\infty`$ for each fixed $`c`$, and the volume ratios are bounded above by $`\exp(-c_\rho\|c\|_\infty)`$ uniformly for large $`j`$, using the bounded operator norm of $`P_j(S)/j`$ on this fixed space.

For each fixed $`c`$ that upper volume bound is asymptotically attained, uniformly in $`w,r`$. Indeed $`\|b\|_\infty=O_c(1/d)`$. Sample $`z`$ uniformly from the indicated complex ball. Its normalized radial coordinates $`2|z_i|/r_b`$ and the remaining slack have the Dirichlet distribution with parameters $`(2,\ldots,2,1)`$ by polar integration. With probability tending to one the unnormalized slack exceeds $`r_b/d^2`$ and $`\max |z_i|=O(\rho\ln d/d)`$, by the beta marginals and a union bound. Conditional on the radii the angles are independent uniform. Hoeffding's inequality shows that all the first $`K`$ neutral traces on both sides of (3) have magnitude at most $`\rho d^{-1/4}`$ with probability tending to one, for $`K=\lceil C\ln d\rceil`$. Indeed $`\sum |z_i|^2=O(\rho^2\ln d/d)`$ and only $`2K`$ traces are tested, uniformly over the terminal rotation. Choose $`C`$ so large that $`\alpha^{-K}\le d^{-3}`$ throughout the family for large $`j`$. Both real coordinates may now range independently through $`[-(1-3d^{-1/4})\rho,(1-3d^{-1/4})\rho]`$. The initial controls handle the first $`K`$ sites and the radial slack pays the two real tails at later indices of their respective one-sided tests. This proves the matching volume ratio. Dominated convergence over the fixed integer lattice gives
```math
 \frac{\mathcal A_j}{(2\cosh H-2)A_j}\longrightarrow
    \sum_{c\in\Lambda_C}\exp[-\|B^{-1}c\|_\infty/\rho]                  \tag{4}
```
on each such class. In particular the other periodic contributions have bounded total effect on the ratio. For $`30\mid j`$ one has $`C=T-1`$ and the templates are constants with $`P_j(1)=7-j`$. Then (4) reduces to $`\coth(1/(2\rho))`$, also along the whole subsequence $`30\mid j`$.

## The discriminant in the coefficient

There are $`j+1`$ roots of $`G_j`$ on the unit circle. At each such root $`\zeta`$, one has $`|G_j'(\zeta)|=j|f(\zeta)|(1+O(1/j))`$ uniformly, since $`f`$ and $`f^*`$ are bounded away from zero there. The resultant of $`f`$ and $`G_j`$ has fixed nonzero absolute value equal to that of $`f`$ and $`f^*`$. The product of $`|f|`$ on the unit roots is consequently comparable to $`\alpha^j`$: at the two remaining roots use $`f(\alpha)=\alpha^{-j}f^*(\alpha)`$ and $`f(1/\alpha)`$ bounded away from zero. The simple root $`\theta`$ gives $`\alpha=\theta+O(\alpha^{-j})`$ and $`|G'_j(\alpha)|\asymp\alpha^j`$. Anti-reciprocity gives $`|G'_j(1/\alpha)|=\alpha^{-(j+1)}|G'_j(\alpha)|`$. Their product is comparable to $`\theta^j`$. Finally $`|P_j(\zeta)|=|G'_j(\zeta)/C_j'(\zeta)|\asymp j`$ at the roots of the bounded list of cofactors. Writing $`c_j=\deg C_j`$ and splitting the discriminant yields
```math
 \ln|\mathrm{disc}\,P_j|=(j+1-2c_j)\ln j+2j\ln\theta+O(1).
```
Since $`j=d+O(1)`$, substituting into (4) and using Stirling's formula proves (2).
