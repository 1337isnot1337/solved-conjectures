# The cost of a rare singular mode below the sparse-noise threshold

Put $`n=\lceil\log_2p\rceil`$ at an odd prime $`p`$. In the Fourier basis on the nonzero frequencies let $`Te_l=w(l)e_{xl}`$, where $`w(l)=1-(1-\cos(2\pi l/p))/n`$. For $`|z|=1`$, let $`C_{x,z}(a)`$ count the singular values of $`zI-T`$ at most $`a/n`$. The limiting count on the scale $`p/n`$ has its edge at $`a=1`$. The following estimate gives the exponentially smaller count just below that edge. [Bulk law and the binary support criterion](the-spectral-threshold-for-one-expected-noise-step-in-a-binary-window.md)

Prescribe any $`\nu=\nu(p)>0`$ such that $`\nu\to0`$ and $`n\nu^3\to\infty`$. At **each** sufficiently large prime there is a set of $`p^{o(1)}`$ exceptional multipliers. For every other $`x`$ of order greater than $`\sqrt p`$, uniformly over all unit probes $`z`$,
```math
 \ln\frac{p}{C_{x,z}(1-\nu)}
     =\left(\frac{8\sqrt2}{3}+o(1)\right)n\nu^{3/2}.                    \tag{1}
```
In particular the same law holds for almost every generator of every subgroup of order greater than $`\sqrt p`$. Such a subgroup of order $`q`$ has $`\varphi(q)=q^{1-o(1)}`$ generators. The exceptional multipliers in (1) may depend on the prescribed sequence $`\nu`$. The worst multiplier at a fixed distance from the edge remains open.

The exponent $`3/2`$ also occurs in the classical low-energy density of states for a one-dimensional Schrödinger operator with Gaussian white-noise potential. Here the probability is over the starting Fourier character of one deterministic prime-field orbit rule. The comparison of its finite exponential moments below supplies the arithmetic input. [Fukushima and Nakao, formula (1.6)](https://doi.org/10.1007/BF00537493)

## Exponential tests on an actual prime field

Write $`S=n\nu^{3/2}`$. We prove upper and lower bounds with any fixed tolerance in the coefficient of $`S`$. Constants may depend on the tolerance. Choose a large fixed $`K`$ and a small fixed $`\eta>0`$. Partition an interval of length $`M=J\ell`$ into $`J`$ consecutive microblocks of equal length, where
```math
 \ell=\lfloor\eta n\nu\rfloor,\qquad
 J=\left\lceil\frac{Kn}{\ell\sqrt\nu}\right\rceil .
```
Then $`M\sim Kn/\sqrt\nu`$, $`J=O_{K,\eta}(\nu^{-3/2})=o(S)`$, and $`\ln M=o(S)`$. For an initial frequency $`h`$ uniform on the entire field put $`c_i=\cos(2\pi hx^i/p)`$ for $`0\le i<M`$. Let $`W\subset\mathbb R^M`$ be the space of real vectors constant on each microblock, let $`\Pi`$ be its orthogonal projection, and put $`B=\Pi c`$. The squared norm $`\|B\|_2^2`$ counts each microblock average with its length as weight.

For a real vector $`t=(t_i)`$ write $`Z_x(t)=\mathbb E_h e^{\langle t,c\rangle}`$, $`L(s)=\ln\int_0^1 e^{s\cos(2\pi v)}\,dv`$, and $`Z_{\mathrm{ind}}(t)=\exp(\sum_i L(t_i))`$. For any family of $`\exp(o(S))`$ prescribed profiles with $`\|t\|_2=O(\sqrt S)`$, all but $`p^{o(1)}`$ multipliers satisfy
```math
 |Z_x(t)-Z_{\mathrm{ind}}(t)|\le e^{-S}
 \quad\text{for all the profiles simultaneously}.                     \tag{2}
```
Indeed the Fourier series of $`e^{s\cos(2\pi v)}`$ has absolute coefficient sum $`e^{|s|}`$, by multiplying the exponential series at the two characters of frequencies $`\pm1`$. For an integer coefficient vector $`k\ne0`$, the corresponding monomial has mean over $`h`$ equal to the indicator of $`\sum_i k_i x^i=0\bmod p`$. If one coefficient is nonzero modulo $`p`$, this polynomial vanishes at at most $`M-1`$ multipliers. For the remaining nonconstant monomials some $`|k_i|\ge p`$. Dividing the absolute coefficient majorant by $`e^{\|t\|_1}`$ identifies it with independent differences of two Poisson variables of mean $`|t_i|/2`$ per site. Their total jump count is Poisson with mean $`\|t\|_1\le\sqrt M\|t\|_2=O_K(n\sqrt\nu)=o(\ln p)`$. The probability of at least $`p`$ jumps is at most $`(e\|t\|_1/p)^p`$. Thus the sum over $`x`$ of the absolute error is at most $`(M+o(1))e^{\|t\|_1}`$. Markov's inequality and the family size prove (2). Since $`Z_{\mathrm{ind}}\ge1`$, the log partition functions differ by $`O(e^{-S})`$.

For fixed $`A>0`$ and $`0<\epsilon<1/4`$, on one such set of good multipliers we have
```math
 \Pr_h\{\|B\|_2^2\ge AS\}
 \le \exp\bigl(-[(1-\epsilon)^2A-o(1)]S\bigr).                       \tag{3}
```
A Euclidean $`\epsilon`$-net of the unit sphere in $`W`$ has at most $`(1+2/\epsilon)^J=\exp(o(S))`$ points. If the event holds, at least one net direction $`v`$ has $`\langle v,c\rangle\ge(1-\epsilon)\sqrt{AS}`$. Apply (2) at $`t=2(1-\epsilon)\sqrt{AS}\,v`$. The constant Fourier coefficient satisfies $`e^{L(s)}=\sum_{k\ge0}(s^2/4)^k/(k!)^2\le e^{s^2/4}`$. Chernoff's inequality and the union bound give (3).

For the lower bound, fix a smooth bounded real profile $`V`$ of compact support inside an interval of length $`K`$ centered at zero. Write $`y_i=(i-(M-1)/2)\sqrt\nu/n`$. Let $`b\in W`$ have value $`\nu V(y_i)`$ sampled at the middle of each microblock, extended as a constant across that microblock. Choose $`t\in W`$ by $`L'(t_i)=b_i`$. Since $`L(s)=s^2/4+O(s^4)`$ near zero and is analytic, this gives $`t_i=2b_i+O(b_i^3)`$. Under the tilted probability $`d\Pr_t=e^{\langle t,c\rangle}d\Pr_h/Z_x(t)`$,
```math
 \Pr_t\{\|B-b\|_2>\epsilon\sqrt S\}=o(1).                             \tag{4}
```
For the same net and $`u=(1-\epsilon)\epsilon\sqrt S\,v`$, use (2) simultaneously at $`t`$ and $`t+u`$. One has $`\ln\mathbb E_t e^{\langle u,B-b\rangle}\le\|u\|_2^2/2+O(e^{-S})`$ because $`L''`$ is the variance of a cosine and is at most one. Also $`\|t\|_2=O_V(\sqrt S)`$. Chernoff pays $`\exp(-c\epsilon^2 S)`$ in every net direction, which dominates the net cardinality. On the complement of the event in (4), the log likelihood differs from $`\langle t,b\rangle-\ln Z_x(t)`$ by at most $`\epsilon\|t\|_2\sqrt S`$. Riemann sums on the scale $`y_i`$ and $`\sum_i(t_i b_i-L(t_i))=\sum_i(b_i^2+O(b_i^4))`$ yield
```math
 \Pr_h\{\|B-b\|_2\le\epsilon\sqrt S\}
 \ge\exp\!\left[-S\left(\int_{\mathbb R} V(y)^2\,dy+O_V(\epsilon)+o(1)\right)\right].       \tag{5}
```
Thus the change of probability controls all the microblock averages on one event.

## The cost of a low vector on an interval

On $`M`$ consecutive edges replace the weights in each microblock by their geometric mean $`\bar w_i`$. The original and smoothed shifts are conjugate there by a positive diagonal matrix of prefix product ratios with entries between $`e^{-C\eta\nu}`$ and $`e^{C\eta\nu}`$. The one-step logarithms differ by $`O(1/n)`$, and the ratio is exactly one at every microblock boundary. Set the diagonal to one at the exterior ends. The same conjugacy holds for $`zI-T`$ on vectors supported on the $`M`$ initial sites, including the exterior output row. Their singular norm ratios thus change by factors $`e^{O(\eta\nu)}`$. Write $`\rho=1-1/n`$ and $`v_i=n(\bar w_i-\rho)`$. Taylor expansion on each microblock gives $`v_i=B_i+O(1/n)`$, uniformly. In particular $`\|v-B\|_2=O(\sqrt M/n)=o(\sqrt S)`$.

For a unit vector $`f`$ supported on the interval, extended by zero, let $`U`$ be the unit shift times $`\bar z`$, $`D=I-U`$, and $`d_0=\|Df\|_2`$. Twisting phases removes $`z`$ on this interval. With $`v f`$ denoting componentwise multiplication, the exact smoothed squared norm is
```math
 n^2\|(I-U\bar w)f\|_2^2
 =1+(n^2-n)d_0^2-2\sum_i v_i |f_i|^2
       -2n\mathop{\mathrm{Re}}\langle Df,U(vf)\rangle+\|vf\|_2^2.     \tag{6}
```
This follows by writing the scaled difference as $`nDf+Uf-U(vf)`$. For any such vector,
```math
 \|f\|_\infty^2\le 2d_0,\qquad
 \sum_i|f_i|^4\le d_0/\sqrt3+O(d_0^2).                               \tag{7}
```
The first inequality follows by summing successive differences of $`|f_i|^2`$. For the second, interpolate $`|f_i|`$ linearly on the real line to obtain $`g`$ with $`\|g\|_2\le1`$ and $`\|g'\|_2\le d_0`$. For $`\|g\|_2=1`$ put $`G(t)=\int_{-\infty}^t g^2`$. Integration by parts gives $`\int g^4=-\int(2G-1)g g'`$. Since $`\int(2G-1)^2\,dG=1/3`$, rescaling gives $`\int g^4\le\|g\|_2^3\|g'\|_2/\sqrt3`$. Replacing the integral by the sum at integer sites costs at most $`C\|f\|_\infty^2 d_0`$. On each unit interval bound the fourth-power difference by $`C\|f\|_\infty^2(|f_i|+|f_{i+1}|)\big||f_i|-|f_{i+1}|\big|`$, then sum by Cauchy–Schwarz.

Suppose $`\|v\|_2^2\le AS`$ for a fixed $`A`$, and that the left side of (6) is at most $`1-(2-\delta)\nu`$, with fixed small $`\delta>0`$. Initially $`d_0=O(1/n)`$ by the triangle inequality and $`|\bar w_i-1|\le2/n`$. Put $`t_0=n d_0`$. By (7),
```math
 \left|\sum v_i|f_i|^2\right|+\|vf\|_2
       \le C_A\nu^{3/4}t_0^{1/2}.
```
Inserting this into (6), using first $`t_0=O(1)`$, gives $`t_0^2\ll_A \nu+\nu^{3/4}t_0^{1/2}`$, hence $`t_0=O_A(\sqrt\nu)`$. Now $`\|vf\|_2=O_A(\nu)`$, so the last two terms in (6) cost $`o(\nu)`$. Cauchy–Schwarz and (7), with $`t=t_0/\sqrt\nu`$, give
```math
      2-\delta+t^2 \le 2\sqrt{At/\sqrt3}+o(1).
```
This confines $`t`$ to a compact subinterval of $`(0,\infty)`$. At $`\delta=0`$ the minimum of $`(\sqrt3/4)(2+t^2)^2/t`$ is $`A_*=8\sqrt2/3`$, at $`t=\sqrt{2/3}`$. By continuity, for every fixed $`\epsilon>0`$, as soon as $`\delta`$ is small enough, this low energy requires $`\|v\|_2^2\ge(A_*-\epsilon)S`$ for sufficiently large $`p`$. The conclusion holds for $`B`$ after adjusting the tolerance, since the difference is $`o(\sqrt S)`$.

## Counting and constructing the singular vectors

Use all cyclic translates $`\chi_j`$ of a nonnegative length-$`M`$ first Dirichlet sine vector normalized in $`\ell^2`$. The length is less than half the order for all sufficiently large eligible primes. On each nonzero frequency cycle, $`\sum_j\|\chi_j f\|_2^2=\|f\|_2^2`$. For $`N=zI-T`$, direct expansion of the nearest-neighbor cross term gives
```math
 \left|\sum_j\|N\chi_j f\|_2^2-\|N f\|_2^2\right|
   \le 2\left(1-\sum_i\chi_0(i)\chi_0(i+1)\right)\|f\|_2^2
   \le \frac{\pi^2}{(M+1)^2}\|f\|_2^2 .                               \tag{8}
```
Take $`K`$ large, then $`\eta`$ small, so that the scaled localization cost $`O(\nu/K^2)`$ and conjugation cost $`O(\eta\nu)`$ together use less than the margin allowed by $`\delta`$. Call a window bad when $`\|B\|_2^2\ge(A_*-2\epsilon)S`$. If the low right singular subspace had dimension greater than the size of the union of the bad windows, it would contain a unit vector vanishing throughout that union. By (8) at least one nonzero localized piece would then have scaled squared norm ratio at most $`(1-\nu)^2+O(\nu/K^2)`$. It lies in a good window. The conjugation and (6)–(7) rule out this energy. The number of sites in the union is at most $`M`$ times the number of bad starts. Equation (3), including this polynomial factor, proves
```math
 C_{x,z}(1-\nu)/p\le \exp[-(A_*-O(\epsilon)-o(1))S].                  \tag{9}
```

For the converse, for any prescribed tolerance choose smooth compactly supported real functions $`V,\psi`$ with $`\int\psi^2=1`$ such that
```math
 \int V^2\le A_*+\epsilon,\qquad
 \int|\psi'|^2-2\int V\psi^2\lt-2.                                   \tag{10}
```
Indeed take $`V(y)=\kappa^2/\cosh^2(\kappa y)`$, $`\psi(y)=\sqrt{\kappa/2}/\cosh(\kappa y)`$ with $`\kappa^2`$ slightly above $`2`$. Differentiation gives $`-\psi''-2V\psi=-\kappa^2\psi`$ and $`\int V^2=4\kappa^3/3`$. Smooth truncation and renormalization preserve the strict margin and the cost after starting with a smaller tolerance. Increase $`K`$ to contain both supports with room on either side, and decrease $`\eta`$ if necessary.

On the event from (5) with its tolerance now chosen sufficiently small, sample $`\psi(y_i)`$, normalize the sample in $`\ell^2`$, and twist it to the probe angle. It gives
```math
 n^2d_0^2=\nu\left(\int|\psi'|^2+o(1)\right),\qquad
 \sum_i v_i|f_i|^2=\nu\left(\int V\psi^2+O_\psi(\epsilon')+o(1)\right),
```
where $`\epsilon'`$ is the tolerance in (5). For the second equality use $`\|v-b\|_2\le(\epsilon'+o(1))\sqrt S`$ and $`(\sum_i|f_i|^4)^{1/2}=O_\psi((\sqrt\nu/n)^{1/2})`$. Also $`\|vf\|_2\le\|v\|_2\|f\|_\infty=O_{V,\psi}(\nu)`$. In (6) the last two terms therefore cost $`o(\nu)`$. The margin in (10) absorbs this error, the tolerance in (5) and the microblock conjugation. Each such starting frequency supports an actual vector of singular norm ratio at most $`(1-\nu)/n`$.

Equation (5) supplies at least $`p\exp[-(A_*+O(\epsilon)+o(1))S]`$ starts apart from the at most one discarded zero frequency. Greedily choosing disjoint intervals including their exterior output sites loses a factor at most $`2M+3`$. The resulting test vectors and their images have disjoint supports, so their span gives the same lower bound on the count up to this factor. Since $`\ln M=o(S)`$, this and (9) prove (1) up to any fixed tolerance. Finally apply the proof at successive fixed output tolerances $`1/j`$. For each $`j`$ the estimates hold at all sufficiently large primes, with logarithm of exceptional count divided by $`\ln p`$ at most $`1/j`$. Letting $`j`$ grow by a staircase after these thresholds gives one exceptional set of size $`p^{o(1)}`$ at each prime and the uniform $`o(1)`$ in (1).
