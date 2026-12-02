# The genus multiplier at the largest cusp and the global rational-line count

Work with an even-degree Salem trace field of degree $`d`$ and discriminant $`D`$, a fixed Salem measure ceiling $`B`$, and the definite quaternion algebra split at every finite place. Assume $`d,D^{1/d}\to\infty`$. Use the original unweighted joint synthesis $`\mathcal T`$, its mean part $`T\xi=(\mathcal B\xi)\Theta_{\rm gen}`$, and Petersson probability measure. Let $`U(z)`$ be the maximal normalized height of a rational line on the adapted maximal quotient. Pull all functions on that quotient back to the original cover.

For $`U>1`$ there is a unique maximal line. Let $`S(z)`$ be the inducing term of the actual genus multiplier on that line, with its original phase and finite translate, and set $`S=0`$ on $`U\le1`$. In invariant weight frames,
```math
 \sup_z|\Theta_{\rm gen}(z)-S(z)|\le C_B^d/D,\qquad
 hL\|T-S\mathcal B\|^2\le C_B^dD^{-3}.                              \tag{1}
```
Thus replacing the genus multiplier by its constant term on the disjoint cusps gives squared relative operator-norm error at most $`D^{-1+o(1)}`$. The squared relative Hilbert–Schmidt error is at most $`D^{-1/2+o(1)}`$. Both statements use the original unweighted physical norm.

## A uniform estimate for the signed Eisenstein series

Use the finite-spherical, signed weight-two real Eisenstein series $`E_2(s,g)`$ of EGM2. Write $`g'=g b u_2`$ for its specified finite translate, with $`b`$ the different correction and $`u_2=m(1/2)`$. In particular $`\Theta_{\rm gen}(g)=4^{-d}D^{-1}E_2(1,g')`$. A rational line $`\ell`$ contributes $`\omega_\ell H_\ell^s`$, where $`|\omega_\ell|=1`$ is independent of $`s`$ and its translated height satisfies
```math
  4^{-d}U_\ell(g)\le H_\ell\le4^d U_\ell(g).
```
Indeed before the translate $`u_2`$ the finite height times the real height is the original normalized line height. In a rational frame for that line the remaining factor is $`H_f(k_0u_2)`$ for a finite integral compact element $`k_0`$. The bounds follow from its primitive bottom row and the reciprocal diagonal entries of $`u_2`$. This comparison applies to each line, even if the translate changes their height ordering. [Exact genus vector and branch heights EGM2–EGM3](global-genus-mean-mass-from-eisenstein-unfolding.md).

Choose a line of maximal original height and write $`\omega,H`$ for its phase and translated height. Write $`a(s)=s^d\Lambda_F(2s)`$ with the completed Dedekind zeta function in EGM2. At each fixed $`g`$ the function
```math
 a(s)E_2(s,g')-\omega\{a(s)H^s+a(1-s)H^{1-s}\}                      \tag{2}
```
is entire and invariant under $`s\mapsto1-s`$. For the first term this follows by applying the signed weight-changing operators to the completed spherical series. In the braces the two residues cancel at one half. The factors $`s^d`$ and $`(1-s)^d`$ remove the endpoint poles, and $`a(0)=0`$ since $`d\ge2`$. At fixed $`g`$ the completed Fourier expansion gives the vertical-strip growth needed for three lines, as for the pointwise series before pairing in EGM2–EGM6. [Raised completion, growth and reflection](global-genus-mean-mass-from-eisenstein-unfolding.md#completing-the-specified-genus-factor).

Take $`\sigma=1+\eta`$, $`\eta=1/\log d`$. The other original lines have heights at most one by the determinant inequality. Their $`\sigma`$ powers sum to at most $`\pi\sigma/\eta`$ by integrating the angular count bound $`C_v\le\pi/v`$ for $`v\le1`$. Thus on $`\mathrm{Re}\,s=\sigma`$, absolute convergence bounds $`|E_2(s,g')-\omega H^s|`$ by $`4^{d\sigma}\pi\sigma/\eta`$. There $`|a(s)|\le C_B^d D^\sigma`$ using $`s\Gamma(s)=\Gamma(s+1)`$. For the reflected term use $`\Lambda_F(2-2s)=\Lambda_F(2s-1)`$. The gamma factors multiplied by $`|1-s|^d`$ are uniformly at most a constant to the degree, and $`\zeta_F(1+2\eta)\le C_B^d`$. Also $`H\ge 4^{-d}(\pi/4)^d/D`$ by full cusp coverage. Hence
```math
 |a(1-s)H^{1-s}|\le C_B^d D^{\sigma-1/2}H^{-\eta}
                   \le C_B^d D^\sigma .
```
Here $`D^\eta\le C_B^d`$ by the Salem trace discriminant bound. Reflection gives the same bound on the other edge of the strip. At $`s=1`$ divide by $`a(1)=D\pi^{-d}\zeta_F(2)`$ and absorb $`D^\eta`$ once more. This proves $`|E_2(1,g')-\omega H|\le C_B^d`$ uniformly. On $`U>1`$ multiplication by $`4^{-d}/D`$ gives (1) with precisely the original constant term. The second Bruhat-cell constant at one vanishes for these real weights. On $`U\le1`$, $`H\le4^d`$ and the whole multiplier is at most $`C_B^d/D`$. [Angular sum GS3](global-critical-mean-square-of-the-period-energy.md#subtracting-the-maximal-line). [Full cusp coverage AH2](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md#volume-and-covering). [Moving zeta estimate SM4](second-moment-of-realized-rank-one-returns.md).

The binary factor has $`hL\|\mathcal B\|^2\le C_B^d/D`$ by GU4. Multiplying by the squared pointwise error proves the second bound of (1). Let $`\Lambda_0`$ be the scaled first-frequency mass and $`s_0`$ its squareclass multiplicity. The lower bounds $`hL\|T\|^2\ge\Lambda_0\ge c_B^d/(LD^2)`$ and $`hL\|T\|_{\rm HS}^2\ge s_0\Lambda_0`$ give the relative errors. Indeed $`L\le\log B`$ and squaring the Hilbert–Schmidt error costs at most the binary input dimension $`h\le D^{1/2+o(1)}`$ times the squared operator-norm error. [Binary norm GU4](global-upper-bound-for-the-genus-multiplication-norm.md#1-binary-probability-norm-with-a-moving-euler-parameter). [First-frequency trace FSH1–FSH2](two-torsion-in-the-first-cusp-frequency.md). [Binary packet dimension OA6](orthonormal-output-mass-and-the-quaternion-dimension.md#effective-rank-and-the-tail-of-the-original-covariance).

## How much energy lies below the embedded cusps?

For a unit joint input $`w`$ with $`\|\mathcal T w\|^2\ge t^d\|\mathcal T\|^2`$ for fixed $`0<t<1`$, put $`e=|\mathcal T w|^2`$ and $`\bar e=\int e\,d\mu`$. The relative squared norm of the centered synthesis is at most $`D^{-1/2+o(1)}`$. Apply the triangle inequality to the mean and centered outputs on $`U\le1`$, use (1) there with $`S=0`$, and divide by the input's actual output energy. This gives
```math
 \bar e^{-1}\int_{U\le1}e\,d\mu \le D^{-1/2+o(1)} .                  \tag{3}
```
The same bound holds for the genus-mean trace intensity by the Hilbert–Schmidt estimate. For a unit mean input with $`\|T\xi\|^2\ge t^d\|T\|^2`$ the stronger right side $`D^{-1+o(1)}`$ follows directly from (1). Fixed exponential losses are absorbed because $`D^{1/d}\to\infty`$. [Centered error EC5](covariance-outside-the-unit-return-sector.md#relative-error-for-removing-an-entire-class-of-coefficients).

Let $`C_u`$ be the number of rational lines at covering height $`u=(\pi/4)^d/D`$. For all three intensities,
```math
 \frac{\int C_u e\,d\mu}{\bar e}=D^{1/2+o(1)},\qquad
 \frac{\int_{U\le1} C_u e\,d\mu}{\bar e}\le D^{1/3+o(1)}.            \tag{4}
```
The shallow upper bound multiplies (3) by the pointwise bound $`D^{5/6+o(1)}`$. On $`U>1`$ the sharp-count integral is at most $`D^{1/2+o(1)}\bar e`$ by HCF1, including every cusp and finite sheet. The lower bound follows from the fixed high band, where a fraction at least $`c_{B,t}^d`$ of the actual energy sees at least $`1.4^d\sqrt D`$ other lines. The mean-only threshold is sufficient for the same band proof by EGM8, or by the full top norm comparison in EGM1 and a change of the fixed $`t`$. [Global pointwise upper GPC1](global-pointwise-bound-for-rational-cusp-multiplicity.md). [Embedded-cusp upper HCF1](ramanujan-sums-on-the-whole-embedded-cusp-region.md). [High-band lower for the actual energy](high-cusp-band-of-the-joint-period-energy.md).

## Where almost all of the unweighted energy lies

For each fixed $`0<\epsilon<1`$, the three intensities above satisfy
```math
 \bar e^{-1}\int_{U\lt D^{1-\epsilon}} e\,d\mu\le D^{-\min(\epsilon,1/2)+o(1)}. \tag{5}
```
For a mean input above its threshold the exponent is $`-\epsilon+o(1)`$. Every nonzero actual output intensity, and every finite positive sum of such intensities, satisfies for each fixed $`k>1`$
```math
 \bar e^{-1}\int_{U>D^{1+\epsilon}} e\,d\mu \le C_{B,k}^d D^{-k\epsilon}. \tag{6}
```
Thus for the three indicated intensities, $`\log U/\log D`$ tends to one in probability under their normalized energy measures.

For (5) first use $`S\mathcal B`$, which vanishes on $`U\le1`$. On disjoint cusps its squared norm on a band is the sum of its pure coefficient weights times the probabilities that $`P/x`$ lies in that band. Here $`P`$ is the product of $`d`$ independent gamma variables of shape two and rate $`4\pi`$, and $`x`$ is the normalized row frequency. This is the horizontal Parseval calculation with the inducing term as in EGM4. For each dyadic block $`Y\le n<2Y`$, with $`n=B_0^2Dx`$ and the common ideal norm $`1\le B_0\le C_B^d`$ of EGM5, the total scaled pure weight is at most $`C_B^d S_0Y^{-1+\eta}`$. Here $`S_0=\Lambda_0`$ for a unit mean input and $`S_0=s_0\Lambda_0`$ for the trace.

Since $`\mathbb E P^{-1}=(4\pi)^d`$, the block's probability of $`P/x\le D^{1-\epsilon}`$ is at most $`\min(1,C^dY D^{-\epsilon})`$. Up to $`Y=D^\epsilon`$ the sum of the products is bounded by $`C_B^d S_0D^{-\epsilon}\sum_{Y\le D^\epsilon}Y^\eta`$. Beyond that cutoff the geometric tail costs at most $`C_B^d S_0D^{-\epsilon(1-\eta)}`$. The first sum has $`O(\log D)`$ blocks. The result is $`S_0D^{-\epsilon+o(1)}`$. Restore the actual mean output using (1), with its Hilbert–Schmidt version for the trace. For a joint input also restore its centered output as in (3). The triangle inequality in the restricted output norm proves (5). [Unrestricted pure block estimate EGM4–EGM5](global-genus-mean-mass-from-eisenstein-unfolding.md#the-pairing-and-its-right-hand-line).

For (6) use HB3 on the actual output, with $`x\ge1/Q`$ and $`Q\le C_B^dD`$. Its rows with $`x\le1`$ have total weight at most $`C^d\bar e`$. Their probabilities $`\Pr(P>xD^{1+\epsilon})`$ are at most $`C_{B,k}^dD^{-k\epsilon}`$ by the positive gamma moment. For $`x>1`$ the same moment gives $`C_k^d x^{-k}D^{-k(1+\epsilon)}`$ and the weights through $`X`$ sum to at most $`C^d(1+X)\bar e`$. Dyadic summation converges for $`k>1`$. Above height one the cusps are disjoint, so the sum is the true tail integral. [Physical gamma identity HB3](horizontal-concentration-on-the-critical-height-bands.md#the-upper-band-selects-finitely-many-actual-fourier-rows).

## An arithmetic approximation to the whole genus-mean Gram

Let $`A=hL T^*T`$. On each sheet of each maximal cusp take the actual pure Fourier row (the binary coefficient times the genus constant). Form $`P_{\rm all}`$ by summing these row Grams with the unrestricted HB3 gamma weights and factor $`hL`$, across all unit-square orbits. Each row retains its phases and original binary input norm. The positive series converges in trace norm by EGM5. It satisfies
```math
 \frac{\|A-P_{\rm all}\|}{\|A\|}\le D^{-1/2+o(1)},\qquad
 \frac{\|A-P_{\rm all}\|_1}{\mathrm{tr}\,A}\le D^{-1/4+o(1)} .       \tag{7}
```
Here $`\|\cdot\|_1`$ is the trace norm. Thus the global covariance in the original norm is approximated by explicit positive row weights, also after summing absolute eigenvalue errors.

Indeed let $`A_S=hL(S\mathcal B)^*(S\mathcal B)`$. Its pure rows retain the HB3 probability of $`P/x>1`$ on each chart. The positive operator $`P_{\rm all}-A_S`$ consists exactly of the discarded lower parts of the same rows. The block argument for (5) applies to the pure rows at the endpoint $`\epsilon=1`$, before adding any synthesis error, giving operator norm at most $`\Lambda_0D^{-1+o(1)}`$ and trace at most $`s_0\Lambda_0D^{-1+o(1)}`$. For $`A-A_S`$, use $`X^*X-Y^*Y=X^*(X-Y)+(X-Y)^*Y`$, with $`X=\sqrt{hL}\,T`$, $`Y=\sqrt{hL}\,S\mathcal B`$. Submultiplicativity and (1) give the operator-norm ratio in (7). The trace-norm inequality $`\|J^*K\|_1\le\|J\|_{\rm HS}\|K\|_{\rm HS}`$ and the relative Hilbert–Schmidt error after (1) give the second ratio. The lower bounds for $`A`$ from EGM1 absorb the discarded positive tails. The variational inequalities for Hermitian eigenvalues bound the largest ordered eigenvalue error by the operator norm and their summed absolute errors by the trace norm. [Pure row weights and multiplicities](critical-low-frequency-mass-of-the-genus-mean.md#pure-binary-rows-and-their-multiplicities-across-cusps).

## Moments of the covering-height count

At $`u=(\pi/4)^d/D`$ the sharp global moment exponents are
```math
 \frac{\int C_u^p e\,d\mu}{\bar e}=D^{p/2+o(1)}
 \quad\begin{cases}
 0\lt p\le2 &\text{for joint inputs above threshold and the genus-mean trace},
 \\ 0\lt p\le4 &\text{for mean inputs above threshold}.
 \end{cases}                                                        \tag{8}
```
Indeed SPC1 bounds $`C_u`$ pointwise by $`C_B^d\sqrt D`$ on $`U>1`$ and by $`C_B^dD^{3/4}`$ on $`U\le1`$. The latter region contributes at most $`D^{3p/4-1/2+o(1)}`$ for the first group and $`D^{3p/4-1+o(1)}`$ for the second by (3). In the stated ranges both exponents are at most $`p/2`$. The lower bound on the fixed band applies to every fixed positive $`p`$. In particular the normalized shallow contribution in (4) improves to $`D^{1/4+o(1)}`$ for the first group. [Pointwise bounds SPC1–SPC4](smoothed-pointwise-count-of-rational-lines.md). [Positive high-band moment](high-cusp-band-of-the-joint-period-energy.md#how-many-other-lines-meet-this-energy).

These estimates determine discriminant exponents for the unsigned rational-line count. The leading constants, its signed deviation from the Haar mean, and the number of common perpendiculars of the marked geodesics remain undetermined. A uniform Salem gap remains open.
