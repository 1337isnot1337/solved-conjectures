# A critical discrepancy gap for mixed-prime trace comparisons

Fix distinct primes $`p_1,\ldots,p_v`$ and integers $`s_i\ge1`$. Define
```math
       n=\prod_i p_i^{s_i-1},\qquad
       M=\prod_i p_i^{s_i},\qquad m_J=n\prod_{i\in J}p_i
                 \quad(J\subseteq\{1,\ldots,v\}).
```
Assume $`n\ge2`$. For a Salem number $`\lambda`$ let $`Q_m`$ be the monic polynomial of the traces of its $`m`$th-powered conjugates, one root per inverse pair. Put $`e_J=(-1)^{v-|J|}`$, and on the critical interval define
```math
 D(t)=\sum_J e_J\,\#\{x\in(-2,2):Q_{m_J}(x)=0,\ x>t\}.
```
If $`|D(t)|\le n/2`$ throughout $`[-2,2]`$, then $`\log\lambda`$ is bounded below by a positive constant depending only on the specified primes and exponents. Thus the same signed comparison can exploit cancellation between different prime directions, without a discrepancy bound in any single direction. For instance at $`p_1=2,p_2=3,s_1=s_2=2`$ the test compares the two lists at powers six and 36 against those at powers 12 and 18, with allowable discrepancy three. No assumption at the exterior traces enters the criterion.

## All-degree integrality

Let $`R=\prod_J Q_{m_J}^{e_J}`$ and write $`u=1/z`$. The degrees of the numerator and denominator match. For each $`i`$, pair the subsets containing $`i`$ with those omitting it. The [prime-power congruence](sign-changes-between-trace-polynomials-of-prime-power-conjugates.md#the-characteristic-polynomials-of-the-powers) puts every paired quotient in $`1+p_i^{s_i}u\mathbb Z[[u]]`$. Hence $`R\in1+Mu\mathbb Z[[u]]`$. The branch $`F=R^{1/n}`$ with constant coefficient one satisfies
```math
                 F\in 1+\left(\prod_i p_i\right)u\mathbb Z[[u]].
```
Indeed, when $`j\ge2`$, taking the $`p`$th root of a series in $`1+p^j u\mathbb Z_p[[u]]`$ gives a series in $`1+p^{j-1}u\mathbb Z_p[[u]]`$ by [binomial expansion and coefficient recursion](averaging-prime-power-trace-discrepancies-with-integral-moments.md#why-the-average-retains-integral-coefficients). At primes different from $`p`$ the denominator of the exponent is invertible and coefficient recursion preserves all their existing congruences. Repeating at every prime proves the claim, since the coefficients are rational and integral at every prime. In particular all coefficients of $`F`$ are integral.

The constant-subtracted function $`z-\sqrt{z^2-4}\,F(z)`$ is therefore the Cauchy transform of a signed measure $`\mu`$ with all moments integral, whose density is
```math
                \frac1{\pi}\mathop{\mathrm{Im}}
                 \big(\sqrt{t^2-4}\,F(t+i0)\big).
```
For this boundary formula, take the square root asymptotic to $`z`$. Positive powers of a Salem number have distinct conjugates, and two different powered trace polynomials are irreducible with different largest roots. Thus all denominator singularities have exponent $`-1/n>-1`$, no compact trace is $`\pm2`$, and the contour argument for the [dyadic signed measure](a-uniform-spectral-gap-for-positive-integral-moment-measures.md#a-necessary-variation-bound-for-every-salem-number) applies. The constant subtraction has no jump.

## The variation at the critical threshold

Write $`h=\log\lambda`$, $`b_m=2\cosh(mh)`$, and assume $`Mh\le1`$. Split $`R=R_c R_e`$ into its compact linear factors and the exterior factors $`R_e=\prod_J(z-b_{m_J})^{e_J}`$. Both ratios have degree zero at infinity. For $`F_c=R_c^{1/n}`$ the boundary argument is $`\pi D/n`$ on $`[-2,2]`$ and zero elsewhere. The argument inside is the Poisson integral of these step values, by adding the arguments of the individual linear factors. Thus $`\mathop{\mathrm{Re}}F_c\ge0`$ on the upper half-plane, including when the discrepancy attains its threshold. The logarithmic integral of the discrepancy gives
```math
       |\log |F_c(i)||\le\frac1n\int_{-2}^{2}\frac{|D(t)|}{|i-t|}\,dt\le2.
```
At $`i`$ the Poisson kernel is at least $`1/(5\pi)`$ on $`[-2,2]`$. The Poisson bound for a positive harmonic function therefore yields $`\int_{-2}^2\mathop{\mathrm{Re}} F_c(t+i0)\,dt\le5\pi e^2`$. This also follows by applying the Poisson formula above height $`\epsilon>0`$ to $`F_c`$ and then Fatou's lemma.

If $`t\le2`$, then $`R_e(t)^{1/n}`$ is positive on the chosen branch. The ratios $`(b_M-t)/(b_n-t)`$ are bounded by $`2M^2/n^2`$, using
```math
              m^2h^2\le b_m-2\le2m^2h^2,\qquad mh\le1 .
```
It follows that $`R_e^{1/n}`$ is bounded on the compact interval solely in terms of the indices. The absolute compact density is at most this bound times $`2\mathop{\mathrm{Re}}F_c/\pi`$, so its integral is uniformly bounded.

For $`t>2`$, integration of the same compact discrepancy yields
```math
         |F_c(t)|\le
           \exp\!\left(\frac12\int_{-2}^2\frac{dy}{t-y}\right)
           =\sqrt{\frac{t+2}{t-2}} .
```
Consequently $`\sqrt{t^2-4}\,|F_c(t)|\le t+2`$, even at the exterior edge of the critical interval. Set $`t=2+h^2 y`$ and $`a_m=(b_m-2)/h^2`$. Then $`1\le a_m\le 2M^2`$, and for $`m'>m`$ the power series of the hyperbolic cosine gives $`a_{m'}-a_m\ge (m')^2-m^2\ge1`$. In this variable the exterior factor has absolute value $`\prod_J|y-a_{m_J}|^{e_J/n}`$. Its integral on $`[0,2M^2]`$ is bounded independently of $`h`$. Outside the half-unit neighborhoods of its poles all factors are bounded, and inside such a neighborhood only the single integrable factor $`|y-a_m|^{-1/n}`$ needs to be integrated. The exterior variation of $`\mu`$ is therefore $`O(h^2)`$, with constant depending only on the indices. Together these arguments bound the total variation of $`\mu`$ independently of the trace degree.

## Correcting the exterior signs with integral polynomials

Above two, the exterior jump of $`\mu`$ has the sign of $`\sin(\pi L/n)`$, where $`L=\sum_{b_{m_J}>t} e_J`$. The integer $`L`$ changes by one in absolute value at each exterior location. Two successive nonzero sign regions of opposite sign are therefore separated by an entire open interval $`(b_u,b_v)`$ on which $`L`$ is a multiple of $`n`$. The last interval just below $`b_M`$ has a nonzero jump, since there $`|L|=1`$.

Let $`A=\mathop{\mathrm{arcosh}}(3/2)`$ and define the integral polynomials $`C_k(z+z^{-1})=z^k+z^{-k}`$. In each gap where the sign needs to change, choose a positive integer $`k`$ with
```math
                       \frac{A}{vh}\lt k\lt\frac{A}{uh}.
```
Since $`u,v`$ are fixed, this is possible for all sufficiently small $`h`$. On the positive exterior axis $`C_k(t)-3`$ changes sign exactly once, inside the chosen gap. On the compact interval it has absolute value at most five. On the entire exterior support its absolute value is at most $`3+2\cosh(AM/u)`$. Multiplying one such factor for each necessary sign change and choosing an overall sign gives an integral polynomial $`B_h`$. Its degree may depend on $`h`$, while its supremum on the whole support is bounded by a constant depending only on the indices.

The signed measure $`B_h\mu`$ has all moments integral. Its total variation is uniformly bounded, its exterior density has a single sign, and its support still reaches $`b_M`$. Below minus two there is no density. The [signed Fourier gap](a-uniform-spectral-gap-for-positive-integral-moment-measures.md#a-block-approximating-a-fourier-matrix) bounds $`2\mathop{\mathrm{arcosh}}(b_M/2)=2Mh`$ away from zero. This completes the proof.

This correction also works without a discrepancy bound if the total variation of the original signed measure stays bounded. Hence along any Salem sequence tending to one the original variation for every fixed comparison above must grow at least as a positive constant times $`\log(1/h)`$, by the quantitative Fourier bound and the same uniform multiplier bound. The [two-prime exterior sign obstruction](averaging-prime-power-trace-discrepancies-with-integral-moments.md#the-obstruction-to-a-single-product-with-two-congruences) applies to the uncorrected count. Here one uses a varying integral polynomial of bounded size on the support. Whether sufficiently small Salem numbers must meet at least one of these criteria for a bounded choice of indices is open.

## Example in which all four individual comparisons fail

Let $`T=x^4-4x^3-4x^2+9x+4`$. It is irreducible modulo seven and has three roots in $`(-2,2)`$ and one in $`(4,5)`$. Its reciprocal lift is an irreducible degree-eight Salem polynomial since the real trace field has compact embeddings at which $`X^2-tX+1`$ does not split. At the four powers in the example above, exact Sturm counts place all three compact roots of each polynomial in its own interval:
```math
 \begin{array}{c|cccc}
    m&12&6&36&18\\ \hline
    \text{interval}&(-2,-1)&(-1,0)&(0,3/2)&(3/2,2)
 \end{array}
```
The combined discrepancy attains absolute value three and never exceeds it. All four single-axis comparisons attain three as well. For the two dyadic comparisons the individual critical threshold is one, and for the two comparisons at prime power nine it is $`9/4`$. This is cancellation in one simultaneous comparison across distinct primes. [Exact polynomial and series checks](verify_prime_power_trace_discrepancy.gp).

The [continuous signed Fourier theorem](integer-moments-with-finitely-many-rotating-expanding-conjugates.md#continuous-signed-exterior-spectrum-with-boundedly-many-sign-changes) supplies a second proof once the variation estimate is known. The exterior branch is supported on the positive axis with at most $`2^v`$ sign changes. Under $`s=2\mathop{\mathrm{arcosh}}(t/2)`$, the even-indexed trace Chebyshev moments have exactly the required form. This proof only uses the number of sign changes; the open gaps are useful for the explicit integral correction above.

## Positive averages of mixed-prime comparisons

Fix another prime $`p`$ distinct from every $`p_i`$, and use dilations $`a_i=dp^{r+i}`$ for $`0\le i\le k`$, where $`d\ge1`$. In each comparison replace every power $`m_J`$ by $`a_i m_J`$. Choose nonnegative weights $`w_i=j_i/p^r`$ of sum one. The same degree-independent gap follows if the **weighted average** of their compact discrepancies has absolute value at most $`n/2`$ throughout the interval.

Indeed each dilated ratio $`R_i`$ still belongs to $`1+Mu\mathbb Z[[u]]`$, and the ratio at two adjacent dilations is one modulo $`p^{r+1}`$ by the characteristic polynomial congruence at $`p`$. The [averaging argument](averaging-prime-power-trace-discrepancies-with-integral-moments.md#why-the-average-retains-integral-coefficients) at that coprime prime gives $`\prod_i R_i^{w_i}\in1+Mu\mathbb Z[[u]]`$. Its $`n`$th root therefore has all coefficients integral. The compact argument and variation bound are unchanged. At each finite singularity the absolute exponent in this final root is at most $`1/n`$, since the positive weights sum to one and a given power occurs at most once within any one dilated comparison. The exterior roots still occupy a fixed finite list of scaled locations, with at least the last one giving a nonzero jump: the largest positive-weight dilation times $`M`$ occurs only in the top term of that comparison. Relative exponents need no longer be integers, so opposite exterior signs may meet at a single point. There are nevertheless only finitely many sign changes, uniformly in degree. Apply the continuous signed Fourier theorem just cited.
