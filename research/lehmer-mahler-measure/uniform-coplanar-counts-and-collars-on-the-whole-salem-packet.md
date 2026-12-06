# Uniform coplanar counts and simultaneous collars on the whole Salem packet

Let $`N_{J,i}(H)`$ count the incoming coplanar perpendiculars of distance cosine at most $`H`$ at a given target binary ideal $`J`$ and quaternion record $`i`$, from the entire full-level packet, modulo pure target translations. Include self-returns. Write $`V=V_4(\mathop{\mathrm{arcosh}}H)`$. Keep the bounded Salem measure, even trace degree, finite-split quaternion hypotheses and suppose $`d,D^{1/d}\to\infty`$, with $`D`$ the absolute trace-field discriminant. For fixed $`\eta>0`$ and $`K>1+\eta`$ there is $`c>0`$ such that uniformly for $`D^{1+\eta}\le H\le D^K`$ and every binary label $`J`$,
```math
       \left\|\frac{D^2 N_{J,i}(H)}{V}-D^2c_J\right\|_{L^2(i)}
                       \le D^{-c}.                                    \tag{WC1}
```
Here $`c_J`$ is the explicit sum of direction intensities in (CR6). One may use the full proper quaternion probability or the conditional right-order probability in the Brandt model. This is an absolute error on the natural $`V/D^2`$ scale. It becomes a relative power saving, for example, for all $`J`$ admitting a timelike direction of (CR1) with $`N\mathfrak q=D^{o(1)}`$, since that single direction gives $`D^2 c_J\ge D^{-o(1)}`$. At smaller cutoffs, counting both ranks yields simultaneous collars of radius $`b\log D`$ for every fixed $`0<b<3/10`$ on all but a power-saving fraction of quaternion records **in every binary class at once**. All distinct lifts of all the retained records are separated, including across different binary labels. [Exact parametrization, local source switches and fixed-field density](counting-coplanar-returns-from-every-binary-label.md).

## The divisor sum at finite height

Put $`\mathfrak u=\mathfrak q\mathfrak a`$, where $`\mathfrak q`$ is the directional ideal and $`\mathfrak a`$ the divisor in the expansion of the mean of (CR3). For each such factorization there are at most $`2\cdot2^{\omega(\mathfrak q)}`$ normal-line orbits, and $`k`$ ranges over $`2^{\omega(\mathfrak u)}`$ residue classes modulo $`\mathfrak u`$. Thus the total number of combinations at a fixed $`\mathfrak u`$ is at most $`2\tau_F(\mathfrak u)^3`$. Denote this upper bound by $`B(\mathfrak u)`$. The mean weight before the inner sum over $`k`$ equals $`|N_{F/\mathbb Q}(k(k+1))|/(M N\mathfrak u)`$. Only $`N\mathfrak u\ll H^2`$ occur, and the numerator is at most $`H^2`$. In a single residue the Gaussian interval estimate GI1 bounds the number of such $`k`$ by
```math
                   C^d\left(1+\sqrt{H/N\mathfrak u}
                                 +H/(\sqrt D N\mathfrak u)\right).
```
Take $`Z=D^{\eta/4}`$. After division by $`V/D^2`$ the part with $`N\mathfrak u>Z`$ is bounded, up to $`C^d`$, by
```math
 \frac{\sqrt D}{H}\sum_{N\mathfrak u\ll H^2}\frac{B(\mathfrak u)}{N\mathfrak u}
 +\sqrt{\frac D H}\sum_{N\mathfrak u>Z}\frac{B(\mathfrak u)}{(N\mathfrak u)^{3/2}}
 +\sum_{N\mathfrak u>Z}\frac{B(\mathfrak u)}{(N\mathfrak u)^2}.      \tag{WC2}
```
For any fixed $`e>0`$ one has $`\sum B(\mathfrak u)/(N\mathfrak u)^{1+e}\le C_e^d`$ by Euler products and $`\zeta_F(1+e)\le\zeta(1+e)^d`$. Indeed $`(j+1)^3\le\binom{j+7}{7}`$ in each local factor. Thus the three sums in (WC2), without their prefactors, are bounded by $`C_e^d H^{2e}`$, $`C_e^d Z^{-1/2+e}`$ and $`C_e^d Z^{-1+e}`$. Taking $`e`$ small in terms of $`K,\eta`$ gives a power saving. The last sum bounds the tail of the predicted main term as well, since the zero Fourier coefficient in each residue supplies its additional factor $`1/N\mathfrak u`$. [Translated boxes GI1](gaussian-interpolation-for-short-perpendiculars.md). [The exact ideal divisor expansion](counting-coplanar-returns-from-every-binary-label.md#density-summed-over-all-normal-directions).

## The main term and the variation among quaternion records

For $`N\mathfrak u\le Z`$ use $`w=1+2k`$ and scale its primary coordinate by $`H^{-1}`$. At the compact places the norm weight in (CR5), after taking out its fixed factors, is the product of $`(1-w_\sigma^2)_+`$. Each of these compact bumps has Fourier transform bounded by $`C(1+|t|)^{-2}`$ and integral $`4/3`$. On the primary coordinate the remaining function is $`(x^2-H^{-2})\mathbf1_{[1/H,1]}(x)`$. It can be sandwiched above and below by nonnegative smooth functions with integral error $`O(\epsilon)`$ and Fourier bounds $`C\epsilon^{-2}(1+|t|)^{-2}`$ at $`\epsilon=D^{-\eta/16}`$. For example convolve the supremum and infimum of the function on an $`\epsilon`$-neighborhood of each point with a unit-mass bump of support $`[-\epsilon,\epsilon]`$. The integral discrepancy follows from bounded variation, and the convolution controls the second derivative in integral norm. Its original integral is bounded below by a positive constant throughout the range considered.

Sum the product over the arithmetic translate of $`2\mathfrak u`$. Each nonzero frequency of the resulting dual lattice has product of absolute coordinates at least
```math
                       J_0=\frac{H}{2^d D N\mathfrak u}.
```
This is the codifferent norm bound with the reciprocal primary scaling. In a dyadic frequency box with coordinate levels summing to $`j`$, nonzero frequencies require $`2^j\ge J_0`$, and there are at most $`C^d 2^j/J_0`$ frequencies there by primary spacing of differences. The product of the Fourier factors is at most $`C^d\epsilon^{-2}2^{-2j}`$. Summing over all coordinate levels, using $`\sum_{a_1,\ldots,a_d\ge0}2^{-(\sum a_l)/2}\le C^d`$, bounds the relative nonzero contribution by $`C^d\epsilon^{-2}J_0^{-3/2}`$. Absolute Fourier summability also justifies Poisson summation for the compact bumps, for instance by smoothing first. Since $`J_0\ge D^{3\eta/4-o(1)}`$, each small-modulus count equals its unsmoothed zero coefficient with relative error at most $`D^{-c_1}`$ for some $`c_1>0`$. [Dual box estimate and Fourier argument](realized-rank-one-perpendiculars.md#a-uniform-lower-estimate-in-a-translated-box).

The zero coefficients sum to $`c_J V`$, with the exact primary integral and the compact Euler factors of CR6. Their normalized sum is at most $`C^d`$ by convergence of $`\sum B(\mathfrak u)/(N\mathfrak u)^2`$. Combining the small-modulus estimate with both tails in (WC2) proves the asserted absolute power saving for the mean, uniformly in $`J`$.

For a fixed $`k`$ only $`\mathfrak q\mid(k(k+1))`$ occur. The number of possible lines above those divisors is at most $`2\tau_F((k(k+1)))^2\le C_{B,K}^d`$ by the polynomial-discriminant divisor estimate. For each line the exact Brandt row, centered by its mean, has conditional $`L^2`$ norm at most $`C_{B,K}^d H D^{-3/4}`$, since the effective norm (CR5) is at most $`H^2`$. The means on right orders agree. There are at most $`C^dH/\sqrt D`$ choices of $`k`$ by GI1 at $`H\ge D`$. The triangle inequality therefore bounds the centered $`L^2`$ norm of the count by $`C_{B,K}^dH^2D^{-5/4}`$, or $`C_{B,K}^dD^{3/4}/H`$ on the scale of (WC1). This proves (WC1). [Conditional Brandt row estimate](endpoint-distribution-of-all-parallel-tangent-perpendiculars.md#uniform-control-of-the-variation). [Uniform divisor estimate SM2](second-moment-of-realized-rank-one-returns.md).

Averaging over the uniformly distributed binary labels gives a relative power saving for the **full packet mean**, including when $`|\mathcal S|/h`$ is small. For each primitive coefficient ideal, the number of lines summed across targets is at most $`|\mathcal S|`$ by (CR9). Thus in (WC2), in its zero-mode tail, and in the total mass of its small-modulus zero coefficients one can keep a common factor $`|\mathcal S|/h`$ after binary averaging. The fixed normalization is $`V/D^2`$. The predicted average on this scale is at least $`(|\mathcal S|/h)\exp(-O_B(d))`$ by the marked-direction term in (CR9). Cancelling the factor proves
```math
 \frac{\mathbb E_{J,i}N_{J,i}(H)}{V h^{-1}\sum_J c_J}
                      =1+O_{B,\eta,K}(D^{-c_2})                       \tag{WC5}
```
for some $`c_2>0`$ in the same range as (WC1). The centered quaternion deviations need not have this extra factor in their root-mean-square norm.

## Disjoint collars when every binary class is present

Let $`P_J`$ denote the minimum of $`N\mathfrak q`$ among the timelike directions of (CR1). For $`1\le H\le D`$ the same divisor count gives
```math
      \mathbb E_\pi N_{J,i}(H)
               \le C_B^d D^{-3/2}H^{5/2}/P_J .                         \tag{WC3}
```
Indeed GI1 gives at most $`C^d\sqrt H`$ signed heights. Each supports at most $`C_B^d`$ normal lines as above. The full mean of each exact row is at most $`C_B^dH^2/(M P_J)`$ since $`N\mathfrak m\le H^2/P_J`$ and $`\sigma_1(\mathfrak m)\le N\mathfrak m\,\tau_F(\mathfrak m)`$.

For skew returns use the binary coefficient norms $`U=N(a),V=N(b)`$ and $`w=U-V`$. They are integral in every source and target class. The height bounds give $`O(C^d\sqrt H)`$ choices of $`w`$, and for fixed $`w`$ at most $`C^d(1+H+H^2/\sqrt D)`$ choices of $`U`$ by GI1, because at compact places both have bounded coordinates. The integral $`E`$-ideals
```math
                   (a) I J^{-1},\qquad (b)\bar I J^{-1}
```
have relative norms $`(U),(V)`$. Each norm pair thus gives at most $`C_B^d`$ ideal pairs for polynomial $`H`$. Crucially, fixing the first ideal and the **element** $`U`$ determines the source torus label if there is any solution: comparing two solutions gives $`I'/I=(a/a')`$ with $`N(a/a')=1`$. Choose one ideal representing that class, adjusting via a norm-one isometry; the resulting generators for fixed ideals and element norms differ only by norm-one units. The two translation actions leave only boundedly many sign and parity choices. This counts all sources over fixed $`J`$ without multiplying by the size of the binary class group. The mean per binary map is bounded by $`C_B^d D^{-5/2}H`$ by the effective two-vector discriminant calculation NL1 on the source pseudo-basis. Hence the mean number of skew arcs at any target label, summed over all incoming labels, is at most
```math
           C_B^d D^{-5/2}H^{3/2}(1+H+H^2/\sqrt D)
                    \qquad (1\le H\le D).                              \tag{WC4}
```
Here all counts are over actual lift orbits, so overcounting an orientation in the upper bound is harmless. [Separate integrality and angular ranges](integral-binary-coefficients-and-coplanar-axis-counts.md). [Pseudo-basis Gram bound for every binary label](skew-returns-for-arbitrary-binary-ideal-labels.md#the-quaternion-mean-for-a-single-binary-map).

At $`H=D^\theta`$ for fixed $`0<\theta<3/5`$, (WC3)–(WC4) show that the probability of any incident perpendicular, including a self-return, is at most $`D^{-c_\theta}`$ in **each** target binary class, with $`c_\theta>0`$ independent of the class. A record incident to one contributes at least one incoming pure-translation orbit. Reversing the direction of a perpendicular gives an incoming orbit at the other endpoint. Retain every geometric record with no such incident arc from anywhere. Its distinct lifts and those of all the other retained records have disjoint open tubes of radius $`\tfrac12\mathop{\mathrm{arcosh}}D^\theta`$. This gives the claimed coefficient $`b<3/10`$ simultaneously. On any class with $`P_J\ge D^\rho`$ the same omission estimate holds through every $`\theta<\min(6/7,(3+2\rho)/5)`$; in particular this can be applied simultaneously to any collection satisfying that bound. The estimate concerns the probability in individual binary classes and gives no lower bound on how often $`P_J`$ is large. The period lower bound at the much larger radii required for a Salem gap remains open.

There is a second improvement for joint probability. When $`|\mathcal S|/h\le D^{-\rho}`$, the bad fraction in the full joint probability has a power saving up to the same $`\theta<\min(6/7,(3+2\rho)/5)`$. For each fixed $`k`$, sum the eligible primitive ideals over divisors of $`(k(k+1))`$. Each ideal occurs at most $`|\mathcal S|`$ times across the entire set of targets. This inserts the factor $`|\mathcal S|/h`$ in the binary average of the bound (WC3) with $`P_J`$ replaced by one. The skew bound (WC4) is uniform. This version allows the retained fraction to differ between binary classes.
