# Discriminant decay of the entire Salem multiplication packet

Let $`F`$ be the trace field of a Salem number of measure at most a fixed $`B`$, of even degree $`d`$, absolute discriminant $`D`$ and root discriminant $`r=D^{1/d}`$. Use the definite quaternion algebra split at every finite place. For the actual synthesis operator on all joint binary and quaternion class coefficients put $`\Lambda=hL\|\mathcal T\|^2`$ in the probability measure of AC. The following estimates apply to all sufficiently large $`d`$.
```math
 \Lambda\le1500^{-d},\qquad
 \Lambda\le C_B^d/D.                                                   \tag{MC1}
```
In particular $`\Lambda^{1/d}\to0`$ on any such sequence with $`r\to\infty`$. For the permitted retuning of the binary character in DF, whenever its dyadic residue-degree sum $`S=o(d)`$, one has the stronger estimate
```math
 \Lambda\le6000^{-d}.                                                   \tag{MC2}
```
This includes the explicit Eisenstein family of DF. The mean operator obeys all these upper bounds as a restriction of the full map. [Source and normalized multiplication](global-upper-bound-for-the-genus-multiplication-norm.md). [Retuning and dyadic degree sum](dyadic-conductor-and-smaller-orthogonal-frame.md).

## 1. A larger guaranteed cusp height

Retain the height $`H`$ at a rational line for $`z'=4z`$ and $`\omega=(H/D)^{1/d}`$ of GU. At every point some rational line satisfies
```math
 \omega\ge a_d/r^2,\qquad
 a_d=\frac{\pi d}{2((d+1)!)^{1/d}}\ \longrightarrow\ \frac{\pi e}{2}. \tag{MC3}
```
Use the same real rank-$`2d`$ lattice of pairs as in GU, of covolume $`D`$. Write $`l`$ for its shortest Euclidean length. Scale by $`2/l`$ to minimum two. For any point $`y`$ and the $`k>0`$ lattice points $`u_i`$ at distance less than $`\sqrt2`$, the variance identity gives $`\sum|u_i-y|^2\ge k^{-1}\sum_{i<j}|u_i-u_j|^2\ge2(k-1)`$. Thus the sum of the translates of $`(1-|y|^2/2)_+`$ is at most one. Integrating over a fundamental cell gives $`(2\pi)^d/(d+1)!\le(2/l)^{2d}D`$. The product of the squared lengths of the $`d`$ pairs in a shortest vector is at most $`(l^2/d)^d`$. Its nonzero integral coordinate ideal has norm at least one. The height formula in EF9 now gives MC3. This is the elementary Blichfeldt packing argument applied to the cusp lattice.

Set $`\mathcal U=\bigcup_v\{Q_v\ge D^{1/4}\}`$ for the adjusted heights $`Q_v=4^{-d}H_{(a,c/4)}(4z)`$ in GU. In each deep end, $`\omega\ge4r^{-3/4}`$. GU7 and $`(1-e^{-t})^{-1}\le1+1/t`$ bound the degree-root of the nonconstant Fourier sum relative to the constant term by
```math
 e^{o_B(1)}4\pi^2 b r^{-3/2}
         (1+r^{3/4}/(8\pi b))^2,\qquad b=15/4 .
```
The expanded expression is decreasing in $`r`$, with limit $`1/(16b)`$ and value below $`0.51`$ at $`r=58`$. Thus $`G\le2Q_v`$ on every deep end eventually. The scaled original heights in the GU11 proof exceed one since $`D^{1/4}/2^d>1`$ for $`r\ge58`$. The same cusp-width, Parseval and disjointness calculation gives
```math
 \|A_{\mathcal U}\|\le4mR^4(\pi^2 e^2)^{-d}.                          \tag{MC4}
```
Here $`m=hL\|\mathcal B\|^2`$ is the binary norm and $`R=N_F\mathfrak d_{E/F}=\exp(o_B(d))`$, as in GU. The operator $`A`$ is the normalized Gram of the genus mean. On the complementary region use the cusp of MC3, with $`a_d/r^2\le\omega\le4r^{-3/4}`$. Its normalized constant term $`4^{-d}H/D^{3/2}`$ has degree-root at most $`r^{-5/4}`$.

## 2. Dual ideal frequencies keep the discriminant

The GU normalized frequency vectors, before restriction to the signed positive cone, form a real lattice $`\mathcal L`$ of covolume $`\sqrt D`$. It is obtained from the fractional ideal $`\mathcal J`$ by a diagonal map of absolute determinant $`1/N\mathcal J`$, with the prescribed real signs. Its Euclidean dual is the inverse diagonal image of $`\mathfrak D_F^{-1}\mathcal J^{-1}`$. Thus the product of the absolute coordinates of every nonzero vector of $`r\mathcal L^*`$ is at least one. Distinct points of this last lattice cannot occupy a single half-open unit cube.

For $`t>0`$, periodize the function $`e^{-t\|x\|_1}`$ over $`\mathcal L`$. Its one-dimensional Fourier transform in the trace convention is $`(2/t)/(1+(2\pi\nu/t)^2)`$. Poisson summation and centered unit cubes in the dual give
```math
 \sum_{x\in\mathcal L}e^{-t\|x\|_1}
 \le D^{-1/2}\left[\frac2t\left(1+\frac{(rt)^2}{4}\right)\right]^d.   \tag{MC5}
```
In each coordinate use the lower bound $`(|k|-1/2)_+`$ on the absolute value in the cube centered at $`k\in\mathbb Z`$. Summing the dual envelope costs at most $`1+2(rt/(2\pi))^2\sum_{k\ge1}(k-1/2)^{-2}=1+(rt)^2/4`$ per coordinate. This finite bound also proves absolute convergence of the dual series. The continuous, absolutely periodized primal function then equals its uniformly convergent Fourier series, justifying the formula at the origin.

The uniform divisor bound of GU7 gives frequency weight at most $`e^{o_B(d)}\prod_j x_j^{1+\eta}`$ in the signed positive cone, with $`\eta=2/(\sqrt d\log d)`$. Take $`t=\pi\omega`$. The maximum of $`s^{1+\eta}e^{-ts}`$ for $`s>0`$ is $`((1+\eta)/(et))^{1+\eta}`$. Use half of the Fourier exponential for these coordinate maxima and use MC5 on the other half. Since $`r\le4B^2d`$ and $`\omega\ge a_d/r^2`$, the extra $`\eta`$ costs $`e^{o_B(1)}`$ per degree on $`\omega\le1/r`$. The prefactor in GU5 for $`G/D^{3/2}`$, excluding the constant, has degree-root at most $`\pi^2\omega/r^2`$. The resulting nonconstant degree-root is at most
```math
 e^{o_B(1)}\frac{2(1+(\pi r\omega)^2/4)}
                     {e\,\omega r^{5/2}}
 \ \ll_B\ r^{-1/2}\qquad (a_d/r^2\le\omega\le1/r).                   \tag{MC6}
```
For $`1/r\le\omega\le4r^{-3/4}`$ the original GU7 bound suffices. After normalization its degree-root is at most
```math
 e^{o_B(1)}\frac{\pi^2 b}{r^2}
 \left(\omega+\frac1{\pi b}+\frac1{4\pi^2b^2\omega}\right)
 \ll_B r^{-1}.                                                        \tag{MC7}
```
The normalized constant term satisfies the same required $`O(r^{-1/2})`$ bound. By GU2 the norm of the complementary mean Gram is bounded by $`mD`$ times the supremum of $`(G/D^{3/2})^2`$. GU4 bounds $`(mD)^{1/d}`$ by four eventually. With MC4 this proves the $`C_B^d/D`$ estimate for the mean.

## 3. The bounded-root-discriminant constants

On a subsequence with $`r`$ bounded, $`\limsup(mD)^{1/d}\le1/2`$. Indeed AC3 and UL6 at fixed $`\epsilon>0`$ give $`(mD)^{1/d}\le(1/2+o(1))K_\epsilon r^\epsilon\zeta_F(1+\epsilon)^{2/d}`$. LF7 makes the zeta factor tend to one at fixed $`\epsilon`$, and $`K_\epsilon\to1`$ as $`\epsilon\downarrow0`$. The eventual discriminant bound is $`r\ge58`$. [Binary and conductor constants](uniform-hilbert-packet-damping.md). [Sparse Euler products and discriminant lower bound](relative-lvalue-damping.md).

Use the expression on the left of MC7 for the entire interval $`[a_d/r^2,4r^{-3/4}]`$, where GU7 applies. The function in parentheses is convex, so it suffices to check both endpoints. Omitting the common $`e^{o_B(1)}`$ they give, respectively,
```math
 \frac{\pi^2 b a_d}{r^4}+\frac{\pi}{r^2}+\frac1{4ba_d},
 \qquad
 \frac{4\pi^2 b}{r^{11/4}}+\frac{\pi}{r^2}+\frac1{16b r^{5/4}} .
```
Both are below $`0.017`$ eventually using $`4.2\le a_d\le4.4`$, $`r\ge58`$ and $`\pi<22/7`$. The normalized constant-term base $`r^{-5/4}`$ is smaller. Thus the complementary mean Gram has degree-root limsup at most $`(0.017)^2/2=0.0001445`$. MC4 gives a deep-region base at most $`1/(116\pi^2e^2)<0.00012`$. The complete mean satisfies the larger bound.

## 4. Centered coefficients and the actual dyadic level

The old SU9 bounded the binary evaluation functional using $`80^d\sqrt D`$ times its volume and level factors. The proof of SU4 and SU8 already gives the sharper maximum $`\max(80^d,2\cdot9^d\sqrt D)`$. The first alternative is an embedded real group neighborhood. The second is a cusp band, including its possible covering multiplicity. Keeping these two bounds separately in AC4–AC8, and using SU12, gives for every fixed $`\epsilon>0`$
```math
 hL\|T_{\rm c}\|^2
 \le (40\pi)^d D^{-5/2+\epsilon}
   \max(D^{-1/2},2(9/80)^d)\exp(o_{B,\epsilon}(d)).                 \tag{MC8}
```
This follows by dividing the new maximum by $`80^d\sqrt D`$ in the former evaluation constant. That constant enters AC7 linearly. The estimate is simultaneous in all binary inputs and centered quaternion coefficients. [SU4, SU8–SU12](binary-multiplier-and-centered-covariance.md). [Full tensor covariance AC4–AC10](all-binary-genus-covariance.md).

MC8 with $`\epsilon=1/2`$ proves the complementary $`C_B^d/D`$ bound for the centered map. On a bounded-$`r`$ subsequence extract a further subsequence $`r\to r_0\ge58`$, and let $`\epsilon\downarrow0`$ after the degree limit. The degree-root limsup of MC8 is at most
```math
 \max\left(\frac{40\pi}{r_0^3},\frac{(9/2)\pi}{r_0^{5/2}}\right)
 <1/1500 .                                                           \tag{MC9}
```

For the DF choice, at each dyadic place the actual binary finite function is periodic modulo $`\pi_v^{n_v}O_E`$ with the exponent of DF Section 1. Write $`\delta_v=v(\mathfrak d_{E/F})`$. Its relative trace Fourier transform is supported on $`\pi_v^{-n_v}\mathfrak D_{E/F}^{-1}`$ with the conjugation appropriate to the norm plane. Its norm values have $`F`$-valuation at least $`-2n_v-\delta_v`$. Therefore the lower unipotents at depth $`2n_v+\delta_v`$ fix the vector. Integral upper unipotents fix it and the scalar diagonal character is unchanged, exactly as in SU1. These assertions use the same conjugated additive character as SU1, which removes the absolute different. At odd places keep the old level. The new binary line stabilizer has reciprocal volume at most
```math
 4^d\,2^{2S}\exp(o_B(d)).                                            \tag{MC10}
```
In fact DF gives $`n_v=e_v+(e_v\bmod2)`$ for unramified or split places and $`n_v\le e_v+\delta_v`$ at ramified ones. Thus the total dyadic norm of the level is at most $`4^d2^{2S}R^3`$ and the odd ramified levels also cost $`\exp(o_B(d))`$. The local index factors $`1+q_v^{-1}`$ have subexponential product. When $`S=o(d)`$, replacing SU2's $`16^d\exp(o_B(d))`$ by MC10 saves $`4^d`$ in the bound (MC8). This replacement concerns the binary supremum estimate only, so the level used to integrate the product and the original joint probability norm can be retained.

AC10 adds the two positive output Grams. On bounded-$`r`$ subsequences use the mean bound of Section 3 and MC9, dividing the latter by four for DF with $`S=o(d)`$. Explicitly $`40\pi/58^3<1/1500`$, $`(9/2)\pi/58^{5/2}<1/1500`$ and $`0.0001445<1/6000`$. On subsequences tending to infinite $`r`$ the established $`C_B^d/D`$ estimate gives degree-root zero. Any sequence violating MC1 or MC2 would have a subsequence of one of these two kinds. The strict margins therefore prove both assertions.

## 5. What the upper bound decides

The $`128^{-d}\exp(-o(d))`$ lower target from DF4 exceeds the full available mass even on its explicit bounded family. With the radius held fixed, the exponential cost coefficient in PN9 before multiplying by any geometric frame dimension is $`3/(512\pi^3)>1/6000`$ for the finite-split source. Thus even substituting a unit frame bound into that particular fixed-radius upper estimate would leave its comparison scale above MC2. The lower bound from a growing geometric collar is a separate factor. The conclusions concern the actual operators in this construction and do not produce a sequence of Salem numbers approaching one.

## 6. Consequence for the singular values of the toric operator

For the genus mean alone, write $`m_{\rm gen}=hL\|T_{\rm m}\|^2`$. Section 3 gives a degree-root limsup at most $`0.0001445<1/6900`$ on every bounded-root-discriminant subsequence. Section 2 gives degree-root zero whenever $`r\to\infty`$. Thus $`m_{\rm gen}\le6900^{-d}`$ eventually throughout the even-degree finite-split source. The genus mean has the discriminant bound in MC1 as well.

In the original toric pairing $`P=\mathop{\rm tr}(W^*S)>0`$ put $`B_*=4^d\sqrt{hL}\,P/D`$, as in GU12. Since $`S=D T_{\rm m}`$ up to isometries, trace duality gives $`P\le\|W\|_1 D\sqrt{m_{\rm gen}/(hL)}`$. In particular,
```math
 \frac{\mathop{\rm tr}\sqrt{W^*W}}{B_*}
 \ge \max\left\{\left(\frac{\sqrt{6900}}4\right)^d,
                \left(\frac{\sqrt{r/C_B}}4\right)^d\right\}.          \tag{MC11}
```
The first base exceeds 20.7. The second grows without bound on any sequence with root discriminant tending to infinity. This concerns the sum of singular values in the original metric. Determining its share in a fixed number of eigenvectors requires a further estimate. [Trace pairing and normalization](global-upper-bound-for-the-genus-multiplication-norm.md). [Finite part and relative singular-value tail](fourier-tail-of-the-full-toric-operator.md).

## Written-proof review

Two independent readers checked MC1–MC10 at SHA-256 c71a39fdc9829259950618b897cd778e4a629e7212f4a0202d84ded0bbbf1ac7, including the mean and centered terms and the dyadic level. An independent reader checked the appended MC11 against the original trace normalization at SHA-256 92658d959db3e4ce62da5cc1cb0041b267b14cd3b91f678f25fa5f67f36b1f0c.
