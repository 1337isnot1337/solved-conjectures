# Recovering exact unit-marked shell counts from a bounded Laplace spectrum

In the principal full-level Salem packet, fixing the marked unit $`1_E`$ puts the feet of the perpendiculars with this common tangent in compact hyperbolic four-orbifolds $`O_C=\Gamma_C\backslash\mathbb H^4`$. Let $`x_i,x_j`$ be the marked center representatives on one such component and $`w_i,w_j`$ their stabilizer orders. For $`h>1`$ let $`N_{ij}(h)`$ count the **distinct points** of $`\Gamma_C x_j`$ at distance $`\mathop{\rm arcosh}h`$ from a fixed lift of $`x_i`$. This includes self-translates. Choose Laplace eigenfunctions $`\phi_\ell`$ orthonormal for hyperbolic volume. For any $`H\ge2`$ there is an absolute $`C`$ such that the data

```math
 \{\lambda_\ell,\ (\phi_\ell(x_i))_i:
                 \sqrt{\lambda_\ell}\le C H\log(2H)\}
 \tag{SRF1}
```

on the components, together with the arithmetic candidate heights and $`w_i`$, determine **every integer** $`N_{ij}(h)`$ for $`1<h\le H`$. Each is obtained by rounding a finite spectral sum. The height bound and the approximation error are uniform in the field and the number of records. Sums over a multiple eigenvalue use its entire eigenspace. [Marked quotient and stabilizers](spectral-tail-of-the-unit-marked-perpendicular-count.md#the-ordinary-count-and-the-volume-of-each-component).

## Arithmetic isolation and the overlap of two balls

By (UT2), the candidate height is $`h=1+2k_0`$ with $`k\in O_F,\ k_0>0,\ -1<k_\sigma<0`$ at the compact embeddings, and $`\mathfrak r\mid(k(k+1))`$. These form a finite list through $`H`$ by a lattice box. Differences of distinct $`k`$'s have nonzero integer norm and all compact absolute values at most one. Hence any two candidate heights are at least two apart, even across the upper endpoint $`H`$. The same norm bound applied to $`k(k+1)`$ gives $`h^2\ge1+4^d N\mathfrak r`$. Distinct lifted centers are therefore uniformly separated. [Parametrization, spacing and separation UT2–3](saturated-unit-orthogonal-perpendiculars.md#exact-integral-parametrization).

Take $`b=1/[64(1+H)]`$. Let $`f_0`$ be the normalized $`L^2(\mathbb H^4)`$ indicator of a radius-$`b/2`$ ball, viewed as a radial function. Choose an integer $`m`$ below, put $`u=b/(4m)`$ and let $`T_u`$ be convolution by a smooth nonnegative radial probability kernel of radius $`u`$. Set $`f=T_u^m f_0`$ in hyperbolic space. This bump is supported in radius $`3b/4`$ and equals the original constant value, comparable to $`b^{-2}`$, throughout the radius-$`b/4`$ ball. On the quotient let $`U_0 e_i`$ be the sum of the $`f_0`$ bumps at the distinct lifts of $`x_i`$ multiplied by $`\sqrt{w_i}`$. The columns are orthonormal because the balls are disjoint and quotient integration about $`x_i`$ divides by $`w_i`$. Set $`U=T_u^mU_0`$ using the periodized convolution on each component.

Let $`S_R`$ be probability spherical averaging at $`R=\mathop{\rm arcosh}h`$. If it joins any two bump supports, their centers have distance within $`2b`$ of $`R`$. The corresponding distance cosine differs from $`h`$ by at most $`2b e^{2b}H<1`$. Hence only the desired shell contributes. With $`x,y`$ two points of $`\mathbb H^4`$ at distance $`R`$, set $`a(h)=\langle S_R f_y,f_x\rangle_{\mathbb H^4}`$. Unfolding on the quotient gives

```math
 \langle S_R Ue_j,Ue_i\rangle
              =\sqrt{w_j/w_i}\,N_{ij}(h)\,a(h),\qquad
 a(h)\ge c(b/H)^3 .
 \tag{SRF2}
```

For the lower bound integrate first over the ball of radius $`b/16`$ about $`x`$. From each of its points, the geodesic in the direction of $`y`$, followed for length $`R`$, finishes within $`b/16`$ of $`y`$. A cap of directions of angular radius $`c_1 b/\sinh R`$ still finishes inside its $`b/4`$ plateau. This follows from the angular line element $`\sinh R\,d\omega`$ on that sphere. The cap has probability at least $`c_2(b/H)^3`$; the two plateau values and the volume of the first ball give a constant lower factor. Nontrivial candidate heights have $`R>1`$.

## Uniform spectral truncation and integer rounding

Take the radial kernel of $`T_u`$ proportional to $`\zeta(r/u)`$ for a fixed smooth nonnegative bump of positive integral that is constant near zero and vanishes near one. Its hyperbolic $`L^1`$ norm is one and the $`L^1`$ norm of its radial Laplacian is at most $`C_0/u^2`$; use $`\partial_r^2+3\coth(r)\partial_r`$ and polar volume. Periodizing its Laplacian and integrating its absolute value in either variable gives the same operator norm bound by Schur's test. Radial convolution commutes with the Laplacian. Thus with $`P`$ denoting the spectral projector through $`K^2`$, one has $`\|(1-P)T_u\|\le C_0/(Ku)^2`$. Choose $`K=\sqrt{2C_0}/u`$. Since $`S_R`$ commutes with $`P`$ and is a contraction, the error satisfies

```math
 \|U^*S_R U-U^*P S_R P U\|\le4^{-m}.
 \tag{SRF3}
```

Indeed each of the two factors $`(1-P)T_u^mU_0`$ has norm at most $`2^{-m}`$. Choose $`m=\lceil C_3\log(2H)\rceil`$ with a sufficiently large absolute constant. The bounds $`2\le w_i\le2\max(60,16d^2)^2`$, and $`d\log2\le\log H`$ whenever the candidate list is nonempty, give $`4^{-m}\sqrt{w_i/w_j}/a(h)<1/4`$. This choice proves the cutoff in (SRF1). [Proper stabilizer bound QRC1](ordinary-counts-and-stabilizers-of-quaternion-records.md#finite-rotations).

Write $`\Phi_\lambda(r)`$ for the hyperbolic four-space spherical function normalized by $`\Phi_\lambda(0)=1`$, with Laplace eigenvalue $`\lambda`$, and $`\widehat f(\lambda)=\int_{\mathbb H^4} f(r)\Phi_\lambda(r)\,dx`$. Radial averaging of each eigenfunction about $`x_i`$ gives $`\Phi_{\lambda_\ell}(r)\phi_\ell(x_i)`$. Thus (SRF2–3) recover the integer as the nearest integer to the real part of

```math
 \frac{1}{w_j a(h)}
  \sum_{\lambda_\ell\le K^2}
   |\widehat f(\lambda_\ell)|^2\Phi_{\lambda_\ell}(R)
                    \phi_\ell(x_i)\overline{\phi_\ell(x_j)} .
 \tag{SRF4}
```

Here $`a(h)`$ and the transforms are determined by the two universal hyperbolic kernels, with their dependence on $`H,m`$ as above. For example in the icosian model the first marked height is $`7+10\varphi`$ and its known distinct-center count is 120. Formula (SRF4) specifies its recovery from pointwise spectral data; the arithmetic computation of 120 uses the norm-one icosians. [Icosahedral first marked shell](saturated-unit-orthogonal-perpendiculars.md#a-first-shell-in-the-icosian-example).

For each height, summing the recovered integers over the source labels yields the actual unsmoothed shell row on the targets. One can therefore form its genus Gram and the orthogonal projection onto all such rows through $`H`$. In particular, for any physical principal centered adjoint $`p`$, if $`\Pi_H`$ denotes this projection onto the *uncentered* rows, the energy of $`p`$ on records whose individual radius exceeds $`\mathop{\rm arcosh}H`$ is at most $`\|(1-\Pi_H)p\|_\pi^2`$. Every row vanishes there by doubling a unit-marked perpendicular to a self-return. This finite spectral description of $`\Pi_H`$ leaves its overlap with $`p`$ to be estimated. Returns with other tangent markings can also constrain the collars. [Physical shell projections](shell-counts-in-the-centered-period-adjoint.md#a-bound-for-every-output-and-any-finite-set-of-shells). [Doubling a perpendicular](individual-collars-from-quaternion-fourier-coefficients.md#doubling-any-perpendicular).
