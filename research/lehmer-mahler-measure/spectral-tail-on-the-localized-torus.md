# A singular-value cutoff on the localized Salem torus

Let $`W:X\to Y_Z`$ be the [toric dual operator](polynomial-cutoff-on-the-binary-torus.md)
for the binary-times-genus multiplication operator $`S`$. Its relevant
norm is the trace norm, since $`P=\mathrm{tr}(W^*S)`$ pairs it with
the operator norm of $`S`$. Restriction of scalars realizes
$`\mathrm{Res}_{F/\mathbb Q}\mathrm{SL}_2`$ over one base field,
with real points $`\mathrm{SL}_2(\mathbb R)^d`$. Using this presentation
with the same Petersson metric preserves the singular values. Viewing
the complex Hilbert spaces as real ones repeats each singular value
twice, so we retain the complex counting convention.

## What holds independently of dimension for the original operator

Write $`s_j`$ for the singular values in decreasing order, extended by
zeros. The eigenvalues of $`W^*W`$ are $`\lambda_j=s_j^2`$. From the
rank-one integral and its finite total trace norm $`\mathcal J`$ in
the toric-dual note one obtains
```math
 s_j\le\mathcal J/j,\qquad
 \sum_{j>r}\lambda_j\le\mathcal J^2/(4r)\qquad(r\ge1).
```
Indeed the first $`r`$ singular values each dominate $`s_{r+1}`$, and
$`\sum_{j>r}s_j^2\le s_{r+1}(\mathcal J-rs_{r+1})`$. The relevant
tail for the genus bound is $`\sum_{j>r}\sqrt{\lambda_j}`$.

Even on one circle a dimension-free bound on the trace norm alone
cannot make this latter tail uniformly small. For a model take
$`N`$ orthonormal basis functions $`b_j(s)=e^{ijs}/\sqrt N`$,
$`1\le j\le N`$, giving their span the inner product that makes them
orthonormal. Use these same functions for the binary and output bases,
take genus factor and character equal to one, and let $`S`$ send
each input basis vector to the corresponding output basis function.
Then $`K=\kappa=1`$, and integrating the rank-one evaluation matrix
on the circle gives $`W=I_N/N`$ by Fourier orthogonality. Its trace
norm is one and its tail after $`r\le N`$ is $`1-r/N`$.
This model tests the dimensional inference alone. The arithmetic
construction below provides additional structure.

There is also a bound for the trace-norm tail of this very $`W`$ using
a matrix determined by the binary forms alone. In the orthonormal
character basis set $`q(t)=(\overline{b_\nu(t)})_\nu/\sqrt{K(t)}`$
where $`K>0`$, and define
```math
 C_b=\int_A q(t)q(t)^*\,d{\rm prob}(t),\qquad
 H_b^2=\int_A\kappa_Z(t)/K(t)\,d{\rm prob}(t).
```
Here $`C_b`$ is positive with trace one, and $`H_b`$ is finite on
the fixed source by the jet cancellation. Write $`\gamma_j`$ for the
decreasing eigenvalues of $`C_b`$. Then
```math
 W^*W\preceq H_b^2 C_b,\qquad
 \sum_{j>r}\sqrt{\lambda_j}\le H_b
          \sqrt{\sum_{j>r}\gamma_j}.
```
Indeed, off the null set the integrand for $`W`$ is
$`a(t)q(t)^*`$ with $`\|a(t)\|=\sqrt{\kappa_Z(t)/K(t)}`$.
Cauchy–Schwarz applied to $`Wx`$ gives the first inequality.
Let $`\Pi_r`$ project onto the leading eigenspace of $`C_b`$ of
dimension $`r`$. The rank-one trace-norm formula and Cauchy–Schwarz give
$`\|W(I-\Pi_r)\|_1\le H_b(\int\|(I-\Pi_r)q\|^2)^{1/2}`$.
The integral is the indicated eigenvalue tail, and $`W\Pi_r`$ has
rank at most $`r`$. This provides a test for spectral concentration
on the full torus without changing the original dual.

There is a finite-matrix upper bound even before localization.
Take $`n`$ independent Haar points, write
$`Q_n=n^{-1}\sum_{i=1}^n a(t_i)q(t_i)^*`$, and put
$`D_n=\mathbb E\|Q_n\|_1`$. For any $`1\le r\le h`$, set
$`\eta_r=\sum_{j>r}\gamma_j`$. Then
```math
 \|W\|_1\le D_{n+1}\le D_n,\qquad
 D_n-\|W\|_1\le H_b\bigl(\sqrt{r/n}+\sqrt{\eta_r}\bigr).
```
Jensen's inequality applied to $`\mathbb E Q_n=W`$ proves the lower
estimate. The average of the $`n+1`$ normalized leave-one-out
matrices equals $`Q_{n+1}`$, proving monotonicity by convexity and
exchangeability. The projection is fixed before drawing the sample.
Independence gives
$`\mathbb E\|(Q_n-W)\Pi_r\|_{\rm HS}^2\le H_b^2/n`$ by the exact
second-moment identity in the matrix Hilbert space. Its rank is at
most $`r`$, so its expected trace norm is at most
$`H_b\sqrt{r/n}`$. The expected trace norm of $`Q_n(I-\Pi_r)`$ is
at most $`\int\|a\|\|(I-\Pi_r)q\|\le H_b\sqrt{\eta_r}`$.
Finally $`\|W\Pi_r\|_1\le\|W\|_1`$. Combining these three bounds
proves the error estimate.

Each sample norm in $`D_n`$ is the trace of the square root of a
matrix of size $`n`$, divided by $`n`$, by the Gram formula below.
Thus an upper estimate on this **expectation** at the required scale
already bounds the original $`W`$. A single favorable sample does
not establish it. Taking $`r=h`$ gives convergence for each fixed
source. A bound on the binary covariance tail and on $`H_b`$ can give
a smaller sample size without introducing the ambient dimension.

## A single circle suffices for the original multiplication operator

The [one-branch positivity argument](positive-period-on-one-archimedean-branch.md)
gives a specified branch $`A_U`$ of primary period $`T=mL`$, with
strictly positive period $`P_U`$. Choose its finite unit group
$`U`$ to fix all the evaluation data including the whole finite
dimensional output space. Use the jet-vanishing space $`Y_Z`$ of the
toric-dual note; all relevant products still belong to it. On this
branch write $`K=\sum_\nu |b_\nu|^2`$, and let $`v_{Z,t}`$ represent
evaluation on $`Y_Z`$. The integrand is the operator with columns
```math
 F(t)e_\nu=
 \frac{b_\nu(t)\overline{\lambda(jt)}}{K(t)}v_{Z,t}.
```
Define $`W_U=\int_{A_U} F(t)\,d{\rm prob}(t)`$.
As before $`\mathrm{tr}(W_U^*S)=P_U`$.

The matrix itself, including its phases, is constant in the definite
angular coordinates. In fact a binary value transforms by the
weight-one phase, each evaluation Riesz vector by the conjugate of
the weight-three phase, and the compensating character in the period
makes their product with $`\overline{\lambda}`$ invariant. Equivalently,
the scalars $`G(t)\overline{b_\nu(t)}\lambda(jt)`$ for $`G\in Y_Z`$
have total weight zero by TP9. The finite $`U`$ action is trivial.
Thus $`F`$ is one periodic matrix function of the real primary
logarithm, of period $`T`$, and its integral is $`T^{-1}\int_0^T F(s)\,ds`$.

The integrand extends real-analytically across each common zero.
Indeed, in orthonormal coordinates an entry is a constant choice of
weight trivializations times $`b_\nu(s)\overline{g_i(s)}\,
\overline{\lambda(js)}/K(s)`$, with $`g_i\in Y_Z`$. At a real zero
of least binary order $`q`$, the two numerator factors each vanish
to order at least $`q`$ by the jet conditions. The denominator
vanishes to order exactly $`2q`$, so the quotient is real analytic.
Here $`\lambda(js)`$ abbreviates the character on the branch at
coordinate $`s`$. At every real point the extended matrix has rank at
most one, by continuity of its two-by-two minors.

Compactness of the circle and finite dimensionality now provide some
strip $`|\Im s|\le a`$ of holomorphic extension, with
$`M_a=\sup_{|\Im s|\le a}\|F(s)\|_1<\infty`$.
This uses real analyticity of the quotient after the real zeros have
been removed. Other zeros of its analytic denominator can restrict
the available width. Both $`M_a`$ and $`a`$ refer to this source.

## Trace-norm error and a finite Gram matrix

With $`r\ge1`$ equally spaced samples on the circle let
```math
 W_{U,r}=\frac1r\sum_{k=0}^{r-1}F(kT/r),\qquad
 E_r=\frac{2M_a}{\exp(2\pi ar/T)-1}.
```
It has rank at most $`r`$. With $`\lambda_j(U)`$ the eigenvalues of
$`W_U^*W_U`$, one has
```math
 \boxed{\sum_{j>r}\sqrt{\lambda_j(U)}
        \le\|W_U-W_{U,r}\|_1\le E_r,\qquad
        \|W_U\|_1\le\|W_{U,r}\|_1+E_r.}
```
For the proof, shifting the Fourier-coefficient contour up or down to
the strip boundary gives $`\|\widehat F(n)\|_1\le
M_a\exp(-2\pi a|n|/T)`$. Periodicity cancels the two vertical contour
segments entrywise, and the trace norm of the matrix integral is at
most its integrated trace norm. The equally spaced sum retains exactly
the Fourier indices divisible by $`r`$. Summing the geometric series
over their nonzero multiples proves the error bound. For any rank
$`r`$ approximation $`Q`$, the singular-value min-max principle gives
$`s_{r+j}(W_U)\le s_j(W_U-Q)`$ by adding the rank-$`r`$ part to a
best approximation of rank $`j-1`$ of the remainder. Sum over $`j`$.
The contour estimate is the periodic trapezoidal argument of
[Trefethen and Weideman, Theorem 3.2](https://doi.org/10.1137/130932132),
here applied in trace norm.

Every real sample, including the extended limit at a zero, can be
factored as $`F(kT/r)=u_k v_k^*`$ in orthonormal coordinates.
With the column matrices $`U_r=(u_k)`$, $`V_r=(v_k)`$, form the two
$`r\times r`$ Gram matrices $`G_u=U_r^*U_r`$ and $`G_v=V_r^*V_r`$.
The finite term is exactly
```math
 \|W_{U,r}\|_1=\frac1r\,\mathrm{tr}
           \sqrt{G_u^{1/2}G_vG_u^{1/2}} .
```
Indeed $`rW_{U,r}=U_rV_r^*`$. The square of its modulus has the
same positive eigenvalues as $`G_u^{1/2}G_vG_u^{1/2}`$, including
multiplicities. This reduces the dimension of the matrix to be
diagonalized. Its entries still require the original binary evaluations
and the global projected Petersson kernel. For absolute trace-norm
error at most $`\varepsilon>0`$ it suffices to choose
```math
 r\ge\max\left\{1,\left\lceil\frac{mL}{2\pi a}
                \log(1+2M_a/\varepsilon)\right\rceil\right\}.
```

## The arithmetic size required of the finite part and the tail

Put $`B_U=4^d\sqrt{hL}\,P_U/D_F`$. The [product normalization](all-binary-compact-fiber.md)
and trace pairing show that
```math
 \|W_{U,r}\|_1+E_r\le B_U\exp(o(d))
 \quad\Longrightarrow\quad
 hL\|T_{\rm m}\|^2\ge16^{-d}\exp(-o(d)).
```
There is no ambient matrix dimension in the tail estimate. To obtain
a uniform rank threshold at the desired scale one must bound
$`(mL/a)\log(1+2M_a/\varepsilon)`$ with $`\varepsilon`$ on the scale
of $`B_U`$, and also bound the finite Gram term. Neither control follows
from presenting the Hilbert modular group over $`\mathbb Q`$.
The result concerns a replacement dual $`W_U`$ paired with the same
$`S`$. No identity between the spectra of $`W_U`$ and $`W`$ is assumed.

## An exact rank-one test if only one binary direction is used

Take $`x=e_\nu`$ of norm one and write $`b_x=b_\nu`$.
This form is nonzero on the principal geodesic by the vertical-slice
argument in the toric-dual note. Impose on the full cusp space $`Y`$
the jets at the real zeros of $`b_x`$ on this branch through one less
than its order there. Let $`Y_x`$ be this closed subspace with the
same Petersson metric. It contains $`Sx=b_x\mathcal E`$.
Writing $`v_{x,t}`$ for its evaluation Riesz vector, put
```math
 R_x=\int_{b_x\ne0}
       \frac{\overline{\lambda(jt)}}{\overline{b_x(t)}}v_{x,t}
                       \,d{\rm prob}_{A_U}(t),\qquad
 W^{[x]}=R_x x^* .
```
Jet cancellation makes the vector integrand bounded for each fixed
source. Branch angles match by the same weight calculation as above.
With $`Y_x`$ embedded in $`Y`$, exact evaluation gives
```math
 \mathrm{tr}((W^{[x]})^*S)=\langle Sx,R_x\rangle=P_U,\qquad
 (W^{[x]})^*W^{[x]}=\|R_x\|^2 xx^* .
```
Since $`P_U>0`$ there is exactly one nonzero eigenvalue. Thus the
same genus-mean target also has a certificate with an identically
zero tail for every $`r\ge1`$ over the complex numbers. On the
underlying real space the positive eigenvalue appears twice and the
tail vanishes after the second direction. Its sole numerical requirement is
$`\|R_x\|\le B_U\exp(o(d))`$ for some such direction. A binary
direction can be very small on the orbit, and the jet conditions
for that direction can omit other products. No estimate of the size
of this leading eigenvalue or comparison of its norm with the
multidirectional $`W_U`$ is implicit in the rank statement.

For this rank-one test, the analytic strip width can independently
be fixed, for example at $`a=\pi/8`$. Choose $`a<a'<\pi/4`$.
In a primary eigenbasis the symmetric-space geodesic has coordinate
$`i e^{2s}`$ up to a real Möbius transformation and choice of
orientation. Its complexification stays in the upper half-plane for
$`|\Im s|<\pi/4`$. Holomorphic sections along it extend to this strip:
the corresponding weight factors are powers of the nonvanishing
Möbius automorphy factors. For the antiholomorphic type use the
reflected holomorphic extension of the real-parameter value. The
remaining archimedean coordinates are fixed. Thus $`b_x`$ and every
output section have analytic continuations on that strip, including
the continuation of the primary weight factors.

Impose additionally on $`Y_x`$ vanishing to the order of $`b_x`$ at
each of its complex zeros in a closed primary period rectangle with
$`|\Im s|\le a'`$. There are finitely many because $`b_x`$ is nonzero
and the rectangle lies in the open strip. The unit identifies
opposite vertical sides up to a nonvanishing weight phase. The
smaller subspace still contains $`Sx=b_x\mathcal E`$ by the identity
theorem. For an orthonormal basis $`g_i`$ of this space, the continuation
of the real evaluation-Riesz vector divided by the conjugate binary
value has coordinates
```math
 \frac{\overline{g_i(\bar z)}}{\overline{b_x(\bar z)}} .
```
The added jets remove the reflected zeros of the denominator. The
character factor also extends as an exponential, so the vector
integrand for this modified rank-one test extends holomorphically
to a neighborhood of $`|\Im s|\le a`$. The argument keeps the exact
period. Uniformly bounding the supremum of the continued vector,
or the norm of its integral, still requires a global Petersson estimate.

The author and an independent reviewer checked the full spectral argument,
including the binary covariance, the finite Gram expectation estimate,
the sampled Gram formula, the rank-one trace
pairing, and the reflected complex jets. A second reviewer checked the
single-branch quadrature and its normalization against Theorem 3.2.
