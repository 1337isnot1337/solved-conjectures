# Exact cancellation of the good spherical factors in the principal inverse period

In the finite-split Salem model of (DI6), let $`d`$ be the trace degree, $`D`$ its field discriminant, $`R`$ the norm of the relative discriminant, and $`A_2`$ the exact dyadic factor. Keep a fixed upper bound $`B`$ on the generating Salem number. Assume the dyadics are absolutely unramified and relatively unramified, and every odd relatively ramified residue size is three modulo four. The two choices $`k_0=1,2`$ of (DI6) count distinct principal unit-frequency squareclasses. For some absolute $`c>0`$ and all sufficiently large $`d`$ depending on $`B`$,
```math
 \mathcal E_{\mathrm{inv}}\ge \frac{8k_0}{3}(1-O(e^{-cd}))
                          16^d c(1)R^2 A_2 .                       \tag{GW1}
```
In particular the good spherical Euler factors, including split primes of bounded norm that persist in a sequence, disappear from this lower bound. On the balanced prime family the ratio of signed arithmetic mass to actual inverse energy has upper limit at most $`3/4`$. It converges to $`3/4`$ along any subsequence satisfying the growing-root-discriminant comparison (SF12). The argument uses the original unit rows for the numerator and admits all contributing frequencies in its physical norm estimate. [Dyadic, odd-ramified and archimedean factors in DI6–7](the-exact-dyadic-tangent-weight-in-the-principal-inverse-period.md#leading-coefficient-and-the-good-spherical-factors). [Signed upper comparison SF12](the-full-signed-principal-period-at-growing-discriminant.md#which-marked-directions-carry-the-minimizing-period).

## A single spherical place

At an odd relatively unramified place let $`q`$ be the residue size, $`\epsilon=\pm1`$ the relative quadratic character on a uniformizer $`\pi`$ and $`r=\epsilon q^{-2}`$. Use the different-adjusted compact coordinates, so the Whittaker character at a unit Fourier index has conductor $`O`$. Haar gives $`K=\mathrm{SL}_2(O)`$ mass one. Write $`T`$ for the sum over right cosets of $`K m(\pi)K`$, where $`m(t)=\mathrm{diag}(t,t^{-1})`$. The normalized self-adjoint operator $`A=(T-(q-1))/q`$ has spherical eigenvalue $`\alpha^2+\alpha^{-2}`$ by substituting $`j=1`$ in (H6.5)'s tree recurrence. The source is tempered at the good places, so $`\|A\|\le2`$. After the scalar volume factor $`L_v(3,\eta_E)`$ is included as in (DI6), the good inverse multiplier is
```math
              B_v=\frac{1+r^2-rA}{1+r}.                              \tag{GW2}
```
[Good-place spherical multiplier H6.5](quaternion-auxiliary-rallis-interface.md#3-real-gaussian-and-good-finite-factors).

Fix all other coordinates of a spherical Fourier coefficient $`W`$. Write $`u_j=q^jW(m(\pi^j))`$. The factor $`q^j`$ comes from the square root of horizontal volume. Right invariance under upper unipotents in $`K`$ forces $`u_j=0`$ for $`j<0`$. Under $`A`$ the rows transform by the following self-adjoint operator $`J`$ on the half-line with counting measure.
```math
       (Ju)_0=u_1-u_0,\qquad (Ju)_j=u_{j+1}+u_{j-1}\quad(j\ge1).
                                                                    \tag{GW3}
```
Indeed representatives of $`K m(\pi)K/K`$ are $`m(\pi^{-1})`$, the $`n(s)`$ with $`0\ne s\in\pi^{-1}O/O`$, and the $`n(s)m(\pi)`$ with $`s\in O/\pi^2O`$. Conjugating $`n(s)`$ by $`m(\pi^j)`$ multiplies its argument by $`\pi^{2j}`$. At $`j=0`$ the middle character sum is $`-1`$. At $`j\ge1`$ it is $`q-1`$. The last sum gives $`q^2`$ everywhere on this half-line. This proves (GW3) for a unit character, including every totally positive unit index, and for vector-valued rows when the other coordinates remain free.

Odd reflection across $`-1/2`$ realizes $`J`$ as a restriction of the full integer-line adjacency, so $`\|J\|\le2`$. With $`B_v(J)=(1+r^2-rJ)/(1+r)`$ a direct substitution in (GW3) gives
```math
 B_v(J)(1,r,r^2,\ldots)=e_0,\qquad \|B_v(J)^{-1/2}e_0\|^2=1.       \tag{GW4}
```
The diagonal identity uses the boundary at $`j=0`$. It holds for both signs of $`r`$.

## Retaining finitely many shifted cusp rows

Let $`X\ge1`$. Take the initial disjoint row choices of (DI6), including both allowed choices at each odd ramified place. For each integral ideal $`\mathfrak a`$ supported at good places with $`N\mathfrak a\le X`$, multiply the finite diagonal representative by an idèle with ideal $`\mathfrak a`$. Retain the same rational unit index $`\eta`$, archimedean point, and bad-place sheets. Use the common height domain $`Y=\prod y_i>X^2/(4^dD)`$. Denote by $`E_{\mathfrak a} f`$ this tuple of Fourier coefficient functions for a form $`f`$, with factor $`N\mathfrak a`$ on each row and the original row measures. Thus $`E_1`$ denotes the initial row map on this smaller domain. For every holomorphic form spherical at good places,
```math
       \sum_{N\mathfrak a\le X}\|E_{\mathfrak a} f\|^2
               \le\|f\|_{\mathrm{prob}}^2 .                                \tag{GW5}
```
Here the sum is restricted to good-supported ideals. To verify the normalization, if the initial fractional ideal is $`\mathfrak t`$, its translation covolume is $`(N\mathfrak t)^2/\sqrt D`$. The new covolume is larger by $`(N\mathfrak a)^2`$. The cutoff ensures normalized height greater than one for every row because the original ideal norms are at most $`2^{-d}`$. Distinct ordinary cusp classes have disjoint embedded high horoballs. This follows equally by the determinant inequality for two distinct rational lines in the same unimodular lattice. If two ideal representatives belong to the same class, transferring by a principal diagonal scales the frequency by a rational square. It preserves its effective ideal $`(\eta)(\mathfrak t\mathfrak a)^2`$. At good places this ideal has exponent $`2v(\mathfrak a)`$ since $`\eta`$ and the original good coordinates are units. At odd ramified places it records each two-cell choice. Any remaining two unit index families have distinct rational squareclasses. Thus on a common cusp the rows occupy separate unit-square Fourier orbits. Horizontal Parseval after finite refinement and unit-orbit unfolding gives (GW5), also for nonprincipal $`\mathfrak a`$. For different representatives of the same cusp the real variables may be rescaled by this rational square when applying Parseval. The row isometry uses their physical horizontal covolumes. No independent copy of horizontal measure is assigned to a repeated orbit. [Precise adelic cusp volume and refinement in RC3](the-fractional-cusp-of-the-ramified-salem-period.md#a-fourier-row-on-the-open-weyl-cells). [Disjoint choices of the fractional and integral rows in OE7](removing-the-odd-ramified-euler-loss-from-the-principal-inverse-energy.md#exact-cancellation-at-residue-size-three-modulo-four).

## Simultaneous cancellation through a bounded ideal norm

Let $`S=\prod_v B_v^{-1/2}`$ over the good places on the physical spherical subspace. Its Euler product converges in operator norm for each field. For the Legendre polynomials $`P_j`$, the generating function for $`(1-2tz+t^2)^{-1/2}`$ and $`|P_j(z)|\le1`$ on $`[-1,1]`$ give
```math
 F_X=\left(\prod_v\sqrt{1+r_v}\right)
      \sum_{N\mathfrak a\le X}\prod_{v^j\Vert\mathfrak a}
                    r_v^j P_j(A_v/2),
 \qquad
 \|S-F_X\|\le\delta_X=X^{-1/2}\zeta_F(3/2)^2 .                     \tag{GW6}
```
Take only good-supported ideals in the sum. Rankin's inequality bounds the absolute tail by $`X^{-1/2}\prod_v(1-q_v^{-3/2})^{-1}`$. The scalar prefactor is at most $`\zeta_F(2)`$ and gives the displayed estimate. It also follows that the identical estimate holds on the counting-measure space of all integral good-supported ideals, replacing each $`A_v`$ by $`J_v`$ in its valuation coordinate. These bounds are uniform over the entire physical tempered spectrum. They use no separation of its eigenvalues.

Let $`e_1`$ denote the basis vector at the unit ideal. On the counting-measure space (GW4) gives $`\|S(J)e_1\|=1`$ by taking finite products then the norm limit. The vector $`a=F_X(J)e_1`$ is supported on ideals of norm at most $`X`$ by the finite propagation of (GW3) and $`\deg P_j=j`$. Its norm is at most $`1+\delta_X`$. On the common height domain, Hecke equivariance of the rows and repeated application of (GW3) give the exact identity $`E_1F_X f=\sum_{\mathfrak a}a_{\mathfrak a} E_{\mathfrak a}f`$. The recurrence holds on the original adelic representatives before any change to common cusp representatives for (GW5). Applying Cauchy–Schwarz to these row functions and (GW5) gives
```math
          \|E_1 S f\|\le(1+2\delta_X)\|f\|_{\mathrm{prob}}.               \tag{GW7}
```
In particular the truncation error is charged against the full physical norm on the right. The estimate does not divide by an individual Fourier coefficient. Higher shifted rows can have mixed quaternion contributions, including at split places. Their values are unrestricted in (GW5).

The same row inequality applies with arbitrary dyadic and ramified data to any collection of unit-index charts satisfying the disjointness conditions of (GW5), provided the test form is spherical and tempered at the selected good places. If their original ideal norms are at most $`a_0`$, use the common cutoff $`Y>a_0^2 X^2/D`$. For the weight-three gamma integral its omitted fraction is at most $`(4\pi)^d a_0^2X^2/D`$. In particular $`a_0\le1`$ suffices for exponential accuracy uniformly in the bad-place data at $`X=(6/5)^d`$, since Odlyzko’s unconditional discriminant bound for a totally real field gives $`D\ge58.6^d e^{-70}`$. Applying the inequality to those charts requires their own initial coefficients and bad-place inverse weights. [Odlyzko, *Lower bounds for discriminants of number fields. II*, p. 210, (5)](https://projecteuclid.org/journals/tohoku-mathematical-journal/volume-29/issue-2/Lower-bounds-for-discriminants-of-number-fields-II/10.2748/tmj/1178240652.pdf#page=2).

To apply this inequality let $`z_0`$ be the original genus-mean form after the dyadic and odd-ramified inverse square-root filters of (DI6), with the same scalar constants extracted there. Write $`f=\prod_v B_v^{1/2}z_0`$ on the good spherical range. The factors commute with all bad-place filters. The quadratic norm of $`f`$ incorporates the good inverse factors, and $`Sf=z_0`$. Consequently the pure original unit row lower bound in (DI6) applies with the good factor $`G_F`$ replaced by $`(1+2\delta_X)^{-2}`$ and the common height cutoff enlarged by $`X^2`$. Purity is needed only at those original unit rows. The omitted fraction of the gamma integral is at most $`\pi^d X^2/D`$ by (RC3). For $`X=(6/5)^d`$ this decreases exponentially by Minkowski's totally real bound $`D\ge(d^d/d!)^2`$. The bounded Salem assumption gives $`\log\zeta_F(3/2)=o_B(d)`$, hence $`\delta_X=\exp[-\tfrac12\log(6/5)d+o_B(d)]`$. This proves (GW1). All Hecke operators here act only at finite places and preserve the weight and the real row integration. [Field-uniform zeta bound LF7](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth).

For the balanced family $`k_0=2`$ and the signed mass is $`(4+o(1))16^dc(1)R^2 A_2`$. Applying (GW1) gives the ratio bound, with (SF12) giving the other direction under its stated geometric assumptions. A field-independent lower bound for the primitive Salem period remains open.

## The Hecke distribution when the comparison is sharp

Suppose the fields belong to the balanced family and satisfy the hypotheses of the converse (SF12). Normalize the scalar inverse-filtered principal form $`f`$ used above to norm one. This is the direction of $`\mathcal R^{-1/2}z`$ on the positive range, up to the same unitary dyadic change of coordinates as in (DI2). For finitely many distinct good places of bounded norms and any fixed polynomial in their commuting $`A_v`$, the expectation on $`f`$ differs by $`o(1)`$ from the expectation under the product of the following laws in the variables $`2\cos\theta_v`$.
```math
 d\nu_{r_v}(\theta)=\frac{1+r_v}{1+r_v^2-2r_v\cos\theta}
       \frac{2}{\pi}\sin^2(\theta/2)\,d\theta,\qquad 0<\theta<\pi .
                                                                    \tag{GW8}
```
Here the primes and their splitting types may vary between fields. At one place the first two moments are $`-1+r_v`$ and $`2-r_v+r_v^2`$. This describes the spectral measure of the actual normalized scalar form, even at a persistent good prime.

To prove this, still use $`X=(6/5)^d`$ as the cutoff in the row domain and let $`E`$ collect the rows with ideal norm at most $`X`$. In (GW6) truncate at $`\sqrt X`$ instead. Put $`a=F_{\sqrt X}(J)e_1`$ and $`b=S(J)e_1`$, so $`\|a-b\|=o(1)`$ and $`\|b\|=1`$. By (GW1), the explicit balanced arithmetic mass and (SF12), the lower and upper energy bounds have the same leading constant $`16/3`$ in units of $`16^dc(1)R^2 A_2`$. Thus the intermediate pure-row bound obeys $`\|E_1 Sf\|=1+o(1)`$. The proof of (GW7) gives a unit vector $`v`$ in the original row space such that $`\langle Ef,a\otimes v\rangle=1+o(1)`$ after a phase choice. Extend the collected rows by zero above the cutoff. Since $`E`$ is a contraction, both $`Ef-a\otimes v`$ and $`f-E^*(a\otimes v)`$ tend to zero in norm. This uses sharpness of the physical comparison in addition to its lower bound.

For a fixed polynomial $`P`$ in the selected operators, the norm of $`P`$ is bounded on both spectral models. Propagation of $`P(J)`$ increases the ideal norm by at most the product of the specified prime norms to their degrees in $`P`$, a bounded factor. Therefore $`P(J)a`$ is supported below $`X`$ for large $`d`$. Testing $`P(A)f`$ against $`E^*(a\otimes v)`$, (GW3) moves the polynomial to the row vector, giving
```math
      \langle P(A)f,f\rangle=\langle P(J)b,b\rangle+o(1)
```
first for real polynomials and then by linearity. The spectral measure of $`e_0`$ for $`J`$ is $`(2/\pi)\sin^2(\theta/2)d\theta`$. The orthogonal functions $`\sqrt{2/\pi}\sin((j+1/2)\theta)`$ implement (GW3) by multiplication by $`2\cos\theta`$. Applying $`B_v(J)^{-1/2}`$ multiplies this density by $`(1+r_v)/(1+r_v^2-2r_v\cos\theta)`$. Its mass is one by (GW4), and the tensor product gives (GW8). The moment values follow by pairing $`Je_0=-e_0+e_1`$ and $`J^2e_0=2e_0-e_1+e_2`$ with $`B_v(J)^{-1}e_0`$.
