# Rank-one returns below the trace-field discriminant

Let $`\lambda\le B`$ be a Salem number with trace $`t=\lambda+\lambda^{-1}`$ in its totally real trace field $`F`$. Use the even trace degree $`d`$, the discriminant $`D=|\mathop{\mathrm{disc}}F|`$, and the finite-split quaternion model of LR1. Write $`N_1(H)/m_H`$ for the normalized ordered count of parallel-tangent perpendiculars of height $`\cosh\Delta\le H`$ between principal binary records, including returns to the same geodesic. Let $`p_1(H)`$ be the probability that a principal record is incident to at least one such perpendicular. [Geometric counts LR1–LR3](realized-rank-one-perpendiculars.md). [Probability and exact-norm bound BM5](brandt-mixing-for-realized-rank-one-returns.md).

Suppose $`d\to\infty`$ and $`D^{1/d}\to\infty`$. Fix $`3/4<\theta<1`$ and $`0<\eta<\theta-3/4`$. If even one rank-one perpendicular anywhere on the principal slice has height at most $`D^\eta`$, then
```math
             1-p_1(D^\theta)\le D^{3/2-2\theta+2\eta+o(1)}.            \tag{SR1}
```
Thus its existence forces an ordinary proportion tending to one at the larger cutoff. If the input is an arbitrary algebraic integer in the trace field with primary absolute value in $`(1,D^\eta]`$ and other absolute values less than one, the corresponding bound is $`D^{3/2-2\theta+4\eta+o(1)}`$ for $`0<4\eta<2\theta-3/2`$. Separately, if some $`m\ge1`$ with $`\lambda^{2m}\equiv1\bmod 2O_{F(\lambda)}`$ satisfies $`m\log\lambda=o(\log D)`$, then $`1-p_1(D^\theta)\le D^{3/2-2\theta+o(1)}`$ for every fixed $`3/4<\theta<1`$.

## Counting from an interior point of the congruence class

Set $`\delta=t^2-4`$. Its primary value is positive and its other values are negative. Suppose $`w_*=1+2\delta k_*`$ with $`k_*\in O_F`$ and $`|w_{*,\sigma}|<1`$ at all compact places. This algebraic integer is nonzero since it is one modulo two. Its norm gives $`W=|w_{*,0}|>1`$. The element $`\nu_*=k_*(1+\delta k_*)=(w_*^2-1)/(4\delta)`$ is totally positive and integral. Put
```math
 Q=\frac{W^2-1}{N_{F/\mathbb Q}\nu_*}
   =\frac{4^d |N_{F/\mathbb Q}\delta|}
           {\prod_{\sigma\ne0}(1-w_{*,\sigma}^2)} .
```
For constants depending only on $`B`$ and all sufficiently large even $`d`$ we prove
```math
 \begin{aligned}
 H&\ge\max(12B W,C_B^d Q\sqrt D)
 \\[2pt]
 &\Longrightarrow\quad
 \frac{N_1(H)}{m_H}\ge c_B^{-d}\frac{H^3}{D^2Q^2}.
 \end{aligned}                                                       \tag{SR2}
```
If this cutoff also satisfies $`H\le D^K`$ on bounded-measure sequences with growing root discriminant, we also have
```math
               1-p_1(H)\le C_{B,K}^d D^{3/2}Q/H^2.                   \tag{SR3}
```

Write $`\epsilon_\sigma=1-|w_{*,\sigma}|`$ at each compact place. Their product is at least $`2^{d+1}|N\delta|/Q`$, since $`1+|w_{*,\sigma}|\le2`$. In the real embedding of $`2\delta O_F`$ take the origin-centered box with primary half-width $`H/16`$ and compact half-widths $`\epsilon_\sigma/8`$. The lattice has covolume $`2^d|N\delta|\sqrt D`$. Averaging the number of points of a translate of the half-sized box over a fundamental domain gives its volume divided by this covolume. Differences from one point of a translate attaining at least that average give distinct lattice points in the original box. Hence there are at least $`c^{-d}H/(Q\sqrt D)`$ lattice points there, and at least half have nonnegative primary coordinate. Choose $`C_B`$ in SR2 large enough that one point $`v`$ has strictly positive primary coordinate.

The integral trace $`T_j=\lambda^j+\lambda^{-j}`$ has absolute value at most two at every compact place. At the primary place its consecutive ratios are at most $`B`$. Choose the largest $`j\ge0`$ for which $`v_0 T_{j,0}\le H/3`$. Such a $`j`$ exists because $`T_0=2`$, and maximality gives $`v_0 T_{j,0}>H/(3B)`$. For every box point $`v'`$ with nonnegative primary coordinate set
```math
                      w=w_*+T_jv+v'.
```
All these distinct points are one modulo $`2\delta O_F`$. Their primary values are between $`H/(4B)`$ and $`H`$ by the bound on $`W`$. At compact places the displacement is at most $`3\epsilon_\sigma/8`$, giving $`1-|w_\sigma|\ge5\epsilon_\sigma/8`$. In particular $`w=1+2\delta k`$ is in the realized family LR2, and for all the points its totally positive norm parameter satisfies
```math
        A=N_{F/\mathbb Q}\bigl(k(1+\delta k)\bigr)
          =\frac{(w_0^2-1)\prod_{\sigma\ne0}(1-w_\sigma^2)}
                 {4^d |N\delta|}\ge c_B^{-d} H^2/Q .
```
The divisor sum for each such $`k`$ in LR3 contains $`A`$. Multiplying by the box count and the genus-mean factor at least $`c^{-d}D^{-3/2}`$ proves SR2. For SR3 take a single resulting $`k`$. We have $`1\le A\le H^2\le D^{2K}`$ and the divisor count of its ideal is at most $`C_{B,K}^d`$ by the estimate following SM3. BM2 and BM5 now bound the probability of missing that norm by the right side of SR3, uniformly across the proper genus. Each representation yields a perpendicular of height at most $`H`$. [Divisor count at polynomial norm](second-moment-of-realized-rank-one-returns.md#a-genus-mean-with-an-exponential-constant-at-polynomial-discriminant-size).

## A quadratic seed from an actual perpendicular

Let $`u`$ be the signed determinant of its binary projection. Then $`u\in O_F`$, $`P=|u_0|=\cosh\Delta>1`$ and $`|u_\sigma|<1`$ at every compact place. Projection gives the weak inequality, and equality would imply $`u=\pm1`$ by injectivity of that embedding. Set
```math
 k_*=(1-u^2)/4,\qquad w_*=1+2\delta k_*.
```
This seed can be fractional at dyadic primes. We first verify the integral lattice conditions needed in its entire coset $`k_*+O_F`$. [Signed determinants and their integral norm ideals RI2–RI3](rank-one-short-perpendicular-incidence.md).

Write $`E=F(\lambda)`$, $`y=\lambda-\lambda^{-1}`$, so $`y^2=\delta`$. Use additive valuations of ideals in $`F`$ normalized by $`v_{\mathfrak p}(\mathfrak p)=1`$. Define two integral ideals
```math
 I=\prod_{\mathfrak p\mid 2}\mathfrak p^{\min\{v_{\mathfrak p}(2),
              \lfloor v_{\mathfrak p}(\delta)/2\rfloor\}},
       \qquad \mathfrak b=(2)I^{-1}.                                  \tag{SR4}
```
Then $`I^2`$ divides $`(\delta)`$ and $`yI^{-1}\subset O_E`$. At a dyadic prime write $`e=v_{\mathfrak p}(2)`$, $`h=v_{\mathfrak p}(\mathfrak d_{E/F})`$. The relative field discriminant divides the discriminant $`(\delta)`$ of $`O_F[\lambda]`$. RI3 gives $`2v_{\mathfrak p}(1\pm u)+h\ge2e`$ for both signs. If both valuations are at least $`e`$ then $`k_*`$ is integral locally. Otherwise both are equal to the same $`a<e`$ since the sum of $`1+u`$ and $`1-u`$ is two. Now $`v_{\mathfrak p}(k_*)=-2(e-a)`$ and $`2(e-a)\le h\le v_{\mathfrak p}(\delta)`$, so $`e-a\le v_{\mathfrak p}(I)`$. Outside two the denominator of $`k_*`$ is a unit. Consequently for every $`k\in k_*+O_F`$,
```math
 k I^2\subset O_F,\qquad \delta k\in O_F,\qquad
 \mu=4k(1+\delta k)\in O_F,\qquad
 \mathfrak n=(\mu)\mathfrak b^{-2}=(k(1+\delta k)) I^2\subset O_F .
```
Here $`4k\in O_F`$ by definition of the coset.

The element $`w_*`$ is one modulo two and hence nonzero. Its compact values have absolute value less than one because $`0<k_{*,\sigma}\le1/4`$ and $`0<|\delta_\sigma|=4-t_\sigma^2<4`$. The nonzero integer norm gives $`W=|w_{*,0}|>1`$. At the primary place $`W\le C_B P^2`$. Defining $`Q`$ by the same product as in SR2, compact positivity gives
```math
 \begin{aligned}
  1-w_{*,\sigma}^2
  &=|\delta_\sigma|(1-u_\sigma^2)
       \bigl(1-|\delta_\sigma|(1-u_\sigma^2)/4\bigr)
  \\&\ge |\delta_\sigma|(1-u_\sigma^2)t_\sigma^2/4 .
 \end{aligned}
```
Using the nonzero integer norms of $`1-u^2`$ and $`t`$ gives
```math
 Q\le \frac{4^{\,2d-1}\delta_0 t_0^2(P^2-1)}
                 {|N(1-u^2)|\,|Nt|^2}\le C_B^d P^2 .                 \tag{SR5}
```

The box construction of SR2 translates $`w_*`$ by elements of $`2\delta O_F`$. Its output thus has $`w=1+2\delta k`$ in the same coset, with $`w_0>1`$ and $`|w_\sigma|<1`$ at all compact places. In particular $`\mu`$ is totally positive. For each $`z\in\mathfrak b M_i`$ of reduced norm $`\mu`$, use the formula LR2 on the target $`O_E\perp M_i`$ with quaternion vector $`z/2`$ of norm $`\nu=k(1+\delta k)`$. Explicitly the embedding sends $`x`$ to
```math
 \bigl(x+\delta k(x-\bar x),\ y(x-\bar x)z/2\bigr).
```
The binary block is integral and self-adjoint since $`\delta k\in O_F`$. We have $`z/2\in I^{-1}M_i`$ and $`yI^{-1}\subset O_E`$, so the quaternion coordinate is integral because $`y(x-\bar x) I^{-1}\subset O_E\cap F=O_F`$ for integral $`x`$. Its adjoint sends $`v\in M_i`$ to $`-y B_M(z/2,v)\in O_E`$ for the full quaternion polar form $`B_M`$. The isometry identity and integral projector of LR2 therefore apply. Each representation gives an actual principal return, including the marking and stabilizer conclusions of LR2–LR3.

The Brandt bound BM5 for these restricted vectors has $`A=N\mathfrak n`$ and divisor count $`\tau_F(\mathfrak n)`$. To see this, choose a rational quaternion $`b_\mu`$ of norm $`\mu`$ as in BM3. Restrict its finite exact-norm correspondence to elements in $`\mathfrak b\widehat R`$ for a fixed maximal right order $`R`$. The cosets counted at the distinguished right ideal now give precisely vectors in $`\mathfrak b M_i`$, with the same fibre of right units as in BM3. At a finite prime choose a local central generator $`s`$ of $`\mathfrak b`$. Dividing the matrix in the correspondence and the local component of $`b_\mu`$ by $`s`$ leaves their quotient unchanged. It reduces the local count and operator norm to the original integral computation at determinant $`\mu/s^2`$ and exponent $`v_{\mathfrak p}(\mathfrak n)`$. Rational conjugation still uses the fixed global $`b_\mu`$. The degree is thus $`\sigma_1(\mathfrak n)`$, and BM4 gives the norm bound $`\sqrt{N\mathfrak n}\,\tau_F(\mathfrak n)`$ on the nonconstant spectrum. This proves the claimed BM5 bound on the proper genus with no principality assumption on $`\mathfrak b`$. The exact one-vector mean with this ideal constraint is also IS9. [Brandt degrees, spectrum and exceptional probability BM3–BM5](brandt-mixing-for-realized-rank-one-returns.md). [One-vector mean with prescribed ideal content IS9](first-perpendicular-return-in-the-icosian-model.md).

The box lower bound gives $`N\mathfrak n=N\nu\,(NI)^2\ge c_B^{-d}H^2/Q`$. Also $`N\mathfrak n\le H^2`$ since $`I^2`$ divides $`(\delta)`$ and the compact factors $`1-w_\sigma^2`$ are at most one. Thus the same polynomial-size divisor bound proves SR3 for this seed. Under $`0<\eta<\theta-3/4`$ and $`\theta<1`$ one has both $`2\eta<2\theta-3/2`$ and $`1/2+2\eta<\theta`$. With $`P\le D^\eta`$ and $`H=D^\theta`$, the size hypothesis of SR2 holds by SR5 and the estimate for $`W`$. Substitution into SR3 proves SR1. The corresponding ordered count in SR2 follows from IS9 because each divisor sum contains $`N\mathfrak n`$; in particular $`N_1(H)/m_H\ge D^{3\theta-2-4\eta-o(1)}`$ whenever $`\theta>1/2+2\eta`$ and $`P\le D^\eta`$.

## A quartic seed from a general interior trace

Let $`u\in O_F`$ have $`P=|u_0|>1`$ and $`|u_\sigma|<1`$ at every other place. This covers a Pisot number with the specified distinguished embedding. For this general input put
```math
                 k_*=u^2(1-u^2),\qquad w_*=1+2\delta k_* .
```
At a compact place $`z=u_\sigma^2`$ lies in $`(0,1)`$ and $`0<z(1-z)\le1/4`$. Also $`|\delta_\sigma|=4-t_\sigma^2<4`$, since $`t`$ is nonzero. These inequalities place $`w_{*,\sigma}`$ strictly between minus one and one. At the primary place $`W\le C_B P^4`$. To bound $`Q`$, use the following inequality at each compact place.
```math
 \begin{aligned}
  1-w_{*,\sigma}^2
   &=4|\delta_\sigma|z(1-z)\bigl(1-|\delta_\sigma|z(1-z)\bigr)
   \\&\ge |\delta_\sigma|u_\sigma^2(1-u_\sigma^2)t_\sigma^2 .
 \end{aligned}
```
The last inequality uses $`1-|\delta_\sigma|z(1-z)\ge t_\sigma^2/4`$. Multiplying and using the nonzero integer norms of $`u`$, $`1-u^2`$, and $`t`$ gives
```math
 Q\le
 \frac{4^d\delta_0 t_0^2 P^2(P^2-1)}
      {|Nu|^2|N(1-u^2)|\,|Nt|^2}
 \le C_B^d P^4 .                                                       \tag{SR6}
```
When $`P\le D^\eta`$, $`\theta<1`$ and $`4\eta<2\theta-3/2`$ imply $`\theta>1/2+4\eta`$ as needed for SR2. With $`H=D^\theta`$, constants to the power $`d`$ are $`D^{o(1)}`$. Substitution in SR3 proves the stated $`4\eta`$ bound for a general interior trace. SR2 also gives $`N_1(H)/m_H\ge D^{3\theta-2-8\eta-o(1)}`$ whenever $`\theta>1/2+4\eta`$ for this seed.

For the dyadic version put $`S_n=(\lambda^n-\lambda^{-n})/(\lambda-\lambda^{-1})\in O_F`$ by the trace recurrence. The stipulated congruence makes $`T_m`$ even in $`O_F`$, so $`S_{2m}=S_m T_m`$ is even there. Taking $`k_*=(S_{2m}/2)^2`$ gives $`w_*=T_{4m}/2`$. Its compact absolute values are strictly less than one, since no conjugate of $`\lambda`$ is a root of unity. Here $`W=\cosh(4m\log\lambda)`$ and $`Q\le W^2-1`$ by integrality of $`\nu_*`$. This proves the asserted dyadic specialization. An unconditional construction of these interior points with subpolynomial $`W,Q`$ on every bounded-measure sequence of growing root discriminant remains open. [Dyadic congruence and the principal self-return](explicit-returns-of-the-principal-salem-axis.md).
