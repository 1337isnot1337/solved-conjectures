# A large actual collar on the principal binary packet

Use the even-degree finite-split quaternion construction over a Salem trace field $`F`$. Put $`d=[F:\mathbb Q]`$, $`D=|\mathop{\rm disc} F|`$, $`r=D^{1/d}`$, and let $`L`$ be the primitive axis length. Retain the principal binary class and those quaternion records whose unscaled norm lattice has no nonzero vector with absolute field norm of its reduced norm at most $`X`$. If $`r\to\infty`$ at bounded Salem measure, one can take $`X=D^{3/4-\delta}`$ for any fixed $`0<\delta<3/4`$ and keep a fraction $`1-p_X`$ of this binary class's auxiliary probability, with $`p_X^{1/d}\to0`$. In the actual marked quotient **every two distinct lifts in the retained packet** then have distance greater than
```math
 \mathop{\rm arcosh} H_X,\qquad H_X=\frac{\sqrt{X-1}}{\sinh L}.         \tag{GC1}
```
This applies to self-translates and to different records in each component. For the finite-distance formula assume $`H_X>1`$ and the high-degree separation hypotheses of AX1. Both hold eventually in the stated regime. The normalized restricted packet also retains the explicit Fourier coefficient used to lower-bound its actual covariance. [Adapted cusp and prescribed-norm count](covariance-outside-the-unit-return-sector.md). [Integral marked projections and separation](integral-norm-plane-projections-and-explicit-collars.md).

## Projecting spacelike units onto the other quaternion lattice

Two lifted records in the same component give norm planes $`P,P'`$ in the same rational quadratic space and orthogonal integral projectors $`p,p'`$ on the same lattice, by the finite-coset and rational transport in AX1–AX2. In the decomposition attached to $`P'`$, the image of $`1-p'`$ on that lattice is the transported quaternion lattice of the second record. The binary lattice of the principal source is a transported copy of $`O_E`$; choose this identification. Its vectors $`\beta^k`$, including negative powers of the primitive positive unit, have relative norm one and lie in the source lattice.

For distinct planes, AX1 makes their hyperbolic geodesics ultraparallel once the trace degree is sufficiently large at fixed measure. Let $`\Delta`$ be their distance and $`\phi`$ their angle after parallel transport. In $`P`$ use the timelike unit vector $`y`$ at the foot of the common perpendicular and a spacelike unit tangent $`t`$. Choose its sign to be on the branch of the norm-one hyperbola containing $`1_E`$. The map $`S=1-p'`$ has orthogonal images of $`y,t`$ and
```math
 \|Sy\|^2=\sinh^2\Delta,\qquad \|St\|^2=\sin^2\phi .
```
Indeed in the two foot-and-tangent bases the cross pairing is diagonal with entries $`-\cosh\Delta`$ and $`\cos\phi`$. The complement of $`P'`$ is positive definite. On the spacelike branch, vectors are $`x(u)=\cosh(u)t+\sinh(u)y`$. Multiplication by $`\beta`$ changes $`u`$ by $`L`$ or $`-L`$. Choose the two consecutive powers whose parameters bracket zero, both with $`|u|\le L`$. They span the plane and $`S`$ is nonzero on it. Thus at least one of them gives a nonzero integral quaternion vector $`b=Sx(u)`$ in the target record's own coordinates. Its reduced norm at the primary real place is at most
```math
 \sin^2\phi\cosh^2 u+\sinh^2\Delta\sinh^2u
 \le1+\cosh^2\Delta\sinh^2 L .                                        \tag{GC2}
```
At every other embedding the ambient quadratic form is positive definite. The orthogonal projection therefore has squared norm at most $`N_E(x)=1`$ there. Since the quaternion algebra is totally definite, $`N_B(b)`$ is totally positive. Multiplication over the embeddings now gives
```math
           X\lt N_{F/\mathbb Q}N_B(b)\le1+\cosh^2\Delta\sinh^2 L .
```
This proves GC1 for every pair of distinct selected lifts. It makes no assumption about the form of the integral isometry between lifts.

The same computation works with a nonprincipal source binary lattice if it represents a totally positive norm $`\nu`$ with $`N_{F/\mathbb Q}\nu\le Y`$. Apply the argument to $`\beta^k x`$ for such a vector $`x`$. At the primary place normalize it by $`\sqrt{\nu_0}`$ for GC2, and at the compact places use $`N_B(b)_\sigma\le\nu_\sigma`$. This replaces $`H_X`$ in GC1 by $`\sqrt{X/Y-1}/\sinh L`$ whenever this exceeds one. No claim on how many binary classes meet a particular $`Y`$ is needed for the principal packet.

## Probability, period and physical energy on the same records

At fixed totally positive $`\nu`$ the probability that a quaternion lattice represents it is bounded by EC8. For a given principal ideal there are at most $`2^{d-1}`$ totally positive generators modulo squares of base units. Indeed $`O_F^\times/O_F^{\times2}`$ has order $`2^d`$, and the sign map has image of order at least two. The representation condition within each square class is identical. Summing EC8 over the ideals of norm at most $`X`$ therefore gives
```math
 p_X\le \frac{(8\pi^2)^d}{4D^{3/2}\zeta_F(2)}
 X^{2+\epsilon}\zeta_F(2+\epsilon)\zeta_F(1+\epsilon),\qquad\epsilon>0.
                                                                         \tag{GC3}
```
Here the Euler series of the ideal-divisor norm sum $`\sigma_1(\mathfrak n)`$ at $`2+\epsilon`$ is the product of the two displayed zeta functions. LF7 controls both by $`\exp(o_{B,\epsilon}(d))`$. At $`X=D^{3/4-\delta}`$ choose $`\epsilon`$ with $`(3/4-\delta)\epsilon<2\delta`$. This proves the asserted degree-root limit for $`p_X`$ as $`r\to\infty`$.

Write $`q_X=1-p_X`$. When $`q_X=0`$, GC4 follows from positivity. For $`q_X>0`$, in the actual joint coefficient probability norm use the unit vector that is $`\sqrt h/\sqrt{q_X}`$ on the principal binary class times the retained auxiliary classes and zero elsewhere, with the fixed principal class phase. Its scalar product is the principal binary form times the restricted weighted quaternion sum divided by $`\sqrt{h q_X}`$. The restricted quaternion sum has constant coefficient $`q_X`$ and every nonconstant index belongs to $`4O_F^+`$. Thus the protected unit-square coefficient has absolute value $`2\sqrt{q_X}/(\sqrt hL)`$, by the same integral positive-index argument as AW3. If $`P_{\rm kept}`$ projects onto this joint coordinate set, the adapted cusp estimate becomes
```math
 hL\|\mathcal T P_{\rm kept}\|^2
 \ge q_X\frac{2\kappa'\pi^d}{LD^2\zeta_F(2)}J_d(1/r).                \tag{GC4}
```
There is no assumption that the restricted auxiliary average is a scalar multiple of the full genus theta.

For clarity this selection also preserves the top covariance **relative to the original principal binary slice**. Write $`P_{\rm pr}`$ for that full slice and $`P_{\rm lost}=P_{\rm pr}-P_{\rm kept}`$. The lost mean contribution has norm $`\sqrt{p_X}\,\|\mathcal T_{\rm m}1_{\rm pr}\|`$, where $`1_{\rm pr}`$ here denotes binary coordinate projection. This is at most $`\sqrt{p_X}\|\mathcal T P_{\rm pr}\|`$ by testing the full slice on quaternion-constant inputs. The lost centered contribution has norm at most $`\|\mathcal T P_{\rm c}\|`$. The original principal unit input already realizes the lower bound in EC4. Dividing the centered MC8 estimate by that principal lower bound gives the same vanishing degree-root relative error as in EC5 when $`r\to\infty`$. The norm triangle now yields
```math
 \left(\frac{\|\mathcal T P_{\rm lost}\|^2}
              {\|\mathcal T P_{\rm pr}\|^2}\right)^{1/d}\longrightarrow0 .
                                                                         \tag{GC5}
```
In particular the positive difference of the original and retained principal output covariances has this relative norm. No comparison between the full principal slice and all binary classes follows from GC5.

Assign all retained records the open radius $`s_X=\tfrac12\mathop{\rm arcosh}H_X`$. Distinct retained lifts have disjoint tubes, and the norm exclusion is preserved by quaternion conjugation under reversal. Thus the actual rotation and reversal weights of JP still apply. The unused records make zero contribution to the weighted tube inequality ER3. Its physical dimension-five factor on the retained coordinates is
```math
 A_5(s_X)=\pi^2\left(\frac{H_X-1}{2}-\log\frac{H_X+1}{2}\right)
 \sim \frac{\pi^2\sqrt X}{2\sinh L}.                                 \tag{GC6}
```
In particular $`A_5(s_X)^{1/d}\to\infty`$ on the growing-root-discriminant sequences above, since $`L\le\log B`$. This is an actual geometric gain on records carrying the lower bound GC4. That lower bound still pays $`D^{-2}`$, and the full covariance ceiling also depends on $`D`$. The gain exceeds every fixed tube-factor base eventually, while the covariance needed for a Salem gap remains unproved. [Physical tube factor AX6](integral-norm-plane-projections-and-explicit-collars.md#4-the-tube-estimate-with-explicit-radius). [Weighted periods ER3](explicit-returns-of-the-principal-salem-axis.md#testing-unequal-radii-on-the-joint-packet).

Two independent readers checked GC1–GC6 at SHA-256 0b25198808c8b4d320e1f8a5310f57ab5b74db8f492069e558ff1cbf1f6dd3be. Their checks included the nonprincipal norm extension, the principal-slice normalization, and the disjoint-tube weights. The explicit zero-probability case in the proof of GC4 was added after review.
