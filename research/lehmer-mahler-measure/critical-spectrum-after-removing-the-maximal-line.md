# A discriminant saving after removing the maximal cusp line

Let $`F`$ range over the bounded-Salem trace fields of GS1, of degree $`d`$, absolute discriminant $`D`$ and growing root discriminant $`r=D^{1/d}`$. For $`U=U_*(z)`$ the largest rational-line height, put $`R_z(s)=E(z,s)-U^s-\phi(s)U^{1-s}`$. There is a uniform critical-line bound
```math
 |R_z(1/2+it)|\le C_B^d D^{1/3}(1+|t|)^{2d+1}
             \qquad(z\text{ on the maximal quotient},\ t\in\mathbb R).
                                                                         \tag{CR1}
```
The two explicit terms may grow with $`z`$. CR1 improves the power $`1/2`$ in GS4–GS6 for the remainder. For the weight-three period energy it gives an approximation to the full critical spectrum from cusp heights above $`D^{2/3}`$, with squared error of order $`C_B^d D^{2/3}/K`$ times the squared mean. [Functional equation, residue subtraction and critical division GS3–GS6](global-critical-mean-square-of-the-period-energy.md). [Pointwise cusp counts GPC1–GPC5](global-pointwise-bound-for-rational-cusp-multiplicity.md).

## Counting the terms in the completed series

Remove one line attaining $`U`$ and write $`h_\ell`$ for the heights of the other lines. All satisfy $`h_\ell\le1`$ by the determinant inequality. For $`\eta=1/\log d`$, the all-threshold bound GPC5, the class number formula and the real-axis estimate in GS5 give
```math
 C_v(z)\le 1+C_B^d D^{1/6} v^{-2/3-2\eta/3}
                \max(1,(Dv)^{-2/3})\qquad(0\lt v\le1).                    \tag{CR2}
```
Indeed $`\zeta_F(1+\eta)\le C_B^d`$ by SM4 and $`h_FR_F\le C_B^d\sqrt D`$ by the residue bound in GPC5. Also $`D^\eta\le C_B^d`$ by LF2. Consequently
```math
 \sum_{\ell} h_\ell^{1/2}\min(1,(D h_\ell)^2)
                          \le C_B^d D^{1/3}.                            \tag{CR3}
```
To check this, sum over dyadic height intervals with endpoint $`1/D`$ in both directions, stopping at one. An interval with lower endpoint $`v`$ contributes at most $`C v^{1/2}\min(1,(Dv)^2)C_v(z)`$. Above $`1/D`$ the contribution from the second term in CR2 decreases geometrically with increasing $`v`$ as $`v^{-1/6-2\eta/3}`$. Below $`1/D`$ it decreases with decreasing $`v`$ as $`v^{7/6-2\eta/3}`$. Both sums are bounded by their scale at $`1/D`$, which is $`C_B^dD^{1/3+2\eta/3}`$. The additive one in CR2 contributes only an absolute constant.

## A two-sided Mellin cutoff

Write $`\gamma(s)=D^s\pi^{-ds}\Gamma(s)^d`$, so $`\Lambda_F(2s)=\gamma(s)\zeta_F(2s)`$. The completed remainder $`B_z(s)=\Lambda_F(2s)R_z(s)`$ is entire, symmetric under $`s\mapsto1-s`$, and bounded at large ordinates on each fixed vertical strip at fixed $`F,z`$, as proved in GS3–GS4. For $`s_t=1/2+it`$ the residue theorem gives
```math
 B_z(s_t)=\sum_{\epsilon=\pm1}\frac1{2\pi i}
  \int_{(2)} B_z(s_{\epsilon t}+w)\,e^{dw^2}\,\frac{dw}{w}.            \tag{CR4}
```
Shift the contour for $`\epsilon=1`$ to real part minus two, collecting the pole at zero. Reflection in $`w`$ and the functional equation give the second integral. On the right of absolute convergence expand
```math
 B_z(s)=\gamma(s)\sum_{\ell,\mathfrak a}
       (h_\ell/(N\mathfrak a)^2)^s
       -\gamma(s-1/2)U^{1-s}\sum_{\mathfrak a}(N\mathfrak a)^{1-2s}.
```
Both sums over $`\mathfrak a`$ run through the nonzero integral ideals. The factor $`e^{dw^2}`$ gives integrable absolute majorants on each integration line.

For either sign $`t'=\pm t`$, divide by $`|\gamma(s_t)|`$. Up to factors of modulus one, a term of the first sum contributes a factor $`\sqrt{h_\ell}/n`$ outside the integral, and one of the second contributes $`\pi^{d/2}\sqrt{U/D}`$, with $`n=N\mathfrak a`$. The respective kernels are
```math
 \begin{aligned}
 W_j(X)&=\frac1{2\pi i}\int_{(2)}
   \left(\frac{\Gamma(s_{t'}+w-j/2)}{|\Gamma(s_t)|}\right)^d
   \pi^{-dw}X^w e^{dw^2}\,\frac{dw}{w},\qquad j=0,1,
 \\ X_0&=Dh_\ell/n^2,\qquad X_1=D/(Un^2).
 \end{aligned}
```
For $`j=0`$ and $`X\ge1`$, move the kernel line to $`\mathop{\rm Re}w=-1/4`$. Only $`w=0`$ contributes a residue, of absolute value one. For $`j=1`$ and $`X\ge1`$, move only to $`\mathop{\rm Re}w=1/4`$. For $`X\le1`$ keep the initial line. With $`L_t=C^d(1+|t|)^{2d}`$ we obtain
```math
 |W_0(X)|\le L_t\min(1,X^2),\qquad
 |W_1(X)|\le L_t\min(X^{1/4},X^2).                                    \tag{CR5}
```
Indeed Stirling on these fixed lines bounds each gamma ratio by $`C(1+|t|)^2(1+|\mathop{\rm Im}w|)^2 e^{\pi|\mathop{\rm Im}w|/2}`$. Its $`d`$th power is integrable against $`e^{-d(\mathop{\rm Im}w)^2}`$ at cost $`C^d(1+|t|)^{2d}`$. The positive shift for $`j=1`$ keeps its gamma poles off the contour even at $`t=0`$.

For the first kernel, write $`X=Dh_\ell\le D`$. When $`X\ge1`$, bound $`\min(1,(X/n^2)^2)`$ by $`(X/n^2)^{\eta/2}`$. When $`X<1`$, bound it by $`X^2/n^4`$. This gives
```math
 \sum_{\mathfrak a}\frac1n\min(1,(X/n^2)^2)
       \le C_B^d\min(1,X^2),
```
by $`D^{\eta/2}\zeta_F(1+\eta)\le C_B^d`$. CR3 now bounds the first contribution by $`C_B^d L_t D^{1/3}`$.

For the scattering contribution put $`Z=\sqrt{D/U}`$. If $`Z\ge1`$, the two exponents in CR5 enclose $`(1+\eta)/2`$, so
```math
 \frac1Z\sum_{\mathfrak a}
       \min((Z/n)^{1/2},(Z/n)^4)\le Z^\eta\zeta_F(1+\eta)\le C_B^d.
```
The last inequality uses $`U\ge(\pi/4)^d/D`$ by AH2. If $`Z<1`$, the sum after division by $`Z`$ is $`Z^3\zeta_F(4)\le C^d`$. Combining the two integrals in CR4 bounds $`|\zeta_F(1+2it)R_z(s_t)|`$ by $`C_B^d(1+|t|)^{2d}D^{1/3}`$. Divide using GS5, whose cost is at most $`C_B^d(1+|t|)`$. At the central point take the continuous value. This proves CR1.

## Approximating the critical spectrum from the disjoint cusps

Use the probability measure, normalization $`K`$, intensity $`e=\sum_j w_j|f_j|^2`$, and complex circle mean $`M_{i\theta}e`$ of GS7–GS8. Fix $`0<b<\theta'<\theta<\pi/2`$. Put $`m_\theta(t)=P_{-1/2+it}(\cos\theta)`$ and let $`H_{M_{i\theta}e}(y)`$ be the linear all-cusp horosphere average on the actual cover. For $`T=D^{2/3}`$ define the explicit transform
```math
 Z_{e,\theta}^{>T}(s_t)=\frac{K}{m_\theta(t)^d}
     \int_T^\infty H_{M_{i\theta}e}(y)
        (y^{s_t}+\phi(s_t)y^{1-s_t})\frac{dy}{y^2}.
```
Then for almost every $`t`$,
```math
 \begin{aligned}
 |Z_e(s_t)-Z_{e,\theta}^{>T}(s_t)|
       &\le C_{B,b,\theta}^d D^{1/3}e^{-bd|t|}\bar e,
 \\ \frac1{4\pi K}\int_{\mathbb R}
          |Z_e(s_t)-Z_{e,\theta}^{>T}(s_t)|^2\,dt
       &\le C_{B,b,\theta}^d\frac{D^{2/3}}K\,\bar e^2 .
 \end{aligned}                                                        \tag{CR6}
```
Indeed the exact critical pairing of GS8 identifies $`m_\theta(t)^d Z_e(s_t)`$ with the integral of $`E(z,s_t)M_{i\theta}e(z)`$. The contribution of $`R_z`$ is bounded by CR1 and $`\|M_{i\theta}e\|_1\le C_\theta^d\bar e`$. On $`U\le T`$ the two radial terms together have modulus at most $`2\sqrt T`$. On $`U>T>1`$ there is a unique maximizing line throughout each horizontal torus. Unfolding its radial integral gives exactly the transform displayed above, multiplied by $`m_\theta(t)^d`$. All integrals converge by GS7–GS8. The positive Mehler integral gives $`m_\theta(t)\ge c_{\theta',\theta}e^{\theta'|t|}`$. The difference $`\theta'-b>0`$ absorbs the polynomial in CR1 to the degree-dependent constant. Squaring and integrating proves the second estimate with the normalization of WM6. [Analytic multiplier and weighted pairing](global-critical-mean-square-of-the-period-energy.md#pairing-with-the-actual-intensity).

There is a version stated only in terms of the positive intensity. For a suitable $`a_\theta>0`$, set
```math
 q_e=\frac1{\bar e}\int_{U> e^{-a_\theta d}D^{2/3}} e\,d\mu
       \qquad(\bar e>0).
```
Then the full spherical projection satisfies
```math
 \|Pe\|_2^2\le \frac{C_{B,\theta}^d}{K}
                    (D^{2/3}+Dq_e)\bar e^2 .                          \tag{CR7}
```
For the two real translates in the polarization of $`M_{i\theta}`$, the maximal height changes by at most $`e^{a_\theta d}`$ in either direction by GS8. Apply Cauchy–Schwarz to the two factors on $`U>T`$ with weight $`\sqrt U`$, then change variables in each integral using right Haar. This gives
```math
 \int_{U>T}\sqrt U\,|M_{i\theta}e|\,d\mu
 \le C_\theta^d \int_{U>e^{-a_\theta d}T}\sqrt U\,e\,d\mu .
```
When $`q_e>0`$, split the last integral at $`A=D/q_e\ge D`$. The part at $`U\le A`$ costs at most $`q_e\sqrt A\,\bar e`$. Unfolding the part at $`U>A`$ and applying the supremum in WM9 costs at most $`2C_B^d D\bar e/\sqrt A`$, as in GS7. Their sum is at most $`C_B^d\sqrt{Dq_e}\,\bar e`$. The same bound is immediate if $`q_e=0`$. The multiplier lower bound gives exponential decay after division by $`m_\theta(t)^d`$, so CR6 and WM6 yield CR7.

Thus a contribution on the previous full $`D/K`$ scale, up to exponential factors in $`d`$, requires mass in the indicated deep cusps. CR6 uses the polarized intensity in its signed approximation. CR7 uses the actual positive mass for its bound. Even the term $`D^{2/3}/K`$ can exceed the sufficient target $`K/u`$ at $`u=(\pi/4)^d/D`$. These estimates leave the Salem gap open.

## The height at which the remainder estimate is largest

The two estimates used to obtain CR2 have opposite height dependence. Retaining both through CR4 gives a more precise form of CR1. Uniformly in $`z,t`$,
```math
 \frac{|R_z(s_t)|}{C_B^d(1+|t|)^{2d+1}}
 \le
 \begin{cases}
  1+\min\{\sqrt{DU},(D/U)^{1/4}\},& U\le D,
  \\ (D/U)^{3/2},& U>D .
 \end{cases}                                                          \tag{CR8}
```
Here and below the exponential constant can increase. In the first case the two powers agree at $`U=D^{-1/3}`$. For fixed $`0<\delta<1`$, outside $`D^{-1/3-\delta}\le U\le D^{-1/3+\delta}`$ the right side is at most $`1+D^{1/3-\delta/4}`$. This is a localization of the upper bound; no lower bound on the remainder in that band is assumed.

Only the other lines with $`h_\ell\le\min(1,U,U^{-1})`$ enter CR3. At lower endpoints $`v`$ up to this maximum, the number of other lines is bounded by $`C_v-1`$. The content-class estimate GPC3–GPC4 bounds this by $`C^d h_FR_F(\sqrt{U/v}+1/(Dv))`$. In the dyadic sum for CR3 the first term costs $`O((1+\log D)\sqrt U)`$ before multiplying by $`C^d h_FR_F`$. Its per-bin cost is constant above $`1/D`$ and decays as $`(Dv)^2`$ below. The second costs $`O(D^{-1/2})`$, since $`(D\sqrt v)^{-1}\min(1,(Dv)^2)`$ has geometric decay on both sides of $`1/D`$. The class number bound, LF2 and SM4 therefore give $`C_B^d(1+\sqrt{DU})`$.

For the other bound use the slope-box calculation preceding GPC5 before removing $`U`$. Put $`X=(vU)^{-1/2}`$ and $`H=(U/v)^{1/2}`$, both at least one in the range in question. The number of boxes, summed over ideals, is at most $`C^dX^{1+\eta}\zeta_F(1+\eta)`$. GI1 bounds the number of points per box by $`C^d(\sqrt H+H/\sqrt D)`$. Their product bounds $`C_v-1`$ by
```math
 C_B^d U^{-1/4-\eta/2}v^{-3/4-\eta/2}
                    \bigl(1+D^{-1/2}(U/v)^{1/4}\bigr).
```
If $`U\le D`$, the parenthesis is at most $`2\max(1,(Dv)^{-1/4})`$. Multiply by $`v^{1/2}\min(1,(Dv)^2)`$ and sum dyadically. Above $`1/D`$ the exponent of $`v`$ is $`-1/4-\eta/2`$, and below it is $`3/2-\eta/2`$, so the total is at most $`C_B^d(D/U)^{1/4}`$ after absorbing $`(D/U)^{\eta/2}`$ by AH2 and LF2. The scattering contribution in CR5 costs at most $`C_B^d L_t`$.

If $`U>D`$, instead start the dyadic bins at upper endpoint $`1/U<1/D`$ and descend. The denominators $`n`$ in the first kernel cost at most $`\zeta_F(5)`$. Both powers of $`v`$ in the slope estimate are now increasing after multiplication by $`D^2 v^{5/2}`$. The two resulting geometric sums cost at most $`C_B^d((D/U)^2+(D/U)^{3/2})`$, on substituting the upper endpoint. The second kernel costs at most $`C^d L_t(D/U)^{3/2}`$ since $`Z<1`$. Applying GS5 once more proves CR8.
