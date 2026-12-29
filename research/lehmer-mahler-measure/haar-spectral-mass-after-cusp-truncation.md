# Haar spectral mass after cusp truncation

On the maximal adapted Hilbert quotient use Haar probability $`\mu`$, the all-cusp series $`E(z,s)`$, and the maximal rational-line height $`U=U_*(z)`$. Write $`d=[F:\mathbb Q]`$, $`D=|\mathop{\rm disc}F|`$, $`s_t=1/2+it`$ and $`H(t)=1+\log D+d\log(3+|t|)`$. Let $`K=(2\pi)^d h_F R_F/(4D\zeta_F(2))`$. For $`T\ge1`$ put
```math
 E^T(z,t)=E(z,s_t)-1_{\{U>T\}}(U^{s_t}+\phi(s_t)U^{1-s_t}).
```
For all totally real fields of sufficiently large discriminant, with an absolute implied constant,
```math
 \|E^T(\cdot,t)\|_2^2\ll K[H(t)+\log T],\qquad
 \|R_{\cdot}(s_t)\|_2^2\ll K H(t).                                     \tag{HMS1}
```
Here $`R`$ subtracts the two maximal-height terms everywhere as in FRE1. These estimates also hold for pullbacks to probability-normalized finite covers. On the bounded-Salem sequences of FRE1, $`K\le C_B^d/\sqrt D`$. Thus the global Haar mean square of the maximal-line remainder has a negative discriminant exponent, including throughout the band where the pointwise bound reaches $`D^{1/4}`$. [All-cusp normalization HC1–HC2](second-moment-for-coverage-by-the-adapted-cusps.md). [Residue bound at the end of GPC5](global-pointwise-bound-for-rational-cusp-multiplicity.md). [Pointwise and fixed-torus estimates FRE1–FRE4](a-fourth-root-bound-for-the-nonconstant-eisenstein-remainder.md).

## The exceptional zero in the boundary identity

Write $`\Lambda_F(s)=D^{s/2}\pi^{-ds/2}\Gamma(s/2)^d\zeta_F(s)`$. For $`t\ne0`$, put $`\psi(t)=T^{-2it}\phi(s_t)`$, where $`\phi(s_t)=\Lambda_F(1-2it)/\Lambda_F(1+2it)`$. A dot denotes a derivative in real $`t`$. The scalar Maass–Selberg relation gives
```math
 \frac{\|E^T(\cdot,t)\|_2^2}{K}
       =-\frac1i\frac{\dot\psi(t)}{\psi(t)}
        -\frac{\mathop{\rm Im}\psi(t)}t.                                \tag{HMS2}
```
Indeed the two diagonal terms in the relation at $`s=\sigma+it,\ s'=\sigma-it`$ give $`2\log T-\phi'(s_t)/\phi(s_t)`$ as $`\sigma\to1/2`$. The cross terms give $`-\mathop{\rm Im}(T^{-2it}\phi(s_t))/t`$. On the adapted component GS3 identifies the normalized heights with the standard Hilbert heights. Summing the horospherical coefficients in probability measure gives precisely $`K`$ by HC2. The disjoint-cusp computation applies at large $`T`$. To lower it to any $`T\ge1`$, distinct rational-line heights have product at most one, so the whole added band remains embedded and unfolds. Changing the lower limit changes the squared norm by the integral of the squared constant term on that band, since the remaining Fourier modes average to zero. Integrating $`K|y^{s_t}+\phi(s_t)y^{1-s_t}|^2\,dy/y^2`$ gives exactly the change on the right of HMS2. [Estala Arias, Proposition 14, pp. 14–15](https://arxiv.org/pdf/1112.1146#page=14). [Height identification in GS3–GS4](global-critical-mean-square-of-the-period-energy.md#subtracting-the-maximal-line).

Let $`\beta`$ be the possible simple real zero in Kadiri's low-ordinate exceptional region. If it exists put $`a=1-\beta`$ and $`b(t)=-(a-2it)/(a+2it)`$. In its absence put $`b(t)=-1`$. The exceptional factor alone satisfies
```math
 -\frac1i\frac{\dot b(t)}{b(t)}=\frac{\mathop{\rm Im}b(t)}t
               =\frac{4a}{a^2+4t^2}                                    \tag{HMS3}
```
in the first case, and both sides vanish in the second. Set $`q(t)=\psi(t)/b(t)`$. Both factors have modulus one and $`q(0)=1`$ since $`\phi(1/2)=-1`$ by the simple pole at one. The functional equation and reality give $`i^{-1}\dot\phi(s_t)/\phi(s_t)=-4\mathop{\rm Re}(\Lambda'_F/\Lambda_F)(1+2it)`$, with the dot evaluated along $`s_t`$. For $`v\ne0`$ the real part here at $`1+iv`$ equals
```math
 \sum_{\rho=\alpha+i\gamma}
     \frac{1-\alpha}{(1-\alpha)^2+(v-\gamma)^2}
          -\frac1{1+v^2}.
```
This is the positive zero sum for $`s(s-1)\Lambda_F(s)`$ after removing its two linear factors. The sum with the possible exceptional zero deleted is $`O(H(v))`$ uniformly. In detail at $`1+c/H(v)+iv`$ the whole positive sum is $`O(H(v))`$ by the absolute Euler series and the real logarithmic derivative bound in GS5. At $`1+iv`$ each nonexceptional kernel is bounded by a constant times that shifted kernel. For $`|\gamma-v|\le1`$ the zero-free strip gives $`1-\alpha\ge2c/H(v)`$ after choosing $`c`$ small. For the other zeros the squared vertical distance is at least one. This argument uses no Salem hypothesis. [Kadiri, Theorem 1.1](https://arxiv.org/pdf/1106.1868#page=2). [Positive sum and comparison in GS5](global-critical-mean-square-of-the-period-energy.md#uniform-critical-division).

It follows that $`|\dot q(t)|\ll H(t)+\log T`$ and $`|q(t)-1|\ll |t|[H(t)+\log T]`$. In HMS2 the exceptional derivative cancels $`\mathop{\rm Im}b(t)/t`$ exactly by HMS3. The remaining terms are bounded by $`|\dot q(t)|+|q(t)-1|/|t|`$. At zero the all-cusp series and constant term vanish by the functional equation, or one can take the continuous limit. This proves the first inequality of HMS1.

On $`U\le1`$ the square of the radial term is at most $`4U`$. By HC1 its integral there is at most $`4\int_0^1\min(1,K/u)\,du\le4K[1+\log^+(1/K)]`$. The covering bound $`U\ge(\pi/4)^d/D`$ and HC1 imply $`K\ge(\pi/4)^d/D`$, so $`\log^+(1/K)\ll H(0)`$. Apply the first inequality at $`T=1`$ and use the triangle inequality for the second.

## Transfer to the actual positive intensity

Work now on the bounded-Salem sequences of FRE1. Take an actual nonzero weight-three intensity $`e`$ on the finite cover, write $`\bar e=\int e\,d\mu`$ and let $`e_0`$ be its average over the finite fibers of the maximal adapted quotient. Fix $`0<b<\theta<\pi/2`$. Let $`m_\theta(t)=P_{-1/2+it}(\cos\theta)`$ and $`Z_{e,\theta}^{>T}(s_t)`$ be the polarized radial transform from CR6, now with any $`1\le T\le\sqrt D`$. Thus the error is exactly $`m_\theta(t)^{-d}\int E^T(z,t)(M_{i\theta}e)(z)\,d\mu(z)`$ for almost every $`t`$. For $`A>0`$ put $`\eta(A)=\bar e^{-1}\int(e_0-A\bar e)_+\,d\mu`$. Then
```math
 |Z_e(s_t)-Z_{e,\theta}^{>T}(s_t)|
 \le C_{B,b,\theta}^{\,d}e^{-bd|t|}\bar e
       \left[\sqrt{K(H(0)+\log T)A}+D^{1/4}\eta(A)\right].            \tag{HMS4}
```
For the estimate without clipping one may replace the bracket by $`\sqrt{K(H(0)+\log T)}\,\|e_0\|_2/\bar e`$. All the norms and tails of $`e_0`$ are on the maximal quotient. [Definition and multiplier identity CR6](critical-spectrum-after-removing-the-maximal-line.md#approximating-the-critical-spectrum-from-the-disjoint-cusps). [Complex circle means LS2](scattering-below-the-covering-height.md#an-exponential-spectral-tail-for-the-actual-intensities).

Indeed the polarization estimate of LS2 bounds $`|M_{i\theta}e(g)|`$ by $`(\cos\theta)^{-3d}`$ times the compact average of $`\sqrt{e(gkg_+)e(gkg_-)}`$. Bound the geometric mean by the arithmetic mean. After averaging the finite fiber this gives $`(\cos\theta)^{-3d} Q_\theta e_0`$, where $`Q_\theta`$ averages the two real right translates and the compact group on the base frame quotient. It is positive and contractive in both $`L^1`$ and $`L^2`$ by Haar invariance. Split $`e_0`$ into its clip $`\min(e_0,A\bar e)`$ and its nonnegative excess. The clip's squared norm is at most $`A\bar e^2`$, so HMS1 and Cauchy–Schwarz bound its contribution. For the excess use $`\|E^T(\cdot,t)\|_\infty\le C_B^d(1+|t|)^{2d+1}D^{1/4}`$ by FRE1 and $`2\sqrt T\le2D^{1/4}`$. Finally $`m_\theta(t)\ge c_{b',\theta}e^{b'|t|}`$ for $`b<b'<\theta`$. The spare exponential absorbs the displayed polynomial and the mild growth $`H(t)/H(0)`$. This proves HMS4 and the unclipped version.

Only two height ranges can require the intensity tail in HMS4. Fix $`0<\epsilon<1/4`$, set $`A=D^{1-2\epsilon}`$, and define
```math
 I=[D^{-1/2-2\epsilon},D^{-1/2+2\epsilon}]
       \ \cup\ [D^{1/2-2\epsilon},T],
```
omitting an interval with lower endpoint above its upper endpoint. Write $`I^+`$ for these intervals enlarged by a factor $`\exp(a_\theta d)`$ in either direction, with $`a_\theta`$ the real-translate displacement constant of CR7. If
```math
 \int_{\{U\in I^+\}}(e_0-A\bar e)_+\,d\mu\le D^{-\epsilon}\bar e ,
```
then the actual signed and integrated errors satisfy
```math
 \begin{aligned}
 |Z_e(s_t)-Z_{e,\theta}^{>T}(s_t)|
  &\le C_{B,b,\theta}^d e^{-bd|t|}D^{1/4-\epsilon}\bar e ,
 \\ \frac1{4\pi K}\int_{\mathbb R}
       |Z_e(s_t)-Z_{e,\theta}^{>T}(s_t)|^2\,dt
  &\le C_{B,b,\theta}^d D^{1/2-2\epsilon}\bar e^2/K.
 \end{aligned}                                                        \tag{HMS5}
```
In fact outside the first interval FRE1 saves $`D^\epsilon`$ on the remainder. Outside the second interval the radial terms retained on $`U\le T`$ are at most $`2D^{1/4-\epsilon}`$. On $`U\in I`$ the two real translates entering $`Q_\theta`$ have heights in $`I^+`$, since each archimedean logarithmic line height is a Busemann function with Lipschitz constant one. The same comparison in both directions holds for their maximum. The excess integral on this part therefore costs only the stated localized tail. The clipped term has the same saving by $`K\le C_B^d/\sqrt D`$ and $`H(0)+\log T\le C_B^d`$ from LF2. Integrating the resulting exponential proves HMS5. At $`T=\sqrt D`$ the radial transform is exactly that of FRE5. The localized tail condition on the actual period intensity remains unproved.

Finally the normalized truncated spectral kernel defines a Hilbert–Schmidt map
```math
 g\longmapsto m_\theta(t)^{-d}\int g(z)E^T(z,t)\,d\mu(z)
 \quad\text{from }L^2(X,\mu)\text{ to }L^2(\mathbb R,dt/(4\pi K)).
```
Its squared Hilbert–Schmidt norm is at most $`C_\theta^d[H(0)+\log T]`$ for every $`T\ge1`$, by integrating HMS1 against $`m_\theta(t)^{-2d}dt/(4\pi K)`$. The positive Gram operator therefore has its $`j`$th largest eigenvalue at most $`C_\theta^d[H(0)+\log T]/j`$. This controls the remainder kernel independently of the number of synthesis directions. Applying the kernel to the polarized intensity reintroduces the size or concentration of that input, as quantified in HMS4–HMS5.
