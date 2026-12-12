# The isolated slow spherical channel

**Partial research (2026-11-30).** On the full integral Salem
quotient in degree $`2d\ge6`$, let $`\Pi_1`$ project onto the
Laplacian eigenvalue $`2d-3`$. The full Gaussian Cartan mean has
the exact fixed-quotient expansion
```math
 \mu(P_R^NF_d)-I_d
   =\tau_m(R)\,\mu(\Pi_1F_d)+O_{E,\mu}(R^{-3/2}),
 \qquad m=2d-2,\quad R\tau_m(R)\longrightarrow c_m.
```
The complementary radial operator has an absolute
$`R^{-3/2}`$ norm bound. Its Cartan-period remainder constant,
and the slow coefficient $`\mu(\Pi_1F_d)`$, are not bounded
uniformly here. The argument refines the
[spherical Gaussian transfer](spherical-gaussian-transfer.md);
it does not establish a Salem gap or cover all reciprocal signatures.

For the actual theta shell in degree $`2d\ge10`$, a later
[modular-lowering argument](theta-second-channel-vanishing.md)
proves that its projection at $`4d-8`$ vanishes. Its remainder
then improves to $`R^{-3}`$, with absolute radial multiplier
constant $`32/(3\sqrt\pi)`$. The universal $`Q_1`$ estimate
for arbitrary functions below remains unchanged.

## 1. The next classical spectral interval

Retain $`m=2d-2\ge4`$, $`G=SO(m+1,1)^\circ`$, $`K=SO(m+1)`$,
the full integral congruence quotient, and the positive Laplacian
$`\Delta`$ of hyperbolic curvature $`-1`$.
Write $`Y=\Gamma\backslash G/K`$ and use its Haar probability.
Let $`\Pi_0`$ be projection onto constants and $`\Pi_1`$ the spectral
projection at the eigenvalue $`m-1`$, possibly zero. Set
```math
 Q_1=1-\Pi_0-\Pi_1,\qquad \rho=m/2,\qquad
 \epsilon_m=\frac1{(m+2)^2+1}.
 \tag{SC1}
```
The actual statement of
[Bergeron--Clozel, Theorem 1.2](https://arxiv.org/pdf/1004.1085)
places the nonconstant spectrum in the pure values
$`j(m-j)`$, $`0<j<\rho`$, and the interval
```math
 [\,\rho^2-(1/2-\epsilon_m)^2,\infty).
```
The [full integral congruence and orbifold hypotheses](spherical-gaussian-transfer.md#3-arithmetic-input-and-the-remaining-period-estimate) are those checked in the spherical-transfer proof.

For a complementary spherical parameter choose $`z\le\rho`$, so
its eigenvalue is $`z(m-z)`$. Once $`z=1`$ is removed, the pure
parameters have $`z\ge2`$, while the high interval has
```math
 z\ge\rho-\frac12+\epsilon_m\ge\frac32+\epsilon_m.
 \tag{SC2}
```
Principal parameters have real part $`\rho`$.
Thus every parameter on $`Q_1L^2(Y)`$ is dominated, in the
spherical-function comparison below, by the real parameter $`3/2`$.
The isolated projection $`\Pi_1`$ is an orthogonal spectral
projection; no multiplicity estimate is needed.

## 2. An absolute remainder bound

Use the [normalized spherical Poisson integral and symmetry (SP5)](spherical-gaussian-transfer.md#2-a-dimension-independent-spherical-multiplier-bound), whose primary source is
[Björklund--Byléhn, Section 6.2, Lemmas 6.2--6.3](https://link.springer.com/article/10.1007/s00208-026-03349-0).
Log-convexity in real $`z`$, symmetry under $`z\mapsto m-z`$,
and the principal-series absolute-value bound give
```math
 |\varphi_z(t)|\le\varphi_{3/2}(t)
 \le(\sinh t)^{-3/2}A_m,\qquad
 A_m=\mathbb E_{\omega\in S^m}(1-\omega_1)^{-3/2}.
 \tag{SC3}
```
For the second inequality,
$`\cosh t-\sinh t\,\omega_1
\ge\sinh t(1-\omega_1)`$ for $`t>0`$.
The beta integral gives more generally
```math
 \mathbb E(1-\omega_1)^{-s}
 =2^{-s}
   \frac{\Gamma(m)\Gamma(m/2-s)}
        {\Gamma(m-s)\Gamma(m/2)}
 \quad(0\lt s\lt m/2).
 \tag{SC4}
```
At $`s=3/2`$, $`A_4=2\sqrt2`$, and
```math
 \frac{A_{m+2}}{A_m}
 =\frac{(m+1)(m-3)}{(m-3/2)(m-1/2)}<1
 \quad(m\ge4).
```
Consequently $`A_m\le2\sqrt2`$ for all even $`m\ge4`$.

The exact spherical-mixture radius is
$`a=(R/\sqrt m)\chi_{m+1}`$, not the ball-mixture radius.
In particular
```math
 \mathbb E a^{-2}=\frac m{m-1}R^{-2},
 \qquad
 \mathbb E a^{-3/2}
 \le\left(\mathbb E a^{-2}\right)^{3/4}
 \le(4/3)^{3/4}R^{-3/2}.
 \tag{SC5}
```
Apply SC3--SC5 to the spectral multiplier of $`\mathscr T_R`$.
With the absolute constant
```math
 C_{\rm rem}=2\sqrt2(4/3)^{3/4},
```
the spherical spectral theorem gives
```math
 \boxed{\displaystyle
 \|\mathscr T_RQ_1 f\|_2
 \le\min\{1,C_{\rm rem}R^{-3/2}\}\|Q_1f\|_2.
 }
 \tag{SC6}
```
This is a norm bound on right-$`K`$-invariant functions and contains
no quotient or dimension factor.

## 3. The exact slow multiplier and its leading coefficient

Write
```math
 \tau_m(R)=\mathbb E_a\varphi_1(\mathop{\mathrm{arsinh}}a),
 \qquad
 c_m=\frac{m-1}{m-2}\sqrt{\frac m2}
             \frac{\Gamma(m/2)}{\Gamma((m+1)/2)}.
 \tag{SC7}
```
This is a positive multiplier and SP7 gives
$`0<\tau_m(R)\le\min\{1,c_m/R\}`$, with
$`c_m\le2\sqrt{2/\pi}`$.
For $`a>0`$, the Poisson integral yields
```math
 a\varphi_1(\mathop{\mathrm{arsinh}}a)
 =\mathbb E_\omega
       \frac1{\sqrt{1+a^{-2}}-\omega_1}
 \longrightarrow \frac{m-1}{m-2}
 \quad(a\to\infty).
```
The integrand is dominated by $`(1-\omega_1)^{-1}`$, which is
integrable for $`m>2`$.
Writing $`a=RV`$, $`V=\chi_{m+1}/\sqrt m>0`$, gives the
integrable second domination
```math
 R\varphi_1(\mathop{\mathrm{arsinh}}(RV))
 \le\frac{m-1}{m-2}\frac1V.
```
Therefore
```math
 \boxed{\displaystyle \lim_{R\to\infty}R\tau_m(R)=c_m.}
 \tag{SC8}
```
This limit is a fixed-$`m`$ assertion; no uniform remainder in
the asymptotic is claimed.

## 4. What is now an arithmetic period coefficient

Let $`F_d`$ be the actual full positive shell and let
$`I_d=m_Y(F_d)`$. Use the original Cartan probability $`\mu`$.
For any integer $`k>\dim(Y)/4`$, let $`B_{E,\mu,k}`$ be the
[compact Sobolev trace constant (SP9)](spherical-gaussian-transfer.md#4-a-fixed-quotient-trace-bound-gives-the-exact-exponent-one). Put
```math
 a_{E,\mu}=\mu(\Pi_1F_d),\qquad
 D_{E,\mu,k}
 =C_{\rm rem}B_{E,\mu,k}
       \|(1+\Delta)^kQ_1F_d\|_2.
 \tag{SC9}
```
These quantities are finite by the [all-order Sobolev argument](full-shell-horospherical-transfer.md#5-all-fixed-right-derivatives-have-the-same-growth); spectral projection and $`\mathscr T_R`$ commute with
$`\Delta`$. The geometric identity SP4 and the smooth
pointwise/spectral identification in SP10 then give
```math
 \left|
   \mu(P_R^NF_d)-I_d-\tau_m(R)a_{E,\mu}
 \right|\le D_{E,\mu,k}R^{-3/2}.
 \tag{SC10}
```
In particular,
```math
 \lim_{R\to\infty}
       R\bigl(\mu(P_R^NF_d)-I_d\bigr)
 =c_m a_{E,\mu}.
 \tag{SC11}
```
No positivity, vanishing, or degree-uniform bound for
$`a_{E,\mu}`$ is inferred. A theta/Borcherds description of
$`\Pi_1F_d`$, or a useful bound for this particular period,
is the next arithmetic question. Even if $`a_{E,\mu}=0`$,
SC10 by itself leaves the nonuniform constant
$`D_{E,\mu,k}`$.

For $`d\ge5`$, [SV10](theta-second-channel-vanishing.md#5-the-actual-cartan-mean-and-the-remaining-constant)
replaces the shell error in SC10 by
$`D^{(3)}_{E,\mu,k}R^{-3}`$. It leaves the slow coefficient
unchanged and still requires an arithmetic bound for its trace
constant. At $`R=I_d^{-1}\ge1`$, the faster contribution to the
unit inequality is $`D^{(3)}_{E,\mu,k}I_d^2`$.

## 5. The separate length-sensitive trace target

Let $`X=\Gamma\backslash G`$, normalize Haar on $`K`$ to mass
one, and let $`dv`$ be a physical Haar measure on $`X`$. Then
$`V_X=\mathop{\mathrm{vol}}_{dv}(X)`$, so probability Haar is
$`dm=dv/V_X`$. The exact normalization identities are
```math
 \|(1+\Delta)^kh\|_{L^2(dv)}
       =\sqrt{V_X}\|(1+\Delta)^kh\|_{L^2(dm)},\qquad
 B_{\rm prob}=\sqrt{V_X}\,B_{\rm phys},
 \tag{SC12}
```
where the trace constants use the same compact period functional
and the corresponding graph norms. Thus any proposed estimate
$`B_{\rm phys}\le C(d,M_0)L_*^{-1/2}`$ must be combined with
the physical-volume shell norm. Passing to probability Haar does
not remove that volume factor.

Physical frame thickness suggests a bounded-overlap trace argument
on the full compact-centralizer orbit, but that estimate, its
primitive axial-period identification, and all degree dependence
remain to be written and audited. They are not used in SC1--SC11.

More generally, a uniform final error constant bounded by
$`A L_*^{-\theta}`$, for any fixed $`0\le\theta<1`$, would suffice
along a scale with $`R\ge1`$ and $`RI_d\le B`$. Indeed the retained unit lower
[bound (FH8)](full-horospherical-dynamics.md#3-the-full-gaussian-retains-exactly-order-1r-l_-unit-mass) gives, with $`\kappa=\sqrt{\pi/21}`$ and $`x=1/L_*`$,
```math
 \kappa x\le B+Ax^\theta,\qquad
 x\le\max\left\{\frac{2B}{\kappa},
       \left(\frac{2A}{\kappa}\right)^{1/(1-\theta)}\right\}.
 \tag{SC13}
```
This is a sufficient conditional inequality, not a trace bound.
The slow-channel decomposition narrows the object to estimate
but does not supply these arithmetic constants.

## 6. Written-proof review

On 2026-11-30 the coordinating researcher and an independent
reviewer each read the actual (SC1)--(SC13) scratch. Both
mathematical reviews passed, including the next spectral interval,
beta-integral and Gaussian moments, the slow-multiplier limit,
the spectral period expansion, and the measure-normalization and
conditional length bookkeeping. The underlying spherical and
Bergeron--Clozel sources retain their prior actual-source reviews.

The coordinating researcher and independent reviewer also read
the final integrated file and its README navigation; both passed.
No numerical test or Lean verification is claimed. No uniform
bound for a period coefficient, graph norm, or trace constant is
asserted.
