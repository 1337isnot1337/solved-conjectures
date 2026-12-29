# The theta-kernel equation for the slow Salem channel

**Partial research (2026-11-30).** For the Lorentz lattice of a Salem
input of degree $`2d\ge6`$, the normalized Siegel theta kernel satisfies
```math
 (\Delta_z-(2d-3))\Theta_L=4\Delta_{d-1}\Theta_L.
```
The finite-discriminant average descends to the full integral quotient.
Its pairing with any $`L^2`$ eigenfunction at $`2d-3`$ is rigorously
defined, modular of weight $`d-1`$, harmonic, and decays at the modular
cusps. Its positive-index Fourier coefficient recovers the corresponding
scalar coordinate of the full shell.

The proof uses the classical theta/Weil conventions cited below,
the saved rational cusp estimates, and a direct kernel calculation.
It identifies the modular object attached to the
[isolated slow projection](slow-spherical-channel.md), but proves
no uniform coefficient or Cartan-period bound. The derivation has
signature $`(2d-1,1)`$; it is not a reduction of full Lehmer to Salem.

## 1. Quadratic form, Weil type and theta normalization

Let $`L`$ be an even integral lattice of signature $`(2d-1,1)`$,
$`d\ge2`$, with $`Q(x)=B(x,x)/2`$. Thus $`B`$ is the lattice
bilinear form. Put
```math
 D=L^\vee/L,\qquad e(t)=e^{2\pi it},\qquad k=d-1.
```
For the physical hyperboloid use the real bilinear form
$`\langle x,y\rangle_Q=B(x,y)/2`$, so $`Q(x)=\langle x,x\rangle_Q`$.
The negative unit vectors $`z`$, with $`Q(z)=-1`$ and a fixed
time orientation, carry the hyperbolic metric of curvature $`-1`$.
Their dimension is $`h=2d-1`$.

Use the finite Weil representation $`\rho_L`$, not its dual:
```math
 \rho_L(T)e_\gamma=e(Q(\gamma))e_\gamma,\qquad
 \rho_L(S)e_\gamma
 =\frac{e((2-2d)/8)}{\sqrt{|D|}}
       \sum_{\beta\in D}e(-B(\beta,\gamma))e_\beta.
 \tag{TP1}
```
Here $`S=(\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right),
\sqrt{\tau})`$ has the standard metaplectic square root.
These conventions, the modular Laplacian below, and the theta
normalization are those in
[Bruinier--Schwagenscheidt, Sections 2.1, 2.3 and 2.5](https://link.springer.com/article/10.1007/s00209-020-02572-y).
Its theta transformation statement cites Borcherds, Theorem 4.1.
Only these classical conventions are used from that source.

For $`x\in L^\vee`$, define
```math
 \zeta_z(x)=-\langle x,z\rangle_Q,\quad
 a=Q(x),\quad b=Q_z(x)=a+2\zeta_z(x)^2.
```
The positive majorant $`Q_z`$ is the sum of the squared physical
positive and negative coordinates. For $`\tau=u+iv`$, let
```math
 \psi_x(\tau,z)
 =v^{1/2}\exp(2\pi iua-2\pi vb),\qquad
 \Theta_L(\tau,z)=
     \sum_{x\in L^\vee}\psi_x(\tau,z)e_{x+L}.
 \tag{TP2}
```
It transforms with weight $`k=(2d-2)/2=d-1`$ for $`\rho_L`$.
Explicitly $`\Theta_L(M\tau,z)
=\phi(\tau)^{2k}\rho_L(M,\phi)\Theta_L(\tau,z)`$.
The factor $`v^{1/2}`$ in TP2 is essential for both this
weight and the constant in the differential equation.

## 2. Positive geometric and modular Laplacians

Let $`\Delta_z`$ be the positive geometric Laplacian, the negative
of the metric divergence-gradient operator. The elementary
hyperboloid identities are
```math
 |\nabla\zeta_z(x)|^2=a+\zeta_z(x)^2,\qquad
 \Delta_z\zeta_z(x)=-h\zeta_z(x).
```
Indeed the tangent gradient is $`-x+\zeta_z(x)z`$, and its
covariant derivative has tangent part $`\zeta_z(x)`$ times
the identity. Hence for a smooth one-variable function $`f`$,
```math
 \Delta_z f(\zeta)
 =-(a+\zeta^2)f''(\zeta)-h\zeta f'(\zeta).
 \tag{TP3}
```
There is no assumption that $`a`$ is positive.

The weight-$`k`$ modular Laplacian is
```math
 \Delta_k=-v^2(\partial_u^2+\partial_v^2)
                 +ikv\partial_u-kv\partial_v.
 \tag{TP4}
```
This is the conventional holomorphic-weight Laplacian: it
annihilates holomorphic functions of modular weight $`k`$.

## 3. The exact single-vector calculation

For fixed $`\tau`$, the $`\zeta`$-dependent part of TP2 is
$`\exp(-4\pi v\zeta^2)`$. Substituting its two derivatives in
TP3 gives
```math
 \frac{\Delta_z\psi_x}{\psi_x}
 =-64\pi^2v^2\zeta^2(a+\zeta^2)
       +8\pi va+8\pi v(h+1)\zeta^2
 =-16\pi^2v^2(b^2-a^2)
       +4\pi v(h+1)b-4\pi v(h-1)a.
 \tag{TP5}
```
Direct differentiation in $`u,v`$ gives
```math
 \frac{\Delta_k\psi_x}{\psi_x}
 =-4\pi^2v^2(b^2-a^2)
       +2\pi v(k+1)b-2\pi kva+\frac{1-2k}{4}.
 \tag{TP6}
```
Since $`h=2k+1`$, comparison yields
```math
 \boxed{\displaystyle
   \Delta_z\psi_x
      =4\Delta_k\psi_x+(2d-3)\psi_x.
 }
 \tag{TP7}
```
The zero vector is included: then $`\psi_0=v^{1/2}`$, and the
constant $`(1-2k)/4`$ in TP6 gives exactly the cancellation
required by $`\Delta_z\psi_0=0`$.

For $`z,\tau`$ in compact sets with $`v>0`$, every fixed
derivative of TP2 is bounded by a fixed polynomial in $`x`$
times a positive definite Gaussian. Thus the series and its
fixed derivatives converge locally uniformly. Summation is
legitimate and proves the vector-valued kernel equation
```math
 \boxed{\displaystyle
 (\Delta_z-2d+3)\Theta_L=4\Delta_k\Theta_L.
 }
 \tag{TP8}
```
This is a kernel identity before integrating over either
arithmetic quotient.

## 4. The full integral group and the actual shell coefficient

The vector-valued theta kernel is invariant under the discriminant
kernel in $`O(L)`$. For a larger integral arithmetic group $`\Gamma`$,
let $`H_\Gamma`$ be its finite image in $`O(D)`$, acting by
permutation of the basis $`e_\gamma`$, and set
```math
 \overline\Theta_L
   =\frac1{|H_\Gamma|}\sum_{\sigma\in H_\Gamma}\sigma\Theta_L.
 \tag{TP9}
```
This finite average is $`\Gamma`$-invariant in the hyperbolic
variable. Discriminant automorphisms commute with $`\rho_L`$;
the same modular weight and TP8 remain valid. Every
discriminant automorphism fixes zero, so
$`(\overline\Theta_L)_0=(\Theta_L)_0`$.

Now specialize to $`L=O_E`$ with the Salem trace norm, whose
integral norm-$`d`$ shell is the [one used in the full-horospherical model (FH5)](full-horospherical-dynamics.md#3-the-full-gaussian-retains-exactly-order-1r-l_-unit-mass).
Since $`Q(L)\subset\mathbb Z`$,
```math
 \int_0^1(\Theta_L)_0(u+iv,z)e^{-2\pi idu}\,du
 =v^{1/2}e^{-2\pi vd}
       \sum_{\substack{x\in L\\Q(x)=d}}
                     e^{-4\pi v\zeta_z(x)^2}.
 \tag{TP10}
```
At $`v_0=d/(2\pi)`$, the normalized shell is therefore
```math
 F_d(z)=\frac{\sqrt{2\pi}}{2\omega}e^{d^2}
     \int_0^1(\overline\Theta_L)_0(u+iv_0,z)
                                    e^{-2\pi idu}\,du.
 \tag{TP11}
```
Here $`\omega`$ is the same relative-unit torsion multiplicity
as in the saved shell; the oriented factor $`1/2`$ is retained.

## 5. The spectral pairing identity

The [isolated slow eigenvalue (SC1)](slow-spherical-channel.md#1-the-next-classical-spectral-interval) is $`2d-3`$.
The identity obtained by pairing TP8 against a $`\Delta_z`$-eigenfunction
$`\varphi`$ of eigenvalue $`\lambda`$ gives
```math
 \Delta_k\left(\int_{\Gamma\backslash G/K}
          \overline\Theta_L(\tau,z)\overline{\varphi(z)}\,dm(z)\right)
 =\frac{\lambda-(2d-3)}4
       \int_{\Gamma\backslash G/K}
          \overline\Theta_L(\tau,z)\overline{\varphi(z)}\,dm(z).
 \tag{TP12}
```
Equation TP12 requires convergence, differentiation under the
integral, and an appropriate self-adjointness or boundary argument.
TP8 alone is not a justification. The following section supplies
these steps in degree at least six. Harmonicity would not by itself
prove holomorphy, vanishing, or a useful bound for the coefficient
or its Cartan period.

## 6. The $`L^2`$ pairing justification

Assume $`d\ge3`$, and let $`Y=\Gamma\backslash G/K`$ carry its
Haar probability. Use the finite-discriminant average TP9, so
every component is a well-defined scalar function on $`Y`$.
For $`\tau`$ in a fixed compact subset of the upper half-plane,
every fixed modular derivative and geometric right Lie derivative
of $`\overline\Theta_L(\tau,\cdot)`$ is bounded in absolute value
by $`C\Theta_{b,L^\vee}`$ for some fixed $`b>0`$:
```math
 \Theta_{b,L^\vee}(g)
       =\sum_{x\in L^\vee}e^{-b|g^{-1}x|^2}.
 \tag{TP13}
```
Polynomial factors in the physical vector $`g^{-1}x`$ from
geometric differentiation are absorbed by reducing the Gaussian
exponent. Modular derivatives obey the same bound because
$`|Q(x)|\le |g^{-1}x|^2`$. The factors $`v^{1/2}`$ and its
derivatives are uniformly bounded on the chosen modular compact set.
There are only finitely many discriminant components.

The [rational-cusp proof (SQ1)--(SQ7)](full-shell-horospherical-transfer.md#4-theta-growth-in-a-rational-witt-cusp) applies verbatim to
$`L^\vee`$. It is a fixed rational lattice commensurable with
$`L`$; after the finitely many rational cusp translates it lies
in one enlarged rational coordinate grid. Each coset sum is
bounded by the full positive sum on that grid. The same triangular
summation gives $`\Theta_{b,L^\vee}(g)=O(e^t)`$ on a cusp,
where Haar density is $`e^{-(2d-2)t}`$. Thus TP13 and all the
listed derivatives belong to $`L^2(Y)`$, locally uniformly in
$`\tau`$. Dominated difference quotients give smooth dependence
on $`\tau`$ as an $`L^2(Y)\otimes\mathbb C[D]`$-valued function.

Use the [fixed-convolution compact cutoffs (SQ8)--(SQ9)](full-shell-horospherical-transfer.md#6-positive-compact-cutoffs-converge-in-every-such-norm), and
average them over right $`K`$. Multiplying each theta component
by these cutoffs gives compact smooth right-$`K`$-invariant
approximants converging in the geometric graph norm, by the same
Leibniz and dominated-convergence argument. Closedness of the
positive geometric Laplacian therefore gives
$`\overline\Theta_L(\tau,\cdot)\in\mathop{\mathrm{Dom}}\Delta_z`$.
No integration by parts at a cusp boundary is needed.

For any scalar $`L^2`$ eigenfunction
$`\Delta_z\varphi=\lambda\varphi`$, define
```math
 \mathcal H_\varphi(\tau)
    =\int_Y\overline\Theta_L(\tau,z)
                         \overline{\varphi(z)}\,dm(z).
 \tag{TP14}
```
The integral is absolutely convergent componentwise by
Cauchy--Schwarz. Its modular derivatives pass under this
continuous $`L^2`$ pairing. Self-adjointness now proves
```math
 \Delta_k\mathcal H_\varphi
    =\frac{\lambda-(2d-3)}4\mathcal H_\varphi.
 \tag{TP15}
```
Integration preserves the weight-$`k`$ transformation law for
$`\rho_L`$ established in TP1--TP2 and TP9.
At $`\lambda=2d-3`$, this is a smooth modular function annihilated
by $`\Delta_k`$. No cusp-growth condition is included in this
conclusion, so a harmonic-Maass-form designation is not needed.

The same compact-$`u`$ domination and TP11 also give the exact
coefficient identity
```math
 \langle F_d,\varphi\rangle_{L^2(Y)}
   =\frac{\sqrt{2\pi}}{2\omega}e^{d^2}
       \int_0^1\mathcal H_{\varphi,0}(u+iv_0)
                                   e^{-2\pi idu}\,du,
 \qquad v_0=\frac d{2\pi}.
 \tag{TP16}
```
This identifies the scalar coordinates of the slow projection
through a modular harmonic pairing. It gives no bound for
those coordinates, for $`\mu(\Pi_1F_d)`$, or for the dimension
and arithmetic complexity of the resulting modular space.

## 7. Decay after removing the zero vector

Continue to assume $`d\ge3`$, and put $`m=2d-2`$. Uniformly
in $`u\in\mathbb R`$ and $`v\ge1`$, the fixed-lattice
estimate is
```math
 \left\|\overline\Theta_L(u+iv,\cdot)-\sqrt v\,e_0
       \right\|_{L^2(Y)\otimes\mathbb C[D]}
       \le C_E v^{-(m-2)/4}.
 \tag{TP17}
```
Here and below $`C_E`$ may depend on the lattice, rational cusp
coordinates and degree; this is not a uniform estimate.

To prove it, bound the vector norm by
$`\sqrt v\sum_{x\in L^\vee\setminus\{0\}}e^{-2\pi vQ_z(x)}`$.
Use the same [finite rational Witt-grid covering (SQ2)](full-shell-horospherical-transfer.md#4-theta-growth-in-a-rational-witt-cusp).
After changing fixed constants, the grid majorant on each
cusp is
```math
 \sqrt v
 \sum_{\substack{a,c\in\mathbb Z,\ w\in\mathbb Z^m
                 \\ (a,w,c)\ne0}}
 \exp\!\left[-b v\left(
    e^{2t}a^2+|w+\ell a|^2+
       e^{-2t}(c+L(w)+c_0a)^2\right)\right].
```
The notation $`a,c`$ here denotes grid coordinates, not the norm
variable in TP2. The fixed rational denominator has been absorbed
into $`b>0`$ and the triangular coefficients. It suffices to
consider $`t\ge0`$; the remaining bounded range is compact.

Split this sum into three disjoint parts. If $`a\ne0`$, summing
the shifted $`c`$ Gaussian gives $`C(1+e^t/\sqrt v)`$, and
the shifted $`w`$ Gaussian has a uniform bound for $`v\ge1`$.
The remaining $`a`$ sum is at most $`C e^{-cve^{2t}}`$.
If $`a=0`$ but $`w\ne0`$, the transverse shift vanishes, so
the $`w`$ sum is at most $`C e^{-cv}`$, with the same
$`c`$-sum bound.

Finally, if $`a=w=0`$ and $`c\ne0`$, use
```math
 \sum_{j\in\mathbb Z\setminus\{0\}}e^{-s j^2}
       \le C s^{-1/2}e^{-s/2}\quad(s>0).
```
For $`s\le1`$ this follows from the ordinary Gaussian integral;
for $`s\ge1`$ a geometric tail bounds the sum by $`C e^{-s}`$.
Thus this third contribution is at most
$`C e^t e^{-cv e^{-2t}}`$.
The full vector norm is consequently bounded by
```math
 C\left[(\sqrt v+e^t)e^{-cv}
                  +e^t e^{-cv e^{-2t}}\right].
 \tag{TP18}
```
The finite discriminant average cannot enlarge the vector norm.

Square TP18 and integrate against cusp Haar density $`e^{-mt}`$.
The first term gives $`O((v+1)e^{-2cv})`$. For the second,
the substitution $`r=v e^{-2t}`$ gives
```math
 \int_0^\infty e^{-(m-2)t}e^{-2cv e^{-2t}}\,dt
 =\frac12 v^{-(m-2)/2}
       \int_0^v r^{(m-2)/2-1}e^{-2cr}\,dr
 \le C_{m,c}v^{-(m-2)/2}.
```
On the bounded complement the nonzero lattice minimum is positive,
so the corresponding theta sum has exponential decay in $`v`$.
The finite covering therefore proves TP17.

For a mean-zero eigenfunction $`\varphi`$, Cauchy--Schwarz now gives
```math
 \|\mathcal H_\varphi(u+iv)\|_{\mathbb C[D]}
 \le C_E\|\varphi\|_2 v^{-(m-2)/4}
 =C_E\|\varphi\|_2 v^{-(k-1)/2}.
 \tag{TP19}
```
Every slow eigenfunction is mean zero because $`2d-3>0`$.
The estimate is uniform in $`u`$ and holds for every component.
The vector-valued modular transformation law supplies the same
decay statement at any cusp of the scalar discriminant-kernel
description, after applying its finite Weil matrix.
In particular all nondecaying constant Fourier terms vanish.
No Petersson-$`L^2`$ assertion is inferred merely from TP19:
its displayed exponent is borderline before exploiting harmonicity.

## 8. Written-proof review

On 2026-11-30 the coordinating researcher read the actual
(TP1)--(TP19) scratch and passed its mathematical review.
An independent reviewer read (TP1)--(TP19) and the actual
Bruinier--Schwagenscheidt normalization statements; that
mathematical/source review passed. The physical-vector precision
in the cusp derivative estimate is included.

The coordinating researcher and independent reviewer also read the
integrated file and its navigation; both final reviews passed.
No numerical test or Lean verification is claimed. The coefficient and period bounds
needed for a uniform Mahler gap remain open.
