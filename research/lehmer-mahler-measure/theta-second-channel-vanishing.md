# The theta shell misses the second spherical channel

**Partial research (2026-11-30).** On an integral Salem
arithmetic quotient in degree $`2d\ge10`$, the actual Gaussian shell
has zero projection onto the spherical eigenvalue $`4d-8`$.
After removing constants and the known slow channel, its
spherical-Gaussian remainder therefore has an absolute
$`R^{-3}`$ multiplier bound. This improves the
[earlier shell remainder](slow-spherical-channel.md).
The later [all-signature spectral-window proof](all-signature-spectral-windows.md)
removes the arithmetic spectral-gap assumption for this actual-shell
conclusion. The universal arbitrary-function estimate in Section 4
retains its stated congruence hypothesis.
The singular Cartan trace constant and slow period remain
uncontrolled. The argument here has negative index one and does
not settle the full reciprocal-signature problem.

## 1. Pairing a second-channel eigenfunction

Put $`k=d-1\ge4`$, $`m=2k`$ and $`Y=\Gamma\backslash G/K`$,
with hyperbolic curvature $`-1`$ and Haar probability. Use an
integral arithmetic quotient and the [finite discriminant average](slow-theta-kernel.md#4-the-full-integral-group-and-the-actual-shell-coefficient)
already checked, so the theta kernel descends. For the universal
arbitrary-function assertion in Section 4, impose the saved
[full integral congruence realization](spherical-gaussian-transfer.md#3-arithmetic-input-and-the-remaining-period-estimate).
Let $`\Delta`$ be the positive geometric
Laplacian and set

```math
 \lambda_1=2k-1=m-1,\qquad
 \lambda_2=2(m-2)=4k-4,\qquad
 \lambda_3=3(m-3)=6k-9.
 \tag{SV1}
```

Take any $`L^2`$ eigenfunction $`\varphi`$ at $`\lambda_2`$.
It has mean zero. The [actual graph-domain proof TP13--TP16](slow-theta-kernel.md#6-the-l2-pairing-justification)
applies to arbitrary geometric $`L^2`$ eigenfunctions and gives

```math
 \begin{aligned}
 H_\varphi(\tau)
   &=\int_Y\overline\Theta_L(\tau,z)
                              \overline{\varphi(z)}\,dm(z),
 \\ \Delta_k H_\varphi&=\delta H_\varphi,
 \qquad \delta=\frac{\lambda_2-\lambda_1}{4}
                         =\frac{2k-3}{4}.
 \end{aligned}
 \tag{SV2}
```

The bar on theta is its finite orthogonal average. The modular
weight is $`k`$ and its finite Weil representation $`\rho_L`$
is unitary. All modular derivatives are legitimate by the saved
locally uniform $`L^2`$ bounds. The [sharpened cusp estimate TP17--TP19](slow-theta-kernel.md#7-decay-after-removing-the-zero-vector)
and the mean-zero condition give, uniformly in $`u`$ and every
component,

```math
 H_\varphi(u+iv)=O_{\varphi,L}\bigl(v^{-(k-1)/2}\bigr),
 \qquad v\ge1.
 \tag{SV3}
```

This is a fixed-lattice bound; its constant is not uniform.

## 2. Ordinary Petersson domains and modular lowering

At weight $`w`$, use the ordinary Petersson measure
$`v^w\,du\,dv/v^2`$ and the standard Hermitian norm on the
finite Weil space. Diagonalize the finite-order translation
$`\rho_L(T)`$ and expand in its rational Fourier frequencies.
The zero-frequency solutions of SV2 are

```math
 v^{-1/2},\qquad v^{3/2-k},
 \tag{SV4}
```

because $`\Delta_k v^a=-a(a+k-1)v^a`$. Since $`k\ge4`$,
SV3 excludes the first solution. Every nonzero-frequency
equation is a second-order Whittaker equation. Its two solutions
have exponential rates $`e^{2\pi|\ell|v}`$ and
$`e^{-2\pi|\ell|v}`$, times powers of $`v`$; polynomial
growth excludes the growing solution. Smooth Fourier data on a
fixed strip then give exponential decay of the nonzero-frequency
part with every fixed modular derivative. There are only finitely
many translation eigenvalues, so the least nonzero frequency is
positive for this fixed lattice.

Thus $`H_\varphi`$ has constant term $`Cv^{3/2-k}`$ and
exponentially decaying remainder. Its Petersson cusp integrand is
$`O(v^{1-k})`$, which is integrable. Introduce

```math
 L_w=-2iv^2\partial_{\overline\tau},\qquad
 R_w=2i\partial_\tau+\frac wv.
```

Lowering changes weight $`w`$ to $`w-2`$ without changing
$`\rho_L`$. The constant term of $`L_kH_\varphi`$ is
$`(3/2-k)Cv^{5/2-k}`$. Its Petersson cusp integrand, now at
weight $`k-2`$, is again $`O(v^{1-k})`$. These bounds also
hold after the fixed derivatives used below.

Integration by parts for compactly supported automorphic
functions, with unitarity of $`\rho_L`$, gives

```math
 L_w^*=-R_{w-2},\qquad
 \Delta_w=-R_{w-2}L_w=L_w^*L_w,\qquad
 \Delta_{w-2}L_w=L_w\bigl(\Delta_w-(w-2)\bigr).
 \tag{SV5}
```

These identities extend to the two functions here by cusp
cutoffs. Finite-edge boundary terms cancel; the upper-edge
terms are $`O(V^{2-k})`$ and tend to zero. The same derivative
estimates give convergence in the required graph norms. Thus
no height weight is hidden in the Petersson domain argument.

If $`H_\varphi\ne0`$, then

```math
 \|L_kH_\varphi\|_{k-2}^2
      =\delta\|H_\varphi\|_k^2>0.
```

But SV5 would make this nonzero lowered function an $`L^2`$
eigenfunction of $`\Delta_{k-2}`$ at
$`\delta-(k-2)=(5-2k)/4<0`$, contradicting
$`\Delta_{k-2}=L_{k-2}^*L_{k-2}\ge0`$. Consequently

```math
 H_\varphi=0
 \quad\text{for every }\Delta\varphi=\lambda_2\varphi.
 \tag{SV6}
```

## 3. Exact vanishing for the shell

For the [same full Gaussian shell](full-horospherical-dynamics.md#3-the-full-gaussian-retains-exactly-order-1r-l_-unit-mass),

```math
 F_d(z)=\frac{\sqrt d}{2\omega}
        \sum_{\substack{x\in\mathcal O_E\\Q(x)=d}}
                                      e^{-2d\zeta_z(x)^2},
```

SQ gives $`L^2`$ membership and every fixed geometric graph
domain. The exact coefficient extraction TP11 at
$`v_0=d/(2\pi)`$ gives

```math
 \langle F_d,\varphi\rangle_Y
 =\frac{\sqrt{2\pi}}{2\omega}e^{d^2}
       \int_0^1 H_{\varphi,0}(u+iv_0)e^{-2\pi idu}\,du=0.
```

Writing $`\Pi_2`$ for the spectral projection at $`\lambda_2`$,
we have proved

```math
 \boxed{\Pi_2F_d=0.}
 \tag{SV7}
```

The eigenspace itself may be nonzero. SV7 uses the special theta
origin of this shell.

## 4. The improved spherical-Gaussian multiplier

First retain the universal arbitrary-function assertion on the full
integral congruence quotient. Reuse
[Bergeron--Clozel, Theorem 1.2](https://arxiv.org/pdf/1004.1085),
with the [scope checked in SC1--SC2](slow-spherical-channel.md#1-the-next-classical-spectral-interval).
The nonconstant spherical spectrum is contained in
$`j(m-j)`$, $`0<j<k`$, and

```math
 [\,k^2-(1/2-\epsilon_m)^2,\infty),\qquad
 \epsilon_m=\frac1{(m+2)^2+1}.
```

For $`k\ge4`$, this interval starts strictly above
$`\lambda_3`$, because $`(k-3)^2>1/4`$.
Thus on $`Q_{12}=1-\Pi_0-\Pi_1-\Pi_2`$, every real
complementary decay parameter $`z\le k`$ satisfies $`z\ge3`$.
Principal parameters are dominated in absolute value by the
spherical function at $`z=k`$, hence by the one at $`z=3`$.
This uses the [same Poisson integral, symmetry and log-convexity](spherical-gaussian-transfer.md#2-a-dimension-independent-spherical-multiplier-bound)
as the saved transfer proof.

The exact spherical mixture has
$`a=(R/\sqrt m)\chi_{m+1}`$ and
$`\mathscr T_Rf=\mathbb E_a S_{\mathop{\mathrm{arsinh}}a}f`$.
For $`\omega\in S^m`$ uniform, the beta integral gives

```math
 \begin{aligned}
 |\varphi_z(\mathop{\mathrm{arsinh}}a)|
 &\le\varphi_3(\mathop{\mathrm{arsinh}}a)\le a^{-3}A_m,
 \\ A_m&=\mathbb E(1-\omega_1)^{-3}
       =\frac{(m-1)(m-3)}{(m-4)(m-6)}.
 \end{aligned}
 \tag{SV8}
```

This is finite for $`m\ge8`$. Put

```math
 B_m=\mathbb E\left(\frac{\chi_{m+1}}{\sqrt m}\right)^{-3}
     =\left(\frac m2\right)^{3/2}
       \frac{\Gamma((m-2)/2)}{\Gamma((m+1)/2)},\qquad
 C_m=A_mB_m.
```

For even $`m\ge8`$,

```math
 \frac{C_{m+2}}{C_m}
 =\frac{m-6}{m-3}\left(\frac{m+2}{m}\right)^{3/2}<1.
```

Indeed $`3\log(1+2/m)\le6/m\le-2\log(1-3/m)`$.
The last power is therefore at most $`m/(m-3)`$, and
$`m(m-6)/(m-3)^2<1`$. At $`m=8`$, $`A_8=35/8`$
and $`B_8=256/(105\sqrt\pi)`$, so $`C_m\le32/(3\sqrt\pi)`$.
The spherical spectral theorem proves

```math
 \boxed{\displaystyle
 \|\mathscr T_RQ_{12}f\|_2
 \le\min\left\{1,\frac{32}{3\sqrt\pi}R^{-3}\right\}
                                                   \|Q_{12}f\|_2.}
 \tag{SV9}
```

For this shell, SV7 gives $`Q_{12}F_d=Q_1F_d`$, where
$`Q_1=1-\Pi_0-\Pi_1`$. Thus SV9 improves its remainder
to $`R^{-3}`$. The universal $`Q_1`$ estimate for arbitrary
functions remains the earlier $`R^{-3/2}`$ bound.

For the actual shell, the [spectral-window theorem HW2--HW3](all-signature-spectral-windows.md#6-shells-and-the-salem-consequence)
gives the stronger direct support statement
$`\mathop{\mathrm{supp}}\,dE_\lambda(Q_1F_d)\subset[\lambda_3,\infty)`$
on any integral arithmetic quotient carrying this theta kernel.
Indeed it excludes $`(0,\lambda_1)`$ and
$`(\lambda_1,\lambda_3)`$, including continuous mass.
The same spherical/Gaussian calculation therefore proves the
actual-shell bound used in SV10 without Bergeron--Clozel.
This does not remove the congruence hypothesis from the displayed
universal $`Q_{12}`$ bound for arbitrary $`f`$.

## 5. The actual Cartan mean and the remaining constant

Let $`I_d`$ be the Haar mean and $`\mu`$ the original
compact-holonomy Cartan probability. Use the same smooth
pointwise/spectral identification and [compact trace estimate](spherical-gaussian-transfer.md#4-a-fixed-quotient-trace-bound-gives-the-exact-exponent-one).
For an integer $`j>\dim(Y)/4`$, set

```math
 D^{(3)}_{E,\mu,j}
 =\frac{32}{3\sqrt\pi}\,B_{E,\mu,j}
                   \|(1+\Delta)^jQ_1F_d\|_2.
```

It is finite but not uniformly bounded here. Commutation with
$`\Delta`$ and SV9 give

```math
 \left|\mu(P_R^NF_d)-I_d
          -\tau_m(R)\mu(\Pi_1F_d)\right|
       \le D^{(3)}_{E,\mu,j}R^{-3}.
 \tag{SV10}
```

The [slow multiplier](slow-spherical-channel.md#3-the-exact-slow-multiplier-and-its-leading-coefficient)
is unchanged. Its bound $`\tau_m(R)\le2\sqrt{2/\pi}/R`$
and the known unit lower bound for $`R\ge1`$ yield

```math
 \frac{\sqrt{\pi/21}}{L_*}
 \le RI_d+2\sqrt{2/\pi}\,|\mu(\Pi_1F_d)|
                     +\frac{D^{(3)}_{E,\mu,j}}{R^2}.
```

For example, when $`0<I_d\le1`$, choosing $`R=I_d^{-1}`$
makes the final term $`D^{(3)}_{E,\mu,j}I_d^2`$.
This weakens the required bound for the faster remainder at that
scale. It does not prove that bound, the packet restriction
estimate, or a positive uniform lower bound for $`L_*`$.

## Written-proof review

On 2026-11-30 the coordinating researcher and an independent
reviewer each read the actual SV1--SV10 scratch. Both mathematical
reviews passed, including the Petersson domains and lowering
identity, zero shell projection, arithmetic spectral scope and
exact spherical/Gaussian constants. The proof reuses the already
reviewed theta and spherical source conventions. Both reviewers
also read the complete saved proof, the slow-channel and README
changes, and their navigation; both final reviews passed. No
numerical tests or formal proof verification are claimed.
