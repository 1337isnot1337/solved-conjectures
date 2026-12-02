# Iterated theta lowering and the remaining low channels

**Partial research (2026-11-30).** Repeated modular lowering
identifies every possible theta spectral channel below an explicit
threshold, in the convergent reciprocal signatures with weight
$`k\ge3`$. Each isolated channel lowers to a holomorphic cusp
source. For Salem shells, removing these channels gives a radial
remainder exponent that grows with degree, with an explicit Gamma
factor. Their Cartan periods and the trace constants still need
quantitative bounds; no Mahler gap follows.

The proof iterates the [Hilbert-valued spectral-window argument](all-signature-spectral-windows.md).
It uses no further arithmetic spectral-gap theorem and makes no
assertion about arbitrary automorphic functions outside this
theta-generated subspace.

## 1. Spectral parameters and the lowering ladder

Use the HW setup: $`p\ge q\ge1`$, $`p>3`$, $`p+q=2d`$,
$`k=(p-q)/2\ge3`$, $`\lambda_0=q(p-2)`$, and the averaged
geometric $`L^2`$ theta kernel. On a compact geometric spectral
interval $`J`$ avoiding zero, put
$`A=(\Delta-\lambda_0)/4`$ and $`T=E_J\Theta`$.
The HW proof gives ordinary Petersson $`L^2`$ membership and
every fixed lowering graph domain whenever

```math
 \mathop{\mathrm{spec}}A
   \text{ is a compact subset of }
                     (-\infty,(k-1)^2/4).
 \tag{IT1}
```

Indeed the Euler-root operator
$`S=((k-1)^2-4A)^{1/2}`$ is at least $`\sigma I`$ for
some $`\sigma>0`$. The HW growth bound kills the plus branch.
After $`j`$ lowerings, the minus constant term acquires $`j`$
powers of $`v`$ while its Petersson weight drops by $`2j`$;
the integrability exponent remains $`-1-\sigma`$. All nonzero
modes and their fixed derivatives have the [HW exponential bounds](all-signature-spectral-windows.md#4-an-operator-ode-for-every-nonzero-mode).
The initial interval restriction in that proof was used only to
ensure $`S\ge\sigma I`$.

Define

```math
 c_j=j(k-j-1),\qquad w_j=k-2j,\qquad
 T_0=T,\qquad T_{j+1}=L_{w_j}T_j.
 \tag{IT2}
```

The [elementary intertwining and adjoint identities](all-signature-spectral-windows.md#5-the-two-lowering-energy-identities)
give

```math
 \Delta_{w_j}T_j=(A-c_j)T_j,\qquad
 \|T_{j+1}\|_{w_j-2}^2
       =\langle(A-c_j)T_j,T_j\rangle_{w_j}.
 \tag{IT3}
```

Here $`c_{j+1}-c_j=k-2j-2=w_j-2`$.
IT1 justifies the graph domains, integrations by parts and
commutation with bounded self-adjoint $`A`$ at every fixed step.

## 2. All excluded intervals below the threshold

Put $`t=\lfloor(k-1)/2\rfloor`$. Then
$`c_0=0<c_1<\cdots<c_t`$.
On a compact interval with $`c_j<A<c_{j+1}`$,
$`0\le j<t`$, IT3 makes $`T_1,\ldots,T_{j+1}`$ nonzero
if $`T\ne0`$, since every preceding $`A-c_i`$ is uniformly
positive. At the next index it would give a negative squared
norm because $`A-c_{j+1}`$ is uniformly negative. Thus $`T=0`$.
The interval $`A<0`$ is excluded by the first energy identity,
as in HW2. Compact-interval exhaustion, continuity and Bochner
Fourier extraction prove:

```math
 \begin{gathered}
 \Lambda=\lambda_0+4c_t,
 \qquad \lambda_j=\lambda_0+4c_j,
 \\ \text{below }\Lambda\text{, the only possible positive
 theta spectral support is }
                  \{\lambda_j:0\le j\lt t\}.
 \end{gathered}
 \tag{IT4}
```

This applies to theta and every positive-index Gaussian shell;
no continuous mass survives in the complementary open intervals.
The endpoint $`\Lambda`$ is not excluded. If $`k=2\ell+1`$,
then $`c_t=\ell^2`$ and $`\Lambda=(d-1)^2`$.
If $`k=2\ell`$, then $`c_t=\ell(\ell-1)`$ and
$`\Lambda=(d-1)^2-1`$. The final band from this even-weight
threshold to $`(d-1)^2`$ is retained: positivity alone does
not rule out modular weight-zero small eigenvalues.

More generally, for $`1\le r\le t`$, subtracting constants
and the first $`r`$ projections at
$`\lambda_0,\ldots,\lambda_{r-1}`$ leaves shell spectral
support at least $`\lambda_r`$. That projection need not be
nonzero.

## 3. A cusp source for each surviving isolated channel

Fix $`0\le r<(k-1)/2`$. On the eigenspace at $`\lambda_r`$,
$`A=c_r`$ and $`S=k-2r-1>0`$, so IT1 applies to
$`T=E_{\{\lambda_r\}}\Theta`$. Iterating IT3 gives

```math
 \begin{aligned}
 \|T_r\|_{k-2r}^2&=P_{k,r}\|T\|_k^2,
 \\ P_{k,r}&=\prod_{j=0}^{r-1}(c_r-c_j)
       =r!\frac{\Gamma(k-r)}{\Gamma(k-2r)}>0.
 \end{aligned}
 \tag{IT5}
```

The empty product is one. Since $`\Delta_{k-2r}T_r=0`$,
its lowering norm vanishes and smoothness gives holomorphy.
The initial minus constant exponent is $`r+1-k`$; after
$`r`$ lowerings it is $`2r+1-k=1-(k-2r)`$. It decays
because $`k-2r>1`$, so $`T_r`$ is cuspidal. Its finite
Weil representation and modular group are unchanged.

The ladder is exactly recoverable:

```math
 T=\frac{(-1)^r}{P_{k,r}}
       R_{k-2}R_{k-4}\cdots R_{k-2r}T_r.
 \tag{IT6}
```

For $`r=0`$ this is the identity. For the general case,
$`S_r=L_{k-2r+2}\cdots L_k`$ satisfies
$`S_r^*S_r=P_{k,r}`$ on this eigenspace by IT3.
Its adjoint is the displayed raising product times $`(-1)^r`$.
The same derivative estimates justify the domains.

Thus these theta projections are finite-rank geometric kernels
parametrized by holomorphic cusp forms of weights $`k-2r`$.
This describes their source; it neither identifies the whole
geometric eigenspace with that source nor bounds a singular
Cartan period. The endpoint $`S=0`$ is not included.

## 4. Salem shells and only odd lower channels

Now let $`q=1`$, $`k=d-1`$ and $`m=2k`$, with curvature
$`-1`$. Since $`\lambda_0=2k-1`$,

```math
 \lambda_r=(2r+1)(2k-2r-1).
 \tag{IT7}
```

This is the spherical eigenvalue $`z(2k-z)`$ at $`z=2r+1`$.
IT4 therefore retains only odd complementary channels below
$`z=k`$ for odd $`k`$, and below $`z=k-1`$ for even $`k`$,
while retaining all higher spectral mass. This is a statement
about the actual theta shell.

Let $`Q_r`$ subtract constants and the projections at
$`\lambda_0,\ldots,\lambda_{r-1}`$ from $`F_d`$.
For $`1\le r\le\lfloor(k-1)/2\rfloor`$, the remaining
complementary parameters are at least $`2r+1`$; when
$`2r+1=k`$, only principal or tempered parameters remain.
In either case their spherical functions are dominated by the
one at $`s=2r<k`$. On principal parameters use
$`|\varphi|\le\varphi_k\le\varphi_s`$.

For any $`0<s<k`$, the [exact spherical Gaussian mixture](spherical-gaussian-transfer.md#1-an-exact-geometric-identity)
has $`a=(R/\sqrt{2k})\chi_{2k+1}`$. The saved Poisson
estimate and beta integral give

```math
 \begin{aligned}
 |\varphi_s(\mathop{\mathrm{arsinh}}a)|
 &\le a^{-s}\mathbb E_{\omega\in S^{2k}}(1-\omega_1)^{-s},
 \\ \mathbb E(1-\omega_1)^{-s}
 &=2^{-s}\frac{\Gamma(k-s)\Gamma(2k)}
                   {\Gamma(k)\Gamma(2k-s)},
 \\ \mathbb E\left(\frac{\chi_{2k+1}}{\sqrt{2k}}\right)^{-s}
 &=k^{s/2}\frac{\Gamma(k+(1-s)/2)}{\Gamma(k+1/2)}.
 \end{aligned}
 \tag{IT8}
```

The angular moment is finite for $`s<k`$, and the Gaussian
inverse moment for $`s<2k+1`$. Duplication cancels their
product exactly to

```math
 C_{k,s}=k^{s/2}\frac{\Gamma(k-s)}{\Gamma(k-s/2)}.
 \tag{IT9}
```

At $`s=2r`$, this is
$`C_{k,2r}=\prod_{j=0}^{r-1}k/(k-2r+j)`$.
The spherical spectral theorem on the actual shell yields

```math
 \|\mathscr T_RQ_rF_d\|_2
 \le\min\{1,C_{k,2r}R^{-2r}\}\|Q_rF_d\|_2.
 \tag{IT10}
```

If $`4r\le k`$, each denominator is at least $`k/2`$,
so $`C_{k,2r}\le2^r`$ and

```math
 \|\mathscr T_RQ_rF_d\|_2
 \le\min\{1,(\sqrt2/R)^{2r}\}\|Q_rF_d\|_2.
 \tag{IT11}
```

In particular $`r=\lfloor k/4\rfloor`$, $`k\ge4`$,
gives an exponent growing linearly with degree after removing
$`r`$ identified channels. The estimate commutes with every
geometric Sobolev power. For $`r=1`$, the [sharper cubic
bound](theta-second-channel-vanishing.md#4-the-improved-spherical-gaussian-multiplier)
remains preferable to IT10's quadratic bound. More generally
one can use any $`s\le2r+1`$ with $`s<k`$ and the exact
constant IT9.

## 5. The quantitative periods that remain

Let $`\Pi_j`$ project onto $`\lambda_j`$ in this note;
$`\Pi_0`$ here denotes the first theta channel, not constants.
The fixed-quotient compact trace argument gives, for integer
$`J>\dim(Y)/4`$,

```math
 \begin{aligned}
 \left|\mu(P_R^NF_d)-I_d
   -\sum_{j=0}^{r-1}\tau_{k,2j+1}(R)\mu(\Pi_jF_d)\right|
 \le C_{k,2r}B_{E,\mu,J}
                  \|(1+\Delta)^JQ_rF_d\|_2R^{-2r}.
 \end{aligned}
 \tag{IT12}
```

Here $`\tau_{k,2j+1}`$ is the exact sphere-mixture multiplier.
The [pointwise/spectral identification and graph domains](spherical-gaussian-transfer.md#4-a-fixed-quotient-trace-bound-gives-the-exact-exponent-one)
justify IT12 for the actual Gaussian mean. These constants
remain fixed-lattice constants.

Each retained channel now has a lowered holomorphic cusp source.
Its period, the sum of those periods and the high Sobolev/trace
constant still require quantitative control. No positivity of the
projected periods is asserted. The ladder isolates the low theta
channels and permits a degree-growing remainder exponent; it does
not supply the upper bound needed for the Mahler problem.

## Written-proof review

On 2026-11-30 the Mahler researcher and an independent reviewer
read the coordinating researcher's complete actual IT1--IT12
scratch. Both reviews passed, including the iterated graph domains,
odd/even thresholds, cusp source and raising reconstruction, exact
Gamma cancellation and remaining trace factors. The proof reuses
the reviewed HW and spherical dependencies. The coordinating
researcher and independent reviewer also read the complete saved
proof and both navigation changes; both final saved-file and
navigation reviews passed. No numerical tests or formal proof
verification are claimed.
