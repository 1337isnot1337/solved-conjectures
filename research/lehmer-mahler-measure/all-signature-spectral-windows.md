# Spectral windows excluded by the theta kernel

**Partial research (2026-11-30).** For the convergent reciprocal
signatures $`p\ge q\ge1`$, $`p>3`$, put
$`k=(p-q)/2`$ and $`\lambda_0=q(p-2)`$.
The theta kernel and its positive-index Gaussian shells have no
geometric spectral mass in $`(0,\lambda_0)`$. When $`k\ge3`$,
they also have none in $`(\lambda_0,\lambda_0+4(k-2))`$.
These statements include continuous spectral mass.

The proof applies modular lowering to a Hilbert-valued kernel
projected onto a compact spectral interval. It uses the
[all-signature theta equation and cusp norm bound](all-signature-theta-channel.md),
without an arithmetic spectral-gap theorem. In the Salem case,
it removes that assumption from the actual-shell
[cubic radial remainder](theta-second-channel-vanishing.md).
It does not bound a singular Cartan period or establish higher-rank
mixing, a full-shell upper count or a Mahler gap.

## 1. Setup and the spectral exclusions

Let $`L`$ be a reciprocal trace lattice of signature $`(p,q)`$,
with $`p\ge q\ge1`$, $`p>3`$ and $`p+q=2d`$. Set
$`k=(p-q)/2=d-q\ge0`$ and $`\lambda_0=q(p-2)`$.
Use the finite discriminant-orthogonal average of theta, so it
descends to the chosen real arithmetic component $`Y`$ with
Haar probability. Write it as $`\Theta`$; its finite Weil
representation $`\rho_L`$ is unitary. The geometric positive
Laplacian $`\Delta`$ uses the boost-orthonormal metric of AS.
The [saved equation AS3](all-signature-theta-channel.md#1-setup-and-the-geometric-kernel-identity)
and [norm estimate AS7](all-signature-theta-channel.md#3-exact-scaling-of-the-null-contributions)
are

```math
 (\Delta-\lambda_0)\Theta=4\Delta_k\Theta,\qquad
 \|\Theta(u+iv,\cdot)-v^{q/2}e_0\|_{L^2(Y)}
       \le C_Lv^{(1-k)/2}\quad(v\ge1),
 \tag{HW1}
```

uniformly in $`u`$. Every fixed modular derivative is locally
a continuous $`L^2(Y)`$-valued function, and each theta component
lies in the geometric graph domain, by the [genus-two convergence
and cutoff argument](all-signature-theta-channel.md#2-square-integrability-from-the-genus-two-convergence-criterion).
These fixed-lattice constants are not claimed to be uniform.

For an interval $`J`$, let $`E_J`$ denote its geometric
spectral projection. We prove

```math
 E_{(0,\lambda_0)}\Theta(\tau,\cdot)=0
                         \qquad(k\ge0),
 \tag{HW2}
```

and

```math
 E_{(\lambda_0,\lambda_0+4(k-2))}\Theta(\tau,\cdot)=0
                         \qquad(k\ge3).
 \tag{HW3}
```

The same exclusions hold for each fixed positive-index Fourier
coefficient at fixed $`v>0`$, hence for the normalized shell.
The open intervals leave the possible $`\lambda_0`$ eigenspace.
In weight zero, AS separately makes the positive-index projection
at that eigenvalue zero.

It suffices to prove each assertion on every compact interval
$`J`$ contained in its displayed open interval. Countably many
increasing compact intervals exhaust it. We do not use a
point-eigenbasis or a classification of the higher-rank continuous
spectrum.

## 2. A bounded operator parameter

Put $`\mathcal H=E_JL^2(Y)`$, tensored with the finite Weil
space when needed, and set

```math
 T(\tau)=E_J\Theta(\tau,\cdot),\qquad
 A=\frac{\Delta-\lambda_0}{4}\bigg|_{\mathcal H}.
```

The operator $`A`$ is bounded and self-adjoint. It commutes with
the finite Weil action and modular differentiation. Since
$`0\notin J`$, the projection kills the constant geometric
vector $`v^{q/2}e_0`$. Thus HW1 gives

```math
 \Delta_kT=AT,\qquad
 \|T(u+iv)\|_{\mathcal H}\le C_Lv^{(1-k)/2}.
 \tag{HW4}
```

For HW2, $`\mathop{\mathrm{spec}}A`$ is a compact subset of
$`(-\infty,0)`$; for HW3 it is a compact subset of
$`(0,k-2)`$. Define

```math
 S=\bigl((k-1)^2-4A\bigr)^{1/2},\qquad
 B_\pm=\frac{1-k\pm S}{2}.
 \tag{HW5}
```

These are bounded self-adjoint operators and $`S\ge\sigma I`$
for some $`\sigma>0`$. In the second case use
$`(k-1)^2-4(k-2)=(k-3)^2\ge0`$ and strict compact
containment. In the first case the strict negative upper bound
on $`A`$ works also when $`k=1`$.
The geometric indicial threshold is
$`\lambda_0+(k-1)^2=(d-1)^2`$.

## 3. The zero Fourier mode

Diagonalize the finite-order unitary translation $`\rho_L(T)`$.
Its frequencies are rational with a fixed common denominator.
The zero-frequency coefficient solves the bounded-operator Euler
equation, so

```math
 T_0(v)=v^{B_+}c_++v^{B_-}c_-.
 \tag{HW6}
```

This follows from the constant-coefficient equation after
$`v=e^t`$, or the spectral theorem for $`A`$. The two
branches are independent because $`S`$ is invertible.
Dividing the Fourier-coefficient bound HW4 by $`v^{(1-k)/2}`$
gives

```math
 \|v^{S/2}c_++v^{-S/2}c_-\|\le C_L,
 \qquad
 v^{\sigma/2}\|c_+\|
       \le C_L+v^{-\sigma/2}\|c_-\|.
```

Letting $`v\to\infty`$ forces $`c_+=0`$. Therefore

```math
 \|T_0(v)\|\le v^{(1-k-\sigma)/2}\|c_-\|.
 \tag{HW7}
```

Its ordinary Petersson cusp integral is bounded by a constant
times $`\int_1^\infty v^{-1-\sigma}\,dv`$. Fixed derivatives
are controlled because $`B_-`$ is bounded. Lowering adds one
power of $`v`$ while lowering the modular weight by two;
the Petersson integrability exponent stays the same.

## 4. An operator ODE for every nonzero mode

For $`\nu\ne0`$, put $`f_\nu(v)=v^{k/2}T_\nu(v)`$.
The exact modular operator
$`\Delta_k=-v^2(\partial_u^2+\partial_v^2)+ikv\partial_u-kv\partial_v`$
gives

```math
 f_\nu''(v)=V_\nu(v)f_\nu(v),\qquad
 V_\nu(v)=4\pi^2\nu^2-\frac{2\pi k\nu}{v}
                   +\frac{k(k-2)/4-A}{v^2}.
 \tag{HW8}
```

Each $`V_\nu(v)`$ is bounded and self-adjoint on $`\mathcal H`$.
Let $`\nu_0>0`$ be the least nonzero absolute frequency and
$`C_0=\|k(k-2)/4-A\|`$. Choose

```math
 V_0\ge\max\left\{1,\frac{2|k|}{\pi\nu_0},
                            \frac{\sqrt{2C_0}}{\pi\nu_0}\right\}.
```

For all $`\nu\ne0`$ and $`v\ge V_0`$,

```math
 V_\nu(v)\ge\pi^2\nu^2I,\qquad
 \|V_\nu(v)\|\le C_1\nu^2,
 \tag{HW9}
```

with a fixed constant for this interval and lattice. These are
strong Hilbert-valued equations; no spectral eigenvector is
differentiated.

Set $`g_\nu(v)=\|f_\nu(v)\|^2`$. Then

```math
 g_\nu''(v)
 =2\|f_\nu'(v)\|^2
     +2\langle V_\nu(v)f_\nu(v),f_\nu(v)\rangle
 \ge2\pi^2\nu^2g_\nu(v).
```

HW4 gives $`g_\nu(v)\le C_L^2v`$. Put
$`a_\nu=\sqrt2\pi|\nu|`$. On $`[V_0,W]`$, compare
$`g_\nu`$ with the solution of $`h''=a_\nu^2h`$ having
the same endpoint values. The scalar maximum principle gives

```math
 \begin{aligned}
 g_\nu(v)\le{}&g_\nu(V_0)
       \frac{\sinh(a_\nu(W-v))}{\sinh(a_\nu(W-V_0))}
 \\ &+g_\nu(W)
       \frac{\sinh(a_\nu(v-V_0))}{\sinh(a_\nu(W-V_0))}.
 \end{aligned}
```

As $`W\to\infty`$, its second term tends to zero by the
linear bound on $`g_\nu(W)`$. Hence

```math
 \|f_\nu(v)\|^2\le\|f_\nu(V_0)\|^2
                   e^{-\sqrt2\pi|\nu|(v-V_0)}.
 \tag{HW10}
```

Parseval at $`V_0`$ gives $`\sum_\nu\|f_\nu(V_0)\|^2<\infty`$.
Thus all nonzero modes together lie in ordinary Petersson
$`L^2`$: after reweighting by $`v^{k/2}`$, its measure is
$`dv/v^2`$.

The ODE also controls the graph domains. HW9--HW10 make
$`f_\nu''`$ integrable on $`[V_0,\infty)`$, so
$`f_\nu'`$ has a limit. Since $`f_\nu\to0`$, that
limit is zero. Thus

```math
 \begin{aligned}
 f_\nu'(v)&=-\int_v^\infty f_\nu''(w)\,dw,
 \\ \|f_\nu'(v)\|
 &\le C_2|\nu|\|f_\nu(V_0)\|
                    e^{-\pi|\nu|(v-V_0)/\sqrt2}.
 \end{aligned}
```

Further fixed derivatives follow by differentiating HW8, with
only fixed powers of $`|\nu|`$ and $`v^{-1}`$. For
$`v\ge2V_0`$, the exponential absorbs the frequency powers;
Parseval sums the needed derivatives. Local Hilbert-valued
smoothness handles the remaining compact modular region.
Consequently $`T`$, $`L_kT`$ and their required derivatives
lie in the ordinary weighted $`L^2`$ spaces below.

## 5. The two lowering energy identities

Use the ordinary Petersson norms with values in $`\mathcal H`$.
For $`L_w=-2iv^2\partial_{\bar\tau}`$ and
$`R_w=2i\partial_\tau+w/v`$, the elementary identities are

```math
 L_w^*=-R_{w-2},\qquad
 \Delta_w=L_w^*L_w,\qquad
 \Delta_{w-2}L_w=L_w\bigl(\Delta_w-(w-2)\bigr).
 \tag{HW11}
```

They first hold on compactly supported automorphic sections.
HW7 and the nonzero-mode derivative bounds give graph-domain
convergence under cusp cutoffs. Zero-mode energy boundary terms
are $`O(V^{-\sigma})`$, and the other modes decay exponentially.
Finite edges cancel by the unitary Weil law. Thus HW11 applies
to $`T`$ and $`L_kT`$.

For HW2, $`A\le-\epsilon I`$ for some $`\epsilon>0`$, so

```math
 0\le\|L_kT\|^2=\langle AT,T\rangle
                         \le-\epsilon\|T\|^2.
```

Therefore $`T=0`$. For HW3,
$`\epsilon I\le A\le(k-2-\epsilon)I`$ for some
$`\epsilon>0`$. If $`T\ne0`$, then

```math
 \|L_kT\|^2=\langle AT,T\rangle
                         \ge\epsilon\|T\|^2>0.
```

Commutation with modular differentiation also gives
$`\Delta_{k-2}L_kT=(A-(k-2))L_kT`$. The next energy identity
would imply

```math
 \begin{aligned}
 0\le\|L_{k-2}L_kT\|^2
 &=\langle(A-(k-2))L_kT,L_kT\rangle
 \\ &\le-\epsilon\|L_kT\|^2<0,
 \end{aligned}
```

a contradiction. In both cases $`T=0`$ in modular $`L^2`$;
its Hilbert-valued continuity makes it zero for every $`\tau`$.
Countable exhaustion and continuity of spectral projections prove
HW2--HW3 on the full open intervals, including continuous
spectral mass of these theta vectors.

## 6. Shells and the Salem consequence

For fixed positive index $`a`$ and $`v_0>0`$, the coefficient

```math
 \int_0^1\Theta_0(u+iv_0,\cdot)e^{-2\pi iau}\,du
```

is a Bochner integral in geometric $`L^2`$ by AS. Bounded
spectral projections commute with it. It is a nonzero scalar
times the Gaussian norm-$`a`$ shell, so HW2--HW3 hold for
the normalized shell as well.

For a Salem input with $`d\ge5`$, $`q=1`$, $`k=d-1\ge4`$
and $`\lambda_0=2k-1`$. Its second excluded interval ends at
$`\lambda_0+4(k-2)=3(2k-3)=\lambda_3`$. Thus the actual
shell remainder after constants and $`\Pi_1`$ has spectral
support in $`[\lambda_3,\infty)`$. The spherical Poisson and
Gaussian calculations in [SV8--SV10](theta-second-channel-vanishing.md#4-the-improved-spherical-gaussian-multiplier)
therefore give the same absolute $`32R^{-3}/(3\sqrt\pi)`$
radial multiplier for that remainder without the
Bergeron--Clozel arithmetic gap. This does not enlarge the
universal arbitrary-function statements in SV or SC.

In higher rank, the exclusions are statements about spectral
support in the AS metric. They do not identify a Cartan decay
rate from the Casimir bound, or give a singular period estimate.
The packet restriction and uniform full-shell upper bounds remain open.

The [iterated lowering continuation](iterated-theta-lowering.md)
uses the same graph domains to identify every possible theta channel
below an explicit threshold. Each isolated channel lowers to a
holomorphic cusp source. In the Salem case, subtracting several such
channels gives a radial remainder exponent growing with degree;
the remaining periods and trace constants are still uncontrolled.

## Written-proof review

On 2026-11-30 the coordinating researcher and an independent
reviewer read the complete actual HW1--HW11 scratch and the saved
AS inputs. Both reviews passed, including the bounded-operator
Euler split, nonzero-mode maximum principle, derivative summation,
graph domains, energy identities and spectral exhaustion. The
Salem specialization reuses the reviewed SV spherical calculation.
Both reviewers also read the complete saved proof, the Salem
consequence and README changes, and all dependency navigation; both
final reviews passed. No numerical tests or formal proof verification
are claimed.
