# A Gaussian reverse comparison on a Salem axis

This supporting lemma proves a measure comparison for the
Salem signature $`(2d-1,1)`$. Its Gaussian uses the whole short-root
block with coordinate variance $`1/d`$. The comparison concerns the
global integral-shell test and uses only a relative-unit subseries on
the thickened side. A uniform upper bound for the total thickened
shell is not proved. In particular this does not combine directly
with the [summed long-root estimate](root-unipotent-shell.md),
whose hypothesis is $`h=0`$.

The [exact relative-unit orbit sum and finite torsion multiplicity](relative-unit-logarithms.md#exact-kernel-and-unfolding),
and the [compact-holonomy measure](cartan-dynamics-interface.md#an-invariant-measure-retaining-compact-holonomy),
are the previously reviewed dependencies.
The present calculation is elementary and keeps the original Salem
number and its logarithmic period.

## 1. The short-root Gaussian and inverse normal action

Let $`\alpha>1`$ be Salem of degree $`2d\ge4`$, put
$`E=\mathbb Q(\alpha)`$, and use the norm-trace lattice
$`O_E`$. At a Cartan frame write

```math
 Q(X,Z,Y)=XZ+|Y|^2,
 \quad X,Z\in\mathbb R,
 \quad Y\in\mathbb R^{2d-2},
 \quad \zeta=(X-Z)/2.
 \tag{Q1}
```

The positive index is $`p=2d-1`$. For
$`T\in\mathbb R^{2d-2}`$, the forward unipotent action is

```math
 u_T(X,Z,Y)=
 (X,Z-2T\cdot Y-|T|^2X,Y+TX).
 \tag{Q2}
```

Thus $`u_Ta_t=a_tu_{e^tT}`$, where
$`a_t(X,Z,Y)=(e^tX,e^{-t}Z,Y)`$. At the translated frame
$`g u_T`$ a fixed normal has coordinates $`u_T^{-1}g^{-1}x`$,
so its negative coordinate becomes

```math
 \zeta_T=\frac12\bigl(X-Z-2T\cdot Y+|T|^2X\bigr).
 \tag{Q3}
```

Let $`T`$ have independent centered Gaussian coordinates of variance
$`1/d`$. The averaging operator is
$`\mathcal P F(g)=\mathbb E_T F(g u_T)`$.
No stationarity of the Cartan probability under this operator is
assumed.

## 2. The entire relative-unit orbit can be integrated exactly

For a relative unit, $`x\iota(x)=1`$. At logarithmic
displacement $`t`$ its two primary real coordinates have the same
sign and absolute values $`e^t,e^{-t}`$, while
$`|Y|^2=d-1`$. Multiplying the whole normal by $`-1`$
leaves the shell summand unchanged and makes the primary coordinates
positive. We may therefore write

```math
 X=e^t,\qquad Z=e^{-t},\qquad |Y|^2=d-1.
```

Different units and compact holonomy change the direction of $`Y`$
but not its norm. The Gaussian distribution of $`T`$ is orthogonally
invariant, so the expectation of the summand depends only on $`t`$.
This averaging is performed before unfolding the unit orbit; it does
not require the compact phases of the units to be periodic.

Put $`A=1+|T|^2`$ and $`B=T\cdot Y`$. Equation (Q3) is

```math
 \zeta_T(t)=\frac A2 e^t-\frac12e^{-t}-B.
 \tag{Q4}
```

This is strictly increasing from $`-\infty`$ to $`+\infty`$.
Solving for its derivative gives the exact change of variable

```math
 \frac{d\zeta_T}{dt}
   =\sqrt{A+(\zeta_T+B)^2},
 \qquad
 dt=\frac{d\zeta}{\sqrt{A+(\zeta+B)^2}}.
 \tag{Q5}
```

Let $`r_d=(8d+1)^{-1/2}`$ and

```math
 \Phi(R)=H_{2d-1}\!\left(
             \sqrt{\frac{(8d+1)R}{d+R}}\right),
 \quad
 J_T=\int_{\mathbb R}\Phi(\zeta_T(t)^2)\,dt.
```

The support is $`|\zeta|\le1/\sqrt8`$. Therefore

```math
 J_T=\int_{-1/\sqrt8}^{1/\sqrt8}
          \frac{\Phi(\zeta^2)}{\sqrt{A+(\zeta+B)^2}}\,d\zeta,
 \qquad
 J_0=\int_{-1/\sqrt8}^{1/\sqrt8}
          \frac{\Phi(\zeta^2)}{\sqrt{1+\zeta^2}}\,d\zeta.
 \tag{Q6}
```

## 3. A degree-independent lower comparison

The Gaussian moments satisfy

```math
 \mathbb E|T|^2=\frac{2d-2}{d}\lt2,
 \qquad
 \mathbb E B^2=\frac{d-1}{d}\lt1.
```

Markov's inequality and the union bound show that the event
$`\mathcal G=\{|T|^2\le4,\ |B|\le2\}`$ has probability
at least $`1/4`$. On this event and on the kernel support,

```math
 A+(\zeta+B)^2
 \le5+\left(2+\frac1{\sqrt8}\right)^2\lt11.
```

Consequently

```math
 \mathbb E_T J_T\ge\frac1{4\sqrt{11}}J_0.
 \tag{Q7}
```

Indeed, on $`\mathcal G`$ the first integral in (Q6) is at
least $`1/\sqrt{11}`$ times $`\int\Phi(\zeta^2)d\zeta`$,
which is at least $`J_0`$. For completeness the same formula
also gives a uniform upper bound for this unit subseries:

```math
 J_T\le\int\Phi(\zeta^2)d\zeta
          \le\frac3{2\sqrt2}J_0,
 \tag{Q8}
```

because $`A\ge1`$ and $`1+\zeta^2\le9/8`$ on the support.

## 4. Comparison of the actual measures

Let $`\mu`$ be the compact-holonomy Cartan probability, with
the original period $`L=\log\alpha`$ and the existing possible
orientation factor. Let $`L_*`$ denote the primitive relative-unit
logarithmic period, and $`\omega`$ the size of its finite torsion
kernel. The relative-unit group here has logarithmic rank one.
The exact saved unfolding gives

```math
 \mu(S_{r_d})=\frac{\omega}{2L_*}J_0.
 \tag{Q9}
```

Here the original integral shell coincides with the relative-unit
shell by the [thin-shell lemma](relative-unit-shell.md). After Gaussian thickening, retain
only the relative units in the full nonnegative integral-shell sum.
Gaussian rotational invariance removes their compact phases as
explained before (Q4). Nonnegative Tonelli and the same orbit
unfolding then identify the mean of that retained subseries as

```math
 \frac{\omega}{2L_*}\mathbb E_T J_T.
```

The finiteness of this expression follows from (Q8); the full
thickened shell may be treated as a nonnegative extended integral
until an upper bound is established. Equation (Q7) proves

```math
 \boxed{\displaystyle
   \mu(\mathcal P S_{r_d})
          \ge\frac1{4\sqrt{11}}\,\mu(S_{r_d}).}
 \tag{Q10}
```

The same inequality holds after multiplication by the constant
$`\sqrt d\,\nu/\omega`$, with $`\nu=1`$ in this Salem
signature. It is a reverse comparison for this specified Gaussian,
not an invariance assertion or an application of a return-function
drift theorem. The remaining task is a uniform upper bound for
the total shell under the same variance-$`1/d`$ Gaussian,
including every normal outside the relative-unit subgroup.

## 5. What enters from outside the unit subseries

For any integral $`x`$ with $`Q_E(x)=d`$, let
$`\eta=x\iota(x)\in O_F`$ and let $`\eta_0=XZ`$ be
its primary embedding. All other embeddings of $`\eta`$ are
strictly positive. If $`\eta_0>0`$, then $`\eta`$ is
totally positive of trace $`d`$. Its positive integer norm and
AM--GM force every embedding to equal one, hence $`\eta=1`$.
The primary embedding is nonzero. Thus $`\eta_0>0`$ holds
if and only if $`x\iota(x)=1`$, and every remaining normal
has $`\eta_0<0`$. This last class can include ordinary
algebraic units; it is the complement of the relative-unit subgroup.

Moreover $`|\eta_0|\ge1/4`$. Otherwise, writing
$`a=|\eta_0|<1/4`$ and using the compact-embedding trace,

```math
 1\le|N_{F/\mathbb Q}\eta|
   \le a\left(\frac{d+a}{d-1}\right)^{d-1}
   \le a e^{1+a}\lt\frac14e^{5/4}\lt1,
```

a contradiction. This implies $`|Z|\ge1/(4|X|)`$ in the
small-$`X`$ region. For a general such normal, the inverse-action
formula completes the square exactly:

```math
 Z'=\frac dX-X\left|T-\frac YX\right|^2,
 \qquad
 R_T=\frac{X^2}{4}
       \left(\left|T-\frac YX\right|^2
                   -\left(\frac d{X^2}-1\right)\right)^2.
 \tag{Q11}
```

This is a noncentral Gaussian annulus. Neither its total lattice
sum nor a bound for the negative-primary-norm contribution is
proved by (Q10).

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the complete off-file proof, including
the inverse-action convention, primary signs, phase averaging before
unfolding, both integral bounds and the negative-primary classification.
Both also passed the final repository proof, dependency links and
README summary, including the exact Gaussian/signature scope and the
distinction between ordinary and relative units. This is a symbolic
written comparison. No numerical test, Lean verification, upper bound
for the full thickened shell or Mahler gap is claimed.
