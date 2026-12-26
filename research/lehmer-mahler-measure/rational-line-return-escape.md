# Rational-line heights obstruct approximate Cartan-return equivariance

Supporting argument, 2026-11-30. This applies to every
irreducible reciprocal noncyclotomic unit input of degree at least
four. It gives a two-endpoint displacement bound for rational lines,
a total-variation consequence, and an explicit angular threshold
that turns sufficiently close rational lines into equal lines.
In the Salem case it also gives direct quantitative escape from
rational isotropic-line stabilizers at bounded multiplicative height.
It does not assert that a near-focusing theorem supplies a line
selector with the required height and equivariance estimates.

## 1. Field normalization and the two-endpoint bound

Let $`E=\mathbb Q(\alpha)`$, $`[E:\mathbb Q]=2d\ge4`$, and let
$`C`$ be multiplication by the unit $`\alpha`$. Set
$`L=\log M(\alpha)>0`$. Fix any point $`Z`$ of the reciprocal
Cartan path, with the saved positive majorant

```math
 Q_Z(x)=\frac12\sum_{\sigma:E\hookrightarrow\mathbb C}
                  a_\sigma|\sigma x|^2,
 \qquad a_\sigma>0,\qquad \prod_\sigma a_\sigma=1.
 \tag{RL1}
```

All complex embeddings are counted separately. These are exactly
the conventions in [the saved majorant and norm minimum (V2)–(V3)](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness).
Write $`\ell_\sigma=\log|\sigma\alpha|`$. The nonzero values occur
in reciprocal pairs; let $`q`$ count the positive ones, including
complex multiplicity. Then

```math
 1\le q\le d,\qquad
 \sum_{\ell_\sigma>0}\ell_\sigma=L,\qquad
 \nu^2=\frac1{L^2}\sum_{\ell_\sigma>0}\ell_\sigma^2.
 \tag{RL2}
```

This is the [saved velocity convention](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test), so $`q^{-1/2}\le\nu\le1`$.
Suppose $`0\ne x\in O_E`$, $`N\ge0`$ is an integer, and

```math
 Q_Z(x)\le B^2,\qquad Q_Z(C^N x)\le B^2.
 \tag{RL3}
```

The saved norm-product bound gives $`B^2\ge d`$. Put
$`r_\sigma=e^{N\ell_\sigma}a_\sigma|\sigma x|^2`$.
Since $`\alpha`$ is a unit,

```math
 \prod_\sigma r_\sigma=|N_{E/\mathbb Q}x|^2\ge1,\qquad
 \sum_\sigma r_\sigma\cosh(N\ell_\sigma)
       =Q_Z(x)+Q_Z(C^Nx)\le2B^2.
```

AM–GM followed by reciprocal pairing proves

```math
 \sum_{\ell_\sigma>0}\log\cosh(N\ell_\sigma)
       \le d\log(B^2/d).
 \tag{RL4}
```

This argument requires neither relative-unit norm one nor the
integral norm-shell condition $`Q_E(x)=d`$.

Convexity of $`\log\cosh t`$ and (RL2) give

```math
 NL\le q\,\mathop{\mathrm{arcosh}}
                  \bigl((B^2/d)^{d/q}\bigr).
 \tag{RL5}
```

There is also a useful velocity form. The function
$`f(u)=\log\cosh\sqrt u`$ is increasing and concave on
$`[0,\infty)`$, with $`f(0)=0`$: for $`u>0`$,
$`f'(u)=\tanh\sqrt u/(2\sqrt u)`$ decreases, since
$`t\,\mathop{\mathrm{sech}}^2t<\tanh t`$ for $`t>0`$.
Concavity and $`f(0)=0`$ imply
$`\sum_i f(u_i)\ge f(\sum_i u_i)`$.
Apply this to $`u_i=(N\ell_\sigma)^2`$ in (RL4):

```math
 N\nu L\le
       \mathop{\mathrm{arcosh}}\bigl((B^2/d)^d\bigr).
 \tag{RL6}
```

In particular, if $`B^2=d+E_0`$ with $`E_0\ge0`$, then

```math
 N\nu L\le\mathop{\mathrm{arcosh}}(e^{E_0}).
 \tag{RL7}
```

This controls the velocity-normalized displacement independently of
degree at fixed additive excess. For a Salem input $`q=\nu=1`$,
it bounds $`NL`$ itself. For a general reciprocal input the
velocity factor must remain, consistently with the saved prime-root
scaling test. When $`E_0=0`$, (RL7) rules out (RL3) for $`N>0`$.

## 2. A quantitative total-variation obstruction

Let $`\mathscr L`$ be the countable set of rational one-dimensional
subspaces of $`E`$. Each $`\lambda\in\mathscr L`$ has
$`O_E\cap\lambda=\mathbb Zx_\lambda`$ with a generator unique up
to sign. Define its height to be $`Q_Z(x_\lambda)^{1/2}`$.
Multiplication by $`\alpha`$ is unimodular on $`O_E`$, so
$`Cx_\lambda`$ is a primitive generator of $`C\lambda`$.
For $`B^2\ge d`$, put

```math
 \mathscr S_B=\{\lambda:Q_Z(x_\lambda)\le B^2\},
 \qquad
 T_B=\min\left\{
 q\,\mathop{\mathrm{arcosh}}\bigl((B^2/d)^{d/q}\bigr),
 \frac{\mathop{\mathrm{arcosh}}\bigl((B^2/d)^d\bigr)}{\nu}
 \right\},
 \qquad
 N_B=\left\lfloor\frac{T_B}{L}\right\rfloor+1.
 \tag{RL8}
```

The set $`\mathscr S_B`$ is finite. Equations (RL5)–(RL6)
give $`\mathscr S_B\cap C^{N_B}\mathscr S_B=\varnothing`$.
For probability measures use the convention
$`\|\rho-\rho'\|_{\rm TV}=\sup_A|\rho(A)-\rho'(A)|`$.
If $`\rho(\mathscr S_B)\ge1-\eta`$, $`0\le\eta<1/2`$, then

```math
 \|\rho-C_*^{N_B}\rho\|_{\rm TV}\ge1-2\eta,\qquad
 \|\rho-C_*\rho\|_{\rm TV}
     \ge\frac{1-2\eta}{N_B}
     \ge\frac{(1-2\eta)L}{T_B+L}.
 \tag{RL9}
```

Indeed $`C_*^{N_B}\rho(\mathscr S_B)\le\eta`$, and telescoping
uses that pushforward by the bijection $`C`$ preserves total
variation. In the additive-excess regime, the possibly weaker
explicit choice from (RL7) gives

```math
 \|\rho-C_*\rho\|_{\rm TV}
 \ge
 \frac{(1-2\eta)\nu L}
      {\mathop{\mathrm{arcosh}}(e^{E_0})+\nu L}.
 \tag{RL10}
```

The denominator is not a regulator bound. The statement says that
a distribution concentrated at bounded physical height cannot be
too nearly invariant under the given arithmetic return.
If an orientation convention requires $`C^\varepsilon`$ with
$`\varepsilon\in\{1,2\}`$, the same statements use
$`\varepsilon L`$ instead of $`L`$ and compare
$`\rho`$ with $`C_*^\varepsilon\rho`$; no change of the original
Mahler measure is inferred.

## 3. An angular threshold for a rational-line selector

Measure acute projective angle using the Euclidean norm
$`|x|_Z=Q_Z(x)^{1/2}`$. For independent integral $`x,y`$, the
rank-two lattice $`\mathbb Zx+\mathbb Zy`$ has minimum at least
$`\sqrt d`$ by (V3). The disk of radius $`\sqrt d/2`$ injects
into its two-dimensional Euclidean quotient up to its boundary.
Its covolume is therefore at least $`\pi d/4`$. Hence distinct
rational lines represented by primitive vectors of lengths at
most $`B_1,B_2`$ have

```math
 \sin\angle(\mathbb Qx,\mathbb Qy)
       =\frac{|x\wedge y|_Z}{|x|_Z|y|_Z}
       \ge\frac{\pi d}{4B_1B_2}.
 \tag{RL11}
```

This is the [same packing argument as (V7)](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness), in the physical
normalization and in rank two. Compact complex phases do not affect
it. Since every $`|\sigma\alpha|\le e^L`$, (RL1) also gives
$`|Cx|_Z\le e^L|x|_Z`$.

Let $`(\Omega,m)`$ be a probability space, let $`S`$ preserve
$`m`$, and let $`\lambda:\Omega\to\mathscr L`$ be measurable.
Put $`\rho=\lambda_*m`$. Assume
$`\rho(\mathscr S_B)\ge1-\eta`$. On the event that both
$`\lambda(z)`$ and $`\lambda(Sz)`$ lie in $`\mathscr S_B`$,
the strict inequality

```math
 \sin\angle\bigl(\lambda(Sz),C\lambda(z)\bigr)
       <\frac{\pi d}{4e^L B^2}
 \tag{RL12}
```

forces equality of the two rational lines, by (RL11).
If (RL12) fails on a set of probability at most $`\epsilon`$,
the coupling $`(\lambda(Sz),C\lambda(z))`$ therefore gives

```math
 \|\rho-C_*\rho\|_{\rm TV}\le\epsilon+2\eta,
 \qquad
 \epsilon+2\eta\ge\frac{1-2\eta}{N_B}.
 \tag{RL13}
```

At $`B^2=d+E_0`$, the angular threshold in (RL12) is bounded
below independently of degree at fixed $`E_0`$ and $`L`$.
This gives an explicit obstruction to a high-probability,
bounded-height, nearly equivariant rational-line selector.
It does not construct that selector, or convert an arbitrary
near-focusing subgroup into a controlled rational isotropic line.
Those are additional hypotheses needed for a dynamics application.

## 4. Multiplicative height and the isotropic scope

The additive-excess specialization is not automatic for parabolic
lines. A useful alternative is $`B^2=K d`$, with $`K\ge1`$.
From (RL5) and $`\mathop{\mathrm{arcosh}}t\le\log(2t)`$,
the two-endpoint condition implies

```math
 NL\le d\log K+q\log2\le d\log(2K).
 \tag{RL14}
```

The angular threshold in (RL12) is then
$`\pi/(4e^L K)`$, independent of degree. One may replace
$`T_B`$ in (RL9) by the larger $`d\log(2K)`$.

This normalization can be compared explicitly with the saved
covolume-one field lattice. If its primitive line generator has
length at most $`H_0`$, then [the determinant and discriminant estimates (V4)–(V5)](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness) give

```math
 Q_Z(x)\le c_Z^{1/d}H_0^2
   =\frac{D^{1/(2d)}}2 H_0^2
   \le d\,M(\alpha)^{\,2-1/d}H_0^2
   \le d B_0^2H_0^2
       \qquad(M(\alpha)\le B_0).
 \tag{RL15}
```

Thus a fixed covolume-one line-height cutoff supplies
$`K=B_0^2H_0^2`$ when the bounded-height set is nonempty.
This compares two extrinsic lattice heights. It does not equate
them with an intrinsic orthogonal injectivity height or prove
that a focusing construction attains a fixed $`H_0`$.

For clarity, an isotropic integral line cannot generally attain
fixed additive excess. Write $`h=d-q`$ for the number of compact
real trace embeddings. If $`Q_E(x)=0`$, put
$`\eta=x\iota(x)`$, let $`S`$ be the sum of its positive compact
values, and let $`T`$ sum the absolute values at the $`q`$
noncompact trace embeddings. Both members of a nonreal pair are
included in $`T`$. The trace equation and [the embeddingwise majorant bound (U3)](relative-unit-shell.md#arithmetic-statement-and-the-majorant-conventions) give
$`S\le T`$ and $`S+T\le Q_Z(x)`$, whereas integrality and AM–GM
give $`1\le|N_E x|\le(S/h)^h(T/q)^q`$ when $`h>0`$.
For $`h\ge q`$, the maximum of this product at a fixed upper
bound $`A`$ for $`S+T`$ occurs at $`S=T=A/2`$. Therefore

```math
 Q_Z(x)\ge2h^{h/d}q^{q/d}\qquad(h\ge q).
 \tag{RL16}
```

For $`h\le q`$, these constraints give only the usual lower
bound $`d`$; this includes $`h=0`$. In the Salem case (RL16) is
$`Q_Z(x)\ge2(d-1)^{(d-1)/d}`$. Consequently isotropic lines
do not lie in the fixed-additive-excess region $`Q_Z\le d+E_0`$
for bounded $`q,E_0`$ and sufficiently large $`d`$.
The multiplicative-height and general (RL8) statements remain
available without such an additive-height hypothesis.

## 5. Direct parabolic escape in the Salem case

This section is Salem-only. It gives a uniform Frobenius angle
from rational isotropic-line stabilizers at bounded multiplicative
height, without requiring that the Salem isometry normalize the
subgroup. It does not provide a height bound for a parabolic group
appearing in an effective-dynamics alternative.

Let the Salem input have degree $`2d\ge4`$. Use the [same Cartan-orthonormal coordinates and short root (SG6)–(SG7)](salem-balanced-root-dynamics.md#3-one-direction-with-a-uniform-lie-algebra-angle):

```math
 Q=XZ+|Y|^2,\qquad
 X=\xi+\zeta,\quad Z=\xi-\zeta,\qquad
 A=Q_Z(x)=\xi^2+\zeta^2+|Y|^2.
```

Let $`0\ne x\in O_E`$ be isotropic and put $`S=|Y|^2=-XZ`$.
The primary embeddings $`X,Z`$ are nonzero. There are $`d-1`$
compact embedding planes, so the absolute field norm and AM–GM give

```math
 1\le|N_{E/\mathbb Q}x|
    =S\prod_{j=1}^{d-1}|Y_j|^2
    \le S\left(\frac{S}{d-1}\right)^{d-1}.
```

Consequently, as also recorded in (RL16),

```math
 S\ge s_d:=(d-1)^{(d-1)/d}\ge d/2.
 \tag{PA1}
```

For the last inequality,
$`d\mapsto\log(s_d/d)`$ has derivative
$`\log(d-1)/d^2\ge0`$ on $`d\ge2`$, and equals $`-\log2`$
at $`d=2`$.

Choose any compact positive unit vector $`v`$, not necessarily
balanced across the embedding blocks. The generator of the short
root (SG7) is

```math
 N_v(\xi,\zeta,Y)
   =(-\langle v,Y\rangle,\langle v,Y\rangle,Xv),
 \qquad \|N_v\|_{\rm F}=2.
 \tag{PA2}
```

Put $`y=Y/X`$ and $`a=\langle v,y\rangle`$.
Since $`Q(x)=0`$,

```math
 x=X\left(\frac{1-|y|^2}{2},
          \frac{1+|y|^2}{2},y\right),\qquad
 A=\frac{X^2(1+|y|^2)^2}{2}.
```

Direct calculation gives

```math
 |N_vx|_Z^2=X^2(1+2a^2),\qquad
 \langle x,N_vx\rangle_Z=X^2a(1+|y|^2),\qquad
 |x\wedge N_vx|_Z^2=A X^2.
 \tag{PA3}
```

Thus the infinitesimal speed in the acute projective-angle metric
is exactly $`|X|/\sqrt A`$.

Let $`P_{\mathbb Qx}\subset SO(E,Q)`$ be the rational line
stabilizer. Every $`T\in\mathop{\mathrm{Lie}}P_{\mathbb Qx}(\mathbb R)`$
satisfies $`Tx\in\mathbb R x`$. Orthogonal projection to
$`x^\perp`$, in the positive majorant metric, therefore gives

```math
 \|N_v-T\|_{\rm F}
 \ge\frac{|\pi_{x^\perp}N_vx|_Z}{|x|_Z}
 =\frac{|X|}{\sqrt A}.
 \tag{PA4}
```

Also $`|Z|\le\sqrt{2A}`$, so $`|X|=S/|Z|\ge s_d/\sqrt{2A}`$.
If $`A\le Kd`$, then

```math
 \frac{\mathop{\mathrm{dist}}_{\rm F}
        (N_v,\mathop{\mathrm{Lie}}P_{\mathbb Qx}(\mathbb R))}
      {\|N_v\|_{\rm F}}
 \ge\frac{s_d}{2\sqrt2\,A}
 \ge\frac1{4\sqrt2\,K}.
 \tag{PA5}
```

The same lower bound holds for any subgroup contained in this
line stabilizer. It is independent of degree, field and the unit
direction $`v`$, and requires no $`C`$-normalization.
For transported vectors, lattices and line stabilizers the metric
inequality also persists under arbitrary compact rotations of $`Y`$:
those rotations preserve $`A,S,X,Z`$, and (PA3) holds for every
unit $`v`$. No rationality of the conjugated subgroup in the
original basis is asserted. This assertion is restricted to the parabolic
line-stabilizer class; it does not transfer the subgroup
classification's angle to arbitrary compact rotations.

By the normalized-height conversion (RL15), at $`M(P)\le B_0`$
a covolume-one primitive-line height cutoff $`H_0`$ gives
$`K=B_0^2H_0^2`$, when such a line exists. Hence the right side
of (PA5) is at least $`1/(4\sqrt2 B_0^2H_0^2)`$.
The dynamics argument still has to control that line height or
its tail. No conclusion about arbitrary reductive near-focusing
subgroups, or about the desired discrepancy upper bound, follows.

## Scope and checks

The input uses the physical majorant, not covolume-one projective
height; converting a differently normalized dynamical height needs
its exact scaling. The argument applies to all rational lines,
so it includes isotropic lines whenever such lines exist. It is
not a classification of proper algebraic subgroups. Section 5 is
restricted to Salem inputs and line-stabilizer subgroups.

A bounded local overlap search checked the saved majorant/thickness,
relative-unit shell, velocity and logarithmic-unfolding notes.
They supply (RL1)–(RL2), the norm minimum and the packing dependency;
they did not state the two-endpoint line or total-variation
conclusions above. These are supporting calculations for the active
full Lehmer target, without a novelty or gap claim.

On 2026-11-30 the coordinating reviewer and an independent reviewer
passed the actual drafts and the final combined repository file and
README summary. Their reviews checked (RL1)–(RL16) and (PA1)–(PA5),
including all embedding multiplicities, strict escape times,
total-variation and angular constants, normalized-height conversion,
isotropic scope, the direct Salem parabolic angle and its transported
metric scope. Scoped Markdown and whitespace checks passed.
This is a reviewed written argument; no numerical or Lean verification
is claimed.
