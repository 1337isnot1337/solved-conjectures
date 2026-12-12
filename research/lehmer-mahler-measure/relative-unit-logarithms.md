# Relative-unit logarithms and the exact transverse-coset sum

This supporting reduction continues the
[single integral shell](auxiliary-label-cancellation.md) and
[relative-unit shell](relative-unit-shell.md). It verifies the
logarithmic coordinates in every reciprocal signature, unfolds the
exact positive count, and sharpens the balanced-window lower estimate.
The single-shell estimate loses no degree factor; the narrower unit
estimate loses only a square root of degree. No relative-regulator or
transverse-unit-lattice bound is assumed or proved.

Keep the notation of those notes: $`P`$ is monic, irreducible and
reciprocal of degree $`2d\ge4`$, with $`M(P)>1`$;
$`E=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$,
and $`\iota(\alpha)=\alpha^{-1}`$.

## Signatures, logarithms and phases

Let $`s`$ be the number of real expanding reciprocal pairs, $`t`$
the number of expanding complex quartets, and $`h`$ the number of
compact real trace places. Then

```math
 d=h+s+2t,\qquad q=s+2t,\qquad p=2d-q,
 \qquad \mathop{\mathrm{sig}}F=(h+s,t),
 \qquad \mathop{\mathrm{sig}}E=(2s,d-s).
 \tag{L1}
```

Choose one outer $`E`$-embedding above each real expanding trace
place, and one outer $`E`$-embedding from each complex expanding
quartet. For $`x\in U^1_{E/F}`$, write

```math
 \lambda(x)=\bigl(\log|x_1|,\ldots,\log|x_s|,
             \log|z_1|,\ldots,\log|z_t|\bigr)
       \in\mathbb R^{s+t}.
```

Set $`\omega_i=1`$ on real-pair coordinates and $`\omega_i=2`$
on complex-quartet coordinates. Put $`a=\lambda(\alpha)`$;
every coordinate of $`a`$ is positive. Exactly

```math
 L=\log M(P)=\sum_i\omega_i a_i,
 \qquad b=a/L,\qquad \sum_i\omega_i b_i=1.
 \tag{L2}
```

At Cartan parameter $`T`$, real-pair coordinates contribute
$`\cosh(2(\lambda_i(x)-Tb_i))`$ to the majorant. The two real
entries are $`x_i`$ and $`x_i^{-1}`$; their signs agree, and their
weighted squares give this formula. A complex quartet has entries
$`z_i`$ and $`z_i^{-1}`$ at a chosen trace embedding, together
with their conjugates. Its contribution is
$`2\cosh(2(\lambda_i(x)-Tb_i))`$. Every compact trace place
contributes $`1`$. Thus the phases and real signs drop out, and

```math
 Q_{\gamma(T)}(x)
   =h+\sum_{i=1}^s\cosh(2(\lambda_i(x)-Tb_i))
          +2\sum_{i=s+1}^{s+t}\cosh(2(\lambda_i(x)-Tb_i)),
 \qquad
 R_T(x)=\sum_i\omega_i\sinh^2(\lambda_i(x)-Tb_i).
 \tag{L3}
```

Here $`R_T(x)=-Q_E(x_{Z_E})`$. These are the
[reciprocal Cartan coordinates](higher-index-linking.md#exact-index-and-period);
$`L`$ is not asserted to equal metric translation length in every
signature.

The image $`\Lambda=\lambda(U^1_{E/F})`$ is a full lattice of
rank $`r=s+t`$ in $`\mathbb R^r`$. Indeed, Dirichlet's unit
theorem gives ranks $`d+s-1`$ and $`d-t-1`$ for the unit groups
of $`E`$ and $`F`$. The norm image has full rank in the latter
because it contains the squares of all $`F`$-units. Its kernel
therefore has rank $`s+t`$. Its logarithm image is discrete by the
usual unit logarithm embedding; its finite kernel is

```math
 T_1=\{\zeta\in\mu(E):\zeta\iota(\zeta)=1\},
 \qquad \omega=|T_1|.
 \tag{L4}
```

Every point of $`\Lambda`$ has exactly $`\omega`$ preimages.
The classical unit theorem and logarithm-lattice statement are
dependencies: see
[Milne, *Algebraic Number Theory*, version 3.08, Theorems 5.1 and 5.9](https://www.jmilne.org/math/CourseNotes/ANT.pdf).
No uniform regulator lower bound is part of this dependency.

## Exact kernel and unfolding

For $`r_d=(8d+1)^{-1/2}`$ from
[(U7)](relative-unit-shell.md#exact-relative-unit-counting-consequence), put

```math
 \mathcal R(v)=\sum_i\omega_i\sinh^2 v_i,
 \qquad
 K(v)=H_p\left(
       \sqrt{\frac{(8d+1)\mathcal R(v)}{d+\mathcal R(v)}}\right).
 \tag{L5}
```

Here $`H_p`$ is the absolute-coordinate spherical tail from
[(A6)](anisotropic-linking.md#an-exact-finite-counting-interface).
The kernel is nonnegative and supported on the compact set
$`\mathcal R(v)\le1/8`$, with value zero on its boundary.
With the orientation factor $`\varepsilon\in\{1,2\}`$ and
$`\mathcal L=\varepsilon L`$, the exact unit count becomes

```math
 \mathcal B_{\rm units}
  =\frac{\omega}{2\varepsilon L}
       \int_0^{\varepsilon L}\sum_{v\in\Lambda}K(v-Tb)\,dT.
 \tag{L6}
```

The sums on this compact interval are uniformly finite. Splitting
$`\Lambda`$ into cosets of $`\mathbb Z\varepsilon a`$ and
retaining all multiplicities gives, also by nonnegative Tonelli,

```math
 \mathcal B_{\rm units}
   =\frac{\omega}{2\varepsilon L}
      \sum_{[v]\in\Lambda/\mathbb Z\varepsilon a}
          \int_{\mathbb R}K(v-Tb)\,dT.
 \tag{L7}
```

Unfolding does not remove the period denominator. To make this
explicit, let $`a_*`$ be the primitive lattice vector on the
positive ray of $`a`$, so $`a=m a_*`$ for an integer $`m\ge1`$.
Put $`L_*=L/m`$. Use the weighted inner product
$`\langle v,w\rangle_\omega=\sum_i\omega_i v_iw_i`$, and let
$`\pi`$ be orthogonal projection onto $`b^\perp`$.
The group $`\Lambda_\perp=\pi(\Lambda)`$ is a rank-$`r-1`$
lattice: extend $`a_*`$ to a lattice basis and project the remaining
basis vectors. Every point of $`\Lambda_\perp`$ corresponds to
$`\varepsilon m`$ cosets in (L7), and the line integral depends
only on that point. Consequently

```math
 \mathcal J_b(z)=\int_{\mathbb R}K(z-Tb)\,dT,
 \qquad
 \mathcal B_{\rm units}
  =\frac{\omega}{2L_*}
       \sum_{z\in\Lambda_\perp}\mathcal J_b(z).
 \tag{L8}
```

The sum is finite because the projection of the kernel's support is
compact. The orientation factor cancels from this exact count.
$`L_*`$ is the primitive logarithmic period on this ray, not
necessarily the logarithmic Mahler measure of the minimal polynomial
of a unit representative: that representative could generate a proper
subfield. In rank one the transverse sum has only its zero term, so
$`\mathcal B_{\rm units}=\omega\mathcal J_b(0)/(2L_*)`$.
In larger rank there are also positive contributions from transverse
relative-unit cosets. Neither $`L_*`$ nor this sum has been
controlled uniformly.

## A sharper balanced-window estimate

For a balanced translate $`\alpha^j`$ at displacement $`\Delta`$
from Cartan parameter $`jL`$, (L3) gives

```math
 R_\Delta(1)=\sum_i\omega_i\sinh^2(\Delta b_i)
       \le\sinh^2|\Delta|.
 \tag{L9}
```

Indeed $`0<b_i\le1`$,
$`\sinh(b_i u)\le b_i\sinh u`$ for $`u\ge0`$, and
$`\sum_i\omega_i b_i^2\le\sum_i\omega_i b_i=1`$.
This removes the factor $`d`$ from the earlier bound
$`d\sinh^2|\Delta|`$.

For a longitudinal projective radius $`r\le1/2`$, the spherical
tail is at least $`1/12`$ when

```math
 \frac{R}{r^2(d+R)}\le\frac1{2p}.
```

It suffices that $`R\le r^2/4`$, because $`p\le2d`$. By (L9),
every balanced window with
$`|\Delta|<\mathop{\mathrm{arsinh}}(r/2)`$ satisfies this
condition. The same
[translated-window averaging](higher-index-linking.md#a-lower-bound-retaining-every-translated-balanced-cycle)
therefore gives

```math
 \mathcal B_r\ge
       \frac{\mathop{\mathrm{arsinh}}(r/2)}{6\varepsilon L}.
 \tag{L10}
```

This statement retains the positivity and exclusion hypotheses of
the chosen chains. It applies to the single-shell chains at
$`r=1/2`$ and the relative-unit chains at $`r=r_d`$. It also
applies to the
[fixed-radius Rankin–Cohen balls](rankin-cohen-auxiliary.md#the-normalized-full-scope-boundary-period-inequality)
with $`r=\tanh R_0<1/2`$; their negative-cycle exclusion is
unchanged.

In particular, the single-shell period has the degree-independent
lower estimate

```math
 \mathcal B_{\rm shell}
 \ge\frac{\mathop{\mathrm{arsinh}}(1/4)}{12\log M(P)}
 \ge\frac1{12\sqrt{17}\,\log M(P)}.
 \tag{L11}
```

For the narrower relative-unit chains,

```math
 \mathcal B_{\rm units}
 \ge\frac1{12\sqrt{32d+5}\,\log M(P)}
 \ge\frac1{72\sqrt d\,\log M(P)}.
 \tag{L12}
```

These use $`\varepsilon\le2`$ and
$`\mathop{\mathrm{arsinh}}x\ge x/\sqrt{1+x^2}`$; the last
inequality uses $`d\ge2`$. They remain valid lower bounds. The next
section supplies the velocity normalization required for a full-scope
upper-count target: the raw quantities have no such uniform upper
bounds across irreducible prime-root extensions. Averaging and
unfolding alone supply no upper estimate.

## Velocity normalization and the prime-root test

Define the weighted logarithmic velocity

```math
 \nu^2=\sum_i\omega_i b_i^2,
 \qquad q^{-1/2}\le\nu\le1,
 \qquad q=\sum_i\omega_i\le d.
 \tag{N1}
```

The lower inequality is weighted Cauchy–Schwarz. Moreover,
$`b_i\le\nu`$ and $`\sum_i\omega_i(b_i/\nu)^2=1`$.
The same convexity argument as in (L9) therefore proves the stronger
estimate, for every real $`T`$,

```math
 R_T(1)=\sum_i\omega_i\sinh^2(Tb_i)
        \le\sinh^2(\nu|T|).
 \tag{N2}
```

The balanced window is now
$`|T|<\mathop{\mathrm{arsinh}}(r/2)/\nu`$. Retaining all
translated multiplicities in (L10) gives

```math
 \mathcal B_r\ge
   \frac{\mathop{\mathrm{arsinh}}(r/2)}{6\varepsilon\nu L},
 \tag{N3}
```

and hence

```math
 \nu\mathcal B_{\rm shell}
       \ge\frac1{12\sqrt{17}\,L},
 \qquad
 \sqrt d\,\nu\mathcal B_{\rm units}
       \ge\frac1{72L}.
 \tag{N4}
```

These retain the full reciprocal scope and the chains' existing
positivity and exclusion conditions. A uniform upper bound for either
quantity in (N4) would suffice for a Mahler gap.

The velocity factors address an actual scaling obstruction. Fix any
reciprocal irreducible noncyclotomic unit polynomial $`P_0`$ of
degree $`2d_0`$, and put $`E_0=\mathbb Q(\alpha_0)`$. For all
but finitely many primes $`\ell`$, the unit $`\alpha_0`$ is not
an $`\ell`$-th power in $`E_0`$. An $`\ell`$-th root there
would be a unit by finite valuations. In the finitely generated unit
group, the nonzero free exponent vector of $`\alpha_0`$ would
then be divisible by $`\ell`$, which only finitely many primes
can satisfy.

For such a prime, $`X^\ell-\alpha_0`$ is irreducible over
$`E_0`$. Otherwise choose a root $`\beta`$ of an irreducible
factor of degree $`k<\ell`$, and put
$`N=N_{E_0(\beta)/E_0}(\beta)`$. Then
$`N^\ell=\alpha_0^k`$. Integers $`u,v`$ with
$`uk+v\ell=1`$ give
$`(N^u\alpha_0^v)^\ell=\alpha_0`$, a contradiction.

Because $`E_0\subset\mathbb Q(\beta)`$, the polynomial
$`P_\ell(X)=P_0(X^\ell)`$ is therefore irreducible of degree
$`2d_0\ell`$ for infinitely many odd primes. It is monic,
reciprocal and a unit polynomial, with

```math
 M(P_\ell)=M(P_0).
 \tag{N5}
```

Indeed the $`\ell`$ roots above each conjugate contribute exactly
that conjugate's original Mahler factor. The weighted logarithmic
expansion list repeats every old entry $`\ell`$ times after
dividing it by $`\ell`$. Weight $`2`$ for a complex quartet
and weight $`1`$ for a real pair account for the signature changes.
Thus

```math
 d_\ell=\ell d_0,\qquad q_\ell=\ell q_0,
 \qquad L_\ell=L_0,\qquad
 \nu_\ell^2=\nu_0^2/\ell,
 \qquad R_T^{(\ell)}(1)=\ell R_{T/\ell}^{(0)}(1).
 \tag{N6}
```

In particular (N4) implies

```math
 \mathcal B_{\rm shell}^{(\ell)}
    \ge\frac{\sqrt\ell}{12\sqrt{17}\,\nu_0L_0},
 \qquad
 \mathcal B_{\rm units}^{(\ell)}
    \ge\frac1{72\sqrt{d_0}\,\nu_0L_0}.
 \tag{N7}
```

An $`O(1)`$ upper bound for the raw shell period, or an
$`O(d^{-1/2})`$ bound for the raw unit period, cannot hold on a
class containing all these fixed-measure extensions. This test works
for every fixed-measure class that contains such an input. It does
not refute raw estimates restricted to the
[least-degree all-powers core](bounded-compatible-mark-gap.md#maximal-order-integrality-removes-the-power-loss):
these extensions have the proper power field
$`\mathbb Q(\beta^\ell)=E_0`$ and are excluded from that core.

For the full reciprocal class, (N4) gives the corrected upper-count
targets. The root-extension argument removes one scaling ambiguity;
it proves no upper bound for those targets, relative regulator or
Mahler gap. A
[dynamics transfer formulation](cartan-dynamics-interface.md)
uses exactly these velocity-normalized quantities.

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the complete off-file argument and
the primary unit-theorem statements, including the complex-place
weights, exact relative rank, primitive-ray projection, coset and
torsion multiplicities, retained period denominator and sharper
window constants. Both reviewers also passed the final repository
proof, dependency links and README summary for (L1)–(L12).
Both reviewers then passed the off-file velocity and prime-root
continuation (N1)–(N7), followed by the complete saved continuation,
dependency links and corrected README targets. This is a symbolic
written argument; no numerical test,
Lean verification, uniform regulator bound or Lehmer gap is claimed.
