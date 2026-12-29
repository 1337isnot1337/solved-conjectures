# A varying-field lower bound at one for tempered GL2 sources

**Reviewed supporting argument, 2026-12-01.** This adapts the positive
auxiliary product of Hoffstein–Ramakrishnan to the sparse finite primes
already proved for a hypothetical Salem sequence. Under the stated
bounded-degree, bounded-archimedean and finite-tempered hypotheses,
it gives $`|L(1,\pi)|\ge Q^{-\varepsilon}\exp(-o_\varepsilon(d))`$,
with every required arithmetic conductor retained in $`Q`$.
It does not identify the actual Rankin section, bound its local
test-vector factors or prove the required theta-product overlap.

## 1. The precise analytic family

Let $`d\to\infty`$, and let $`K=K_d`$ have
$`n=[K:\mathbb Q]=O(d)`$. Assume

```math
\log\zeta_K(1+\delta)=o_\delta(d)
\qquad\text{for every fixed }\delta>0.
```

This holds for $`K=E`$ in the Salem construction, since
$`\zeta_E(s)\le\zeta_F(s)^2`$ for real $`s>1`$ and
[LF7](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth)
applies. It also holds in every extension $`H/K`$ of bounded
degree, by the same local Euler inequality.

Consider a finite list of standard unitary automorphic $`L`$-functions
over $`K`$, of uniformly bounded degree $`m`$. Assume each is
entire, has its usual functional equation and polynomial growth in
fixed vertical strips, and is tempered at every finite place.
Write its completed function as

```math
q^{s/2}\prod_{j=1}^{mn}\Gamma_{\mathbb R}(s+\mu_j)L(s),
\qquad 0\le\mu_j\le A,
```

where $`A`$ is fixed and $`q`$ is the arithmetic conductor,
including $`D_K^m`$. The dual gamma parameters are their complex
conjugates, hence the same real multiset. Allow $`\zeta_K`$ as one
additional member, with its simple pole at one. Set

```math
Q=e^n\max\bigl(2,\{q_{\mathcal L}:\mathcal L
             \text{ belongs to the list, including }\zeta_K\}\bigr).
\tag{UL1}
```

Constants below may depend on the fixed number of functions,
their degree bound and $`A`$, but not on $`K`$, $`d`$ or their
conductors. No field-independent constant from a fixed-field
zero-free theorem is inserted.

## 2. Uniform near-one upper and derivative bounds

There is a fixed $`C`$ such that, for every fixed
$`0<\delta\le1/8`$, every entire member satisfies

```math
\sup_{|s-1|\le\delta/2}|L(s)|
 \le Q^{C\delta}\exp(o_\delta(d)).
\tag{UL2}
```

The same bound holds for $`(s-1)\zeta_K(s)`$. The derivatives of
the entire members on $`1\le s\le1+\delta/4`$ have this bound
with an additional factor $`4/\delta`$. All small-o terms are
uniform over the stated list.

On $`\mathop{\mathrm{Re}}s=1+\delta`$, tempered Euler factors give
$`|L(s)|\le\zeta_K(1+\delta)^m`$. On the other boundary the
functional equation and the elementary gamma-ratio estimate give

```math
|L(-\delta+it)|
\le\zeta_K(1+\delta)^m q^{1/2+\delta}
 C_A^{mn}(1+|t|)^{mn(1/2+\delta)}.
```

The gamma estimate is uniform in $`0\le\mu\le A`$ and
$`0<\delta\le1/8`$. For bounded $`t`$ the denominator reciprocal
is entire and bounded on the relevant compact set, while the
numerator arguments have real part at least one as
$`\Gamma_{\mathbb R}`$ arguments. For large $`t`$ it is
Stirling's ratio estimate. Its constant can therefore be chosen
independently of $`\delta`$ in this interval.

Use the subharmonic Poisson bound for $`\log|L|`$ in the strip
$`[-\delta,1+\delta]`$. The total harmonic measure of its left
boundary at $`s=x+iy`$ is

```math
\vartheta=\frac{1+\delta-x}{1+2\delta}.
```

For $`|s-1|\le\delta/2`$, one has
$`0<\vartheta\le3\delta/2`$. With $`W=1+2\delta`$, the
left-boundary density is

```math
P_{\rm left}(u)=
\frac{\sin(\pi\vartheta)}
 {2W\bigl(\cosh(\pi u/W)+\cos(\pi\vartheta)\bigr)}.
```

In this range $`P_{\rm left}(u)\le C\vartheta e^{-c|u|}`$
for absolute positive $`C,c`$. Its integral against
$`\log(1+|y+u|)`$ is therefore $`O(\vartheta)`$, uniformly
for $`|y|\le\delta/2`$. The right boundary contributes only
the constant $`m\log\zeta_K(1+\delta)`$. Consequently

```math
\begin{aligned}
\log|L(s)|
&\le m\log\zeta_K(1+\delta)
 +\vartheta\bigl[(1/2+\delta)\log q+O_A(mn)\bigr]
\\ &\le C\delta\log Q+o_\delta(d).
\end{aligned}
```

Polynomial vertical growth permits this Poisson inequality by the
usual finite-strip limit. Zeros use subharmonic $`\log|L|`$, so
no zero-free assumption is needed.

For zeta use the analytic function
$`(s-1)\zeta_K(s)/(s+1)`$. The rational factor is at most one
on the right boundary and at most two on the left, and its only
extra pole is outside the strip. Multiplying back by $`s+1`$
in the stated disk costs at most three. Finally, Cauchy's formula
on radius $`\delta/4`$ around each real point of
$`[1,1+\delta/4]`$ proves the derivative bound. That disk
is contained in $`|s-1|\le\delta/2`$.

## 3. The positive product for a non-dihedral source

Let $`\pi`$ be a unitary non-dihedral cuspidal representation of
$`\mathrm{GL}_2(\mathbb A_K)`$, tempered at finite places, with
central character $`\omega`$. Define

```math
A=\mathop{\mathrm{Ad}}(\pi)
 =\mathop{\mathrm{Sym}}^2(\pi)\otimes\omega^{-1},\qquad
T_3=\mathop{\mathrm{Sym}}^3(\pi)\otimes\omega^{-1},\qquad
T_4=\mathop{\mathrm{Sym}}^4(\pi)\otimes\omega^{-2}.
```

Use the established symmetric-cube and symmetric-fourth transfers
with their actual local parameters. The representation $`A`$ is
cuspidal. The representation $`T_3`$ is either cuspidal or a sum of
two cuspidal $`\mathrm{GL}_2`$ twists of $`\pi`$. The representation
$`T_4`$ is either cuspidal, a sum of cuspidal $`\mathrm{GL}_2`$
and $`\mathrm{GL}_3`$ factors, or $`A`$ plus two nontrivial cubic
characters. These are the non-dihedral alternatives of
[Kim–Shahidi, Sections 2.2, 3.2 and 3.3](https://www.math.purdue.edu/~fshahidi/articles/Kim%20%26%20Shahidi%20%5B2002%2C%2021pp%5D---Cuspidality%20of%20symmetric%20powers%20with%20applications.pdf),
with the central twist in $`T_4`$ retained. In particular all
three standard $`L`$-functions are entire; the cubic characters
in the third alternative are nontrivial.

Assume the finite list
$`\{\pi,\widetilde\pi,A,T_3,\widetilde T_3,T_4,\zeta_K\}`$
meets Section 1's archimedean bounds. This is a stated hypothesis
until the actual source is matched.

Put $`\Sigma=1\boxplus\pi\boxplus A`$. Its finite Rankin
self-product
$`D(s)=L(s,\Sigma\times\widetilde\Sigma)`$ has nonnegative
Dirichlet coefficients and constant coefficient one, hence
$`D(s)\ge1`$ for real $`s>1`$. This is
[Hoffstein–Ramakrishnan, Lemma a](https://www.its.caltech.edu/~dinakar/papers/siegelZeros%26CuspForms-HR.pdf),
including the ramified finite places.

The local Clebsch–Gordan identities, also valid for
Weil–Deligne parameters, are

```math
\pi\otimes\widetilde\pi=1\oplus A,\qquad
\pi\otimes A=\pi\oplus T_3,\qquad
A\otimes A=1\oplus A\oplus T_4.
```

Expanding all nine ordered pairs of $`\Sigma`$ therefore gives,
at real $`s>1`$,

```math
D(s)=\zeta_K(s)^3L(s,A)^4|L(s,\pi)|^4
                    |L(s,T_3)|^2L(s,T_4).
\tag{UL3}
```

The exponent of $`L(s,A)`$ is **four**: two cross terms with
$`1`$, one from $`\pi\otimes\widetilde\pi`$, and one from
$`A\otimes A`$. This expansion is used directly rather than
copying an exponent from the scanned 1995 paper. The product
$`D`$ has pole order three since its three summands
$`1,\pi,A`$ are distinct cuspidal representations. There is
no appeal to a quantitative zero-free bound.

## 4. An explicit lower estimate

Fix $`\delta`$. Increase the common UL2 upper bound to
$`V\ge\max(1,4/\delta)`$ so that $`V`$ bounds every entire
$`L`$ on the indicated disk, $`(s-1)\zeta_K`$ there, and
the real derivative of $`L(s,\pi)`$ on
$`[1,1+\delta/4]`$. It can be chosen as

```math
V=Q^{C\delta}\exp(o_\delta(d)),
```

absorbing fixed $`\delta`$-dependent constants into the small-o
term. For $`0<\alpha\le\delta/4`$, UL3 and positivity give

```math
1\le\alpha^{-3}V^{10}|L(1+\alpha,\pi)|^4,\qquad
|L(1+\alpha,\pi)|\ge\alpha^{3/4}V^{-5/2}.
```

Take $`\alpha=2^{-8}V^{-14}`$, which is at most $`\delta/4`$
by $`V\ge4/\delta`$. Then

```math
\alpha V=\frac14\alpha^{3/4}V^{-5/2}.
```

The fundamental theorem of calculus and the derivative bound imply

```math
|L(1,\pi)|\ge\frac34\alpha^{3/4}V^{-5/2}
 =\frac3{256}V^{-13}.
```

Consequently, for every fixed $`\varepsilon>0`$, choosing
$`\delta`$ sufficiently small proves

```math
|L(1,\pi)|\ge Q^{-\varepsilon}\exp(-o_\varepsilon(d)).
\tag{UL4}
```

The small-o rate may depend on $`\varepsilon`$. The estimate is
uniform over representations meeting the exact bounded-archimedean
and finite-tempered hypotheses, with their conductors retained in
$`Q`$.

## 5. Dihedral forms with a nonquadratic inducing character

If $`\pi=\mathop{\mathrm{AI}}_{H/K}(\theta)`$, where $`H/K`$
is quadratic and $`\theta`$ is unitary, then
$`L_K(s,\pi)=L_H(s,\theta)`$. Suppose $`\theta^2`$ is
nontrivial and both $`\theta,\theta^2`$ satisfy the bounded
archimedean hypothesis. Use UL2 over $`H`$ with its actual
arithmetic conductors. The elementary finite Euler identity is

```math
\begin{aligned}
&\log\bigl[\zeta_H(s)^3|L_H(s,\theta)|^4
                         |L_H(s,\theta^2)|\bigr]
\\ &\quad=
\sum_{\substack{\mathfrak p\text{ unramified in }\theta\\ k\ge1}}
\frac{3+4\mathop{\mathrm{Re}}(\theta(\mathfrak p)^k)
       +\mathop{\mathrm{Re}}(\theta(\mathfrak p)^{2k})}
     {kN\mathfrak p^{ks}}
 +R_{\rm ram}(s).
\end{aligned}
```

The displayed summands are nonnegative because
$`3+4\cos t+\cos(2t)=2(1+\cos t)^2`$. At a prime ramified
in $`\theta`$ the $`\theta`$ factor is absent; the bracket
becomes three plus either zero or the real part of the
unramified $`\theta^2`$ value to power $`k`$, and is still at
least two. These are exactly the summands defining
$`R_{\rm ram}(s)`$. Thus the positive real product is at least one.

With the common bound $`V`$ it is at most
$`\alpha^{-3}V^4|L_H(1+\alpha,\theta)|^4`$. Choose
$`\alpha=2^{-8}V^{-8}`$. The same derivative argument gives

```math
|L_H(1,\theta)|\ge\frac3{256}V^{-7},
\tag{UL5}
```

and hence the UL4 form with the actual $`Q`$ over $`H`$.
If $`\theta^2`$ is trivial, this argument has an extra pole and
does not apply. In the anticipated regular discrete-series
application an infinite angular component would rule out this
case, but that application must be checked.

## 6. The actual-source obligations remain

The analytic estimate avoids uncontrolled constants depending on
a fixed field. The fields $`K=E`$ and their quadratic dihedral
inducing extensions have the sparse-prime hypothesis automatically
from LF7. However, application to the
[actual character-weighted genus product](joint-binary-quaternion-packet.md)
still needs a compatible $`\mathrm{GL}_2`$ extension of the
exact binary character, matching determinant components and the
literal finite Schwartz/Eisenstein section, conductor bounds for
every representation used, lower estimates for the actual
ramified local test-vector factors, and the precise conversion
to $`h_E\eta_\tau`$ without an unaccounted discriminant loss.

None of these is inferred from UL4. This is not a Salem or
Lehmer gap proof.

## Primary-source and written-proof review

The coordinating researcher authored and read the entire supporting
argument. The tensor and five-flow researchers independently read
the complete draft and checked every analytic step, the ramified
positivity input and the symmetric-power alternatives.

For Hoffstein–Ramakrishnan, *Siegel zeros and cusp forms*,
IMRN 1995, the coordinating researcher read actual scanned
printed pp. 284–288 (definitions and the full Lemma a proof)
and pp. 299–303 (Theorem C, its positive product, Lemma 5.7
and the lower-bound argument), using OCR and visual inspection
of key equations. The independent reviewers read pp. 284–288
including the full positivity proof. Theorem C's stated
lower bound is over $`\mathbb Q`$; Sections 2–5 above give
their own varying-field argument.

For Kim–Shahidi, *Cuspidality of symmetric powers with applications*,
Duke 112 (2002), the coordinating researcher read Sections 2.2
and 3.2, the Section 3.3 setup and Theorem 3.3.7's statement.
Both independent reviewers additionally read its displayed proof.
The standard transfers, functional equations and cusp
decompositions are external inputs; their original functoriality
proofs have not been rederived here.

The author, tensor and five-flow researchers read the complete saved
proof and the full navigation changes. The saved conversion, analytic
hypotheses and local links passed those reviews.
No Lean verification or computational proof is claimed.
