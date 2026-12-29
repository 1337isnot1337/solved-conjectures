# An absolute Borcherds construction for one complex expanding quartet

**Supporting research.** Let $`P`$ be an irreducible reciprocal unit
polynomial of degree $`2d\ge6`$, with exactly one complex expanding
quartet and all remaining roots on the unit circle. The construction
below gives a nonzero meromorphic function on a $`C`$-invariant
holomorphic disc, periodic under the original multiplication isometry
$`C`$, whose curvature-minus-one translation length is $`\log M(P)`$.
The function has a positive zero at a prescribed balanced axis point
and no poles on the axis.

More precisely, let $`L=\mathcal O_E`$ have the even trace form below,
and let $`\delta`$ be the exponent of $`L^\vee/L`$. For every good
rational prime $`p\ge5`$ with $`p\nmid d`$, an explicit positive
modular input of principal depth $`d`$ yields a signed input on the
common lattice $`pL`$, with integral principal part and zero constant
coefficient in its zero component. Its Borcherds product has weight
zero and, on the invariant disc, no poles within hyperbolic distance
```math
 \rho_0=\frac{2}{(4p^2\delta^2d)^{d(d-1)/2}}
```
of the axis. No inertness condition is imposed on the prime, and no
restriction on the trace field's real intersection is required.
The bound still depends on degree, prime and the trace-dual denominator.

This is an absolute Type-IV construction toward the full Mahler
problem; it is not a uniform gap, a relative Hilbert modular lift,
or an assertion that the invariant disc is an arithmetic closed
curve. The neighboring and modular dependencies are classical;
no priority claim is made.

## Hypotheses and the invariant disc

Let $`\alpha`$ be an algebraic unit with irreducible reciprocal
polynomial $`P`$ of degree $`2d`$, $`d\ge3`$. Assume its roots off the
unit circle are exactly
$`\alpha,\bar\alpha,\alpha^{-1},\bar\alpha^{-1}`$, with
$`|\alpha|=\varrho>1`$, and no real root off the unit circle.
Let
```math
 E=\mathbb Q(\alpha),\quad F=\mathbb Q(\alpha+\alpha^{-1}),\quad
 \iota(\alpha)=\alpha^{-1}.
```
Choose the embedding at $`\alpha`$. The trace field $`F`$ has exactly
one complex place and $`d-2`$ real places, at each of which the trace
root lies in $`(-2,2)`$. Put $`K=F\cap\mathbb R`$ in the chosen
embedding and $`k=[K:\mathbb Q]`$. It is a proper subfield, so
$`k\le d/2`$. Every proper subfield of $`F`$ is totally real:
a complex place of a proper subfield would lift to at least its
relative degree, greater than one, complex places of $`F`$.

On $`L=\mathcal O_E`$, use
```math
 Q_{\mathbb Q}(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}N_{E/F}(x),
 \qquad B(x,y)=\mathop{\mathrm{Tr}}_{E/\mathbb Q}(x\iota y).
```
This is an even integral trace lattice of signature $`(2d-2,2)`$.
Multiplication $`C:x\mapsto\alpha x`$ is an integral isometry. Write
$`\delta=\exp(L^\vee/L)`$, so $`\delta L^\vee\subset L`$.

At the complex trace place write $`x=(z,w)\in\mathbb C^2`$.
Its contribution to the quadratic form is $`2\mathop{\mathrm{Re}}(zw)`$;
the remaining real trace places contribute positive norms. Associate
to the primary component the real matrix
```math
 A_x=\begin{pmatrix}\mathop{\mathrm{Re}}z&\mathop{\mathrm{Im}}z
                    \\ \mathop{\mathrm{Im}}w&\mathop{\mathrm{Re}}w\end{pmatrix},
 \qquad \det A_x=\mathop{\mathrm{Re}}(zw).
```
The $`(2,2)`$-domain is $`\mathbb H\times\mathbb H`$. Choose the
holomorphic disc $`\mathcal D_0=\mathbb H\times\{i\}`$.
Writing $`\alpha=\varrho e^{i\theta}`$, multiplication acts by
```math
 R_\theta=\begin{pmatrix}\cos\theta&\sin\theta
                       \\ -\sin\theta&\cos\theta\end{pmatrix},\qquad
 A_x\longmapsto
 \begin{pmatrix}\varrho&0\\0&\varrho^{-1}\end{pmatrix}A_xR_\theta .
```
The right rotation fixes $`i`$, so $`C`$ acts on $`\mathcal D_0`$
by $`u\mapsto\varrho^2u`$. Its axis is the positive imaginary axis
and its curvature-minus-one translation length is
```math
 2\log\varrho=\log M(P).
```
A positive rational normal $`x`$ meets this disc precisely when
$`\mathop{\mathrm{Re}}(zw)>0`$, at the point
```math
 u_x=A_x i=
 \frac{\mathop{\mathrm{Im}}(zw)+i\mathop{\mathrm{Re}}(zw)}{|w|^2}.
 \tag{S1}
```
The primary component is nonzero for nonzero $`x\in E`$.
No rational special divisor contains the whole disc.

In particular $`x`$ is an axis normal exactly when $`zw>0`$ is real.
For $`\eta=N_{E/F}x`$, this gives
```math
 x\text{ an axis normal}\quad\Longrightarrow\quad
 \eta\in K,\qquad \sigma(\eta)>0.
 \tag{S2}
```
The normal $`1`$ meets the axis at $`i`$ and has norm $`Q_{\mathbb Q}=d`$.

## Safe neighbor directions always exist

Choose any rational prime $`p\ge5`$ with $`p\nmid d`$ unramified in
$`E`$ and not dividing the trace-lattice discriminant. No Frobenius
inertness condition is imposed. The trace form on
$`\bar L=L/pL`$ is nondegenerate of dimension $`2d`$.

The inclusion $`\mathcal O_K\subset\mathcal O_F`$ is saturated, so it
induces an injection
$`\bar K=\mathcal O_K/p\mathcal O_K\hookrightarrow
\mathcal O_F/p\mathcal O_F`$. Let
```math
 Y_K=\{v\in\bar L:N_{E/F}(v)\in\bar K,
                  \ \mathop{\mathrm{Tr}}_{F/\mathbb Q}N_{E/F}(v)=0\}.
```
This is the part of the trace-isotropic cone that is unsafe for an
axis normal. The trace functional on the $`k`$-dimensional residue
space $`\bar K`$ is nonzero, since its value at $`1`$ is
$`d\not\equiv0\pmod p`$. Hence it has $`p^{k-1}`$ zeroes.

At a prime of $`F`$ of residue degree $`f`$, put $`q=p^f`$.
A fibre of the unramified quadratic norm has size at most $`2q`$:
in the split case it has size $`2q-1`$ over zero and $`q-1`$
over a nonzero element; in the inert case the sizes are $`1`$
and $`q+1`$. Taking the product over the primes above $`p`$ gives
```math
 |Y_K|\le 2^d p^{d+k-1}. \tag{S3}
```

Call an isotropic line of the absolute trace form safe if it is not
contained in $`Y_K`$. There is a safe line not orthogonal to $`1`$.
Indeed the trace-isotropic cone has
$`p^{2d-1}\pm(p-1)p^{d-1}`$ vectors. Since
$`Q_{\mathbb Q}(1)=d\not\equiv0\pmod p`$, its intersection with
$`1^\perp`$ is a nondegenerate odd-dimensional cone and has exactly
$`p^{2d-2}`$ vectors. Thus outside $`1^\perp`$ there are at least
```math
 (p-1)p^{d-1}(p^{d-1}-1)>2^d p^{d+k-1}
 \qquad(p\ge5,\ d\ge3). \tag{S4}
```
For the strict inequality, divide the left side by the right side.
Because $`d-k\ge2`$ and $`d\le2(d-k)`$, the ratio is at least
```math
 (1-p^{-1})(1-p^{1-d})\frac{p^{d-k}}{2^d}
 \ge\frac45\frac{24}{25}\left(\frac54\right)^2
 =\frac65>1.
```
Equations (S3)--(S4) prove the claim.

Let $`\mathcal S`$ be all safe isotropic lines, or the $`C`$-orbit of
one safe line not orthogonal to $`1`$. It is a finite nonempty
$`C`$-invariant set. Put $`N=|\mathcal S|`$, and let $`L_\ell`$ be the
integral $`p`$-neighbor associated to $`\ell`$. The local neighbor
formula and its uniqueness are the classical Kneser construction;
see [Voight, Proposition 3.13 and Corollary 3.15, printed pp. 5–6](https://jvoight.github.io/articles/kneser-033024.pdf).
Only that local statement is used, not the later definite class-set
results. Then
```math
 pL\subset L_\ell\subset p^{-1}L,\qquad
 L\cap L_\ell=\{x\in L:B(x,\ell)=0\bmod p\}.
```
A vector $`x\in L_\ell\setminus L`$ has nonzero
$`px\bmod p\in\ell`$. The uniqueness of the neighbor attached to the
line implies $`C L_\ell=L_{C\ell}`$. The principal congruence group
$`\Gamma(p)\subset O^+(L)`$ fixes all these neighbors.

## No new axis normals and the single-input quotient

The sign-reversed lattice $`L^-`$ has signature $`(2,2d-2)`$.
The [positive-lattice construction used earlier](matrix-cusp-completion.md#a-holomorphic-borcherds-product-on-the-salem-geodesic),
from [Raum's Algorithm 2.3](https://arxiv.org/pdf/1212.1834v2),
gives a positive definite even lattice $`A_0`$ with the same
discriminant form and rank
```math
 2+7(2d-2)=14d-12.
```
Adjoin $`d+2`$ copies of positive $`E_8`$, obtaining $`A`$ of
rank $`22d+4`$. After identifying discriminant forms, put
```math
 f=2\sum_{g\in O(L^\vee/L)}
       g\left(\frac{\Theta_A}{\Delta^d}\right).
```
This is a weakly holomorphic input for $`\rho_{L^-}`$, of weight
$`(22d+4)/2-12d=2-d`$. All its coefficients are nonnegative
integers, its principal indices satisfy $`0<m\le d`$, and its
coefficient at $`q^{-d}\mathbf e_0`$ is positive. These assertions
follow directly from the theta coefficients and
$`\Delta^{-d}=q^{-d}\prod_{j\ge1}(1-q^j)^{-24d}`$.
The finite sum makes the input invariant under every discriminant
form automorphism.

We now allow normals in the full dual lattices. Since $`p`$ is good,
$`p\nmid\delta`$, and $`L^\vee/pL^\vee`$ identifies naturally
with $`L/pL`$. Each neighbor is self-dual locally at $`p`$, so a
new vector $`x\in L_\ell^\vee\setminus L^\vee`$ satisfies
$`y=px\in L^\vee`$ and has nonzero reduction in $`\ell`$.
If it were an axis normal, (S2) would give $`\eta=N_{E/F}x\in K`$,
and
```math
 \delta^2 N_{E/F}(y)\in\mathcal O_F\cap K=\mathcal O_K.
```
Reduction modulo $`p`$ therefore puts $`N_{E/F}(y)`$ in
$`\bar K`$. The absolute norm $`Q_{\mathbb Q}(x)`$ is in
$`\mathbb Z_p`$ by local self-duality, hence
$`Q_{\mathbb Q}(y)=p^2Q_{\mathbb Q}(x)\equiv0\pmod p`$.
Thus $`y\bmod p`$ belongs to $`Y_K`$, contrary to safety.
No local-unit condition on the principal index is needed.
Since $`N_{E/F}(\alpha)=1`$, multiplication by $`C`$ preserves
$`Y_K`$ and therefore the safe lines.

Use the same input on the genus lattices $`L_\ell`$; their finite
discriminant modules identify canonically with that of $`L`$ away
from $`p`$, and have no $`p`$-part. Induce all the inputs to the
single even lattice $`\Lambda_0=pL`$, and form
```math
 f_{\mathrm{safe}}
    =N\,\mathop{\mathrm{ind}}_{L}^{pL}f
       -\sum_{\ell\in\mathcal S}\mathop{\mathrm{ind}}_{L_\ell}^{pL}f.
 \tag{S5}
```
[Isotropic-sublattice induction](hecke-axis-collar.md#trace-splitting-removes-the-relative-cusp-obstruction)
preserves integral Fourier
coefficients and the zero-component constant term. Thus (S5) is a
weakly holomorphic absolute input with integral principal part and
zero-component constant term zero. Its Borcherds product has weight
zero.

The input is invariant under the arithmetic group
$`\Gamma_C=\langle\Gamma(p),C\rangle`$: the first factor fixes each
neighbor, and the second permutes them. The product character is
unitary. It has finite order here by the classical finite-abelianization
theorem for higher-rank arithmetic lattices: $`SO(2d-2,2)`$ has real
rank two and $`d\ge3`$. See [Bruinier, Remark 3.19, printed p. 83](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/c-master.pdf),
citing Margulis, Proposition 6.19; intersecting with the discriminant
kernel only changes the group by finite index. This argument does
not assume rational Witt index two. Clear the character by taking
a power of the section. This gives a meromorphic
function on the Type-IV quotient by $`\Gamma_C`$, whose restriction
to $`\mathcal D_0`$ is nonzero and $`C`$-periodic.

For each old axis normal $`x\in L^\vee`$, the canonical away-from-$`p`$
identification gives the same discriminant label in every neighbor
dual that contains it. Its divisor coefficient is therefore the
original nonnegative coefficient multiplied by
```math
 N-|\{\ell\in\mathcal S:x\in L_\ell^\vee\}|\ge0.
```
There are no new axis normals. For $`x=1`$ the multiplier is strictly
positive, since some selected line is not orthogonal to $`1`$;
local self-duality gives $`1\notin L_\ell^\vee`$ for that line.
Therefore the restriction has a positive zero at the balanced point
and no axis poles. It is nonconstant and invariant under the original
$`C`$, whose translation length is $`\log M(P)`$; no power of $`C`$
is used.

## An explicit pole collar on the invariant disc

Every negative divisor contribution comes from a new
$`x\in L_\ell^\vee\setminus L^\vee`$, with
$`0<Q_{\mathbb Q}(x)=m\le d`$.
If its special divisor meets $`\mathcal D_0`$, put
$`\zeta=\sigma(\eta)`$, $`\eta=N_{E/F}x`$. By (S1),
```math
 \mathop{\mathrm{Re}}\zeta>0,\qquad
 \sinh\rho=\frac{|\mathop{\mathrm{Im}}\zeta|}
                 {\mathop{\mathrm{Re}}\zeta},
 \tag{S6}
```
where $`\rho`$ is the hyperbolic distance of that point from the axis.
All other trace conjugates $`\eta_j`$ are positive, and
```math
 2\mathop{\mathrm{Re}}\zeta+\sum_j\eta_j=m.
```
Thus $`\eta_j<m`$ and
$`|\zeta|\le(m/2)\cosh\rho`$.

Here $`\eta`$ is nonreal, since an on-axis new normal was excluded.
The proper-subfield observation above shows that $`\eta`$ generates
$`F`$. Also $`p^2\delta^2\eta\in\mathcal O_F`$, because
$`p\delta x\in L`$.
Its degree-$`d`$ polynomial discriminant is therefore a nonzero
integer. With $`D=d(d-1)/2`$, separate the pair
$`\zeta,\bar\zeta`$ and bound every other conjugate difference by
$`2m\cosh\rho`$. This gives
```math
 1\le(p\delta)^{4D}(m\sinh\rho)^2
                  (2m\cosh\rho)^{2(D-1)},
```
or
```math
 \sinh\rho\,\cosh(\rho)^{D-1}
       \ge\frac{2}{(2p^2\delta^2m)^D}. \tag{S7}
```
If $`\rho<1`$, use $`\sinh\rho<2\rho`$, $`\cosh\rho<2`$;
if $`\rho\ge1`$, the following bound is automatic. In either case
```math
 \rho>\frac{2}{(4p^2\delta^2d)^D}=\rho_0. \tag{S8}
```
This is a pole-free hyperbolic collar for the restricted meromorphic
function, not a claim about ambient Type-IV distance.

If instead one uses the earlier positive input supported only on
integral normals, the same proof removes $`\delta`$ from the collar
but replaces the explicit depth $`d`$ by that input's uncontrolled
principal depth. The all-components construction above has explicit
depth and retains the dual denominator.

## The quantitative growth target on the disc

Let $`\Phi`$ denote the restricted function after clearing its
character, let $`\ell=\log M(P)`$, and put
```math
 g(z)=\Phi(ie^z),\qquad a_0=\arctan(\sinh\rho_0).
```
Then $`g`$ is $`\ell`$-periodic and holomorphic on
$`|\mathop{\mathrm{Im}}z|<a_0`$, since the intrinsic distance from
$`ie^{x+iy}`$ to the axis satisfies $`\sinh\rho=|\tan y|`$.
Let $`\nu>0`$ be its zero order at the balanced point $`z=0`$,
and define the finite logarithmic mean
```math
 m(y)=\frac1\ell\int_0^\ell\log|g(x+iy)|\,dx.
```
Periodic Poincaré–Lelong, or the one-variable argument principle
integrated in $`y`$, gives for every $`0<a<a_0`$
```math
 m(a)+m(-a)-2m(0)
 =\frac{2\pi}{\ell}\sum_{|y_j|\lt a}\nu_j(a-|y_j|)
 \ge\frac{2\pi\nu a}{\ell}. \tag{S9}
```
Here one representative of each zero $`x_j+iy_j`$ in a period cell
is counted with its multiplicity. Indeed the periodic horizontal
boundary terms cancel, so distributionally
$`m''=(2\pi/\ell)\sum_j\nu_j\delta_{y_j}`$; integrating against
$`a-|y|`$ proves the identity. Logarithmic singularities on a
horizontal line are integrable.

Dividing the mean difference by $`\nu`$ removes multiplication of
$`\Phi`$ by a nonzero constant and the section power used to clear
the character. A uniform upper bound for this normalized difference
divided by $`a`$ would control the length. No such arithmetic growth
bound is proved here. The construction does not make the invariant
disc an arithmetic closed curve, supply a relative Hilbert modular
interpretation, or establish a uniform Mahler gap.


## Normalizing the neighboring Green differences

For this estimate choose $`\mathcal S`$ to contain every safe
isotropic line. Let $`N=|\mathcal S|`$ and let $`c_d`$ be the
coefficient of $`q^{-d}\mathbf e_0`$ in the positive input $`f`$.
The zero vector of the positive lattice is its only norm-zero vector,
so

```math
c_d=2|O(L^\vee/L)|.
```

Write $`\mathcal Z_p`$ for the nonzero trace-isotropic cone and
$`\mathcal O_p`$ for its part outside $`1^\perp`$. The saved count
implies $`|Y_K|\le5|\mathcal O_p|/6`$. The cone formulas also give

```math
|\mathcal O_p|\ge\frac45\frac{24}{25}p^{2d-1},
\qquad
|\mathcal Z_p|\le\frac{26}{25}p^{2d-1},
\qquad
\frac{|\mathcal O_p|}{|\mathcal Z_p|}\ge\frac{48}{65}>\frac23.
```

After dividing vector counts by $`p-1`$, at least a ninth of all
isotropic lines are both safe and not orthogonal to $`1`$. Since
$`N`$ is at most the number of all isotropic lines, at least $`N/9`$
selected neighbors omit that normal. No negative divisor contribution
meets the axis. Thus the balanced zero order $`\nu_0`$ before
character clearing satisfies

```math
\nu_0\ge\frac{c_dN}{9}. \tag{G1}
```

Put $`u=f/c_d`$. This is an analytic normalization; the normalized
input need not be integral. It is exactly the average of the theta
quotients over the finite discriminant automorphism group. For
$`J=L`$ or one selected neighbor, let $`\mathcal G_J(Z)`$ be the
regularized Borcherds theta lift of $`u`$ on $`J`$, using the common
finite Weil-module identification, and put

```math
\mathcal D_\ell(Z)=\mathcal G_{L_\ell}(Z)-\mathcal G_L(Z).
```

The induction identity for theta contraction realizes all these
lifts on $`pL`$. In [Borcherds, Theorem 13.3 and its proof, printed
pp. 47–49](https://math.berkeley.edu/~reb/papers/aut/aut.pdf), the
regularized lift is $`-4\log|\Psi|`$ plus a metric term proportional
to the zero-component constant coefficient. That coefficient vanishes
for the signed input. Write $`\Psi_{\mathrm{safe}}`$ for its product
before character clearing. Linearity then gives, up to an additive
constant,

```math
\log|\Psi_{\mathrm{safe}}(Z)|
 =\frac{c_d}{4}\sum_{\ell\in\mathcal S}\mathcal D_\ell(Z). \tag{G2}
```

In particular the subtraction cancels the common metric and weight
term before any estimate. It also cancels the zero-vector contribution
to the theta kernel. This identity does not compare independently
normalized arithmetic CM values.

Write $`\ell_0=\log M(P)`$ here to distinguish the translation length
from a neighbor line. For a real-valued function $`H`$ on the disc,
define

```math
\mathcal J_a(H)=\frac1{\ell_0}\int_0^{\ell_0}
\left(H(ie^{x+ia})+H(ie^{x-ia})-2H(ie^x)\right)\,dx.
```

The line integrals of the lifts exist: their restricted singularities
are logarithmic, and no rational special divisor contains the disc.
For $`0<a<a_0`$, equations (S9), (G1) and (G2) give

```math
\begin{aligned}
\frac{2\pi a}{\ell_0}
&\le\frac{\mathcal J_a(\log|\Psi_{\mathrm{safe}}|)}{\nu_0}
\\ &=\frac{c_d}{4\nu_0}
       \sum_{\ell\in\mathcal S}\mathcal J_a(\mathcal D_\ell)
\\ &\le\frac94\frac1N\sum_{\ell\in\mathcal S}
       |\mathcal J_a(\mathcal D_\ell)|.
\end{aligned} \tag{G3}
```

Taking the section power that clears the character multiplies the
logarithm and zero order by the same number, so these normalized
inequalities are unchanged. Individual neighbor differences need
not be $`C`$-periodic; their sum is, which is what (S9) uses.
The numbers of safe neighbors and discriminant automorphisms have
therefore canceled as multiplicative losses. Degree and dual-lattice
dependence remain in the difference functional. A uniform upper bound
on the final averaged quantity divided by $`a`$ is still unproved.
A raw theta supremum bound does not itself estimate this regularized
functional or justify exchanging its integrals and singular limits.

The pairwise subtraction is essential to this target. Already the
zero vector of $`A`$ contributes to the constant coefficient of $`u`$
at least

```math
[q^d]\prod_{j\ge1}(1-q^j)^{-24d}
 \ge\binom{25d-1}{d}\ge24^d.
```

Bounding the individual lifts separately by their weights would lose
this common term's cancellation. This coefficient estimate neither
bounds the actual balanced zero order from above nor rules out a
bound using the structured neighbor difference.


## The signed cusp kernel and the complete divisor collar

Continue with the notation and hypotheses above, in the
one-expanding-quartet stratum. Put
$`\ell_0=\log M(P)`$, let $`\mathcal S`$ be the complete safe-neighbor
set, and write
```math
 \overline{\mathcal D}
 =\frac1N\sum_{\ell\in\mathcal S}
   (\mathcal G_{L_\ell}-\mathcal G_L),\qquad u=f/c_d.
```
Every subtraction below is performed before an estimate. The input
has weight $`2-d`$; its signed Borcherds product has weight zero.

### 1. An exact cutoff formula

Write $`u_\mu(\tau)=\sum_n b_\mu(n)e^{2\pi i n\tau}`$.
These coefficients are nonnegative, with $`b_\mu(n)=0`$ for
$`n<-d`$. For a negative two-plane $`Z`$ in the original lattice
and a rational vector $`x`$, put
```math
 R_Z(x)=-Q(x_Z)\ge0,\qquad
 \beta_1(t)=\int_1^\infty e^{-tv}\,\frac{dv}{v}.
```
Thus $`\beta_1(t)=E_1(t)`$ and
$`\beta_1(t)=-\log t-\gamma+O(t)`$ at zero.

Let $`\mathcal F_{\le1}`$ be the part of the standard modular
fundamental domain with imaginary part at most one, and set
```math
 \mathcal H_J(Z)=\int_{\mathcal F_{\le1}}
     \langle u(\tau),\overline{\Theta_{J^-}(\tau,Z)}\rangle
        \frac{da\,dv}{v},\qquad \tau=a+iv.
```
Here the theta function is the unscaled convention in
[Borcherds, Sections 4 and 6; proof of Theorem 6.2, printed pp. 23–24](https://math.berkeley.edu/~reb/papers/aut/aut.pdf).
For signature $`(2,2d-2)`$, its regularized measure is $`da\,dv/v`$.
Integrating the cusp variable $`a`$ over $`[-1/2,1/2]`$ first selects
the coefficient $`b_{\mu(x)}(-Q(x))`$, and its remaining factor is
$`e^{-4\pi v R_Z(x)}`$. The zero-vector term is independent of $`Z`$
and cancels in the neighbor difference.

For $`x`$ in the union of the dual lattices, use the canonical
away-from-$`p`$ identification for $`\mu(x)`$, and put
```math
 \epsilon(x)=\frac1N\#\{\ell:x\in L_\ell^\vee\}
                   -\mathbf1_{L^\vee}(x),\qquad
 a_x=\epsilon(x)b_{\mu(x)}(-Q(x)).
```
If a vector belongs to more than one of these lattices its label and
coefficient agree, as in the saved induction argument. With
$`\overline{\mathcal H}=N^{-1}\sum_\ell
(\mathcal H_{L_\ell}-\mathcal H_L)`$, the exact identity is
```math
 \boxed{\quad
 \overline{\mathcal D}(Z)=\overline{\mathcal H}(Z)
       +\sum_{x\ne0}a_x\,\beta_1(4\pi R_Z(x)).\quad}                 \tag{O1}
```
The sum ranges over the union of dual lattices. In particular it is
not just a sum over principal-part norms: terms with $`Q(x)\le0`$
may also occur. The compact-domain function is real analytic.

Formula (O1) is first an identity away from the divisor and then an
identity of locally integrable functions. To justify the latter,
after the horizontal integration each unsigned lattice tail is a
nonnegative series. Its coefficients grow at most
$`C_\varepsilon e^{2\pi\varepsilon n}`$ for every fixed
$`\varepsilon>0`$, by the convergent Fourier expansion of $`u`$.
For $`Q(x)\le d`$, the majorant
$`Q(x_{Z^\perp})-Q(x_Z)=Q(x)+2R_Z(x)`$ is positive definite.
The resulting Gaussian bound gives locally uniform convergence after
removing the finitely many local divisor terms; these terms have
integrable logarithmic singularities. This also justifies the
horizontal-line means below. No absolute convergence of the raw
cusp integrand before horizontal Fourier cancellation is asserted.

### 2. Unfolding the actual vector orbits

At the exceptional place write $`x=(z_x,w_x)`$ and
```math
 \zeta_x=z_xw_x=U_x+iV_x\ne0,
 \qquad t_x=\log\frac{|z_x|}{|w_x|}.
```
The field embedding makes both coordinates nonzero for $`x\ne0`$.
For the disc coordinate $`ie^{t+iy}`$, direct projection to its
negative two-plane gives
```math
 R_{ie^{t+iy}}(x)
 =\frac{|\zeta_x|\cosh(t-t_x)}{\cos y}
      +V_x\tan y-U_x.                                            \tag{O2}
```
Indeed, for a point $`X+iY`$ of the upper half-plane, the same
expression is
```math
 \frac{|z_x|^2+|w_x|^2(X^2+Y^2)-2V_xX}{2Y}-U_x.
```
Its zero, when $`U_x>0`$, is
$`(V_x+iU_x)/|w_x|^2`$, consistently with the saved normal equation.

Define, for $`|y|<\pi/2`$,
```math
 \begin{aligned}
 I_\zeta(y)
 &=\int_{\mathbb R}
   E_1\!\left(4\pi\left[
       |\zeta|\sec y\cosh t+\Im\zeta\tan y-\Re\zeta\right]\right)dt

 \\ &=2\int_1^\infty
  e^{4\pi v(\Re\zeta-\Im\zeta\tan y)}
     K_0(4\pi v|\zeta|\sec y)\,\frac{dv}{v},
 \end{aligned} \tag{O3}
```
where $`K_0(A)=\int_0^\infty e^{-A\cosh t}\,dt`$.
The second equality follows from this integral definition and
Tonelli. A zero argument at one value of $`t`$ causes an integrable
logarithm, not a divergent integral.

The vector coefficients satisfy $`a_{Cx}=a_x`$, since $`C`$ permutes
the entire selected-neighbor set and preserves the input coefficients.
Also $`\zeta_{Cx}=\zeta_x`$ and $`t_{Cx}=t_x+\ell_0`$.
Thus each actual oriented-vector orbit unfolds exactly:
```math
 \frac1{\ell_0}\int_0^{\ell_0}
   \sum_{j\in\mathbb Z}\beta_1(4\pi R_{ie^{t+iy}}(C^jx))\,dt
 =\frac{I_{\zeta_x}(y)}{\ell_0}.                                \tag{O4}
```
Keep $`x`$ and $`-x`$ as separate orbits. They cannot belong to the
same $`C`$-orbit, since multiplication by $`\alpha^j`$ never equals
$`-1`$. The nonnegative unsigned tails justify this unfolding and
then the signed sum. In particular, (O1) yields the exact formula
```math
 \mathcal J_a(\overline{\mathcal D})
 =\mathcal J_a(\overline{\mathcal H})+
   \frac1{\ell_0}\sum_{[x]\in\langle C\rangle\backslash\{x\ne0\}}
       a_x\bigl(I_{\zeta_x}(a)+I_{\zeta_x}(-a)-2I_{\zeta_x}(0)\bigr).
                                                                    \tag{O5}
```
All common coefficients and lattice multiplicities have already been
subtracted in $`a_x`$. The factor $`1/\ell_0`$ has not disappeared.

### 3. The axis and its arithmetic parameters

For an axis normal, $`\zeta_x=\eta_x>0`$, and safety implies
$`x\in L^\vee`$ and $`a_x\le0`$. There are finitely many such
contributing $`C`$-orbits: their divisor intersections may be moved
to a compact axis segment; there $`R_Z(x)=0`$ and $`0<Q(x)\le d`$
bound the positive majorant. In (O3) their kernels simplify to
```math
 I_\eta(y)=2\int_1^\infty e^{4\pi\eta v}
                  K_0(4\pi\eta v\sec y)\,\frac{dv}{v}.
```
The value is finite at zero and even in $`y`$. Moreover,
```math
 I_\eta(0)-I_\eta(a)=2\pi a+O_\eta(a^2)\qquad(a\downarrow0).     \tag{O6}
```
For example, differentiating the first integral in (O3) for $`a>0`$
gives
```math
 -I_\eta'(a)=\tan a\int_{\mathbb R}
    \frac{\cosh t}{\cosh t-\cos a}
    e^{-4\pi\eta(\cosh t/\cos a-1)}\,dt.
```
Its singular part has limit $`2\pi`$, since
$`\int_{\mathbb R}(\cosh t-\cos a)^{-1}dt
=2(\pi-a)/\sin a`$. Subtracting this explicit singular part leaves
$`O_\eta(a)`$ in the derivative. More explicitly, with
$`A=4\pi\eta`$, the derivative equals
```math
 -I_\eta'(a)=2(\pi-a)+2\tan a\left[
   e^AK_0(A\sec a)-\int_0^A e^tK_0(t\sec a)\,dt\right].
```
The bracket stays bounded as $`a\downarrow0`$; the logarithmic
singularity of $`K_0`$ at zero is integrable. This proves (O6),
including its coefficient without an unoriented-vector convention.

The arithmetic dependence is explicit. Let $`k=[K:\mathbb Q]`$,
$`e=d/k`$, and $`m=Q(x)`$. The axis norm belongs to $`K`$, is
totally positive, and $`\delta^2\eta_x\in\mathcal O_K`$. Hence
```math
 \delta^{-2k}(e/m)^{k-1}\le\eta_x\le m/e,
 \qquad
 \delta^{-2k}k^{1-k}\le\eta_x\le k.                             \tag{O7}
```
Here the first inequality follows by taking the nonzero integer norm
of $`\delta^2\eta_x`$, and bounding every other conjugate by
$`m/e`$; the second uses $`m\le d`$. No neighbor denominator $`p`$
is needed for these old axis vectors.

One elementary one-sided bound, useful only as a component estimate,
is
```math
 0\le I_\eta(0)-I_\eta(a)
 \le2\pi a+2\bigl(2+2k\log\delta+(k-1)\log k\bigr)a^2,
 \qquad0\lt a\le\pi/4.                                            \tag{O8}
```
Indeed the derivative formula gives
$`-I_\eta'(a)\le2(\pi-a)+2\tan a\,e^AK_0(A)`$,
where $`A=4\pi\eta`$. Splitting the defining $`K_0`$ integral at
$`\log4`$ gives $`e^AK_0(A)\le2+\log^+(1/A)`$.
Now use $`-\log\cos a\le a^2`$ and (O7).

### 4. The collar contains the whole divisor only on the axis

The discriminant argument in the saved proof applies to every
contributing old or new dual divisor normal, regardless of its
coefficient's sign. Every such normal lies in $`(p\delta)^{-1}\mathcal O_E`$ and
has $`0<Q(x)\le d`$. If its divisor meets the disc off the axis,
its primary norm is nonreal, generates $`F`$, and the same integral
discriminant bound gives distance greater than
```math
 \rho_0=\frac{2}{(4p^2\delta^2d)^{\binom d2}}.
```
Thus all divisor intersections in $`|\Im z|<a_0`$,
$`a_0=\arctan(\sinh\rho_0)`$, are the positive axis zeros.
Let $`\nu_\Sigma`$ be their total order in one period, before
character clearing. If
$`A_{\rm ax}=\sum_{[x]\text{ axis}}(-a_x)`$, using oriented orbits
as in (O4), then
```math
 \nu_\Sigma=\frac{c_dN}{2}A_{\rm ax},
 \qquad
 \mathcal J_a(\log|\Psi_{\rm safe}|)
      =\frac{2\pi\nu_\Sigma a}{\ell_0}
       \quad(0\lt a\lt a_0).                                         \tag{O9}
```
The first identity is the Borcherds divisor multiplicity, or follows
from $`E_1(4\pi R)\sim-2\log\mathop{\mathrm{dist}}`$ and (G2).
The second is the already proved distributional Jensen identity,
now with no off-axis divisor terms. Character-clearing powers scale
both sides equally and do not replace $`C`$.

Consequently the off-axis orbit sum and compact-domain term in (O5)
cancel exactly the nonlinear remainder of the axis sum on this
strip. In particular (O8) is not a separate global-growth bound.
The signed orbit formula exposes the remaining arithmetic parameters
and the universal axis singularity, but does not bound the normalized
whole functional independently of $`d,\delta`$ or $`\ell_0`$.
No Mahler gap or arithmetic closedness of the disc is inferred.

## The full-neighbor Hecke identity and the unsafe correction

This continuation applies the classical Weil Hecke operator and
Borcherds lift to the full neighbor sum. It expresses the safe
Green average as a centered Hecke lift minus one collective unsafe
correction, retaining cancellation before estimates. The identity
and its coefficient/depth cost do not supply a uniform growth bound.

Use the existing one-complex-quartet model, of lattice rank $`2d`$,
$`d\ge3`$, and choose **all** safe lines. Write $`p`$ for a good prime,
$`p\ge5`$, $`p`$ not dividing $`d`$, the trace-lattice discriminant or its
level. The last condition follows from the existing good odd-prime
condition. Let
```math
 M=L^-,\quad A=M^\vee/M,\quad \kappa=2-d,\quad
 u=f/c_d=\sum_{\mu,n}b_\mu(n)q^n\mathbf e_\mu,
 \qquad c_d=2|O(A)|.
```
The quadratic form on $`A`$ is that of $`M`$, whereas divisor normals
below use the original quadratic form $`Q`$ on $`L`$. Thus their Fourier
index is $`n=-Q(x)`$. The normalized input $`u`$ is rational and
$`O(A)`$-invariant; multiplying it by $`c_d`$ recovers the integral input.
Put
```math
 \chi=\left(\frac{(-1)^d\det L}{p}\right),\qquad
 T=\frac{p^{2d-1}-1}{p-1}+\chi p^{d-1},\qquad
 U=\frac{p^{2d-2}-1}{p-1}.
 \tag{H1}
```
Here $`T`$ is the number of all isotropic lines in $`L/pL`$, hence the
number of all $`p`$-neighbors. Denote their set by $`\mathcal I`$, its safe subset
by $`\mathcal S`$, and its unsafe subset by $`\mathcal B`$; set $`N=|\mathcal S|`$ and $`B_0=|\mathcal B|`$, so
$`T=N+B_0`$.

For a genus lattice $`J`$, let $`\Phi_J(Z,v)`$ be the regularized lift with
the conventions of the existing Green section. Discriminant modules
are identified by their canonical away-$`p`$ identification. Write
```math
 D_\ell(Z)=\Phi_{L_\ell}(Z,u)-\Phi_L(Z,u).
```
The result is
```math
 \frac1N\sum_{\ell\in\mathcal S}D_\ell
 =\frac{p^{2d-2}}N\Phi_L\bigl(Z,(H_p-\lambda_0)u\bigr)
   -\frac1N\sum_{\ell\in\mathcal B}D_\ell+\text{constant},
 \tag{H2}
```
where $`H_p`$ is precisely the Bruinier--Stein operator
$`T(\mathop{\mathrm{diag}}(p^2,1),p)`$, and
```math
 \lambda_0=1+\chi(p-1)p^{-d}+p^{2-2d}.
 \tag{H3}
```
The constant is independent of $`Z`$. In particular every Jensen
difference in the existing note annihilates it. This is an identity
of regularized lifts; no pointwise identity of raw, unregularized
theta kernels is asserted.

### The Gauss factor and the exact Hecke convention

[Bruinier--Stein, Definition 4.1 and Proposition 4.3, printed
pp. 10--11](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/weil5.pdf)
give the coefficient formula for this double coset. Their Section 4.3,
printed p. 19, explicitly distinguishes it from the sum over all
integral matrices of determinant $`p^2`$. The definition is a finite
sum of slash operators, so it preserves weak holomorphy as well as
holomorphy, and the same Fourier calculation applies to the present
inputs with poles at the cusp.

The Gauss quotient in their formula equals the sign $`\chi`$ in (H1).
Here is a direct check using the Milgram normalization recalled in
their Section 2. The discriminant form of the scaled lattice $`M(p)`$
is $`M^\vee/pM`$, with quadratic form $`Q_M/p`$. As $`p`$ is prime to the
discriminant it is the orthogonal sum
```math
 (M/pM,Q_M/p)\ \perp\ (pM^\vee/pM,Q_M/p).
```
The second summand identifies with $`(A,pQ_M)`$. Orthogonality follows
from $`B_M(x,py)/p=B_M(x,y)`$ being integral. Diagonal finite-field
quadratic Gauss sums give $`\chi p^d`$ for the first summand. Milgram's
formula for $`M(p)`$ and $`M`$, which have the same signature, therefore
gives
```math
 \chi p^d g_p(A)=p^d g(A),\qquad g(A)/g_p(A)=\chi.
```
Changing $`L`$ to $`L^-`$ does not change its determinant in even rank.
Consequently the exact coefficient formula at weight $`2-d`$ is
```math
 (H_pu)_\mu(n)
 =b_{p\mu}(p^2n)
  +\chi p^{-d}\bigl(p\mathbf1_{p\mid n}-1\bigr)b_\mu(n)
  +p^{2-2d}b_{p^{-1}\mu}(n/p^2).
 \tag{H4}
```
All indices lie in $`\mathbb Z+Q_M(\mu)`$ and have denominator prime to $`p`$.
The notation $`p\mid n`$ means $`n`$ belongs to $`p\mathbb Z_p`$; the last term is
zero unless $`n`$ belongs to $`p^2\mathbb Z_p`$. Multiplication by $`p`$ is a
permutation of $`A`$.

### Incidence and proportional-normal multiplicities

Use the explicit local neighbor construction in
[Voight, Proposition 3.13 and Corollary 3.15, printed
pp. 5--6](https://jvoight.github.io/articles/kneser-033024.pdf).
For an old vector $`x\in L^\vee`$, membership in a neighbor dual is
equivalent locally at $`p`$ to its reduction being orthogonal to that
neighbor's isotropic line. Away from $`p`$ the dual lattices agree.
If $`x`$ is zero modulo $`p`$, every neighbor contains it. Otherwise the
number of neighbors containing $`x`$ is
```math
 U+\chi p^{d-1}\mathbf1_{p\mid Q(x)}.
```
Indeed a nonisotropic vector has a nondegenerate odd-dimensional
orthogonal complement, with $`p^{2d-2}`$ zeroes. For a nonzero
isotropic vector the complement has a one-dimensional radical and
a quotient of dimension $`2d-2`$ with the same split sign $`\chi`$.
The resulting zero count is
$`p^{2d-2}+\chi(p-1)p^{d-1}`$. Subtracting zero and dividing by $`p-1`$
gives the two cases. Thus the complete old-vector incidence is
```math
 r(x)=U+\chi p^{d-1}\mathbf1_{p\mid Q(x)}
          +p^{2d-2}\mathbf1_{x\in pL^\vee}.
 \tag{H5}
```
The last coefficient follows from
$`T-U-\chi p^{d-1}=p^{2d-2}`$.

A new vector $`x\notin L^\vee`$ belongs to at most one neighbor dual.
It belongs to one exactly when
```math
 y=px\in L^\vee\setminus pL^\vee,
 \qquad Q(y)\in p^2\mathbb Z_p.
 \tag{H6}
```
Its neighbor line is $`\mathbb F_p y`$. For sufficiency, $`y`$ itself is an
isotropic lift modulo $`p^2`$, and the local formula constructs the
unique neighbor containing $`y/p`$. Its discriminant label is
$`p^{-1}\mu_y`$ under the away-$`p`$ identification.

The Borcherds divisor convention may be written as
```math
 \mathop{\mathrm{Div}}_J(v)
 =\frac12\sum_{\substack{x\in J^\vee\\Q(x)>0}}
       v_{\mu_x}(-Q(x))[x^\perp].
 \tag{H7}
```
Both orientations occur in this sum; the factor $`1/2`$ removes that
duplication. Distinct positive multiples still contribute their
respective coefficients to the same hyperplane. Formula (H7) is
the positive-norm convention for $`L`$, equivalent to
[Borcherds, Theorem 13.3(2), printed
pp. 47--48](https://math.berkeley.edu/~reb/papers/aut/aut.pdf).

In summing all neighbor divisors, use (H5) for the old normals.
For the new normals use (H6), replace $`y/p`$ by $`y`$ on the same
hyperplane, and first sum over **all** $`y`$ with $`p^2\mid Q(y)`$.
The terms $`y=pz`$ that must be removed give exactly one copy of the
old divisor. Meanwhile the final term of (H5), after writing $`x=pz`$,
gives the coefficient $`p^{2d-2}b_{p\mu}(p^2n)`$. This proves
```math
 \sum_{\ell\in\mathcal I}\mathop{\mathrm{Div}}_{L_\ell}(u)
 =\mathop{\mathrm{Div}}_L(g),
 \qquad
 g=p^{2d-2}H_pu+(U-1+\chi p^{d-2})u.
 \tag{H8}
```
Explicitly the regrouped coefficient is
```math
 p^{2d-2}b_{p\mu}(p^2n)
 +\bigl(U-1+\chi p^{d-1}\mathbf1_{p\mid n}\bigr)b_\mu(n)
 +b_{p^{-1}\mu}(n/p^2),
```
which equals (H8) by (H4). This computation includes every
proportional-vector multiplicity; it does not identify primitive
and raw divisors.

At $`(\mu,n)=(0,0)`$, formula (H4) gives
$`(H_pu)_0(0)=\lambda_0b_0(0)`$. Hence
```math
 g_0(0)=T b_0(0),\qquad
 g-Tu=p^{2d-2}(H_p-\lambda_0)u.
 \tag{H9}
```
In particular the latter input has zero constant coefficient in its
zero component. All coefficients of $`c_dg`$ are integral by the
explicit regrouped formula.

### From divisors to regularized lifts on a common level

Induce the inputs in (H8) to the common lattice $`pL`$. After
multiplication by $`c_d`$, the difference
```math
 \sum_{\ell\in\mathcal I}\mathop{\mathrm{ind}}_{L_\ell}^{pL}u
       -\mathop{\mathrm{ind}}_{L}^{pL}g
```
has integral Fourier coefficients at nonpositive indices, zero constant
coefficient in the zero component, and zero Borcherds divisor.
Take a common arithmetic subgroup acting trivially on the
discriminant module of $`pL`$. It preserves every overlattice used
here and their induced inputs. The product of this difference has
weight zero. Its character has finite order: the real orthogonal
group has no rank-one simple factor, and its arithmetic subgroups
have finite abelianization; see
[Bruinier, Remark 3.19, printed p. 83](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/c-master.pdf).
Clear this character by taking a power of the product.

There is no boundary ambiguity in concluding that it is constant.
Its interior divisor is empty, and the lattice has rank $`2d\ge6`$.
Borcherds Theorem 13.3(4), printed p. 48, therefore makes it a
holomorphic automorphic form, including at the cusps. A weight-zero
form with trivial character is a holomorphic function on the
projective Baily--Borel compactification, and is constant on each
connected component. This uses the classical compactification
theorem of
[Baily--Borel](https://annals.math.princeton.edu/1966/84-3/p11).
Equivalently, its rational function on that normal projective
variety has no codimension-one divisor; the orthogonal boundary
has dimension at most one while the variety has dimension
$`2d-2\ge4`$.

The induction identity for theta lifts, linearity, and Borcherds
Theorem 13.3(3) now give
```math
 \sum_{\ell\in\mathcal I}\Phi_{L_\ell}(Z,u)
       =\Phi_L(Z,g)+\text{constant}.
 \tag{H10}
```
The metric terms agree because of (H9). The constant may depend
on the lattices and normalization, but not on $`Z`$. The equality
holds off the divisors and therefore also as locally integrable
distributions. Subtract $`T\Phi_L(Z,u)`$ and separate safe and unsafe
lines to obtain (H2).

No power of $`C`$ is taken. The common level is used to prove a
functional identity on the original symmetric domain. The full,
safe and unsafe sums are each $`C`$-invariant because $`C`$ permutes
their neighbor sets and $`u`$ is discriminant-invariant. Formula
(H4) shows that $`H_p`$ commutes with discriminant automorphisms, so
the centered lift on the right retains the same invariance. Taking
a power to clear a product character does not alter the original
translation length.

### Safe correction and the actual Hecke cost

The existing unsafe-cone estimate gives
```math
 B_0\le\frac{2^d p^{d+k-1}}{p-1},\qquad
 \frac{B_0}{T}\le\frac{p}{p-1}2^d p^{k-d}\le\frac45.
 \tag{H11}
```
Here $`T\ge p^{2d-2}`$, $`k\le\lfloor d/2\rfloor`$, and $`d\ge3`$.
For the last bound split even and odd degrees: if $`d=2h`$, then
$`h\ge2`$ and the bound is at most
$`\frac p{p-1}(4/p)^h\le4/5`$; if $`d=2h+1`$, it is at most
$`\frac2{p-1}(4/p)^h\le2/5`$.
Thus $`T/N\le5`$ and $`p^{2d-2}/N\le5`$. The unsafe correction is
small in counting proportion when $`2^d p^{k-d}`$ is small; this
alone does not bound its singular Green contribution.

Let $`\mathcal J_a`$ be the horizontal Jensen-difference functional from the
existing note, with $`0<a<a_0`$. The equality (H2) remains signed
after applying $`\mathcal J_a`$. Only then taking absolute values, and using
the forced balanced-zero estimate $`\nu_0\ge c_dN/9`$, gives
```math
 \frac{2\pi a}{\ell_0}
 \le\frac94\left[
   \frac{p^{2d-2}}N
      \left|\mathcal J_a\Phi_L\bigl((H_p-\lambda_0)u\bigr)\right|
   +\frac1N\left|\sum_{\ell\in\mathcal B}\mathcal J_aD_\ell\right|
 \right].
 \tag{H12}
```
The last sum is zero when there are no unsafe lines. Cancellation
inside the unsafe average has also been retained. This does not
replace the signed identity by estimates for individual raw theta
kernels. Neither summand is claimed uniformly bounded.

The coefficient cost can be stated independently of any analytic
estimate. Put $`r=p^{1-d}`$. Centering (H4) gives
```math
 ((H_p-\lambda_0)u)_\mu(n)
 =b_{p\mu}(p^2n)+r^2 b_{p^{-1}\mu}(n/p^2)
  -\bigl(1+r^2+\chi r\mathbf1_{p\nmid n}\bigr)b_\mu(n).
 \tag{H13}
```
For the finite principal coefficient mass
```math
 \mathfrak b(u)=\sum_{\mu\in A}\sum_{n<0}|b_\mu(n)|,
```
the first term selects a subset of the old coefficients, the second
injectively reindexes them, and the diagonal factor has absolute
value at most $`1+r+r^2`$. Consequently
```math
 \mathfrak b((H_p-\lambda_0)u)
       \le(2+r+2r^2)\mathfrak b(u).
 \tag{H14}
```
The principal depth, however, increases from $`d`$ to **exactly**
$`p^2d`$: its coefficient at $`q^{-p^2d}\mathbf e_0`$ is $`r^2`$, since
$`b_0(-d)=1`$. Initial coefficient mass, the larger principal norms,
the dual denominator and the unsafe Green correction remain in
the quantitative problem. Here $`\lambda_0`$ was obtained from the
action on the zero constant coefficient; no eigenform or
spectral-gap property of $`u`$ is being assumed.

## A conjugation prime and the exact unsafe correction

Retain the one-complex-quartet model and the full-neighbor identity
(H1)--(H14). The following classical Frobenius choice
gives an exact unsafe count in that identity. It also shows that the
centered Hecke input has the same available divisor collar despite its
larger principal depth. No bound on the chosen prime or on either Green
term is asserted.

Write $`E=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$,
$`[F:\mathbb Q]=d\ge3`$, and $`K=F\cap\mathbb R`$ in the primary
embedding. Put $`k=[K:\mathbb Q]`$ and $`e=[F:K]=d/k\ge2`$.
The field $`F`$ has signature $`(d-2,1)`$, $`K`$ is totally real, and
$`E`$ is totally imaginary. Let $`\Omega`$ be the Galois closure of
$`E/\mathbb Q`$ inside $`\mathbb C`$, and let $`c`$ be complex
conjugation in $`\mathop{\mathrm{Gal}}(\Omega/\mathbb Q)`$.

Let $`N_A`$ be the level of the finite quadratic module $`A=L^\vee/L`$,
and choose a good prime $`p\ge5`$, $`p\nmid d`$, whose Frobenius in
$`\Omega\mathbb Q(\zeta_{N_A})/\mathbb Q`$ is conjugate to actual
complex conjugation. Its restriction to $`\Omega`$ has the class of
$`c`$, while its cyclotomic restriction gives $`p\equiv-1\pmod{N_A}`$.
The two conditions are compatible because they come from one element
of the compositum Galois group. Such primes exist after excluding every
required finite bad set, by Chebotarev. Only this
qualitative consequence is used; see
[Milne, *Algebraic Number Theory*, version 3.08, Section 8 and Theorem 8.31](https://www.jmilne.org/math/CourseNotes/ANT.pdf).
The Frobenius action on embeddings also gives the following compatible
residue algebra descriptions:
```math
 \mathcal O_K/p\mathcal O_K\simeq\mathbb F_p^k,\qquad
 \mathcal O_F/p\mathcal O_F\simeq
       \mathbb F_p^{d-2}\times\mathbb F_{p^2},
 \qquad
 \mathcal O_E/p\mathcal O_E\simeq\mathbb F_{p^2}^{d}.
 \tag{C1}
```
The inclusions and norm maps in (C1), rather than only the abstract
algebras, matter. Complex conjugation fixes every embedding of the
totally real field $`K`$. It acts on the $`F`$-embeddings by one
transposition and $`d-2`$ fixed points. The transposed pair restricts to
one embedding of $`K`$. Thus one $`K`$-fibre consists of $`e-2`$ copies
of $`\mathbb F_p`$ and one copy of $`\mathbb F_{p^2}`$; each other
$`K`$-fibre consists of $`e`$ copies of $`\mathbb F_p`$.

Above each $`\mathbb F_p`$ factor of $`F`$, the quadratic algebra
$`E/F`$ is inert: conjugation swaps its two embeddings. Above the
exceptional $`\mathbb F_{p^2}`$ factor it is split. Indeed conjugation
has order two and fixes no $`E`$-embedding, so the four embeddings
above that pair form two two-cycles, each mapping bijectively to the
$`F`$-pair. The exceptional relative norm is therefore
$`(z,w)\mapsto zw`$ from
$`\mathbb F_{p^2}\times\mathbb F_{p^2}`$.

### Exact norm-fibre count

Let $`Y_K`$ be the unsafe trace-zero cone already used in (S3), and set
```math
 a_p=(p+1)^e,\qquad
 b_p=(p+1)^{e-2}(p^2-1),\qquad c_p=2p^2-1.
```
For a target $`(t_0,\ldots,t_{k-1})\in\mathbb F_p^k`$ in
$`\mathcal O_K/p\mathcal O_K`$, with the exceptional fibre labelled
$`0`$, the absolute trace of its image in $`F`$ is
```math
 e\sum_{j=0}^{k-1}t_j.
```
Since $`p\nmid d`$, trace zero is equivalent to $`\sum_jt_j=0`$.
The ordinary fibre's number of vectors with the prescribed relative
norm is $`1`$ if its target is zero, and $`a_p`$ otherwise. This follows
from the inert quadratic norm having one zero and $`p+1`$ preimages
of each nonzero element. The exceptional fibre has $`c_p`$ vectors
over zero and $`b_p`$ over a nonzero target: the inert coordinates
vanish over zero, and the split product equation has $`2p^2-1`$
solutions over zero and $`p^2-1`$ over a nonzero element.

Consequently
```math
 |Y_K|=
 \frac{
   (c_p+(p-1)b_p)(1+(p-1)a_p)^{k-1}
    +(p-1)(c_p-b_p)(1-a_p)^{k-1}
 }p,
 \qquad B_0=\frac{|Y_K|-1}{p-1}.
 \tag{C2}
```
To verify (C2), impose $`\sum_jt_j=0`$ by the sum over all additive
characters of $`\mathbb F_p`$. The ordinary fibre's transform is
$`1+(p-1)a_p`$ at the trivial character and $`1-a_p`$ at every
nontrivial character. The exceptional transform is respectively
$`c_p+(p-1)b_p`$ and $`c_p-b_p`$. Their product gives the displayed
formula. Since $`Y_K`$ is a cone under nonzero rational residue
scalars, deleting its zero and dividing by $`p-1`$ counts its
isotropic lines exactly.

In particular,
```math
 \begin{aligned}
 k=1&:\quad B_0=2(p+1),

 \\ k=2&:\quad B_0=2(p+1)+(p-1)(p+1)^{d-1}.
 \end{aligned}
 \tag{C3}
```
For $`K=\mathbb Q`$ the first formula has a direct geometric meaning.
The only scalar target with trace zero is zero, so every inert
coordinate vanishes. The exceptional coordinates satisfy $`zw=0`$.
Thus the unsafe cone is exactly the union of two two-dimensional
$`\mathbb F_p`$-planes meeting only at zero. Their projective lines
give the $`2(p+1)`$ unsafe neighbors, regardless of $`d`$.

For this Frobenius choice the split sign in (H1) is also determined:
```math
 \chi=(-1)^{d-2}.
 \tag{C4}
```
Each of the $`d-2`$ inert quadratic norm planes has sign $`-1`$.
The four-dimensional form $`\mathop{\mathrm{Tr}}_{\mathbb F_{p^2}/\mathbb F_p}(zw)`$
is hyperbolic, of sign $`+1`$, proving (C4) by orthogonal direct sum.

### Consequences for the unchanged Green target

With $`T`$ as in (H1), now using (C4), take $`N=T-B_0`$ with the
exact $`B_0`$ in (C2). Formula (H2) is unchanged. In its Jensen
bound (H12), the unsafe term can be written as
```math
 \frac{B_0}{N}\left|
   \frac1{B_0}\sum_{\ell\in\mathcal B}\mathcal J_aD_\ell
 \right|.
 \tag{C5}
```
For $`K=\mathbb Q`$ this averages only $`2(p+1)`$ differences, and
its explicit counting coefficient satisfies
```math
 \frac{B_0}{N}
 =\frac{2(p+1)}{T-2(p+1)}
 \le\frac{2(p+1)}{p^{2d-2}-2(p+1)}.
 \tag{C6}
```
The denominator on the right is positive for $`p\ge5,d\ge3`$.
For general $`K`$, (C2) replaces the coarse $`2^d`$ fibre bound in
the same correction. No bound on the average inside (C5) follows
from its cardinality, and unsafe axis poles are still allowed.

The centered Hecke term also retains the original divisor collar.
Every contributing divisor normal of that term lies in $`L^\vee`$
and has $`0<Q(x)\le p^2d`$, by (H13)--(H14). The discriminant
calculation (S6)--(S8) with denominator $`\delta`$ and depth $`p^2d`$
therefore gives exactly
```math
 \rho_0=\frac{2}{(4\delta^2p^2d)^{d(d-1)/2}},
```
the same bound as denominator $`p\delta`$ and depth $`d`$ for the
neighbor terms. The same calculation applies to every contributing
off-axis divisor normal in the full unsafe sum. Thus neither term
on the right of (H2) has an off-axis divisor in this strip, although
their separate axis divisors may have both signs. This uses only
their divisor supports, not positivity of the centered input or
arithmetic closedness of the invariant disc.

### Eliminating the entire constant vector

The cyclotomic condition on the prime removes a further part of the
centered cusp kernel. The level $`N_A`$ annihilates $`A`$: polarizing
$`N_AQ_A=0`$ gives $`N_AB_A=0`$, and nondegeneracy of the finite
pairing then gives $`N_A\mu=0`$ for every $`\mu\in A`$.
Consequently multiplication by either $`p`$ or $`p^{-1}`$ on $`A`$
is multiplication by $`-1`$. The averaged theta input is invariant
under $`O(A)`$, in particular $`b_{-\mu}(0)=b_\mu(0)`$.
Formula (H4), evaluated at zero, therefore gives
```math
 (H_pu)_\mu(0)
 =\bigl(1+\chi(p-1)p^{-d}+p^{2-2d}\bigr)b_\mu(0)
 =\lambda_0b_\mu(0),
 \qquad ((H_p-\lambda_0)u)_\mu(0)=0
 \quad(\mu\in A).
 \tag{C7}
```
For components where zero is not an admissible Fourier index the
coefficients in (C7) are already zero. Thus the horizontally integrated
cusp expansion (O1)--(O3) of the centered old-lattice lift has no
$`Q(x)=0`$ terms, including nonzero isotropic vectors with nonzero
discriminant labels. Its negative Fourier terms remain: this is not a
cuspidality assertion and supplies no bound on its Green growth.

The construction preserves $`C`$ and its period $`\log M(P)`$.
Chebotarev supplies the prime but no size bound here. Equations
(C2)--(C7) sharpen the explicit finite correction and constant-term
cancellation in the existing
target; the quantitative Green-growth estimate, and the full Lehmer
conjecture, remain unresolved.

## Review and verification

**Construction review (2026-11-30).** The coordinating reviewer and an
independent mathematical reviewer checked the saved construction through
the logarithmic-mean identity, together with its README summary. Their
reviews passed the invariant-disc geometry,
the trace-zero residue-cone count, the explicit theta input and dual
normal extension, the single induced input, finite character clearing,
and the pole collar and logarithmic-mean identity. The cited local
neighbor and finite-character statements were checked in the primary
author PDFs; the positive-lattice and Borcherds dependencies reuse the
source-checked construction linked above. This is a symbolic written
proof. No numerical test, Lean verification, priority claim, or full
Lehmer resolution is claimed.


**Green-difference continuation review (2026-11-30).** The coordinating
reviewer and the independent mathematical reviewer checked the saved
normalization subsection and README link. Both verified the cone
fractions, the exact leading coefficient and balanced zero bound,
the primary Borcherds $`-4`$ convention, and the signed difference
identity and $`9/4`$ inequality. The reviews included the distinction
between the product before character clearing and its invariant power.
They found no claim of a uniform Green-growth bound. No numerical test
or Lean verification was performed for this symbolic continuation.


**Signed-orbit continuation review (2026-11-30).** The coordinating
reviewer and an independent mathematical reviewer checked the complete
off-file argument, including the appended exact kernel derivative. Both
reviewers then checked the final integrated repository text and README
summary. The reviews passed the primary Borcherds cutoff
convention, horizontal-first convergence, oriented-vector unfolding
and multiplicities, axis arithmetic bounds, complete divisor collar
and exact Jensen identity. The source check included Section 6 of
Borcherds's primary paper. The final wording distinguishes divisor
normals from the nonpositive-norm tail terms. This is a symbolic written
argument; no numerical test, Lean verification, uniform growth bound
or full Lehmer resolution is claimed.

**Full-neighbor continuation review (2026-11-30).** The coordinating
reviewer and an independent mathematical reviewer checked the complete
off-file proof and then the final repository section and README summary.
Both checked the Gauss factor, the exact Bruinier--Stein double-coset
normalization, old/new neighbor incidence, proportional-normal
multiplicities, and the common-level zero-divisor comparison. The source
checks included Bruinier--Stein Proposition 4.3 and Section 4.3 and
Borcherds Theorem 13.3(2)--(4). The reviews also passed the collective
unsafe correction, the $`N,T`$ factors, and the coefficient-mass/depth
tradeoff. The final wording specifies integrality at nonpositive
Fourier indices rather than a sign restriction on their coefficients.
This is a symbolic written argument; no numerical test, Lean
verification, uniform Green bound or full Lehmer resolution is claimed.


**Conjugation-prime continuation review (2026-11-30).** The coordinating
reviewer and an independent mathematical reviewer checked the complete
off-file proof and the final repository section and README summary.
Both checked the compatible Frobenius fibres, the exact additive-character
count, its two specializations, the split sign and the unchanged divisor
collar. Their primary-source checks included Milne, version 3.08,
Section 8 and Theorem 8.31. The final reviews also passed the compatible
cyclotomic prime condition, finite-module annihilation and cancellation
of the entire constant Fourier vector. No prime-size or Green-growth
bound is inferred. This is a symbolic written argument; no numerical
test, Lean verification or full Lehmer resolution is claimed.
