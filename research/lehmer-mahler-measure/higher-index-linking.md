# A positive averaged linking construction for reciprocal units

**Supporting research.** The model, positive input,
neighbor exclusion and averaged linking inequality below apply to
arbitrary noncyclotomic reciprocal irreducible unit polynomials of
degree at least four. The final geometric parameters depend only on
degree. No uniform analytic upper bound, scalar meromorphic function
in higher index, or Lehmer gap is asserted. The Salem scalar
specialization is treated separately in the [rational negative-line construction](rational-negative-line.md).

## Exact index and period

Let $`P\in\mathbb Z[z]`$ be irreducible reciprocal, monic of degree
$`2d\ge4`$, with unit constant coefficient and $`M(P)>1`$. Put
$`E=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$ and
$`\iota(\alpha)=\alpha^{-1}`$. Let $`s`$ count real reciprocal pairs
off the circle, and let $`t`$ count nonreal expanding quartets. Thus
```math
 q=s+2t
```
is the number of roots outside the circle, and
$`Q_E(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}N_{E/F}(x)`$ on
$`\mathcal O_E`$ has signature $`(2d-q,q)`$. A real split place
contributes $`(1,1)`$, a nonreal trace place $`(2,2)`$, and every
compact real trace place $`(2,0)`$.

Choose $`k\in\{1,2,3,4\}`$ with $`q+k\equiv2\pmod4`$, and set
```math
 \widehat L=\mathcal O_E\oplus\mathbb Z^k,
 \quad Q(x,v)=Q_E(x)-\sum_{j=1}^k v_j^2,
 \quad \widehat C=(\alpha,I_k).
 \tag{T1}
```
Write $`q'=q+k`$, $`p'=2d-q`$ and $`n=2d+k`$. This even integral
lattice has signature $`(p',q')`$, and the characteristic polynomial
of $`\widehat C`$ is $`P(z)(z-1)^k`$. In particular its total Mahler
measure remains exactly $`M(P)`$.

Let $`a_i>0`$ be the logarithms of the expanding moduli in the real
pairs, and $`b_j>0`$ those in the complex quartets. Put
```math
 L=\log M(P)=\sum_{i=1}^s a_i+2\sum_{j=1}^t b_j,
 \qquad
 L_2=\left(\sum_i a_i^2+2\sum_j b_j^2\right)^{1/2}.
 \tag{T2}
```
The standard Cartan path of negative planes can be parametrized so
that $`\widehat C\gamma(u)=\gamma(u+L)`$. Its speed in the
Grassmann metric $`\|A\|^2=\mathop{\mathrm{Tr}}(A^*A)`$ on
$`\mathop{\mathrm{Hom}}(Z,Z^\perp)`$ is $`L_2/L`$; its length per period
is $`L_2`$, not generally $`L`$. Here
$`L_2\le L\le\sqrt q\,L_2`$. The added negative directions are
fixed along the whole path.

More concretely, before the reparametrization $`u=Lt`$, a real boost
block has negative line spanned by $`(e^{a_it},-e^{-a_it})`$. A complex
boost block has negative plane
$`\{(z,-e^{-2b_jt}\bar z):z\in\mathbb C\}`$.
Compact signs and rotations preserve these planes, so the original
$`\widehat C`$ shifts $`t`$ by one without changing the parameter.
The balanced vector $`a_0=(1,0)`$ has $`Q(a_0)=d`$ and is orthogonal
to $`\gamma(0)`$. Its translates $`\widehat C^m a_0`$ meet this
Cartan path exactly at $`\gamma(mL)`$. This follows in each boost
block from the displayed orthogonality equations and $`L>0`$.

This does not classify other axis intersections. Any axis normal
has auxiliary coordinate zero and must satisfy a common-time
orthogonality condition in every expanding block. Its relative norm
is totally positive and real at every embedding of $`F`$. When $`F`$
has a complex place, it therefore lies in the maximal totally real
subfield of $`F`$. When $`F`$ is totally real this restriction says
nothing. The auxiliary-coordinate construction below needs neither
case to give a proper norm subfield.

## Positive input and a safe family in every signature

The sign reversal of (T1) has signature $`(q+k,2d-q)`$.
[Raum's Algorithm 2.3](https://arxiv.org/pdf/1212.1834v2) gives a positive
lattice of rank $`14d-6q+k`$ with the same discriminant form.
Adjoining
```math
 d+\frac{3q-k+2}{4}
```
copies of $`E_8`$ gives a positive lattice $`A`$ of rank
$`22d+4-k`$. The exponent is a nonnegative integer by the choice
of $`k`$. Thus
```math
 f=2\sum_{g\in O(\widehat L^\vee/\widehat L)}
       g\left(\frac{\Theta_A}{\Delta^d}\right)
 \tag{T3}
```
has the representation $`\rho_{\widehat L^-}`$, weight
$`2-n/2=2-d-k/2`$, nonnegative integral coefficients, exact principal
depth $`d`$, and positive coefficient $`c_d=2|O(\widehat L^\vee/\widehat L)|`$
at $`q^{-d}\mathbf e_0`$. It is invariant under the original
isometry's discriminant action.

This padding is important for parity. At odd negative index the
Bruinier--Funke convention gives opposite orientations to the cycles
of $`x`$ and $`-x`$, and the modular input has antisymmetric
coefficients. A symmetric zero-component input would then vanish.
Here $`q'\equiv2\pmod4`$ is even, so the two orientations agree and
(T3) has the required central transformation law.

For a good prime $`p\ge5`$ with $`p\nmid d`$, call an isotropic line
in $`\widehat L/p\widehat L`$ safe when its auxiliary projection is
nonzero. This family is $`\widehat C`$-stable. It is nonempty, and
at least half of all isotropic lines are simultaneously safe and
not contained in $`a_0^\perp`$. Here is a uniform finite-field check.
Put $`h=\lfloor(n-2)/2\rfloor`$. The number of isotropic vectors
outside the nondegenerate hyperplane $`a_0^\perp`$ is at least
```math
 (p-1)(p^{n-2}-p^h).
```
The old $`2d`$-dimensional subspace has at most
$`p^{2d-1}+(p-1)p^{d-1}`$ isotropic vectors. The total nonzero
isotropic count is at most $`p^{n-1}+(p-1)p^h-1`$.
Twice the resulting lower bound outside both forbidden subspaces,
minus this total upper bound, is at least
```math
 (p-2)p^{n-2}-3(p-1)p^h
      -2p^{2d-1}-2(p-1)p^{d-1}+1.
 \tag{T4}
```
At the least possible $`n=2d+1`$, this is
$`p^{d-1}((p-4)p^d-5(p-1))+1>0`$ for $`p\ge5,d\ge2`$.
Increasing $`n`$ multiplies the first two terms by at least $`p`$
in their combined lower bound, so positivity persists. Dividing
nonzero vector counts by $`p-1`$ proves the line assertion.

Use the [standard neighbors](rational-negative-line.md#safe-neighbors-and-their-exact-count)
for these safe lines and induce the
signed input
```math
 f_{\rm safe}=N\mathop{\mathrm{ind}}_{\widehat L}f
       -\sum_{\ell\in\mathcal S}\mathop{\mathrm{ind}}_{\widehat L_\ell}f
```
to $`p\widehat L`$. Its zero-component constant coefficient is zero.
Every old cycle coefficient is nonnegative. The coefficient of the
balanced cycle is at least $`c_dN/2`$, since the preceding line count
is at least half the total, hence at least half the safe count.

Every new normal in a safe neighbor dual has a nonzero auxiliary
coordinate in $`(1/(2p))\mathbb Z^k`$. Thus its negative projection
at every point of the Cartan path has squared quadratic norm at
least $`1/(4p^2)`$. For a positive normal of norm $`m`$ and a
negative plane $`Z`$, the Grassmann distance to the cycle $`Z\perp x`$
satisfies
```math
 \mathop{\mathrm{dist}}(Z,D_x)
   =\mathop{\mathrm{arsinh}}\sqrt{\frac{-Q(x_Z)}m}.
 \tag{T5}
```
To verify the normalization, a rank-one boost in the plane spanned
by the positive and negative projections of $`x`$ makes it
orthogonal to the new negative plane; its parameter is the right
side. Conversely every connecting Cartan geodesic has largest boost
parameter at most its length, and negative projection at most
$`\sqrt m\sinh(\text{length})`$, proving the lower bound.
Since $`m\le d`$, no negatively weighted new cycle is within
$`\mathop{\mathrm{arsinh}}(1/(2p\sqrt d))`$ of the axis. In higher
index old positively weighted cycles may still meet this tube away
from the axis; coefficient positivity is not yet intersection
positivity on a transverse chain.

## The classical current and transverse chains

For signature $`(p',q')`$ the domain has dimension $`p'q'`$, and a
positive normal defines a cycle of real codimension $`q'`$.
[Bruinier--Funke, Theorems 6.2(ii) and 7.2](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/theta_rev.pdf)
give a singular $`(q'-1)`$-form $`\Phi(f_{\rm safe},\psi)`$ satisfying
```math
 d[\Phi(f_{\rm safe},\psi)]+\delta_{Z(f_{\rm safe})}=0,
 \tag{T6}
```
because the input is weakly holomorphic and its zero constant
coefficient vanishes. Their cycle orientation convention is on
printed page 6; the current statements are on printed pages 27 and
33--34. Unlike the negative-index-two case, (T6) does not assert a
scalar meromorphic function or logarithmic Jensen formula.

There is a further orientation distinction for the original isometry.
Negative real eigenpairs can make $`\widehat C`$ reverse the orientation
of the negative plane even though $`q'`$ is even. The untwisted formula
on an oriented arithmetic component then cannot silently be placed on
a quotient containing $`\widehat C`$. One must use the negative-plane
orientation local system and correspondingly twisted chains, or work
on the orientation double cover with period $`2L`$. This fixed factor
two is explicit; it does not change the polynomial or replace it by a
claimed equal-measure power. Positive Salem $`\tau`$ has no such issue.

Put $`\varepsilon=1`$ if $`\widehat C`$ preserves the negative-plane
orientation, and $`\varepsilon=2`$ otherwise. Work on the smooth cyclic
quotient by $`\widehat C^\varepsilon`$, with period
$`\mathcal L=\varepsilon L`$. A compact transverse $`q'`$-chain $`W`$
whose boundary avoids the cycles satisfies
```math
 \int_{\partial W}\Phi(f_{\rm safe},\psi)
       =-I(W,Z(f_{\rm safe})).
 \tag{T7}
```
For a transverse chain, excise small balls around its isolated cycle
intersections and apply ordinary Stokes on the remainder. The local
unit-residue statement in Bruinier--Funke's Theorem 7.2 gives the signed
cycle coefficient at each excision boundary, proving (T7) without
pulling back an arbitrary current.
The next construction supplies positive intersections and a well-defined
average of these boundary periods. It uses parametrized, possibly
immersed chains in the cyclic quotient, retaining their multiplicities.

## Positive hyperbolic balls and their averaged boundary periods

Write $`P_+=p'=2d-q\ge2`$. At $`Z=\gamma(t)`$, let $`a`$ be a
positive unit vector in $`Z^\perp`$, using the inner product $`B/2`$.
The space $`\mathbb Ra\oplus Z`$ has signature $`(1,q')`$ and gives
an isometric hyperbolic space $`\mathbb H^{q'}`$ through $`Z`$.
Let $`B_R(t,a)`$ be its closed radius-$`R`$ ball, where
$`0<R<\mathop{\mathrm{arsinh}}(1/(2p\sqrt d))`$. Every point of the ball
is within distance $`R`$ of the axis, so no negatively weighted new
cycle meets it.

For a positive normal $`x=x_++x_-`$ at $`Z`$, its projection to this
hyperbolic space is
$`\langle a,x_+\rangle a+x_-`$. Unless the whole space is contained
in $`D_x`$, the intersection with $`D_x`$ is either empty or one
point. In the latter case its distance from $`Z`$ satisfies
```math
 \tanh\mathop{\mathrm{dist}}
       =\frac{\|x_-\|}{|\langle a,x_+\rangle|}.
 \tag{T8}
```
Orient each hyperbolic ball so that its intersection at its centre
with $`D_a`$ is positive. At any transverse intersection with $`D_x`$,
the normal-coordinate map differs by a nonzero scalar on each of the
$`q'`$ coordinates. Its determinant has that scalar to the even power
$`q'`$, so every such intersection is positive. This is why the even
index is material; nonnegative cycle coefficients by themselves were
not sufficient before this choice of chain.

The boundary periods may be averaged without an absolute Fubini
assertion for the singular differential form. The union of these
balls for $`0\le t\le\mathcal L`$ and all positive unit $`a`$ is
compact. Only finitely many contributing normal vectors meet it:
at an intersection the positive majorant of a vector of norm at
most $`d`$ is bounded, and the majorants over a compact set are
uniformly equivalent. For each fixed $`t`$ and each of these normals,
put $`\beta=|\langle a,x_+/\|x_+\|\rangle|`$ and
$`r=\|x_-\|`$. Boundary incidence requires the sphere level
```math
 \beta^2=\frac{r^2}{\|x_+\|^2\tanh^2R},
```
which has measure zero because $`P_+\ge2`$. A contained ball requires
$`r=0`$ and $`\beta=0`$, again a null sphere set. Thus almost every
ball is transverse with boundary disjoint from the cycles. Ordinary
bounded Fubini for this finite exceptional-set/counting problem
suffices.

Let $`I(t,a)`$ be the nonnegative, weighted intersection count of a
generic ball. It is bounded by the finite sum of coefficients of the
cycles meeting the compact union. Equation (T7) makes its boundary
period exactly $`-I(t,a)`$. These bounded periods are what we average;
we do not interchange singular pointwise form integrals. Cycles or
intersection points that coincide contribute their full multiplicities.

### A lower bound retaining every translated balanced cycle

Let $`\nu_0`$ be a lower bound for the coefficient of each balanced
cycle of $`b_m=\widehat C^{\varepsilon m}a_0`$; (T4) gives
$`\nu_0\ge c_dN/2`$ for the full safe family. These cycles are distinct
upstairs: proportionality would force a nonzero power of $`\alpha`$
to be a rational unit. At $`Z=\gamma(t)`$, put
$`r_m=\|(b_m)_-\|`$ and $`\Delta=t-m\mathcal L`$. The Cartan formulas
give
```math
 r_m\le\sqrt d\sinh|\Delta|,
 \qquad \|(b_m)_+\|^2=d+r_m^2,
 \qquad
 \frac{r_m}{\|(b_m)_+\|}\le\tanh|\Delta|.
```
Indeed every boost rate in the $`L`$-parametrization is at most one;
the real and complex blocks contribute respectively
$`\sinh^2(a_i\Delta/L)`$ and $`2\sinh^2(b_j\Delta/L)`$, whose
coefficients sum to at most $`d`$. Compact rotational factors do not
change these norms.

For a uniformly distributed positive unit $`a`$, its squared scalar
projection onto any fixed positive unit direction has first two
moments $`1/P_+`$ and $`3/(P_+(P_++2))`$. Paley--Zygmund therefore gives
```math
 \Pr\!\left(\beta\ge\frac1{\sqrt{2P_+}}\right)
       \ge\frac{P_++2}{12P_+}\ge\frac1{12}.
 \qquad
 w_R:=\mathop{\mathrm{artanh}}\frac{\tanh R}{\sqrt{2P_+}}.
 \tag{T9}
```
On that cap, (T8) places the $`b_m`$ intersection inside the ball
whenever $`|t-m\mathcal L|<w_R`$. Averaging over the sphere and one
period, and retaining all translates rather than their set-theoretic
quotient, gives
```math
 \begin{aligned}
 \mathbb E_{t,a}I(t,a)
 &\ge\frac{\nu_0}{12\mathcal L}
       \sum_{m\in\mathbb Z}
         \int_0^{\mathcal L}\mathbf1_{|t-m\mathcal L|\lt w_R}\,dt

 \\ &=\frac{\nu_0w_R}{6\varepsilon L}.
 \end{aligned}
 \tag{T10}
```
The sum of window lengths is $`2w_R`$, including when windows overlap
or a ball projects with multiple sheets into the cyclic quotient.

Use $`u=f/c_d`$, and define the signed average of the neighboring
$`(q'-1)`$-form lifts on the common lattice by
```math
 \overline{\mathcal D}_\psi
 =\frac1N\sum_{\ell\in\mathcal S}
   \left(\Phi_{\widehat L_\ell}(u,\psi)
           -\Phi_{\widehat L}(u,\psi)\right),
 \qquad
 \mathcal A_R=\mathbb E_{t,a}
      \int_{\partial B_R(t,a)}\overline{\mathcal D}_\psi.
 \tag{T11}
```
Linearity and common-lattice induction give
$`\Phi(f_{\rm safe},\psi)=-c_dN\overline{\mathcal D}_\psi`$.
Thus the averaged periods in (T11) exist as above, are nonnegative,
and satisfy
```math
 \mathcal A_R
 =\frac{\mathbb E I}{c_dN}
 \ge\frac{\nu_0}{c_dN}\frac{w_R}{6\varepsilon\log M(P)}
 \ge\frac{w_R}{12\varepsilon\log M(P)}.
 \tag{T12}
```
The final inequality uses the good-prime full-family bound (T4).
No absolute values have been inserted into the neighboring difference.
This is a positive averaged linking inequality, not a scalar divisor
identity or a uniform upper bound for the average.

## Degree-only geometric parameters for the full reciprocal case

The local construction and count (B1)--(B5) in the
[ramified-neighbor extension](rational-negative-line.md#ramified-safe-neighbors-and-a-degree-only-salem-collar)
apply without new counting: their local proofs use integrality,
$`Q_E(a_0)=d`$ and the auxiliary coordinate, independently of the real
signature. Choose $`p\mid4d-1`$, and restrict the safe family to isotropic lines
whose auxiliary projection is nonzero and lies in the **first**
auxiliary coordinate line. The other $`k-1`$ auxiliary coordinates
are zero in the residue line. Normalizing the first coordinate to
one identifies this family exactly with $`Q_E(x)=1`$ modulo $`p`$.
It is $`\widehat C`$-stable. The nonradical hyperbolic splitting and
canonical common-dual discriminant identification hold in the full
padded lattice, and every new dual normal still has first auxiliary
coordinate of valuation $`-1`$. Consequently (B5) gives
$`\nu_0\ge c_dN/3`$, and the negative-cycle collar is at least
```math
 \rho_d=\mathop{\mathrm{arsinh}}\frac1{2(4d-1)\sqrt d}.
```
All of (T7)--(T11) continues to apply to this restricted family, with
(T12) replaced by
```math
 \mathcal A_R\ge\frac{w_R}{18\varepsilon\log M(P)}
 \qquad(0\lt R<\rho_d).
 \tag{T13}
```
In particular take $`R=\rho_d/2`$ and
$`z=1/(2(4d-1)\sqrt d)\le1`$. Then
$`\tanh R=z/(\sqrt{1+z^2}+1)\ge z/3`$ and $`P_+\le2d`$, giving
```math
 w_R\ge\frac1{12(4d-1)d}\ge\frac1{48d^2},
 \qquad
 \mathcal A_{\rho_d/2}
       \ge\frac1{1728d^2\log M(P)}.
 \tag{T14}
```
Here the last constant allows the explicit orientation factor
$`\varepsilon\le2`$. Neither an unbounded power of $`C`$, a bounded
relative field degree, nor a reduction to a Salem number has been
used. The remaining task is an analytic upper estimate for this
signed averaged boundary period, with its dimension dependence
controlled strongly enough to imply a gap. The present lower bound
does not supply that estimate.

## Review and verification

**Written review (2026-11-30).** The coordinating reviewer checked the
complete off-file construction and its final repository integration
and README summary. One independent mathematical reviewer checked
(T1)--(T7), including the primary Bruinier--Funke orientation and
current statements, and separately checked the ramified local lattice
and discriminant-label argument used in the final specialization. A
second independent reviewer checked the complete positive-ball and
averaged-linking continuation (T8)--(T14), then compared the final
repository file and README with the reviewed proof. These reviews
passed the exact index, metric/parameter distinction, modular-input
rank and parity, the auxiliary-coordinate collar, positive transverse
intersection signs, null exceptional sets, bounded-period averaging,
translated-cycle multiplicities and all normalization constants. The
final review included the explicit orientation cover, the local-only
use of the ramified construction and the absence of a scalar-product
or uniform analytic upper-bound claim. This is a symbolic written
proof. No numerical test, Lean verification or full Lehmer resolution
is claimed.
