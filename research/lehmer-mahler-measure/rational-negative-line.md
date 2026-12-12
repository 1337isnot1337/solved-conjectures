# A rational negative line gives a Salem divisor collar

**Supporting research.** This is an absolute Borcherds
construction for every Salem polynomial of degree at least four. It
retains the original Salem isometry and its period. A rational auxiliary
coordinate gives an explicit collar independent of the trace-lattice
discriminant. Neither a uniform Green bound nor a Lehmer gap follows.
The [ramified-prime extension](#ramified-safe-neighbors-and-a-degree-only-salem-collar)
removes the prime/discriminant restriction and makes the collar depend
only on degree. The primary neighboring, positive-lattice and Borcherds dependencies are
the ones already checked in the [complex-axis construction](complex-axis-neighbors.md).

## Statement and quadratic-form conventions

Let $`P`$ be the minimal polynomial of a Salem number $`\tau>1`$, of
degree $`2d\ge4`$. Put $`E=\mathbb Q(\tau)`$,
$`F=\mathbb Q(\tau+\tau^{-1})`$, and let $`\iota`$ invert $`\tau`$.
On
```math
 \widetilde L=\mathcal O_E\oplus\mathbb Z,
 \qquad
 Q(x,v)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}N_{E/F}(x)-v^2,
 \qquad
 B((x,v),(y,w))=\mathop{\mathrm{Tr}}_{E/\mathbb Q}(x\iota y)-2vw,
 \tag{R1}
```
we have $`B(a,a)=2Q(a)`$. The lattice is even integral, of signature
$`(2d-1,2)`$, and $`C(x,v)=(\tau x,v)`$ is an integral isometry with
characteristic polynomial $`P(z)(z-1)`$.

For every prime $`p\ge5`$ with
$`p\nmid 2d\det\widetilde L`$, there is a signed weakly holomorphic
input of weight $`3/2-d`$, with integral principal part and zero
constant coefficient in its zero component, whose Borcherds product
has weight zero. On the invariant holomorphic disc specified below it
has a positive balanced zero and no poles on the axis. In fact, every
off-axis divisor point has distance at least
```math
 \rho_0=\mathop{\mathrm{arsinh}}\frac1{2p\sqrt d}
 \tag{R2}
```
from the axis, measured in the disc's curvature-minus-one metric.
After clearing the finite section character, the restricted function
has period $`\ell=\log\tau`$ under the original $`C`$. The construction
does not require the disc to be an arithmetic closed curve, and does
not transfer the previously considered unit-cusp pairing.

At the distinguished real place of $`F`$, write the two coordinates of
$`E`$ as $`x_+,x_-`$. The three-dimensional primary quadratic space is
```math
 H:\quad Q_H(x_+,x_-,v)=x_+x_--v^2,
```
of signature $`(1,2)`$. All other summands of (R1) are positive definite.
The oriented negative two-planes in $`H`$ give a holomorphic disc
$`\mathcal D_H`$ in the Type-IV domain. Equivalently, its points are
positive lines in $`H`$. Its axis is the positive lines with $`v=0`$.
Multiplication by $`C`$ has eigenvalues $`\tau,\tau^{-1},1`$ on $`H`$,
so its curvature-minus-one translation length is $`\log\tau`$.
The vector $`a_0=(1,0)\in\widetilde L`$ has $`Q(a_0)=d`$ and its
special divisor meets the disc at the balanced point with primary
positive line $`[1,1,0]`$.

No nonzero rational vector is orthogonal to all of $`H`$: its auxiliary
coordinate would vanish, as would its distinguished embeddings in
$`E`$, forcing the vector itself to vanish. Thus no rational special
divisor contains the disc.

## Safe neighbors and their exact count

Reduce (R1) modulo $`p`$. Let $`V_E=\mathcal O_E/p\mathcal O_E`$,
and let $`\chi\in\{1,-1\}`$ be its even-dimensional split sign,
```math
 \chi=\left(\frac{(-1)^d\det B_E}{p}\right).
```
Call an isotropic line in $`\widetilde L/p\widetilde L`$ **safe**
when its auxiliary coordinate is nonzero. The set $`\mathcal S`$
of safe lines is $`C`$-invariant. Standard finite-field quadric counts
give
```math
 N:=|\mathcal S|=p^{2d-1}-\chi p^{d-1}.
 \tag{R3}
```
Indeed the odd-dimensional full space has
$`(p^{2d}-1)/(p-1)`$ isotropic lines, whereas $`V_E`$ has
$`(p^{2d-1}-1)/(p-1)+\chi p^{d-1}`$.

Put
```math
 \psi=\chi\left(\frac{-d}{p}\right).
```
The even-dimensional space $`a_0^\perp`$ has split sign $`\psi`$:
its determinant is $`-\det B_E/d`$ modulo squares. Its intersection
with $`V_E`$ is a nondegenerate odd-dimensional space. Subtracting
their isotropic-line counts shows that the safe lines in
$`a_0^\perp`$ number
```math
 N_0=p^{2d-2}+\psi p^{d-1}.
```
Consequently
```math
 \frac{N-N_0}{N}
 =\frac{(p-1)p^{d-1}-\chi-\psi}{p^d-\chi}
 \ge\frac34.
 \tag{R4}
```
For example, with $`A=p^{d-1}\ge p`$, the most restrictive of the
four sign choices is $`\chi=\psi=1`$; the required inequality then
reduces to $`(p-4)A\ge5`$. The other three choices require respectively
$`(p-4)A\ge-3,3,-5`$. All hold for $`p\ge5,d\ge2`$.

For each safe line $`\ell`$, use its standard $`p`$-neighbor
$`\widetilde L_\ell`$. The required lattice formula, uniqueness and
equivariance are [Voight, Proposition 3.13 and Corollary 3.15](https://jvoight.github.io/articles/kneser-033024.pdf),
used locally at the good prime. In particular,
```math
 p\widetilde L_\ell^\vee\subseteq\widetilde L^\vee.
```
If $`b\in\widetilde L_\ell^\vee\setminus\widetilde L^\vee`$, then
$`pb`$ is primitive modulo $`p`$ and spans $`\ell`$. Since $`\ell`$
is safe, the auxiliary coordinate of $`b`$ is nonzero. Globally,
```math
 \widetilde L^\vee=\mathcal O_E^\vee\oplus\tfrac12\mathbb Z,
 \qquad b=(x,v)\in\widetilde L_\ell^\vee
       \Longrightarrow v\in\tfrac1{2p}\mathbb Z.
 \tag{R5}
```
Thus every new normal has $`|v|\ge1/(2p)`$. No trace-dual denominator
enters this assertion.

## One positive input and its signed neighbor difference

The sign-reversed lattice $`\widetilde L^-`$ has signature
$`(2,2d-1)`$. [Raum's Algorithm 2.3](https://arxiv.org/pdf/1212.1834v2)
replaces it by a positive even lattice of rank $`14d-5`$ with the same
finite quadratic module. Adding $`E_8^{d+1}`$ gives a positive lattice
$`A`$ of rank $`22d+3`$. Let $`D=\widetilde L^\vee/\widetilde L`$
with the sign-reversed quadratic form, and use the unnormalized sum
```math
 f=2\sum_{g\in O(D)}g\left(\frac{\Theta_A}{\Delta^d}\right),
 \qquad c_d=2|O(D)|.
 \tag{R6}
```
This transforms under $`\rho_{\widetilde L^-}`$, has weight
$`(22d+3)/2-12d=3/2-d`$, and has nonnegative integral Fourier
coefficients. Its exact principal depth is $`d`$, with
$`c(-d,0)=c_d`$. It is invariant under the discriminant automorphisms.
The same input is used on all neighbors through their canonical
away-from-$`p`$ discriminant identifications.

Induce the inputs to the common sublattice $`p\widetilde L`$ and set
```math
 f_{\rm safe}
 =N\mathop{\mathrm{ind}}_{\widetilde L} f
       -\sum_{\ell\in\mathcal S}\mathop{\mathrm{ind}}_{\widetilde L_\ell}f.
 \tag{R7}
```
Induction preserves the integral principal part. Its zero-component
constant coefficient is zero, so its Borcherds product has weight zero.
This uses a single induced input, not separately normalized products.

At an old positive-norm vector $`b\in\widetilde L^\vee`$, its raw
coefficient in the divisor is its nonnegative coefficient in $`f`$
times $`N-r_{\mathcal S}(b)`$, where $`r_{\mathcal S}(b)\le N`$
counts the safe neighbor duals containing it. The discriminant labels
agree at old vectors by the away-from-$`p`$ identification. At a new
normal the coefficient is nonpositive, but (R5) applies. These
statements use the usual half-sum over oriented normals; the pair
$`b,-b`$ contributes once, and distinct positive multiples retain
their separate coefficients.

For $`a_0`$, membership in the neighbor dual is equivalent to
$`\ell\subset a_0^\perp`$. Hence the balanced zero order before
character clearing is at least
```math
 \nu_0\ge c_d(N-N_0)\ge\tfrac34c_dN.
 \tag{R8}
```
Other old normals at that point have nonnegative coefficients and
cannot reduce it. No new normal meets the axis, as follows next.

## The collar and the exact period

A normal $`b=(x,v)`$ has primary projection $`b_H=(x_+,x_-,v)`$.
Its divisor meets $`\mathcal D_H`$ exactly when
$`m_H=Q_H(b_H)>0`$, in which case the intersection is the positive
line $`[b_H]`$. If $`m=Q(b)>0`$, positivity of all compact summands
implies $`m_H\le m`$. Hyperboloid coordinates give
```math
 \sinh\mathop{\mathrm{dist}}([b_H],\text{axis})
       =\frac{|v|}{\sqrt{m_H}}.
 \tag{R9}
```
For a divisor that meets the disc, $`v=0`$ is equivalent to its
intersection lying on the axis. For
old dual vectors, nonzero $`v`$ has magnitude at least $`1/2`$; for
new vectors it has magnitude at least $`1/(2p)`$ by (R5). Every
contributing divisor normal has $`0<m\le d`$. Combining these facts
with (R9) proves (R2) for every off-axis zero or pole. All divisor
points in the collar are therefore positive axis zeros.

The signed input is $`C`$-invariant: $`C`$ permutes the safe neighbors,
and the original input is invariant under discriminant automorphisms.
Borcherds's product theorem and the finite-character statement for
arithmetic orthogonal groups of real rank two apply in signature
$`(2d-1,2)`$, with $`2d-1\ge3`$; see
[Borcherds, Theorem 13.3](https://math.berkeley.edu/~reb/papers/aut/aut.pdf)
and [Bruinier, Remark 3.19](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/c-master.pdf).
Clearing the finite character raises the section to a power, not $`C`$.
The positive balanced zero and the divisor noncontainment prove that
its restriction is nonconstant and not identically zero. The original
period remains $`\log\tau`$.

## The resulting analytic target

Choose an upper-half-plane coordinate with axis $`i\mathbb R_{>0}`$
and $`C:z\mapsto\tau z`$. The logarithmic coordinate has a divisor
collar of half-width
```math
 a_*=\arctan\frac1{2p\sqrt d}.
```
For $`0<a<a_*`$, let $`\mathcal J_a`$ be the
[second difference of horizontal logarithmic means](complex-axis-neighbors.md#normalizing-the-neighboring-green-differences).
If $`\nu_\Sigma`$ is the total zero order on one axis period, then
```math
 \mathcal J_a\log|\Psi_{\rm safe}|
       =\frac{2\pi\nu_\Sigma a}{\log\tau},
 \qquad \nu_\Sigma\ge\nu_0.
 \tag{R10}
```
Use the product before character clearing in (R10); its logarithmic
absolute value is already periodic. Write $`u=f/c_d`$ and
$`D_\ell=\Phi_{\widetilde L_\ell}(u)-\Phi_{\widetilde L}(u)`$,
using the same induced-input convention. The primary Borcherds
normalization $`\log|\Psi|=-\Phi/4+\text{metric term}+\text{constant}`$
and zero total weight give
```math
 \frac{2\pi a}{\log\tau}
 \le \frac{\mathcal J_a\log|\Psi_{\rm safe}|}{\nu_0}
 \le\frac13\left|
       \frac1N\sum_{\ell\in\mathcal S}\mathcal J_aD_\ell
      \right|.
 \tag{R11}
```
The subtraction is performed before estimating the Green terms.
Both finite averaging multiplicities cancel from (R11). The remaining
bound depends on controlling the signed Green average, not merely on
knowing that the auxiliary coordinate supplies a collar. The good
prime and the degree are still present; no uniform estimate is proved.

## Ramified safe neighbors and a degree-only Salem collar

Retain the Salem lattice
$`\widetilde L=\mathcal O_E\oplus\langle-2\rangle`$, the positive
input (R6), and the invariant disc above.
The following explicit local construction removes the requirement
that the chosen odd prime avoid the field discriminant. It yields a
collar depending only on degree. It does not bound the normalized
signed Green average.

### A nonradical line still has a canonical neighbor

Let $`p`$ be any odd prime, and let $`\ell\subset\widetilde L/p\widetilde L`$
be isotropic with nonzero auxiliary coordinate. Its bilinear pairing
with the auxiliary basis vector is nonzero modulo $`p`$. Thus $`\ell`$
is nonradical even when the entire reduction is degenerate.
Choose a primitive lift $`v`$ with $`Q(v)\equiv0\pmod{p^2}`$; its
existence follows by correcting in the auxiliary coordinate, where
the derivative is a unit. Put
```math
 I_\ell=\{x\in\widetilde L:B(x,v)\equiv0\pmod p\},
 \qquad
 \widetilde L_\ell=I_\ell+\mathbb Z\frac vp.
 \tag{B1}
```
The lattice is even integral and has index $`p`$ over $`I_\ell`$,
as does $`\widetilde L`$. This definition is independent of the
chosen lift. Indeed changing $`v`$ to a congruent lift $`v+pt`$
with the same square-divisibility condition gives
$`B(v,t)\equiv0\pmod p`$, so the two generators differ by an element
of $`I_\ell`$. Rescaling a representative of the line by a unit gives
the same lattice. The construction is therefore equivariant under
integral isometries.

For completeness, local splitting proves the facts needed at a
ramified prime rather than assuming the good-prime neighbor theorem.
Hensel-lift $`v`$ further to an exactly isotropic vector in
$`\widetilde L_p`$. Choose $`w`$ with $`B(v,w)=1`$ and replace it by
$`w-Q(w)v`$ to make it isotropic. The resulting hyperbolic plane is
unimodular, so
```math
 \begin{aligned}
 \widetilde L_p&=(\mathbb Z_pv\oplus\mathbb Z_pw)\perp K,

 \\ \widetilde L_{\ell,p}
    &=(p^{-1}\mathbb Z_pv\oplus p\mathbb Z_pw)\perp K.
 \end{aligned}
 \tag{B2}
```
The two local lattices are isometric, and away from $`p`$ they agree.
They consequently have isomorphic finite quadratic modules. More
precisely, define their common lattice and common dual locally by
```math
 \begin{aligned}
 I&=\widetilde L_p\cap\widetilde L_{\ell,p}
       =\mathbb Z_pv\oplus p\mathbb Z_pw\oplus K,

 \\ D&=\widetilde L_p^\vee\cap\widetilde L_{\ell,p}^\vee
       =\mathbb Z_pv\oplus p\mathbb Z_pw\oplus K^\vee.
 \end{aligned}
 \tag{B3}
```
The natural maps from $`D/I`$ to each discriminant module are
isomorphisms of quadratic modules: both identify with
$`K^\vee/K`$. This gives the canonical common-label identification,
including at $`p`$. It is natural under the isometry $`C`$ and makes
the Fourier coefficient labels agree at every old vector belonging
to a neighbor dual. The positive input can thus be used on the
neighbors without imposing a good-prime hypothesis.

A new vector in $`\widetilde L_{\ell,p}^\vee\setminus\widetilde L_p^\vee`$
has the form
```math
 av+bw+z,\qquad
 a\in p^{-1}\mathbb Z_p\setminus\mathbb Z_p,\quad
 b\in p\mathbb Z_p,\quad z\in K^\vee.
```
Its auxiliary coordinate has valuation exactly $`-1`$: that of
$`v`$ is a unit, while those of $`w`$ and $`z`$ are integral.
For $`z`$, this follows from $`K^\vee\subset\widetilde L_p^\vee`$
and pairing with the original auxiliary basis vector. Globally,
$`p\widetilde L_\ell^\vee\subseteq\widetilde L^\vee`$, so every
new normal has a nonzero auxiliary coordinate in
$`(1/(2p))\mathbb Z`$. This argument does not require a new dual
normal to belong to only one neighbor; at a ramified prime several
neighbor contributions are simply added.

### A prime bounded in terms of degree

Choose any prime divisor
```math
 p\mid4d-1.
 \tag{B4}
```
Then $`p`$ is odd, $`p\nmid d`$, $`p\le4d-1`$, and $`d`$ is a
nonzero square modulo $`p`$, since $`4d\equiv1`$. The residue line of
$`(2\cdot1,1)`$ is isotropic and safe. It is not contained in
$`a_0^\perp`$, since its pairing with $`a_0=(1,0)`$ is $`4d\equiv1`$.
In particular the finite $`C`$-stable family of all safe lines is
nonempty.

Here is a uniform retained fraction even when the reduction is
ramified. Every safe line has a unique representative with auxiliary
coordinate one, so safe lines are precisely
```math
 \{x\in\mathcal O_E/p\mathcal O_E:Q_E(x)=1\}.
```
The omitted lines at $`a_0`$ are those with $`B_E(a_0,x)\ne0`$.
Quotient the radical of $`Q_E\bmod p`$, obtaining a nondegenerate
space of rank $`r\ge1`$. The image of $`a_0`$ has nonzero square
norm $`d`$, so it can be rescaled to norm one. Radical multiplicities
cancel from the ratio. Let $`N_r`$ count vectors of norm one in
this rank-$`r`$ space and let $`Z_r`$ count such vectors in
$`a_0^\perp`$. Then
```math
 \frac{N_r-Z_r}{N_r}\ge\frac13.
 \tag{B5}
```
For $`r=1`$, the retained fraction is one. For $`r=2h`$, the standard
quadric formulas give
```math
 N_r=p^{2h-1}-\chi p^{h-1},
 \qquad
 Z_r=p^{2h-2}+\chi\left(\frac{-1}{p}\right)p^{h-1}.
```
If $`(-1/p)=-1`$, their retained fraction is at least
$`(p-1)/(p+1)\ge1/2`$. If $`(-1/p)=1`$, then $`p\ge5`$ and the
inequality $`N_r-Z_r\ge N_r/2`$ reduces to
$`(p-2)p^{h-1}\ge3\chi`$, which again holds.
For $`r=2h+1\ge3`$,
```math
 N_r=p^{2h}+\epsilon p^h,
 \qquad Z_r=p^{2h-1}-\epsilon p^{h-1},
 \qquad \epsilon\in\{1,-1\}.
```
The sign $`\epsilon=1`$ gives retained fraction at least $`2/3`$.
For $`\epsilon=-1`$, (B5) is equivalent to
$`(2p-3)p^h\ge2p+3`$, true for $`p\ge3,h\ge1`$, with equality at
$`p=3,h=1`$. This proves the uniform bound with all parity cases
included.

### The unchanged product and improved quantitative input

Use the positive input (R6), transport it by (B3), and form the same
single signed induced input on $`p\widetilde L`$. Its weight-zero
product still has nonnegative old divisor coefficients: at each
common old normal, (B3) makes the coefficient exactly the original
nonnegative coefficient times its number of omissions from the
safe neighbors. All negative coefficients belong to new normals,
whose auxiliary coordinates are nonzero by (B2). The family and
input remain invariant under the original $`C`$.

If $`N`$ is the number of safe lines, (B5) gives the balanced order
```math
 \nu_0\ge\frac{c_dN}{3}.
 \tag{B6}
```
The principal depth is still $`d`$, and all off-axis divisor points
still satisfy (R9). Hence the complete divisor collar and logarithmic
half-width may be taken to satisfy
```math
 \rho_0=\mathop{\mathrm{arsinh}}\frac1{2p\sqrt d}
       \ge\mathop{\mathrm{arsinh}}\frac1{2(4d-1)\sqrt d},
 \qquad
 a_* =\arctan\frac1{2p\sqrt d}
       \ge\arctan\frac1{2(4d-1)\sqrt d}.
 \tag{B7}
```
No field discriminant, trace-dual exponent or unknown prime appears
in the right-hand lower bounds. The other representation, finite
character and exact-period arguments in (R6)--(R10) are unchanged.
In particular the period is the original $`\log\tau`$; only the
section is raised to a power to clear its character.

With the same normalized input and neighboring differences as (R11),
the weaker retained fraction changes its factor to
```math
 \frac{2\pi a}{\log\tau}
 \le\frac34\left|
       \frac1N\sum_{\ell\in\mathcal S}\mathcal J_aD_\ell
      \right|
 \qquad(0\lt a\lt a_*).
 \tag{B8}
```
The good-prime theorem keeps its sharper factor $`1/3`$ when its
hypotheses hold. Here (B4)--(B8) instead supply a construction for
all Salem inputs with a collar depending only on degree. The average
on the right of (B8) is still unbounded in the present argument.
There is no uniform Mahler gap or assertion of arithmetic closedness.

## Review and verification

**Written review (2026-11-30).** The coordinating reviewer and an
independent mathematical reviewer checked the complete off-file proof
and then the integrated repository note and README summary. Both
reviews passed the signature and exact period, odd-rank neighbor counts
and split signs, the $`3/4`$ retained fraction, the half-integral input
weight and positive-lattice rank, and the old/new divisor multiplicities.
They also checked the global auxiliary denominator $`2p`$, the projected
normal's hyperboloid distance, the complete divisor collar and the
normalized coefficient $`1/3`$. The final wording explicitly restricts
the axis equivalence to divisors that meet the disc. Primary-source
checks included Raum's Algorithm 2.3 and Voight's Proposition 3.13 and
Corollary 3.15; the unchanged Borcherds and finite-character dependencies
reuse the prior source checks linked above. This is a symbolic written
proof. No numerical test, Lean verification, uniform Green estimate
or full Lehmer resolution is claimed.


**Ramified-neighbor continuation review (2026-11-30).** The coordinating
reviewer and an independent mathematical reviewer checked the complete
off-file extension and then the final repository section, lead link and
README summary. Both reviews passed the nonradical Hensel lift, local
hyperbolic-plane splitting, canonical common-dual discriminant labels,
and auxiliary valuation argument. They also checked the allowance for
multiple neighbor membership, every effective-rank count case, the
prime choice $`p\mid4d-1`$, the degree-only complete collar and the
normalized coefficient $`3/4`$. The ramified local construction is proved
explicitly; the good-prime neighboring theorem is not invoked outside
its scope. This is a symbolic written argument, with no numerical test,
Lean verification, uniform analytic upper bound or full-conjecture claim.
