# Local optimality of the Gaussian tetrahedron at every positive correlation

**Written partial theorem, 14 December 2026.** This is work on the
positive, balanced clause of [issue 212](https://github.com/1337isnot1337/solved-conjectures/issues/212)
and [ProofAtlas 402](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-plurality-is-stablest-balanced-positive-correlation-clause).
It leaves the global comparison open. No independent review or Lean verification.

## Statement

Fix $`0<\rho<1`$. Let $`C`$ be the regular tetrahedral partition in
$`\mathbb R^n`$, $`n\ge3`$, extended constantly in the remaining
directions. We identify partitions with their vectors of indicator
functions. For a measurable function $`f`$ into the probability simplex
on four labels let

```math
S(f)=\sum_i\langle f_i,T_\rho f_i\rangle_\gamma,\qquad
d(f)=\min_{U\in O(n)}\sum_i\int |f_i(x)-C_i(Ux)|\,d\gamma(x)
```

with standard Gaussian measure $`\gamma`$ and the Gaussian noise
operator $`T_\rho`$. Relabelings are already included among the rotations
and reflections.

**Theorem.** There are $`c_\rho,\epsilon_\rho>0`$ independent of
$`n`$ such that if $`\int f_i\,d\gamma=1/4`$ for each $`i`$ and
$`d(f)\le\epsilon_\rho`$, then

```math
S(C)-S(f)\ge c_\rho d(f)^2.
```

The neighborhood is measured by the total mass moved. There is no bound
on the diameter of its support, no smoothness or convexity requirement
and no imposed symmetry of the competitor.

## 1. The four-cell spectral gap

We use the [interface calculation](INTERFACE_SPECTRUM.md), including
its notation $`s^2=1-\rho^2`$, $`P,\mu,\nu,w,b`$. The five-label sector
is absent. To prove a strict gap modulo rotations it suffices to show
$`D_4(\rho)<1`$.

The minimal-dimensional facet is a planar wedge. Its two gaps have
Gaussian correlation $`1/3`$ on the tie plane, since they are the tied
average minus each of the two other independent scores and common
centering cancels. The wedge angle is $`\theta=\arccos(-1/3)`$.
On functions symmetric in the two gaps, $`\mu`$ has Poincaré constant
at most $`1/2`$. Indeed fold to the wedge of angle $`\theta/2`$.
The radial average satisfies this bound by the Gaussian Hermite
expansion of a radial function on the plane, which has no degree-one
component. The angular remainder has angular frequency at least
$`2\pi/\theta>2`$ by the Neumann interval inequality. For its radial
coefficients use

```math
\int_0^\infty\left((h')^2+\frac{4h^2}{r^2}-2h^2\right)r e^{-r^2/2}\,dr
=\int_0^\infty (h'-2h/r)^2 r e^{-r^2/2}\,dr\ge0.
```

This follows by integration by parts, first for smooth compactly
supported functions with nonconstant angular coefficients vanishing
at the origin. The inequalities extend by approximation, or directly
by applying radial cutoffs to smooth bounded functions with bounded
derivatives, which suffice in the contraction estimate by truncating
its input.

Normalize $`w`$ by the constant in front of the integral in (1) of
the interface calculation, calling the resulting function $`v`$.
That formula yields

```math
a:=\frac{76}{125}\le\frac{\theta}{\pi}=v(0)\le v(x)\le1,
\qquad \|\nabla v\|\le\frac{\rho}{s\sqrt{2\pi}}.
```

Indeed translation by $`\rho x`$ for $`x`$ in the facet can only
decrease the excess $`u`$ in (1). At zero all four summands of
$`W`$, counting the double one, agree and the wedge probability is
$`\theta/(2\pi)`$. For the numerical lower bound use
$`\sin(27\pi/250)<1/3`$, from $`\pi<22/7`$ and the Taylor upper bound
$`t-t^3/6+t^5/120`$ at $`t=27(22/7)/250`$. For the derivative,
differentiate the Gaussian density against a function in $`[0,1]`$
and use the expectation of the positive part of a standard normal.

The symmetric Poincaré constant for $`\nu`$ is thus at most
$`1/(2a)`$, by bounding the density ratio above in the variance and
below in the energy. The integrated gradient estimate of the interface
calculation, now on symmetric functions of $`\nu`$-mean zero, gives

```math
\|P\|\le L=\frac{\rho}{\sqrt{\rho^2+2a(1-\rho^2)}},
\qquad
\frac{\rho-L}{1-\rho}\ge
(1-1/\sqrt{2a})\rho(1+\rho)>\frac{93}{1000}\rho(1+\rho).
```

For the first inequality on the right use concavity of
$`1-(1+(2a-1)t)^{-1/2}`$ between zero and one at $`t=1-\rho^2`$.

There are two complementary bounds for $`b`$. With $`A=\int v\,d\mu`$,

```math
\|b\|_\nu^2=A\int v^{-1}\,d\mu-1
\le\min\left\{\frac{(1-a)^2}{4a},
                 \frac{\rho^2}{4\pi a^2(1-\rho^2)}\right\}.
```

The first follows by integrating $`v+a/v\le1+a`$ and maximizing
$`A(1+a-A)`$. For the second, integrate $`(A-v)^2/(Av)`$ against
$`\mu`$, then use the symmetric Poincaré and gradient bounds above.
For $`\rho\ge47/100`$ the first bound is below
$`(93/1000)(47/100)(147/100)`$. Below that cutoff divide the second
bound by $`\rho(1+\rho)`$. The resulting function is increasing since
$`\rho/((1-\rho)(1+\rho)^2)`$ is increasing, and its value at
$`47/100`$ is below $`93/1000`$ even using $`\pi>3.14`$.
Therefore $`(1-\rho)\|b\|_\nu^2<\rho-L`$, proving the scalar test
strictly by the resolvent norm on the symmetric subspace.

In particular, writing $`R`$ for the signed response and using
$`d\eta`$ for Gaussian surface measure in the full dimension, there
is $`\kappa>0`$, depending only on $`\rho`$, for which

```math
\sum_{i\lt j}\int g_{ij}(Rg)_{ij}\,d\eta
\le(\rho-\kappa)\sum_{i\lt j}\int w g_{ij}^2\,d\eta \tag{2}
```

on first-order volume-preserving fields orthogonal to rotations in
the **unweighted** surface metric. To see the change of metric,
the quadratic deficit annihilates rotation fields and bounds a
constant times squared weighted distance to their space. This distance
is comparable to the unweighted one since $`w`$ has fixed positive
bounds. Uniformity in dimension follows from the auxiliary Hermite
splitting in the interface calculation.


## 2. From measurable changes to interface speeds

We give details of the passage because smooth second variations alone
do not imply the theorem. All bounds below are uniform in dimension.

Use centered score vectors $`p_i=e_i-\mathbf1/4`$ in a copy of the
three-dimensional score space. Choose its orientation to maximize
$`\sum_i\int f_i(x)\langle x,p_i\rangle\,d\gamma(x)`$ and write $`C`$
for the resulting winner partition. Such an orientation exists by
compactness. Write $`h=f-C`$, and let $`u_{ij}=C_i f_j`$ for $`i\ne j`$
be the amount transferred from $`i`$ to $`j`$. Its distance to the tie
plane on the source side is $`t=\langle x,p_i-p_j\rangle/\sqrt2`$.

Let $`M=\sum_{i\ne j}\int u_{ij}\,d\gamma`$. As $`d(f)\to0`$ we
have $`M\to0`$. Indeed the loss in the maximized linear score from the
perfect simplex equals $`\sqrt2\sum_{i\ne j}\int t u_{ij}\,d\gamma`$.
It tends to zero by comparing to an orientation attaining $`d(f)`$ and
using Cauchy–Schwarz on its four Gaussian scores. Splitting the transfers
at any fixed positive distance $`r`$ leaves at most $`O(r)`$ mass near
the finitely many tie planes, proving the assertion. Differentiating
the maximizing orientation yields

```math
\sum_i\int h_i(x)\langle x,Bp_i\rangle\,d\gamma(x)=0
\quad\text{for every skew matrix }B. \tag{3}
```

The simplex itself satisfies this identity by its centroid symmetry.

Define the linear loss $`A_0`$ and positive noise energy $`\mathcal E`$ by

```math
A_0=\sum_{i\ne j}\int u_{ij} T_\rho(C_i-C_j)\,d\gamma,
\qquad
\mathcal E(h)=\sum_i\langle h_i,T_\rho h_i\rangle_\gamma.
```

Expansion gives $`S(C)-S(f)=2A_0-\mathcal E(h)`$. The
[uniform potential bound (7)](https://github.com/1337isnot1337/solved-conjectures/blob/0b0b1fcc79fdda4f4069bd75d494df4caba398fc/research/standard-simplex/NOISE_COMPARISON.md) gives

```math
M\ge A_0\ge c\sum_{i\ne j}\int\min(t,1)u_{ij}\,d\gamma\ge c' M^2.
```

For completeness, the potential estimate follows by viewing the noisy
winner as the maximum of four independent standard normals with shifts.
Subtract the shift of the source and let the target shift be
$`-b=-\sqrt2\rho t/s`$. All other shifts $`a_k`$ are nonpositive.
The difference in win probabilities is

```math
\int_{\mathbb R}
[\phi(z)\Phi(z+b)-\phi(z+b)\Phi(z)]
\prod_{k\ne i,j}\Phi(z-a_k)\,dz.
```

Here $`\phi,\Phi`$ denote the standard normal density and distribution
function. The bracket is nonnegative since $`\phi/\Phi`$ decreases
by differentiation and $`\phi(z)+z\Phi(z)>0`$ by integration.
For $`0\le z,b\le1`$ its derivative in $`b`$ is at least
$`\phi(1)\phi(2)`$ and the product is at least $`1/4`$.
For larger $`b`$ use monotonicity of the win difference in the target
disadvantage. This proves the uniform lower bound by
a positive constant times $`\min(t,1)`$.

For the last inequality split at a sufficiently small constant times
$`M`$, using the bounded normal densities. Henceforth suppose $`A_0>0`$
tends to zero. Put $`\delta=A_0^{(1-\rho)/4}`$.

For a signed measure we use the same energy with the Mehler kernel
$`K`$ against the two copies of the measure, componentwise. Its square
root is a seminorm by positivity. The estimates below also justify its
use on the surface measures. For a scalar density $`H`$ relative to a
standard Gaussian, in any dimension, we use Nelson's
[Gaussian hypercontractivity](https://www.hairer.org/notes/StochasticAnalysisCourse.pdf)
in the form

```math
\mathcal E(H)=\|T_{\sqrt\rho}H\|_2^2\le\|H\|_{1+\rho}^2.
```

Discard temporarily all transfers with $`t>\delta`$. Each has total
mass at most $`O(A_0/\delta)`$. Since its density is bounded by one,
the energy is $`O((A_0/\delta)^{2/(1+\rho)})=o(A_0)`$.

For a remaining directed transfer use coordinates $`(z,t)`$ with
$`z`$ on the tie plane. Use the standard Gaussian on that plane denoted
by $`\gamma_H`$, and put

```math
m_{ij}(z)=\int_0^\delta u_{ij}(z,t)\phi(t)\,dt,
\qquad
m_{ij}(z)^2\le2\phi(0)\int_0^\delta t u_{ij}(z,t)\phi(t)\,dt.
```

Here $`\phi`$ is the standard normal density. The inequality follows by
filling the interval nearest zero at density $`\phi(0)`$. In particular
$`\int m_{ij}^2\,d\gamma_H=O(A_0)`$.

Collapse this transfer onto its projection with measure
$`m_{ij}\,d\gamma_H`$. The difference has energy $`O(\delta^2 A_0)`$.
Indeed in its self-pairing the kernel factors into a tangent kernel
and a one-dimensional kernel. The normal factor after subtraction is

```math
K_1(t,t')-K_1(t,0)-K_1(0,t')+K_1(0,0)=O(\delta^2)
```

by bounded mixed derivative near zero. Integrate the tangent kernel
against $`m_{ij}`$ twice and use its $`L^2`$ contraction. This also shows
the projected transfer has energy $`O(A_0)`$.

If the projection falls outside the facet, an outside score on the tie
plane exceeds the tied score by at most $`\delta/\sqrt2`$, since the
original point belonged to the source cell. Thus the offending tangent
set has measure $`O(\delta)`$ by the fixed nondegenerate Gaussian score
differences. Its projected energy is $`o(A_0)`$ by hypercontractivity
on the plane and Hölder, since $`1+\rho<2`$, with the fixed normal
factor $`K_1(0,0)`$. This step permits arbitrary changes near junctions.

On each actual facet put

```math
g_{ij}(z)=\frac{m_{ji}(z)-m_{ij}(z)}{\phi(0)}.
```

These are the signed net gains of cell $`i`$, expressed against
$`d\eta=\phi(0)d\gamma_H`$. Let $`G_i=\sum_{j\ne i}g_{ij}\,d\eta_{ij}`$
be their signed surface measures. By the triangle inequality for the
energy seminorm and the finitely many transfers,

```math
\mathcal E(h\,d\gamma-G)=o(A_0),\qquad
\mathcal E(h)=\sum_{i\lt j}\int g_{ij}(Rg)_{ij}\,d\eta+o(A_0). \tag{4}
```

All signed pairings here are justified by absolute integrability,
using the just-proved bounds for nonnegative component measures and
Cauchy–Schwarz for the positive kernel. Equivalently one may first
truncate onto compact sets and then pass to the limit.

On the facet the inward potential derivative is $`\rho w(z)`$ for
either source side, as in the interface calculation. The second
derivative is uniformly bounded by differentiating the one-dimensional
Gaussian convolution of a bounded function in the normal direction.
So the potential on the retained part is $`\rho w(z)t+O(t^2)`$.
Discarded regions have nonnegative loss. Applying the filling estimate
above and $`(m_{ij}-m_{ji})^2\le m_{ij}^2+m_{ji}^2`$ gives

```math
2A_0\ge \rho\sum_{i\lt j}\int w g_{ij}^2\,d\eta-O(\delta A_0). \tag{5}
```

## 3. Restoring the constraints

The mass and first-moment errors of each signed measure
$`h_i\,d\gamma-G_i`$ are $`o(\sqrt{A_0})`$, with the first moment
measured in Euclidean norm. In fact the degree-zero and degree-one
terms in the positive Mehler energy give the squared mass and
$`\rho`$ times the squared norm of the first moment. This follows for
these measures by applying $`T_{\sqrt\rho}`$ to the measures, taking
the squared Gaussian $`L^2`$ norm by the semigroup identity, and
projecting onto constants and linear functions. The finite energy
bounds and Gaussian first moments above allow this argument also for
the signed differences.

Thus the volume errors of $`g`$ are $`o(\sqrt{A_0})`$ by balance.
Subtract a translation field to correct them. The volume map on
$`g_{ij}=a_i-a_j`$, $`\sum a_i=0`$, is multiplication by four times
the common surface mass, independent of dimension. The correction
has norm $`o(\sqrt{A_0})`$.

By (3) the rotation pairings of $`g`$ in the unweighted metric are
$`o(\sqrt{A_0})\|B\|_{\mathrm{HS}}`$, since a rotation speed is,
up to a fixed factor and sign, $`\langle z,B(p_i-p_j)\rangle`$.
The translation correction preserves this estimate. To see that the
projection onto rotation fields is small uniformly in dimension,
discard the block of $`B`$ acting only within the extra coordinates.
For the remaining blocks the unweighted field norm is comparable to
the Hilbert–Schmidt norm. Indeed the internal block and each mixed
coordinate give mutually orthogonal fields by their auxiliary Hermite
degrees and coordinates. The internal map is injective since a field
vanishing on each relatively open facet forces $`B(p_i-p_j)`$ parallel
and hence, by skew symmetry, perpendicular to the same difference,
so zero. For each mixed coordinate the norm equivalence follows from
the spanning set of score differences in three dimensions. These are
fixed finite-dimensional comparisons. Subtract the rotation projection,
which has zero volume variation. The total field error is still
$`o(\sqrt{A_0})`$.

Now (2) applies, with an error $`o(A_0)`$ on returning to $`g`$ by
boundedness of the form and $`\|g\|=O(\sqrt{A_0})`$. Reduce $`\kappa`$
if necessary so $`0<\kappa<\rho`$. Combining (4) and (5),

```math
S(C)-S(f)\ge (2\kappa/\rho) A_0-o(A_0).
```

All errors are uniform in $`n`$ for fixed correlation. Together with
$`A_0\ge c'M^2`$ and $`d(f)\le2M`$ this proves the theorem.
