# A field-independent frequency cutoff at the Hilbert cusp

On the even-degree Salem source, the full short segment at transverse
displacement $`H=\log D_F`$ has a common set of at most **127 cusp Fourier
frequencies**. The discarded binary restriction and the discarded global
cusp evaluation both have exponential trace-norm bounds on explicit
scales. The retained frequencies may depend on the field. Their number
does not. The proof uses the actual cusp and coefficient normalization in
the [aligned displacement calculation](aligned-genus-displacement-and-binary-cusp-support.md)
and the [short-segment genus estimate](genus-growth-and-mass-in-transverse-disks.md).

## Packing frequencies with arbitrary archimedean weights

Let $`I`$ be a nonzero fractional ideal of a totally real field $`F`$ of
degree $`d`$. Fix one sign at each embedding, and consider only nonzero
$`\xi\in I`$ in this sign cone. For any positive heights $`y_j`$ put
```math
 \Omega=(N(I)\prod_j y_j)^{1/d},\qquad
 x_{\xi j}=y_j|\sigma_j(\xi)|/\Omega,\qquad S_\xi=\sum_j x_{\xi j}.
```
Then $`\prod_j x_{\xi j}=N((\xi)I^{-1})\ge1`$. For distinct indices,
$`\prod_j|x_{\xi j}-x_{\zeta j}|=|N(\xi-\zeta)|/N(I)\ge1`$.
The signs must agree at each embedding for this difference identity.

For $`m\ge2`$, put $`p=m(m-1)/2`$ and
$`C_m=m^{m/2}\prod_{k=0}^{m-1}k!`$. For any $`m`$ distinct indices,
```math
 \frac1{md}\sum_{i=1}^m S_{\xi_i}
 \ge \frac{m-1}{e} C_m^{-1/p}.                                     \tag{1}
```
To prove this, use the ordinary Laguerre polynomials $`L_k`$. Their
leading coefficients are $`(-1)^k/k!`$, and
$`e^{-x/2}|L_k(x)|\le1`$ for $`x\ge0`$. For the latter inequality,
equip entire functions with the Gaussian norm on the complex plane
of density $`e^{-|w|^2}/\pi`$. The map
$`f(w)\mapsto e^{-|z|^2/2+\bar z w}f(w-z)`$ preserves this norm by
translation. Its diagonal matrix coefficient on the unit vector
$`w^k/\sqrt{k!}`$ is $`e^{-|z|^2/2}L_k(|z|^2)`$, by taking the
degree-$`k`$ Taylor coefficient and using orthogonality of the monomials.
Cauchy–Schwarz gives the inequality. [DLMF 18.14.8](https://dlmf.nist.gov/18.14.E8).

At each embedding apply Hadamard's determinant bound to the matrix
with entries $`e^{-t x_i/2}L_k(t x_i)`$, for $`t>0`$ and
$`x_i=x_{\xi_i j}`$. Each column has length at most $`\sqrt m`$.
Changing the polynomial basis to monomials expresses its determinant
as the Vandermonde product times the leading coefficients. Multiplying
over the embeddings gives
```math
 1\le C_m^d t^{-pd}\exp\!\left(\frac t2\sum_i S_{\xi_i}\right).
```
Take $`t=e C_m^{1/p}`$ to obtain (1). Its right side tends to
$`\sqrt e`$ as $`m`$ grows. Indeed
$`\sum_{j=1}^{m-1}(m-j)\log j=\tfrac12m^2\log m-\tfrac34m^2+
O(m\log m)`$ by Stirling's formula and integral comparison for
$`j\log j`$. Thus any cutoff $`S_\xi/d<c<\sqrt e`$ retains a number
bounded in terms of $`c`$ alone. This determinant argument applies to
weighted embeddings of distinct elements of one ideal. The classical
trace problem concerns the conjugates of an algebraic integer.
[Smyth, Theorem on pp. 1–2](https://aif.centre-mersenne.org/item/10.5802/aif.975.pdf).

In particular the right side in (1) exceeds $`3/2`$ at $`m=128`$.
For a reproducible integer check, $`e<68/25`$ by the exponential
series (bound the tail after $`1/5!`$ by $`7/(6\cdot6!)`$).
The following comparison implies the strict lower bound.

```python
from math import factorial, prod

m = 128
p = m * (m - 1) // 2
C = m ** (m // 2) * prod(factorial(k) for k in range(m))
assert (25 * (m - 1)) ** p > 102 ** p * C
```

## Trace-norm error on a whole set of samples

Suppose the classical binary Fourier coefficient at $`\xi`$ is a row
$`a_\xi`$ on the probability coefficient space $`X`$, with
$`\|a_\xi\|\le A\,\tau_F((\xi)I^{-1})`$. Here $`\tau_F`$ counts
integral ideal divisors. Choose a vector $`y_*`$ of positive componentwise
lower bounds for all sample heights, and define $`x_{\xi j},S_\xi,\Omega_*`$
using $`y_*`$. The samples can have arbitrary horizontal coordinates.
Give their parameter space any probability measure, including a single
point or a probability-weighted grid. Let $`R`$ take an input to its
classical binary values on these samples in $`L^2`$ of that measure.

Keep only $`S_\xi<cd`$ in $`R_{<c}`$. The contribution from a single
frequency has rank at most one and trace norm at most
$`\|a_\xi\|e^{-2\pi\Omega_* S_\xi}`$. A half-open unit cube in the
nonnegative coordinates $`x_{\xi j}`$ contains at most one index, by
the difference norm. Hence $`\sum_\xi e^{-b S_\xi}\le(1-e^{-b})^{-d}`$.
Also $`\tau_F(\mathfrak n)\le N\mathfrak n`$ by prime factorization, so
$`\|a_\xi\|\le A(S_\xi/d)^d`$. For $`b=\log2`$ and
$`2\pi\Omega_*\ge b+1/c`$, the function
$`(s/d)^d e^{-(2\pi\Omega_*-b)s}`$ decreases on $`s\ge cd`$.
Consequently
```math
 \|R-R_{\lt c}\|_1\le A[2c\,2^c e^{-2\pi c\Omega_*}]^d .             \tag{2}
```
This proves absolute convergence of the discarded rank-one terms.
The same bound holds for the supremum, over the samples, of the
Euclidean norm of the discarded row. It therefore also holds when
the sample maximizing the genus factor is chosen after seeing that
factor.

On the actual shifted cusp $`I=\mathfrak D_F^{-1}`$ and
$`A=2/(\sqrt{h}L\sqrt D)`$. This follows by taking the Euclidean norm
of the $`h`$ character coefficients in the [shifted binary calculation](aligned-genus-displacement-and-binary-cusp-support.md).
Set $`y_{*,0}=|\beta-\beta^{-1}|/\cosh(2s_{\max})`$ and use the common
actual heights at the definite places. At $`H=\log D`$ these give
```math
 \Omega_*=\left(\frac{\sqrt{T_0}}{\cosh(2s_{\max})}\right)^{1/d}
 \longrightarrow1 .
```
Here $`\log T_0=o(d)`$, and $`s_{\max}=O(LQ)=o(d)`$ on the shortened
segment because $`Q=O(d)`$ and $`L\to0`$. Thus a *single* set
$`\mathcal H=\{\xi:S_\xi<3d/2\}`$ of at most 127 frequencies works
on the whole segment. On the scale $`Ae^{-2\pi\Omega_*d}`$, (2)
bounds the discarded trace norm by
$`(3\sqrt8/e^\pi+o(1))^d`$. The limiting base is below $`0.367`$.
This scale uses the lower bound $`S_\xi\ge d`$ on possible indices.
The finite part can be small or empty. The invariant binary values
include a further multiplier $`(\prod_j y_j)^{1/2}`$ in absolute
value at each sample.

## The same frequencies control the global cusp evaluation

Use a compact open subgroup $`K`$ inside the standard finite maximal
compact that fixes the actual product line and contains all integral
upper translations with trivial character. Take the weight-three
cuspidal space on this level with its determinant-one probability
norm, or a subspace containing the multiplication image with the
same norm. Write $`\kappa_K=\mathrm{vol}(K)`$ and
$`Y_*=\prod_j y_{*,j}`$. The classical evaluation map is denoted by
$`E`$, its coefficient rows by $`a_\xi^Y`$. Its cuspidal Fourier
expansion has the same sign cone and index ideal $`\mathfrak D_F^{-1}`$.

Use the box $`y_{*,j}/8<v_j<y_{*,j}/4`$ and a full horizontal
translation domain of volume $`\sqrt D`$. For sufficiently large
degree $`8^{-d}Y_*>1`$, since $`Y_*=D\exp(o(d))`$ and
$`D\ge58.6^d e^{-70}`$. The product-height argument excludes
returns by nonparabolic matrices in $`\mathrm{SL}_2(O_F)`$.
A unit relating two box heights would have every squared embedding
strictly between $`1/2`$ and $`2`$. The integral norm of its
square minus one forces that square to be one. Thus the box embeds
modulo translations and the rational sign. As in
[the probability cusp measure AW2](all-binary-genus-covariance.md),
its contribution has factor at least $`\kappa_K/(2V_{\rm src})`$.
Horizontal Parseval and $`\int_{y/8}^{y/4}v\,dv=3y^2/128`$ give
```math
 \sum_\xi |a_\xi^Y(G)|^2e^{-\pi\Omega_*S_\xi}
 \le A_Y^2\|G\|_{\rm prob}^2,\qquad
 A_Y^2=\frac{2V_{\rm src}}{\kappa_K\sqrt D\,Y_*^2}
                         \left(\frac{128}{3}\right)^d.              \tag{3}
```
In particular each row has norm at most
$`A_Y e^{\pi\Omega_* S_\xi/2}`$. Combining this with its value kernel
$`e^{-2\pi\Omega_*S_\xi}`$ and the same cube sum yields
```math
 \|E-E_{<3/2}\|_1\le
 A_Y[2^{5/2}e^{-(9\pi/4)\Omega_*}]^d.                             \tag{4}
```
On the scale $`A_Y e^{-3\pi\Omega_*d/2}`$, the limiting tail base is
$`2^{5/2} e^{-3\pi/4}<0.537`$. Equation (3) retains the actual finite
compact mass. This upper estimate for the ambient space involves no
Ramanujan or eigenform normalization.

At any one sample, form the classical binary and cusp evaluation
row norms $`b_{\mathcal H},g_{\mathcal H}`$ from the two retained
coefficient Gram matrices and the actual horizontal phases. Write
$`\delta_b,\delta_Y`$ for the right sides of (2), (4), with $`c=3/2`$.
The two matrices each have order at most 127. The pointwise row
bounds and the actual weights give
```math
 \frac{K_0(s)}{\kappa_0(s)}\ \ge
 \ \left(\prod_j y_j(s)\right)^{-2}
 \frac{(\max\{0,b_{\mathcal H}-\delta_b\})^2}
      {(g_{\mathcal H}+\delta_Y)^2}.                               \tag{5}
```
Here the cusp space used in (3) contains the product image, and
may also be used in the ordinary evaluation test. If that test
uses a smaller projected subspace its evaluation norm can only
decrease. The positive denominator in (5) comes from the explicit
error allowance. The toric genus value and its bounds apply at
the same sample. The fixed-size reduction leaves the arithmetic
size of these two matrices and any lower bound on
$`b_{\mathcal H}-\delta_b`$ to be determined. It does not give a
uniform relative error when the genuine binary value is arbitrarily
small. These cusp restrictions enter a test for the multiplication
map; the original full toric operator has its own Fourier cutoff.

## Relative rank one on the original principal cusp

On the original principal finite component the ideal is $`O_F`$,
the cone is totally positive, and the exact row $`a_1`$ has norm
$`A_0=2/(\sqrt h L)`$. All binary rows satisfy the divisor bound
in (2) with this $`A_0`$, by [AC2 and AW5](all-binary-genus-covariance.md).
Write $`Y=(\prod_j y_j)^{1/d}`$ and
$`w=(\sum_j y_j)/(dY)`$. Assume $`Y\ge1`$ and $`w\le21/20`$.
Individual heights can vary. At fixed heights give the whole
horizontal torus probability Haar and let $`R_y^T`$ restrict the
original binary-times-genus product, in classical coordinates.
The rank-one term $`J_y`$ is $`a_1`$ times the Fourier exponential
of index one, with $`\|J_y\|_1=A_0e^{-2\pi dYw}`$. There is an
absolute $`C`$ such that
```math
 \|R_y^T-J_y\|_1\le C(2/3)^d\|J_y\|_1 .                          \tag{6}
```
The rank-one term is its actual first Fourier row. Horizontal
projection onto that mode shows $`\|R_y^T\|_{\rm op}\ge\|J_y\|_1`$.
Consequently the same upper bound in (6) holds relative to either
the actual operator norm or the trace norm.

To check (6), for any positive $`u,v`$ use
```math
 (u+v)/2\ge(\sqrt5/2)(uv)^{2/5}|u-v|^{1/5}.
```
With $`t=|u-v|/(u+v)`$, this is the maximum of
$`2t(1-t^2)^2`$ on $`[0,1]`$, attained at $`1/\sqrt5`$.
Apply it to two frequency vectors in each coordinate, multiply,
and use both norm inequalities preceding (1). Arithmetic–geometric
mean gives $`S_\xi+S_\zeta\ge\sqrt5\,d`$. For the distinguished
index $`1`$, $`S_1=wd`$. Each other retained row $`S_\xi<3d/2`$
therefore has trace norm, relative to $`\|J_y\|_1`$, at most
$`[(3/2)e^{-2\pi Y(\sqrt5-2w)}]^d\le(2/3)^d`$.
There are at most 126 such rows. All the discarded rows together
cost at most $`[3\sqrt8\, e^{-2\pi Y(3/2-w)}]^d\le(2/3)^d`$
by (2). This proves the relative bound for the binary section.

For the auxiliary factor, every nonzero vector in every proper
genus lattice of $`2O_B`$ has reduced norm $`4\zeta`$ with
$`\zeta`$ a totally positive integer of $`F`$. In the Euclidean
metric with squared length $`\sum_j y_j\sigma_j(\mathrm{Nrd}(x))`$,
the squared minimum is at least $`4dY`$. In dimension $`4d`$,
disjoint balls of radius half the minimum length bound the number
of lattice points of length below $`(k+1)\sqrt{4dY}`$ by
$`(2k+3)^{4d}`$. Balls of radius $`\sqrt{4dY}/2`$ suffice here
even if the actual minimum is larger. Thus uniformly in the
horizontal point and the lattice, the absolute contribution to
its classical theta series from nonzero vectors is bounded by
```math
 \sum_{k\ge1}(2k+3)^{4d}e^{-8\pi Y k^2d}
 \le \frac{(5^4e^{-8\pi})^d}{1-(5^4e^{-8\pi})^d}.
```
The proper-genus mean is a probability average and its constant
term is one. Multiplication by its difference from one has operator
norm at most this bound on the horizontal space. Combining the two
estimates proves (6), including all frequencies of the product.

There is an upper bound for the **entire** contribution of this
part of the principal cusp. Let $`\mathcal U`$ be the image of
the stated height region, including all horizontal coordinates, in
the original scalar quotient. By (6), AW2 and positivity, every
unit input $`b`$ satisfies
```math
 hL\int_{\mathcal U}|Tb|_{\rm inv}^{\,2}\,d\mathrm{prob}
 \le [1+C(2/3)^d]^2
      \frac{2\kappa_\Psi}{LD\,\zeta_F(2)}(16\pi)^{-d}.             \tag{7}
```
Indeed the integral over all chosen height representatives bounds
the quotient integral from above, including possible unit overlaps.
The translation volume is $`\sqrt D`$. The square of the leading
term contributes $`A_0^2e^{-4\pi\sum_jy_j}`$ at each height.
Extending the height integral to all $`y_j>0`$ gives
$`\prod_j\int_0^\infty y_j e^{-4\pi y_j}\,dy_j=(4\pi)^{-2d}`$.
The coefficient is now (7) by $`V_{\rm src}
=D^{3/2}\zeta_F(2)/\pi^d`$. This entire region falls below the
sufficient $`16^{-d}e^{-o(d)}`$ product scale on the near-one
family. Equation (6) gives a genuine uniform relative cutoff on
this region. The shifted cusp in (5) has a different frequency
ideal and needs a lower estimate for its own retained binary rows.

## On the shifted cusp the genus factor is uniformly close to its constant term

Write $`Y=\prod_j y_j`$ in this section and $`\Omega=(Y/D)^{1/d}`$.
For the actual sign and finite-unit fiber one has, uniformly in the
entire horizontal torus and the shape of the heights,
```math
 \left|\frac{|E_0(1,gk)|}{Y}-1\right|
 \le \epsilon_d(\Omega):=\frac{a(\Omega)^d}{1-a(\Omega)^d},
 \qquad a(\Omega)=625 e^{-8\pi\Omega},\quad a(\Omega)<1.           \tag{8}
```
In particular at $`H=\log D`$ this gives the genus value at every
point of the shortened segment. At its midpoint $`s=0`$,
$`Y=D\sqrt{T_0}`$ and $`\Omega\ge1`$.

For the identity use [DG3](genus-different-and-compact-fiber.md)
and the exact factorization $`\mathfrak D_F^{-1}=(r)I^2`$ in
[the fractional-ideal binary reduction](aligned-genus-displacement-and-binary-cusp-support.md#4-a-protected-square-family-in-the-actual-fractional-ideal).
Thus $`E_0(1,gk)=D\,\Theta_{\rm gen}(gk b_f^{-1})`$.
Rational left multiplication by $`\mathrm{diag}(r,1)`$ leaves the
automorphic value unchanged and sends the finite component to
$`\mathrm{diag}(z_f^{-2},1)`$ with $`z_f\widehat O_F=I\widehat O_F`$,
where the equality denotes the product of the local ideal lattices.
The quaternion section has trivial central character. Removing
its finite scalar matrix leaves $`m(z_f^{-1})`$. The rank-four
Weil diagonal action, with trivial discriminant character, sends
the actual indicator to $`N(I)^2\,1_{2I\widehat O_B}`$. At the real
places the upper-half-plane coordinates after this change have
heights $`|\sigma_j(r)|y_j`$ and real parts $`\sigma_j(r)x_j`$ in
the signed frame of CS5. The invariant weight-two factor is
$`|Nr|Y`$ up to its unit frame phase. Since $`D|Nr|N(I)^2=1`$,
the shifted **classical** genus form is exactly the probability
theta mean of the lattices $`I P_i`$ at these transformed coordinates,
where $`P_i`$ denotes an original proper-genus lattice of $`2O_B`$.
Scalar ideal multiplication commutes with every finite orthogonal
translate and preserves its stabilizer. Hence the original proper
weights still sum to one. Choosing the permitted finite norm-unit
representative of $`k`$ preserves the genus section by DH4.
[Proper genus formula GS6](compatible-theta-rankin-realization.md).

Each nonzero summation vector $`v`$ has $`\mathrm{Nrd}(v)\in4I^2`$.
Its weighted squared length
$`\sum_j y_j|\sigma_j(r)|\sigma_j(\mathrm{Nrd}(v))`$ is at least
$`4d\Omega`$ by the arithmetic–geometric mean and the norm of this
ideal. The dimension-$`4d`$ ball argument in the principal cusp
calculation bounds the nonconstant terms, in absolute value, by
$`\sum_{k\ge1}(2k+3)^{4d} e^{-8\pi\Omega k^2d}
\le\epsilon_d(\Omega)`$. The classical constant term is one.
This proves (8) in the original probability normalization and
retains the phase when a complex value is needed.

There are two consequences for the remaining matrix comparison.
First, the nonconstant auxiliary frequencies belong to
$`4\mathfrak D_F^{-1}`$ in the same sign cone. Their $`S_\xi`$
are at least $`4d`$ by the ideal norm, while every binary index
has $`S_\xi\ge d`$. Weighted trace is additive in this cone. The
classical product row at every $`S_\xi<5d`$ is therefore **exactly**
the binary row, so this holds on the whole 127-frequency set.

Second, fix any height vector on the segment and now allow every
horizontal coordinate on $`\mathbb R^d/O_F`$. Let
$`\ell_\xi=\sum_j y_j|\sigma_j(\xi)|`$. The invariant factors
$`Y,Y^3`$ for the two squared evaluation norms cancel the $`Y^2`$
from (8). Apply the pointwise evaluation inequality to the full
product map and integrate the squared rows over normalized horizontal
Haar. Parseval eliminates cross terms in both squared norms. Let
$`\mathcal H_b`$ be any finite set of actual binary frequencies.
When $`\epsilon_d(\Omega)<1`$, this proves
```math
 hL\|T_{\rm m}\|^2 \ \ge
 \ \frac{hL}{D^2}(1-\epsilon_d(\Omega))^2
 \frac{\sum_{\xi\in\mathcal H_b}\|a_\xi\|^2 e^{-4\pi\ell_\xi}}
      {\sum_{\xi\in\mathcal H}\|a_\xi^Y\|^2 e^{-4\pi\ell_\xi}
                      +\delta_Y^2}.                               \tag{9}
```
The denominator uses orthogonality between its retained and discarded
frequencies and the Hilbert–Schmidt bound supplied by (4), which is
valid on this horizontal probability space as well. The numerator
uses positivity to keep any subset. Equation (9) involves just the **diagonal entries** of the two
coefficient Gram matrices. One can add any of the protected indices
$`r x^2`$ from CS11 to the numerator, even when the 127 frequencies
give no binary mass. Its exponential weight must still be paid.
A bound at the required $`16^{-d}e^{-o(d)}`$ scale for this positive
ratio remains open.

## A nonzero rank-one restriction for every field on an adapted ray

In fact the squared norm of **every** binary coefficient row is an
integer multiple of $`4/(hL^2D)`$. In the exact signed fiber of CS10,
the finite binary indicator is the original $`0,\pm1`$ function
rescaled to the fractional ideal $`I`$. On each of the $`h`$ binary
classes a norm generator and its negative contribute equally, and
the positive norm-one units index their orbits. The class coefficient
in units of $`2/L`$ is therefore a signed integer $`n_{a,\xi}`$.
The phase on that class has modulus one and is independent of its
choice of norm generator. The character basis is the finite Fourier
transform of these class columns. Orthogonality of its $`h`$
characters, and the common $`D^{-1/2}`$ from CS10, give
```math
 \|a_\xi\|^2=\frac{4}{hL^2D}\sum_a n_{a,\xi}^2 .                  \tag{10}
```
The allowed finite norm-unit change is unitary on the class input.
This establishes the same dichotomy in the specified basis.
[Shifted class coefficient calculation](aligned-genus-displacement-and-binary-cusp-support.md#4-a-protected-square-family-in-the-actual-fractional-ideal).

Among the nonzero rows choose $`\xi_0`$ minimizing the positive
integer $`n_0=N((\xi_0)\mathfrak D_F)`$. Such a row exists by CS11.
Set $`y_j(t)=t/|\sigma_j(\xi_0)|`$ and
$`l(\xi)=\mathrm{Tr}_{F/\mathbb Q}(\xi/\xi_0)`$ in the given sign
cone. Every nonzero binary row has $`l(\xi)\ge d`$ by minimality
and arithmetic–geometric mean, with equality only for $`\xi=\xi_0`$.
For *every* frequency of the cusp space, $`n_0l(\xi)`$ is an
integer. Indeed $`\xi/\xi_0\in((\xi_0)\mathfrak D_F)^{-1}`$ and
the integral ideal $`(\xi_0)\mathfrak D_F`$ contains the ordinary
integer $`n_0`$, as follows by the order of its quotient group.

In the output cusp space impose the finite list of zero-coefficient
conditions at all $`l(\xi)\le d`$ except $`\xi_0`$. The set is
finite by discreteness of the ideal lattice in the bounded
positive simplex. Every actual product satisfies these conditions
since the nonconstant genus frequencies have strictly positive
$`l`$ and the constant term is one. Write $`v_0`$ for the coefficient
functional at $`\xi_0`$ on this kernel with its **original**
probability Petersson metric. It is nonzero by testing a product.

On the horizontal torus at the displayed heights, divide both
classical restriction operators by $`e^{-2\pi td}`$. For each
field they converge in trace norm as $`t\to\infty`$ to their
single $`\xi_0`$ modes, with input rows $`a_{\xi_0}`$ and
$`v_0`$, respectively. To check the tail, fix $`t_0`$ sufficiently
large that (2) and (3) apply to this height vector. The proofs there
give absolutely summable nuclear norms of the individual Fourier
terms at $`t_0`$. All remaining nonzero terms have $`l\ge d+1/n_0`$.
After normalization, their total is bounded by their finite
normalized row sum at $`t_0`$ times $`e^{-2\pi(t-t_0)/n_0}`$.
Both limits have positive norm, so this is also relative
trace-norm convergence for each field. The height and the error
constant can depend on the field.

The normalized genus constant in (8) tends to one on this ray,
since $`\Omega=t/n_0^{1/d}`$. Taking the limit in the horizontal
evaluation comparison, or applying the projected coefficient to
the product directly, yields
```math
 hL\|T_{\rm m}\|^2
 \ge \frac{hL}{D^2}\,\frac{\|a_{\xi_0}\|^2}{\|v_0\|^2}
 \ge \frac{4}{L D^3\|v_0\|^2}.                                   \tag{11}
```
Thus $`\|v_0\|^2\le 4\,16^d e^{o(d)}/(L D^3)`$ is a sufficient
scalar estimate. This ray is available without a principal different
and uses a guaranteed nonzero binary head. It varies the primary
height along with the other heights. Equations (10)–(11) describe
a rank-one test for the same multiplication map. A uniform bound
for the projected coefficient norm remains open, as does a relative
fixed-rank approximation of the original torus average $`W`$.

Two independent readers checked (1)–(5), including the common
frequency set, the integer certificate, the probability measures
and the two tail estimates. The original-cusp estimate (6)–(7)
was separately checked. Two readers checked the shifted
quaternion rescaling and the horizontal comparison (8)–(9).
The class-norm quantization, the minimizing-index ray and the
resulting scalar estimate were independently checked in derivation.
