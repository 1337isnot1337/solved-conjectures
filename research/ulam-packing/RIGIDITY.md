# Rotated functional equations on a set of positive measure

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on 27 December 2026.

The contact inequalities for a sequence of nearly spherical bodies of
constant width force simultaneous relations among four frequencies.
We classify the form of each of those relations. The proof uses a
general extension property for measurable functions on the two-sphere.

## 1. A local equation gives countably many global ones

Let $`a_1,\ldots,a_m`$ be pairwise nonparallel unit vectors in
$`\mathbb R^3`$. Write $`\pi_i R=Ra_i`$. Use Haar probability $`\mu`$ on
$`SO(3)`$ and area probability $`\sigma`$ on $`S^2`$.

**Extension theorem.** Suppose the $`F_i`$ are measurable tangent vector
fields on $`S^2`$ and

```math
\sum_i F_i(\pi_i R)=0
\tag{1}
```

on a measurable set $`D`$ of rotations of positive measure. There is a
countable family of tuples of real analytic tangent fields $`G_i`$, each
tuple satisfying (1) for all rotations, such that for almost every
$`R\in D`$ some tuple in the family satisfies

```math
F_i(\pi_i R)=G_i(\pi_i R)\quad\text{for all }i.
\tag{2}
```

The same result holds for scalars. The tuple in (2) may depend on $`R`$.

It suffices to find a single tuple agreeing on a subset of positive
measure of any given positive-measure subset of $`D`$. Indeed take a
sequence of countable families with covered measures tending to the
supremum and take their union. A complement of positive measure would
give a further tuple increasing that measure. We may use Borel
versions throughout and restrict the given set so all relevant
values of $`F_i`$ there are bounded by a fixed constant.

### 1.1. Compactness of the pair operators

For a Borel set $`E`$ of rotations write $`d_i^E(u)`$ for its conditional
probability at $`\pi_i R=u`$, using uniform probability on the circle
of rotations in that fiber. For $`i\ne j`$ put

```math
H_{ij}^E f(u)=\mathbb E[1_E(R) f(\pi_j R)\mid \pi_i R=u].
```

These operators on $`L^2(S^2)`$ are compact, and
$`\|H_{ij}^E\|\to0`$ as $`\mu(E)\to0`$.

To see this, write $`H=H_{ij}^E`$ and let $`M`$ be the operator obtained
by taking all rotations. It averages over the circle of scalar
product $`s=a_i\cdot a_j`$ and is self-adjoint. On nonnegative functions
$`H`$ and $`H^*`$ are dominated by $`M`$, so $`H^*H`$ is dominated by $`M^2`$.
The latter has a nonnegative integrable kernel $`k(u,v)`$ depending only
on $`u\cdot v`$. Indeed after two circle steps the scalar product with
the initial point has distribution

```math
s^2+(1-s^2)\cos t
```

for uniform $`t`$ modulo $`2\pi`$, which has a density since $`|s|<1`$.
Conditional on that scalar product the azimuth is uniform.

The kernel of $`H^*H`$ is obtained by taking the measure on two endpoints
of this walk and retaining both incidence restrictions. It has density
between zero and $`k`$ relative to $`\sigma\otimes\sigma`$, and its integral
is $`\|H1\|_2^2\le\mu(E)`$. The part on $`k>N`$ has operator norm bounded
by the maximal row and column tail integrals of $`k`$, by the Schur
test. Those integrals tend uniformly to zero by rotational invariance.
On $`k\le N`$ the kernel has squared Hilbert–Schmidt norm at most
$`N\mu(E)`$. This gives both assertions for $`H^*H`$, hence for $`H`$.

We shall also use the consequence that if $`A_i,A_j`$ are small sets on
the sphere then

```math
\mu\{\pi_i R\in A_i,\ \pi_j R\in A_j\}
=o(1)\sqrt{\sigma(A_i)\sigma(A_j)} .
\tag{3}
```

The factor tends uniformly to zero when both measures tend to zero.
For nonempty sets of positive measure the normalized indicators are
weakly null along such a sequence, and $`M`$ is compact.

### 1.2. Keeping the conditional probabilities away from zero

Restrict the given positive-measure set of rotations to a subset $`E`$
of positive measure such that each $`d_i^E`$ is either zero or at least
$`\delta`$ almost everywhere, for some $`\delta>0`$. In fact choose
$`m\delta`$ smaller than half the measure of the given set. At each
round delete all rotations whose image under any $`\pi_i`$ currently
has conditional probability below $`\delta`$. For each $`i`$ each point
on the sphere is first deleted at most once, so the total mass of
rotations deleted is at most $`m\delta`$. The intersection of the
survivors has the required property by monotone convergence.

Write $`P_i=\{d_i^E>0\}`$. We need stability under a small loss of
rotations. If $`E'\subset E`$ with $`\lambda=\mu(E\setminus E')`$ small,
then there exists $`B\subset E'`$ with

```math
\mu(E\setminus B)=O(\lambda),\qquad
d_i^B\in\{0\}\cup[\delta/2,1]\quad\text{almost everywhere}.
\tag{4}
```

Run the same deletion on $`E'`$ with threshold $`\delta/2`$, counting
also the points of zero conditional probability in $`P_i`$. Let $`A_i^n`$
be the accumulated set of sphere points removed from $`P_i`$ by round
$`n`$, and $`S_n=\sum_i\sigma(A_i^n)`$, starting with $`S_0=0`$.
Each removed point lost at least $`\delta/2`$ of its original
conditional probability, due to the initial loss or to removals of
points at other indices in preceding rounds. Integrating this bound,

```math
\frac{\delta}{2}S_n\le m\lambda+
\sum_{i\ne j}\mu\{\pi_i R\in A_i^n,\ \pi_j R\in A_j^{n-1}\}.
\tag{5}
```

The sum is at most $`m S_{n-1}`$. It is also $`o(S_n)`$ as $`S_n\to0`$ by
(3), since $`A_j^{n-1}\subset A_j^n`$. Thus for all sufficiently small
$`\lambda`$, induction gives $`S_n\le 4m\lambda/\delta`$. The first bound
keeps the next $`S_n`$ small enough that the second absorbs at most
$`\delta S_n/4`$ in (5). The total measure of discarded rotations is at
most $`\lambda+\lim_n S_n`$, which proves (4).

### 1.3. Finite-dimensional solutions survive small losses

Let $`V(E)`$ be the closed subspace of the direct sum of $`m`$ copies of
$`L^2(S^2,\mathbb R^3)`$ consisting of tangent fields $`f_i`$ supported in
$`P_i`$ and satisfying (1) almost everywhere on $`E`$. Conditional
expectation gives

```math
f_i=-q_i^E\sum_{j\ne i} H_{ij}^E f_j,\qquad
q_i^E=1/d_i^E\ \text{on }P_i,\quad q_i^E=0\ \text{elsewhere}.
\tag{6}
```

The right hand side defines a compact operator by Section 1.1 and
boundedness of the multipliers. The space of fixed points is finite
dimensional, so $`V(E)`$ is finite dimensional.

For every $`B\subset E`$ with the degree bound in (4) and sufficiently
small $`\mu(E\setminus B)`$, restriction to $`\{d_i^B>0\}`$ component by
component gives an isomorphism

```math
V(E)\longrightarrow V(B).
\tag{7}
```

Indeed the omitted subsets of $`P_i`$ have measure at most
$`\mu(E\setminus B)/\delta`$. The restrictions converge uniformly to the
identity on the unit ball of $`V(E)`$ by finite dimensionality, viewing
all tuples as extended by zero. Thus the maps have lower norm bound
$`1/2`$ for small losses.

If surjectivity failed for losses tending to zero, choose unit vectors
$`f^{(n)}`$ in $`V(B_n)`$ orthogonal to the restricted $`V(E)`$. For any
$`i\ne j`$ we have $`H_{ij}^{B_n}\to H_{ij}^E`$ in operator norm by
Section 1.1 applied to the difference set. The $`q_i^{B_n}`$ are
uniformly bounded and converge in measure to $`q_i^E`$ since the
conditional probabilities converge in $`L^1`$ and have a common
positive lower bound where nonzero. Hence these multiplication
operators converge strongly. By compactness of each $`H_{ij}^E`$ and
(6) for the $`B_n`$, the tuples $`f^{(n)}`$ have a subsequence converging
in norm. The limit belongs to $`V(E)`$. To see the equation, the sums
of pullbacks converge in $`L^2(SO(3))`$, and vanish on $`B_n`$, whose
complements in $`E`$ have measure tending to zero. But the limit has
norm one and is orthogonal to $`V(E)`$, a contradiction.

### 1.4. A local action on the solution space

Write $`T_A f(u)=A f(A^{-1}u)`$ for the action of a rotation on each
field. It sends solutions on $`E`$ to solutions on $`AE`$. For each
sufficiently small rotation $`A`$ take $`B_A`$ as in (4) inside
$`E\cap AE`$. The loss $`\mu(E\setminus B_A)`$ tends to zero with $`A`$
tending to the identity by continuity of translation in $`L^1`$.

Define $`L_A f`$ for $`f\in V(E)`$ by the unique extension to $`V(E)`$ of
the restriction of $`T_A f`$ to the projected supports of $`B_A`$, using
(7). In particular for almost every $`R\in B_A`$,

```math
(L_A f)_i(\pi_i R)=A f_i(A^{-1}\pi_i R)\quad\text{for all }i.
\tag{8}
```

These linear maps tend to the identity in operator norm by the lower
norm bound in (7) and strong continuity of $`T_A`$, uniform on the unit
ball of $`V(E)`$.

For small $`A,C`$, compare $`L_A L_C f`$ with $`L_{AC} f`$ at the directions
of rotations in

```math
B_A\cap A B_C\cap B_{AC}.
```

Equation (8) gives equality almost everywhere there. The loss from $`E`$
tends to zero since $`B_A\subset AE`$ and $`\mu(E\setminus B_C)\to0`$.
Two elements of $`V(E)`$ agreeing component by component on such a
large set agree in $`V(E)`$. Indeed their difference vanishes on the
projected supports and the injectivity argument before (7) only used
small loss. We have proved $`L_A L_C=L_{AC}`$ for rotations in a
neighborhood of the identity. Taking inverses and shrinking the
neighborhood if needed, this gives a continuous local representation.

For clarity, this local representation extends to a real analytic
representation $`L`$ of the group of unit quaternions, with rotation
map $`p:S^3\to SO(3)`$. Pull it back first near the identity by $`p`$.
On any one-parameter subgroup the resulting matrices near zero have
the form $`\exp(tM)`$ for a fixed matrix $`M`$. In fact they commute and
the convergent matrix logarithm near the identity is then locally
additive and continuous. Products of three such subgroups with a
basis of tangent generators give analytic coordinates by the inverse
function theorem. To extend to all unit quaternions, multiply the
local matrices of successive increments along a path from the
identity, subdividing so each subpath has all increments in the
neighborhood of the product law. Refinement does not change the
product. For a homotopy with fixed endpoints subdivide the parameter
square finely enough that all increments within each cell are in
that neighborhood. The two paths around each cell have equal product,
by the local product law. This proves homotopy invariance. The
three-sphere is simply connected, so the product is independent of
path. Concatenating with a left-translated path proves the global
product law, which also gives analyticity everywhere.

### 1.5. Descending to the sphere

Take Borel representatives of a finite basis of $`V(E)`$ and always
evaluate linear combinations with these representatives. For almost
every $`R\in E`$ every basis member is tangent and satisfies the
equation at its projected directions. The original tuple $`F`$,
restricted to the $`P_i`$ and extended by zero, represents an element
$`f`$ of $`V(E)`$, with equality of the chosen representatives to $`F_i`$
at almost every such rotation.

For all small $`A`$, the set of $`R\in E\cap AE`$ where (8) holds for
the entire basis has measure at least $`\mu(B_A)`$, hence at least
$`\mu(E)/2`$ after shrinking the neighborhood. These conditions on
$`(A,R)`$ are Borel, since $`L_A`$ is continuous. We need no measurable
choice of the $`B_A`$. By Fubini choose $`R_0\in E`$ where every basis
member satisfies the equation and tangency, and such that (8) holds
for the basis with $`A^{-1}R_0\in E`$ for a positive-measure set of
small $`A`$. We may insist on the representative equality for $`F`$ at
$`A^{-1}R_0`$ as well, by the same Fubini argument.

Put $`u_i^0=R_0a_i`$. The real analytic maps on the unit quaternions

```math
g_i(q)=p(q)^{-1}(L_q f)_i(u_i^0)
\tag{9}
```

agree with $`F_i(p(q)^{-1}u_i^0)`$ on a common positive-measure set,
lifting the small rotations in the preceding paragraph. The fibers
of $`q\mapsto p(q)^{-1}u_i^0`$ are orbits of left multiplication by
the circle of unit quaternions fixing $`u_i^0`$. On each fiber the
right hand side is constant. By Fubini along the circles, the
derivative of $`g_i`$ along this circle action is zero almost everywhere
on the set of agreement, since almost every point of each measurable
slice is a density point of the slice. This derivative is real analytic
and vanishes on a set of positive measure, so it vanishes everywhere.
Here we use the usual identity principle, which follows on boxes by
Fubini and induction from the one-variable principle, and then by
connectedness.

The circles are connected. Thus $`g_i`$ descends to a real analytic
field $`G_i`$ on the sphere, using local analytic sections of the
projection. The field is tangent because all basis elements were
tangent at $`u_i^0`$. Summing (9) gives zero for every $`q`$, by the
equation at $`R_0`$ for all basis elements. This proves the global
equation at the rotations $`p(q)^{-1}R_0`$, which range over the
whole group. On a positive-measure subset of $`E`$ it proves (2).
This completes the extension theorem. For scalars omit the action
on the values and the tangency requirement.

## 2. Four oblique contacts

Use the six directions

```math
x_j^\pm=y_j\pm b e_3,\qquad b=\sqrt{2/3},\qquad j=1,2,3,
```

where the $`y_j`$ form a horizontal equilateral triangle of side one
centered at zero. Choose any four distinct directions $`a_1,\ldots,a_4`$
from the six. Any three are linearly independent. A triple using
both signs of the same $`y_j`$ spans the vertical axis and two
independent horizontal directions. For a triple using all three
horizontal directions a dependence would have equal coefficients
by horizontal projection, while the sum of three signs is nonzero.

Let $`c_i`$ be the primitive integer coefficients, unique up to overall
sign, such that $`\sum_i c_i a_i=0`$. Explicitly, for two complete
pairs the relation is

```math
x_j^+-x_j^- -x_k^++x_k^-=0.
```

For a complete pair at $`j`$ and one contact at each of the other
indices $`k,l`$, with signs $`s,t\in\{1,-1\}`$, it is

```math
(1-s-t)x_j^++(1+s+t)x_j^-+2x_k^s+2x_l^t=0.
```

**Classification.** For the four directions above and tangent fields
satisfying (1) on $`D`$, there is a countable set $`W\subset\mathbb R^3`$
such that for almost every $`R\in D`$ there is a single $`w\in W`$ with

```math
F_i(Ra_i)=c_i (Ra_i)\times w\quad(1\le i\le4).
\tag{10}
```

Every fixed $`w`$ gives a solution for all rotations.

By the extension theorem it suffices to analyze global solutions.
Consider one scalar component of each field, denoted by $`f_i`$.
For a real spherical harmonic $`Y`$ of degree $`n`$, set
$`\alpha_i=\int f_i Y\,d\sigma`$. Multiply the global equation by
$`Y(Ra_k)`$ and integrate. The conditional mean of $`Y(Ra_k)`$ given
$`Ra_i=u`$ is $`P_n(a_i\cdot a_k)Y(u)`$, where $`P_n`$ is the Legendre
polynomial with $`P_n(1)=1`$. This follows by taking $`u`$ as the polar
axis, since the azimuthal average retains only order zero. Thus

```math
\sum_i P_n(a_i\cdot a_k)\alpha_i=0\quad\text{for all }k.
```

By the addition theorem this matrix is a positive multiple of the
Gram matrix of the degree $`n`$ evaluation vectors at the four points.
Consequently $`\sum_i \alpha_i Z(a_i)=0`$ for every degree $`n`$ harmonic
$`Z`$. The spherical harmonic conventions and addition formula used
here are at <https://dlmf.nist.gov/14.30.E1> and
<https://dlmf.nist.gov/14.30.E9>.

For $`n=2`$ this means $`\sum_i\alpha_i a_i a_i^{\mathsf T}`$ is scalar,
by testing trace-free quadratic forms. Its vertical entry is two
thirds of its trace, so the scalar is zero. In the basis given by
the first three contacts, with the matrix transformed by inverse
congruence, the fourth vector has all three coordinates nonzero.
The off-diagonal entries then force $`\alpha_4=0`$ and the diagonal
entries give the rest.

For $`n\ge3`$ even the six evaluation vectors are independent. Choose
longitudes $`0,2\pi/3,4\pi/3`$ for the three pairs. A harmonic of
order $`r`$ takes values on the upper triple proportional to
$`\exp(\mathrm i r\theta)`$ for those longitudes $`\theta`$, and on the
lower triple the additional factor is $`(-1)^{n+r}`$. The proportionality
constant is nonzero exactly when the derivative of $`P_n`$ of order
$`|r|`$ is nonzero at $`b`$. This follows from the same harmonic formula,
complex conjugation and <https://dlmf.nist.gov/14.7.E10>.

For $`0\le j\le\min(n,5)`$ the derivatives of order $`n-j`$ at $`z`$,
up to nonzero constant factors, are the following initial portion
of a list, obtained by differentiating the Rodrigues polynomial.

```math
\begin{aligned}
&1,\qquad z,\qquad (2n-1)z^2-1,\qquad z((2n-1)z^2-3),
\\ &(2n-1)(2n-3)z^4-6(2n-3)z^2+3,
\\ &z((2n-1)(2n-3)z^4-10(2n-3)z^2+15).
\end{aligned}
```

All are nonzero at $`b`$. After removing any initial factor $`z`$,
substituting $`z^2=2/3`$ and clearing powers of three, each numerator
is odd. For $`n\ge5`$ take orders $`n-5,\ldots,n`$. For $`n=3,4`$ take
orders $`-3,\ldots,2`$. Each selection gives six consecutive orders.
The residue modulo three and parity run over all six possibilities,
giving the three independent azimuthal vectors with each of the two
sign patterns on the lower triple. This proves independence and
excludes all degrees $`n\ge2`$.

By completeness and continuity, each vector field is therefore
$`v_i+M_i u`$ for a constant vector $`v_i`$ and matrix $`M_i`$. Tangency
at $`u`$ and $`-u`$ forces $`v_i=0`$ and $`M_i`$ skew-symmetric. In degree
one the sole relation among evaluation vectors has coefficients $`c_i`$.
Applying the degree-one conclusion for all coordinate harmonics to
each scalar component gives $`M_i=c_i M`$ for a common skew-symmetric
matrix. Writing $`M u=u\times w`$ proves (10).

## 3. Consequence for packing

Take a limiting law in the theorem at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>.
Almost surely in its component distribution, for any four distinct
contacts $`u_i=Ra_i`$ and any nonzero translation frequencies
$`\xi_i\in u_i^\perp`$ of their marginal fields with

```math
\sum_{i=1}^4 u_i\times\xi_i=0,
```

there is a common vector $`w`$ from a fixed countable subset of
$`\mathbb R^3`$ such that

```math
\xi_i=c_i\left(w-(w\cdot u_i)u_i\right),\quad i=1,\ldots,4.
\tag{11}
```

Indeed by Section 4 of
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/AVERAGES.md>,
each $`u_i\times\xi_i`$ lies in an enumerated countable family of
measurable tangent fields at $`u_i`$. Fix one selection of four fields
and apply (10) on the set where their sum vanishes, ignoring null sets.
Take the union over all selections and contact quadruples, which is
countable. Crossing with $`u_i`$ is invertible on its tangent plane,
giving (11). In particular the several dependencies required by
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/FOUR.md>
must all be of this form. The ambient vector may differ between
relations. The argument leaves open whether such correlations can
meet the packing inequalities.
