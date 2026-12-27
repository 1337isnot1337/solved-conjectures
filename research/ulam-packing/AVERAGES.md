# Weak continuity of a trilinear average over rotations

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on 27 December 2026.

Let $`a_1,a_2,a_3`$ be linearly independent unit vectors in $`\mathbb R^3`$.
Assume all pairwise inner products are nonzero. At each vector suppose
the projections of the other two to its tangent plane are not orthogonal.
Write $`u_i=Ra_i`$ for a uniformly random rotation $`R`$, and use probability
area measure on the unit sphere.

**Theorem.** Suppose $`f_{i,n}`$ are uniformly bounded measurable functions
on the sphere and $`f_{i,n}\rightharpoonup f_i`$ weakly in $`L^2`$ for
$`i=1,2,3`$. For every integrable function $`b`$ of the rotation,

```math
\int b(R)\prod_{i=1}^3 f_{i,n}(Ra_i)\,dR
\ \longrightarrow
\ \int b(R)\prod_{i=1}^3 f_i(Ra_i)\,dR.
\tag{1}
```

For the packing application, the theorem prevents an extra dependence
among the three marginal ergodic laws chosen at a random rotation.
In particular we can reduce each required four-field frequency
relation to measurable functions of the individual directions. The
theorem concerns triples. It cannot be applied directly to four
contacts satisfying a linear relation.

For brevity put
$`T(f,g,h)=\int f(u_1)g(u_2)h(u_3)\,dR`$.
We can work with real functions by multilinearity.

## 1. Three elementary estimates

**A product estimate.** We use the following instance of a
nonlinear Loomis–Whitney bound, for which there is a short direct proof.

```math
|T(f,g,h)|\le C\|f\|_2\|g\|_2\|h\|_2.
\tag{2}
```

Restrict rotations to a sufficiently small patch, take absolute values,
and condition on $`u_3`$. Use Cauchy–Schwarz on the sphere against $`|h|`$.
In the squared norm of the conditional integral, the two rotations
are $`R`$ and $`R'=R A_t`$, with $`A_t`$ rotation through $`t`$ about $`a_3`$.
Both rotations are in the patch, so $`|t|`$ is small modulo $`2\pi`$.
After dropping the patch restrictions, the square in question is
bounded by the integral over $`R`$ and small $`t`$ of

```math
|f(Ra_1)g(R'a_2)|\,|f(R'a_1)g(Ra_2)|.
```

Apply Cauchy–Schwarz to these two factors. The first pair of directions
has scalar product $`a_1\cdot A_t a_2`$, whose derivative at zero is
nonzero by linear independence. It therefore has bounded density for
a sufficiently short interval of $`t`$, and conditional on the scalar
product the pair is uniformly rotated. Two independent uniform
directions have uniform scalar product on $`[-1,1]`$ and the same
conditional law. Thus the first squared factor has integral bounded
by $`C\|f\|_2^2\|g\|_2^2`$. The other does too, reversing $`t`$. Cover
the rotation group by finitely many such patches to get (2).

**A circle bound.** Let $`M_{\cos t}`$ average on the circle of spherical
radius $`t`$. On spherical harmonics of degree $`\ell`$ its multiplier is
the Legendre polynomial $`P_\ell(\cos t)`$, with $`P_\ell(1)=1`$. We use
the classical estimate

```math
|P_\ell(\cos t)|\le \frac{C}{\sqrt{\ell\sin t}}
\qquad (0\lt t<\pi,\ \ell\ge1).
\tag{3}
```

For a verification let $`v(t)=\sqrt{\sin t}\,P_\ell(\cos t)`$.
The Legendre equation gives $`v''+a v=0`$ with
$`a=(\ell+1/2)^2+1/(4\sin^2 t)`$. On $`(0,\pi/2)`$ the derivative of
$`v^2+(v')^2/a`$ is $`-a'(v')^2/a^2\ge0`$. At the midpoint,
$`|P_\ell(0)|\le C/\sqrt\ell`$ and $`|P_\ell'(0)|\le C\sqrt\ell`$
by the elementary identities $`P_{2m}(0)=(-1)^m\binom{2m}{m}/4^m`$,
$`P_{2m+1}(0)=0`$, $`P_\ell'(0)=\ell P_{\ell-1}(0)`$ and the central
binomial coefficient bound. This proves (3) by reflection.

**Separated degrees.** Suppose $`f`$ has harmonic degrees at least
$`N\ge1`$ and $`h`$ has degree at most $`m`$. Then

```math
|T(f,g,h)|\le
C\left(\frac{m+1}{N}\right)^{1/4}\|f\|_2\|g\|_2\|h\|_\infty .
\tag{4}
```

On the circle of rotations fixing $`u_2`$, the third factor is a
trigonometric polynomial of degree at most $`m`$. Thus we may project
the first factor onto angular frequencies $`|k|\le m`$ on that circle.
Write $`Q`$ for the projection applied on all these fibers. Its squared
integral norm on $`F(R)=f(Ra_1)`$ is at most

```math
2\int_{-\pi}^\pi\Phi_{2m+2}(t)
\int F(R)F(R B_t)\,dR\,\frac{dt}{2\pi},
```

where $`B_t`$ is rotation about $`a_2`$ and
$`\Phi_j(t)=\sin^2(jt/2)/(j\sin^2(t/2))`$ is the Fejér kernel.
Indeed the Fourier coefficients $`(1-|k|/j)_+`$ of this kernel are
at least $`1/2`$ through order $`m`$ for $`j=2m+2`$ and nonnegative
elsewhere. With $`s=a_1\cdot a_2`$, the inner integral equals
$`\langle f,M_{\cos\theta}f\rangle`$, where
$`\cos\theta=s^2+(1-s^2)\cos t`$. Since $`0<|s|<1`$, we have
$`\sin\theta\ge c|t|`$ for $`|t|\le\pi`$. By (3) the absolute value is
at most $`C(N|t|)^{-1/2}\|f\|_2^2`$. Integrating against the bound
$`\Phi_j(t)\le C\min(j,1/(jt^2))`$ proves
$`\|QF\|_2^2\le C\sqrt{(m+1)/N}\|f\|_2^2`$. Another Cauchy–Schwarz
gives (4).

## 2. Three functions of comparable high degrees

We first prove

```math
T(g_{1,n},g_{2,n},g_{3,n})\longrightarrow0
\tag{5}
```

whenever the functions are uniformly bounded and have harmonic
degrees in $`[c N_n,C N_n]`$ for positive fixed $`c,C`$ and $`N_n\to\infty`$.
Take the joint laws of $`R`$ and of the fields on $`u_i^\perp`$

```math
\psi_{i,n}(z)=g_{i,n}(\exp_{u_i}(z/N_n)).
```

As in Section 2 of
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>,
extend by orthogonal projection to the ambient space.
The bounds for the first and second spherical derivatives of $`g_{i,n}`$
are $`O(N_n)`$ and $`O(N_n^2)`$. Indeed on each great circle the functions
are trigonometric polynomials of degree at most $`\lceil C N_n\rceil`$.
Use the circle Bernstein inequality twice, or the reproducing
Fejér difference and its derivative bound from Section 5 of
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/ROUGHNESS.md>.
Great-circle second derivatives are the quadratic forms of the
spherical Hessian.

It follows that every subsequence has a further joint limit in law,
with the functions in local $`C^1`$. The limit is invariant under the
action shifting all arguments by $`h\times u_i`$ with $`R`$ fixed, by
replacing $`R`$ by a rotation of angle $`|h|/N_n`$ times $`R`$ as in the
limit theorem. In its ergodic decomposition the three fields are
independent in almost every component. We spell out why the earlier
arguments apply without a packing or curvature hypothesis.

* The conditional marginal law at index $`i`$ given $`R`$ depends only
  on $`u_i`$ by averaging continuous tests over the rotation fiber.
  The proof of Section 4 of the limit theorem gives line ergodicity
  along the directions $`u_j\times u_i`$ in almost every component and
  hence pairwise independence there. It uses only the translation
  invariance and this marginal property.
* If dependence remained in a component, Section 6 of that theorem
  gives a relation $`\eta_1+\eta_2+\eta_3=0`$ among nonzero frequencies
  $`\eta_i\perp u_i`$. Sections 1 and 2 of
  <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TRIPLE.md>
  apply since the fields before passage to the limit are deterministic
  functions of the individual directions. They use only compactness
  of the two-direction averaging operator, ergodic decomposition and
  the conditional azimuth. Thus any positive probability of dependence
  would give a positive-measure relation of three measurable nonzero
  tangent vectors, each a function only of its own direction. This is
  excluded by the lemma in
  <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/INCIDENCE.md>
  under precisely the geometric assumptions here.

In almost every component the value of each limiting field at zero
has mean zero. To see this, average the field on a planar circle of
fixed radius $`L>1`$ centered at zero. Before taking the limit this
quantity is $`(M_{\cos(L/N_n)}g_{i,n})(u_i)`$, of squared integral
norm at most $`C'/L`$ for all sufficiently large $`n`$ by (3).
The same bound holds for the second moment of the circle average
in the limit by bounded continuity, using local frames or uniform
angular integration in the moving planes. Conditional on the ergodic
component its mean equals that at zero by stationarity. Jensen's
inequality and $`L\to\infty`$ give the assertion. Independence in the
component now gives zero expectation for the product of the three
values. This proves (5) along every converging subsequence, hence
in general. In particular the convergence is uniform over all triples
of polynomials with the specified common bounds at the given scale,
by the sequence criterion.

## 3. Passing to arbitrary bounded inputs

Let $`D_N(u,v)`$ be the reproducing kernel of the harmonics through
degree $`N`$ and let $`P^{[N]}`$ have kernel

```math
\frac{D_{2N}(u,v)D_N(u,v)}{(N+1)^2}.
```

It fixes every spherical polynomial of degree at most $`N`$, since
multiplication by $`D_N(u,\cdot)`$ gives degree at most $`2N`$ and
$`D_N(u,u)=(N+1)^2`$ by rotation invariance and dimension. The image
has degree at most $`3N`$. The operator norms in the uniform and
integral norms are at most two by Cauchy–Schwarz on the two kernels,
whose row norms in $`L^2`$ are $`2N+1`$ and $`N+1`$. Thus the $`L^2`$
operator norm is at most two as well.

Write $`P_j=P^{[2^j]}`$ for $`j\ge0`$, put $`P_{-1}=0`$ and
$`B_j=P_j-P_{j-1}`$. For $`j\ge1`$ the degrees of $`B_j f`$ lie in
$`(2^{j-1},3\cdot2^j]`$ by reproduction and self-adjointness.
The operators are uniformly bounded, so by orthogonality and bounded
overlap of these ranges, including the initial block,

```math
\sum_{j\ge0}\|B_j f\|_2^2\le C\|f\|_2^2 .
\tag{6}
```

We claim that, uniformly over triples bounded by one,

```math
T(f,g,h)-T(P_J f,P_J g,P_J h)\longrightarrow0
\qquad (J\to\infty).
\tag{7}
```

Expand first with a common finite upper cutoff larger than $`J`$.
The resulting estimates are independent of that cutoff, and $`P_j f`$
converges to $`f`$ in $`L^2`$ by density and reproduction. Thus (2)
allows passage to the limit. Sort the three block indices as
$`j\ge k\ge l`$, with ties settled by the original order of the inputs.
It suffices to bound the tail $`j>J`$ in each of the six orderings.
Rename the inputs in this order as $`f,g,h`$, and the directions
accordingly.

Terms with $`k\le j-4`$ vanish. The other two polynomials have sum
of degrees at most $`6\cdot2^{j-4}<2^{j-1}`$. Conditional on $`u_1`$,
their product averages to a polynomial of at most this sum of degrees
in $`u_1`$. Indeed write each of $`u_2,u_3`$ as a fixed multiple of $`u_1`$
plus a uniformly rotated tangent component, with a fixed angle between
the two tangent components. Odd tangent moments vanish. For even
moments expand the two tangent vectors in the circular basis
$`e\pm\mathrm i\,u_1\times e`$ with $`e`$ unit and perpendicular to $`u_1`$.
The only surviving tensors have equal counts of the two signs, since
the basis vectors acquire opposite phases. Pair opposite signs. Their
tensor product is the tangent projection $`I-u_1u_1^{\mathsf T}`$ plus
or minus $`\mathrm i`$ times the matrix of cross product with $`u_1`$,
of degree at most two. This proves the degree bound and the vanishing.

We therefore have $`j-3\le k\le j`$. Fix an integer $`A\ge5`$ and take
$`J>A`$. For each allowed ordered pair $`j,k`$ sum the terms with
$`l\le j-A`$ before estimating. The third input becomes $`P_{j-A}h`$,
with no ordering ambiguity. By (4) the resulting absolute value is
at most

```math
C2^{-A/4}\|B_j f\|_2\|B_k g\|_2 .
```

By (6) and Cauchy–Schwarz the sum over $`j,k`$ is $`O(2^{-A/4})`$.

For the rest fix the two offsets $`j-k,j-l`$ in their finite ranges.
If one of the three block norms in $`L^2`$ is at most $`\alpha>0`$,
use (2) and sum the product of the other two norms using (6). This
part of the sum is $`O(\alpha)`$ for the fixed offsets. There are at
most $`C/\alpha^2`$ remaining triples of indices by (6). Each of their
integrals tends uniformly to zero as $`J\to\infty`$ by (5), since the
three uniform norms are bounded by four and the degree ratios are
bounded in terms of $`A`$. First send $`J`$ to infinity, next $`\alpha`$
to zero and finally $`A`$ to infinity. This proves (7).

For any fixed cutoff the three finite-dimensional projections of
the weakly converging inputs converge in norm. This and (7) prove
(1) for $`b=1`$ since the limits inherit the uniform bounds. Products
of continuous factors in the three directions can be absorbed into
the inputs. Their linear span is dense in the continuous functions
of $`R`$ by Stone–Weierstrass, since two of the directions already
determine the rotation. Approximation in $`L^1`$ gives (1) as stated.

## 4. A consequence for dependent quadruples

In the setting of the constant-width limit, given $`R`$ the three random
marginal component laws at any three distinct contacts are independent.
Indeed apply (1) to the three deterministic functions obtained by
evaluating bounded continuous field observables in (2) of the limit
theorem. They converge weakly in $`L^2`$ of the sphere along the chosen
subsequence by the argument in Section 1 of the triple-independence
result. This proves conditional independence of each triple of fields
given $`R`$. The marginal component laws are measurable functions of
the individual direction and field, giving the assertion.

Consequently in every four-term relation
$`\eta_i+\eta_j+\eta_k+\eta_l=0`$ among nonzero frequencies of four
different fields, almost surely the vectors come from countable sets
depending only on their individual directions. Use the measurable
enumerations of Section 2 of the triple-independence result and project
onto $`u_l`$. The three remaining scalar entries are independent given
$`R`$. Almost surely if their sum is zero they are all atoms of their
conditional distributions, by conditioning on each pair in turn.
As in the triple argument, at a uniform azimuth the projection of a
nonatomic distribution on $`u_i^\perp`$ has no atoms, by testing two
independent samples. Each of these three entries must therefore arise
from a vector atom of the law at its individual direction. Project onto
another direction to cover the last entry. Taking the countable union
of exceptional sets proves the assertion simultaneously for all
relations.

In particular, since the graph in
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/FOUR.md>
has no balanced cut on a set of positive probability, some fixed such
graph and fixed measurable choices of the four necessary tangent
vectors for each of its edges must satisfy all those relations on a
common positive-measure set of rotations. This follows from the finite
number of graphs and countable choices of atoms. A vector chosen at
one direction for one relation need not be the same as the one chosen
there for a different relation. Deciding which of these simultaneous
relations are compatible with the two packing inequalities remains open.
