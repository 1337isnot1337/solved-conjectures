# Independence at three oblique contacts

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on 27 December 2026.

We use the notation and hypotheses of the constant-width limit theorem
at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>
and the positive-measure rigidity lemma at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/INCIDENCE.md>.

**Theorem.** In almost every ergodic component in the constant-width
limit theorem, every three of the six fields are jointly independent.
The probability of a nonproduct component is at least $`5/8`$. In such
a component a minimal dependent set has between four and six indices
and admits the frequency relation (4) of the limit theorem.

The frequency relation alone now has examples. For instance,
$`x_1^+-x_1^-=x_2^+-x_2^-`$ in the notation before enumeration.
Crossing the rotated relation with a fixed vector gives a sum
of four tangent vectors equal to zero. We have not excluded
dependencies of this kind for a putative counterexample.

## 1. Conditioning on the original rotation

Let $`\phi_i`$ be the limiting fields and let $`\nu_i`$ be their marginal
ergodic laws in the random joint ergodic component. Represent the
fields by ambient functions constant along the normal as in the limit
theorem. We need a second pairwise independence assertion. Given $`R`$,
the random measures $`\nu_i,\nu_j`$ are independent for each $`i\ne j`$.
This concerns the variation of the component laws themselves.

First consider the fields before ergodic decomposition. For bounded
continuous field observables $`b,c`$, the values $`b(\phi_{n,i})`$ and
$`c(\phi_{n,j})`$ have the form $`B_n(u_i),C_n(u_j)`$ respectively, where
$`u_k=Rx_k`$. Along the subsequence defining the joint limit, the two
functions converge weakly in $`L^2`$ of the sphere to the respective
conditional means $`B(u_i),C(u_j)`$ given the single directions. This
follows by testing against continuous functions of those directions,
then using density and boundedness.

Put $`s=x_i\cdot x_j`$ and let $`M_s`$ be the average on the circle of
directions making scalar product $`s`$ with a given direction. This
operator is compact in $`L^2`$. Indeed it is self-adjoint and its
square has an integrable zonal kernel, since the two-step scalar
product is $`s^2+(1-s^2)\cos\theta`$ with a uniform angle $`\theta`$.
Approximation by continuous zonal kernels gives compactness of the
square by the uniform row and column integral bounds on the kernel
errors. For a weakly null bounded sequence $`v_n`$ this gives
$`\|M_s v_n\|_2^2=\langle v_n,M_s^2 v_n\rangle\to0`$.

For any continuous real $`a,d`$ on the sphere we thus have

```math
\mathbb E[a(u_i)d(u_j)b(\phi_{n,i})c(\phi_{n,j})]
 =\langle a B_n,M_s(d C_n)\rangle
 \longrightarrow \langle a B,M_s(d C)\rangle ,
```

taking real observables for convenience. The pair $`u_i,u_j`$ determines
$`R`$ continuously, since the two original vectors are nonparallel.
Linear combinations of the tests $`a(u_i)d(u_j)`$ are therefore uniformly
dense in functions continuous in $`R`$. The identity proves conditional
independence of the pair of limiting fields given $`R`$.

Each $`\nu_i`$ is almost surely a measurable function of
$`(u_i,\phi_i)`$ alone. Indeed take the decomposition map of this factor
under the translation action (3) of the limit theorem. Almost every
joint component projects to an ergodic marginal, so the map recovers
that marginal almost surely, by the fiber property of ergodic
decomposition. Therefore $`\nu_i,\nu_j`$ are conditionally independent
given $`R`$ and the conditional law of each given $`R`$ depends only on
its own direction.

## 2. Which frequencies may enter a triple?

For a marginal $`\nu_i`$ let $`\mathcal E_i`$ consist of the nonzero vectors
$`\eta=u_i\times\xi`$ for its plane frequencies $`\xi`$. These are exactly
the nonzero frequencies of the action of $`\mathbb R^3`$ on the marginal
by $`h\times u_i`$. They lie in $`u_i^\perp`$.

The countable set $`\mathcal E_i`$ admits measurable enumeration in
$`(u_i,\nu_i)`$. To detail this step, use a countable family of bounded
continuous functions on the field space dense in the sense of linear
span in $`L^2`$ for every such probability. One can use an algebra of
continuous cylinder functions separating points on the compact set of
limiting fields. For each test $`g`$ the squared $`L^2(\nu_i)`$ norm of
the projection onto frequency $`\eta`$ is the limit of the squared norms
of

```math
\frac1{(2T)^3}
\int_{[-T,T]^3}e^{-\mathrm i\,\eta\cdot h}
g\big(\phi(\cdot+h\times u_i)\big)\,dh
```

as integer $`T\to\infty`$. This follows by the mean ergodic theorem
applied to the twisted unitary representation. Equivalently, on a
difference between a vector and its translate in that representation,
the boundary-to-volume ratio forces the averages to zero. These
differences span a dense subspace of the orthogonal complement of the
invariants. Thus membership in the frequency set is Borel by testing
for a positive limit for some $`g`$. Here the set of invariant laws
for the given action is Borel by using rational translations and
continuous tests. Each section is countable by orthogonality and
separability. The Lusin–Novikov theorem on Borel relations with
countable sections gives the enumeration. See Kechris, *Classical
Descriptive Set Theory*, Theorem 18.10, also cited at
<https://www.pma.caltech.edu/documents/7948/CBER.pdf#page=18>.
Use zero outside the domain of each partial enumeration function.

Fix distinct $`i,j,k`$. If there is a resonance

```math
\eta_i+\eta_j+\eta_k=0,\qquad \eta_l\in\mathcal E_l,
\tag{1}
```

then $`\eta_i\cdot u_k+\eta_j\cdot u_k=0`$. We show that almost surely
all possible $`\eta_i`$ in (1) lie in a countable set depending only on
$`u_i`$. Take any one enumeration entry at each of $`i,j`$. Conditional on
$`R`$ these entries are independent. Hence if their projections sum to
zero, almost surely both projections are atoms of their respective
conditional distributions.

For fixed $`u_i`$, the distribution $`\lambda`$ of the entry at $`i`$
depends only on $`u_i`$. Its nonatomic part has nonatomic projection
along almost every $`u_k`$ of the prescribed scalar product with $`u_i`$.
Indeed take two independent samples of this part if nonzero, normalized
to a probability. They are distinct almost surely, and their difference
in $`u_i^\perp`$ has zero scalar product with at most two azimuths of
$`u_k`$. Fubini gives zero probability of equal projections for almost
every azimuth. Thus, up to a null set, an entry projecting to an atom
must itself be an atom of $`\lambda`$. This uses the uniform conditional
azimuth given $`u_i`$. Taking a countable union over pairs of entries
and permuting the roles proves the assertion for all three indices.

The atoms of the entry distributions can be measurably enumerated
as functions of the one direction by the same Lusin–Novikov theorem.
Indeed the mass at a variable point is Borel by taking limits of masses
of open balls shrinking to the point. We can take Borel conditional
distributions since the spaces are standard Borel. Use zero for missing
entries and for any exceptional values outside the tangent plane.

## 3. Excluding (1) and counting components

If (1) occurred with positive probability, a fixed choice among the
countably many triples of these atom functions would satisfy the
vector equation with three nonzero entries on a positive-measure
set of rotations. The rigidity lemma rules this out. To check its
hypotheses, the possible pairwise scalar products among the six
directions are $`1/2,-1/3,-5/6`$. None is a product of two numbers
from this list, so none of the projected pairs is orthogonal.
If two vectors use the same horizontal vertex $`y_i`$, they span
the vertical direction and $`y_i`$, and the third is outside their
plane. Otherwise any linear dependence would have equal coefficients
by the horizontal projections. Three signs cannot sum to zero, so
the vertical components rule this out as well.

By Section 6 of the limit theorem, any minimal dependent subset of
size three in an ergodic component would force (1). Pairwise
independence holds almost surely already, so the six fields are
three-wise independent in almost every component.

Use $`A_i,e_i,E`$ from Section 5 of the limit theorem. Condition both
inequalities (9) there on any pair of fields $`i,j`$. The remaining
single-field terms have their original means by three-wise independence.
The two chosen fields are independent, so their essential endpoints
add. Subtraction as in that section gives

```math
2 A_i+2 A_j+\sum_{k\notin\{i,j\}}e_k\le24.
```

Sum over all fifteen pairs. Each half range appears five times and each
remaining energy ten times. Since $`2 A_i\ge3e_i`$, we get
$`25E\le360`$ or $`E\le72/5`$. Product components still have $`E\le8`$
and the overall mean is $`12`$. Consequently the mass of nonproduct
components is at least $`(12-8)/(72/5-8)=5/8`$, as claimed.
