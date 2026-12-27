# A two-dimensional field is necessary at some oblique contact

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on 27 December 2026.

Use the hypotheses, the limiting fields $`\phi_i`$ and the ergodic
decomposition of the constant-width argument at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>.
A field is called one-dimensional here if the span of its gradients at
all points of its tangent plane has dimension at most one. This includes
constant fields. The line may depend on the field.

**Theorem.** In almost every component where all six fields are
one-dimensional almost surely, their total mean squared gradient
$`E`$ is strictly less than twelve. In particular the limiting law
must give positive probability to fields with gradients spanning
the whole plane at one or more of the six contacts.

The estimates used below include the pointwise inequality proved at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/POINT.md>.
The directions of the one-dimensional fields need not be projections of a
fixed vector. We will derive the relevant alignment from dependence
between the contacts themselves.

## 1. Which quadruples can be dependent?

Let $`x_i`$ be the six oblique reference contacts, $`u_i=Rx_i`$ for a
uniform rotation $`R`$ and $`P_i`$ the projection onto $`u_i^\perp`$.
Use the common countable rational subspace $`W`$, its label groups
$`W_i`$ and the phase theorem at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/PHASES.md>.
Discard the null set where the input conclusions fail. We may
also assume that at every $`i`$ no nonzero element of $`W`$ projects
to zero and no two linearly independent elements of $`W`$ have
parallel projections. Indeed this excludes only countably many
points and great circles for each $`u_i`$.

Work in a component where each field is one-dimensional. The span of
all its gradients is measurable, by continuity and a countable dense
set of arguments. It is invariant under translations. By ergodicity
this span is deterministic within the component at each label.
Consequently every plane frequency must lie in that span, since
the perpendicular translations act trivially. Thus every nontrivial
$`W_i`$ is contained in a unique line in three-space. If it contains
a nonzero $`w`$, the field depends only on the coordinate along $`P_i w`$.

If some quadruple of fields is dependent, its four nontrivial
groups must all lie on the same line. In fact conditional independence
given all phase lists, with each conditional law using only its own
list, implies dependence of those four lists. By their Haar law,
some product of their characters is trivial jointly without all
four factors being trivial separately. To see this directly, test
the joint and product laws against finite products of powers of the
individual coordinates. Such tests determine the law by uniform
approximation, and each test has Haar integral zero or one. At each
index combine the labels in the product to obtain $`w_i\in W_i`$.
The joint triviality is

```math
\sum_i w_i x_i^{\mathsf T}=0 ,
```

where the sum is over the four indices. At least one $`w_i`$ is
nonzero. Any three reference directions are linearly independent.
The four therefore have a single relation up to scale, with every
coefficient nonzero. Applying this observation to each coordinate
of the $`w_i`$ gives the stated common line.

## 2. Reducing to one line

If no line occurs at five or more labels, there is at most one
dependent quadruple. Indeed two different quadruples would share
at least two labels, forcing their common lines to coincide. Then
the graph of omitted pairs has at most one edge. It has a balanced
cut, so $`E<12`$ by the argument at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/FOUR.md>.

Otherwise take a unit vector $`w`$ on a line supporting the nontrivial
groups of at least five labels. We have $`P_iw\ne0`$ at all six by
the countable exceptional set already excluded. If all six fields
depend only on the coordinates along $`P_iw`$, the label groups at
all six are contained in $`\mathbb R w`$, by the projection property
above. When $`E=0`$ the conclusion is immediate. Otherwise apply
the pointwise inequality with both upper bounds equal
to twelve. It gives $`E<12`$.

There is just one remaining possibility. At the sixth contact $`s`$
the field depends on one direction different from the line of $`P_s w`$.
The change of arguments by $`t w\times u_i`$ fixes the other five
fields and translates the sixth in its active coordinate by a
nonzero multiple of $`t`$. The marginal law at $`s`$ is ergodic for this
action since on this field the action realizes every translation.
Consequently this field is independent of the other five jointly.
For instance the conditional expectation of any bounded observable
of those five given the sixth field is invariant under this action,
so it is constant. This argument also works if the group $`W_s`$
is trivial.

For the signs $`+`$ and $`-`$ write $`U_i^\pm=S_i,-I_i`$ respectively for
the two envelopes in the four-contact argument. Set

```math
a_s=\mathbb E|\nabla\phi_s(0)|^2,\qquad
C_\pm=12-\operatorname{ess\,sup} U_s^\pm(0).
```

By independence, after replacing field $`s`$ by the identically zero
field the new six fields satisfy the two contact inequalities with
upper bounds $`C_\pm`$ at zero. They retain translation invariance
under the rotation action, so the inequalities hold at all its
shifts simultaneously by continuity. They retain independence of
any three fields. The phase hypotheses hold with the list at $`s`$
replaced by the trivial one. Indeed projection of the Haar law
for the six lists gives the Haar law for the other five. The
conditional product identities for up to four of the remaining
fields persist upon dropping the list at $`s`$, since their individual
kernels use only their own lists. The constant field adds a
deterministic factor to any of these identities.

All six fields now have the required scalar form. If $`E-a_s>0`$ the
pointwise inequality gives

```math
E-a_s<(C_++C_-)/2\le12-3a_s/2 ,
```

using the range bound of Section 1 of the four-contact argument.
If $`E-a_s=0`$, nonnegativity of $`C_++C_-`$ follows already by adding
the two contact bounds at zero, since $`S_i\ge I_i`$. Thus $`a_s\le8`$
in this case. Both cases give $`E<12`$.

By the limit theorem the expectation of $`E`$ over components is
twelve. If all fields were one-dimensional almost surely, the strict
component bound would contradict this identity. This proves the
theorem.
