# Several dependencies among four contacts are necessary

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on 27 December 2026.

Assume the sequence of bodies of constant width in the theorem at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>.
Take any of its limiting laws and the ergodic decomposition there.
We also use independence of every triple from
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TRIPLE.md>.

In a component draw a graph on the six contact labels. Put an edge
between $`i`$ and $`j`$ precisely if **the other four fields** are not
jointly independent. A balanced cut means a partition into two triples
with every edge crossing the partition.

**Theorem.** There is an absolute $`\epsilon>0`$ such that on a set
of components of probability at least $`\epsilon`$ the graph has no
balanced cut. In particular, on these components there are at least
three distinct dependent quadruples. Each one has a relation among
four nonzero translation frequencies as in (4) of the limit theorem.

Equivalently, for every partition of the six contacts into two triples,
one of the triples is dependent with some single field on the opposite
side. This holds simultaneously for all ten partitions on the same
set of components.

A relation between just four directions is possible. The theorem
requires several such relations, with restrictions on where they can
occur. It does not exclude all such patterns.

## 1. The gradients of the two envelopes

Use the planar notation of Section 3 of the limit theorem. For a
bounded stationary $`C^{1,1}`$ field $`\phi`$ with gradient Lipschitz
constant at most one, write

```math
S(x)=\sup_y\{\phi(y)-|x-y|^2/2\},\qquad
I(x)=\inf_y\{\phi(y)+|x-y|^2/2\}.
```

Let $`m,M`$ be the essential endpoints of $`\phi(0)`$ and
$`e=\mathbb E|\nabla\phi(0)|^2`$. We will use

```math
\mathbb E(S(0)-I(0))=e,\qquad
\mathbb E\big(|\nabla S(0)|^2+|\nabla I(0)|^2\big)=2e.
\tag{1}
```

The first identity is (10) of the limit theorem. For the second,
use the penalty $`|x-y|^2/(2t)`$ with $`0<t<1`$ as in that proof. The
optimizers $`y_\pm`$ are unique, and the two gradients at $`x`$ are
$`\nabla\phi(y_\pm)`$. This follows by differentiating in $`x`$ at an
optimizer, or by using the optimizers for nearby arguments as tests
in each other's variational formulas. At $`x=0`$ the calculation there
with the two Jacobians gives an expected sum of squared lengths $`2e`$
for every such $`t`$. For a nonsmooth field first mollify as there.
At fixed $`t<1`$ uniform convergence of the fields and uniqueness of
the optimizers give convergence of the optimizing points on the
common bounded search disk. The gradients converge uniformly too.

Both envelopes at $`t=1`$ are Lipschitz since the original field is,
by translating the test points. Almost surely they are differentiable
at zero by stationarity and Rademacher's theorem. At any such point
the optimizers are unique since testing each optimizer forces the
gradient to equal $`y_+-x`$ for $`S`$ and $`x-y_-`$ for $`I`$. Therefore
as $`t\uparrow1`$ the optimizers converge there and bounded convergence
gives the second identity in (1).

For every maximizing $`y`$ in $`S(x)`$, the first-order condition gives
$`p=\nabla\phi(y)=y-x`$. At $`y+p`$ Taylor's lower bound for $`\phi`$
gives $`\phi(y+p)\ge\phi(y)+|p|^2/2`$. Applying this also to the
negative field gives almost surely

```math
|\nabla S(0)|^2\le M-S(0),\qquad
|\nabla I(0)|^2\le I(0)-m.
\tag{2}
```

Almost surely all values of $`\phi`$ are in $`[m,M]`$ by continuity and
stationarity. Taking expectations and using (1) recovers
$`M-m\ge3e`$. If $`M-m=3e`$, both inequalities in (2) are equalities
almost surely.

We will need an upper bound on the expectation of the first gap in
(2) when equality holds. Suppose $`M-S(0)\le b`$ almost surely. Then

```math
\mathbb E|\nabla S(0)|^2\le b-\mathbb E(M-S(0)).
\tag{3}
```

In fact $`S(x)+|x|^2/4`$ is convex. Given an optimizing $`y`$ at $`x`$,
use $`y+h/2`$ as test at $`x+h`$ and Taylor's lower bound at $`y`$. This
gives $`S(x+h)\ge S(x)+(y-x)\cdot h-|h|^2/4`$. Thus $`S`$ has Laplacian
at least $`-1`$ in the plane, in the sense of distributions. Smooth
$`S`$ by a nonnegative compactly supported probability mollifier.
The smoothing $`V`$ retains $`V\ge M-b`$ and $`\Delta V\ge-1`$.
Stationarity and integration by parts in expectation give

```math
\mathbb E|\nabla V(0)|^2
=-\mathbb E[(V(0)-M+b)\Delta V(0)]
\le \mathbb E[V(0)-M+b].
```

Pass to the limit by bounded convergence of the gradients at almost
every point and stationarity, proving (3). In particular, in the
equality case $`M-m=3e`$, the expectation of $`M-S(0)`$ is at most
$`b/2`$. The same assertion applies to $`I(0)-m`$ by negating the field.

## 2. What a balanced cut would imply

Fix the directions $`u_i`$ in a component and write $`S_i,I_i`$ for
the two envelopes. Almost surely, simultaneously for every $`h\in\mathbb R^3`$,

```math
\sum_i S_i(h\times u_i)\le12,\qquad
\sum_i I_i(h\times u_i)\ge-12 .
\tag{4}
```

This follows from (9) of the limit theorem by the translation
invariance, using a countable dense set and continuity.

Suppose the graph admits a balanced cut with sides $`T`$ and $`T'`$.
The three fields in $`T`$ are independent. They are jointly independent
of each individual field outside $`T`$, because for each such fourth
field the two omitted labels are both in $`T'`$. The same statements
hold upon exchanging the sides.

Let $`m_i,M_i,e_i`$ denote the individual marginal quantities in
Section 1 and put $`E=\sum_i e_i`$. Condition (4) at $`h=0`$ on the three
fields in $`T`$. The three remaining terms are replaced by their
individual means. Since $`S_i(0)\ge\phi_i(0)\ge I_i(0)`$ and the three
chosen fields are independent, we obtain

```math
\sum_{i\in T}M_i+\sum_{j\in T'}\mathbb E S_j(0)\le12,\qquad
\sum_{i\in T}m_i+\sum_{j\in T'}\mathbb E I_j(0)\ge-12.
\tag{5}
```

Subtract and use (1) to get
$`\sum_{i\in T}(M_i-m_i)+\sum_{j\in T'}e_j\le24`$.
Adding the reverse-side version gives
$`\sum_i(M_i-m_i)+E\le48`$. By (2) and (1) we have $`E\le12`$.

We show that equality is impossible. Suppose $`E=12`$. Then
$`M_i-m_i=3e_i`$ for every $`i`$, and both inequalities in (5) are
equalities. Put

```math
D=\sum_i M_i-12=\sum_{j\in T'}\mathbb E(M_j-S_j(0))\ge0 .
\tag{6}
```

Condition on all three $`\phi_i(0)`$, $`i\in T`$, being within $`1/n`$
of their respective upper endpoints. This event has positive probability
by independence. Take a weak limit of a subsequence of the resulting
laws on the six fields. Such a limit exists by the uniform bounds
and local $`C^1`$ compactness in the limit theorem. Every remaining
single-field marginal is unchanged, although the three remaining fields
need no longer be independent. The original inequalities (4) are closed
conditions because the suprema and infima for each argument can be
taken in bounded disks, with a common bound. In the new law
$`S_i(0)=M_i`$ for $`i\in T`$. By equality in (5), the first sum in (4)
at zero has expectation twelve. Thus it equals twelve almost surely.

For $`i\in T`$ the choice $`y_i=0`$ maximizes the envelope at zero.
For $`j\in T'`$ let $`y_j`$ be its maximizing point at zero. It is unique
almost surely by the unchanged marginal and equals $`\nabla S_j(0)`$.
Insert the same six test points in (4) at arbitrary $`h`$. Since at zero
their sum reaches the upper bound, the linear term in $`h`$ vanishes.
Therefore almost surely in this new law

```math
\sum_{j\in T'} u_j\times y_j=0,\qquad
\sum_{j\in T'}|y_j|^2=D .
\tag{7}
```

The second identity follows by subtracting the sum of the three
envelope values from the sum of their upper endpoints and using
equality in (2) in each unchanged marginal.

For three vectors $`w_j\perp u_j`$ adding to zero one has
$`|w_j|^2\le(2/3)\sum_l |w_l|^2`$ by Cauchy–Schwarz. Equality with
positive total would force the other two vectors to be equal to
$`-w_j/2`$. This would give a nonzero vector perpendicular to all three
$`u_j`$, impossible by their linear independence. By compactness on the
unit sphere of the space of such triples, and the finite list of
directions up to rotation, there is a fixed $`\beta<2/3`$ that works in
place of $`2/3`$. Apply this to $`w_j=u_j\times y_j`$ in (7). These
vectors have lengths $`|y_j|`$.

Consequently each unchanged marginal satisfies $`M_j-S_j(0)\le\beta D`$
almost surely. Apply (3) and equality in (2). The expected gap at
each of the three remaining fields is at most $`\beta D/2`$.
By (6) this gives $`D\le3\beta D/2`$, so $`D=0`$.
Apply the entire argument to the negative fields, interchanging
$`S`$ and $`-I`$. This also gives $`-\sum_i m_i-12=0`$.
But these two nonnegative totals add to
$`\sum_i(M_i-m_i)-24=3E-24=12`$. This is the contradiction.

## 3. A uniform gap and the probability bound

There is a uniform $`\eta>0`$ such that components admitting a balanced
cut have $`E\le12-\eta`$. Otherwise take a sequence approaching twelve,
fixing the sides of the cut along a subsequence. Rotate coordinates
so that $`u_i=x_i`$ throughout. The fields have a common absolute bound,
a common gradient bound and gradient Lipschitz constant at most one by
(5) and (6) of the limit theorem. The joint laws therefore have a weakly
convergent subsequence in the local $`C^1`$ topology. Invariance under
(3) of the limit theorem, the two inequalities (4) above and the
product laws on all specified subcollections persist under weak limits.
The energies converge by bounded continuity of the gradients at zero.
Section 2 applies to the limit since it required no ergodicity, only
stationarity, these inequalities and the indicated independence.
It excludes equality, proving the gap.

By Section 3 of the triple-independence result, almost all components
have $`E\le72/5`$. The mean over components is twelve. If $`p`$ is the
probability that the graph has no balanced cut, it follows that

```math
12\le (1-p)(12-\eta)+p\,72/5,\qquad
p\ge\frac{\eta}{12/5+\eta}>0 .
```

A graph on six vertices with at most two edges always has a balanced
cut. For adjacent edges put their common endpoint on one side and the
other endpoints on the other, then distribute the isolated vertices.
For disjoint edges split each pair and add one isolated vertex per
side. Thus there must be at least three dependent quadruples on the
specified set. Each is minimal by three-wise independence, so Section 6
of the limit theorem supplies the frequency relations.
