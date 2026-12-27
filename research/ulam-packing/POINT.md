# A pointwise energy bound for scalar contact fields

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
Separate OpenAI Codex sessions checked the main steps of this partial result on 27 December 2026.

## 1. Statement

Use the six contact directions $`u_i=Rx_i`$, numbered $`0,1,2`$ in
the upper layer and $`3,4,5`$ in the corresponding order in the
lower layer. Write $`P_i`$ for the tangent-plane projection at $`u_i`$.
Fix a unit vector $`w`$ with $`P_iw\ne0`$ for all $`i`$.

Consider a joint law of the six bounded stationary $`C^{1,1}`$ fields
of the limit argument at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>.
Assume their gradient Lipschitz constants are at most one. We require
the following properties of the law.

* It is invariant under the simultaneous shifts by $`h\times u_i`$.
  Any three fields are independent.
* The phase lists have the joint Haar distribution and the conditional
  product property for up to four fields in
  <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/PHASES.md>.
  Each label group $`W_i`$ is contained in $`\mathbb R w`$. Each field
  depends only on its scalar coordinate along $`P_i w`$.
* Write $`U_i^+=S_i`$, $`U_i^-=-I_i`$ for the two envelopes of
  <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/FOUR.md>.
  Almost surely the sums $`\sum_i U_i^\pm(0)`$ are at most $`C_\pm`$,
  respectively.

**Theorem.** If $`E=\sum_i\mathbb E|\nabla\phi_i(0)|^2>0`$, then

```math
E<\frac{C_++C_-}{2}.
\tag{1}
```

Here $`R,w`$ are fixed. No average over orientations occurs. The
proof uses the conditional essential suprema of the two envelopes
and a finite inequality between two sets of diagonal projection
entries.

## 2. Projection entries and conditional energies

Set $`n=R^{-1}w`$, $`\lambda_i=1-(x_i\cdot n)^2`$. Let $`H,G`$ be
orthogonal projections onto the column spaces of the following
matrices, respectively, and write $`h_i,g_i`$ for their diagonal
entries.

```math
\left(\frac{x_i^{\mathsf T}}{\sqrt{\lambda_i}}\right)_i,\qquad
\left(\frac{(x_i\times n)^{\mathsf T}}{\sqrt{\lambda_i}}\right)_i .
```

Put $`a_i=\mathbb E|\nabla\phi_i(0)|^2`$. For each sign, identify
the gradient of its envelope at zero with its scalar coordinate
$`p_i^\pm`$ along $`P_iw/|P_iw|`$. With $`\mathcal Z_i`$ the phase
sigma-algebra of field $`i`$, let

```math
b_i=\tfrac12\sum_\pm\mathbb E|\mathbb E[p_i^\pm\mid\mathcal Z_i]|^2,
\qquad t_i=a_i-b_i,\qquad
L=\frac{C_++C_-}{2}-\frac E2 .
```

Both $`b_i,t_i`$ are nonnegative by the envelope energy identity.

We have $`1/5\le g_i\le h_i<1`$ and $`\sum_i g_i=2`$.
Indeed the rotation shifts in scalar coordinates form the
range of $`G`$, which is contained in the range of $`H`$.
The corresponding matrix with three columns has rank two.
Its Gram matrix on the plane perpendicular to $`n`$ has largest
eigenvalue at most five. To see this, each row applied to a
vector $`v`$ measures a unit scalar component of $`v\times x_i`$,
and $`\sum_i |v\times x_i|^2\le5|v|^2`$ since
$`\sum_i x_i x_i^{\mathsf T}=I+3e_3 e_3^{\mathsf T}`$.
All rows have norm one, proving the lower bound. The range of $`H`$
contains no coordinate axis since any three $`x_i`$ are independent.

## 3. An estimate at a single contact

Drop the contact index. Write $`U=U^\pm`$ for the two envelopes,
$`V`$ for their conditional means and $`W`$ for their conditional
essential suprema given the phase list, viewed as functions of
the one real coordinate. Here $`W`$ refers to an envelope, distinct
from the label groups $`W_i`$ in Section 1. In this section use brackets for the
average over the two signs and the stationary law, evaluating at
zero. Put

```math
 \delta=\langle W-U\rangle,\qquad
 u=\langle |W'|^2\rangle,\qquad
 a=\langle |U'|^2\rangle,\qquad b=\langle |V'|^2\rangle .
```

We use $`\langle U\rangle=a/2`$, as in the envelope identities of
the four-contact argument. The functions $`U`$ are uniformly bounded
and Lipschitz, with $`U''\ge-1/2`$ distributionally, by the supporting
paraboloids in the shift argument at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TRANSFER.md>.
The same bounds hold for $`V,W`$. Indeed disintegrate the field law
given the list and take the average or essential supremum at every
rational point, then extend by the common Lipschitz estimate. The
semiconvexity follows by adding the common quadratic. Almost surely
$`U\le W`$ everywhere. Translation by any fixed scalar preserves the
joint stationary law of these objects, since the phase factor
intertwines translations and conditional laws are unique almost
everywhere. Thus derivatives at zero exist almost surely and
$`V'(0)=\mathbb E[U'(0)\mid\mathcal Z]`$ by bounded difference
quotients. In particular $`a,b`$ agree with Section 2.

We claim for every $`h\ge0`$ that

```math
 \delta+h u\ge a-\frac{b}{1+h}.
\tag{2}
```

To see this, use the opposite sign of $`W`$ to define a lower bound
for $`U`$,

```math
 T^\pm(x)=-\inf_y\left(W^\mp(y)+(x-y)^2/4\right)\le U^\pm(x).
```

In fact the common test point $`(x+y)/2`$ in the two envelopes gives
$`U^\pm(x)+U^\mp(y)\ge-(x-y)^2/4`$. The bounded Lipschitz functions
$`T`$ are again semiconvex with second derivative at least $`-1/2`$.
They satisfy

```math
 \langle T\rangle=-\langle W\rangle+u,\qquad
 \langle |T'|^2\rangle=u .
\tag{3}
```

For the calculation replace $`W`$ by a smooth convolution times a
factor slightly below one. Denote this smooth function at the
opposite sign by $`f`$. Then $`x=y+2f'(y)`$ is an increasing change
of variables onto the line and at the corresponding points
$`T(x)=-f(y)-f'(y)^2`$, $`T'(x)=-f'(y)`$. Integrate on a long interval,
take expectations and divide by the length. Moving the endpoints
by the bounded displacements has vanishing effect in this limit.
The Jacobian is $`1+2f''`$. Stationary integration by parts gives
$`\langle f f''\rangle=-\langle |f'|^2\rangle`$ and
$`\langle |f'|^2 f''\rangle=0`$, proving (3) for the approximation.
As the smoothing and scaling are removed, both functions converge
uniformly to their originals and the derivatives converge at points
of differentiability by the common semiconvexity. Bounded convergence
gives (3).

Now $`\langle U-T\rangle=a+\delta-u`$. Integrating by parts gives

```math
 a-\langle T' V'\rangle
  =\langle (U'-T')U'\rangle
  \le\tfrac12\langle U-T\rangle .
```

Here $`T'`$ is phase measurable. For the inequality, convolve $`U,T`$
with the same smooth nonnegative approximate identity, preserving
$`U\ge T`$ and $`U''\ge-1/2`$, then pass to the limit as above.
Thus $`a\le\delta-u+2\sqrt{ub}`$. Completing the square proves (2).

## 4. Two ways to use conditional suprema

Restore the contact indices and put

```math
\begin{aligned}
 B&=\sum_m h_m b_m,\\
 r_m&=\left[a_m-\left(h_m+\frac{1}{1+h_m}\right)b_m\right]_+,
 & v_m&=a_m-h_m b_m-r_m .
\end{aligned}
```

For arbitrary distinct $`i,j,k`$ we prove

```math
\begin{aligned}
 L-B&\ge v_i+r_i+r_j+r_k,\\
 L-B&\ge v_i+r_i+r_j+\sum_{m\ne i,j}g_m t_m .
\end{aligned}
\tag{4}
```

For the first inequality, fix one sign. Let $`p_m`$ be the derivative
at zero, and in each formula evaluate the envelopes at zero.
For a set $`J`$ of at most three indices containing $`i`$, keep the full
fields in $`J`$ together with all lists. Write $`q_m=p_m`$ on $`J`$,
$`q_m=V'_m`$ elsewhere. We have

```math
 C_\pm\ge \sum_{m\in J}U_m+\sum_{m\notin J}V_m+|Hq|^2 .
\tag{5}
```

Indeed translating by a fixed vector in the range of $`H`$ preserves
the law of the lists and any four complete fields. The scalar
displacements have the form $`(x_m\cdot z)/\sqrt{\lambda_m}`$.
They are compatible with the labels by taking the matrix
$`w z^{\mathsf T}`$ in the shift argument, and the conditional product
law supplies the invariance. Translate the original samples by
the negatives of these displacements, test the supporting
paraboloids at the displacements, and condition on the retained
data. Each individual summand uses at most one additional field
so its conditional value is unchanged. This gives the two sums
in (5) plus $`q\cdot y-|y|^2/4`$ for a fixed displacement vector
$`y`$ in the range of $`H`$. As in the shift argument, take a common
full-measure set for a countable dense set and maximize over $`y`$.

Choose $`J`$ by starting with $`i`$ and including each of $`j,k`$ for
which the expression inside the positive part defining $`r_m`$ is
positive. In (5) replace $`U_m,p_m`$ for every $`m\in J\setminus\{i\}`$
by $`W_m,W'_m`$. This is valid almost surely in the data consisting
of the lists and field $`i`$. Indeed given these data the other
selected fields have their independent individual conditional laws.
Their envelope values can simultaneously come arbitrarily close to
the conditional essential suprema at zero. At a differentiability
point of $`W_m`$ this forces the slopes to approach $`W'_m`$. To see
this, use
$`W_m(s)\ge U_m(0)+p_m s-s^2/4`$ at both positive and negative $`s`$,
then let $`s`$ approach zero. These facts hold on a conditional set
of full measure at almost all data.

Next condition down to field $`i`$ alone. All the other slopes now
in the expression are centered by stationarity, and every pair of
other fields retains its product law by triple independence. Thus
the off-diagonal terms of the quadratic form have zero conditional
expectation. Discard the diagonal contribution at $`i`$ and take
the essential supremum of $`U_i`$. The sum of its two essential
suprema is at least $`3a_i`$ by the range bound in the four-contact
argument. Add the two signs and divide by two. Relative to $`E/2`$
the gain at $`i`$ is at least $`a_i`$, and at each other contact the
gain is $`h_m b_m`$ if unselected or $`\delta_m+h_m u_m`$ if selected.
Inequality (2) gives at least $`h_m b_m+r_m`$ in either case for
$`m=j,k`$. Subtracting $`B`$ gives the first bound of (4).

For the second bound take $`J=\{i,j\}`$. In (5) we may add the term

```math
 \sum_{m\ne i,j}g_m\,\mathbb E[(p_m-V'_m)^2\mid\mathcal Z_m]
\tag{6}
```

to the right. In fact this is the conditional shift estimate (1)
in the cited shift argument, using its scalar coordinates. The
rotation shifts give the projection $`G`$, the additional compatible
shifts give $`H-G`$, and the residuals outside $`J`$ have zero pairwise
conditional covariance given the lists and these two complete
fields by the four-field property. The argument works separately
with the given constants $`C_\pm`$.

If the positive part at $`j`$ is active, take the same limit at the
conditional supremum of $`U_j`$. Term (6) only depends on the lists.
Otherwise simply take the conditional expectation over field $`j`$
given all lists and field $`i`$. The linear term becomes $`V_j`$ and
Jensen's inequality allows replacing $`p_j`$ by $`V'_j`$ in the
quadratic form. Now condition down to field $`i`$ and proceed as
before. Each term of (6) retains its individual expectation by
independence, giving $`g_m t_m`$ after averaging the two signs.
This proves the second bound of (4).

## 5. Allocating the primary and other contacts

Let $`\tau=49/100`$. We will verify separately the geometric bound

```math
 \sum_m [1-h_m-h_m^2(1+2\tau g_m)]_+<2 .
\tag{7}
```

We show how this proves (1). Take a probability mixture of the
two bounds (4). For a triple $`i,j,k`$ or a pair $`i,j`$, call $`i`$
the primary index. Write $`\pi_m`$ for the total probability that
$`m`$ is primary, $`s_m`$ for its total probability of being selected
in either kind of list, and give each $`m`$ probability $`\tau`$ of
being outside a selected pair in a pair trial. We seek

```math
 s_m+\tau g_m>\tfrac12,\qquad
 2\pi_m>[1-h_m-h_m^2(1+2\tau g_m)]_+ .
\tag{8}
```

Indeed put $`\ell_m=t_m-r_m`$ and omit the index for a moment.
One has $`v=\ell+(1-h)b`$ and $`0\le\ell\le h^2v`$, since
$`\ell=\min(t,h^2 b/(1+h))`$. Then

```math
 a-2hb=r+\frac{(1-2h)v+h\ell}{1-h}.
```

The coefficient $`h/(1-h)-2\tau g`$ is nonnegative, so

```math
 \frac{(1-2h)v+h\ell}{1-h}-2\tau g\ell
 \le (1-h-h^2(1+2\tau g))v .
```

The mixture of (4) gives
$`L-B\ge\sum_m(\pi_m v_m+s_m r_m+\tau g_m t_m)`$.
Using $`t_m=r_m+\ell_m`$ and (8) yields $`2(L-B)>E-2B`$,
with strictness since some $`v_m+r_m`$ is positive when $`E>0`$.

Here are details that ensure the required mixture exists. Give pairs
total mass $`\beta=3\tau/2`$ and triples mass $`\alpha=1-\beta`$.
Take each label in the pairs with total mass $`b_*=\tau/2`$,
so it is outside the pair with mass $`\tau`$ as required.
By (7) we can choose $`\pi_m`$ summing to one with the strict
lower bounds in (8) and also
$`\pi_m<\min(1/2-\tau g_m,0.377)`$. In fact the lower bound
on $`\pi_m`$ is at most $`0.37608`$ and strictly below
$`1/2-\tau g_m`$ since $`1/5\le g_m\le h_m<1`$. The proposed
upper bounds sum to at least $`6\cdot0.377-2\tau>1`$.

Choose triple inclusion masses $`w_m`$ with sum $`3\alpha`$, each
at most $`\alpha`$, and

```math
 w_m>[1/2-b_*-\tau g_m]_+ .
```

These lower bounds are at most $`0.157<\alpha=0.265`$.
Their sum is below $`3\alpha=0.795`$. If all six are positive
it is $`6(1/2-b_*)-2\tau=0.55`$, and otherwise it is at most
$`5\cdot0.157=0.785`$. Hence the choice exists. With
$`s_m=b_*+w_m`$ we have $`s_m>\pi_m`$ and the first bound of (8).

We can split the primary masses between pairs and triples.
Precisely, choose primary mass in triples in the interval
$`[(\pi_m-b_*)_+,\min(\pi_m,w_m)]`$ for each $`m`$, with total
$`\alpha`$. These intervals are nonempty by $`s_m>\pi_m`$.
The sum of the lower endpoints is at most $`\alpha`$. If at least
three are positive it is at most $`1-3b_*=\alpha`$. Otherwise the sum
is at most $`2(0.377-b_*)=0.264<\alpha`$.

The sum of the upper endpoints is at least $`\alpha`$. Indeed
$`\sum_m(\pi_m-w_m)_+\le\beta`$. If at most three terms are
positive this follows from the bound $`b_*`$ for each. Otherwise
the corresponding $`w_m`$ sum to at least $`3\alpha-2\alpha=\alpha`$.
This proves the splitting.

Finally in each family its chosen primary masses and inclusion
masses can be realized by a distribution on ordered lists. Divide
by the family mass to get probabilities. Use the primary probabilities
as the first row of a matrix and divide the remaining inclusion
probabilities equally over the other slots. Each row sums to one
and the column sums are at most one. Complete to a doubly stochastic
matrix by sharing the deficits equally among extra rows. A convex
combination of permutation matrices now realizes the distribution,
by the Birkhoff–von Neumann theorem. This proves (8).

## 6. Verifying the geometric bound

In this section $`B`$ denotes a new polynomial, replacing the energy
sum used earlier. Use the coordinates and integer polynomials in Section 4 of
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/AXIS.md>.
For clarity take $`T=(p,q,z)^{\mathsf T}`$ with entries the scalar
products of $`n`$ with $`y_1,y_2,\sqrt{2/3}\,e_3`$. Rows $`r_0,r_1,r_2`$
are $`(1,0,1),(0,1,1),(-1,-1,1)`$, and the last three repeat these
with final entry $`-1`$. In these coordinates put

```math
\begin{aligned}
J T&=(8p+4q,4p+8q,3z)^{\mathsf T},\\
L_m&=T^{\mathsf T}JT-2(r_m T)^2,\\
A_{abc}&=\det(r_a,r_b,r_c)^2\prod_{m\notin\{a,b,c\}} L_m,\\
B_{ab}&=\det(r_a,r_b,(JT)^{\mathsf T})^2\prod_{m\notin\{a,b\}} L_m .
\end{aligned}
```

Let $`A,B`$ be the respective sums over unordered triples and pairs.
Use $`A_m,B_m`$ to restrict the sums to terms containing $`m`$. Then
$`h_m=A_m/A`$ and $`g_m=B_m/B`$.
Indeed these formulas follow from the squared maximal minors of
the two matrices in Section 2 after restriction to orthonormal
coordinates on the column parameters (the plane $`n^\perp`$ for
the second matrix). The diagonal of the range projection is the
fraction of the sum of squared minors contributed by those using
the indicated row. This follows from Cauchy–Binet by scaling just
that row and differentiating the Gram determinant. For the second
matrix the corresponding two-row determinant before the row factors
is, up to sign, $`\det(x_a,x_b,n)`$. The common factors from the
coordinate changes cancel in the ratios. The denominators are
positive for the allowed directions.

Set $`D=A^2 B`$. The degree-twenty-two polynomials

```math
 P_m=50D-50A_m A B-50 A_m^2 B-49 A_m^2 B_m
```

therefore satisfy
$`P_m=50D(1-h_m-h_m^2(1+2\tau g_m))`$. It suffices to prove

```math
 \sum_m[P_m]_+<100 D .
\tag{9}
```

Permuting the three horizontal vertices, interchanging layers and
reversing $`n`$ preserve (9) up to relabeling. Thus
one may assume $`z\ge0`$, $`p\ge0`$ is the largest absolute horizontal
scalar product, and $`q`$ is the nearer to zero of the other two.
These two are nonpositive since the three sum to zero. This gives
$`p\ge-2q\ge0`$. The resulting cone is generated by

```math
(2,-1,0),\quad(1,0,0),\quad(0,0,4).
```

Write $`v=(2,-1,4)`$ for the sum of the first and last rays. It
corresponds to the excluded direction $`n=x_0`$. Use four starting
cones. Their first ray is $`v`$ and the other two are consecutive
entries of the list

```math
(2,-1,0),\quad(1,0,0),\quad(1,0,2),\quad(1,0,6),\quad(0,0,4).
```

These cones cover the domain by joining the ray $`v`$ on one edge
to the points in order along the other two edges.

On each cone substitute $`T=\xi v+\eta b+\zeta c`$ with $`b,c`$ the
other two rays and all three coefficients nonnegative. For each
monomial of degree twenty-two with exponent of $`\xi`$ at most
twenty, the sum of the positive parts of its coefficients in
the six $`P_m`$ is strictly less than 97 times its coefficient
in $`D`$. For exponents of $`\xi`$ at least twenty-one all seven
coefficients vanish.

To apply these comparisons, multiply each one by its monomial
and sum. There is a strict term since $`\eta+\zeta>0`$ for the
allowed directions and the monomials tested include both
$`\eta^{22}`$ and $`\zeta^{22}`$. Subadditivity of the positive part
gives (9), in fact with $`97`$ in place of $`100`$.

The checker at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/point-check.py>
uses the standard library of Python with assertions enabled.
It builds the degree-two forms on each cone and multiplies the
polynomials over the integers, with keys for the three exponents
in base twenty-three. No carry occurs since the total degree never
exceeds twenty-two. It checks the vanishing terms and 273 strict
comparisons per cone, 1,092 in all.
