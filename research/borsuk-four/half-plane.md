# A minimizing diameter chord with neighbours in a transverse half-plane

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/2498>.
OpenAI Codex developed this argument for Cinna Davis's project.
This partial result was checked by a second Codex session on
27 December 2026, including the extension allowing unit triangles.
Both sessions used the external angular calculation in Section 5
without rechecking its full arithmetic.

Let $`X`$ be a compact set of diameter one in Euclidean four-space,
with $`|x|^2\lt 1/3`$ for all $`x\in X`$. Let $`N(x)`$ be its set of
neighbours at distance one. For a unit chord define

```math
F(P,Q)=\min\{|c|^2: |c-P|\ge1,\ |c-Q|\ge1\}.
```

Choose a chord of $`X`$ minimizing this objective, with $`P,Q`$
linearly independent. Write $`\pi`$ for orthogonal projection onto
the plane perpendicular to both. Either order of the poles is allowed.

**Theorem.** Put $`T=N(Q)\setminus\{P\}`$. Suppose

* $`\pi(T)`$ lies in a closed half-plane through zero and contains a nonzero vector, and
* zero is a convex combination of elements of $`\pi(T)`$.

Then $`X`$ has a partition into at most five sets of diameter strictly
below one. In particular, it suffices for the nonzero projections to lie
on a line and point both ways. There is no restriction on accumulation
at either pole or on the number of neighbours of the other pole.

The result also holds with $`|x|^2\le 0.36635`$.
This extension uses an angular estimate of
Siyuan Li, as explained in Sections 5 and 6. The smaller-radius argument is
included in full.

Li proved the compact result for a minimizing chord with each end
the other's only neighbour. He also treated a related half-plane
condition on a sphere. His proofs and earlier work of Sager611 use
four transverse quadrants and a fifth set defined by the chord. We
use the balancing hypothesis to obtain a quadratic bound at a pole.
It controls points that have to leave the fifth set. Neighbours of
the pole with zero projection need separate treatment since they
belong to all four closed quadrants.

## 1. Coordinates and ordinary edges

Let $`d=Q-P`$, $`m=(P+Q)/2`$, $`j=m\cdot d`$, $`m=jd-he`$ with
$`e`$ a unit vector, $`h\gt0`$, and $`s=\sqrt3/2`$. Write

```math
x-m=t_xd+u_x e+\pi_x,\qquad
\delta_x=|x-m|^2-1/4,\qquad
\gamma_x=1/2-\delta_x,
```

```math
p_x=1-|x-P|^2=\gamma_x-t_x,\qquad
q_x=1-|x-Q|^2=\gamma_x+t_x .
```

Both slacks are nonnegative. We have $`u_x\le s`$,
$`|t_x|\le 1/2`$ with equality only at a pole, and $`\gamma_x\gt0`$
because the poles have no common neighbour. Indeed an equilateral
unit triangle has squared circumradius $`1/3`$. Expanding gives

```math
1-|x-z|^2=p_x p_z+q_x q_z+
2(u_x u_z-\delta_x\delta_z+\pi_x\cdot\pi_z).
\tag{1}
```

We recall the objective calculation from
<https://github.com/1337isnot1337/solved-conjectures/blob/dceb0d4e767357c61c050a6f2c331f1d2c8dd97a/research/borsuk-four/dual-chords.md>.
For squared endpoint norms $`A,B`$ in the stated range,

```math
j=(B-A)/2,\qquad h^2=(A+B)/2-1/4-j^2,\qquad
F=j^2+(s-h)^2 .
```

For clarity, the nearest point in the common exterior is on both
unit spheres. A candidate on only one sphere, say the one about
$`P`$, would be $`P-P/|P|`$. But
$`(1/2-j)^2-h^2=1/2-B+2j^2\gt0`$ puts this point strictly inside the
other ball. The argument at $`Q`$ is symmetric. The common sphere
has centre $`m`$ and radius $`s`$ in $`m+d^\perp`$, giving the formula.
The objective decreases strictly in either squared norm with the
other fixed. In fact the derivatives of $`h^2`$ are $`1/2\pm j`$,
both larger than $`h`$, and those of $`F`$ are
$`1/2-s(1/2\pm j)/h`$ when $`h\gt0`$. Continuity includes $`h=0`$.
These comparisons also apply when both norms increase, by following
the straight segment of squared norms. Feasibility along it follows
from concavity of $`h^2`$.

In particular $`|z|\le |P|`$ for $`z\in T`$. We have
$`t_z=-\gamma_z`$, $`|z-P|^2=2\delta_z\gt0`$, and hence

```math
2h u_z\ge(1+2j)\delta_z .
\tag{2}
```

The analogue holds with the poles reversed and $`j`$ negated.
Throughout the two radius ranges $`1-2|j|\gt 2h`$, since
$`(1/2-|j|)^2-h^2=1/2-\max(A,B)+2j^2\gt0`$.

Use the sets

```math
E=\{x\in X:u_x\lt\delta_x/\sqrt3\},\qquad H=X\setminus E.
```

The open set $`E`$ is independent, meaning it contains no unit pair.
Indeed its points have distance strictly above one from $`c=m+se`$.
If two were adjacent, moving $`c`$ slightly towards zero would
contradict minimality. For $`\overline E`$ there can be edges only
when both distances to $`c`$ equal one. To see this, if just one
distance were one, the closest point for that edge would have
only one sphere active, already excluded. By (2) and its analogue,

```math
\overline E\cap N(P)\subseteq\{Q\},\qquad
\overline E\cap N(Q)\subseteq\{P\}.
\tag{3}
```

Call points other than the poles ordinary. For the smaller-radius
case we show that each edge $`xz`$ between ordinary points of $`H`$
has $`\pi_x\cdot\pi_z\lt0`$. Suppose otherwise. Both deltas cannot
be negative by the triangle inequality about $`m`$. If
$`\delta_x\le0\le\delta_z`$ then (1) reduces to

```math
0=\gamma_z+2t_xt_z+2u_xu_z-\delta_x+2\pi_x\cdot\pi_z\gt0.
```

Indeed $`\gamma_z\gt0`$, $`|t_x|\lt1/2`$ and
$`2u_xu_z-\delta_x\ge(u_z/s-1)\delta_x\ge0`$.
Thus both deltas are positive. The product of the two ratios
$`u_i/\delta_i`$ is at most one. Equality would require both slack
products in (1) to vanish, making the two points neighbours of
opposite poles. This contradicts (2) and its analogue, since then
both ratios exceed one. Hence each ratio is strictly below
$`\sqrt3`$, as the other ratio is at least $`1/\sqrt3`$.

For this paragraph only order the poles so $`j\ge0`$. We have
$`t_x+t_z\gt-\delta_x-\delta_z`$, since otherwise
$`p_x\ge2\delta_z`$ and $`p_z\ge2\delta_x`$, contradicting (1).
The smaller-radius assumption implies $`2\sqrt3 h\lt1-2j`$
by squaring. For $`i=x,z`$,

```math
|i|^2=|m|^2+1/4+2jt_i+\delta_i-2hu_i
\gt |m|^2+1/4+2j(t_i+\delta_i).
```

Thus both squared norms exceed $`A`$ and their sum exceeds $`A+B`$.
Reduce them to values in $`[A,B]`$ of sum $`A+B`$. On this segment
the absolute half-difference is at most $`j`$, so the objective is
at most $`F(P,Q)`$. Increasing back strictly decreases the objective,
a contradiction.

We will use only that a positive measure set of rotations of four
closed quadrants separates all ordinary edges in $`H`$, and that
ordinary points of $`H`$ with zero projection have no ordinary
neighbour in $`H`$. The second assertion follows from the first,
since zero is in all four quadrants.

## 2. Directions at the pole

Return to the original order. For $`x`$ near $`Q`$ put $`D=|x-Q|`$,
so $`\delta_x=(D^2-p_x)/2`$. By (1), each $`z\in T`$ gives

```math
p_xp_z+2u_xu_z-2\delta_x\delta_z+2\pi_x\cdot\pi_z\ge0 .
\tag{4}
```

Take a fixed convex combination killing the projected term. By (2)
both the averaged height and the averaged delta are strictly positive.
It follows that, with fixed $`k,C\gt0`$,

```math
u_x\ge kD^2-Cp_x .
\tag{5}
```

On the circle of unit transverse directions put

```math
V=\{v:v\cdot\pi_z\ge0 \text{ for every } z\in T\}.
```

This is a nonempty proper closed set. If $`x\to Q`$ through
$`X\setminus\{Q\}`$ with $`p_x=o(D)`$ and $`u_x=o(D)`$, then
$`|\pi_x|/D\to1`$, since $`1/2-t_x=(D^2+p_x)/2`$.
Every limiting direction of $`\pi_x`$ belongs to $`V`$ by (4).

For integers $`l`$ sufficiently large set

```math
A_l=X\cap \overline B(P,1/l),\qquad
B_l=\{x\in\overline E:\text{ some }y\in A_l\text{ has }|x-y|=1\}.
```

The compact sets $`B_l`$ decrease to a subset of $`\{Q\}`$ by (3).
For any sequence $`x\in B_l\setminus\{Q\}`$ with $`l\to\infty`$,
the witnessing edge and the two endpoint slacks give

```math
0=p_x+q_y+2(x-Q)\cdot(y-P),\qquad p_x\le 2D/l .
```

Thus (5) and $`u_x\le \delta_x/\sqrt3`$ give $`u_x=o(D)`$.
All limiting projected directions are in $`V`$.

Two further observations will be used when $`x\to Q`$ and $`z\to z_0\in T`$
along edges. First, if $`x\in B_l\setminus\{Q\}`$ as above,
division of (1) by $`D`$ and $`q_x q_z\ge0`$ give
$`v\cdot\pi_{z_0}\le0`$ at any limiting direction $`v`$. Hence
$`v\cdot\pi_{z_0}=0`$ by membership in $`V`$. For nonzero
$`\pi_{z_0}`$ this puts $`v`$ on the boundary of $`V`$, at most
two directions. Indeed $`V`$ is the section of a proper closed convex
cone by the unit circle.

Second, suppose $`\pi_{z_0}=0`$ and $`x\in H\setminus\{Q\}`$.
Then (1), $`u_z\gt0`$ eventually and $`u_x\ge\delta_x/\sqrt3`$ give

```math
p_x(p_z+\delta_z-u_z/\sqrt3)
\le O(D^2)+2D|\pi_z| .
```

The coefficient tends to a strictly positive number, since
$`p_{z_0}+\delta_{z_0}=1-\delta_{z_0}\gt1/2`$ and $`u_{z_0}\lt s`$.
So $`p_x=o(D)`$. Equation (1) then gives $`u_x\le o(D)`$, and (5)
bounds it from below. Again all limiting projected directions lie in $`V`$.

## 3. Edges close to the two poles

We include the short angular estimate needed here, following Li's
dyadic comparison of nearby pairs. For edges from $`x\in\overline E`$
near $`Q`$ to $`z\in H`$ near $`P`$, both ordinary, let
$`D=|x-Q|`$ and $`D'=|z-P|`$. If $`\pi_x\cdot\pi_z\ge0`$, then

```math
p_x+q_z+2u_xu_z+2\pi_x\cdot\pi_z
=\tfrac12(D^2+p_x)((D')^2+q_z).
\tag{6}
```

Use (5) and $`u_z\ge ((D')^2-q_z)/(2\sqrt3)`$. The negative
contribution of the product of heights is at most a constant
times $`p_xD'+q_zD`$, which is absorbed on the left when both
distances are small. The terms on the right involving a slack
are also absorbed, as the slacks are $`O(D)`$ and $`O(D')`$.
Writing $`a^+=\max(a,0)`$, this gives

```math
p_x+q_z+u_x^+u_z^++\pi_x\cdot\pi_z=O(D^2(D')^2).
```

Consequently each height has a positive quadratic lower bound
at its own pole, so also a quadratic upper bound by the product
estimate. The projected lengths are asymptotic to $`D,D'`$.

In a dyadic group $`a/2\lt D\le a`$, $`b/2\lt D'\le b`$, the
projected angle differs from a right angle by $`O(ab)`$. For any
two edges of this group the crossed projected cosines are bounded
below by $`-O(ab)`$ by the inequality version of (6), using the
slack and height estimates. Split the group by the two senses of
turn and by eight sectors of width $`\pi/4`$ for the first direction.
In each subgroup the first directions are within $`O(ab)`$ of one
another. Indeed, if two such directions differ by $`\alpha\le\pi/4`$,
one crossed angle is $`\pi/2+\alpha+O(ab)`$, so the cosine bound
forces $`\alpha=O(ab)`$.

Thus modulo $`\pi/2`$ the rotations putting any edge of
the subgroup in one closed quadrant lie in an interval of length
$`O(ab)`$. Both projections
would have to be within $`O(ab)`$ of the axes. Summing over
$`a,b\in\{\eta,\eta/2,\eta/4,\ldots\}`$ shows that the rotations
giving any conflict for $`D,D'\le\eta`$ have outer measure
$`O(\eta^2)`$.

## 4. Compact pieces

Choose $`\eta\gt0`$ small, then choose a rotation separating every
ordinary edge in $`H`$ and all the near-pole edges in Section 3 with
$`D,D'\le\eta`$. This is possible by the positive measure assertion
of Section 1. Avoid also the finitely many axes on the boundary of
$`V`$ or on boundary rays of the closed cone generated by $`\pi(T)`$.

We can designate two distinct quadrants $`I,J`$ so that $`I`$ misses
the nonzero projections of $`T`$ and $`J`$ misses $`V`$. Indeed, if the
generated cone is a line, both sets of directions consist of two
opposite rays. Otherwise the cone has angular width $`\alpha`$ between
zero and $`\pi`$, and $`V`$ has width $`\pi-\alpha`$. Each misses at
least one quadrant, and the one of width at most $`\pi/2`$ misses
at least two. The axes were chosen off their boundary rays.
For large $`l`$ the projections of $`B_l\setminus\{Q\}`$ miss $`J`$
by Section 2.

Let $`T_0=\{z\in T:\pi_z=0\}`$. Each compact subset $`S`$ of
$`T_0`$ has a relatively open neighbourhood in $`X`$ whose closure

* is independent, contained in $`H`$, and misses the poles, and
* has no edge to any $`x\in H\setminus\{Q\}`$ with projection in $`J`$.

Indeed $`T_0`$ lies strictly inside $`H`$ by (2) and its points have no
ordinary neighbours in $`H`$. They are not adjacent to $`P`$. If the
second property failed for every sufficiently small neighbourhood,
a sequence of the indicated $`x`$ would have to approach $`Q`$.
The second observation of Section 2 puts the limiting projected
direction in $`V`$, impossible in $`J`$.

Take such a neighbourhood $`U`$ of
$`\{z\in T_0:|z-P|\ge\eta\}`$. The empty neighbourhood works for
the empty set. For all sufficiently large $`l`$, there is no edge from
$`x\in B_l\setminus\{Q\}`$ to an ordinary $`z\in H\setminus U`$
with both projections in one closed quadrant. If this failed along
a sequence, a limit of $`z`$ would be a neighbour of $`Q`$. A limit
at $`P`$ is excluded by Section 3, and a limit in $`T_0`$ by the
choice of $`U`$ or the same estimate when $`|z-P|\lt\eta`$ at the
limit. For a limit in $`T\setminus T_0`$, Section 2 gives two
perpendicular limiting directions, one on the boundary of $`V`$.
They cannot belong to one closed quadrant since the axes avoid
that boundary.

Fix such a large $`l`$, with $`1/l\lt\eta`$, $`A_l`$ and $`B_l`$
independent, and $`B_l`$ disjoint from $`\overline U`$. Use
$`\mathop{\mathrm{int}}_X`$ for relative interior and put

```math
M=(H\setminus\mathop{\mathrm{int}}_X A_l)\cup B_l .
```

This compact set contains $`Q`$ and misses $`P`$. Enlarge $`U`$ if
necessary to an open $`U'`$ containing $`T_0\cap M`$, retaining
the two neighbourhood properties and keeping its closure disjoint
from $`B_l`$. This is possible by applying the same argument to the
compact set $`T_0\cap M`$. Its union with $`\overline U`$ is
independent since every point of $`T_0`$ has no ordinary neighbour in
$`H`$. Thus the extra neighbourhood can be made small enough.

The compact set of points of $`M\setminus U'`$ projecting into $`I`$
contains $`Q`$ and is independent. All possible conflicts away from
$`Q`$ were excluded above. The neighbours of $`Q`$ either project
outside $`I`$ or have been removed in $`U'`$. Slightly enlarge this
piece to a compact independent neighbourhood in $`M`$ and remove
its relative interior. This leaves a compact subset of $`M`$ missing
$`Q`$. On that subset take the points projecting into $`J`$ together
with all points in $`\overline{U'}`$. This is a compact independent
piece by the two neighbourhood properties and the exclusion of
$`B_l\setminus\{Q\}`$ from $`J`$. Intersect the same residual compact
set, outside $`U'`$, with the other two closed quadrants. The resulting
four pieces cover $`M`$ and are independent.

Finally slightly enlarge each of the four pieces to a compact
independent neighbourhood in $`X`$. All such enlargements are possible
because an independent compact set has diameter strictly below one.
Write $`W`$ for the union of their relative interiors. The fifth piece
is

```math
A_l\cup(\overline E\setminus W).
```

An edge between the two constituents would touch $`B_l\subset W`$.
An edge in the second constituent would be in $`H`$ by Section 1,
so both its ends would be in $`A_l`$ because $`M\subset W`$.
These contradictions prove independence. The five compact pieces
cover $`X`$. Assigning overlaps arbitrarily gives the partition.

## 5. The larger radius range

Assume now $`|x|^2\le0.36635`$ throughout. Keep the notation above,
but $`\gamma_z=0`$ is possible. This means $`z`$ is a common
neighbour of the poles. The objective calculation and (1)–(5) are
unchanged. In particular (2) applies also to common neighbours.
Write $`c=m+se`$ as before. Call an edge ordinary here if neither
endpoint is a pole or $`c`$.

We first justify the angular input with possible zero slacks.
Use Li's calculation in “Avoiding all ordinary edges”,
<https://github.com/SatoriYoukai/borsuk-minimizing-chord/blob/50441f0e656aac5c5bdd7cbc8e2586d408e4887d/main.tex#L1014-L1290>.
Its lemma as stated assumes mutually unique pole neighbours. We
will use the bounds in its proof.

For an ordinary edge $`xz`$ in $`H`$ with nonnegative projected inner
product, again both deltas cannot be negative. If $`\delta_x\le0\le\delta_z`$
the argument in Section 1 still works unless $`\gamma_z=0`$.
In that case $`u_z\lt s`$ since $`z\ne c`$. The same calculation
forces $`\delta_x=u_x=0`$ and $`\pi_x\cdot\pi_z=0`$. Both projections
are nonzero. Moreover (1) gives nonnegative projected inner products
between *all* points with $`\delta_x=u_x=0`$ and *all* common neighbours.
There are only finitely many directions participating in orthogonality
between the two families of nonzero projections. Indeed such directions
lie on boundary rays of the cones defined by nonnegative pairing with
the respective other family. Exclude these finitely many axis choices.

It remains to consider strictly positive deltas. The two ratios
$`u_i/\delta_i`$ have product at most one. In case of equality
both slack products in (1) vanish. By (2) the opposite-pole
possibility with neither point a common neighbour is impossible.
Thus at equality one point is a common neighbour. Both ratios
are strictly below $`\sqrt3`$. Indeed equality at this upper bound
would force product one and make the common neighbour have the
larger ratio by (2), so it would be $`c`$. The two-slack comparison
still gives $`|t_x+t_z|\lt\delta_x+\delta_z`$.

Order the poles by squared norm so $`j\ge0`$. If both ratios satisfied
$`2hu_i/\delta_i\le1-2j`$, both squared norms for the edge would
be at least $`A`$ and their sum would exceed $`A+B`$. For $`j\gt0`$
this follows using the strict bound on the sum of the two axial
coordinates. For $`j=0`$ it follows because some ratio is at most
one and $`2h\lt1`$. As in Section 1 this is impossible. Order the
ordinary edge so $`\ell=u_z/\delta_z`$ satisfies $`2h\ell\gt1-2j`$.
Thus in place of Li's (ang:ratios) we have

```math
1/\sqrt3\le k=u_x/\delta_x\le1/\ell,\qquad
1\lt\ell\lt\sqrt3 .
```

Consequently $`x`$ cannot be a pole neighbour by (2). Both of Li's
parameters $`a,b`$ at $`x`$ are strictly positive. His $`v,w`$ at $`z`$
are nonnegative, possibly *both* zero. Both projected lengths are
positive by $`|\pi_i|^2\ge4\delta_i\gamma_i`$ and, when $`\gamma_i=0`$,
by exclusion of $`c`$ and (2). His parameter $`D=1-\ell/\sqrt3`$
is positive.

In the calculation from “A common bound for all edges” onwards,
the weaker bound $`k\le1/\ell`$ still implies $`k\lt1`$, and
$`g\ell+av+bw\le D`$ allows equality, including $`g\ell=D`$ and
$`v=w=0`$. The formula for $`V^{-2}`$ stays positive due to
$`6D-3D^2`$ even at that corner. A zero $`v`$ means using
$`1/y=v/D=0`$, the included infinite endpoint of the first row
of the small-coordinate table. The analogous convention applies
with $`w`$ in the interchanged calculation. The cross products,
scale subdivisions and estimates in the two cases use no positive
lower bound on $`v,w`$. Therefore the same bound below $`1.567`$ on
total forbidden angular length modulo $`\pi/2`$ applies, in addition
to the finite exclusions above. The larger-radius conclusion relies
on that external calculation.

If $`c\notin X`$, this proves the input to Sections 2–4. In the
second limiting observation of Section 2 a zero projection in $`T`$
still has $`\gamma_{z_0}\gt0`$. Indeed the only common neighbour with
zero projection permitted by (2) is $`c`$. Hence the coefficient there
is strictly positive and the proof is complete in this case.

## 6. When the closest common exterior point belongs to the set

Suppose $`c\in X`$. Now $`E`$ is empty, and
$`c\in T_0`$. Also

```math
N(P)\cap N(c)=\{Q\},\qquad N(Q)\cap N(c)=\{P\}.
```

Indeed every ordinary neighbour of a pole has height strictly
greater than its delta by (2), whereas adjacency to $`c`$ requires
$`u=\delta/\sqrt3`$. The other points of $`T_0`$ have only $`Q`$
as neighbour, by the angular result of Section 5 and these identities.
In particular $`T_0`$ is independent.

Take a rotation from Section 5 and quadrants $`I,J`$ as at the start
of Section 4. We now reserve the fifth piece for the small set $`A_l`$
and some points projecting into $`J`$. Put

```math
G_l=\{x\in X:\pi_x\in J,\ N(x)\cap A_l\ne\varnothing\}.
```

For all sufficiently large $`l`$ a neighbourhood of $`c`$ has no edge
to $`G_l\setminus\{Q\}`$. Otherwise take $`l\to\infty`$ and edges
$`xz`$ with $`z\to c`$ and $`x\in G_l\setminus\{Q\}`$. Any limit
of $`x`$ belongs to $`N(P)\cap N(c)`$, so $`x\to Q`$. As in Section 2
we have $`p_x\le2D/l`$. Now (1), $`u_z\to s`$ and $`\delta_x=o(D)`$
give $`\limsup u_x/D\le0`$. Bound (5) gives the reverse lower bound.
Thus the limiting projected directions belong to $`V`$, impossible
since $`J`$ misses $`V`$.

Fix such a large $`l`$, with $`A_l`$ independent, and put
$`M=X\setminus\mathop{\mathrm{int}}_X A_l`$. The compact set
$`T_0\cap M`$ has a relatively open neighbourhood $`U`$ in $`X`$
with independent closure, missing both poles, and with no edge
from its closure to $`G_l\setminus\{Q\}`$. We just proved the
needed exclusion at $`c`$. At any other member of $`T_0\cap M`$,
a sequence of such edges approaching it would have other ends
tending to $`Q`$, since that is its only neighbour. The second
limiting observation in Section 2 applies there and contradicts
membership of the other ends in $`G_l`$. This proves the claimed
neighbourhood by compactness.

Take the points of $`M\setminus U`$ projecting into $`I`$, including
$`Q`$. These form a compact independent piece by Section 5 and
the absence of neighbours of $`Q`$ in this piece. Enlarge slightly
to a compact independent neighbourhood in $`M`$ and remove its
relative interior. On what remains take the union of the points
of $`G_l`$ and those of $`\overline U`$ as the second piece. This
is compact and independent. Indeed $`Q`$ has been removed,
$`c\in U`$, the neighbourhood property handles edges incident to
$`\overline U`$ and the remaining pairs project into $`J`$. For
the next two pieces use the other two closed quadrants outside
$`U`$ on the same residual compact set. Again enlarge the four
pieces slightly in $`X`$ and take the union $`W`$ of the resulting
relative interiors.

It remains to use $`A_l\cup(M\setminus W)`$ as a fifth piece.
All the points in $`M\setminus W`$ project into $`J`$ and are
outside $`G_l`$, so they have no neighbour in $`A_l`$. They also
exclude both poles and $`c`$, hence have no mutual edge by
Section 5. This finishes the proof.

## Sources and limits

* Siyuan Li, minimizing chord and local extension,
  <https://github.com/SatoriYoukai/borsuk-minimizing-chord/tree/50441f0e656aac5c5bdd7cbc8e2586d408e4887d>.
* Siyuan Li, spherical case and the removal of a shrinking cap,
  <https://github.com/SatoriYoukai/borsuk-spherical-sets/blob/9b9ad0e050723035298cf29efca17a7ca0974acd/main.tex#L526-L650>.
* Sager611, two contacts,
  <https://github.com/Sager611/riemann/blob/101e1e185355fe73f42849a7716b9c50d0f1be66/Borsuk/agents/borsukgap4/LEMMA_A.md>.

This argument does not show that an arbitrary compact set has
a minimizing pair with the required half-plane and balance properties.
The general four-dimensional problem remains open.
