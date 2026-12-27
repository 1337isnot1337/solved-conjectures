# Testing diameter chords in the intersection of the unit balls

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/2498>.
OpenAI Codex developed the argument for the project of Cinna Davis.
This is a partial result. A second Codex session reviewed the proof
and the application of Li's angular estimate on 27 December 2026.
The references and the ordering convention below incorporate that
review. Neither session checked the full external angular calculation.

Let $`X`$ be a compact subset of Euclidean four-space of diameter one.
Write

```math
X^*=\bigcap_{x\in X}\overline B(x,1).
```

The set $`X^*`$ contains $`X`$, but may have diameter greater than one.
We use just its pairs at distance one. Fix a centre, translated to zero,
and for such a pair put

```math
F(p,q)=\min\{ |c|^2:|c-p|\ge1,\ |c-q|\ge1\},
\qquad
\mu(X)=\min_{\substack{x,z\in X\\ |x-z|=1}} F(x,z).
```

Siyuan Li studied this objective in the completion problem and
used it to partition sets for which a minimizing pair in $`X`$ has
each endpoint as the other's only neighbour. Here a neighbour means a
point at distance one. The following test allows branching at both ends
of every minimizing pair in $`X`$.

**Comparison theorem.** Take $`b=1/3`$ or $`b=0.36635`$. Suppose
$`|x|^2\lt b`$ throughout $`X`$. If there are $`p,q\in X^*`$ with

```math
|p-q|=1,\qquad \max(|p|^2,|q|^2)\lt b,\qquad F(p,q)\lt\mu(X),
```

then $`X`$ admits a partition into at most five parts of diameter strictly
below one.

For $`b=1/3`$ we give the full argument below, using the elementary
part of Li's projection method. For the larger value the proof invokes
the angular estimate in “Quadrants for a minimizing chord” in Li's
manuscript. The step studied here is
passing from a strict improvement anywhere in the intersection of balls
to an improving pair strictly inside every ball. The initial pair need
not have any slack in the constraints from $`X`$.

## 1. The objective

For a unit chord $`p,q`$ in the prescribed open ball, put

```math
d=q-p,\qquad m=(p+q)/2,\qquad j=m\cdot d,\qquad
h=|m-jd|,\qquad s=\sqrt3/2.
```

With $`A=|p|^2`$ and $`B=|q|^2`$, Li's formula is

```math
j=(B-A)/2,\qquad h^2=(A+B)/2-1/4-j^2,
\qquad F(p,q)=j^2+(s-h)^2.
```

Indeed a closest point in the common exterior must meet at least one
sphere. If just the sphere about $`p`$ is active, the point is a local
minimum of squared norm there, hence $`p-p/|p|`$. Neither endpoint
is zero, since the other would have norm one. But

```math
(1/2-|j|)^2-h^2=1/2-\max(A,B)+2j^2\gt0,
```

so the unit vector $`-p/|p|`$ makes an angle less than 45 degrees
with $`d`$. The putative point is strictly inside the ball about $`q`$.
The other case is symmetric. The intersection of the two spheres consists
of points $`m+se`$ for unit $`e`$ perpendicular to $`d`$. Minimize the
norm by choosing $`m=jd-he`$. This gives the formula, also when
$`h=0`$, and proves continuity and attainment of $`\mu(X)`$.

The formula is strictly decreasing in either squared norm with the other
held fixed, whenever the norms are feasible. Indeed the partial
derivatives of $`h^2`$ are $`1/2\pm j`$, positive and larger than $`h`$
by the displayed inequality. For $`h\gt0`$ the two derivatives of $`F`$ are
$`1/2-s(1/2\pm j)/h`$, both negative. Continuity includes an initial
endpoint with $`h=0`$. The same argument applies to simultaneous
coordinatewise increases along a segment.

## 2. Removing contacts of an improving pair

We can arrange, by replacing the improving chord if necessary, that
every $`x\in X`$ with $`|x-p|=1`$ satisfies $`|x|\lt|q|`$. Indeed,
if this fails, replace $`q`$ by a violating $`x`$. This cannot increase
$`F`$. Now interchange the endpoints, so $`p`$ belongs to $`X`$.
A second violation would produce a unit chord entirely in $`X`$ with
value below $`\mu(X)`$.

We first move $`p`$ into the interior of $`X^*`$ on the sphere of radius
one about $`q`$. If there are no contacts at $`p`$, compactness already
gives this conclusion. Otherwise use the tangent vector

```math
v=-p+(p\cdot d)d.
```

For every contact $`x\in X`$ at $`p`$ we have

```math
v\cdot(x-p)
=\frac{|q|^2-|x|^2}{2}+(p\cdot d)\big(d\cdot(x-p)-1\big)\gt0.
```

Here $`p\cdot d=j-1/2\lt0`$, and the two unit vectors in the last
inner product give a value at most one. Thus the curve

```math
p(t)=q+\frac{-d+tv}{|-d+tv|}
```

has velocity $`v`$ at zero and decreases the squared distances to
all contacts at a strictly negative rate. Compactness makes this
decrease uniform on a neighbourhood of the contact set for small
positive times. On its compact complement the distances already have
a uniform margin. Thus we have the required new $`p`$. Both inequalities
in the comparison theorem are strict and persist for this small move.

Finally zero is an interior point of $`X^*`$. Move $`q`$ a small positive
fraction of the way towards zero and translate the new $`p`$ by exactly
the same vector. Convexity puts the moved $`q`$ in the interior, and
openness keeps the other endpoint there. The resulting chord, again
denoted by $`p,q`$, is still improving and has no contacts in $`X`$.
In particular neither endpoint belongs to $`X`$.

## 3. Partitioning with the new pair

The enlarged compact set $`X\cup\{p,q\}`$ has diameter one. Its only
minimizing chord is $`p,q`$, whose endpoints have no other neighbours.
Order the endpoints by $`|p|\le |q|`$, so $`j\ge0`$.
Consequently Li's Theorem 1 applies for the larger value of $`b`$.
In fact only his angular lemma is needed. To see why, choose $`e`$ as in
Section 1, set $`c=m+se`$ and take

```math
E=\{x\in X: |x-c|\ge1\},\qquad H=\{x\in X: |x-c|\le1\}.
```

The closed set $`E`$ contains no unit pair. Any such pair would have
objective at most $`|c|^2=F(p,q)\lt\mu(X)`$. By the quadrant lemma of
Li's “Avoiding all ordinary edges” applied to the enlarged set,
four closed quadrants in
the plane perpendicular to $`d,e`$ separate the projections of all unit
pairs in $`H`$. Thus the cap and the four inverse images in $`H`$ are
compact sets of diameter strictly less than one. Assign overlaps in
any fixed order. There is no extension problem at the poles because
we only have to cover $`X`$.

### Direct proof for squared radii below one third

Order the chord so $`j\ge0`$. For $`x\in H`$ write

```math
x-m=t_xd+u_xe+w_x,\qquad w_x\perp d,e,\qquad
\delta_x=|x-m|^2-1/4,\qquad \gamma_x=1/2-\delta_x .
```

Then $`u_x\ge\delta_x/\sqrt3`$ by the cap condition,
$`\gamma_x\gt|t_x|`$ by strict distance from both poles and
$`|t_x|\lt1/2`$ by the same distances. Also $`u_x\le s`$.

Suppose $`x,z\in H`$ are at distance one with $`w_x\cdot w_z\ge0`$.
Expansion gives

```math
0=\sum_{\pm}(\gamma_x\pm t_x)(\gamma_z\pm t_z)
  +2(u_xu_z-\delta_x\delta_z+w_x\cdot w_z).
```

Both deltas cannot be negative by the triangle inequality about $`m`$.
If $`\delta_x\le0\le\delta_z`$, the right side also equals

```math
\gamma_z+2t_xt_z+2u_xu_z-\delta_x+2w_x\cdot w_z.
```

The first two terms have positive sum. The next two have sum at least
$`(u_z/s-1)\delta_x\ge0`$, a contradiction. Interchange the points if
needed. Both deltas are therefore positive. The two ratios
$`u_i/\delta_i`$ for $`i=x,z`$ have product less than one by the
expansion, and each is at least $`1/\sqrt3`$. Both are less than
$`\sqrt3`$.

Moreover $`t_x+t_z\gt-\delta_x-\delta_z`$. Otherwise
$`\gamma_x-t_x\ge2\delta_z`$ and $`\gamma_z-t_z\ge2\delta_x`$ by
$`|t_i|\lt\gamma_i`$, contradicting the expansion.

Now $`1/4+j^2+j+h^2\lt1/3`$ implies $`2\sqrt3 h\lt1-2j`$ by
squaring. For each $`i=x,z`$,

```math
|i|^2=|m|^2+1/4+2jt_i+\delta_i-2hu_i
\gt |m|^2+1/4+2j(t_i+\delta_i).
```

Thus the smaller squared norm exceeds $`A`$ and their sum exceeds
$`A+B`$. We can reduce these two numbers to a pair in $`[A,B]`$ with
sum $`A+B`$. Its objective is at most $`F(p,q)`$ since it has a smaller
or equal absolute half-difference, hence a larger or equal perpendicular
midpoint length. Increasing back to the original squared norms strictly
decreases the objective by Section 1. This would give
$`F(x,z)\lt F(p,q)`$, impossible. Hence any orientation of four closed
quadrants works in this range.

## 4. A necessary condition at each minimizing chord

Suppose $`X`$ has no five-part partition and satisfies the strict
radius bound. Take any minimizing unit chord $`P,Q`$ of $`X`$ with
$`h\gt0`$. Keep the definitions of $`d,e`$ from Section 1, now for
this ordered chord.

Consider the compact set

```math
D_P=\overline{\left\{\left(\frac{x-P}{|x-P|},\,\frac{|x-P|}{2}\right):
              x\in X,\ x\ne P\right\}}.
```

Call $`(w,t)\in D_P`$ active if $`d\cdot w=t`$. At positive $`t`$
these are exactly the directions from $`P`$ to neighbours of $`Q`$
other than $`P`$, with the indicated lengths. At zero they are limiting
directions of points approaching $`P`$ tangent to the sphere about
$`Q`$. Let $`W`$ consist of the orthogonal projections of the active
$`w`$ onto $`d^\perp`$.

**Balance condition.** A convex combination of at most three elements
of $`W`$ lies on the ray $`\{\lambda e:\lambda\ge0\}`$. The same
assertion holds with the poles reversed.

Indeed the directions $`a`$ of the points $`P+a\in X^*`$ with
$`|a|=1`$ satisfy exactly $`a\cdot w\ge t`$ for every
$`(w,t)\in D_P`$. If the convex hull of $`W`$ misses the indicated ray,
strict separation in $`d^\perp`$ gives a vector $`v`$ with
$`v\cdot e\le0`$ and $`v\cdot w\gt0`$ for all active pairs. Perturb it
slightly towards $`-e`$ to get strict negativity against $`e`$. For
an empty active set use $`v=-e`$. Set

```math
a(\tau)=\frac{d+\tau v}{|d+\tau v|}.
```

As in Section 2, all active inequalities improve for small positive
$`\tau`$, uniformly in a neighbourhood of the active set, and the
others have slack on the remaining compact set. But

```math
\left.\frac{d}{d\tau}|P+a(\tau)|^2\right|_{\tau=0}
=2P\cdot v=-2h e\cdot v\gt0.
```

The new unit chord in $`X^*`$ decreases $`F`$ by Section 1, contradicting
the comparison theorem.

To get the number three, maximize the coordinate along $`e`$ on the
intersection of the ray with the compact convex hull. In dimension
at most two use Carathéodory's theorem directly. In dimension three
the maximizing point is on the boundary, so take a supporting plane.
Every point with positive weight in any representation lies on that
plane, and planar Carathéodory applies.

In particular, if $`P`$ is isolated, the projected directions from
$`P`$ to the other neighbours of $`Q`$ must balance to zero in the
plane perpendicular to $`d,e`$. The zero vector is allowed as an
individual projection. Omitting the limiting directions when $`P`$
is nonisolated would not be justified by this argument.

## 5. An example with branching at both ends

Let $`a_1,a_2,a_3`$ be unit vectors 120 degrees apart in the first
coordinate plane. Write $`e_3,e_4`$ for the other coordinate vectors.
Set $`R=0.57`$, $`r=0.02`$ and $`S=\sqrt{1-2r^2}-R`$. Take the twelve
points

```math
R a_i\pm r e_3,\qquad -S a_i\pm r e_4,\qquad 1\le i\le3.
```

The two points of each type at the same index have all four cross
distances equal to one. Cross distances between different indices
are strictly smaller since the squared distance drops by $`3RS`$.
Within either type the squared distances are at most
$`3R^2+4r^2\lt1`$. Every endpoint has two neighbours. The six points
of the first type have mean zero and squared norm $`0.3253`$, so
averaging squared distances shows that this is the squared circumradius.
The second type has smaller norm.

Every diameter midpoint has squared norm
$`(R-S)^2/4+r^2/2\lt0.01`$, so $`\mu(X)\gt(s-0.1)^2`$.
Take $`p,q=e_3/4\pm e_4/2`$. These each have squared norm $`5/16`$.
Their squared distances to the two types are at most
$`R^2+(1/4+r)^2+1/4`$ and $`S^2+1/16+(1/2+r)^2`$, respectively, both
below one. Thus $`F(p,q)=(s-1/4)^2\lt\mu(X)`$.
This example distinguishes the chord hypotheses. Its diameter graph is
already bipartite.

## Sources and limit

* Borsuk's question appears in <https://doi.org/10.4064/fm-20-1-177-190>
  and in dimension four at <https://arxiv.org/pdf/2611.17375#page=1>.
  The current ranking is 422 at
  <https://www.proofatlas.ai/open-problems/#problem-borsuk-partition-conjecture-in-dimension-4>.
* Siyuan Li, *Two-point tests for constrained completions of constant width*,
  Section 7, <https://github.com/SatoriYoukai/borsuk-completion/blob/87e75ac6cb0f3e15c7b70e99d70fb738ae6feb69/main.pdf>.
* Siyuan Li, *Five-part Borsuk partitions from a minimizing diameter chord
  in four dimensions*, Theorem 1 and “Avoiding all ordinary edges”,
  <https://github.com/SatoriYoukai/borsuk-minimizing-chord/blob/50441f0e656aac5c5bdd7cbc8e2586d408e4887d/main.tex#L1014-L1024>.
  His manuscript credits Sager611 for the related two-contact argument
  <https://github.com/Sager611/riemann/blob/101e1e185355fe73f42849a7716b9c50d0f1be66/Borsuk/agents/borsukgap4/LEMMA_A.md>.

The test gives no conclusion if the value cannot be reduced. For
example, if $`X^*=X`$, the two minimizations coincide. Neither the
comparison nor the balance condition settles the general question.
