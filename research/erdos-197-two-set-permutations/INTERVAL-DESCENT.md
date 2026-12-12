# Intervals with no common bound on their ratios

This is the geometric step in the [position theorem for Erdős 197](POSITIONS.md).
It strengthens the [earlier real partition lemma](REAL-PARTITIONS.md).
We use Lebesgue measure and disregard null sets. All intervals in the proof
are open.

## Lemma

There is no partition of the positive real line into countably many
measurable labels of positive measure satisfying the following conditions.

1. Each label has one of two colours. In each colour, at least two different
   labels have positive measure in every initial interval and at least two
   in every tail. The labels can depend on the interval.
2. If $`E,F`$ are distinct labels of the same colour, almost no
   $`(x,y)\in E^2`$ satisfies $`2y-x\in F`$.

In particular, there is no uniform ratio assumption on the supports of
the labels. They can even have points arbitrarily close to zero and
arbitrarily large points.

The idea is to follow a random sequence of intervals. The expected
ratio of the left endpoint to the length cannot increase. At large
depth the ratio must stabilize, even on alternative branches that
retain a positive fraction of the length. One has to account for
branches whose fraction tends to zero.

## Two intervals of the opposite colour

Call an interval pure if it is filled by one colour. For a label $`E`$ set

```math
D_E=\left\{z>0:\int 1_E(y)1_E(2y-z)\,dy>0\right\}.
```

This set is open, as one sees by taking the union of the open sets
for bounded truncations of $`E`$. It contains every density point of
$`E`$, since near such a point $`z`$ almost all $`y`$ have both $`y`$ and
$`2y-z`$ in $`E`$. By condition 2 it contains no density point of any
other label of that colour. Call those other density points foreign to
$`E`$.

There is a pure interval. Otherwise both colours have positive measure
in every interval. Take any interval $`J=(a,b)`$ inside $`D_E`$.
Then $`E`$ has positive measure in every subinterval of $`J`$.
Consequently $`D_E`$ is dense in $`(2a-b,2b-a)\cap(0,\infty)`$.
Indeed any open subinterval of this expansion contains all $`2y-x`$
from some open rectangle in $`J^2`$, and a positive measure of
such pairs belong to $`E^2`$. No foreign point can lie in the
expansion. Otherwise for another label $`F`$ its open set $`D_F`$
would intersect $`D_E`$ in a nonempty open set missing their colour.
Thus $`E`$ again has positive measure in every subinterval of the
expansion. Repeating the argument exhausts the line and contradicts
condition 1.

Each pure interval is filled by just one label $`E`$. Start at a density
point of such a label there. A neighbourhood within the interval is
filled by $`E`$ by openness of $`D_E`$. Whenever $`(a,b)`$ is filled by
$`E`$, its expansion above lies in $`D_E`$, by the positive overlap in
the defining integral. Intersect the expansion with the pure interval
and iterate.

Fix any pure $`I=(a,b)`$ of length $`h=b-a`$, filled by $`E`$.
Write $`t`$ for the supremum of the foreign points to its left and
$`v`$ for their infimum to its right. By condition 1 they exist and
$`0\lt t\lt v\lt\infty`$. Neither is in $`D_E`$. Thus

```math
t\le a-h,\qquad v\ge b+h .
```

Throughout $`(t,v)`$ the colour of $`E`$ occurs only with label $`E`$.
The intervals $`2I-t`$ and $`2I-v`$ have null intersection with $`E`$,
by evaluating the defining integral at $`t`$ and $`v`$.
Their parts inside $`(t,v)`$ are pure in the other colour.

Keep those two parts as children. Denote their starts by $`l,r`$ and
lengths by $`h_L,h_R`$, assigning a start also to an empty child.
Here are all cases.

```math
(l,r,h_L,h_R)=
\begin{cases}
(2a-v,v,2h,0) & t+v\le 2a,
\\ (t,2a-t,2b-v-t,v-2a+t) & 2a\lt t+v\lt 2b,
\\ (t,2a-t,0,2h) & t+v\ge2b .
\end{cases}
```

In particular

```math
l+r=2a,\qquad h_L+h_R=2h,\qquad
0\lt l\le a-h,\qquad r\ge a+h .
\tag{1}
```

## Following the lengths

At each step choose a child with probability its length divided by $`2h`$.
This gives a path of nonempty intervals, from any one fixed initial
interval. Subscripts $`n`$ denote the parameters after $`n`$ steps.
By (1), both $`a_n/h_n`$ and $`1/h_n`$ are nonnegative supermartingales.
For the first, the conditional expectation sums the starts of the
nonempty children divided by $`2h`$. For the second it is their number
divided by $`2h`$. The [supermartingale convergence theorem](https://www2.math.upenn.edu/~qze/notes/AP14.pdf#page=20)
(applied with the first moments bounded by their initial values)
gives finite limits almost surely. Thus almost surely

```math
a_n/h_n\to f\ge1,\qquad h_n\to\infty,\qquad a_n\to\infty .
\tag{2}
```

Indeed if the reciprocal length had positive limit, the lengths would
converge to a positive finite number and the starts would converge as
well, contradicting the step size of at least $`h_n`$.

We will examine whole finite subtrees below the visited nodes.
Almost surely, for each fixed depth $`j`$, every sequence of descendants
at depth $`j`$ with $`h'/h_n`$ bounded below by a positive constant
has $`a'/h'\to f`$. This also applies on subsequences. Here primes
denote descendant parameters. To see this, let $`X_n=a_n/h_n`$ and
let $`\mathcal F_n`$ record the first $`n`$ choices. For any rational
$`\epsilon>0`$ the events

```math
B_m=\left\{\sup_{p,q\ge m}|X_p-X_q|>\epsilon\right\}
```

decrease to a null event. For fixed $`m`$ the conditional probabilities
$`\mathbb P(B_m\mid\mathcal F_n)`$ tend to $`1_{B_m}`$ almost surely by
martingale convergence for conditional expectations. Indeed, the bounded
martingale limit has the same integrals as the indicator on every
finite-level event, hence on all events of the path space. Hence
$`\mathbb P(B_n\mid\mathcal F_n)\to0`$ almost surely by first bounding
it by the conditional probability for fixed $`m\le n`$. The probability
of following the specified branch to a descendant is $`h'/(2^j h_n)`$,
which proves the assertion.

## What persists after rescaling

Fix a path with all the preceding almost sure properties. Take any
subsequence of levels tending to infinity. At level $`n`$ divide all
coordinates and lengths in its subtree by $`a_n`$. Pass diagonally
to limits for all fixed descendants, including the starts assigned to
empty children but never descending from an empty child. Pass also to
limits of $`t,v`$, allowing $`+\infty`$, and fix the initial colour on
the subsequence. The limits of starts and lengths are bounded at each
fixed depth by (1).

Put $`\rho=1/f`$ and $`\lambda=1+\rho`$. Call a node visible if its
limiting length is positive. The root is visible at start 1.
A visible node with limiting start $`x`$ has limiting interval
$`(x,\lambda x)`$. At every visible node the two limiting lengths sum
to $`2\rho x`$. Hence the visible children have starts summing to
$`2x`$. By (1) every invisible child there has limiting start zero,
even if it was empty before passage to the limit.

It follows that the right child is always visible. The first case of
the formula for the children cannot occur along any further infinite
subsequence at this node. Writing $`L`$ for the limiting left start,
the limiting parameters are

```math
0\le L\le(1-\rho)x,\qquad t\to L,\qquad
R=2x-L\ge\lambda x,\qquad
v\to V\ge\lambda R .
\tag{3}
```

The notation in (3) refers to rescaled boundaries. If $`L>0`$ both
children are visible, the middle case applies eventually and
$`V=\lambda R`$. If $`L=0`$, only the right child is visible.
These statements concern actual intervals in the rescaled partitions.
No convergence of the labels as sets is required.

## The two colours cannot both have positive limiting left boundaries

First, at a visible node of start $`x`$ with $`L>0`$, the only possible
visible start of its colour strictly between $`L`$ and $`R`$ is $`x`$.
Indeed, for such a start $`z`$, the corresponding actual intervals
eventually lie entirely in $`(t,v)`$ of the first node, since
$`L\lt z\lt R`$ and $`V=\lambda R`$. They have the same label and
the same two foreign boundaries. Equation (3) gives
$`V=\lambda(2z-L)`$, so $`z=x`$.

Second, if one node of a colour has $`L>0`$, every sufficiently far
right visible node of that colour has positive limiting left boundary.
In each actual partition there are two density points of different
labels of this colour at bounded rescaled positions bounded away
from zero. Take one inside the first interval and one foreign point
just to the left of its left boundary, or at that boundary. At least
one point is foreign to any given label of this colour.

Suppose now that each colour has a visible node with positive limiting
left boundary. Follow right children indefinitely in the limiting
tree. Their starts increase by a factor of at least $`\lambda>1`$.
Eventually every node on this path has positive limiting left boundary.
At such a node of start $`x`$, write $`L,R`$ for its child starts and
$`W`$ for the start of the right child's left child. In particular
$`W>0`$. If $`W\lt L`$, the visible node at $`L`$ has the colour
of the node at $`R`$ and lies strictly between the latter's child
starts $`W`$ and $`2R-W`$. This contradicts uniqueness there.
Equality $`W=L`$ would give positive overlap of opposite colours.
Thus $`L\lt W\lt R`$, so uniqueness at $`x`$ gives $`W=x`$.
Successive rightward steps would all have the same size, contradicting
growth by a factor of at least $`\lambda`$. This proves the claim.

## Two steps on the actual path

Write $`\theta_n=t_n/a_n`$. The following implications hold along
our path as $`n\to\infty`$ through indices with $`\theta_n\ge1/8`$.

* We have $`\theta_{n+1}\to0`$, since both children are visible in
  every subsequential limit and the two colours cannot both have
  positive limiting left boundaries.
* If the step **from** $`n+1`$ **to** $`n+2`$ goes right, then
  $`\theta_{n+2}\ge1/8`$ for all sufficiently large such indices.
* In the same situation the intervals at $`n+1`$ and $`n+3`$ have
  the same label and the same two foreign boundaries for all
  sufficiently large such indices.

For the second assertion, if it fails pass to limits along failures.
In the notation of (3) at $`x=1`$, we have $`L\ge1/8`$ and
$`V=\lambda R`$. The actual path goes to a child with limiting
start $`y=L`$ or $`y=R`$, then right to a visible node of the
original colour at $`z=2y`$, since the intermediate left boundary
has limit zero. If $`z\lt R`$ then $`L\lt z\lt R`$, so $`z=1`$
by uniqueness, with the original boundaries. Here $`y=L=1/2`$,
so the new left boundary divided by the start tends to $`1/2`$.

Otherwise $`z\ge V`$, by the opposite colour at $`(R,\lambda R)`$.
If $`z>V`$, a point inside the original interval and a foreign point
arbitrarily close to its right boundary both lie to the left of the
new interval. At least one is foreign to its label. If $`z=V`$,
the new interval cannot have the original label, since its expansion
would contain the original right boundary for all large indices.
In either case the limiting left boundary is at least 1.
As $`z\le4`$, the ratio has limit at least $`1/4`$. This proves the
second assertion.

For the third, the second assertion makes the next child visible
whichever way the path goes. Its left boundary tends to zero in
the rescaling, by the first assertion applied at $`n+2`$. The nodes
at $`n+1`$ and $`n+3`$ have the same colour, both have starts
bounded away from zero and both left boundaries tend to zero.
Thus in the actual partitions they eventually have the same label
and no foreign point between them. Otherwise a density point in
the earlier interval, or a foreign point between the intervals,
would bound the later left boundary away from zero. This proves
the last assertion, using a subsequence of failures as before.

## Excluding escape into a short left branch

There are infinitely many indices with $`\theta_n\ge1/8`$.
Indeed, arbitrarily late in the sequence of one colour, choose
an interval whose start is minimal among all subsequent starts of
that colour, including its own. This is possible by (2). Let
$`(t,v)`$ be its foreign boundaries. At the first later visit of
this colour with start at least $`v`$, the preceding visit of this
colour had start in $`(t,v)`$ and hence the original label.
If the new label is different, that preceding interval supplies
foreign points. If it is the same, the boundary $`v`$ is a lower
bound for the new left boundary, since $`v`$ is in the closure of
the foreign points and cannot be in the expansion of this new
interval. In both cases the new left boundary is at least the
preceding start. Starts grow by at most a factor of four in two
steps. This gives even $`\theta_n\ge1/4`$ at those visits.

We can choose our path so that at arbitrarily late indices with
$`\theta_n\ge1/8`$ we also have

```math
h_m\ge h_n/2\qquad\text{for every }m\ge n .
\tag{4}
```

In fact, take the first index with $`\theta_n\ge1/8`$ after a
deterministic time $`N`$. This is an almost surely finite stopping
time. Conditional on the path so far, the maximal inequality for
the nonnegative supermartingale $`1/h_m`$ gives probability at
least $`1/2`$ of (4). Equivalently, stop at the first doubling of
the reciprocal length or a finite horizon and then let the horizon
increase. The limsup of these events as $`N\to\infty`$ has probability
at least $`1/2`$.

Choose such a path and a sufficiently late such $`n`$. By (2) and
the first two-step assertion, $`t_{n+1}=o(h_n)`$ along these indices,
so take $`t_{n+1}\lt h_n/2`$. No left step from $`n+1`$ is possible.
Indeed the left start is at most $`t_{n+1}`$ when the middle or last
case of the child formula applies, and the first case no longer
occurs at late nodes by (3). Every visited start is at least its
length. Thus (4) forces the right step. The remaining two-step
assertions give $`\theta_{n+2}\ge1/8`$ and preserve the label and
foreign boundaries at $`n+3`$. Inductively the very same bound
$`t_{n+1}\lt h_n/2`$ and (4) force all these right steps and keep
the starts at $`n+1,n+3,\ldots`$ below $`v_{n+1}\lt\infty`$.
This contradicts (2) and proves the lemma.
