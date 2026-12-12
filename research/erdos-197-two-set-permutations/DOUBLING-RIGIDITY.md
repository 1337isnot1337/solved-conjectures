# Rigidity under reflection and doubling

This geometric lemma is used in the [nonperiodic run theorem](RUNS.md)
for Erdős 197. It builds on the [interval descent](INTERVAL-DESCENT.md).
Intervals are open and measures are Lebesgue measures. Statements
about colours or labels of sets are understood up to null sets.

## Lemma

Partition $`(0,\infty)`$ into countably many measurable labels of
positive measure, each red or blue. Suppose that

1. for distinct labels $`E,F`$ of one colour, almost no $`(x,y)\in E^2`$
   satisfies $`2y-x\in F`$, and
2. for each label $`E`$, almost no $`y\in E`$ satisfies $`2y\in E`$.

Then there is just one label of each colour, and doubling interchanges
the colours almost everywhere.

The first hypothesis does not require two distinct labels in every
tail or initial interval. The second concerns a single label, so a
priori doubling could preserve a colour by changing its label.

## Getting a tail with changing labels

Each colour occurs in every tail. Indeed a monochromatic interval is
filled by a single label, by the expansion argument in
[the interval descent](INTERVAL-DESCENT.md#two-intervals-of-the-opposite-colour).
Such a pure interval $`(a,b)`$ has $`0\lt a\lt b\le 2a`$ by hypothesis 2.

Suppose first that in some tail each colour has only one label there.
On that tail the colours alternate under doubling and repeat under
multiplication by four. Fix one of the two labels $`E`$ on the tail.
For every sufficiently small $`d>0`$ there is a positive measure
of $`u`$ in the tail with $`u-d`$ also there and

```math
1_E(u)=1,\qquad 1_E(u-d)=0.
```

Otherwise along some sequence $`d\downarrow0`$ one has
$`1_E(u)\le1_E(u-d)`$ almost everywhere on the common domain.
This makes the indicator nonincreasing up to null sets. For instance
convolve it with a nonnegative smooth approximate identity of any
fixed sufficiently small radius. On the interior tail the difference
quotients give a nonpositive derivative, and then we can let the
radius tend to zero at Lebesgue points. This contradicts alternation
under doubling.

Given any $`z>0`$, take $`d=z/(2\cdot4^j)`$ with $`j`$ sufficiently large.
Then $`y=4^j u`$ and $`2y-z=2\cdot4^j(u-d)`$ are both in $`E`$
on a set of positive measure. By change of variables in hypothesis 1,
no other label of this colour can have positive measure anywhere.
Applying this to both colours proves the conclusion in this case.

Suppose henceforth that blue has at least two labels in every tail.
There is a pure interval. Indeed, if both colours occur with positive
measure in every open interval, apply the first expansion argument
of the interval descent to a blue label. It puts all blue points up
to a null set in that label, a contradiction.

## Following intervals, including empty sides

For a pure interval $`(a,b)`$ of label $`E`$, let $`h=b-a`$. Write
$`t,v`$ for the nearest boundaries of foreign points on the left
and right. These points are density points of other labels of its
colour. Take the supremum on the left and the infimum on the right,
using $`0,\infty`$ when the respective set is empty. We still have

```math
0\le t\le a-h,\qquad v\ge b+h.
```

For a finite positive boundary $`s=t`$ or $`v`$, the open set

```math
D_E=\left\{z>0:\int 1_E(y)1_E(2y-z)\,dy>0\right\}
```

misses $`s`$, as in the interval descent. Thus for almost every $`y`$
of this label with $`2y-s\in(t,v)`$, the image $`2y-s`$ has the other
colour. This holds also for $`s=t=0`$ by hypothesis 2.

Take the two children from the interval descent, initially without
enlargement. They are the parts of $`(2a-v,2b-v)`$ and $`(2a-t,2b-t)`$
in $`(t,v)`$, taking the first empty for infinite $`v`$. Their starts
and lengths, with a start assigned even to an empty part, are

```math
(l,r,h_L,h_R)=
\begin{cases}
(2a-v,v,2h,0)&t+v\le 2a,
\\ (t,2a-t,2b-v-t,v-2a+t)&2a\lt t+v\lt 2b,
\\ (t,2a-t,0,2h)&t+v\ge2b .
\end{cases}
```

They have the opposite colour. The two starts sum to $`2a`$ and the
two lengths to $`2h`$. Also $`0\le l\le a-h`$ and $`r\ge a+h`$.

**Enlarge** every nonempty child to the maximal pure interval of its
colour containing it. This exists by taking the union of overlapping
extensions, and is bounded at both ends by the pure interval ratio
bound. Choose a child with probability its length **before** enlargement
divided by $`2h`$, and continue from its enlarged version. Then $`a/h`$
and $`1/h`$ are nonnegative supermartingales. The estimates before
enlargement are the ones in the interval descent and enlargement can
only decrease both quantities.

Use subscripts $`n`$ along the random path. Almost surely

```math
a_n/h_n\to f\ge1,\qquad h_n\to\infty,\qquad a_n\to\infty.
```

Indeed if the reciprocal length converged to a positive number, starts
and lengths would converge with positive limiting length, impossible
since consecutive intervals have opposite colours. Also $`a'/h'\to f`$
at any fixed depth below the visited nodes along any subsequence where
the probability of reaching that descendant stays bounded below. This
is the [conditional probability argument](INTERVAL-DESCENT.md#following-the-lengths)
applied to the enlarged intervals. It needs the positive probability
bound only, without a telescoping length formula.

Fix a path with these properties. Infinitely many blue visits have
$`t_n\ge a_n/4`$. To see this, arbitrarily late take a blue visit with
start minimal among all subsequent blue starts, including itself.
Let $`v`$ be its right foreign boundary, which is finite. At the first
blue visit with start at least $`v`$, the preceding blue visit was in
the original cell $`(t,v)`$ and had the original label. Either that
preceding interval now supplies foreign points or $`v`$ bounds the new
left foreign boundary from below. In the latter case the label has
returned to the original one, whose open expansion cannot contain $`v`$.
Starts grow by at most a factor of two per step even with enlargement,
giving the claim.

## Limiting intervals

Take these blue visits, divide all coordinates by $`a_n`$ and pass to
subsequences for the limits at each fixed depth. Write
$`\rho=1/f`$ and $`\lambda=1+\rho`$. Keep the root, and recursively keep
each child whose length before enlargement has positive limit. Call
the retained nodes visible. All their finitely many steps have limiting
probabilities strictly positive. Their enlarged intervals therefore
converge to intervals $`(x,\lambda x)`$ with $`x>0`$. Diagonal passage is
possible since the starts at each fixed depth are bounded above and the
enlarged lengths are at most the enlarged starts. Allow infinite limits
for the right foreign boundaries.

At any visible node the lengths before enlargement sum in the limit to
$`2\rho x`$. Each positive limiting length is at most $`\rho`$ times
its limiting start before enlargement, since enlargement increases the
length and decreases the start. These upper bounds, even including
zero-length children, sum to $`2\rho x`$. Hence there is equality
throughout. Enlarging a visible child changes neither limiting endpoint,
and every discarded child has start tending to zero.

In particular the right child is visible, ruling out the first case of
the formula for all large indices. Put $`L,R`$ for the limiting child
starts and $`V`$ for the limit of $`v`$ in the rescaling. The formulas give

```math
t\to L,\qquad L\le(2-\lambda)x,\qquad
R=2x-L\ge\lambda x,\qquad V\ge\lambda R.
\tag{1}
```

If $`L>0`$, the left child too is visible and $`V=\lambda R`$.

We detail two consequences used below.

* **Uniqueness.** If $`L>0`$, the only visible start of the node's
  colour strictly between $`L`$ and $`R`$ is $`x`$. Indeed an interval
  with such limiting start $`z`$ has limiting end $`\lambda z\lt V`$,
  so eventually lies in the same actual cell and has the same label
  and foreign boundaries. This also applies if its own limiting left
  boundary had not yet been determined. Then
  $`V=\lambda(2z-L)`$ gives $`z=x`$.
* **Red left boundaries vanish.** The root is blue with $`L\ge1/4`$.
  For a colour having any visible node with $`L>0`$, all sufficiently
  far right visible nodes of that colour have positive limiting left
  boundary. Indeed there are actual points of two different labels
  at bounded rescaled positions bounded away from zero, inside that
  node and just at or before its left boundary. One is foreign to any
  given label. If red also had such a node, follow right children, whose
  starts grow at least geometrically. Eventually both colours have
  positive limiting left boundaries at these nodes. At one of them
  with start $`x`$, denote by $`W`$ the start of the right child's
  left child. If $`W\lt L`$, then $`L`$ violates uniqueness for the
  right child. Equality is impossible by opposite colours. Thus
  $`L\lt W\lt R`$, forcing $`W=x`$ by uniqueness at the parent.
  All subsequent right steps would have equal size, contradicting
  geometric growth.

Consequently, on each fixed compact subinterval of the rescaled
positive line, **all actual red points have a common label** up to
null sets for all sufficiently large indices. Use a visible red node
to the right of the compact interval and (1) with $`L=0`$. In
particular for almost every red point in that compact interval its
double is blue, by applying this assertion on a compact interval
covering both it and its double.

## The order of the blue intervals

From a visible blue node $`x`$ with $`L>0`$, both red children have
a visible right child. Their blue starts are

```math
p=2L,\qquad q=2R,\qquad p+q=4x .
```

If $`p\lt R`$ then $`p=x`$ by uniqueness. Otherwise $`p\ge V`$ by
the opposite colour at $`(R,V)`$. In either case $`p\ge x`$ and
$`L\ge x/2`$. Both next blue nodes have positive limiting left
boundary. For a node at $`p=x`$ this follows from overlap with the
original interval. For one at or beyond $`V`$, use a point inside
the original interval if the label differs, and a foreign point at
the original right boundary in the sense of closure if the label is
the same. In the same-label case the boundary cannot be in the open
expansion of the new interval.

Iterate these two blue successors from the root, and list the distinct
starts in increasing order as $`x_1,x_2,\ldots`$. Equal starts give the
same parameters by actual overlap. For $`x_i\lt x_j`$, uniqueness and
the red interval at $`R_i`$ give $`x_j\ge V_i=\lambda R_i`$.
Thus the list is locally finite and grows at least geometrically,
and the right successors make it infinite.

We claim $`R_i\le L_j`$ for $`i\lt j`$. In the actual partitions the
right red child at $`R_i`$ is enlarged to a maximal pure interval.
Its left endpoint tends to $`R_i`$, and its right endpoint tends to
$`V_i`$. The blue cell of $`x_i`$ alone does not need to have a blue
point at exactly $`R_i`$. But there are blue density points arbitrarily
close to the enlarged left endpoint on the left, and those points are
in that cell for all large indices. If the label at $`x_j`$ differs,
these points bound its left foreign boundary from below in the limit.
If the labels agree, the original right foreign boundary gives the
stronger bound $`L_j\ge V_i`$, since it cannot lie in the open
expansion of the later blue interval. This proves the claim.

Thus $`x_i\le p_i\lt q_i\le p_{i+1}`$. Write $`p_i=x_{j(i)}`$.
The integers $`j(i)-i`$ are nondecreasing. They are bounded since
$`p_i\le2x_i`$ and consecutive starts grow by at least $`\lambda`$.
Eventually the difference is constant, say $`s\ge0`$. As $`q_i`$ too
is a listed start, from then on we have

```math
p_i=x_{i+s},\qquad q_i=x_{i+s+1},\qquad R_i=L_{i+1}.
\tag{2}
```

## Expansion away from the listed blue intervals

Restrict to the tail where (2) holds. In the rescaled line define
$`S`$ by putting a point in $`S`$ if every open neighbourhood contains
positive blue measure for infinitely many of the actual rescalings.
In particular $`S`$ misses the interior of every visible red interval.
Where a point is outside $`S`$, some neighbourhood is eventually red.

Between consecutive listed blue intervals we have

```math
(\lambda x_i,x_{i+1})
\subseteq (\lambda x_i,R_i)\ \cup\ [R_i,\lambda R_i]
  \cup\ (\lambda L_{i+1},x_{i+1}),
\tag{3}
```

with endpoints understood separately if a gap vanishes. The middle
open interval is red and misses $`S`$. Write

```math
P_i=(\lambda L_i,x_i),\qquad Q_i=(\lambda x_i,R_i).
```

In particular $`P_i`$ is nonempty, since
$`\lambda L_i\le\lambda(2-\lambda)x_i\lt x_i`$.

There is an open interval in $`S`$ contained in some $`P_i`$ or $`Q_i`$
on this tail. Indeed if $`P_i`$ is not contained in $`S`$, an open
subinterval of it is eventually red, so its double is eventually blue
and is in $`S`$. That double lies strictly between $`\lambda p_i`$
and $`q_i`$. These are the end of one listed blue interval and the
start of the next by (2). The doubled interval cannot meet the intervening
open red interval, so (3) puts it in one of the claimed pieces.

For $`y\in S`$ in either piece define

```math
H(y)=
\begin{cases}
4y-2L_i & y\in P_i,
\\ 4y-2\lambda R_i & y\in Q_i .
\end{cases}
```

Then

```math
H(y)\in S\cap(\lambda p_i,q_i).
\tag{4}
```

Indeed both pieces are strictly inside the blue cell $`(L_i,V_i)`$.
For $`P_i`$ use the left boundary and for $`Q_i`$ use the right boundary.
In each case the reflection $`H(y)/2`$ still lies strictly in this cell.
In detail, on $`P_i`$ the image $`H(y)`$ is between
$`(4\lambda-2)L_i`$ and $`2R_i`$, and on $`Q_i`$ it is between
$`2\lambda L_i`$ and $`(4-2\lambda)R_i`$. These bounds prove the strict
inequalities in (4). For any neighbourhood of $`H(y)`$, work in a
small enough fixed neighbourhood of $`y`$. For all sufficiently large
indices the corresponding actual maps using the actual rescaled
boundaries still meet the strict cell conditions and land in that
target neighbourhood. Positive blue measure there at the input forces
positive red measure after reflection, by the definition of $`D_E`$
at the actual boundary. Doubling then gives positive blue measure at
the output. This happens infinitely often, proving (4).

Thus an open interval in $`S`$ in either piece is sent to an open
interval in $`S`$ in another such piece by (2)–(4). The new index is
$`i+s`$ or $`i+s+1`$, so the process continues on the tail. The length
is multiplied by four, but for $`y`$ in either piece we have
$`y\le R_i\le 3x_i/2`$ and the subtracted boundary is at least
$`L_i\ge x_i/2`$ before multiplication by two. Hence
$`H(y)\le(10/3)y`$. The length divided by the positive right endpoint
therefore grows by a factor at least $`6/5`$ at every step. This is
impossible since the ratio is at most one. The case of changing blue
labels has been ruled out, completing the proof.
