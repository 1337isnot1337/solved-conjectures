# The interval descent used in doubling rigidity

These are the preliminary arguments of the interval descent. The
[doubling lemma](DOUBLING-RIGIDITY.md) specifies how to use them with
empty sides and enlargement. Intervals are open and null sets ignored.

## Two intervals of the opposite colour

Call an interval pure if it is filled by one colour. For a label $`E`$ set

```math
D_E=\left\{z>0:\int 1_E(y)1_E(2y-z)\,dy>0\right\}.
```

This set is open, as one sees by taking the union of the open sets
for bounded truncations of $`E`$. It contains every density point of
$`E`$, since near such a point $`z`$ almost all $`y`$ have both $`y`$ and
$`2y-z`$ in $`E`$. By the reflection hypothesis (condition 1 in doubling rigidity), it contains no density point of any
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
the assumption of multiple labels in every tail.

Each pure interval is filled by just one label $`E`$. Start at a density
point of such a label there. A neighbourhood within the interval is
filled by $`E`$ by openness of $`D_E`$. Whenever $`(a,b)`$ is filled by
$`E`$, its expansion above lies in $`D_E`$, by the positive overlap in
the defining integral. Intersect the expansion with the pure interval
and iterate.

Fix any pure $`I=(a,b)`$ of length $`h=b-a`$, filled by $`E`$.
Write $`t`$ for the supremum of the foreign points to its left and
$`v`$ for their infimum to its right. If foreign points occur on both sides, then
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
of following the specified branch without enlargement is $`h'/(2^j h_n)`$,
which proves the assertion. With enlargement the same reasoning works
whenever the conditional probability of that branch is bounded below.
Indeed a descendant whose ratio differs from the current one by more
than $`\epsilon`$ would make the conditional probability of $`B_n`$
at least that branch probability.
