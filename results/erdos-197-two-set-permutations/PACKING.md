# A sharp packing bound on a connected phase group

Let $`S`$ be compact metrizable abelian, with dual a countable rational
vector space. Give it Haar probability. On a measurable set $`E\subset S`$
of measure $`\lambda`$ let $`F`$ be a measurable real score. Suppose for
every fixed step, for almost every start of a progression in $`E`$,

* three consecutive scores cannot be strictly monotone, and
* equality of consecutive scores forces equality of all three.

It suffices that these rules hold for almost every real step along the
dense flow below and almost every Haar start. If $`F`$ is not essentially
constant, then

```math
\lambda\le \tfrac12 .
```

In case of equality, $`E`$ is, modulo null sets, the inverse image of
an interval of length $`1/2`$ under a nonzero character into
$`\mathbb T=\mathbb R/\mathbb Z`$.

## From phases to ordered sets on a line

Choose an injective rational linear map from the dual into $`\mathbb R`$.
Its dual gives a continuous flow $`\sigma:\mathbb R\to S`$ with dense
image. We may assume $`S`$ is nontrivial. Translations by this flow
are ergodic, as is seen by testing characters. Even a single generic
time has this property, by countability of the dual.

On the line $`u+\sigma(t)`$ write $`E_u`$ for the occupied times and call
the score the label. Use generic Haar $`u`$ throughout. By Fubini, almost
every real progression on the line obeys the rules. By
[real atomicity](background/BOUNDED-LAG.md#3-why-real-scores-must-have-atoms),
on bounded intervals almost all occupied times have one of countably
many labels. This applies to the point masses at our scores and uses
only the strict rule. Take a countable union over intervals.
Moreover two disjoint ranges of labels of positive Haar measure recur
on both sides arbitrarily far out, with positive time measure. Indeed
this follows from the ergodic theorem applied to the integrals of the
two indicators over time intervals of one fixed generic length.

Retain the density points belonging to their respective label sets.
This is an intrinsic choice under translations of the time axis.
For any label set $`A`$ of positive measure, the set

```math
D_A=\left\{s:\int 1_A(y)1_A(2y-s)\,dy>0\right\}
```

is open by truncation and translation continuity. It contains every
density point of $`A`$. The tie rule excludes all other labels there
up to null sets, hence excludes every retained point of another label.

Group retained points into maximal runs in their **induced order**.
Thus two points of one label belong to the same run if there is no
retained point of a different label between them. Let $`a,b`$ be the
infimum and supremum of a run. Let $`l,r`$ be the supremum of foreign
points on its left and the infimum of foreign points on its right.
Then

```math
-\infty\lt l\le a\lt b\le r\lt\infty .
```

Indeed each retained point is locally isolated from foreign points by
the preceding open set and has positive measure of its own label on
both sides in that neighborhood. Recurrence gives boundedness. The
disjoint open hulls $`(a,b)`$ show there are only countably many runs.
The occupied set in $`(l,r)`$ is just this run up to null sets.
Both $`l,r`$ are outside $`D_A`$ for its label $`A`$, by approximation
by foreign points.

All interval and multiplicity assignments here are measurable modulo
null sets. One explicit enumeration uses countably many fixed sample
times. Choose them first independently with an everywhere positive
density. For almost every such sequence and almost every line they
miss the discarded occupied points and hit every rational open interval
in which the retained set has positive measure, at a retained point.
Around each retained point there are arbitrarily small such intervals
excluding all foreign labels. Thus sampled points recover the runs,
membership by absence of intervening sampled foreign points, and the
four bounds by countable infima and suprema. Fix one such sequence.
The recovered runs themselves are intrinsic, so integer translates
give the translated assignments almost surely, simultaneously for all
integer translations.

## Transport into the holes

From each occupied $`y`$ of a run send mass at rate two per unit length
to

```math
T(y)=
\begin{cases}
2y-l,&y\lt(l+r)/2,
\\ 2y-r,&y\gt(l+r)/2.
\end{cases}
```

Ignore the midpoint. Both images are in $`(l,r)`$. Almost surely they
are holes, since membership of both $`y`$ and its image in $`A`$ on a
positive-measure set would put $`l`$ or $`r`$ in $`D_A`$.
Each branch has slope two and supplies unit density on its image.

An interior hole in $`(a,b)`$ can receive at most two units of density,
both from that run. An exterior hole in $`(l,a)`$ can receive only the
second branch of that run, and one in $`(b,r)`$ only the first.
There is at most one incident run on each side of an exterior hole.
In fact no retained point intervenes between an exterior hole and
the corresponding hull, and every other run has a retained foreign
point separating it from that hull. These assertions concern points
off the countable set of endpoints. Thus the received density is
bounded by twice the hole indicator everywhere almost surely.

By stationarity the expected masses sent and received per unit interval
are equal. To see this, sum the expected masses sent from $`[0,1)`$ into
$`[k,k+1)`$ over all integers $`k`$, translating each pair of cells by
$`-k`$. Tonelli applies without any moment bound on the distances.
Consequently $`2\lambda\le 2(1-\lambda)`$.

## Equality forces filled intervals

In equality, on almost every line almost every hole receives both
units. Rescale $`(l,r)`$ of any one run to $`(0,1)`$, reusing $`a,b`$ for
the new hull endpoints and writing $`f`$ for the occupation indicator
on this interval. Saturation on interior and exterior holes, and zero
transport into the occupied set, give almost everywhere

```math
f(t/2)=1_{t\gt a}(1-f(t)),\qquad
f((1+t)/2)=1_{t\lt b}(1-f(t)).
\tag{1}
```

Indeed the first branch cannot reach a left exterior hole and the
second cannot reach a right exterior hole. Each possible incident side
is required on exterior holes, even if initially there was no reason
to assume existence of the next run.

If $`a=0,b=1`$, equation (1) says doubling modulo one interchanges
occupation and nonoccupation. Its square is ergodic by the Fourier
series criterion, a contradiction. Otherwise consider the essential
boundary, the points where both values have positive measure in every
neighborhood. In $`(0,1)`$ it lies in $`[a,b]`$, and contains each of
$`a,b`$ lying in $`(0,1)`$. Any boundary point $`t`$ interior to the hull
produces boundary points $`t/2,(1+t)/2`$ by (1). There are only finitely
many such interior points. If $`a>0`$, iteration to the left must hit
$`a`$ exactly, since it cannot pass below it. This gives only the finitely
many candidates $`2^k a\lt b`$. For $`b\lt1`$ use iteration to the right.

If their number is $`m`$, they produce $`2m`$ distinct boundary points
in $`(0,1)`$. In addition $`a>0`$ produces $`(1+a)/2`$ by the second
identity and $`b\lt1`$ produces $`b/2`$ by the first. These points are
all distinct by injectivity and disjoint branch ranges. Hence

```math
2m+1_{a>0}+1_{b\lt1}\le m+1_{a>0}+1_{b\lt1}.
```

Thus $`m=0`$. The connected hull is filled up to null sets, since it
has positive occupation and no essential boundary in its interior.
Substitution in (1) rules out $`a=0`$ near zero and $`b=1`$ near one.
The first identity now gives $`2a=b`$ and the second $`2b-1=a`$.
So $`a=1/3,b=2/3`$.

Each filled interval therefore has two adjacent gaps of its own
length. Saturation in a gap requires an incident run on the other
side. For example the right gap ends at the infimum of foreign points
on the right, which must then be the left endpoint of that next hull.
Its left gap starts at the preceding hull's right endpoint. This rules
out accumulation instead of adjacency, and the next length is the
same. Iteration exhausts the real line.

## Back to the group

The common interval length $`L`$ on a line is a measurable invariant of
translation, hence a fixed positive constant almost surely. Write the
occupation on that line as

```math
1_{(0,1/2)}\big(t/(2L)+\phi(u)\bmod 1\big).
```

The phase is determined measurably, for instance by the first Fourier
coefficient on one period. For each fixed $`s`$ we have
$`\phi(u+\sigma(s))=\phi(u)+s/(2L)`$ modulo one almost everywhere.
A nonzero Fourier coefficient of $`\exp(2\pi i\phi)`$ must therefore
belong to a character whose restriction to the flow is
$`s\mapsto s/(2L)\bmod1`$. There is at most one by density, and it is
nontrivial. The phase is this character plus a constant. Integrating
the line identity over starts and times and translating back proves
the claimed description of $`E`$.
