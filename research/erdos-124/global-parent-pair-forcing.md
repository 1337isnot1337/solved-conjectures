# Erdős #124: global parent-pair forcing at a shaped alignment

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
Unlike the fixed-band folding result, the parent statement
below has **no upper bound on the omitted target**.

Let $D$ be critical and admissible, and suppose that the
aligned surplus satisfies $F_0(n)\ge4$ at every integer $n>1$.
Assume the continuous log-phase tangent space permits a log
displacement in which three different multiplicative classes
have the same coordinate strictly above the minimum coordinate.
This phase condition holds, for example, if the tangent space
in distinct-class coordinates is full. It is an assumption
here, not a claim of independence of reciprocal logarithms.

Under these hypotheses, if a fixed tail has infinitely many
omissions, then for every $\epsilon>0$ there are arbitrarily
large distinct omissions $h_1<h_2<(1+\epsilon)h_1$.
In fact at arbitrarily large suitable cluster scales $y$,
**every** omission $N\ge3y$ forces two such parents below $y$.
This rules out multiplicatively separated infinite omission
sets under the given hypotheses; it does not rule out
infinite omission sets.

## 1. Shaped first cluster and a globally bounded high-mask gap

Choose any small desired shape ratio $\kappa>0$.
Perturb the specified tangent direction a small amount so all
class displacements are distinct, and the spread within the
specified three is at most $\kappa$ times the total spread.
Such a generic perturbation is possible: the
[phase-cone argument](https://github.com/1337isnot1337/solved-conjectures/commit/5b7de995c6b9b16f06a3935abdb7673d622c4a81)
gives a tangent direction distinguishing every pair of classes.
The three specified classes remain strictly above the minimum.
Scale the displacement by $\delta$ and project to an anchor
in the minimum class. The discrete anchor orbit hits a relative
ball of radius $c_{D,\kappa}\delta$ giving the same inequalities,
with a fixed constant factor allowed in $\kappa$.

Write $y$ for the least actual cluster power, $\Delta$ for the
cluster spread, and $u_1<u_2<u_3$ for one label from each of the
three specified classes. Thus $\Delta\asymp_{D,\kappa}\delta y$
and $e=u_3-u_1\ll_D\kappa\Delta$ by choice of the shape.
Delete four labels from the *high* sequence of coins at least
$y$: one least label of value $y$, and these three $u_i$.
Leave all low labels intact. Write $S$ for the low prefix mass,
$C_s$ for the fixed tail cost, and $E=y+u_1+u_2+u_3$.
Criticality gives $S=y+g$ with
$g\ge \min_b(1/(b-1))\Delta-C_s$ and $g\le\Delta$.
For fixed shape and large $y$, use $g\gg_D\Delta$.

The retained high subset sums have **every gap at most
$G=5y/4$**, including the gap from zero. To see this it
suffices that each coin exceed the sum of its retained
predecessors by at most $G$, by induction merging the
previous finite subset sums with their translate. For cuts
$x\le9y/8$, this inequality is automatic. For later cuts
all four deletions lie strictly below $x$, and the deficit
is exactly $S+C_s+E-F_0(x)$. Here $S+C_s+E\le5y+4\Delta$.
We may require $F_0(x)\ge(39/10)y$ at **all** $x>9y/8$
by the same near/far test as in the
[synchronized-packet proof](https://github.com/1337isnot1337/solved-conjectures/commit/09f0957):
in normalized time $w>1$ the reference has $F_0(w)\ge4$
(using the ceiling at a nonintegral argument) and also
$F_0(w)\gg_D w/(\log w)^A$ for large $w$. The near-alignment
comparison costs $O_D(\delta w)$, so the required fixed
margin holds through $H=\delta^{-P}$ for fixed $P$ and
small $\delta$. Beyond $Hy$, reject any anchor having a
cut with $F_0(x)<(39/10)y$. The one-coordinate far test
bounds the rejected fraction by
$O_D(1/H)+O_D(1/A_0)+o(1)$ in sufficiently long exponent
blocks. With $P$ larger than the fixed orbit dimension,
then $\delta$ small and the block constant $A_0$ large,
good shaped anchors recur arbitrarily late. Finally take
$4\Delta/y<1/10$, so the deficit is at most $(6/5)y<G$.
This argument uses only the four finite deletions at the
chosen cluster, not an infinite reserve.

## 2. Force a close pair for an arbitrary high omission

Let $N\ge3y$ be a genuine omission. Find a retained high mask
sum $z$ within $G/2$ of $N-u_1-y$: this number is nonnegative
and the high sumset is unbounded with gaps at most $G$.
Then $r=N-u_1-z\in[3y/8,13y/8]$.

For each $i$ the two admissible high masks $z+u_i$ and
$z+u_i+y$ use distinct reserved labels from the common mask.
At $i=1$, write the corresponding low remainders as $r$ and
$r-y$. Between them there is a valid remainder in $[0,S]$
whose distance from the endpoints is at least $g/2$. Indeed
for $r<y$ use $r$, for $r>S$ use $r-y$, and in the overlap
$y\le r\le S$ the two folded distances to the endpoints are
$S-r$ and $r-y$, summing to $g$.

Keep the **same** choice of including or excluding the
least label for all three $i$. Their remainders now differ
by at most $e$, and each is valid with endpoint distance
at least $g/2-e$ if the shape is sufficiently narrow.
Each folded value $\min(v,S-v)$ of a valid remainder $v$
is a genuine omission below $y$: a representation there
would use only low coins, and low prefix complementing
recovers $v$ if needed. Then adding its high mask would
represent $N$. Folding is 1-Lipschitz, and every folded
value has at most two preimages. The three remainders
are distinct, so produce at least two distinct omissions.
Their ratio is at most $1+e/(g/2-e)$, below $1+\epsilon$
with a sufficiently narrow shape. Their lower endpoint
tends to infinity with $y$. If the omission set were
infinite, one can use an $N\ge3y$ at every such $y$.
This argument has neither the $k\Delta$ error nor the
finite target horizon of the earlier aligned reference masks.

A two-shift version cannot ignore the fold midpoint: two
distinct remainders equidistant from $S/2$ give just one
parent. The third distinct shift avoids that exact issue.
The analytic obstacles left here are families without the
required phase shape or surplus, and the lack of a reason
that an infinite omission set must be multiplicatively
separated in the first place.

## Exact diagnostic

The following 37,503 integer tests exercise the common-fold
construction in a rational phase model. There were four
target positions with a midpoint collision, but never were
all three parents equal. The replay tests the fold, not the
analytic orbit hypotheses or actual tail omissions.

~~~js
const y=10000, S=10173, U=[10311,10312,10314];
const g=S-y,e=U[2]-U[0];
function fold(v){return Math.min(v,S-v)}
let checks=0,midpointCollisions=0;
for(let r=3*y/8;r<=13*y/8;r++){
 const j=(0<=r&&r<=S?fold(r):-1)>=(y<=r&&r<=y+S?fold(r-y):-1)?0:1;
 if(fold(r-j*y)<g/2)throw Error("base fold");
 const parents=U.map(u=>fold(r+U[0]-u-j*y));
 if(Math.min(...parents)<g/2-e||Math.max(...parents)-Math.min(...parents)>e)throw Error("shifted fold");
 if(new Set(parents).size<2)throw Error("all collided");
 if(new Set(parents).size<3)midpointCollisions++;
 checks+=parents.length;
}
return {checks,midpointCollisions};
~~~
