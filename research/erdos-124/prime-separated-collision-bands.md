# Erdős #124: prime separation upgrades the omission bound to a power of X

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

**Result.** In an established fixed-shape complemented-band
tree regime, suppose some prime divides all but at most one
of the primitive class roots. Then for any fixed cutoff,
if the omissions $H$ are infinite, there is
$\epsilon>0$ such that
```math
 |H\cap[1,X]|\gg X^\epsilon
```
for all sufficiently large $X$. This includes every critical
two-class gcd-one family, by the [duplicate-label construction](https://github.com/1337isnot1337/solved-conjectures/commit/5b52b2c),
and also some actual families with more classes. This is
a conditional lower bound, not a proof that omissions exist
or that they are finite.

## 1. Divisibility excludes collisions in long bands

Take the collision setup of the
[class-compressed proof](https://github.com/1337isnot1337/solved-conjectures/commit/5638547).
For two paths first splitting within an anchor group,
their common high mask there and earlier masks cancel.
All terms left in the signed difference have size between
the group's bottom anchor $Y$ and a fixed multiple of its
top anchor $Z$. Group by primitive class root $a$ as signed
class totals $S_a$. At least one $S_a$ is nonzero by
first-split noncancellation; hence a collision would need
at least two nonzero totals. For every such class,
```math
     a^{\lceil\log Y/\log a\rceil}\mid S_a,
     \qquad |S_a|\ll_D Z .
```
The magnitude bound uses the geometric series on each
ray (each physical label can occur at most once in the
difference). It is independent of the number of anchors.

For a prime $p$ write $\lambda_p(a)=v_p(a)\log p/\log a$.
If $p$ divides all but at most one class root, these
rates are all distinct: two positive equal rates would
give a rational ratio of the logs, making the roots
multiplicatively dependent, and at most one rate is zero.
Among the nonzero class totals choose $a$ with the
lowest rate, and let $\eta>0$ be the minimum difference
between any two rates for this fixed $p$.
Since $S_a=-\sum_{b\ne a}S_b$, it is also divisible by
$p^{\lceil(\lambda_p(a)+\eta)\log_p Y\rceil}$.
Taking the least common multiple with its own primitive
power gives a divisor of size $\gg_D Y^{1+\eta}$:
the primitive power is at least $Y$, but its exponent of
$p$ exceeds $\lambda_p(a)\log_p Y$ by at most $v_p(a)$.
Since $S_a\ne0$, this contradicts the size bound
when $Z\le Y^{1+\eta/2}$ and $Y$ is large.

For two coprime roots this is especially direct: their
two signed class totals are negatives of each other, so
each is divisible by the product of their primitive
powers at the bottom scale, which is at least $Y^2$.
In particular no S-unit theorem or count of bad anchors
is needed at these depths.

More generally, the same argument works if every possible
nonzero class block of a collision has some prime with a
unique smallest valuation rate inside that block (take
the minimum positive gap over this finite collection).
The common-prime condition above supplies a clean uniform
hypothesis. It does not apply to the three coprime roots
$3,4,7$: at each prime at least two rates are zero.

## 2. A logarithmically deep collision-free tree

Let the thinned good anchors be indexed by powers of one
fixed base, with positive lower density in those exponents.
It is not necessary to assume this density on **every**
proportional interval. Set $T\asymp\log X$ so the largest
anchor being considered is at most $X$. Divide the exponent
indices into a fixed number of multiplicative intervals
$[\theta^{j+1}T,\theta^jT]$, with
$1/\theta<1+\eta/2$. Discard the bottom part once
$\theta^m$ is below half the lower density (with $m$
fixed). At least one of the retained intervals contains
$\gg T$ thinned anchors, because the discarded bottom
part has at most $\theta^mT+O(1)$ possible indices.
Its bottom and top magnitude scales satisfy the
collision-free condition. Use all of its anchors in a
single tree, starting with any omission above three
times the top, which exists if $H$ is infinite.
At each step the fixed thinning guarantees valid children
for the next step. Physical complements preserve the raw
path identity as before. There are $2^{cT}$ distinct raw
terminal values, up to rounding, and folding loses at
most a factor of two. Folded leaves are genuine omissions
at most the bottom anchor and thus at most $X$. This
proves the claimed positive power bound.

## 3. A critical family with more than two classes

The base family $`\{3,27,4,10,60,6904\}`$ is critical:
the two odd bases contribute $7/13$, while the four even
ones contribute $1/3+1/9+1/59+1/6903=6/13$. It has gcd
one and only one odd class root. The four even base
roots are pairwise independent (their prime supports
differ), so the family has five classes. A cut with
$F_0(n)\le2$ would require the close pair of next powers
of 3 and 4, which the [global pair certificate](https://github.com/1337isnot1337/solved-conjectures/commit/e4a13ae)
excludes at $n>3$. At $n=2,3$ those surpluses are 5 and
4. Thus the previous four-or-more-class tree applies
and prime separation upgrades its conclusion.

## Small exact replay

Checks the critical identity and 14,976 pairs of class
totals illustrating the divisibility obstruction.
This is not a representation search or a completeness test.

~~~js

const gcd=(a,b)=>b?gcd(b,a%b):a;
const D=[3n,27n,4n,10n,60n,6904n];
let num=0n,den=1n;
for(const b of D){num=num*(b-1n)+den;den*=b-1n;const g=gcd(num,den);num/=g;den/=g;}
if(num!==den)throw Error("not critical");
let pairs=0, collisions=0;
for(let i=3n;i<=20n;i++)for(let j=2n;j<=14n;j++){
 const uz=2n**i,wz=3n**j;
 const top=uz*wz-1n;
 for(let A of [-4n,-3n,-2n,-1n,1n,2n,3n,4n])
 for(let B of [-4n,-3n,-2n,-1n,1n,2n,3n,4n]){
  const x=A*uz,y=B*wz;
  if(x===-y){if((x<0n?-x:x)<=top)throw Error("size-divisibility");collisions++;}
  pairs++;
 }
}
return {critical:String(num)+"/"+String(den),pairs,collisions};

~~~
