# Erdős #124: a nonaligned chart bypasses the surplus-one cut

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This is an all-tail structural lemma, not a numerical claim
about any fixed cutoff and not a completeness proof.

For $`D=\{3,4,7\}`$ and any fixed $s\ge1$, infinite omissions
satisfy the quantitative [binary-tree lower bound](https://github.com/1337isnot1337/solved-conjectures/commit/996a442):
```math
 |H\cap[1,X]|\ge c\log X\exp\!\left(c'
    \left(\frac{\log\log X}{\log\log\log X}\right)^{1/5}\right).
```
The aligned reference has $F_0(3)=1$, so the
[near-aligned three-class test](https://github.com/1337isnot1337/solved-conjectures/commit/127d7dc) cannot establish this.
Instead the ternary and quaternary labels stay close but
the septenary label is almost twice as high. The analysis
of the orbit does not assume independence of all three
reciprocal logs. Consequently all eleven families in
the [low-cut census](https://github.com/1337isnot1337/solved-conjectures/commit/e4a13ae)
now have the conditional omission-count bound. The
[reported cutoff-one result](https://doi.org/10.4064/aa-77-2-133-138)
for this family is a special case and is not claimed as new.

## 1. The nonaligned box and short-cut certificate

Use anchors $y=3^k$. Write $(u,v,w)$ for the three
next powers of $3,4,7$ at or above $y$. Work in the box
```math
 u=y,\qquad 1.001\le v/y\le1.006,\qquad
 1.970\le w/y\le1.995 .
```
For a fixed tail let $C_s=\sum_b b^s/(b-1)$ and
$F(x)=\sum_b p_b(x)/(b-1)-x$. The prefix weight is
$S=u/2+v/3+w/6-C_s$. Take $m=y/100$ and
$G=S+u+w-v-2m$. For sufficiently large $y$ we have
$C_s\le y/100$, $P=S-2m\ge u$, $w-u<P$, $w<u+v$,
and $G>w$. Thus the [central double cover](https://github.com/1337isnot1337/solved-conjectures/commit/127d7dc)
works and the deficits at the cluster are automatically
below $G$. Beyond the cluster we need $F(x)\ge 2v+2m+C_s$,
which follows from $F(x)/y\ge2.1$.

For coin cuts $w<x\le Jy$, $J=10^{12}$, the exact replay
checks this uniformly on the entire box. At a normalized
cut $x/y\in[L_i b_i^h,U_i b_i^h]$, with $h\ge1$,
the next power for this ray is the cut itself. For every
other ray use its smallest ordinal whose upper endpoint
can reach the lower endpoint of the cut. Use the lower
endpoint of that power for a safe lower bound, and
subtract the upper endpoint of the cut. All endpoints
are rational; no sampling of phase coordinates is needed.
The minimum of the 57 lower bounds is $12798/6000=2.133$,
at the cut $3u$. The lower bound is conservative where the box
allows a reversal of two coin orderings.

## 2. A witnessed orbit box and a smaller far exception

The exponent triple $(70943,56221,40053)$ lies strictly
inside the box, as checked by exact powers below.
In the coordinates
$(k\log_4 3,k\log_7 3)\pmod1$ it witnesses a ball of
sup-norm radius $r=10^{-4}$ lying in the box:
a shift of at most $r$ multiplies either ratio by a factor
between $(1.0003)^{-1}$ and $1.0003$, and the verifier
checks these margins. The ball does not cross either
phase wrap because both normalized powers stay strictly
above 1 and below the corresponding base.

Let $K$ be the orbit closure subgroup in the ordinary
two-torus and use its Haar probability. Every translate
in $K$ of the sup-norm $r$-ball has measure at least
$10^{-8}$: divide the torus into $10^8$ half-open squares
of side $r$, choose one member of $K$ in each square
meeting $K$, and cover $K$ by their translates of the
ball. Relative ball boundaries can be avoided by using
open balls (points in the same half-open square are at
distance strictly less than $r$). By the equidistribution
of a cyclic orbit on its closure (apply the geometric
series to each character and approximate continuous
functions), the lower density of indices in the open
box is at least this measure.

For the far exception, if $x>Jy$ has $F(x)<2.1y$, all
three individual surplus terms are nonnegative at
critical mass. Thus $p_3(x)=3^{k+h}$ for some $3^h>J$,
and $|p_3(x)-p_4(x)|<6.3y$. It follows that
```math
 \|(k+h)\alpha\|<13\,3^{-h},\qquad \alpha=\log_4 3 .
```
Indeed the relative power difference is less than
$`6.3\,3^{-h}`$, and $|\log(1+z)|\le2|z|$ there.
The two-log estimate of
[Matveev](https://doi.org/10.1070/IM2000v064n06ABEH000314)
gives $`\|t\alpha\|\gg t^{-A}`$ with fixed $A$; hence for
$k\le T$ all possible $h$ are $O(\log(T+2))$.
This also makes the interval counting uniform in $h$:
consecutive convergent denominators of $\alpha$ satisfy
$q_{j+1}\ll q_j^A$, so there is a denominator $q$ between
$T^{c_0}$ and $T^{1/2}$ for some fixed $c_0>0$ and all
large $T$. On blocks of length $q$ the rotation points
are within $1/q$ of a shifted uniform grid, by comparison
with the corresponding reduced convergent. Thus the
interval discrepancy for $T$ indices is
$O(1/q+q/T)$, uniformly over shifts; the total discrepancy
over the possible $h$ is $o(1)$. The upper density of
far exceptions is at most
```math
 \sum_{3^h>J}26\,3^{-h}\le 39/J <10^{-8}.
```
Subtract from the orbit lower density. Good anchors
have positive lower density, which is the hypothesis
used by the grouped tree count; no bound on every
individual gap of anchor indices is asserted.

At good anchors the high masks have gaps at most $G$,
so any omission $N\ge3y$ forces two distinct raw children
in $[m,S-m]$. All three reserved labels are from distinct
classes, so a split differing on these labels cannot be
canceled within any one of their classes by all lower
labels of that class. The same complemented-band
and mixed-unit count therefore gives the stated lower
bound. Nothing here gives an upper bound incompatible
with this lower bound.

The witness-box strategy in sections 1–2 is reusable:
a single orbit point certifies box mass via a ball,
a finite interval check certifies all short cuts, and
a two-ray estimate bounds the far exceptional density.
It does not require a small-deformation continuation
from the fully aligned phase.

## Exact replay

~~~js

const D=[3n,4n,7n],W=[3n,2n,1n],L=[1000n,1001n,1970n],U=[1000n,1006n,1995n];
const J=10n**12n, den=6000n;
const y=3n**70943n, c=[y,4n**56221n,7n**40053n];
for(let i of [1,2]){
 if(c[i]*1000n*10000n<=L[i]*y*10003n||
    c[i]*1000n*10003n>=U[i]*y*10000n)
  throw Error("orbit witness not in safe interior");
}
let min=10n**40n,where=null,count=0;
for(let i=0;i<3;i++)for(let p=D[i];L[i]*p<=1000n*J;p*=D[i]){
 const xl=L[i]*p,xh=U[i]*p;
 let F=-6n*xh;
 for(let j=0;j<3;j++){
  let q=1n;if(i===j)q=p;else while(U[j]*q<xl)q*=D[j];
  F+=W[j]*L[j]*q;
 }
 if(F*10n<=21n*den)throw Error("low cut");
 if(F<min){min=F;where=[i,String(p)];}
 count++;
}
return {minNumerator:String(min),den:Number(den),where,count};

~~~
