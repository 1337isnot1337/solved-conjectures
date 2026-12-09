# Erdős #124: barriers to exact one-parent omission chains

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This addresses the bounded jumps left open by the
[one-parent lift checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/9d59d601479fdb4e73ca0698ddda611d11320790).

Let $D$ be admissible with all bases at least 3 and fix a tail.
Call $h\longmapsto h+a$ a potential lift if $h$ lies in the
[exact strip](https://github.com/1337isnot1337/solved-conjectures/commit/9d59d601479fdb4e73ca0698ddda611d11320790)
between $S(a)-a$ and $\min(a,b-a)$, where $S(a)$ sums labels
before $a$ and $b$ is the next distinct coin. In that strip
an actual omission lifts if and only if its parent is omitted.
A barrier $t$ means there is no potential lift with
$h<t\le h+a$.

**Results.**
* In every strict-mass family there are arbitrarily large
  barriers with bounded ratios between successive barriers.
  The lengths of all potential lift chains are uniformly
  bounded for the fixed family and starting exponent.
* In a critical family with at least three multiplicative
  classes, or in a critical family with no tight aligned cut
  $F_0(n)=1$ at an integer $n>1$, barriers exist with successive
  log spacings $O(\log\log t)$. Therefore no infinite potential
  lift chain exists, and chains ending at $X$ have length
  $O(1+\log\log(X+2))$ (interpreting this bound only for
  positive chain endpoints).
  
A multi-parent omission route is not a potential lift.
These statements do not rule out all infinite omissions.

## 1. Two barrier positions near a phase cluster

At anchor scale $y=d^j$, consider a near-aligned first cluster
$`\{\beta_b y\}`$ with all $\beta_b=1+O_D(\delta)$.
The nearest lower powers are all at most $(1+O_D(\delta))y/3$
and cannot lift across a barrier near $y$, since $h<a$
implies $h+a<2a$. Labels in a dependence class have the
same first-cluster value (nearby powers of the same primitive).
Within the cluster we use two different choices of barrier:

**Last-cluster barrier.** Suppose at least two labels occur
strictly before the last distinct cluster coin. Set $t$ equal
to that last value. Every earlier cluster lift ends strictly
before its next distinct coin, hence strictly below $t$.
At the last value, two or more earlier cluster labels give
$S(a)-a\ge(2-O_D(\delta))y$ for large $y$:
the normalized precluster mass is $\sigma+O_D(\delta)$
in units of $y$, minus the fixed tail cost divided by $y$.
So no lift starts there.

**Precluster barrier.** In critical mass with at least three
distinct cluster values, set $t=19y/20$. Let $a,b$ be the
first and second distinct cluster values. It suffices that
$\sum_d w_d\beta_d > b/y$ with a margin fixed in units of $y$,
where $w_d=1/(d-1)$. Then $F(a)>(b-a)$ with that margin
and $S(a)-a=F(a)-C_s>b-a$ for all large $y$, excluding a
lift at the first value. At any other nonfinal cluster
value, there is at least one preceding cluster coin, so
$S(a)-a\ge(1-O_D(\delta))y>t$; no crossing can start below
$t$. The final value has at least two prior cluster labels
and cannot lift, as above.

## 2. Finding an attainable orientation

Use the tangent space of the continuous log-phase orbit
closure, and write first-order scale changes as
$u_b=-v_b\log b$ for a tangent vector $v$.
One can take rational $v$ with nonzero coordinates: the
tangent space is rational and contains the continuous flow
direction, whose coordinates are nonzero. Different primitive
classes then have distinct $u_b$ since their log ratios are
irrational; within a class the coordinates $u_b$ agree
by the rational log ratio defining the phase tangent.
Projecting to the $d$-power anchor subtracts a common
constant from the $u_b$ and preserves order.

For the last-cluster barrier, at least three classes already
give two earlier labels. If there are exactly two classes,
there must be a class with at least two labels, since two
bases at least 3 contribute reciprocal mass at most $5/6$.
Orient $v$ or $-v$ to put that class first.
There cannot be only one class under gcd 1.

For the precluster barrier with three or more classes and
$\sigma=1$, orient $v$ so that the weighted mean
$\sum_b w_b u_b$ is at least the second-smallest distinct
class coordinate. This is possible since reversing the sign
interchanges the second-smallest and second-largest positions
with a minus sign. If the mean is exactly equal to the
second-smallest, strict convexity gives
$\sum_b w_b e^{\delta u_b}> e^{\delta\sum_b w_b u_b}$
(the class coordinates are not all equal). Thus either way,
the precluster condition holds with a fixed positive margin
$\gg_D\delta^2$ at the chosen direction, and throughout
a relative ball of radius $c_D\delta^2$ about it. For the
last-cluster barrier a ball of radius $c_D\delta$ suffices.
Use the [orbit projection from the phase-cone checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/5b7de995c6b9b16f06a3935abdb7673d622c4a81)
to realize such balls in the discrete anchor orbit closure.
Their Haar measures are bounded below by a power of $\delta$.

## 3. Cuts above the first cluster

Every lift crossing $t$ at a later cut $a$ must satisfy
$F(a)<h+C_s<t+C_s$. Exclude this first through a fixed
large horizon $Hy$ using the normalized surplus comparison
from the [log-gap checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be69ba673368a80cf990ea4152afa3f9b04).
For bounded normalized cuts $z=a/y$ above the first cluster,
the comparison is with an aligned cut $w=z/(1+O_D(\delta))>1$
and costs $O_D(\delta z)$. In strict mass, aligned $F_0(w)\ge\sigma>1$:
at an integer $n>1$ the integer prefix mass
$S_0(n)\ge\sigma(n-1)>n-1$ is at least $n$, and round up for
noninteger $w$. In critical nonexceptional mass $F_0(w)\ge2$.
Both bounds allow the last-cluster barrier at $t/y=1+O(\delta)$.
In the remaining critical case $F_0(w)\ge1$ is enough for
the precluster barrier at $19/20$. On this bounded range
take $\delta$ small enough that each bound leaves a fixed
positive margin above the chosen $t/y$.
For the rest of the local horizon use
$F_0(w)\gg_D w/(\log w)^A$ with the lower endpoint chosen
sufficiently large and $\delta=c_D(\log H)^{-A}$,
as in the log-gap checkpoint. This keeps the normalized
surplus above the required $t/y$ through $H$.
The tail cost $C_s/y$ is absorbed by these margins.

In strict mass no far analysis is needed: choose
$H>3/(\sigma-1)$ and use $F(a)\ge(\sigma-1)a$ for
$a>Hy$. The relative ball in the anchor rotation is visited
with bounded gaps, by compactness and minimality on the
orbit closure, so these barriers have bounded ratios.

At critical mass a far lift crossing $t$ would give
$F(a)\le(3/2)y$ for large $y$, $a>Hy$.
The one-coordinate far detector from the log-gap checkpoint
therefore applies without change: compare the anchor next
power to one independent ray and reject offsets with a
sufficiently close return. Its old estimates give rejected
fraction $O_D(1/H)+O_D(1/A_0)+o(1)$ in exponent blocks of
length $M\ge A_0\log(N+M+2)$. The phase ball, with radius
$\gg_D(\log H)^{-2A}$ or larger, has frequency bounded
below by a negative power of $\log H$; choose $H$ large,
then $A_0$ large. Thus the barriers have gaps at most
$O(\log j)$ in anchor exponent, equivalently
$O(\log\log t)$ in log size. Any chain must stay between
consecutive barriers and each lift more than doubles $h$.
This gives the length bounds, with the finite initial
segment absorbed in the constants.

The exceptional critical families with just two multiplicative
classes are not covered by this argument. The prior cutoff
shows there are only finitely many critical families
with any tight cut, without classifying them. The general
problem of multi-parent or overlap omissions is untouched.

## Exact local diagnostic

The following rational-integer check uses normalized phase
samples, tests whether *any* potential lift crosses the chosen
barrier, and checks 15,699 cuts over 1,208 scenarios. It verifies
the local inequalities on those samples only; orbit realization
and rejection of far cuts are proved separately above.

~~~js
function check(D,critical){
 const B=D.map(BigInt),den=B.reduce((s,b)=>s*(b-1n),1n),scale=1000000n;
 let scenarios=0,cuts=0,skips=0;
 for(let k=1;k<=420;k++){
  let u=B.map((_,i)=>BigInt((k*(13+9*i)+3*i*i+i)%97)-48n);
  if(new Set(u.map(String)).size!==u.length){skips++;continue;}
  function safe(V){
   const second=V.slice().sort((a,b)=>a<b?-1:1)[1];
   return V.reduce((s,x,i)=>s+x*(den/(B[i]-1n)),0n)>den*second;
  }
  if(critical&&!safe(u))u=u.map(v=>-v);
  if(critical&&!safe(u)){skips++;continue;}
  const beta=u.map(v=>scale+v), t=critical?19n*scale/20n:beta.reduce((a,b)=>a>b?a:b);
  let mass=beta.reduce((s,p,i)=>s+p*(den/(B[i]-1n)),0n);
  const A=B.flatMap((b,i)=>{const z=[];for(let p=beta[i];p<=400n*scale;p*=b)z.push(p);return z});
  A.sort((a,b)=>a<b?-1:a>b?1:0);
  for(let i=0;i<A.length;){
   const a=A[i];if(a>128n*scale)break;let j=i+1;while(A[j]===a)j++;
   const b=A[j]||400n*scale;
   const low=[0n,mass-a*den,(t-a)*den].reduce((l,v)=>l>v?l:v);
   const high=[a,b-a,t].reduce((l,v)=>l<v?l:v)*den;
   if(low<high)throw Error("crossing interval at "+String(a));
   mass+=BigInt(j-i)*a*den;cuts++;i=j;
  }
  scenarios++;
 }
 return {D,scenarios,cuts,skips};
}
for(const [D,c] of [[[3,4,7],true],[[3,5,6,21],true],[[3,4,5],false]])console.log(check(D,c));
~~~
