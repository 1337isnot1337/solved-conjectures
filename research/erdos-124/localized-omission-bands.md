# Erdős #124: localize the separated hole clusters near each counting scale

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

In the established strict-mass branching regimes, for every
fixed $0<\delta<1$, infinite omissions force at least
$X^\epsilon$ genuine omissions in **every** sufficiently large
window $[X/C,X]$, at mutual distances $>X^{1-\delta}$, for
some fixed $C,\epsilon>0$. In the critical branching regimes
using the close-alignment far test or the explicit nonaligned
$`\{3,4,7\}`$ chart, the same statement holds in
$[X/(\log X)^C,X]$. This improves the earlier location
$[X^\rho,X]$. It is a lower bound on omissions if they are
infinite, not a completeness theorem.

## 1. Put the bottom anchor at the prescribed scale

The tree need not be built entirely below $X$. Infinite
omissions let us take a root beyond any future top anchor.
Pick the bottom anchor $Y$ just below $X/B$, with $B$ fixed
so its folded terminal values are all at most $X$. A
fixed-shape chart supplies all terminal values in $[cY,C_0Y]$
for fixed $c,C_0>0$. Above this chosen bottom use anchors
up to $Z=Y^{1+\eta/2}$, where $\eta>0$ satisfies the
[near-collision lemma](https://github.com/1337isnot1337/solved-conjectures/commit/b39aea7)
with peg exponent $\delta/2$. If this future interval in
exponent time has positive density of good anchors, thinning
them by a fixed logarithmic spacing leaves $\gg\log Y$
levels. This retains the chosen bottom as terminal anchor
and still lets every parent use the next lower band.
The near-collision result and one side of the final fold
give at least a fixed positive power of $Y$ genuine omissions
with gaps $>Y^{1-\delta/2}$. If $Y\ge X/(\log X)^{C_1}$
up to a fixed factor, both estimates imply the displayed
$X$-scale conclusions with slightly weaker exponents.

In the [strict charts](https://github.com/1337isnot1337/solved-conjectures/commit/b9940f1)
there is no far rejection, by linear surplus. Return times
to a fixed relative open orbit chart have bounded gaps by
compactness of the orbit subgroup; this works in the
restricted arithmetic progression used for the tied 3/9
coordinates as well. The bottom anchor is then within a
fixed factor of $X/B$, and the future interval has linear
many anchors. For critical near-aligned charts apply the
[log-block far detector](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be):
once chart and far cutoff are chosen, there is a positive
fraction of good indices in every block $[N,N+M)$ with
$M\ge A\log(N+M+2)$ for sufficiently large fixed $A$.
This gives the bottom within a polylogarithmic factor in
magnitude, and positive density in the longer future
exponent interval.

## 2. The witnessed nonaligned chart has the same block bound

For [the $`\{3,4,7\}`$ chart](https://github.com/1337isnot1337/solved-conjectures/commit/c4c5407),
the box contains a relative open ball of orbit Haar measure
at least $10^{-8}$. Its return lower bound holds uniformly
over starting indices as the block length $M\to\infty$:
minorize the open ball by continuous functions on the orbit
closure and approximate them by trigonometric polynomials.
Nonconstant characters have geometric sums with uniform
starting-index error.

The far detector says a spoiled index $k$ has some
$h$ with $3^h>10^{12}$ and
$`\|(k+h)\log_4 3\|<13\,3^{-h}`$. The two-log bound
gives $h\le H=B_0\log(N+M+2)$ on a block.
For $h\le B_1\log(M+2)$ sum the discrepancy estimate
from the nonaligned proof, which is uniform over starting
index and is $O(M^{-c_0})$ for some $c_0>0$. These
offsets spoil at most $(39/10^{12}+o(1))M$ indices.
For $h>B_1\log(M+2)$ choose $B_1$ large enough so the
target intervals are all contained in a single interval
around zero of radius less than half the two-log lower
bound for an index difference of at most $2M$.
If $M\ge A\log(N+M+2)$ and $A$ is large, all tested
indices $k+h$ lie in one interval of length $M+H\le2M$.
At most one index in that interval can hit these very
short targets. That one index spoils at most $H+1$ anchors.
Taking $A$ sufficiently large bounds this loss by a fixed
small fraction of the chart mass. The total leaves a
uniform positive fraction of good anchors. This step
upgrades the original global lower-density argument
without any new joint equidistribution assumption.

## Limitation

The strict family's established upper estimate
$O(L(\log L)^{-c_D})$ for holes in an additive interval of
length $L$ remains compatible with these local lower bounds.
The improvement is that the clusters cannot be arbitrarily
far away from the prescribed scale, not that they exceed
the known spacing or density capacity.

## Exact bookkeeping replay

The synthetic test places 1,358 bottom anchors while
allowing each tree's highest anchor to go above the
counting cutoff. It also checks 4,008 single-index
long-offset charges. It is not a numerical test of the
rotation or Subspace Theorem.

~~~js

let placements=0,highBeyond=0,charges=0;
const A=[];for(let i=10;i<=50000;i++)if((i%13<4)&&(i%31!==0))A.push(i);
for(let T=500;T<10000;T+=7){
 const L=13, bot=A.findLast(k=>k<=T-L);
 if(bot<T-L-35)throw Error("synthetic logarithmic window");
 const W=A.filter(k=>bot<=k&&10*k<=11*bot);
 if(W[0]!==bot || W.length<bot/110)throw Error("depth");
 if(W.at(-1)>T)highBeyond++;
 placements++;
}
for(let N of [10,100,1000,10000])for(let M of [50,100,200,400]){
 const H=Math.floor(M/3);
 for(let m=N;m<=N+M+H;m++){
  let c=0;for(let h=1;h<=H;h++)if(N<=m-h&&m-h<N+M)c++;
  if(c>H)throw Error("long-offset charge");
  charges++;
 }
}
return {placements,highBeyond,charges};

~~~
