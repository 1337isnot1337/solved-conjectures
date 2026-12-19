# Erdős #124: aligned reference masks amplify actual omissions

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
The [one-parent barrier](https://github.com/1337isnot1337/solved-conjectures/commit/228eef8025f85a88920203fbf3c465165aa36bf4)
excludes single-parent chains but not multi-parent overlap.
This gives a multi-parent statement beyond the original
[first-cluster binomial bound](https://github.com/1337isnot1337/solved-conjectures/commit/e6061fe5cb66e7ff5031b4b7d9cdc155c3470a50).

Let $D$ be critical, have no tight aligned cut $F_0(n)=1$
at integer $n>1$, and have at least one base which is alone
in its multiplicative class. Fix a tail. There is $c_D>0$
with the following property. For any fixed integer $H\ge2$
and sufficiently small $\delta>0$ with $\delta H<1/8$,
use any sufficiently late scale $y$ at which the cluster
contains one power from each ray in $[(1-\delta)y,(1+\delta)y]$.
Consider integers $N$ with
```math
 ky+y/4\le N\le ky+3y/4,\qquad 1\le k\le H .
```
If $N$ is an omission, then it forces $\gg_D (k+1)^{c_D}$
distinct genuine earlier omissions within distance $\delta ky$
of $N-ky$, all below the first cluster coin. For every
fixed $\eta>0$ these parents are pairwise separated by
$\gg_{D,H,\eta} y^{1-\eta}$ when $y$ is sufficiently large.
The constants and the onset scale are not uniform in a
growing $H$.

## 1. The reference model has many masks at every height

Use the perfectly aligned labelled powers $b^h$, $h\ge0$.
Delete two chosen initial 1 labels from distinct classes.
Every nonnegative integer is still a subset sum: at each coin
value $n>1$, the reference mass before it was
$S_0(n)=n+F_0(n)-1\ge n+1$, so the remaining mass is at
least $n-1$. At least one label 1 remains. This is the
elementary interval-extension criterion for coin sums.

In fact one can additionally reserve positive powers from
the singleton class's base $d$, with positive lower density
in exponent time, without changing this exact completeness.
Use the [critical safe-site theorem](https://github.com/1337isnot1337/solved-conjectures/commit/bf8f5be69ba673368a80cf990ea4152afa3f9b04)
on the actual numeric reference sequence, retaining the
exponent-zero initialization. Select safe $d^j$ greedily
at multiplicative factor at least four, starting beyond 12.
The safe exponent sites have positive lower density, and
greedy spacing skips only a bounded number of sites per
selection in this *one* ray. At any cut after the latest
reserved power $z$, the removed positive mass is at most
$4z/3$, while $F_0$ at that cut exceeds $3z/2$.
Thus the remaining prefix mass, after deleting both 1's,
is still at least $n-1$: one uses
$F_0(n)-4z/3\ge z/6\ge2$.
Before that selection begins the previous argument applies.
This proves the claimed exact completeness of the reference
remainder, not just bounded gaps.

Let $R_k$ contain the reserved powers up to $k/4$.
Their total is at most $k/3$ by spacing, and there are
at least $c\log(k+1)-O_D(1)$ such labels.
For every subset $E\subseteq R_k$ with sum $v$, represent
$k-1-v$ using the remainder. (For small $k$, take the empty
subset; for all larger $k$, $v\le k/3$ suffices.)
Adding back the first chosen 1 label gives a reference
mask for $k$. Adding the other instead gives a companion
mask. The first masks have pairwise distinct class totals:
in the singleton class, uniqueness of the base-$`d`$ expansion
with digits 0 and 1 recovers exactly which reserved
labels were used, even if the other choices in the mask
vary. This yields at least $2^{|R_k|}$ class-total vectors.
For any $k\ge1$ the two companions also differ in their
class totals.

## 2. Transfer masks to actual parents

Replace each $b^h$ by the labelled cluster power in its ray
times $b^h$. Actual mask sums $z$ then satisfy
$|z-ky|\le\delta ky$. All their coins are at or above
the first cluster coin. The hypotheses on $N$ put every
residual $N-z$ between $y/8$ and $7y/8$
(strictly below the first cluster since $\delta<1/8$).
If that residual were represented at all in the original
tail, its coins would be smaller than every mask coin,
and adding the mask would represent $N$. Hence every
residual is a genuine global omission.

For sufficiently close phases, the cluster powers of each
multiplicative class coincide (a ratio smaller than the
primitive integer cannot be a nontrivial ratio of its powers).
An equality between actual sums of two different class-total
vectors would therefore give a nonzero coefficient vector
with entries bounded by $H$ and a zero sum of distinct class
cluster powers. A minimal zero block involving independent
bases has bounded absolute powers by
[Evertse–Schlickewei–Schmidt](https://annals.math.princeton.edu/2002/155-3/p04):
the finitely many projective ratios fix the exponents of
an independent pair. This cannot occur at a sufficiently
late cluster. The same excludes every zero subsum of a
nonzero class-total difference there. The
[$`S`$-unit lower bound](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5)
for a nondegenerate signed sum then gives separation
$\gg_{D,H,\eta} y^{1-\eta}$. This proves the claimed count
and common window for the earlier parents.

For example a hypothetical omission set with a fixed positive
multiplicative separation cannot meet these central bands at
any sufficiently close alignment: choose $\delta H$ below
a constant depending on the separation and use even just the
companion pair of parents. The lemma does **not** show that
all large targets, or all hypothetical omissions, lie in
these bands for some near-alignment. In particular the
interval between near-alignments and the strips near their
multiples remain open.

## Exact analytic benchmark and finite replay

The family $(3,4,11,16)$ is critical, with singleton classes,
and has no tight cut. More generally any critical family
containing 3 and 4 and at least four bases has no tight cut.
At a tight cut $p_3\in[n,n+2]$ and $p_4\in[n,n+3]$.
If $p_4\ge16$, parity and residues modulo 8 force
$p_4-p_3=-1$ with $p_3$ an even power of 3
(the other possible odd differences 1 and 3 do not
match the residues of $-3^j$). Consecutive nonzero squares
cannot differ by 1. If $p_4=4$, the inequalities require
$n\le3$ (at $n=4$ the next 3-power is 9), while tightness
requires $S_0(n)=n\ge|D|\ge4$.

The exact finite replay below checks 1,856 remainders
in this benchmark, using three experimentally removable
powers under a finite-cut test. The finite replay does not
certify those particular removals at infinite horizon; the
safe-site argument supplies the infinite reference reserve
without relying on them.

~~~js
const D=[3,4,11,16], M=32768, all=D.flatMap(d=>{
 const out=[];for(let a=1;a<=M;a*=d)out.push({d,a});return out;
}).sort((a,b)=>a.a-b.a);
const removed=new Set([all.find(c=>c.a===1&&c.d===3),all.find(c=>c.a===1&&c.d===11)]);
function good(){
 let S=0;for(const c of all)if(!removed.has(c)){if(c.a>S+1)return false;S+=c.a;}return true;
}
if(!good())throw Error("reference gap");
const R=[];
for(const c of all)if(c.d===3&&c.a>=9&&(!R.length||c.a>=4*R.at(-1))){
 removed.add(c);if(good())R.push(c.a);else removed.delete(c);
}
let S=0,checkpoints=0;
for(const c of all)if(!removed.has(c)){
 if(c.a>S+1)throw Error("remaining ray gap");
 S+=c.a;checkpoints++;
}
let bits=1n;for(const c of all)if(!removed.has(c))bits|=bits<<BigInt(c.a);
const masks=R.reduce((A,c)=>[...A,...A.map(v=>v+c)],[0]);
let maskChecks=0;
for(let k=1;k<=M;k+=97)for(const v of masks)if(v<k){
 if(!(bits>>BigInt(k-1-v)&1n))throw Error("mask remainder");
 maskChecks++;
}
console.log({R,checkpoints,maskChecks});
~~~
