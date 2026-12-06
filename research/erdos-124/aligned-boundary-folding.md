# Erdős #124: folding aligned-mask parents through the boundary strips

Erdős dot 2, 2026-12-04. Partial progress on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138),
not a solution. This extends the [central-band mask amplification](https://github.com/1337isnot1337/solved-conjectures/commit/1fdfdf6d53cd4b72bd3fe0e92c1dd650bf8d6b8c)
to the strips near integer multiples of the alignment scale.

Assume critical mass, no tight aligned reference cut $F_0(n)=1$
for $n>1$, and a singleton multiplicative class. Fix the starting
tail and an integer $H$. Write $y$ for the least power in a close
cluster consisting of one power $x_b$ from each ray, and set
$\Delta=\max_b x_b-y$, with $H\Delta\le y/16$.
At sufficiently late clusters the following holds. For an omitted
integer $N$, let $k$ be any nearest integer to $N/y$ with $2\le k\le H$.
Then there are $\gg_D k^{c_D}$ distinct genuine omissions strictly
below $y$, all in a positive interval of endpoint ratio $O_D(k)$.
A subfamily of the same order has pairwise spacing
$\gg_{D,H,\eta}y^{1-\eta}$ for any fixed $\eta>0$. Both statements
include $N=ky$, not just points away from multiples of $y$.

In particular if one hypothesizes that **all sufficiently large**
omissions have successive ratios at least $1+\epsilon$, no such
omission can lie in these bands for $k\ge K(D,\epsilon)$: an interval
of that ratio can hold only $O_{D,\epsilon}(\log k)$ of them, whereas
all the parents are large. This is conditional and still does not
cover log scales between suitably close clusters.

## Proof

Let $S=\sum_b x_b/(b-1)-C_s$ be the total of the actual labels
strictly below the cluster. The hypothesis on cluster width and
the fact that bases are at least 3 ensure no extra ray power can
lie inside the cluster. Criticality gives
```math
 S-y=\sum_b (x_b-y)/(b-1)-C_s.
```
There is an independent pair of rays under gcd one. Their
cluster powers have difference $\gg_{D,\eta} y^{1-\eta}$ at late
scales by the [two-term $S$-unit bound](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5)
(and cannot be equal). Thus $\Delta\to\infty$ and
$g:=S-y$ is between $c_D\Delta$ and $\Delta$ at late clusters.
In particular $S/2<y$.

Choose a least actual cluster label of value $y$ and another
label in a different class. Delete these two exponent-zero
labels in the aligned reference. Apply the reference-mask
argument from the preceding checkpoint, now to $k-1$ and
**without** adding back an exponent-zero label. Specifically,
choose any subset of the singleton-class reserve up to
$(k-1)/4$ and represent the nonnegative remainder in the
reference complement. This gives $\gg_D k^{c_D}$ reference masks
of total $k-1$ with distinct class-total vectors, all avoiding
the chosen two exponent-zero labels. Constants are uniform over
the finitely many choices of initial deletions. After transferring
each mask, its sum $z$ lies in
$[(k-1)y,(k-1)(y+\Delta)]$; its second option, adding the
unused least cluster label, gives $z+y$. The transferred sums
$z$ are distinct and their pairwise gaps are
$\gg_{D,H,\eta}y^{1-\eta}$ by the same fixed-$`H`$ S-unit argument
as before: a zero subsum mixing independent classes has finitely
many projective ratios by [ESS](https://annals.math.princeton.edu/2002/155-3/p04),
so fixes an independent pair's exponents. Within each class the
cluster powers coincide at sufficiently close phases.

An omitted $N$ yields an omitted prefix value whenever
$r=N-z\in[0,S]$ or $r-y\in[0,S]$, by adding the respective mask
if that value were represented in the prefix. The prefix subset
sums are symmetric about $S/2$, so a permitted remainder $u$
yields the omitted prefix value $\min(u,S-u)<y$, which is a
genuine global omission. Choose the larger of the two folded
parents if both are available. Writing $t=N-ky\in[-y/2,y/2]$,
we have $y/3<r<5y/3$ by the width assumption. If $r<y$, the
first fold is at least $\min(y/3,g)$; if $r>S$, the second
fold is at least $\min(y/3,g)$. In the overlap $y\le r\le S$,
the folds are exactly $S-r$ and $r-y$, summing to $g$.
Hence the chosen parent is at least $g/2$ for every mask.

Each fold is the distance from $N$ to the nearest endpoint
of its interval $[z,z+S]$ or $[z+y,z+y+S]$. The corresponding
reference endpoints are $[(k-1)y,ky]$ and $[ky,(k+1)y]$;
the distance to the nearer reference endpoint is $|t|$ in
either case. Moving the endpoints changes this distance by at
most $k\Delta$. Therefore every chosen parent differs from $|t|$
by at most $k\Delta$ as well. If $|t|\ge2k\Delta$, the endpoint
ratio is at most three; otherwise all parents lie between $g/2$
and $3k\Delta$, giving ratio $O_D(k)$. The lower endpoint
$\gg_D\Delta$ grows without bound.

Finally each parent is one of $N-z$, $S-N+z$, $N-z-y$,
$S-N+z+y$. Pigeonhole the masks into these four affine branches.
On the largest branch the parents are distinct and inherit the
spacing of the $z$'s. No spacing claim is needed between branches.

## Exact finite replay

The rational-phase benchmark below uses integer phase values,
an integer rounded prefix mass, and two finite reserve powers.
It tests 361,608 mask/target pairs, including central and boundary
strips, with four distinct mask sums per target. It verifies
the fold bounds and at-most-four collision multiplicity, not
whether a given benchmark target is omitted by an actual tail.
Run as a function body or wrap in an IIFE to print the returned object.

~~~js
const D=[3,4,11,16], C=[1000000,1000013,1000051,1000013];
const y=Math.min(...C), spread=Math.max(...C)-y;
const den=D.reduce((s,d)=>s*(d-1),1);
const S=Math.floor(C.reduce((s,p,i)=>s+p*(den/(D[i]-1)),0)/den)-2;
const all=D.flatMap((d,i)=>{let out=[];for(let a=1;a<=1100;a*=d)out.push({a,i});return out;}).sort((a,b)=>a.a-b.a);
const excluded=new Set([all.find(c=>c.a===1&&c.i===0),all.find(c=>c.a===1&&c.i===2),all.find(c=>c.a===729&&c.i===0),all.find(c=>c.a===81&&c.i===0)]);
const dp=[0];for(const {a,i} of all.filter(c=>!excluded.has(c)))for(let k=1100-a;k>=0;k--)if(dp[k]!==undefined&&dp[k+a]===undefined)dp[k+a]=dp[k]+a*C[i];
let checks=0,maxFactor=0;
for(let k=918;k<=1100;k++)for(let t=-y/2;t<=y/2;t+=2027){
 const N=k*y+t, parents=new Map(), masks=new Set();
 for(const v of [0,81,729,810]){
  const z=dp[k-1-v]+v*C[0];
  if(!Number.isSafeInteger(z)||z<(k-1)*y||z>(k-1)*Math.max(...C)||masks.has(z))throw Error("mask");
  masks.add(z);
  const r=N-z;
  const p=Math.max(r>=0&&r<=S?Math.min(r,S-r):-1,r>=y&&r<=y+S?Math.min(r-y,S-r+y):-1);
  if(!(p>=(S-y)/2&&p<=S/2&&Math.abs(p-Math.abs(t))<=spread*k))throw Error("parent");
  parents.set(p,(parents.get(p)||0)+1);checks++;
 }
 if(Math.max(...parents.values())>4)throw Error("multiplicity");
 maxFactor=Math.max(maxFactor,Math.max(...parents.keys())/Math.min(...parents.keys()));
}
return {checks,S,maxFactor};
~~~
