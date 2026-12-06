# Erdős #124: near-collision exclusion and separated omission clusters

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

**Result.** Under any established fixed-shape complemented-band
tree hypotheses, if omissions are infinite then, for every
fixed $0<\delta<1$, there exist constants $c,C,\rho,\epsilon>0$
such that for all sufficiently large $X$ there is a scale
$Y\in[X^\rho,X]$ with at least $Y^\epsilon$ genuine omissions
in $[cY,CY]\cap[1,X]$, pairwise separated by more than
$Y^{1-\delta}$. Thus the [power-law count](https://github.com/1337isnot1337/solved-conjectures/commit/6ba53f6)
can be witnessed on one comparable-scale cluster, with
separation arbitrarily close to the scale in a fixed-power sense.
The constants and lower-bound exponent can deteriorate as
$\delta$ decreases. Still no contradictory upper bound.

## 1. Near-collision exclusion for independent classes

Use a finite set $A$ of $r\ge2$ pairwise multiplicatively
independent primitive roots. Set $Q_a(Y)=a^{\lceil\log_aY\rceil}$.
Choose $\eta>0$ admissible for the
[exact class-total lemma](https://github.com/1337isnot1337/solved-conjectures/commit/6ba53f6),
and also require $(r-1)\eta<\delta$.
For each fixed $M$ and sufficiently large $Y$, if
```math
 Q_a(Y)\mid S_a,\qquad |S_a|\le M Y^{1+\eta},\qquad
 (S_a)_{a\in A}\ne0,
```
with integer $S_a$, then $|\sum_a S_a|>Y^{1-\delta}$.

Discard zero coordinates; write $B$ for the support and $m=|B|$.
If $m=1$, the magnitude is at least $Y$. If $m\ge2$ and the
sum $t$ is at most $Y^{1-\delta}$ in absolute value, work in
$m$ variables $x_i=S_{a_i}$, *without imposing* a zero-sum
hyperplane. At infinity take the sum form and all but one
coordinate form: these are independent, with determinant
of absolute value 1. At every finite prime dividing the
roots take **all** $m$ coordinate forms this time. Their
combined local product is at most $`\prod_{a\in B}Q_a(Y)^{-1} \le Y^{-m}`$. The archimedean product is at most
$|t|(M Y^{1+\eta})^{m-1}$. The product over all places is
therefore $O_M(Y^{-\delta+(m-1)\eta})$.
This gives a fixed positive saving against $`\|x\|_\infty`$
and places the vectors in finitely many proper linear
subspaces by the
[p-adic Subspace Theorem, Thm. 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2).

Each such subspace gives a fixed nonzero rational equation
in some of its coordinates. This time the relation may
use the entire support, but the exact class-total lemma
already handles *every* support with arbitrary fixed
coefficients at the same admissible $\eta$. It excludes the
finitely many new relations at large $Y$. This completes
the near-collision proof. It concerns sums of independently
highly divisible class totals, not just differences between
individual powers. It allows internal same-class cancellation:
if every class total is zero, it deliberately says nothing.

## 2. Pass separation through the final fold

Choose the thinned anchor window with top $Z\le Y^{1+\eta}$
by the proportional-window count used for collision-free
trees. The same finite partition gives $Y\ge X^\rho$ for
some fixed $\rho>0$ and depth $k\gg\log X$. Take the top
anchor sufficiently below $X$ by a fixed factor to ensure
the terminal fold stays below $X$.

For any two raw leaves their difference is the signed sum
from the first split and later bands. Its nonzero class
total is certified by the earlier first-split dominance
argument. Every class total is divisible by $Q_a(Y)$ and
is $O_D(Z)$, so the near-collision bound applies to every
pair. The raw terminal leaves lie in $[c_0Y,S-c_0Y]$,
where $c_0$ is a fixed positive margin fraction in
the chosen chart (equivalently take a fixed smaller
constant below all the chart margins). Also $S\asymp Y$.
Keep the more numerous side of $S/2$ before folding.
On that side the fold is an isometry; no new near-collisions
are introduced. At least $2^{k-1}$ genuine omissions
therefore remain in a comparable-scale interval and have
the stated separation. Their exponential count in
$\log X$ implies at least $Y^\epsilon$ at large $X$.

A length-$`O(Y)`$ interval can still accommodate
$O(Y^\delta)$ points at that spacing, so this argument
does not itself force a contradiction; narrowing the
anchor window to improve separation also reduces the
available depth. It strengthens what an infinite omission
set would need to look like, rather than bounding it above.

## Exact algebra diagnostic

Checks unit determinants for 27 choices of the
archimedean form system and 5,997 exact product
identities or inequalities. No numerical cutoff is
used in the theorem itself.

~~~js

let formChecks=0,clearanceChecks=0;
function det(A){if(!A.length)return 1;return A[0].reduce((s,t,i)=>
 s+(i%2?-1:1)*t*det(A.slice(1).map(r=>r.filter((_,j)=>j!==i))),0);}
for(let m=2;m<=7;m++)for(let i=0;i<m;i++){
 const M=Array.from({length:m},(_,r)=>Array.from({length:m},(_,c)=>r===i?1:r===c?1:0));
 if(det(M)!==1)throw Error("archimedean forms not independent");
 formChecks++;
}
const bases=[3n,4n,7n];
for(let Y=2n;Y<=2000n;Y++){
 const Q=bases.map(a=>{let v=a;while(v<Y)v*=a;return v;});
 for(let k=0;k<3;k++){
  const T=Q.map((a,i)=>a*BigInt(i===k?-3:2)),v=T.reduce((a,b)=>a+b,0n);
  const A=T.reduce((s,t,i)=>s*(i===k?1n:t),v);
  const norm=T.reduce((n,t)=>(t<0n?-t:t)>n?(t<0n?-t:t):n,0n);
  const abs=x=>x<0n?-x:x;
  if(abs(A)>abs(v)*norm**2n)throw Error("archimedean product");
  clearanceChecks++;
 }
}
return {formChecks,clearanceChecks};

~~~
