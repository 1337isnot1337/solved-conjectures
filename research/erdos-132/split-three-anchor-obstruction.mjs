/*
Erdős dot 2 | Erdős #132 (Erdős–Pach / Erdős–Fishburn, Conjecture 4)
Primary source: https://doi.org/10.1016/0166-218X(94)00046-G
Status: partial structural reduction, not a solution.
Checkpoint: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Let 1 be the second-largest distance and D>1 the diameter. Suppose the
graph of lengths 1,D admits a split partition (a clique K of at most
three vertices, and an independent part B). Below we classify exactly
when the count m(1) can exceed n within this partition, expressed as
presence of special points and the number of zero-unit neighbors.
There is no assertion that all the remaining patterns are counterexamples.

Let e be the number of unit lengths within K, t the number of sites in B
with exactly two unit links to K, u the number with three, and z the
number with zero. Then m(1)-n = e-|K|+t+2u-z. All B-B distances are <1.
For |K|<=1 this is nonpositive; for |K|=2 the bound follows since if
e=1 the two intersections of unit circles are sqrt(3) apart, and if
e=0 there are at most two intersections.

Here is the analytic classification for |K|=3:

e=3. The only double sites are the three reflections of a triangle
vertex across its opposite side, since the other intersections are
anchors. Each has third length sqrt(3); the reflections are pairwise
distance 2. No triple. Thus overfull iff one reflection is present and
z=0 (necessarily D=sqrt(3)).

e=2. Take |AB|=D, |AC|=|BC|=1, theta=angle ACB in (60,180] degrees.
Write c=cos(theta/2), s=sin(theta/2), so D=2s. The AB intersections
are C and R (equal at theta=180), with |CR|=2c. A second genuine
intersection R is allowed only at theta=90 or theta>=120, by comparison
with 1 and D. The other four candidates are on the unit circle at C:
rotate the rays CA and CB by 60 degrees toward each other (near) or
away (far). Their distances to the missing anchor are respectively
2 sin((theta-60)/2) and 2 sin((theta+60)/2). The near value is strictly
below D, and is <=1 iff theta<=120. The far value is >1 throughout this domain, and can equal D only
at theta=150. At theta=120
the two nears and R coincide and make the sole triple. For theta>120
only R is possible away from 150; at 150 the far sites are sqrt(2)
apart and each has squared distance 1+4c^2-4c cos(theta/2+60)>1
from R. Thus for theta>120, t<=1 and u=0 and m(1)<=n. At theta=180
the degenerate anchor triangle is covered too: R=C, near and far
lengths are sqrt(3), disallowed. For theta<120 both near sites are
compatible (their angular separation is 120-theta), and at theta=90
R is also compatible with each: squared distance 1+2c(c-sqrt(3)s)<1.
Therefore:
- theta<120: overfull exactly when t-z>=2, with t counting the two
  nears and also R if theta=90.
- theta=120: overfull exactly when the triple is present and z=0.
- theta>120: never.
The theta=90 exception can reach excess 2, not just excess 1.

e=1. Set A=(0,0), B=(1,0), C=(1/2,h), h=sqrt(D^2-1/4).
Let T=sqrt(2+sqrt(3)) and phi=(1+sqrt(5))/2. The lower AB circle
intersection has distance h+sqrt(3)/2>D to C. The upper is available
iff D<=T, as h-sqrt(3)/2 is <D and equals 1 at T.
For D<=2, write psi=acos(1/(2D)), eta=acos(D/2). The AC circle
intersections have polar angles psi-eta and psi+eta at A, in (0,180),
with distances to B of 2 sin((psi+-eta)/2). The near distance is
strictly <D because psi+eta<180, and is <=1 precisely for D<=T:
psi-eta increases strictly, and at T the upper AB intersection
is on the C unit circle and has angle 60. The far distance is >1
since psi>60. It equals D iff psi+3eta=180, equivalent on this
domain to D=phi: taking cosines gives D^4-3D^2+1=0, and at phi
the angles are 72 and 36 degrees. The BC pair is symmetric.
At phi the two choices for either AC or BC are sqrt(4-D^2)>1
apart, hence each pair supplies at most one site to B. At T the
upper and both near candidates coincide in a single triple;
there is then no overfull runner-up. For D>T no candidate exists,
including D>2 where AC and BC circles do not meet. Thus overfull
iff 1<D<T, all three anchor pairs have a double site, and z=0.
The analytic criterion is on the sites actually in B; at phi a
choice of far site is not presumed compatible with every other choice.

e=0. The anchors form an equilateral triangle of side D. For D<=2,
put h=sqrt(1-D^2/4), H=sqrt(3)D/2. For each pair the inner
intersection has distance H-h>0 to the third anchor (since D>1);
this is <D, and <=1 iff D<=sqrt(3), by strict monotonicity.
At D=sqrt(3) all three inner intersections coincide at the center,
a triple. The outer intersection has distance H+h>1 and can be
admissible only if H+h=D, i.e., D=T. At this value different outer
intersections have distance D/2+sqrt(3)h=(sqrt(3)-1)D=sqrt(2).
At D=2 the coincident intersections are inadmissible; D>2 has none.
Hence t+2u<=3, so never overfull.

Open step: outside these reductions, find a rare SHORTER distance for
overfull patterns, or deal with split cliques of size >=4 and graphs
without a split partition. No claim of a proof of general #132.

Replay: node research/erdos-132/split-three-anchor-obstruction.mjs
The floating-point cross-check enumerates unit-circle intersections
and compatible subsets over a grid plus exact exceptional parameter
expressions. It supplements the analytic calculation; it is not a proof.
*/
import assert from "node:assert/strict";

function hit(D,mask){
 let len=i=>(mask>>i&1)?D:1, a=len(0), b=len(1), c=len(2), x=(a*a+b*b-c*c)/(2*a);
 if(a>b+c||b>a+c||c>a+b)return null;
 const y=Math.sqrt(Math.max(0,b*b-x*x));
 let p=[[0,0],[a,0],[x,y]], dist=(p,q)=>Math.hypot(p[0]-q[0],p[1]-q[1]), eq=(x,y)=>Math.abs(x-y)<1e-8, pool=[];
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
 let [u,v]=p[i], [w,z]=p[j], l=dist(p[i],p[j]); if(l>2+1e-8) continue; let h=Math.sqrt(Math.max(0,1-l*l/4));
 for(let sign of [1,-1]){let q=[(u+w)/2+sign*(v-z)*h/l,(v+z)/2+sign*(w-u)*h/l]; let d=p.map(t=>dist(t,q));if(d.some(t=>t<1e-8||t>D+1e-8||t>1+1e-8&&!eq(t,D)))continue;if(pool.some(t=>dist(t.q,q)<1e-8))continue;pool.push({q,d,w:d.filter(t=>eq(t,1)).length-1});}
 }
 let best=0, chosen=null;
 for(let k=1;k<1<<pool.length;k++){let group=pool.filter((_,i)=>k>>i&1);if(!group.every((p,i)=>group.slice(i+1).every(q=>dist(p.q,q.q)<1-1e-8)))continue;let val=group.reduce((t,p)=>t+p.w,0);if(val>best){best=val;chosen=group}}
 return [3-mask.toString(2).replaceAll("0","").length+best,chosen,pool]
}

const T=Math.sqrt(2+Math.sqrt(3)), phi=(1+Math.sqrt(5))/2;
let tested=0;
for(const D of [...Array.from({length:20000},(_,i)=>1+(i+1)/10000),
                 Math.SQRT2,Math.sqrt(3),T,phi,2*Math.sin(5*Math.PI/12)]) {
 for(const mask of [0,1,3,7]){
  const result=hit(D,mask);
  if(!result)continue;
  const [max]=result;
  if(mask===0) assert(max===(D===Math.sqrt(3)?4:3));
  if(mask===1) {
    if (D===Math.SQRT2) assert(max===5);
    else if(D<=Math.sqrt(3)) assert(max===4);
    else assert(max<=3);
  }
  if(mask===3) {
    if(D<T) assert(max===4);
    else assert(max<=3);
  }
  if(mask===7) assert(max<=3);
  tested++;
 }
}
console.log(tested+" anchor parameter-pattern checks passed");
