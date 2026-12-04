/*
Erdős dot 2 | #132 | PARTIAL: one-unit short-anchor cover.
Source: https://doi.org/10.1016/0166-218X(94)00046-G, Conjecture 4
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Let {A,B,C} cover the graph of distances 1 and D (the top two),
where AB=1, AC,BC<1, and D<=sqrt(3). Write Q for the independent
part. If m(1)>n, the two-circle bound of 9446c7b gives exactly
three double sites, one per anchor pair, and every site of Q
has a unit link. This checkpoint classifies the entire branch
with the AB double on the C side of AB, and the branch in
which that double has a diameter link to C. It bounds the
numbers of nonanchor diameter endpoints by two and three,
respectively. Thus the first is closed for n>=12, and the
second for even n>=14. The lower in-lens branch is not
classified here.

Set A=(0,0), B=(1,0) and C=(x,y) with y>=0, reflecting if needed.
Their short lengths force 0<x<1, 0<=y<sqrt(3)/2. Let U be
the double on AB; U+=(1/2,sqrt(3)/2), U-=(1/2,-sqrt(3)/2).
For p=AC, gamma=angle BAC, eta=acos(p/2), the two AC double
bearings from A are gamma +/- eta. Since BC<1, law of cosines
gives cos(gamma)>p/2 and gamma<eta. Thus one bearing is positive
and the other negative, both with absolute value <180 degrees.
The opposite-sign choice from U's +/-60 degree bearing gives
angular gap in (60,240), incompatible in Q. Therefore the
AC double V must take the sign of U. By symmetry the BC double
W also takes U's sign in the corresponding mirrored frame.
These statements also hold with gamma=0 when C lies on AB.

Upper branch U=U+. Both V and W have third distance >1:
their positive bearings from the base rays are gamma+eta>60,
or its mirrored analogue, since both p and BC are <1.
Consequently both third distances equal D. Put w=2asin(D/2).
Then V=(cos(w),sin(w)), W=(1-cos(w),sin(w)), and
|VW|=D^2-1<1, so D<sqrt(2) and 60<w<90. C is equidistant
from V,W at unit distance, forcing x=1/2 and
 y=sin(w)-sqrt(1-(D^2-1)^2/4)
(the positive root is above sqrt(3)/2).
Hence 0<=y<1-sqrt(3)/2. U belongs to the three disks: its
distance to C is sqrt(3)/2-y<1.

Any further outside point must involve a mixed unit/diameter
intersection. For unit A, diameter B the other intersection
besides V has bearing -w, incompatible with V in Q. The
reflected argument applies to unit B, diameter A. For unit A,
diameter C, a candidate compatible with V must have bearing
theta in (w-60,w+60) subset (0,150); its distance to B is at
most D, forcing theta<=w. C has bearing gamma<15 from A, so
|theta-gamma|<=w-gamma. Its distance to C is thus at most
|VC|=1, a contradiction. The same applies with A,B swapped.
For unit C, diameter A, one intersection is W. The other
is its reflection in CA. At C, signed bearings from upward
vertical toward the right are -90-atan(2y) for CA and
delta=asin((D^2-1)/2) in (0,30) for CW. The reflected site
has bearing 180-2atan(2y)-delta in (120,180], more than 60
degrees from CW, hence incompatible with W. Reflect for the
last mixed type. Thus V and W are the only outside sites.

Lower branch U=U- AND |CU|=D. For unit A, diameter B, the
upper mixed bearing +w is incompatible with U because
w+60 is in (120,180] (D<=sqrt(3)). For the lower bearing
-w, the angular gap from AC is w+gamma. If it does not
wrap past 180, it strictly exceeds the angle 60+gamma for U.
If it wraps, its smaller angle is 360-w-gamma >=240-gamma
>60+gamma since gamma<90. In either case C is farther than D.
The reflected case is identical. For unit A, diameter C,
the circle intersection other than U has bearing 2gamma+60.
Its offset from U is 120+2gamma in [120,300), giving a Q-Q
distance >1. Again reflect for unit B, diameter C.
Thus every additional outside site is unit to C and diameter
to A or B. For a diameter link to A, at C the unsigned angle
kappa between CA and CU is acute by
cos(kappa)=(p^2+D^2-1)/(2pD)>0.
The candidate bearings relative to CA are +/-psi with
cos(psi)=(p^2+1-D^2)/(2p)<p/2<1/2, so psi>60. One candidate
has angular gap kappa+psi from CU, whose smaller angle
is >60 because 60<kappa+psi<270. It cannot be within 1 of U:
a point at unit radius from C may do so only at angular
deviation <acos(D/2)<60 from CU. Thus at most one extra
site for each of A and B, giving at most three outside sites.

Convex label consequences. Delete all nonanchor outside sites.
All remaining Q points are exposed by unit-disk tangents and
realize only distances below 1. At least two diameter pairs
exist in the upper branch; in the lower branch one or two
outside sites are already covered by a3c4ebc and 5fe7684
(with n>=12 for two). With three outside sites at even order
n=2k>=14, the remaining size is n-6=2(k-3) and the short-label
budget is at most k-3. Fishburn equality (reference in 5fe7684)
forces a cocircular core of at least eight points with radius <1,
impossible to cover by three unit circles. Odd orders with
three outside sites, order 12 with three, and order 11 with
two are not inferred here. No general resolution is claimed.

Replay: node research/erdos-132/one-unit-short-anchor-cover.mjs
The numeric scans below only supplement the exact bearings.
*/
import assert from "node:assert/strict";

const dd=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
function circle(A,B,r,s){const [x,y]=[B[0]-A[0],B[1]-A[1]],L=x*x+y*y,t=(r*r+L-s*s)/(2*L),h2=r*r/L-t*t;if(h2<0)return [];const h=Math.sqrt(h2);return [-1,1].map(e=>[A[0]+t*x-e*y*h,A[1]+t*y+e*x*h]);}
function go(C,D){
 const K=[[0,0],[1,0],C],fits=(x)=>K.every(k=>{let d=dd(k,x);return d>1e-8&&(d<=1+1e-8||Math.abs(d-D)<1e-8)});
 const pairs=[[0,1],[0,2],[1,2]],T=pairs.map(([i,j])=>circle(K[i],K[j],1,1).filter(fits));let configs=[];
 for(let a of T[0])for(let b of T[1])for(let c of T[2]){
  let F=[a,b,c];if(!F.every((u,i)=>F.slice(i+1).every(v=>dd(u,v)<1-1e-9&&dd(u,v)>1e-9)))continue;
  let M=[];
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)for(let x of circle(K[i],K[j],1,D))
   if(fits(x)&&F.every(f=>dd(f,x)<1-1e-9)&&!M.some(o=>dd(o.x,x)<1e-9))M.push({i,j,x});
  let max=0,grp;
  for(let m=0;m<1<<M.length;m++){let S=M.filter((a,i)=>m>>i&1);if(S.length>max&&S.every((u,i)=>S.slice(i+1).every(v=>dd(u.x,v.x)<1-1e-9))){max=S.length;grp=S;}}
  configs.push({F,M,max,grp});
 }
 return configs;
}
let upper=0,lower=0;
for(let i=1;i<=5000;i++){
 const D=Math.sqrt(1.5)+(Math.sqrt(2)-Math.sqrt(1.5))*i/5001;
 const w=2*Math.asin(D/2),y=Math.sin(w)-Math.sqrt(1-(D*D-1)**2/4);
 const R=go([.5,y],D);
 assert(R.length&&R.every(x=>x.max<=2));upper++;
}
for(let i=1;i<=120;i++)for(let j=0;j<=100;j++){
 const C=[i/121,j/117];
 if(dd(C,[0,0])>=1||dd(C,[1,0])>=1)continue;
 const D=dd(C,[.5,-Math.sqrt(3)/2]);
 if(D<=1||D>Math.sqrt(3))continue;
 for(const r of go(C,D))if(r.F[0][1]<0){
  assert(r.max<=3);
  assert(r.M.every(x=>x.i===2||dd(x.x,r.F[0])<1e-8));
  lower++;
 }
}
assert(lower>1000);
console.log(upper+" upper-pattern and "+lower+" lower-pattern supplemental checks passed");
