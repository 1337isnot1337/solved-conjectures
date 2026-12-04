/*
Erdős dot 2 | #132 | PARTIAL: finish the symmetric one-unit cover.
Source: https://doi.org/10.1016/0166-218X(94)00046-G, Conjecture 4
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Assume {A,B,C} covers the two-longest-distance graph (lengths 1,D),
AB=1, AC,BC<1, and the AB double tip does not have
a diameter link to C. Then there is a positive subdiameter length
with multiplicity <=n. This completes the inward-tip branch of
f96178b, including the previously missing order 11. The diameter-
linked base tip and other covers are not resolved here.

Geometry. Each anchor pair has distance <=1, so its two unit
intersections are at least sqrt(3) apart and only one may be in Q.
Thus the surplus count of 9446c7b applies at ANY D: since AB is
the only anchor unit edge, m(1)>n forces three distinct doubles
U,V,W with pairs AB,AC,BC and every Q site to have a unit link. Take A=(0,0), B=(1,0), C above or on AB.
Angles of AC at A are gamma in [0,90), with eta=acos(|AC|/2)>60
and gamma<eta because BC<1. The bearings of V at A must be the
same sign as U's bearing (+/-60), giving gamma+eta if U is
above, gamma-eta if below. The reflected statement holds for W
from B. See f96178b for the angular compatibility argument.

If U is above, V,W each have third length >1 (bearing >60
from the corresponding base ray), hence D. If U is below and
within the C unit disk, V cannot also be in the lens. On the A
unit circle the AB and AC disk arcs impose lower endpoints
-60 and gamma-eta, respectively. For both U,V to be in both
disks, each of these two endpoints would have to be at least
the other, so they would coincide. This is impossible for
the distinct doubles. Thus V is at distance D from B. Put
w=2asin(D/2); then V=(cos(w),-sin(w)) and 60<w<90 since
gamma-eta lies in (-90,0). If W is not outside, it must be
(1-cos(t),-sin(t)), where 0<t<60 (bearing at B relative to
BA, toward below). Equality t=60 would make W=U, forbidden.
For every height y>=0 at which the disk at V has a nonempty
horizontal slice, that slice lies strictly inside the same
height slice of the unit disk at W. Indeed, at y=0 the
intervals are [0,2cos(w)] and [1-2cos(t),1], with strict
containment. For larger y, the horizontal half-width of the
V disk shrinks by at least as much as the W disk. This follows
by integrating the increasing function z/sqrt(1-z^2) from
z=sin(w), respectively z=sin(t), over the same height
interval (or by continuity at the top). Thus C cannot be on
both unit circles. W must be outside, with its third length D.

Reflecting across AB if needed, both branches now have this
common description. Write t=cos(w) in (0,1/2), s=sqrt(1-t^2),
u=sqrt(3/4+t-t^2), H=sqrt(3)/2. Then
 U=(1/2,H), V=(t,s), W=(1-t,s), C=(1/2,y), y=s-u.
Indeed V,W are forced by the unit and diameter links, their
pair distance D^2-1<1 forces w<90, and the upper intersection
C=(1/2,s+u) would violate AC,BC<1. We have |y|<1-H as
H<s,u<=1. In this description C is allowed on either side
of AB.

Only V,W can be outside the anchor lens. The six mixed
center types reduce by reflection to (A,B),(A,C),(C,A)
(first center unit). For (A,B) the companion of V is at
bearing -w, incompatible with V since 120<2w<180. For (A,C)
any candidate compatible with V has bearing theta in
(w-60,w+60), and distance <=D from B forces theta<=w.
Here C has bearing gamma=atan(2y) with |gamma|<15. Thus
|theta-gamma|<=w-gamma whether gamma is positive or negative.
Its distance to C is at most |VC|=1, impossible. For (C,A),
one intersection is W. Reflecting CW across CA gives the
other bearing, measured at C clockwise from up:
180-2atan(2y)-delta, delta=asin((1-2t)/2) in (0,30).
This lies in (120,210), at smaller angular separation
>60 from delta; the other site is incompatible with W.

The convex-core argument in 5fe7684 closes n>=12: there are
two outside sites, every Q point has a unit link, and at least
two diameters. Smaller orders through ten use a3c4ebc's
small-order source. It remains to eliminate n=11, with
at most three labels below 1 in a counterexample.

Order 11. Mandatory short labels include
 a=|UV|=2sin((w-60)/2), b=|VW|=1-2t, c=|UC|=H-y,
 p=|AC|=sqrt(1/4+y^2).
We have a<b (both vanish at w=60 and b grows with derivative
2sin(w) while a grows with derivative <=1 in radians).
Also
 p^2-a^2=2t(1-t)*(1-2s/(2u+sqrt(3)))>0,
using 2u-sqrt(3)=4t(1-t)/(2u+sqrt(3)). And c>p because
c^2-p^2=1/2-2Hy>0 by y<1-H. The only collisions are b=p or
b=c. For the former, y=(1/4-t)/(s+u), so |y|<|1/4-t|;
b<1/2<=p for t>1/4, and b>1/2+|y|>=p for t<1/4. Thus
b=p only at t=1/4. For b=c, b increases strictly in w and
y=s-u increases strictly as well (s increases and u decreases
over this w range), so at most one root. Directed intervals
bracket it in t in [0.104907,0.104908].

If either collision holds, the three distinct allowed short
labels are a,b,c. Any additional vertex in Q has distances in
{a,b,c} to U,V,W, and distances in {a,b,c,1} to A,B,C (no further
diameter site). Intersect the U,V circles for all nine ordered
radius pairs, then test the mandatory remaining contacts by
directed BigInt intervals. The certificate below eliminates
all candidates in both collision cases, ruling out order 11.

Replay: node research/erdos-132/one-unit-symmetric-cover.mjs
*/
import assert from "node:assert/strict";
const M=10n**24n;
const fl=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y), ce=(x,y)=>-fl(-x,y);
const q=(n,d=1)=>[fl(BigInt(n)*M,BigInt(d)),ce(BigInt(n)*M,BigInt(d))];
const add=([a,b],[c,d])=>[a+c,b+d], neg=([a,b])=>[-b,-a], sub=(x,y)=>add(x,neg(y));
function mul([a,b],[c,d]){
 const ss=[a*c,a*d,b*c,b*d].sort((u,v)=>u<v?-1:u>v?1:0);
 return [fl(ss[0],M),ce(ss[3],M)];
}
const inv=([a,b])=>{assert(a>0n);return [fl(M*M,b),ce(M*M,a)];};
const pow2=([a,b])=>{
 const p=a*a,q=b*b,lo=a<=0n&&b>=0n?0n:p<q?p:q,hi=p>q?p:q;
 return [fl(lo,M),ce(hi,M)];
};
function sqrtfloor(t){let a=0n,b=t+1n;while(b-a>1n){const m=(a+b)/2n;if(m*m<=t)a=m;else b=m;}return a;}
const sr=([a,b])=>{assert(b>=0n);return [sqrtfloor((a>=0n?a:0n)*M),sqrtfloor(b*M)+1n];};
const one=q(1),two=q(2),half=q(1,2),H=sr(q(3,4));
const vadd=(a,b)=>a.map((x,i)=>add(x,b[i])), vsub=(a,b)=>a.map((x,i)=>sub(x,b[i]));
const sc=(a,t)=>a.map(x=>mul(x,t)), perp=([x,y])=>[neg(y),x];
const d2=(a,b)=>{const [x,y]=vsub(a,b);return add(pow2(x),pow2(y));};
const cross=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
const y=t=>sub(sr(sub(one,pow2(t))),sr(sub(add(q(3,4),t),pow2(t))));
const guard=t=>sub(sub(one,mul(two,t)),sub(H,y(t)));
const l=q(104907,1000000),r=q(104908,1000000);
assert(guard(l)[0]>0n&&guard(r)[1]<0n);
function verify(t){
 const s=sr(sub(one,pow2(t)));
 const A=[q(0),q(0)],B=[one,q(0)],C=[half,y(t)],U=[half,H],V=[t,s],W=[sub(one,t),s];
 const a=d2(U,V),b=d2(V,W),c=d2(C,U),short=[a,b,c],long=[...short,one];
 const diff=vsub(V,U),I=inv(a);
 let tested=0,remain=0;
 for(const R of short)for(const S of short){
  const h=mul(half,mul(add(sub(R,S),a),I));
  const k=sub(mul(R,I),pow2(h));if(k[1]<0n)continue;
  const foot=vadd(U,sc(diff,h)),normal=sc(perp(diff),sr(k));
  for(const p of [vadd(foot,normal),vsub(foot,normal)]){
   tested++;
   if([A,B,C].every(x=>long.some(j=>cross(j,d2(p,x))))&&short.some(j=>cross(j,d2(p,W))))remain++;
  }
 }
 assert(remain===0);return tested;
}
console.log((verify(q(1,4))+verify([l[0],r[1]]))+" exact trial sites; no surviving extras");
