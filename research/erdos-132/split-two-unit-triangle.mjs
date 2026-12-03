/*
Erdős dot 2 | #132 | PARTIAL: reduce the two-unit-side split triangle.
Source: Erdős–Fishburn (1995), Conj. 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Problem: https://www.erdosproblems.com/132
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Let K,Q split the graph of the top two distances, normalized to 1 and
D>1, with K a triangle and pair distances inside Q strictly below 1.
A nonanchor with all three links in {1,D} can be moved into K; the
four-anchor theorem then applies (research checkpoint 8b78d30).
Consequently the all-unit triangle is closed: if the runner-up is
overfull, its reflected tip is promotable (see 9fd48e4). The all-
diameter triangle already had m(1)<=n.

Now take AB=D and AC=BC=1 and let theta be angle ACB. We show that
the entire theta>=90 degree regime is settled, and in the remaining
case there are at most two explicitly identified extra diameter links.

From 9fd48e4, if theta>120 degrees then m(1)<=n; if theta=120 and
m(1)>n then the triple-unit point promotes. If theta=90 and a third
AB intersection is in Q (reflection of C over AB, distinct from C),
it promotes, with length D to C. Thus assume 60<theta<120, m(1)>n,
and no promotable point. By that checkpoint the only allowed doubles
are the two near tips U,V. The surplus calculation forces BOTH tips
to be present and EVERY q in Q to have a unit link. In coordinates
C=(0,0), A=(-sin(theta/2),-cos(theta/2)), B=(sin(theta/2),-cos(theta/2)),
one tip has unit links to A,C and is obtained by rotating CA toward
CB by 60 degrees, and the other by the reflected operation.
Every additional diametral pair now consists of an anchor and a q
which also has a unit link to a distinct anchor. Enumerate ordered
pairs (unit center, diameter center), up to reflection.

(C,A). On the unit circle at C, intersection at distance D from A
requires angular offset +/-theta from CA. One is the anchor B. The
other has distance 2 sin(theta) from B, strictly exceeding
D=2 sin(theta/2) since theta<120. No extra site.

(A,B). Use coordinate frame with A at origin and AB the positive
horizontal axis. The bearings from A of the circle intersections
are +/-w where w=acos(1/(2D))>60 degrees. The bearing of C is
lambda=90-theta/2 in (30,60). The near tip from the pair A,C has
bearing lambda-60, since the ray AC rotated toward AB by 60 degrees
gives the near tip. Its distance to the +w intersection exceeds 1
(the gap w-lambda+60 is in (60,180)). As both would be in Q this
eliminates +w. For the -w intersection the angular gap to C is
w+lambda, in (90,180), so its distance to C exceeds 1. The only
admissible value is D and then the intersection promotes. Hence
neither intersection can give an extra diameter link here.

(A,C). Return to the coordinates centered at C above. The
D-circle at C and unit circle at A meet where the angle from
CA is +/-acos(D/2)=+/-(90-theta/2). The two points are
(-D,0) and F=(D cos(theta),-D sin(theta)).
The first is farther than D from B (positive horizontal projection
of B suffices). For F, the angle at C against CB has cosine
sin(3theta/2); therefore
 |FB|^2 = 1 + D^2 - 2 D sin(3theta/2)
        = (D^2-1)^2
using D=2 sin(theta/2) and the sine triple-angle formula.
If theta>=90, this gives |FB|>=1, so any admissible F promotes
(whether the permitted length is 1 or D). If theta<90, |FB|<1
and F is the only possible site that is unit from A and diameter
from C; the reflected site is the only other possibility. This
is a necessary locus, not an assumption that both are present.

Thus theta>=90 has a unique diameter AB after excluding all
promotions, and the unique-diameter theorem (0cc7f90) applies.
For theta<90, no extra sites beyond F and its reflection can
participate in diameter pairs. If neither is present, the same
unique-diameter theorem applies. Otherwise the remaining graph of
diameter edges is AB together with one or both links from C to
those sites. Their geometry, and the split triangles with only
one unit anchor edge, are not settled here.

Replay: node research/erdos-132/split-two-unit-triangle.mjs
The analytic argument above is continuous; the numeric enumeration
below checks all six ordered center pairs over a grid with boundary
and exceptional angles added. It is not used to prove the theorem.
*/
import assert from "node:assert/strict";
const rad=Math.PI/180,d=(p,q)=>Math.hypot(p[0]-q[0],p[1]-q[1]);
let tested=0;
for(const t of [...Array.from({length:5999},(_,i)=>60+(i+1)/100),90,108,120]){
 const theta=t*rad,h=Math.cos(theta/2),s=Math.sin(theta/2),D=2*s;
 const K=[[-s,0],[s,0],[0,h]],b=(60-t/2)*rad;
 const F=[[-Math.sin(b),h-Math.cos(b)],[Math.sin(b),h-Math.cos(b)]];
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
  const a=K[i],b=K[j],r=d(a,b),u=(1+r*r-D*D)/(2*r*r);
  const v=Math.sqrt(1/(r*r)-u*u);
  for(const sign of [-1,1]){
   const [x,y]=[b[0]-a[0],b[1]-a[1]];
   const q=[a[0]+u*x-sign*v*y,a[1]+u*y+sign*v*x];
   const ds=K.map(p=>d(q,p));
   assert(Math.abs(ds[i]-1)<1e-8 && Math.abs(ds[j]-D)<1e-8);tested++;
   if(ds.some(r=>r<1e-8||r>1+1e-8&&Math.abs(r-D)>1e-8))continue;
   if(ds.every(r=>Math.abs(r-1)<1e-8||Math.abs(r-D)<1e-8))continue;
   if(F.some(p=>d(q,p)>=1-1e-8))continue;
   assert(t<90&&i<2&&j===2);
   assert(Math.abs(q[0]-(i===0?1:-1)*D*Math.cos(theta))<1e-8);
   assert(Math.abs(q[1]-(h-D*Math.sin(theta)))<1e-8);
   assert(Math.abs(ds[1-i]-(D*D-1))<1e-8);
  }
 }
}
console.log(tested+" supplemental mixed-circle intersections checked");
