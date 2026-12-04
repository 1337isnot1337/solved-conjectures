/*
Erdős dot 2 | #132 | PARTIAL: narrow three-cover unit surplus.
Erdős–Fishburn (1995), Conj. 4, https://doi.org/10.1016/0166-218X(94)00046-G
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Let K be a three-vertex cover of the graph of the two largest
distances 1 and D; Q is independent. Assume K is not a clique
(the split case is solved in cb05c4c) and D<=sqrt(3).
If m(1)>n, every site of Q has a unit link. If K has two unit
edges, the only possible diameter pattern is identified below,
closing all even orders and also the large-angle odd orders in
that class. If K has one unit edge, the same proof closes even
orders with at most two outside points. This is not a general
proof of #132.

1. Any pair of anchors has at most one common unit neighbor in
Q: the two intersections would be at distance
sqrt(4-|A-B|^2)>=1, which independence forbids. If e is the
number of unit edges inside K, z the number of Q sites of unit
degree zero, and J=sum(degree-1) over Q sites of unit degree >=2,
then m(1)-n=e-3+J-z and J<=3. A triple uses all three anchor
pairs but contributes just two, so J=3 requires exactly one
double for each anchor pair. Since K is not a clique, e<=2.
For e=0 overfull is impossible; for e=1 it forces z=0 and J=3
with three distinct doubles.

2. For e=2, take AC=BC=1, AB<1 (the only nonlong edge).
Put theta=angle ACB in (0,60) degrees, alpha=theta/2. The
possible unit intersection on AB other than C is the reflection
of C over AB, at distance 2cos(alpha)>sqrt(3)>=D from C, so
no AB double or triple is possible. Thus J<=2, and overfull
forces z=0,J=2, one double per unit anchor edge. In angles
measured at C from the downward bisector toward B, the bearings
of A,B are -alpha,+alpha; the near AC/BC tips are
+(60-alpha),-(60-alpha), and the far tips are
-(60+alpha),+(60+alpha), respectively. The two near tips
have angular separation 120-2alpha>60, the two far tips have
separation 120+2alpha in (120,180), so neither pairing fits Q.
Each far tip must see the third anchor at D because its
distance there is 2sin(30+alpha)>1. Hence
 D=2sin(30+alpha),
and, by reflection, Q contains U at bearing 60-alpha (near AC)
and F at bearing 60+alpha (far BC). The latter is diameter
from A and unit to B and C. The two distinct tips fit Q because
their separation is 2alpha<60.

3. Every q outside the common unit lens has diameter to one
anchor and unit to another. The following exhausts mixed
centers, always in the e=2 configuration just derived. We call
the first center unit and the second center diameter.

(C,A) and (C,B): at C, candidates on the unit circle for a
D-link to A or B differ from that anchor's bearing by
+/-(60+2alpha). The branch turning past the other anchor
gives F or the reflected far tip, and the latter is excluded
by F. The branch turning away has angular separation
60+4alpha in (60,180) from the other anchor and so is farther
than D from it.

(A,C): on the D-circle at C the angular deviation from CA for
a unit A-link is acos(D/2)=60-alpha. The two bearings are
60-2alpha and -60. For the latter its B squared distance is
1+D^2-2D cos(60+alpha)>D^2, because
2D cos(60+alpha)=2cos(2alpha)-1<1.
For the former the angle from F is 3alpha, so distance <1 to
F requires 3alpha<60-alpha, i.e. alpha<15. This is the
only possible further outside site X.
(B,C): reflected bearings are -60+2alpha and +60. The latter
is too far from A by the same identity; the former's angle
from F is 120-alpha>60-alpha so it is incompatible.

(A,B): from A in a frame pointing toward B, the mixed bearings
are +/-w with
 cos(w)=(1+|AB|^2-D^2)/(2|AB|)=cos(150-alpha).
C's bearing is lambda=90-alpha. The unit-circle tip U has
bearing lambda-60. The +w point is 120 degrees from U's ray,
so incompatible; the -w point has smaller angular gap from
C's ray equal to 120+2alpha and is farther than D from C.
(B,A) is the reflected calculation, with the +w branch now
exactly F (which is unit from B and diameter from A).
The other branch again violates the distance to C.

In particular if theta>=30 there is only F outside, settled by
a3c4ebc. If theta<30, only F and possibly X can lie outside.
With just F apply the same result. With both, there are at
least two diameter edges, AF and CX.

4. Even-order conclusion (applies to either value of e if there
are at most two outside sites). With zero or one outside use
a3c4ebc. Otherwise delete the two outside sites from Q, leaving
Y of n-5 points, each with a unit link, strictly convex by
the unit-disk tangents, and all pair distances <1. For n=2k>=12,
there are at most k-3 short labels in a counterexample: at least
two D-pairs are present and 1 uses a subdiameter label. Altman's
bound is floor((n-5)/2)=k-3, forcing an odd regular polygon by
equality. It has >=7 vertices and a chord greater than its
circumradius, so that radius is <1. Three unit circles cannot
cover it because each meets its circumcircle in at most two
points. Smaller orders follow from the small-order proof cited
in a3c4ebc. Reference for convex equality:
https://doi.org/10.1016/0925-7721(94)00020-V, Theorem 1.

Remaining under D<=sqrt(3): one-unit cover with more outside
sites or with two at odd order; and the two-unit acute
resonance with both outside sites at odd order. No full claim.

Replay: node research/erdos-132/three-cover-small-diameter.mjs
The floating-point scan supplements the analytic case split.
*/
import assert from "node:assert/strict";
const d=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
function X(a,b,r,s){
 const [x,y]=[b[0]-a[0],b[1]-a[1]],l=d(a,b),t=(r*r+l*l-s*s)/(2*l*l),u=Math.sqrt(r*r/l/l-t*t);
 return [-1,1].map(k=>[a[0]+t*x-k*u*y,a[1]+t*y+k*u*x]);
}
const rad=Math.PI/180;
let checked=0;
for(let j=1;j<3000;j++){
 const alpha=j*rad/100,D=2*Math.sin(30*rad+alpha);
 const point=(r,b)=>[r*Math.sin(b),-r*Math.cos(b)];
 const K=[point(1,-alpha),point(1,alpha),[0,0]];
 const U=point(1,60*rad-alpha),F=point(1,60*rad+alpha),candidate=point(D,60*rad-2*alpha);
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)if(a!==b)for(const x of X(K[a],K[b],1,D)){
  if(!x.every(Number.isFinite))continue;
  checked++;
  const ds=K.map(p=>d(x,p));
  if(ds.some(z=>z<1e-8||z>1+1e-8&&Math.abs(z-D)>1e-8))continue;
  if([U,F].some(p=>d(x,p)>1-1e-8))continue;
  assert(d(x,F)<1e-8||alpha<15*rad&&d(x,candidate)<1e-8);
 }
}
for(let n=12;n<=20000;n+=2)
 assert(Math.floor((n*(n-1)/2-2)/(n+1))-1===Math.floor((n-5)/2));
console.log(checked+" supplemental mixed intersections and 9,995 integer budgets checked");
