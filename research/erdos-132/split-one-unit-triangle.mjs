/*
Erdős dot 2 | #132 | The one-unit-sided split triangle is closed.
Source: Erdős–Fishburn (1995), Conjecture 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Let K,Q split the graph of the two largest distances, normalized
to 1 and D>1; all nonanchor-to-nonanchor lengths are strictly <1.
Take K={A,B,C} with AB=1 and AC=BC=D. A nonanchor whose three K
links are long (1 or D) can promote to a fourth clique vertex;
that case is settled by 8b78d30 and its preceding checkpoints.

Suppose the runner-up has multiplicity >n, and no site promotes.
The split-triangle analysis (9fd48e4) gives 1<D<T=sqrt(2+sqrt(3)),
all three unit double sites present, and every nonanchor incident
with at least one unit link. No far AC/BC double survives the
no-promotion assumption, since a far double has third length D
if admissible. Label the AB tip on the C side by U, and the near
AC and BC tips by V,W. We prove there are exactly the two diameter
links AC,BC, so the two-ray diameter theorem (475c23d) applies.

Take A=(0,0), B=(1,0), C=(1/2,sqrt(D^2-1/4)). All angles below
are in degrees. Let psi=acos(1/(2D)), eta=acos(D/2), w=180-2eta.
The rays AB, AU, AC, AV have bearings 0,60,psi,psi-eta. At C the
angle ACB=gamma=180-2psi. In oriented angles starting at CA and
moving toward CB, CW has bearing gamma-eta (rotate CB toward
CA by eta). We use:
- psi ranges (60,75), eta ranges (15,60), w ranges (60,150).
  At D=T, eta=15 and psi=75 since T=2cos(15).
- psi+eta<120. Both functions are strictly concave on (1,T);
  psi'=1/(D sqrt(4D^2-1)) decreases and eta'=-1/sqrt(4-D^2)
  decreases (if differentiating in degrees multiply both by
  180/pi). Their slopes sum to zero at D=1, values sum to 120.
- 3psi+eta>240 by strict concavity and its value 240 at both
  D=1 and D=T.

Every extra diameter link must include a q in Q, which has a
unit link to a different anchor. By reflection we need the
ordered centers (A,B),(A,C),(C,A), first unit then diameter.

(A,B). The circle intersections have bearings +w,-w at A. The
positive one differs from AV by 180-psi-eta, strictly between
60 and 180, so its distance to V exceeds 1; it is incompatible
with the double site V in Q. For the negative one, the cosine
against AC is negative since w+psi is in (120,225), and its
distance to C exceeds D.

(A,C). The bearings at A are 0 and 2psi, since the cosine of
the required angle to AC is 1/(2D). Bearing 0 gives anchor B;
bearing 2psi is at angular gap 2psi-60 in (60,90) from AU, so
the other intersection is incompatible with U.

(C,A). Relative to CA the bearings are +/-psi. For -psi its
angle against CB is gamma+psi=180-psi. The squared distance to
B is D^2+1+2D cos(psi)=D^2+2, too large. For +psi the angle
from CW is 3psi+eta-180 in (60,180), so it is incompatible
with W. This excludes every extra diameter, completing the case.

Further consequence for the two-unit-sided triangle (73b39cb):
the remaining acute case when exactly one extra diameter exists
is closed for EVEN n. In this case exactly four vertices are
diameter endpoints: A,B,C and the single mixed-circle site F.
All other vertices have a unit link, so all n-4 vertices outside
the diameter endpoints are strictly convex after deleting those
endpoints: a unit disk centered at the unit neighbor contains
the whole remaining set and uniquely exposes the vertex by its
tangent. For even n=2k>=12, the non-diameter label budget from
475c23d is floor((n(n-1)/2-2)/(n+1))=k-2, so n-4 is exactly
twice the budget. The strictly-convex-core criterion there
applies, smaller orders following from its cited small-order
result. Thus the only remaining split cases are acute two-unit
triangles with both extra diameter sites, or with exactly one
and odd n. Nonsplit graphs are not claimed.

Replay: node research/erdos-132/split-one-unit-triangle.mjs.
Numerical scans below only supplement the continuous proof.
*/
import assert from "node:assert/strict";

const d=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]),T=Math.sqrt(2+Math.sqrt(3));
function X(a,b,r,s){let v=[b[0]-a[0],b[1]-a[1]],l=d(a,b),t=(r*r+l*l-s*s)/(2*l*l),u=Math.sqrt(r*r/l/l-t*t);return [-1,1].map(a0=>[a[0]+t*v[0]-a0*u*v[1],a[1]+t*v[1]+a0*u*v[0]])}
function trial(D){
 const K=[[0,0],[1,0],[.5,Math.sqrt(D*D-.25)]],allowed=q=>K.every(k=>d(q,k)>1e-8&&(d(q,k)<=1+1e-8||Math.abs(d(q,k)-D)<1e-8)),promote=q=>K.every(k=>d(q,k)>=1-1e-8);
 const F=[[0,1],[0,2],[1,2]].map(([i,j])=>X(K[i],K[j],1,1).filter(allowed));
 if(!F.every(f=>f.length))return null;
 const out=[];
 for(let U of F[0])for(let V of F[1])for(let W of F[2]){
  const H=[U,V,W];if(d(U,V)>=1-1e-8||d(U,W)>=1-1e-8||d(V,W)>=1-1e-8)continue;
  const mix=[];
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)for(let q of X(K[i],K[j],1,D))if(allowed(q)&&H.every(h=>d(h,q)<1-1e-8))mix.push([i,j,q,K.map(p=>d(p,q)),H.map(p=>d(p,q)),promote(q)]);
  out.push(mix);
 }
 return out;
}
let tested=0;
const phi=(1+Math.sqrt(5))/2;
for(const D of [...Array.from({length:10000},(_,i)=>1+(T-1)*(i+1)/10001),phi]){
 const psi=Math.acos(1/(2*D)),eta=Math.acos(D/2);
 assert(psi+eta<2*Math.PI/3 && 3*psi+eta>4*Math.PI/3);
 const configs=trial(D); assert(configs?.length);
 for(const mixed of configs)assert(mixed.every(x=>x[5]));
 tested++;
}
for(let n=12;n<10000;n+=2)assert(Math.floor((n*(n-1)/2-2)/(n+1))===(n-4)/2);
console.log(tested+" triangle parameter scans and 4,994 exact even-order budgets passed");
