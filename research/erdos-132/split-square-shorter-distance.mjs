/*
Erdős dot 2 | Erdős #132 | PARTIAL: square split partition closed.
Erdős–Fishburn (1995), Conj. 4, https://doi.org/10.1016/0166-218X(94)00046-G.
Research issue https://github.com/1337isnot1337/solved-conjectures/issues/1138.

Theorem. Suppose the four vertices of a square form the clique in a
split partition of the graph of the two largest distances in a planar
n-point set (n>=5). Then a positive subdiameter distance occurs <=n times.
No claim for the unrestricted conjecture.

Normalize K=[0,1]^2's corners. Its sides and diagonals force the
two largest distances to be 1 and sqrt(2). Write Q for all nonanchors;
every Q-Q distance is strictly <1. Let L be the intersection of the four
unit disks around K. We prove the necessary geometric facts directly.

1. A nonanchor outside L has a diameter link. By symmetry its distance
from (0,0) is sqrt(2). Its distances to (1,0) and (0,1) are <=sqrt(2),
so x,y>=1/2. If neither coordinate exceeds 1, then x^2+y^2=2 forces
x=y=1 (an anchor). Take x>1, so y<1. Its squared distance to (0,1)
is 3-2y>1, hence equals 2. Thus y=1/2, x=sqrt(7)/2. Conversely this
point E has lengths sqrt(2),sqrt(2),b,b to the anchors, with
b^2=(sqrt(7)/2-1)^2+(1/2)^2=3-sqrt(7). This is <2-sqrt(2)
because sqrt(7)>1+sqrt(2). The four rotations of E are mutually
at distances >1: adjacent ones have squared distance
2*(sqrt(7)/2-1/2)^2=4-sqrt(7)>1; opposite ones are farther.
Thus Q contains at most one outside point E, and E has no unit links.

2. Inside L any point with a unit link lies on an inward unit arc from
one corner, e.g. (cos(theta),sin(theta)), theta from 30 to 60 degrees
when the corner is (0,0). The angle bounds follow from the two adjacent
corner disks; the opposite disk adds no restriction because
cos(theta)+sin(theta)>= (1+sqrt(3))/2. The only two-link points are the
four arc endpoints shared in pairs, the inward equilateral tips.
The two adjacent-anchor distances on this arc have squares
2-2cos(theta), 2-2sin(theta). The opposite-corner squared distance is
3-2cos(theta)-2sin(theta) <=2-sqrt(3). Put s=sqrt(2-sqrt(2)).
An ordinary one-link site has at most one anchor distance in (s,1);
it has exactly one except at the arc midpoint theta=45. A double site
has anchor distances 1,1,t,t, t=sqrt(2-sqrt(3))<s. A site can have
at most two anchor distances equal to any d>=s with d<1, because a
circle through three square corners has radius 1/sqrt(2)<s.

3. The lens has diameter v=sqrt(3)-1<s. In center coordinates, the lens
inequality is r^2+|x|+|y|+1/2<=1. Since |x|+|y|>=r, we get r<=v/2,
with equality only on the coordinate axes, at the four tips.
Thus the only v-pairs in L are the two pairs of opposite tips.
If E=(sqrt(7)/2,1/2) exists, any distance circle centered at E meets
each of the four inward arcs at most once. The squared distance along
each arc has derivative zero only where the radius direction is
parallel to E minus the corresponding corner. For the left corners
this direction makes an acute angle arctan(1/sqrt(7))<30 degrees
with the horizontal (as does its unoriented line); for each right
corner the direction has coordinate signs opposite in exactly one
coordinate to the inward radial direction. Neither can be parallel
to a radius in the arc. Also E excludes the leftmost tip (horizontal
distance sqrt(7)/2-(1-sqrt(3)/2)>1). The top and bottom tips have
distance strictly greater than s to E, since horizontal separation
(sqrt(7)-1)/2>s. The upper bound <1 is automatic whenever such a tip
is present, as both sites are in Q.

4. Count. Let f be the number of double sites, a the number of one-link
sites, z the number of zero-link sites in L, and e be 1 if E exists
and 0 otherwise. Then m(1)-n=f-z-e. Assume this is positive; thus
f>=z+e+1. If there is any realized d in (s,1), its multiplicity is
at most a+2z without E: no Q-Q edges, no double or K-K contributions.
With E it is at most a+2z+4+z: at most one E-contact per inward
arc, plus at most z more E-contacts into the zero-link sites.
No E-to-K length lies in (s,1). This bound is <=n=5+a+f+z since
E excludes a tip, so f<=3 and z<=1. Such a d always exists if E
is present: f>=2, so at least one top/bottom tip is present.

It remains that E is absent and no d in (s,1) occurs. All a one-link
sites are arc midpoints, so a<=4. If a>0, the realized s has at most
2a+2z pairs (none in Q, none to double sites), which is <=n since
a+z<=4+f. If a=0 and f>=3, an opposite pair of tips realizes v, with
at most 2+2z pairs: only the two opposite pairs inside L, at most two
per zero-link site to anchors (v>1/sqrt(2)), and none from tips to K.
This is <=n. If a=0 and f<=2, overfull implies f>=1 and z<=1, so
n<=7. The two labels t,1 are present because a tip is present. For
n<=6, twice (n+1) plus the two anchor diagonal pairs exceed all pairs,
so one of t,1 is rare. For n=7, necessarily f=2,z=1. That zero-link
site lies in L and has four positive distances <1 to the anchors.
Not all four can equal t, since a point equidistant from the square
corners has distance 1/sqrt(2) to them. Hence a third subdiameter
label occurs. Three times (n+1) exceeds the total pairs for n=7.

Still open: pentagon/trapezoid split cases and nonsplit graphs.
Replay: node research/erdos-132/split-square-shorter-distance.mjs
Below checks supplement the exact geometry and compare all budget cases.
*/
import assert from "node:assert/strict";
const s=Math.sqrt(2-Math.SQRT2),t=Math.sqrt(2-Math.sqrt(3)),v=Math.sqrt(3)-1;
const E=[Math.sqrt(7)/2,1/2],K=[[0,0],[1,0],[1,1],[0,1]], d=(p,q)=>Math.hypot(p[0]-q[0],p[1]-q[1]);
const near=(x,y)=>Math.abs(x-y)<1e-12;
const lo=1-Math.sqrt(3)/2,hi=1-lo;
const Q=[[lo,.5],[.5,lo],[hi,.5],[.5,hi]];
assert(v<s&&v>Math.SQRT1_2&&t<v);
assert(d(E,Q[0])>1 && d(E,Q[1])>s && d(E,Q[3])>s);
assert(K.map(p=>d(E,p)).every(r=>r<s||near(r,Math.SQRT2)));
let checks=0;
for(const [x,y] of K){
 let last, direction;
 for(let i=0;i<=4000;i++){
  const angle=(1+i/4000)*Math.PI/6;
  const p=[x+(1-2*x)*Math.cos(angle),y+(1-2*y)*Math.sin(angle)];
  const z=d(E,p);
  if(last!==undefined){direction ??= Math.sign(z-last);assert(direction*(z-last)>0);}
  assert(K.every(k=>d(k,p)<=1+1e-12));
  if(i!==0&&i!==4000&&i!==2000) assert(K.filter(k=>d(k,p)>s && d(k,p)<1-1e-12).length===1);
  checks++;last=z;
 }
}
for(let e=0;e<=1;e++)for(let f=0;f<=4-e;f++)for(let z=0;z<f-e;z++){
 assert((e?3*z+4:2*z)<=4+f+z+e);
 if(!e&&f>=3)assert(2+2*z<=4+f+z);
 for(let a=1;a<=4;a++)if(!e)assert(2*a+2*z<=4+a+f+z);
 checks++;
}
console.log(checks+" arc and counting checks passed");
