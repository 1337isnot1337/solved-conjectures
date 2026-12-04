/*
Erdős dot 2 | Erdős #132 | PARTIAL: regular-pentagon split case closed.
Erdős–Fishburn (1995), Conj. 4, https://doi.org/10.1016/0166-218X(94)00046-G
Live problem: https://www.erdosproblems.com/132
Research issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Theorem. If a regular pentagon forms the clique in a split partition
of the two-longest-distance graph of a planar point set, some positive
subdiameter length has multiplicity at most n. Unlike the square, this
time the entire independent part lies in the common unit lens, and
that lens has an explicitly identified diameter. The general problem
is not resolved.

1. Normalize the pentagon K to side 1, diagonal D=phi, circumradius R.
All lengths in the independent part Q are strictly <1. Let L be the
common unit disks about K. Suppose x outside K has a D link to A in K.
Since the two side rays at A are separated by 108 degrees, x cannot be
within distance 1 of both of A's side-neighbors: the law of cosines
would force each angle with Ax to be at most acos(D/2)=36 degrees.
Hence x has a D link to one of those side-neighbors, call it B. The
two common D points of A and B are the opposite pentagon vertex C
and its reflection C' in AB. The latter is at distance
2 sqrt(D^2-1/4)>D from C. The former is in K, contradiction.
Thus every point in Q belongs to L.

2. Write O for the pentagon center, rho=sqrt(3)/2-R cos(36 degrees).
The boundary of L consists of five unit arcs, one per anchor. For
A=(R,0), the radial direction of a candidate point on the A-circle
must be within 6 degrees of AO. Indeed, to lie in the two unit disks
at A's side-neighbors its direction must be within 60 degrees of
each side ray (at +/-54 degrees from AO); the intersection is
[-6,6]. The two endpoints are the inward equilateral tips on the
two sides incident to A. Each endpoint has norm rho; its direction
from O is opposite to the corresponding side midpoint, at +/-36
degrees from AO. Intermediate arc points have norm at most rho
by r^2=R^2+1-2R cos(theta), theta in [-6,6]. Their polar directions
from O also lie within +/-36 degrees of AO, since
sin(|theta|)/(cos(theta)-R) is increasing there (derivative has
numerator 1-R cos(theta)>0). The two anchors nonadjacent to A
are within 36 degrees of AO, so their angles to each such point
viewed at O are at most 72 degrees. Its squared distances to them
are therefore at most R^2+rho^2, which is <1. Thus no such arc is
trimmed by the other disks. A point on the boundary of this finite
intersection has at least one active disk, so this gives the whole
boundary. The five tips form a regular pentagon of radius rho;
points distinct from tips on the unit arcs have one unit link,
and tips have two. Inside L, every point has norm <=rho (the norm
maximum occurs on the boundary).

3. Put s=2 sin(27 degrees). We have 2rho<s, R<s, and
R^2+rho^2<s^2. The side-neighbor distances along an arc at theta
are 2 sin((54+theta)/2), 2 sin((54-theta)/2), in degrees.
Their maximum exceeds s except at theta=0, and their minimum is
at most s, with equality only at theta=0. At a tip the larger
distance is 1 and the smaller is strictly less than s. Thus each
one-link site has at most one anchor length strictly in (s,1);
a tip has none. Any point can have at most two anchor links of
a prescribed length d>=s, as any three anchors have the unique
circumradius R<s. A one-link site other than an arc midpoint
supplies a realized length in (s,1).

4. The diameter of L is v=2rho sin(72 degrees), achieved only by
opposite-diagonal tip pairs. Proof: a maximizing pair consists of
boundary points. If a point x is smooth, interior to its arc
centered at A, stationarity forces its partner y to be on Ax.
Because y is within A's unit disk and distinct from x, the
direction of x-y equals that of x-A. If both points are smooth,
the two outward normals must be opposite; impossible, as the
five sets of normals have centers spaced at 72 degrees and
half-width 6 degrees (144+12<180). If just one is smooth and
the other is a tip T, the length equals 1-|A-T|: since the
whole lens has diameter at most 2rho<1, T must be on the same
ray from A as x. This is <=1-R+rho<v. Hence only tip pairs attain
the maximum, exactly the five diagonals. No anchor-to-lens
edge has a length <=2rho, since R-rho>2rho.

For the inequalities, it suffices to use
 .850<R<.851, .177<rho<.179, .907<s<.909, sin(72 deg)>.950.
For example v>.3363 and 1-R+rho<.329. These rational bounds
follow from cos(36)=(1+sqrt(5))/4, sin(36)^2=1-cos(36)^2,
R=1/(2sin(36)), sin(72)=2sin(36)cos(36),
and s^2=2-2sin(36).

5. Let f,a,z be the counts of tips, one-link and zero-link sites
in Q. The unit multiplicity excess is f-z, since K has five
sides. Assume f>z. If a label d in (s,1) occurs, m(d)<=a+2z<=n
since Q-Q distances are <=2rho. If none does, all a one-link
sites are arc midpoints, a<=5. When a>0 the realized s has
m(s)<=2a+2z<=n=5+f+a+z. If a=0 and f>=3, at least two tips
form a diagonal in the tip pentagon, so v is a realized distance
with m(v)<=5. If a=0 and f=2, then z<=1. The tip pair gives a
length <=2rho with no anchor incidents and at most three Q-Q
edges. Finally, if a=0 and f=1 then z=0; any subunit tip-to-K
length has multiplicity <=3 (and such a length exists).
This proves the theorem, including all small orders with this
partition. Trapezoid and nonpentagonal cases are not inferred.

Replay: node research/erdos-132/split-pentagon-shorter-distance.mjs
Algebraic inequalities above checked by directed BigInt intervals;
the sampled arc/diameter checks are supplemental, not a proof.
*/
import assert from "node:assert/strict";
const M=10n**14n;
const I=(n,d=1n)=>[n*M/d,(n*M+d-1n)/d];
const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-d,b-c];
const mul=([a,b],[c,d])=>{assert(a>=0n&&c>=0n);return [a*c/M,(b*d+M-1n)/M];};
function root(t){let a=0n,b=t+1n;while(b-a>1n){const m=(a+b)/2n;if(m*m<=t)a=m;else b=m;}return a;}
const sqr=([a,b])=>[root(a*M),root(b*M)+1n];
const inv=([a,b])=>[M*M/b,(M*M+a-1n)/a];
const lt=(a,b)=>a[1]<b[0];
const c36=mul(add(I(1n),sqr(I(5n))),I(1n,4n));
const sn36=sqr(sub(I(1n),mul(c36,c36)));
const R=inv(mul(I(2n),sn36));
const rho=sub(mul(sqr(I(3n)),I(1n,2n)),mul(R,c36));
const s=sqr(sub(I(2n),mul(I(2n),sn36)));
const sn72=mul(I(2n),mul(sn36,c36));
const v=mul(I(2n),mul(rho,sn72));
for(const [x,l,h] of [[R,850,851],[rho,177,179],[s,907,909]]) assert(lt(I(BigInt(l),1000n),x)&&lt(x,I(BigInt(h),1000n)));
assert(lt(I(950n,1000n),sn72));
assert(lt(mul(I(2n),rho),s)&&lt(R,s)&&lt(add(mul(R,R),mul(rho,rho)),mul(s,s)));
assert(lt(add(sub(I(1n),R),rho),v)&&lt(mul(I(2n),rho),sub(R,rho)));
const rf=1/(2*Math.sin(Math.PI/5)),rt=Math.sqrt(3)/2-rf*Math.cos(Math.PI/5);
const K=[],Q=[];
for(let j=0;j<5;j++){let a=j*2*Math.PI/5;K.push([rf*Math.cos(a),rf*Math.sin(a)]);}
for(let j=0;j<5;j++)for(let i=0;i<=150;i++){
 const a=2*Math.PI*j/5, b=a+Math.PI+(i/150-.5)*Math.PI/15;
 Q.push([rf*Math.cos(a)+Math.cos(b),rf*Math.sin(a)+Math.sin(b)]);
}
const d=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
let checks=0;
for(let i=0;i<Q.length;i++){
 assert(K.every(a=>d(Q[i],a)<=1+1e-11));
 for(let j=0;j<i;j++){assert(d(Q[i],Q[j])<=2*rt*Math.sin(2*Math.PI/5)+1e-11);checks++;}
}
console.log(checks+" supplemental lens pairs checked; exact inequalities passed");
