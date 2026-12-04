/*
Erdős dot 2 | #132 | PARTIAL THEOREMS | 2026-12-03
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
https://doi.org/10.1016/0166-218X(94)00046-G

Erdős–Pach conjecture (Erdős–Fishburn, Conjecture 4): every
n>=5 planar sites have a positive subdiameter distance
realized by at most n pairs. Normalize runner-up to 1.

1. An equilateral planar five-cycle of side 1 cannot
have exactly one chord longer than 1, for ANY length
of that chord (independently of #132).

Proof. Let that chord be AB, of length D>1, and the
cycle be A,C,B,Q,P,A. Place A=(-D/2,0), B=(D/2,0),
C=(0,k), k=sqrt(1-D^2/4). C exists only if D<=2; at
D=2 the unit disks of A,B meet just in C, excluding
the distinct P,Q. Otherwise put psi=acos(D/2), in
(0°,60°). By all four other chord lengths <=1, P,Q
are in the common unit cap of A,B,C; P is on the
unit circle of A, and Q on that of B. Relative to the
right-pointing ray at A the available P arc is exactly
  max(-psi,psi-60°) <= t <= psi.
Indeed B's disk gives [-psi,psi] and C's disk gives
[psi-60°,psi+60°]. The Q arc is its reflection across
the perpendicular bisector. Both upper ends are C;
each lower end has distance <=1 from C by definition.
The two lower ends have the same height and are at
distance <=2-D<1, since both lie in the A,B lens.

For fixed Q, the ray A->Q is in the open right
half-plane (Q_x-A_x>=D-1>0). All available P rays
are also in this half-plane. Thus the cosine rule
gives strictly smaller distances in the interior
of P's arc than the larger endpoint distance:
the angular difference stays strictly below 180°,
and its magnitude is strictly below the maximum of
the two endpoint magnitudes. Apply the same
argument reflected for fixed P. A maximizing pair
must use endpoints of both arcs, and length 1 can
occur only when one endpoint is C. This contradicts
|P-Q|=1 with distinct sites. In conjunction with
5f61ab2 and 535eec3, any runner-up five-cycle in a
counterexample immediately below phi must therefore
have NO diameter chord.

2. Let a five-cycle of unit edges have all chords
strictly shorter than 1 (a diameter pentagram).
Assuming no unit triangle or four-cycle, #132 holds
if every other site is at distance <=1 from the five
cycle sites. More generally, if x,y are not vertices
of any odd unit cycle of internal diameter 1, and both
are in its common unit-disk intersection, then |xy|<1.

Proof of the last assertion. If |xy|>1, replace them
by two points on their segment at separation 1 avoiding
the finitely many cycle vertices (an open interval of
choices); this preserves all distances <=1 to the
cycle by convexity. So suppose |xy|=1. Every unit edge
of the cycle must properly cross xy: the straight-line
diameter graph on the cycle plus {x,y} is a geometric
thrackle, the standard Hopf–Pannwitz diameter property.
For a direct verification, the two unit disks about
x,y cut by their joining line form two half-lenses.
In either half the farthest distance from any fixed
point is attained at a corner: on each circular arc
the antipodal direction is on the opposite side of
the joining line, and the base segment has an endpoint
maximum. Distances between corners are all 1, so each
half has diameter 1. A unit pair in a half either uses
a base tip x or y, or has constant distance along an
arc only because the fixed point is its center (also
x or y). More explicitly, for a fixed point other
than a tip, no open arc or base point maximizes
unless the opposite ray is on the line at an arc
endpoint; hence a unit pair with neither tip would
need both endpoints at corners, impossible as the
only non-tip corner is the apex. Since the cycle
avoids both tips, its unit edges would have to
alternate between the two open half-planes, impossible
for an odd cycle (there is no unit edge to a point
on the joining line). This proves the assertion.

For the five-cycle, the exterior nonpins in the common
cap thus have no unit pairs among themselves. Each links
at unit distance to at most one cycle vertex: two
neighbors on the cycle are at cyclic graph distance one
or two, closing respectively a triangle or four-cycle.
Hence unit multiplicity <=5+(n-5)=n.

3. There is an open neighborhood of the regular diameter
pentagram and D=phi in which no diameter pentagram of
a #132 counterexample can lie. Neighborhood here concerns
both D and the five pin coordinates modulo isometry.
It need not contain all diameter pentagrams; general
irregular shapes are a remaining obstruction.

At the limiting regular pentagram, radius R=1/(2*sin72°),
side phi-1 and diameter 1, consider any point at distance
phi from at least one pin, allowed only distances
in [0,1] or {phi} to all five pins. It cannot have just
one phi link: both short neighbors of that pin are at
phi-1, so the triangle inequality forces them each onto
the segment from pin to new point, at the same location.
For at least two phi links there are just two center
pair types up to pentagon symmetry. With vertices indexed
0..4 counterclockwise from (R,0), the circle intersection
formula of 5f61ab2 gives the following witnesses; the
sign is the sign of the coefficient of the 90°-rotated
center displacement. All four strict exclusions are
certified by rational intervals below.

  centers  minus witness  plus witness
  0,1      2 > phi        2 in (1,phi)
  0,2      3 > phi        1 > phi

To transfer to a neighborhood, suppose for a sequence of
templates tending to this regular one and D tending to
phi that each has an exterior point at distance D to a
pin. Its coordinates stay bounded, so take a limit of
exterior points. The sets of admissible distances are
closed in this limit and at least one link persists.
This contradicts the limiting singleton and multiple
link exclusions (no requirement of distinctness from
the pins in this limit, since pin-pin distances <=1).
Therefore near this regular pentagram there are no
diameter attachments, and part 2 applies in a #132
counterexample, whose runner-up girth is at least five
by 4cdc482 and ce5f006. The general problem remains open.

Current branch policies, shared issue #1138, related PR
search, indexed catalogue and discussion checked (direct
opens limited); Clemen–Dumitrescu–Liu arXiv:2505.04283v5.
No claim or publication.
*/
import assert from "node:assert/strict";
const M=10n**12n,fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ce=(a,b)=>-fl(-a,b);
const I=(a,b=1n)=>[fl(a*M,b),ce(a*M,b)];
const add=([a,b],[c,d])=>[a+c,b+d],neg=([a,b])=>[-b,-a],sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>{const u=[a*c,a*d,b*c,b*d].sort((x,y)=>x<y?-1:x>y?1:0);return [fl(u[0],M),ce(u[3],M)];};
const div=(x,[a,b])=>{assert(a>0n);return mul(x,[fl(M*M,b),ce(M*M,a)]);};
const isq=n=>{assert(n>=0n);let l=0n,h=n+1n;while(h-l>1n){const m=(h+l)/2n;if(m*m<=n)l=m;else h=m;}return l;};
const root=([a,b])=>{const l=isq(a*M),h=isq(b*M);return [l,h+(h*h===b*M?0n:1n)];};
const sq=a=>mul(a,a),O=I(1n),H=I(1n,2n),D=mul(add(O,root(I(5n))),H);
const k=root(sub(O,div(sq(D),I(4n)))),R=div(H,mul(D,k));
const P=[[R,I(0n)],[mul(mul(sub(D,O),H),R),H],
         [neg(mul(mul(D,H),R)),div(H,D)],
         [neg(mul(mul(D,H),R)),neg(div(H,D))]];
const d2=(a,b)=>add(sq(sub(a[0],b[0])),sq(sub(a[1],b[1])));
for (const [j,s,w,kind] of [[1,-1n,2,0],[1,1n,2,1],[2,-1n,3,0],[2,1n,1,0]]){
  const a=P[0],b=P[j],x=sub(b[0],a[0]),y=sub(b[1],a[1]);
  const g=mul(I(s),root(sub(div(sq(D),d2(a,b)),I(1n,4n))));
  const q=[sub(mul(add(a[0],b[0]),H),mul(y,g)),add(mul(add(a[1],b[1]),H),mul(x,g))];
  const [l,u]=d2(q,P[w]);if(kind===1)assert(l>M&&u<sq(D)[0]);else assert(l>sq(D)[1]);
}
// Numerical regressions for the chord arc endpoint bound (not proof).
let cornerFixtures=0;
for(let i=1;i<=200;i++){
 const D=1+i/201,a=D/2,psi=Math.acos(a),t0=Math.max(-psi,psi-Math.PI/3);
 for(let j=0;j<=20;j++)for(let k=0;k<=20;k++){
  const t=t0+(psi-t0)*j/20,u=t0+(psi-t0)*k/20;
  const d=Math.hypot(Math.cos(t)+Math.cos(u)-D,Math.sin(t)-Math.sin(u));
  assert(d<=1+1e-12);
  if(d>1-1e-9)assert(j===20||k===20);
  cornerFixtures++;
 }
}
console.log({exactCircleExclusions:4,cornerFixtures});
