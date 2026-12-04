/*
Erdős dot 2 | #132 | PARTIAL: four-vertex cover with no exterior sites.
Source: Erdős–Fishburn, Conjecture 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Live entry: https://www.erdosproblems.com/132
Discussion: https://www.erdosproblems.com/forum/thread/132
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Theorem. Normalize the runner-up to 1 and let D denote diameter.
Suppose K is a four-vertex cover of the graph of the two largest
distances and every noncover site lies in the intersection W of
the four closed unit disks centered at K. For n>=5 there is a
positive subdiameter distance of multiplicity at most n.
Equivalently, the four-cover contains all diameter endpoints.
The theorem does not handle an exterior noncover site.

1. Counting reductions.
Let Q be the noncover, e the number of unit edges of K, and z
the number of Q sites with no unit neighbor. Distances in Q are
all <1. Write j for the sum of (unit degree minus one) over the
unit-active Q sites; the common disk incidence lemma in a3c4ebc
gives j<=4. Thus m(1)=e+(n-4-z)+j. If overfull, z<=e-1.
All diameter edges are in K. If e>=4, either K is a clique in
the long graph (cb05c4c) or there is exactly one D edge (0cc7f90).
Use those prior partial results. The same references handle
these two possibilities in what follows. Hence take e<=3.
The unique-diameter case is already handled, so any remaining
counterexample has at least two D pairs and at most
floor((binom(n,2)-2)/(n+1))-1=floor((n-5)/2) labels below 1.
Let Y be the unit-active Q sites, strictly convex by their
supporting unit disks.

For n<=10 use the small-order theorem, §4.4 at
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension .
For n=11 the entire Q has seven points and at most three
distances. Erdős–Fishburn's g(3) classification (Theorem 1,
https://doi.org/10.1016/0012-365X(95)00153-N) makes it either
regular seven or regular six plus center. All vertices of its
regular polygon lie on a circle of radius <1 (each chord is
<1 and there is one subtending >=120 degrees). No interior
point is on the boundary of a disk containing the polygon.
Hence there are at most eight unit incidences to K, giving
m(1)<=8+e<=11. For n=12, Q has eight points and cannot have
at most three distances by the same classification.

When z<=1 and n>=13, Y has >=n-5>=8 points, so Altman's
convex lower bound floor(|Y|/2) meets or exceeds the allowed
label count. Thus either too many labels or equality. Altman–Fishburn
equality (https://doi.org/10.1016/0925-7721(94)00020-V;
https://arxiv.org/html/2505.04283v5 §2.1) forces Y onto a
circle of radius <1. Its total unit incidence count is <=8,
contradicting m(1)>n. This is an incidence bound, not just
a bound on the size of Y.

That leaves z=2, e=3 and j=4. There must be exactly two D edges
and one short edge on K, since unique D and clique are already
handled. The D edges cannot share a vertex: the fourth,
nonincident anchor would then be in W with >=2 unit links
to the other anchors, consuming one of the four surplus slots
in the disk incidence lemma in addition to Y's four. Thus the
two diameters are a matching. Let CE be the short side and AB
its complementary pair. AB is unit (not diameter, since the
matching would also require CE to be diameter). Label the
matching AC, BE. In coordinates A=(0,0), B=(1,0),
C=(1-s,h), E=(s,h), where s=1-D^2/2 and h=sqrt(1-s^2).
Indeed the cross distances pin those x coordinates and
the absolute heights. Opposite heights would give
CE^2=(1-2s)^2+4(1-s^2)=5-4s>1 since s<1/2.
The short condition then implies 0<s<1/2 by D>1.
Reflect to take h>0. Put t=1-2s=CE.

2. Exact lens diameter.
In centered horizontal coordinate z=x-1/2, W consists of
points lying between the two graphs
  h-sqrt(1-(|z|+t/2)^2) <= y <= sqrt(1-(|z|+1/2)^2).
The four boundary corners are U=(1/2,H), T=(1/2,h-k),
R=(s/2+H*h,h/2-H*s), and L the reflection of R in x=1/2,
with H=sqrt(3)/2 and k=sqrt(1-t^2/4). The R formula comes
from intersecting the disks at A,E whose centers are unit
apart; by monotonicity of the upper and lower graphs the
rightmost point is where they meet. Here y(R)>0, and write
w=2*x(R)-1=s+sqrt(3)*h-1 and r=w/2. We have
sqrt(3)-1<w<1, from the endpoint values of w and its
positive derivative up to s=1/2.

The horizontal pair L,R gives length w. The vertical span
v=H+k-h satisfies v<w. The difference w-v=
s-1-H+(sqrt(3)+1)*h-k vanishes at both endpoints s=0,1/2
and is strictly concave (second derivative
-(sqrt(3)+1)/(1-s^2)^(3/2)+1/(1-(1/2-s)^2)^(3/2)<0).

For completeness the maximum directional width is w,
uniquely horizontal. By reflections and reversing the
direction it suffices to take angle theta in [0,pi/2].
The width is the sum of the upper-right and lower-right
support values relative to the centered vertical axis,
in directions (cos(theta),sin(theta)) and
(cos(theta),-sin(theta)). The upper support runs from R,
through the interior of the A arc when
  acos(1/2+r)<theta<pi/3,
to U. The lower support runs from R, through the E arc when
  acos(t/2+r)<theta<acos(t/2),
to T. These ranges follow from the outward radial normal
on the two circular arcs. The latter starts after the former
but the ranges overlap: t+w=sqrt(3)*h-s>1, by its endpoint
values and monotone decrease. During the union of the arc
ranges the width is strictly convex as a function of theta.
When both supports are arc interiors it is
  2-(1/2+t/2)*cos(theta)-h*sin(theta),
whose second derivative is positive. With just the upper
arc interior the other support is the reflection of R,
and the width is 1+(A-L) dot (cos(theta),sin(theta)),
with both coefficients of A-L negative. With just the lower
arc interior the opposite support is U, and width is
1+(E-U) dot (cos(theta),-sin(theta)), also strictly convex
since E-U has negative x and positive y. First derivatives
match at the transitions because the endpoint support
positions match the limits of the moving arc positions.
So the maximum in that union is at its extreme endpoints,
where both supports are corners. Before the union the
width is w*cos(theta), and after it v*sin(theta).
It follows that L,R are the unique diameter pair of W.

Each boundary corner has exactly two unit incidences (its
two arcs); in the open parameter interval the arcs are
nondegenerate and adjacent-only intersections, by the
two-graph description. Thus saturation j=4 forces L,R,U,T
all into Q, and w is realized exactly once inside Q.

3. Count the w pairs to anchors.
Each anchor has at most two w-links to the unit-active Q.
By symmetry treat A and E. A has none on its own unit arc.
On the B circle (upper-left arc) its squared distance
is 2*x, strictly monotone. On the E circle (lower-right
arc) the squared distance is 2+2*s*cos(theta)-2*h*sin(theta),
strictly decreasing for its angles in (0,pi/2).
On the opposite C arc it is convex as a function of the
angle from the left horizontal toward down, by the expression
1+D^2-2*((1-s)*cos(theta)+h*sin(theta)). Both endpoint
distances are <w: AL^2=1-w<w^2, and
AT^2=1/4+(h-k)^2<=1/4+(1-H)^2<w^2.
For E, its own arc gives only 1, the C circle (lower-left
arc) gives strictly monotone squared distance (the centers
have equal y), and the A circle (upper-right arc) does
likewise: E has bearing acos(s)>pi/3 from A and that arc
has angles <=pi/3 from A. On the opposite B arc (upper-left)
the squared distance is convex in the angle measured from
the left horizontal toward up: it is 1+D^2 minus twice a
positive combination of cos(theta),sin(theta). At its endpoints
EU^2=1-w and EL^2=1-w*t; both are <w^2. For the second,
w*(w+t)-1=2-4*s^2-sqrt(3)*h+s is strictly concave, positive
at s=0 and zero at s=1/2, hence positive in between.
All these angular monotonicities hold on the stated arcs
(the arcs lie in the corresponding open quadrant except
possibly at an endpoint).

The four anchors are cocircular with radius
D/(2h)=1/sqrt(2*(1+s))<=1/sqrt(2)<w. In fact triangles
ABE and ABC have this common radius by their areas h/2,
and the trapezoid reflection proves cocircularity (or use
the perpendicular bisectors). Any three anchors thus
cannot be at distance w from one site. Each of the z=2
inactive sites contributes at most two w-links to K.
Therefore altogether
  m(w) <= 1 + 8 + 4 + [t=w] <= 14.
This settles n>=14 and n=13 unless t=w.

4. The lone coincidence.
t=w implies sqrt(3)*h=2-3s; squaring and choosing 0<s<1/2
gives t=sqrt(2/3). At that parameter not a single point
at distance w from two anchors lies on the boundary of W.
The exact directed rational certificate below enumerates
the two intersections for each unordered anchor pair;
each candidate is strictly inside all four disks, or
strictly outside at least one. Therefore each active
site has at most one w-link, giving at most |Y|=7 active
links for n=13. The total bound is then 1+7+4+1=13.

All but this twelve-position check are analytic. The
checker uses fixed-denominator outward bounds and never
uses floating-point arithmetic for the coincidence.
*/
import assert from "node:assert/strict";
const S=10n**24n, v=n=>[BigInt(n)*S,BigInt(n)*S];
const floor=(a,b)=>{assert(b>0n);return a>=0n?a/b:-((-a+b-1n)/b);};
const ceil=(a,b)=>-floor(-a,b);
const mn=a=>a.reduce((p,q)=>p<q?p:q),mx=a=>a.reduce((p,q)=>p>q?p:q);
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{const z=a.flatMap(i=>b.map(j=>i*j));return [floor(mn(z),S),ceil(mx(z),S)];};
const inv=a=>{assert(a[0]>0n);return [floor(S*S,a[1]),ceil(S*S,a[0])];};
const div=(a,b)=>mul(a,inv(b));
function root(a){assert(a>=0n);if(a<2n)return a;let x=a,y=(x+1n)/2n;while(y<x){x=y;y=(x+a/x)/2n;}return x;}
const sqrt=a=>[root(a[0]*S),root(a[1]*S)+1n];
const sq=a=>mul(a,a),half=div(v(1),v(2)),quarter=sq(half);
const d2=(p,q)=>add(sq(sub(p[0],q[0])),sq(sub(p[1],q[1])));
const t=sqrt(div(v(2),v(3))),s=mul(half,sub(v(1),t)),h=sqrt(sub(v(1),sq(s)));
const K=[[v(0),v(0)],[v(1),v(0)],[sub(v(1),s),h],[s,h]];
let inside=0,outside=0;
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const a=K[i],b=K[j], k=sqrt(sub(div(sq(t),d2(a,b)),quarter));
  const pd=[mul(k,neg(sub(b[1],a[1]))),mul(k,sub(b[0],a[0]))];
  const md=a.map((x,l)=>mul(half,add(x,b[l])));
  for(const p of [md.map((x,l)=>add(x,pd[l])),md.map((x,l)=>sub(x,pd[l]))]){
    const z=K.map(q=>d2(p,q));
    if(z.every(q=>q[1]<S))inside++;
    else {assert(z.some(q=>q[0]>S));outside++;}
  }
}
assert(inside===4 && outside===8);
for(let n=5;n<=50000;n++) assert(Math.floor((n*(n-1)/2-2)/(n+1))-1===Math.floor((n-5)/2));
console.log({inside,outside,exactBudgets:49996});
