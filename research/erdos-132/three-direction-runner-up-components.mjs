/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full problem: every n>=5 distinct planar points should determine
a positive subdiameter distance of multiplicity <=n.
Erdős–Fishburn Conjecture 4:
https://doi.org/10.1016/0166-218X(94)00046-G
Entry and discussion: https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
Vesztergombi, general second-distance bound:
https://doi.org/10.1016/0012-365X(87)90027-6
Clemen–Dumitrescu–Liu: https://arxiv.org/abs/2505.04283
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM. In any counterexample to #132, some connected component
of the second-largest-distance graph must have more edges than
vertices and use at least FOUR unoriented directions. More
strongly, any overfull component with at most three directions
forces the entire second-largest-distance graph to have exactly
five edges: it is a four-site rhombus plus isolated vertices.
Since n>=5 this proves #132 whenever all overfull components
of the second-largest-distance graph use at most three
directions. This is not the full conjecture.

Normalize the runner-up distance to 1 and write D>1 for the
diameter. A pair at distance >1 must be at D. Components using
<=2 directions are not overfull, by acf550d (or orient both
unit vectors along their acute bisector and observe that a
vertex of degree three would give both a same-direction and a
mixed-direction directed two-step path, with unequal lengths
>1). Consider three directions. They have three gaps summing
to pi on the projective circle. Choosing the largest gap to
unwrap gives oriented unit vectors u1,u2,u3 with angles in
increasing order in an interval of span W<=120 degrees.
Use its bisector to orient the unit edges positively.

1. Strict cone, W<120 degrees.
Every directed two-step has projection >1 and hence length D.
We show every degree-three-or-more vertex in the runner-up
graph has a neighbor of degree one. This also applies inside
its 2-core (use only edges staying in the core in the
arguments). Unit edges from a given vertex of the component
all have the same three unoriented direction choices.

1a. Pure source or sink. Reverse all directions if necessary.
Translate the source to 0; its three neighbors are u1,u2,u3.
The tip u1 cannot extend backward via either u2 or u3. Such
an extension gives a new point u1-ui with i=2 or 3. Comparing
to u2 and u3 forces two distinct distances >1: one is
|2ui-u1|, the other |u2+u3-u1|. The latter's square lies
strictly between |2u2-u1|^2 and |2u3-u1|^2, as the successive
differences are
  2 (u2-u1) dot (u3-u2),
  2 (u3-u1) dot (u3-u2),
both positive. Chord directions at increasing angles on an
arc of width <180 differ by half the corresponding difference
of their endpoint angle sums, so each indicated dot product
is positive. The smaller repeated-vector norm is already >1.
The same argument in reverse order applies at u3.

If W<=60, u1 cannot extend forward with u1 or u2. In those
cases let T=u1+ui (i=1 or 2). It is a directed two-step from
0, so |T|=D, but |T-u_(i+1)|>1. For i=1 this is the repeated
vector calculation, and for i=2 it is the preceding strict
chord comparison in the reversed order. Also
|T|^2-|T-u_(i+1)|^2=2*T dot u_(i+1)-1>0 since both summands
of T make angles <=60 with u_(i+1). This would give a length
strictly between 1 and D. The same obstruction holds at u3.
Consequently if both outer tips extend they extend only to
T=u1+u3. Now D=|u1+u3|>=sqrt(3). The middle tip u2 cannot
extend forward: any u2+ui has angle gap <W, hence length >D.
It cannot extend backward by u1 or u3 either: the distance to
the corresponding outer tip is |2ui-u2|, strictly between 1
and sqrt(3) because the angle gap is <60. So there is a leaf.

If 60<W<120, the outer tips are at D=|u3-u1|, and each
consecutive angular gap is <=60 (otherwise its chord is a
different length >1). To extend a tip forward, the directed
two-step must have angle gap exactly 180-W. This is >60, so
it can only be the extreme gap W itself, requiring W=90.
If W!=90 the outer tips are leaves. At W=90, set
u1=(1,0), u3=(0,1); if the outer tips extend, T=(1,1)
is present. The middle tip cannot extend forward. If it
extends backward via u1, its distance to u1 forces
|2u1-u2|=sqrt(2), so u2=(3/4,sqrt(7)/4). The new site
u2-u1 has squared distance 3-sqrt(7)/2 from T, strictly
between 1 and 2, impossible. Reflection covers extending
via u3. Again there is a leaf.

1b. Mixed vertex. If it has degree >=3, reverse all edges
if necessary and choose one incoming and two outgoing. The
two directed two-step sums have equal lengths D, requiring
equal unsigned angle gaps from the incoming direction to the
two distinct outgoing directions. Thus the directions are
symmetric, with incoming u2 and outgoing u1,u3. Write
W=2a; the neighbors are -u2,u1,u3. The two-step lengths
satisfy D^2=2+2*cos(a). If W>60 the distance between the
outer neighbors is also >1, but its square 4*sin(a)^2 is
strictly below D^2 for a<60. Thus W<=60. The neighbor -u2
cannot extend backward: the resulting three-step projection
to u1 exceeds 3*cos(W/2) or equals it, hence exceeds 2>=D.
Extending forward via u1 or u3 yields a site whose squared
distance to the opposite outer tip is 1+4*sin(a)^2, strictly
between 1 and D^2 since 0<a<=30. The only remaining step is
the existing edge to 0. This neighbor is a leaf.

Pruning degree-one and isolated vertices preserves or increases
the difference edges minus vertices. An overfull component
therefore requires some degree >=3 vertex in its nonempty
2-core, where the preceding leaf contradictions apply.
This excludes all three-direction strict cones.

2. Boundary W=120 degrees: equally spaced projective directions.
Each of the projective gaps must be 60. A connected component
in these directions is contained in one translate of the
triangular lattice, with squared norm Q(i,j)=i^2+ij+j^2.
If D is neither sqrt(3) nor 2, every two-step unit path with
distinct endpoints has endpoints joined by a unit edge:
the only other possible squared distances are 3 and 4.
A connected graph with this property is complete (take the
first two edges of a shortest path to a nonneighbor), hence
it has no surplus. If D^2=3 or 4, fix any site at the origin.
All sites of the component lie among the 19 points Q<=4
because Q=(j+i/2)^2+3*i^2/4 and similarly bounds j, so
|i|,|j|<=2. Require all pair distances to have square 1 or
D^2. The exact enumeration below checks all feasible subsets
containing the origin. At D^2=4 none is overfull. At D^2=3
the only overfull sets have four sites and five unit edges,
with the remaining pair at D. Consequently they consist of
two equilateral triangles sharing a side, with both possible
tips present. This is a finite lemma inside the general
component theorem, with the entire reproducible enumerator
below, not a numerical search for the conjecture.

3. Such a rhombus saturates the global runner-up graph.
Let its diameter tips be A=(-h,0), B=(h,0), h=sqrt(3)/2,
and the other vertices C=(0,1/2), E=(0,-1/2).
An outside site P cannot be at unit distance from the rhombus
(otherwise it would be in the already classified component).
Suppose P=(x,y) is at D=sqrt(3) from A. Then x<=h, with
equality only at B. The larger squared distance to C,E is
  5/2 - 2*h*x + |y| > 1
for any P!=B on this circle, so that distance must be D.
Reflect y if needed and impose |P-C|=D. The two intersections
of the radius-D circles at A and C have x-coordinate
(-sqrt(3) +- sqrt(11))/4. For the negative root the square
of |P-B|, namely 3-4*h*x, exceeds 3. For the positive root,
0<x<1/sqrt(3)=1/(2h), so this square is strictly between
1 and 3. Both are forbidden. By reflection no outside point
is at D from B either. Therefore each lies strictly within the
unit disks about both tips, giving x^2+y^2+2*h*|x|<1/4.
All outside sites lie in the open disk of radius 1/2 about
the center and have mutual lengths <1, so they are isolated
in the runner-up graph. The global multiplicity is five.

Barriers. For four or more directions, the largest projective
gap need not permit a cone of width <=120, and neither the
two-step argument nor the three-tip obstruction automatically
applies. No complete resolution, claim, or publication.
The source, live discussion route, prior large-distance
papers and shared repository records were checked. Checks below
cover the exact triangular boundary and sanity-check the
chord order underlying the strict-cone proof.
*/
import assert from "node:assert/strict";

const q=(i,j)=>i*i+i*j+j*j;
let certificates={};
for(const d of [3,4]){
  const P=[[0,0]];
  for(let i=-2;i<=2;i++)for(let j=-2;j<=2;j++){
    if((i||j)&&q(i,j)<=4)P.push([i,j]);
  }
  assert(P.length===19);
  let feasible=0,excess=0;
  for(let mask=0;mask<1<<(P.length-1);mask++){
    const chosen=P.filter((_,k)=>!k||(mask>>(k-1)&1));
    let ok=true,e=0;
    for(let i=0;i<chosen.length&&ok;i++)for(let j=0;j<i;j++){
      const t=q(chosen[i][0]-chosen[j][0],chosen[i][1]-chosen[j][1]);
      if(t!==1&&t!==d){ok=false;break;}
      if(t===1)e++;
    }
    if(!ok)continue;
    feasible++;
    if(e>chosen.length){
      assert(d===3&&chosen.length===4&&e===5);
      excess++;
    }
  }
  certificates[d]={feasible,excess};
}
assert(certificates[3].excess===12&&certificates[4].excess===0);
let angles=0;
const U=a=>[Math.cos(a*Math.PI/180),Math.sin(a*Math.PI/180)];
const sub=([a,b],[c,d])=>[a-c,b-d];
const add=([a,b],[c,d])=>[a+c,b+d];
const sq=([a,b])=>a*a+b*b;
for(let b=2;b<120;b++)for(let a=1;a<b;a++){
  const [u,v,w]=[U(0),U(a),U(b)];
  const x=sq(sub(add(v,v),u)),y=sq(sub(add(v,w),u)),z=sq(sub(add(w,w),u));
  assert(1<x&&x<y&&y<z);
  angles++;
}
console.log({certificates,angleSanityChecks:angles});
