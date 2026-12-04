/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full conjecture: among n>=5 distinct planar points, some positive
subdiameter distance occurs at most n times. See Erdős–Fishburn
Conjecture 4, https://doi.org/10.1016/0166-218X(94)00046-G
and https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
General runner-up and convex context: https://arxiv.org/abs/2505.04283
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Normalize the runner-up length to 1, denote the diameter by D, and
take a connected component of the unit-distance (runner-up) graph.
Assume its unoriented directions can be oriented within a common
angular interval of width W<120 degrees, with angles compared in
that interval. There is no bound on the number of directions.

THEOREM A. If D^2>=5-4*cos(W), this component has at most as many
edges as vertices. Equivalently any overfull component admitting
such a cone must satisfy D^2<5-4*cos(W). For example when D=sqrt(3)
no such component can have all directions in a 60-degree cone.
For arbitrary D<=2 the critical width in this theorem is
acos((5-D^2)/4). This result extends the three-direction theorem
c23c62c in narrow cones, not across the whole projective circle.

THEOREM B. If W<=90 degrees and D<2*cos(W/2), all vertices in the
component are sources or sinks under the cone orientation.
In the 2-core the maximum degree is four. At a vertex of degree
four its second and third neighbors in angular order each have
degree exactly two in the core, with their continuation directions
on opposite specific sides. In particular, if there are exactly
four global component directions, any such degree-four core
vertex forces the two outer angular gaps to be equal. Every
degree-three-or-more core vertex forces a diameter value
  D=|v+w-u|,
where u is one of its interior edge directions and v,w are
two allowed directions on the same side of u (possibly v=w).
This is a necessary resonance, not a proof at small D.

1. A cone calculation. For unit vectors u,v,w:
  |v+w-u|^2 = 1+2*(v-u) dot (w-u).
For three distinct angles lying in an arc of width <180, the
two chords from u point acutely relative to each other if
both v,w are on the same side of u, and obtusely if they
straddle u. This follows by factoring e^(i*beta)-e^(i*alpha)
as 2i*sin((beta-alpha)/2)*e^(i*(alpha+beta)/2). In particular,
on the same side and with positive gaps the length is >1.
If the two gaps relative to u have maximum beta<=W<120,
write their mean s and their half-difference t. By taking u
horizontal and reflecting if needed the length squared is
  1+4*cos(t)^2-4*cos(t)*cos(s).
For cos(t)>=1/2 this is nondecreasing as a function of
cos(t), so it is at most 5-4*cos(s)<=5-4*cos(beta).
If u lies strictly within the angular cone, beta<W, so the
upper bound 5-4*cos(W) is strict in the same-side case.

2. Proof of A. Orient unit edges according to the cone
vectors, forward along the cone bisector. Every directed path
of two steps has projection >=2*cos(W/2)>1, so its endpoints
have distance D. If D>2 there can be no such directed path.
If D<=2, the assumed inequality implies cos(W)>=1/4.

At a pure source of degree >=3 write its site as 0, and take
a tip q=u whose direction is strictly interior to its set of
outgoing directions. There are witnesses w on both angular
sides of u. If the tip has a second incoming edge from u-v,
choose w on the same side of u as v (v=u only gives the
existing edge). The length from u-v to w is |v+w-u|, strictly
between 1 and D by section 1 and the interiority of u in the
cone. Thus no such extension is possible. For a forward
extension T=u+v, first D>2 is impossible by the two-step rule.
If D<=2, choose w beyond u on the side away from v (or on
either side when v=u). At base w the vectors u and v are on
the same side of w, so |u+v-w|>1. But
  |T|^2 - |T-w|^2 = 2*(u+v) dot w - 1 > 4*cos(W)-1 >=0:
the inequality is strict because u is interior. Since |T|=D,
this extension is forbidden. Hence q has degree one. The
sink case is obtained by reversing the orientation.

At a mixed vertex of degree >=3 reverse if needed to choose
one incoming direction u and two outgoing directions v,w.
Both two-step chords from -u to v,w are diameters. Thus
u has equal angular gaps to the distinct directions v,w;
since the span is <180, they are on opposite sides of u.
In particular u is strictly interior. The neighbor -u cannot
extend backward: with D<=2 the bound cos(W)>=1/4 gives
3*cos(W/2)>=3*sqrt(5/8)>2, so a three-step projection to v
would exceed D. A different forward extension of -u via t
would make a distance |w+t-u| or |v+t-u| strictly between
1 and D by choosing the witness on t's side and applying
section 1. Thus -u has degree one. These arguments apply
to any subgraph, including the 2-core, because all remaining
sites in it still have the original distance constraint.
A nonempty graph with minimum degree >=2 and more edges
than vertices has some degree >=3. Repeated leaf and isolate
removal preserves or increases edges minus vertices. This
proves A.

3. Proof of B. A directed two-step has projection larger
than D and is impossible, so all components with edges are
oriented from sources to sinks. Work within the 2-core. At
a source 0 with tip u and second incoming edge to u from u-v,
consider all other source edges 0->w, w on the same side of
u as v. Their tips make distances |v+w-u|>1 to u-v by
section 1, so all these distances must equal D. There can be
at most one such w: for fixed u,v,
  |v+w-u|^2 = 1+|v-u|^2+2*w dot (v-u),
and the last dot product is strictly monotone in the angle
of w over the cone. Indeed it is a nonzero constant times
sin(angle(w)-(angle(u)+angle(v))/2), strictly monotone
because all arguments are in [-90,90]. The symmetric
statement holds for sinks by reversing.

A source of degree >=5 has a tip with at least two neighbors
on each angular side; no second incident edge can exist at
that tip in the core. Thus the maximum degree is four.
At degree four, the second tip's continuation direction v
must be on the lower side, and the third's must be on the
upper side. Each sees a unique witness w on that side. For
fixed u,w, strict monotonicity in v now gives at most one
continuation, so both tips have degree exactly two. If the
only directions are u1,u2,u3,u4, indexed in angular order,
the continuations must be u1 and u4, so
  D^2=|2*u1-u2|^2=|2*u4-u3|^2,
giving equality of the two outer gaps. For any degree >=3
choose an interior tip, necessarily continued in the core:
the same argument gives the claimed same-side form of D.
This completes B.

Limits. In small-D cones the zigzag resonance can survive;
neither degree four nor general degree three in these cones
is ruled out by B. If directions wrap around projective space
no cone of width <120 may exist. No full resolution,
reservation or publication; latest policies, shared issue,
related PRs, live entry and relevant literature checked.
Checks below exercise the inequalities and the strict
ordering numerically (not used as proof).
*/
import assert from "node:assert/strict";
const U=a=>[Math.cos(a*Math.PI/180),Math.sin(a*Math.PI/180)];
const sq=([x,y])=>x*x+y*y;
const sub=([a,b],[c,d])=>[a-c,b-d];
const add=([a,b],[c,d])=>[a+c,b+d];
const S=Array.from({length:120},(_,i)=>U(i));
let sameSide=0,mixedSide=0,monotone=0;
for(let u=0;u<120;u++)for(let v=u+1;v<120;v++){
  for(let w=0;w<120;w++)if(w!==u){
    const z=sq(sub(add(S[v],S[w]),S[u]));
    if(w>u){
      const M=Math.max(w,v)-u;
      assert(z>1&&z<=5-4*S[M][0]+1e-12);
      sameSide++;
    }else{assert(z<1);mixedSide++;}
  }
}
for(let u=0;u<=90;u++)for(let v=u+1;v<=90;v++){
  let p=-Infinity;
  for(let w=0;w<=90;w++){
    const z=sq(sub(add(S[v],S[w]),S[u]));
    assert(z>p);p=z;monotone++;
  }
}
console.log({sameSide,mixedSide,monotone});
