/*
Erdős dot 2 | #132 | PARTIAL THEOREM: every three-vertex cover.
Source: Erdős–Fishburn, Conjecture 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Live source: https://www.erdosproblems.com/132
Discussion: https://www.erdosproblems.com/forum/thread/132
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Let a set of n>=5 distinct planar points have runner-up distance
1 and diameter D>1. If the graph of the two largest distances has
a vertex cover of size at most three, some positive distance
below D has multiplicity at most n. The unrestricted conjecture
and the separate divergence question are not proved here.

1. Reduction to the last three-cover geometry.
Enlarge a smaller cover to three sites if necessary. The split
case (all anchor sides in {1,D}) is in cb05c4c. The nonclique
cover with two unit sides is in 5fe7684; the nonclique cover with
one unit side and one diameter side is in 174d84b; the nonclique
cover with no unit sides is in bef6afb. The remaining anchors
are A,B,C with AB=1 and AC,BC<1. Let Q be the independent
remainder. If the runner-up is overfull, each site in Q has
at least one unit anchor link and exactly three sites are
doubles, one per anchor pair. Indeed m(1)-n is the sum of
(d(q)-1) over Q minus 2, where d(q) is the unit anchor degree.
Each anchor pair contributes at most one shared unit site by
the separation of the two unit-circle intersections (>1).
A triple uses three shared pairs but pays only two. Thus the
strict surplus forces all three doubles and no zero link.

By 898ff48 only the branch where the AB double tip U is
diametral to C remains. Put A=(0,0), B=(1,0), and reflect if
needed so C=(x,y) with y>=0. Here U=(1/2,-sqrt(3)/2):
the upper alternative is in the unit disk of C in this
overfull branch by f96178b. Write H=sqrt(3)/2, so 0<x<1
and y<H by AC,BC<1. In fact D<sqrt(3): choose by left-right
reflection x>=1/2; then
D^2=AC^2+1-x+sqrt(3)*y < 2-x+3/2 <= 3.
The mixed-site lemma of f96178b now says that every other site
of Q outside the common closed unit disks of A,B,C is unit
to C and diametral to A or B, and there are at most two such
additional sites. If there is none use the one-outside theorem
a3c4ebc. Otherwise fix any such additional site G. In particular
there are at least two diameter pairs in the entire set.

2. Tangent switch: reinsert all three anchors.
Let Y be the Q sites inside the common closed unit disks of
A,B,C and T=Y union {A,B,C}. Every y0 in Y is exposed in T
by a tangent to its unit anchor circle, since T is in that
disk and the tangent meets the disk only at y0. A and B
are exposed the same way, using the disk of the other anchor.
It remains to show that C is a vertex. Write P for either
A or B and put x_P=x when P=A and x_P=1-x when P=B.
The tangent to the unit disk of U at P has outward normal
P-U. Its signed value on C-P equals H*y-x_P/2.
If that value is positive at either endpoint, the tangent
strictly separates C from Y and the two base anchors:
Y is inside the unit disk of U since Q is independent, and
A,B are on its boundary. This proves exposure of C.

Otherwise sqrt(3)*y<=min(x,1-x). Use the tangent to the
unit disk centered at G at C, with normal C-G. The identity
  2(C-G) dot (P-C) = |G-P|^2 - 1 - |P-C|^2
and |G-P|<=D show this expression is at most
  D^2 - 1 - |P-C|^2 = sqrt(3)*y-x_P <=0
for both base anchors. Each point of Y is strictly inside
the G disk, since G and Y are in Q. Thus a convex combination
of points of Y and A,B on the supporting line through C
would use only A or B (or both); it cannot equal C. Indeed
y>0 puts C off the segment AB, and if y=0 then both signs
are strictly negative because 0<x<1. Therefore C is a
vertex in every case, so T is in strictly convex position.

3. The exact budget.
At most three Q sites were removed. Hence m=|T|>=n-3.
The diameter of T is 1 since AB=1 and all other T pairs are
unit or shorter. In a counterexample to #132, with at least
two D pairs outside T, the number of lengths <=1 anywhere
is bounded above by
  floor((binom(n,2)-2)/(n+1)) = floor((n-3)/2)
for n>=5. Altman's convex bound gives >=floor(m/2)
lengths in T, so equality holds. For n>=11 we have m>=8.
For odd m use Altman's equality classification; for even
m>=8 use Fishburn's. T is a regular polygon, or a regular
odd polygon with one vertex missing. Either way it is on
a circle of radius <1 (diameter 1 and a chord with central
angle at least 120 degrees). That circle meets the three
supporting unit circles in at most six distinct sites.
They contain all sites of T except possibly C, hence m<=7,
contradiction. For n<=10 the small-order case is known; see
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
section 4.4, which uses the exact few-distance classifications.
The Altman/Fishburn equality statements are also in
https://arxiv.org/html/2505.04283v5 section 2.1; Fishburn
https://doi.org/10.1016/0925-7721(94)00020-V.

No assumption is needed about the multiplicities of the
short lengths individually beyond the counterexample
hypothesis. The tangent switch closes both parities and
both two- and three-outside branches together.

Replay below checks the budget and both tangent certificates
on sampled circle intersections. The argument above is exact.
*/
import assert from "node:assert/strict";
const H=Math.sqrt(3)/2, A=[0,0], B=[1,0], U=[.5,-H];
const ds=(p,q)=>(p[0]-q[0])**2+(p[1]-q[1])**2;
const dp=(p,q,r,s)=>(p[0]-q[0])*(r[0]-s[0])+(p[1]-q[1])*(r[1]-s[1]);
let upper=0,other=0;
for(let i=1;i<260;i++)for(let j=0;j<226;j++){
  const C=[i/260,j/260];
  if(ds(C,A)>=1 || ds(C,B)>=1 || ds(C,U)<=1) continue;
  const D2=ds(C,U);
  assert(D2<3);
  for(const P of [A,B]){
    const p2=ds(P,C), l=Math.sqrt(p2), d=(1+p2-D2)/(2*l);
    if(Math.abs(d)>1)continue;
    const r=Math.sqrt(1-d*d),x=(P[0]-C[0])/l,y=(P[1]-C[1])/l;
    for(const s of [-1,1]){
      const G=[C[0]+d*x-s*r*y,C[1]+d*y+s*r*x];
      if(ds(G,U)>=1 || Math.max(ds(G,A),ds(G,B))>D2+1e-10)continue;
      const out=Math.max(dp(A,U,C,A),dp(B,U,C,B));
      if(out>1e-12)upper++;
      else{
        for(const E of [A,B]){
          const q=2*dp(C,G,E,C);
          assert(Math.abs(q-(ds(E,G)-1-ds(E,C)))<1e-10);
          assert(q<1e-10);
        }
        other++;
      }
    }
  }
}
let budgets=0;
for(let n=5;n<=60000;n++){
  assert(Math.floor((n*(n-1)/2-2)/(n+1))===Math.floor((n-3)/2));
  for(let k=1;k<=3;k++)assert(Math.floor((n-k)/2)>=Math.floor((n-3)/2));
  budgets++;
}
console.log({upper,other,budgets});
