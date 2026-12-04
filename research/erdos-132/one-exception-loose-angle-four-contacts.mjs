import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), PARTIAL.
Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conj. 4.
https://www.erdosproblems.com/132.

Theorem: extend the one-exception case to loose, non-tangent angles
when the normalized core minimum delta<=1/2. Normalize runner-up to
1 and diameter to D; let p be the pin, A,B its rings of radii 1,D,
and q the sole site of radius r<1. Assume delta is the core minimum,
with same-ring chord angles alpha,beta and cross angle gamma.
If 2gamma>beta and 2gamma!=alpha, some subdiameter label occurs at
most n times. The global minimum may be smaller than the core minimum
(in that event it is automatically rare, since all its pairs meet q).

Proof. Bearings unwrap in an interval of length <pi by the diameter
condition against any fixed B site, as in 69ea837. Write a,b for the
ring sizes, N=a+b, n=N+2. We may assume both rings nonempty and that
there is a cross delta pair in the core: otherwise the positive
core minimum has <=N-2 shell edges if both rings occur, <=N-1 if
only one does, and the latter case adds at most two shell contacts
at q. In both cases q contributes at most four ring contacts, and
if the pin is a minimum contact at q then r=delta<=1/2; thus the
only ring contact possible is one radial A contact at r=delta=1/2.
We may assume delta remains the minimum after inserting q.

Core minimum graph is a forest on the shells. Cross and B-B edges
are consecutive in the merged angular order, since a cross edge
cannot skip any intermediate bearing and a B-B edge could skip A
only if beta>=2gamma. If alpha>2gamma, an A-A shortest edge may skip
one B, but not two (which need angle 2gamma+beta>2beta>alpha).
The inequality alpha<2beta follows here from
D<=1+delta<=3/2<2cos(beta/2). The skipped B has no B-B shortest
neighbor: such an edge would skip an A. It has at most one cross
edge, because both enclosing endpoints at the cross minimum would
give alpha=2gamma. Thus skipped B sites are leaves or isolated.
Delete them; what remains is a subgraph of the ordered path.
If alpha<2gamma, every edge was consecutive already.
This proves the forest claim.

If the global minimum is overfull, the shell forest must be connected
and q must have four ring contacts (two on each ring): otherwise
(N-1)+3<=n, or (N-2)+4<=n. Pin contact cannot coexist with four,
as above. Let t_A,t_B be absolute angular offsets of these four
contacts from ray pq. We may unwrap about the ray because the A
contacts subtend their shorter angle (<pi); the two bearings of
each ring are +/-t_R. The contact formula is
 cos(t_R)=(R^2+r^2-delta^2)/(2Rr).
It is increasing in R>=1, so t_A>t_B; moreover t_A<=asin(delta)
by minimizing the contact cosine over r>0. All A bearings have
absolute value >=t_A, and all B bearings >=t_B.

No A-A minimum edge crosses the ray: indeed 2t_B>=beta implies
 r>=sqrt(D^2-delta^2/4)-sqrt(3)*delta/2
by the contact cosine inequality. This exceeds
sqrt(1-delta^2/4)-sqrt(3)*delta/2, and r<1 is below
sqrt(1-delta^2/4)+sqrt(3)*delta/2. The contact cosine on A now
gives 2t_A>alpha. No cross minimum edge crosses the ray either:
every such angle is >=t_A+t_B>t_A-t_B>=gamma, where the last
inequality is from the same-side pair of q's contacts. The connected
forest therefore needs a B-B minimum edge across the ray; this
forces 2t_B=beta. Put x=beta/2. The inner equilateral location of
q relative to those B points is r=D cos x-sqrt(3)*delta/2,
not the outer solution, which exceeds D.

On the positive side, before the first A bearing t_A there is a
block of B bearings beginning at x. Every consecutive pair within
this block must be joined by a minimum edge, as no other minimum
edge crosses such a cut. Likewise the cut immediately before the
first A must be crossed by the consecutive B-to-A minimum edge.
Indeed no A-A edge crosses any of these cuts: there is no
positive A before the cut and no A-A edge across the ray.
Thus t_A-x=j*beta+gamma for an integer j>=0. But
t_A<=asin(delta)<=2delta/sqrt(3) < 4delta/3 <=2beta
(using beta>=delta/D, D<=3/2). Since gamma>x, this forces j=0.

The two positive contacts on A and B consequently have distance
delta from each other as well as from q. Viewed from q, the B
contact has bearing pi/6 from the positive radial direction
(the inner equilateral placement above). Its corresponding A
contact must have bearing pi/2, not -pi/6, since its ordinate
is positive. Reflection about pq gives the negative side.
In particular r^2+delta^2=1 and the A pair has chord 2delta.
The two opposite-side cross contact pairs have distance
d=sqrt(3)*delta, as their rays at q make angle 2pi/3.

For d, the cross angular gap is lambda=t_A+x=beta+gamma.
Both within-ring gaps exceed beta because d>delta, and both are
less than 2t_A=beta+2gamma, since the A chord at 2t_A is
2delta>d and the B chord at the same angle is larger still.
Thus the within-ring gaps differ from lambda by less than gamma.
As in the directional-slot lemma (97e265d), no site can have two
d-neighbors in one angular direction: their mutual cross gap
would be less than gamma. The d graph on the shells is therefore
a union of paths monotonically ordered by angle. The two witness
cross edges run from -t_A to +x and from -x to +t_A. Their
angular intervals overlap, so they cannot lie in the same
monotone path. Thus there are at least two components and at most
N-2 shell pairs at d.

Adding four q-to-ring incidences still gives <=N+2=n.
The only case in which q-p can itself have length d is delta=1/2,
since r^2=1-delta^2 and d^2=3delta^2. Then r=sqrt(3)/2,
t_A=pi/6, and a hypothetical q-to-A contact at d would be at
absolute bearing arccos(1/sqrt(3)). This differs from pi/6 by
less than alpha=2asin(1/4), as
cos(pi/6+alpha)=(7sqrt(3)-sqrt(15))/16<1/sqrt(3).
Either side would violate A's minimum angular spacing, so there
are no such A incidences. Even with the pin incidence at the
boundary, the total added count is <=3. Finally d<=sqrt(3)/2<1,
so it is always strictly below the diameter. This completes the
loose-angle case with one exception when delta<=1/2.

The replay below exercises the exact four-contact pattern (not a
finite proof). No assertion about wide delta, either tangency with
an exceptional point, or general #132 is made.
*/
let samples=0;
for(let j=1;j<=1200;j++){
 const delta=j/2400,r=Math.sqrt(1-delta**2),D=Math.sqrt(1+Math.sqrt(3)*r*delta);
 const P=[[0,0],[r,0],[r,delta],[r,-delta],
  [r+Math.sqrt(3)*delta/2,delta/2],[r+Math.sqrt(3)*delta/2,-delta/2]];
 const alpha=2*Math.asin(delta/2),beta=2*Math.asin(delta/(2*D));
 const x=beta/2,a=Math.asin(delta),gamma=a-x,d=Math.sqrt(3)*delta,lambda=a+x;
 assert(gamma>beta/2 && Math.abs(r-D*Math.cos(x)+Math.sqrt(3)*delta/2)<1e-10);
 assert(alpha<2*beta && a<2*beta);
 assert(Math.abs(Math.hypot(P[2][0]-P[5][0],P[2][1]-P[5][1])-d)<1e-10);
 for(const R of [1,D])assert(Math.abs(2*Math.asin(d/(2*R))-lambda)<gamma);
 if(j===1200)assert(Math.acos(1/Math.sqrt(3))-Math.PI/6<alpha);
 samples++;
}
let extended=0,last;
for(let j=1;j<=100;j++){
 const delta=j/2500,r=Math.sqrt(1-delta*delta),D=Math.sqrt(1+Math.sqrt(3)*r*delta);
 const a=Math.asin(delta),alpha=2*Math.asin(delta/2),x=Math.asin(delta/(2*D)),d=Math.sqrt(3)*delta;
 const ring=(R,t)=>[R*Math.cos(t),R*Math.sin(t)];
 const P=[[0,0],[r,0],ring(D,x),ring(D,-x),
   ...Array.from({length:7},(_,i)=>[ring(1,a+i*alpha),ring(1,-a-i*alpha)]).flat()];
 let m0=0,m1=0;
 for(let i=0;i<P.length;i++)for(let k=0;k<i;k++){
  const q=Math.hypot(P[i][0]-P[k][0],P[i][1]-P[k][1]);
  assert(q>=delta-1e-9 && (q<=1+1e-9||Math.abs(q-D)<1e-9));
  m0+=+(Math.abs(q-delta)<1e-9);m1+=+(Math.abs(q-d)<1e-9);
 }
 assert(m0===P.length+1 && 0<m1 && m1<=P.length);
 last={n:P.length,m0,m1};extended++;
}
console.log({samples,extended,last});
