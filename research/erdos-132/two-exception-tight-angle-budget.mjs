import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), PARTIAL.
Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conj. 4;
https://www.erdosproblems.com/132.

New two-exception results in the tight-angle regime 0<=2gamma<beta,
at core minimum delta<=1/5 of the runner-up. If some point sees all
but two others at 1 (runner-up) or D (diameter), the conjecture holds
in any of these three situations:
 (a) the global minimum is below the two-ring core minimum;
 (b) at the core minimum the two exceptions add at most three
     pairs, or the core minimum has at least as many occurrences
     as there are core sites (equality is enough);
 (c) at least one exceptional radius is strictly below 1-2delta.
The proof below includes a general budget for more exceptions.
The arbitrary two-exception case and the full conjecture are open.

Setup: p is the pin, A,B its two rings, Q the k exceptional sites
of radii r<1; N=a+b is the shell count, n=N+1+k. The core
excludes Q but includes p. Assume both shells nonempty (if one
is empty, the estimates below for two exceptions still follow
by the single ring's degree-two bound in (a); (b)--(c) here
are stated for the genuine two-ring tight-angle configuration).
In (a), each q sees at most five pairs at the shorter minimum
(two per shell and one to p), and there is at most one q-q
pair. Thus its total is <=11<=n for n>=11, while n<=10 is
the known small-order result (Erdős Problems research wiki,
Independent Investigation of #132, section 4.4).

For (b)--(c) the minimum remains delta. If there is no cross
minimum edge, the shell minimum is at most N-2; (b)'s three-pair
condition already suffices, and (c) adds at most four as shown below. Let alpha,beta be its
gap angles on the two shells and gamma its cross gap, with
0<=2gamma<beta, alpha>beta. Write C=c_A+c_B for the number
of within-ring shortest paths inclusive of isolates, and M
for the cross shortest matching. The core multiplicity is N-C+M.
When M>C, at least one matched vertex is interior to its
path: otherwise M<=2c_A and M<=2c_B. The other ring has a
matched non-isolated vertex (otherwise M<=its path count).
These supply two distinct common-sign alternate labels d2,d1
from cross offsets alpha +/- gamma and beta +/- gamma,
respectively. They occur in the core, and in the core together
they occupy at most 2N-4-|a-b| pairs: the proof in 69ea837
counts <=2min(a,b) cross pairs, and same-ring edges for both
labels use consecutive slots in the two separate ring orders.
We save two of the a+b-2 slots, since the non-isolated matches
supply a shortest edge on EACH ring, unavailable at the new labels.
The basic label inequalities from 663b1de apply: both labels
<2delta (since d2^2<delta^2(1+2D*cos(alpha/2))<4delta^2)
and an angular offset for either label on either ring is less
than twice its shortest gap. The same slot argument applies
whenever common-sign companions are supplied by an internal
match on one ring plus a non-isolated match on the other, even
if M=C.

Improved cosine budget for delta<=1/5 (no beta<=1/8 restriction).
For any q, the two labels combined have at most FOUR incidences
to the core. On either ring of radius R=1,D, if q sees both
labels then r>=R-d1 and d1<sqrt(3)delta (6e8f658). If both
labels had a neighbor on the same side of ray pq, their angular
separation would be at least the minimum chord angle on this
ring, with required cosine difference at least delta^2/(2R^2).
Both angle cosines are positive because d2<1. But the actual
cosine difference is (d2^2-d1^2)/(2Rr), and
    d2^2-d1^2 <= 3delta^3/v^2,  v=cos(alpha/2),
by the same-sign estimate in 663b1de. Its ratio to the required
cosine difference is <=3delta*R/(r*v^2), strictly below 1:
r/R>=1-d1/R>1-sqrt(3)delta>13/20 and v^2>=99/100.
Thus no two labels coexist on one side on either ring; a fixed
label has at most one per side regardless. We obtain four
shell incidences in total. If the pin is an incidence instead,
r<2delta and q cannot reach any shell at either label, because
r+2delta<4delta<=4/5. If r<1-2delta, there is no incidence
to either shell regardless of the pin, so that exception uses
at most one of the four allotted incidences.

Therefore, whenever the common-sign pair is supplied as above,
a sufficient condition is
   2k + k(k-1)/2 <= 6 + |a-b| + 3k_deep,
where k_deep counts the sites r<1-2delta. Indeed the total across
both labels is bounded by 2N-4-|a-b| +4k-3k_deep+k(k-1)/2,
at most 2n under the displayed condition. Edges internal to Q
count only once across the two distinct labels. In particular
for two exceptions the combined labels always suffice, including
balanced rings (unlike the older 8b7fcdc estimate).

Finally, let J be the number of delta pairs meeting Q, counted
once. If the full minimum is overfull, then
    M-C + J >= k+2.
For k=2, J<=3 implies M>C, and core multiplicity >=N+1 also
implies M>C directly. This proves (b). For (c), take q_deep
with radius <1-2delta. It cannot meet a shell at delta. If the
other exception does not meet a shell either, J<=3. Otherwise
that other radius is >=1-delta, so the two exceptional sites
are more than delta apart. A site that reaches a shell may add
at most three minimum contacts (two on A and one on B, using
the monotonic B slot of 3da8968, which needs no small beta cap
at delta<=1/5); its pin pair cannot then be a minimum edge.
Thus J<=4. If J=4 and the minimum is overfull, M>=C. If M>C
we are done. If M=C with an internally matched vertex we still
obtain the pair as above. Otherwise every shell path has its
two endpoints matched, and the paths pair endpoint-to-endpoint
in matching order. The non-deep exception has three minimum
contacts, two on A and one on B. This is impossible by the
ray argument of 3da8968 as generalized in 663b1de: that B
contact cannot be matched to A and yet must be the first B
vertex of a chain on its side, hence a matched endpoint.
The ray argument concerns only the core and that exception;
the deeper exception makes no difference to it. This proves
(c).

The remaining tight small-scale case needs two shallow sites,
at least four exceptional minimum incidences and core
multiplicity <=N (unless compatible internal matches supply
the pair anyway). This is a limitation, not a solved claim.
The supplemental replay exercises the new cosine estimate.
*/
const f=(D,t)=>Math.hypot(D-1,2*Math.sqrt(D)*Math.sin(t/2));
let cases=0,slots=0;
for(let j=1;j<=320;j++){
 const beta=j/1500,x=beta/2,s=Math.sin(x),c=Math.cos(x);
 const low=1/(c-Math.sqrt(3)*s),high=1/(1-2*s);
 for(let i=1;i<=40;i++){
  const D=low+(high-low)*i/40,delta=2*D*s;
  if(delta>.2)continue;
  const alpha=2*Math.asin(delta/2);
  const gamma=2*Math.asin(Math.sqrt(Math.max(0,delta**2-(D-1)**2))/(2*Math.sqrt(D)));
  for(const sign of [-1,1]){
   const d1=f(D,beta+sign*gamma),d2=f(D,alpha+sign*gamma);
   assert(d1<Math.sqrt(3)*delta&&d2<2*delta);
   for(const R of [1,D])for(let k=0;k<10;k++){
    const r=R-d1+(1-R+d1)*k/10;
    if(r>=1)continue;
    assert((d2*d2-d1*d1)/(2*R*r)<delta*delta/(2*R*R));
    slots++;
   }
   cases++;
  }
 }
}
assert(cases>10000&&slots>100000);
console.log({cases,slots});
