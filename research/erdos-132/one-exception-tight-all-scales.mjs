import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), PARTIAL.
Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conj. 4;
https://www.erdosproblems.com/132.

One-exception theorem in the tight-angle regime 0<=2gamma<beta,
now with no distance-ratio restriction. The case delta>=19/50
is in 767b889. Below, delta is the minimum on the core consisting
of pin p and the two rings A (radius 1, the runner-up) and B
(radius D, the diameter). The only other point q has radius r<1.
If q gives a new global minimum below delta that minimum is rare.
We assume the cross angle gamma exists at delta and both rings
are nonempty; if the core has no cross delta edge, the two path
bounds and <=4 contacts (pq at delta rules out ring contacts)
already suffice. As usual alpha,beta are the minimum chord
angles on A,B. Write u=delta/2, v=sqrt(1-u^2), s=sin(beta/2)=u/D,
c=cos(beta/2), and f(t)^2=1+D^2-2D cos(t).

We first extend the combinatorial part of the threshold argument
of 3da8968. The only smallness estimates needed there are:
 * D^2-delta^2>1, since f(beta/2)>delta implies
   1/D<c-sqrt(3)s, hence D-1>sqrt(3)u and
   D^2-delta^2>1 by c>sqrt(3)s (true since delta<19/50).
 * If pq is a minimum edge, no shell contact at minimum can
   coexist with it, because delta<1/2.
 * When q has minimum contacts with B, r>=D-delta and therefore
   v-sqrt(3)u<r<1<v+sqrt(3)u. This follows from
   D-1>sqrt(3)u. Thus its A minimum-contact offset t_1>alpha/2,
   just as in 3da8968.
Specifically, B gives at most one q contact at delta, since the
absolute offset t_D(r) increases to gamma<beta/2 at r=1. Thus
q contributes at most three minimum pairs. If M is the cross
minimum matching size and c_A,c_B the shortest-chord path counts
(including isolates), excess in the full set forces M>=c_A+c_B.
With no internally matched vertex one would have equality and
all paths paired endpoint-to-endpoint in matching order. This
forces three minimum contacts at q. But the B contact would
be unmatched: t_1-t_D>=alpha-gamma>gamma by the contact-angle
derivative in 3da8968. And it would have to be a B-chain endpoint:
no A chain crosses the q ray (central gap 2t_1>alpha), matches
preserve the two sides, and the B contact is the first B on its
side. This is the same contradiction as in 3da8968, including a
contact on the ray itself. Therefore an internally matched vertex
must exist, and the other ring has a non-isolated match since
M>=c_A+c_B. The rings supply two realized same-sign alternatives
with angles alpha +/- gamma and beta +/- gamma. Call them d2,d1
respectively, with d2>d1.

Both alternatives use only consecutive within-ring slots:
d2^2<delta^2(1+2Dv), while
  1+2Dv <= 1+2*(69/50) < 4*(1-(19/100)^2) < 4v^2 <= 4c^2.
Thus both labels are below the chord of twice the minimum gap in
each ring; they exceed delta and are <1. Their cross offsets differ
by alpha-beta<beta since D<69/50<2c. Hence the same two-label
counting proof gives shell total <=2N-2, with N=|A|+|B|.
In fact the shell count is at most 2N-3: among the N-2
consecutive same-ring slots, at least one is already occupied
by a minimum B edge (the non-isolated matched B guarantees one).
Thus up to seven q incidences, including pq, still suffice.

NEW: at most six incidences to the rings at q.
If q does not see both labels on B, that ring contributes <=2;
A trivially contributes <=4. If it sees both, then r>=D-d1,
which forces a strong cosine separation estimate on A. We have
D-1>sqrt(3)delta/2 and d1<sqrt(3)*delta (the cosine-subtraction
bound in 6e8f658 gives d1^2<=delta^2(1+2c/D), including a minus
sign). Hence r>1-(sqrt(3)/2)delta>2/3 by delta<19/50.

For the A slot estimate, suppose t1,t2 are the absolute angles
on A for d1,d2 from ray pq. They are <pi/2 since both labels <1.
If t2>=t1+alpha, then
 d2^2-d1^2 >=4r*u*sin(t1+alpha/2)
             >=2delta*cos(t1/2)*sqrt(r(D-1)d1).
Here 4r sin^2(t1/2)=d1^2-(1-r)^2 >=(D-1)d1,
since 1-r<=d1-(D-1) and d1>=D-1.
Also t1<=asin(d1)<asin(2/3)<pi/4, and cos(t1/2)>9/10.
The lower bound is thus > (9/5)*sqrt(8/15)*delta^2.
Conversely, since the cross offset difference is alpha-beta,
 d2^2-d1^2 <= 2D*(alpha+gamma)*(alpha-beta)
             <= 3delta^3/v^2 < (16/5)delta^3
             < (152/125)delta^2,
smaller than that lower bound. We used alpha<=delta/v and
alpha-beta<=delta(D-1)/(D*v), by arcsine's derivative.
Thus when r>=D-d1, A provides at most two incidences in
total, because both labels cannot occupy the same angular
direction. B provides at most four.

So there are at most six q-to-ring pairs across the two labels.
Adding the possible seventh pair pq gives total <=2N+4=2n,
so at least one realized subdiameter distance is rare.

This closes the remaining one-exception tight-angle regime.
The outer tangency at intermediate scales and general #132
remain open. The replay checks contact-angle inequalities.
*/
const f=(D,t)=>Math.hypot(D-1,2*Math.sqrt(D)*Math.sin(t/2));
let samples=0,both=0;
for(let j=1;j<=240;j++){
 const beta=j/840,x=beta/2,s=Math.sin(x),c=Math.cos(x);
 const L=1/(c-Math.sqrt(3)*s),U=1/(1-2*s);
 for(let i=1;i<=40;i++){
  const D=L+(U-L)*i/40,delta=2*D*s,alpha=2*Math.asin(delta/2);
  if(delta>=19/50)continue;
  const g=2*Math.asin(Math.sqrt(Math.max(0,delta*delta-(D-1)**2))/(2*Math.sqrt(D)));
  for(const sign of [-1,1]){
   const d1=f(D,beta+sign*g),d2=f(D,alpha+sign*g);
   assert(d1<Math.sqrt(3)*delta && d2<1);
   for(let k=0;k<12;k++){
    const r=D-d1+(1-D+d1)*k/12;
    if(r>=1)continue;
    const ang=d=>Math.acos((1+r*r-d*d)/(2*r));
    assert(r>2/3&&ang(d2)-ang(d1)<alpha);
    both++;
   }
   samples++;
  }
 }
}
assert(samples>10000 && both>100000);
console.log({samples,both});
