/*
Erdős dot 2 | #132 | PARTIAL REDUCTION | 2026-12-03
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
https://doi.org/10.1016/0166-218X(94)00046-G

Erdős–Pach distance conjecture (Erdős–Fishburn, Conjecture 4):
every n>=5 distinct planar sites have a positive
subdiameter distance occurring at most n times.
Normalize the runner-up length to 1; let D denote
diameter and phi the golden ratio.

THEOREM. For sqrt(2)<D<phi, any unit five-cycle with at
least two diameter chords has exactly two, and those
chords meet at a vertex E. Up to isometry the cycle is
A,P,E,Q,B,A, where
  A=(-1/2,0), B=(1/2,0), E=(0,T), T=sqrt(D^2-1/4),
  P=(a,b), Q=(-a,b),
  a=cos(p-alpha)-1/2, b=sin(p-alpha),
  p=acos(1/(2D)), alpha=acos(D/2).
If, in a counterexample to #132, such a cycle is present,
then either another site has a diameter pair to one of
A,B,E, or the configuration contains the unit triangle
A,B,(0,sqrt(3)/2). In particular, in the triangle-free
neighborhood from 4cdc482, there is necessarily a diameter
attachment to this three-pin core. Cycles with fewer
than two diameter chords and general attachments are not
settled by this note. The exact golden-ratio equality
for #132 was handled separately in the tracking issue.

1. Given a unit five-cycle, write e_i for consecutive
directed unit vectors; sum_i e_i=0. A 2-step chord with
length D forces a signed turn of magnitude beta=2*alpha.
If two consecutive turns of that magnitude have opposite
sign, the three vectors with first and third identical
have resultant squared length 5+4*cos(beta)=1+2D^2>D^2,
impossible (their endpoints are sites). For equal signs,
the three-vector resultant has length 1+2*cos(beta)=D^2-1.
By closure, this would be the distance of the opposite
chord across the remaining two vectors. But 1<D^2-1<D
on our interval, a forbidden gap. Thus diameter chords
cannot correspond to consecutive turn indices. Any
three indices on a 5-cycle include consecutive ones,
so there are exactly two diameter chords.

2. Arrange the two nonconsecutive turns in the blocks
(e0,e1) and (e2,e3). Their summed vectors of length D
add up to -e4 and have directions +p and -p about -e4.
By reversing the cycle or reflecting we may take the
first direction to be +p. Each block consists of the
two unit directions deviating by +-alpha from its
sum; there are four ways to order the blocks internally.
Set e4=(-1,0), A=(-1/2,0), B=(1/2,0).
If e0 uses p+alpha, or e3 uses -p-alpha, the chord
across it and e4 has length 2*sin((p+alpha)/2)>D.
Indeed p+3*alpha=180° at phi and its derivative is
1/(D*sqrt(4D^2-1))-3/sqrt(4-D^2)<0 above sqrt(2).
The only admissible order is therefore
  (p-alpha, p+alpha, -p-alpha, -p+alpha, 180°).
Summing gives exactly the claimed coordinates. The
remaining diagonals have lengths 2*sin((p-alpha)/2)
(twice) and 2*abs(cos(p+alpha)) (once), all strictly
below 1: 0<p-alpha<36°, 90°<p+alpha<117°.
This shape is realized for every D in the given interval,
so the mere presence of two diameter chords cannot
by itself yield a contradiction.

3. Suppose all other sites are within 1 of each of
A,B,E. Then all sites except those three are in the cap
K of their three unit disks, including P,Q. The top
point is W=(0,h), h=sqrt(3)/2, and y>=T-1>.322. For y
in that interval below h, the horizontal magnitude is
bounded above by
 min(sqrt(1-y^2)-1/2, sqrt(1-(T-y)^2)).
The first term decreases with y and the second increases;
they meet at (a,b)=P by the displayed coordinates
(AP=EP=1), so |x|<=a. The angle p-alpha increases in D,
giving a<=a(sqrt(2))=(sqrt(7)-1)/4<.412.
Therefore cap diameter <=sqrt(.824^2+.545^2)<1.
No unit edges occur inside the cap. The only cap
points with two anchor-unit neighbors are P,Q and W:
for A,E the other circle intersection has A-centered
direction p+alpha>90°, so x< -1/2; reflect for B,E.
For A,B their lower unit-circle intersection is below
T-1. All three candidate double sites lie in K, since
for W we have T-h<1, and for P,Q the preceding
diagonal computation bounds the third distance by 1.
No triple contact occurs: W has E-distance <1 and
P,Q have third distance <1.

The count of unit pairs is at most 1+(n-3)+2+[W present],
from the unit pair AB, cap sites, and double contacts.
Thus the unit label is rare unless W is present, in
which case A,B,W is a unit triangle. If an outside site
fails the cap assumption, the gap to the runner-up means
it is necessarily at D from one of the three anchors.

Repository status: current main/research policies, shared
issue #1138 and related issue/PR searches; indexed live
catalogue and forum (direct opens limited), Erdős–Fishburn
source and Clemen–Dumitrescu–Liu arXiv:2505.04283v5. No
claim or publication. This is a reduction for the full
conjecture, not a solution to a standalone variant.
*/
import assert from "node:assert/strict";
const M=10000n,sq=x=>x*x;
assert(sq(13220n)<7n*sq(M)/4n);
assert(sq(26468n)>7n*sq(M)&&26468n<4n*4120n+M);
assert(sq(8670n)>3n*sq(M)/4n&&8670n-3220n===5450n);
assert(sq(8240n)+sq(5450n)<sq(M));
assert(sq(16190n)-sq(M)/4n<sq(15399n)&&15399n<18660n);
let fixtures=0;
for(let i=1;i<=20000;i++){
 const phi=(1+Math.sqrt(5))/2;
 const D=Math.SQRT2+(phi-Math.SQRT2)*i/20001;
 const p=Math.acos(1/(2*D)),q=Math.acos(D/2);
 for(const s of [-1,1])for(const t of [-1,1]){
   const e=[p+s*q,p-s*q,-p+t*q,-p-t*q,Math.PI];
   const chords=e.map((x,j)=>Math.abs(2*Math.cos((x-e[(j+1)%5])/2)));
   assert(Math.abs(chords[0]-D)<1e-12&&Math.abs(chords[2]-D)<1e-12);
   if(s===-1&&t===-1)assert([1,3,4].every(j=>chords[j]<1));
   else assert(chords.some(x=>x>D+1e-12));
   fixtures++;
 }
 const T=Math.sqrt(D*D-1/4),a=Math.cos(p-q)-1/2,b=Math.sin(p-q);
 assert(a<.412&&a>0&&Math.hypot(a+.5,b)>1-1e-12);
 assert(Math.abs(Math.hypot(a,b-T)-1)<1e-12);
}
console.log({exactScalarChecks:5,numericalOrientationFixtures:fixtures});
