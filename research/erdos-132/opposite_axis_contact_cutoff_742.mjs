/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For all n>=35 and runner-up/diameter <=.742, the Erdős–Pach
conclusion holds. The earlier .742 result required n>=54.
Full target (Erdős–Fishburn Conj. 4): every n>=5 distinct
planar sites determine a positive subdiameter distance
realized by at most n unordered pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
The unrestricted conjecture is not settled.

Use 97495bc for r<=.7417 and normalize diameter to 1.
In the remaining band .7417<r<=.742, 29c1293 settles the
nonmatching branches and supplies the full cardinal/fifth
cluster geometry for an induced matching. In particular
opposite clusters are completely diameter-tied, adjacent
distances are strict monotone in each angular argument, the
central r-lens has diameter <.622, singly tied sites have
|t|<.206 in their supporting unit-circle frame, and each
near fixed fifth chord is <.543.

It suffices to improve the contact budget for an available
witness e in [.60570,r) having no central-central, same-
cluster, or fixed-near fifth occurrence. This holds for
every long adjacent witness .622<e<r. If no long adjacent
witness exists, the combinatorial part of 29c1293 still
forces the symmetric scaffold; that proof does not require
n>=54, which was used only to handle the long case.
Its only short cross e=1/r-r exceeds .60570 on the band.
If a reflected extra or lateral fifth is present, section 2
of 0dbee15 deletes one of the two caps, so the same budget
will apply at that e. All other short-scaffold cases are
already solved by the paired-cap forest count of 0dbee15
without an order restriction.

1. NEW: the fifth contributes no runner-up pair to near
cardinal sites, not merely to near fixed pins.

The near cluster and F lie on a common unit circle about
the opposing fixed anchor. The angle between F and the
near fixed pin is below 2 asin(.543/2), and the swing
from the near fixed pin to any point of its cluster is
below asin(.206) in the genuine west semicircle frame.
Thus every near fifth chord is less than
  2 sin(asin(.543/2)+asin(.206)/2)
   < .543*.99463+2*.96244*.10356 < .7417 < r.
The addition formula is evaluated at the upper angle
(not by assuming cosine increases with its argument).
This proves f=0 for the r-rich budget in this entire
geometric band.

2. NEW: at most two central-to-core e-contacts per axis.

Suppose a central site X were at distance e from a point
on each side of an opposite cluster pair. These two sites
form a diameter, and with any opposite pair on the other
axis form an induced diameter matching. Reapply the actual
coordinate bounds of 29c1293 in the frame of this new
matching, with the first diameter at (+/-.5,0). Since X
is e from both ends, X=(0,+/-sqrt(e^2-.25)). The other
diameter has one endpoint at y>.44663 and one at
y<-.44663 by the same two-lens bounds. The endpoint in
the opposite half-plane has vertical separation from X
larger than .44663+.341>r, which contradicts the fact that
X is in every core r-disk. This uses e>=.60570 and is valid
even for a short witness whose central occurrences were
excluded by cap deletion.

So on each opposite axis, X's e-neighbors are on only
one side. If that cluster is singleton it contributes
at most one. Otherwise it lies on the unit circle about
the opposing fixed anchor and meets X's e-circle in at
most two points, since e<1. Thus there are at most four
core e-contacts without a fifth pin and at most five with it.

3. NEW: one five-contact site at most in the critical budget.
If each near cluster of a fifth pin has size exactly two,
a central site with five core e-contacts must use both
members of both near clusters, plus the fifth. In fact
each far cluster is singleton and the opposite-side
exclusion from section 2 applies. The perpendicular
bisectors of the two near chords are distinct: one contains
the fixed singleton opposite the first near cluster,
but that site has distinct adjacent distances to the two
sites of the second near cluster by strict angular
monotonicity. The two bisectors can therefore meet at
most once. In particular, among three central interior
sites, total contacts are at most 5+4+4=13, not 15.

4. Final budget and assembly.
If r is not rich, it is already the witness. Otherwise
let k and z be core size and central interior count.
Without a fifth, k+z<=9 and z<=3 from the four adjacent
r-contacts and <=6 active core disks. At e, core
adjacent contributes <=k, mixed boundary <=2k by
the forward-cap lemma, and mixed interior <=4z by
section 2. The total <=3k+4z<=30.

With the fifth, let a,b be sizes of its near clusters,
k=a+b+3, u=number of nonsingle near clusters, and
H=3+min(a,2)+min(b,2). If j<=4 adjacent core r-pairs,
r richness and f=0 give z<=H+j-k-1. In particular k<=10.
The core e-edges number at most 3+min(a,b)+u by the
monotone matrices and near arcs, with no fixed-near
fifth occurrence by the witness assumption. Add at
most 2k mixed boundary edges and 5z mixed interior.
The exact budget has maximum 36, only at a=b=2,
j=4, z=3. Replace 5z by 13 in that one tuple by
section 3 to get 34. Every other tuple is <=35.
This repairs the safe-witness count for all n>=35.
The short scaffold's obstructed-cap cases use that
same count; its unobstructed cases use the already
proved paired-cap forest bound. This gives the
unconditional .742 cutoff for n>=35.

Run: node opposite_axis_contact_cutoff_742.mjs
Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/97495bceb7ebee7aa101d6cc07be12c6fcbe8521
https://github.com/1337isnot1337/solved-conjectures/commit/29c12939808585630cb7631c852379a3cacb612f
https://github.com/1337isnot1337/solved-conjectures/commit/0dbee15b65e76cb6cc95592b48398159c8b51961
*/
import assert from "node:assert/strict";
const M=1000000000n,S=M*M,q=x=>x*x;
let scalar=0;const ok=b=>{assert(b);scalar++;};
ok(q(962440000n)>S-q(271500000n));
const cbTarget=2n*q(994630000n)-S,sbTarget=S-2n*q(103560000n);
ok(cbTarget>0n && q(cbTarget)>(S-q(206000000n))*S);
ok(sbTarget>0n && q(sbTarget)<(S-q(206000000n))*S);
ok(543000000n*994630000n+2n*962440000n*103560000n<741700000n*M);
ok(q(605700000n)-S/4n>q(341000000n) && 446630000n+341000000n>742000000n);
ok(S-q(742000000n)>605700000n*742000000n);
let budgets=0,maximum=0,revised=0,critical=0;
for(let a=1;a<=6;a++)for(let b=1;a+b<=7;b++){
 const k=a+b+3,u=Number(a>1)+Number(b>1),H=3+Math.min(a,2)+Math.min(b,2);
 for(let j=0;j<=4;j++)for(let z=0;z<=H+j-k-1;z++){
   const bound=3+Math.min(a,b)+u+2*k+5*z;
   assert(bound<=36); maximum=Math.max(maximum,bound); budgets++;
   if(bound===36){
     assert(a===2&&b===2&&j===4&&z===3);
     critical++; revised=Math.max(revised,bound-2);
   }else{assert(bound<=35);revised=Math.max(revised,bound);}
 }
}
assert(maximum===36&&critical===1&&revised===34);
console.log({scalar,budgets,maximum,revised,critical});
