/*
Erdős dot 2 | #132 | PARTIAL: nonclique three-vertex covers
with no runner-up side. All orders and diameter ratios.
Source: https://doi.org/10.1016/0166-218X(94)00046-G, Conjecture 4
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138
Companion: 174d84b (one short, one runner-up, one diameter).

Normalize the two largest lengths to 1,D. Let K={A,B,C} cover
their graph, let Q be its independent remainder, and assume
that no K side equals 1 and at least one K side is <1.
Then the multiplicity of 1 is <=n.

Proof. For a pair of anchors let its slot count be the number
of sites in Q at unit distance from both. For q with k unit
neighbors in K, k-1<=binom(k,2), also when k=0. Since K has no
unit edge, if the slot counts sum to at most 3, then
m(1)=sum_q k <= |Q|+3 = n. Each anchor pair of length s>0
has at most two unit intersections; if s<=sqrt(3), the
distance sqrt(4-s^2) between those intersections is >=1, so
only one can lie in Q. Thus D<=sqrt(3), as well as the case
with all sides short, is immediate.

Let D>sqrt(3). First suppose AC is the sole diameter anchor
side. It would take both AC double tips and at least one BC
double tip to exceed three slots. If D>=2 there cannot be
two AC tips (in fact AC<2 by the two short sides). Otherwise
put eta=acos(D/2), b=BC and phi=angle ACB. By the cosine law,
cos(phi)=(D^2+b^2-AB^2)/(2Db)>D/2: subtract D^2*b from the
numerator, and use (1-b)*(D^2-1-b)>0 and AB<1. Thus phi<eta.
The two AC tips lie at bearings +/-eta relative to CA on
the unit circle about C. Any BC tip has angular gap
acos(b/2)>60 degrees from CB, hence gap >60-eta from CA.
It cannot be within 1 of both AC tips: the intersection of
the two open 60-degree bearing intervals on that unit
circle is precisely the interval of radius 60-eta about CA.
This rules out four slots.

Finally suppose AB=AC=D and BC=b<1. By symmetry it suffices
to show at most one AB double in Q. If D>=2, this is
immediate. Else write eta=acos(D/2)<30 degrees and
gamma=angle BAC=2asin(b/(2D))>0. The AB double tip on the
opposite side of AB from C has bearing -eta relative to AB.
Its angle from AC is gamma+eta>eta, so it is farther than
1 from C. To be valid it would need to be at distance D
from C, requiring gamma+eta=acos(1/(2D)). But
gamma<2asin(1/(2D)) and eta<30, while acos(1/(2D))>70
because 1/(2D)<1/(2sqrt(3))<cos(70 degrees).
For an exact simpler separator, put delta=asin(1/(2D)).
Then delta<20 degrees: sin(20)>1/(2sqrt(3)) follows from
sin(20)>sin(18)=(sqrt(5)-1)/4>1/(2sqrt(3)).
Thus gamma+eta<2delta+30<70<90-delta.
The opposite-side tip is impossible. Each D pair and the
short pair therefore have at most one slot, proving the
bound. All-D anchor triangles were already covered by the
split theorem, not needed in the present statement.

In particular the only nonclique three-cover branch still
not settled in this sequence has exactly one unit anchor
side, two short anchor sides, and a diametral AB double
tip to the third anchor. The full conjecture stays open.
*/
import assert from "node:assert/strict";
let checked=0;
for(let i=1;i<1000;i++){
  const D=Math.sqrt(3)+i*(2-Math.sqrt(3))/1000,eta=Math.acos(D/2);
  const delta=Math.asin(1/(2*D));
  assert(eta+2*delta<Math.PI/2-delta);
  for(let j=1;j<100;j++){
    const b=j/100;
    const phiCos=(D*D+b*b-1)/(2*D*b);
    if(phiCos>1)continue;
    assert(phiCos>D/2);
    assert(Math.acos(b/2)-Math.acos(phiCos)>Math.PI/3-eta);
    checked++;
  }
}
console.log({checked});
