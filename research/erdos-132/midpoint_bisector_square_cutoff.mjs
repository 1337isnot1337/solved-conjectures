/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For n>=35 the Erdős–Pach conclusion holds if the
runner-up/diameter ratio is at most 1433/2000=.7165.
The previous general cutoff for these orders was
.712 (a7308d1). The full conjecture remains open.

Full target (Erdős–Fishburn Conjecture 4): every
set of n>=5 distinct planar points determines a
positive subdiameter distance with multiplicity <=n.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

Normalize diameter to 1 and write r for runner-up.
We only need 1/sqrt(2)<r<=.7165. When the diameter
graph contains an induced two-edge matching, the
proof of a7308d1 works via a near-square model.
Its earlier normalization fixes a whole diameter
pair, making the other pair disproportionately far
from its model pins. Instead, share both the
midpoint error and the angular error. A further
gain comes from the two midpoint errors canceling
in the adjacent-pair circle intersections.

1. Put the model square center halfway between
the two diameter midpoints.

Initially take the first pair at (+/-1/2,0), the
second at m+/-v/2 with v a unit vector, v_y>0.
Let delta=r^2-1/2<.0134. The two-sided bounds
from e776719 give
  |m_x|<=delta, |m dot v|<=delta, |v_x|<=2delta.
Thus v_y>.9996, |m_y|<=delta*(1+2delta)/.9996
<1.028delta and |m|<1.44delta.
Let phi be the signed deviation of v from the
vertical direction. Then |phi|=asin(|v_x|)
<=|v_x|/v_y. Rotate the model square by phi/2,
so each actual diameter direction differs from
its model diameter direction by |phi|/2.
Each endpoint has rotational error at most
|phi|/4<.501delta. The centers of the two actual
pairs differ from the new origin by opposite
vectors of norm |m|/2. Therefore each fixed
pin has total error <1.221delta<.0164.

2. Central sites, clusters, and the optional fifth pin.

Work now in the rotated, centered model coordinates.
When all four fixed-pin distances of a site are <=r,
its four nominal distances are <.733. The constraint
on its norm t is t^2+1/4+t/sqrt(2)<.733^2, so t<.29.
This also encloses the radius-r intersection for
the four fixed pins. When there is a diameter tie
to a fixed pin, rotate by a square symmetry so that
pin is near E=(1/2,0). If both nominal vertical-pin
distances are <=.733, then for s=x+1/2 we have
  s>=-.0164,
  s+|y| <= .733^2-.9836^2+1/2 <.070.
So the error from the nominal western pin is <.089:
use the sum bound for s>=0, and
sqrt(.0164^2+.0864^2)<.089 otherwise. If a nominal
vertical-pin distance exceeds .733 the corresponding
actual distance must be 1. This gives a two-circle
intersection about adjacent fixed pins.

The midpoint of any two adjacent pins changes from
its model by <.501delta, not .0164. The translation
parts of the two errors cancel (the pins come from
opposite diameter midpoints); each remaining error
is at most .501delta. The vector w between the two
centers changes by <.0328. Its length along the
interpolation is in (.6743,.741); use
.70710<1/sqrt(2)<.708. The two-circle intersection
formula is midpoint +/- Jw*f(|w|), where J is
rotation by 90 degrees and f(l)=sqrt(l^-2-1/4).
As in a7308d1 the derivative norms are bounded by
max(f,1/(4f))<1.4 on this interval. Its total
intersection error is <.501delta+1.4*.0328<.053.
The nominal outer root is >1.4 from the opposite
fixed pin and remains impossible. Nominal inner
roots have the coordinates (+/-t,+/-t), with
t=(sqrt(7)-1)/4, for their respective orientations.

By the exact lower bound 2t>.8228, distinct
adjacent orientations would give an actual length
>.8228-.106=.7168>r and <.83+.106<1. Opposite
orientations still put the pair beyond 1, since
their nominal distance is >1.16. Thus at most one
orientation exists. In each orientation both nominal
unit ties to its fixed adjacent pins are forced by
1-.053-.0164>r. The signed circle intersection is
unique, so there is only one optional fifth pin.

3. Count at a smaller matching cross-length.

The new central radius is .29, cardinal cluster
radius .089, and fifth-pin error .053. These give
the same incidence hypotheses as a7308d1:
* All central sites are diameter isolates because
  every core norm is <.643; the central lens has
  diameter <.58<r and contains the origin inside.
* Opposite cluster pairs are diameter-tied because
  1-.178>r. Hence one side of each opposite pair
  is a singleton, and the other occupies its unit
  circle arc, with radial deviation <=.178. This
  bound holds between the extremes too by short-arc
  monotonicity of deviation from the nominal radial.
* Adjacent cluster pairs are <.708+.178<1. Their
  angle derivative of squared distance divided by
  two is within .178+.708*.178<.5 of its nominal
  value with magnitude .5. Central distance squares
  have angular second derivative divided by two at
  least .5-(.29+.089)-.5*.178>0. Thus the same
  monotone and extreme-contact counts apply.
* A fifth-to-cluster distance is either 1 (its
  nominal 1 is perturbed by at most .142), or
  below .43+.142=.572. These nonequal lengths
  do not contribute at the runner-up.
* Pick a fixed-matching cross-length e<r as in
  a7308d1: the four cross lengths cannot all be r
  above the exact square ratio, since the two
  radius-r intersections would be more than a
  unit apart. Each cross length is >.6743.
  The closer nominal horizontal and vertical
  pins of a given central site remain below e
  even throughout their clusters, since
  sqrt(.25+.29^2)+.089<.6743. Fifth-to-core,
  central-to-central and intracluster pairs do
  not realize e. The forward-cap two-contact
  lemma for boundary sites is unchanged.

With k0 cardinal sites, p=0 or 1 fifth pin, k=k0+p,
and z central interior sites, the old contact count
at r again implies k+z<=3+min(k,6+p) in the rich
case. At e the adjacent core pairs contribute <=k0,
boundary mixed pairs <=2k, interior mixed pairs
<=(4+p)z. Hence m(e)<=30 for p=0 and <=35 for p=1.
This finishes the matching branch when n>=35.

4. Assembly and unresolved case.

The existing diameter-graph classification covers
the other branches via a5fa6e0 (diameter triangle
excluded), 373a4f5 (stars), 592e003 (bare C5), and
dde6913 (double stars through .731). This proves
the announced general ratio cutoff. Beyond .7165
the above crude separation of distinct fifth-pin
orientations is the first constant to run out; it
is not a counterexample. No new smaller-order
cutoff is asserted.

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/e7767197f344c8ae6cbecec6ace9ab1956d8a934
https://github.com/1337isnot1337/solved-conjectures/commit/a7308d1f9df7a84bd22df1b509a2d88d79c9a0a0
https://github.com/1337isnot1337/solved-conjectures/commit/dde691357049bc892b88ec1e2d75cf1796ad7e79

Run: node midpoint_bisector_square_cutoff.mjs
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,R=71650n,E=1640n,q=x=>x*x;
let checks=0;const ok=b=>{assert(b);checks++;};
ok(q(R)-S/2n<1340n*M);
ok(q(99960n)<S-4n*q(1340n));
ok(102680n*M<102800n*99960n);
ok(S+q(102800n)<q(144000n));
ok(M*M<100200n*99960n);
ok(122100n*1340n<E*M);
ok(R+E<73300n);
ok(2n*q(70710n)<S&&2n*q(70800n)>S);
ok(q(29000n)+S/4n+29000n*70710n>q(73300n));
ok(q(73300n)-q(98360n)+S/2n<7000n*M);
ok(q(1640n)+q(8640n)<q(8900n));
ok(70710n-2n*E===67430n&&70800n+2n*E<74100n);
ok((4n*q(140000n)+S)*q(67430n)>4n*q(S));
ok(5n*q(74100n)<4n*S);
ok(50100n*1340n+140000n*2n*E<5300n*M);
ok(q(264560n)<7n*S&&q(266000n)>7n*S);
ok(2n*q(82280n)>q(116000n));
ok(82280n-10600n>R&&83000n+10600n<M&&116000n-10600n>M);
ok(M-5300n-E>R&&140000n-5300n-E>M);
ok(59000n+5300n<R&&64300n+29000n<M&&58000n<R);
ok(M-17800n>R&&70800n+17800n<M);
ok(17800n*M+70800n*17800n<S/2n);
ok(29000n+8900n+8900n<M/2n);
ok(M-14200n>R&&57200n<67430n);
ok(S/4n+q(29000n)<q(67430n-8900n));
ok(R>71200n&&R<73100n);
let budgets=0;
for(let p=0;p<=1;p++)for(let k0=4;k0<=12;k0++)for(let z=0;z<=5;z++){
 const k=k0+p;if(k+z>3+Math.min(k,6+p))continue;
 assert(k0+2*k+(4+p)*z<=(p?35:30));budgets++;
}
console.log({checks,budgets});
