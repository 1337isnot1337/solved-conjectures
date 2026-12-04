/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For n>=41, the Erdős–Pach distance conjecture holds
whenever runner-up/diameter <=.721. For n>=36 the
same holds in the induced matching branch if there
is no double-tied fifth pin at the chosen matching.
The earlier .7165 general cutoff for n>=35 is not
improved for orders 35 through 40 by this proof.

Full target (Erdős–Fishburn Conjecture 4): every
n>=5 distinct planar sites have a positive
subdiameter distance realized by at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

Normalize diameter to 1 and put r for runner-up.
Only 1/sqrt(2)<r<=.721 is needed. We extend the
induced matching branch of 0a1a9bf. Diameter
triangles are already excluded from counterexamples
by a5fa6e0, so we work in the triangle-free case.

1. Model-square bounds for the widened range.

Set delta=r^2-1/2<.01985. The original frame of
0a1a9bf has a horizontal diameter and the other
endpoints m+/-v/2, v a unit vector with v_y>0.
The two-sided lens estimates give |m_x|<=delta,
|m dot v|<=delta and |v_x|<=2delta.
Thus v_y>.9992, |m_y|<1.041delta, |m|<1.445delta.
Share the midpoint and angular deviation as in
0a1a9bf. The rotational pin error is <.501delta,
so all four fixed-pin errors are <.0245.

A site with no diameter tie to the four pins lies
within .746 of each nominal pin, as does every
point of the intersection of the four r-disks.
Thus its norm t satisfies t^2+1/4+t/sqrt(2)
<.746^2, which implies t<.305. For a site tied
to the pin near E=(1/2,0), if both nominal
vertical-pin distances are <=.746, write s=x+1/2.
The squared-distance identity of a7308d1 gives
  s>=-.0245,
  s+|y|<=.746^2-.9755^2+1/2<.105.
Its error from the modeled western pin is <.132:
use the sum bound for s>=0, and the square root of
.0245^2+.1295^2 otherwise. If a nominal vertical
distance exceeds .746 then that pin gives a diameter
tie as well.

For such a double tie, the two signed unit-circle
intersections have the nominal midpoint error
<.501delta because their midpoint translations
cancel. Their center displacement vectors differ
by <.049 in norm and have lengths along the
interpolation in (.6581,.757). The derivative
bound for Jw*f(|w|) is max(f,1/(4f))<1.44 on this
interval (a7308d1); the resulting intersection error
is <.501delta+1.44*.049<.081. The outer nominal root
is more than 1.4 from the opposite pin and still
impossible. The inner root is the fifth pin, and
the shared-circle obstruction 00524b9 now gives
uniqueness throughout the range, without testing
separation of the approximate fifth-pin positions.

2. Contacts on arcs and the new count.

Central sites have no diameter ties: their norm is
<.305, while a core norm is <.671. Hence the central
sites lie in the full core r-disk intersection;
this lens has diameter <.610, contains 0 in its
interior, and lies in the same .305 central disk.
All opposite cardinal clusters are completely
diameter-tied (1-.264>r) and one side of each
opposite pair is a singleton. A nonsingle cluster
therefore lies on a short unit arc around its
opposite singleton. Along that arc including between
extremes the radial deviation is <=.264. Adjacent
cluster pairs are below .708+.264<1; their angular
squared-distance derivative divided by two has
nominal magnitude .5 and error at most
.264+.708*.264<.5. This keeps the same strict
monotonicity and the same count of at most one
r-pair per adjacent pair of clusters.
Distances from the fifth pin to cardinal clusters
are either 1 (nominal 1, error <.213), or <.643
(nominal <.43).

NEW CONVEXITY ARGUMENT. For any central point x
and any cluster on a unit circle about a diameter
partner a, an occupied endpoint a+u satisfies
  (x-a) dot u = (|x-a|^2+1-|x-a-u|^2)/2>0
because |x-a-u|<=r. On the short arc between the
two extreme occupied endpoints each radial
direction is a positive linear combination of
the endpoint directions (with weak positivity at
the endpoints). Thus the second derivative of
squared distance from x along the entire arc is
positive, being twice this dot product. The same
argument applies to any point in the full core
lens. It replaces the old numerical curvature
bound, which would fail with the wider radii.

Let k0 be cardinal sites, p=0 or 1 the fifth pin,
k=k0+p, and z the number of interior sites among
the central ones. As in 1ce7e5a, at most
H=min(k,6+p) core disks can be active since a
nonsingle cluster contributes only its extremes.
Each such disk has a single boundary arc or
singleton, yielding at most H surplus central
r-contacts beyond one per boundary site. There
are at most four r-pairs within the core and none
within the central set, so if r is rich then
  k+z<=3+H, in particular z<=3 and k+z<=9+p.

Choose a matching cross-length e<r as before (all
four cross lengths equal to r would force r to be
the square ratio). Its value exceeds .6581 since
the nominal length exceeds .70710 and the combined
error is at most .049. Hence no e-pairs are within
the central set, within a cardinal cluster, or
from the fifth pin to another core site.
Adjacent core pairs contribute <=k0 at e.
A core site has a diameter partner, so the old
forward-cap two-contact lemma gives <=2k
boundary mixed e-pairs. For an interior central
site its radius-e circle meets each nonsingle
cluster circle at most twice (the radii differ),
and each singleton can contribute at most once.
At most two of the four cardinal clusters are
nonsingle, plus the optional fifth pin, yielding
at most 6+p incidences per interior central site.
This replaces the old 4+p count, which relied on
two closer nominal clusters being too short.
The resulting estimate is
  m(e) <= k0+2k+(6+p)z
        = 3(k+z)-p+(3+p)z
        <= 36+5p.
This proves the claimed n>=41 cutoff (and n>=36
in the no-fifth case).

3. Assembly.

Diameter triangles are already excluded; stars are
covered by 373a4f5, bare C5 by 592e003, and double
stars through .731 by dde6913. The diameter graph
classification from 63976f7 now assembles the .721
cutoff for all n>=41. To cover orders 35 through 40
at this cutoff, the interior e-count or the joint
budget must be sharpened. Wider ratios also require
a stronger opposite-cluster criterion.

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/0a1a9bf7a34f22e981310f1f2703665fa45e2788
https://github.com/1337isnot1337/solved-conjectures/commit/a7308d1f9df7a84bd22df1b509a2d88d79c9a0a0
https://github.com/1337isnot1337/solved-conjectures/commit/00524b96be43f741a9ba867a4e42d41205bef46a

Run: node convex_unit_arc_cutoff_721.mjs
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,R=72100n,d=1985n,E=2450n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(q(R)-S/2n<d*M);
ok(q(99920n)<S-4n*q(d));
ok((M+2n*d)*M<104100n*99920n);
ok(S+q(104100n)<q(144500n));
ok(M*M<100200n*99920n);
ok(122350n*d<E*M);
ok(R+E<74600n);
ok(2n*q(70710n)<S&&2n*q(70800n)>S);
ok(q(30500n)+S/4n+30500n*70710n>q(74600n));
ok(q(74600n)-q(97550n)+S/2n<10500n*M);
ok(q(2450n)+q(12950n)<q(13200n));
ok(70710n-2n*E===65810n&&70800n+2n*E===75700n);
ok((4n*q(144000n)+S)*q(65810n)>4n*q(S));
ok(5n*q(75700n)<4n*S);
ok(50100n*d+144000n*2n*E<8100n*M);
ok(140000n-8100n-E>M);
ok(30500n+67100n<M&&67100n<R&&61000n<R);
ok(M-26400n>R&&70800n+26400n<M);
ok(26400n*M+70800n*26400n<S/2n);
ok(M-21300n>R&&64300n<65810n);
ok(R>71650n&&R<73100n);
let j=0;
for(let p=0;p<=1;p++)for(let k0=4;k0<=12;k0++)for(let z=0;z<=5;z++){
 const h=k0+p;if(h+z>3+Math.min(h,6+p))continue;
 assert(k0+2*h+(6+p)*z<=36+5*p);j++;
}
console.log({exactInequalities:k,incidenceBudgets:j});
