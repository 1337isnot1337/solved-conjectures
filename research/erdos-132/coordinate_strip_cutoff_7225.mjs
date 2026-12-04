/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For every n>=35 the Erdős–Pach conclusion holds if
runner-up/diameter <=289/400=.7225. This strengthens
.7165 for orders 35 through 40 and .721 for n>=41.
No claim is made outside the ratio range.

Full target (Erdős–Fishburn Conjecture 4): every
set of n>=5 distinct planar sites determines a
positive subdiameter distance realized by at most n
pairs. https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

Normalize diameter to 1. Only 1/sqrt(2)<r<=.7225
needs treatment. As in 26c6cf7 it suffices to widen
the induced diameter matching branch, with diameter
triangles excluded by a5fa6e0. The key improvement
is not better Euclidean ball estimates; it is a
longitudinal/tangential split for the two nearby
clusters of each interior central site.

1. Near-square classifications with replacement bounds.

With delta=r^2-1/2<.02201, apply the midpoint and
angle bisection of 0a1a9bf. Its estimates give
v_y>.999, |m_y|<1.046delta, |m|<1.448delta,
and angular pin error <.501delta. Each of the
four actual pins is therefore <.027 from its
nominal pin in the recentered, rotated square.

Actual distances <=r become nominal distances
<.7495. The points with four such nominal distances
have norm <.31 by .31^2+1/4+.31/sqrt(2)>.7495^2.
Each coordinate is also bounded in absolute value
by .2495, because the distance to the farther
nominal axial pin is at least .5 plus the coordinate
magnitude. These bounds apply also to the full
r-disk intersection of the fixed pins.

For a site diameter-tied to the fixed pin near E
that is not double-tied, put s=x+1/2. The nominal
squared-distance identity of a7308d1 gives
s>=-.027 and s+|y|<=.7495^2-.973^2+.5<.1151.
Thus the site is within .145 of nominal W, by
the sum bound for s>=0, and by
sqrt(.027^2+.1421^2)<.145 otherwise. The same holds
for each symmetry. In particular, the assigned
opposite cluster is attached at distance 1 to that
particular fixed pin. This detail will be used
rather than assuming all opposite cluster pairs
are ties from their ball bounds alone.

For a double-tied site the signed intersection
midpoint error is <.501delta (translations cancel)
and the center displacement vector changes by
<.054. Its length along the interpolation lies
in (.6531,.762), so the familiar derivative bound
for the perpendicular offset is <1.45. The total
intersection error is <.090. The nominal outer
root is still impossible (>1.4 from the opposite
fixed pin in the model). The inner root is the
optional fifth pin, unique by 00524b9.
The regions are disjoint: cardinal pin norms
are .5, fifth-pin norm >.58, and its nominal
distance to every cardinal pin exceeds .4.
Use central radius .31 and the errors above.

2. Coordinate strips for cardinal clusters.

A point P in the western cluster is tied at
distance 1 to the actual fixed eastern pin.
Its x-coordinate is negative (within .145 of W).
Consequently
   P_x = E_x - sqrt(1-(P_y-E_y)^2).
Since |P_y-E_y|<.145+.027=.172 and
E_x is within .027 of .5, this gives
   -.527 < P_x < -.450,   |P_y|<.145,
using sqrt(1-.172^2)>.977. All other clusters
have the corresponding signed coordinate strip.
This also applies to the original fixed pins,
which have their matched ties by construction.

Opposite clusters are completely diameter-tied:
their primary-coordinate gap exceeds .900>r.
At least one cluster of each opposite pair is a
singleton, since two unit circles about two
distinct sites in a cluster have their intersections
more than 1 apart. In particular the anchor of any
nonsingle cluster is the fixed opposing pin, so
its perturbation from nominal is at most .027.

Any adjacent cluster pair is shorter than 1, since
its two coordinate differences are <.527+.145=.672.
For the squared-distance angular derivative divided
by two, use the difference from nominal:
  |(a-y) dot Ju - (a0-y0) dot Ju0|
  <= (.027+.145) + .708*(.027+.145) <.5.
Here a is the opposite singleton anchor, y is a
site of another adjacent cluster, and u is the
unit radial towards the first cluster site.
The radial deviation is <=.172 also between the
two sampled extremes of its short arc. The
nominal derivative has magnitude .5. The old
strict monotonicity and single r-pair bound between
adjacent clusters therefore hold throughout.
Distances from the fifth pin to cardinal clusters
are either 1 (nominal 1 with error <=.235) or
less than .422+.235=.657. For the latter nominal
bound use t=(sqrt(7)-1)/4 in (.4114,.4115) and
sqrt((.5-t)^2+t^2)<.422.

Central sites have no diameter ties (core norms
<.68, central radius .31); the core disk lens
contains zero inside and has diameter <.62.
Arc convexity from 26c6cf7 and the same contact
argument give, in the r-rich case,
  k+z<=3+min(k,6+p),
where k is total core size, z the interior
central count, and p=0 or 1 for fifth-pin presence.

3. Restore the two-short-cluster interior charge.

The sum of the four squared matching cross
distances is 2+4|m|^2: this follows by writing
the cross vectors as m +/- u/2 +/- v/2 for two
unit directions and expanding. Every matching
cross distance consequently has square >=2-3r^2.
Pick one cross-length e<r as in 0a1a9bf. Then
  e >= sqrt(2-3r^2) > .6587.
Fix a central point X. Of the two horizontal
clusters, choose the one on the same side as
X_x; similarly choose one vertical cluster
using X_y. At a zero coordinate either works.
For the chosen horizontal cluster the longitudinal
difference is <=.527 since coordinates have the
same sign and |X_x|<=.2495; the tangential one
is <=.2495+.145=.3945. Swap axes for the vertical
one. Hence all distances to the two chosen
clusters are <.6587 and neither contributes at e.
This restores the old charge of at most 4+p
mixed e-pairs per interior point (circle-circle
intersection in each of the other two clusters).

The rest is the same count: no e-pair within
the central set, within any one cardinal cluster,
or between fifth pin and cardinal clusters.
Adjacent core pairs contribute <=k-p, and the
forward-cap lemma gives <=2k boundary mixed pairs.
Thus
  m(e) <= (k-p)+2k+(4+p)z
        = 3(k+z)-p+(1+p)z <= 30+5p,
using k+z<=9+p and z<=3. This proves the n>=35
result for the induced matching. The other three
triangle-free branches are covered by 373a4f5
(stars), 592e003 (bare C5), and dde6913 (double
stars), with the diameter classification in 63976f7.

Remaining gap: the explicit slope and strip
bounds do not settle larger ratios; they also
do not address the missing orders below 35.

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/26c6cf7cb2edd35755e65d52def30355c4c22ecd
https://github.com/1337isnot1337/solved-conjectures/commit/0a1a9bf7a34f22e981310f1f2703665fa45e2788
https://github.com/1337isnot1337/solved-conjectures/commit/00524b96be43f741a9ba867a4e42d41205bef46a

Run: node coordinate_strip_cutoff_7225.mjs
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,R=72250n,d=2201n,E=2700n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(q(R)-S/2n<d*M);
ok(q(99900n)<S-4n*q(d));
ok((M+2n*d)*M<104600n*99900n);
ok(S+q(104600n)<q(144800n));
ok(M*M<100200n*99900n);
ok(122500n*d<E*M);
ok(R+E===74950n);
ok(2n*q(70710n)<S&&2n*q(70800n)>S);
ok(q(31000n)+S/4n+31000n*70710n>q(74950n));
ok(q(74950n)-q(97300n)+S/2n<11510n*M);
ok(q(2700n)+q(14210n)<q(14500n));
ok(70710n-2n*E===65310n&&70800n+2n*E===76200n);
ok((4n*q(145000n)+S)*q(65310n)>4n*q(S));
ok(5n*q(76200n)<4n*S);
ok(50100n*d+145000n*2n*E<9000n*M);
ok(140000n-9000n-E>M);
ok(59000n+9000n<R&&68000n+31000n<M&&62000n<R);
ok(q(97700n)+q(17200n)<S&&97300n+45000n<97700n+50000n);
ok(97700n-52700n===45000n&&90000n>R);
ok(2n*q(67200n)<S);
ok(17200n*M+70800n*17200n<S/2n);
ok(q(264560n)<7n*S&&q(264600n)>7n*S);
ok(q(8860n)+q(41150n)<q(42200n)&&41140n>40000n);
ok(M-23500n>R&&42200n+23500n<65870n);
ok(q(65870n)<2n*S-3n*q(R));
ok(q(52700n)+q(39450n)<q(65870n));
ok(R>72100n&&R<73100n);
let j=0;
for(let p=0;p<=1;p++)for(let k0=4;k0<=12;k0++)for(let z=0;z<=5;z++){
 const h=k0+p;if(h+z>3+Math.min(h,6+p))continue;
 assert(k0+2*h+(4+p)*z<=30+5*p);j++;
}
console.log({exactInequalities:k,incidenceBudgets:j});
