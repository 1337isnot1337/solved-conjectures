/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For n>=41, Erdős–Pach holds when runner-up/diameter
<=.731. For n=35 through 40 the previous proved
cutoff .7265 remains. This is not a full resolution.

Full target (Erdős–Fishburn Conjecture 4): every
n>=5 distinct planar sites have a positive
subdiameter distance realized by at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

Normalize diameter to 1 and write r for runner-up.
We extend the induced diameter matching case, with
diameter triangles excluded as in a5fa6e0. The other
diameter-graph branches were already covered through
this cutoff, including double stars (dde6913).

1. A tighter cluster bound using the exact pin tie.

Set delta=r^2-.5<.03437 and use the bisected square
of 0a1a9bf. As in that estimate, v_y>.9976,
|m_y|<1.072delta and |m|<1.468delta. Angular pin
errors are <.502delta and total fixed-pin errors
<.0425. The four model .7735-disks contain all
central points and the fixed-pin r-lens; their
intersection has norm <.34 by the usual
t^2+.25+t/sqrt(2) bound.

For a single diameter tie to the fixed eastern pin
E, the opposite cluster argument gives s=x+1/2
and s+|y|<=.7735^2-.9575^2+.5<.1815.
But the exact unit tie gives
  s>=-.0425+(max(0,|y|-.0425))^2/2:
use x=E_x-sqrt(1-(y-E_y)^2) when on the western
branch, and the same lower bound holds on the
other branch since x>=E_x there. If |y|>=.21
the lower bound on s+|y| would exceed .1815.
Thus |y|<.21 and the point is within .215 of
W, using either the positive sum bound for s>=0
or sqrt(.0425^2+.21^2) otherwise. In particular
x is negative so it indeed lies on the western
branch. The exact tie and |y-E_y|<.2525 now give
  -.5425 < x < -.42,   |y|<.21.
The same descriptions hold in every square sector.

A double tie has adjacent circle centers, with
midpoint shift <.502delta and vector displacement
change <.085. The derivative bound is <1.53 when
the interpolated length is in (.6221,.793), so the
inner-root position error is <.148. The outer
root is impossible, and the fifth pin is unique
by the shared-circle lemma 00524b9. The signed
norm estimate of 8c34124 yields norm <.632:
h<.950 by the fixed cross-length bound, a>.353,
|n-n0|<2*.085/.7071<.241, and the midpoint shift
is <.0173, so sqrt(.597^2+.354*.950*.241^2)+.0173
<.632. Core norms are <.632 (cardinal
norms are less than .582 from the strips), so
central sites with norm <.34 have no diameter
ties. The full core r-lens contains the origin
in its interior.

2. Exact diameter comparisons by replacing
a cluster point with its fixed pin.

Opposite clusters are entirely diameter-tied
since their primary-coordinate gap exceeds .84.
On each opposite axis one cluster is singleton;
it is the appropriate fixed pin, as before.
An adjacent-site pair is below 1: replace one
of them by its same-cluster fixed pin, which
changes distance by <.215+.0425=.2575. The
remaining site is at most r from that fixed
pin, because every cardinal-class site has
only its one designated fixed-pin diameter tie.
This also applies to the four original pins.
Thus adjacent distance <r+.2575<1.
Their monotonicity is unchanged, since the
singleton anchor has error .0425 and the
derivative error is bounded by
(.0425+.215)*(1+.708)<.5.

The fifth pin's ties to its two far fixed pins
extend to their whole clusters: the replacement
argument in the opposite direction gives a
distance >1-.2575>r, forcing equality to 1.
Both such clusters are singletons, since each
is tied both to its opposing pin and to the
fifth pin, whose two unit circles intersect
in points more than 1 apart (their center
distance is positive and at most 1).

The fifth pin may now have runner-up pairs to
either of its two near clusters, but at most one
per near cluster at any fixed length. Each such
cluster shares a fixed diameter anchor with the
fifth pin and lies on its unit circle. In the
W example its short arc is on the left side of
the anchor and has |y|<.21 throughout, by
monotonicity of y on that semicircle. The fifth
pin has y>.4114-.148>.21 in this orientation.
It and its antipode are both outside the short
arc (the antipode is on the right side of the
anchor, since the fifth pin is to its left).
Thus distance from the fifth pin is strictly
monotone along the occupied short arc. The
other near cluster follows by square symmetry.

3. The central lens has smaller diameter than
its bounding disk suggests.

If X,Y lie in the four fixed-pin lens, translate
each of the two constituent diameter-pair lenses
to its own center. Each is convex and centrally
symmetric, so w=(X-Y)/2 belongs to both centered
lenses. With u,v the actual unit diameter
directions this gives
  |w|^2 + max(|w dot u|,|w dot v|) <= r^2-1/4.
The maximum is at least
  |w|*sqrt((1-|u dot v|)/2) > .68*|w| for w!=0.
Indeed the sum of the squared projections is
at least (1-|u dot v|)*|w|^2 by the two eigenvalues
of uu^T+vv^T, and |u dot v|<=2delta. Hence
|w|<.295 since .295^2+.68*.295>.731^2-1/4.
The core lens therefore has diameter <.590,
not merely twice the older central radius.

4. Revised incidence counts.

Every adjacent length e is a cross-length of
an induced diameter matching, hence e^2>=2-3r^2
and e>.6300. It cannot occur between central
sites (lens diameter <.590) or inside a cardinal
cluster (diameter <.430). Fifth-to-core
contribution at e is at most 2, and boundary
mixed contribution at most 2k, with k core sites.
Let p=0 or 1 indicate the fifth pin and z count
interior central sites. Arc convexity and the
same r-disk boundary charge as in 26c6cf7 give
in the r-rich case
  k+z<=3+2p+min(k,6+p)
because there are at most 4+2p core r-pairs.
So z<=3+2p and k+z<=9+3p.

There is at least one adjacent length below r:
if all four chosen fixed cross distances equal r,
the radius-r circle intersections force r to be
exactly the square ratio. If at least two
distinct such e exist, average the interior
contacts as in 76efc3a. With e chosen to have
at most floor(k*z/2) interior contacts,
  m(e) <= 3k-p+2p+floor(k*z/2) <= 41.
The last inequality is a six-value check in z
when p=1, and four values when p=0.

If only one e exists, the two-label monotone
matrix argument of 76efc3a gives at most five
cardinal sites, with at most one extra site
beyond the four fixed pins. At most four
adjacent core e-pairs remain by monotonicity.
Both near fixed pins are at distance from the
fifth below .422+.148+.0425<.6300. Thus the
only possible fifth-to-core pair at either e
or r is with the one extra cardinal site.
If it is at r, z<=4 and there is no fifth
e-pair, so m(e)<=4+12+6*4=40.
Otherwise z<=3 and m(e)<=5+12+6*3=35.
This proves the n>=41 bound. Closing 35 through
40 at this ratio requires a sharper joint
budget on fifth-pin runner-up and central
interior contacts.

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/8c341247d0a8ee88d53bd4d2263fd39bc283ce13
https://github.com/1337isnot1337/solved-conjectures/commit/76efc3a5b8cde27ca41e9637c9fa363f12d3adb4
https://github.com/1337isnot1337/solved-conjectures/commit/00524b96be43f741a9ba867a4e42d41205bef46a

Run: node symmetric_difference_cutoff_731.mjs
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,R=73100n,D=3437n,E=4250n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(q(R)-S/2n<D*M&&q(99760n)<S-4n*q(D));
ok((M+2n*D)*M<107200n*99760n);
ok(S+q(107200n)<q(146800n)&&M*M<100400n*99760n);
ok(123600n*D<E*M);
ok(R+E===77350n&&q(34000n)+S/4n+34000n*70710n>q(77350n));
ok(2n*q(70710n)<S&&2n*q(70800n)>S);
ok(q(77350n)-q(95750n)+S/2n<18150n*M);
ok(2n*16750n*M+q(16750n)>2n*18150n*M);
ok(q(E)+q(21000n)<q(21500n)&&q(96250n)+q(25250n)<S);
ok(70710n-2n*E===62210n&&70800n+2n*E===79300n);
ok((4n*q(153000n)+S)*q(62210n)>4n*q(S)&&5n*q(79300n)<4n*S);
ok(50200n*D+153000n*2n*E<14800n*M&&50200n*D<1730n*M);
ok(140000n-14800n-E>M);
ok(8n*q(35300n)<S&&8n*q(35400n)>S);
ok(4n*q(95000n)>2n*S+3n*q(R)&&4n*E*M<24100n*70710n);
ok(q(59700n)*S+35400n*95000n*q(24100n)<q(61470n)*S);
ok(q(54250n)+q(21000n)<q(58200n)&&63200n+34000n<M&&63200n<R);
ok(84000n>R&&R+25750n<M&&25750n*(M+70800n)<S/2n);
ok(41140n-14800n>21000n&&42200n+14800n+E<63000n);
ok(2n*q(68000n)<(M-2n*D)*M);
ok(q(29500n)+68000n*29500n>q(R)-S/4n);
ok(q(63000n)<2n*S-3n*q(R)&&59000n<63000n&&43000n<63000n);
let j=0;
for(let p=0;p<=1;p++)for(let z=0;z<=3+2*p;z++){
 const h=9+3*p-z;
 assert(3*h+p+Math.floor(h*z/2)<=41);j++;
}
ok(4n+12n+6n*4n===40n&&5n+12n+6n*3n===35n);
console.log({exactInequalities:k,incidenceBudgets:j});
