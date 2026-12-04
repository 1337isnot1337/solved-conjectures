/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For n>=35, the Erdős–Pach conclusion holds when runner-up /
diameter <=.735 (previously .731). The full conjecture says every
n>=5 distinct planar sites determine a positive subdiameter
distance realized by at most n pairs (Erdős–Fishburn Conjecture 4).
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
This is not an unrestricted resolution.

Normalize diameter to 1, write r for runner-up, and assume
.731<r<=.735. By a5fa6e0, 63976f7, 373a4f5, 592e003 and
6e83d59 it suffices to handle a triangle-free diameter graph
with an induced diameter matching. Use coordinates E=(.5,0),
W=(-.5,0), N=m+v/2, S=m-v/2 with |v|=1, v_y>0. Write
delta=r^2-.5. The matching inequalities from e7767197 give
|m_x|,|m dot v|<=delta and |v_x|<=2delta. Thus v_y>.9967,
|m_y|<1.085delta<.0437, |m|<1.476delta. These bounds apply
after choosing either matching pair as the horizontal axis.

1. Use actual matched axes for single ties. Include the four
fixed pins in their obvious cardinal clusters. For any point P
unit-tied only to E among the fixed pins, write P=(-.5+s,t).
Then s>=0. The lens of N,S gives |P-m|<=sqrt(r^2-.25)<.539.
Hence x_P<.580 and |t|<.583, ruling out the right-hand branch
x_P>=.5 of E's unit circle (which would force |t|>.99).
In particular |x_P|<=.5 and s=1-sqrt(1-t^2)>=t^2/2.
The SAME lens gives
  |P-m|^2+|(P-m) dot v|<=r^2-.25.
Here |P-m|^2>=.25+s-delta-2|t|*1.085delta and
|(P-m) dot v|>=v_y|t|-2delta. Thus
  t^2/2 + (v_y-2*1.085delta)|t| <= 4delta.
It follows |t|<.163, s<.014 and |P-W|<.164. Rotate independently
to apply the estimate to each cluster and its supporting circle.

Opposite clusters are completely diameter-tied: their actual
matched-axis separation is >1-2*.014>r. One of each pair is
singleton, since two distinct unit-circle centers of separation
at most 1 have their intersections >1 apart. Adjacent clusters
are NOT diameter-tied: if Q is in a cluster adjacent to P's,
its coordinates relative to EW satisfy |Q_x|<=delta and
|Q_y|<.539 (it is in both r-disks of E,W). Therefore
  |P-Q|^2-|W-Q|^2=s(1-2Q_x)-2t Q_y
     <.014*(1+.081)+2*.163*.539 < 1-.735^2.
As |W-Q|<=r, the result follows. This also covers fixed pins.

2. Double ties. Each possible choice involves adjacent pins.
Consider ties to E,S, with S=(x,-j); reflection gives the other
root choices. The above matching bounds give |x|<.081,
.454<j<.539. With f(l)=sqrt(l^(-2)-1/4), l=|E-S|<=r,
the signed unit intersections have x-coordinate
 (x+.5)/2 +/- j*f(l). The plus root has x>.5, impossible.
For ties to W,S the reflected outer root is likewise impossible.

Two adjacent orientations (E,S and W,S) yield distinct inner
roots with horizontal separation at least
  j*(f(|E-S|)+f(|W-S|))-.5
     >= 2j*sqrt(1/(j^2+.25+x^2)-.25)-.5.
This is Jensen's inequality: g(u)=sqrt(1/u-1/4) is convex
for u<=1 by differentiating twice. Replace x^2 by .081^2.
The resulting positive square-root term increases with j:
in y=j^2, the squared half-term is y/(y+B)-y/4,
B=.25+.081^2, with derivative B/(y+B)^2-1/4>0 on the
stated range. Evaluation at .454 gives separation >.735.
Those roots would have to be diameter neighbors, making
a diameter triangle with S. Opposite orientations would
create the forbidden even diameter cycle from 00524b9.
Thus there is at most one double-tied point F.

If F is unit from W and P is a point near W in W's cardinal
cluster, then P's fixed anchor is E. The difference formula
from section 1 still applies. Since F_x<=.5 by |F-W|=1 and
|F_y|<=1, it gives |F-P|^2>1-2*.163>.735^2. Hence F
is unit-tied to each member of the cluster. This works for
both far clusters, which must then be singletons: each
member has TWO distinct fixed unit centers (F and the
opposing single-tie anchor), whose unit-circle intersections
are >1 apart.

In the E,S orientation, the inner F has
 F_y=-j/2+(.5-x)*f(l)>-.539/2+.419*1.26>.163
and F_x<.5. Thus F and its antipode are both outside the
arc of the near W cluster. Its distance to W-cluster members
is strictly monotone, decreasing as t increases. The same
holds in the rotated/reflected frame for the other near
cluster. The near FIXED pin chord |F-W| has angle
 alpha-gamma, alpha=acos(l/2), gamma=atan(j/(.5-x)).
This angle is positive since alpha>pi/3>gamma.
Every matching cross length exceeds .615 by the sum of
the four squared crosses (=2+4|m|^2), so the angle is at
most acos(.3075)-atan(.454/.581). The cosine of this last
angle exceeds .3075*.787+.951*.615, implying |F-W|<.59.
This applies to both near fixed pins.

3. Center and contacts. In the bisected square frame
(midpoint m/2, equal angular errors), each fixed-pin error
is <.051: rotational part <.504delta and translation
<.738delta. Every zero-tied point, and the four r-disk
lens, have norm <.353 in this frame by
 |X|^2+.25+|X|/sqrt(2)<(.735+.051)^2.
Each cardinal site has norm <.573: |P|^2=.25+s in the
relevant matched frame, and the bisected center is at distance <.030
from the center of either matched pair.
For the inner root F use the midpoint of its two anchors:
the nominal midpoint is -a n0, a=1/(2sqrt(2)), where n0
points inward normal to the nominal center displacement.
The midpoint error is <.0203 because the opposite
translations cancel. The actual offset is h n, where
h=sqrt(1-l^2/4)<.952, |h-a|<.600 and |n-n0|<.289
(the displacement perturbation is <.102 versus nominal
length .7071+; use twice relative perturbation).
Thus |F|<=sqrt((h-a)^2+a*h*|n-n0|^2)+.0203<.644.
Consequently all central sites are diameter isolates and
all lie in the full core r-disk lens, with 0 in its interior.

For adjacent cluster distances, the short unit arcs differ
in position from their nominal cardinal pins by at most .215, including
between extremes (the chord to the fixed pin is bounded
on the whole arc). As in 26c6cf7 the squared-distance
angular derivative divided by two has error at most
(.051+.215)*(1+.708)<.5 against nominal magnitude .5.
This gives strict monotonicity in both index directions,
and at most one adjacent r-pair per cluster pair.
That note's exact endpoint dot-product argument for convex
distance on the occupied arc still applies, so only extreme
sites of nonsingle clusters contribute active lens disks.
The boundary and forward-cap lemmas of 1ce7e5a give at most
one surplus r-contact per active disk and at most twice
the core size in mixed boundary contacts at each e<r.

Every adjacent length e is a cross of an induced diameter
matching, by opposite completeness and adjacent non-ties.
Thus e>.615 by the four-square sum. Neither intracluster
(chord diameter <.328) nor central-central pairs are at e:
the centered half-difference w in the four-pin lens obeys
 |w|^2 + sqrt((1-|v_x|)/2)*|w| <= r^2-.25
by 999dec4, so |w|<.301. In particular no central pair
is at r either. There is a cross length below r: if
all four fixed crosses were r, their two circle
intersections at separation 1 would force r=1/sqrt(2).

4. Counts; a sharper single-witness sign. All hypotheses
of section 1 of 577c5e6 now apply, with .615 in place of
.6300; if there are two or more distinct adjacent
lengths below r that count gives m(e)<=34 (no-fifth
case <=28). If there is only one such length e, the
two-label monotone matrix argument leaves at most one
extra cardinal site. With no fifth or no extra site,
the old incidence budget already gives <=35.
Otherwise take W1=P for the extra site in the near
W cluster, with W0=W. Its distances and W's distances to
N and S are swapped e,r: strict monotonicity makes
each column use both labels; their signs cannot agree,
since dvec=P-W satisfies |dvec dot v|>.97|dvec|
using the chord |dvec|<.164, s=|dvec|^2/2 and v_y>.9967.
Consequently |dvec dot v|=r^2-e^2<=4delta and |dvec|<.166.

The two summed squared distances to N and S are equal
for P and W, giving 2s-4dvec dot m=0, i.e.
 t*m_y=s*(.5-m_x)>0. If t>0, F is closer to P than
to W by monotonicity. If t<0 then m_y<0, so
j=v_y/2-m_y>.498. In that case replace .454 by .498
in the fixed near chord estimate; the cosine lower
bound becomes .3075*.759+.951*.650, so |F-W|<.546.
Hence |F-P|<.546+.166<r, also in this case. The
single-witness runner-up count now has no fifth-to-near
r-pair, giving at most three interior central sites as
in 577c5e6. The total at e is at most 4 adjacent +
1 fifth +12 boundary +18 interior =35. This closes the
matching branch and extends the general cutoff for n>=35.

Key dependencies (all partial work on the same full target):
https://github.com/1337isnot1337/solved-conjectures/commit/577c5e64a238316a7d20fe63b1be61dcde6bc769
https://github.com/1337isnot1337/solved-conjectures/commit/00524b96be43f741a9ba867a4e42d41205bef46a
https://github.com/1337isnot1337/solved-conjectures/commit/6e83d59969b1cd9d9cb0e50043b146782de2b428

Run: node transverse_cluster_cutoff_735.mjs
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,R=73500n,D=4023n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(q(R)-S/2n<D*M && q(99670n)<S-4n*q(D));
ok((M+2n*D)*M<108500n*99670n && 108500n*D<4370n*M);
ok(S+q(108500n)<q(147600n));
ok(q(53900n)>q(R)-S/4n && 2n*D<8100n);
ok(99670n-2n*4370n>2n*45400n);
ok(q(16300n)*M+2n*(99670n*M-2n*108500n*D)*16300n>8n*D*S);
ok(q(98600n)+q(16300n)<S && q(1400n)+q(16300n)<q(16400n));
ok(M-2800n>R && q(R)+1400n*(M+8100n)+2n*16300n*53900n<S);
ok(q(R)+2n*16300n*M<S);
ok((50000n-8100n)*M+2n*45400n*126000n>S);
ok((4n*q(126000n)+S)*q(R)<4n*S*S);
ok(41900n*126000n-53900n*M/2n>16300n*M);
const Y=q(45400n), B=S/4n+q(8100n), T=Y+B;
ok(Y*(4n*S-T)>q(R+50000n)*T);
ok(4n*B*S>q(q(53900n)+B));
ok(q(61500n)<2n*S-3n*q(R) && q(53900n)<3n*q(41900n));
for(const [j,co,si,L] of [[45400n,78700n,61500n,59000n],[49800n,75900n,65000n,54600n]]){
 const H=q(j)+q(58100n);
 ok(q(co)*H<q(58100n)*S && q(si)*H<q(j)*S);
 ok(30750n*co+95100n*si>S-q(L)/2n);
}
ok(q(30750n)+q(95100n)<S);
ok(M*M<100800n*99670n);
ok(124200n*D<5100n*M && 50400n*D<2030n*M && 73800n*D<3000n*M);
ok(q(35300n)+S/4n+35300n*70710n>q(R+5100n));
ok(q(54300n)>S/4n+1400n*M && 54300n+3000n===57300n);
ok(2n*q(70710n)<S && 2n*q(70800n)>S && 8n*q(35350n)<S && 8n*q(35400n)>S);
ok(4n*q(95200n)+q(61500n)>4n*S && 95200n-35350n<60000n);
ok(4n*5100n*M<28900n*70710n);
ok(q(60000n)*S+35400n*95200n*q(28900n)<q(64400n-2030n)*S);
ok(35300n+64400n<M && 64400n<73100n);
ok(26600n*(M+70800n)<S/2n);
ok(2n*q(67700n)<(M-8100n)*M);
ok(q(30100n)+67700n*30100n>q(R)-S/4n && 60200n<61500n);
ok(q(99600n)+q(8200n)<S && 99600n*99670n-8200n*8100n>97000n*M);
ok(4n*D*M<97000n*16600n && 99670n>2n*49800n);
ok(54600n+16600n<73100n);
ok(4+1+12+18===35);
console.log(k+" exact scalar checks passed");
