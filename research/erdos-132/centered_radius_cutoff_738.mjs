/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For n>=35, Erdős–Pach holds if runner-up / diameter <=.738,
improving .735. The unrestricted conjecture remains open.
Full target (Erdős–Fishburn, Conj. 4): every n>=5 distinct
planar sites determine a positive subdiameter distance
realized by at most n unordered pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

This note upgrades the estimates of 3b3ffee, retaining
its cluster scheme and incidence counts. Normalize D=1,
write r for runner-up and assume .735<r<=.738. Other
diameter-graph branches are covered through at least .745
by the cited results in 3b3ffee, notably 6e83d59 for double
stars. We work with its triangle-free induced matching.

1. Geometry in the actual matching coordinates.
Use E,W=(+/-.5,0), N,S=m+/-v/2, v_y>0, delta=r^2-.5.
The same matching inequalities give
  delta<.04465, |m dot v|, |m_x|<=delta, |v_x|<=2delta,
  v_y>.996, |m_y|<.0489, |m|<.0663.
In particular S=(x,-j) with |x|<.09 and .449<j<.543.
Indeed j>=v_y/2-|m_y| and S is in both EW r-disks.
These relations also hold when either diameter edge is
made horizontal and either endpoint is chosen below it.

A single-tied P near W has coordinates (-.5+s,t),
with s=1-sqrt(1-t^2) and |P_x|<=.5. As in 3b3ffee the
wrong semicircle is excluded by |P-m|<=sqrt(r^2-.25)<.543:
it would have x >=.5 but x<.588, hence |t|>.99,
contradicting |t|<.592. Plug the updated bounds into
  t^2/2 + (v_y-2|m_y|)|t| <= 4delta.
They give |t|<.181, s<.017 and chord |P-W|<.182.
The same estimates apply between extremes of this arc.

Opposite clusters are completely diameter-tied by their
longitudinal gap > .966. At least one is singleton.
Adjacent Q lies in both EW r-disks; |Q_x|<=delta,
|Q_y|<.543, and |Q_y|>.449-.182=.267 from its associated
fixed pin. The exact difference of squared distances
from P and W to Q is s*(1-2Q_x)-2t Q_y. Its upper
bound .017*(1+.09)+2*.181*.543 is smaller than 1-r^2.
Hence all adjacent distances are below diameter.
NEW: for monotonicity, parametrize P=E+(-cos theta,sin theta).
The angular derivative of |P-Q|^2 / 2 is
   (E_x-Q_x)*sin theta - Q_y*cos theta.
The second term has magnitude >.267*.983 and the first
has magnitude at most .545*.181, so the sign is constant.
Interchange roles for strict monotonicity in the other
index. This replaces model-square perturbation of the
derivative; that bound exceeds .5 at this cutoff.

2. Double tie checks.
For ties to E,S, the same outer-root obstruction holds:
the plus x coordinate (x+.5)/2+j*f(l) is >.5, where
l=|E-S| and f(l)=sqrt(l^(-2)-1/4)>1.25. The inner F
has y=-j/2+(.5-x)*f(l)>.181 and x<.5. Thus its
distance along the near W circle is strictly decreasing
as t increases. Adjacent orientations are excluded
by Jensen's horizontal separation bound of 3b3ffee:
  2*.449*sqrt(1/(.449^2+.25+.09^2)-.25)-.5 > .738.
The expression used there still increases in j up to
.543 (check derivative at upper endpoint). Same and
opposite orientations are excluded as before: only one
admissible root for each adjacent pair of anchors, and
opposite orientations would create an even diameter cycle.
The unique optional F has unit distances to the two
whole far clusters: with W a far pin, F_x<=.5 and
|F_y|<=1 give |F-P|^2>1-2*.181>r^2 using the same
squared-distance identity. These clusters are singletons.

The four squared cross lengths of any induced diameter
matching sum to at least 2. Consequently each cross
length is >.605, since .605^2<2-3*.738^2. The near
fixed-pin chord angle at E for F,W is alpha-gamma,
alpha=acos(l/2), gamma=atan(j/(.5-x)); it is positive
since gamma<pi/3<alpha. The upper angle comparison
acos(.3025)-atan(.449/.590) has cosine exceeding
 .3025*.7957+.9531*.6055 > 1-.604^2/2.
So all fifth-to-fixed-near lengths are below .604.

3. NEW: central radius using the two pair centers.
Let X be a point of the four-pin r-lens, now in coordinates
centered at the average of the two matching centers, i.e.,
the old m/2. For each d in {u=(1,0),v}, it obeys
  |X +/- m/2|^2 + .25 + |(X +/- m/2) dot d| <= r^2
with the corresponding sign. Choose d maximizing |X dot d|.
The projection estimate from 999dec4 gives
  max |X dot d| >= sqrt((1-|v_x|)/2)*|X| > .6747*|X|
for X!=0. The projection shift is bounded by delta/2,
since both |m dot u| and |m dot v| are <=delta.
Thus with t=|X| we have
  t^2+(.6747-.0663)*t <= r^2-.25+delta/2.
This yields t<.337. Unlike enlarging all four r-disks
by a uniform pin displacement, the pairwise lens bound
charges only the signed projection of the midpoint drift.

In the bisected square frame about the same center,
the rotational pin error is at most .504delta<.0226,
with the rotation of either axis at most
arcsin(2delta)/2. The angular pin displacement is
at most one half that angle. Including |m|/2 gives
total pin error <.056. The midpoint of adjacent anchors
has only angular error, since the translational terms
cancel. In the notation of 3b3ffee, F=M+h*n, with
M within .0226 of -a*n0, a=1/(2sqrt(2)), h<.954,
|h-a|<.601 and |n-n0|<.317. Hence
  |F| <= sqrt(.601^2+.354*.954*.317^2)+.0226 < .653.
The cardinal norm is below .551 from |P|^2=.25+s
in its matching frame and the added translation |m|/2.
Thus (a) central sites have no diameter ties even to F,
since .337+.653<1, and (b) the full core r-lens
contains its bisected center in the interior.

For the half-difference w=(X-Y)/2 of two central points,
central symmetry of each separately translated lens gives
 |w|^2+.6747*|w| <= r^2-.25.
At |w|=.302 the left side is already too large, so the
central lens has diameter <.604. The witness distances
e between adjacent clusters are >.605 (each is a cross
length of an induced diameter matching), so none occurs
among central points, inside the clusters (<.364), or
between F and its fixed near pins. The arc convexity,
active-disk counts, and forward-cap boundary estimates
from 3b3ffee need no change.

4. Single witness; keep the r-dependence.
For at least two witnesses all incidence counts in 577c5e6
apply. A witness exists unless all four fixed crosses
are equal to r, which implies r=1/sqrt(2). If there is
only one e<r and just one extra near cardinal point P
beyond W, with the fifth pin present, use the swapped
e,r distances to N,S from 3b3ffee. They give the sign
identity t*m_y = s*(.5-m_x)>0. If t>0 then F is closer
to P than to W. If t<0, then j>v_y/2>.498, so the
near chord upper comparison improves to
acos(.3025)-atan(.498/.590). Its cosine exceeds
.3025*.7641+.9531*.6450, yielding |F-W|<.5555.

Set d=P-W. Since d_x=|d|^2/2 and |d|<.182,
|d_y|>.9958*|d|, hence |d dot v|>.983*|d|.
The swapped e,r differences give |d dot v|=r^2-e^2.
Therefore
  |F-P| < .5555+(4r^2-2)/.983 < r.
For the final inequality compare at .738, where it
has strict slack, and note the left expression minus r
is increasing for .735<r<=.738. So the single-witness
budget still has no fifth r-pair and at most 35 e-pairs.
All other one-witness cases are already covered by
the unchanged count of 577c5e6 and 3b3ffee.

Run: node centered_radius_cutoff_738.mjs

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/3b3ffee501de58211d7532c441903247e5c35b10
https://github.com/1337isnot1337/solved-conjectures/commit/577c5e64a238316a7d20fe63b1be61dcde6bc769
https://github.com/1337isnot1337/solved-conjectures/commit/6e83d59969b1cd9d9cb0e50043b146782de2b428
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,R=73800n,D=4465n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(q(R)-S/2n<D*M && q(99600n)<S-4n*q(D));
ok(D*(M+2n*D)<4890n*99600n && q(D)+q(4890n)<q(6630n));
ok(2n*D<9000n && 99600n-2n*4890n>89800n);
ok(q(54300n)>q(R)-S/4n && 54300n+D<58800n && 54300n+4890n<59200n);
ok(q(8800n)+q(59200n)<S);
ok(q(18100n)+2n*(99600n-9780n)*18100n>8n*D*M);
ok(q(98300n)+q(18100n)<S && q(1700n)+q(18100n)<q(18200n));
ok(M-3400n>R && 44900n-18200n===26700n && M/2n+D<54500n);
ok(q(R)+1700n*(M+9000n)+2n*18100n*54300n<S);
ok(26700n*98300n>54500n*18100n);
ok((50000n-9000n)*M+2n*44900n*125000n>S);
ok((4n*q(125000n)+S)*q(R)<4n*S*S);
ok(41000n*125000n-54300n*M/2n>18100n*M);
const Y=q(44900n), B=S/4n+q(9000n), T=Y+B;
ok(Y*(4n*S-T)>q(R+50000n)*T && 4n*B*S>q(q(54300n)+B));
ok(q(R)+2n*18100n*M<S);
ok(q(60500n)<2n*S-3n*q(R) && q(54300n)<3n*q(41000n));
for(const [j,co,si,L] of [[44900n,79570n,60550n,60400n],[49800n,76410n,64500n,55550n]]){
 const H=q(j)+q(59000n);
 ok(q(co)*H<q(59000n)*S && q(si)*H<q(j)*S);
 ok(30250n*co+95310n*si>S-q(L)/2n);
}
ok(q(30250n)+q(95310n)<S);
ok(2n*q(67470n)<(M-2n*D)*M);
ok(2n*(q(33700n)+(67470n-6630n)*33700n-q(R)+S/4n)>D*M);
ok(M*M<100800n*99600n && 50400n*D<2260n*M && 2260n+3315n<5600n);
ok(8n*q(35350n)<S && 8n*q(35400n)>S && 2n*q(70710n)<S);
ok(4n*q(95400n)+q(60500n)>4n*S && 95400n-35350n<60100n);
ok(4n*5600n*M<31700n*70710n);
ok(q(60100n)*S+35400n*95400n*q(31700n)<q(65300n-2260n)*S);
ok(S/4n+1700n*M<q(55100n-3315n));
ok(33700n+65300n<M && 65300n<73500n);
ok(q(30200n)+67470n*30200n>q(R)-S/4n && 60400n<60500n && 36400n<60500n);
ok(q(99580n)+q(9100n)<S && 99580n*99600n-9100n*9000n>98300n*M);
ok(99600n>=2n*49800n);
ok((R-55550n)*98300n>4n*q(R)-2n*S && 8n*73500n>98300n);
console.log(k+" exact scalar checks passed");
