/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM

For n>=35, Erdős–Pach holds when runner-up/diameter
<=1453/2000=.7265. The preceding cutoff was .7245.
Full target (Erdős–Fishburn, Conjecture 4): every
n>=5 distinct planar points determine a positive
subdiameter distance of multiplicity at most n.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

Only .7245<r<=.7265 is needed after normalizing
diameter to 1. The induced matching is the sole
remaining branch in this interval, by 63976f7,
373a4f5, 592e003 and dde6913. Large position-error
balls obscure two useful effects: the fifth-pin
offset points *against* its midpoint, and cardinal
sites moving tangentially move inward. Use both.

1. Model-square geometry as in 76efc3a.

For delta=r^2-.5<.02781 the two-sided matching
bound gives v_y>.9984, |m_y|<1.058delta, and
|m|<1.46delta. Midpoint/angle bisection therefore
gives fixed-pin errors <.0343 with rotational
parts <.501delta. The four nominal .7608-disks
contain every central site and the fixed-pin
r-lens. Their intersection has radius <.321:
.321^2+.25+.321/sqrt(2)>.7608^2.

For sites singly tied to a fixed pin use
s>=-.0343 and
  s+|y|<=.7608^2-.9657^2+.5<.1463
in the opposite model-cluster frame. As before
this confines them to a .185 cluster (if s<0,
sqrt(.0343^2+.1806^2)<.185). Every cardinal
point is unit-tied to its original opposite pin.

For a double tie, the offset derivative bound
is <1.49 on (.6385,.777), which contains the
interpolated length of the adjacent-pin vector
because its error is <.0686. The fifth-pin
position error is less than .501delta+.0686*1.49
<.117; the first term bounds the midpoint change
by cancellation of the opposite translations.
The outer root is impossible and the fifth pin
is unique as before (00524b9).

2. Fifth-pin norm: use the direction, not the
sum of the radii.

Let M be the actual adjacent-pair midpoint, M0
its nominal version of norm a=1/(2sqrt(2)).
Write the fifth pin as F=M+h*n where h is the
height of the unit-circle intersection above the
line of centers and n its selected unit normal.
The nominal inward normal n0 satisfies M0=-a*n0.
Every fixed cross length has square >=2-3r^2,
so h=sqrt(1-l^2/4)<.947. Also h>a since l<=r.
The normal changes by
  |n-n0| <= 2*|w-w0|/|w0| < .195,
where w,w0 are the center displacement vectors;
the first bound is the triangle inequality for
normalizing vectors. Therefore
  |M0+h*n|^2 = (h-a)^2 + a*h*|n-n0|^2
              < .594^2+.354*.947*.195^2.
Adding the midpoint change <.014 yields |F|<.620.
Thus central-to-fifth distances are <.941, not
possibly 1 as the coarse norm sum would allow.

3. Cardinal strip curvature and adjacent distances.

Every W-cluster site P has negative x-coordinate
and |P_y|<.185. Its unit tie to the fixed eastern
pin E gives
  -.5343<P_x<-.44,
using sqrt(1-(.185+.0343)^2)>.9743.
Thus all opposite clusters are still completely
diameter-tied by a primary-coordinate gap >.88.
A nonsingle cluster is anchored at the opposing
singleton, necessarily a fixed pin. Cardinal
norms are less than sqrt(.5343^2+.185^2)<.566.
Hence every central site (norm <.321) has no
diameter ties at all. The central lens diameter
is <.642 and the core disk lens contains 0 inside.

The naive strip bound on adjacent distances is
no longer enough. Retain the inward curvature.
Put b=|P_y|. The unit-circle formula gives
 -P_x = sqrt(1-(P_y-E_y)^2)-E_x
      <= .5-b^2/2+.0343*sqrt(1+b^2)
      <= .5343-.48*b^2.
Indeed expand the square in the bound sqrt(1-z)
<=1-z/2 and bound the combined pin perturbation
(.5-E_x)+P_y*E_y by Cauchy–Schwarz.
For a point Q in the northern cluster put c=|Q_x|
and apply the same statement to Q_y. Their
positive coordinate gaps are at most
  A=.5343+c-.48*b^2, B=.5343+b-.48*c^2.
The derivatives of (A^2+B^2)/2 in b,c are
B-.96*b*A and A-.96*c*B, respectively, each
positive: A,B>.51 and A,B<.72, b,c<=.185.
Thus the largest bound comes from b=c=.185,
and then A=B<.703. Adjacent distances are
strictly less than 1.

The angular monotonicity derivative remains
strict by (.0343+.185)*(1+.708)<.5. The fifth
pin and the two nominally far clusters have
primary-coordinate gap >.44+.4114-.117=.7344
and hence are entirely diameter-tied. The near
two clusters have lengths <.422+.117+.185=.724
and hence strictly below r in the new band.
Thus no fifth-to-core lengths contribute at r.

4. Same two-witness budget.

All hypotheses for the runner-up incidence budget
of 76efc3a hold, including the endpoint-dot-product
convexity of 26c6cf7. In particular k+z<=9+p and
z<=3 in the r-rich case, with k core sites, p the
fifth-pin indicator, z interior central sites.
Every adjacent length e is a cross-length of
some induced matching, hence e>=sqrt(2-3r^2)
>.6454. Those e cannot occur inside the central
set or inside any one cardinal cluster.
Fifth-to-near fixed pin distances remain <e by
.422+.117+.0343<.6454; far pairs are diameters.
Therefore the two-witness averaging argument
of 76efc3a with two distinct eligible e's, and its
single-witness small-core argument when only one
exists, both work without another change. Each
gives a witness of multiplicity <=35.

Full conjecture remains open. The next near-square
obstruction is bounding fifth-to-near-cluster
lengths below r past the current coarse sum, or
including them in the runner-up charge.

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/76efc3a5b8cde27ca41e9637c9fa363f12d3adb4
https://github.com/1337isnot1337/solved-conjectures/commit/00524b96be43f741a9ba867a4e42d41205bef46a
https://github.com/1337isnot1337/solved-conjectures/commit/26c6cf7cb2edd35755e65d52def30355c4c22ecd

Run: node directional_norm_cutoff_7265.mjs
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,R=72650n,D=2781n,E=3430n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(q(R)-S/2n<D*M&&q(99840n)<S-4n*q(D));
ok((M+2n*D)*M<105800n*99840n);
ok(S+q(105800n)<q(146000n)&&M*M<100200n*99840n);
ok(123100n*D<E*M);
ok(R+E===76080n&&q(32100n)+S/4n+32100n*70710n>q(76080n));
ok(2n*q(70710n)<S&&2n*q(70800n)>S);
ok(q(76080n)-q(96570n)+S/2n<14630n*M);
ok(q(3430n)+q(18060n)<q(18500n));
ok(70710n-2n*E===63850n&&70800n+2n*E<77700n);
ok((4n*q(149000n)+S)*q(63850n)>4n*q(S)&&5n*q(77700n)<4n*S);
ok(50100n*D+149000n*2n*E<11700n*M&&50100n*D<1400n*M);
ok(140000n-11700n-E>M);
ok(8n*q(35300n)<S&&8n*q(35400n)>S);
ok(4n*q(94700n)>2n*S+3n*q(R));
ok(4n*E*M<19500n*70710n);
ok(q(59400n)*S+35400n*94700n*q(19500n)<q(60600n)*S);
ok(q(97430n)+q(21930n)<S&&97430n-53430n===44000n&&88000n>R);
ok(q(53430n)+q(18500n)<q(56600n));
ok(62000n+32100n<M&&62000n<R&&56600n<R);
ok(M-E>96000n&&53430n*M-48n*q(18500n)/100n>51000n*M);
ok(53430n+18500n<72000n&&51000n*S>96000n*18500n*72000n);
ok((53430n+18500n)*M-48n*q(18500n)/100n<70300n*M);
ok(2n*q(70300n)<S&&21930n*(M+70800n)<S/2n);
ok(44000n+41140n-11700n>R&&42200n+11700n+18500n<72450n);
ok(q(64540n)<2n*S-3n*q(R)&&64200n<64540n);
ok(42200n+11700n+E<64540n&&R<73100n);
console.log(k+" exact inequalities passed");
