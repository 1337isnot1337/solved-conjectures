/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For n>=35, Erdős–Pach holds if runner-up / diameter <=.74095,
improving .740. This is not an unrestricted resolution.
Full target (Erdős–Fishburn, Conj. 4): every n>=5 distinct
planar sites determine a positive subdiameter distance of
multiplicity at most n.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

Assume diameter 1 and .740<r<=R=.74095; write delta=r^2-.5.
Use the matching branch, classification and incidence scheme
from af4e544, 8aab190, 3b3ffee and 577c5e6; 6e83d59 and
the other cited diameter graph cases cover the rest.

1. Joint cross-length and lens obstruction (new).
For a chosen cross length e, orient its two matched unit
axes so that e=|m+(v-u)/2|, with m the vector between pair
centers and b=|m|. Set c=-(u dot v)/2. Averaging crosses
as in af4e544 gives |c|<=delta-b^2 and the lower bound
e^2>=.5-3delta+4b^2. Also
  e^2 >= .5+b^2+c - b*sqrt(2+4c)
      >= .5-delta+2b^2-2b*sqrt(.5-delta+b^2).
For the second inequality the expression in c increases
on [-delta+b^2, delta-b^2]: its derivative is
1-2b/sqrt(2+4c)>0, since delta<.5. Both lower bounds are
decreasing with delta at fixed b (for the second the
derivative is -1+b/sqrt(.5-delta+b^2)<0). Thus the
common upper bound D=.049007 can be used for delta.

The four radius-r disks about THIS matching's four sites
contain every central site, even when the chosen matching
is a transversal other than the original one. Suppose two
lens points have separation >=e0 for a lower bound e0 on e.
By convexity choose subsegment endpoints X,Y at separation
exactly e0 with the same midpoint Z. Write t=e0/2,
d=(X-Y)/e0, p_i=|d dot u_i| for u_i=u,v, and Z_i for
the midpoint measured from the center of the i-th pair.
For X use the far-sign disk of that pair for direction d,
and for Y use the opposite disk. Averaging squares gives
  t^2+|Z_i|^2+t*p_i <= r^2-.25.
In particular p_i <= K=(R^2-.25-t^2)/t, and
p_1^2+p_2^2>=1-|u dot v|>=2A^2,
where A^2=.5-D+b^2. If K<A the two inequalities
contradict. For A<=K<=sqrt(2A^2), nonnegative p_i
with these constraints have sum >=K+sqrt(2A^2-K^2):
on the circle of squared norm 2A^2 in the first quadrant,
the minimum sum on the capped arc is at an endpoint.
Larger squared norm cannot lower the minimum, by scaling.
Also (|Z_1|^2+|Z_2|^2)/2 >= b^2/4 since the two
pair centers are separated by b. Averaging gives
  t^2+(t/2)*(K+sqrt(2A^2-K^2))+b^2/4 <= R^2-.25.
This is strictly stronger here than applying the two
translation-invariant half-difference constraints alone.

The exact integer replay covers b in [0,.074] by 7,400
closed intervals of width .00001. In each it chooses
e0 as twice the downward-rounded half-square-root of the
cross lower bound, so t=e0/2 is a rational grid value.
It rounds K up and the final radical down, reducing
the lower estimate (K+sqrt(2A^2-K^2) is decreasing
for K>=A). The inequalities contradict in every box.
The code verifies also that e>.608 throughout.

2. Updated structural hypotheses.
For the original matching use the same EW frame and
rotations as in af4e544. The bounds are |m_x|<=D,
|v_x|<=2D, v_y>.99518, |m_y|<.05408, |m|<.0731.
By the two EW lens disks, |N_y|,|S_y|<.54682, so the
lower anchor S=(x,-j) has j>.44835 and |x|<.099.
A single-tied point near W on E's unit circle remains
on the western branch, by |P-m|<.54682: the other
branch would have .5<=P_x<.596 with |P_y|>.99,
against |P_y|<.601. In the west-branch notation
P=(-.5+s,t0), the af4e544 inequality
  t0^2/2+(v_y-2|m_y|)*|t0|<=4delta
gives |t0|<.1989, s<.020 and |P-W|<.2001. These
estimates at the extreme arc points also bound the whole
short arc. The opposite gap >.960 and exact adjacent
squared-distance difference <.020*(1+.099)+2*.1989*.54682
retain opposite completeness and adjacent non-ties.
The adjacent derivative is still strictly signed,
as .24825*.9799>.550*.1989 using
|Q_y|>.44835-.2001 for any adjacent Q.

The fifth-pin outer root at E,S is excluded by the
same x test (f(l)>1.25). The inner F has y>.1989
since -.54682/2+.401*1.25>.1989. Thus its distance on
each near arc is strictly monotone. Adjacent fifth
orientations are still impossible: the increasing
horizontal Jensen lower bound at j=.44835, |x|=.099
exceeds R. Same and opposite orientations are excluded
as in af4e544. The far-cluster inheritance comparison
still holds since 1-2*.1989>R^2, giving two singleton
far clusters.

3. NEW: correlated fifth-pin near chord.
For near fixed W in the E,S orientation write a=.5-x
and l=sqrt(a^2+j^2). The F-W chord angle at E is
  g(a,j)=acos(sqrt(a^2+j^2)/2)-atan(j/a)>0.
The two terms must not be bounded as if independent.
g decreases in j (both terms decrease), and increases
in a: g_a=j/l^2-a/(l*sqrt(4-l^2))>0 iff 4j^2>l^4.
This holds throughout the box .401<a<.599,
.44835<j<.54682. Thus bound the angle at
a=.599, j=.44835, allowing l there to exceed R.
Its cosine is a/2+sqrt(1-l^2/4)*j/l
 > .599/2+.9273*.59922 > 1-.539^2/2.
So every fixed near chord is below .539. Even moving
to another site in a near cluster adds less than .2001;
the resulting <.7391 is below r throughout the new band.
Consequently no fifth-to-near r-pair is possible, and
in particular the single-witness count does not need the
previous two-label sign argument.

4. Central radius and assembly.
The centered estimate of 8aab190 gives t^2+
(.6715-.0731)*t<=r^2-.25+D/2, so the central norm
satisfies t<.344. Angular pin error <.02471 via
.504D, midpoint-translated pin error <.062.
For the inner F=M+h*n, with nominal midpoint -a0*n0,
we have |M+a0*n0|<.02471 (translation cancels),
a0=1/(2sqrt(2)), h<.953 and |h-a0|<.600.
For actual and nominal displacement vectors d1,d0,
  |d1-d0|^2=(|d1|-|d0|)^2+|d1||d0||n-n0|^2;
thus |n-n0|<.190 using |d1-d0|<.124 and
|d1||d0|>.608*.7071. Hence |F|<
sqrt(.600^2+.354*.953*.190^2)+.02471<.637.
Cardinal norms are below .557 using |P|^2=.25+s and
the translation <.03655. Central sites are consequently
diameter isolates; the full core lens contains the
bisected center in its interior. In particular central
pairs have distance <=.688<r, and section 1 excludes
central-central witness pairs. Intracluster distances
are <.4002, and fifth-to-fixed-near lengths <.539,
both strictly below all witnesses. All active-disk
and boundary-contact hypotheses of 8aab190 follow.

The adjacent monotone matrices and other count inputs
of 577c5e6 are unchanged. At least one adjacent cross
is below r, because four equal crosses would give
r=1/sqrt(2). For two or more witnesses that count gives
one of multiplicity <=34. For a single witness the absence
of fifth r-pairs yields the same <=35 incidence budget.
This proves the asserted cutoff.

Run: node joint_witness_lens_cutoff_74095.mjs
Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/af4e544c7bfbd90a9b23999a4b2a115c0f548f23
https://github.com/1337isnot1337/solved-conjectures/commit/8aab1908bb5cd9fb35a63454751cb812e057cffd
https://github.com/1337isnot1337/solved-conjectures/commit/577c5e64a238316a7d20fe63b1be61dcde6bc769
*/
import assert from "node:assert/strict";
const M=1000000000n,S=M*M,R=740950000n,D=49007000n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(q(R)-S/2n<D*M && q(995180000n)<S-4n*q(D));
ok(D*(M+2n*D)<54080000n*995180000n && q(D)+q(54080000n)<q(73100000n));
ok(q(546820000n)>q(R)-S/4n && 995180000n-546820000n>448350000n);
ok(2n*D<99000000n && 546820000n+D<596000000n && 546820000n+54080000n<601000000n);
ok(q(96000000n)+q(601000000n)<S);
ok(q(198900000n)+2n*(995180000n-108160000n)*198900000n>8n*D*M);
ok(q(980000000n)+q(198900000n)<S && q(20000000n)+q(198900000n)<q(200100000n));
ok(M-40000000n>R && q(R)+20000000n*(M+99000000n)+2n*198900000n*546820000n<S);
ok(q(979900000n)+q(198900000n)<S && M/2n+D<550000000n);
ok(448350000n-200100000n===248250000n && 248250000n*979900000n>550000000n*198900000n);
ok((4n*q(1250000000n)+S)*q(R)<4n*S*S);
ok(401000000n*M+2n*448350000n*1250000000n>S);
ok(401000000n*1250000000n-546820000n*M/2n>198900000n*M);
const J=q(448350000n),B=S/4n+q(99000000n),T=J+B;
ok(J*(4n*S-T)>q(R+M/2n)*T && 4n*B*S>q(q(546820000n)+B));
ok(q(R)+2n*198900000n*M<S && q(546820000n)<3n*q(401000000n));
const L2=q(599000000n)+J;
ok(4n*J*S>q(q(599000000n)+q(546820000n)));
ok(4n*q(927300000n)+L2<4n*S && q(599220000n)*L2<J*S);
ok(599000000n*M/2n+927300000n*599220000n>S-q(539000000n)/2n);
ok(539000000n+200100000n<740000000n);
ok(2n*q(671500000n)<(M-2n*D)*M);
ok(2n*(q(344000000n)+(671500000n-73100000n)*344000000n-q(R)+S/4n)>D*M);
ok(M*M<1008000000n*995180000n && 504000000n*D<24710000n*M && 24710000n+36550000n<62000000n);
ok(8n*q(353500000n)<S && 8n*q(354000000n)>S && 2n*q(707100000n)<S);
ok(4n*q(953000000n)+q(608000000n)>4n*S && 953000000n-353500000n<600000000n);
ok(q(124000000n)*S<q(190000000n)*608000000n*707100000n);
ok(q(600000000n)*S+354000000n*953000000n*q(190000000n)<q(637000000n-24710000n)*S);
ok(S/4n+20000000n*M<q(557000000n-36550000n));
ok(344000000n+637000000n<M && 637000000n<740000000n && 688000000n<740000000n);
ok(400200000n<608000000n && 539000000n<608000000n);
const sqrt=n=>{
 if(n<2n)return n;
 let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}
};
const W=74000000n,step=10000n,B0=q(R)-S/4n;
let boxes=0, margin=null;
for(let lo=0n;lo<W;lo+=step){
 const hi=lo+step,A2=S/2n-D*M+q(lo);
 const pHi=sqrt(S/2n-D*M+q(hi))+1n;
 const E1=S/2n-3n*D*M+4n*q(lo);
 const E2=S/2n-D*M+2n*q(lo)-2n*hi*pHi;
 const E=E1>E2?E1:E2;
 assert(E>q(608000000n));
 const t=sqrt(E)/2n;
 const K=(B0-q(t)+t-1n)/t;
 boxes++;
 if(K<0n||q(K)<A2)continue;
 assert(2n*A2>=q(K));
 const H=sqrt(2n*A2-q(K));
 const slack=4n*q(t)+2n*t*(K+H)+q(lo)-4n*B0;
 assert(slack>0n);
 if(margin===null||slack<margin)margin=slack;
}
assert(boxes===7400);
console.log({scalarChecks:k,boxes,minimumAveragedSlackTimes4:String(margin)});
