/*
Erdős dot 2 | #132 | PARTIAL: one unit side and one diameter side
in a nonclique three-vertex cover. All orders and diameter ratios.
Source: Erdős–Fishburn, Conjecture 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Live entry: https://www.erdosproblems.com/132
Discussion: https://www.erdosproblems.com/forum/thread/132
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Normalize the runner-up to 1 and write D>1 for the diameter. Let
{A,B,C} be a vertex cover of the graph of the two largest distances,
AB=1, AC=D, BC<1. Then a positive subdiameter distance occurs at most
n times. This does not settle arbitrary three-covers or the full
conjecture.

1. Forced double tips.
Put A=(0,0), B=(1,0), C above/on AB by reflection. Use angles in
degrees in the text. Write gamma=arg(C), eta=acos(D/2) in (0,60).
Since BC<1, 0<=gamma<eta; in particular D<2. All distances within the
noncover Q are <1. For a point q write d(q) for its unit degree to
the cover. With AB the sole anchor unit edge, overfull runner-up
demands sum over Q of (d(q)-1) >=3. Each positive contribution is at
most the number of distinct pairs among the links. The AB and BC
pairs can each have at most one common unit neighbor (their two
unit intersections are >=sqrt(3) apart). The same holds for AC
when D<=sqrt(3). In that range, equality is mandatory, hence all
Q sites unit-active and exactly three distinct doubles U=AB,
V=AC, W=BC. A triple costs three pair slots but only pays two.

U- = (.5,-sqrt(3)/2) can only occur with CU-=D, since gamma+60>eta.
In that case C, equidistant from A and U-, is on their perpendicular
bisector through B, on its upward ray from B of angle 30.
(That line's point at height zero is B, and C cannot be B.)
The two W bearings at B are 30 +/- acos(BC/2). Both have smaller
angular gap >60 from the bearing -120 of U- because 0<BC<1.
Thus no BC double coexists with U-. Moreover the AC upper tip has
bearing gamma+eta<120; its gap from U- is in (60,180), so cannot
coexist.

The upper AB tip U has CU<D because cos(60-gamma)>=1/2>1/(2D).
Thus it needs CU<=1, equivalent to gamma>=60-eta.
For D>sqrt(3) this is impossible (gamma<eta<30). In that large-D
range, if the AB double exists it is U-, with no BC double and at
most one AC double. If AB has no double, to reach three slots would
require BOTH AC doubles and a BC double. The angle phi=angle ACB
satisfies cos(phi)=(D^2+b^2-1)/(2Db)>D/2, where b=BC<1:
the difference has numerator (1-b)(D^2-1-b)>0. Thus phi<eta.
At C a point within distance <1 of both AC double tips on the C
unit circle must have bearing within 60-eta of CA. But a BC tip has
angular separation acos(b/2)>60 from CB, so by the angular
triangle inequality its gap from CA is >60-eta. Contradiction.
This closes the large-D range directly by the runner-up count.

2. The sole surviving resonance.
For D<=sqrt(3), U- was excluded and U upper requires
gamma>=60-eta. The AC lower tip has bearing gamma-eta and is at
angular gap >60 from U, so V is the upper tip. Its bearing beta
is gamma+eta>=60. Equality gives V=U, forbidden. Thus VB=D and
beta=180-2eta, gamma=180-3eta. With gamma<eta this gives D<sqrt(2).
Put t=D^2-1 in (0,1) and h=sqrt(1-((1-t)/2)^2). Then
V=((1-t)/2,h), X=((1+t)/2,h), C=B+t*V. These formulas follow from
cos(beta)=-cos(2eta), and C=2cos(eta) times the unit vector
of bearing beta-eta, which is the sum of the unit vectors at beta
and beta-2eta=2beta-180. The second vector is B+(t-1)*V:
its coordinates are (1-2cos(beta)^2,-2cos(beta)sin(beta)). In particular Cx>1 and the bearing BC
equals beta. W is the unit-B tip of bearing beta+acos(t/2) at B:
the other bearing is in (-30,30), which is too far from U's
bearing 120. Thus W=B+(t/2)*V+sqrt(1-t^2/4)*rot90(V).

3. Outside points.
The tip V is outside the common unit disks. Every other outside
point has at least one unit link, at least one D link. Let
psi=acos(1/(2D)), in (60,75). If unit to A, its bearing theta
lies in (0,120) by closeness to U, and theta<=beta by its
distance to B. If D to B then it is V; if D to C it would have
theta=gamma +/- psi. The minus angle is negative and the plus
angle is >beta. If unit to B, its bearing at B lies in (60,180)
and must be >=180-beta by the A diameter bound. Since C has
bearing beta<90 at B, its distance to C is strictly smaller
than AC=D (compare angular gaps on the B circle with point A
at bearing 180). So a D link must be to A, which pins X.

If unit to C and D to A, its possible A bearings are gamma
+/- (180-2psi). The plus bearing exceeds psi, because eta+psi<120:
starting at D=1, the decrease of eta is faster than the increase
of psi, using 1/sqrt(4-D^2)>1/(D*sqrt(4D^2-1)). The plus bearing
is below 180 and makes the point farther than D from B.
The minus bearing, 2psi-3eta, is <60-eta since psi-eta<30
(psi<75 and eta>45); its distance to U is not <1, since closeness
would require angular gap from 60 strictly less than eta.
If unit to C and D to B, the two circle intersections are V
and C+(1,0) (VB=D, VC=1, and |C+(1,0)-B|=D). The latter
exceeds D from A. This exhausts the choices. Consequently
only V and possibly X are outside the common unit disks of the
three anchors. In the two-outside case the remaining Q points
form a strictly convex short-distance core Y of size n-5:
each lies on a unit circle whose disk contains all of Y.

4. Count and the order-11 case.
With just one outside use the earlier one-outside theorem
(a3c4ebc). Otherwise there are >=2 diameters (AC and BV). Under
a counterexample every subdiameter label, including 1, uses at
least n+1 pairs. Thus the number of labels below 1 is at most
floor((binom(n,2)-2)/(n+1))-1 = floor((n-5)/2), for n>=5.
For n>=12 the core size m=n-5 is at least seven. Altman's lower
bound is floor(m/2) for m points in convex position. Equality
gives a regular odd polygon, or, for even m>=8, a regular
(m+1)-gon with one vertex removed, by the equality classifications
of Altman and Fishburn; see
https://doi.org/10.1016/0925-7721(94)00020-V and the convex-case
discussion of https://arxiv.org/html/2505.04283v5.
In either case the core circle has radius <1 (some chord
subtends >=120 degrees and all its chords are <1). It meets
the three supporting unit circles in at most six distinct
points, impossible. For n<=10 use the known small-order
case recorded at
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
(section 4.4). For n=11 at most three short labels are allowed.
We give four among the mandatory sites.

Write alpha=acos(t/2), beta=acos((1-t)/2). The chords UV, WX,
AW on the appropriate unit circles have nonnegative angular
gaps beta-60, 2beta+alpha-180, and 180-beta-alpha, respectively.
The following comparisons are strict in the open interval:
  UV < t = VX < WX < 1, and UV < AW < WX.
Indeed t=2sin((beta+60)/2)*UV > UV. The angle
2beta+alpha increases from 210 to 240, so WX<1 and AW>UV.
The function 2beta+3alpha decreases to 360, hence
2beta+alpha-180 > 180-2alpha, which yields WX>t.
The function 3beta+2alpha increases from 360, giving WX>AW.
For these monotonicities, each derivative of an increasing
arccos term lies between 1/2 and 1/sqrt(3) in radians,
and the corresponding negative derivative for alpha has
absolute value in the same interval.
Also beta+alpha peaks at t=1/2 (direct derivative), attaining
2acos(1/4), and at either endpoint is 150. Hence
1/2<=AW<=2sin(15)<13/25. Unless t in [1/2,13/25], AW is
the needed fourth label. Within that interval,
CX=(1-t)*sqrt(1+t), by direct substitution in the coordinates,
is >13/25 and <sqrt(5/8)=WX at t=1/2, so lies strictly
between t and WX. This gives the four labels and closes n=11.

Supplementary replay below tests the displayed formulas and
inequalities and samples both sides of the large-D exclusion.
It is not the proof of the continuous assertions.
*/
import assert from "node:assert/strict";
const dist=(p,q)=>Math.hypot(p[0]-q[0],p[1]-q[1]);
const A=[0,0],B=[1,0],U=[.5,Math.sqrt(3)/2];
const near=(a,b)=>assert(Math.abs(a-b)<2e-10);
const cross=(v,a,b)=>[v[0]*a-v[1]*b,v[1]*a+v[0]*b];
let resonance=0,large=0;
for(let i=1;i<50000;i++){
  const t=i/50000, D=Math.sqrt(1+t);
  const beta=Math.acos((1-t)/2),alpha=Math.acos(t/2);
  const v=[(1-t)/2,Math.sin(beta)], x=[1-v[0],v[1]];
  const c=[1+t*v[0],t*v[1]];
  const w=cross(v,t/2,Math.sin(alpha));w[0]+=1;
  for(const [p,q,s] of [[A,c,D],[B,c,t],[A,v,1],[B,v,D],
    [c,v,1],[A,x,D],[B,x,1],[B,w,1],[c,w,1],[v,x,t]])
    near(dist(p,q),s);
  const u=dist(U,v),a=dist(A,w),b=dist(w,x),z=dist(c,x);
  near(z,(1-t)*Math.sqrt(1+t));
  assert(u<t && t<b && b<1 && u<a && a<b);
  assert(a>=.5-1e-12 && a<.52);
  assert(t>=.5 && t<=.52 ? t<z && z<b : a!==t);
  const eta=Math.acos(D/2),psi=Math.acos(1/(2*D));
  assert(eta+psi<2*Math.PI/3 && psi-eta<Math.PI/6);
  resonance++;
}
for(let i=1;i<=360;i++) for(let j=1;j<160;j++){
  const D=Math.sqrt(3)+(2-Math.sqrt(3))*i/361, b=j/160;
  const cosphi=(D*D+b*b-1)/(2*D*b);
  if(cosphi>1)continue;
  assert(cosphi>D/2);
  assert(Math.acos(b/2)-Math.acos(cosphi)>Math.PI/3-Math.acos(D/2));
  large++;
}
for(let n=5;n<2000;n++)
  assert(Math.floor((n*(n-1)/2-2)/(n+1))-1===Math.floor((n-5)/2));
console.log({resonance,large});
