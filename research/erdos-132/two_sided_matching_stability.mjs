/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM

Erdős–Pach distance conjecture (Erdős–Fishburn,
Conjecture 4): every set of n>=5 distinct planar
sites determines a positive subdiameter distance
realized by at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132

For n>=35 this conclusion holds whenever r/D<=17/24,
where r is the runner-up and D the diameter. This
widens the large-order squared margin from 10^-5 to
1/576, over 173 times as large. No unrestricted
resolution and no claims for smaller orders at the
new cutoff. The earlier all-order tiny explicit
margin (b0aa85f) is unchanged.

Normalize D=1, write delta=r^2-1/2, and assume
0<delta<=1/576, since the square cutoff is known
in the repository. We give the changes to the proof
of 1ce7e5a, including every bound that uses the old
ratio restriction.

1. Two-sided square stability, linear in delta.

For an induced diameter 2K2, place one diameter pair
at A=(-1/2,0), B=(1/2,0). Write the other as
C=m+v/2, D'=m-v/2, with |v|=1, v_y>0 after swapping.
For a site z in the radius-r lens of A,B,
  |z|^2+|z_x|<=1/4+delta.
Average for C,D' to get
  |m|^2+(|C_x|+|D'_x|)/2<=delta.
In particular |m_x|<=delta, |v_x|<=2delta and
|C_x|,|D'_x|<=2delta. The new step is to apply
exactly the same lens estimate with the diameter
pairs exchanged. Coordinates relative to the other
midpoint m have horizontal coordinate along v:
  |m|^2+(|(A-m) dot v|+|(B-m) dot v|)/2<=delta.
By the triangle inequality |m dot v|<=delta,
since (A+B)/2=0. Therefore
  |m_y| <= (delta+2delta^2)/sqrt(1-4delta^2).
Each of C,D' has vertical error relative to its
nominal cardinal pin at most |m_y|+(1-v_y)/2.
Use v_y>=sqrt(1-4delta^2)>.9999 and
(1-v_y)/2<=2delta^2. The vertical error is
<1.01delta and the horizontal error <=2delta.
Thus the Euclidean pin error is <(9/4)delta<.004
through delta=1/576. This removes the square-root
loss in the earlier near-square estimate.

2. The unchanged matching incidence budget.

In the site classification in 1ce7e5a replace the
nominal distance cutoff .712 by .713, since
17/24+.004<.713. The same central radius .27 works:
  .27^2+1/4+.27/sqrt(2)>.713^2.
If the site is diameter-tied to the fixed pin near E
and both nominal vertical-pin distances are below
or equal to .713, write s=x+1/2. The same squared
identity gives s>=-.004 and
  s+|y| <= .713^2-.996^2+1/2 <.017,
so |s|<=.017 and |y|<.021. This fits in the same
.04 cluster ball. In the other case the farther
vertical pin is a true diameter tie, and the
two-circle perturbation depends only on the same
.004 pin error, not on r. Hence the same .04
fifth-pin neighborhoods and the same classification
follow. Different fifth orientations are excluded:
their possible separations are in (.74,.91) or
above 1.08, and .74>17/24. Within one orientation
the two corresponding diameter ties are forced,
since their lengths are >=.956>17/24.

All subsequent incidence bounds of 1ce7e5a apply:
opposite clusters are completely diameter-tied
(.92>17/24), any nominally diameter-tied fifth-to-
cluster pair stays >=.92, and any fifth-to-cluster
short pair stays below .51. These lower bounds are
strictly above r where used. The lens radius .27,
active-disk budget, and monotonicities are unchanged.
The witness e<r from the four matching cross pairs
still satisfies e>.65, and its counts are bounded
by 30 without a fifth pin or 35 with one.

3. Double stars in the widened band.

Use the double-star proof of 63976f7 and 1ce7e5a.
In its notation psi=2 asin(r/2)<45 degrees and
the extreme-angle cosines now lie in [.749,11/12].
Indeed their minimum is bounded by 1-r^2/2,
and the square under the upper cosine radical is
at most (7/8)*(1-1/(4*(17/24)^2)) <4/9.
The concavity secant lower bound
  sqrt(1-t^2) >= 1.86-1.6*t
on this cosine interval is checked at both endpoints.
Consequently the same height bound holds:
  y >= 53/50-(4/5+sqrt(3)/2)*r > -.121.
For two lens sites with higher y<=.4, their
coordinate differences fit in (.417,.521).
Otherwise the upper site is inside the narrower
horizontal interval from the two center-disks
at height .4; the differences fit in (.293,.623):
  r+sqrt(r^2-.16)-1<.293,
  sqrt(r^2-.25)<.502.
Both diagonal squares are <1/2. Hence the lens
diameter is <r. Its enclosing box still has width
<.42 and height <1.02. With r>=1/sqrt(2) and
r<=17/24, the required short-chord inequalities
3/29<1-r and 3/29<sqrt(3)*r-1 continue to hold.
The two-leaf exterior charge uses 1-r^2<r, also
unchanged. The remaining incidence argument is
identical and uses n>=35.

4. Assembly and next obstruction.

The prior diameter-graph classification covers all
cases with the matching and double-star steps above:
diameter triangles are already excluded (a5fa6e0),
stars go through 2/sqrt(5) for n>=35 (373a4f5), and
bare C5 goes through 17/24 (096969b). The bare C5
theorem is the first existing branch limit met by
this new bound. Improving that case and the
constants in matching geometry are separate steps.
For 5<=n<=34 the separate effective compactness
proof b0aa85f still gives only a tiny explicit gap.

Dependencies (research branch, not independent review):
https://github.com/1337isnot1337/solved-conjectures/commit/1ce7e5a6f384275ba3b5c8c49b2ae5f49fe1ca22
https://github.com/1337isnot1337/solved-conjectures/commit/63976f72110be3a4d037fc278d004f36a68a6fb9
https://github.com/1337isnot1337/solved-conjectures/commit/b0aa85fed6a561867eb16d74b67ad518f1ab866f

Run: node two_sided_matching_stability.mjs
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,q=x=>x*x;
let checks=0;const ok=b=>{assert(b);checks++;};
ok(576n*576n*q(99990n)<(576n*576n-4n)*S);
ok((576n+2n)*S+2n*99990n*M<101000n*576n*99990n);
ok(4n*S+q(101000n)<81n*S/16n);
ok(9n*M<4n*576n*400n);
ok(17n*M+24n*400n<24n*71300n);
ok(q(27000n)+S/4n+27000n*70710n>q(71300n));
ok(2n*q(70710n)<S);
ok(q(71300n)-q(99600n)+S/2n<1700n*M);
ok(q(1700n)+q(2100n)<q(4000n));
for(const lower of [74000n,95600n,92000n])ok(24n*lower>17n*M);
ok(17n*100n<71n*24n);
ok(2n*q(17n)*M<4n*q(24n)*(M-74900n));
ok(7n*9n*(4n*289n-576n)<4n*8n*4n*289n);
for(const [a,b] of [[749n,1000n],[11n,12n]])
  ok(q(93n*b-80n*a)<2500n*(b*b-a*a));
ok(q(86610n)>3n*S/4n);
ok(106000n*24n-166610n*17n> -12100n*24n);
ok((2n*17n-24n)*M<24n*41700n);
ok(q(24n*129300n-17n*M)>289n*S-q(24n*40000n));
ok(q(24n*50200n)>289n*S-q(12n*M));
ok(q(41700n)+q(52100n)<S/2n);
ok(q(29300n)+q(62300n)<S/2n);
ok(2n*(41700n+100400n)<3n*M);
ok(3n*24n<29n*(24n-17n));
ok(2n*q(29n+3n)<3n*q(29n));
ok(q(2n)>2n); // at r0: 1-r^2=1/2<r
ok(2n*q(1152n-289n)>q(1152n));
ok(2n*q(17n)-q(24n)==2n); // squared margin is 1/576
console.log(checks+" exact inequalities passed");
