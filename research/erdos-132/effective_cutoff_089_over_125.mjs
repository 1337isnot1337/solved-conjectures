/*
Erdős dot 2 | #132 | PARTIAL THEOREM

Erdős–Pach distance conjecture (Erdős–Fishburn, Conj. 4):
every n>=5 distinct planar sites have a positive
subdiameter distance of multiplicity at most n.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132

For every n>=35 this holds when r/D<=89/125=.712.
Here r is runner-up and D diameter. The preceding
general n>=35 cutoff was 17/24 (e776719). This is
a partial ratio theorem, not a solution or a claim
of independent review. The all-order effective gap
of b0aa85f is not widened for n<35.

Normalize D=1; only 1/sqrt(2)<r<=.712 is needed.
This note replaces the constants in the matching
and double-star proofs of 1ce7e5a and e776719.
The remaining incidence counts from those proofs
are retained with their hypotheses checked below.

1. Matching: more precise fifth-pin perturbation.

For an induced diameter matching put one edge at
(+/-1/2,0) and write the second as m+/-v/2, |v|=1.
With delta=r^2-1/2<.007, the two-sided lens
calculation of e776719 gives horizontal error
<=2delta and vertical error
  <= delta*(1+2delta)/sqrt(1-4delta^2)+2delta^2
  <1.03delta.
Thus both vertical pins have Euclidean error
<(9/4)delta<.016 and the horizontal pins are exact.

A site with no diameter tie to the four fixed
pins is within nominal radius .728 of all four.
For its norm t the strongest squared constraint
gives t^2+1/4+t/sqrt(2)<.728^2, hence t<.285.
This also holds for the entire radius-r lens of
these four pins. For a site with a diameter tie,
rotate the nominal square so its tie is to the
pin near E=(1/2,0). If its nominal vertical-pin
distances are both at most .728, then with s=x+1/2
  s>=-.016, s+|y|<=.728^2-.984^2+1/2<.062.
So |y|<.078, and the Euclidean error from W is
<.082: for s>=0 use the sum bound, otherwise use
sqrt(.016^2+.078^2). If the nominal distance to the
farther vertical pin exceeds .728, that pin is
another true diameter tie. This gives a signed
intersection of the unit circles about two fixed
adjacent pins.

For adjacent pins, only ONE actual center moves
in the original orientation, since every such pair
has one fixed horizontal pin. Let w denote the
displacement vector between the two centers, with
l=|w|. A signed intersection is their midpoint
plus or minus Jw*f(l), with J a 90-degree rotation
and f(l)=sqrt(l^-2-1/4). Along the straight segment
between actual and nominal centers, .691<l<.724.
The derivative of w*f(l) has tangential eigenvalue
f and radial eigenvalue f+l*f'=-1/(4f).
Both have magnitude <1.37 (in fact f>1 here).
The midpoint changes by <.008, so the intersection
error is <.016*(1/2+1.37)<.030. The outer root is
still impossible, being nominally >1.4 from the
opposite fixed pin. The inner root is nominally
(+/-t,+/-t), t=(sqrt(7)-1)/4, in its appropriate
orientation. Different orientations have nominal
separation in (.82,.83) or above 1.16, so even
after .06 total error they cannot coexist: the
first lies strictly between r and 1 and the
second is above 1. In any one orientation the
two nominal diameter ties (to fixed pins) are
forced by 1-.030-.016>r. Their signed inner
intersection is unique.

2. Matching: all count hypotheses survive.

The four cardinal clusters have radius .082,
and the optional fifth pin has error <.030.
The central radius .285 implies no diameter ties
to any site (the fifth pin has nominal norm <.59).
The central lens has diameter <.570<r and contains
the origin in its interior (core norms <.620).
Opposite cardinal clusters are all diameter-tied
since 1-.164>r, so at least one in each opposite
pair is a singleton. This follows from the two
unit-circle intersections of any two points in
one cluster being more than 1 apart. A nonsingle
cluster lies on its arc around that opposite
singleton, with unit radial deviation <=.164,
including between the extreme sites. Adjacent
clusters have mutual distances <.708+.164<1.
Their squared-distance derivative divided by 2
has nominal magnitude .5 and error bounded by
.164+.708*.164<.5. Thus it is strictly monotone
in each angular variable as in 1ce7e5a.
A central site's squared-distance function on the
same arc has second derivative divided by 2 at
least .5-(.285+.082)-.5*.164>0. Only arc extremes
can support a central r-contact. Fifth-to-cardinal
lengths are either 1 (nominal 1, error <=.112) or
below .43+.112. No fifth-to-cardinal r-pairs.

Some matching cross distance e is below r, since
all four equal to r would force r=1/sqrt(2) by
the length between the two radius-r circle
intersections of the horizontal pins. Every such
e exceeds .70710-.016>.690. At each central
point the nearer nominal horizontal and vertical
pins have distances <=sqrt(.25+.285^2), so their
two clusters are below .690 after adding .082.
There are no core fifth-pairs at e, and within-cluster
cardinal distances are <.164. Together
with the same forward-cap two-contact lemma for
boundary isolates, these are exactly the incidence
hypotheses of 1ce7e5a. Explicitly, with k0 cardinal
sites, p=0 or 1 fifth site, k=k0+p and z interior
central sites, richness gives k+z<=3+min(k,6+p).
Adjacent core pairs contribute <=k0 at e, boundary
central pairs to core <=2k, and interior central
pairs to core <=(4+p)z. Hence m(e)<=30 when p=0
and <=35 when p=1, as before.

3. Double-star replacement constants.

In the construction of 63976f7 let psi=2asin(r/2),
which is <45 degrees. The leaf-angle cosines lie
in [.7465,11/12]. The lower bound follows from
cos(psi)=1-r^2/2. The upper bound uses the same
cross-pair comparison with one maximal leaf angle:
 .25+sqrt((1-r^2/4)*(1-1/(4r^2)))<11/12,
by bounding the first factor by 7/8 and substituting
r=.712 in the second. On [.7465,11/12] the
concavity estimate sqrt(1-t^2)>=1.859-1.6*t holds
by endpoint squaring. The squared-disk averaging
argument of 63976f7 therefore gives
 y>=1.059-(.8+sqrt(3)/2)*r >-.128
for the four-disk isolate lens K. (The intercept
has decreased by .001; the optimizing average of
cosines remains at most (1+r)/2.)

When the higher of two lens sites has y<=.4, the
pair's coordinate differences are <=.424 and <.528,
by x in [1-r,r]. Otherwise the higher point has
horizontal coordinate between
  1-sqrt(r^2-.16) and sqrt(r^2-.16).
The differences are <.302 and <.635, using
sqrt(r^2-.16)<.590 and sqrt(r^2-.25)<.507.
Both diagonals have square <1/2. Thus diam K<r.
The lens perimeter is at most twice the sum of
its coordinate ranges, hence below 3 using width
.424 and height 1.014. At n>=35 the previously
proved contact counts leave at least 29 boundary
isolates and at most one interior isolate. The
short-chord conditions 3/29<1-r and
3/29<sqrt(3)*r-1 still hold, and 1-r^2<r still
holds for the two-leaf count. All remaining steps
of 63976f7 apply.

4. Assembly.

By the same diameter-graph classification, diameter
triangles are excluded by a5fa6e0; stars are covered
by 373a4f5; a bare diameter C5 is covered through
225/247 for n>=35 by 592e003. We have widened the
two branches that previously limited the general
cutoff. The squared margin is .006944, compared to
1/576 before.

Proof dependencies on research (partial):
https://github.com/1337isnot1337/solved-conjectures/commit/63976f72110be3a4d037fc278d004f36a68a6fb9
https://github.com/1337isnot1337/solved-conjectures/commit/1ce7e5a6f384275ba3b5c8c49b2ae5f49fe1ca22
https://github.com/1337isnot1337/solved-conjectures/commit/e7767197f344c8ae6cbecec6ace9ab1956d8a934
https://github.com/1337isnot1337/solved-conjectures/commit/592e0032b52ff56b2e9c07b7c15d76e28e5f1991

Run: node effective_cutoff_089_over_125.mjs
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,R=71200n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(q(R)-S/2n===69440000n);
ok(q(R)-S/2n<700n*M);
ok(q(99990n)<S-4n*q(700n));
ok(101400n*M+1400n*99990n<103000n*99990n);
ok(16n*(4n*S+q(103000n))<81n*S);
ok(9n*700n<4n*1600n);
ok(R+1600n===72800n);
ok(2n*q(70710n)<S&&2n*q(70800n)>S);
ok(q(28500n)+S/4n+28500n*70710n>q(72800n));
ok(q(72800n)-q(98400n)+S/2n<6200n*M);
ok(q(1600n)+q(7800n)<q(8200n));
ok(70710n-1600n>69100n&&70800n+1600n===72400n);
ok((4n*q(137000n)+S)*q(69100n)>4n*q(S));
ok(5n*q(72400n)<4n*S);
ok(1600n*187000n<3000n*M);
ok(82000n-6000n>R&&83000n+6000n<M&&116000n-6000n>M);
ok(M-3000n-1600n>R);
ok(140000n-3000n-1600n>M);
ok(28500n+62000n<M&&62000n<R&&2n*28500n<R);
ok(M-16400n>R&&70800n+16400n<M);
ok(16400n*M+70800n*16400n<S/2n);
ok(28500n+8200n+8200n<M/2n);
ok(M-11200n>R&&43000n+11200n<69000n);
ok(70710n-1600n>69000n);
ok(S/4n+q(28500n)<q(69000n-8200n));
ok(2n*q(R)<4n*(M-74650n)*M);
ok(2n*q(74650n)>S);
ok(7n*9n*(4n*q(R)-S)<4n*8n*4n*q(R));
for(const [a,b] of [[1493n,2000n],[11n,12n]])
  ok(q(1859n*b-1600n*a)<1000000n*(b*b-a*a));
ok(q(86610n)>3n*S/4n);
ok(105900n*M-166610n*R> -12800n*M);
ok(2n*R-M===42400n);
ok(q(59000n)>q(R)-q(40000n));
ok(q(50700n)>q(R)-S/4n);
ok(q(42400n)+q(52800n)<S/2n&&q(30200n)+q(63500n)<S/2n);
ok(2n*(42400n+101400n)<3n*M);
ok(3n*M<29n*(M-R)&&2n*q(32n)<3n*q(29n));
ok(576n*(q(R)-S/2n)>S);
ok(R*247n<225n*M);
let j=0;
for(let p=0;p<=1;p++)for(let k0=4;k0<=12;k0++)for(let z=0;z<=5;z++){
 const h=k0+p;if(h+z>3+Math.min(h,6+p))continue;
 assert(k0+2*h+(4+p)*z<=(p?35:30));j++;
}
console.log({exactScalarChecks:k, incidenceBudgets:j});
