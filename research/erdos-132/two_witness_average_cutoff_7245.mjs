/*
Erdős dot 2 | #132 | PARTIAL THEOREM

The Erdős–Pach conclusion holds for every n>=35
whenever runner-up/diameter <=1449/2000=.7245.
The prior cutoff for these orders was .7225.
This is not a full resolution.

Full target (Erdős–Fishburn Conjecture 4):
every n>=5 distinct planar sites determine a
positive subdiameter distance realized by at most n
pairs. https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

Normalize diameter to 1, write r for runner-up.
Only 1/sqrt(2)<r<=.7245 is needed. The induced
matching branch is the only branch needing a new
argument in this range. Exclude diameter triangles
by the prior a5fa6e0. Start with the model-square
and coordinate-strip arguments of 037ad56.

1. Wider near-square constants.

With delta=r^2-1/2<.02491 the two-sided matching
bound yields v_y>.9987, |m_y|<1.052delta,
|m|<1.452delta. Bisect the midpoint and orientation
errors as before: the angular pin error is
<.501delta and total fixed-pin error is <.0306.

A point with no fixed-pin diameter tie (or any
point of the fixed-pin r-disk lens) is within
.7551 of the four model pins and has norm <.315,
from .315^2+1/4+.315/sqrt(2)>.7551^2. For a point
with a single fixed-pin diameter tie, as in 037ad56
use s>=-.0306 and
  s+|y| <= .7551^2-.9694^2+.5 <.1305
in the rotated coordinate frame at its assigned
opposite cluster. Thus the cluster radius .165
suffices (for s<0 use sqrt(.0306^2+.1611^2)).
Every cardinal site is unit-tied to the fixed
opposing pin from its assignment, including the
four original fixed pins themselves.

For a double tie the adjacent two-circle estimate
uses midpoint error <.501delta and relative
displacement <.0612; the interpolation length is
in (.6459,.770). The usual derivative bound is
<1.47, giving intersection error <.103. The
outer root is still impossible (it starts >1.4
from the opposite model pin). The inner root is
the fifth pin, unique by 00524b9 in this entire
range. Its nominal norm is <.582, so core norms
are <.685 and all central distances to core are
strictly below 1. Thus noncore sites are central
diameter isolates and lie in the full core lens;
that lens contains the origin inside and has
diameter <.630. It is contained in the same
central disk by the four fixed-pin constraints.

For a site near W, its exact unit tie to fixed E
gives the strip
  -.5306 < x < -.45,   |y|<.165,
using sqrt(1-(.165+.0306)^2)>.9806, as in 037ad56.
Reflections and rotations give all four strips.
Opposite clusters are entirely diameter-tied by
the primary-coordinate gap >.9, and at least one
cluster on each opposite axis is singleton.
Adjacent cluster lengths are <1 by bounding each
coordinate difference by .6956. The singleton
anchor of a nonsingle cluster is a fixed pin, so
the old angular monotonicity estimate uses
  (.0306+.165)*(1+.708)<.5.
The new convexity lemma of 26c6cf7 still gives
only extremal contacts to nonsingle clusters from
central sites. The fifth pin is tied to the two
nominally far clusters (1-.165-.103>r); its two
nominally near clusters have lengths
<.422+.165+.103=.690<r. Thus nothing changes in
the rich runner-up charge: for total core size
k, optional fifth-pin indicator p and interior
central count z, it is still
  k+z<=3+min(k,6+p); in particular z<=3.

2. Every adjacent length is eligible as a witness.

This is stronger than bounding just the four
fixed-pin cross distances. Any choice of one
site in each cardinal cluster is an induced
diameter matching: opposite pairs are 1 and
adjacent pairs are below 1 by the strips.
Hence every adjacent length e has e^2>=2-3r^2,
using the sum of squared cross lengths >=2 as
in 037ad56. Throughout the interval e>.6521.
In particular no such e occurs in the central
set or within a single cardinal cluster.
No fifth-to-far-cluster pair realizes it either.
For each e<r, the adjacent core count is at most
k-p, by monotonicity. Fifth-to-near-cluster pairs
can now realize e, but at most four do: each of
the two relevant clusters lies on a unit circle
or is a singleton, so a radius-e circle intersects
it in at most two points. The boundary-to-core
count remains at most 2k by the forward-cap lemma.
What remains is to choose e well.

3. Two distinct witness lengths, or small core.

Let L be the distinct adjacent lengths strictly
below r. It is nonempty: otherwise the original
matching would have all four cross distances r,
which is possible only at the square ratio.
If at least two lengths e1,e2 lie in L, each
interior site has at most k combined edges to
the core over those lengths (each pair has
only one length). Choose the length with at
most floor(k*z/2) interior mixed occurrences.
With p=1 its multiplicity is bounded by
  3k-1+4+floor(k*z/2) <=35
using z<=3 and k+z<=10, checking z=0,1,2,3.
With p=0 omit the +4, giving at most 28 because
k+z<=9. This averaging avoids the coarse
single-length interior degree bound.

If L={e}, then each adjacent pair of clusters
uses only distances e and r. Strict monotonicity
in a nonsingle cluster with any adjacent site
forces that cluster to have size at most two.
There cannot be two nonsingle clusters: if
opposite, this violates the singleton result;
if adjacent, their 2-by-2 distance matrix strictly
increases along a three-entry chain after ordering
the rows and columns in their monotone directions.
This would give at least three distinct lengths.
Thus there are at most five cardinal sites, so
k<=6. Each of the four adjacent cluster pairs
has at least one singleton, and so at most one
edge at e, by monotonicity. The fifth pin is too
close to both near fixed pins to realize e with
them (.422+.103+.0306<.6521), and has no e-pair
to its far clusters. With at most one extra
cardinal site there is at most one fifth-to-core
pair at e. Therefore
  m(e)<=4+1+2k+kz<=35.
In both cases the rare length is established.

4. Assembly.

The classification in 63976f7 covers all other
branches by a5fa6e0 (triangles), 373a4f5 (stars),
592e003 (bare C5), and dde6913 (double stars).
This raises the general cutoff for n>=35. The
current first limitation for a further increase
is proving the central/fifth separation without
using the sum of the two radii; beyond the new
cutoff that coarse sum reaches 1.

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/037ad56e677f0edb88a59523524899622e12452e
https://github.com/1337isnot1337/solved-conjectures/commit/26c6cf7cb2edd35755e65d52def30355c4c22ecd
https://github.com/1337isnot1337/solved-conjectures/commit/00524b96be43f741a9ba867a4e42d41205bef46a

Run: node two_witness_average_cutoff_7245.mjs
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,R=72450n,d=2491n,E=3060n,q=x=>x*x;
let k=0;const ok=b=>{assert(b);k++;};
ok(q(R)-S/2n<d*M);
ok(q(99870n)<S-4n*q(d));
ok((M+2n*d)*M<105200n*99870n);
ok(S+q(105200n)<q(145200n));
ok(M*M<100200n*99870n);
ok(122700n*d<E*M);
ok(R+E===75510n);
ok(2n*q(70710n)<S&&2n*q(70800n)>S);
ok(q(31500n)+S/4n+31500n*70710n>q(75510n));
ok(q(75510n)-q(96940n)+S/2n<13050n*M);
ok(q(E)+q(16110n)<q(16500n));
ok(70710n-2n*E===64590n&&70800n+2n*E<77000n);
ok((4n*q(147000n)+S)*q(64590n)>4n*q(S));
ok(5n*q(77000n)<4n*S);
ok(50100n*d+147000n*2n*E<10300n*M);
ok(140000n-10300n-E>M);
ok(q(264600n)>7n*S&&2n*q(41150n)<q(58200n));
ok(58200n+10300n+31500n===M&&68500n<R&&63000n<R);
ok(q(98060n)+q(19560n)<S&&98060n-53060n===45000n);
ok(90000n>R&&2n*q(69560n)<S);
ok(19560n*(M+70800n)<S/2n);
ok(M-16500n-10300n>R&&42200n+16500n+10300n<R);
ok(q(65210n)<2n*S-3n*q(R)&&42200n+10300n+E<65210n);
ok(R>72250n&&R<73100n);
let budgets=0;
for(let p=0;p<=1;p++)for(let k0=4;k0<=12;k0++)for(let z=0;z<=5;z++){
 const h=k0+p;if(h+z>3+Math.min(h,6+p))continue;
 const b=3*h-p+4*p+Math.floor(h*z/2);
 assert(b<=(p?35:28));budgets++;
 if(k0<=5)assert(4+p+2*h+h*z<=35);
}
console.log({exactInequalities:k,incidenceBudgets:budgets});
