/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For every n>=35 the Erdős–Pach conclusion holds
when runner-up/diameter <=.731. This closes orders
35–40 at the .731 cutoff of 999dec4. No unrestricted
resolution or change at orders below 35.

Full target (Erdős–Fishburn, Conj. 4): every set
of n>=5 distinct planar sites determines a positive
subdiameter distance realized by at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

Normalize diameter to 1, write r for runner-up,
and assume .7265<r<=.731 (8c34124 covers the
lower range). Work in the matching geometry
already proved in 999dec4. Recall:
* Four cardinal clusters, optional unique fifth
  pin, and central isolates. Opposite clusters
  are diameter-tied. Adjacent cluster distances
  are below 1 and strictly monotone in each
  nonsingle arc angle, with at most one r-pair
  per adjacent pair of clusters.
* If present, the fifth pin is diameter-tied
  to its two far cardinal clusters, which are
  singleton. In each of the two near clusters
  the fifth-pin distance is strictly monotone.
* Every adjacent length e is >.6300 (using the
  cross-square sum), with no central-central or
  intracluster occurrences, and at most 2k
  central boundary occurrences if k is core size.
* The two fixed near pins are at distance <.6300
  from the fifth pin. The core lens count allows
  at most one boundary contact per boundary site
  plus one surplus for each active radius-r disk.
  Only the extreme sites of a nonsingle cluster
  can supply an active disk.

We strengthen the multiplicity count, not the
bounds used in this classification.

1. Fifth present, at least two witness lengths.

Write a,b for the sizes of the two near clusters.
The far ones are singleton, so k=a+b+3. Let j
be the number of adjacent-cluster r-pairs (<=4)
and f the number of fifth-to-near r-pairs.
Then f<=number of near clusters with size>1,
since fixed near pins are too close, and
monotonicity allows at most one per cluster.
Let H=3+min(a,2)+min(b,2), an active disk upper
bound including the two far pins and the fifth.
If r is rich then the interior count z satisfies
  z <= H+j+f-k-1,
since m(r)<=number of boundary central sites+H+j+f.

Let L be the set of adjacent lengths below r,
and q=|L|. The a-by-b near-near distance matrix
is strictly increasing along rows and columns
after monotone orientation of both index orders.
A maximal monotone chain has a+b-1 entries,
at most one of which is r. So q>=a+b-2.
By hypothesis q>=2.

The total adjacent core edge count over L is
exactly (a+1)(b+1)-j (four adjacent cluster
pairs of sizes ab,a,b,1). The total fifth mixed
core count over L is at most a+b-2-f: omit
the two fixed near pins and all f runner-up
edges. The total core-to-interior count over L
is at most kz, by disjointness of the labels.
Thus some e in L has
  m(e) <= 2k + floor(((a+1)(b+1)-j+a+b-2-f+k*z)/q).
For r-rich configurations k<=12 by z>=0,
H<=7, j<=4, f<=2. The arithmetic replay checks
all a,b>=1 with a+b<=9, all the above bounds
on j,f,z, and q replaced by max(2,a+b-2).
The maximum of the right-hand bound is 34.
This is only a finite check of the incidence
inequality, not enumeration of point sets.

When no fifth pin exists, the old two-witness
bound already gives m(e)<=28 from k+z<=9
and z<=3. A witness exists: if all the fixed
cross lengths are r then the equal-radius
intersection formula forces the square ratio.

2. Single witness: forbid the extra fifth r-pair.

If there is only one witness length e<r, each
adjacent cluster pair uses the alphabet {e,r}.
The strictly monotone matrix argument of 76efc3a
gives at most one nonsingle cluster, with size
at most two. If no extra cardinal site or no
fifth pin exists the old bound already suffices.
Otherwise let the extra site W1 and the fixed
pin W0 be in a near cluster (the far clusters
are singleton). Put E=(.5,0), W0=(-.5,0),
and use S=(x,-j0) for the chosen fixed fifth
anchor on the other axis, with N the other
endpoint of its diameter. This is the original
unbisected frame. The proof of 00524b9 gives
|x|<.069 and .461<j0<.54. The fifth is unit-tied
to E and S.

First sharpen the fixed short length |F-W0|.
Its chord angle at E is alpha-gamma, where
  alpha=acos(|ES|/2), gamma=atan(j0/(.5-x)).
This follows from the same inward root choice
as 00524b9, using the ray from E to S and
rotating away from the lower half-plane.
The angle is positive: alpha>pi/3 since
|ES|<=r<1; gamma<pi/3 since .54/.431<sqrt(3).
It is at most acos(.315)-atan(.461/.569),
since |ES|>.6300 and gamma is at least the
displayed lower bound. The cosine of this
last angle exceeds
  .315*.776 + .949*.629 > 1-.57^2/2.
Here .776 and .629 are strict lower bounds for
the cosine and sine of atan(.461/.569), and
sqrt(1-.315^2)>.949. Thus |F-W0|<.57.

Next let dvec=W1-W0 and v=N-S, a unit vector.
On the E-unit circle the chord dvec has horizontal
component of magnitude |dvec|^2/2. From 999dec4
we have |dvec|<.2575 (cluster radius .215 plus
fixed pin error .0425); this distance bound is
coordinate-invariant. So its vertical component
is larger in magnitude than .991*|dvec|.
Together with v_y>.9976 and |v_x|<.06874,
  |dvec dot v| > .97*|dvec|.

For both N and S, the distances to W0,W1 are
one e and one r by strict monotonicity. The two
squared-distance differences must have opposite
signs: if they coincided, subtracting the two
differences would give dvec dot v=0. Subtraction
with opposite signs instead gives
  |dvec dot v| = r^2-e^2 <= 4r^2-2,
using e^2>=2-3r^2. Thus |dvec|<.142 through
r=.731. We obtain
  |F-W1|<.57+.142=.712<r.
No fifth-to-core runner-up edge remains.
Consequently z<=3, and the old single-witness
budget is at most 4 adjacent +1 fifth +12
boundary +18 interior =35.

This proves the matching branch for n>=35 at
.731. Diameter triangles were excluded separately,
and 63976f7, 373a4f5, 592e003 and dde6913 give
the remaining branches and classification.

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/999dec44efe97dd02835f09d8f36afd5aae605a2
https://github.com/1337isnot1337/solved-conjectures/commit/00524b96be43f741a9ba867a4e42d41205bef46a
https://github.com/1337isnot1337/solved-conjectures/commit/8c341247d0a8ee88d53bd4d2263fd39bc283ce13

Run: node all_witness_budget_cutoff_731.mjs
*/
import assert from "node:assert/strict";
const M=100000n,S=M*M,R=73100n,q=x=>x*x;
let exact=0;const ok=b=>{assert(b);exact++;};
const hyp=q(46100n)+q(56900n);
ok(q(77600n)*hyp<q(56900n)*S);
ok(q(62900n)*hyp<q(46100n)*S);
ok(q(94900n)+q(31500n)<S);
ok(31500n*77600n+94900n*62900n>S-q(57000n)/2n);
ok(q(54000n)<3n*q(43100n));
ok(q(99100n)+q(12875n)<S);
ok(99100n*99760n-12875n*6874n>97000n*M);
ok((4n*q(R)-2n*S)*M<97000n*14200n*M);
ok(57000n+14200n<72650n);
let budgets=0,max=0;
for(let a=1;a<=8;a++)for(let b=1;a+b<=9;b++){
  const k=a+b+3,H=3+Math.min(a,2)+Math.min(b,2);
  const q=Math.max(2,a+b-2);
  for(let j=0;j<=4;j++)for(let f=0;f<=Number(a>1)+Number(b>1);f++)
    for(let z=0;z<=H+j+f-k-1;z++){
      const bound=2*k+Math.floor(((a+1)*(b+1)-j+a+b-2-f+k*z)/q);
      assert(bound<=34);max=Math.max(max,bound);budgets++;
    }
}
assert(max===34);
console.log({exact,budgets,max});
