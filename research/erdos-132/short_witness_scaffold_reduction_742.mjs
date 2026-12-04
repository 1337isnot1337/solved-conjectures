/*
Erdős dot 2 | #132 | PARTIAL REDUCTION AT .742

The unrestricted Erdős–Pach conjecture (Erdős–Fishburn Conj. 4)
says every n>=5 distinct planar sites determine a positive
subdiameter distance realized by at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

For n>=54 and r=runner-up/diameter in (.7417,.742], any
counterexample must have the exact symmetric four-pin
diameter matching scaffold from e967e89, with at most
one reflected extra cardinal site and one fifth pin.
There is no other subdiameter distance between adjacent
cardinal clusters except r and e=1/r-r. What remains
is the combined boundary/interior incidence count in
this rigid branch. This is not an improved general cutoff.

1. Extend the matching STRUCTURE, not witness exclusion.
Normalize diameter 1. As in 97495bc, the older branches
are settled here, leaving a triangle-free induced matching.
Set R=.742, D=.050564, delta=r^2-.5<=D. In the horizontal
EW frame write N=m+v/2, S=m-v/2, v_y>0. The same
matching bounds give v_y>.99487, |m_y|<.05597, |m|<.0755,
|v_x|<=2D, and S=(x,-j) has .44663<j<.54824,
|x|<.10113. The lower j follows by subtracting the
bound .54824 on N_y from v_y. The two EW disks give
|N_x|+N_x^2+N_y^2<=r^2-.25, and similarly for S.

For the site P=(-.5+s,t) singly tied to E, the west
branch still follows from |P-m|<.54824 (the other
branch would force |t|>.99 against |t|<.605).
The transverse inequality of 97495bc gives
 |t|<.206, s<.022, |P-W|<.2072.
Opposite clusters are completely diameter-tied by
longitudinal gap >.956; one per axis is singleton.
Adjacent distance-square increase relative to the
fixed W is less than .022*(1+.10113)+2*.206*.54824
and hence keeps the distance below 1. Its strict
angular derivative sign follows by using |Q_y|>
.44663-.2072=.23943, cos(theta)>.9785, and
|E_x-Q_x|<.551 for the adjacent Q in the EW lens.

The outer double-tie root at E,S is excluded since
f(l)>1.25 and its x-coordinate exceeds .5. The inner
one has y>.206, hence the same monotonicity holds along
each near cardinal arc. Far inheritance follows from
1-2*.206>R^2 and makes both far clusters singleton.

Unique fifth pin: same and opposite orientations are
handled as before. For adjacent orientations we need
the Jensen chord bound of 97495bc with better correlation:
  2j*sqrt(1/(j^2+.25+x^2)-.25)-.5.
If j>=.4485, use j=.4485 and |x|=.10113.
If j<.4485 but |x|<=.092, use .44663 and .092.
Both give >R. In the remaining case, N_y=v_y-j>.54637,
so the two EW disks imply |N_x|<.0021. With |S_x|>.092,
we get |m_x|>.04495; also m_y>.048935. Thus |m|^2>.0044.
The averaged cross inequalities (af4e544) give
|v_x|,|S_x|<=2(delta-|m|^2)<.09233.
Consequently v_y>.99572 and j>.44748.
The Jensen bound at .44748 and .09233 also exceeds R.
All comparisons use the same increasing lower bound
in j on this band. Hence adjacent orientations would
create the forbidden diameter triangle.

The near fixed fifth chord is <.543 by the correlated
angle formula of 90c3e6d at a=.602, j=.44663: the
cosine of the upper comparison angle is
 > .602/2+.92710*.59583 > 1-.543^2/2.
The whole monotonicity box .398<a<.602, .44663<j<.54824
satisfies 4j^2>(a^2+j^2)^2.

The centered estimate from 8aab190 gives central norm
<.347 using coefficient .6703, drift .0755 and D/2.
In the bisected frame angular pin error <.02549, total
error <.064 and F norm <.640 by the normalized-vector
identity of 90c3e6d (anchor cross lengths >.590,
h<.956, |h-a0|<.603, |n-n0|<.199).
Cardinal norm <.560, so central sites have no diameter
ties and the full core-lens center is in its interior.
For central half differences w, the earlier centered
pair estimate |w|^2+.6703*|w|<=r^2-.25 gives |w|<.311.
In particular the central lens has diameter <.622.

2. If any adjacent e lies in (.622,r), it is a witness.
All large-distance incidence inequalities of 577c5e6
apply individually to such e: no central-central,
same-cluster or fixed-near fifth occurrence. Let k be
core size and z interior central count. With no fifth,
r richness yields k+z<=9, z<=3; adjacent core m(e)<=k,
mixed boundary <=2k, and mixed interior <=6z (at most two
nonsingle circles). Thus m(e)<=36.

With a fifth, write a,b for sizes of its two near
clusters, k=a+b+3, u for the number of nonsingle near
clusters, and H=3+min(a,2)+min(b,2) active disks at most.
If j<=4 adjacent core r-pairs and f<=u near fifth r-pairs,
r richness forces 0<=z<=H+j+f-k-1. In particular k<=12.
A fixed adjacent length occurs at most 3+min(a,b)
times: the near-near strict matrix contributes at
most min(a,b), and the other three adjacent matrices
at most one each. At most u-f fifth pairs can occur at
this e, by near-arc monotonicity and exclusion of the
two near fixed pins. Mixed boundary contributes <=2k.
Each interior site has <=5+u core e-neighbors (five
pin/cluster slots and one extra per nonsingle arc).
Hence m(e)<=3+min(a,b)+u-f+2k+(5+u)*z <=54, as
the exact incidence replay confirms. A counterexample
with n>=54 cannot have such a long adjacent length.

3. If no long adjacent length exists, the scaffold
is forced by consistency across ALL transversal matchings.
Each choice of one site per cardinal cluster is an induced
diameter matching. Its four squared cross lengths sum
to at least 2. Since 2*.622^2+2*R^2<2, at most one
cross of any transversal can be <=.622. At least one
must be strictly below r, since four r crosses force
the square ratio r=1/sqrt(2) by equal-radius intersections.
Therefore exactly one cross of every transversal is
short (<=.622) and the other three equal r.

Each cluster now has size at most two. With its two
neighboring sites fixed, strict monotonicity permits
at most one r entry towards each of those sites;
with three choices, one choice would give two short
crosses in the same matching. If two clusters are
nonsingleton, they must be adjacent, both of size two.
Let S_ij be the short-edge indicator of their 2x2
adjacent matrix, with the two opposite cluster sites
fixed. The unique-short rule says
  S_ij + A_i + B_j + C = 1
for the other three cross indicators. Thus S has
zero mixed difference. But the strict row/column
ordering permits at most one r entry, because the
maximum is unique after orienting both orders.
Exactly one r gives a nonzero mixed difference.
If there is none, S is all ones and the neighboring
distances to each opposing fixed side are all r,
contradicting strict monotonicity as one index varies.
So there is at most one extra cardinal site.

For a transversal, call the short cross AC, with
opposite diameter endpoints B,D. Put B,D at (+/-r/2,0),
as BD is one of the r crosses. The equations |A-B|=1,
|A-D|=r give A_x=-(1/r-r)/2 and |A_y|=sqrt(1-1/(4r^2)).
The symmetric equations give C_x=(1/r-r)/2 and the
same absolute height. They must be on the same side
because two opposite heights already differ by >1.
Shift vertically to obtain exactly the scaffold from
e967e89, with sole short cross e=1/r-r. Thus all
transversals have the same short length, not just
a short length below the .622 cutoff.

If an extra cardinal site exists, both its opposite
fixed pin's adjacent crosses must be r: otherwise the
unique short would be fixed and the two sites would
have equal distances to both their neighboring fixed
pins, violating strict monotonicity. The two short
crosses of the two transversals must therefore swap the
neighbor they use, again by monotonicity. The two
labeled scaffolds are congruent by the calculation
just made; the isometry swapping the two neighboring
pins and fixing the opposite pin is reflection in
their perpendicular bisector. Those shared sites
are noncollinear since the opposite pin is at distance
r from each end of their unit edge. Hence the extra
cardinal site is exactly the reflection of the first.

Remaining gap: an r-rich placement of central points
in this four-, five-, or six-pin normal form can still
have arbitrarily many central boundary witness pairs,
as e967e89 shows. A bound joint with mixed contacts is
needed; the previous constant-origin-count strategy
cannot establish a general theorem at .742.

Run: node short_witness_scaffold_reduction_742.mjs
https://github.com/1337isnot1337/solved-conjectures/commit/97495bceb7ebee7aa101d6cc07be12c6fcbe8521
https://github.com/1337isnot1337/solved-conjectures/commit/e967e89e4f369dc2984e39f3a202f4fd9c7139a1
https://github.com/1337isnot1337/solved-conjectures/commit/577c5e64a238316a7d20fe63b1be61dcde6bc769
*/
import assert from "node:assert/strict";
const M=1000000000n,S=M*M,R=742000000n,D=50564000n,q=x=>x*x;
let scalar=0;const ok=b=>{assert(b);scalar++;};
ok(q(R)-S/2n===D*M && q(994870000n)<S-4n*q(D));
ok(D*(M+2n*D)<55970000n*994870000n && q(D)+q(55970000n)<q(75500000n));
ok(q(548240000n)>q(R)-S/4n && 994870000n-548240000n===446630000n);
ok(2n*D<101130000n && D+548240000n<599000000n && 55970000n+548240000n<605000000n);
ok(q(990000000n)+q(99000000n)<S);
ok(q(206000000n)+2n*(994870000n-111940000n)*206000000n>8n*D*M);
ok(q(978000000n)+q(206000000n)<S && q(22000000n)+q(206000000n)<q(207200000n));
ok(956000000n>R && q(R)+22000000n*(M+101130000n)+2n*206000000n*548240000n<S);
ok(q(978500000n)+q(206000000n)<S && M/2n+D<551000000n);
ok(446630000n-207200000n===239430000n && 239430000n*978500000n>551000000n*206000000n);
ok((4n*q(1250000000n)+S)*q(R)<4n*S*S);
ok(398870000n*M+2n*446630000n*1250000000n>S);
ok(398870000n*1250000000n-548240000n*M/2n>206000000n*M);
ok(q(R)+2n*206000000n*M<S);
ok(994870000n-448500000n===546370000n &&
   q(R)-S/4n-q(546370000n)<2100000n*M);
ok((92000000n-2100000n)/2n===44950000n && 994870000n/2n-448500000n===48935000n);
ok(q(44950000n)+q(48935000n)>4400000n*M && 2n*(D-4400000n)<92330000n);
ok(q(995720000n)<S-q(92330000n) && 995720000n-548240000n===447480000n);
for(const [j,x] of [[448500000n,101130000n],[446630000n,92000000n],[447480000n,92330000n]]){
 const J=q(j),B=S/4n+q(x),T=J+B;
 ok(J*(4n*S-T)>q(R+M/2n)*T && 4n*B*S>q(q(548240000n)+B));
}
ok(q(548240000n)<3n*q(398000000n));
const J=q(446630000n),L2=q(602000000n)+J;
ok(4n*J*S>q(q(602000000n)+q(548240000n)));
ok(4n*q(927100000n)+L2<4n*S && q(595830000n)*L2<J*S);
ok(602000000n*M/2n+927100000n*595830000n>S-q(543000000n)/2n);
ok(2n*q(670300000n)<(M-2n*D)*M);
ok(2n*(q(347000000n)+(670300000n-75500000n)*347000000n-q(R)+S/4n)>D*M);
ok(M*M<1008000000n*994870000n && 504000000n*D<25490000n*M && 25490000n+37750000n<64000000n);
ok(8n*q(353500000n)<S && 8n*q(354000000n)>S && 2n*q(707100000n)<S);
ok(q(590000000n)<2n*S-3n*q(R) && 4n*q(956000000n)+q(590000000n)>4n*S && 956000000n-353500000n<603000000n);
ok(q(128000000n)*S<q(199000000n)*590000000n*707100000n);
ok(q(603000000n)*S+354000000n*956000000n*q(199000000n)<q(640000000n-25490000n)*S);
ok(S/4n+22000000n*M<q(560000000n-37750000n));
ok(347000000n+640000000n<M && 640000000n<741700000n);
ok(q(311000000n)+670300000n*311000000n>q(R)-S/4n);
ok(2n*q(622000000n)+2n*q(R)<2n*S);
let budgets=0,maximum=0;
for(let a=1;a<=8;a++)for(let b=1;b+a<=9;b++){
 const k=a+b+3,u=Number(a>1)+Number(b>1),H=3+Math.min(a,2)+Math.min(b,2);
 for(let j=0;j<=4;j++)for(let f=0;f<=u;f++)for(let z=0;z<=H+j+f-k-1;z++){
   const bound=3+Math.min(a,b)+u-f+2*k+(5+u)*z;
   assert(bound<=54); maximum=Math.max(maximum,bound); budgets++;
 }
}
assert(maximum===54);
console.log({scalar,budgets,maximum});
