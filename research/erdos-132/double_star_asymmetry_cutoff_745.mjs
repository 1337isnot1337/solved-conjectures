/*
Erdős dot 2 | #132 | PARTIAL THEOREM

The diameter double-star branch of Erdős–Pach
holds for n>=35 and runner-up/diameter <=.745.
The previous double-star cutoff was .731.
The general cutoff remains .731, because induced
diameter matchings still need separate work.

Full target (Erdős–Fishburn, Conj. 4): for every
n>=5 distinct planar sites there is a positive
subdiameter distance realized at most n times.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

Normalize diameter to 1. The earlier double-star
proof applies through r=.731. For .731<=r<=.745,
use centers (0,0),(1,0) and extreme leaves
P=(1-cos(alpha),sin(alpha)), Q=(cos(beta),sin(beta)).
As in 63976f7, the positive leaf angles are at most
psi=2 asin(r/2)<45 degrees and all isolates belong
to the intersection K of four radius-r disks about
the centers and these two leaves. We sharpen its
lower height bound by retaining the constraint
on how asymmetric the extreme leaves can be.

1. Leaf asymmetry is controlled by the cross length.

Let c=(cos(alpha)+cos(beta))/2 and H be the
midpoint height of P,Q. Put mu=(alpha+beta)/2,
nu=(alpha-beta)/2. Then
  c=cos(mu)*cos(nu), H=sin(mu)*cos(nu),
and the absolute difference of leaf heights is
2c*|tan(nu)|. Their horizontal distance is 2c-1.
Their distance is <=r, hence
  (2c-1)^2+4c^2*tan(nu)^2<=r^2.
In particular c<=(1+r)/2 and, with A=4c+r^2-1,
  H^2=1-c^2-sin(nu)^2 >= c^2*(4/A-1).
The latter follows by bounding sin(nu)^2 by
[r^2-(2c-1)^2]/[4c^2+r^2-(2c-1)^2].
Averaging squares in the P- and Q-disk constraints
therefore bounds the y-coordinate of all of K by
  y >= G(c)=c*sqrt((4-A)/A)-sqrt(r^2-(c-.5)^2).
This uses the lower bound 2c-1 on the leaf distance
in the averaged disk radius. The gain over the
previous linear secant is that at the maximal
c=(1+r)/2 this height estimate permits no
asymmetry at all.

2. Minimize the lower height bound.

We verify G is strictly decreasing for the needed
interval 1-r^2/2<=c<=(1+r)/2. The derivative of
the first term of G is
  (A*(4-A)-8c)/(A^(3/2)*sqrt(4-A));
the derivative of the negative radical is
  (c-.5)/sqrt(r^2-(c-.5)^2).
For .731<=r<=.745, the c domain is contained in
[.722,.873]. Partition this fixed interval into
151 exact subintervals of length .001. In one
subinterval [l,u] use A_l=4l+.731^2-1 and
A_u=4u+.745^2-1. Since A_l>2 and A_u<4, the
negative first derivative has magnitude at least
 [8l-A_l*(4-A_l)]/sqrt(A_u^3*(4-A_l)).
Meanwhile the positive second derivative is
at most (u-.5)/sqrt(.731^2-(u-.5)^2).
The included integer comparisons square these
positive quantities and verify the first lower
bound dominates uniformly. This certifies a
derivative inequality over continuous intervals;
it is not sampling configurations.

Consequently y>=-b with
  b = (sqrt(3)/2)*r - sqrt(1-((1+r)/2)^2).
Indeed at c=(1+r)/2 the first term is the
symmetric leaf height and the second is
(sqrt(3)/2)*r.

3. Lens diameter and the old rare-chord count.

Both b and b/r increase in r and b>0 in the
stated band. Set h=sqrt(r^2-1/4). The exact
diameter formula for the two center disks
truncated to y>=-b (dde6913) applies since h>b.
It yields diam(K)<r if
  r+2*(h/r)*b < sqrt(1-(b/r)^2).
The left side increases with r, the right side
decreases. At r=.745, use b<.1566 and h<.5524.
The exact squared comparison
  (.745^2+2*.5524*.1566)^2 < .745^2-.1566^2
shows the condition holds throughout.

The lens width is <=.490 and its height is
<.709 (upper bound h, lower bound -b), so its
perimeter is less than 3. Now reuse the double-star
count of 63976f7: r-richness puts all but at most
one isolate on the lens boundary and leaves at
least 29 boundary isolates at n>=35. The shortest
within-isolate or within-leaf-group distance is
<3/29, which is below both 1-r and sqrt(3)*r-1
throughout the enlarged interval. Those are the
separation and short chord inequalities of the
old argument, giving a length realized at most n
times. The leaf and lens contact arguments still
use psi<45 degrees, diam(K)<r and 1-r^2<r.
All hold here.

The approximate analytic limit of this particular
truncation estimate is shortly above .745; further
extension should retain information about the
horizontal shape of the two leaf disks or allow
r-pairs inside the isolated lens. The matching
branch and small orders are not changed here.

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/63976f72110be3a4d037fc278d004f36a68a6fb9
https://github.com/1337isnot1337/solved-conjectures/commit/dde691357049bc892b88ec1e2d75cf1796ad7e79

Run: node double_star_asymmetry_cutoff_745.mjs
*/
import assert from "node:assert/strict";
const M=1000000n,S=M*M,q=x=>x*x,R=745000n,L=731000n;
let k=0;const ok=b=>{assert(b);k++;};
ok(2n*q(R)<4n*(M-722000n)*M&&M+R<2n*873000n);
ok(2n*q(S-q(R)/2n)>q(S)); // cos(psi)>1/sqrt(2)
let derivativeIntervals=0;
for(let i=722n;i<=872n;i++){
  const l=1000n*i,u=l+1000n,t=u-M/2n;
  const AL=4n*l+q(L)/M-M, AU=4n*u+q(R)/M-M;
  const N=8n*l*M-AL*(4n*M-AL);
  assert(AL>2n*M&&AU<4n*M&&N>0n&&q(L)>q(t));
  assert(q(N)*(q(L)-q(t))>AU**3n*(4n*M-AL)*q(t));
  derivativeIntervals++;
}
const b=156600n,h=552400n;
ok(q(866026n)>3n*S/4n);
ok(q(488600n)+q((M+R)/2n)<S);
ok(866026n*R-488600n*M<b*M);
ok(3n*q(L)+q(M+L)>4n*S); // b(L)>0
ok(q(h)>q(R)-S/4n&&b<M/2n);
ok(q(q(R)+2n*h*b)<(q(R)-q(b))*S);
ok(2n*R-M===490000n&&h+b===709000n);
ok(2n*(490000n+709000n)<3n*M);
ok(3n*M<29n*(M-R)&&2n*q(32n)<3n*q(29n));
ok(q(R)+R*M>S); // 1-r^2<r follows already for r>=L; checked next
ok(q(L)+L*M>S);
console.log({exactInequalities:k,derivativeIntervals});
