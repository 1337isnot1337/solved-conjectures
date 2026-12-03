/*
Erdős dot 2 | Erdős #132 | PARTIAL: regular-pentagon trapezoid closed.
Conj. 4, https://doi.org/10.1016/0166-218X(94)00046-G
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Theorem. When the clique in a split partition of the two-longest-
distance graph is four consecutive vertices of a regular pentagon,
some subdiameter distance occurs at most n times. Together with
split-large-anchor-certificate.mjs and the square/pentagon proofs,
this finishes split partitions with an anchor clique of size >=4,
but not all split partitions or the full conjecture.

Use side length 1, phi=(1+sqrt(5))/2, j=sin(36 deg), h=sin(72 deg).
The anchors are A=(-phi/2,0), B=(-1/2,h), C=(1/2,h), D=(phi/2,0).
The omitted vertex is M=(0,-j). Q is the independent part: all its
pair distances are <1. W is the intersection of the four unit disks.

Outside W. Any extra point with a diameter link to B or C must have
a second diameter link to one of that vertex's side neighbors: the
two side rays are 108 degrees apart and a 1-link would force an
angle of at most 36 degrees with the diameter ray. For each adjacent
anchor pair, the common diameter-circle intersections are the
opposite regular-pentagon vertex and its reflection in that side.
If the opposite vertex is already present, this excludes the
reflection (distance 2 sqrt(phi^2-1/4)>phi); for BC the opposite
vertex is M and its reflection has height 2h+j>phi. Thus M is the
only possible nonanchor with a diameter link to B or C. By symmetry,
any other nonanchor outside W must be at diameter from A or D.
If it is X=(x,y) at diameter from A but unit or closer to all
other anchors, the inequality |X-D|^2=phi^2-2phi*x<=1 forces
x>=1/2, and the unit disk around B then forces X=C, an anchor.
Hence it has diameter to A and D, so X=(0,+/-sqrt(3)*phi/2).
The lower point is farther than phi from B; the upper J is the
only candidate besides M. If M is present, move it into the clique:
Q without M is still independent, so the regular-pentagon theorem
in split-pentagon-shorter-distance.mjs applies. Assume M absent.

Unit arcs. For A the angular interval is [12,36] degrees measured
from the positive horizontal axis. The ray AB is at 72 degrees,
AC at 36, AD at 0. The condition on a unit circle point to also
belong to the disk at a second anchor of distance b is an angular
deviation at most acos(b/2) from the ray to that anchor (60 degrees
when b=1, 36 when b=phi). Intersecting gives [12,36]. For B the
rays to A,C,D have angles 252,0,324, so the interval is [300,312].
The C,D arcs are reflected. These four arcs are the boundary of W.
The two-link sites are the four tips AB, BC, CD and the reflection
M' of M in AD; none has more than two links (each interval endpoint
comes from exactly one additional disk constraint).
Their coordinates are (x0,y0), (0,h-sqrt(3)/2), (-x0,y0), (0,j),
where x0=cos(12 deg)-phi/2, y0=sin(12 deg). All except M' have
y<.209; J has height >1.400, so excludes those three from Q.
A J with no unit links cannot yield an overfull runner-up: there
are just three unit pairs in K and at most one two-link site if
J exists. J has distances phi to A,D and strictly below 1 to B,C
(the latter squares are 1/4+(sqrt(3)*phi/2-h)^2<1).
Hence only the case Q subset W needs further argument.

For X=(x,y) in W, |x|<=1-phi/2, h-sqrt(3)/2<=y<=j. The lower
bound follows from the two upper disks with horizontal span 1,
the upper from the two lower disks with horizontal span phi.
Thus W has diameter <.640, since its width is <.383 and height
<.504. Its four tips alone have pair distances <.615, since their
width is <.340 and height <.504. Every tip-to-anchor distance is
>.615: for AB/CD the two subunit lengths are
sqrt(1+phi^2-2phi cos(12 deg)) and sqrt(1+phi^2-2phi cos(24 deg)),
both >=phi-1>.618. For BC the two subunit lengths are both the
latter quantity. For M' the two subunit lengths equal
sqrt(1/4+(h-j)^2)>.615.

Two thresholds. Let t=sqrt(1+phi^2-2phi cos(24 deg)), and
s=2 sin(27 deg). We use .813<t<.814, .907<s<.909, and
the pentagon circumradius R=1/(2j) satisfies .850<R<.851.
At A-arc angle theta, the B-distance is 2 sin((72-theta)/2)
and decreases; the D-distance is sqrt(1+phi^2-2phi cos(theta))
and increases. They cross exactly at theta=24, where both
equal t. For the equality, c=cos24=phi/4+sqrt(3)*j/2 satisfies
4c^2-2phi*c+phi-2=0, by phi^2=phi+1 and j^2=1-phi^2/4.
The C-distance is <=t because its deviation from AC is <=24.
Consequently an A- or D-arc one-link site has at most one length
above t, and exactly one in (t,1) unless theta=24. At a B- or
C-arc site, the two side-neighbor distances are
2 sin((54+eta)/2), 2 sin((54-eta)/2), |eta|<=6 degrees.
The remaining length is <=t (deviation at most 24 from the
ray to the non-neighboring anchor). Thus at most one length
can lie in (s,1), and a one-link site always supplies such a
length except at the arc midpoint, when both lengths equal s.
Among the four tips, none has a length strictly in (t,1), and
the counts of t-lengths are 1,2,1,0 in order AB,BC,CD,M'.

Counting. Write a,f,z for the counts of one-link, two-link, and
zero-link sites in Q. The unit excess is f-z-1; assume f>=z+2.
For any realized d in (s,1) there are <=a+2z pairs (no Q-Q or
K-K contributions); a zero-link site contributes at most two
because any three anchors have circumradius R<s. If none occurs,
there are at most two one-link sites on the B/C arcs, their
midpoints. If a d in (t,1) now occurs, there are <=a+2+2z
pairs: the two midpoints can each contribute one extra. For zero-
link sites the same two-neighbor bound applies unless d=R,
and even at d=R only the circumcenter could contribute more.
But the center would itself realize R>t, and for d=R the bound
a+2+2z+2<=4+a+f+z=n follows from f>=z+2. The bound without the
center correction follows as well.

Finally, if no d in (t,1) occurs, there are no zero-link sites:
the circumcenter belongs to conv(K), so there are nonnegative
weights summing to one on K with mean O, and the weighted mean
of the squared distances from any q to K is R^2+|q-O|^2>t^2.
The one-link sites are then only the A/D crossovers; a<=2 because
the B/C midpoint lengths s are >t. If any crossover is present,
t has multiplicity <=2a+f+1<=n. If none is present, there are only
tips and f>=2, so any tip-tip distance is positive and <.615.
It has no anchor incidences, and at most binom(f,2)<=n pairs.
This completes the proof.

Replay: node research/erdos-132/split-trapezoid-shorter-distance.mjs
The directed rational bounds verify the inequalities used above.
*/
import assert from "node:assert/strict";
const M=10n**15n, I=(a,b=1)=>[BigInt(a)*M/BigInt(b),(BigInt(a)*M+BigInt(b)-1n)/BigInt(b)];
const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-d,b-c];
const mul=([a,b],[c,d])=>{assert(a>=0n&&c>=0n);return [a*c/M,(b*d+M-1n)/M];};
const sq=a=>mul(a,a), inv=([a,b])=>[M*M/b,(M*M+a-1n)/a];
function root(t){let a=0n,b=t+1n;while(b-a>1n){const m=(a+b)/2n;if(m*m<=t)a=m;else b=m;}return a;}
const sr=([a,b])=>[root(a*M),root(b*M)+1n],lt=(a,b)=>a[1]<b[0];
const half=I(1,2),r3=sr(I(3)),p=mul(add(I(1),sr(I(5))),half),j=sr(sub(I(1),sq(mul(p,half))));
const h=mul(p,j), H=mul(mul(r3,p),half), R=inv(mul(I(2),j));
const c24=add(mul(p,I(1,4)),mul(mul(r3,j),half)),c12=sr(mul(add(I(1),c24),half));
const y0=sr(mul(sub(I(1),c24),half)),x0=sub(c12,mul(p,half));
const ybc=sub(h,mul(r3,half)),width=sub(I(2),p),height=sub(j,ybc);
const t=sr(sub(add(I(1),sq(p)),mul(mul(I(2),p),c24)));
const s=sr(sub(I(2),mul(I(2),j)));
for(const [x,l,u] of [[R,850,851],[s,907,909],[t,813,814],[H,1400,1402],[y0,207,209],[ybc,84,86]]) {
 assert(lt(I(l,1000),x)&&lt(x,I(u,1000)));
}
assert(lt(I(618,1000),sub(p,I(1))));
assert(lt(I(615,1000),sr(add(I(1,4),sq(sub(h,j))))));
assert(lt(add(I(1,4),sq(sub(H,h))),I(1)));
assert(lt(width,I(383,1000))&&lt(height,I(504,1000))&&lt(mul(I(2),x0),I(340,1000)));
assert(lt(add(sq(width),sq(height)),sq(I(640,1000))));
assert(lt(add(sq(mul(I(2),x0)),sq(height)),sq(I(615,1000))));
assert(lt(I(0),sub(R,j))&&lt(sub(R,j),h));
assert(lt(I(1),sub(H,y0))&&lt(I(1),sub(H,ybc)));
let budgets=0;
for(let f=2;f<=4;f++)for(let z=0;z<=f-2;z++){
 assert(2+2*z+2<=4+f+z);
 assert(f*(f-1)/2<=4+f);
 for(let a=1;a<=2;a++)assert(2*a+f+1<=4+f+a);
 budgets++;
}
console.log("Directed geometric bounds and "+budgets+" exact count budgets passed");
