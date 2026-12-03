/*
Erdős dot 2 | #132 | PARTIAL THEOREM | 2026-12-03
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
https://doi.org/10.1016/0166-218X(94)00046-G

Full Erdős–Pach conjecture (Erdős–Fishburn, Conjecture 4):
every n>=5 planar sites determine a positive subdiameter
distance of multiplicity at most n.

THEOREM. For some absolute eta>0, a counterexample with
diameter/runner-up between phi-eta and phi cannot contain
a runner-up five-cycle with two diameter chords. This closes
the external-attachment obstruction from 535eec3. The
threshold is qualitative and uniform in n. Five-cycles
with zero or one diameter chord are not handled here.

Normalize runner-up to 1, set D=diameter, phi=(1+sqrt(5))/2.
Use the classified five-site template from 535eec3:
  A=(-1/2,0), B=(1/2,0), E=(0,T), T=sqrt(D^2-1/4),
  P=(cos(p-alpha)-1/2, sin(p-alpha)), Q=(-P_x,P_y),
  p=acos(1/(2D)), alpha=acos(D/2).
Let K be the intersection of unit disks centered at A,B,E.
That note gives |x|<.412, .322<y<=h=sqrt(3)/2 on K and
diameter(K)<1, with P,Q in K. At D=phi the limiting
values are P=(phi/2-1/2,k), Q=(-P_x,k), with
k=sqrt(1-phi^2/4); T=(phi+1)*k; p=72°, alpha=36°.

1. Near phi, every new site either lies in K, or is at
distance D from E and within 1 of A,B,P,Q. To see this
first exclude a new site with multiple diameter ties
to template pins if at least one of the ties is to
A,B,E. At equality, reflect about x=0 to reduce the
center pairs to AB, AE, AP, AQ, EP. For centers U,V
let w=(V-U), l=|w|. The two intersections are
(U+V)/2 +- w_rot sqrt(phi^2/l^2-1/4), where w_rot is
w rotated counterclockwise 90°. The table shows a
forbidden squared-distance witness for each candidate,
verified by outward-rounded rational intervals below:

  centers  minus witness  plus witness
  AB       E > phi        the pin E itself
  AE       Q in (1,phi)   B > phi
  AP       E > phi        B > phi
  AQ       E > phi        E > phi
  EP       B > phi        A > phi

The intervals check the squared versions of the listed
strict distance relations. By continuity all strict
violations persist for D sufficiently close to phi.
For AB the candidate E stays exactly the template
point E for every D, so never a distinct new site.
A prospective diameter tie only to P or Q, with none
to A,B,E, would put the site in K, where all lengths
to P,Q are <1. Thus every site outside K has exactly
one diameter tie to the template.

Next exclude the singleton tie to A (and by reflection
B). At the limit write the site's A-centered polar
angle as t. Its unit constraints from B,P give
t in [0°,36°], because the two unit rays from A
have angles 0° and 36°. The unit constraint from E
on the radius-phi circle forces |t-72°|<=36°:
the chord of radius phi giving length 1 subtends
36° (2*phi*sin(18°)=1). The sole possibility t=36°
puts the new site at (phi/2,phi*k), whose horizontal
separation from Q is phi-1/2>1. That contradicts the
required distance <=1 to Q. Compactness of the radius
D circle (with bounded D and A fixed) excludes such
sites near phi as well, independently of n. This
proves the dichotomy.

2. Call the sites outside K, excluding E, the lower
sites; include A,B when describing their lower arc.
By part 1 the lower sites other than A,B lie on the
radius-D circle centered at E inside the two unit
disks of A,B. Thus |x|<=1/2 and y=T-sqrt(D^2-x^2)<=0:
the upper circle branch cannot be within either unit
disk. They lie on the minor circular arc from A to B.
Among the lower sites, the only unit pair is A,B,
since the angular span of this arc is <180° and its
end-to-end chord is 1. The other lower sites are at D,
not 1, from E.

Any pair R,H with R on this lower arc and H in K has
distance <D for D sufficiently close to phi: horizontal
gap <.912, vertical gap <.957 since T-D>-.09, and
sqrt(.912^2+.957^2)<1.61. Thus every such pair in the
configuration has distance <=1. In fact, if R is
not A or B its distance to H is strictly <1. Along the
minor arc the squared distance to H is strictly
convex in the arc angle: its second derivative is
2D times the dot product of H-E with the outward
unit direction from E to that arc point. The dot
product is positive since the downward component of
H-E exceeds .66, the horizontal component magnitude
is <.412, and the arc's downward unit component >.94
while its horizontal magnitude <.32. Both endpoint
distances are <=1 by H in K, proving strictness.
Thus every new lower point is isolated in the unit
graph. This step handles arbitrarily many points
on the arc, including sequences approaching A or B.

3. With only A,B,E and K sites the count of unit
pairs is <=1+(n-3)+2+[W present] by 535eec3, where
W=(0,h), the only optional double contact on K's
boundary (P and Q are already present). With even
one new lower point, the unit count in the whole set
is <=n by step 2. If no new lower point and the
unit label is not rare, W must be present, yielding
the unit triangle A,B,W. For D sufficiently close to
phi this is impossible in a counterexample by the
triangle theorem 4cdc482. Thus the branch is closed.
No assertion about the full conjecture, and no claim
or publication. Current branch policies, shared
issue #1138 and related PR search, indexed catalogue
and forum checked (direct open limited); later paper
Clemen–Dumitrescu–Liu arXiv:2505.04283v5.
*/
import assert from "node:assert/strict";
// Outward-rounded interval arithmetic on a fixed rational grid.
const M=10n**12n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const ce=(a,b)=>-fl(-a,b);
const ri=(a,b=1n)=>[fl(a*M,b),ce(a*M,b)];
const add=([a,b],[c,d])=>[a+c,b+d];
const neg=([a,b])=>[-b,-a];
const sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>{
 const s=[a*c,a*d,b*c,b*d].sort((u,v)=>u<v?-1:u>v?1:0);
 return [fl(s[0],M),ce(s[3],M)];
};
const div=(x,[c,d])=>{assert(c>0n);return mul(x,[fl(M*M,d),ce(M*M,c)]);};
const isqrt=n=>{assert(n>=0n);let a=0n,b=n+1n;while(b-a>1n){let m=(a+b)/2n;if(m*m<=n)a=m;else b=m;}return a;};
const root=([a,b])=>{let l=isqrt(a*M),u=isqrt(b*M);return [l,u*u===b*M?u:u+1n];};
const sq=a=>mul(a,a);
const [one,half,four]=[ri(1n),ri(1n,2n),ri(4n)];
const zero=ri(0n), D=mul(add(one,root(ri(5n))),half);
const k=root(sub(one,div(sq(D),four)));
const T=root(sub(sq(D),ri(1n,4n)));
const P=[mul(sub(D,one),half),k];
const A=[neg(half),zero], B=[half,zero], E=[zero,T], Q=[neg(P[0]),k];
const d2=(a,b)=>add(sq(sub(a[0],b[0])),sq(sub(a[1],b[1])));
const Z=(u,v,s)=>{
 const w=[sub(v[0],u[0]),sub(v[1],u[1])];
 const f=mul(ri(s),root(sub(div(sq(D),d2(u,v)),ri(1n,4n))));
 return [sub(mul(add(u[0],v[0]),half),mul(w[1],f)),
         add(mul(add(u[1],v[1]),half),mul(w[0],f))];
};
let excluded=0;
for (const [u,v,s,p,kind] of [
 [A,B,-1n,E,0],
 [A,E,-1n,Q,1],[A,E,1n,B,0],
 [A,P,-1n,E,0],[A,P,1n,B,0],
 [A,Q,-1n,E,0],[A,Q,1n,E,0],
 [E,P,-1n,B,0],[E,P,1n,A,0],
]){
 const [a,b]=d2(Z(u,v,s),p);
 if(kind===1)assert(a>M&&b<sq(D)[0]);else assert(a>sq(D)[1]);
 excluded++;
}
assert(add(sq(ri(912n,1000n)),sq(ri(957n,1000n)))[1]<sq(ri(161n,100n))[0]);
assert(sub(mul(ri(66n,100n),ri(94n,100n)),mul(ri(412n,1000n),ri(32n,100n)))[0]>0n);
assert(sub(T,D)[0]>ri(-9n,100n)[1]);
assert(sub(T,root(ri(3n,4n)))[0]>ri(66n,100n)[1]);
console.log({exactExcludedIntersections:excluded,exactScalarChecks:4});
