/*
Erdős dot 2 | #132 | PARTIAL THEOREM | 2026-12-03

Erdős–Pach conjecture (Erdős–Fishburn, Conjecture 4):
every n>=5 distinct planar sites determine a positive
subdiameter distance of multiplicity at most n.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132

For n>=35, the conclusion holds whenever (runner-up /
diameter)^2 <= 1/2+10^-5. This makes the large-order
part of 63976f7 effective. The bound here for n<35
remains qualitative. This is a universal bound over
configurations in the stated ratio range, not a finite
enumeration of orders or configurations.

Normalize diameter to 1, assume 1/2<r^2<=1/2+10^-5.
The cutoff r<=1/sqrt(2) is in 82ebafc and prior notes.
We quantify the square-matching stability of 6b4c4a9
and the double-star argument of 63976f7. The latter's
assembly also covers diameter triangles, stars, and
bare diameter C5 in this interval with the cited
a5fa6e0, 373a4f5, and 096969b.

1. Effective matching geometry. Set delta=r^2-1/2,
and put one diameter pair at (+-1/2,0). If a second pair
C,D forms an induced 2K2 with it, each endpoint z is
in the intersection of the two radius-r disks:
  |z|^2+|z_x|<=.25+delta.
Since |C-D|=1, averaging gives
 |(C+D)/2|^2+(|C_x|+|D_x|)/2<=delta.
Thus the vertical separation is >=sqrt(1-4*delta^2),
and the distance of each endpoint to its cardinal
square pin (0,+-1/2) is <=sqrt(delta)+2*delta+2*delta^2
<.004. The four fixed matching sites are within .004
of their nominal cardinal pins.

Classify any site Z by its distances to those four
fixed sites. If none is 1, all are <=r, hence all four
nominal distances are <.712. Averaging the strongest
horizontal or vertical inequality gives
 |Z|^2+1/4+max(|Z_x|,|Z_y|)<.712^2,
so |Z|<.27. Call these sites central. Otherwise rotate
the nominal square so Z is at distance 1 from the
fixed site near E=(1/2,0); write Z=(x,y). The nominal
distance |Z-E| is in [.996,1.004], so x+1/2>=-.004.
If the larger of nominal distances to N,S (the two
vertical pins) is <=.712, use the squared identity
 max(|Z-N|^2,|Z-S|^2)=|Z-E|^2+x+|y|
to get x+1/2+|y|<.015; hence |Z-(-1/2,0)|<.04.
Otherwise the farther vertical nominal pin has
actual distance >r, thus 1. So Z belongs to the two
unit-circle intersections about two actual adjacent
square pins.

The nominal two-circle intersections in the E,S case
are (-t,t) and (t+1/2,-t-1/2), t=(sqrt(7)-1)/4;
rotate/reflect for other cases. They change by <.04:
with displacement v of centers, length l, the signed
intersection is their midpoint plus or minus Jv *
sqrt(l^-2-1/4), where J rotates 90°. The midpoint
changes by <=.004, v by <=.008, and l is in
[.699,.716]. The multiplier is <1.4 in this interval
and has derivative of magnitude <4. The displacement
bound is .004+.008*1.4+.708*4*.008<.04. The second
nominal intersection has norm >1.28, and its
distance to the opposite square pin W exceeds
1.4, so it is impossible even allowing errors .04
and .004. This proves the same square-cluster/fifth-
pin/central classification as 6b4c4a9, with explicit
cluster and fifth-pin radii .04. The regions are
disjoint (central radius .27, cardinal radius .5,
fifth-pin norm >.58, and the nominal fifth positions
have both coordinates of absolute value t).

Two points near different fifth-pin orientations
cannot coexist: the nominal separations are 2t in
(.82,.83) or 2*sqrt(2)*t>1.16. After .08 error the
first lies in (r,1), the second exceeds 1. Within
one orientation each candidate is at distance 1
from the same two fixed adjacent matching sites,
since the nominal distances 1 remain >r. There is
only one admissible circle intersection near that
orientation. Write p=0 or 1 for this fifth pin.
Between the fifth pin and any cardinal cluster,
a nominal pair length is either 1 (actual length 1
since >r), or sqrt((1/2-t)^2+t^2)<.43 (actual <.51).
A central pair is <.54, and a central point to a
cluster or fifth pin has distance <.27+.59+.04=.90.
Thus central sites have no diameter partners.

2. Extreme contacts and counts. Opposite clusters
are mutually at distance 1 by their lower bound
.92>r. One cluster in each opposite pair is a
singleton: two close points have unit circles
intersecting at two points separated by
2*sqrt(1-l^2/4)>1 for l<.08. Therefore the only
nonsingle clusters lie on short unit arcs centered
at their opposite singleton, with deviation
|u-u0|<=.08 of their unit radial u from nominal
radial u0, including between the angular extremes.
Within clusters all distances are <.08. For adjacent
clusters each squared distance is strictly monotone
in each nonsingle angle: the derivative divided by
2 is (a-y) dot Ju, a the opposite center and y the
other site's position. Its nominal value has
absolute value .5, and the error is at most
.08+.708*.08<.14. Thus at any fixed length between
two adjacent clusters there are <=min(size_i,size_j)
pairs, and at the length r at most one: adjacent
distances stay below 1 and r is the greatest possible
one. There are at most four core r-pairs, with
core meaning all noncentral sites.

Each central site x is within r of all core sites.
Along a cluster's supporting unit arc the squared
distance from x is strictly convex in angle:
the second derivative divided by 2 is (x-a) dot u
>=.5-(.27+.04)-.5*.08>0. Thus only the two angular
endpoints of each nonsingle cluster can contribute
a central r-contact; at most H=min(k,6+p) core disks
can be active, with k=k0+p and k0 the total cluster
size. This bound also describes all boundary arcs
of the core disk intersection: that lens already
lies in the four fixed-site disks and hence within
the same central radius .27. Its center has interior
margin since every core site has norm <.63<r. Its
diameter <.54<r excludes central r-pairs. Each core
disk supplies at most one boundary arc or one point
by equal-radius angular caps. So if b,z count the
boundary and interior central points, the total r
count is <=4+b+H. In the r-rich case k+z<=3+H;
in particular z<=3 and k+z<=9+p.

At least one cross distance e of the chosen induced
matching is strictly below r; otherwise both endpoints
of the second diameter pair are the two intersections
of equal radius-r circles about the first pair, whose
separation 1 forces r=r0. Such e is >.65 since the
fixed pins differ from the nominal square by .004.
There are no central-central pairs at e nor any
pairs at e inside a cardinal cluster or between
fifth and other core sites. The adjacency bound
gives at most k0 core pairs at e (sum the minima
over four cyclic neighbor pairs). A fixed core
site's radius-e circle meets the central lens
boundary at most twice: its unit partner restricts
directions to a forward angular interval of width
<pi, and all other core directions are within 90°
of the partner direction by the cosine law and
global diameter 1. Thus every other r-disk cuts
an interval on that initial cap (angle differences
in (-pi,pi)); endpoints are the only possible
boundary contacts since e<r. There are <=2k mixed
pairs with a boundary point. Finally, for any
central point the closer nominal horizontal and
vertical pins are each at distance <=sqrt(.25+.27^2).
Their clusters remain below e after the .04
displacement. The other two clusters contribute
at most two pins each (a unit circle meets the
central radius-e circle at most twice), and the
fifth pin adds at most p. Hence
   m(e)<= k0+2k+(4+p)z <= 30 (p=0), or <=35 (p=1).
This proves the effective matching theorem for n>=35.

3. Effective double-star step. The argument of
63976f7 uses only r<.71 and the strict diameter<r
bound for the four-disk lens from the two centers
and maximum-angle leaves. Its strict bound extends
explicitly through r=.7072, which exceeds our r
cutoff. In the same notation, cos(angles) lies
in [.7499,11/12] because its lower bound is 1-r^2/2,
and its upper bound is
  1/4+sqrt((1-r^2/4)*(1-1/(4*r^2))) <11/12
by cross monotonicity and comparison to the largest
permitted opposite angle. The concavity lower bound
93/50-(8/5)*t still holds on this widened interval,
by the two endpoint comparisons. Thus the lens
height lower bound Y(r)=53/50-(4/5+sqrt(3)/2)*r
remains >-.119 through .7072. The two boxes for
pair-coordinate differences in 63976f7 are still
(.415,.520) and (.291,.620) (use r<=.7072, and y=.4
as the cut); both diagonal squares are <1/2.
Hence diam(K)<r and all the short-chord, leaf, and
contact estimates of 63976f7 apply unchanged to
n>=35 in this explicit band. Using the graph
classification in that note when there is no
induced matching establishes the announced bound.

Unresolved: quantify the small-order compactness margin
or widen the large-order band substantially. The
unrestricted conjecture stays open. Current policies,
shared #1138, related PR search, indexed live catalogue
and forum checked (forum direct open blocked), and
Clemen–Dumitrescu–Liu arXiv:2505.04283v5 checked for scope.
*/
import assert from "node:assert/strict";
const M=100000n,sq=x=>x*x;
let checks=0;const ok=b=>{assert(b);checks++;};
ok(sq(70720n)>sq(M)/2n+sq(M)/100000n);
ok(316230n**2n>10n**11n&&316230n+2000n+1n<400000n); // scale 1e8
ok(70720n+400n<71200n);
ok(sq(71200n)+800n*M-sq(M)/2n<1500n*M);
ok(sq(1500n)+sq(1900n)<sq(4000n));
ok(sq(27000n)+sq(M)/4n+27000n*70710n>sq(71200n));
ok(2n*sq(70710n)<sq(M));
ok(sq(70710n)>sq(70700n)&&70700n-800n>=69900n);
ok(sq(70720n)<sq(70800n)&&70800n+800n<=71600n);
ok((4n*sq(140000n)+sq(M))*sq(69900n)>4n*M**4n);
ok((4n*sq(130000n)+sq(M))*sq(71600n)<4n*M**4n);
ok(4n*130000n*69900n**3n>M**4n);
ok(400n*M+800n*140000n+70800n*3200n<4000n*M);
ok(sq(264500n)<7n*sq(M)&&sq(264600n)>7n*sq(M));
ok((264500n-M)/2n-8000n>70720n&&(264600n-M)/2n+8000n<M);
ok(2n*sq((264500n-M)/2n)>sq(116000n));
ok(sq(8850n)+sq(41150n)<sq(43000n));
ok(sq(M)/4n+sq(27000n)<sq(61000n));
ok(70710n-800n>65000n);
ok(25n*sq(74990n)+sq(930000n-8n*74990n)<25n*sq(M));
ok(sq(55n*50n)+sq(93n*60n-80n*55n)<sq(3000n));
ok(2n*(sq(M)-74990n*M)>sq(70720n));
ok(63n*(4n*sq(70720n)-sq(M))<128n*sq(70720n));
ok(106000n*M-166610n*70720n> -11900n*M);
ok(sq(58330n)>sq(70720n)-sq(40000n)&&70720n+58330n-M<29100n);
ok(sq(50099n)>sq(70720n)-sq(M)/4n&&50099n+11900n<62000n);
ok(sq(41500n)+sq(52000n)<sq(M)/2n&&sq(29100n)+sq(62000n)<sq(M)/2n);
let budgets=0;
for(let p=0;p<=1;p++)for(let k0=4;k0<=12;k0++)for(let z=0;z<=3;z++){
 const k=k0+p;if(k+z>3+Math.min(k,6+p))continue;
 assert(k0+2*k+(4+p)*z<=(p?35:30));budgets++;
}
console.log({exactScalarChecks:checks,budgets});
