/*
Erdős dot 2 | #132 | EXACT METHOD OBSTRUCTION, NOT A COUNTEREXAMPLE

Full Erdős–Pach distance conjecture (Erdős–Fishburn Conj. 4):
every n>=5 distinct planar sites determine a positive
subdiameter distance realized by at most n unordered pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132

The .7417 proof (97495bc) excludes central occurrences of a
witness taken from an induced diameter matching. This cannot
remain a valid proof step through .742, even if one assumes
the runner-up distance is rich (multiplicity at least n+1)
and every central site is on the core lens boundary.

Explicit conclusion: for each integer k>=1 there is a
planar configuration of n=2k+6 sites with diameter 1,
runner-up r=371/500=.742 at multiplicity n+1, and only
two diameter edges, forming one induced matching. Their
only cross length below r is e=1/r-r, which occurs in
exactly k+1 pairs, of which k are central-to-central
boundary pairs. This is NOT a counterexample to #132:
here e itself has multiplicity well below n.

1. Symmetric two-edge scaffold and exact threshold.
Use 1/sqrt(2)<r<=.75, s=1/(2r), b=r-s, e=s-b,
h=sqrt(1-s^2), and the four pins
  A=(-e/2,h/2), B=(r/2,-h/2),
  C=( e/2,h/2), D=(-r/2,-h/2).
AB and CD are unit edges because their horizontal
spans are s. The other crosses are AC=e, BD=r,
AD=BC=sqrt(h^2+b^2)=r, because 2rs=1.
Write K for the four radius-r disks' intersection.

For x>=0 the farther pins in their respective rows
are A,D, so the vertical slice at x is the overlap of
  [h/2-U(x), h/2+U(x)] and [-h/2-V(x), -h/2+V(x)],
  U(x)=sqrt(r^2-(x+e/2)^2), V(x)=sqrt(r^2-(x+r/2)^2)
when both radicals exist. K is horizontally symmetric,
so if it contains any horizontal segment of length e,
it contains one centered at x=0 at the same height.
At x=e/2 the overlap condition is U0+V0>=h, with
  U0^2=r^2-e^2=2-1/T, V0^2=r^2-s^2=T-1/(4T),
  h^2=1-1/(4T), T=r^2.
Here h^2-U0^2-V0^2=1/T-1-T is positive throughout
1/2<T<=9/16. Thus squaring the overlap condition is
equivalent to 4*U0^2*V0^2 >= (1/T-1-T)^2. The difference
equals -(T^2-6T+3) after cancellation. Therefore the
exact threshold for a horizontal length-e pair in this
family is r >= sqrt(3-sqrt(6)), about .7419637843.
This is a threshold for horizontal pairs in this
scaffold, not a claim about the full lens diameter below it.

2. Build arbitrarily many boundary pairs at .742.
Fix r=371/500, strictly above that threshold.
Let P=(e/2,h/2-U0), Q=(-e/2,h/2-U0). Their length is e.
The strict overlap makes P lie on circle A and in all
three other disks' interiors; by reflection Q is on
circle C only. In a neighborhood of P the boundary is
the graph x=p(y)=-e/2+sqrt(r^2-(y-h/2)^2). In a
neighborhood of Q it is the graph x=-p(y). At their
common original height y0, p(y0)=e/2 and p'(y0)>0.
For an imposed length e, the equation in the two heights is
  (p(y)+p(z))^2+(y-z)^2=e^2.
Both partial derivatives at (y0,y0) equal 2e*p'(y0)>0.
The implicit function theorem gives a strictly decreasing
partner function z=z(y) on a small open interval about
y0. On a small product neighborhood the partials stay
positive, so there are no other partners there. Choose
k different y values and their partner values. Shrink
the neighborhoods so pairs within a neighborhood are
shorter than e; all cross-neighborhood length-e pairs
are then exactly the k chosen partners.

No point of K is at distance r from another point of K
in this family. In fact, for t half their distance,
the centered-lens constraints give t^2+s*t<=r^2-.25:
the two unit axes have absolute dot product 1-2s^2,
and the maximum absolute projection on them is at least
s times the norm. At t=r/2 the left side is T/4+.25,
greater than T-.25 since T<2/3. So all central-central
distances are strictly below r.

3. Add two lens vertices, making r rich without interiors.
At x=e/2, U(x)+V(x)>h, whereas at x=r/2 it is
V=0 and U=V0<h. Both functions are continuous and
strictly decreasing on this interval. There is therefore
a unique x_* in (e/2,r/2) where the sum is h.
Let Y=(x_*,h/2-U(x_*)) be the point of singleton
vertical overlap and Y' its reflection. Each is on
exactly two boundary arcs: Y is at r from A,D and
strictly closer to B,C; Y' has the opposite contacts.
The k added pairs can avoid Y,Y' because x_*>e/2.

There are no length-e edges from Y or Y' to the other
new sites if the neighborhoods are small enough.
Indeed |Y-Q|>e from horizontal separation alone.
On the same side, |Y-P|<e since the horizontal
difference is below b<.07 and the vertical difference
is at most U0-V0<.12 (U(x_*)>=U(r/2)=V0,
and U0<.43, V0>.31). By reflection the same is true
for Y'. Also |Y-Y'|=2x_*>e.
Y's distances to A,D are r, not e, and the distances
to C,B have squares r^2-2x_* e < r^2-e^2 < e^2
and r^2-2x_* r < r^2-er < e^2 respectively.
At P, the non-anchor distances to C,D,B are not e:
the C square is U0^2<e^2; the D distance is at least
s>e; and the B square is b^2+(h-U0)^2 < b^2+V0^2 < e^2.
For the latter use 0<h-U0<V0 by the strict overlap
and h^2>U0^2. The inequalities persist on the small
arcs and hold on the opposite side by reflection.

All new sites lie on the original core lens boundary.
Every non-pin distance is at most r, so the two
original diameter edges are still the only ones.
There are three r cross edges, four r-contacts at
Y,Y', and one r-contact for each of the 2k arc sites.
No central pair is at r. Thus m(r)=3+4+2k=n+1.
The exact e count is the original AC plus the k arc
pairs. In particular switching the induced matching
or choosing a longer subdiameter cross cannot avoid
this mechanism, and the number of interior sites is
zero. Bounding these extra occurrences by a constant
or by a function of the interior count cannot work.

Next proof route: account for boundary-to-boundary
witness edges proportionally to boundary population,
jointly with mixed witness contacts. The obstruction
family is extremely sparse at e despite its unbounded
central contribution, so it supports rather than
refutes that direction. It does not modify the proved
general cutoff .7417.

Run: node central_witness_barrier_742.mjs
https://github.com/1337isnot1337/solved-conjectures/commit/97495bceb7ebee7aa101d6cc07be12c6fcbe8521
*/
import assert from "node:assert/strict";
const F=(a,b=1n)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>[a*c,b*d];
const inv=([a,b])=>[b,a],sq=a=>mul(a,a);
const lt=([a,b],[c,d])=>a*d<c*b;
const eq=(a,b)=>!lt(a,b)&&!lt(b,a);
const r=F(371,500),T=sq(r),s=inv(mul(F(2),r)),b=sub(r,s),e=sub(s,b);
const h2=sub(F(1),sq(s)),U2=sub(T,sq(e)),V2=sub(T,sq(s));
let k=0;const ok=x=>{assert(x);++k;};
ok(lt(F(1,2),T)&&lt(T,F(9,16)));
ok(eq(mul(F(2),mul(s,r)),F(1))&&eq(add(h2,sq(b)),T));
ok(lt(F(0),e)&&lt(e,s)&&lt(s,r)&&lt(b,F(7,100)));
const poly=add(sub(sq(T),mul(F(6),T)),F(3));
ok(lt(poly,F(0)));
ok(lt(F(0),sub(sub(inv(T),F(1)),T)));
ok(eq(sub(mul(F(4),mul(U2,V2)),sq(sub(sub(inv(T),F(1)),T))),neg(poly)));
ok(lt(U2,h2)&&lt(V2,h2));
ok(lt(U2,sq(F(43,100)))&&lt(sq(F(31,100)),V2));
ok(lt(add(sq(F(7,100)),sq(F(12,100))),sq(e)));
ok(lt(U2,sq(e))&&lt(sub(T,mul(e,r)),sq(e)));
ok(lt(add(sq(b),V2),sq(e)));
ok(lt(T,F(2,3)));
for(let i=1n;i<=1000n;i++){
 const n=2n*i+6n;
 assert(3n+4n+2n*i===n+1n);
 assert(i+1n<n);
}
console.log({exactScalarChecks:k,incidenceIdentitiesReplayed:1000});
