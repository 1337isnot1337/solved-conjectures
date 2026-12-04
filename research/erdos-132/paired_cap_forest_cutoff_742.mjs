/*
Erdős dot 2 | #132 | PARTIAL THEOREM

For n>=54 and runner-up/diameter <=.742, the Erdős–Pach
conclusion holds. Previously the proved cutoff here was
.7417. Full target (Erdős–Fishburn Conj. 4): every n>=5
distinct planar sites determine a positive subdiameter
distance realized by at most n unordered pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
The unrestricted conjecture remains open.

Normalize diameter 1. The reduction of 29c1293 and
97495bc leaves only the symmetric scaffold in the band
.7417<r<=.742 (and only for n>=54). Write
 s=1/(2r), h=sqrt(1-s^2), b0=r-s, e=2s-r=1/r-r.
Its pins are A=(-e/2,h/2), B=(r/2,-h/2), C=(e/2,h/2),
D=(-r/2,-h/2). May also have a reflected cardinal extra
and/or a fifth pin. Core denotes these pins, and central
points are contained in their r-disk intersection.
The proposed witness is e even when the central lens
realizes it (as in the exact obstruction e967e89).

1. Locate every central e-endpoint, independently of extra pins.
Work first in the lens K of A,B,C,D only. With oriented
unit matching axes (-s,h) and (s,h), the centered half-
difference inequality for an e-pair implies
  s*|d_x|+h*|d_y| <= (r^2-.25-(e/2)^2)/(e/2)<.6897
for its unit direction d. Throughout the band,
 .67385<s<.67413, .73861<h<.73887, .60570<e<.60656.
If |d_y|>=.024, use concavity of
.67385*sqrt(1-t^2)+.73861*t on [.024,1]: at both
endpoints it exceeds .6897. Thus |d_y|<.024,
|d_x|>.9997 and the horizontal gap exceeds .6055.

For x>=0 the active radius-r disks in their rows are
A and D; the other two are weaker. At x=.3032 the
two vertical slice half-widths sum to <.73861<h
(compare at R=.742, minimum e and minimum r in
the two horizontal offsets), excluding that slice
and all farther ones. By reflection |x|<.3032 in K.
The horizontal gap forces one endpoint in each
of x>.3023 and x<-.3023. At x>=.3023 the two
slice half-widths are <.42937 and <.31215. It follows
that all central e-endpoints are in the right cap
  [.3023,.3032] times [-.0601,-.0571]
or its reflected left cap. An e-pair joins opposite caps.

2. Eliminate optional pins that obstruct a whole cap.
If a reflected cardinal extra exists, by symmetry
take it to be A reflected in the perpendicular
bisector of CD (which fixes B). Its coordinates are
  A-2*(1-2*s^2)*(s,h).
Its r-disk misses the right cap strictly, as checked
below, so no central e-pair can occur. A lateral fifth,
up to reflection the inward intersection for A,D,
is
  (A+D)/2 + sqrt(1-r^2/4)/r * (h,-b0).
Its r-disk misses the left cap strictly. In either
case the multiplicity argument from section 2 of
29c1293 applies to e: its only need for e>.622 was
to exclude central-central occurrences, which now
are excluded by cap deletion. Indeed e>.60570,
so it still exceeds intracluster lengths (<.4144)
and the fixed near fifth chords (<.543). Thus e
occurs at most 54 times. This covers an extra with
or without any fifth.

The remaining core has four pins or the four plus one
of the axial fifths
  F_up=(0,sqrt(1-r^2/4)-h/2),
  F_down=(0,h/2-sqrt(1-e^2/4)).
These are the inward intersections for B,D and A,C.
In either case, their r-disk is strict on BOTH caps.
The distance to F_up is strictly greater than e on
each cap. The analytic lower axial check for e is
given below.

3. Cap incidence graph on central boundary sites.
A right-cap boundary site belongs to one of two
arcs: the right graph of the circle at A (increasing
x as a function of y in this cap), or of the circle
at D (decreasing x). The left cap has their reflected
arcs. On both graphs, .44<|dx/dy|<.75 throughout the
cap: use the quotient |y-center_y|/|x-center_x|.
For a fixed point in the opposite cap, the derivative
of squared distance divided by two is
  (x-x_opposite)*x'(y)+ (y-y_opposite)
in the right frame (reflect for the left frame).
The horizontal gap here is >=.6046 and the vertical
gap is <=.003. The derivative has the same strict sign
as the branch slope. Thus each central point has at
most one boundary e-neighbor on each opposite arc.
The same strict comparison holds between any two
candidate sites on an arc: the parametrized arc
between them stays in the rectangle by monotonicity.

Assign each cap vertex on both arcs (at a corner)
to either one. The bipartite central boundary e-graph
has degree at most two, and is acyclic. To see this,
on a cycle every vertex has one neighbor in each
opposite branch. Starting in one branch, traversing
a cycle visits the four distinct side/branch types
cyclically. On each pair of branches the graph of
equal distance gives a strictly monotone partial
matching: if both derivatives with respect to the
two heights have the same sign, the partner-height
map is decreasing, otherwise increasing. The four-
step map from the starting branch to itself is
therefore increasing (each of the four slope signs
appears twice in the product). An increasing map
permuting a finite ordered set is the identity.
The cycle would hence have length four. But two
e-circles centered on distinct sites in one cap
would have to intersect twice in the other cap.
Their intersections are separated by
2*sqrt(e^2-(center distance)^2/4)>1 since the
cap has diameter <.004. This is impossible.
Thus if B_e>0 boundary sites are incident to a
central e-edge (including one to an interior site),
there are at most B_e-1 boundary-boundary e-edges.

A site on either cap has no mixed e-contact to A,B,C,D:
in the right cap the distances to A,D exceed e and
those to B,C are below e, by the rectangle bounds.
With lower fifth F_down there is at most one additional
mixed boundary contact per cap. Indeed the right
boundary is x(y)=min of the two right graphs (A,D);
the other two disks are weaker here, and F_down's
r-disk does not constrain the cap. Between two sites
in the cap the boundary graph stays in the cap (x(y)
is concave for the bare lens and universally <.3032).
For squared distance to F_down divided by two the
derivative on either arc is x*x'(y)+y-F_down_y>0,
using F_down_y<-.58 and x' bounded as above.
The arcs meet at most once in the cap since their
slopes have opposite signs; continuity across the
junction gives the strict monotonicity across the
full cap. Reflection handles the left.

4. Mixed incidence off the caps and combined budget.
For each of the three remaining cores (bare, upper,
lower), every site in the full core r-lens contacts
at most two core sites at length e, and a boundary
site contacts at most one. This is certified below
over the entire r interval: intersect the equal
radius-e circles for each core pair, obtaining
  (P+Q)/2 +/- sqrt(e^2/|Q-P|^2-1/4)*J(Q-P).
For both signs, each candidate is either strictly
outside the r-lens, or strictly inside all the disks
and different in distance from e to every other
core site. So it cannot be a boundary double contact
or an interior triple contact. These tests are
outward rational interval enclosures of the explicit
formula, not enumeration of examples or sampling.

Now assume r rich. Let B be the number of boundary
central sites, Z interior central sites, with k=4 or
5 core sites. There are exactly three core r-edges
and exactly one core e-edge. No central pair can
be at r, since the previous central diameter
bound is .622. With at most k active disks, the
boundary-arc rule of 29c1293 gives m(r)<=B+k+3.
Since n=B+Z+k this forces Z<=2.

Let B_e,Z_e count boundary/interior sites incident
to some central e-edge. No central e-endpoint has
mixed e-contacts except for at most two cap boundary
contacts in the lower fifth case. There are at most
2 Z_e central boundary-interior e-edges by the
two-arc rule. Central interior-interior contributes
at most binom(Z_e,2). Mixed edges from interior
sites are at most 2(Z-Z_e).
If there is no lower fifth, the central boundary
count <=B_e cancels with mixed boundary <=B-B_e,
so altogether
  m(e)<=B+2Z+1+binom(Z_e,2)<=B+Z+4<=n.
For a lower fifth with B_e>0, use the forest bound
B_e-1 and mixed boundary <=B-B_e+2. This gives
  m(e)<=B+2Z+2+binom(Z_e,2)<=B+Z+5=n.
If B_e=0, no extra mixed contact beyond one per
boundary site needs charging, returning to the
first inequality. These counts close the last
scaffold case and establish the stated cutoff.

Run: node paired_cap_forest_cutoff_742.mjs
Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/29c12939808585630cb7631c852379a3cacb612f
https://github.com/1337isnot1337/solved-conjectures/commit/e967e89e4f369dc2984e39f3a202f4fd9c7139a1
https://github.com/1337isnot1337/solved-conjectures/commit/97495bceb7ebee7aa101d6cc07be12c6fcbe8521
*/
import assert from "node:assert/strict";

const M=1000000000000n;
const A=(s)=>{const [a,b=""]=String(s).split(".");let x=BigInt(a)*M;return x+(a.startsWith("-")?-1n:1n)*BigInt(b.padEnd(12,"0"));};
const I=(lo,hi=lo)=>[A(lo),A(hi)], min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),cl=(a,b)=>-fl(-a,b);
const add=([a,b],[c,d])=>[a+c,b+d],neg=([a,b])=>[-b,-a],sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>{const v=[a*c,a*d,b*c,b*d];return [fl(min(v),M),cl(max(v),M)];};
const sq=([a,b])=>{const lo=a<=0n&&b>=0n?0n:(a*a<b*b?a*a:b*b),hi=a*a>b*b?a*a:b*b;return [fl(lo,M),cl(hi,M)];};
const div=(x,[c,d])=>{assert(c>0n);return mul(x,[fl(M*M,d),cl(M*M,c)]);};
const isqrt=n=>{assert(n>=0n);if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}};
const sr=([a,b])=>[isqrt(a*M),isqrt(b*M)+1n];
const lt=(x,y)=>x[1]<y[0],gt=(x,y)=>lt(y,x);
const half=x=>mul(I("0.5"),x), ds=(u,v)=>add(sq(sub(u[0],v[0])),sq(sub(u[1],v[1])));
const vadd=(u,v)=>u.map((x,i)=>add(x,v[i])),vsub=(u,v)=>u.map((x,i)=>sub(x,v[i]));
const scl=(a,u)=>u.map(x=>mul(a,x));
let pairBoxes=0, inside=0, outside=0;
const one=I("1"),zero=I("0"),capR=[I("0.3023","0.3032"),I("-0.0601","-0.0571")],capL=[neg(capR[0]),capR[1]];
for(let j=741700n;j<742000n;j++){
 const r=[j*1000000n,(j+1n)*1000000n],r2=sq(r),s=div(half(one),r),h=sr(sub(one,sq(s))),e=sub(mul(I("2"),s),r),e2=sq(e);
 assert(gt(s,I("0.67385"))&&lt(s,I("0.67413")));
 assert(gt(h,I("0.73861"))&&lt(h,I("0.73887")));
 assert(gt(e,I("0.60570"))&&lt(e,I("0.60656")));
 const b=sub(r,s),hh=half(h),ee=half(e),rr=half(r);
 const P=[[neg(ee),hh],[rr,neg(hh)],[ee,hh],[neg(rr),neg(hh)]];
 assert(gt(ds(P[0],capR),e2)&&gt(ds(P[3],capR),e2));
 assert(lt(ds(P[1],capR),e2)&&lt(ds(P[2],capR),e2));
 for(const U of [P[0],P[3]]){
   const a=U===P[0]?sub(U[1],capR[1]):sub(capR[1],U[1]);
   const derivative=div(a,sub(capR[0],U[0]));
   assert(gt(derivative,I("0.44"))&&lt(derivative,I("0.75")));
 }
 const lower=[zero,sub(hh,sr(sub(one,sq(ee))))],upper=[zero,sub(sr(sub(one,sq(rr))),hh)];
 const lateral=vadd(scl(half(one),vadd(P[0],P[3])),scl(div(sr(sub(one,sq(rr))),r),[h,neg(b)]));
 assert(gt(ds(lateral,capL),r2));
 const extra=vsub(P[0],scl(mul(I("2"),sub(one,mul(I("2"),sq(s)))),[s,h]));
 assert(gt(ds(extra,capR),r2));
 for(const F of [null,upper,lower]){
   const core=F?[...P,F]:P;
   if(F)assert(lt(ds(F,capR),r2));
   if(F===upper)assert(gt(ds(F,capR),e2));
   if(F===lower)assert(lt(F[1],I("-0.58")));
   for(let a=0;a<core.length;a++)for(let b=a+1;b<core.length;b++){
      const V=vsub(core[b],core[a]),d2=ds(core[a],core[b]),f=sr(sub(div(e2,d2),I("0.25")));
      const L=scl(half(one),vadd(core[a],core[b])),off=scl(f,[neg(V[1]),V[0]]);
      for(const X of [vadd(L,off),vsub(L,off)]){
        const distances=core.map(U=>ds(U,X));pairBoxes++;
        if(distances.some(x=>gt(x,r2))){outside++;continue;}
        assert(distances.every(x=>lt(x,r2)), "boundary ambiguity "+j+" "+a+" "+b);
        assert(distances.every((x,i)=>i===a||i===b||lt(x,e2)||gt(x,e2)), "three mixed ambiguity "+j+" "+a+" "+b);
        inside++;
      }
   }
 }
}
assert(pairBoxes===15600&&inside===6000&&outside===9600);
const R2=sq(I("0.742")),e0=I("0.60570"),r0=I("0.7417"),h0=I("0.73861");
const widths=x=>[sr(sub(R2,sq(add(I(x),half(e0))))),sr(sub(R2,sq(add(I(x),half(r0)))))];
const [u1,v1]=widths("0.3032"),[u0,v0]=widths("0.3023");
assert(lt(add(u1,v1),h0)&&lt(u0,I("0.42937"))&&lt(v0,I("0.31215")));
assert(gt(sub(half(h0),u0),I("-0.0601"))&&lt(sub(v0,half(h0)),I("-0.0571")));
let t0=half(e0);
assert(lt(div(sub(sub(R2,I("0.25")),sq(t0)),t0),I("0.6897")));
assert(lt(sq(I("0.9997")),sub(one,sq(I("0.024")))));
assert(gt(add(mul(I("0.67385"),I("0.9997")),mul(h0,I("0.024"))),I("0.6897")));
assert(gt(h0,I("0.6897"))&&gt(mul(e0,I("0.9997")),I("0.6055")));
assert(gt(mul(I("0.6046"),I("0.44")),I("0.003")));
assert(lt(add(sq(I("0.0009")),sq(I("0.003"))),sq(I("0.004"))));
assert(gt(sub(sq(e0),sq(I("0.002"))),I("0.25")));
assert(gt(sub(I("0.5199"),mul(I("0.3032"),I("0.75"))),zero));
for(let z=0;z<=2;z++)for(let a=0;a<=z;a++){
 assert(2*z+1+a*(a-1)/2<=z+4);
 assert(2*z+2+a*(a-1)/2<=z+5);
}
console.log({ratioIntervals:300,pairBoxes,inside,outside});

