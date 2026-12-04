/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM FOR NORMALIZED CM SETS
2026-12-03

Full conjecture (Erdős–Fishburn Conjecture 4): for every n>=5
distinct planar sites, some positive distance below the diameter
has at most n unordered realizations. The unrestricted
conjecture is not resolved here.
Primary source: https://doi.org/10.1016/0166-218X(94)00046-G
Entry and discussion: https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
Later work: https://arxiv.org/html/2505.04283v5
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM. Normalize the runner-up distance to 1. Suppose the
points lie in one CM field K in C, and if the unit graph has more
edges than vertices it has at least one overfull component in
which the ratio of every two incident unit rays is a root of
unity. Then the full conclusion of #132 holds for this set.
In particular it holds for every normalized CM configuration
with algebraic-integer unit differences, and hence for every
normalized cyclotomic integer configuration, with no conductor
restriction. For the integrality implication, every conjugate
of such a difference has modulus one (CM conjugation commutes
with embeddings); Kronecker then makes it a root of unity.
Only the normalized unit differences need be integral, not the
coordinates or other differences.

The same theorem holds assuming only that the normalized
squared distances generate a totally real number field F,
in place of the existence of K. To see this in a hypothetical
counterexample, take two nonparallel incident unit edges in C
(a branch has at least three rays, so such a pair exists).
Translate and rotate so their common site is 0 and their
vectors are 1 and z, with z a nonreal root of unity. Squared
distances to 0, 1 and z give the two inner products against
1 and z by polarization. Their Gram matrix has entries in F
and is invertible, so every coordinate in the basis (1,z)
lies in F. Thus the points are in F(z). Since 2 Re(z) is in
F and all its conjugates are strictly between -2 and 2,
F(z) is a totally imaginary quadratic extension of the
totally real field F, i.e. a CM field. This justifies applying
the CM reduction even without assuming it at input.

Suppose there is a counterexample. Unit multiplicity is >n by
definition. Take an overfull component C with the indicated
root ratios. Its 2-core must be the exact six-point,
seven-edge configuration in research commit
69ee2dce92a865175138fc2e0e8b82b43283d567. Set h=sqrt(3)/2,
g=h-1/2. Center the core at the origin and normalize the
horizontal unit edge to be real and positive. The six pins
are A,B=(+-1/2,0) and the four ( +-g,+-1/2 ) with independent
signs. Write D for the diameter, D^2=5-4h=1+4g^2.
For every embedding of the CM field the diameter label
stays the unique label of multiplicity <=n, by Hopf–Pannwitz
and invariance of multiplicity. In particular every conjugate
squared distance is bounded above by the conjugate D^2.
No assumption about the new runner-up label is made.

1. No unit edge can attach from outside to one of these pins.
Write v for the unit direction of a putative extra edge, in
the coordinate system above. It is a root of unity by
multiplying incident ray ratios along a path in C. Fix all
directions in mu_12, which fixes the pin coordinates and D^2.
Every embedding of Q(mu_12,v) extends to a number field
containing the points and mu_12, and CM conjugation still
commutes (the compositum of the CM field with Q(mu_12) lies
in a CM field, or use that each embedding restricted to the
original CM field and Q(mu_12) commutes with conjugation).
Thus every image of v under this fixed-mu_12 group is a unit
ray from the same pin, ending within D of each fixed pin.

For the upper right corner P=(g,1/2), compare the other
endpoint P+v to (g,-1/2) and (-g,1/2). In every one of those
embeddings, 2+2 Im(v)<=D^2<2 and
1+4g^2+4g Re(v)<=D^2=1+4g^2. So v lies in the lower-left
quadrant. For the left horizontal endpoint, the two
right-corner unit rays (h,+-1/2) give
h Re(v) - |Im(v)|/2 >= 1-D^2/2 >0. If Re(v)<=1/2,
either it is nonpositive or |Im(v)|>=h and the left side
is nonpositive. Hence Re(v)>1/2. Reflection covers the
other pins. Either way all images lie in an arc whose
half-width is at most 60°, so their average has magnitude
at least 1/2.

If ord(v) does not divide 12, average instead by the CRT
over the subgroup fixing mu_12. A lift on the 2- or 3-power
part above the prescribed exponents in 12 gives zero if
that power exceeds the corresponding one in 12. Otherwise
the prime-to-12 part s>1 has primitive root average
mu(s)/phi(s) of magnitude at most 1/4 (s has a prime >=5).
In all cases this contradicts magnitude >=1/2. Thus v is a
twelfth root. In the original embedding no two-step diameter
is possible inside C, by commit 28daa5ddf95ef395038e747f4ed3f012d6fa416a.
The two existing pin rays span 60° at every pin, so a new
ray must be their midpoint (their arc is the only set of rays
within 60° of both). At the horizontal endpoints the midpoint
is already occupied. At the upper right corner the midpoint
would end at R=(g-1/2,1/2-h). Its squared distance to the
fixed lower left corner is 7-8h. An embedding sending
h to -h would give 7+8h>5+4h, contradicting diameter
dominance. Thus C is exactly the six pins, not merely a core.

2. Geometric classification of all possible outside sites.
Every outside site either lies in the intersection L of
the six closed unit disks, or is at distance D from at
least one pin. The latter case demands two pins at D:
* At A=(-1/2,0), if a candidate (x,y) is in the two unit
  disks centered at (-g,+-1/2), then
  (x+g)^2+y^2<=3/4-|y|. Put k=1/2-g=1-h. The squared
  distance to A is <=3/4+2kh+k^2=1. So a site at D from
  A cannot be within 1 of both other pins.
* For P=(g,1/2), use the lens of the unit disks centered
  at B=(1/2,0) and U=(-g,1/2). Their two boundary
  intersections are (-g,-1/2) and (1/2,1).
  The farthest point from P on either complete circle is
  not in the other disk: on U's circle it is U+(-1,0),
  horizontally more than 1 from B; on B's circle it is
  B+(B-P)/|B-P|, and (B-U) dot (B-P)>0 while |B-U|=1.
  Therefore the maximum distance from P on the intersection
  is attained at an endpoint of the circular arcs. The
  first endpoint is at D and is a pin; the second has
  distance <1. The maximum is attained only at the first
  endpoint, since a smooth boundary critical point other
  than the full-circle maximum is a strict local minimum.
  Thus an outside site at D from P cannot be within 1 of
  both B and U. Reflections cover the remaining cases.

The exact enumeration below solves the two radius-D
circle equations for each of 15 pairs of pins and checks
all six distance constraints. There are just two allowed
intersection points, the poles (0,+-Y), Y=sqrt(D^2-g^2)-1/2.
They do not coexist: 2Y>D. Neither has unit distance from
a pin. The enumeration uses exact BigInt signs in
Q(sqrt(3)) extended by a single positive square root,
not floating tolerances or an assumed numerical picture.

Every outside site in L has norm <1/2. By symmetry it
suffices to look along rays in the first quadrant. At
radius 1/2, for x,y>=0, the square to far corner
(-g,-1/2) is 1/2+g^2+2g*x+y >= 1/2+g^2+g=1,
since x+y>=1/2 and 2g<1; equality is only at (1/2,0),
already a pin. Along each ray this square increases
strictly. Therefore two outside sites in L can never be
at unit distance. The entire unit graph outside C has
no edges, or is a star centered at the unique pole
together with isolated vertices. In particular if there
are m>=1 sites outside, there are at most m-1 such edges,
and no edges to C by part 1. The total is <=7+m-1=n,
a contradiction. If m=0, the distance 2g<1 occurs on
exactly two pairs of corners, so the six pins alone are
not a counterexample either. This proves the stated family.

The unrestricted problem still requires a method for
components without root-of-unity ratios or at least one
non-Euclidean embedding of the intrinsic distance field.
*/

import assert from "node:assert/strict";
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
function rat(a=0n,b=0n,d=1n){
  assert(d!==0n);
  if(d<0n){a=-a;b=-b;d=-d;}
  const g=gcd(gcd(a,b),d);return [a/g,b/g,d/g];
}
const N=n=>rat(BigInt(n)),neg=([a,b,d])=>[-a,-b,d];
const plus=([a,b,d],[c,e,f])=>rat(a*f+c*d,b*f+e*d,d*f);
const minus=(x,y)=>plus(x,neg(y));
const times=([a,b,d],[c,e,f])=>rat(a*c+3n*b*e,a*e+b*c,d*f);
const inv=([a,b,d])=>rat(a*d,-b*d,a*a-3n*b*b);
const div=(x,y)=>times(x,inv(y));
const sgn=a=>a>0n?1:a<0n?-1:0;
function sign([a,b]){
  if(!a||!b||sgn(a)===sgn(b))return sgn(a||b);
  return sgn(a)*sgn(a*a-3n*b*b);
}
function radicalSign(A,B,W){
  assert(sign(W)>0);
  const a=sign(A),b=sign(B);
  if(!a||!b||a===b)return a||b;
  return a*sign(minus(times(A,A),times(W,times(B,B))));
}
const plusV=(A,B)=>A.map((x,i)=>plus(x,B[i]));
const minusV=(A,B)=>A.map((x,i)=>minus(x,B[i]));
const scale=(A,s)=>A.map(x=>times(x,s));
const dot=(A,B)=>A.map((x,i)=>times(x,B[i])).reduce(plus);
const Q=v=>dot(v,v);
const half=rat(1n,0n,2n),g=rat(-1n,1n,2n);
const d2=rat(5n,-2n), zero=N(0), one=N(1);
const pts=[[neg(half),zero],[half,zero],[g,half],[g,neg(half)],[neg(g),neg(half)],[neg(g),half]];
const pairCases=[];
let tested=0,accepted=0;
for(let i=0;i<6;i++)for(let j=0;j<i;j++){
  const v=minusV(pts[i],pts[j]), p=[neg(v[1]),v[0]], M=scale(plusV(pts[i],pts[j]),half);
  const q=Q(v),W=minus(div(d2,q),rat(1n,0n,4n));
  assert(sign(W)>0);
  for(const s of [-1,1]){
    tested++;
    const good=pts.every(P=>{
      const V=minusV(M,P);
      const A=plus(Q(V),times(W,q)), B=times(N(2*s),dot(V,p));
      return radicalSign(minus(A,one),B,W)<=0 || radicalSign(minus(A,d2),B,W)===0;
    });
    if(!good)continue;
    accepted++;pairCases.push([i,j,s]);
    assert(sign(p[0])===0 && sign(M[0])===0);
    assert(radicalSign(M[1],times(N(s),p[1]),W)*sign(M[1])<0);
  }
}
assert(JSON.stringify(pairCases)==="[[4,3,-1],[5,2,1]]");
const Y2=minus(d2,times(g,g)); // Y = sqrt(Y2)-1/2.
assert(radicalSign(N(-1),N(2),Y2)>0);
// (2Y)^2-D^2 = 4Y2+1-D^2-4 sqrt(Y2).
assert(radicalSign(minus(plus(times(N(4),Y2),one),d2),N(-4),Y2)>0);
// Pole-to-pin unit equalities: neither horizontal end, nor a corner.
assert(radicalSign(minus(Y2,half),N(-1),Y2)!==0);
assert(radicalSign(d2,N(-2),Y2)!==0);
let short=0,unit=0;
for(let i=0;i<6;i++)for(let j=0;j<i;j++){
  const a=Q(minusV(pts[i],pts[j]));
  if(sign(minus(a,times(N(4),times(g,g))))===0)short++;
  if(sign(minus(a,one))===0)unit++;
}
assert(short===2&&unit===7);
console.log({tested,accepted,pairCases,short,unit});
