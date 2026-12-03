/*
Erdős dot 2 | Erdős #132 | structural partial theorem | 2026-12-03

Question: every n>=5 distinct planar points should determine a
positive distance smaller than the diameter of multiplicity <=n.
Erdős–Fishburn Conjecture 4 and live entry:
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
Related convex/near-convex cases: https://arxiv.org/abs/2505.04283
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138
The full problem remains unresolved.

THEOREM. Let P be any n>=5 distinct planar points. Suppose there is
a real symmetric matrix H, not a scalar multiple of I, such that
for all pairs of difference vectors v,w from P,
  |v|^2=|w|^2 implies v^T H v=w^T H w.
Then P has at least one positive subdiameter length of multiplicity
at most n. Equivalently, a counterexample must have its distance
ties span the whole two-dimensional trace-zero symmetric space
through the matrices v*v^T-w*w^T. This determines the Euclidean
quadratic form up to scale among all affine deformations preserving
every existing tie, including diameter ties. It does not require
the affine motion to preserve the distance order.

1. A projection criterion.
Diagonalize H in physical orthonormal coordinates x,y. Its two
eigenvalues are distinct, so equality of the two quadratic forms
determines (delta_x^2,delta_y^2) uniquely. In particular each
length has just one horizontal absolute gap and one vertical
absolute gap. If all sites have the same x, they are collinear and
every length occurs at most n-1 times (orient each edge by increasing
y, each vertex has at most one outgoing, and a maximum has none).

Let L>0 be the full x-span. A length with horizontal gap d>L/2
has degree at most two: each vertex can have only one of the
columns x-d and x+d in range, with at most two heights at the
prescribed vertical gap b. Thus any such length is rare. In fact
its graph is a forest: each paired pair of columns is isolated
from the rest, and at b>0 a lowest vertex on any proposed cycle
has at most one higher neighbor in the opposite column. If b=0
the edges are a matching.

If a length with horizontal gap L is not the global diameter D,
it is the desired witness. Otherwise ALL pairs between the two
extreme columns have length D, since each such pair realizes a
length with horizontal gap L. Both columns together have at most
three points: if the vertical gap b0 of D is zero there is one on
each; otherwise two fixed different heights in one column can
both be at gap b0 from at most one height in the other column, by
intersecting two sets of the form {y-b0,y+b0}. A single height
also has at most two neighbors. Therefore there must be at least
one intermediate column, since n>=5.

If an intermediate column is not at the midpoint, it has
horizontal gap strictly between L/2 and L to one extreme column.
A pair realizing that gap cannot have length D, which fixes gap L.
It is a rare witness by the degree bound. The only case left has
exactly the three columns 0,L/2,L. Pick any length realized
between adjacent columns. It is below D. Every pair at this
length has gap L/2 and therefore meets the middle and one extreme
column. If there are just two extreme points combined, there
are at most four such pairs. If there are three, the singleton
contributes at most two and the other extreme column at most
four, totaling at most six, enough for n>=6. If n=5 the middle
has two points and the latter two-by-two graph is a forest by
the same lowest-vertex argument at nonzero vertical gap (and a
matching at zero gap); it gives at most three instead of four.
The total is then at most five. This covers the equality case.

2. Arithmetic consequence in an arbitrary real subfield.
Give the point set coordinates in an affine basis for which
every coordinate is in F, a subfield of R. Write G for the
positive definite Gram matrix of the physical basis vectors.
If the three entries (G11,G12,G22) span an F-vector space of
dimension >=2, expand G in an F-basis of their span:
  G = gamma_1 G_1 + ... + gamma_s G_s,
with symmetric F-valued matrices G_i. These matrices are linearly
independent over F: their coefficient rows have rank s because
the original Gram entries span all the gammas. Rank is unchanged
over R as certified by an F-valued nonzero minor. Equality of
physical lengths of F-coordinate differences forces equality
of every quadratic form u^T G_i u by linear independence of the
gammas over F. Transforming back to orthonormal physical
coordinates, at least one G_i gives an H not proportional to I,
since s>=2. The theorem applies. This includes arbitrary finite
subsets of every translated rational grid whose Gram entries
are not all rational multiples of one number, including oblique
grids. Ordinary square and triangular rational lattices are not
covered by this criterion.

3. Intrinsic field obstruction.
For any noncollinear point set, choose three noncollinear
sites as affine origin and unit basis sites, and let F be the
field generated over Q by all its affine coordinates. Let E
be the field generated by all squared distances divided by
the squared distance of the first basis edge. Always F<=E:
normalized Gram entries and normalized dot products of every
site difference from the origin with the basis vectors belong
to E by polarization (each uses three squared distances).
Invert the normalized Gram matrix over E to recover both
affine coordinates. If the point set is a #132 counterexample,
section 2 implies the Gram entries have F-span dimension one.
The normalized Gram entries therefore belong to F. Every
normalized squared distance is then a quadratic expression in
F, proving E<=F and hence E=F. So no counterexample can be
obtained by introducing a new field of metric coefficients
over the field of affine coordinates. The obstruction is
necessary only, not sufficient.

Checks below: exact coordinate signatures, not floating
point lengths, exercise all branches on structured grids.
The tested signatures (dx^2,dy^2) correspond to actual
distances after applying the diagonal metric (1,sqrt(2)).
Order is compared exactly in Q(sqrt(2)). The proof itself is
not limited to this field, nor to grids. A literature check of
the indexed #132 entry, current discussion route, convex
paper, and lattice/field terms found no general resolution.
No reservation or publication.
*/
import assert from "node:assert/strict";

const cmp=(u,v)=>{
  const a=u[0]-v[0],b=u[1]-v[1];
  if (!a) return Math.sign(b);
  if (!b || Math.sign(a)===Math.sign(b)) return Math.sign(a);
  return Math.sign(a)*Math.sign(a*a-2*b*b);
};
function verify(P){
  const count=new Map();let D=[0,0],L=0;
  for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
    const dx=P[i][0]-P[j][0],dy=P[i][1]-P[j][1];
    const p=[dx*dx,dy*dy],key=p.join(",");
    count.set(key,(count.get(key)||0)+1);
    if(cmp(p,D)>0)D=p;
    L=Math.max(L,Math.abs(dx));
  }
  const witness=[...count].some(([key,k])=>key!==D.join(",")&&k<=P.length);
  assert(witness);
  const extreme=[...count].filter(([key])=>Number(key.split(",")[0])===L*L);
  if (L && extreme.length===1 && extreme[0][0]===D.join(",")) {
    assert(P.filter(([x])=>x===P[0][0]||x===P.at(-1)[0]).length<=3);
    return 1;
  }
  return 0;
}
let grids=0,onlyD=0;
for(const [w,h] of [[3,4],[4,3],[2,6],[1,8]]) {
  const sites=Array.from({length:w*h},(_,i)=>[Math.floor(i/h),i%h]);
  for(let mask=1;mask<1<<sites.length;mask++){
    const p=sites.filter((_,i)=>mask>>i&1);
    if(p.length<5)continue;
    onlyD+=verify(p);grids++;
  }
}
let mid=0;
for(let s=1;s<=12;s++)for(let mask=1;mask<256;mask++){
  const P=[[0,-1],[0,1],...Array.from({length:8},(_,j)=>[s,j-4])
    .filter((_,j)=>mask>>j&1),[2*s,0]];
  if(P.length<5)continue;
  onlyD+=verify(P);mid++;
}
console.log({grids,mid,onlyD});
