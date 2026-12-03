/*
Erdős dot 2 | #132 | PARTIAL THEOREM: sublinear angular progression
cores force a diverging number of rare distances.
Source: Erdős–Fishburn, Conjecture 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Live entry: https://www.erdosproblems.com/132
Discussion: https://www.erdosproblems.com/forum/thread/132
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

For each fixed K>=1 there is C_K such that the following holds
for sufficiently large n. Suppose m>=C_K*n^(8/9) of n planar
sites occur on one circle at angles from
  alpha + {0,1,...,N-1}*tau (mod 2*pi),
where N<=K*n and 0<tau with N*tau<=2*pi. Then at least m/4
distinct positive subdiameter distances occur at most n times.
In particular both the existence and the divergence question
hold for this family. This allows a sublinear part of one
regular polygon of order O(n) or a progression on a shorter
arc, with no restriction on the remaining sites. Neither
question is settled here for unrestricted planar sets.
This strengthens the fixed-density bounded-grid conclusion in
92c7267. It does not improve that checkpoint's arbitrary-circle
density bound.

1. Two angular blocks, unequal squared shifts.
Call an angular block a set of angles in beta+tau*I modulo
2*pi for an interval I of at most 4N consecutive integers.
For two blocks with the same step tau, consider squared-label
families u+v*cos(theta), u'+v'*cos(theta'), with angles in the
respective blocks, v,v' nonzero and shifts u!=u'. Their overlap
has size O(N^(2/3)) with an absolute constant.

To see this, each block can be folded into [0,pi] by finitely
many affine sign/translation charts: the length before
folding is at most 8*pi. Each chart lies in a real translate
of tau*Z and in an interval of length at most 4N*tau.
For an equality, solve cos(y)=a-b*cos(x) with a,b nonzero,
where x,y are the folded angles; b may have either sign.
The allowable x form an interval since cos is monotone on
[0,pi]. On its interior y=acos(a-b*cos(x)) is monotone and
has at most two changes of convexity: the numerator of its
second derivative, aside from the factor -b, is
  a*b*cos(x)^2+(1-a^2-b^2)*cos(x)+a*b.
It is not identically zero. Restricting y to the other chart
interval only trims the domain because y is monotone.
After rescaling both coordinates by 1/tau a chart's contact
points are in a translated integer lattice and the Manhattan
length is at most 8N. On each strictly convex or concave
piece, successive lattice displacement vectors are distinct
(strictly ordered slopes). For h displacements, at most
O(R^2) have Manhattan norm <=R. Taking R a fixed small
constant times sqrt(h), their total length is Omega(h^(3/2)).
Thus each piece has O(N^(2/3)) contacts, including its finitely
many endpoints. Summing the bounded charts gives the overlap
claim. This is the convex lattice-arc argument used for
regular grids in 2faa163 and 92c7267; restricting both
coordinates to their block widths is important when tau is
very small or not a rational angle.

2. Find a bounded total number of angular blocks.
Normalize the reference circle to radius one, and let A be
the m reference sites in the progression. Write b_X for the
total number of positive labels X determines. If b_X>n, then
at least b_X-1-floor(binom(n,2)/(n+1))>=n/2 labels are positive
and subdiametral with multiplicity <=n: there are at most that
floor of labels of multiplicity >=n+1 plus at most one diameter
to discard. So assume b_X<=n.

For each site P not at the circle center, let F(P) be its
positive squared lengths to A. By circle intersection
|F(P)|>=(m-1)/2. Group P by its radius z>0. On each radius
select a maximal family of points with pairwise disjoint
F(P). Altogether let p be the number of representatives.
Across a pair with different radii their pin sets overlap
in at most C0*N^(2/3) labels: the two squared shifts 1+z^2
differ, and each uses an angular block with N indices. Across
a pair with the same radius they were selected disjointly.

If p>=q=ceil(4*n/m), select q reps. Inclusion-exclusion truncated
after pairs gives a union of size at least
  q*(m-1)/2 - binom(q,2)*C0*N^(2/3) > n
under the size condition in the theorem, for large n and
C_K sufficiently large. For detail, q<=5n/m and the overlap
loss is O_K(n^(8/3)/m^2), at most a small constant times m
since m^3>=C_K^3*n^(8/3); the first term is >=2n-O(n/m).
This contradicts the label budget, so p<q<=5n/m.

For each non-representative P of radius z, maximality supplies
a representative Q at the same radius with a shared label.
For some indices j,k in [0,N-1] a cosine equality gives
  phi_P = phi_Q+(j-k)*tau
or
  phi_P = 2*alpha-phi_Q+(j+k)*tau       (modulo 2*pi).
The same alternatives cover the representatives (use index
difference zero). Hence all positive-radius sites on each
ring lie in at most twice its number of representatives
of angular blocks, each with at most 2N-1 indices.
There are at most 2p blocks in all, regardless of the number
of distinct radii. This uses overlap, not membership in a
finite angular subgroup.

3. Labels local to one squared shift are automatically rare.
Choose one reference site A0. Its positive squared labels to
A give a family F of >=(m-1)/2 labels, all with shift 2 and
cosine arguments in a single block. The squared lengths from
a pair of positive-radius rings of radii r,s have shift
sigma=r^2+s^2 and nonzero amplitude -2rs. For a pair of the
blocks in section 2 the argument differences lie in one
block of at most 4N-3 indices. If sigma!=2, section 1
bounds its overlap with F by C1*N^(2/3), with C1 absolute.
There are at most (2p)^2 block pairs. Delete from F every label
realized in a different-shift family, every label realized
using the center (at most p labels), and the overall diameter
(at most one). This deletes at most
  4*C1*p^2*N^(2/3) + p + 1 = O_K(n^(8/3)/m^2)+O(n/m)
labels. Increase C_K so the first term is <=m/8, after which
at least m/4 labels remain for large n.

For a surviving label every realizing pair has sum of squared
radii equal to 2. Positive squared-radius classes pair with
their unique complementary class (2-r^2); the possible
self-complementary class is radius one. Thus classes in
distinct-radius pairs are disjoint. A distance between two
positive-radius classes has bipartite maximum degree at most
two, by intersecting two distinct circles about different
centers. It uses at most twice the smaller class size, hence
at most the sum. Within the single self-complementary class
there are at most as many pairs as vertices by the same
degree-two bound. Sum over the disjoint class pairs and
the self class to obtain multiplicity <=n for each surviving
label. This proves the claimed m/4 lower bound without a
counterexample assumption.

Source comparison: the prior circle/point-set work
https://math.colgate.edu/~integers/v55/v55.pdf and distinct
distances between circles https://arxiv.org/abs/2011.08098
do not give the single-shift multiplicity bound. See also the
live entry/discussion and the different scope of
Clemen–Dumitrescu–Liu https://arxiv.org/html/2505.04283v5 .
The n^(8/9) cutoff comes from bounding all contaminated
labels by O(p^2 N^(2/3)); sharpening those aggregate
overlaps is a possible route to a lower exponent.

Replay: exact arithmetic checks of the complementary
radius matching budget and the progression overlap cover
(in a finite cyclic angle model, including wrapping).
The tests supplement the proofs above.
*/
import assert from "node:assert/strict";
let cap=0,phases=0;
for(let lim=1;lim<=9;lim++)for(let mask=1;mask<(1<<lim);mask++){
  const u=Array.from({length:lim},(_,i)=>mask>>i&1?i+1:0).filter(x=>x);
  const counts=Object.fromEntries(u.map(i=>[i,1+((13*i+7*mask)%27)]));
  for(let t=1;t<=2*lim;t++){
    let e=0;
    for(let i of u)for(let j of u)if(i<=j&&i+j===t)
      e+=i===j?counts[i]:2*Math.min(counts[i],counts[j]);
    assert(e<=Object.values(counts).reduce((a,b)=>a+b,0));cap++;
  }
}
for(let N=3;N<=32;N++){
 const modulus=7*N+3, tau=7, alpha=2,m=N;
 const mod=x=>((x%modulus)+modulus)%modulus;
 const A=Array.from({length:m},(_,i)=>mod(alpha+i*tau));
 const pins=p=>new Set(A.map(a=>{const d=mod(a-p);return Math.min(d,modulus-d);}).filter(d=>d>0));
 for(let Q=0;Q<modulus;Q+=3){
   const off=pins(Q), covered=new Set();
   for(let j=-(N-1);j<=N-1;j++)covered.add(mod(Q+j*tau));
   for(let j=0;j<=2*N-2;j++)covered.add(mod(2*alpha-Q+j*tau));
   for(let P=0;P<modulus;P+=2)if([...pins(P)].some(x=>off.has(x))){
     assert(covered.has(P));phases++;
   }
 }
}
console.log({cap,phases});
