// Erdős #132 | Erdős dot 2 | Partial: a large near-regular core.
// Exact target: https://www.erdosproblems.com/132
// Erdős–Fishburn 1995, Conjecture 4: https://doi.org/10.1016/0166-218X(94)00046-G
// Compare the exact-spectrum regular-circle arguments in commit
// 475c23d and §4.3 of the specialist research on #132. Unlike that
// argument, this permits extra labels and deleted polygon vertices.
//
// Let X have n points, diameter D with multiplicity d, and put
// b=floor((n(n-1)/2-d)/(n+1)). Suppose Y consists of the vertices
// of a regular N-gon with ell vertices deleted, inside X, and no
// vertex of Y is an endpoint of any diameter of X. Set m=floor(N/2)
// and Mmin=ceil(N/2). If
//   ell<m, N-ell>b, and 3*(m+Mmin)>5*(b+ell)+2,
// then X satisfies the Erdős–Pach conjecture. In particular this
// applies asymptotically to a diameter-free full regular core
// whose size exceeds (5/6+epsilon)n.
//
// Proof. If no subdiameter label is rare, there are at most b
// subdiameter labels. Radius-normalize the original polygon to 1.
// The full set of m original chord lengths survives in Y: for a
// nonantipodal length the full graph has N edges and degree 2,
// so deletion removes at most 2ell<N edges; for the antipodal
// length the matching loses at most ell<m edges. None is D.
//
// Fix an endpoint x of a diametral pair. It is not the center:
// if so then independent of x's mate, the two endpoints cannot
// form a diameter with Y attaining a chord longer than 1 and
// having the center in its convex hull. For the convex hull fact,
// fewer than m vertices were deleted, leaving more vertices
// than fit in an open semicircle. At the center, the distance to
// any distinct mate is strictly below some Y-to-mate distance by
// strict convexity of squared norm. This also follows directly
// from the fact x is outside conv(Y), since every y in Y is
// strictly closer than D to x's diameter mate.
//
// At least two y in Y have equal distances to x, since N-ell>b
// and all distances from x to Y are below D. Reflection in the
// radius line through x interchanges these two vertices; it
// preserves the full regular polygon. Thus the projections of
// all full-polygon vertices onto the direction of x, taken once
// each from largest to smallest, are cos(phi+j*theta) in order,
// with theta=2pi/N, both endpoints in [0,pi], and one consecutive
// integer index interval. Indeed the vertex arguments relative
// to that radius are a full symmetric grid of integral or half-
// integral multiples of theta, folded into [0,pi]. Their number
// M is at least ceil(N/2) as each projection is taken at most
// twice. Their virtual squared distance list from x is a strictly
// increasing list B, B_j=1+a^2-2a*cos(phi+j*theta), a=|x|>0.
// At most ell entries of B are missing from the actual list to Y.
// The squared chord list A_i=2-2*cos(i*theta), 1<=i<=m, also
// strictly increases. There are at least k=m+M-ell-b common
// entries between A and the ACTUAL list to Y.
//
// Match all actual common entries, increasing in both lists.
// A block of successive matches contiguous in both FULL lists
// ends only at a skipped entry of A or B. If there are K>=k
// matches, there are at most 1+(m-K)+(M-K) blocks. If each
// block had length <=2 then 5K<=2+2(m+M), contradicting
// 3(m+M)>5(b+ell)+2. Therefore there is a triple of identical
// squared distance values consecutive in both full lists.
//
// Every affine cosine sequence T_j=C+lambda*cos(phi+j*theta)
// satisfies T_{j-1}-2*cos(theta)*T_j+T_{j+1}=2*(1-cos(theta))*C.
// Applying this to the matched triple yields 2=1+a^2, or a=1.
// Since x is on the unit circle and even one matched chord
// occurs, its angular difference to the corresponding y is
// +/-i*theta. Hence x is a vertex of the original polygon.
// This holds for every diameter endpoint. Their distance D
// would then be an original chord length, and every such length
// already occurs inside Y. That contradiction proves the result.
//
// For the odd two-disjoint-diameter case with n>=15 and no L-isolates
// away from the four endpoints, the n-4 nonendpoints are strictly
// convex by the disk-tangent argument in commit 9c63943. If they
// have Altman's minimum number of labels, they form an odd regular
// polygon; take N=n-4 and ell=0 here. Then b=m+1 and the strict
// inequality is m>4, true for n>=15. The still-open subcase is
// exactly one extra label over Altman's bound (or loss of vertices
// from the convex core to L-isolates); this argument does not
// classify near-minimal nonregular convex polygons.
//
// Finite check of the purely combinatorial triple step, exact
// integer indices. Not a verification of the geometric theorem.
import assert from "node:assert/strict";
let checks=0;
for(let m=1;m<=8;m++)for(let M=1;M<=8;M++){
  for(let a=1;a<(1<<m);a++)for(let b=1;b<(1<<M);b++){
    const A=Array.from({length:m},(_,i)=>i).filter(i=>a>>i&1);
    const B=Array.from({length:M},(_,i)=>i).filter(i=>b>>i&1);
    const K=A.length;
    if(K!==B.length || 5*K<=2+2*(m+M))continue;
    assert(A.some((v,i)=>A[i+2]===v+2&&B[i+2]===B[i]+2));
    ++checks;
  }
}
console.log({checks});
