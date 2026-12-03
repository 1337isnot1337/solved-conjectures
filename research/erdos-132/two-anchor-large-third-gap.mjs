// Erdős #132 | Erdős dot 2 | Partial theorem: two-anchor large third gap.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
//
// Let D>L>r be the three largest distances and suppose no
// triple of points is pairwise farther apart than r. If
//   D>2r and L²>((3+sqrt(13))/2)r²,
// then #132 holds. More precisely either r is a diameter label
// of disjoint short clusters and has <=n edges, or r has <=10
// edges in all of X. In the latter case n>=10 is immediate;
// for n<10 use the known small cases in Section 4.4 of:
// https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
// The same proof works under D>2r, L>sqrt(3)r, and at least one
// of D<(L²-r²)/r or D²>L²+2r². All statements are partial.
//
// Fix a diameter p,q on the horizontal axis at 0 and D. Every
// point is in exactly one of their closed radius-r disks: at
// least one by the no-triple hypothesis, at most one by D>2r.
// Let U,V be these two sets. All U points see q at a long
// distance, so U has diameter <=r by the no-triple hypothesis;
// likewise V. Split U=U_L union U_D by the distance to q, and
// analogously V by the distance to p.
//
// For a in U_s and b in V_t, with s,t in {L,D}, the axial
// separation is at least (s²+t²-2r²)/(2D): the x coordinate of
// a is (D²+|a-p|²-s²)/(2D) and the symmetric formula holds
// for b. If either s or t equals D this lower bound is >r,
// since D²+L²-2r²>2Dr. Thus all cross r-edges are U_L-V_L,
// and their existence requires D>=(L²-r²)/r. If none exists,
// sum Hopf–Pannwitz within U and V to get m(r)<=n.
//
// If a cross r-edge exists and L²/r² exceeds (3+sqrt(13))/2,
// then D²/r² >= (L²/r²-1)^2 > L²/r²+2. For any a∈U_L,b∈V_L
// the four-point squared-distance identity gives
//   |a-b|² + D² <= |a-p|²+|a-q|²+|b-p|²+|b-q|²
// (the difference is |a+b-p-q|²).
// Hence |a-b|² <= 2L²+2r²-D² < L², so |a-b|<=r.
// The set C=U_L union V_L now has diameter <=r.
//
// Each ring in U or V spans a short angular interval around
// its center (the directions from the opposite pole to a
// radius-r disk lie in a cone of width 2 asin(r/D)<pi/3).
// Within one ring there is at most one r-edge, between its
// extreme angles. Between the two concentric rings of U, the
// distance increases strictly with absolute angular difference
// in this cone. An r-edge must maximize that difference;
// only the two opposite extreme pairs can do so. Likewise V.
//
// Every r-edge in C touches only the at most four extreme
// points of its two rings. For a cross edge fix a∈U_L and
// parameterize V_L on its radius-L circle centered at p.
// For every point b∈V_L we have |a-b|<=r<L, so the radial
// dot product with a-p is positive; it stays positive between
// the extremes by positive combinations of their radial
// directions. Thus squared distance is strictly convex in
// angle, and an r-edge can only hit an extreme. Apply the same
// argument fixing b. The diameter graph on these at most four
// extreme points has <=4 r-edges. Outside C there are at most
// two U_L-U_D edges plus one U_D-U_D edge, and similarly V.
// Thus m(r)<=4+3+3=10.
//
// Three-anchor reduction (not a proof for that case): given
// three pairwise long-separated anchors, the same disk packing
// argument as 00de21f shows each additional point is within r
// of at most two of them. Those with at most one short anchor
// meet at least two long circles, giving at most 21 such
// additional points (three anchor pairs, each with 8 circle
// intersection slots minus at least one excluded slot, since
// both D-D intersections cannot coexist at distance <=D).
// The remaining points live in three pair lenses; each lens
// has diameter at most 2 sqrt(r² - L²/4)<r by the midpoint
// identity. Their long label to the third anchor puts each
// on one of two circular arcs. Bounding interactions between
// the lens families is still needed.
//
// Exact integer regression on bimodal lattice sets and fixtures.
// All labels in the code are squared.
import assert from "node:assert/strict";
const sq=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
const pairs=(Q)=>Q.flatMap((x,i)=>Q.slice(i+1).map(y=>[x,y]));
let seed=481236,sets=0,anchored=0,cross=0,proved=0,alt=0;
function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
const fixtures=[[[0,0],[8,0],[18,0],[26,0]],[[0,0],[9,0],[19,0],[28,0]],
 [[0,0],[2,0],[80,0],[82,0]],
 [[0,0],[30012,-12505],[30012,12505],[32513,0],[32487,1300]]];
for(let i=-fixtures.length;i<75000;++i){
 const X=i<0?fixtures[i+fixtures.length]:[];
 if(i>=0){
   for(let s=0;s<2;++s)for(let j=-2;j<=2;++j)for(let k=-1;k<=1;++k)
   if((rng()>>>29)===0)X.push([s*(7+i%13)+j,k]);
 }
 const A=X.map(a=>X.map(b=>sq(a,b))), [D,L,r]=[...new Set(A.flat())].sort((a,b)=>b-a);
 if(!(r>0&&D>4*r&&L>3*r))continue;
 ++sets;
 const idx=X.map((_,j)=>j);
 if(pairs(idx).some(([a,b])=>A[a][b]>r&&idx.some(c=>A[a][c]>r&&A[b][c]>r)))continue;
 ++anchored;
 const poles=pairs(idx).filter(([a,b])=>A[a][b]===D);
 for(const [p,q] of poles){
   const U=idx.filter(a=>A[p][a]<=r),V=idx.filter(b=>A[q][b]<=r);
   assert(U.length+V.length===idx.length&&U.every(a=>!V.includes(a)));
   assert(pairs(U).every(([a,b])=>A[a][b]<=r)&&pairs(V).every(([a,b])=>A[a][b]<=r));
   const U1=U.filter(a=>A[a][q]===L),U2=U.filter(a=>A[a][q]===D);
   const V1=V.filter(b=>A[b][p]===L),V2=V.filter(b=>A[b][p]===D);
   const hits=U.flatMap(a=>V.filter(b=>A[a][b]===r).map(b=>[a,b]));
   if(hits.length)++cross;
   assert(hits.every(([a,b])=>U1.includes(a)&&V1.includes(b)));
   if(hits.length)assert(D*r>=(L-r)**2);
   const E=(Z)=>pairs(Z).filter(([a,b])=>A[a][b]===r).length;
   const mix=(Z,W)=>Z.reduce((n,a)=>n+W.filter(b=>A[a][b]===r).length,0);
   assert(E(U2)<=1&&E(V2)<=1&&mix(U1,U2)<=2&&mix(V1,V2)<=2);
   const mir=L*L-3*L*r-r*r>0;
   if(!hits.length||D>L+2*r||mir){
     if(mir)++alt;
     if(hits.length){
       assert(D>L+2*r&&U1.every(a=>V1.every(b=>A[a][b]<=r)));
       assert(E([...U1,...V1])<=4&&E(idx)<=10);
     } else assert(E(idx)<=idx.length);
     ++proved;
   }
 }
}
assert(cross>0&&proved>0&&alt>0);
console.log({sets,anchored,cross,proved,alt});
