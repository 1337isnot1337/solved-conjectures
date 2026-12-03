// Erdős #132 | Erdős dot 2 | Partial: linear third-distance arc-leaf bound.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// Catalogue: https://www.erdosproblems.com/132
// Extends arc-leaf-two-stage-charging.mjs (0b9af15).
//
// Let D>L>r be the three largest distances in X. Let F be the set
// of diameter endpoints, f=|F|, and Y=X\F. For p in F with at
// least three L-mates in Y, let its arc run between its two
// outermost mates (marks); the intervening mates are leaves.
// Let t be the number of such active centers. The number of
// third-distance pairs with at least one arc leaf is <=4f+2t,
// hence <=6f, independently of how many leaves the arcs contain.
//
// Geometry used twice: whenever >=2 points of Y are L from a
// center c in X, those points lie on an arc of angular width
// <=pi/3. Indeed each pair is at distance <=L, and relative to
// any one direction all others are within pi/3; the two extreme
// directions then differ by <=pi/3 (their spread is at most
// 2pi/3 and their pairwise minor angular separation is <=pi/3).
// For any z in X other than c, squared distance to points on
// this arc is strictly convex in angle: its second derivative
// is 2L times the dot product of z-c and the radial unit vector.
// At both ends this product is >=|z-c|^2/(2L)>0 because both
// marks belong to Y and so their distances to z are <=L. The
// intervening radial vectors are positive combinations of
// the endpoint directions. Consequently the whole arc lies
// in K = intersection of the closed L-disks centered at X,
// and its interior lies strictly inside all these disks other
// than c's. An interior leaf has exactly one L-mate in X.
//
// A geometric mark is in at most two ACTIVE arcs. When any
// active arc exists, K contains three noncollinear points on
// that arc and has interior. Its boundary is a simple closed
// curve, e.g. by radial parametrization from an interior point.
// Each arc from an active center lies in this boundary and
// occupies one of the two boundary directions from its mark.
// Two arcs in the same direction overlap on an interval and
// hence have the same circle and center. Equivalently, every
// shared mark of distinct active centers is a two-arc junction.
//
// Fix a leaf y of p and a point x at distance r from y. The
// larger endpoint value on the assigned monotone branch of
// p's arc is >r by strict convexity. It must be L (marks are
// in Y), and for fixed x and assigned mark a there is at most
// one y. To assign, use the left endpoint when the derivative
// at y is <=0 and the right endpoint otherwise. If x=p there
// is no third-distance pair. If x is itself a leaf, no mark
// is an L-mate of x, so there are no leaf-leaf pairs.
//
// If x is in Y, x must be one of the two extreme Y L-mates of
// the assigned mark a (one choice if that set is a singleton).
// To see this, use strict convexity on the arc centered at a
// that contains those mates, this time with the original y as
// the fixed point. All values at the mates are <=r^2 since y
// has just one L-mate, its center p in F, and cannot see D.
// An interior mate then has value strictly below r^2. There
// are <=2 choices x per arc mark and <=1 hit y per x, hence
// at most 4t leaf-to-Y pairs.
//
// If x is in F, an assigned mark a must be an outermost Y
// L-mate of x: any interior mate has unique L-neighbor x,
// while the mark has L-neighbor p != x. Thus each x offers
// at most two geometric marks, each in at most two active
// arcs. When x itself is active its own arc occupies one of
// these two slots at each mark and cannot produce this hit.
// This gives at most 2t+4(f-t)=4f-2t leaf-to-F pairs.
//
// This removes the potentially unbounded degree and mark
// duplication in the earlier weighted leaf estimate. It does
// not bound all nonleaf third-distance pairs or prove #132.
//
// Regression: check every subset of 16 optional integer planar
// points with four fixed points. The pool includes shared marks,
// high-degree marks, and third-distance pairs to both Y and F.
//
import assert from "node:assert/strict";
const sq=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
const pool=[[0,0],[65,0],[63,16],[63,-16],[68,0],[60,25],[60,-25],
 [11,-23],[24,-36],[30,-40],[16,-16],[17,24],[24,36],[30,40],
 [32,0],[70,0],[63,-49],[47,14],[38,11],[30,7]];
let checked=0, mixed=0, toF=0, repeated=0, marksWithThree=0;
for(let w=0;w<2**16;++w){
 const X=pool.filter((_,i)=>i<4 || (w>>(i-4)&1));
 const A=X.map(a=>X.map(b=>sq(a,b)));
 const [D,L,r]=[...new Set(A.flat())].sort((a,b)=>b-a);
 if(r<=0)continue;
 const F=A.map(row=>row.includes(D));
 const Y=F.map((v,i)=>v?-1:i).filter(i=>i>=0);
 const M=A.map((row,p)=>{
   const ix=Y.filter(i=>row[i]===L);
   if(ix.length<2)return {marks:ix,leaves:[]};
   // Maximum squared chord is the endpoint pair of a <=60 degree arc.
   let a,b,max=-1;
   for(const i of ix)for(const j of ix)if(A[i][j]>max)
     [a,b,max]=[i,j,A[i][j]];
   return {marks:[a,b],leaves:ix.filter(i=>i!==a&&i!==b)};
 });
 const acts=M.map((o,i)=>o.leaves.length&&F[i]?i:-1).filter(i=>i>=0);
 if(!acts.length)continue;
 const leaves=new Set(acts.flatMap(p=>M[p].leaves));
 const f=F.filter(Boolean).length, t=acts.length;
 for(const a of Y){
   const k=acts.filter(p=>M[p].marks.includes(a)).length;
   assert(k<=2); if(k===2)++repeated;
   if(k&&Y.filter(x=>A[a][x]===L).length>=3)++marksWithThree;
 }
 assert(leaves.size===acts.reduce((n,p)=>n+M[p].leaves.length,0));
 let nF=0,nY=0;
 for(const y of leaves)for(let x=0;x<X.length;++x)if(A[y][x]===r){
   assert(!leaves.has(x));
   if(F[x])++nF;else {
     assert(Y.some(a=>A[x][a]===L)); ++nY;
   }
 }
 assert(nF<=4*f-2*t && nY<=4*t && nF+nY<=4*f+2*t);
 ++checked; mixed+=nY; toF+=nF;
}
assert(checked>0&&mixed>0&&toF>0&&marksWithThree>0&&repeated>0);
console.log({checked,mixed,toF,repeated,marksWithThree});
