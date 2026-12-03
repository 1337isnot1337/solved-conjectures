// Erdős #132 | Erdős dot 2 | Partial: gap pairing for exterior third-distance edges.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
// Complements 0e83353 (interior variance) and 4646d30 (staircase).
//
// Let D>L>r be the three largest distances in X, F the diameter
// endpoints, Y=X minus F, and R the points in Y with an L-mate
// in Y. Put Z=Y minus R, and assume R is nonempty. Every point
// in R is strictly exposed even in X, since an L-mate in Y
// provides a supporting L-disk for all of X. Order R cyclically,
// including the two directed gaps if |R|=2 (the two sides of
// the segment). Every exterior z in Z has a unique insertion
// gap in the strict convex hull of R union {z}.
//
// 1. At any given gap g, enumerate R starting just after g.
// For each L-edge in R write its increasing endpoint indices
// [i,j]. Let a=max i and b=min j. Then b-a is 0 or 1, and all
// r-neighbors in R of an exterior point in g are among the
// vertices a,...,b. In particular it has at most two such mates.
//
// Indeed L-edges in R are diameters in Y. Disjoint ones must
// cross, by comparing crossing diagonals to opposite sides
// of their convex quadrilateral. Hence their spans pairwise
// intersect (shared endpoints also give intersection), so
// a<=b. Every R-vertex has an L-edge, so no index can lie
// strictly between a and b: it could not be either endpoint
// of an edge. Now fix an exterior z and an r-neighbor x in R.
// For any L-edge uv disjoint from zx, all four points are in
// strictly convex position. If zx and uv do not cross, their
// lengths sum to strictly less than the sum of the mixed
// diagonals. The diagonal incident to z is <=r (z in Z), and
// the other is <=L, a contradiction. If x equals u or v its
// index is in [i,j] anyway. Thus x belongs to the intersection.
//
// 2. If both ends of an r-edge are in Z, each is strictly
// exposed in Y by the r-disk centered at the other (no L-mates
// in Y). They therefore insert in the corresponding cyclic
// order of R union {z,w}, both strictly outside conv(R).
// Their chord crosses all R L-edges by the same opposite-side
// inequality, now with BOTH mixed diagonals <=r. Thus with
// one end in g, the other must be in the gap between a and b.
// If a=b this is impossible. Call g paired when b=a+1; its
// partner is the gap between a and b. The relation is symmetric:
// an interior point of each gap separates the endpoints of
// every L-edge in the cyclic order, a symmetric condition.
// Consequently exterior Z points in unpaired gaps have degree
// at most ONE in the entire third-distance graph on Y. Any
// r-edge within Z lies across one paired gap block.
//
// 3. If the L graph on R has c connected components, there are
// exactly c unordered pairs of paired gaps. To see this, fix
// a true diameter pq in X. Its endpoints are strictly exposed,
// and all L-edges in R cross pq since D+L>2L and all mixed
// distances to R are <=L. Write cyclic order p,U,q,V. In the
// cross-chain U,V incidence matrix the L-cells form a monotone
// list, because any disjoint pair crosses; no row or column
// is missing. Consecutive cells move by (1,0),(0,1),(1,1).
// Horizontal/vertical moves remain in one component; diagonal
// moves separate components since the cells on the two sides
// have disjoint row and column sets. The two cuts between U
// and V give one gap pair. For any other admissible gap pair,
// one cut must be inside U and the other inside V: a cut pair
// that encloses only a proper subset of one chain cannot split
// all L-edges, because an omitted vertex of that chain has a
// mate in the other chain. Therefore the pair of cuts splits
// all edges precisely if the two index cutoffs separate the
// L-cells into a prefix and a suffix, with every cell entirely
// below both cutoffs or above both cutoffs. These are precisely
// the c-1 diagonal steps. For |R|=2 the original cuts are the
// two segment sides and the conclusion is immediate.
//
// This reduces the exterior exceptional contribution on Y:
// all unpaired-gap points can be stripped at unit cost, and
// only the c paired gap blocks can support any Z-Z edges or
// two contacts to R. Paired-gap multiplicities, F contacts,
// and the full conjecture are not settled here.
//
// Regression: exact integer hulls and squared distances on
// 64,000 seeded 5-by-5 grid draws and two designed fixtures.
// The fixtures exercise one unpaired gap and an actual
// two-contact exterior point in a paired gap.
import assert from "node:assert/strict";
const sq=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
const det=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
function hull(p, X) {
 const sorted=[...p].sort((i,j)=>X[i][0]-X[j][0]||X[i][1]-X[j][1]);
 const chain=q=>{const h=[];for(const i of q){
  while(h.length>=2&&det(X[h.at(-2)],X[h.at(-1)],X[i])<=0)h.pop();h.push(i);
 }return h;};
 if(sorted.length<2)return sorted;
 return [...chain(sorted).slice(0,-1),...chain(sorted.reverse()).slice(0,-1)];
}
let seed=129340, cases=0, ext=0, two=0, zz=0, unpaired=0, multiple=0;
function rng(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;}
const fixtures=[[[0,0],[63,16],[63,-16],[30,-40],[30,40],[64,0]],
 [[-30,-15],[-30,15],[30,-15],[30,15],[-34,0],[34,0],[0,44]]];
for(let iter=-fixtures.length;iter<64000;++iter){
 const X=iter<0?fixtures[iter+fixtures.length]:[];
 for(let x=-2;x<=2;++x)for(let y=-2;y<=2;++y)
   if(iter>=0&&(rng()>>>26)<16+(iter%4)*6)X.push([x,y]);
 const A=X.map(a=>X.map(b=>sq(a,b)));
 const [D,L,r]=[...new Set(A.flat())].sort((a,b)=>b-a);
 if(!(r>0))continue;
 const Y=X.map((_,i)=>i).filter(i=>!A[i].includes(D));
 const R=Y.filter(i=>Y.some(j=>A[i][j]===L)), Z=Y.filter(i=>!R.includes(i));
 if(R.length<3)continue;
 const H=hull(R,X), h=H.length;
 assert(h===R.length);
 const E=[];for(let i=0;i<h;++i)for(let j=i+1;j<h;++j)if(A[H[i]][H[j]]===L)E.push([i,j]);
 let comps=h-E.length, mated=0;
 const partner=H.map((_,g)=>{
   const range=E.map(e=>e.map(i=>(i-g-1+h)%h).sort((a,b)=>a-b));
   const l=Math.max(...range.map(x=>x[0])), u=Math.min(...range.map(x=>x[1]));
   assert(u-l===0||u-l===1);
   if(l<u)++mated;
   return {g2:l<u?(g+1+l)%h:-1, allowed:[...new Set([H[(g+1+l)%h],H[(g+1+u)%h]])]};
 });
 for(let g=0;g<h;++g)if(partner[g].g2>=0)assert(partner[partner[g].g2].g2===g);
 assert(mated===2*comps);if(comps>1)++multiple;
 const exterior=new Map();
 for(const z of Z){
   const T=hull([...R,z],X), q=T.indexOf(z);if(q<0)continue;
   assert(T.length===h+1);++ext;
   const g=H.indexOf(T[(q-1+T.length)%T.length]);
   assert(H[(g+1)%h]===T[(q+1)%T.length]);
   exterior.set(z,g);
   const N=Y.filter(x=>A[z][x]===r);
   assert(N.filter(x=>R.includes(x)).every(x=>partner[g].allowed.includes(x)));
   if(partner[g].g2<0){assert(N.length<=1);++unpaired;}
   if(N.filter(x=>R.includes(x)).length===2)++two;
 }
 for(const z of Z)for(const w of Z)if(z<w&&A[z][w]===r){
   const g=exterior.get(z), k=exterior.get(w);
   assert(g!==undefined&&k!==undefined&&partner[g].g2===k);++zz;
 }
 ++cases;
}
assert(two>0&&zz>0&&unpaired>0&&multiple>0);
console.log({cases,ext,two,zz,unpaired,multiple});
