// Erdős #132 | Erdős dot 2 | Partial: third-distance budget in paired gaps.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
// Extends exterior-third-distance-gap-pairing.mjs (2c99f3f).
//
// Use D>L>r, Y=X minus diameter endpoints, R=vertices with an
// L-mate in Y, Z=Y minus R. Assume |R|>=3. The paired gaps of
// R support all Z-Z r-edges. Fix one paired block, with B all
// exterior Z points inserting in its two gaps. Call a point
// active when it has an r-mate in Z, quiet otherwise. Let k be
// the number of components of the active r-graph (0 if empty).
//
// The r-edges in Y touching B are at most
//    |B|+2 if no point is active,
//    |B|+6-k (<=|B|+5) otherwise.
// More precisely active vertices account for at most
//    (# active vertices)-k+4
// edges including their R contacts, and quiet vertices at most
//    (# quiet vertices)+2.
// Summing with the unpaired-gap unit bound gives at most
//    (# exterior Z vertices)+5c
// r-edges in Y touching exterior Z, where c is the number of
// connected components of the runner-up graph on R.
//
// Proof. Write the cyclic order of the two gaps as a, P, b and
// c, Q, d, with P,Q the active points. A and B gap boundaries
// can share a vertex; the arguments below use quadrilaterals
// containing at most one such boundary vertex at a time.
// All the active points are strictly exposed in Y by their
// Z mates' r-disks, so their cyclic orders can be read together
// with R. A point in either gap can have R r-contacts only at
// the two ends of the other gap (2c99f3f).
//
// Within P x Q all distances are <=r, and disjoint r-edges
// cross. Their cells form a monotone list as in the L-graph:
// consecutive cells sharing a row or column add a vertex and
// diagonal steps separate components. Thus there are exactly
// |P|+|Q|-k r-edges within the active block.
//
// Only the first point of P can see c at r. If a later point
// p sees c at r, take any earlier point p' of P and its r-mate
// q' in Q. In cyclic order p',p,c,q', the opposite sides p'q'
// and pc have sum 2r. The crossing diagonals p'c and pq'
// have strictly larger sum, impossible since these are Z-Y
// distances bounded by r. Reversing both orders handles d
// and the last point of P, and rotating the labels gives the
// analogous two sites in Q. This proves the four-attachment
// bound regardless of the number of active r-components.
//
// Each quiet point has at most two R contacts, and at most
// one quiet point in either gap can have two. For example a
// point in the first gap with two contacts belongs to the
// intersection of the radius-r circles about c and d. The
// two possible intersections are on opposite sides of line
// cd; the first gap is not the gap cd, so cd remains an
// actual side of the strictly convex hull of R with that
// point, which must be on the fixed inner side of that line.
// This proves the total quiet bound. There are no r-edges
// from B to another exterior Z block or to interior Z, by
// the paired-gap localization. No F contacts are counted.
//
// The active excess +3 for a connected block is sharp in X:
// use R = {(±16,±13)}, active points (0,±17), and diameter
// endpoints (±p,0) where p=sqrt(1531)-16 is between 23 and 24.
// The top labels are D=2p, L=sqrt(1700), r=34. The rectangle
// diagonals and far-column pole contacts have length L.
// The pole-to-active and near-column pole distances are below
// r, as are the rectangle sides and near-row active contacts.
// The two active points have mutual distance r, and each
// sees the two opposite row corners at r, giving five edges
// with only two active vertices (and k=1). Thus simply
// budgeting at most one edge per exterior point is false.
// The bound handles this block but does not resolve #132.
//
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
let seed=129340, cases=0, ext=0, two=0, zz=0, unpaired=0, multiple=0, blocks=0, attach=0;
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
 for(let g=0;g<h;++g){
   const j=partner[g].g2;
   if(j<g)continue;
   const B=[...exterior].filter(([,k])=>k===g||k===j).map(([z])=>z);
   const active=B.filter(z=>B.some(w=>A[z][w]===r));
   const quiet=B.filter(z=>!active.includes(z));
   const coreEdges=active.reduce((n,z)=>n+active.filter(w=>w>z&&A[z][w]===r).length,0);
   const rCount=T=>T.reduce((n,z)=>n+R.filter(x=>A[z][x]===r).length,0);
   const aCount=rCount(active); attach+=aCount;
   assert(aCount<=4);
   if(active.length)assert(coreEdges<=active.length-1);
   assert(rCount(quiet)<=quiet.length+2);
   assert(coreEdges+aCount+rCount(quiet)<=B.length+(active.length?5:2));
   ++blocks;
 }
 ++cases;
}
assert(two>0&&zz>0&&unpaired>0&&multiple>0);
console.log({cases,ext,two,zz,unpaired,multiple,blocks,attach});

// Exact arithmetic inequalities for the sharp active fixture below.
assert(39**2<1531&&1531<40**2&&42**2>1700&&46**2>1700);
assert(16**2+30**2===34**2&&24**2+17**2<34**2);
assert(8**2+13**2<34**2&&32<34&&26<34);

