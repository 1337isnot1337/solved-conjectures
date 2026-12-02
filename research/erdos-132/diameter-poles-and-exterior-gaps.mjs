// Erdős #132 | Erdős dot 2 | Partial: diameter endpoints use the same gap pairs.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
// Extends exterior-third-distance-gap-pairing.mjs (2c99f3f).
//
// Use D>L>r, F for the D-endpoints, Y=X minus F, R for vertices
// of Y with an L-mate in Y, and Z=Y minus R. Assume |R|>=3.
// Every point of F and R is exposed in X. A gap of the hull R
// has at most one partner: the gap across which a chord splits
// every L-edge. There are exactly c pairs of gaps for c
// components of the L graph on R, as shown in 2c99f3f.
//
// 1. Every p in F inserts in a paired gap g. Every D-mate q
// inserts in its partner h. In the cyclic order p,U,q,V with
// U,V the two chains of R, |p-u| is strictly INCREASING along
// U and |p-v| strictly DECREASING along V. Thus p sees any
// distance at most twice in R, and its r-mates are within
// two R-vertices of the partner gap (at most four candidate
// vertices over every pole in one gap). If it has an L-mate
// in a chain, that mate is the one nearest gap h in that
// chain, and the r-mate, when present, is the next inward.
//
// Proof: all R L-edges cross pq, since disjoint noncrossing
// would give D+L strictly less than a mixed diagonal sum <=2L.
// Thus the gap relation applies to pq. Use strict Monge for
// opposite chains: A[i,j]+A[k,l]>A[i,l]+A[k,j] for i<k,j<l,
// since the two entries on the left are crossing diagonals.
// To prove decreasing order along V, insert p as the first
// row before U. For j<l in V choose an L-witness in column j,
// row k in U. Monge gives A[p,j]+A[k,l]>A[p,l]+L, and
// A[k,l]<=L. To prove increasing order along U, insert p as
// the last column after V. For i<k in U choose an L-witness
// in row k at column j in V. Monge gives A[i,j]+A[k,p]>
// A[i,p]+L, and A[i,j]<=L. All distances from p to R are <=L,
// so the rank statements follow. The chains U,V depend on
// g,h only, not on which p,q in their gaps were chosen.
//
// 2. Let z be a point in Z strictly outside conv(R). If
// |p-z|=r with p in F, z inserts either in p's partner gap,
// or in p's OWN gap in the special case that one of U,V has
// only one R vertex. So a point in an unpaired gap has no
// r-contacts in F and, by 2c99f3f, has r-degree <=1 in ALL X.
//
// To prove 2, if p and z are in different gaps, then both
// are exposed in R union {p,z}. Indeed adding either replaces
// just that gap's side of the R hull by two sides and leaves
// every other original side in place. The other point lies
// strictly outside a different side and remains exposed.
// Hence an r-edge pz must cross all R L-edges (else the two
// mixed diagonals, incident respectively to p and z, sum to
// at most L+r, contradicting the strict quadrilateral inequality).
// This forces the partner gap. If they are in the same gap
// and z is exposed in their combined hull, the same crossing
// argument rules out that gap. Otherwise z is inside or on
// the added triangle with vertices p and the ends a,b of the
// gap; z is not one of the three vertices. If both U,V have
// at least two vertices, the monotonicities in 1 give
// |p-a|,|p-b|<L, hence both <=r. Strict convexity of squared
// distance to p now yields |p-z|<r, ruling out this case too.
//
// This confines every exterior F-Z r-edge to a single block
// and bounds all F-R r-incidences by 2|F|. It does not bound
// the total number of F-Z contacts within a block or settle
// #132. The double F-R incidence really occurs: four core
// points (±16,±13), with p=(0,17), q=(0,-25), give D=42,
// L=sqrt(1700), r=34; p sees both bottom corners at r.
//
// Exact integer check: 64,000 seeded grid samples and three
// fixtures, including a pole with two third-distance mates.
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
let seed=129340, cases=0, ext=0, two=0, zz=0, unpaired=0, multiple=0, poles=0, poleR=0, twoPoleR=0,poleZ=0,sameGap=0;
function rng(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;}
const fixtures=[[[0,0],[63,16],[63,-16],[30,-40],[30,40],[64,0]],
 [[-30,-15],[-30,15],[30,-15],[30,15],[-34,0],[34,0],[0,44]],
 [[-16,-13],[-16,13],[16,-13],[16,13],[0,17],[0,-25]]];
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
 for(let p=0;p<X.length;++p)if(!Y.includes(p)){
   const T=hull([...R,p],X), pos=T.indexOf(p);
   assert(pos>=0&&T.length===h+1);
   const g=H.indexOf(T[(pos-1+T.length)%T.length]), j=partner[g].g2;
   assert(j>=0);
   for(let q=0;q<X.length;++q)if(A[p][q]===D){
     const Q=hull([...R,q],X), loc=Q.indexOf(q);
     assert(H.indexOf(Q[(loc-1+Q.length)%Q.length])===j);
   }
   const U=[],V=[];
   for(let a=(g+1)%h;;a=(a+1)%h){U.push(H[a]);if(a===j)break;}
   for(let a=(j+1)%h;;a=(a+1)%h){V.push(H[a]);if(a===g)break;}
   for(let a=1;a<U.length;++a)assert(A[p][U[a-1]]<A[p][U[a]]);
   for(let a=1;a<V.length;++a)assert(A[p][V[a-1]]>A[p][V[a]]);
   const hits=R.filter(x=>A[p][x]===r);
   assert(hits.length<=2&&hits.every(x=>[...U.slice(-2),...V.slice(0,2)].includes(x)));
   for(const [z,k] of exterior)if(A[p][z]===r){
     assert(k===j||k===g);
     if(k===g){assert(Math.min(U.length,V.length)===1);++sameGap;}
     ++poleZ;
   }
   poleR+=hits.length;if(hits.length===2)++twoPoleR;++poles;
 }
 ++cases;
}
assert(two>0&&zz>0&&unpaired>0&&multiple>0);
console.log({cases,ext,two,zz,unpaired,multiple,poles,poleR,twoPoleR,poleZ,sameGap});

