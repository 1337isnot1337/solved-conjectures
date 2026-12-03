// Erdős #132 | Erdős dot 2 | Partial: angular budget for the sole possible contact cycle.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
// Builds on third-distance-isolate-contact-cycle.mjs (a1e71de).
//
// Let the bipartite graph of pairs at distance r between C and T
// have a cycle, with all cross distances <=r. Write its alternating
// vertices in boundary order as x_i in C, z_i in T, with x_i
// touching z_{i-1},z_i. Put phi(s)=2 asin(s/(2r)). Then
//
//   sum_i phi(|x_i-x_{i+1}|) + sum_i phi(|z_{i-1}-z_i|) = 2pi.
//
// Indices are cyclic; a two-center cycle counts both transitions.
// In particular the two polygonal walks together have Euclidean
// length at most 2pi*r, and the center polygon alone has length
// strictly less than 2pi*r. More exactly, for K the intersection
// of radius-r disks at C, its perimeter is
//   r * (2pi - sum_i phi(|x_i-x_{i+1}|)).
//
// Proof. The cycle in a1e71de runs through every positive-length
// boundary arc of K and all their junctions. Along the x_i arc
// the outward normal sweeps the minor central angle between the
// two radius vectors, which is phi(|z_{i-1}-z_i|). The arc is
// shorter than a semicircle since it lies in another congruent
// disk. At z_i the outward normal cone runs from z_i-x_i to
// z_i-x_{i+1}. Its angle, again shorter than pi, is
// phi(|x_i-x_{i+1}|) by the chord formula. The normal turns
// through 2pi around a convex boundary, with no missing angles:
// the smooth arcs supply the intervening normals and adjacent
// normals at a corner sweep the corresponding normal cone.
// The perimeter consists just of the lengths of the arcs.
// The walk length bound uses s<=r*phi(s) term by term.
//
// In #132 at third distance r, a center-to-center transition
// longer than r must have length L or D, the two larger labels.
// If l and d count these transitions, the cycle must satisfy
//   l * 2 asin(L/(2r)) + d * 2 asin(D/(2r)) < 2pi
// (only evaluate a term when its count is nonzero). Each such
// jump turns more than pi/3, so l+d<=5. At most two jumps can
// have length >=sqrt(3)r, and any jump length >=2r is impossible.
// This applies without assuming the T points or centers are in
// any prescribed convex layer; it includes the interior graph
// from a1e71de. It does not exclude cycles in general or settle
// the conjecture.
//
// Five long jumps are possible at actual third rank. Let C be
// the vertices of a regular unit-circumradius pentagon, fix
// r=11/10, and put in T all five boundary junctions of K.
// The farthest center at any nonzero angle is the pentagon vertex
// nearest its antipodal direction; along the five angular
// bisectors this changes to its adjacent pentagon vertex. Since
// K contains an open disk about the origin the five arcs have
// positive length and the junctions are distinct. Averaging
// squared distances to the five centers gives |z|²+1<=r² for
// each z in K, so all distances within T are at most
// 2*sqrt(r²-1)<r. Cross distances are <=r with equality at
// the junctions, and both pentagon lengths exceed r (the side
// has squared length (5-sqrt(5))/2>121/100). Hence in C union T
// the third rank is r and all five cycle jumps have length L.
//
// Regression: extract the cyclic 2-cores from exact grid
// incidence graphs; evaluate the angle identity numerically
// on existing cycles only. The chord proof above is exact.
import assert from "node:assert/strict";
const d=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
let seed=8371982,sets=0,checks=0,cycles=0,links=0,maxError=0,maxLongJumps=0;
function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
const fixture=[[-3,0],[3,0],[0,-3],[0,3],[-1,-1],[-1,1],[1,-1],[1,1]];
function test(A,C,T,r){
 const adj=Array.from({length:C.length+T.length},()=>[]);
 for(let i=0;i<C.length;++i)for(let j=0;j<T.length;++j){
   assert(A[C[i]][T[j]]<=r);
   if(A[C[i]][T[j]]!==r)continue;
   const k=C.length+j;adj[i].push(k);adj[k].push(i);++links;
 }
 let cycleRank=0;const seen=new Set();
 for(let i=0;i<adj.length;++i)if(!seen.has(i)){
   let sum=0,n=0;const q=[i];seen.add(i);
   for(const x of q){++n;sum+=adj[x].length;for(const y of adj[x])if(!seen.has(y)){
     seen.add(y);q.push(y);
   }}
   cycleRank+=sum/2-n+1;
 }
 assert(cycleRank<=1);
 if(cycleRank){
   const deg=adj.map(a=>a.length), queue=deg.map((d,i)=>d<2?i:-1).filter(i=>i>=0);
   for(const i of queue)for(const j of adj[i])if(--deg[j]===1)queue.push(j);
   const on=deg.map((d,i)=>d>=2?i:-1).filter(i=>i>=0);
   let total=0,long=0;
   for(const i of on){
     const [a,b,...extra]=adj[i].filter(j=>on.includes(j));
     assert(a!==undefined&&b!==undefined&&!extra.length);
     const side=i<C.length?T:C, shift=i<C.length?C.length:0;
     const chord=A[side[a-shift]][side[b-shift]];
     total+=2*Math.asin(Math.sqrt(chord/(4*r)));
     if(i>=C.length&&chord>r)++long;
   }
   maxError=Math.max(maxError,Math.abs(total-2*Math.PI));
   maxLongJumps=Math.max(maxLongJumps,long);
   assert(Math.abs(total-2*Math.PI)<1e-8&&long<=5);
 }
 cycles+=cycleRank;++checks;
 return cycleRank;
}
for(let iter=-1;iter<60000;++iter){
 const X=iter<0?fixture:[];
 if(iter>=0)for(let x=-2;x<=2;++x)for(let y=-2;y<=2;++y)
   if((rng()>>>26)<16+6*(iter%4))X.push([x,y]);
 const A=X.map(a=>X.map(b=>d(a,b)));
 const [D,L,r]=[...new Set(A.flat())].sort((a,b)=>b-a);
 if(!(r>0))continue;
 const all=X.map((_,i)=>i), T=all.filter(i=>A[i].every(v=>v<=r));
 const z=test(A,all,T,r);
 if(iter<0)assert(D===36&&L===18&&r===17&&z===1);
 const C=all.filter(i=>(rng()>>>29)<5);
 const S=all.filter(i=>C.every(j=>A[i][j]<=r));
 test(A,C,S,r);
 ++sets;
}
assert(cycles>0);
console.log({sets,checks,cycles,links,maxError,maxLongJumps});

