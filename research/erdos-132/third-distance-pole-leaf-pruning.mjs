// Erdős #132 | Erdős dot 2 | Partial: peel the long third-distance pole fans.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
// General large-distance bound used below:
// https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
// (Proposition (2.1), with k=3; not a convex-position bound.)
//
// Write D>L>r for the top three distances, F for the diameter
// endpoints, f=|F|, Y=X minus F, R for Y vertices with an L-mate
// in Y, and Z=Y minus R. Let T be the vertices with no distance
// larger than r, equivalently the global L-isolates in Y.
// For every p in F, group its r-neighbors in T into their
// shortest covering circle arc. Let P be the union of the
// interior neighbors on these arcs, ignoring groups of size
// at most two. Then:
//
// * Every member of P is a degree-one vertex in the entire
//   r-graph, its unique r-neighbor being its own pole p.
// * None of the groups of interior neighbors overlap. After
//   deleting P, each pole has at most two r-neighbors in T.
//   Thus the number of r-pairs between F and T is <= |P|+2f.
// * The same first two assertions hold for an arbitrary set
//   of arc centers, with T still restricted to vertices whose
//   distances to ALL of X are <=r.
//
// Proof of the arc claim: each pair of T points is at most r
// apart. Points of T at radius r from p lie in an arc of
// width <=pi/3 (fix one direction, lift the others to +/-pi/3,
// and compare the extremes). Take its two endpoint marks a,b.
// For any x in X other than p, |x-a|,|x-b|<=r. At angle θ on
// the circle the second derivative of squared distance to x
// equals 2r times the radial unit vector dotted with x-p.
// This dot product is at least |x-p|²/(2r)>0 at the endpoints,
// and positive throughout by positive linear combinations.
// Consequently the squared distance of every interior point
// to x is strictly less than r². Its only r-mate is p.
//
// Whole F-bound after this peel. Let M consist of the L-middle
// leaves on the arcs of Y L-neighbors centered at F (as in
// 9767f97), and let t be the number of nonempty middle-leaf
// groups. Let B=Z minus (M union T), b=|B|. Every member of B
// has an L-mate in F and must be an extreme mate on that
// pole's Y L-arc, hence b<=2f. The previous linear leaf bound
// (7b108c5) gives m_r(F,M)<=4f-2t. The general large-distance
// theorem on F union B gives at most 5(f+b) r-edges there,
// including F-F edges and using that only D,L can be larger,
// even if fewer labels survive in the subset. The gap-chain
// monotonicity (e428da4, for |R|>=3) gives m_r(F,R)<=2f.
// Adding and counting each pair only once bounds all r-edges
// incident to F by
//    |P| + 13f + 5b - 2t <= |P| + 23f - 2t.
// If only F-F and F-Z edges are counted omit the 2f from R.
// In particular, a large number of third-distance contacts
// to diameter endpoints must come from pendant r-leaves,
// not from vertices that carry additional third-distance
// load. Removing these leaves costs exactly one r-edge each;
// it need not preserve that r is the third label, so bounds
// on the remainder are always for the original fixed label.
// The constants still leave a gap to m(r)<=|X|.
//
// Regression: 60,000 seeded grid subsets and two integer
// fixtures exercising r- and L-middle arcs at actual poles.
import assert from "node:assert/strict";
const ds=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
let seed=8675309, cases=0, middle=0, exterior=0, exception=0;
function rng(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;}
const fixtures=[[[0,0],[68,0],[66,0],[65,0],[63,16],[63,-16]],
 [[0,0],[63,-49],[65,0],[63,16],[63,-16],[11,-23]]];
for(let it=-fixtures.length;it<60000;++it){
 const X=it<0?fixtures[it+fixtures.length]:[];
 if(it>=0)for(let x=-2;x<=2;++x)for(let y=-2;y<=2;++y)
   if((rng()>>>26)<16+6*(it%4))X.push([x,y]);
 const A=X.map(x=>X.map(y=>ds(x,y)));
 const [D,L,r]=[...new Set(A.flat())].sort((a,b)=>b-a);
 if(!(r>0))continue;
 const idx=X.map((_,i)=>i), F=idx.filter(i=>A[i].includes(D)), Y=idx.filter(i=>!F.includes(i));
 const T=Y.filter(i=>!A[i].includes(L));
 const Z=Y.filter(i=>Y.every(j=>A[i][j]!==L));
 function marks(N){
  if(N.length<=2)return N;
  let a,b,best=-1;
  for(const i of N)for(const j of N)if(A[i][j]>best)[a,b,best]=[i,j,A[i][j]];
  return [a,b];
 }
 const P=new Set(), M=new Set();
 for(const p of F){
   const N=T.filter(i=>A[p][i]===r), e=marks(N);
   for(const z of N)if(!e.includes(z)){
     assert(!P.has(z)&&idx.filter(j=>A[z][j]===r).length===1);
     P.add(z);++middle;
   }
   const H=Y.filter(i=>A[p][i]===L), f=marks(H);
   for(const z of H)if(!f.includes(z)){
     assert(!M.has(z)&&Z.includes(z)&&idx.filter(j=>A[z][j]===L).length===1);
     M.add(z);
   }
 }
 const B=Z.filter(i=>!T.includes(i)&&!M.has(i));
 assert(B.length<=2*F.length);
 const sum=(S,U,d)=>S.reduce((n,i)=>n+U.filter(j=>A[i][j]===d).length,0);
 const rest=sum(F,T.filter(i=>!P.has(i)),r);
 assert(rest<=2*F.length); exterior+=rest;
 exception+=sum(F,B,r);
 const mt=sum(F,[...M],r);
 assert(mt<=4*F.length);
 const bsum=sum(F,B,r)+sum(F,F,r)/2;
 assert(bsum<=5*(F.length+B.length));
 assert(sum(F,Z,r)+sum(F,F,r)/2<=P.size+21*F.length);
 ++cases;
}
assert(middle>0&&exterior>0&&exception>0);
console.log({cases,middle,exterior,exception});
