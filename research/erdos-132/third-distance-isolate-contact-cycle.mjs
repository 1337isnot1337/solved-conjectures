// Erdős #132 | Erdős dot 2 | Partial: the runner-up-isolate contact graph is almost a forest.
// Exact conjecture: https://doi.org/10.1016/0166-218X(94)00046-G
// https://www.erdosproblems.com/132
//
// Bipartite equal-disk lemma. Let C and T be finite planar sets
// (with separate vertex copies if they overlap) and suppose
// |x-z|<=r for every x in C and z in T, where r>0. The bipartite
// graph of pairs at equality has at most ONE cycle in total.
// Its 2-core is empty or one alternating cycle. If it has k
// connected components, including isolates, its edge count is
// at most |C|+|T|-k+1; omit the +1 in the acyclic case.
//
// Proof. Empty sides or a single center are immediate. Set
// K = intersection of the closed disks of radius r centered at C.
// If K has no interior then it is empty or a singleton: two
// distinct points of K would have a midpoint strictly inside
// every disk. In this case the graph is a forest. Otherwise
// its boundary is a simple closed curve, via radial projection
// from any interior point. For each center x, the part A_x of
// its circle lying in K is empty, one point or one closed arc.
// Indeed each other disk cuts that circle in a closed arc of
// angular length strictly less than pi (or the empty set).
// When the total intersection is nonempty, cut the circle at
// the antipode of any point in the intersection; none of the
// short arcs contains this cut, so the intersection is an
// ordinary closed interval. All nonempty A_x lie on the boundary.
//
// Positive-length A_x have disjoint relative interiors and
// meet only at endpoints: distinct equal circles meet in at
// most two points, and any meeting inside K's boundary when K
// has interior is transverse. External tangency would make
// their two-disk intersection a singleton. At a transverse
// crossing neither circle can continue in both directions
// within the other's disk. All boundary points belong to
// some A_x. Thus the positive arcs form a cyclic partition
// of the boundary, with the two-arc case having two distinct
// shared endpoints. Singletons impose no additional segments.
//
// A center with singleton A_x has degree at most one. After
// removing those centers, a T-point in an arc interior has
// degree at most one. The remaining graph is a subgraph of
// the alternation of positive arcs and their shared boundary
// junctions, with an arc represented by its center. This is
// one cycle before omitting unsampled junctions. No other cycle
// can exist. This also describes exactly when a cycle survives:
// every junction between consecutive positive arcs is in T.
//
// Application. Let D>L>r be the top three distances in X,
// and T the global L-isolates away from the D-endpoints F.
// Then all distances from T to X are <=r. In particular, take
// R to be the non-diameter points with an L-mate that is also
// non-diameter, and take I=(X minus R) intersect conv(R).
// No diameter endpoint is in I, since it is exposed. Convexity
// of squared distance with anchors in R gives all distances
// from I to X strictly below L, hence I is contained in T.
// Moreover, an r-neighbor x in X outside F union R would
// have all its distances to R <=r; expressing z in I as a
// nontrivial convex combination from R would force |x-z|<r.
// So the ENTIRE third-distance graph touching I is bipartite
// between I and F union R and has at most one cycle. Equivalently
// with k connected components counting isolates, it contributes
// at most |I|+|F|+|R|-k+1 third-distance edges. Compare the
// independent pointwise variance bounds in 0e83353. This does
// not eliminate the other gap-block edges or settle #132.
//
// A cycle can occur even at third rank with genuine r-bounded
// points: center set {(±3,0),(0,±3)}, T={(±1,±1)}. Squared
// ranks are D²=36, L²=18, r²=17. Each T-point binds two disks,
// and the entire active incidence graph is one 8-cycle.
//
// Check: 60,000 deterministic grid draws plus the sharp fixture,
// with both the actual r-bounded set and a filtered center set.
import assert from "node:assert/strict";
const d=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
let seed=8371982,sets=0,checks=0,cycles=0,links=0;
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
 assert(cycleRank<=1);cycles+=cycleRank;++checks;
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
console.log({sets,checks,cycles,links});
