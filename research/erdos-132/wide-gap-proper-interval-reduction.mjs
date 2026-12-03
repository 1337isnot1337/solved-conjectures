import assert from "node:assert/strict";
/*
Erdos #132 (Erdos–Pach, Erdos–Fishburn Conjecture 4), partial.
Primary: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Previous chordal reduction and common-long-neighbor lemma:
bb06e19f8a132f5366235c9e08796201449054b8.
Proper interval forbidden-subgraph characterization:
https://www.lirmm.fr/~bessy/publis/pic.pdf, Theorem 1.1.

Theorem. Suppose D>L>r, L>sqrt(3)r, and there are at most
three mutually >r points. Then either a nondiameter distance
occurs at most n times, or the graph of distances <=r is a
proper interval graph. In particular the net and 3-sun
obstructions to a proper interval order require no further
case search. The proper interval case remains open here.

Scale r=1 and let G be the short graph. The prior checkpoint
proves G claw-free and chordal unless G is precisely C7,
which already satisfies m(r)<=n. It also proves that the
common long neighbors of a short pair induce no P4.

Exchange inequality. Suppose x,y are short with separation
s in (0,1]. If p is short to x and long to y, and q is short
to y and long to x, then projecting on the oriented xy-axis
via squared-distance differences gives
     |p-q| >= (L^2-1)/s > max(2,L).
This uses L>sqrt(3), so L^2-1>2 and L^2-1>L.
Since L,D are the only long lengths, |p-q|=D>2.

An induced 3-sun consists of an independent leaf triple
and three pairwise-short core vertices, one short to
each pair of leaves and long to the remaining leaf.
For any two leaves choose the corresponding two cores
that exchange them. The exchange inequality makes all
leaf lengths D>2. But no point can be within 1 of both
ends of a D-edge. This rules out the 3-sun.

An induced net has a core triangle, and three independent
leaves each matched to a unique core vertex. Call the cores
0,1,2 and the corresponding leaves 3,4,5. Again the leaves
have all distances D>2, by applying the exchange inequality
to each core pair. For an additional point z the exact
extension check below exhausts the 64 masks of its neighbors
in the fixed net. It rejects induced claws, independent fours,
holes, 3-suns, and common-long-neighbor P4s of short pairs.
The only surviving masks are: all three cores and precisely
one leaf. This statement is only about necessary masks,
not their geometric realizability.

In fact no surviving mask is geometrically realizable. If a
core point x is within 1 of the corresponding leaf a, it
must be at L from each other leaf b,c. For b, the core matched
to b is within 1 of both x and b, so |x-b|<=2<D, and |x-b|>1
by the net or surviving mask. The same applies to c. This
works for original cores and all possible extra points.
The two radius-L circles centered at b,c intersect on the
perpendicular bisector of bc. At most one intersection can
be within 1 of a: in coordinates with bc horizontal, a is
at altitude sqrt(3)D/2>1, and at most one intersection is
strictly on that half-plane (one on the line cannot qualify).
Consequently there is only one point per core type and the
graph is the bare net. The bare net has six short edges total,
so m(r)<=6=n.

The cited characterization states that absence of holes,
claws, nets and 3-suns is equivalent to being a proper
interval graph (equivalently, admitting an umbrella order).
Any counterexample under the hypotheses therefore has that
structure. No claim of resolution or publication.
*/

function subsets(n,k) {
  const all=[];
  for(let m=1;m<(1<<n);m++){
    const a=Array.from({length:n},(_,i)=>i).filter(i=>(m>>i)&1);
    if(a.length===k)all.push(a);
  }
  return all;
}
const sub=Array.from({length:8},(_,k)=>subsets(7,k));
function valid(G){
  const deg=a=>a.map(i=>a.filter(j=>G[i][j]).length).sort((x,y)=>x-y);
  for(let k=4;k<=7;k++)for(const a of sub[k]){
    const d=deg(a);
    if(k===4&&(d[3]===0||d.join()==="1,1,1,3"))return false;
    if(d.every(x=>x===2)){
      const c=new Set([a[0]]);
      for(const i of c)for(const j of a)if(G[i][j])c.add(j);
      if(c.size===k)return false;
    }
    // In a six-vertex graph with these degrees, the high three
    // must be a clique (otherwise need >6 cross edges); the low
    // three are then independent and miss one distinct high vertex.
    if(k===6&&d.join()==="2,2,2,4,4,4")return false;
  }
  for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)if(G[i][j])
    for(const a of sub[4]){
      if(a.some(k=>k===i||k===j||G[i][k]||G[j][k]))continue;
      if(deg(a).join()==="1,1,2,2")return false; // induced P4
    }
  return true;
}
const survivors=[];
for(let m=0;m<64;m++){
  const G=Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>
    i===j?false:i===6?!!((m>>j)&1):j===6?!!((m>>i)&1):
      (i<3&&j<3)||Math.abs(i-j)===3));
  if(valid(G))survivors.push(m);
}
assert(JSON.stringify(survivors)===JSON.stringify([15,23,39]));
console.log({masks:64,survivors});
