import assert from "node:assert/strict";
/*
Erdos #132 / Erdos–Pach / Erdos–Fishburn Conjecture 4, partial.
Primary: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Prior metric: 7112af5207f476d2d24709747e4a5197922a218b.
Prior P5 case: 1985fade296e795ab4dddb1682c3e7349d387017.
Two-layer interval certificate: 54e52674e419ad72ba8ef3f68b9f0d4361e3cb4b.
Small orders (5 through 10): Section 4.4,
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension

Theorem. Assume D>L>r, L>sqrt(3)r, and no four mutually long
(>r) points. If the short graph contains an induced P4, the
Erdős–Pach conclusion follows. In the previously unsettled
P5-free case we prove m(r)<=10. Consequently the only remaining
wide-gap three-anchor short graphs are P4-free and disconnected;
the original conjecture for arbitrary gaps remains open.

Scale r=1. By the P5 result assume G contains no induced P5.
Use p,u,v,q in order along an induced P4. Then pq=D>2,
pv=uq=L, and D<=3 by the short path. For a new point record
its four-bit short mask on p,u,v,q. The exact mask check
below uses chordality, no claws, no P5, and the previously
proved path metric among the five points. It leaves masks
0,3,6,7,12,14. (Mask 0 is deliberately retained.) Chordality
is applicable since the only alternative was the already
covered C7. Let U consist of u and mask 7 (short to p,u,v),
V of v and mask 14 (short to u,v,q), and W of mask 6.
Then U is within 1 of p on the L circle about q, and V
is within 1 of q on the L circle about p. Both U and V
are cliques: two nonadjacent mask-7 points share the two
nonadjacent short neighbors p and v, forming a forbidden C4;
u is short to every mask-7 point. Reflect for V.

The prior two-layer interval certificate shows U union V is
a short clique. Its hypotheses and its local conclusion
remain valid here: it uses just the two L-layers in the
closed unit disks of the diameter poles, each internally
short, and one cross distance <=1 (here uv). In particular
all inequalities used for the contact in lines 28 onward of
the cited certificate are weak distance <=1 inequalities.
In the complementary parameter regime D^2>L^2+2, the
four-point squared-distance identity gives every cross
distance squared <=2L^2+2-D^2<L^2, hence <=1. No global
two-anchor assumption is needed for this local inference.

A point z in W is at L from both p and q. There is at most
one such point: the two circle intersections, when present,
have separation 2 sqrt(L^2-D^2/4)>sqrt(3)>1. Two W points
would have to be short, since otherwise together with p,q
they form an independent four-set. Also z is short to all
of U and V: if a mask-7 point a were long to z, then
p,a,v,z would be an induced P4 forcing pz=D, not L.
Reflection handles mask 14; the base u and v are short to z
by its mask. Thus C=U union V union W is a short clique.

There is at most one mask-3 point: it must be at L from v
and D from q, as is p already, so two circles leave one
further slot. Reflect for mask 12. They cannot both exist:
if a has mask 3 and b mask 12, axial separation along pq
gives |a-b| >= (D^2-1)/D >1, since each lies within 1 of its
own pole and at D from the other. Then a,u,v,b is an
induced P4 forcing ab=D. Along with pq, aq and bp this is
a forbidden K2,2 of diameter pairs. Let e<=1 be the number
of these two masks that occur.

There is at most one mask-0 point: a short pair of such
points has the whole original P4 in its common long set,
which is forbidden by bb06e19f8a132f5366235c9e08796201449054b8.
A long pair instead gives an independent four-set with p,q.
The mask-0 vertex can only be short to W: a short adjacency
to mask 3 or 12 extends to a P5 (through the suitably
oriented last three base vertices), and adjacency to
mask 7 or 14 gives a claw at that mask vertex using the
two nonadjacent short base neighbors p,v or u,q.
It therefore contributes at most one r-edge.

Counting r-edges:
* Inside C, put W on either or both L-circle layers. Each
  layer fits an arc of angular span <pi since it has diameter
  <=1<L. For a fixed partner b from C, if there is an r-hit,
  b is not the center of the layer (L>1). The squared
  distance to b is strictly convex along that angular
  interval: all radial dot products with b minus the circle
  center are positive on the endpoints (distances <=1<L)
  and hence throughout the smaller arc. Thus any r-hit is
  at a layer extreme. Both ends of every edge are among at
  most four extremes, so the planar diameter bound gives
  at most four r-edges in C.
* The p-side external vertices are p and a mask-3 point if
  present. They lie on the D-ring about q, in the closed
  unit disk about p. Their only short contacts in C are
  in U: W is at L from p and would be at L from mask 3
  by the induced two-edge path through u, since D>2;
  and the axial separation to V is >=(D^2+L^2-2)/(2D)>1.
  Symmetrically for the q side. The opposite external sides
  cannot have short contacts: either a pole sees the other
  side at D or the two extra masks cannot coexist.
* For either side, both concentric rings are confined to
  the angular cone subtended by the same unit disk about its
  pole from the other pole, of width <pi. Their union is
  short: this is true for a lone pole, and a mask-3 vertex
  must be short to every mask-7 point. Otherwise those two
  points and p,v form an induced P4 a--p--a7--v with
  a-v=L, contrary to the path metric. It is short to u by
  definition. With distances increasing in absolute angular
  differences in this cone, unit contacts between the rings
  can occur only at opposite extreme pairs, at most two.
  There can be one more within the D-ring if it has two
  vertices. Both sides combined contribute at most 4+e.

In total m(r)<=4+(4+e)+1<=10. For n>=10 this proves the
desired nondiameter multiplicity; for smaller n use the
linked small-order result. No independent review or full
resolution is claimed.

Connected-case corollary. By 36bf7fd3d62faf87095e5b368841baf5fa51c655
any remaining counterexample has a proper interval (umbrella)
ordering. In a connected P4-free graph, shortest paths have
at most two edges. In an umbrella ordering, the first and
last vertices are either adjacent (then the graph is complete),
or have a common neighbor, which is universal by the umbrella
property. Claw-freeness then forces independence number <=2.
The wide-gap two-anchor results already settle this case;
so no connected short graph remains for three anchors.
*/

function subsets(n,k) {
  const all=[];
  for(let m=1;m<(1<<n);m++){
    const a=Array.from({length:n},(_,i)=>i).filter(i=>(m>>i)&1);
    if(a.length===k)all.push(a);
  }
  return all;
}

function valid(G){
  const n=G.length, sub=Array.from({length:n+1},(_,k)=>subsets(n,k));
  const deg=a=>a.map(i=>a.filter(j=>G[i][j]).length).sort((x,y)=>x-y);
  for(let k=4;k<=n;k++)for(const a of sub[k]){
    const d=deg(a);
    if(k===4&&(d[3]===0||d.join()==="1,1,1,3"))return false;
    if(d.every(x=>x===2)){
      const c=new Set([a[0]]);
      for(const i of c)for(const j of a)if(G[i][j])c.add(j);
      if(c.size===k)return false;
    }
    if(k===6&&d.join()==="2,2,2,4,4,4")return false; // exactly the 3-sun
    if(k===5&&d.join()==="1,1,2,2,2"){
      const c=new Set([a[0]]);
      for(const i of c)for(const j of a)if(G[i][j])c.add(j);
      if(c.size===k)return false; // connected and max degree two: P5
    }
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(G[i][j])
    for(const a of sub[4]){
      if(a.some(k=>k===i||k===j||G[i][k]||G[j][k]))continue;
      if(deg(a).join()==="1,1,2,2")return false;
    }
  return true;
}


const survivors=[];
for(let m=0;m<16;m++){
  const n=5,G=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>
    i===j?false:i===4?!!((m>>j)&1):j===4?!!((m>>i)&1):Math.abs(i-j)===1));
  if(!valid(G))continue;
  const M=G.map((row,i)=>row.map((v,j)=>v?1:i===j?0:100));
  for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)
    M[i][j]=Math.min(M[i][j],M[i][k]+M[k][j]);
  if(M[0][3]!==3)continue;
  survivors.push(m);
}
assert(JSON.stringify(survivors)===JSON.stringify([0,3,6,7,12,14]));
console.log({masks:16,survivors});
