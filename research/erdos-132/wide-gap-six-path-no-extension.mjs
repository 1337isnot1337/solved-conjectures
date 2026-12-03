import assert from "node:assert/strict";
/*
Erdos #132 (Erdos–Pach, Erdos–Fishburn Conjecture 4), partial.
Primary: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Earlier results used:
bb06e19f8a132f5366235c9e08796201449054b8 (short graph and common-long P4);
7112af5207f476d2d24709747e4a5197922a218b (metric labels).

Theorem. Let the three largest distances be D>L>r, with
L>sqrt(3)r and no four points pairwise >r. If the short graph
G (distance <=r) has an induced P6, G is exactly P6 or C7. In particular this case is settled,
and no connected wide-gap three-anchor counterexample has
short-graph diameter 5. This leaves graph diameter <=4 and
disconnected graphs, and does not resolve the unrestricted problem.

Proof. Scale r=1. Fix induced path v0,...,v5. The prior metric
labels on this path are L for gaps 2 and 5, D for gaps 3 and 4,
with D>2. The previous chordal reduction shows G is chordal
unless it is exactly C7. The C7 case already has m(r)<=7;
assume G is chordal for the rest of the proof.

Take x outside the path. The induced graph on {x,v0,...,v5}
inherits no induced holes, claws, 3-suns, or independent
four-sets, and no common-long-neighbor P4 of a short pair.
The 3-sun exclusion is from 36bf7fd3d62faf87095e5b368841baf5fa51c655.
Enumerating all 64 masks leaves only 7,14,15,28,30,56,60
(bits 0..5 refer to v0..v5; see exact check below).
For each such graph compute its internal graph distances.
The prior metric lemma applies to this restricted point set
with the original distance parameters: its proofs use only
that longer labels than r are among L,D and no distance
exceeds D. Alternatively, here the restricted set retains
both long labels and D>2, which is enough for the rules
even if r itself does not occur within the subset.

Masks 7,15,56,60 force a K_{2,2} of D-edges, impossible:
two centers at distance at most D have their two equal-D
circle intersections at least sqrt(3)D apart. The mask table
below verifies this using distances in the seven-vertex graph.

Mask 14 makes x long to v0,v4,v5 at L,L,D, respectively,
exactly as v2 is. Distinct points with equal distances to
each of three centers must have those centers on their
common perpendicular bisector. However v0,v4,v5 cannot
be collinear. Otherwise v5 is between v0 and v4 by the
diameter bound and its distance s<=1 from v4. Put v0=(0,0),
v4=(D,0), and write w=v3-v4, with |w|<=1. Because |v3-v0|=D,
w_1=-|w|^2/(2D), so
   |v3-v5|^2=|w+(s,0)|^2=|w|^2(1-s/D)+s^2<=2.
But v3-v5 has length L>sqrt(3), contradiction. Mask 28 is
the reflection of 14 and gives the same contradiction.

Mask 30 makes x short to v1,...,v4 and at distance L from
both v0 and v5. Since v0-v5 has length L, the triangle
(v0,v5,x) is equilateral. The point v1 lies in the unit lens
of v0 and x. Its distance to the third vertex v5 is at
most sqrt(3)L/2+sqrt(1-L^2/4)<=2 by the midpoint estimate
and Cauchy–Schwarz (the lens is empty if L>2). Yet |v1-v5|=D>2.
This excludes the last mask. Thus a chordal G containing
P6 has no further vertices, and m(r)<=5 for n=6.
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
    if(k===6&&d.join()==="2,2,2,4,4,4")return false; // exactly the 3-sun
  }
  for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)if(G[i][j])
    for(const a of sub[4]){
      if(a.some(k=>k===i||k===j||G[i][k]||G[j][k]))continue;
      if(deg(a).join()==="1,1,2,2")return false;
    }
  return true;
}
const survivors=[], noK22=[];
for(let m=0;m<64;m++){
  const G=Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>
    i===j?false:i===6?!!((m>>j)&1):j===6?!!((m>>i)&1):Math.abs(i-j)===1));
  if(!valid(G))continue;
  survivors.push(m);
  const M=G.map((row,i)=>row.map((v,j)=>v?1:i===j?0:100));
  for(let k=0;k<7;k++)for(let i=0;i<7;i++)for(let j=0;j<7;j++)
    M[i][j]=Math.min(M[i][j],M[i][k]+M[k][j]);
  const D=(i,j)=>[3,4].includes(M[i][j]);
  let k22=false;
  for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)
    if(M[i].filter((_,k)=>D(i,k)&&D(j,k)).length>=2)k22=true;
  if(!k22)noK22.push(m);
}
assert(JSON.stringify(survivors)===JSON.stringify([7,14,15,28,30,56,60]));
assert(JSON.stringify(noK22)===JSON.stringify([14,28,30]));
console.log({masks:64,survivors,noK22});
