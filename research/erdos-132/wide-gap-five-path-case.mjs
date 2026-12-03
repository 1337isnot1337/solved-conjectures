import assert from "node:assert/strict";
/*
Erdos #132 / Erdos–Pach / Erdos–Fishburn Conjecture 4, partial.
Primary: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Dependencies: 7112af5207f476d2d24709747e4a5197922a218b (metric labels);
07a44396c771539e6a5f4f3b4e6b9c0eb341f3eb (P6 case);
36bf7fd3d62faf87095e5b368841baf5fa51c655 (short-graph reduction),
bb06e19f8a132f5366235c9e08796201449054b8 (common-long P4).

Theorem. Suppose the top three distances D>L>r satisfy L>sqrt(3)r,
and no four points are mutually farther than r. If the short
graph contains an induced five-vertex path, the Erdős–Pach
conclusion holds. This is a structural case, with no invocation
of the known small-order classification. Combined with the
proper interval reduction, any still-open connected case in
this regime must have short-graph diameter at most three.

Proof. Scale r=1. If the graph is the exceptional C7 or it
contains an induced P6, the prior checkpoints give the result.
Otherwise it is chordal, claw-free, has no 3-sun or independent
four-set, and the common nonneighbors of a short pair induce
no P4 (ignore the pair itself). Fix the path v0,...,v4. The
prior metric lemma implies D>2, and nonedges of the path have
label L at gap 2 and label D at gaps 3 or 4. These metric
rules also apply to graphs induced by the path and extra points.

For one extra point x, use the five-bit mask of its short
neighbors on the path. The exact check below leaves only
6,7,12,14,28, imposing the forbidden subgraphs above and P6,
then rejecting a K2,2 of diameter labels and a common short
neighbor of two diameter endpoints. The common-neighbor rejection follows from D>2; the K2,2
rejection follows from the diameter bound: on two
radius-D circles centered at separation <=D the two
intersection points would be >=sqrt(3)D apart. An empty
mask is impossible because the path has an independent triple.

Masks 6 and 7 both give x distances L to v3 and D to v4,
as v1 already has. Two circles have at most two intersections,
so together these two masks add at most one point. Reflecting
the path gives the same bound for masks 12 and 28 (centers
v1 and v0, and reference point v3). Mask 14 gives x distances
L to both v0,v4, as v2 already has, permitting at most one
extra point. Thus the entire set has at most eight vertices.

For n<=7 the runner-up occurs at most n times: the base
path has 3 L pairs, one extra contributes at most 2, and
the two-extra counts below are all <=7. The code checks
all two-mask choices and both potential short adjacency
values, using only necessary conditions.

For n=8 all three mask groups must contribute, so mask 14
is present. If all short positive distances were identical
(to r=1), v1 and v3 would be two unit-circle intersections
about x and about v2. Equivalently v2 and x would be two
unit-circle intersections about v1 and v3. Since |v1-v3|=L,
their separation would be 2 sqrt(1-L^2/4)<1, positive since
v2 and x are distinct, contrary to the single short label.
Thus at least four distinct positive distances occur.
The diameter occurs on at least three pairs of the base
path. On eight vertices, if all three nondiameter lengths
occurred at least nine times, together with those diameter
pairs they would use at least 30 of the 28 pairs. This is
impossible. The usual diameter bound supplies the other
rare distance. No full conjecture resolution is claimed.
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
    if(k===6&&d.join()==="1,1,2,2,2,2"){
      const c=new Set([a[0]]);
      for(const i of c)for(const j of a)if(G[i][j])c.add(j);
      if(c.size===k)return false; // connected and max degree two: P6
    }
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(G[i][j])
    for(const a of sub[4]){
      if(a.some(k=>k===i||k===j||G[i][k]||G[j][k]))continue;
      if(deg(a).join()==="1,1,2,2")return false;
    }
  return true;
}

function count(masks, short=false){
  const n=5+masks.length;
  const G=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>
    i===j?false:i<5&&j<5?Math.abs(i-j)===1:i>=5&&j>=5?short:
    i>=5?!!((masks[i-5]>>j)&1):!!((masks[j-5]>>i)&1)));
  if(!valid(G))return null;
  const M=G.map((row,i)=>row.map((v,j)=>v?1:i===j?0:100));
  for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)
    M[i][j]=Math.min(M[i][j],M[i][k]+M[k][j]);
  const D=(i,j)=>[3,4].includes(M[i][j]);
  let countL=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    if(M[i].filter((_,k)=>D(i,k)&&D(j,k)).length>=2)return null;
    if(D(i,j)&&G[i].some((v,k)=>v&&G[j][k]))return null;
    // For the base anchors these are known D irrespective of the
    // forward graph-distance calculation. Enforce compatibility.
    if(i<5&&j<5&&j-i>=3&&!D(i,j))return null;
    if([2,5].includes(M[i][j]))countL++;
  }
  return countL;
}
const masks=Array.from({length:32},(_,m)=>m).filter(m=>count([m])!==null);
assert(JSON.stringify(masks)===JSON.stringify([6,7,12,14,28]));
assert(masks.every(m=>count([m])<=5));
const group=m=>[6,7].includes(m)?0:[12,28].includes(m)?1:2;
let pairs=0, max=0;
for(const a of masks)for(const b of masks)if(a<b&&group(a)!==group(b))
  for(const v of [false,true]){
    pairs++;
    const k=count([a,b],v);
    if(k!==null)max=Math.max(max,k);
  }
assert(max===7);
console.log({oneVertexMasks:32, survivors:masks, pairPatterns:pairs, maxLAtOrder7:max});
