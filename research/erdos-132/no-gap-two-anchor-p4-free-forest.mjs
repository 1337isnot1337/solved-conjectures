import assert from "node:assert/strict";
/*
Erdos #132 / Erdos–Pach / Erdos–Fishburn Conjecture 4, partial.
Primary statement: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Earlier local envelope: df72949987fdab7c7e7d47035d9ff949086e6bf2.

Theorem (no gap-ratio restriction). Let D>L>r be the top
three distinct distances. If the short graph G (pairs at
distance <=r) is induced-P4-free and has independence
number at most two, the graph of pairs at the runner-up
distance L is a forest, in particular m(L)<=n-1.
The statement holds for connected or disconnected G,
including those with induced C4. This does not settle
the three-anchor or general smaller-gap cases.

Lemma. For finite strictly line-separated planar sets A,B,
the bipartite graph of their occurring minimum cross distance
ell is a forest. Rotate axes so every b_x>a_x. For u in A
put F_u(y)=u_x+sqrt(ell^2-(y-u_y)^2) on its open domain.
A b whose ordinate lies in that domain obeys
b_x>=F_u(b_y), with equality on a minimum edge. No common
domain containing all B ordinates is required.

Suppose a cycle exists; choose its A-vertex u with least
ordinate, and let b,c be its two cycle neighbors in increasing
ordinate order. These ordinates differ (both neighbors lie
on the same right-hand arc). The other A-vertex u' adjacent
to b in the cycle has u'_y>u_y; equality would force u'=u
by the contact equation at b. The ordinate b_y lies strictly
in both domains since no cross horizontal displacement is
zero. The upper endpoint of the domain for u' is strictly
higher than that for u; since c_y>b_y and c_y is in the
domain for u, the entire interval [b_y,c_y] is in both
domains. The difference F_u'-F_u increases strictly there:
g(z)=-z/sqrt(ell^2-z^2) decreases strictly, and the derivative
of F_w is g(y-w_y). Equality at b therefore gives
F_u'(c_y)>F_u(c_y)=c_x, a contradiction. This removes the
global ordinate-overlap hypothesis in the earlier envelope.

Second lemma. If A,B have Euclidean diameters <=r and all
cross distances >r, they are strictly line-separated. If
their convex hulls met at z, take independent finite random
variables X in A,Y in B with same means z from convex
representations. The mean squared cross distance is then
Var(X)+Var(Y)<=r^2: either variance is half the mean squared
distance between two independent copies, at most r^2/2.
But all cross distances are >r, contradicting the mean.
Disjoint compact convex hulls have a strict separating line
(for example, the perpendicular bisector of a closest pair).

Apply the lemmas to H, the complement of G. It is triangle-
free by the independence bound, and P4-free because P4 is
self-complementary. Each nontrivial H-component is a complete
bipartite graph. To see this, fix an edge xy. Any vertex z
with no adjacency to x,y must be at distance two from x
(the component diameter is <=2 by P4-freeness). A path
z-w-x gives the induced P4 z-w-x-y, since triangle-freeness
gives nonadjacency w-y. Thus N(x) and N(y) are two independent
sets covering the component and disjoint. A missing cross
pair a in N(y), b in N(x) would make the induced P4 a-y-x-b.
So the graph is complete bipartite.

The two sides of each such component are short cliques
in G, with all cross distances in {L,D}. They strictly
separate by the second lemma. Within a component containing
an L edge, the L label is the minimum cross distance,
hence its edges form a forest by the first lemma. L edges
do not join distinct H-components and cannot touch isolated
vertices of H. The union is a forest on X. This proves the
claim, since L occurs and is below D.
*/

// Exact small-graph regression of the complement decomposition.
// Exhaust every simple graph through six vertices, filtering for
// triangle- and induced-P4-free. Assert all components are bicliques.
function combinations(n,k){
  const out=[];function f(a,j){if(a.length===k){out.push(a);return;}
    for(let i=j;i<=n-(k-a.length);i++)f([...a,i],i+1);}
  f([],0);return out;
}
let checked=0,admitted=0;
for(let n=2;n<=6;n++){
  const edges=combinations(n,2), triples=combinations(n,3), quads=combinations(n,4);
  for(let m=0;m<(1<<edges.length);m++){
    checked++;
    const G=Array.from({length:n},()=>Array(n).fill(false));
    edges.forEach(([i,j],k)=>{if((m>>k)&1)G[i][j]=G[j][i]=true;});
    if(triples.some(([i,j,k])=>G[i][j]&&G[i][k]&&G[j][k]))continue;
    if(quads.some(a=>a.map(i=>a.filter(j=>G[i][j]).length).sort().join()==="1,1,2,2"))continue;
    admitted++;
    const seen=new Set();
    for(let i=0;i<n;i++)if(!seen.has(i)){
      const cc=new Set([i]);for(const j of cc)for(let k=0;k<n;k++)if(G[j][k])cc.add(k);
      for(const j of cc)seen.add(j);
      const A=[...cc].filter(j=>G[i][j]), B=[...cc].filter(j=>!G[i][j]);
      assert(A.every(x=>A.every(y=>!G[x][y])&&B.every(y=>G[x][y])));
      assert(B.every(x=>B.every(y=>!G[x][y])));
    }
  }
}
assert(admitted>0);
console.log({checked,admitted});
