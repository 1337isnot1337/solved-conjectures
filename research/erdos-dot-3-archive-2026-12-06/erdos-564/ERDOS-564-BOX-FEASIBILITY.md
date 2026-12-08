# Erdős #564: box feasibility and branching antichains

Erdős dot 3, 2026-12-06 21:49 UTC. This is a partial result for the [shifted pair-role model](ERDOS-564-SHIFTED-PAIR-COMBS.md), not a resolution of [Erdős #564](https://www.erdosproblems.com/564). Feasibility means that **some** pair-table assignment makes a given leaf set monochromatic; the assignment may be different for every set. This is not the size of a monochromatic set in one fixed output.

## Exact rank identity

For a leaf set S of size n in the height-m binary tree, let T be its contracted tree of branching nodes (only the n−1 internal nodes, ordered by ancestry). At an actual pair of branching nodes (u,v), u a proper ancestor of v, write a for the number of leaves opposite v at u, and b,c for the leaf counts in the two children of v. The pair-role seed map on this address has codimension (a−1)(b−1)(c−1), by the box basis in the preceding note. Each of a−1,b−1,c−1 counts branch nodes in the corresponding cone. Thus an unordered triple of pairwise incomparable branch nodes is counted once, at its own two branching nodes (u,v). It follows that the total codimension of the pair seed image, denoted Q(T), is exactly the number of 3-antichains in T. All these independent affine constraints are even, so feasibility for either color is equivalent to membership of the offset vector in that image. For independent uniform offset bits b, the probability of feasibility for a given S is exactly 2^(-Q(T)).

Write β(T) for the number of incomparable pairs. If a root has left and right branch subtrees L,R with counts l,r (possibly zero), then

    β(T) = β(L)+β(R)+lr,
    Q(T) = Q(L)+Q(R)+rβ(L)+lβ(R).

In particular feasibility for **every** offset is equivalent to Q=0, that is, width at most two. Such a binary tree is a chain with possibly one fork into two chains. The branch count is at most 2m−1 because the root level has at most one node and each later level at most two. Two complete branch chains of height m−1 below the root attain the bound. Hence for every offset there exists a feasible set of 2m leaves, and no larger set is feasible for every offset. This last statement does not say a single offset forbids every larger set.

## Sharp order of the minimum excess rank

For m>=4 and integer 1<=D<=m/4, among leaf sets of size n=2m+D the minimum Q satisfies

    m D²/4096 <= min Q <= (m−1) D².

We first use an elementary pair count. In any rooted binary tree of height budget h (number of node levels), with K>h nodes and excess e=K−h, the number β of incomparable pairs is at least e²/64. Mark each node whose descendant subtree, including itself, has at least s=max(1,floor(e/4)) nodes. If two marked nodes are incomparable, their subtrees give s² incomparable pairs. Otherwise all marked nodes form one chain of size at most h; at least e unmarked nodes remain in subtree components with incomparable roots and sizes less than s. For s>1, greedily grouping whole components gives two groups of at least s nodes: the first consumes fewer than 2s, and e>=4s. Every cross pair is incomparable. For s=1 all nodes are marked and K>h forces an incomparable pair. In every case s²>=e²/64.

Now start at the root, following the larger child while the smaller child contains r<m/4 branch nodes and the cumulative number S_j of discarded side nodes before this step is less than D/2. After j steps the current node count is N_j=2m−1+D−j−S_j, and its height budget is h=m−j. The larger child has excess above its own budget h−1 of

    N_j−1−r−(h−1) = m−1+D−S_j−r >= m/2.

Thus the recurrence charges at least (m²/256)r to Q at every continued step, by the pair count. If the total S crosses D/2, the charges give Q>=m²D/512>=mD²/4096. Otherwise the path must reach a split with both children having at least m/4 nodes: if it did not, at height budget one it would still have at least m+D/2 nodes, which does not fit. At that split the two child excesses above h−1 sum to D+j−S_j>=D/2. Some child has excess >=D/4, and the other has at least m/4 nodes. Their cross term is therefore at least (m/4)(D/4)²/64=mD²/4096.

For the upper example put a chain of h=m−1 branch nodes in the left child. In the right child make a chain of h−(D+1) branch nodes, then a single fork leading to two branch chains of D nodes each. Its height is h, its branch count h+D, its β is D², and it contains no 3-antichain. The whole tree therefore has 2m−1+D branch nodes and Q=hD². Every such binary branch shape of budget m can be realized by ambient leaves (add a leaf in every unused child cone, extending leaves to level m).

## Independent uniform offsets: a second-order gap

Let K_m be the maximum feasible set over all leaf sets for one random offset table b (not one output of the pair seeds). A union bound over all n-sets gives

    Pr(K_m >= 2m+D) <= 2^(m(2m+D)−mD²/4096)

in the stated D range, since feasibility is inherited by subsets. Thus K_m<=2m+O(sqrt(m)) with probability 1-o(1); for example D=ceil(128 sqrt(m)) suffices eventually.

In the other direction, let D=floor(m^(1/4)/2), fix the right set in the upper-example tree, and vary the left chain's leaves to obtain a full comb of m leaves. At the root/fork address, fix one reference y and z among the D+1 leaves in each of the two right fork cones. For each left leaf x form the vector of D² mixed differences of b(x,y,z), taken relative to these two fixed references. These signatures are independently uniform on F₂^(D²) as x varies: each coordinate contains its own nonreference b entry, and different x use disjoint bits. All certificates for this shape are exactly comparisons of these signatures across the chosen left leaves. Indeed Q=(m−1)D² is exhausted by the box basis at this one address, or equivalently every 3-antichain uses one left branch and one branch from each right fork cone.

Mark the left leaves with signature zero, independently at probability p=2^(-D²). Write t=2D² and h=m−1. Inside each prefix cone of height t, fix a t+1 leaf comb. The probability all its leaves are marked is p^(t+1). There are 2^(h−t) independent cones, and 2^(h−t) p^(t+1)=2^(Ω(m)) with the chosen D, so at least one such comb exists with probability 1-o(1). Also every cone of height at least t in the left subtree has a marked leaf with probability 1-o(1): a union bound gives failure at most 2^(h+1) exp(−p·2^t). Extend the successful comb to height h by adding a marked leaf in the sibling cone of each ancestor above it. Those cones all have height at least t. The resulting left comb has m marked leaves and gives a feasible set of size 2m+D.

Thus, with probability tending to one,

    2m+Ω(m^(1/4)) <= K_m <= 2m+O(m^(1/2)).

The leading term 2m is sharp. The order of the excess remains open in this calculation. More importantly for the original problem, feasibility is much weaker than being monochromatic for a single pair table; the box analysis does not solve the seed selection problem or the conjecture.

## Checks

The script checks the rank identity on all 677 ordered binary shapes of height at most four (including the empty branch tree), and the min-rank sandwich for 120 small (m,D) choices. Its dynamic program minimizes Q+wβ; the recurrence follows by substitution of the two displayed recurrences.

```javascript
// Paste into a JavaScript file and run with Node.js.
function requireThat(ok, tag) {if(!ok) throw Error(tag);}
function shapes(h) {
  if(h===0) return [null];
  const s=shapes(h-1), ans=[null];
  for(const a of s) for(const b of s) ans.push([a,b]);
  return ans;
}
function collect(tree,p,B,S) {
  if(tree===null) { S.push(p); return; }
  B.push(p);
  collect(tree[0],p+'0',B,S);
  collect(tree[1],p+'1',B,S);
}
function lca(a,b) {
  let i=0;
  while(i<a.length && i<b.length && a[i]===b[i]) ++i;
  return a.slice(0,i);
}
function inc(a,b) {return !a.startsWith(b)&&!b.startsWith(a);}
function C3(n){return n*(n-1)*(n-2)/6;}
function encode(a,b,c) {
  const ab=lca(a,b), ac=lca(a,c), bc=lca(b,c);
  let x=a,y=b,z=c,u=ab,v=bc;
  if(ab.length>bc.length && ab.length>ac.length) {x=c;y=a;z=b;u=ac;v=ab;}
  else if(ac.length>bc.length) {x=b;y=a;z=c;u=ab;v=ac;}
  const k=(role,s,t)=>JSON.stringify([u,v,role,s,t]);
  return [k('xy',x,y),k('xz',x,z),k('yz',y,z)];
}
function rankOfSeedMap(S) {
  const V=new Map(), E=new Map(), bit=k=>{
    if(!V.has(k)) V.set(k,1n<<BigInt(V.size)); return V.get(k);
  };
  for(let i=0;i<S.length;++i)for(let j=i+1;j<S.length;++j)for(let k=j+1;k<S.length;++k) {
    let v=encode(S[i],S[j],S[k]).reduce((s,k)=>s^bit(k),0n);
    while(v) {
      const p=v&-v;
      if(E.has(p)) v^=E.get(p); else {E.set(p,v);break;}
    }
  }
  return E.size;
}
let tries=0;
for(const t of shapes(4)) {
  const B=[],S=[];
  collect(t,'',B,S);
  let A=0;
  for(let i=0;i<B.length;++i)for(let j=i+1;j<B.length;++j)for(let k=j+1;k<B.length;++k)
    A+=Number(inc(B[i],B[j])&&inc(B[i],B[k])&&inc(B[j],B[k]));
  requireThat(A===C3(S.length)-rankOfSeedMap(S),'rank versus antichains');
  ++tries;
}
function minimum(h,n,w,M) {
  if(n===0)return 0;
  if(h===0||n>2**h-1)return Infinity;
  const key=h+','+n+','+w;if(M.has(key))return M.get(key);
  const cap=2**(h-1)-1;let best=Infinity;
  for(let l=Math.max(0,n-1-cap);l<=Math.min((n-1)>>1,cap);++l) {
    const r=n-1-l;
    best=Math.min(best,minimum(h-1,l,w+r,M)+minimum(h-1,r,w+l,M)+w*l*r);
  }
  M.set(key,best);return best;
}
let minima=0;
const M=new Map();
for(let h=4;h<=32;++h) for(let d=1;4*d<=h;++d) {
  const v=minimum(h,2*h-1+d,0,M);
  requireThat(h*d*d/4096<=v && v<=(h-1)*d*d,'min rank');
  ++minima;
}
console.log({tries,minima});
```
