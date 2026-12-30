# Closure of the entire double-four 6e signed core

30 December 2026. Restricted ordinary-deck result on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The final double-four 6e six-site R collar is impossible: the two complementary card skew operators cannot both act through one unseen root. This closes **all double-four branches in both F4 types 6e and 5f**, for arbitrary multiplicities in the unchanged exterior and arbitrary graph order. Unequal-leaf and other signed-core types remain open, as does the general reconstruction conjecture. Self-audited with two exact direct local certificates; no independent review, no priority claim.

## 1. Reduction to two incompatible proportionalities

Use [the lifted skew-intertwiner proof, including its section 6](RANK-FOUR-F4-SIX-COLLAR-SKEW-LIFTING.md#6-further-exclusion-a-five-cycle-is-impossible). The last possible double-four 6e configuration has pairwise perpendicular f,g,l,k of squared norm four and simple coprime invisible plane spectra on span(f,l) and span(g,k). Index the six R sites by 0 through 5, and four f sites by 6 through 9, with the signed vectors on these ten sites

    l=(1,1,-1,-1,0,0,0,0,0,0),
    k=(1,-1,0,0,1,-1,0,0,0,0),
    f=(0,0,0,0,0,0,1,1,-1,-1).

At any g-leaf omission v, a genuine old-to-new card permutation U would have exactly one six-cycle C, containing all four sites of k (0,1,4,5) and either two f sites, or one f site x plus one other site adjacent to x in C. All other motions are fixed points or transpositions. The two reflections on the card are q_1=Q_l Q_k and q_2=Q_f Q_k, both fixing e_v before restriction. Residuals B_i=q_i U have skew rank exactly two each, with their nonzero skew blocks at distinct unseen roots of the original f,l plane.

Put J_i=(B_i-B_i^T)/2. For each i, J_i f and J_i l are both nonzero and proportional. Indeed f and l have nonzero components on both original unseen eigenvectors (since the two-dimensional off-diagonal coupling is nonzero), and J_i kills the other original eigenvector. On its unique rotating two-dimensional block it is injective, so both images are nonzero multiples of the same rotated original eigenvector. This argument uses the prior dimension-two unseen-root card bound and the coprime simple roots; it is not an assumption about all possible graph permutations.

We show no permutation with the stated cycle structure can satisfy both proportionalities. The check only needs f,l,k and their images under U and U^T; it does not need the adjacency matrix, graph order, or data on any other vertices.

## 2. Exhaustive local status of the exterior

When C contains two f sites, their unordered pair has six choices. When it contains exactly one f site, the remaining site h is either one of the two pure l sites 2,3, or a vertex outside the ten displayed sites. Denote the latter by 10; its three signed entries are zero regardless of its actual type (including surviving g sites or arbitrary unchanged exterior). The four f sites and these three choices supply the other twelve possibilities. The condition that h is adjacent to x is applied only in this latter case.

For each of these eighteen choices, enumerate the six-cycle orientations starting at 0 exactly once. Every other active site (among 0 through 9) is in an involution off C, since C is the sole non-involutory cycle. Each such remaining site is fixed, paired with another remaining active site, or paired with an outside site. In the last case give its distinct partner the next available dummy index starting at 11. This is exhaustive up to relabeling all passive coordinates: all these dummy sites have f,l,k entries zero, and distinct partners must be distinct because an involution pairs at most two sites. If a transposition exchanges two passive sites neither paired with an active site, it cannot affect the images of f,l,k under U or U^T, so it may be discarded. Index 10 is reserved for the passive site in C, if present, and cannot be any outside partner. At most five active sites remain off C, so indices 0 through 15 suffice. This is a finite motion-type certificate with arbitrary actual exterior, not a numerical graph-order bound or enumeration of graph candidates.

For q_1 use q=l, and for q_2 use q=f. Their doubled reflection matrices are

    2 Q_q Q_k = 2I-q q^T-k k^T,

since q and k are orthogonal of squared norm four. Hence the integer vectors

    V_q(u)=(2I-q q^T-k k^T)Uu - U^T(2I-q q^T-k k^T)u

are precisely 4 J_i u. Scaling by four does not affect nonzero proportionality. Compute V_q at u=f,l for each local permutation.

## 3. Exact reproducible vector certificate

The following complete JS was run directly, without floating predicates or graph enumeration. All numbers are small integers (signed entries, their inner products, and products in the proportionality test). The permutation P sends e_i to e_{P[i]}. Thus forward applies U, backward applies U^T, and apply2 applies the doubled reflection. Recursion of the involution enumerator uses three exhaustive possibilities for the least remaining active site: fixed, paired to another active site, or paired to a fresh passive partner. Backtracking restores P at each branch.

```js
const n=16,
 l=[1,1,-1,-1,0,0,...Array(10).fill(0)],
 k=[1,-1,0,0,1,-1,...Array(10).fill(0)],
 f=[0,0,0,0,0,0,1,1,-1,-1,...Array(6).fill(0)];
let total=0,first=0,second=0,both=0;
function dot(a,b){
 let s=0;for(let i=0;i<n;i++)s+=a[i]*b[i];return s
}
function apply2(q,u){
 let dq=dot(q,u),dk=dot(k,u);
 return u.map((v,i)=>2*v-dq*q[i]-dk*k[i])
}
function ratio(x,y){
 let i=x.findIndex(v=>v!==0);
 return i!==-1&&y[i]!==0&&x.every((v,j)=>x[i]*y[j]===v*y[i])
}
function rec(c,S,ex){
 if(c.length===6){
  if(ex[1]===2||ex[1]===3||ex[1]===10){
   let j=c.indexOf(ex[0]);
   if(c[(j+1)%6]!==ex[1]&&c[(j+5)%6]!==ex[1])return
  }
  let P=Array.from({length:n},(_,i)=>i);
  for(let j=0;j<6;j++)P[c[j]]=c[(j+1)%6];
  let rest=Array.from({length:10},(_,i)=>i)
    .filter(i=>!c.includes(i));
  pair(rest,11,P);return
 }
 for(let v of S)if(!c.includes(v))rec([...c,v],S,ex)
}
function pair(rest,d,P){
 if(!rest.length){
  total++;
  let inv=Array(n);P.forEach((v,i)=>inv[v]=i);
  let forward=u=>inv.map(i=>u[i]), backward=u=>P.map(i=>u[i]);
  let J=(q,u)=>{
   let a=apply2(q,forward(u)),b=backward(apply2(q,u));
   return a.map((v,i)=>v-b[i])
  };
  let p1=ratio(J(l,f),J(l,l)),p2=ratio(J(f,f),J(f,l));
  if(p1)first++;if(p2)second++;if(p1&&p2)both++;
  return
 }
 let [x,...r]=rest;
 pair(r,d,P);
 for(let y of r){
  P[x]=y;P[y]=x;pair(r.filter(v=>v!==y),d,P);
  P[x]=x;P[y]=y
 }
 P[x]=d;P[d]=x;pair(r,d+1,P);P[x]=x;P[d]=d
}
for(let x=6;x<=9;x++)
 for(let y of [2,3,10,...Array.from({length:9-x},(_,i)=>x+i+1)])
  rec([0],[0,1,4,5,x,y],[x,y]);
console.log({total,first,second,both});
```

Output:

    { total: 74736, first: 448, second: 288, both: 0 }

A separately written matrix-based implementation generated six-cycle permutations and partial active involution matchings by array recursion, formed the full integer skew matrices entry by entry

    W_q(i,j)=2(1[P[j]=i]-1[P[i]=j])
             -q_i q_{P[j]}+q_{P[i]} q_j
             -k_i k_{P[j]}+k_{P[i]} k_j,

then tested their products with f,l for nonzero proportionality. It obtained exactly 74,736 configurations and zero satisfying the two proportionalities simultaneously. This independently checks the vector-versus-matrix application and the enumeration count, but is still the same researcher's audit, not independent mathematical review.

For nonzero x, the ratio test takes its first nonzero coordinate i and confirms y_i is nonzero and all cross-products agree. This is equivalent to y being a nonzero scalar multiple of x over the reals. Both operators' necessary proportionalities are impossible simultaneously. Therefore no actual matched g-deleted card permutation exists in the final double-four 6e branch, contradiction.

## 4. Scope and attribution

The result completes the double-four 6e exclusion after the previous mixed-moment decoupling and pure-support bound. The earlier [opposite-shore support closure](RANK-FOUR-F4-DOUBLE-FOUR-R-SUPPORT-CLOSURE.md) already excludes all double-four 5f. The other (2,4)/(4,2) unequal-leaf branches are not covered by either exclusion. Both original conjecture and remaining rank-four signed types are open. The certificate only enumerates a fixed structural collar forced analytically, while the graph exterior, graph order and all attachments remain unrestricted. No universal walk-corank-four theorem is asserted.

Credit the underlying [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas previous low-corank framework](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable), [Wang–Wen–Guo rooted generalized cospectrality](https://arxiv.org/abs/2408.02488) and [Shabbir's GM-switching working note](https://amessbee.github.io/reconstruct/) (author summary accessible; linked source unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) proposes reconstructibility for distinct walk responses; indexed abstract accessible, full manuscript unavailable, possible overlap for distinct-response instances, no validity or priority conclusion. No exact earlier double-four six-collar exclusion located in bounded review. Self-audited, no independent review or formal verification. Retain on research, not a new solved-conjecture catalogue entry.
