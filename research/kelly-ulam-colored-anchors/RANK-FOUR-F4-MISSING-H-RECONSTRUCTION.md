# Reconstruction for the seven-type F4 subcore without pure h

28 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643): at full ordinary all-ones walk corank four and rank-four aligned adjacency discrepancy, two graphs whose signed projective discrepancy core is representative 7c (F4:0124567 in the proper-core ledger) are isomorphic. Arbitrary signed blowup sizes and an arbitrary unchanged exterior are allowed. This closes the nonscalar residue of [the 7c reduction](RANK-FOUR-F4-MISSING-H-REDUCTION.md). It is a structural theorem at **every parent order**, not a graph-order check. Its last finite structural obstruction is certified by a self-contained exact integer calculation below. Written self-audit and direct reproducible calculation, no independent review or formal verification. Neither general corank four nor general Kelly–Ulam is solved.

## 1. Reduction to the two actual cards

The scalar case was already reconstructed in section 2 of [RANK-FOUR-F4-MISSING-H-REDUCTION.md](RANK-FOUR-F4-MISSING-H-REDUCTION.md), including all repeated-response cases.

In the nonscalar case its sections 3–5 establish exactly twelve active sites, independently of graph order. Number them as follows:

| indices | type |
|---|---|
| 0,1 | pure f, opposite signs |
| 2,3 | f+k, opposite signs |
| 4,5 | pure g |
| 6,7 | h+g |
| 8,9 | pure k |
| 10 | h-k |
| 11 | h+k |

By relabeling within the opposite f pairs, set f=(1,-1,1,-1,0,...,0). Put H=2h0, J=2k0, where h0=h-g/2, k0=k-f/2 as in the reduction. Their coordinates, all integral, are exactly

    g=(0,0,0,0,g4,g5,g6,g7,0,0,0,0),
    H=(0,0,0,0,-g4,-g5,g6,g7,0,0,H10,H11),
    J=(-1,1,1,-1,0,0,0,0,J8,J9,-H10,H11),

with g4..g7 in {±1} and H10,H11,J8,J9 in {±2}. Each column has sum zero. The remaining columns at exterior vertices are all zero. Both A and A' are simple adjacency matrices and the discrepancy is

    D=(f odot H + g odot J)/2.

Here odot denotes the symmetric dyad. The invariant two-plane switch and midpoint eigenvalues give exactly the following integer row constraints on the twelve active sites:

    A f = rf f - H,
    A g = rg g - J,
    A H = rh H - 3 f,
    A J = rk J - 5 g,

where rf,rg in [-2,1], rh in {-1,0}, rk in [-3,2], all integers. These follow by multiplying the normalized-plane equations of the preceding reduction by two where needed. Crucially the products on active rows depend **only** on adjacency among these twelve sites, since all four columns vanish outside. No assumption about the number, degrees, connectivity or adjacencies of exterior vertices is made.

Let a homogeneous sign pattern mean g4=g5, and a balanced pattern mean g4=-g5. Column balance forces g6=g7=-g4 in a homogeneous pattern, and g6=-g7 in a balanced pattern.

For homogeneous patterns consider just the two matched deletions of vertices 4 and 5. Their actual old-to-new card isomorphisms each restrict to a permutation of

    S = (0,1,2,3,8,9,10,11).

Indeed the prior reduction established that the two non-involutory cycles are both four-cycles, covering exactly S. The full rank-two orthogonal conjugator reflecting span(f,k0) fixes either deleted apex. On S its matrix Q is

    10 Q = 10 I - 5 f_S f_S^T - J_S J_S^T.

For balanced patterns consider the two matched deletions of vertices 0 and 1. Their actual isomorphisms restrict to a permutation of

    S = (4,5,6,7,10,11)

with cycle structure either two three-cycles or one six-cycle. The corresponding reflection negates span(g,h0), and

    6 Q = 6 I - 3 g_S g_S^T - H_S H_S^T.

Both formulas follow from perpendicular columns with norms squared 4,20 (f,J) or 4,12 (g,H). In each case the named reflection fixes the omitted vertex, and the residual commuting card symmetry is symmetric by simplicity of its invisible eigenspaces; consequently Q U Q=U^T on S for the permutation matrix U. Restricting is valid because the actual non-involutory support is exactly S and the reflection is identity off S. It is not necessary to know which involutions the actual isomorphisms induce on exterior survivors.

For each of the two omitted vertices v, its restriction u must also satisfy

    A_ij = A'_{u(i),u(j)}       for i,j in S.

Let d_i be the full (not induced-S) degree of vertex i. All full aligned degrees agree between A,A' because D annihilates ones. Preservation of degree in the matched deleted graphs therefore imposes

    d_i - d_{u(i)} = A_vi - A'_{v,u(i)}        for i in S.

Both deletions must have restrictions satisfying their respective equations with the **same** vector d. We allow arbitrary real d here, which is weaker than the actual integral degrees; no bounds on d or the exterior are imposed. The finite certificate proves that no such pair of restricted permutations is possible for any allowed active adjacency.

## 2. Complete finite structural certificate

The following is the exact executable certificate. It enumerates the 12 sign assignments left after the symbolic balance and relabeling, then the possible binary rows on the forced active set. Each row checks both adjacency matrices are binary, and the four invariant-column equations determine or constrain the same four integers. The recursive symmetry check enforces A_ij=A_ji; it also unifies each non-null inferred coefficient with the corresponding coefficient inferred in all previous rows. Thus any full graph satisfying the hypotheses has its active block visited by the recursion. Conversely the recursion may keep extra candidates, which is safe for an exclusion proof.

For each candidate the two restricted actual-card permutations must lie among the enumerated permutations of S preserving the induced pair and satisfying the scaled reflection relation. The six-site filter excludes fixed points and two-cycles; on six sites the remaining types are exactly (3,3) and (6). The eight-site filter imposes order dividing four with no fixed points or two-cycles. Enumerating all permutations then filtering is exhaustive. The scale factors avoid all fractional arithmetic.

For each possible pair u,w the degree-difference equations are encoded as two directed inequalities per equality. An equation d_i-d_j=c gives arcs j→i of weight c and i→j of weight -c. A negative directed cycle contradicts any real solution (sum the inequalities around the cycle). Floyd–Warshall checks for a negative diagonal. We need only the soundness of this obstruction, not its converse. If a pair has no detected negative cycle it is counted as a survivor, independent of other untested conditions.

All matrix, row, degree constraint, and rank-derived predicates in this certificate use exact small integers. Division occurs only in the determination of integer row coefficients (divisors ±1 or ±2), so there is no rounding. Infinity is used only for unreachable directed pairs. Counts are bounded well below the safe integer limit of JavaScript. The code has no external dependencies.

```js
function certificate(){
  const N=12, range=n=>Array.from({length:n},(_,i)=>i);
  const sum=a=>a.reduce((x,y)=>x+y,0);
  const lo=[-2,-2,-1,-3],hi=[1,1,0,2];
  function perms(a){return a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(t=>[x,...t])):[[]]}
  const six=perms(range(6)).filter(p=>p.every((j,i)=>p[j]!==i));
  const eight=perms(range(8)).filter(p=>p.every((j,i)=>p[j]!==i&&p[p[p[j]]]===i));
  function matmul(A,B){return A.map(r=>B[0].map((_,j)=>sum(r.map((x,k)=>x*B[k][j]))))}
  const stats={signs:0,rows:0,hom:[0,0,0],bal:[0,0,0]};
  const cache=new Map();
  for(let gs=0;gs<16;gs++)for(let hs=0;hs<4;hs++)for(let ks=0;ks<4;ks++){
    const sig=(m,i)=>m>>i&1?1:-1;
    const f=[1,-1,1,-1,0,0,0,0,0,0,0,0];
    const g=[0,0,0,0,...range(4).map(i=>sig(gs,i)),0,0,0,0];
    const H=[0,0,0,0,-g[4],-g[5],g[6],g[7],0,0,2*sig(hs,0),2*sig(hs,1)];
    const J=[-1,1,1,-1,0,0,0,0,2*sig(ks,0),2*sig(ks,1),-H[10],H[11]];
    if(sum(g)||sum(H)||sum(J))continue;
    stats.signs++;
    const C=[f,g,H,J],hom=g[4]===g[5],counts=hom?stats.hom:stats.bal;
    const S=hom?[0,1,2,3,8,9,10,11]:[4,5,6,7,10,11];
    const apices=hom?[4,5]:[0,1],n=S.length;
    const cols=hom?[f,J]:[g,H], scale=hom?10:6, coeff=hom?5:3;
    const Q=S.map((i,k)=>S.map((j,l)=>scale*+(k===l)-coeff*cols[0][i]*cols[0][j]-cols[1][i]*cols[1][j]));
    const key=JSON.stringify(Q);
    if(!cache.has(key)){
      cache.set(key,(hom?eight:six).filter(p=>{
        const P=range(n).map(i=>range(n).map(j=>+(i===p[j])));
        const B=matmul(matmul(Q,P),Q);
        return B.every((r,i)=>r.every((x,j)=>x===scale*scale*P[j][i]));
      }));
    }
    const D=f.map((x,i)=>f.map((y,j)=>(x*H[j]+y*H[i]+g[i]*J[j]+g[j]*J[i])/2));
    const rowOpts=range(N).map(i=>{
      const opts=[];
      for(let m=0;m<1<<N;m++){
        if(m>>i&1)continue;
        const row=range(N).map(j=>m>>j&1);
        if(row.some((x,j)=>x+D[i][j]<0||x+D[i][j]>1))continue;
        const d=[-H[i],-J[i],-3*f[i],-5*g[i]];
        const r=[];
        let ok=true;
        for(let j=0;j<4;j++){
          const a=sum(row.map((x,k)=>x*C[j][k]))-d[j];
          if(C[j][i]===0){if(a!==0)ok=false;r.push(null)}
          else {let v=a/C[j][i];if(!Number.isInteger(v)||v<lo[j]||v>hi[j])ok=false;r.push(v)}
        }
        if(ok)opts.push({row,r});
      }
      return opts;
    });
    const A=Array(N).fill(null);
    function test(){
      stats.rows++;counts[0]++;
      const U=cache.get(key).filter(p=>S.every((i,k)=>S.every((j,l)=>A[i][j]===A[S[p[k]]][S[p[l]]]+D[S[p[k]]][S[p[l]]])));
      if(!U.length)return;
      counts[1]++;
      for(const u of U)for(const w of U){
        const B=range(n).map(i=>range(n).map(j=>i===j?0:Infinity));
        for(const [v,p] of [[apices[0],u],[apices[1],w]])for(let i=0;i<n;i++){
          const j=p[i],c=A[v][S[i]]-A[v][S[j]]-D[v][S[j]];
          B[j][i]=Math.min(B[j][i],c);B[i][j]=Math.min(B[i][j],-c);
        }
        for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)
          B[i][j]=Math.min(B[i][j],B[i][k]+B[k][j]);
        if(B.every((r,i)=>r[i]>=0)){counts[2]++;return}
      }
    }
    function search(i,r){
      if(i===N){test();return}
      for(const o of rowOpts[i]){
        if(range(i).some(j=>o.row[j]!==A[j][i]))continue;
        if(r.some((x,j)=>x!==null&&o.r[j]!==null&&x!==o.r[j]))continue;
        A[i]=o.row;
        search(i+1,r.map((x,j)=>x===null?o.r[j]:x));
        A[i]=null;
      }
    }
    search(0,[null,null,null,null]);
  }
  return stats;
}
console.log(JSON.stringify(certificate()));
```

Direct output:

```text
{"signs":12,"rows":7200,"hom":[2400,384,0],"bal":[4800,3200,0]}
```

The arrays count active adjacency assignments, assignments admitting at least one induced-S restriction, and assignments admitting a pair compatible with a common degree vector. Both final counts are zero. For every candidate graph pair at least one of the two required deleted cards is therefore impossible. Together with the previously closed scalar branch, this proves the entire seven-type 7c theorem.

## 3. Audit and reproducibility

The last obstruction was independently crosschecked **by a second direct implementation in the same session**, not by an independent mathematical reviewer. That implementation first enumerated globally fixed coefficient tuples and used dynamic minimum-row branching with explicit bit masks and symmetry propagation. It produced the same 7,200 active assignments; filtering only the relevant arm gave the same 384 homogeneous and 3,200 balanced induced-restriction survivors. A separate equality-propagation solver (assign each component a free additive constant, propagate directed differences and reject inconsistent sums) also gave zero compatible pairs. The code above was then rewritten with natural row order and simultaneous coefficient unification, and the negative-cycle obstruction checked afresh. No external solver or numerical tolerance is used.

Audit points:
- The active size is **forced** by full-rank, low-corank structure and two actual matched-card rank bounds. It is not a finite bound on parent graph order; an arbitrarily large exterior contributes zero to the four column products but can give arbitrary degree offsets. Those offsets were left unconstrained in the final obstruction.
- All sign assignments are covered using f-pair relabeling and three independent finite sign masks for g, H10/H11 and J8/J9. The balance tests do not impose any unjustified type sign balance in Z or K*. No switching of the original simple graph is performed.
- The off-block terms of the invariant-column equations use D/2, so Af=rf f-H, Ag=rg g-J, AH=rh H-3f, AJ=rk J-5g. These coefficients come from f,g squared norms four, H squared norm twelve and J squared norm twenty. Symmetry and the zero diagonal apply to active entries independently of exterior.
- The old-to-new permutation direction is U e_i=e_{u(i)}. The scaled reflection check is Q U Q=U^T, and adjacency preservation is A_ij=A'_{u(i),u(j)}. The exact local-degree sign follows by subtracting the apex edge from each aligned full degree.
- It is enough that the same full degrees satisfy both selected deletions. No global card-gluing assumption or common actual permutation is used. Every pair of individually possible restrictions is tested, including equal restrictions.
- The scope is the single structural signed-core class 7c, at full corank four and rank-four aligned discrepancy. All remaining proper-core classes, disconnected cores, smaller discrepancy ranks, larger walk corank and the unrestricted conjecture remain open.

The rank-four signed-core classification belongs to [Stanić, Figure 1 and Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a). [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) records earlier ordinary-walk spectral-frame routes with inaccessible retained argument. Renewed direct primary-source searching on Dec 28 found no exact previous 7c structural theorem or accepted general resolution; the TheoremDB packet and sources continue to state the general conjecture as open, and [Dufresne et al.](https://arxiv.org/abs/2604.16567) and [Aravind–Monikandan](https://arxiv.org/abs/2601.00620) give other reductions. Wang's claimed general proof [indexed abstract](https://explore.openaire.eu/search/publication?pid=10.5281%2Fzenodo.19642359) remains inaccessible in full, so neither its validity nor priority of this result is determined. Keep in research pending consolidated independent review; not a new solved-conjecture catalogue claim.
