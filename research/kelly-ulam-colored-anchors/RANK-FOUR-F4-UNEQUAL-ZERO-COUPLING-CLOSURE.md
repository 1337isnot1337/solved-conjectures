# Closure of both zero-coupling unequal-leaf 6e orientations

30 December 2026. Restricted ordinary-deck progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The entire zero leaf-coupling remainder of unequal-leaf F4 type 6e is excluded, including either orientation of its mixed signs. The actual tiny-deleted card motions reduce to a five/six-cycle with two incompatible unseen-root proportionalities, via analytic rank, reflection and lifting arguments. Two exact local checks then exclude all such motions in both orientations. The only remaining 6e branch has nonzero leaf coupling and the tiny-deleted two-triangle motions described in the preceding theorem. General reconstruction remains open. Self-audited, no independent review or priority claim.

## 1. Setup

Use [the tiny-omission closure](RANK-FOUR-F4-UNEQUAL-TINY-OMISSION-CLOSURE.md). In zero coupling, the original invisible space K splits into the orthogonal invariant planes span(x,r) and span(y,r'), where x is the four-site leaf, y the two-site leaf, and r,r' are perpendicular signed four-site lines on the six-site R shore. In the order mixed+, mixed-, pure l pair, pure k pair write

    l=(1,1,-1,-1,0,0), k=(1,-1,0,0,1,-1).

The two orientations are (r,r')=(l,k) and (k,l). In either case

    A x=a x-2r, A r=alpha r-2x.

Omit a y site v in the original parent pair. The scalar resolvent difference row forces one actual cycle C to contain all four r' sites, by the signed-cycle restriction. Conjugators q_1=Q_r Q_r' and q_2=Q_x Q_r' fix v. Put B_i=q_i U for the actual card permutation U. The complementary determinant argument gives

    rank(skew B_1)+rank(skew B_2)<=4,
    rank(skew U)<=4+rank(skew B_i), i=1,2.

Any nonzero residual skew range contains a surviving original unseen eigenvector with nonzero x and r projections. This includes the possibility that the two original quadratic plane spectra share a root: such a root is visible doubled and cannot give skew, so no enlargement of these bounds occurs. At saturation with q_i, the negated space of q_i and the residual skew range lie in N=range(U-U^T).

## 2. Exact rank four for either mixed-sign orientation

First exclude rank six. Both residual skew ranks would be two, and saturation puts x,r,r' in N. These occupy ten distinct sites in total. A seven/eight-cycle consumes all rank six and has too few sites; a five-cycle with the remaining three/four-cycle has at most nine. If C is a six-cycle, its four r' entries must balance separately on the two parity classes, so its two extra positions are one in each parity. Neither extra can lie on x, since its sole x entry in that parity would give a nonzero sum of x, which lies in N. There must be ten sites altogether, so C is exactly R and the other non-involutory cycle exactly x. Then B_1 equals U on the x cycle (q_1 supported on R), with skew rank two there, accounting for all of B_1's skew. This misses the nonzero r component of every original unseen eigenvector, contradiction.

If C is an exact four-cycle, the restriction of r to it is supported just on the two mixed sites. If their r signs agree, its sum on C is nonzero, impossible for r in N. If they oppose, their parity positions must be the same for the separate parity sums of r to vanish; but then their r' signs agree, and cannot give zero r' sum in that parity of the exact four-cycle. Thus rank six is excluded in both orientations.

If C is exact four, the following reflection argument treats rank two and rank four. The q_2 conjugator preserves C and equals Q_r' there. If r' alternates around C, the residual B_2 has rank-two skew on it, and to contain an unseen eigenvector with x component it must have at least two more skew dimensions off C. Thus B_2 has skew rank four, B_1 is symmetric. At rank four saturation with q_1 puts r' in N, impossible for alternating r'. At rank two B_1 symmetry implies q_1 conjugates U to U^T and preserves N, the quarter-turn plane of C. As Q_r' fixes N, Q_r must preserve N. But r has support outside C, so this requires r perpendicular to N. Its restriction to C is not a linear combination of constant and alternating vectors: if its two mixed signs agree then r' signs oppose and the mixed sites are on different parities; if they oppose then r' signs agree and the mixed sites are on the same parity. Both give a nonconstant-on-parity restriction. Contradiction.

Therefore r' has consecutive equal-sign sites on C. Q_r' C is symmetric (reflection times quarter-turn on the two-plane, symmetric on the other lines). Then B_2 is symmetric on C. Any nonzero skew off C would miss the r component at the mixed sites on C, so B_2 is symmetric everywhere. At rank four the q_2 saturation forces x and r' into N, requiring the second non-involutory cycle be exactly x4. At rank two all motions off C are involutions, and B_2 symmetry implies U x=±x there. B_1 also sends x to ±x. Its skew range is thus perpendicular to x, so cannot be nonzero (every unseen vector has x component). Put T=Q_r' U, symmetric on C and on its complement. Symmetry of B_1=Q_r T implies T commutes with Q_r and T r=±r. On C the two mixed entries of r are orthogonal to r' (their sign products cancel), so this would require C to send the restricted two-site vector r|C to itself or its negative. Its support would have to be invariant under the transitive four-cycle, impossible. Hence rank two is excluded.

The rank is exactly four, leaving an exact pair of four-cycles on r' and x, or one five/six-cycle containing r'. This is the previous [six-collar cycle squeeze](RANK-FOUR-F4-SIX-COLLAR-LEAF-CYCLE-BOUND.md) with its sign-asymmetric step now treated in both orientations and without assuming coprimality of the two full spectra.

## 3. Both exact-cycle geometries lift a forbidden invisible direction

The [skew lifting principle](RANK-FOUR-F4-SIX-COLLAR-SKEW-LIFTING.md) remains valid at a tiny y omission. For J=(B_i-B_i^T)/2 put z=Jx,t=Jr. They are card-invisible and

    A_v z=a z-2t, A_v t=alpha t-2z.

If either image is nonzero in full K-perpendicular and pairs zero with A e_v, its first equation lifts to the full graph, putting the other image in K-perpendicular. The remaining residual is supported at v and in K-perpendicular, hence zero since y_v is nonzero. The span of the two full images would be invariant and orthogonal to ones, hence in K, contradiction.

In the exact double-four case, B_1 equals the x four-cycle on x. Now x lies in its quarter-turn plane, so z=J_1 x is balanced with norm two and perpendicular to x, and J_1² x=-x. Commuting with A_v in the first original action gives J_1²r=-r as well. Thus ||J_1 r||²=4 by skew-symmetry.

The fixed degree contrast z_x from the mixed-card quarter-turn argument has norm two, signed degree pairing 2, and exterior vector p=(A z_x)_ext/2 with ||p||²=||r||²-1=3. Its leaf eigenvalue is a because the mixed quarter-turn interchanges x and z_x (the induced leaf graph is circulant). A balanced sign vector on four sites perpendicular to x is, up to sign, either z_x or the third balanced line. If z were ±z_x, then the card action A_v z=a z-2J_1 r would give J_1 r=∓p_-v, whose squared norm is at most three, contradiction. This checks the extra tiny-leaf issue that z_x may have nonzero adjacency to v. Therefore z is the third line up to sign, so its full degree pairing vanishes, as does its card degree pairing. It lies in K-perpendicular and pairs zero with A e_v by subtracting the two degree pairings. The lifting principle excludes this exact double-four geometry.

In the exact R six-cycle case B_1 has skew range only on R (off it U is involutory), so B_1 is symmetric since a nonzero residual range would have an unseen vector with x component. Use the four six-cycles from the previous [exact R certificate](RANK-FOUR-F4-SIX-COLLAR-SKEW-LIFTING.md): (0,2,5,1,3,4), (0,3,5,1,2,4) and their reverses, the only ones making Q_l Q_k C symmetric. For J_2=(Q_x Q_r' U-U^T Q_r' Q_x)/2 its r image t is supported on R. Direct multiplication of the six-by-six doubled reflection Q=2I-r'(r')^T gives:

- If r=l, 4t=(Q C-C^T Q)l = ±2(1,1,1,1,-2,-2).
- If r=k, for the four orientations (0,2,5,1,3,4), (0,3,5,1,2,4), (0,4,2,1,5,3), (0,4,3,1,5,2), the vectors 4t are respectively (2,-2,4,-4,-2,2), (2,-2,-4,4,-2,2), (-2,2,4,-4,2,-2), (-2,2,-4,4,2,-2).

Thus up to a nonzero scalar t is t0=(1,1,1,1,-2,-2) in the first orientation, or t0=(1,-1,2e,-2e,-1,1) with e in {±1} in the second. Each is in full K-perpendicular by direct pairing with l and k.

Write d for full degrees. In the first orientation l^T d=0 gives t0^T d=2(d0+d1-d4-d5), even. The mixed and pure k sign pairs each have exactly one neighbor at the omitted y vertex, hence t0^T A e_v=A2v+A3v-1 in {-1,0,1}. In the second orientation k^T d=0 gives t0^T d=2(d0-d1+e(d2-d3)), also even. The active l signs agree in the mixed pair and in the pure l pair, so the y-incidence is constant within each and their t0 contributions cancel. The pure k pair contributes -A4v+A5v in {-1,0,1}. In either orientation t0 is card-invisible, so the two degree pairings agree; the even integer in {-1,0,1} is zero. Thus the lifting principle applied to t excludes the exact R six-cycle.

## 4. Remaining long cycles and the two proportionalities

The remaining lone five/six-cycle C contains all four r' sites and is not exactly R. If B_1 were symmetric, rank-four saturation would put all six R sites in N, impossible for C not equal R; if B_2 were symmetric it would put x and r' (eight disjoint sites) there, also impossible. Hence both residuals have skew rank two and rotate at distinct unseen simple roots by the determinant comparison. If C did not meet x, q_2 would preserve C and its complement, making B_2 block diagonal with its rank-two skew range in just one block. But the unseen original eigenvector in that range has nonzero x component off C and r component on C's mixed sites. Contradiction. Hence C has one or two x sites.

Now each J_i x and J_i r is nonzero and they are proportional, because x and r each project nontrivially onto the rotating unseen eigenvector while J_i kills the other original unseen root. These two necessary proportionalities are sufficient for a local finite obstruction. We enumerate slightly more than the previous double-four certificate: both five and six cycles, with no additional adjacency restriction on their extras, in both sign orientations.

As before, index R sites 0..5, x sites 6..9 with signs +,+,-,-, and any passive site on C as 10. The remaining active sites off C may be fixed, paired to another remaining active site, or paired to distinct passive partners (named 11..15). All other involutions are irrelevant to the images of x,r,r'. At most five active sites remain off C. The cycle includes the four active r' sites and either one x site (five-cycle), two x sites (six-cycle), or one x site and a pure r or passive site (six-cycle). This exhausts all necessary local configurations regardless of actual exterior or order.

For q=r or x, compute the two proportionality arguments from the doubled skew vectors

    V_q(u)=(2I-q q^T-r'(r')^T)Uu-U^T(2I-q q^T-r'(r')^T)u,

for u=x,r (exactly 4J_i u). The following fully reproducible integer-vector code was run directly:

```js
const n=16,l=[1,1,-1,-1,0,0,...Array(10).fill(0)],
 k=[1,-1,0,0,1,-1,...Array(10).fill(0)],
 x=[0,0,0,0,0,0,1,1,-1,-1,...Array(6).fill(0)];
let out=[];
for(let orient of ["same","opposite"]){
 let r=orient==="same"?l:k,rp=orient==="same"?k:l,
 core=[0,1,2,3,4,5].filter(i=>rp[i]),
 extra=[0,1,2,3,4,5].filter(i=>!rp[i]),
 total=0,first=0,second=0,both=0;
 function dot(a,b){
  let s=0;for(let i=0;i<n;i++)s+=a[i]*b[i];return s
 }
 function apply2(q,u){
  let dq=dot(q,u),dk=dot(rp,u);
  return u.map((v,i)=>2*v-dq*q[i]-dk*rp[i])
 }
 function ratio(a,b){
  let i=a.findIndex(v=>v!==0);
  return i!==-1&&b[i]!==0&&a.every((v,j)=>a[i]*b[j]===v*b[i])
 }
 function rec(c,S){
  if(c.length===S.length){
   let P=Array.from({length:n},(_,i)=>i);
   for(let j=0;j<c.length;j++)P[c[j]]=c[(j+1)%c.length];
   let rest=Array.from({length:10},(_,i)=>i).filter(i=>!c.includes(i));
   pair(rest,11,P);return
  }
  for(let v of S)if(!c.includes(v))rec([...c,v],S)
 }
 function pair(rest,d,P){
  if(!rest.length){
   total++;
   let inv=Array(n);P.forEach((v,i)=>inv[v]=i);
   let forward=u=>inv.map(i=>u[i]),backward=u=>P.map(i=>u[i]);
   let J=(q,u)=>{
    let a=apply2(q,forward(u)),b=backward(apply2(q,u));
    return a.map((v,i)=>v-b[i])
   };
   let p1=ratio(J(r,x),J(r,r)),p2=ratio(J(x,x),J(x,r));
   if(p1)first++;if(p2)second++;if(p1&&p2)both++;
   return
  }
  let [a,...b]=rest;pair(b,d,P);
  for(let v of b){
   P[a]=v;P[v]=a;pair(b.filter(z=>z!==v),d,P);P[a]=a;P[v]=v
  }
  P[a]=d;P[d]=a;pair(b,d+1,P);P[a]=a;P[d]=d
 }
 for(let f=6;f<=9;f++){
  rec([core[0]],core.concat(f));
  for(let g of [...extra,10,...Array.from({length:9-f},(_,i)=>f+i+1)])
   rec([core[0]],core.concat(f,g))
 }
 out.push({orient,total,first,second,both})
}
console.log(out);
```

Exact output:

    same:     total 154032, first 448, second 288, both 0
    opposite: total 154032, first   0, second 640, both 0

A separate matrix-entry implementation generated oriented cycles using array permutations and local involutions using explicit matchings, and computed products by summing the entries

    W_q(i,j)=2(1[P[j]=i]-1[P[i]=j])
             -q_i q_{P[j]}+q_{P[i]} q_j
             -r'_i r'_{P[j]}+r'_{P[i]} r'_j.

It returned the same totals and both individual counts in each orientation, with zero simultaneous proportionalities. All arithmetic was exact small integer arithmetic; no numerical rank or approximate spectral decisions. Since every surviving actual permutation would satisfy both, contradiction.

## 5. Scope and audit

This closes the entire epsilon=0 unequal-leaf 6e, covering either orientation. The exact double-four lifting checks the tiny-leaf issue by a squared-norm bound, not by assuming the degree line has no attachment to y. The exact R six-cycle lift separately checks the signed omitted-coordinate pairing in both orientations. All long-cycle local configurations are included without relying on the earlier one-orientation five-cycle exclusion; passive dummy indices represent distinct possible actual survivor partners and do not bound the graph. Shared original invisible roots cannot introduce extra rotations: they are visible at the tiny omission, and the complementary root argument is used only on simple unseen roots.

With [the preceding 5f closure](RANK-FOUR-F4-UNEQUAL-TINY-OMISSION-CLOSURE.md), all 5f is excluded, and the only remaining 6e branch has epsilon nonzero, six R sites, and tiny-deleted motion by two triangles. General corank-four and unrestricted Kelly–Ulam remain open.

Credit [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas prior low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable), [Wang–Wen–Guo rooted generalized cospectrality](https://arxiv.org/abs/2408.02488), and [Shabbir GM switching note](https://amessbee.github.io/reconstruct/) (author summary accessible, linked full text unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) abstract accessible, full paper unavailable, repeated-pair branch outside its advertised all-distinct scope. No exact earlier proof of this structural exclusion identified in bounded review, no priority guarantee. Self-audited, no independent review or formal verification; retain on research.
