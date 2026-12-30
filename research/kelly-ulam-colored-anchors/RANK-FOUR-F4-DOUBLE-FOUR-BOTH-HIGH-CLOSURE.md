# Both-high double-four F4 cycles and closure of coupled 6e

30 December 2026. Restricted result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). All nonzero midpoint leaf-coupling branches of F4 type 6e with two four-site pure leaves are excluded, completing the same coupled closure already obtained for 5f. The both-high zero-coupling 6e remainder additionally has equal mixed sizes, orthogonal equal-norm R directions, and just four homogeneous induced leaf-union graphs. These statements are uniform over graph order and arbitrary exterior adjacency. Self-audited with an exact finite signed-placement certificate; no independent review or priority claim. Zero-coupling and unequal-leaf branches, and general Kelly–Ulam, remain open.

## 1. Both-high invariant planes

Use [the unequal-diagonal coupled closure](RANK-FOUR-F4-DOUBLE-FOUR-COUPLED-HIGH-CLOSURE.md), [mixed-cycle saturation](RANK-FOUR-F4-DOUBLE-FOUR-MIXED-CYCLE-BOUND.md) and [integral trace gap](RANK-FOUR-F4-HIGH-MIXED-TRACE-IDENTITY.md). The disjoint invisible shores are L=span(f,g), R=span(l,k); f,g are balanced four-site signed leaves and S is their eight-site union. The midpoint F preserves these shores and D=f odot l+g odot k. On the induced leaf-union graph H,

    Hf=af+jg,  Hg=jf+cg.

If j!=0, the preceding closure forces a=c and equal norms ||l||²=||k||². At least one mixed type must be high (two unseen simple invisible roots), since two low types force j=0 by comparing fixed degree contrasts. At a high direction u_sigma with evaluations (1,sigma), the high L equation gives (l-sigma k)^T F_R u_sigma=-(a-c)=0. The two R vectors u_sigma and l-sigma k are perpendicular, so F_R u_sigma is proportional to u_sigma. By symmetry its orthogonal R line is invariant too. Equal R norms imply the two mixed projected directions u_+,u_- are perpendicular, and F_L with a=c preserves the lines f+g,f-g. The invertible cross block maps these matched shore lines between each other. Thus A preserves the two orthogonal planes

    V_+=span(u_+,f+g),   V_-=span(u_-,f-g).

One high type sees exactly the two roots of its plane, and the other plane contains the two distinct simple unseen roots. Its projected omitted vector sees both of those because the cross block is nonzero. Hence both mixed types are high.

More generally, whenever both mixed types are high (even if j=0), the earlier two-root separation already gives exactly these two planes, a=c and equal R norms. We now analyze all such both-high configurations together.

At high v of sign product sigma, the unseen plane itself is exactly V_{-sigma}. In particular its L and R directions are f-sigma g and u_{-sigma}; the latter vanishes at v and has direction l-sigma k (equal R norms). Both nonzero original unseen eigenvectors have nonzero projections on both shores, with R support of at least three sites (all three retained other R types). Crucially their span contains the entire pure L vector

    t=f-sigma g

and the pure R line span(l-sigma k), not only vectors with mixed projections.

## 2. Every high mixed card has just two pure four-cycles

Fix a high mixed v. By the same scalar-row and signed cycle-sum proof as section 2 of the unequal-diagonal closure, every actual card permutation U meeting a leaf has that entire leaf in a single actual cycle. Write U=qB with q negating L and B commuting with the old card and fixing its walk space. Skew ranks are at most eight and four respectively. Every nonzero skew range of B contains an original unseen eigenvector, whose L projection here is nonzero on both leaves.

On an exact pure four-cycle the skew range of B=qU is perpendicular to its signed leaf vector, as proved in the preceding closure. Therefore if both leaf cycles are exact four-cycles, any additional motion would leave the whole skew range of B perpendicular to L, impossible for any nonzero skew range. In that configuration B is symmetric and all exterior cycles are involutory. This is the desired outcome.

If skew rank U is six and this exact-two-four configuration does not hold, the possibilities are a single eight-cycle on S, or leaf cycles of length 4 and 5/6. There are at most two additional non-involutory sites outside S, and q preserves each cycle block. The nonzero skew range of B is supported on their union and would contain an original unseen eigenvector with at least three R sites, contradiction. Skew rank four itself forces the exact-two-four configuration. Thus any other possibility has skew rank eight and full rank saturation: its skew range N contains L and the skew range of B, the latter having rank four and containing both original unseen eigenvectors.

It follows that the skew range of B contains the whole unseen plane, including the pure L vector t and the R direction r=l-sigma k. If the leaf cycles are distinct, neither can be an exact four-cycle (t has nonzero projections on both leaves, contrary to that block's skew-range condition). Hence both lengths are 5 or 6. The vector r belongs to N, vanishes on S and has at least three nonzero sites. Cycle sums zero imply that any sole extra site on a five-cycle has r coordinate zero; therefore both cycles have length six, each with two nonzero extra coordinates of opposite sign. Orthogonality of r to the alternating vector on each six-cycle forces those two positions to have the same parity, leaving one and three leaf positions in the two parity classes. The corresponding signed leaf vector belongs to N and so must sum to zero in each parity class separately, impossible. This is the same parity obstruction as section 4 of the preceding closure.

If both leaves share one cycle, rank eight permits a nine/ten-cycle alone or an eight-cycle on S plus a three/four-cycle outside S. The first option cannot contain three nonzero R sites in N. In the latter option write C for the eight-cycle on S. The skew rank of B_S=qC is precisely two (the exterior cycle contributes the other two), and its skew range must contain t=f-sigma g because B preserves the two coordinate blocks and the full skew range contains t supported on S. Moreover f,g lie in the eight-cycle skew range, hence each sums to zero separately on the even and odd positions. This combination is impossible by the following finite signed-placement certificate.

## 3. Exact eight-cycle obstruction

Let B2=2qC, so its entries in cycle order are 2 times the forward cycle matrix minus f_i f_(k+1) and g_i g_(k+1) in row i, column k, with indices modulo eight. Let T=B2-B2^T. Test all signed disjoint four-site placements with the parity balances, skew rank two, and whether t=f-g or f+g is in the range of T. Since T is skew, its row and column spaces agree; append t as a row and test whether rank stays two.

```js
function rank(M){
  let a=M.map(r=>r.map(BigInt)),k=0;
  for(let j=0;j<a[0].length;j++){
    let i=a.findIndex((r,i)=>i>=k&&r[j]!==0n);
    if(i<0)continue;
    [a[k],a[i]]=[a[i],a[k]];
    for(let h=k+1;h<a.length;h++){
      let x=a[h][j],y=a[k][j];
      if(x!==0n)a[h]=a[h].map((v,c)=>y*v-x*a[k][c]);
    }
    k++;
  }
  return k;
}
let tested=0, rank2=0, contained=0;
for(let mask=0;mask<256;mask++){
  let F=[...Array(8).keys()].filter(i=>mask>>i&1);
  if(F.length!==4)continue;
  let G=[...Array(8).keys()].filter(i=>!(mask>>i&1));
  for(let fs=0;fs<16;fs++)for(let gs=0;gs<16;gs++){
    let f=Array(8).fill(0),g=Array(8).fill(0);
    F.forEach((i,j)=>f[i]=(fs>>j&1)?1:-1);
    G.forEach((i,j)=>g[i]=(gs>>j&1)?1:-1);
    if([f,g].some(x=>x.reduce((s,v)=>s+v,0)||
      x.reduce((s,v,i)=>s+v*(i%2?-1:1),0)))continue;
    tested++;
    let B2=f.map((_,i)=>f.map((_,k)=>
      2*(i===(k+1)%8?1:0)-f[i]*f[(k+1)%8]-g[i]*g[(k+1)%8]));
    let T=B2.map((r,i)=>r.map((v,k)=>v-B2[k][i]));
    if(rank(T)!==2)continue;
    rank2++;
    for(let sigma of [-1,1])
      if(rank([...T,f.map((v,i)=>v-sigma*g[i])])===2)contained++;
  }
}
console.log({tested,rank2,contained});
if(tested!==648||rank2!==256||contained!==0)throw Error("certificate failed");
```

Direct exact execution gives tested 648, rank2 256, contained 0. A separate direct check by all 3-by-3 minors (and nonzero skew entry to establish rank at least two), then the appended-row minors, gives the same counts. This is a structural certificate on a previously forced cycle, not numerical testing of graph orders or exterior graphs. The enumeration includes every placement because the fixed forward cycle is just a relabeling of any eight-cycle.

This excludes the last alternative in section 2. Every high mixed omission in a both-high branch has precisely two pure leaf four-cycles, B symmetric, and an involution outside S.

## 4. Coupled 6e closes

By symmetry of B the original signs have consecutive pairs on each leaf cycle. The mixed card degree equation gives two adjacent full degrees per leaf, defining fixed contrasts z_f,z_g from the full degree vectors, as in the low mixed theorem. For the mixed site v, the leaf rotations satisfy

    C f=l_v z_f,  C g=k_v z_g.

The induced H commutes with C. It follows that the g-support projection of H z_f is j l_v k_v z_g, with the same fixed contrasts for the two mixed types but opposite sign products. Thus j=0. This contradicts any proposed coupled 6e branch, as section 1 placed it in the both-high case. Together with the previous coupled 5f closure, every double-four F4 branch with nonzero leaf coupling is now excluded in both reflection cores.

## 5. Extra structure in the surviving both-high zero-coupling 6e

Keep j=0, hence a=c. For every exterior site (outside S), its incidence column restricted to f's leaf is constant, or a binary column with two ones along one of the three balanced sign directions f,z_f,w_f, where w_f is the third balanced line perpendicular to f,z_f. Likewise for g. The original f-line occurs exactly if l_i is nonzero: D gives the complementary f incidence there, namely (ones-l_i f)/2. If l_i=0 then the old column is perpendicular to f, hence constant or one of the other two balanced lines by the binary condition. The same holds for g, using k_i. We call the pair of directions of the two columns their line pair, disregarding signs and distinguishing constant columns as necessary.

The pool with line pair (f,g) is precisely the two mixed row types. Let M_+,M_- be their cardinalities and M=M_++M_-. At any high mixed omission v the exterior involution maps that pool minus v bijectively onto the (z_f,z_g) pool, because the two pure leaf rotations swap the original and degree line directions. Thus the latter pool has size M-1. The original signs in the mixed columns are -l_i,-k_i, and after the rotations their z-line signs are -l_i l_v,-k_i k_v. The product of those signs equals (l_i k_i)(l_v k_v). Omitting a plus-type site, the counts of plus/minus sign products in the fixed (z_f,z_g) pool are M_+-1 and M_-. Omitting a minus-type site they are M_--1 and M_+. Hence M_+=M_-, so l^T k=0. Already ||l||²=||k||² implies the pure l and pure k sizes coincide, and each is now even because the total mixed cardinality is even and l,k balanced. In these perpendicular equal-norm coordinates F_R preserves l+k,l-k, so its two diagonal coefficients agree and its off-diagonal coefficients agree. The latter coefficient cannot be zero: with F_L=aI and equal R norms, zero would give identical two-plane spectra, contradicting disjoint simple root pairs.

The induced H satisfies H f=a f, H g=a g, and H z_f=a z_f, H z_g=a z_g by the high mixed rotations and commutation. In particular the cross block annihilates both original and both degree directions.

At every pure l/k omission all four invisible roots are visible and both complete leaves change in the full resolvent discrepancy by the two-plane formula from the mixed-cycle theorem (their quadratic characteristic polynomials are distinct). Therefore here also the actual non-involutory cycles are exactly two four-cycles on S, B symmetric, C maps L perpendicular to L, and the cycle pattern is either pure or alternating.

At a pure l omission v with pure cycles, f is the changed adjacency column, so C f=l_v z_f by the exact degree equation. If C g were ±z_g then C would swap the line pairs (f,g) and (z_f,z_g). Neither pool loses v (a pure l site has f-line, but not g-line, and not z_f-line). Their unequal counts M and M-1 forbid that bijection. Thus C g=±w_g. Commutation with H gives H w_g=a w_g. This makes the induced g graph have all three balanced eigenvalues equal a, so it is empty or K4: by symmetry ones is the fourth eigenvector and the zero diagonal and binary entries force its off-diagonal adjacency constant. The cross block also annihilates w_g, hence every row of it is constant across g. Since a high mixed pure cycle acts transitively on f and commutes with H, those row constants must all agree. Thus the cross block is all-zero or all-one.

At a pure l omission with alternating cycles, opposite f sites on each cycle have opposite f signs. The f coefficient of the full resolvent discrepancy has nonzero leading term of order Z^(-2), while the g coefficient starts at strictly higher order (the leading adjacency discrepancy there is zero). Summing paired rational second coordinates on the cycle and comparing the Z^(-4) coefficient forces the two opposite f sites to have equal full degree, as in [the earlier double-four path argument](RANK-FOUR-F4-DOUBLE-FOUR-LEAF-PATH.md), section 3. Thus z_f is fixed by C², whereas Cg belongs to its -1 space and is perpendicular to f. This means Cg=±w_f. Commutation gives H w_f=a w_f. The same balanced-eigenvalue and cross-block argument now makes the f graph empty or K4 and every cross edge constant, and the exchanging C makes the two leaf graphs isomorphic.

The pure k argument is the exchange of f and g: if its cycles are pure, Cf=±w_f by the unequal pool counts, forcing the f graph empty or K4; if alternating, both induced leaves are isomorphic and homogeneous. Consequently in all possibilities both leaf graphs are empty or both K4 (same eigenvalue a), and the cross block is all-zero or all-one. The four possible induced eight-site graphs are the empty graph, two disjoint K4s, K4,4, and K8.

This is a necessary structure for the remaining both-high zero-coupling 6e case; it does not resolve its arbitrary exterior attachments.

## 6. Audit and remaining scope

The both-high unseen plane contains the actual pure vector f-sigma g, stronger than merely a rank-one projected L range. The certificate consequently tests containment itself, and independently checks it by exact minors. The preceding rank and parity steps apply only to actual cycles, including all unchanged participants, and rank-eight saturation is used before placing the full unseen plane in the residual skew range. The opposite mixed-type degree comparison uses genuine pure cycles established at both high omissions. The extra zero-coupling reduction uses fixed degree contrasts and exact signed column-pool counts, and for the alternating pure omissions uses Laurent coefficients only after the leading term orders are established. No uncontrolled claim about exterior edge counts or graph orders enters the closure.

Attribution: [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained argument unavailable), and previously cited ordinary-deck spectral identities. Renewed source review included [Aravind–Monikandan arXiv:2601.00620](https://arxiv.org/abs/2601.00620) and [Dufresne et al. arXiv:2604.16567](https://arxiv.org/abs/2604.16567). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed all-distinct-response claim could overlap all-distinct instances; full proof unavailable and no validity or priority conclusion. No earlier exact cycle certificate located in bounded review. The coupled double-four exclusion is a restricted theorem only; retain on research pending independent mathematical review.
