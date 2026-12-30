# Coupled double-four F4 exclusion with unequal leaf eigenvalues

30 December 2026. A restricted closure for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the corank-four/rank-four aligned-discrepancy F4 reflection cores 6e and 5f with both pure leaves of size four, a nonzero midpoint coupling and unequal leaf diagonal eigenvalues are impossible. In particular **all coupled double-four 5f branches are excluded**, not just the previously closed mixed-singleton branch. For 6e nonzero leaf coupling can now occur only with equal diagonal eigenvalues and equal pure R-type sizes. This is a self-audited restricted result with one exact finite structural certificate; no independent review, formal verification or priority claim. The nonscalar zero-coupling and other remaining core branches, and general Kelly–Ulam, remain open.

## 1. High and low mixed types

Use [the double-four mixed-cycle theorem](RANK-FOUR-F4-DOUBLE-FOUR-MIXED-CYCLE-BOUND.md) and [the integral high-mixed trace theorem](RANK-FOUR-F4-HIGH-MIXED-TRACE-IDENTITY.md). Keep the disjoint shores L=span(f,g), R=span(l,k) of the common invisible space K, with D=A'-A=f odot l+g odot k and midpoint F preserving both. Each f,g is balanced on four sites, and S is their eight-site union. On S the induced adjacency H has

    H f=a f+j g,  H g=j f+c g,

with integers a,c,j. Assume j!=0 and a!=c.

At a low mixed omission (at most one unseen simple invisible root), there are exactly two literal four-cycles on S. The full-degree contrasts z_f,z_g fixed by the leaf degrees satisfy: the g-support projection of H z_f equals j sigma_f sigma_g z_g, where sigma_f=l_v and sigma_g=k_v. Since the two mixed types have opposite sign products, they cannot both be low. At least one type is high (two unseen simple invisible roots). They cannot both be high: the two-root separation would give invariant planes containing f+g and f-g, forcing a=c. Thus exactly one mixed type is high, and the other is low.

Fix a high mixed omission v, let sigma denote its mixed sign product, and rescale u=P_K e_v by the site sign so l^T u=1,k^T u=sigma. The four invisible roots are simple; the two visible roots span V=span(u,Au), and the other two span V-perpendicular within K. The L component of Au is -(f+sigma g)/2; its R component is F_R u. The high quadratic L equation from the trace theorem gives

    (l-sigma k)^T F_R u=-(a-c) != 0.

Since l-sigma k is perpendicular to u, the R components u,F_Ru are independent. Consequently projection of the two-dimensional unseen invariant plane V-perpendicular onto L is injective and hence surjective: a vector in that plane with zero L component lies in R and is perpendicular to both u and F_Ru. Let phi_1,phi_2 be nonzero eigenvectors at those unseen roots. They vanish at v, their L projections span L, and each has nonzero R projection supported on the line of R vectors vanishing at v, namely span(l-sigma k).

Each such R projection has at least three nonzero sites, all surviving deletion. In 6e the three other R types are nonempty; in 5f pure k has even positive size by the balance of l,k, and the other mixed type is nonempty.

## 2. Every actual cycle contains whole leaves

The high mixed resolvent discrepancy column has fixed direction f+sigma g. Indeed the two spectral projections of u onto its two visible roots have L components summing to zero, because u lies in R. Reflection of L therefore makes the resolvent difference a nonzero rational scalar times a fixed L direction, identified from its leading adjacency term D e_v as f+sigma g up to the site sign.

Take any actual card permutation U matching the aligned old and new cards. Summing their paired rational second coordinates around an actual cycle (all unchanged participants retained) produces a signed restriction of f+sigma g on that cycle belonging to K, as in [the leaf-pair support argument](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md), section 4. This restriction vanishes outside S, so belongs to L and is a scalar multiple of f on one full leaf and of g on the other. It follows that any actual cycle meeting either leaf contains the entire leaf. Thus either one cycle contains both leaves, or two distinct cycles each contain one complete leaf. Both leaves have unique full responses.

Write U=qB with q negating L and B commuting with the old card and fixing its walk space. At the high omission,

    rank(B-B^T)<=4,   rank(U-U^T)<=8.

Any nonzero skew range of B contains the full two-dimensional invisible card eigenspace of an unseen simple full invisible root, including its original survivor phi_i. If skew rank B is four, its range contains both phi_1 and phi_2, so its projection onto L is surjective.

The reflection q preserves every coordinate block of an actual cycle, because each signed leaf is contained wholly within its cycle. On cycles disjoint from S, B and U agree exactly. On an exact four-cycle consisting of one leaf, the skew range of B is perpendicular to that leaf's signed vector: a balanced four-site sign vector either alternates, in which case q fixes the skew plane of the cycle, or has consecutive sign pairs, in which case q acts as a reflection in the skew plane and the product with the quarter-turn is symmetric. This fact does not require saturation.

## 3. The skew rank must be eight

All eight S sites are changed and lie on non-involutory cycles. If the skew rank of U were four, there would be exactly two four-cycles on S, each consisting of a complete leaf, by section 2. More generally, if both leaf cycles were exact four-cycles with any other cycles elsewhere, the skew range of B would be perpendicular to L by the preceding observation. Any nonzero such range contains an unseen phi_i with nonzero L projection, so B must be symmetric; all other cycles then have length at most two.

For these two exact leaf cycles, symmetry of B forces consecutive sign pairs on both leaves, and the usual quarter-turn degree equation applies at this mixed v. In particular H z_f has g-support projection j sigma_f sigma_g z_g for the same fixed degree contrasts from the low mixed type. The sign product is opposite to that at the low type, forcing j=0, a contradiction. Thus the two-exact-four-cycle configuration is excluded, regardless of any initially permitted cycles elsewhere.

If skew rank U were six, the only remaining possible actual leaf-cycle arrangements are a single eight-cycle containing all S, or two cycles of lengths 4 and 5/6, one containing each leaf. This follows from the cycle skew contribution 2 floor((ell-1)/2); no further non-involutory cycle can occur in those arrangements. The union has at most ten sites, so at most two outside S. Because q preserves these cycle blocks and is identity elsewhere, the skew range of B is supported in their union. It is nonzero (otherwise the rank bound would be four), hence contains an unseen phi_i whose nonzero R projection has at least three sites outside S. Contradiction.

Therefore skew rank U is eight. Equality in the rank sum

    U-U^T=(q-I)B-B^T(q-I)+(B-B^T)

forces rank(B-B^T)=4 and the skew range N of U to contain both L and the complete skew range of B. In particular N contains phi_1,phi_2 and their R projections (subtract their L components). The skew range of B projects onto all L.

## 4. Two separate long cycles are impossible

If the leaf cycles are distinct, neither may be an exact four-cycle: section 2 shows that the projection of the skew range of B onto the signed direction of such a leaf would be zero, contradicting surjectivity onto L. Each must thus have length at least five and skew rank at least four. Total rank eight forces each length 5 or 6, with no other non-involutory cycles.

Let r be the nonzero R projection of phi_1. It belongs to N, has at least three nonzero sites, and is supported off S. Every vector in N sums to zero on each actual cycle. If either leaf cycle has length five, its sole extra site has r coordinate zero by that sum condition; at most two extra sites on the other cycle remain, impossible. Therefore both cycles have length six with two extra sites each. Since r has at least three sites, its two extra coordinates on each cycle must be nonzero and opposite.

On a six-cycle the skew range is perpendicular to both the constant vector and the alternating sign vector (these are the eigenvectors of the cycle permutation at +1 and -1, exactly the kernel of its skew part). Two opposite nonzero r coordinates can satisfy this second orthogonality only when their positions have the same parity around the cycle. The four remaining leaf sites on that cycle then occupy one position of one parity and three of the other. The signed leaf vector itself belongs to N, so its signed sum on each parity class must vanish separately. An odd number of ±1 entries cannot sum to zero. Contradiction.

## 5. One long cycle reduces to an eight-site exact certificate

Only a single cycle containing both leaves remains. Its length is at least eight. At skew rank eight the options are a cycle of length nine or ten alone, or an eight-cycle plus exactly one additional three- or four-cycle. A nine/ten-cycle would leave at most two sites outside S in N, impossible because r has at least three. Thus the long cycle has length exactly eight and consists precisely of S; the additional cycle is wholly outside S.

Now U preserves S and H, and its restriction C is an eight-cycle automorphism of H. On S, q=I-(f f^T+g g^T)/2 with the four-site signed vectors as before. The exterior additional three/four-cycle contributes exactly two to the skew rank of B because q is identity there. Consequently the skew rank of qC on S equals two. Its skew range projects onto all L because the full skew range does and the exterior block has zero L projection. Also f,g lie in the eight-cycle skew range, so their signed sums separately on even and odd cycle positions vanish.

The following finite structural lemma is proved by the enclosed exact certificate: for an eight-cycle on disjoint balanced four-site signed vectors f,g satisfying these properties, the four f sites are consecutive around the cycle (and therefore the four g sites are consecutive). The certificate enumerates only the signed placements on this already-forced eight-cycle, not graph orders or possible exteriors. All ranks are exact integer elimination. For B2=2qC, its entry at row i, column k is

    B2[i,k]=2*[i=(k+1) mod 8]-f_i*f_((k+1) mod 8)-g_i*g_((k+1) mod 8).

Testing rank(B2-B2^T)=2 and rank of the two rows f^T(B2-B2^T), g^T(B2-B2^T) equal two is exactly the required skew dimension and projection condition. Multiplication by two does not affect either rank.

```js
function rank(M) {
  let a=M.map(r=>r.map(BigInt)), k=0;
  for(let j=0;j<a[0].length;j++){
    let i=a.findIndex((r,i)=>i>=k&&r[j]!==0n);
    if(i<0) continue;
    [a[k],a[i]]=[a[i],a[k]];
    for(let q=k+1;q<a.length;q++){
      let x=a[q][j],y=a[k][j];
      if(x!==0n) a[q]=a[q].map((v,c)=>y*v-x*a[k][c]);
    }
    k++;
  }
  return k;
}
let count=0, nonconsecutive=0;
for(let mask=0;mask<256;mask++){
  let F=[...Array(8).keys()].filter(i=>mask>>i&1);
  if(F.length!==4)continue;
  let G=[...Array(8).keys()].filter(i=>!(mask>>i&1));
  for(let fs=0;fs<16;fs++)for(let gs=0;gs<16;gs++){
    let f=Array(8).fill(0),g=Array(8).fill(0);
    F.forEach((i,j)=>f[i]=(fs>>j&1)?1:-1);
    G.forEach((i,j)=>g[i]=(gs>>j&1)?1:-1);
    if([f,g].some(x=>x.reduce((s,v)=>s+v,0) ||
      x.reduce((s,v,i)=>s+v*(i%2?-1:1),0)))continue;
    let B2=f.map((_,i)=>f.map((_,k)=>
      2*(i===(k+1)%8?1:0)-f[i]*f[(k+1)%8]-g[i]*g[(k+1)%8]));
    let T=B2.map((r,i)=>r.map((v,k)=>v-B2[k][i]));
    if(rank(T)!==2)continue;
    let P=[f,g].map(x=>x.map((_,k)=>x.reduce((s,v,i)=>s+v*T[i][k],0)));
    if(rank(P)!==2)continue;
    count++;
    if(![...Array(8).keys()].some(i=>
      [0,1,2,3].every(k=>f[(i+k)%8]!==0)))nonconsecutive++;
  }
}
console.log({count,nonconsecutive});
if(count!==64||nonconsecutive!==0)throw Error("certificate failed");
```

The direct run produced 64 placements and zero nonconsecutive placements. The rank routine preserves rational row span under each nonzero pivot and exact integer elimination; it does not use a floating-point zero test. All choices of signs and which four vertices belong to f are included. Reversing an orientation simply relabels the cycle, so the fixed forward cycle loses no generality.

## 6. Consecutive leaves contradict a!=c

Since C is a full eight-cycle automorphism of H, the induced adjacency on S is circulant in the order of that cycle. Write e_d in {0,1} for the presence of edges at cyclic distance d, d=1,2,3,4. After rotating the cycle, f occupies positions 0,1,2,3 and g positions 4,5,6,7. Each sign vector has two nonzero sites of each parity in its own block, and its two sign entries on a common parity must be opposite. Therefore the ordered signs on either block have the form

    (u,w,-u,-w),   u,w in {-1,1}.

The induced four-site adjacency is identical on the two consecutive blocks, because H is circulant. At the second position of a block the two distance-one neighbors are the first and third positions, whose sign entries sum to zero; its distance-two neighbor is the fourth position, with sign opposite its own. Hence applying the induced block adjacency to the signed vector at the second position gives exactly -e_2 times that entry. Since Hf=af+jg and Hg=jf+cg, their induced block eigenvalues are a and c, respectively. Both equal -e_2, contradiction.

This closes the assumed coupled unequal-diagonal double-four configuration.

For 5f, j!=0 forces a high mixed type, and the integral trace identity at that type gives (a-c)(tau-tr F_R)=K0-L0, where the latter is the positive pure k size. Thus a!=c necessarily and the exclusion just proven closes **every** coupled double-four 5f branch. The 5f zero-coupling branches remain open except for the previously closed mixed-singleton cases.

For 6e, any surviving coupled double-four branch must have a=c. There must still be at least one high type, so the same trace identity gives K0=L0, i.e. equal pure l and pure k sizes. This remains a necessary restriction, not closure of coupled 6e.

## 7. Audit and remaining boundary

The high row scalar direction follows from its actual two-root spectral support, not from a global scalar pencil. Whole-leaf cycle restrictions use exact paired rational sums over actual cycles, including unchanged sites. Surjectivity of the unseen plane's L projection uses the unequal diagonal gap and both R components of u,Au, rather than only injection of individual eigenvectors. The skew rank-six exclusion counts all outside non-involutory participants and treats the possibility of two pure four-cycles with extra exterior cycles separately. Rank-eight saturation supplies both unseen eigenvectors and L in N; the six-cycle parity contradiction uses both constant and alternating kernel directions with actual site counts. In the eight-cycle case the certificate tests precisely the reflection-product skew rank and its projected rank; it is a finite signed placement lemma, not a graph enumeration or an empirical extrapolation. The final contradiction uses only a single adjacency row of the induced four-site block of an eight-circulant, so arbitrary exterior adjacency remains allowed.

Underlying [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a) and [ProofAtlas earlier low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited; retained proof unavailable. Renewed primary review included [Dufresne et al. arXiv:2604.16567](https://arxiv.org/abs/2604.16567), [Aravind–Monikandan arXiv:2601.00620](https://arxiv.org/abs/2601.00620), and [Oliveira–Thatte arXiv:1301.4121](https://arxiv.org/abs/1301.4121). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed distinct-walk proposal may overlap all-distinct instances of this scope, but full proof unavailable, no validity or priority conclusion. No earlier exact signed-cycle exclusion located in the bounded review. Retain on research pending independent mathematical review; general reconstruction remains open.
