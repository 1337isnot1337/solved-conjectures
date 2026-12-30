# Closure of the final coupled unequal-leaf 6e branch

30 December 2026. Restricted ordinary-deck theorem on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The remaining coupled unequal-leaf case of F4 type 6e is impossible. Its forced tiny-deleted triangle motion determines an irreducible invisible quadratic; rationality of the complementary residual makes its large-leaf deleted card motion a reflection-symmetric permutation. Analytic cycle constraints exclude ranks two and six, while two exact local certificates eliminate the remaining rank-four geometry. Together with previous work **all 6e and all 5f are now excluded** in walk corank four with rank-four aligned discrepancy. All graph orders and exterior attachments are unrestricted. This does not solve the other signed rank-four types or general reconstruction. Self-audited, no independent review or priority claim.

## 1. An irreducible unseen quadratic from the two triangles

Use the [tiny-omission closure](RANK-FOUR-F4-UNEQUAL-TINY-OMISSION-CLOSURE.md), section 5, and [zero-coupling closure](RANK-FOUR-F4-UNEQUAL-ZERO-COUPLING-CLOSURE.md). The only remaining case has x4,y2 leaves, nonzero epsilon in {±1}, r,r' mutually perpendicular of norm squared four on exactly six R sites (one of each mixed type, two of each pure type). There is no overlap h=r^Tr'. Put s=r+epsilon y. We have the full actions

    A x=a x-2s, Hs=b s, Hy=b y-r',
    Hr=b r+epsilon r', Hr'=epsilon r+eta r'-2y,

where H is adjacency off X=supp x, a,b in {0,-1}, and b is the tiny leaf induced eigenvalue. Here Hs=b s follows from h=2(b-alpha)epsilon=0, and the midpoint coefficient symmetry gives gamma=epsilon. The active plane span(x,s) and its orthogonal complement W inside K are invariant.

At an original tiny y omission, every actual matched permutation is two triangles exactly on R and involutions elsewhere. Call its R restriction C. Each triangle contains one mixed, one pure r and one pure r' site, and both r and r' have two opposite sign entries on each triangle. The induced adjacency H_R commutes with C because the original discrepancy has no R-to-R entries. Within either triangle the induced graph is complete or empty (the rotation is an automorphism there); denote its edge bit by t_i in {0,1}, i=1,2. On the zero-sum plane of that triangle its internal adjacency is -t_i times identity.

Let r_i be the restriction of r to triangle i, extended by zero. Each has norm squared two and r_i^T r'=sigma_i equal to the mixed sign product in that triangle. Thus sigma_1=-sigma_2. Pair the invariant equation H_R r=b r+epsilon r' against each r_i. The cross term is common by symmetry:

    -t_1+(r_1^T H_R r_2)/2=b+epsilon sigma_1/2,
    -t_2+(r_1^T H_R r_2)/2=b+epsilon sigma_2/2.

Subtracting gives t_2-t_1=epsilon sigma_1=±1, so t_1+t_2=1.

By the previous tiny-omission theorem the residual Q_R C is symmetric and R is in the skew range N of C. On this four-dimensional range (the sum of the two triangle zero-sum planes), C=-I/2+(sqrt(3)/2)J for an orthogonal complex structure J. The reflection Q_R commutes with C+C^T and anticommutes with the skew, so J sends its negative plane R to its positive perpendicular plane in N. H_R commutes with C and J, and preserves R. Therefore its restrictions to R and J R have equal trace. On the other hand its trace on N is the sum of the internal triangle traces, -2(t_1+t_2)=-2 (off-diagonal blocks between the two triangles add no trace). Consequently

    2(b+eta)=-2, so eta=-1-b.

Now put w=2y-epsilon r. It is perpendicular to s, has support outside x, and W=span(w,r'). The preceding exact H actions give

    H w=b w-3r', H r'=-w+eta r'.

The characteristic polynomial of W is therefore

    q(Z)=(Z-b)(Z-eta)-3=Z²+Z-3.

It is irreducible over the rationals (discriminant 13). The active plane's polynomial is p(Z)=(Z-a)(Z-b)-6 since ||s||²=6. Both have two distinct roots and they are coprime: q irreducible, while p has integer coefficients and constant term ab-6 in {-6,-5}, different from -3. Thus all four invisible roots are simple, and the unseen W roots are irrational conjugates.

## 2. Rational complementary skew at a large x omission

Use now the realigned parents A and A_2=Q_x A Q_x, with discrepancy x odot s and resolvent difference (x odot s)/p(Z). The tiny y swap fixes any x-omitted vertex v so the deck matching persists there. The scalar signed-cycle restriction gives all four r sites on a single actual cycle C (the pure r' type and both mixed evaluations force the entire r line or zero), and the two y sites must also occur together on some actual cycle (the y component of the restriction is a multiple of the full y pair). They may be part of C or separate; if separate and involutory they must be a transposition.

There are complementary conjugators on the card q_1=Q_s and q_2=Q_Kext, where K_ext=span(y,r,r')=span(s)+W. Define B_i=q_i U for the actual permutation U. By [the active support theorem](RANK-FOUR-F4-UNEQUAL-ACTIVE-R-SUPPORT.md),

    rank(skew B_1)+rank(skew B_2)<=4,
    rank(skew U)<=2+rank(skew B_1)<=6.

At x omission the only possible nonzero skew roots are the two simple unseen W roots. The residuals are rational matrices: each conjugator is a reflection on rational directions and U is a permutation. Their skew ranges are rational invariant subspaces of the integer card adjacency A_v. On any nonzero rank-two skew block its unique eigenvalue of A_v would be one irrational root lambda of q, with trace 2lambda. This is impossible for a rational invariant subspace (choose a rational basis for the range of the rational skew matrix, then the restricted action is rational). Thus each residual skew rank is either zero or four.

If B_1 were symmetric, rank(skew U)<=2; the r4 cycle forces equality. Symmetry of q_1 U implies q_1 preserves N=range(U-U^T) and anticommutes with its invertible skew there. The positive and negative eigenspaces of q_1 on N must have equal dimension one. The global negative line is span(s), so s is in N. But rank two has a cycle union of size at most four while s occupies six sites, contradiction.

Consequently B_1 has skew rank four and B_2 is symmetric. We have throughout

    q_2 U q_2=U^T,

so q_2 preserves N, commutes with S=U+U^T, and anticommutes with skew U. In particular dim(K_ext intersect N)=rank(skew U)/2. At rank six the rank bound with B_1 saturates, and N contains s and both original unseen eigenvectors spanning W, hence all K_ext. Then all eight sites of y and R are in its non-involutory cycle union.

## 3. Rank six is impossible

Assume rank(skew U)=6. As just proved K_ext is in N and is S-invariant. On every cycle a vector in N sums to zero, and on every even cycle its sign sum on each parity class is zero. We will use these conditions on y,r,r' separately.

A basic useful observation is that C cannot be an exact four-cycle on r in this case. The r' restriction to C consists only of the two mixed entries. If those entries have the same sign, their cycle sum is nonzero; if they oppose, they must occupy the same parity and the r signs there agree, impossible for the full r sign vector to balance on that two-site parity.

The two y sites must be in one non-involutory cycle Y (by its separate zero cycle sum). Consider its length.

* Length three: its third site must be passive (neither r nor r' could have just one nonzero entry in that cycle). The remaining skew rank four must accommodate all six R sites and the single cycle containing r4, which cannot be an exact four-cycle by the observation. Thus it is a single exact R six-cycle. Since q_2 U is symmetric and q_2 restricts to Q_R on that cycle, the four orientations from the previously checked [exact R six-cycle certificate](RANK-FOUR-F4-SIX-COLLAR-SKEW-LIFTING.md) apply. They make l,k distinct S eigenlines, as checked in the preceding tiny-omission theorem; H_R commutes with the cycle because U preserves R and A_2 agrees with A on R. Hence H_R cannot couple r and r', contradicting epsilon nonzero.

* Length four: y is on one parity pair, its two signs opposite. The other two positions must be both passive or both R sites with row values opposite in r and r' (by separate parity sums). In the latter case they can only be a pure pair, since the two mixed row types are different; they cannot be the pure r pair, since that splits the r support between cycles. If both are passive, the remaining six R sites again require a single exact R six-cycle, excluded as in the preceding point. So they must be the pure r' pair. Then the four remaining R sites are the r support on C. C cannot be exact four. If r' signs on its two mixed sites agree, its r' cycle sum is nonzero, impossible. Otherwise they oppose and the r signs on those mixed sites agree. On a six-cycle the two mixed sites would have to be on the same parity to balance r'; the two agreeing r entries cannot balance on a three-site parity (one remaining position). Thus C can only be a five-cycle containing r4 plus one passive extra. But the S eigenvalue zero on the skew plane of Y is different from both S eigenvalues on the five-cycle skew planes. As K_ext lies in N and is S-invariant, the projection of r' onto the Y skew plane must belong to K_ext. It is the signed pure r' pair, impossible: no nonzero vector in span(r,r') can be supported on just that pair, because its evaluations on both mixed types would force both coefficients zero.

* Length five or six: rotate and if necessary reverse to write y=e_0-e_j on this cycle. For length five, j=1 or 2 suffices; when j=1, S y has an additional -y component and two other nonzero entries ±1; when j=2 the common neighbor cancels, also leaving exactly two entries ±1 off y. For length six, separate parity sums require j=2 up to reversal and again two entries ±1 off y. None can be in K_ext: off y its nonzero component would have support two in R, whereas every nonzero vector in span(r,r') has at least three signed sites (if exactly one coefficient nonzero it has four; if both, all four pure sites are nonzero). A passive entry is also impossible. This contradicts S-invariance of K_ext.

* Length seven or eight: the cycle uses all six skew dimensions, and must contain every one of the eight active sites. Hence it is exactly the eight-cycle on y+R. As in the [eight-cycle reflection analysis](RANK-FOUR-F4-UNEQUAL-ACTIVE-R-SUPPORT.md), commutation with S and anticommutation with skew put one negative q_2 line (one line of K_ext) in each of the three skew frequency planes, having S eigenvalues sqrt(2),0,-sqrt(2). The y pair is at same parity, so take y=e_0-e_j with j=2 or4. Distance two would again give S y supported on two off-y entries, impossible. Distance four gives S y with four ±1 entries on R at positions 1,7,3,5. It must be proportional to r or r': if both R coefficients are nonzero, every pure site (four total) is nonzero and at least one mixed site is nonzero, exceeding four. The other pure pair thus occupies positions 2 and 6. Directly S² y=2y, so span(y,S y) has no projection to the zero-frequency plane. The third K_ext line belongs to that plane; on it S z=0 gives z_{i+2}=-z_i, so z_4=z_0 and z_2=z_6=-z_0. Since at the y sites every K_ext vector has opposite entries, z_0=z_4=0, hence z_2=z_6=0. Also y and S y vanish at positions 2,6. All of K_ext would vanish on the other pure R pair, contradiction.

This exhausts all possible lengths of Y at rank six, proving the exclusion without any enumeration of exterior order.

## 4. Rank two is impossible

If rank(skew U)=2, C is exactly the four r sites and N its quarter-turn plane. The symmetric q_2 residual forces dim(K_ext intersect N)=1 as in section 2. Every K_ext vector supported on C is a multiple of r (y and the pure r' sites are outside). Hence r lies in N and K_ext intersect N is its line. Since q_2 preserves N, orthogonal projection onto N preserves its negative space K_ext. The projection of r' onto N must be zero, being perpendicular to r. The restriction of r' to C is thus in the span of its constant and alternating lines: the two mixed nonzero entries must be on the same parity and have equal sign. The cycle then sends those entries to the other parity, the pure r sites.

Both r' and y belong to the real-eigenvalue subspace ker(skew U). On that space U=U^T and q_2 commutes with U by the symmetric residual identity. Thus U must preserve K_ext intersect ker(skew U)=span(y,r'). But U r' has nonzero entries on the pure r sites, on which both y and r' vanish. Contradiction.

## 5. Rank-four local reflection certificate

Only rank four remains. Its actual non-involutory cycle structure is a single five/six-cycle containing all four r sites, or the exact r four-cycle plus a three/four-cycle. As shown in section 2, the two y sites must occur together. Since B_2 is symmetric, the local necessary equation is

    Q_Kext U = U^T Q_Kext,
    2Q_Kext=2I-2 y y^T-r r^T-r'(r')^T.

We enumerate the motions relevant to this equation on the eight signed sites (R indices 0..5, tiny y indices 6,7) and passive partners. Passive extra sites on non-involutory cycles are named consecutively from 8. Any remaining active signed site is fixed, paired with another remaining active site, or paired with a distinct fresh passive dummy. All other transpositions are on two passive sites and commute with the reflection independently, so may be discarded. If y is not in a non-involutory cycle it is paired as a literal transposition. At most eight passive dummies are needed: at most four can occur on the additional cycle and at most four remaining active sites can have outside partners. This is an exhaustive local motion enumeration, not a graph-order bound.

The exact integer symmetry check (two times reflection entries) was run as follows. Both orientations of r are checked; Q is the same reflection but its required r-containing cycle differs.

```js
const n=16,
 l=[1,1,-1,-1,0,0,0,0,...Array(8).fill(0)],
 k=[1,-1,0,0,1,-1,0,0,...Array(8).fill(0)],
 y=[0,0,0,0,0,0,1,-1,...Array(8).fill(0)];
const perm=a=>!a.length?[[]]:a.flatMap((v,i)=>
 perm(a.filter((_,j)=>j!==i)).map(p=>[v,...p]));
const choose=(a,b)=>b===0?[[]]:a.flatMap((v,i)=>
 choose(a.slice(i+1),b-1).map(p=>[v,...p]));
let out=[];
for(let r of [l,k]){
 let rp=r===l?k:l,core=[0,1,2,3,4,5].filter(i=>r[i]),
 rest=[0,1,2,3,4,5,6,7].filter(i=>!core.includes(i)),
 total=0,good=[];
 let Q=(i,j)=>2*Number(i===j)-2*y[i]*y[j]-r[i]*r[j]-rp[i]*rp[j];
 function pair(a,P,d,cycs){
  if(!a.length){
   total++;
   if(P[6]!==7&&cycs.every(c=>!c.includes(6)))return;
   if(P.some((_,i)=>P.some((_,j)=>Q(i,P[j])!==Q(j,P[i]))))return;
   good.push({P:[...P],cycs});return
  }
  let [v,...b]=a;pair(b,P,d,cycs);
  for(let w of b){
   P[v]=w;P[w]=v;pair(b.filter(z=>z!==w),P,d,cycs);P[v]=v;P[w]=w
  }
  P[v]=d;P[d]=v;pair(b,P,d+1,cycs);P[v]=v;P[d]=d
 }
 function cycles(S,T){
  for(let a of perm(S.slice(1))){
   let c=[S[0],...a];
   for(let b of T?perm(T.slice(1)):[[]]){
    let t=T?[T[0],...b]:[];
    if(c.includes(6)!==c.includes(7))continue;
    if(t.includes(6)!==t.includes(7))continue;
    let P=Array.from({length:n},(_,i)=>i);
    c.forEach((v,i)=>P[v]=c[(i+1)%c.length]);
    t.forEach((v,i)=>P[v]=t[(i+1)%t.length]);
    let off=Array.from({length:8},(_,i)=>i)
      .filter(i=>!c.includes(i)&&!t.includes(i)),
      d=Math.max(7,...c,...t)+1;
    pair(off,P,d,[c,t])
   }
  }
 }
 for(let len of [5,6])for(let a=0;a<=len-4;a++)
  for(let s of choose(rest,a))
   cycles(core.concat(s,Array.from({length:len-4-a},(_,i)=>8+i)),null);
 for(let len of [3,4])for(let a=0;a<=Math.min(rest.length,len);a++)
  for(let s of choose(rest,a))
   cycles(core,s.concat(Array.from({length:len-a},(_,i)=>8+i)));
 out.push({orientation:r===l?"same":"opposite",total,good})
}
console.log(out);
```

The pre-final-filter total is 15,540 configurations in each orientation. In both orientations exactly four satisfy the required symmetry: C is the six-cycle on exactly R, with the four orientations listed earlier, and y is the literal transposition. The rest are involutions solely on passive coordinates. A separately implemented subset-bitmask and explicit-matching enumeration gave the same totals and the same four actual permutations in each orientation. All use integer comparisons; there are no floating-point spectral tests.

Every one of these candidates is excluded: U preserves R and the induced R adjacency is unchanged by the realignment, so H_R commutes with its R six-cycle. The four listed six-cycles have l and k as distinct S eigenlines, with S l=-l and S k=k. Thus H_R cannot couple r to r', contrary to epsilon nonzero. The final rank-four geometry is impossible.

## 6. Audit and outcome

The rational skew alternative used only the irreducible W quadratic proved from actual tiny-deleted cycles and original leaf/shore actions, not a guessed spectral gap. Its rational invariant range argument excludes a lone rank-two rotation even if the main spectrum has coincidences; allowed skew comes only from unseen simple invisible roots. The rank-six saturation contains all K_ext and therefore justifies each separate cycle/parity constraint. The rank-two argument does not assume saturation with q_2: the symmetric residual implies the equal-dimension positive/negative splitting on N. The rank-four certificate counts local motions only, with every possible passive partner represented by a distinct dummy and irrelevant passive transpositions omitted; both orientations, all allowable cycle lengths and y placements are checked. The four surviving local permutations are analytically contradicted by nonzero midpoint coupling, not dismissed from their finite count.

This closes the only remaining 6e branch after zero-coupling closure, and the preceding tiny-omission theorem already closes all 5f. These are structural exclusions uniform over graph order and arbitrary unchanged exterior, not a proof of general Kelly–Ulam or a complete walk-corank-four theorem. Other signed types remain open.

Credit [Stanić signed classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas earlier low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof inaccessible), [Wang–Wen–Guo rooted cospectrality](https://arxiv.org/abs/2408.02488), [Farrugia walk-matrix corank two](https://arxiv.org/abs/2612.33579) and [Shabbir's GM-switching note](https://amessbee.github.io/reconstruct/) (author summary accessible, linked full source unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) claims distinct walk-response reconstruction, abstract accessible, full proof unavailable; this repeated-pair branch is outside advertised scope. No exact earlier coupled 6e structural exclusion found in bounded review. Self-audit only, no priority guarantee, no independent review or formal verification; retain on research.
