# Lifting card skew intertwiners closes two six-collar cycle geometries

30 December 2026. Partial structural theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the remaining decoupled double-four 6e collar, at any g-leaf omission the actual matched card permutation has exactly one non-involutory cycle, of length five or six, containing all four k sites and at least one f site. In particular the two exact four-cycles and the exact R six-cycle are excluded. Both residuals have skew rank two at different unseen roots. The unchanged exterior and graph order are unrestricted. Self-audited, no independent review; the remaining long cycles and general conjecture are open.

## 1. A lifting principle

Keep [the six-collar leaf cycle bound](RANK-FOUR-F4-SIX-COLLAR-LEAF-CYCLE-BOUND.md) notation. The full adjacency A acts on its walk-invisible space K, spanned by four orthogonal signed vectors f,g,l,k of squared norm four, via

    A f=a f-2l, A l=alpha l-2f,
    A g=c g-2k, A k=delta k-2g.

The two invariant plane spectra are coprime and simple. On the six-site shore R, in order mixed plus, mixed minus, two pure l, two pure k,

    l=(1,1,-1,-1,0,0), k=(1,-1,0,0,1,-1).

Omit v in the g leaf. The entire unseen plane span(f,l) survives, with the same actions under old card adjacency A_v. Write q_1=Q_l Q_k and q_2=Q_f Q_k on the card for the two regular conjugators, B_i=q_i U for the orthogonal residuals, and J_i=(B_i-B_i^T)/2. Both J_i commute with A_v and kill its ones-walk space. For either J=J_i, put

    z=J f, t=J l.

Then both are perpendicular to card ones and card degree vector, and

    A_v z=a z-2t, A_v t=alpha t-2z.

Extend z,t by zero at v. Suppose z is nonzero, belongs to full K-perpendicular, and its pairing with the full adjacency column A e_v is zero. The first card identity lifts to A z=a z-2t, hence t is in full K-perpendicular by invariance. The second card identity differs from its full counterpart only in coordinate v. Its full residual A t-alpha t+2z belongs to K-perpendicular; a nonzero multiple of e_v does not, because g_v is nonzero. The residual must vanish, giving an invariant full span(z,t) in K-perpendicular, orthogonal to full ones. Every invariant subspace orthogonal to full ones belongs to K by symmetry (pair every vector with A^j ones). This contradicts z nonzero. The same argument starts with t nonzero, in K-perpendicular and perpendicular to A e_v, using the second card identity first. The lift needs only one direction of the card intertwiner and the omitted-coordinate check; it does not require the card automorphism itself to extend to the full graph.

## 2. Two exact four-cycles cannot occur

By the preceding cycle bound, if the k-containing cycle is a four-cycle, its signs are nonalternating and the other non-involutory cycle is exactly the f support. The second residual is symmetric, and saturation puts f,k in the skew range of U. In particular f belongs to the quarter-turn plane of its four-cycle and has nonalternating signs on it. On f, q_1 is identity, and U preserves this four-site block. Thus z=J_1 f is the quarter-turn of f on the f block, a balanced sign vector of length four perpendicular to f; it is nonzero and belongs to full K-perpendicular.

Recall the fixed degree contrast z_f from [the decoupled mixed-card moment argument](RANK-FOUR-F4-DECOUPLED-COPRIME-AND-PURE-SKEW.md): the four f sites have two adjacent full degree values, each twice, and z_f is the balanced sign vector distinguishing those two groups. The remaining balanced sign direction w_f is perpendicular to both f and z_f. Up to sign, any balanced sign vector on f perpendicular to f is either z_f or w_f; this is the elementary classification of the three balanced sign lines on four coordinates.

The full adjacency action in that earlier proof gives A z_f as its leaf eigenvalue times z_f plus twice its fixed exterior signed column vector. In particular A z_f has zero coordinates on the g leaf, whether the mixed motions are pure or exchanging. Consequently z_f^T A e_v=0. But z_f^T A ones=2, from its two degrees differing by one (orient z_f toward the higher degree). It cannot be card-invisible: its pairing with the card degrees is still two. The same holds with opposite signs. Since z=J_1 f is card-invisible, z is therefore ±w_f, perpendicular to the full degree vector. Its pairing with the card degrees is also zero. Subtracting the two degree pairings gives z^T A e_v=0.

Now apply section 1 starting with z. This gives a forbidden full invisible direction in K-perpendicular. The exact double-four cycle geometry is excluded. No assumptions on how the other involutions act are needed.

## 3. The exact R six-cycle cannot occur

Suppose the one long cycle C is exactly R (six sites). Since the total skew rank of U is four, all other cycles are involutions. The first conjugator q_1 preserves R and is identity outside, so B_1 is block diagonal with its skew range contained in R. A nonzero residual skew range would contain an original unseen eigenvector in span(f,l) with nonzero f component; this is impossible. Thus B_1 is symmetric.

The restriction of q_1 to R is I-(l l^T+k k^T)/2. We determine all six-cycles for which q_1 C is symmetric. This is a local six-coordinate certificate, not an enumeration of graphs or their exterior. Number the R coordinates 0 through 5 in the displayed order. In each of the four possible cycles (listed starting at 0), the vector (Q_k C-C^T Q_k) l/2 is proportional to the same vector

    t0=(1,1,1,1,-2,-2),

with nonzero scalar. The four cycles are

    (0,2,5,1,3,4), (0,3,5,1,2,4),
    (0,4,2,1,5,3), (0,4,3,1,5,2).

For reproducibility the following entire integer check generates every orientation of a six-cycle exactly once, checks the matrix symmetry by doubling the reflection, and gives four reported rows:

```js
const l=[1,1,-1,-1,0,0],k=[1,-1,0,0,1,-1];
const perms=a=>a.length===0?[[]]:a.flatMap((x,i)=>
  perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p]));
let out=[];
for(const p of perms([1,2,3,4,5])){
  const c=[0,...p],next=[];
  c.forEach((x,i)=>next[x]=c[(i+1)%6]);
  const Q=(x,y)=>2*Number(x===y)-l[x]*l[y]-k[x]*k[y];
  const K=(x,y)=>2*Number(x===y)-k[x]*k[y];
  if(c.some(x=>c.some(y=>Q(x,next[y])!==Q(y,next[x]))))continue;
  const u=[0,1,2,3,4,5].map(x=>
    c.reduce((s,y)=>s+(K(x,next[y])-K(y,next[x]))*l[y],0));
  out.push({c,u});
}
console.log(out);
```

Here the permutation matrix sends e_y to e_next[y], so the symmetry equality tests Q C. The vector u is 2(Q_k C-C^T Q_k)l, four times J_2 l on R. In the first two cycles u=2t0, and in the last two u=-2t0. A separate direct nested-loop enumeration of the same 120 ordered cycles gave the same four outputs. No numerical tolerance is involved.

The second conjugator preserves R (Q_f acts as identity there); since B_2 also preserves this block, t=J_2 l is ±t0/2 on R and zero off R. In particular it is nonzero and belongs to full K-perpendicular: t0 has zero inner product with l and k by direct evaluation, and is disjoint from f,g.

It remains to check the omitted adjacency pairing. Write d=A ones. Because l^T d=0,

    d_0+d_1=d_2+d_3.

Consequently t0^T d=2(d_0+d_1-d_4-d_5) is even. At a g vertex v, the old adjacency column on the two mixed sites 0,1 attaches to exactly one of them; the same holds on pure k sites 4,5. Indeed wherever k_i=±1, the old cross-column on g has entries (1-k_i g_j)/2 from the discrepancy g odot k, and k signs in each pair oppose. At the pure l pair 2,3 the adjacency entries to v are arbitrary binary. It follows that

    t0^T A e_v= A_{2v}+A_{3v}-1,

an integer in {-1,0,1}. But t0 is card-invisible, since it is a nonzero multiple of J_2 l. Its pairing with the card degrees is zero, so t0^T d=t0^T A e_v. The first is even, the second lies in {-1,0,1}; both must be zero. Thus t^T A e_v=0.

Use the lifting principle starting with t. It produces a forbidden full invisible direction. The exact R six-cycle is excluded, independently of the induced R adjacency or the involutions outside R.

## 4. The remaining long cycle must meet f

After sections 2 and 3, the preceding cycle bound leaves one five- or six-cycle C containing all k sites, not equal to R. Its skew rank is four and all other cycles are involutions. If either residual were symmetric, saturation would put its entire negated plane into the skew range N of U. For q_1 this requires all R sites in C, impossible because C is not R and has length at most six. For q_2 this requires all k and f sites in C, eight disjoint sites, also impossible. Thus neither residual is symmetric. By the complement bound their skew ranks are both two. These ranks must come from distinct unseen roots (the determinant-flip comparison excludes both rotating on the same two-dimensional card-invisible eigenspace).

If C does not meet f, then q_2 preserves C and its complement, because k is supported on C and f entirely outside. So B_2 is block diagonal. Its skew rank two can come from only one of the two blocks (a real skew-symmetric block has even rank). Yet its skew range must contain one original unseen eigenvector with nonzero f and l components. This vector meets the complement via f and meets C via l's nonzero entries at the two mixed sites of k. It cannot belong to one block. Contradiction.

Hence every remaining C contains one or two sites of f, in addition to all four k sites. In the five-cycle it contains precisely one f site; in the six-cycle it contains either two f sites, or one f site and one further vertex of arbitrary type. This exact reduction does not exclude those last geometries.

## 5. Audit and source limits

The lifting argument uses full K-perpendicular invariance and the nonzero omitted evaluation g_v; it does not assume that a residual skew direction invisible in a card is automatically invisible in the full graph. The omitted adjacency pairing is supplied separately by the degree contrast in section 2 and the even-integer degree moment in section 3. The exact R six-cycle certificate checks only a doubled reflection matrix on six structural sites already forced by previous arguments; the exterior remains arbitrary. All spectrum statements refer to the two unseen original simple roots, not the full main spectrum. The result concerns g-leaf omissions under the specific mixed-sign convention, not f-leaf omissions.

Credit [Stanić's signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas earlier low-corank reconstruction routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof inaccessible), [Wang–Wen–Guo rooted generalized cospectrality](https://arxiv.org/abs/2408.02488), and [Shabbir's GM-switching working note](https://amessbee.github.io/reconstruct/) (author summary accessible; linked source unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) abstract accessible, full manuscript unavailable in previous direct reads; possible overlap in distinct-response instances, no validity or priority conclusion. No exact prior lifting argument located in bounded review. General reconstruction, unequal leaves, and the remaining long-cycle six-collar cases remain open. No independent review or formal verification; retain on research.

## 6. Further exclusion: a five-cycle is impossible

In fact the remaining long cycle must have length six. If it contains only one f site x, then its other non-k site h must be adjacent to x in that cycle.

To see both conclusions, consider either a five-cycle (one f site x, no h), or a six-cycle with just one f site x and with its other extra site h not adjacent to x. From section 4, J_1 rotates on the two-dimensional card-invisible eigenspace of exactly one unseen root lambda of the f,l plane and vanishes on its other root. As f and l each have a nonzero projection onto either original unseen eigenvector, y=J_1 f is nonzero and J_1 l is a nonzero scalar multiple of y. Moreover A_v y=lambda y. By skew-symmetry y is perpendicular to f; proportionality gives l^T y=-f^T J_1 l=0.

At x, q_1 acts as identity and f_x is the only nonzero f entry on the cycle. Thus

    2(J_1 f)_x=(U f-U^T f)_x=0.
    2(J_1 l)_x=(U l+U^T l)_x.

The plus sign in the second equation uses q_1 l=-l. Proportionality forces the sum of the two neighboring l values to vanish. Under either assumed cycle geometry, both neighbors of x are k sites; they are distinct. The l values on k are either +1 (the mixed sites) or zero (pure k). Their sum can vanish only if both neighbors are exactly the two pure k sites. Their k signs oppose.

As q_1 k=-k and q_1 f=f,

    2 k^T y=-k^T(U+U^T)f.

The latter sum comes only from the two neighbors of x: U preserves the cycle, and every other f site is off it. Since the k signs of those neighbors oppose, k^T y=0. Also

    2y=(U-U^T)f+(q_1-I)U f.

The first term is supported on the cycle and vanishes at any extra site h not adjacent to x, because f has no other site on the cycle. The second is supported on R. Both are perpendicular to g: g is disjoint from R and f, and the only possible g site on the cycle would be h, where the first term vanishes. Thus y is in full K-perpendicular after extending by zero at v.

As A_v y=lambda y, the full vector A y-lambda y is supported at v. It is in full K-perpendicular and e_v is not, so it vanishes. The nonzero full eigenvector y is orthogonal to ones (card-invisible, extended by zero), hence belongs to K, contradiction.

Consequently only a six-cycle survives. It contains all four k sites and either two f sites, or one f site and one additional vertex adjacent to that f site along the cycle. This also uses no bound on the exterior or graph order. The same self-audit and source limits apply.
