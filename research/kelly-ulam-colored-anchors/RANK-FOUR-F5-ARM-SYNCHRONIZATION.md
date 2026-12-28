# Synchronization of the two mixed deletion arms in the remaining maximal F5 core

28 December 2026. Partial structural theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Following [the F5 sparse-leaf exclusion](RANK-FOUR-F5-SPARSE-LEAF-EXCLUSION.md), treat the remaining four-site leaf branch, arbitrary exterior. We show that within each mixed deletion arm, either both actual restrictions are pure four-cycles on the two supports or both mix the supports; in either situation the two h-sign pairs at the four mixed singleton sites are synchronized. There are exact additional restrictions on the unchanged blocks and the integer invisible-plane diagonal values. This is still partial, not a completed F5 or Kelly–Ulam theorem. Self-audited; no independent review, formal verification or priority claim.

## 1. Remaining core and degree pairs

The residual F5 structure has signed pairwise perpendicular columns f,h,k,g, row types g,k,h-k,h-g,h,h+g,h+k,f, and

    D=f odot h+k odot g,
    T=f odot h/p+k odot g/q,   p!=q.

Each of f,k,g has support size four, f on the single leaf type, k,g on disjoint three-type supports (pure pair of size two, two mixed singletons). The h support size is six or eight (six if a shared invisible spectral root). There are no repeated full walk responses. The planes span(f,h), span(k,g) are invariant and the midpoint acts by scalars r_f,r_h,r_k,r_g on their four orthogonal coordinate lines, since each plane has a sign-reflection switch. In particular

    A f=r_f f-2h,   A g=r_g g-2k,   A k=r_k k-2g.

For the first arm, let X=supp f,Z=supp g and omit one vertex v in h+k or h-k. Such a v has h_v,k_v nonzero and f_v=g_v=0. As proved in the [active-core bound](RANK-FOUR-F5-ACTIVE-CORE-BOUND.md), its invisible card eigenspaces are simple and the orthogonal reflection Q negating span(f,g) conjugates A to A' while fixing e_v. Its rank of motion is two. The paired-fingerprint changed set is exactly Y=X union Z, eight sites. An actual old-to-new card permutation U has two 4-cycles covering Y and no other non-involutory cycles. Its skew range N contains L=span(f,g) by rank saturation, since the reflection and its symmetric residual card commutant give rank skew at most four. Writing U=Q_0 B on survivors, B is symmetric and

    Q_0 U Q_0=U^T.

On N, U^T=-U, hence U L is perpendicular to L. In particular opposite positions on each four-cycle have opposite two-coordinate evaluations (f_i,g_i). Thus an opposite pair consists of two sites from the same support, with opposite signs.

At this v, all eight changed pair sites have changed adjacency signs s_i=h_v f_i or k_v g_i. The full-degree transition in each actual cycle is

    d_i-d_{U i}=-(s_i+s_{U i})/2.

Opposite signs are negatives, so opposite degrees differ by one. Within each actual cycle its local degree histograms agree; signed count telescoping gives sign balance at each full degree, so the two opposite pairs have the same adjacent degree band. Furthermore f and g each annihilate every full degree indicator (they lie in range D=K). Since each support contains exactly two opposite sign pairs of distinct adjacent degrees and its degree-sign counts vanish, those two bands must agree within that support, with opposite lower-degree sign orientations. Thus each support has precisely one positive and one negative sign at each of two adjacent degrees.

Write the two opposite pairs on each support as its unique sign-opposite, different-degree matching: L+ paired with H-, and L- paired with H+. This matching is forced for every mixed deletion in the arm, independent of the actual permutations. The two actual four-cycles are either one pure cycle on X and one on Z, or two mixed cycles each alternating between a pair on X and a pair on Z. In the latter case the degree bands of the two supports coincide. The identical result holds for the second arm (omit at h±g, replace Z by supp k).

## 2. A pure restriction forces same h signs on both singleton pairs

For the first arm the induced adjacency matrices A[Y],A'[Y] and their aligned labels are independent of the omitted vertex in h±k. They differ only between X and the two mixed g sites m_+,m_- of types h+g,h-g (both singleton); the two pure g sites have unchanged adjacencies to X. Denote the restriction of h to Y by h_Y, supported just on m_+,m_-. On Y,

    A[Y] f=r_f f-2h_Y,
    A[Y] g=r_g g.

Here and below f,g in such induced equations denote their restrictions to Y.

Suppose some actual restriction U is pure (one four-cycle on X, one on Z). We prove that m_+,m_- must be opposite in its Z cycle. The card commutant B=Q_0 U preserves Y, as does U and the reflection supported on Y; hence its survivor restriction B_Y is a symmetric orthogonal commuting symmetry of A[Y]. Since U L perpendicular to L, B_Y f=U f and B_Y g=U g, and B_Y exchanges these vectors in their respective pairs (B_Y²=I). We have

    <A[Y] f,U g>=<B_Y f,A[Y] B_Y(U g)>
               =<U f,A[Y] g>=0.

Using A[Y] f=r_f f-2h_Y and f perpendicular U g gives <h_Y,U g>=0.

On the pure Z 4-cycle the opposite g signs negate. For a sequence (a,b,-a,-b) of signs around that cycle, the ratios (U g)_i/g_i on opposite positions are equal, and the ratios on adjacent positions are opposite, as a,b in {±1}. But h_i/g_i is +1 at m_+ and -1 at m_-. Thus the zero inner product is exactly equality of those two ratios, forcing m_+,m_- opposite. Since their g signs are opposite and their h/g ratios opposite, their h signs are the same, say H=±1.

Any mixed restriction U in this same arm is now impossible. The forced opposite matching on Z is unique, so the two mixed sites would be opposite in a mixed four-cycle and U would exchange them with an opposite-signed pair from X. In A the two mixed sites then have identical adjacency to that X pair (A_{x,m}=(1-H f_x)/2 on both m). After U their images would be two opposite f signs with identical A' adjacency to the mixed-site pair, which contradicts A'_{x,m}=(1+H f_x)/2. This is the same row-constant versus column-constant obstruction used in the F4 closure, independent of the unchanged exterior. Therefore if one omission in the first arm has a pure restriction, all actual restrictions for both its omissions must be pure.

In a pure restriction the Z 4-cycle exchanges the opposite pair of mixed sites with the opposite pair of pure g sites. The two mixed columns of A from X are identical, namely b=(1-H f)/2 on X. Therefore under U their images are both pure columns of A' from X, each equal to U_X b. Those pure columns are unchanged in A'. This fixes the direction of U_X: the two allowed pure X 4-cycles (with its fixed opposite pairs) are inverses, and U_X² f=-f, so the two possible images U_X b and U_X^{-1} b are complementary, not equal. But local degree matching on the pure X cycle selects the unique direction when h_v=+ and the inverse when h_v=- (the four-site degree transition of the earlier sparse-leaf proof). Hence the omitted h signs for the two h±k vertices must be equal. The pure possibility in either arm consequently forces both of the mixed h-sign pairs (on h±k and h±g respectively) to be equal within themselves.

## 3. The mixed restriction case and forced unchanged edges

If neither omission in the first arm admits a pure restriction, both available restrictions have two mixed cycles. The two g mixed sites must belong to different opposite pairs: if opposite, their g signs are opposite, h signs equal, and the identical adjacency obstruction of section 2 prohibits that mixed permutation. Thus each Z opposite pair consists of one mixed site m of a type h+g or h-g and one pure site z. The f/g degree bands coincide because every cycle mixes them.

At the two omitted mixed k sites, write the signs (h_v,k_v) as (s,s) at h+k and (t,-t) at h-k. In any mixed cycle, the lower-degree changed adjacency signs of its two opposite pairs have to be opposite, by the signed local degree histogram balance. If a is the f sign at the lower position of its X pair and b is the g sign at the lower position of its Z pair, for omission v this says h_v a=-k_v b. Thus each fixed Z pair is assigned to the X pair with a=-b for the h+k omission and to the one with a=b for the h-k omission. In particular the pair assignments are exchanged between the two omitted vertices. This uses the actual within-cycle full-degree relation, not a separation of multiple rational response sums.

Fix a Z pair {m,z} assigned to an X pair {x,y}, where f_x=+1,f_y=-1. Write H_m=h_m. The old mixed edges are A(m,x)=(1-H_m)/2, A(m,y)=(1+H_m)/2, and the new ones their complements. Pure z-to-X edges are unchanged. For a mixed cycle U=(x,m,y,z), equality of old and new adjacencies gives

    A(z,x)=A'(x,m)=(1+H_m)/2,
    A(z,y)=A'(x,z)=A(z,x).

For the reverse U=(x,z,y,m), it gives

    A(z,y)=A'(y,m)=(1-H_m)/2,
    A(z,x)=A'(y,z)=A(z,y).

Thus z is adjacent to both or neither of its assigned opposite X pair, with the constant depending on the direction. Since the two omissions use exchanged assignments, each pure g vertex z has constant adjacency on each of the two X opposite pairs, in the fixed full graph.

We compute these constants. Let ell=+1 at the lower and -1 at the upper degree of its Z pair, so g_m=b ell. Put r=h_m/g_m=±1 according as type h+g or h-g. For h_v=u=±1, local degree matching on a mixed four-cycle sends the f+ site x to the lower g degree when u=-1 and to the upper when u=+1. To see this directly, its changed sign is u, and its opposite f pair signed at the lower degree is ua; the unique four-cycle from the degree table sends f lower to g lower if ua=-1, otherwise to g upper, and reverses that rule for f upper. Since f+ is lower if a=+1, upper if a=-1, its target's degree orientation is always -u.

Therefore U x=m exactly when ell=-u. From the two orientation formulas above, if b_z is the constant binary adjacency of z to its assigned X pair,

    2 b_z-1 = -u ell H_m = -u r b.

The two Z pairs have opposite b (lower g signs) and opposite r (the singleton types h±g). Consequently rb is the same for both pairs. For the h+k omission (u=s), the two assigned constants are equal to a single bit c_s with 2c_s-1=-s rb; for the h-k omission likewise c_t with 2c_t-1=-t rb. Because the assignments exchange, at a fixed X pair its two pure g neighbors accordingly have constants c_s and c_t, in some order.

Now at any X vertex x, the invariant-plane equation A g=r_g g-2k gives (A g)_x=0 since g_x=k_x=0. Write the two mixed g signs as g_1,g_2; their pure partners have respective signs -g_1,-g_2. The contribution from the two mixed g sites to (A g)_x is

    sum_m g_m (1-f_x h_m)/2 = (g_1+g_2)/2,

as sum_m g_m h_m=+1-1=0. The pure sites contribute -b_1 g_1-b_2 g_2, where b_1,b_2 are c_s,c_t in some order. Thus

    (g_1+g_2)/2=b_1 g_1+b_2 g_2.

If s=t, then c_s=c_t is binary, and this identity forces g_1+g_2=0. The two h/g ratios are opposite, so the corresponding two mixed h signs are equal. If s=-t, then c_s=1-c_t, and the identity forces g_1-g_2=0 (regardless of which z has which constant). The mixed h signs are then opposite. We have proved the exact **sign synchronization**

    h(h+k)=h(h-k)   iff   h(h+g)=h(h-g).

This is also true in the pure possibility of section 2. No degree selections at the pure h sites were assumed.

By symmetry, each arm is entirely pure or entirely mixed at its two mixed-site deletions. If the common status of h-sign equality is false (opposite signs in both pairs), both arms must be mixed; all three f,k,g supports have the same adjacent degree band. If the status is true, either kind is possible at this stage; in the mixed arm all pure g-to-X pairs are constant, and since s=t in that case the entire unchanged pure-g by X block is constant. The analogous statement holds for the k arm.

## 4. Additional spectral restrictions from the induced supports

The simple eigenvalues of the midpoint on f,g,k are integers in [-2,1]: for f, (A f)_x=r_f f_x on X, a four-site signed vector with two plus and two minus and zero adjacency diagonal; use the same argument for g,k. The midpoint on h is integer at a pure h site because A h=r_h h-(||h||²/2)f and f is zero there. The two invariant polynomials are

    p=(z-r_f)(z-r_h)-|supp h|,
    q=(z-r_g)(z-r_k)-4

since f,g,k have norm squared four and h squared norm its support size.

In a pure arm, U_X is an automorphism of A[X] (the discrepancy is zero within X) and is a four-cycle with f opposite-negated. Thus its induced adjacency is circulant: all cycle edges share a binary value b, all opposite edges share a value a. The signed neighbor sum on the cycle edges vanishes, opposite gives -a f, so r_f=-a in {0,-1}. Similarly r_g in {0,-1} for this arm. The k arm yields the corresponding statement.

In a mixed arm U exchanges X and Z, with no adjacency change inside either, so A[X] and A[Z] are isomorphic by that restricted bijection. On Z the two orthogonal signed vectors g and U f are adjacency eigenvectors with eigenvalues r_g,r_f. Both are balanced, with entries ±1; perpendicularity follows from the symmetric residual commutant as above. They give four distinct sign pairs on the four sites: the counts are each one by the two balances and the zero inner product. Their entrywise product is the third orthogonal balanced ±1 vector. In the orthonormal Walsh basis consisting of the normalized ones, these two signed vectors, and their product, symmetry of A[Z] makes the first and product directions an invariant two-plane, with the two known eigenlines separate. Zero adjacency diagonal forces the coupling between ones and product to vanish: each ordinary diagonal entry has the same sum of basis diagonals divided by four plus or minus half that coupling, and both signs occur. Hence A[Z] is diagonal in the full Walsh basis. Equivalently it is the adjacency of a union of the three perfect matchings given by the three nonidentity translations of two binary coordinates, each included or excluded independently (entries depend only on the product of the two sign pairs). The two eigenvalues r_f,r_g must therefore lie in the eight exact choices, with distinct pairs

    (0,0), (-1,-1), (1,-1), (-1,1), (-2,0), (0,-2).

For example a single matching gives (1,-1),(-1,1) or (-1,-1); a double matching is the complement in K4 of a single matching, and empty/complete give (0,0),(-1,-1). No graph-order computation is involved. These restrictions also hold for (r_f,r_k) on the second mixed arm.

### Synchronization of a common degree-contrast eigenline

Let u_f be the signed degree contrast on the four f sites, -1 at the two lower-degree sites and +1 at the two upper-degree sites, zero elsewhere. Define u_g,u_k analogously. At a mixed restriction between X and Z, the local-degree transition argument from section 3 shows that each g-positive site goes under U to a high f site when k_v=+1, a low f site when k_v=-1, and its opposite g-negative partner goes to the opposite degree. Since both opposite pairs are covered, the exact permuted column is U g=k_v u_f. Similarly U f=h_v u_g. Because U gives an actual induced isomorphism between A[Z] and A'[X]=A[X], and A[Z]g=r_g g, the degree-contrast vector u_f is an eigenvector of A[X] with eigenvalue r_g. A mixed k arm yields that same fixed u_f with eigenvalue r_k. Hence if both arms are mixed, **r_g=r_k** and q=(z-r_g)^2-4 has the two distinct integer roots r_g±2.

If one arm is pure, its four-cycle U_X preserves A[X]. Both f and u_f are in its two-dimensional skew plane (opposite f signs and opposite full degrees on opposite positions), so the circulant binary adjacency from the pure-arm proof acts on both by r_f, the negative of its opposite-edge bit. If the other arm is mixed, the same u_f eigenvalue then forces r_{mixed}=r_f. If both arms pure, all r_f,r_k,r_g belong to {0,-1}. These are exact necessary restrictions even if the full graph degrees vary arbitrarily on the exterior.

## 5. Audit and open boundary

This proof does not assume that a mere orthogonal similarity is a graph isomorphism. Every degree equation and edge constraint uses a genuine matched card permutation and its forced invariant changed subset, with arbitrary involutory collar elsewhere. Pure/mixed refers to its cycles on the two four-site changed supports, not the whole original graph. The sign synchronization uses the actual binary edge values and A g=0 on f, not an invalid separation of two distinct rational response factors. Opposite pairs forced by the degree/sign conditions are unique across omissions. In the pure case the restriction of the commuting orthogonal symmetry B to the changed subset really commutes with its induced adjacency because both B and the symmetric adjacency preserve the needed block equation on that subset (B is block diagonal there); A itself need not preserve that coordinate subset. In the mixed constant calculation the sign of the local degree transition and the old/new complement on mixed edges determine each bit explicitly. The Walsh argument is only an exact structural spectral restriction on a compelled induced block.

The maximal F5 signed classification is from [Stanić, 2026, Figure 1 and Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a). [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credits spectral-frame and permutation-spectral methods; its full retained argument is unavailable. Refreshed direct primary-source checks on Dec 28 located no accepted general conjecture resolution; exact priority on this restriction uncertain. The remaining four-site F5 leaf ambiguity is not excluded yet. All work remains on research with self-audit only, no independent review or formal verification.
