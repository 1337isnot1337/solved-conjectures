# Exact degree bands and cross blocks in the fourteen-site F4 core

28 December 2026. Continuing [the nonscalar F4 reduction](RANK-FOUR-F4-NONSCALAR-CORE.md) for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Necessary conditions for arbitrary equal-deck pairs in this remaining branch, not a reconstruction theorem. Self-audited only, independent review absent. We show that four full degree bands are determined by two adjacent degree pairs, and the two adjacency-unchanged cross blocks of the signed support are both complete or both empty.

## 1. Setup

Use the fourteen-site F4 core and the conclusions of the previous file. Let F_0,F_1 be the pure f and f+k classes; G_0,G_1 the pure g and h+g classes. Each is a two-site opposite-sign pair. Let X=F_0 union F_1, Z=G_0 union G_1. Let H_*=the pure h and two h±k types together, and K_*=the pure k and those same two mixed types together; each has four sites. The pure h and pure k types have size two, the two mixed types singleton. Write h_0=h-g/2, k_0=k-f/2. The invisible planes and resolvent discrepancy are

    D=f odot h_0+k_0 odot g,
    T=f odot h_0/p+k_0 odot g/q,

with p,q distinct and disjoint roots, and f,h_0,k_0,g mutually perpendicular. Each column is orthogonal to full degree indicators: the matched local degree histogram at each deletion implies D annihilates all such indicators (count each changed sign per full degree and telescope the local degree histogram), so range D=K is orthogonal to them. This elementary argument is also in the earlier nine-grid proof.

At an omission v in X, the changed paired support is Y=H_* union Z, and every actual old-to-new permutation U has precisely two non-involutory 4-cycles on these eight sites, with arbitrary involutory exterior. Its skew range N contains L=span(h_0,g), the motion plane of the symmetric conjugator Q negating h_0,g, fixing f,k_0 and K^perp. Q fixes v, and the invisible card eigenspaces are simple. Writing the survivor blocks, U=Q_0 B with B symmetric, so

    Q_0 U Q_0=U^T.

On N, U^T=-U since N is the union of the nonreal planes of two 4-cycles. Thus U maps L into the +1 eigenspace of Q_0 perpendicular to L. All these claims follow from the previous nonscalar core proof and the symmetric card commutant; no ordinary deck equality for either individual switch is presumed.

## 2. Every four-cycle mixes the H-only and Z directions

Opposite positions on a 4-cycle have negated (h_0,g) evaluations by L contained in N. The pure g pair G_0 has projective evaluation direction (-1/2,1), and G_1 direction (1/2,1), each distinct and different from H_* direction (1,0). Therefore each G_i occupies an opposite pair of positions on some 4-cycle.

If both G_i pairs occupy the same cycle, that cycle is exactly Z. Its nonreal plane is two-dimensional, the space of entries opposite-negated in both pairs. The restrictions of h_0 and g to Z are independent there because their two ratios on G_0,G_1 differ. But Ug would then be a nonzero vector supported on Z in that plane, perpendicular to both h_0 and g (since U L perpendicular to L), impossible. Thus each 4-cycle consists of one G_i opposite pair and one H_* opposite pair. The latter contains opposite signs of h on its two sites. Symmetrically, at a Z omission the two actual 4-cycles each mix a single F_i opposite pair with a K_* opposite pair.

## 3. Adjacent degree levels on each f/g pair

Let d_i be the full degree at a site i and let s_i=D_{vi} denote its changed adjacency sign at the omitted vertex. On a cycle where all four adjacency entries change, s_i is ±1 and

    d_i-d_{U i}=-(s_i+s_{U i})/2.

Indeed the old and new local degrees are respectively d_i-(1-s_i)/2 and d_{U i}-(1+s_{U i})/2. Opposite positions have opposite s signs in the cycles under consideration. Applying the displayed equation twice gives degree difference of absolute value one between opposite positions. Also the multiset of the four local degrees before and after the permutation agrees within this cycle. Cancelling the two histograms at each integer degree and telescoping forces sign balance separately within every full degree (exactly the same finite-support count argument used for D). Thus the four-cycle has precisely two adjacent full degrees, with one of each sign at each degree. In particular its two opposite pairs share that degree band and have opposite sign orientations at the lower degree.

For v in F_0 the row of D on Y is f_v(h-g): every site of H_* and G_0 changes adjacency, while G_1 does not. Hence the mixed cycle containing G_0 is a four-adjacency-change cycle. This forces G_0 to have two adjacent full degrees. At v in F_1 the D-row on Y is f_v h: it is G_1 and H_* that change adjacency, so G_1 also has two adjacent degrees. Both G pairs have one positive and one negative g sign. Since g annihilates every full degree indicator, the two degree bands must be the same and their g signs at the lower degree opposite; otherwise a signed contribution from an endpoint cannot cancel. Denote the common degrees by l_g,l_g+1 and let epsilon be the g sign on the lower-degree G_0 site. Thus the lower g sign of G_1 is -epsilon.

By exchanging f,g and h,k, both F pairs likewise have two common adjacent full degrees l_f,l_f+1, with opposite f signs at the lower degree of the two pairs. No assumption that the two bands l_f,l_g coincide is made.

## 4. H-only degrees and the unchanged blocks

The h_0 evaluation on G_0 is -g/2, on G_1 is +g/2. Their combined degree-sign contribution to h_0 is -epsilon at degree l_g and +epsilon at l_g+1, zero at all others. Since h_0 annihilates degree indicators, the H_* h signs give +epsilon at l_g and -epsilon at l_g+1, zero elsewhere.

Fix an omitted v in F_0. On the all-changing G_0 cycle, the opposite H_* pair has degrees l_g,l_g+1, and its h sign at the lower degree is epsilon, since the adjacency sign of G_0 is -f_v g and of H_* is f_v h. This pair accounts for the entire H_* signed degree imbalance just derived. The two remaining H_* sites, in the cycle with G_1, have opposite h signs and **equal** full degree d: the residual signed counts at every degree are zero, so opposite signs must occur at the same degree.

On that cycle G_1 adjacency entries to v are unchanged. Its two H_* entries change, and have equal full degree d and opposite signs, so their old local degree multiset is {d-1,d}. The actual cycle alternates H_* and G_1 (each occupies the opposite pair). It sends the two old H_* degrees to the two new G_1 local degrees. The latter have full degrees l_g,l_g+1 and unchanged binary apex adjacencies b_low,b_high. Their difference (high minus low) is 1+b_low-b_high, a nonnegative integer. For this multiset to be {d-1,d}, it must equal one. Thus b_low=b_high=b(v) and

    d=l_g+1-b(v).

This proves that each F_0 site connects to either both or neither G_1 site in each graph, since these entries do not change.

In fact the whole F_0 by G_1 block is constant. At a G_1 site z, h_0(z)=g_z/2 and f_z=0, so (Af)_z=-2h_0(z)=-g_z. The two F_1 sites contribute exactly -g_z: their discrepancies to z are f_w g_z, so their binary old adjacencies equal (1-f_w g_z)/2, and the signs there sum to zero. This leaves weighted f sum zero over the opposite-sign F_0 pair, forcing z adjacent to both or neither F_0 sites. Combine the row and column equalities to obtain one constant c_0 in {0,1} over all four entries of this block. It is unchanged in A'.

For omission v in F_1 the G_1 cycle is all-changing. Its H_* pair has the same degree band and h-sign orientation, because the lower G_1 sign is -epsilon and its D sign is f_v g; the lower H_* sign must be epsilon. The same argument on its G_0 cycle gives the constant c_1 in {0,1} on the F_1 by G_0 block and degree d'=l_g+1-c_1 for the complementary equal-degree H_* pair. The column equality follows from (Af)_z=+g_z at pure G_0 sites, with the switched F_0 pair contributing +g_z and leaving zero over F_1.

The H_* degree **multiset**, unlike a choice of pair, is fixed. The F_0 omission shows it equals {l_g,l_g+1,l_g+1-c_0,l_g+1-c_0}; the F_1 omission gives the same formula with c_1. Since l_g and l_g+1 are unequal, equality of these multisets forces c_0=c_1. Write their common value c. Thus both unchanged cross blocks F_0 x G_1 and F_1 x G_0 are complete if c=1 and empty if c=0.

All H_* full degrees are therefore in the g band: counts are 1,3 when c=0, and 3,1 when c=1. By symmetry the K_* degrees are in the f band, with the same counts (the two unchanged blocks are the very same ones). This implies the two bands intersect since the h±k vertices lie in both H_* and K_*. If those two singleton vertices have different degrees, the bands must coincide; if they have the same degree, the bands could still differ by one.

## 5. A tighter integer spectral range

The diagonal entries r_f,r_g,r_h,r_k of the midpoint on coordinate lines remain integers from the previous proof. We can sharpen r_h,r_k to the same range [-2,1] as r_f,r_g.

At either h±k site v, k_0(v)=k_v=±1 and g_v=0. The invariant plane formula gives (A g)_v=-2k_v. Since g has two positive and two negative sites, this requires exactly the two g sites of sign -k_v be neighbors (and the other two not). The two types G_0 and G_1 each contain one of each sign. Their h_0 weights on these two neighbors have opposite half-values, so the contribution of Z to A h_0 at v is zero. As f_v=0, the equation A h_0=r_h h_0-(5/2) f now says

    sum_{w in H_*} A_vw h_w = r_h h_v.

The balanced signed H_* column has two plus and two minus sites, and v is one of them. The signed neighbor bound therefore gives -2<=r_h<=1 (exclude the self contribution on the same-sign side). Similarly at either h±k site, (A f)_v=-2h_v forces checkerboard neighbors in X whose k_0 weights cancel, so -2<=r_k<=1.

Hence both monic quadratics p,q have integer coefficients of the form

    (z-r)(z-s)-5, with integers r,s in {-2,-1,0,1}.

Their discriminants belong to {20,21,24,29}; none is a square. In particular their roots are irrational, and distinct quadratics of this form cannot share a root. This strengthens the prior disjoint-root conclusion. It is merely a necessary spectral restriction, not an enumeration over graph order or unresolved finite graph search.

## 6. Audit and scope

We use the full F4 signed core classification from [Stanić](https://doi.org/10.26493/1855-3974.3666.43a) and the explicit earlier nonscalar proof. [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credits card-permutation spectral approaches; its full retained proof is not accessible and general open status is unchanged. Prior search is bounded and priority uncertain.

Audit: on N the only eigenangles are ±pi/2 so U^T=-U, and the actual symmetric card commutant identity makes UL perpendicular to L. The mixed-cycle exclusion uses only the projection plane dimensions and not any separation of two rational response sums. Within an adjacency-changing cycle the degree histogram balance is legitimate because it is an actual card permutation and stays inside the actual cycle; the signs and opposite-position degree difference explicitly account for old vs new binary adjacencies. On the cycle containing an adjacency-unchanged pair, local degrees are matched by alternating positions; the equal-degree balanced H pair comes from the full h_0 indicator identity and the first cycle's signed balance, not from a generic degree assumption. Row and column equalities on the unchanged blocks follow separately from actual degree matching and the exact invariant-plane equation, then both blocks have the same constant by the fixed four-site H_* degree multiset. Spectral diagonal range uses the forced complete checkerboard neighbor pattern at a mixed site and exact opposite half-value cancellation, not an arbitrary rounded spectrum. The residual fourteen-site nonscalar F4 branch with arbitrary exterior remains open. No independent review/formal verification. Keep on research.
