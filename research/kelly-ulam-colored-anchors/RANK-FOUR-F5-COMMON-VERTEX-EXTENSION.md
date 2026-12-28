# A common one-vertex extension for the two mixed F5 deletion arms

28 December 2026. Partial structural theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This is the residual four-site leaf branch of the maximal signed F5 classification, under the additional hypothesis that both mixed deletion arms have mixed rather than pure four-cycle restrictions. The two putative deck mates admit an explicit common binary neighborhood extension. Four aligned deletions of either extended graph give the other original graph, the extensions are isomorphic with an explicit automorphism subgroup of order four or eight, and their all-ones walk corank is at least ten. This is not a proof that this branch is impossible, nor a resolution of Kelly–Ulam.

## 1. Setup

Use [arm synchronization](RANK-FOUR-F5-ARM-SYNCHRONIZATION.md) and the preceding F5 reductions. Write A and A' for the aligned adjacency matrices on V, K for their common four-dimensional invisible space, and

    D=A'-A=f odot h+k odot g,
    T=(zI-A')^(-1)-(zI-A)^(-1)=f odot h/p+k odot g/q.

The four orthogonal signed columns span K. Supports X=supp f, Z=supp g, J=supp k are pairwise disjoint, each size four; H=supp h consists of the four mixed singletons h±g,h±k and two or four pure h sites. Let S denote the four mixed singleton sites. Pure g and pure k each have two sites. Each of f,g,k is balanced; each has one sign of each kind at the two adjacent full degrees. Let u_f,u_g,u_k be the degree contrasts, -1 on the lower pair and +1 on the higher pair, zero elsewhere.

Both arms mixed implies that these three degree bands coincide and r_g=r_k=r, so q=(z-r)^2-4. In particular

    A g=r g-2k, A k=r k-2g,
    A' g=r g+2k, A' k=r k+2g.

The earlier lemma guarantees an actual old-to-new card permutation U=U_v at each v in S, not merely an orthogonal similarity. If v in h±k, U permutes X union Z by two mixed four-cycles, exchanges X,Z, and is an involution on its complementary survivor set. With the column convention (Uw)_{Ui}=w_i,

    U g=k_v u_f, U f=h_v u_g,
    U^T g=-U g, U^T f=-U f.

The same statements with k and g interchanged hold for v in h±g. All vectors and matrices in a card calculation are restricted to V minus v, then extended by zero at v when explicitly used as full vectors.

## 2. A single signed three-site column

Take v in h±k. Define the full vector c_v by zero at v and

    c_v=k_v U_v (k restricted to V minus v).

The column g vanishes at v, so restricting the eigenline coupling A g=r g-2k to the card introduces no deleted-row term. Applying the genuine card isomorphism to it gives

    A'_v (k_v u_f)=r k_v u_f-2 U_v(k restricted to V minus v).

Moreover (A' u_f)_v=0: the row at v on X is (1+h_v f)/2, and u_f is orthogonal to both the constant column on X and f. Thus as full vectors

    A' u_f=r u_f-2 c_v.

It follows that c_v is independent of the chosen omission. At v in h±g the same calculation, now using A k=r k-2g and U_v k=g_v u_f, gives the very same column c. Therefore for each of the four deletions,

    c=k_v U_v k_{-v}  (v in h±k),
    c=g_v U_v g_{-v}  (v in h±g),

with the omitted coordinate zero. Here c has exactly three nonzero entries, two -1 and one +1: the deleted signed column was a balanced four-site column of norm squared four and the omitted sign is ±1. Its support is outside X union Z by the first arm and outside X union J by the second, because the actual permutation preserves the respective changed eight-site set and its complement. Hence C=supp c is disjoint from X,Z,J and from S.

Since u_f is perpendicular to all of K (its dot product with f is zero, the others have disjoint supports), the common invariant main space contains u_f and A' u_f, and thus c as well. In particular D u_f=D c=0, so A u_f=A' u_f=r u_f-2c. These are full identities.

There is at least one genuine exterior site in C, meaning a site where all f,h,k,g vanish. Indeed choose v in h±k and its other mixed k site w. In A the row of w on X is (1-h_w f)/2, and on Z is (1-k_w g)/2. On Y=X union Z these are a piecewise constant part and a combination of f,g. Because U exchanges X,Z and its images of f,g are perpendicular to f,g, the permuted row has zero dot products with both f,g. Apply card equality at x=U_v w, outside Y. The identities A' f=r_f f+2h and A' g=r g+2k show h_x=k_x=0, while f_x=g_x=0 by x outside Y. Finally c_x=k_v k_w is nonzero. This argument does not require U to fix any exterior vertex.

## 3. The binary neighborhood and the four extension-card isomorphisms

Define the full column

    b=r c-2u_f-A' c=r c-2u_f-A c.

At v in h±k let a_v be the old adjacency column at v restricted to its survivors, and a'_v the new one. The restricted identity for k is

    A_v k_{-v}=r k_{-v}-2g-k_v a_v.

Multiplication by k_v U_v and the equation U_v g=k_v u_f give

    A'_v c_{-v}=r c_{-v}-2u_f-U_v a_v.

Since c_v=0, this proves b_{-v}=U_v a_v. Equally, using A'_v k_{-v}=r k_{-v}+2g-k_v a'_v, the inverse card permutation, U_v^T k_{-v}=U_v k_{-v} on the involutory collar and U_v^T g=-k_v u_f, gives b_{-v}=U_v^T a'_v. The same derivation holds for the other arm with k,g exchanged.

Thus b_{-v} is binary for every v in S. Using even two distinct v shows b is binary at every coordinate. The same b works for A and A', and b belongs to K-perpendicular by its defining identity. On each of X,Z,J it equals the indicator of the lower-degree pair. For Z this follows from b_{-v}=U_v a_v and the old checkerboard row on X, which becomes (1-u_g)/2 on Z. For J use the other arm. On X use b_x=-2(u_f)_x-(Ac)_x and c's signs: Ac is between -2 and 1 at each x, so binary b forces Ac=-2 on the higher pair, Ac=1 on the lower pair. In particular the two negative sites of c are adjacent to both high f sites and neither low f site, while its positive site is adjacent to both low f sites and neither high f site.

Adjoin a single vertex o with common adjacency column b and zero diagonal. Denote the two extended simple graphs by E and E'. Removing o recovers A and A' respectively. For v in S, extend the old-to-new card permutation U_v to a map from V onto (V minus v) union {o}, by sending v to o. It gives an isomorphism from A to E'-v, since its remaining edges use the actual card isomorphism and its incident column becomes b_{-v}=U_v a_v. The inverse card permutation, with v again sent to o, gives A' isomorphic to E-v using b_{-v}=U_v^T a'_v. We have four such deletions in each extension:

    E-o=A,   E-v isomorphic to A' for v in S;
    E'-o=A', E'-v isomorphic to A for v in S.

This is not a claim of equality of the whole decks of E,E'.

## 4. Two new invisible eigenlines and the stronger corank bound

The lifted original K (zero at o) remains a four-dimensional invisible invariant subspace of both E and E', since b is orthogonal to K. Define t=c+e_o and lift u_f by zero at o. These two columns are balanced, perpendicular, squared norm four each, and perpendicular to lifted K.

First c^T A c=2r: apply a mixed card isomorphism to the three-site signed column k_{-v}. In the original full graph k^T A k=4r, while the deleted incident quadratic contribution equals 2 k_v(Ak)_v=2r (zero diagonal); the corresponding old vs new quadratic form on C agrees since D c=0. Consequently b^T c=3r-2r=r. Also b^T u_f=-2 since b selects the two lower f sites. Direct multiplication by the extended adjacency matrices now gives in either extension

    E u_f=r u_f-2t,
    E t=r t-2u_f,

and the same with E'. Thus the added plane is invariant and invisible, with eigenvalues r±2. Together with K this supplies a six-dimensional invisible invariant subspace K0.

In fact the ordinary walk corank of each extension is at least ten. The four deleted cards at v in S have the same adjacency characteristic polynomial and all-ones coronal as the card at o: they are respectively A and A' (in either order), which have equal full characteristic polynomial and coronal by the original aligned-deck hypothesis. For any symmetric adjacency matrix M, the Schur complement identity

    lambda_i(z)^2 = ((zI-M)^(-1))_ii (coronal(M)-coronal(M-i)),
    ((zI-M)^(-1))_ii = charpoly(M-i)/charpoly(M)

gives equality of its full all-ones response at any vertices with both equal deleted polynomials and equal deleted coronals. The rational square root is determined by leading term 1/z. Expanding at infinity shows e_v-e_o is perpendicular to every all-ones walk column of the extension for each v in S.

The span L of these differences has dimension four and meets K0 trivially. To see this, a vector supported on S union {o} belonging to K0 can be expressed as a linear combination of f,h,k,g,u_f,t. On X, independence of f and u_f gives zero coefficients for both. At the pure k and pure g sites, where c vanishes and h is zero, the coefficients of k,g vanish. At the exterior site of C proved in section 2, the only remaining possibly nonzero column is t, so its coefficient is zero. Finally at a pure h site the h coefficient vanishes. All columns therefore have zero coefficients. The four-dimensional L is in the invisible complement and independent of the six-dimensional K0, proving the corank bound. It need not itself be invariant.

## 5. The extensions actually are isomorphic, with a small explicit automorphism group

The construction yields more than four corresponding cards. For v in S, define P_v on V union {o} by swapping v and o and acting as U_v on the remaining sites. This is an isomorphism E to E'. On the old survivors it is the actual card isomorphism. At the old vertex v, now mapped to o, the column is correct by U_v a_v=b_{-v}. At the old vertex o, now mapped to v, its permuted column is U_v b_{-v}=U_v² a_v. On the changed eight-site set Y, the square U_v² preserves each support and negates its signed column (f and g, or f and k). The old v row there is the piecewise checkerboard (1-h_v f)/2 and (1-k_v g)/2 in the k arm. The square therefore gives exactly the new v row. Outside Y the square is the identity, and the old/new v rows are unchanged. The edge vo is preserved. This proves full permutation equality P_v E P_v^T=E'.

Write T_0=C union {o}; this has four sites and is disjoint from X,Z,J. In the k arm P_v exchanges X with Z and J with T_0, by P_v k=k_v t and P_v t=k_v k. The latter equation follows from the involutory survivor collar and the swap of v,o. In the g arm it exchanges X with J and Z with T_0. Consequently every product P_v^{-1}P_w is an automorphism of E and preserves the two eight-site unions X union T_0 and Z union J. Let G_0 be the group generated by these products.

The original two putative deck mates have distinct full walk responses at every pair of vertices, by the residual F5 hypotheses. Each is therefore asymmetric: an automorphism fixes every ordinary walk column and must fix every vertex. In particular the stabilizer of o in G_0 is trivial (its deleted card is A), as is the stabilizer of any v in S (its deleted card is A'). The orbit of o lies in X union T_0, so the group has order at most eight. There is a site x in X with E-x isomorphic to A: take a k-arm omission v and any g-arm omission w; P_v^{-1}P_w sends o to P_v^{-1}w in X. In fact both mixed g sites give two distinct such x. Thus the automorphism stabilizer at these x is trivial as well.

Within the k arm use v_+,v_- for its h+k,h-k omissions. Define a=P_{v_+}^{-1}P_{v_-}. It preserves all four blocks. On X the exact equations P_v f=h_v u_g and P_v u_f=-k_v g imply

    a f=(h_{v_-}/h_{v_+}) f,
    a u_f=(k_{v_-}/k_{v_+}) u_f.

The second equation uses the genuine mixed four-cycles with U_v²=-I on f,g. Since k_{v_+}=h_{v_+} and k_{v_-}=-h_{v_-}, these two signs are opposite. The four sign pairs (f_x,(u_f)_x) are distinct, so a is a nontrivial involution on X. Its square fixes the A-card sites just identified on X and hence is the identity globally.

In the g arm define a' by the same ordered product of its h+g,h-g omissions. Sign synchronization from the previous theorem says that the two h-sign ratios for the two arms coincide. Thus a' induces precisely the same permutation on X as a. Then a^{-1}a' fixes an A-card site in X, so a'=a throughout the extension. This is an exact identification of two full automorphisms, including their arbitrary collars.

A cross-arm product exchanges X with T_0 and Z with J; all same-arm products preserve the individual blocks. The induced block-action group of G_0 therefore has order two. Its kernel contains the nontrivial involution a. Hence the group order is divisible by four, and at most eight; it is exactly four or eight. It is generated by a and any cross-arm product between the corresponding first omissions, since the other two P_v differ by the common a. The orbit of o consists entirely of A-cards and has size |G_0|, while the orbit of any v in S consists entirely of A'-cards and also has size |G_0|. All four mixed singleton sites lie in the latter orbit, because P_w^{-1}P_v maps v to w. When |G_0|=8 the two orbits fill the respective eight-site block unions; when |G_0|=4 the latter orbit is exactly S. This conclusion does not assert that G_0 is the full automorphism group.

In particular, if the two original graphs are not isomorphic, they arise as genuinely different one-vertex cards of one common extension, with equal full decks, and each occurs at at least four deletion sites. The construction and group bound are conditional on both arms being mixed. They impose precise restrictions on the next possible structural reduction without resolving the branch.

## 6. Audit and open boundary

The derivation uses actual permutations with involutory collars, the proved degree contrast identities, and the common invariant main space; it does not equate walk-matrix equality with deck equality. The inverse map in section 3 uses U^T=U only on the complement of the eight changed sites and U^T=-U on the two-dimensional movement plane inside it. All transferred vectors which vanish at the omitted site have been extended by zero only when the full product at that site was checked. The corank-ten conclusion is for the auxiliary extensions, not the original graphs. Neither the existence of such extensions, their automorphism group, nor their corank alone contradicts the original corank four assumption.

Prior sources: [Stanić 2026, Theorem 4.3 and Figure 1](https://doi.org/10.26493/1855-3974.3666.43a) supplies the signed rank-four classification. [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) records related spectral-frame methods, including audit-sensitive low-corank work. The full legacy proof is unavailable. Current primary-source checks did not locate an accepted general Kelly–Ulam resolution or an exact published form of this extension lemma. Priority is uncertain. The remaining F5 cases, including pure/mixed combinations, and universal reconstruction remain open. This is a self-audited research checkpoint, with no independent review or formal verification.
