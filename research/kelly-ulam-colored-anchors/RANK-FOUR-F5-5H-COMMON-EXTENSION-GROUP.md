# 5h remaining all-large case has an eight-element abelian extension group

31 December 2026. Restricted structural progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), 5h. In the [only remaining disjoint quadratic case](RANK-FOUR-F5-5H-DECOUPLING-AND-REDUCTION.md), the common one-site extension has an explicitly generated automorphism group C4 x C2, regular on each of two eight-site orbits. Its exterior acts through a cyclic quotient of order at most four, with exact binary column restrictions. The original ordinary-deck ambiguity remains unexcluded. Arbitrary exterior; written direct self-audit, no independent review or priority claim.

## 1. Apply the common one-vertex extension to all eight arm omissions

Recall X=supp f, J=supp k, Z=supp g, each size four, h=supp(J union Z) with signs. Let u_f,u_k,u_g be the balanced signed full-degree contrasts respectively on X,J,Z, taking -1 at lower and +1 at upper degree. The mixed four-cycle degree argument gives common degree bands, and h_J and h_Z are signed copies of u_k,u_g. Since h annihilates every degree indicator their orientation signs are opposite. Write

    h=σ(u_k-u_g),  σ in {1,-1}.

Here p=(z-r_f)^2-8, q=(z-r)^2-4 with disjoint roots. The two signed lines k,g have old action r k-2g and r g-2k; in the primed graph the exchange sign is +. Each J omission has an actual four-cycle-pair permutation U_v exchanging X,Z and involutory elsewhere on survivors. Likewise for Z. Every original full response is distinct: each mixed type has size two, but the four-type circuit relation excludes a K vector supported on only one type, and the pure leaf has four sites. Thus each original graph is asymmetric.

We use the incident-column and spectral-extension calculations of [the 6j common extension proof](RANK-FOUR-SIX-TYPE-F5-CLOSURE.md), sections 3–4, and [the extension lemma](RANK-FOUR-F5-COMMON-VERTEX-EXTENSION.md), sections 2–5. They require only the displayed actions, both mixed four-cycle restrictions, and matched omissions, not a pure h type. For explicitness the common signed three-site column c, zero at each active omitted v, is given by

    c=k_v U_v k_-v (v in J),      c=g_v U_v g_-v (v in Z).

Transporting the unchanged opposite arm's eigenline action, then checking its omitted coordinate via the leaf checkerboard row, gives A u_f=A' u_f=r u_f-2c. Hence c is independent of v, belongs to K-perpendicular and is supported outside X,J,Z; its two negative and one positive entries sum to -1. Put b=r c-2u_f-A c. The two directions of actual card conjugacy give b_-v=U_v a_v=U_v^T a'_v, with a_v,a'_v the old/new incidence columns at v. Thus b is binary and in K-perpendicular. On X it selects the lower-degree sites: using A c between -2 and 1 and the equation for b on X proves this directly. In particular b^T u_f=-2. Transporting k_-v (or g_-v) in the quadratic form gives c^T A c=2r, so b^T c=r. No pure h coordinate is used.

Adjoin a vertex o with common binary column b, forming extended simple adjacencies L,L'. With t=c+e_o and T=supp t disjoint from X,J,Z, the added plane satisfies in both extensions

    L u_f=r u_f-2t,    L t=r t-2u_f.

Indeed the old coordinates follow from the two defining equations for c,b, and the new coordinate from b^T u_f=-2, b^T c=r. The lifted K remains invariant because b perpendicular K. For v in either arm extend U_v by swapping v,o to a full isomorphism P_v:L→L'. It preserves the old survivor edges and the incident v/o columns by the identities for b, using that U_v² complements both checkerboard rows on the changed eight sites and is identity elsewhere. This is a full isomorphism of the extensions, not equality of their whole vertex decks.

For v in J the signed actions, with columns lifted by zero at o, are

    P_v f=h_v u_g, P_v u_g=-h_v f,
    P_v g=k_v u_f, P_v u_f=-k_v g,
    P_v k=k_v t,   P_v t=k_v k.

For w in Z interchange k,g and u_k,u_g in these formulas. The first two pairs come from the actual mixed four-cycles and their square negative on the signed lines; the third is the common-column formula and the involutory J/T collar. In particular P_v exchanges X,Z and J,T, whereas P_w exchanges X,J and Z,T.

## 2. The two eight-dimensional spectral supports

The lifted p-plane span(f,h) and the lifted/added q-planes span(k,g,u_f,t) belong to common invisible spectral spaces for L,L'. For p, commonality follows from L,L' being identical on lifted K-perpendicular and from the two invariant old planes; the p and q roots are disjoint. For either p root its full invisible eigenspace in an extension has dimension at most two, because its subspace with zero o-coordinate is exactly its one-dimensional original invisible eigenspace. Hence the common p-space has dimension at most four. By applying P_v and P_w it contains u_g,u_k; by a cross-arm automorphism P_v^-1 P_w applied to f it also contains a balanced signed four-site column supported on T. These four columns f,u_k,u_g and the T column are independent, exhausting the dimension bound. The same dimension argument at q roots is consistent with the four independent columns k,g,u_f,t already obtained. These common spectral spaces are orthogonal.

There is a canonical signed T column s_T in the p-space characterized by

    s_T=h_v P_v u_k    (v in J).

It is a sign column of norm squared four, supported on T. To see it is independent of v, use the full intertwining L' P_v f=P_v L f and h=σ(u_k-u_g). It gives

    L' u_g=r_f u_g-2σ f-2σ h_v P_v u_k.

Thus s_T is fixed by the resulting vector identity. Also L'(u_k-u_g)=r_f(u_k-u_g)+4σ f (from the original invariant h-plane), so

    L' u_k=r_f u_k+2σ f-2σ s_T.

Applying the same intertwining at a Z omission yields P_w u_g=-h_w s_T. On the unaffected complementary portion of each actual card permutation plus the v/o swap, the exchange of its surviving arm with T is involutory, so altogether

    P_v u_k=h_v s_T, P_v s_T=h_v u_k,
    P_w u_g=-h_w s_T, P_w s_T=-h_w u_g.

These identities determine the extra p-line action in the absence of a pure h site. No extension deck equivalence is presumed.

## 3. The group is exactly C4 x C2

Let G be generated by all automorphisms P_v^-1 P_w of L, with v,w in J union Z. Every such product preserves the two block unions X union T and J union Z. Stabilizer of o in G is trivial, because an automorphism fixing o induces an automorphism of A, whose full walk responses are all distinct. Thus |G|≤8. Also G is transitive on J union Z since P_v^-1 P_w sends w to v; therefore |G|≥8. Equality follows, and both eight-site unions are regular orbits. Every same-arm product preserves the four individual blocks and any cross-arm product exchanges X,T and J,Z. The block-action kernel has order four.

Choose a fixed v in J. For w varying over J, the four same-arm products P_v^-1 P_w act on f,u_f by respective signs

    ε=h_w/h_v,    η=k_w/k_v.

All four sign pairs occur because k and the degree contrast each have one of either sign at each of the two degree levels. These four products therefore exhaust the block kernel. Denote them A_(ε,η). By the signed actions above, each A_(ε,η) acts by the common sign ε on f,u_k,u_g,s_T (the four p-space block lines), and by the common sign η on u_f,k,g,t (the four q-space block lines). In particular on X the two independent sign columns distinguish its four sites. The same is true on every block: the p and q columns are balanced signed columns with zero mutual product sum, so their four ordered sign pairs are all distinct. Two automorphisms of L agreeing on the whole collar must agree everywhere, since their quotient fixes o. Consequently multiplying the sign pairs gives the group law of the kernel, isomorphic to C2 x C2.

Now fix v in J and w in Z and put B=P_v^-1 P_w, with ε=h_v h_w, η=k_v g_w. The signed actions yield

    B f=ε s_T,       B s_T=-ε f,
    B u_k=ε u_g,     B u_g=-ε u_k,
    B u_f=-η t,      B t=-η u_f,
    B k=η g,         B g=η k.

Thus B² acts by -1 on the four p block lines and +1 on the four q block lines, so B²=A_(-1,+1) and B has order four. B commutes with each kernel element on the eight lines, hence on the collar and hence globally. It generates G together with the independent kernel involution A_(+1,-1). This proves G is the abelian group C4 x C2, not just an order bound.

## 4. Exterior restrictions and one useful fixed-exterior involution

For each of the four blocks denote its balanced p and q sign columns by p_i,q_i (respectively f/u_f, u_k/k, u_g/g, s_T/t). Their componentwise product w_i=p_i*q_i is balanced, and {ones,p_i,q_i,w_i} is an orthogonal Walsh basis for that block's four coordinates. The direct sum of all eight p and q lines is invariant in both extensions. All eight lines vanish at a site outside the 16-site collar, so its adjacency row on each block is perpendicular to p_i and q_i. For a binary row this means precisely one of a constant-zero column, a constant-one column, or (ones+w_i)/2 or (ones-w_i)/2. Thus there are only four possible columns per block, independent of exterior size.

The kernel involution A_(-1,-1) flips both p_i and q_i on each block but preserves w_i. Its collar permutation therefore preserves every exterior incidence column individually. Because it is already an automorphism on the collar, the same collar permutation extended by the identity on every exterior site is also an automorphism of L (all collar edges and all unchanged exterior edges satisfy it). These two automorphisms agree on o's image, hence are identical by the trivial stabilizer of o. Thus A_(-1,-1) fixes the exterior pointwise. The induced action of G on the exterior factors through G/<A_(-1,-1)> which is cyclic of order four: in the quotient the independent kernel involution A_(+1,-1) equals A_(-1,+1)=B². Therefore the exterior action is generated by the restriction of B, of order dividing four.

The original cards A and A' correspond to different regular orbits of this explicit subgroup of the extension. This work does NOT prove the extension has no additional automorphisms, nor that any isomorphism between these two deleted graphs exists. Further actual-card constraints (especially leaf omissions) remain necessary.

## 5. Audit and scope

The common extension applies at all eight arm omissions because in this precise all-large core every such omission is mixed, with no pure arm types. Support, norm and sign of each transported column follow from actual permutation identities, not merely orthogonal similarities. The p-space dimension argument includes the new vertex restriction and uses the disjoint quadratics already proved. The exact order and relations of the group are promoted from collar action to actual automorphisms only by the verified trivial stabilizer of o. Exterior-pointwise fixation of the central involution uses the explicit binary incidence form and equality on o's image. No group orbit equality of original cards beyond those supplied by the actual extension is assumed.

Attribution: [Stanić signed-core classification](https://amc-journal.eu/index.php/amc/article/download/3666/2272), prior [ProofAtlas low-corank work](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable), and preceding common-extension proofs explicitly linked. Renewed Dec 31 source check found the same [Rutz distinct-response claim](https://aixiv.online/abs/2612.12018) with full manuscript unavailable; this distinct-response branch may overlap. No priority/validity conclusion. Retain unfinished work on research; full corank four and unrestricted Kelly–Ulam remain open.
