# Entire 5h reconstructed by the residual resolvent of its common extension

31 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The [scalar closure](RANK-FOUR-F5-5H-SCALAR-CLOSURE.md), [decoupling and size reduction](RANK-FOUR-F5-5H-DECOUPLING-AND-REDUCTION.md), and [common extension](RANK-FOUR-F5-5H-COMMON-EXTENSION-GROUP.md) leave only F=C=G=4 with disjoint invisible quadratics. The last branch is impossible by a common residual resolvent symmetry and the deletion formula: two original leaf sites must have equal full walk responses despite their proven distinctness. Arbitrary graph order and unchanged exterior. Therefore the entire proper five-type F5:23567 (5h) reconstructs, and six of eight proper five-type cores are now closed. General corank-four and unrestricted reconstruction remain open. Self-audited written proof, no independent review/formal verification or priority claim.

## 1. Common extension spectral and block notation

Use all established hypotheses of the preceding common-extension proof. The extended simple adjacencies are L,L', with old graphs A=L-o and A'=L'-o and common twelve old active sites X,J,Z (four each), plus four additional collar sites T containing o. The original h vector is σ(u_k-u_g) on J union Z, σ in {±1}. The full extended p-space is precisely

    P=span(f, u_k, u_g, s_T),

and the q-space is precisely

    Q=span(u_f,k,g,t).

These are common perpendicular invariant spaces of both extensions, each four-dimensional, lying in the full invisible space. The four p lines and the four q lines are supported, in the order shown, respectively on X,J,Z,T. Each vector is balanced signed and squared norm four. On each block the p and q sign columns are perpendicular. Write p_i,q_i for the two columns on block i, c_i=1_i for its constant column and w_i=p_i*q_i for the componentwise product. Thus (c_i,p_i,q_i,w_i) is an orthogonal Walsh basis of that four-site coordinate space, all squared norms four.

Put W=(P plus Q)^perp on the full extended graph. Both extensions preserve W and have the same restriction there, because their adjacency difference D=f odot h+k odot g is supported in P plus Q. For the full resolvent R(z)=(zI-L)^(-1), let R_W(z) be its W-restriction extended by zero on P plus Q. This is symmetric and is also the corresponding residual resolvent of L'. Similarly write R_P,R_Q for the two lifted restrictions; R=R_P+R_Q+R_W.

For every arm omission v in J and w in Z, actual extension isomorphisms P_v,P_w conjugate L to L', preserve the common p- and q-spaces by disjoint spectra and preservation of the invisible space, and hence preserve W. Since L=L' on W, these permutations commute with R_W as a full operator, even though they need not commute with the full R. We use only this residual symmetry.

## 2. The crucial vanished residual entries

Recall from the common-extension proof the actual signed actions. For v in J:

    P_v f=h_v u_g,   P_v u_f=-k_v g,
    P_v s_T=h_v u_k, P_v t=k_v k.

For w in Z:

    P_w f=h_w u_k,   P_w u_f=-g_w k,
    P_w s_T=-h_w u_g, P_w t=g_w g.

Multiplication of signed columns is equivariant for a permutation. The corresponding product-sign actions are therefore

    P_v w_X=-h_v k_v w_Z,    P_v w_T=+h_v k_v w_J,
    P_w w_X=-h_w g_w w_J,    P_w w_T=-h_w g_w w_Z.

In particular, commutation of the symmetric residual resolvent with P_v gives

    w_X^T R_W w_T = -w_Z^T R_W w_J,

whereas commutation with P_w gives

    w_X^T R_W w_T = +w_J^T R_W w_Z.

The two right-hand matrix elements are equal before their signs because R_W is symmetric. Therefore

    w_X^T R_W w_T=0.

There is also an actual block-kernel automorphism A_(-1,+1) of L from the preceding proof, acting by the negative sign on all p_i and the positive sign on all q_i. It preserves each block, so fixes all c_i, and negates all w_i. It preserves W and commutes with R_W. Thus for every pair of blocks i,j,

    c_i^T R_W w_j = w_i^T R_W c_j=0.

These two vanishing statements hold as exact rational identities, including any contribution from the unrestricted exterior. They do not require incidence columns outside the collar to be identical.

## 3. Equal original leaf responses, contradiction

Write o for the added site in T. Take two sites x,x' on X at the same full-degree contrast u_f(x)=u_f(x'). These are distinct because the contrast has two sites of each sign. Their f signs are opposite (the orthogonal balanced Walsh columns give each pair of f/u_f signs exactly once).

For any collar site i, its coordinate unit vector expands on its own block as

    e_i=(c_i + p_i(i) p_i + q_i(i) q_i + w_i(i) w_i)/4,

where on the right the subscripted columns denote its entire block, and p_i(i),q_i(i),w_i(i) are its ±1 signed entries. Apply this to x and o. Orthogonality and invariance of P,Q,W mean only like-space terms survive in e_x^T R e_o.

The p-space term between f and s_T is zero: the original lifted plane span(f,h) is invariant for L, so R f belongs to that plane, and s_T is supported on T disjoint from f,h. The q-space term is a fixed rational coefficient times u_f(x)t(o); it depends on x only through u_f(x). In W the c_X–w_T and w_X–c_T terms vanish by the block-kernel symmetry in section 2, the w_X–w_T term vanishes by the opposite signs of the two arm isomorphisms, and the remaining c_X–c_T term is independent of the site x. Consequently

    R_(x,o)(z)=R_(x',o)(z).

The two extended full ones-responses also agree. Indeed R(z) ones is fixed by the four-element block-kernel automorphism group of L, whose action on X is transitive (independent signs on f,u_f). Thus lambda_L(x)=lambda_L(x').

Now remove o. The principal-deletion inverse identity, summing over all surviving sites, gives

    lambda_A(x)=lambda_L(x) - R_(x,o) lambda_L(o)/R_(o,o).

The denominator is a nonzero rational function, with leading coefficient 1/z at infinity. The equalities above imply lambda_A(x)=lambda_A(x'). This is impossible: equality of original full walk responses is equivalent to e_x-e_x' in the original K=span(f,h,k,g); a nonzero K component on the leaf X is a multiple of f and hence nonzero on all four X sites. No such two-site difference is possible.

This contradiction excludes the last 5h configuration. Every earlier 5h branch has already been reconstructed or excluded; the full five-type core is therefore reconstructed.

## 4. Audit and attribution

The closing step uses actual P_v,P_w isomorphisms from the common extension, but only on their common complement resolvent; it does not promote a compressed card matching to an isomorphism. Product sign columns transform equivariantly under actual permutations, and the opposite signs in the two arm identities were explicitly checked. The zero cross term for p follows from old plane invariance (not a claim that the whole p-space is diagonal); the Q term is retained and is constant precisely on the chosen degree-contrast pair. Mixed residual c-w terms vanish via an actual automorphism, with no assumptions on the residual spectrum. The principal-deletion identity uses the full extended resolvent and full ones column; it is valid for arbitrary exterior. Thus the contradiction is about full responses rather than only degrees or diagonal spectral data.

The five-type core coordinates and signed classification are from [Stanić, Theorem 4.3 and Figure 1](https://amc-journal.eu/index.php/amc/article/download/3666/2272). The earlier [ProofAtlas low-corank approach](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) is credited, retained proof inaccessible. Renewed Dec 31 direct primary-source check found [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), a proposed distinct-full-response theorem with manuscript unavailable here, so the remaining branch potentially overlaps; the earlier tiny-arm cases do not require distinct responses. No validity or priority conclusion. This closes 5h only under stated corank/rank/core hypotheses. Other small connected/disconnected cores and rank-two corank-four discrepancy remain, as does unrestricted Kelly–Ulam. Keep on research pending consolidated independent review.
