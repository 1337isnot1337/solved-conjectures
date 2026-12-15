# Kelly–Ulam: a linear test for paired-component orientations

**2026-12-15.** Restricted exact test within a paired-component completion family, plus ordinary examples. Written proof and self-audit only; no full conjecture resolution, independent review, formal verification, or priority claim.

## 1. Fixed template and full isomorphism code

Keep a fixed exterior E containing a recognizable vertex a, and pairwise distinguished two-vertex components U_i, each an edge. Within a slot the endpoints have the same old color. Write R_i^0 and R_i^1 for their two distinct incidence rows into E-a, in a fixed order. Require that the exterior automorphisms being considered fix a. There are no edges between slots. A completion G_x, for x in F_2^m, joins a to exactly endpoint x_i in each slot. All such graphs have the same erased a-card. The specified slot labels and the exterior must be respected by the isomorphisms in this test.

Let P be the group of automorphisms of E preserving each unordered pair of rows {R_i^0,R_i^1}. Each element has a flip bit in each slot. These bits give a homomorphism from P to the additive group of F_2^m. Its image L is a linear subspace. Two completions G_x and G_y are isomorphic exactly when z=x+y belongs to L: an exterior map has to send endpoint x_i to y_i in every slot, and any exterior map doing so extends along the U edges.

## 2. The untrimmed U-deletion deck also gives a linear code

Fix an index i. The two cards deleting within slot i match by whether the surviving endpoint is adjacent to a. Let P^(i) be the group of automorphisms of E preserving the row pairs of all other slots; there is no constraint on the pair at i. Write pi for its homomorphism of flip bits in the other slots. Write H_b for the stabilizer of the single row R_i^b in this group, for b=0,1.

- If z_i=0, both survivor cards match exactly when z off i lies in pi(H_0) intersect pi(H_1).
- If z_i=1, the two survivor cards require maps taking R_i^0 to R_i^1 and R_i^1 to R_i^0, respectively, both with exterior flips z off i. The sets of allowable flips for these transporters are equal, because the two transporters are inverse sets and inversion fixes the image in F_2^(m-1). If no transporter exists, this case is impossible. Otherwise choose one transporter g. Its image coset is pi(g)+pi(H_0), and H_1 is conjugate to H_0, so both stabilizer images coincide.

Thus the exact stratum condition is a linear subspace C_i. If the transporter is absent, C_i is the first case with coordinate i set to zero. If it exists, start with that same subgroup and add the vector with i-coordinate one and off-i coordinates pi(g); the other coset is exactly the second case. These two cases include both survivor cards and their multiplicities, not just existence of one same card. As the damaged slot is identifiable, equality of the entire U-deletion subdeck is equivalent to z lying in the intersection C_U of the C_i.

## 3. Exterior-deletion cards are additional code constraints

Consider an exterior vertex v other than a whose exterior-loss card is individually recognizable, for instance by a singleton old exterior color, and whose vertex is fixed by all template isomorphisms. Assume this card retains the slot labels and the designation of a. In E-v restrict the pair of incidence rows for every slot by erasing v. The automorphisms of E-v preserving these unordered restricted row pairs give a simultaneous flip image on the slots whose two restricted rows remain distinct. At every collapsed slot the endpoints may be freely swapped. Let L_v be the inverse image of the flip image under projection onto the noncollapsed slots. It is a linear subspace, and the two v-deletion cards match exactly when z belongs to L_v. Recognition of v prevents replacing the card by a different deletion with the same unlabelled appearance.

For any set S of usable exterior cards, with the common erased a-card and all U cards retained, the remaining exact ambiguity is

    (C_U intersect all L_v for v in S) / L.

The conditions ensure L is contained in the numerator. Equality of the numerator with L is a reconstruction certificate **within this completion family**. It is not asserted that an arbitrary graph with the same ordinary deck must lie in this family without checking the template extraction.

## 4. Two exterior cards can be jointly necessary even with all U cards

Let M be any binary r-by-m full-row-rank matrix with every column nonzero, where 1<=r<=m. Its columns will determine the orientation syndromes. For each slot i take r independent triples of markers, with a separate exterior color for each triple. An endpoint b of the slot is joined to the marker numbered b in every triple of that slot. For each i choose an invertible r-by-r binary matrix T_i sending the all-ones column to the i-th column of M. This exists by extending each of two nonzero vectors to a basis.

Use the following exterior, generalizing the [sign-coupled construction](RESIDUAL-FRAGMENT-FOLDING.md). Let s range over **all** tuples of independently chosen permutations of the marker triples. For every s add a center q_s and the colored connectors recording each permutation entry. As before, the center-to-marker paths have distinct connector colors for each triple and input index. Add individually colored selector vertices v_1,...,v_r. To define their edges, take the vector sig_i(s) of r signs at slot i (even zero, odd one), and define the syndrome of a center as

    synd(s) = sum_i T_i sig_i(s).

Join v_l exactly to centers having syndrome coordinate l equal to zero. Apart from these incidences and the connected or disconnected fixed anchor graph A containing a, no additional edges are needed.

Any exterior map permutes each marker triple independently and acts on centers by left composition. A tuple of marker permutations tau translates syndromes by synd(tau), by multiplicativity of permutations' signs. Because every selector color is unique and every syndrome is represented, preserving its edges requires the corresponding syndrome of tau to vanish. Conversely those constraints and the prescribed action give all exterior maps. On an intact paired slot, the required permutation in each triple is identity for no flip and the transposition of 0 and 1 for a flip. Hence the full isomorphism code is exactly L=ker M.

If a U endpoint in slot i is removed, matching its survivor fixes only a single marker image per triple. Each of the r signs at i can then be chosen independently, because a map of one element of a triple has both an even and an odd extension. As T_i is invertible, those signs can correct **any** syndrome from the intact slots. Thus C_U is all of F_2^m. No untrimmed U-card distinguishes any pair of orientations.

If selector v_l is removed, the exterior keeps all centers and connector data but loses exactly its l-th syndrome test. Thus L_(v_l) is the subspace on which (M z)_j is zero for every j other than l. For r>=2, a single selector card leaves a one-dimensional ambiguity, and any two distinct selector cards intersect in ker M. Full row rank of M provides pairs realizing the remaining syndrome of each single selector. For r=1 its one selector card is blind. This shows two certificates can be jointly necessary **among the specified selector cards**, even if every U card and the erased a-card have already been used. It does not claim that a different exterior card cannot do the job alone.

These examples may be made ordinary, as in the preceding note: use a sufficiently large rigid A that is the complement of a three-armed tree, attach every outside old color to its own vertex of A other than a, and keep the a-bit independent of those tags. For any fixed m and r outside degrees are bounded independently of the arm length, while every A vertex is on arbitrarily many triangles even after one deletion. A triangle threshold distinguishes A from outside, and cards retaining A read the role tags via its rigidity. These cards preserve the common template and recognize each selector deletion by the missing tag. The same calculations then apply to the ordinary graphs. In particular nonzero syndromes do not yield counterexamples to the unrestricted conjecture: at least one of the identifiable selector cards differs.

## Audit and source context

- The two U cards of a given slot are matched by the *surviving* a-bit. Necessity of the transporter condition uses both, and sufficiency allows different exterior maps for the two cards. Their flip-image sets agree by inversion, not by assuming the maps themselves coincide.
- If deleting v makes two endpoint rows identical, the free coordinate is essential; the internal component is one edge and has no other remaining relation that could disallow the swap.
- T_i is invertible for each i, not merely for the total syndrome map. This is needed when a single damaged slot must repair all sign constraints. Nonzero columns permit the chosen T_i, while full row rank is used separately when realizing the residual nonzero syndrome of each single selector.
- [Weinstein](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf) treats reconstruction of colored blocks relative to their exteriors. Coupled sign gadgets are related to [Cai–Fürer–Immerman](https://doi.org/10.1007/BF01305232). For a distinct algebraic approach to the unrestricted reconstruction conjecture see [Oliveira and Thatte](https://arxiv.org/abs/1301.4121). The subspaces here describe only pair-orientation completions and their particular cards; there is no claim of priority over the prior methods.
- The current unrestricted status is as in [Dufresne et al.](https://arxiv.org/html/2604.16567v1#S3) and [Aravind–Monikandan](https://arxiv.org/abs/2601.00620), with the earlier source caveats unchanged.

**Next question.** Extract an effective flip code or a controlled union of cosets when the conditioned A-card leaves more than two endpoint decorations per component.
