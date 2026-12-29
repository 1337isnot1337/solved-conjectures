# All nonzero-coupling mixed-singleton 5f branches are closed

29 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At common walk corank four and full-rank discrepancy of F4 type 5f, if the mixed support l has two sites and the f-g midpoint coupling is nonzero, the parents are isomorphic. No bound on graph order or unchanged exterior. This is not all of 5f; zero-coupling and larger mixed supports remain open. Self-audited only, no independent review, formal verification or priority claim.

## 1. The double-four branch

Use [double-leaf attachment parity](RANK-FOUR-F4-DOUBLE-LEAF-ATTACHMENT-PARITY.md). It treats f4,g4,l2 and nonzero midpoint coupling, with n=|supp k|>=4. Both leaves have signed norm square four, and for S=supp f union supp g the induced adjacency H=A[S,S] is unchanged by the original discrepancy between A and A'. The induced action is

    H f=a f+b g,     H g=b f+c g,

with b=4 beta=±1, where beta is the midpoint f-g coefficient.

By the attachment-count proof, every pure k omission has alternating actual four-cycles on S. At least one mixed omission w sees all invisible roots and also has alternating actual four-cycles. The fixed global count profile is

    (F0,F1,F2)=(2,n-1,2),
    (G0,G1,G2)=(n,2,1).

Here index 0 names the original signed leaf vector's balanced sign line, and indices 1,2 the two perpendicular balanced sign lines on its four sites. F1,F2 name lines on f, G1,G2 on g. The previous proof even shows n=4, but only n>=4 is needed below.

For any pure k omission v, let C_v be the restriction to S of an actual matched card permutation. It is a literal automorphism of H: v is outside S, C_v preserves S, and H is the same in both aligned parents. In alternating cycles it exchanges the leaves and rotates each original signed direction into a perpendicular signed direction on the opposite leaf.

The surviving original g-line count is n-1>=3, so the line of C_v g must be F1 (the only perpendicular f line with enough surviving columns). The surviving original f-line count is two, so the line of C_v f must be G1 (the only perpendicular g line with count two; v's g column belongs to G0).

At the fully visible mixed omission w, let C_w be the corresponding automorphism of H. Its surviving original g-line count is again n-1, but its surviving original f-line count is now one. None of the perpendicular counts decreases at w. Hence the line of C_w g must again be F1, while the line of C_w f must now be G2.

Therefore for some sign epsilon in {+1,-1},

    C_w g = epsilon C_v g,

but C_w f and C_v f lie on distinct perpendicular sign lines of the g support, so are not proportional. Because both C_v and C_w commute with H,

    H C_w g = b C_w f+c C_w g,
    H C_v g = b C_v f+c C_v g.

Subtract epsilon times the second equation from the first. The left-hand sides cancel, and so do the c terms, leaving

    b(C_w f-epsilon C_v f)=0.

Since b is nonzero, this contradicts the distinct sign lines. The entire coupled double-four branch is excluded.

Note that no extension of either card permutation to a full graph isomorphism is assumed. Only their restrictions to the same unchanged induced graph H are used. The count profile forces the line choice even if their permutations and orientations otherwise differ.

## 2. Exhaustion of all l2 nonzero-coupling leaf sizes

By the [general leaf-pair support bound](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md), at this F4 core each positive balanced pure leaf has even size. If both are at least four then they both have exactly four, handled above. If one is two:

* If g has size two, the entire l2,g2 branch was closed without a scalar assumption by [the repeated-pair endpoint-visibility proof](RANK-FOUR-F4-REPEATED-PAIR-PATH-CLOSURE.md).
* If f has size two and the coupling is nonzero, the entire branch was closed by [the tiny-f involution-propagation proof](RANK-FOUR-F4-TINY-F-LEAF-COUPLED-CLOSURE.md).
* If both are two, the reflection on their span is the literal product of the two disjoint transpositions, already a graph isomorphism.

These alternatives exhaust every l2 case with nonzero midpoint coupling. The scalar cases were all closed in [mixed-singleton closure](RANK-FOUR-F4-MIXED-SINGLETON-CLOSURE.md), including other mixed sizes. The remaining nonscalar 5f cases are the zero-coupling cases with l2 and larger mixed support (l has at least four sites). No full closure of 5f or corank four is asserted.

## 3. Audit and attribution

The induced automorphism contradiction compares the two restrictions C_v,C_w only on the same unchanged simple induced graph. The signed column actions follow from the original aligned midpoint structure, and the nonzero coefficient b was proved to be ±1 before the attachment-count argument. The perpendicular counts used for the pure k deletion explicitly account for its omitted original g column; the mixed omission removes both original-line columns and no perpendicular ones. Equality of the F1 sign line implies proportionality with sign ±1 because the two permutations preserve the signed vector's norm and entries. Distinct G1,G2 lines are necessarily nonproportional. The full preceding path of lemmas has been self-audited; no independent reviewer or formalization has checked this result.

Underlying signed classification [Stanić, Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a). Earlier [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) low-corank work credited, retained proof inaccessible. Rutz [aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed all-distinct-walk claim, full manuscript not located, no validity or priority conclusion; this repeated mixed case falls outside the stated scope. New venue search limits documented in the attachment-count proof. General Kelly–Ulam remains open; retain restricted progress on research pending independent review.
