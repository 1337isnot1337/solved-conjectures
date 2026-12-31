# Mixed-versus-eight path: reverse low-omission reduction to 66 profiles

31 December 2026. Restricted necessary-profile theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The remaining connected signed path at walk corank four and full-rank discrepancy has a mixed source shore against an all-four target shore. The previous 100 internal-tiny and 96 endpoint-tiny coefficient profiles reduce to 18 and 48 respectively. The remaining profiles are not solutions or complete extensions. Arbitrary graph order and exterior.

## 1. Reverse low omissions force the large-type diagonal flag

Use the [qualified eight-site path filter](RANK-FOUR-PATH-ALLFOUR-PROFILE-FILTER.md), with source internal y, source endpoint x, opposite internal z, opposite endpoint w, and D=y odot (z+w)+x odot z. Exactly one of x,y is tiny, the other has four sites, while both z,w have four. At an opposite-shore omission with at most one unseen simple root, literally transpose the tiny source type in the new partner to obtain a rank-one reflection on the remaining large source type. Such a realignment fixes the omitted site. If the invisible rational row on that large type is nonzero, its four globally distinct full response sites all lie on one actual cycle by the paired-point restriction.

The low-omission proof in [the mixed four-cycle theorem](RANK-FOUR-UNBALANCED-C4-BOTH-MIXED-CLOSURE.md), section 2 before the degree-normalization step, applies to these sizes. Here the other type on the omitted shore always has size four. We recall the relevant sharper conclusion. The skew rank bound is at most four. At rank four, the reflection line and the original unseen eigenvector belong to the skew range. The large target's four sites and the other source type's four sites already occupy eight long-cycle sites, so the unseen eigenvector has no tiny target component and has nonzero projection onto the large target line. Equality of the support bound forces two exact four-cycles, one on the large target. On that four-cycle the reflected signed line belongs to its skew plane, so the commuting residual is symmetric on it, contradicting the unseen eigenvector's target projection in the skew range of the residual. Thus rank four is impossible. At rank two the exact four-cycle on the large target exhausts the non-involutory sites; the residual skew must vanish because otherwise its range, supported only on that type, would contain an unseen eigenvector with nonzero source projection. At equality the large target line is in that quarter-turn's skew plane. Rank zero is impossible because four distinct points change. Thus the entire outside permutation is involutory and the large target rotation has its signed line in the skew plane.

The old and new induced large-type graph coincide. The actual four-cycle on it is an automorphism, so only its cycle-edge orbit and antipodal matching orbit can occur. Its signed eigenvector has opposite signs at opposite positions; the adjacency actions of these orbits on the sign vector are zero and minus itself. Hence the own-diagonal coefficient of the large type belongs to {0,-1}.

There is at least one such qualified reverse low omission in every coefficient profile retained by the previous filter, as checked directly from its exact support and visibility data: z is always incident to the large type; w is incident when y is large, and otherwise has nonzero rational entry on x exactly when its cross row is full. The check uses only the predicate

    b(z)<=1 or [b(w)<=1 and (y large or full(w))].

The first reverse diagonal condition therefore removes every profile outside the stated flags. No assumptions are made about unqualified high omissions.

## 2. A neutral column count excludes two low reverse directions when the large source type is an endpoint

Suppose y is tiny and x large. Assume z,w are both low and both have nonzero rational cross rows into x (the latter is a full w row because the leading y–w discrepancy is nonzero). The preceding proof supplies an exact x four-cycle, x in its skew plane, at every z or w omission after the same literal tiny y transposition.

At z omissions the leading adjacency discrepancy into x is nonzero. The incident degree-normalization proof in the mixed four-cycle theorem forces two adjacent full-degree bands on x, each consisting of a positive and a negative site. Denote the rotated sign vector's direction by p, which up to sign is the vector of the two full-degree bands (constant plus on one band and minus on the other). Explicitly in order L-,L+,H+,H- the rotation of x yields (-,-,+,+) or its negative.

At w omissions the leading x–w discrepancy is zero even after the tiny realignment. Each of the four x sites has equal old and new card degree, and the actual cycle therefore forces all four x card degrees equal. For each omitted w site v and high-band i, low-band j in x, this gives

    1 = deg(i)-deg(j) = A_vi - A_vj.

Thus every one of the four w sites is joined to both high-band x sites and to neither low-band site. All four full columns on x from w are exactly the same neutral word (1±p)/2 with one fixed sign.

Now fix a z omission. In the old graph every column on x from outside its support is either signed-neutral (dot product zero with x) or maximally signed-active (1±x)/2. The full active sites consist exactly of the four z sites together with possibly the two y sites. Indeed all z incidences change in D, the w sites have zero signed coefficient, and every true exterior site has zero coefficient since A preserves K. For y's within-shore coupling, the coefficient of y in A x is b with b=2c and c in {-1,0,1}, since its two signed sites give a signed neighbor sum in {-1,0,1} on each x site and symmetry weights the sizes. Thus b is 0 or ±2, so the y columns are neutral or two opposite active words. The two active sign classes are balanced in the full parent and each has size at most three. Removing a z site leaves at most three of either active word.

Let R be the actual rotation on x at this z omission, p'=R x=±p. The survivor column transport acts by Q_x R, which maps the two active words bijectively to the two neutral words (1±p')/2 and conversely (Q_x fixes p', negates x, and R p'=-x). No other word maps into either of these classes since the operator is invertible. Therefore the full surviving number of sites with either particular neutral word must equal the corresponding surviving active count, at most three. The four w columns of the same neutral word all survive this omission, contradiction.

Thus, when the large site type on the mixed shore is the endpoint x, the two low reverse rows with nonzero rational x entries are impossible. This uses the active-column multiplicity in a genuine card, not just degree counts in the signed quotient. It does not exclude a high z row or an identically zero w-to-x rational cross entry.

## 3. Exact remaining profile count

[The reverse coefficient filter](four-type-path-reverse-profile-filter.js) applies only the two analytic conditions above to the exact output of the qualified-eight-site verifier. It verifies the existence of the needed low nonzero reverse row for every input tuple before imposing the diagonal flag. It then removes the y-tiny/x-large profiles having full w row and both b(z),b(w)<=1.

The direct execution of the previous verifier followed by this exact filter gave:

| Mixed shore (y,x) | Previous tuples | After large-type diagonal flag | After the two-low neutral bound |
|---|---:|---:|---:|
| (2,4), internal tiny | 100 | 48 | 18 |
| (4,2), endpoint tiny | 96 | 48 | 48 |

Of the 18 internal-tiny tuples, 16 have b-array (0,2,0,2) and full-row pattern (1,0,1,0), i.e. the two split endpoint pencils, and the other two have b-array (0,1,2,0) and all full rows. These two exceptions are

    L=(-1,0,0,0), R=(0,1,1,-2),
    L=(0,0,0,-1), R=(-1,-1,-1,1),

in the same internal/endpoint unnormalized basis as before. The 48 endpoint-tiny tuples have b-array (1,0,0,1) in 16 records, (1,1,0,0) in 4, (1,0,0,0) in 24, and (2,0,0,0) in 4, all full rows. None of these 66 tuples is claimed extendible; they remain necessary local spectral profiles.

## 4. Audit and attribution

Only reverse low omissions are used for local skew saturation, and the other source type there always has four sites. The degree-band condition from an incident row and the uniform *card* degree condition from a nonincident row are both checked; their subtraction uses the actual deleted adjacency. The neutral-word count is full survivor multiplicity with one deleted active source column, and allows arbitrary additional neutral exterior vertices, which cannot reduce the necessary count of four w sites. The signed-neighbor coefficient on the tiny y pair is explicitly bounded and weighted, rather than assumed zero. Every numerical count is on the already analytically finite coefficient domains, not a search of graph orders. The all-four and both-mixed path profiles are closed separately; mixed-versus-eight, disconnected rectangles and rank-two discrepancy remain.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), the earlier campaign's paired-card and signed support arguments, [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) prior low-corank framework (underlying retained proof inaccessible), and [Rutz](https://aixiv.online/abs/2612.12018) proposed distinct-response theorem (abstract available, full proof inaccessible in this bounded review). No priority or correctness conclusion about other proposals, no independent review or formal verification of this work, and no general Kelly–Ulam resolution. Keep on research.
