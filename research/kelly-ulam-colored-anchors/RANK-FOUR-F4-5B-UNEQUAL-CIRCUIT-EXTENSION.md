# Unequal-circuit four-root 5b reconstructs by extending one actual card

31 December 2026. Scoped ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), common walk corank four, aligned rank-four 5b discrepancy (F4:01246). The remaining unequal circuit family (1,1,3,3), with either of the two admissible leaf sizes, reconstructs. The argument in fact works regardless of the leaf size under the stated four-root structure. Arbitrary graph order/exterior. Only the all-two circuit family of 5b remains. Written self-audit, not independently reviewed, no priority claim.

## 1. Forced triangle and four-cycle at the singleton b omission

Use the [four-root profile reduction](RANK-FOUR-F4-5B-FOUR-ROOT-PROFILE-REDUCTION.md), after exchanging a,c and b,d and reversing e if necessary. Circuit types a,b have one site, c,d have three. The common circuit signed total S is +1 after simultaneously reversing all five signed columns if needed. Thus a,b are positive, and c,d have two positive sites and one negative each. All intertype adjacency is extreme according to the indicated signs, as established in the reduction. The notation U=+1 or -1 refers to the scalar in the Z-line; write P for an actual survivor permutation matching A-b to A'-b, and R=-1/U.

At the singleton b omission, the conjugator has rank two away from identity with difference span

    L=span(c-d,a-d).

All four invisible roots are visible there, so the residual is symmetric and rank(P-P^T)<=4. Exactly the seven a,c,d sites change their paired values and six of them (on c,d) have unique full responses. The six must lie on non-involutory cycles; rank at most two could account for only four such sites. Hence rank is four. By saturation L lies in the skew image of P, and every one of the seven sites belongs to a non-involutory cycle.

At skew rank four the only cycle-length configurations with at least seven sites are a triangle plus a four-cycle (seven total), or two four-cycles (eight total). In a four-cycle the skew image consists precisely of vectors with opposite entries at opposite positions. Every site with nonzero row evaluation on L would therefore have to pair with another nonzero row that is its negative. The three projective rows (a,c,d) of L are distinct; in particular the seven nonzero rows could not be paired, their total being odd. Two four-cycles are impossible. Thus there is exactly one triangle and one four-cycle, both supported entirely on the seven a,c,d sites; no other sites enter them.

In the triangle the skew image is the zero-sum plane. Its three L-evaluation rows must sum to zero. Those rows, before multiplying by actual signs, are (0,1), (1,0), (-1,-1) on a,c,d respectively. A three-term zero sum from these signed rows is possible only with one of each type and identical actual signs: two equal-type terms either cancel and leave a nonzero third, or double one nonzero projective direction, which cannot cancel a different one; three equal-type unit rows cannot sum to zero either. Since a is positive, the triangle consists of a and one positive site of each of c,d, denoted C,D. The remaining c,d sites are opposite-sign pairs c+,c- and d+,d-. The four-cycle must alternate c,d and have opposite signs at opposite positions.

The actual P fixes the omitted-site index when extended at the end of the proof, but we make no assumption about how it permutes vertices outside these two cycles on the card.

## 2. Exact local permutation when U=+1

Here R=-1, alpha=0 by the within-type bound and presence of singleton types. Inside each of c,d all opposite-sign pairs are edges and equal-sign pairs are not: the normalized signed neighbor sum alpha-3/2+s_i/2 is the lower attainable extreme, attained only by choosing all opposite-sign and no same-sign neighbors.

In the old triangle a,C,D the edges are aC,aD and not CD: ac and ad are old equal-sign incidence, cd opposite. In the primed triangle the edges are aD,CD and not aC. Its central vertex changes from a to D. The three-cycle thus has the unique orientation

    a -> D -> C -> a.

Among the four-cycle sites, the old a neighbors are c+,d+. The new D neighbors there are c+,d- (cd now equal sign, own d type opposite sign). The orbit must alternate c,d with signs opposite at opposite positions, so the orientation is forced to be

    c+ -> d- -> c- -> d+ -> c+.

Now check the omitted b incident row on these seven sites. In the old graph, b has no a edge, has C,D edges, and on the four-cycle sees c+,d+ only. In the new graph, b has a,C edges, no D edge, and on the four-cycle sees c+,d- only. The listed P maps the old selected sites to the new selected sites exactly. This uses the unchanged bc equal-sign incidence and the switched ab and bd incidences.

The remaining incident row on leaf and exterior will be transferred in section 4 without assuming that P fixes those vertices.

## 3. Exact local permutation when U=-1

Here R=+1, alpha=-1. Within c,d, the normalized signed sum -1+3/2+s_i/2 is the upper extreme and forces all equal-sign, no opposite-sign adjacency. The old triangle has only aC, the new triangle only CD. Their isolated sites are D and a respectively, hence the unique three-cycle is

    a -> C -> D -> a.

Old a neighbors in the four-cycle are c+,d-; new C neighbors there are c+,d+. The unique alternating four-cycle orientation satisfying this is

    c+ -> d+ -> c- -> d- -> c+.

The old b row on the seven sites selects D,c-,d+; the new one selects a,c-,d-. Under the displayed permutation D->a,c-->d-,d+->c- these match exactly.

## 4. Exact outside row transfer, without assuming exterior is fixed

Let B be the set outside the seven non-involutory sites and outside b, containing the entire leaf and all exterior vertices. Denote the old adjacency rows restricted to B by h_a,h_b,h_C,h_D, etc., and primed rows by h'_a etc. View them as columns indexed by B, with J=P_B acting by permutation. Since the two non-involutory cycles exhaust the skew budget, P preserves B and J²=I. For each cycle site i, the actual card isomorphism gives J h_i=h'_{P i}.

Write e_B for the signed leaf vector (zero outside leaf). The discrepancy gives exactly

    h'_a=h_a-e_B, h'_C=h_C+e_B,
    h'_D=h_D, h'_b=h_b.

There is an additional row identity not involving any of the nonsingleton c,d rows:

    h_b=h_a+(R-1)e_B/2.

On the exterior it follows from a-b belonging to K and invariance of K under A, with all K vectors zero there. On the leaf it follows from extreme incidence with signed profiles +1 at a and R at b. This identity uses the genuine singleton rows a,b and does not infer pointwise equality on a larger type from the signed total.

For U=+1, R=-1, the triangle orientation gives

    J h_a=h_D, J h_D=h_C+e_B, J h_C=h_a-e_B.

The first two and J²=I imply h_a=h_C+e_B. The third now gives J h_C=h_C. Since h_b=h_a-e_B=h_C, we obtain J h_b=h_b=h'_b.

For U=-1, R=+1, the triangle orientation gives

    J h_a=h_C+e_B, J h_C=h_D, J h_D=h_a-e_B.

The second and third with J²=I imply h_C=h_a-e_B, and the first gives J h_a=h_a. Since h_b=h_a, again J h_b=h_b=h'_b.

Thus in both modes the actual permutation maps the omitted b incident adjacency row on B to the new row, no matter what involution J does on B. Sections 2 and 3 verified the same statement on the seven cycle sites. Extend P by fixing b. It already maps all edges and nonedges of the survivor card by assumption, and now maps every incident edge and nonedge at b also. It is consequently a literal full isomorphism A→A'. Both unequal-circuit profiles reconstruct.

## 5. Audit and scope

The actual cycles follow from skew range saturation; no separation of rational response identities or coefficients is assumed. The orientation checks use only forced local binary incidence, with the extreme within-type bounds applied at alpha=0 or -1 from the singleton types. The restricted B-row transfer uses just the three triangle relations and the two singleton exterior rows, not an unsupported inference about pointwise exterior adjacency from a signed 3-site sum. It does not even require that J preserves the leaf separately. The extension verifies the full omitted incident row, not just its degree. Only the all-two circuit remains for 5b; nonscalar 5c and smaller branches remain. Self-audit only.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a) for signed core classification, [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488) rooted generalized cospectrality, [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) prior low-corank routes (proof inaccessible). Dec 31 primary search again located [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), proposed distinct-response theorem, full manuscript not accessible. Potential overlap, no priority or validity claim. Keep on research pending independent review.
