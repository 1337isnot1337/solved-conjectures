# Closure of the tiny-f coupled branch by propagating the card sign involution

29 December 2026. Restricted ordinary-deck result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At common walk corank four and rank-four aligned discrepancy of F4 type 5f, if l and f each have support two and the f-g midpoint coupling is nonzero, the parents reconstruct. Arbitrary graph order and exterior. The zero-coupling large-g branch remains open. Self-audited, no independent review, formal verification or priority claim.

## 1. The remaining candidate

Use the [tiny-f visibility and support reduction](RANK-FOUR-F4-TINY-F-LEAF-VISIBILITY.md). It proves that a nonisomorphic pair in this subbranch must have g4,k4, with l2 supported on the two mixed singleton sites and f2 on the disjoint pure f leaf. In particular the two mixed sites have equal k signs and opposite l signs. The other two k sites are pure, and have the opposite k sign by balance. All four signed columns f,g,l,k span the common invisible space K and are mutually perpendicular. The midpoint F preserves the two shores span(f,g) and span(l,k); its second shore is diagonal and its first has nonzero off-diagonal coefficient beta in {-1/2,+1/2} in the unnormalized signed columns.

Let A_2=Q_l A' Q_l be the alternative literal realignment, where Q_l swaps the two mixed sites. Then A_2=Q_k A Q_k and D_2=A_2-A=g odot k. Choose either omitted f site v and denote the other f site by u. This relabeling fixes v, so the original matched cards yield a literal survivor permutation U satisfying

    U A_{-v}= (A_2)_{-v} U.

By the prior reduction, every such U is an involution and U k=-k, with k viewed as a survivor vector (v is outside its support). In particular U maps the two mixed sites bijectively to the two pure k sites. We will only use one such omission and its matching; no consistency of U across different cards is assumed.

## 2. The sign relation propagates along the invisible Jacobi path

The exact full signed-column action is

    A k   = d k - (||k||²/2) g,
    A_2 k = d k + (||k||²/2) g.

These identities follow from the diagonal R midpoint and the cross dyad g odot k, since l is perpendicular to k. Because k and g vanish at v, both identities hold unchanged for the survivor matrices at this f omission. Intertwining by U and using U k=-k gives

    d(-k) - (||k||²/2) U g
        = U A_{-v} k
        = (A_2)_{-v} U k
        = -d k - (||k||²/2) g.

The coefficient is nonzero, so U g=g.

Next the full action of A on g is

    A g   = c g + beta ||g||² f - (||g||²/2) k,
    A_2 g = c g + beta ||g||² f + (||g||²/2) k,

since F has f-g coefficient beta, and D_2=g odot k. Restrict to the survivor matrices at v. Here f is replaced on the right by f_* (its restriction to the survivors), whereas g vanishes at v, so all remaining terms are exact. The intertwining with Ug=g and Uk=-k yields

    beta ||g||² U f_* = beta ||g||² f_*.

Beta is nonzero. But f_* is exactly a signed coordinate vector at the other f site u. A literal permutation fixing this vector fixes u. This is the crucial extra constraint beyond the previously derived pair exchange.

## 3. Contradiction with the original degree-class balance

Write d_i for the original full degree of vertex i (same in A and A' under ordinary-deck alignment). The two mixed vertices i have a common full degree D0, since their difference is a multiple of l in the invisible space. Let j=U(i) be the matched pure k site.

Because U fixes u and A_2-A=g odot k has zero u row, the two old adjacency bits satisfy

    A_{u,j}=(A_2)_{u,j}=A_{u,i}.

At each pure k site j, its two f incidences agree: (A f)_j=0 because A f has outside-L component on l alone, and l_j=0. Thus A_{v,j}=A_{u,j}.

At each mixed site i, the two f incidences are complementary. Indeed the original discrepancy f odot l has entries ±1 of opposite sign to the two oppositely signed f sites, so both corresponding binary edges change in opposite directions. Therefore A_{v,i}=1-A_{u,i}. For the two mixed sites, their bits A_{u,i} likewise differ, since their l signs are opposite.

Using card-isomorphism equality of the degrees of i and j after omitting v gives

    D0 - A_{v,i} = d_j - (A_2)_{v,j}
                 = d_j - A_{v,j}.

Here the last equality again uses the zero v row of D_2. The full degrees in A and A_2 at each pure k site agree since D_2 annihilates ones. Substitution yields

    d_j = D0 + 2 A_{u,i} - 1.

Thus the two pure k sites have full degrees D0-1 and D0+1, respectively, whereas both mixed sites have full degree D0.

Finally, derive the degree-class balance directly from the **original** aligned pair A,A', not the realigned pair A,A_2. For every full degree t let I_t be its degree-class indicator. The full degrees agree label by label. At any omitted vertex x the two matched cards have the same degree multiset. Write Delta_t for the difference between the number of new neighbors and old neighbors of x of full degree t. The difference in the two card counts of degree t is Delta_{t+1}-Delta_t; it vanishes. Since all but finitely many Delta_t are zero, all Delta_t are zero. Hence D I_t=0 for every t.

Take a row at a pure g site in D=f odot l+g odot k; this row is a nonzero sign times k. Therefore

    k^T I_t=0  for every full degree t.

At t=D0 this is impossible: exactly the two mixed k sites have degree D0, and they carry the same nonzero k sign. The two pure k sites have the different degrees just derived; all other sites carry zero k. Thus k^T I_D0 is +2 or -2. Contradiction.

This excludes the final candidate from the visibility reduction. Together with the previous literal-isomorphism cases, it proves all l2,f2 cases with nonzero f-g midpoint coupling reconstruct. The l2,g2 subbranch was already closed in [the repeated-pair endpoint-visibility proof](RANK-FOUR-F4-REPEATED-PAIR-PATH-CLOSURE.md), and all scalar 5f cases in [mixed-singleton closure](RANK-FOUR-F4-MIXED-SINGLETON-CLOSURE.md). The entire nonscalar 5f core is not yet closed.

## 4. Audit and sources

The two propagation identities use actual adjacency operators and exact signed-column norms, not an assumed preservation of the full walk labels by U. Restricting the column action to a card is justified because each input vector (k or g) vanishes at the omitted f site. The right-hand f restriction is a signed single coordinate, forcing the actual other f vertex fixed. The reflected k-l overlap causes no issue: we do not assume aligned full diagonal resolvents after the literal l swap at the mixed sites. The final balance identity uses the original aligned ordinary decks and their degree multisets, which are not affected by the later relabeling in the card argument. The endpoint visibility and support reductions are the hypotheses proved in the preceding file, and no other independent assertions about the exterior are needed.

Primary classification [Stanić, Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a), earlier [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited, full retained proof inaccessible. The [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), [Zenodo 25721868](https://zenodo.org/records/25721868) all-distinct-walk proposal was checked again; both direct pages inaccessible, indexed abstract only, no proof validity or priority conclusion. This branch contains repeated f/l walk rows, outside its advertised scope. General Kelly–Ulam remains open; no priority guarantee or independent review; research branch only.
