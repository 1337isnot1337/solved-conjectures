# Kelly–Ulam: what the polynomial deck sees on uniform multipartite cards

18 December 2026, 18:21 UTC. Restricted theorem, explicit counterexample family for a spectral surrogate, and written self-audit. No claim about failure of ordinary reconstruction.

## Exact classification

Fix p≥2, q≥2 and m≥1. Let C be m disjoint copies of the complete q-partite graph with p vertices in every part. Form G by adjoining an apex v with arbitrary neighbors in C. For each part record (T,a), where a is the number of its vertices joined to v and T is the total number of vertices joined to v in its component. Call the multiset of these mq pairs M(G,v).

For two such extensions of the same C the following are equivalent: equality of their adjacency polynomial decks; equality of their **paired** ordinary-and-complement polynomial decks; and equality of M(G,v). Neither the parent adjacency nor complement polynomial has to be supplied. In addition, for q=2 an arbitrary graph with the same polynomial deck is necessarily isomorphic to G. For q≥3, p≥9 and m≥3 there are explicit nonisomorphic connected examples even with the paired decks equal. The ordinary graph decks in those examples differ.

## The common card is recognizable from its spectrum

Write d=(q−1)p. The spectrum of C has distinct values d, −p and 0, with respective multiplicities m, m(q−1), mq(p−1). The mean degree from the spectrum is d, equal to its spectral radius. Any cospectral graph therefore has its ones column attain the maximum adjacency Rayleigh quotient and is d-regular. Its connected components each have exactly one positive eigenvalue, since the only positive eigenvalue is d and the Perron eigenvalue is simple on each component. By Smith's theorem (credited in [Delorme](https://doi.org/10.1016/S0195-6698(80)80004-7)), each component is complete multipartite. Regularity makes its parts equal; its negative eigenvalue fixes their size at p, and degree d then forces q parts. In particular even an arbitrary polynomial-deck mate has some card isomorphic to C. Fix one common polynomial occurrence for the apex card in each parent. Equality of all remaining card spectra holds after removing that occurrence, even if there are duplicates.

## Extract each survivor's part record

Write A=A_C, R=(xI−A)^{-1}, b for the apex neighborhood indicator on C, B=A_G, and χ for characteristic polynomials. The derivative identity χ'_G=sum_w χ_(G−w) follows by differentiating the determinant in x. The selected card has zero as an eigenvalue of multiplicity at least two. Interlacing forces χ_G(0)=0, so its derivative fixes the whole polynomial. This is the standard repeated-card-root argument, recalled by [Simić–Stanić](https://doi.org/10.1016/j.laa.2007.10.025).

Set S=χ_G/χ_C=x−b^T R b. Let t_w=(Rb)_w. The diagonal block inverse and the adjugate give, for each remaining card corresponding to a survivor w,
`χ_(G−w)/χ_G = R_ww + t_w^2/S`.
Here R_ww is the same for all vertices of C by vertex-transitivity, and computable. The square determines t_w uniquely: if nonzero, choose the sign with first nonzero coefficient at infinity positive, since all coefficients of the actual t_w are entries of A^k b and are nonnegative. If zero there is no sign choice.

For w in the part with record (T,a) write ε=b_w. Adjacency eigenspaces on its component are the constants, the part-constant vectors of total sum zero, and the vectors summing to zero on every part. Their eigenvalues are d, −p and 0. Hence
`t_w = (T/(qp))/(x−d) + (a/p−T/(qp))/(x+p) + (ε−a/p)/x`.
The three distinct poles recover T, a and ε, treating a missing pole as residue zero. Every part contributes p copies of the same (T,a), regardless of ε, so dividing frequencies by p recovers M.

## The records suffice even for paired complement data

In the other direction, M gives the multiset of (T,a,ε) over survivors: each part contributes a ones and p−a zeros. It gives the sum of all a, the sum of a² over all parts, and the sum of the squares of the component totals (sum the squares of the recorded T and divide by q). These are enough for g=b^TRb. Indeed the squared norm of the projection onto component constants is sum_components T²/(qp); the projection onto all part constants has squared norm sum_parts a²/p. Subtracting these gives the squared projection onto the −p eigenspace; the remaining squared norm on the zero eigenspace is total a minus sum_parts a²/p. The partial fractions of g use exactly these three squared norms. Thus S, χ_G, all t_w and the multiset of survivor diagonal resolvents agree, and the apex diagonal is 1/S.

To check the pairing with complement card polynomials, write j for an all-ones column, L=(xI−B)^{-1}, f=b^TRj and U=j^TLj. Because C is regular, f=(sum a)/(x−d). The inverse in blocks gives
`U=j^TRj+(1+f)^2/S`.
It also gives (Lj)_v=(1+f)/S and (Lj)_w=1/(x−d)+t_w(1+f)/S for a survivor. Consequently the same matching of survivor records also pairs (Lj)_w and L_ww, with the apex matched separately. For a free scalar y the determinant and inverse of xI−B+yjj^T are χ_G(1+yU) and L−y(Lj)(Lj)^T/(1+yU). Taking a principal minor as the product of this determinant with the corresponding diagonal of its inverse shows equality of the bivariate polynomials for every matched deletion. The case y=0 is the ordinary card; at y=1 and x replaced by −x−1 it gives the complement card, with the common sign (−1)^(n−1). The rational identities extend by polynomial equality. In particular this is paired equality, not merely equality after forgetting the pairing.

## Where the reconstruction fails

For q=2 a part record (T,a) specifies its entire component's unordered attachment pair {a,T−a}. Divide the count of parts specifying each pair by two. Such pairs completely specify the rooted extension; since the card spectrum recognized C against arbitrary graphs, this proves the stated uniqueness.

For q=3 take the three rows or the three columns of the array
`8 1 6 / 3 5 7 / 4 9 2`
as the three components' attachment triples. Every component total is 15, and the combined part records agree since the values 1 through 9 each appear once. The unordered triples differ. Use p≥9 so every attachment is feasible. For any q>3 append q−3 ones to every triple on both sides. For any m>3 append the same additional all-one components to both lists. All parts are positively attached. With or without one non-apex deletion every component remains internally connected and still meets the apex neighborhood. The apex is therefore the unique vertex whose deletion disconnects the parent, and any parent isomorphism would have to preserve its component attachment multisets; those differ. These graphs have different ordinary decks by the [balanced multipartite-card reconstruction](BALANCED-MULTIPARTITE-CARD.md), which needs no degree separation when all components have one type. They have the same paired polynomial decks by the classification above.

## Attribution and boundary

The constructed graphs have equal parent and complement spectra, so this does not refute either the Cvetković–Schwenk parent-polynomial problem or the Hagos parent-polynomial problems. [The 2026 EJC article](https://doi.org/10.37236/14650) makes explicit the paired versus unpaired distinction and concerns recovery of the parent polynomial. [Lv–Wang–Wang–Zhang](https://doi.org/10.1016/j.laa.2025.09.020) study hyper-cospectral graphs and spectral graph reconstruction; this is not a first counterexample to graph identification from card spectra. A bounded search for earlier examples with a complete multipartite common card and for an exact attachment-record classification did not locate a match; no priority claim or exhaustive novelty conclusion. Written audit checked that the square-root sign uses nonnegative walk counts, that the apex occurrence can be removed despite duplicates, that the complement pairing uses the same survivor match, and that nonisomorphism does not assume a supplied root. No independent review or computation. Keep on research; this is not a resolution of the campaign's named conjecture.
