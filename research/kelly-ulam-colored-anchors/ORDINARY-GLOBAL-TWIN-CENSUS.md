# Kelly–Ulam: exact global twin-class census and stable quotient decks

2 January 2027. Restricted reconstruction results and a global invariant of the ordinary vertex-deleted deck. Directly self-audited only; no independent review, formalization or priority claim. General Kelly–Ulam remains open.

This removes the separated-degree-band and recognized-skeleton hypotheses of [ORDINARY-CROSS-SHADOW-STABILIZER.md](ORDINARY-CROSS-SHADOW-STABILIZER.md) and [ORDINARY-TWIN-QUOTIENT-THRESHOLD-DECKS.md](ORDINARY-TWIN-QUOTIENT-THRESHOLD-DECKS.md), at the cost of working with actual global twins instead of induced-skeleton shadow classes.

## 1. Statements

In any finite simple graph G, call two different vertices twins when their transposition is a graph automorphism. Include equality to make an equivalence relation. Its classes of size at least two are internally complete (true twins) or edgeless (false twins). A singleton has neither type mark. The quotient has one vertex per class, with edges given by the uniform cross-class adjacencies. The typed quotient records clique/independent/singleton marks and the weight of each vertex is its class size.

**Global census theorem.** The full ordinary deck of every graph on at least three vertices determines the exact multiset of sizes of true-twin classes and of false-twin classes, and the number of singleton classes. No structural promise on the graph or its mate is required.

**Global reconstruction corollary.** If a class size m>=3 of either twin type occurs and no class of size m-1 of that same type occurs, the graph is reconstructible. Size m-1 classes of the other type are harmless. In particular every graph with a twin class of size at least three and with no twin class of size immediately below it is reconstructible, regardless of the number of singleton classes. This is a structural family at every order, not an enumeration of graphs.

**Global quotient reduction.** If any class has size at least three, the full deck gives the unweighted typed quotient, the multiset-deletion deck of the class excesses above two on its nonsingleton vertices, and (for each m>=3) a set-deletion deck at weight threshold m with every other threshold marked. These are up to the respective quotient automorphism actions. Sections 4 and 5 give explicit sufficient conditions in terms of those actions.

## 2. Singular histogram inversion: count twin pairs without any labels

For an integer r>=2, consider the r-element sets S of vertices inducing a clique, or separately those inducing an edgeless graph. Let d(S) count outside vertices whose adjacency bits to S are not constant. Set D=n-r and let c_d count the selected r-sets with d(S)=d, for 0<=d<=D. Within a card count such subsets by their disagreement counts in the card. Sum over all card occurrences to get t_d, 0<=d<D.

Every S survives D deletions, and deleting one of its d disagreement positions decreases that count by one; every other deletion retaining S leaves it unchanged. Its internal clique or edgeless type is unchanged. Consequently

    t_d=(D-d)c_d+(d+1)c_(d+1),     0<=d<D.

Unlike the earlier stable-band census, this system has one potentially undetermined parameter, because all outside vertices are eligible disagreement positions. But its integer kernel has a precisely known magnitude. If c and c' are two possible parent histograms, put u_d=c_d-c'_d. The homogeneous recurrence gives

    u_d=(-1)^d binom(D,d) u_0.

A nonzero integer u_0 forces the positive part and the absolute negative part each to have sum at least 2^(D-1), since the even and odd binomial sums agree. Both parent histograms have nonnegative integer entries with total at most binom(n,r). Thus whenever

    2^(n-r-1) > binom(n,r),

there is at most one feasible histogram. Existence is given by the actual parent. In particular c_0, the number of r-sets consisting of globally mutually twin vertices of the specified type, is uniquely determined. This last equivalence holds because a transposition of two elements of S preserves their adjacency within the internally uniform S and preserves all outside adjacency precisely when the outside rows agree.

For r=2, every pair has exactly one internal type, edge or nonedge. At n=8 the sufficient inequality reads 32>28. It continues to hold: the left side doubles per increment and the ratio of successive right sides is (n+1)/(n-1)<2 for n>=8. Hence for n>=8 the deck determines both true-twin pair count P_T and false-twin pair count P_F. In fact it determines the full disagreement histogram for each pair type. This uses only invariant counts on unlabelled ordinary cards, no stable labels or vertex degrees.

The finite orders 3<=n<=7 are already reconstructible by established small-order results; see [McKay arXiv:2102.01942v4](https://arxiv.org/abs/2102.01942v4). Thus there is no unresolved small-order case in the stated census or reconstruction corollary. The general r-set inversion is useful independently, but we will not need high-r binomial moments to reconstruct the class partition.

## 3. All class sizes from a maximum twin-pair deficit

Twinhood is an equivalence relation because if (a b) and (b c) fix G then their conjugate (a c) fixes G. All permutations within a class preserve G; its internal type and cross-class adjacencies are therefore uniform.

Let v lie in a class of size m, and put P=P_T+P_F. Every surviving original twin pair remains a twin pair after deleting v (restrict its transposition to the survivors). Exactly m-1 original pairs are removed, and new twin pairs may appear. Consequently

    P(G)-P(G-v) = m-1 - N_v <= m-1,

where N_v is the number of pairs of survivors which become twins only after this deletion.

**Safety for m>=3.** No new twin pair can appear when v is in a class of size at least three. To prove this, suppose two originally nontwin survivors a,b are twins in G-v. Some witness to their different adjacencies must have been v, since a,b themselves are not compared in the twin test. Of a,b at most one belongs to v's original class. There are at least two surviving vertices of that class, so choose a mate v' distinct from both a,b. For each of a,b its adjacency to v' equals its adjacency to v: for a vertex outside the class this follows by uniform cross adjacency, and for a vertex in the class by uniform internal adjacency. Thus v' is still a witness to disagreement, contradiction. There can be a new pair if m=2, since the required third vertex may not exist. For example in the disjoint union of an isolated vertex and K2, deleting an endpoint of the edge creates two false twins. We do not apply the safety argument at m=2.

Let M be the largest parent class size. Compute the maximum observed deficit

    Delta=max_cards C (P(G)-P(C)).

By the inequality, Delta<=M-1. If M>=3, deletion in a largest class is safe and gives equality Delta=M-1. Conversely Delta>=2 forces M>=3. There are two completely determined cases:

- If Delta<2, every class has size at most two. The numbers of size-two true and false classes are exactly P_T and P_F, and the number of singleton classes is n-2(P_T+P_F).
- If Delta>=2, M=Delta+1. Every card achieving Delta deletes from a largest class with N_v=0: a smaller class cannot achieve that deficit, and any new pairs would decrease it. Its twin equivalence classes are precisely the surviving original classes, one weight diminished from M to M-1. The lost pair type is known from the two separate deficits P_T(G)-P_T(C) and P_F(G)-P_F(C): one is M-1 and the other is zero. Since M-1>=2, the corresponding class type is still visible in the card. In the multiset of class sizes of that type computed directly on C, replace one occurrence of M-1 by M. All other class sizes and singleton counts stay unchanged.

This reconstructs the full typed size partition for EVERY graph, from pair counts plus one extremal card only. There is no need to extrapolate higher moments, and no assumption that the deleted class is the unique class of that size in the card. The replacement is a multiset operation. The result includes all twin-free graphs as a census statement, not a reconstruction theorem for them.

### A typed size-gap extension

Now use the known parent class count q and typed size partition. A card with q classes cannot have deleted a singleton: every survivor's original class remains as a subset of a card class, so there is no splitting, and deleting a singleton would leave at most q-1 classes. Nor can it have any merges. Thus its untyped size partition changes by exactly one decrement from m to m-1, identifying the deleted class size m uniquely by histogram comparison. In particular the deck recognizes exactly the class-count-preserving cards of every deletion size m>=3; all deletions in such a class are safe.

Further select those with given type, determined by separate pair deficits as in the extremal case (now the decrement is m-1). If m-1 was absent in that parent type, the selected card has exactly one class of that size and type. Restore a vertex with the same adjacency to all other classes as a member of it, and with the internal adjacency of the type to the whole depleted class. This yields the unique graph extension consistent with deletion from the specified class. All same-deck competitors have the same parent typed histogram and the same selection, and must use that exact extension. This proves the corollary without any hypothesis on separation of degree values.

## 4. Global typed quotient and the excess deck above two

When M>=3 there is at least one card deleting from a class of size >=3. All such occurrences are identifiable by the q-class check and the ordinary size decrement. Every such card has the same unweighted typed quotient Q: no class vanishes or merges, the deleted class still has >=2 vertices, and every original singleton remains a singleton. Thus even the singleton marker is stable. Cross-class adjacency is unchanged. Fix Q from any such card.

Let I be its set of nonsingleton marked vertices, let K be the image on I of the automorphism group of the unweighted typed quotient, and define

    z_c=w_c-2 >= 0 for c in I,
    E=sum_(c in I) z_c.

Singletons have fixed weight one. The number E is determined by the parent census. The parent weighted quotient up to K determines G, since the relevant automorphism extends to the singleton-marked base and class bijections reconstruct the graph. Conversely every same-deck competitor has this marked quotient and the same counts.

For the selected card deleting from a class c of size m>=3, the shortened excess equals z-e_c. This entry occurs m times due to deletion of any original vertex in c. Multiply each entry's multiplicity by (m-2)/m, using the already recovered value m for that card. Contributions from different c add if their orbit cards coincide. The contribution from c becomes m-2=z_c; this is therefore exactly the one-element-deleted multiset deck of z, modulo K. The restriction to m>=3 rather than >=2 is essential: a deletion from size two can merge classes or destroy the type mark on the depleted class, and no such card is included.

For any averaged falling-factorial monomial of degree d<E, each assignment of d distinct multiset elements survives E-d deletions, so summing over the reweighted packet and dividing by E-d recovers the monomial value at z. These span polynomials of degree <=E-1 after group averaging. In particular, if E>|K|, the usual linear functional and Newton identities separate orbits: choose a functional injective on the union of two candidate orbits, and use power sums through |K| of its values on all |K| group translates, with multiplicities. The polynomials of the values agree, their orbits intersect, and the parent is unique. Any smaller separating-degree bound can replace |K|.

If all parent nonsingleton weights are two or three, z is binary, recognizable from the census. In this case |K|<2^(E-1) suffices. To see this, take the difference of the two uniform orbit laws of putative distinct z orbits. Choose an inclusion-minimal coordinate subset T with nonzero signed monomial moment; such a subset exists because binary monomials span all functions. Its cardinality is >=E, since all lower moments agree. The signed marginal of every assignment on T is that same moment with the sign from the number of zeros, by inclusion-exclusion and minimality. Therefore EACH orbit must realize >=2^(|T|-1) different patterns. This contradicts the stated group order bound. An upper bound for the actual orbit size of just one parent can also be used in this binary argument.

## 5. Global threshold packets

For any class size m>=3 occurring in the parent, take exactly the stable quotient cards from deletions of size m, not just one type (or first further mark and use a fixed type). Let S_j on Q consist of classes of weight at least j. All these cards keep the typed Q and every S_j except S_m, which loses the deleted class. The marked base consisting of Q and the other thresholds is therefore determined. Denote by H_m the effective automorphism group of this base acting on

    A_m = S_(m-1) minus S_(m+1).

The unknown C=S_m minus S_(m+1) is the set of all weight-m classes, of known size t; all other weights are fixed by the marked base and the choice of C. Every size-m deletion induces deletion of a single element of C and occurs m times for that element. Dividing multiplicities by m gives the genuine one-element-deleted set deck of C modulo H_m.

The exact same parity reasoning as in Section 4, now using moments through t-1 recovered by division by t-d, proves unique reconstruction if |H_m|<2^(t-1). The actual size of one orbit again suffices. Alternatively, any known set-reconstructibility bound for this action less than t suffices. In the degenerate case that every element of A_m belongs to C, reconstruction is immediate without the inequality. Other thresholds may greatly shrink the group; they need not shrink it uniformly for each m. These are direct global transfers of the preceding band-based threshold construction, with size-three safety and stable type marks in place of a recognized internal skeleton.

## 6. Prior art, audit and limitations

- The singular recurrence uses elementary deletion double counting of the Kelly type, but unlike the prior [multiband histogram census](ORDINARY-CROSS-SHADOW-STABILIZER.md) it has a one-dimensional kernel. The integer nonnegativity mass argument determines pair counts. The maximum twin-pair deficit then replaces all higher moment recovery for the complete typed size partition. These are the central self-audited claims; no priority for these ideas or for twin reduction is asserted.
- Twin equivalence and quotient compression are classical. [Critical ideals of signed graphs with twin vertices](https://doi.org/10.1016/j.aam.2017.01.005) uses vertex duplication and replication in an algebraic setting. [Prime Graphs with Almost True Twin Vertices](https://www.mdpi.com/2227-7390/13/21/3466) raises a related reconstruction question for almost twins. [Sathiyabama and Monikandan, On the reconstruction number of generalized join of graphs](https://doi.org/10.1016/j.disc.2025.114881) gives a three-card result for lexicographic sums with nontrivial fibers and other restricted classes. Its primary abstract and introduction are accessible; full text not read. Some special families here can overlap that result; novelty is not established, especially when there are no singleton classes.
- The prior core-specific quotient stability argument [TWIN-CORE-TWO-CARD-RECOVERY.md](TWIN-CORE-TWO-CARD-RECOVERY.md) assumes a recognized 2-core with twin-class safety; the present invariant and stable subpacket have no core or degree-band assumption. Group-deck definitions and separating methods are standard, e.g. [Radcliffe–Scott (2006)](https://people.maths.ox.ac.uk/scott/Papers/actions.pdf) and [Alon–Caro–Krasikov–Roditty (1989)](https://doi.org/10.1016/0095-8956(89)90016-6). The use of the parity method is explicitly credited.
- [McKay's verified small-order graph reconstruction](https://arxiv.org/abs/2102.01942v4) covers all the small orders used here. The current [Rutz distinct-walk-sequence preprint](https://aixiv.online/abs/2612.12018) remains a restricted result. Current searches on twin-pair counts, neighbor diversity, quotient reconstruction and generalized joins did not identify a universal resolution; a complete priority determination for the global typed invariant is not claimed.
- The census uses multiplicities of ordinary cards, not unlabelled distinct-card sets, and counts pairs rather than ordered pairs. Typed counts distinguish clique twins from independent twins, and never assign a spurious type to singletons. The maximum deficit proof counts only new surviving twin pairs, not merely new classes. The deletion packet with m>=3 is recognized before any quotient alignment. All candidate mates are forced to share the global census, and if a selected card exists they share the marked base. No deck of missing vertices with given parent labels is assumed. A graph with all classes of sizes one or two does not supply the global excess deck above two; even where larger classes exist, the group bound or typed gap may fail. Thus the unrestricted conjecture remains open.
- No independent review or formal proof check was performed. Under #2397 and the expired publication-review exception, record this as a research checkpoint, not a claim that the named target is solved or a standalone main publication.
