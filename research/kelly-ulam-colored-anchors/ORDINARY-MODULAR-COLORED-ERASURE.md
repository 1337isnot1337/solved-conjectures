# Kelly–Ulam: full colored module-erasure deck and local exchange obstruction

2 January 2027. Restricted reconstruction theorem and necessary conditions for an ordinary same-deck mate. Direct self-audit only; no independent mathematical review, formalization or priority claim. The general conjecture remains open.

This strengthens the [disjoint transition criterion](ORDINARY-MODULAR-COMBINED-TRANSITIONS.md) using the exact [induced-type commutator packets](ORDINARY-MODULAR-LIE-TRANSITIONS.md). The new reduction allows all nontrivial module labels to share the same singleton target, without losing their distinct identities on the other skeleton sites.

## 1. Statement

Use the established prime modular decomposition of Brignall–Georgiou–Waters, [arXiv:1112.1509v2](https://arxiv.org/pdf/1112.1509). Assume G and its complement are connected, its prime skeleton K has at least four vertices, and it has at least two nonsingleton maximal proper modules. Its ordinary deck determines K and the parent multiset of module graph types separately within each orbit of Gamma=Aut(K), by their Theorem 3.2 and Lemma 3.3. Write I_x for the module at x in an actual parent inflation, w_x=|I_x|, and let M be the number of nonsingleton module sites.

**Theorem A (full module erasure).** The ordinary deck determines the one-element-deleted set deck, up to Gamma, of the colored set of all M nonsingleton sites (with complete module types as their colors). In particular G is reconstructible whenever

    |Gamma| < 2^(M-1),

or whenever the labeled colored-assignment orbit size of one actual parent is smaller than 2^(M-1). No restrictions on the number or types of nonsingleton modules, apart from the established census hypothesis, are imposed.

For any nonempty proper subset of the nontrivial orbit-type labels, the projected colored-assignment orbit is also deck-determined. If it involves M_S nonsingleton sites, its size must be at least 2^M_S in a counterexample. The corresponding conditional stabilizer bound, proved below, gives further sufficient criteria.

**Theorem B (local exchange).** If there is a distinct ordinary same-deck mate, then for EVERY nonsingleton site v in the actual parent there exists a singleton site u in the same original skeleton orbit as v such that exchanging the modules between v,u yields that same-deck mate, up to isomorphism. In particular the exchange must preserve the ordinary edge count and degree multiset. Section 4 gives explicit numerical necessary conditions for the exchange. This does not say that an arbitrary exchange produces a mate.

These assertions do not address the unrestricted prime-skeleton case with no nonsingleton modules, or the exceptional exactly-one-size-two maximal module outside the cited census hypotheses.

## 2. Extract one full colored-set deletion deck

Fix a labeled K. Let Y be the set of pairs (x,F) where x is a skeleton site and F is a nonsingleton module type realized in the parent's original orbit of x. Gamma acts on the first coordinate, leaving the type label fixed. Encode a parent decoration as the subset

    C = {(x,I_x) : |I_x|>=2}  subset Y.

It has exactly M elements and contains at most one pair with a given first coordinate. Every site not represented in C is a singleton module. Thus knowing C up to Gamma determines the full inflated graph up to isomorphism. The parent counts per orbit and every eligible label are known, not assumed as additional input.

In the preceding Lie-transition note, the ordinary-deck-recognized consecutive module-deletion laws yield the induced-type jump E_(H,F) for every nonempty proper induced type H of F, in each specified orbit O. In particular choose H=K1 for every nonsingleton F. This exact invariant labeled law replaces one F module in O by a singleton, once per site with that label, keeping all other module labels intact. To recall the argument, for F→H'→...→K1, the matrix-unit identity

    E_(K1,F) = [E_(K1,H'),E_(H',F)]

computes its value on the uniform parent word orbit law from the shorter known law outputs, recursively. The ordinary card multiplicity of a direct deletion is divided out in its initial packet; the commutator then has coefficient one and creates exactly a single-site artificial replacement, not a physical multi-deletion ordinary card. This handles absent intermediate graph types by their zero initial source laws.

Under the set encoding, replacing exactly one F by K1 erases exactly one pair (x,F) from C, leaving every other pair unchanged. Sum the identified artificial orbit-law masses over all original O and every nonsingleton source type F in O. Each (x,F) in C contributes once, giving exactly the multiset of M shortened subsets C minus one element, up to Gamma. This is the standard one-element-deleted set deck on the finite coordinate set Y. The support being one-hot in x is a property of these particular subsets; the ambient action on Y need not have it for arbitrary subsets. No division by |F| or by the number of vertex subsets shrinking F to K1 is used at this stage.

This proves the extraction theorem. It differs from the earlier disjoint-pair result: all source types can use K1 as the same target in an orbit, because we encode a source label by a separate coordinate at each site and distinguish the baseline by absence of any such coordinate. A same-deck competitor has the same recognized skeleton, allowed coordinate alphabet, parent cardinality and the extracted orbit deck.

## 3. Parity, projections and arbitrary shared-target groups

Let mu,nu be uniform probability laws on the subsets of Y in the respective candidate orbits; write f=mu-nu. For any T subset Y with d=|T|<M, its orbit-averaged containment monomial evaluated at a parent is recovered from the erasure deck by summing the shortened evaluations and dividing by M-d, since every contained T survives exactly that many erasures. Hence every signed square-free moment of degree less than M vanishes. Any monomial with more than M coordinates has value zero on every candidate, because cardinality is M. The moment m(C) for the exact first parent C is nonzero if the orbits are distinct: it equals the mass of C in mu, since no other M-subset contains C and nu does not contain C. Thus the minimal full nonzero tests have exactly M coordinates. They specify one color at each of M distinct original sites because incompatible repeated site labels have product identically zero.

Expand indicators for all zero/one assignments on C's coordinates. Every proper-subset moment vanishes, so the signed marginals are m(C) multiplied by the sign from the number of zeros. Thus every positive-sign pattern is realized by the first orbit, every negative-sign pattern by the other, with half the 2^M patterns of each sign. Each orbit has at least 2^(M-1) distinct members. This is precisely the established Alon–Caro–Krasikov–Roditty minimal-test argument on Y, applied to the exact module erasure deck derived from ordinary cards. It yields the theorem and applies to an upper bound on either one actual orbit.

### Refined projection bounds

The coordinates Y are partitioned by original orbit and nontrivial module type, the source labels j=(O,F). Let t_j be the count of that source; every source has positive count. A selected artificial F→K1 law shortens only that source subset while keeping all other source subsets intact. For a proper nonempty collection S of source labels, choose a packet outside S and project it to S. This shows the exact Gamma orbit of the projected parent assignment; all entries project to that one orbit. No claim is made that different projections have canonical simultaneous alignments.

The parity test above uses exactly t_j of C's coordinates from source j. For any assignment pattern on the test coordinates in S, one may choose the parity of its extension by flipping a test coordinate of a source outside S (such a coordinate exists). Hence EACH full candidate projection contains at least 2^(sum_(j in S)t_j) different assignments. A smaller known projection orbit rules out the distinct mate.

The actual representative of the known projection gives another certificate. Fix it, and restrict f to that exact projection fiber. Each parent support in this fiber is one orbit of the stabilizer of the projection in Gamma. The fiber difference is nonzero, since the two full candidate orbits are disjoint and both attain the known projection. All individual erasure operators in the remaining sources preserve the fixed projection and have zero signed output. The same parity argument on the remaining coordinates, whose union has fixed total size M_R, gives each residual orbit at least 2^(M_R-1) members. Consequently an effective stabilizer of order smaller than this bound suffices for reconstruction. This generalizes the conditional test in the prior disjoint-transition note.

### General groups of labels sharing one baseline

The argument also permits a more general coalesced marked base. Within each original skeleton orbit choose disjoint GROUPS of type labels, each with one chosen baseline H, such that the artificial E_(H,F) packet is known for every other occurring label F of that group. This holds, for example, for a set of labels with a shared induced subgraph type H or for any balanced component from the Lie-transition note (including artificial reverse directions). A baseline may be absent in the parent. Keep all outside labels fixed and merge each group of labels to a distinct new mark; this marked base is recovered from any packet shortening within a selected group, since that mark is unchanged. Let J be its effective automorphism group on the merged sites. Encode each nonbaseline occurrence by the pair (site,nonbaseline label), in the ambient set of all eligible such pairs. The unrepresented group sites must have baseline H. Sum the separate replacement laws: the result is the full one-element-deleted deck of this colored set up to J. More than two labels may belong to one group; no source-label disjointness of potential site sets is required, only that the groups of labels within an original orbit be disjoint.

All preceding parity and projection bounds pass to this setting with M replaced by the total number of nonbaseline occurrences and Gamma replaced by J. If a baseline is absent the corresponding density obstruction can already give reconstruction; the extracted set deck and cardinality argument remain valid. This gives a choice of coalesced groups and baselines that can exploit induced comparabilities and balanced-component reverse laws without restricting to a matching of disjoint label pairs. The singleton baseline on all nontrivial types in each original orbit gives exactly Theorem A.

## 4. Every individual nonsingleton site must admit a mate-producing swap

Return to Theorem A with singleton baseline. Suppose the first actual parent C has a distinct same-deck mate, and set f=mu-nu as in Section 3. For any one element (v,F) of C take the literal pattern on the M coordinates of C having zero only at (v,F) and one everywhere else. Its signed marginal is -m(C)<0. Therefore some set C' in the alleged mate orbit realizes that pattern. Because C' has exactly M elements, it contains all M-1 retained elements of C and one other pair not in C.

The parent orbit-type census is the same for C and C'. Exactly one missing common label count is that of (O,F), where O is the original skeleton orbit of v. Thus the new pair is (u,F) with u in O. It cannot have u=v (that would put the erased coordinate back), and it cannot coincide in its first coordinate with one of the retained pairs (the actual inflated decoration is one-hot). Accordingly u was a singleton site in C. This is precisely the transposition of the module F at v with the singleton at u. It yields a graph isomorphic to the fixed ordinary same-deck mate. The argument applies separately for every nontrivial v. If even one such v has no admissible exchange preserving the known deck invariants, no distinct mate exists. It also shows that checking all finite exchange candidates for a single chosen v suffices for uniqueness against an actual parent (without assuming other mates are exchange-related in advance).

More generally for any subset of removed coordinates of C, every parity pattern of those zeros and retained ones is realized by its designated candidate orbit. When multiple types are removed their replacements can take each other's vacated sites, so this does not assert disjoint independent swaps for all simultaneous moves. The individual-site conclusion is exact.

### Explicit necessary ordinary edge-count test

Let A_K denote the adjacency matrix of K. Put q=w_v-1>0 and consider a singleton u in the same orbit. Swapping the module at v with the singleton changes the weight vector by d=q(e_u-e_v). Because the internal module edge-count sum stays unchanged, the change in the edge count of the inflated graph is

    d^T A_K w + (1/2)d^T A_K d
       = q[(A_K w)_u - (A_K w)_v - q A_K[u,v]].

Thus an admissible u necessarily satisfies

    sum_(x != u,v) A_K[u,x] w_x
      = sum_(x != u,v) A_K[v,x] w_x.

This equality removes the mutual adjacency term correctly whether or not u,v are adjacent in K. The edge count is an ordinary deck invariant. In particular if for a single nontrivial v no singleton site u in its skeleton orbit has this external weighted-neighbor sum equality, then G is reconstructible, even when the group order bound fails. The criterion is stated as a property of the actual inflation; it does not presume that w is a deck-derived individual labeling.

### Explicit necessary degree-multiset test

Assume the previous edge sum equality for a proposed u. For each other site x define the Laurent polynomial (in fact nonnegative exponents before shifting)

    P_x(z) = sum_(a in V(I_x)) z^(deg_(I_x)(a) + (A_K w)_x).

The full degree multiset is encoded by sum_x P_x. Let Aplus be the sites x distinct from u,v adjacent to u but not v in K, and Aminus the sites adjacent to v but not u. The external degree of every vertex in a module at x changes by +q for Aplus, by -q for Aminus, and by zero otherwise. The degrees of the moved nonsingleton module and singleton themselves stay the same as multisets: the edge-sum equality says their weighted adjacency to the complement of {u,v} agrees before/after, and the mutual contribution is still the size of their unchanged counterpart module.

Consequently the change in the whole degree-generating polynomial is

    (z^q-1) sum_(x in Aplus)P_x(z)
      + (z^(-q)-1) sum_(x in Aminus)P_x(z).

Equality to zero in the Laurent polynomial domain, using q>0, is equivalent to

    sum_(x in Aminus)P_x(z)
        = z^q sum_(x in Aplus)P_x(z).

This is a necessary condition for any such exchange to give the ordinary same-deck mate; it implies matching multiplicities of those outside degree distributions after a q shift, not just matching total neighbor weights. If every candidate u for a given v fails either the edge sum or this polynomial equality, reconstruction follows. Passing these tests is not sufficient to be a deck mate; higher ordinary invariants may still separate the candidates.

## 5. Earlier full-proof claim and primary-source status

A current prior-art search also found O'Shea and Wilkins, [Vertex-substitution framework verifies the reconstruction conjecture for finite undirected graphs, Information Sciences 654 (2024), 119858](https://doi.org/10.1016/j.ins.2023.119858), which explicitly claims a full proof. Its primary text was inspected at Theorem 4.2. Its specific theorem that the card-index matching permutation itself must be a parent graph isomorphism is false, as can be verified by an elementary example:

Take A=B=P4 with labeled edges 12,23,34 and let the card-index bijection pi swap 1 and 4 while fixing 2 and 3. For k=1 and 4 choose the path reflection phi_k=(1 4)(2 3); for k=2 and 3 take the identity. Then the ordinary cards, and also their vertex-substituted versions with the distinguished missing vertex restored as a universally marked position, are isomorphic under phi_k from k to pi(k). All the cardwise matching hypotheses of their Theorem 4.2 hold. But pi is not a graph automorphism: edge 12 maps to nonedge 42. Thus the claimed conclusion of that theorem fails, even though P4 itself is of course reconstructible. This is not a counterexample to Kelly–Ulam; it shows why that published proof does not establish the universal conjecture. It also identifies an error independently of the status of any informal critique.

Later primary work [Heinrich, Kiyomi, Otachi, Schweitzer, Interval Graphs are Reconstructible, arXiv:2504.02353](https://arxiv.org/abs/2504.02353), and the recent [Rutz distinct-walk-sequence preprint](https://aixiv.online/abs/2612.12018) address restricted classes. The unrestricted conjecture is not treated as resolved here.

## 6. Attribution, audit and limits

- The ordinary prime skeleton and orbit-type census are established by [Brignall–Georgiou–Waters](https://arxiv.org/pdf/1112.1509), read in full in the preceding campaign passes. Their Theorem 4.1 treats a missing immediate module card type in an orbit. We borrow all of their ordinary modular data, not claim a new proof of it. The extraction of a complete common-baseline colored-set deck via the induced-type jump law is a further reduction, not a priority-certified solution of their remaining hereditary case.
- Group set reconstruction and minimal parity trade support are classical: [Alon–Caro–Krasikov–Roditty (1989)](https://doi.org/10.1016/0095-8956(89)90016-6) and [Radcliffe–Scott (2006)](https://people.maths.ox.ac.uk/scott/Papers/actions.pdf). Colored group reconstruction under related notions of patches is studied in [Reconstructing Colourings of Finite Groups](https://publications.rwth-aachen.de/record/698365). The general binary-set support bound is an application of prior tools. The actual ordinary-card module erasure extraction and local exchange consequences are presented as these particular refinements without novelty or priority claim.
- [Sathiyabama–Monikandan, generalized-join reconstruction (2026)](https://doi.org/10.1016/j.disc.2025.114881) is related; accessible primary abstract and introduction reviewed, full text not accessed. Overlap with some inflation families is not excluded.
- The proof uses full labels of nonbaseline modules as coordinate colors, not just their sizes. The same original skeleton orbit is retained when relocating a missing source label. Artificial packet masses are obtained by actual matrix-unit operations on a fixed finite word space; the final erasure deck remains an ordinary group set deck, with exactly M entries. No multi-deletion parent cards, consistent unlabeled alignment, or overlapping one-hot coordinates in a nonzero moment are presumed. The conditional stabilizer uses a whole projected orbit representative, not just counts. The exchange test constructs mates only as necessary if a same-deck mate exists. Graph order, full degree sequence, and edge count are ordinary deck invariants. Equality of the numerical screening conditions does not prove a mate exists.
- Self-audited only; no independent review, formal verification, or priority certification. The general conjecture remains open and the new criteria are research-only under #2397 and the expired review waiver.
