# Kelly–Ulam: combined modular transitions and a cumulative parity bound

2 January 2027. Restricted reconstruction theorem. Direct self-audit only; no independent mathematical review, formalization or priority claim. The unrestricted conjecture remains open.

This builds on [ORDINARY-MODULAR-TRANSITION-DECK.md](ORDINARY-MODULAR-TRANSITION-DECK.md) and the established prime modular decomposition and orbit-type census of Brignall–Georgiou–Waters. It strengthens the one-transition bound by using several different module-deletion packets together.

## 1. Statement and exact deck setup

Assume G and its complement are connected, its prime modular skeleton K has at least four vertices, and it has at least two nonsingleton maximal proper modules. By Brignall–Georgiou–Waters, [arXiv:1112.1509v2](https://arxiv.org/pdf/1112.1509), Theorem 3.2 and Lemma 3.3, both K and the parent multiset of complete module isomorphism types separately in each orbit of Aut(K) are determined by the ordinary deck. The cards with skeleton K are precisely deletions in nonsingleton modules. We use these established results rather than assume a labeled deck. The one-nonsingleton size-two case is not included.

Choose p>=1 transitions (O_j,F_j,H_j) where O_j is an orbit of Aut(K), F_j is a nonsingleton module type occurring t_j>0 times in that orbit, and H_j is a one-vertex-deleted type of F_j. Within any one orbit O, the pairs of types {F_j,H_j} used there must be pairwise disjoint. Pairs in different O may reuse types without conflict. Write h_j for the parent number of H_j occurrences in O_j.

Coalesce the F_j and H_j marks in O_j into one new distinct symbol j, doing this for every j simultaneously; keep every other module type as an exact mark. The marked skeleton B is deck-derived: take any card in one chosen transition packet and perform these coalescences. This is valid because every selected transition changes only its F_j to H_j, and that change is erased by this marking. Let A_j be the sites with symbol j. The A_j are disjoint, with |A_j|=t_j+h_j. Let J be the image of the mark-preserving automorphism group of B on their union, preserving each A_j. The unknown C_j subset A_j consists of the F_j sites and has size t_j; A_j minus C_j are the H_j sites. The J-orbit of the tuple C=(C_1,...,C_p) determines the full inflated graph, since every other module label is fixed by B and an automorphism of B mapping the tuple extends to a graph isomorphism by choosing the corresponding module isomorphisms.

**Combined criterion.** If

    |J| < 2^(sum_j t_j - 1),

then G is reconstructible. It suffices to replace |J| by an upper bound on the orbit size of just one actual tuple.

**Projection and conditional criteria.** For every nonempty proper collection S of blocks, the J-orbit of the projected tuple C_S is known from the deck. If its size is smaller than 2^(sum_(j in S) t_j), then G is reconstructible. More generally, fix such a deck-derived projection, let R be the nonempty complementary block set, and let J_S be the effective action on the remaining sites of the stabilizer in J of that particular projection. If

    |J_S| < 2^(sum_(j in R) t_j - 1),

then G is reconstructible. This criterion also allows an upper bound for either one actual conditional orbit instead of the group size. With one transition only, the existing one-transition bound is recovered.

These are ordinary reconstruction assertions against arbitrary deck mates. In a counterexample each competing tuple orbit must reach the entire combined threshold, and each proper projection must reach its larger threshold below. No assumption that independent automorphisms exist on the different blocks is made.

## 2. The separate labeled deletion laws are determined

For each chosen j, its transition packet is recognized exactly by comparing the parent orbit-type histogram to each stable-skeleton card. Its one deficit in F_j and one increment in H_j identify the transition. The packet has a(F_j,H_j) copies per F_j site, where a(F,H)=#{v in F:F-v is isomorphic to H}; divide all multiplicities by this positive integer. Align the coalesced B in each card to its fixed model, retaining the actual F-versus-H marks on all A blocks. The only missing site membership is the changed one in C_j. Thus the resulting packet is precisely the multiset, taken up to J,

    {(C_1,...,C_(j-1), C_j minus {c}, C_(j+1),...,C_p) : c in C_j}.

The other C blocks are kept in the same shortened card, not projected away. Within an orbit of a shortened tuple the choice of alignment is arbitrary.

To use moments, consider for each candidate the uniform probability measure mu on its full labeled J-orbit. Define an unnormalized downward operator D_j on this measure by, at every full tuple, sending its mass once to each of its t_j shortened tuples in block j. It commutes with the J action, so its output is J-invariant. The total mass of its output at each orbit of shortened tuples is exactly the normalized-parent packet multiplicity of that orbit: this number is constant on all full tuples in the same orbit. A J-invariant measure on a finite J-orbit is uniform on it and is uniquely determined by its mass there. Consequently the ordinary packet determines the entire labeled output D_j mu. This does not assume that original unlabelled cards have a common vertex-level alignment.

If mu and nu are the respective orbit laws of two alleged nonisomorphic same-deck graphs, their signed difference f satisfies

    D_j f = 0   for every j.

These are simultaneous identities on the full tuple space, not just equality of its individual subset marginals.

## 3. Multiblock moment vanishing and the cumulative bound

Fix j, and fix all other subset assignments y. The operator D_j preserves y. Therefore the signed measures on the jth block conditional on this exact y (in unnormalized fibers) also have zero downward output. For a subset U of A_j of size d<t_j, sum its containment indicator against that output in the fiber. Any full tuple whose jth subset contains U contributes exactly t_j-d times its original mass because exactly that many deletions preserve U. Thus the signed sum of the same indicator against the original fiber is zero.

It follows that for every square-free monomial in all membership coordinates, its signed moment against f vanishes if in even one chosen block j it contains fewer than t_j distinct coordinates. Indeed, fix the other subsets and apply the preceding identity, multiplying by their fixed monomial value and summing over the fibers. This includes a monomial of degree zero in that block. More strongly it remains true when the monomial in that block is multiplied by any function of all the other blocks.

The two orbits are disjoint if the graphs are nonisomorphic, so f is not identically zero. Binary square-free monomials span all functions on the complete labeled membership cube; choose an inclusion-minimal coordinate set T with a nonzero signed monomial moment m(T). Put T_j=T intersect A_j. The fiber identities force

    |T_j| >= t_j   for every j,
    |T| >= sum_j t_j.

Expanding every literal indicator on the selected coordinates into factors x_i or 1-x_i, and using the vanishing of all proper-subset moments of this T, gives signed marginal m(T) times the sign from the number of zeros. It is nonzero on every one of the 2^|T| patterns, with half positive and half negative. Since positive mass comes from the first candidate orbit and negative mass from the second, EACH orbit realizes at least 2^(|T|-1) patterns on T and contains at least that many full tuples. This is the established minimal-test parity argument of Alon–Caro–Krasikov–Roditty, now with a cumulative lower bound on test size from the separate fiber equalities. It contradicts an upper bound smaller than 2^(sum_j t_j-1) for either orbit, proving the combined criterion.

For example one may maximize the sum of selected t_j over choices of pairwise-disjoint transition type pairs in each original skeleton orbit. This is a finite weighted matching problem on the graph of one-vertex-deletion relations between available module types, allowing an absent target as a vertex of weight zero. If any such matching has source-weight sum L with |Aut(K)|<2^(L-1), reconstruction follows, since |J|<=|Aut(K)|. The actual marked base group can give a sharper threshold; no claim about the complexity of finding it is made.

## 4. Proper projections and residual stabilizers

Let S be any nonempty proper selection of the blocks. Pick a packet j outside S. Every occurrence in that packet contains the whole C_S unchanged. Projecting to it therefore gives its J-orbit exactly, as one orbit; no reconstruction of each erased component is needed. The two candidate projections have the same orbit.

If f is nonzero, use the minimal T from Section 3. Every binary pattern on the coordinates belonging to the blocks in S is realized in EACH candidate projection: hold that pattern fixed and flip one selected coordinate of any block outside S to choose either desired sign of the full T assignment. Such an outside coordinate exists because t_j>0. Therefore each full projection orbit has at least

    2^(sum_(j in S)|T_j|) >= 2^(sum_(j in S)t_j)

different assignments. This proves the projection criterion. In contrast the full tuple has only the half-pattern lower bound. The extra factor of two on proper projections is essential and directly follows from allowing one outside bit to set the sign.

The known projected orbit also gives a conditional reconstruction test. Choose a representative y=C_S on the fixed B; every point of its orbit is attained by both parent tuple orbits, by the common projection result. Restrict f to this exact fiber. It is nonzero because the full orbits are disjoint, and its two supports are respectively orbits of the stabilizer of y in J: if two full tuples are group-related and have the same projection y, the relating group element fixes y. Normalize or leave the common nonzero fiber masses; the parity proof only needs a signed nonzero measure on disjoint supports, not normalized weights. The D_j identities for j outside S remain valid on this fiber because those operators preserve y. Apply the same moment and parity argument on the remaining blocks R, giving at least 2^(sum_(j in R)t_j-1) points in each conditional orbit. The effective stabilizer order on the remaining sites is an upper bound and is obtainable from the deck-derived representative y and B. This proves the conditional criterion.

The same principle can be applied to any known subset of blocks, even if its projection is not determined by all packets individually: the assertion here uses the explicit packet not changing it. This does not treat label pairs that overlap within an original skeleton orbit.

## 5. Refining a transition by marked-base orbits

Suppose p>=2. The projection onto any single C_j is known from a packet changing a different block. In particular its element counts t_(j,L) in every orbit L of J on A_j are known. Define h_(j,L)=|L|-t_(j,L). Each selected j-card has one and only one such count decreased by one, so by comparison to the known parent counts its deletion orbit L is identifiable. Dividing as before by a(F_j,H_j) gives the separate deletion packet for C_j intersect L, retaining all other sites. Orbits L within a block are named setwise by their positions in the fixed B; distinct alignments preserve them. Discard cells with zero F count, which are fixed empty. Thus the entire preceding theory applies to the disjoint active cells as new blocks. The cumulative source count is unchanged, but the proper-projection and conditional-stabilizer tests can be strictly sharper.

There is also a local density criterion: if for any active cell t_(j,L)>h_(j,L), reconstruction follows even if t_j<=h_j for the original full pair. For a nonzero signed f with these refined downward identities, fix a tuple where f has nonzero mass. Multiply an indicator for its exact assignments outside the chosen cell by the product of (1-x_i) over its h_(j,L) complement sites inside the cell. On the space of fixed cell cardinality this polynomial is the indicator of the chosen cell assignment times the outside indicator, hence isolates exactly the full tuple. But its cell degree is h_(j,L)<t_(j,L), so its signed sum vanishes by the fiber identity and expansion, a contradiction. Therefore a counterexample is downward-multiplicity-monotone even within these more refined, deck-derived orbit cells.

When p=1, the ordinary moment identity of the single transition recovers the per-orbit counts if t_1>=2 (degree-one monomials averaged over J), so the same splitting is possible then. If p=1 and t_1=1, no such claim follows from that packet alone. In every case the splitting is made only after recovering the parent counts; it is not an assumption of labeled deletion sites.

## 6. Sharpness in the abstract group-action problem

The combined exponential threshold cannot be increased universally from this packet information alone. For p>=2 let each A_j have two sites and t_j=h_j=1. Let J consist of tuples of local swaps of even parity, acting independently on the coordinate pairs subject to that single parity constraint. The tuples selecting one site in every pair fall into two J-orbits distinguished by total selection parity, each of size exactly 2^(p-1). If one block's selected site is erased, the two shortened tuples are J-equivalent: to correct the other blocks as needed, use that block's swap to adjust total parity invisibly. Each block packet is a single orbit entry, identical for the two parent orbits. All proper projection orbit sizes are exactly 2^|S|. This gives equality in both the combined and projected lower bounds.

This abstract example is NOT a counterexample to ordinary graph reconstruction. No claim is made that a prime modular graph realizes the abstract group and all required module/singleton deletion cards. It only shows that the operator argument by itself cannot exclude the equality case. Additional constraints from the unselected packets could still reconstruct.

## 7. Prior art, audit and limitations

Primary references: [Brignall–Georgiou–Waters, Modular Decomposition and the Reconstruction Conjecture](https://arxiv.org/pdf/1112.1509), especially Lemma 3.3, Theorem 4.1 and the hereditary-orbit discussion in Section 5; [Alon–Caro–Krasikov–Roditty, Combinatorial reconstruction problems (1989)](https://doi.org/10.1016/0095-8956(89)90016-6); [Radcliffe–Scott, Reconstructing under group actions](https://people.maths.ox.ac.uk/scott/Papers/actions.pdf), including group/colored configurations and feature constructions. The first primary text was reviewed in full in the preceding pass and its actual hypotheses are retained. The group-action work gives standard reconstruction and parity tools; no priority is asserted for those tools. The simultaneous ordinary-card extraction, cumulative fiber constraint and refined projection thresholds are the present extension. Current searches for colored group reconstruction and follow-up modular reconstruction did not establish priority; [Rutz distinct-walk-sequence preprint](https://aixiv.online/abs/2612.12018) remains restricted. Earlier [generalized join reconstruction](https://doi.org/10.1016/j.disc.2025.114881) may overlap particular classes; only the accessible primary abstract/introduction were reviewed. We do not claim the general conjecture resolved.

The labels F_j and H_j must be disjoint within any shared original orbit for the simultaneous marking to preserve every packet. All counting is over card occurrences and subsequent orbit multiplicities, not distinct unlabelled cards. The downward law retains the other blocks exactly; the zero signed output is obtained by lifting invariant orbit masses, not positing an unknown alignment. Minimality is inclusion-minimal over the entire cube, so all proper-subset moments vanish. The projection threshold uses a truly nonempty outside block, and the conditional test uses a verified full projection representative, not just cardinalities. The cell split uses parent counts recovered before packet separation. No claims about efficient canonical labeling, universal group separation or overlapping transition pairs are made. This is self-audited research under #2397, with no independent review or Lean verification.
