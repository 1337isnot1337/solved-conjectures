# Kelly–Ulam: prime singleton-card extension and a neighborhood signature certificate

2 January 2027. Restricted reconstruction theorem and an exact ordinary-card certificate. Directly self-audited, not independently reviewed or formalized; no priority claim. General Kelly–Ulam remains open.

This uses Brignall–Georgiou–Waters's established modular decomposition results and their discussion of singleton deletion difficulties. It is complementary to the artificial [colored module erasure](ORDINARY-MODULAR-COLORED-ERASURE.md), since singleton deletions actually shorten the prime skeleton.

## 1. A skeleton-only sufficient condition for every proper inflation

Let K be a finite prime graph with at least five vertices; prime means that it has no nontrivial proper module. Call a vertex w of K extension-safe if:

1. L=K-w is prime of order at least four.
2. For every w' with K-w' isomorphic to L, every isomorphism K-w to K-w' extends to a skeleton automorphism of K sending w to w'.

The second property is equivalent to the conjunction that all such w' belong to the Aut(K)-orbit of w, and every automorphism of K-w is the restriction of an automorphism of K fixing w. To prove equivalence, compose any isomorphism with the restriction of an automorphism mapping w' back to w. Conversely both assertions follow immediately from the extension property itself. The property is invariant under skeleton automorphisms. The automorphism lifting test can also be expressed as requiring Aut(K-w) to preserve the known subset N_K(w): with the missing site fixed, that is exactly what is needed to preserve the incident edges when extending an automorphism.

**Theorem.** If K has one extension-safe vertex, every proper inflation

    G=K[I_x : x in V(K)]

by nonempty finite simple graphs, with at least one nonsingleton module, is reconstructible from its full ordinary vertex-deleted deck against arbitrary same-deck graphs. The module graphs may be arbitrary and may occur at any positions. The theorem does not assert reconstruction of the prime skeleton K itself as a graph from its own ordinary deck.

Established inputs: Brignall–Georgiou–Waters, [arXiv:1112.1509v2](https://arxiv.org/pdf/1112.1509), Theorems 2.1/2.6/3.2, Lemmas 3.1, 3.3–3.5 and Theorem 4.1. In particular prime versus decomposable is recognizable; for a decomposable connected/co-connected graph the prime skeleton is recoverable from the largest skeleton in the deck. Singleton module count is also recovered from the number of cards with different skeleton. With at least two nonsingleton maximal modules their complete module-type multiset per skeleton orbit is determined. With exactly one, its internal graph is determined by Lemma 3.4 or 3.5 as appropriate, but its position is not automatically determined. These are borrowed results, not independently reproved. Inflations of prime K of order at least four are connected and co-connected, because K and its complement are connected and each skeleton vertex has a neighbor and a nonneighbor distinct from itself. Prime modular decomposition is unique in this case.

## 2. Proof of the extension theorem

First suppose the actual parent has a singleton module at an extension-safe site w. Delete this singleton vertex in the original graph. The resulting ordinary card is an inflation of the prime graph L=K-w by its other modules. Consequently its unique prime skeleton is L, and its complete surviving module decoration on L is known up to skeleton isomorphism. It has precisely one fewer skeleton site than K, not merely fewer original graph vertices.

Any same-ordinary-deck graph has the same recovered prime skeleton K, by the established recognition result. A matching card isomorphic to this particular card cannot delete from a nonsingleton module: such a deletion would keep all the skeleton sites nonempty and its skeleton would remain K. It therefore deletes a singleton at some w'. The graph is then an inflation of K-w'. If K-w' were not prime, its modular decomposition would further shorten the skeleton (or give a degenerate disconnected or co-disconnected root), which could not yield a prime skeleton of order |K|-1. Thus K-w' is prime and isomorphic to L.

The isomorphism of these ordinary cards induces an isomorphism of the two prime skeletons K-w and K-w' matching all surviving module types. By extension safety it extends to an automorphism of K taking w to w'. The added modules at both missing sites are singletons; hence this extended skeleton map and the surviving module isomorphisms give a parent graph isomorphism. The parent is unique.

Now let O be the nonempty orbit of an extension-safe site. All its vertices are extension-safe. If any site of O is singleton, the preceding proof applies. Suppose instead every site of O has a nonsingleton module.

- If the parent has at least two nonsingleton maximal modules, choose a minimum-order module F within O. Every one-vertex-deleted type H of F is nonempty and has smaller order than the minimum; it is absent within O. The established Brignall–Georgiou–Waters Theorem 4.1 already reconstructs in this situation. Alternatively the previous full colored erasure result excludes a distinct mate because it would require swapping each nonsingleton site with a singleton in its own orbit; O has none. No new necessity of a singleton is claimed here because the classical hereditary obstruction suffices.
- If the parent has exactly one nonsingleton maximal module, O is necessarily a singleton orbit, containing w, and that is the inflated site. The deck has no card with prime skeleton type K-w: a nonsingleton deletion retains K, while a singleton deletion at w' outside O cannot yield this skeleton type, since K-w' is either not prime or not isomorphic to K-w by extension safety. A same-deck competitor also has exactly one nonsingleton module, since its singleton module count is known. If it were singleton at w, it would have a card of prime skeleton K-w, contradicting this absence. Thus its sole inflated site is also w. Its internal type is determined by the cited Lemma 3.4 or 3.5 (including the order-two case). The whole graph is reconstructed.

This proves the statement for all proper inflations. The use of the established recognition of K is why the theorem excludes the entirely prime parent.

### An unbounded illustration of a nonrigid extension-safe skeleton

Take a tree K with a degree-three central vertex and three internally disjoint arms of lengths 2,2,l, with l>=4. A connected tree with a proper module of size >=2 must have at least two leaves with the same neighbor: an outside common neighbor exists by connectedness, adjacent internal vertices would create a triangle, and two outside common neighbors would create a cycle. Hence the module members are independent leaves sharing their only outside neighbor. This tree has no such leaves, so it is prime.

Let w be the endpoint of the long arm. Deleting it leaves arms 2,2,l-1, still prime because l-1>=3. A card isomorphic to that connected tree must delete a leaf; deleting either short endpoint instead gives lengths 1,2,l, with a different multiset. Therefore w is the only equivalent deletion site. Both K and K-w have exactly the same nontrivial symmetry, interchange of the two equal short arms: the center is unique of degree three, the long arm has distinct length, and a rooted path has no symmetry fixing its root. This automorphism lifts, so w is extension-safe. K is neither rigid nor vertex-transitive. Also the global deletion orbit-preservation hypothesis used in the earlier single-module-size-two theorem does not hold here: deletion of the center allows swapping endpoints within either short path, which originally lie in different K orbits. The present theorem still covers every proper inflation of this K for every l>=4. This illustrates the criterion, not a novelty assertion about reconstructibility of particular inflated trees under all other known methods.

## 3. Weaker deck-derived extension test from any prime singleton card

The extension-safe hypothesis is convenient because it is independent of the decorations. One need not require every skeleton isomorphism to lift when the actual decorated card itself gives enough information to identify the missing neighborhood.

Suppose a proper inflation has recognized prime skeleton K, and the ordinary deck contains a card C whose prime skeleton L has order |K|-1 >=4. By the same argument as above this is a singleton deletion, and K-w is prime isomorphic to L for some w. The full decorated L in C is known. Write J_x for its module graphs, a_x=|J_x|, and fix one labeled model of the decorated L. Enumerate all isomorphisms

    phi : L -> K-w

for each w with K-w isomorphic to L, and form the possible missing-neighborhood subsets on L

    N(phi,w) = phi^(-1)(N_K(w)).

Every such pair produces an expansion of C by a singleton, joined to all vertices of J_x exactly for x in N(phi,w). Conversely every ordinary same-deck competitor must be an expansion of this very card with one of these subsets, because it has the recognized K, matches the card and deletes a singleton. Thus this is a complete finite candidate list, not a heuristic list of probable attachments. Different embeddings may give the same neighborhood set or isomorphic expansions. Quotienting the finite list by automorphisms of the decorated L is safe, as such a map extends to an isomorphism of the singleton-added graphs. Different parent expansions might also be isomorphic through maps not fixing the chosen singleton; we do not require a converse.

An upper bound on the number of candidate parent isomorphism types before using invariants is

    sum_(O of Aut(K) with K-w_O isomorphic to L)
       |Aut(L)| / |Stab_Aut(K)(w_O)|,

where one representative w_O is taken per eligible deletion orbit. For different w in one orbit, compose with a skeleton automorphism moving w to the representative. For the representative all isomorphisms form a torsor of cardinality |Aut(L)|, with a free action of its skeleton stabilizer (a pointwise identity on the remaining sites and the deleted site is the identity on K). Isomorphisms in each such orbit produce the same parent up to isomorphism. This is just an upper bound because further coincidences can occur after using the module decorations. When the extension-safe condition holds the sum is one, but the following filters can work when it is larger.

### Recover the missing-neighbor degree polynomial

The ordinary deck gives the edge count e(G) and the whole degree multiset. For a particular card C let

    d = e(G)-e(C),
    P_G(z) = sum_(v in G) z^deg_G(v),
    P_C(z) = sum_(v in C) z^deg_C(v).

The nonnegative integer d is the degree of the missing singleton. For a candidate neighborhood subset N of L, put

    Q_x(z) = sum_(a in J_x) z^deg_C(a).

Every vertex in J_x for x in N gains exactly one incident edge to the added singleton, and every other card vertex's degree is unchanged. The additional singleton has degree sum_(x in N)a_x, which must equal the known d. Therefore every genuine parent candidate satisfies the exact identity

    P_G(z)-P_C(z)-z^d = (z-1) sum_(x in N) Q_x(z).

The Laurent/polynomial domain has no zero divisors; division by z-1 yields the uniquely known polynomial R(z) for the sum on the right. The division is exact for the actual parent and any competitor. Coefficient of z^k counts the number of neighbors of the missing singleton having degree k in the card, with multiplicity. In particular evaluation at z=1 gives d, so this filter includes the ordinary edge-count test.

Thus if the neighborhood subsets with sum_(x in N)Q_x=R all lie in one decorated-card automorphism orbit (or are known to yield isomorphic expansions), the graph is reconstructible. This is a completely deck-computable sufficient certificate valid even if K-w admits nonextending automorphisms or several different deletion orbits give the same L. A simple stronger sufficient hypothesis is that the Q_x are linearly independent over the rationals; then the sum determines the subset itself. Pairwise distinct polynomials alone are not claimed to ensure subset-sum uniqueness.

### Additional ordinary-count filters

Since all proper induced subgraph counts are ordinary deck invariants by Kelly's lemma, one may compare their changes on these finite candidates without assuming the missing singleton is canonically identified. For example the triangle-count difference between G and C equals the number of edges in the induced subgraph on the union of modules J_x for x in N: a new triangle must contain the new vertex and two adjacent neighbors. This gives a second exact filter in addition to the degree polynomial; it includes intra-module and inter-module edges. Higher induced counts can similarly be evaluated on each candidate expansion. This is a finite certificate, not an assertion that these filters always separate every remaining candidate. The complete colored erasure deck and the forced exchange tests of the preceding note can also be checked on the finite list where the required census hypotheses apply.

The subset-sum condition is a property of the particular decorated card with its observed degree distribution, unlike the universal extension-safe skeleton criterion. Both are sufficient among all ordinary same-deck parents.

## 4. Prior art, audit and scope

- [Brignall–Georgiou–Waters, Modular Decomposition and the Reconstruction Conjecture](https://arxiv.org/pdf/1112.1509) was read in full in the earlier campaign and its concluding Section 5 was reread for this step. Their Theorem 4.4 is a single-size-two-module result under global orbit conditions; their first concluding question relaxes that to a single suitable deletion site, preserving original vertex orbits rather than necessarily extending each deletion automorphism. Our extension-safe condition uses actual automorphism extension, which can be stronger locally, but reaches arbitrary module decorations and multiplicities by combining a singleton card with the established missing-type theorem. Their hereditary obstruction already forces singleton modules in all relevant orbits of a counterexample; we credit it explicitly rather than claim it as new. The known skeleton and module-recognition statements all come from that paper and cited Illé work. No priority or strict inclusion relative to all earlier inflation criteria is asserted.
- The degree-neighbor identity is elementary degree-list counting. See [Myrvold, The degree sequence is reconstructible from n-1 cards (1992)](https://doi.org/10.1016/0012-365X(92)90053-I) for established stronger missing-card degree-sequence reconstruction. Here the full deck suffices. Its use on the finite prime-skeleton extension list provides a direct certificate, not a new general degree theorem. Other generalized-join and anchor work may overlap; [Sathiyabama–Monikandan (2026)](https://doi.org/10.1016/j.disc.2025.114881) primary abstract and introduction were reviewed in the earlier pass.
- Current [Rutz distinct-walk-sequence preprint](https://aixiv.online/abs/2612.12018) remains restricted. The claimed universal [O'Shea–Wilkins theorem (2024)](https://doi.org/10.1016/j.ins.2023.119858) was directly checked in the prior note: its Theorem 4.2 is false on a card-index permutation of P4, without contradicting Kelly–Ulam itself. Thus it does not establish a universal resolution. Priority for the present refinements remains unverified.
- The card's skeleton being prime and exactly one site smaller than K is essential; a nonprime K-w can collapse additional modules. The entire absent-card argument for the single nonsingleton case uses known unique deletion orbit, not merely absence of a selected card. Candidate embeddings use the *whole* decorated L, preserving internal module isomorphism types. Degree polynomial Q_x uses degrees in the actual ordinary card, not parent degrees or only degrees in the skeleton. The new vertex's polynomial contribution is exactly z^d. A degree-polynomial match by itself is not a proof of identical decks; it serves as a necessary filter whose unique remaining extension certifies reconstruction.
- No independent review or Lean verification occurred; neither the general conjecture nor all decomposable graphs are resolved. Research checkpoint only under #2397 and the expired review exception.
