# Kelly–Ulam: transition set decks and multiplicity constraints for modular inflation

2 January 2027. Restricted positive reconstruction theorem and a necessary condition for a counterexample. Direct self-audit only; no independent review, formalization or priority claim. The general conjecture remains open.

The [global twin threshold packets](ORDINARY-GLOBAL-TWIN-CENSUS.md) use repeated vertex classes. This note extends the transition-packet idea to arbitrary nontrivial maximal modules, using a substantial established modular decomposition theorem rather than imposing a twin or stable-degree-band hypothesis.

## 1. Established modular inputs

Use the notation of Brignall, Georgiou and Waters, [Modular Decomposition and the Reconstruction Conjecture, arXiv:1112.1509v2](https://arxiv.org/pdf/1112.1509). Their "interval" is a graph module. Let G be a graph for which both G and its complement are connected, whose unique prime modular skeleton K has at least four vertices and which has at least two nonsingleton maximal proper modules. Write G=K[I_x:x in V(K)], inflation of each skeleton vertex by its nonempty induced module graph. The present argument uses:

- Theorem 2.6 (credited there to Illé): prime versus decomposable is recognizable.
- Lemma 3.1 and Theorem 3.2: the prime skeleton of a decomposable graph is reconstructible from the largest skeleton among its cards.
- Lemma 3.3: if at least two maximal proper intervals are nonsingletons, the multiset of their induced isomorphism types, grouped by automorphism orbits of K, is reconstructible. Singleton counts are also known, including in each orbit by taking the orbit size minus its nonsingleton counts. The proof uses the full stable-skeleton packet and descending attribution of interval decks.
- The set of card occurrences D_K with skeleton isomorphic to K consists exactly of deletions in nonsingleton modules. By uniqueness of the prime modular decomposition, every such card is K[I'_x] with just one nonsingleton module shortened by the deleted vertex; singleton deletions strictly reduce the skeleton order.

These are existing results, not discoveries of this note. They are sufficient for the new reduction. The connectedness conditions exclude the previously solved disconnected/complement-disconnected cases. There is no claim that K is a quotient of true/false twins. Its modules may have arbitrary internal graphs.

The other previously treated cases (one nonsingleton interval of size at least three, and some one-size-two interval cases) are handled by the cited paper; we make no new inference here about its unrestricted one-size-two case.

## 2. A single transition yields a set deck

Fix an orbit O of Aut(K), two isomorphism types F,H with |F|>=2, and suppose H occurs as a vertex-deleted card of F. The number

    a(F,H)=#{v in V(F): F-v is isomorphic to H}

is positive and computable once F and H are known. Write t and h for the numbers of F and H modules in O, respectively, in the parent. Assume t>0; h may be zero.

**Theorem.** The ordinary deck determines an unweighted marked base B and the usual one-element-deleted set deck of a t-element subset C of its marked set A, modulo a known automorphism action J. The set A has size t+h. The orbit of C under J determines G. In particular, each of the following conditions suffices to reconstruct G:

1. t>h.
2. |J|<2^(t-1), or more generally the cardinality of the actual C orbit is <2^(t-1).
3. A known set-reconstructibility bound for the action J on A is strictly below t.

No claim of necessity for any individual inequality or of polynomial runtime is made. These are sufficient conditions against arbitrary ordinary same-deck graphs, not just against a separately promised inflation subclass.

### Packet recognition and extraction

By the established orbit-by-orbit module census in Section 1, the parent vector of module-type multiplicities on each orbit of K is known. For every occurrence in D_K, decompose it into the same prime K with its module labels. The type histogram in exactly one orbit has a deficit of one in a type F' and an increment of one in a type H' with |H'|=|F'|-1. The changed orbit and both types are unique, since the types have different orders, and all other counts agree. This recognizes the packet P_(O,F,H) consisting exactly of deletions in an F module in O that change it to H. Automorphisms of K preserve each of its vertex orbits setwise, so no naming ambiguity affects this recognition.

On every card in this packet, retain K, retain every module type as a vertex mark except that within O replace the marks F and H by the same special symbol. Outside O, F and H labels, if present, remain distinct. The marked graph thus obtained is independent of the deleted vertex up to marked isomorphism. It is the known base B; its special-symbol sites form A, consisting in the parent of all the t F sites and h H sites in O. Fix one model of B. Any alignment of an observed copy to this model differs from any other by a mark-preserving automorphism of B. Let J be the image of Aut(B) acting on A. It may be much smaller than Aut(K), and does not count elements in the kernel that fix all sites of A.

The unknown C subset A is the set of sites inflated by F; the other sites of A are inflated by H. All other decorations are already fixed by B. Thus specifying C modulo J specifies the full inflated graph G. The selected card gives, on that fixed B, the subset C minus one site, up to J.

For each F site c there are exactly a(F,H) deletion occurrences producing the transition c:F to H. They all give the same shortened decoration up to the allowed group action. Contributions add if different sites give the same shortened orbit. Dividing every packet multiplicity by a(F,H) consequently yields exactly one occurrence per c in C of C minus c, up to J. This is the standard multiset of one-element-deleted subsets of C under a group action. The integer division is exact; it is not a division by |F| unless all cards of F have type H.

A same-deck competitor inherits the same prime skeleton and orbit-type counts, the same transition packet and known marked B. Its full graph corresponds to another t-element subset of A under the same action J. Therefore proving uniqueness of the subset orbit proves ordinary graph reconstruction.

## 3. Density and parity proofs

For a subset U of A of size d<t, define its orbit-summed containment function on subsets X of A as

    I_U(X)=sum_(g in J) 1[gU subset X].

The value on C is obtained by summing I_U over the shortened set deck and dividing by t-d: every contained image of U survives exactly t-d site deletions, with the same group-element multiplicity. The values on the shortened cards are invariant under J, so no joint choice of their alignments is needed. This recovers every averaged square-free monomial of degree less than t in the membership indicator vector of C, and by expansion every averaged polynomial of degree less than t.

Suppose two different J-orbits of t-sets C,C' have the same recovered packet.

For the density criterion let Z=A minus C, so |Z|=h<t. The polynomial product_(z in Z)(1-x_z) has degree h. On an indicator vector of a t-set X, it equals one iff X avoids Z, which, since |X|=t, is equivalent to X=C. Its J average is positive on the orbit of C and zero on the orbit of C', a contradiction. This uses the complement of C solely in the proof of separation, not as a known set that has to be supplied to the procedure. For h=0 the only possible subset is A itself, also covered directly. Thus the precise sufficient inequality is t>h, not a bound on the total graph order or on |Aut(K)|.

For the small-orbit criterion let f be the difference of the uniform probability measures on the two distinct binary orbits. All its square-free moments of degree less than t vanish by the preceding counting. Pick an inclusion-minimal subset T with m(T)=sum_x f(x) product_(i in T)x_i nonzero, which exists because the indicator monomials span all functions. Necessarily |T|>=t. For each assignment of zeros and ones on T, expand its indicator as a product of x_i or 1-x_i. Every proper-subset moment vanishes by minimality, leaving exactly m(T) times the sign associated to the number of zeros. Half the assignments have positive marginal, half negative. Each orbit must therefore realize at least 2^(|T|-1)>=2^(t-1) distinct patterns. This contradicts an upper bound strictly below 2^(t-1) on either orbit size. It proves the claimed group order bound and the stronger one-parent orbit bound. The parity method is the established Alon–Caro–Krasikov–Roditty argument.

Finally, the extracted one-element-deleted subset deck contains every smaller deck by counting, so any action-specific set-reconstructibility bound less than t separates the subset orbits by its definition. This last conclusion imports known group-reconstruction bounds rather than asserting a new theorem about their optimal values.

## 4. Consequences for the hereditary-orbit obstruction

Brignall–Georgiou–Waters Theorem 4.1 proves reconstruction when a nonsingleton module F in O has a card type H absent from O. Their conclusion identifies the difficult remaining case (with at least two nonsingleton intervals) in which each orbit's type set is hereditary under induced subgraph deletion. That existence criterion is exactly the special case h=0 of the density theorem, since a transition to an absent type makes A=C.

The strengthened obstruction is quantitative. If an ordinary counterexample exists under our modular hypotheses, every skeleton orbit O and every nonempty downward transition F to H between module graph types must satisfy

    multiplicity_O(F) <= multiplicity_O(H)

whenever |F|>=2 and multiplicity_O(F)>0. This is a necessary condition even if Aut(K) has enormous order. The action J for every such transition must also admit an F-site orbit of size at least 2^(multiplicity_O(F)-1), unless the packet already reconstructs by an action-specific stronger bound.

The multiplicity monotonicity propagates down a vertex-deletion chain: every nonempty induced isomorphism type J_0 of F is reachable through successive single-vertex deletions, so its multiplicity in O must be >= multiplicity_O(F). If d(F) is the number of distinct nonempty induced subgraph isomorphism types of F, then necessarily

    |O| >= multiplicity_O(F) * d(F) >= multiplicity_O(F) * |V(F)|.

The latter inequality uses just one induced graph type for each order 1,...,|F|. Thus a module type which is repeated too often relative to its skeleton orbit rules out a counterexample. The first inequality is stronger when there are many nonisomorphic induced subgraphs of the same order. This strengthens mere hereditary support; it is not asserted to exclude every hereditary multiplicity pattern.

As an illustration of strict improvement over the absence criterion, let K be the tree formed from a star with k>=3 arms by subdividing each arm once. This tree is prime: a proper nontrivial module S would have an outside neighbor adjacent to every point of S by connectivity; an internal edge would give a triangle, and two outside common neighbors would give a cycle. Thus S would consist of at least two leaves sharing the same sole neighbor, impossible in this subdivided star. Its leaf orbit has k sites. Inflate k-1 of them by K2 and the remaining one by K1; all other sites are singleton modules. The prime inflation decomposition is unique, and there are k-1 nonsingleton modules. On every orbit the type support is hereditary (the leaf types are K1,K2), so the absence criterion does not apply. The skeleton is neither vertex-transitive nor rigid. In the leaf orbit the transition K2 to K1 has t=k-1>h=1, so the density theorem applies for every k>=3. This is an unbounded example of the additional criterion, not a priority claim about reconstructing this particular family by other methods.

## 5. Prior art and explicit scope

- The full primary paper [Brignall–Georgiou–Waters, arXiv:1112.1509v2](https://arxiv.org/pdf/1112.1509) was reviewed, including Lemmas 3.1/3.3, Theorems 3.2/4.1/4.4, Corollaries 4.2/4.3 and the concluding hereditary-orbit problem. Their cited predecessors include Dörfler (1972), Basso-Gerbelli–Illé (1993) and Illé on recognizability. The entire prime skeleton and orbit-type inventory are borrowed, not claimed new. The exact F-to-H marked set-packet extraction and multiplicity monotonicity are presented as refinements to their obstruction, with no priority assertion. In particular this is not a proof of all decomposable graphs.
- Group set and multiset decks are standard, including [Radcliffe–Scott, Reconstructing under group actions](https://people.maths.ox.ac.uk/scott/Papers/actions.pdf) and [Alon–Caro–Krasikov–Roditty, Combinatorial reconstruction problems (1989)](https://doi.org/10.1016/0095-8956(89)90016-6). The group-size proof is an application of this existing parity principle; the density proof is the elementary complement indicator separator.
- [Sathiyabama–Monikandan, On the reconstruction number of generalized join of graphs (2026)](https://doi.org/10.1016/j.disc.2025.114881) covers earlier lexicographic sum subdeck criteria. Its accessible abstract and introduction were reviewed in the previous checkpoint. Full text is not accessible in this pass, so further overlap is not excluded. The recent [Rutz distinct-walk-sequence preprint](https://aixiv.online/abs/2612.12018) is restricted; the general named conjecture remains unresolved in surveyed sources.
- The transition packet requires the orbit-type census of the parent, so the single-nonsingleton size-two case is not silently included. All F and H labels are merged only inside the chosen orbit; all other module types are retained as exact isomorphism-type marks. Because H is nonempty, the selected shortened skeleton stays K even for F of order two. Multiplicities count actual vertex-deletion occurrences, including isomorphic repetitions. Division by a(F,H) and t-d is justified by explicit survival counts, not by assuming distinguishable parent sites. All competing graphs share the same deck-derived marks and packet. Strict inequalities are used as written; equality is not silently treated as sufficient.
- Self-audited only, no independent review, Lean check or novelty certification. The unrestricted Kelly–Ulam conjecture and the remaining multiplicity-monotone decomposable cases remain open in this work. Research-only under #2397; not a main-publication candidate on its own.
