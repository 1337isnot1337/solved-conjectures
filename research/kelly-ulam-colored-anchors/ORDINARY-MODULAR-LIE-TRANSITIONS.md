# Kelly–Ulam: composed modular transitions and balanced-color symmetries

2 January 2027. Restricted reconstruction criteria, exact artificial transition packets and structural constraints on possible counterexamples. Self-audited only; no independent mathematical review, formalization or priority claim. The general named conjecture remains open.

This extends the [single](ORDINARY-MODULAR-TRANSITION-DECK.md) and [combined modular transition](ORDINARY-MODULAR-COMBINED-TRANSITIONS.md) results. Unlike the combined packet itself, the linear operator argument below does not require disjoint pairs of module types while deriving new transitions.

## 1. Known prime modular data and linear operators

As in the linked notes, assume G and its complement are connected, the prime modular skeleton K has at least four vertices and there are at least two nonsingleton maximal proper modules. By Brignall–Georgiou–Waters, [arXiv:1112.1509v2](https://arxiv.org/pdf/1112.1509), Theorem 3.2 and Lemma 3.3, K and the histogram of module graph isomorphism types in each orbit O of Gamma=Aut(K) are determined by the ordinary deck. The stable-skeleton ordinary cards are exactly deletions inside nonsingleton modules. These are prior results and not assumed for the excluded single-size-two case.

Fix a model of the labeled skeleton. Use a finite alphabet of all nonempty graph isomorphism types of order at most n=|G| (this can be restricted to the types needed for the operations). A word gives one such module type at each skeleton site. It determines an inflation, though an arbitrary auxiliary word need not have total order n. Words form an orthonormal basis of a real vector space V. A graph's word is known only up to Gamma; use the uniform probability vector mu of its orbit as the invariant representation.

For one fixed skeleton orbit O and two distinct alphabet symbols a,b, define E_(a,b) on a word as the sum of words obtained by replacing exactly one b in O by a, over all choices of the b site. It is an unnormalized operator: a word with m occurrences of b in O has output total mass m. Define E_(a,a)=N_a, multiplication by the number of a sites in O. Operators for different O commute. Operators for any O commute with the Gamma action because O itself is invariant.

At one site the operators are standard matrix units. Summing over sites gives, for operators in the same O,

    E_(a,b)^* = E_(b,a),
    [E_(a,b),E_(c,d)] = 1[b=c] E_(a,d) - 1[d=a] E_(c,b).

Here the bracket is XY-YX. One can check this by multiplying the single-site matrix units; operators on distinct sites commute and cancel in the bracket. Thus no general Lie algebra representation theorem is necessary.

If H is a nonempty one-vertex-deleted graph of F and the count of F in O is positive, E_(H,F) mu is determined by the ordinary deck. Indeed compare the parent type histogram with the stable-card histogram, select the transition F to H in O, divide by the number of vertices of F giving card type H, and lift the resulting orbit masses uniformly to labeled words. Both this law and the packet extraction were proved in the preceding notes. If the parent count of F is zero, E_(H,F) mu is known to be zero. All these operations are on the fixed skeleton K, not on hypothetical parent labels inside the original ordinary cards.

## 2. Commutators yield arbitrary induced-type jumps

**Theorem A.** For every F and every nonempty proper induced subgraph type L of F, in any specified skeleton orbit O, the vector E_(L,F) mu is determined by the full ordinary deck. It is the exact orbit law of shortening one F module to L in one site, counting each F site once, regardless of how many vertices were removed to obtain L or how many subgraphs of F have type L.

Proof: choose a deletion chain F=F_0,F_1,...,F_q=L with each F_(i+1) a one-vertex-deleted type of F_i. All types in the chain are nonempty, distinct by size, and within the alphabet. For consecutive transitions the conclusion holds by Section 1, even if an intermediate source color is absent in the original parent (then its output is zero). Inductively,

    E_(L,F) = [E_(L,H), E_(H,F)]

for any intermediate type H with F→H and H→...→L. Therefore

    E_(L,F) mu
      = E_(L,H) (E_(H,F) mu) - E_(H,F) (E_(L,H) mu).

Both inner vectors are already known, and the matrix-unit operators can be evaluated on arbitrary known labeled words. The output is exactly E_(L,F) mu by the algebraic identity, hence nonnegative despite the subtraction. It is independent of the chosen chain. This induction does not require the intermediate shortened graph to be an actual member of the original vertex deck. Nor does it multiply by counts of vertex subsets within F: the commutator cancels operations on different sites and retains the single-site replacement operator. QED.

For two same-deck parents write f=mu-nu for the difference of their uniform word orbit laws. The theorem equivalently shows that E_(L,F) f=0 for every induced-type jump above. Thus all of the single- and combined-transition criteria can use edges of the entire nonempty proper induced-subgraph order, not only its consecutive-size edges. For disjoint selected pairs, coalescing each pair to a new mark still yields the same base B on every artificial shortening, and E_(L,F) mu supplies exactly one deletion of an F site, with orbit masses instead of raw physical cards. No extra factor of internal deletion multiplicity is used for these artificial jump packets. In particular the weighted matching optimization in the combined criterion can be taken over the comparability graph of module types under proper induced inclusion.

## 3. An adjoint identity and equal-multiplicity reverse packets

For distinct F,H having a known downward jump F to H in O, write D=E_(H,F) and U=E_(F,H). Let t_F,t_H be the known parent counts in O. Both candidate orbit laws (and f) lie in the same fixed-histogram word subspace, so (N_F-N_H)f=(t_F-t_H)f. Since D f=0 and U=D^*, the matrix-unit commutator gives

    [U,D] = N_F-N_H,
    D U f = (t_H-t_F) f,
    ||U f||^2 = (t_H-t_F) ||f||^2.

In particular a nonzero f requires t_F<=t_H, another proof of the quantitative multiplicity condition in the preceding note. More importantly, when t_F=t_H=t>0, it forces U f=0 as well.

The last implication holds for any real vector in the fixed-histogram word subspace annihilated by D, not just a difference of graph-orbit laws. Therefore the *reverse* vector U mu is actually recoverable: solve the finite linear system D x=D mu over that subspace, known to be consistent, and evaluate U x. If a different solution is chosen its difference is killed by both D and U, so the value is identical. This is an exact existence algorithm over rational coefficients (the operators and known data are rational), not a claim of computational efficiency. The result equals the actual U mu and is nonnegative. The reverse operation increases one module type and need not produce any ordinary vertex-deleted graph. It is a deck-derived artificial recoloring packet.

Build, in each O, a graph on the module types occurring with positive multiplicity, joining distinct comparable types when their counts agree. Every connected component of this graph consists of types of one common multiplicity t, and both directed replacement operators for each edge have known output on mu by the preceding argument. Taking brackets along a simple path of distinct labels gives E_(a,b) mu for every ordered pair of distinct labels in that component, even if the endpoints are incomparable as graphs. The same is true for f with zero output. Once again it is the operator identity, not an assertion that the intermediate auxiliary graphs are ordinary cards.

Thus the preceding packet framework also applies to all ordered artificial transitions within a balanced component. For example when choosing pairwise-disjoint pairs for the combined criterion one may use any pair within such a component, even though neither graph type is an induced subgraph of the other. Every source has the same positive count t. If a graph has two same-deck parents, both inherit exactly the same balanced components from the known histogram.

## 4. Balanced components force a sign character on the possible mate

**Theorem B.** In a balanced component with s>=2 distinct labels and common multiplicity t, every permutation pi of its labels, applied simultaneously at all their sites in O while keeping every other label fixed, satisfies

    P_pi f = sign(pi)^t f.

Here P_pi is the signed-difference vector's linear permutation operator on complete words, and f is any difference of same-deck orbit laws. The components may have arbitrary internal module graphs, not only cliques.

It is enough to prove this for a transposition of two distinct labels a,b in the component. Both E_(a,b) and E_(b,a) annihilate f as shown above. Their exponentials, in either sign, fix f because every positive power annihilates it. At one site, on the two-dimensional subspace with ordered basis a,b, the product of elementary matrices is

    exp(e_(a,b)) exp(-e_(b,a)) exp(e_(a,b))
        = [[0,1],[-1,0]].

It fixes every other basis symbol. At the level of words, exp(E_(a,b)) is the product of the corresponding single-site exponentials over O, because its distinct-site summands commute. Hence the same three-exponential product is the tensor product of the displayed two-dimensional matrix on the affected sites, identity on sites outside O. It interchanges a and b everywhere, introducing a minus sign for each original a site. Every word in the fixed parent histogram has exactly t such sites. Thus the product is (-1)^t P_(a b) on that subspace. Applied to f, the product also equals the identity on f, proving P_(a b)f=(-1)^t f. Products of transpositions establish the formula for arbitrary pi. This is the elementary two-dimensional Weyl-element identity written explicitly.

Suppose the two parent graphs are nonisomorphic, so their word orbits are disjoint, and f is strictly positive on the first orbit and strictly negative on the other. Then:

- For t even, every label permutation in the component preserves each candidate graph's orbit. In particular simultaneously swapping any two distinct module types in the component must give an isomorphic parent graph, although the module labels themselves are different.
- For t odd, every even label permutation preserves each orbit and every odd permutation interchanges the two orbits. In particular if there is an odd balanced pair, the *only possible distinct mate*, up to graph isomorphism, is obtained by globally swapping that pair of module labels on O. Every odd permutation of that component must give the same other isomorphism type.

The label swap changes decorations but not the total graph order because the counts of the permuted labels agree. It can be tested by ordinary graph invariants. For example, let w_x be the size of the module at skeleton vertex x and A_K the adjacency matrix of K; the edge count of the inflation is sum of the internal module edge counts plus (1/2) w^T A_K w. Swapping equal-count module types does not change the internal sum. If d is the change in the size vector, the change in the total edge count is

    d^T A_K w + (1/2) d^T A_K d.

A nonzero value for *any* balanced-component label permutation rules out a distinct same-deck mate of that actual graph, regardless of parity, because every such permutation had to preserve the graph or exchange it with its same-deck mate. This is a test of a known or proposed inflation, not an assumption that the ordinary deck already labels w.

## 5. Factorial and divisibility constraints

Take all balanced components of size at least two in all skeleton orbits, with sizes s_i and common counts t_i. Their label permutations are disjoint actions (even if the same graph type name occurs in different O). Let

    P = product_i S_(s_i),
    chi(pi) = product_i sign(pi_i)^(t_i).

The label action on words in the fixed histogram is free: every moved label occurs at least once, so every nonidentity relabeling changes every word. The character formula gives P_pi f=chi(pi) f, so ker(chi) freely preserves each putative candidate word orbit. Its cardinality is

    L = product_i s_i!              if all t_i are even,
        (product_i s_i!)/2          if at least one t_i is odd.

Consequently L divides each candidate orbit cardinality, which itself divides |Gamma|. In particular L>|Gamma| or L not dividing |Gamma| suffices for reconstruction. If all counts are even there is no division by two; if multiple odd components occur the global factor is still only two because a pair of odd permutations together preserves the positive orbit.

A sharper deck-derived group may replace Gamma. Coalesce all module labels in each chosen balanced component to one new distinct mark, keeping all other types exact. This base B is determined by one known transition packet within any of the components (each component has at least one comparable edge, and the replacement does not change its coalesced mark). If there are no such components, the assertion reduces to the trivial bound L=1. Fix B. The set of candidate words with this exact coalesced base is one orbit of Aut_marked(B), by restricting the original Gamma orbit to the fixed base. Let J be its effective action on the union of all coalesced sites. Every label permutation above preserves B and the same support orbits in this fiber. The free ker(chi) action gives the necessary divisibility

    L divides |J|.

This can be stronger than an order bound and is computed before deciding the missing refined label assignments. It does not suppose that the label permutation group literally acts by skeleton automorphisms independently of the word; rather the invariant positive orbit makes each label-relabeling of an actual word realizable by some element of the marked skeleton group, and the free action counts the fiber orbit.

## 6. A prime-skeleton obstruction for a balanced component of multiplicity one

There is a further criterion which uses primality of K rather than merely its automorphism order. Suppose some balanced component has s>=3 distinct labels, each occurring exactly once in one orbit O. In an actual candidate word let A be their s sites. Other sites are partitioned by their original orbit and module type. Let b_(O',F) be the multiplicities in this partition, excluding the s selected sites. If

    product_(O',F) b_(O',F)! < s!/2,

then G is reconstructible.

To prove it, suppose a distinct same-deck mate exists. Theorem B with t=1 implies every even permutation of the s labels preserves the first candidate's orbit, and every odd permutation maps it to the other orbit. Because these labels are singletons within O, their permutation freely identifies a permutation of the s sites A. Therefore the subgroup Q of Gamma preserving A setwise and preserving every original orbit-type label outside A has image exactly Alt(A) on A. The inclusion of all even permutations follows from the preceding characterization of the candidate orbit, and an odd permutation in the image would make a graph isomorphic to its distinct mate, impossible. All elements of Q act on the outside sites within the stated orbit-type cells; their outside action group has order at most the product of factorials above.

If A is all of V(K), then Alt(A) acts on K and is transitive on unordered pairs for s>=3, making K complete or empty, contrary to its prime skeleton of order at least four. Otherwise let N be the kernel of the outside action of Q. It maps to a normal subgroup of Alt(A) because Q surjects onto that group. If the image of N were trivial, the quotient by N (the outside action group) would still surject onto Alt(A), whose order is s!/2, contradicting the strict factorial bound. Thus the image is a nontrivial normal subgroup.

The natural Alt(s) action is primitive for s>=3: for s>=4 it is two-transitive, and for s=3 it is regular of prime order. In a primitive action, orbits of any normal subgroup form a group-invariant partition, so a nontrivial normal subgroup of this faithful action is transitive (otherwise its orbits would be singletons, making the subgroup trivial). Accordingly N acts transitively on A and fixes the entire complement of A pointwise. Any outside vertex has identical adjacency to all of A, since it is fixed by N while A is transitive. Thus A is a nontrivial proper module of the prime K, contradiction. This proves the criterion without needing to classify the normal subgroups of Alt(s).

In particular a balanced component of three or more single-occurrence types cannot occur in a counterexample when all other orbit-type labels are singletons. More generally the factorial product limits how much freedom in the other decorations can conceal the types' induced alternating action. The product is determined by the parent orbit-type census. The argument does not apply to a two-label component, where Alt(2) is trivial, or to labels of higher multiplicity for which permutation of labels does not specify a unique point permutation.

## 7. Attribution and scope audit

- The ordinary modular input and remaining hereditary-orbit case come from [Brignall–Georgiou–Waters, Modular Decomposition and the Reconstruction Conjecture](https://arxiv.org/pdf/1112.1509), particularly Theorem 3.2, Lemma 3.3, Theorem 4.1 and Section 5, read in full in the earlier pass. The group packet and parity framework is standard, see [Alon–Caro–Krasikov–Roditty (1989)](https://doi.org/10.1016/0095-8956(89)90016-6) and [Radcliffe–Scott (2006)](https://people.maths.ox.ac.uk/scott/Papers/actions.pdf). The induced-type commutator extraction and balanced-label restrictions above refine that setup.
- Raising and lowering operators in reconstruction are established tools: [Stanley, Quotients of Peck Posets, Order 1 (1984), 29–34](https://math.mit.edu/~rstan/pubs/pubfiles/60.pdf) applies quotient-poset linear algebra to Lovász's dense edge-reconstruction theorem. This is edge rather than ordinary vertex reconstruction, and not the modular transition setting here. The matrix-unit identities, adjoints and two-dimensional exponential product are standard and proved directly in this note; no priority is claimed for them. The comparable abstract colored group-deck setting also appears in [Reconstructing Colourings of Finite Groups](https://publications.rwth-aachen.de/record/698365). Search did not establish priority for these specific modular consequences.
- The latest [Rutz distinct-walk-sequence preprint](https://aixiv.online/abs/2612.12018) is still restricted. Earlier generalized join results [Sathiyabama–Monikandan (2026)](https://doi.org/10.1016/j.disc.2025.114881) may overlap some restricted families, with full text not accessed. No universal resolution was found in the reviewed sources.
- All artificial vectors are defined on a single fixed labeled K and bounded finite alphabet, not on a sequence of arbitrary changing prime graphs. The transition operator is unnormalized per site, not per physical deleted vertex after the initial multiplicity correction; the commutator coefficient is exactly one. Reverse outputs are recovered only on equal parent count subspaces, with explicit kernel inclusion. The label-action argument uses a signed difference of disjoint uniform orbits with the same parent histogram, and sign preservation is only concluded on supports of such putative counterexamples. The group order criterion uses a free relabeling action on words, not a presumed subgroup of independently permutable positions. The final obstruction uses the primitive alternating action on singleton label sites and does not silently extend this to repeated labels.
- These are restricted reconstruction criteria, exact derived transition data and necessary conditions. They do not resolve general decomposable graphs or prime graphs. No independent review or Lean verification was performed. Under #2397 and the expired review exception, this remains a research checkpoint rather than a main publication.
