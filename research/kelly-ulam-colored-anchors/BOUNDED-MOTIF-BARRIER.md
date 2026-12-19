# Kelly–Ulam reconstruction: a connected barrier to bounded motif pair tests

**Status:** Working counterexample to a relaxation used for two-deletion matching, not a counterexample to the ordinary vertex-deck conjecture. The two ordinary decks in the construction differ. Direct written self-audit only. No independent review, formal verification, or priority claim.

The [two-deletion incidence reduction](TWO-DELETION-INCIDENCE.md) uses a family of degree-constrained factors indexed by the exact types of two-deleted cards, with adjacency and motif compatibility tests. The corresponding factors of a genuine reconstruction fit together, but a proposed family of locally compatible factors need not give a graph with the original deck. The following construction shows that the gap persists even if the inferred graph is connected, regular, and passes all motif tests of any prescribed bounded order, not just triangles and independent triples.

## The barrier

For every integer q at least three, there are arbitrarily large pairs of connected four-regular simple graphs G and H of the same order with these properties:

1. G and H are nonisomorphic, and their full vertex-deleted decks differ.
2. Index the cards of G by an arbitrary copy of the vertex set of H. Every unordered pair of indices can be assigned a two-deleted-card type from G so that for each type F its assigned pairs form a simple graph with exactly the degree demands r_(i,F) observed in the deck of G, counting occurrences of F after deleting one more vertex from card i.
3. The adjacency indicator inferred from the card edge-count identity is exactly the adjacency indicator of H. More strongly, if a pair of H is assigned type F, its actual two-deleted graph has the same counts of all induced motifs of order at most q as F. The parent motif counts and the single-card motif counts likewise agree between G and H. Matching the corresponding pairs also preserves counts of such motifs with up to two specified vertex images. Thus all the associated bounded-order inclusion–exclusion tests, including incidence at each omitted vertex and pair, pass.

No requirement is imposed that the actual two-deleted graph of H should be isomorphic to its assigned F; that is the gap this example isolates.

## Uniform local structure

Choose integers s=10q+10 and t=20q+20. Take any prime p greater than 10t^2, and use the additive group of residues modulo p as the vertex set. Let G have steps ±1, ±s and H have steps ±1, ±t. Both are four-regular simple graphs; step 1 makes them connected.

The coordinate map (a,b) to a+bs in G, or to a+bt in H, identifies every radius-(q-1) ball around zero with the same ball of the square lattice with its nearest-neighbor edges. To check this, all vertices in the ball arise from unit coordinate steps. Two different coordinate pairs in that ball cannot have equal images: a relation a+bs=0 modulo p with sum of absolute coefficients at most 2q+1 would first have to be zero as an integer, since its magnitude is below p; exact equality forces b=0 because s>2q+1, then a=0. The same argument with one additional unit step rules out any adjacency beyond the lattice adjacencies. Replace s by t for H. Translation gives the same assertion at any center.

For each short directed displacement, represented by a nonzero coordinate pair (a,b) with |a|+|b| at most q-1, match its value a+bs in G to a+bt in H. The representative is unique by the preceding injectivity, and negating a displacement negates both coordinates. This defines a bijection on the short displacement classes modulo sign. Extend it in any way to a bijection on all nonzero displacement classes modulo sign. All those not already matched have graph distance greater than q-1 from zero in both graphs. Call the resulting bijection phi.

## Bounded motif agreement with fixed roots

Consider homomorphisms from a graph of order at most q into G or H, either unrooted or with one or two of its labeled vertices required to go to fixed target vertices. Translate a fixed first target to zero in each graph, and if there is a second take its displacement to be related by phi, choosing the corresponding signs. A connected domain component with a prescribed root has all its images within distance at most q-1 of that root. If both roots occur in that connected component, a far displacement is impossible; a short displacement corresponds to the same lattice coordinate in both balls. The induced ball isomorphism therefore matches all homomorphisms for a connected rooted component. For a connected component with no prescribed image, designate one of its vertices and sum over its p possible images. All are equivalent by target translations, so the rooted count equality implies the unrooted count equality. Homomorphisms of disconnected domains factor across components even when images overlap. Thus all the stated homomorphism counts agree.

To pass to injective maps, partition the domain vertices according to their image and use the usual finite partition inversion. Identifying adjacent vertices creates a loop and then no maps into these simple graphs; identifying two prescribed roots with different prescribed target vertices also contributes zero. Quotient graphs without either defect still have order at most q and are among the domains already handled. Finally impose nonedges by inclusion–exclusion over the unused domain pairs to count induced embeddings. Dividing by the appropriate automorphism factors gives equality of motif copies where desired. As a result, counts avoiding one or two specified vertices agree as well: subtract copies using the forbidden vertices and add back those using both. The root-count argument applies to either particular target because both target graphs are transitive under translations, and it applies simultaneously to both when the pair is related by phi. This proves the motif agreement for parents, cards, and paired two-deleted graphs.

## Assigning exact types from G to pairs in H

For an unordered displacement class d of G, let F_d be the exact isomorphism type of G after deleting zero and a vertex of displacement d. Translations and reversal of the roles of the two removed vertices make the type well-defined modulo sign. At a fixed vertex of G there are precisely two vertices in each unordered nonzero displacement class, because p is odd. Thus the deck demands

> r_(i,F) = 2 times the number of displacement classes d with F_d=F,

at every card index i. This remains correct if several displacement classes give the same two-deletion type F.

For every pair of vertices of H with displacement class phi(d), assign it type F_d. The assigned pair graphs meet exactly the demands just stated, are simple, and partition all index pairs. For G, the missing pair's adjacency bit is one exactly for displacement class 1 or s; their images under phi are 1 and t. Also each card of G omits a degree-four vertex, and the formula |E(F_d)|=|E(G)|-8+a_d holds with that adjacency bit a_d. Hence the adjacency inferred by the factor method is exactly H. By the preceding rooted-count argument, the actual pair deletion from H agrees with F_d on every bounded-order motif used by the test. This proves the two relaxation claims even with full degree demands and without relying on an impossible pairing of repeated first cards.

## The actual decks differ

Let zeta be a primitive p-th root of unity. The circulant adjacency eigenvalues of G and H are respectively zeta^j+zeta^(-j)+zeta^(js)+zeta^(-js) and the same expression with t, for 0 ≤ j < p. If their spectra agreed, the eigenvalue of G at j=1 would equal some eigenvalue of H. It is strictly below four, so the matching index j of H would be nonzero. Reducing the exponents modulo p in the resulting equality gives an integer polynomial of degree at most p-1 vanishing at zeta and with zero constant coefficient. The minimal polynomial of zeta is 1+x+...+x^(p-1), so that polynomial must vanish identically. This forces equality of the two exponent sets {±1,±s} and {±j,±jt}. Equality would require t to be congruent to ±s, or st to be congruent to ±1 modulo p. The choices of s,t,p rule out all four possibilities. Hence the graphs have different spectra and are not isomorphic.

If their full vertex decks agreed, the derivatives of their adjacency characteristic polynomials would agree, by summing the card characteristic polynomials. The parent polynomials would then differ by at most a constant. Since both graphs are regular of degree four, both parent polynomials have four as a root, so that constant would be zero. This contradicts the distinct spectra. The example therefore does not challenge Kelly–Ulam, and already higher spectral information detects the difference.

## Attribution and use

[Bartha and Shuva, 2014, §5](https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/2014-4/04-bartha-shuva-final.pdf) provide the direct antecedent on exact two-deletion incidence, with additional hypotheses that force the incidences. [Dufresne et al., arXiv:2604.16567](https://arxiv.org/abs/2604.16567) survey reconstructible invariant methods. Lattice-ball comparison, homomorphism-to-induced count inversion, circulant diagonalization, and prime cyclotomic irreducibility are standard; the construction here combines them to exhibit a barrier even for connected four-regular candidates with arbitrary fixed bounded motif order. It does not exclude nonlocal motif orders, actual type isomorphisms, or spectral constraints. Exact priority is uncertain.

The written audit checked short displacements at the ball boundary, disconnected and multiply rooted motifs, roots under partition inversion, multiplicities of repeated exact two-deletion types, adjacency retained by phi, and the difference between spectra and complete ordinary cards.
