# Kelly–Ulam: opposite-card component alignment with a symmetric exterior

**2026-12-15.** Restricted reconstruction certificate. Written proof and self-audit only. No general solution, independent review, formal verification, or claim of priority.

## 1. Read joint component orbits from the opposite cards

Retain the recovered colored partition A/B from the [rigid-block erasure](RIGID-BLOCK-ERASURE.md). The induced colored graph on A is rigid. A chosen A-deletion card identifies its missing a and uniquely aligns its surviving A vertices. A B vertex's visible row means its old color and its neighbors in A-a. Choose a nonempty set U specified by a union of visible row types and put E = V(G) minus U. In particular E includes all of A. The choice of U is reproducible in every U-deletion card, since such a card contains all of the rigid A, which makes its row names canonical.

Find the components U_1,...,U_m of G[U] with their visible row colors, as read in the chosen A-deletion card. Assume their visible colored types are pairwise distinct and that no parent component type occurs as a component of a one-vertex deletion of any parent component. Equal-size, pairwise nonisomorphic components are a simple sufficient case of the latter condition. Recognition matters: a smaller fragment that happens to look like an intact component cannot just be treated as intact.

Any U-deletion card contains the whole colored exterior G[E]. Take a fixed representative and let Gamma be its color-preserving automorphism group. It fixes each A vertex, although it may permute many of the other exterior vertices. For a component U_i let x_i record its internal colored graph and every incidence into this fixed E, modulo internal vertex renamings that preserve its colors. This includes all incidences into a. Replacing the alignment to E by an automorphism of E acts on x_i. The same group Gamma acts on each such component record space, and on the tuple diagonally.

For **every proper set J of component indices**, the ordinary-deck data with its recovered colors determine the joint Gamma-orbit of (x_i) for i in J. Choose a U-deletion card whose omitted vertex lies in a component not in J. The recognition assumption lets us identify all intact components in that card and their indices; it identifies which index is damaged because just that full type is missing. Restrict to E and the indicated intact components, and read their incidences under any alignment of E to its fixed representative. This gives the promised joint orbit. No naming of vertices between unaligned cards is used. If the full tuple orbit is determined, the whole graph is reconstructed by adjoining the decorated U-components to E; there are no edges between different U-components.

## 2. Relative stabilizer certificate

Consider a tuple x in any finite product of Gamma-sets; they need not be the same set. Write Gamma_J for the common stabilizer of its entries in J. Suppose some set J satisfies

    Gamma_J = Gamma_all,    |J| <= m-2.

Then all proper subtuple orbits determine the full tuple orbit. To prove it, compare any y with the same proper orbits. Use the orbit of J to align y with x on J. For any other index i use the orbit on J together with i; it is still proper. There is an element sending x to y on those entries, so that element lies in Gamma_J. But this stabilizer fixes x_i, and hence y_i=x_i. This works for every omitted index.

For a usable deck-side version, choose a representative of the J orbit, compute its stabilizer K, and from each J-plus-i orbit extract the K-orbit of the allowed i entry. If all of those orbits are singletons the criterion is certified from the observed data, with no assertion about a guessed alignment. If one is not a singleton, the remaining proper joint orbits can still couple their choices, so this shortcut is not a converse.

As a uniform sufficient bound, start with Gamma and, while its current subgroup is larger than the stabilizer of the full tuple, add an entry it fails to fix. Each step is a strict subgroup drop of index at least two. Some J of size at most floor(log2 |Gamma|) therefore suffices. In the graph setup this gives ordinary reconstruction whenever

    m >= floor(log2 |Gamma|) + 2,

provided the colors are canonically recovered from the ordinary deck and the component recognition hypothesis holds. A sharper condition is the actual relative stabilizer test. One can also quotient by a common kernel of the actions if that kernel is known. With trivial exterior automorphism group, two readable components suffice.

## 3. Sharpness for the retained complete-component views

Let m>=2 and let the group of even binary vectors of length m act by coordinatewise flips. The all-zero tuple and the tuple with a 1 in just one coordinate are in different full orbits. Their restrictions to every proper set of coordinates are in the same orbit: use any omitted coordinate to make the required flip even. Thus order 2^(m-1) is already enough for failure when m is just one below the uniform sufficient bound.

This action is realized by a colored graph with a common erased card, not just a formal tuple. Use any rigid colored A, with a identified and G[A-a] rigid (the complementary three-armed tree from the earlier note works). In E outside A take pairs of marker vertices w_i^0,w_i^1, with a distinct old color for each pair, and a different color for vertices q_t indexed by even binary strings t. Join q_t to w_i^(t_i) for every i. Let there be no other incidences from these markers or q_t to A or between them. Every automorphism of E acts on each pair by a flip, and must preserve the set of even marker neighborhoods. Conversely every even flip extends uniquely to the q_t. The action on the marker pairs is exactly the claimed group.

For each i take a component of U consisting of an edge on p_i^0,p_i^1, with one old color for its two endpoints, different for different i and different from the exterior colors. Join p_i^b to w_i^b. Add the one edge from a to p_i^(t'_i) according to the chosen tuple t'. There are no other incidences. The two parity choices give identical a-deletion cards; in every proper complete-component view the even flips align them. They are nonisomorphic as colored graphs because any full isomorphism would have to flip an odd number of marker pairs. The construction uses supplied colors; it does not claim an ordinary-deck ambiguity.

The untrimmed U-deletion deck already separates these two colored graphs. A U-deletion card identifies the exceptional component by its old color and still retains one endpoint of that component. That endpoint's edge to its marker identifies the corresponding pair entry under any exterior map. Whether it is adjacent to a determines which side is selected, since exactly one of the two component vertices receives such an edge. Thus the surviving fragment reveals the orientation even in the exceptional component, and an isomorphism would again require an odd flip. This distinction is why the example is sharp for the trimmed view, not a counterexample to reconstruction.

## Audit and source context

- The selected projected rows are recognized using all of A on the opposite cards, even though their definition ignores the a-coordinate. The only use of the first A-deletion card is to learn the component system and its projected alignment. Slot types cannot secretly permute in a full graph isomorphism.
- A component record is already modulo internal renaming, so joint coherence only concerns the common exterior action. Individual alignments are not assumed to agree before the stabilizer test.
- In the group proof J-plus-i must be a proper set; this is the reason for the plus two in the sufficient threshold. For the sharp example the surviving fragment is deliberately discarded in the retained views and deliberately kept in the full-card distinction.
- [Weinstein, Reconstructing Colored Graphs, Lemma 5 and Theorem 8](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf) is direct prior art for rigid and small-automorphism-group colored exteriors. The group argument is an instance of the standard subgroup-height bound for relational complexity, as in [Gill, Lodá and Spiga](https://arxiv.org/abs/2005.03942) and related work of Cherlin. It is supplied here to make the exact heterogeneous component application transparent. No new general theorem in permutation-group theory is claimed.
- [Aravind–Monikandan](https://arxiv.org/abs/2601.00620) and [Dufresne et al., Section 3](https://arxiv.org/html/2604.16567v1#S3) treat the unrestricted graph reconstruction problem as open. Contrary claims and the limits of the source check are recorded in the earlier erasure checkpoint.

**Next test.** Retain the damaged component as an additional partial observation in each U-deletion card. Ask when its residual stabilizer breaks the same alignment ambiguity that survives every proper intact-component view. The sharp example gives a concrete positive case.
