# Kelly–Ulam: reconstruction across a deletion-extendible skeleton

**2026-12-14 | Status:** Restricted reconstruction theorem for colored decks, transferable through an ordinary asymmetric anchor. Written proof and self-audit; no independent review or priority claim. The unrestricted conjecture remains open.

## Criterion

Let G be a finite simple graph with a named colored vertex-deleted deck. Split the palette into two nonempty sides R and H, both with vertices. In the induced graph H, choose an entire color-and-H-degree class B of size m>=2 satisfying the following condition:

> For every b,b' in B, every color-preserving isomorphism H-b -> H-b' extends to a color-preserving automorphism of H by sending b to b'.

Let S be G with just the edges between B and R erased. Its vertex colors, all vertices, and all other edges are retained. Let A be the image of its color-preserving automorphism group on the cross coordinates B x R. Both sets are invariant: R is specified by colors, and B is specified by a color and a degree in the induced H, which S preserves.

Then the colored deck reconstructs G whenever **|A| < 2^(m-1)**. In particular, no twin hypothesis on B or H is required, and rows of the original cross-edge array may repeat. A stronger instance-specific condition is that every other candidate orbit can be separated by a sum of averaged tests, each supported on fewer than m rows, as made precise below.

## 1. Extract the completed skeleton and partial arrays

Recover all color counts by averaging their occurrences across cards. Recover a fixed model of the induced H from a card whose missing color is on the R side. If a card deletes a vertex of H, the H-edge loss is its missing vertex's degree in H. Thus the missing color and H-edge loss together identify precisely the m card occurrences deleting from B.

Given one such card C, find any color-preserving isomorphism from its surviving H-side to H-b for some b in B. Pull back B-b to mark the surviving members of B, and use the H model to specify the missing vertex's H-neighbors in the card. These choices are unambiguous on the actual vertices of C: any two alignments differ by an isomorphism H-b -> H-b' that extends by hypothesis, hence sends B to itself and sends the neighbor set of b to that of b'. This is the reason for the stronger extension test rather than just grouping H vertices by equal deleted-card types.

In C, retain as data the original adjacencies of its marked B survivors to R. Erase them in the graph, add the missing vertex in its recovered H color with the just-recovered H-neighbors, and set all its R adjacencies to zero. This makes a complete copy of S. Fix a model of S once. For each C align the completed skeleton to that model. The saved cross-edge data now become a binary array with exactly one row missing, specified up to A. There are m such records counting card occurrences. If instead one chose different alignments of the completed skeletons, each record would differ by an element of A, so the following averaging is unaffected. This extraction can be done on the common deck of any same-deck competitor; in particular no full-graph isomorphisms, parent vertex names, or unobserved entries are assumed.

## 2. Recover every orbit-averaged test supported on a proper row set

Let x be the full unknown binary cross array in the fixed skeleton model. For a product F of literals x_(b,u) or (1-x_(b,u)), let U be its set of distinct rows b. Consider |U|<m. On a one-row-deleted record Y define the statistic

    sum over a in A such that the rows needed to evaluate F(aY) survive
        of F(aY).

It is well-defined on each A-orbit of records, because changing the representative reindexes the sum. For a fixed a, exactly m-|U| omissions leave the rows needed for its test intact. Thus summing this statistic over the extracted m records and dividing by m-|U| yields

    sum over a in A of F(ax).

This recovers not only presence tests but also tests for absent edges. It bounds the number of *rows* used, not the number of tested entries. It is enough for uniqueness that any two non-equivalent full arrays on the recovered skeleton be separated by a linear combination of such averaged tests, or just that the actual orbit can be separated from every candidate.

## 3. Logarithmic sufficiency, with no assumption on distinct rows

If two inequivalent arrays on S had the same deck, the difference of their uniform A-orbit measures would be a nonzero signed measure supported on at most 2|A| distinct binary arrays (their orbits are disjoint). A nonzero signed measure of this kind admits a product of at most floor(log2(2|A|)) coordinate literals with nonzero integral. Indeed, from the current support, repeatedly choose a coordinate taking both bit values and keep its smaller nonempty fiber. After at most floor(log2 M) choices starting from M support points, a single support point is left. The product is its indicator on the original support, giving the nonzero coefficient of that point. Under the strict size bound, the product uses fewer than m coordinates, and therefore fewer than m rows. Its orbit average has the same integral because both measures are A-invariant. This contradicts the invariants recovered above.

The rotation/reflection or other symmetry may permute rows and columns simultaneously; no independence between these actions is required. Once the array orbit is known, restoring the cross edges reconstructs G up to a color-preserving isomorphism of S.

## Consequence and comparison

Let H be a monochromatic cycle of length m>=5, let B=V(H), and let the disjoint-palette R side be any nonempty color-rigid graph. H-b is a path; an isomorphism of such paths maps the pair of endpoints to the pair of endpoints. These are exactly the two neighbors of the missing cycle vertex, so every path isomorphism lifts. The erased skeleton is the disjoint union of H and R and |A|=2m. For m>=5, 2m<2^(m-1), so **every arbitrary cross attachment** is reconstructible from the exact colored deck, including repeated rows. The bound follows at m=5 from 10<16, and persists since 2(m+1)<=4m for m>=1. H has no twin pairs at these lengths. This illustrates why the method is not just the previous twin-class orbit subdeck with a different bound.

With a unique asymmetric induced anchor in an ordinary graph, the same result applies to a named-shadow residue by stripping the aligned anchor from every card containing it, and then restoring the anchor from the shadow labels. The criterion concerns a fixed color split of that residue; it is not a claim that every graph has a working split or anchor.

## Audit and prior art

- When some H-b_i and H-b_j are not isomorphic, extraction still works: each actual card admits at least its own H-b alignment, and the hypothesis is applied only to existing isomorphisms. No transitive B-orbit is assumed.
- The statistic in Section 2 is invariant under the representative individually in each card. The denominator is m-|U| even when multiple literals lie in the same row or when possible omitted rows produce isomorphic records.
- Any original same-deck competitor has the same H model, the same computable H extension property and the same erased skeleton. Colored isomorphism after array recovery therefore suffices for graph reconstruction against arbitrary same-deck competitors.
- [Godsil and Kocay, Graphs with three mutually pseudo-similar vertices](https://doi.org/10.1016/0095-8956(83)90051-5), and [Graphs with Long Pseudosimilarity Chains under Consecutive Vertex Deletions](https://arxiv.org/abs/2609.00394) describe the obstruction of isomorphic deletions not lifted by sibling automorphisms. Requiring every deletion isomorphism to extend is stronger than just the absence of pseudosimilar vertices in B: even a single-card automorphism could fail to lift.
- [Alon, Caro, Krasikov and Roditty, Combinatorial reconstruction problems](https://www.sciencedirect.com/science/article/pii/0095895689900166) and [Radcliffe and Scott, Reconstructing under group actions](https://ora.ox.ac.uk/objects/uuid%3A8555d213-8675-47bb-b0e1-b8de5977c903) are prior art on reconstruction and logarithmic-size witnesses under group actions. The bounded test argument here is elementary; the graph-specific claim is the extraction of aligned one-row-erased records using the recoverable skeleton, with the budget measured in rows. See [STABILIZED-TWIN-CLASS-SUBDECK.md](STABILIZED-TWIN-CLASS-SUBDECK.md) for the different multiset route when one class consists of twins. Priority for this exact formulation is unverified.
