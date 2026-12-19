# Kelly–Ulam: prime-order threshold and fragment repair

**2026-12-15.** Restricted reconstruction criterion, continuing the [opposite-card alignment](OPPOSITE-CARD-COMPONENT-ALIGNMENT.md). Written proof and self-audit only. No general solution, independent review, formal verification, or priority claim.

## 1. The smallest group that can hide a full tuple

Let a finite group Gamma act diagonally on a tuple of m>=2 slots, each of which may be a different Gamma-set. Let x and y agree in orbit on every proper set of slots but differ in full orbit. Let p be the smallest prime dividing |Gamma|; the trivial group cannot give such a pair. For a set J of slots let Gamma_J be the common stabilizer of the x entries in J.

**Every step Gamma_(J+i) < Gamma_J is strict when i is outside J and |J|<=m-2.** Otherwise choose j outside J+i, and align y with x on all slots except i using that proper orbit. This changes neither the hypothesis nor the failure of full alignment. The orbit on all slots except j is also the same. Any map witnessing that orbit fixes x on J and sends x_i to the aligned y_i. The assumed equality of stabilizers means it fixes x_i, forcing full alignment, a contradiction.

A chain of m-1 such steps has every index at least p, by Lagrange's theorem. Consequently

    |Gamma| >= p^(m-1).

Moreover, if |Gamma| < (p+1) p^(m-2), then |Gamma| must equal p^(m-1): any larger step in any chain would force at least the right side, and any nontrivial terminal stabilizer would contribute a factor at least p. This refines the previous bound when the group order is odd, and classifies the smallest possible size window.

## 2. Rigidity at equality

If |Gamma|=p^(m-1), every chain of m-1 slot stabilizations has index p at each step and ends in the identity. In particular every singleton stabilizer Gamma_i has index p and is normal: the action of this p-group on its p cosets has transitive image of order p in the symmetric group on p letters, so its kernel is the index-p subgroup. Identify the orbit of each x_i with the additive group of the field F_p, with x_i named 0. The Gamma action on this slot is translation via the corresponding quotient map.

The combined quotient map embeds Gamma in F_p^m, since any m-1 singleton stabilizers already have trivial intersection. The image has size p^(m-1), hence is a linear hyperplane. Every coordinate omission projects it bijectively onto F_p^(m-1). Equivalently it is the kernel of a linear form

    c_1 t_1 + ... + c_m t_m

with each c_i nonzero. Conversely a zero coefficient would put a coordinate unit vector in the hyperplane and prevent injectivity under omission of that coordinate. Thus, at the smallest possible order, the only hidden invariant is a weighted sum over F_p (parity for p=2). There are exactly p full tuple orbits inside the product of the singleton orbits, and their proper projections all agree. This includes the even-flip example from the previous checkpoint.

## 3. When damaged fragments remove the entire ambiguity

Use the graph setup and recognition hypothesis of the previous note. The known exterior E is fixed as a template. For an intact component x_i let D_i(x_i) denote the multiset of its one-vertex-deleted fragments, retaining every remaining incidence to the individually named vertices of E and retaining internal colors and edges. The fragments may be disconnected. The map D_i is Gamma-equivariant and its values are multisets, not just sets.

Cards deleting in component i form a recognizable stratum. When a proper-view ambiguity is at the prime-order threshold of Sections 1–2, align its intact components with x on all other slots. The exterior alignment is **unique** because those m-1 components have trivial common stabilizer. Under this alignment the whole stratum of opposite cards is exactly D_i of the remaining component. The statement uses the residual fragment, rather than discarding it. Conversely matching these residual multisets for every i after their unique exterior alignments is sufficient for equality of the U-deletion cards: assemble each fragment with the known exterior and known intact components. No edge between different U-components has to be supplied.

For each i, the kernel Gamma_i fixing x_i also fixes D_i(x_i), by equivariance. Thus the map on the p possible i-slot values is equivariant under the cyclic quotient of order p. Either all p fragment multisets are equal, or they are pairwise different. To see this, if a nonzero translate has the same fragment multiset then that translate generates the quotient, so all do. The defect of a full tuple can take every value in F_p by holding the other slots at x and moving this one slot, because c_i is nonzero. We conclude:

- If even one component's labelled deletion multiset changes under a nonzero i-slot translation, the U-deletion deck separates all p full orbits.
- If every component's labelled deletion multiset is invariant under its slot translation, the U-deletion deck separates none of these p full orbits. This is a statement only about U-deletion cards. The other reconstruction data may separate the orbits.

In particular a component with an E-labelled reconstructible vertex deck always separates at the critical order. Two easy sufficient cases are an edge (the underlying edge is known from the projected component, and singleton fragments give the two vertex labels) and a regular component on at least three vertices. For the latter, each vertex label consists of its original color and its incidence row into the named E. Recover the parent label multiset from the deck by dividing label occurrences by one less than the component order, and recover the common internal degree from the total number of internal edges via ordinary double counting. On a selected card the remaining vertices of degree one less than the parent common degree are exactly the missing vertex's neighbors, and the label deficit supplies its label. Therefore that card restores the component with E fixed. No assertion is made that every reconstructible uncolored component has reconstructible colored refinements.

## Audit and source context

- The strictness proof uses two proper views, not an assumption that individual exterior alignments agree. At equality every chosen chain of m-1 strict drops uses the entire group order; no faithfulness assumption on the original action was needed.
- The nonzero-coordinate linear form is forced by all m-1-coordinate projections, not just by the number of possible tuples. A putative map on damaged fragments may permute vertices of the fragment but fixes the individually named exterior after alignment.
- In the critical graph application the intact exterior alignment is not presumed unique for general groups. It is unique only after fixing m-1 intact components at critical order. This is what removes any averaging of the fragment multiset under a residual stabilizer.
- The subgroup-height method is standard; see [Gill, Lodá and Spiga](https://arxiv.org/abs/2005.03942) and [del Valle, Gill and Spiga](https://arxiv.org/abs/2610.20077) on relational complexity. [Weinstein](https://msp.org/pjm/1975/57-1/pjm-v57-n1-p33-p.pdf) is direct prior art on reconstructing relative to colored blocks and on refinably reconstructible components. This note applies a critical-order argument to the particular opposite-card ambiguity. It makes no claim that the equality structure or its consequences are new to permutation-group theory.
- [Aravind–Monikandan](https://arxiv.org/abs/2601.00620) and [Dufresne et al.](https://arxiv.org/html/2604.16567v1#S3) treat the unrestricted graph reconstruction conjecture as open. The published and preprint claims surfaced in the campaign are not independently settled by this argument.

**Next obstruction.** Above the critical order, a nontrivial stabilizer of the intact components can fold different labelled fragment multisets into the same orbit histogram. An exact test should distinguish a genuine zero-one alignment ambiguity from information lost solely through this folding.
