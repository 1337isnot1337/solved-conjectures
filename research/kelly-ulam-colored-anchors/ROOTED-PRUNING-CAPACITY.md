# Kelly–Ulam: an unmatched-card barrier for arbitrary rooted decorations

**2026-12-16. Restricted checkpoint.** Extends the leaf-load capacity bound to entire rooted trees and explains why this replacement alone cannot improve overlap in the split-selector framework. It is not a bound for general graph pairs. Direct audit, no independent review, formal verification, or priority claim.

## Statement

Use an intrinsic set of t≥2 ports on a common bare core. The two parents have the same list of t distinct rooted decoration types, permuted by τ outside the core's induced port group Γ. Assume outside cards retain the core and its ports, no outside card matches a core-deletion card, and no core-deletion cards match each other across parents. This includes the oriented-subset selector by the [fixed-list recovery argument](ROOTED-PRUNING-OVERLAP.md#equality-pairs-full-overlap-count-and-spectra).

Let W be the total number of outside vertices, and U the unmatched outside-deletion count in either parent. Draw a directed edge T→R on the type list when deletion at some outside vertex of T leaves rooted remainder R in the list, and the transposition of the two initial ports multiplied on the left by τ lies in Γ. Edges point strictly down in outside order. If C ranges over weak components of this directed graph, let t_C,W_C,U_C be their type counts, outside-vertex totals and unmatched counts. Then

    W_C ≤ t_C U_C + binom(t_C,2),
    W ≤ t U + binom(t,2).

When Γ is the full alternating group and τ is odd, the positive-U equality lists in the second inequality are exactly the rooted stars of consecutive outside sizes U,…,U+t−1. At U=0 equality is the rooted-broom deletion list already classified in the preceding note.

Moreover, if the alternating port action on a largest weak component lifts as a group action on the core fixing all other ports, the [split-selector asymptotic lower bound](SPLIT-SELECTOR-OVERLAP-BARRIER.md) continues to hold:

    D ≥ n/L + (3/2)n log₂ L / L² − O(n/L²),   L=log₂ n,

where n is the graph order and D is the full number of unmatched cards.

## Exact accounting and the smallest matched prune

Let w(T) count the outside vertices in T and u(T) its unmatched deletion count. The [rooted pruning formula](ROOTED-PRUNING-OVERLAP.md) also works for an arbitrary Γ: the change to the rooted type histogram specifies the original type and its new remainder, and the only port permutations that can match the new lists are τ and, if a duplicate is created, τ times its transposition. Rooted isomorphisms of the original copy pair all eligible deletion occurrences with their detached pieces intact. Thus a vertex is matched exactly when its prune creates a directed edge in the definition above.

If T has at least one matched vertex, choose one whose descendant subtree, including itself, has minimum order among all its matched vertices. None of its proper descendants can be matched, as their descendant subtrees are strictly smaller. Therefore every matched vertex except the chosen one survives in its rooted remainder R. This gives the key inequality

    w(T)−u(T) ≤ w(R)+1.

It uses only survival of individual vertices, not whether their deletion remains matched after pruning; in general it need not.

In a weak component order the types by nondecreasing w, breaking ties arbitrarily. A directed edge always goes to a strictly earlier type. For the i-th type T_i, if all deletions are unmatched then w(T_i)=u(T_i); otherwise the key inequality and induction on i give

    w(T_i) ≤ ∑_(j≤i) u(T_j) + i−1.

The same proof can order all t types together. Summing either form gives the stated inequalities; summed within a component one obtains the slightly stronger weighted bound with coefficient t_C−j+1 on u(T_j).

## Equality when the full alternating action is available

Use the global ordering. Equality in W≤tU+binom(t,2) forces each individual bound to be tight, and all unmatched mass to occur at the first type, because all later unmatched counts have coefficient strictly below t. Thus the sizes are U,U+1,…,U+t−1, with every deletion of each type after the first matched. At U=0 the broom classification applies.

For U>0, every non-root prune of T_2 must give T_1, the only earlier type, so must remove exactly one vertex from its rooted component. Thus all outside vertices of T_2 are leaves and it is a rooted star; T_1 is its one-leaf deletion. Inductively, each leaf deletion of any later tree must give the immediately previous star (by size). If there is a vertex at depth ≥2, every leaf other than that vertex would leave a depth-≥2 vertex behind. Hence the tree would have just one leaf and would be a rooted path. Its deletion would still leave a path of outside order at least two, not a star. Thus all later types are rooted stars. Conversely the consecutive stars have no match at the smallest type, and every deletion of each higher type produces a duplicate and matches under the alternating action. This proves sharpness.

## The selector lower bound still applies

For edges of a weak component, the transpositions generate its full symmetric group since the edge graph is connected. For any two active transpositions s,u, their product belongs to Γ because (τs)⁻¹(τu)=su. Hence all even products belong to Γ, and no odd product of active transpositions belongs to Γ (multiplying by a fixed active transposition would force that transposition to lie in Γ). In particular each weak component has its alternating group realized on ports, with odd permutations supported there forbidden.

Write ℓ=max_C t_C. Summing the component inequalities gives W≤ℓ U+t(ℓ−1)/2. With b the core order, t≤b and D=b+U, this implies D≥n/ℓ+(1−1/ℓ)b/2. The split-action small-index argument in the preceding note depends only on the alternating action on an ℓ-element set, not on whether its generators form a path. Thus b≥(1/2)binom(ℓ,floor(ℓ/2)) when ℓ≥10; bounded ℓ gives a linear lower bound instead. Inserting the same central-binomial estimate and minimizing as in that note gives the displayed rate. This leaves open nonsplit lifts, repeated rooted types, distinct type lists, and core-card overlap.

## Prior art and audit

[Ivanov, arXiv:2608.11930v1](https://arxiv.org/abs/2608.11930v1) is prior art for parity cancellation by duplicate port types. [Anacker](https://doi.org/10.1016/0012-365X(88)90003-9) gives the classical trunk/tree-growth setting. Work on [rooted binary tree decks](https://doi.org/10.1016/j.ejc.2024.104076) uses leaf-induced shapes with suppression, not the complete descendant pruning and ordinary vertex cards used here. The root-pruning search did not establish priority for this capacity inequality. The earlier split-selector note supplies its explicit attribution to Dixon–Mortimer. Audit emphasized strict decrease along a prune, matching occurrences rather than types, the distinct-rooted-list hypothesis, and the fact that surviving matched vertices need not remain matched in the smaller decoration.
