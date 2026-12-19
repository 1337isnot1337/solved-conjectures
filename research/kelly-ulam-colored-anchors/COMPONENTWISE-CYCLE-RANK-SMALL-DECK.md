# Sublinear ordinary decks with bounds imposed per component

December 19, 2026. Kelly–Ulam #1643, supporting research. Written proof and self-audit only. No independent review, formal verification, or priority claim.

**Theorem.** Fix integers q≥1 and D≥2. Every n-vertex simple graph each of whose connected components has diameter at most D and cycle rank at most q is determined against arbitrary graphs by ordinary kept cards of order

    O_(q,D)(n^(1−2/(2D+1)) (log(2n))^(1/(2D+1)))

(or the full n-card if smaller). Neither the number of components nor the total cycle rank is bounded. The graph may have an arbitrary mixture of acyclic and cyclic components. For q=0 see [the forest bound](BOUNDED-COMPONENT-DIAMETER-FOREST-DECK.md), which gives a stronger exponent in D.

## A constant-size promise visible in both graphs

Use [the connected bounded-rank result](BOUNDED-CYCLE-RANK-SMALL-DECK.md) for its elementary structural facts. A connected graph of positive rank has a connected nonempty induced 2-core of the same rank, with only singly attached trees outside it. Conversely a connected induced minimum-degree-two subgraph of the same rank as its connected parent is its full 2-core: contracting that subgraph leaves a tree. In a diameter-D component of rank between 1 and q the core order is bounded by a constant B(q,D), by suppressing degree-two chains; each chain has length ≤2D+1 and there are at most 3q−3 for rank at least two. For rank one the core is a cycle of length ≤2D+1. A simple path uses at most the core plus two attachment paths of at most D vertices each, or lies entirely in one attachment. Take R=B(q,D)+2D+2 so the promised graph G has no induced P_R. Tree components obey this too.

Let H be any same-deck graph with at least (2q+1)R kept vertices, unless the full n-card already settles it. H is also P_R-free. Every connected component of H has diameter at most R−2 because geodesics are induced, and every chordless cycle has order at most R. If one component of H had rank greater than q, take q+1 independent chordless cycles there (they span the cycle space by splitting along chords). Connect each cycle to the first by paths inside that component of length at most R−2. The vertex union is connected, of order at most (2q+1)R, and its induced subgraph still contains those independent cycles. It is a type forbidden in G, because connected subgraphs lie in a single component of G. Hence every component of H has rank at most q. In particular every positive-rank 2-core of H has order at most B'=B(q,R−2). We do not infer that H meets the diameter-D promise.

## Compare the highest differing rank

If the multiplicities of connected component types differ, let r be the highest rank at which they differ. Any statistic counted by connected configurations cancels identically on higher ranks. If r=0, equality of connected P_(D+2) counts, after cancellation, rules out greater diameter among H's tree components. The proof of the [forest bound](BOUNDED-COMPONENT-DIAMETER-FOREST-DECK.md) uses only the equality of connected configuration counts and therefore applies to these two forests, with test cutoffs based on the original n (each forest has total order at most n). Alternatively, the forests have the same order after higher components cancel. That proves their equality and rules out r=0.

Now let r>0 and choose any core type K for which the multiplicities of rank-r components with that core differ. Each embedding of K in a rank-r component maps onto its full core, and lower rank components have no copy of K. Higher rank components may contain K but cancel. A further consequence is that rank-r components of H with core K cannot have an attachment of rooted height >D. If such a component exists, the full K and the initial segment of length D+1 of a path into that attachment give a connected induced witness of order ≤B'+D+1. In each rank-r occurrence the marked K is necessarily the full core. Thus no rank-r component of G contains this witness and lower ranks cannot contain it either. Higher ranks cancel, contradiction. This argument only needs to verify heights at the selected rank and core. In G all attachment heights are at most D by its diameter promise.

## Distinguish components with one selected core

Label the pattern K. For any rank-r component of core type K, each labeled embedding of K gives a tuple of rooted attachment types in those positions. Call this an oriented component type A (the root of each attachment is the corresponding core vertex). A tuple together with K determines the original unrooted component. Each component contributes a total of |Aut(K)| embeddings, and at most a=B'! distinct oriented types. Thus the vector of signed differences Δ(A) of embedding multiplicities is nonzero for the chosen core, and the orders s(A) of its distinct nonzero entries sum to at most 2an.

A coordinate test picks one position in K, and counts induced connected rooted subsets containing its image and no other core vertices, of a prescribed rooted type. This measures rooted counts in that one attachment. The size coordinate s(A) is the sum, over all positions, of the endpoint-rooted path counts of orders 1 through D+1. Each component vertex occurs in exactly one attachment, with one path to its root. As in the connected result, sums of products of coordinates are deck-visible: choose a labeled embedding of K and one subset for each test, then group by exact induced union. The union is connected and its type allows enumeration of all spanning configurations; overlap is allowed. The needed order is at most |K| plus the sum of the test orders. These formulas apply as isomorphism-invariant statistics even on higher-rank components, where no interpretation as the full core is needed because all such terms cancel.

Choose b≥1. If all differing unrooted components of this core have order at most b, use the ordinary connected count of a largest differing one F. In rank r any copy of F forces its own full core K to be the parent core. Larger types of this core cancel and smaller or same-size other types do not contribute. Higher ranks cancel and lower ranks cannot contain F. The count difference is nonzero, contradiction for k≥b. Equivalently this case occurs exactly when there are no nonzero oriented differences of order >b, since each oriented type determines the underlying component and is realized a fixed positive number of times per copy of it.

If there is a differing oriented type above b, choose a smallest such A0. For any other differing oriented type A above b, some tuple position differs as a rooted tree. By [size-adaptive rooted separation](SIZE-ADAPTIVE-TREE-DECK.md), there is a rooted coordinate X_A distinguishing that position from the corresponding position of A0 at order at most F_D(s(A)), since both rooted trees have order ≤s(A). Use

    Z(T)=prod_(i=1)^b (s(T)−i)
         ·prod_(A≠A0, s(A)>b, Δ(A)≠0) (X_A(T)−X_A(A)).

This kills all differing types except A0, where it is nonzero. Therefore its weighted sum differs, but the coordinate identity detects this from kept cards of order at most

    B'+(D+1)b+sum_(A≠A0, s(A)>b, Δ(A)≠0) F_D(s(A)).

Write δ=2/(2D−1), β=1/(2D−1). For s>b use F_D(s)≤C_D s^(1−δ)(log(2s))^β≤C_D s b^(−δ)(log(2n))^β. The order sum is bounded by the 2an size budget. Taking b=ceil(n^(1/(1+δ))(log(2n))^(β/(1+δ))) makes the total order O_(q,D)(b). Include the constant recognition cutoffs and the less demanding forest cutoff. This proves the theorem for an unrestricted mate.

## Sources and audit

The core argument builds on the preceding connected bounded-rank result and the diameter-stratified forest result. [Groenland–Johnston–Scott–Tan](https://doi.org/10.1007/s11856-025-2858-3) give primary smaller-deck and center-anchor context. [Spinoza–West](https://doi.org/10.1002/jgt.22409) treat component structure for maximum degree two and cite Manvel on near-full-deck recognition of unicyclic graphs, which differs from reconstructing arbitrary mixtures of bounded-rank components from sublinear kept cards. Focused searches combining induced smaller decks, cycle rank, and bounded-diameter components did not identify the exact theorem; priority remains unverified.

Checked the connected witness for excessive rank, why induced unions cannot falsely combine components, cancellation before using any rooted interpretation, the attachment-height witness for an unrestricted mate, signed oriented multiplicities, the all-small exception, and the size-adaptive exponents. No computation or formal verification. This is a restricted theorem, not general Kelly–Ulam. No main PR pending independent review of a consolidated package.
