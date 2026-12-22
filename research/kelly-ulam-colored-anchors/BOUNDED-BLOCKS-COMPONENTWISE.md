# Componentwise bounded blocks from sublinear ordinary decks

December 19, 2026. Supporting Kelly–Ulam research, #1643. Written self-audit only. No independent review, formal verification, or priority claim.

**Theorem.** Let B≥2 and D≥2, h=floor(D/2), R=2+D(B−1), and L=32 B!. A graph whose components each have diameter at most D and all of whose blocks have order at most B is determined against arbitrary graphs by ordinary k-cards if k is at least the smaller of n and

    ceil(B(R+D+2) + L^(h+1) n^(1−1/(h+1))).

Here a bridge is a block of order two. In particular the order is sublinear for fixed B,D and, with B fixed, uniformly for D≤c_B sqrt(log n) for some c_B>0. There is no bound on component sizes, number of components, or total number of blocks. This extends the connected theorem; the connected theorem has a stronger exponent when its narrower hypothesis applies.

## Bounded-block recognition in arbitrary mates

Use the short-ear witness and signed saturation identity from [the preceding note](BOUNDED-BLOCKS-SATURATED-ANCHORS.md). Both apply componentwise and require only the absence of P_R and of induced 2-connected types of order between B+1 and B+R. They hold in the promised graph: any graph path uses a chain of at most D blocks, taking at most 1+D(B−1) vertices, and every induced 2-connected subset lies in one block. Thus the ordinary same-deck mate is also P_R-free and has blocks of order at most B. Its incidence paths use at most R−2 blocks by the geodesic bound. Counting full-block incidence paths by saturation up to that length detects the maximum number of blocks on such a path, and this maximum is at most D in the promised graph. Consequently it is at most D in the mate. We need not infer that the mate has the same ordinary graph diameter. We also do not require connectedness.

Here and below an incidence path joins two original vertex nodes of the vertex–block incidence forest. Choose an ordered list of blocks, endpoints and intersection vertex labels forming a simple path. Every chosen block is required to be a full block by saturation: expand each full-block indicator over higher eligible induced sets with the local signed coefficients. The exact induced union still determines the count, and the extensions can only add up to B vertices per block. In particular all of these configurations have connected union; their contributions are additive over graph components.

## Descend by incidence diameter

If component multiplicities differ let e be the largest number of blocks on a diameter path of any differing type (half the diameter of its incidence tree). For e=0 the residual difference is confined to singleton components, detected by order. For e>0 use all oriented saturated paths with e blocks. Components with larger incidence diameter cancel by type in every such configuration count. Smaller ones have no anchor. In a component with incidence diameter e the path midpoint is its canonical center, either a vertex for even e or a block for odd e. The rooted height at a vertex center, and of each outward graph rooted at a port of a block center, is at most floor(e/2)≤h.

For even e, use the single rooted graph at the center. For odd e, choose a central block type K at which the component multisets differ, and use only paths with that midpoint type. Mark an embedding of a fixed labeling of K onto the central block independently of the path orientation. The centered type A is then its ordered tuple of outward rooted graphs. In both cases a centered type determines the underlying component, and each underlying component contributes at most B! distinct centered types, realized with positive multiplicities of anchors. Hence the difference Δ(A) of anchor counts has nonempty support and

    sum_(A with Δ(A)≠0) s(A) ≤ 2 B! n,

where s(A) is the order of the underlying component. This charges a type only once, irrespective of its number of paths.

## Test differences

An ordinary coordinate at a center or an ordered port counts a connected induced rooted test, excluding all other central-block vertices if applicable. Each tested set lies in the intended rooted piece. The size coordinate s(A) is the sum of counts of saturated incidence paths of lengths 0 through h from the root of each piece, avoiding other ports. There is one path to every vertex of that piece. Sum over the ports in the odd case. Each size factor costs at most 1+Bh vertices. Sums of products of coordinates over anchors are visible from the ordinary deck by expanding saturation and grouping by exact induced union. The base anchor costs at most BD vertices; each test adds at most its own order or saturation cost. All unions are connected through the base anchor. The formulas remain isomorphism-invariant on larger-diameter components, even when their anchors are not central, which justifies the earlier cancellation without assuming all occurrences are central.

Use the [preceding rooted separation bound](BOUNDED-BLOCKS-SATURATED-ANCHORS.md). Its constants can be chosen uniformly as f_t(N)≤L^t N^(1−1/t) for t≥1, N≥1. Indeed, f_1≤B. At t≥2 in that proof take b=ceil(N^((t−1)/t)). The budget of 2B!N on signed-support sizes bounds the adaptive test sum by 2B!L^(t−1)N b^(−1/(t−1))≤2B!L^(t−1)N^((t−1)/t). The anchor and size-factor cost, including integer rounding and the all-small branch cutoff, is bounded by (4Bt+4)N^((t−1)/t). The sum fits L^t. The N=1 case is also trivial.

Now fix the present cutoff b=ceil(n^(h/(h+1))). If all differing component types at the selected diameter and center (block type if relevant) have order ≤b, choose a largest differing F. Count copies of F with one of F's longest incidence paths marked and all its path blocks required to be full via saturation. In F itself the count is positive. In any other component of the same incidence diameter a detected path marks its center; hence in the odd case the target block type is enforced. Higher incidence diameters cancel, lower cannot contribute, and within the chosen group all larger differences vanish. At order |F| only its own type contributes. Thus this count distinguishes at cost at most b+BD. Saturation matters: without it a partial copy of a central block could be falsely assigned to this center type.

Otherwise choose a smallest differing centered type A0 above b. For every other differing centered type A above b choose a coordinate X_A at a differing rooted piece, distinguishing A0 and A at order at most f_h(s(A)), since both rooted pieces have order at most s(A). Use the polynomial in the local counts

    prod_(i=1)^b (size−i) · prod_(A≠A0, s(A)>b, Δ(A)≠0) (X_A−X_A(A)).

Only the target contributes to its signed sum. The sum is visible from the deck at order at most BD+(1+Bh)b+sum_A f_h(s(A)). Use f_h(s)≤L^h s b^(−1/h) on the large support and the size budget above. Since n b^(−1/h)≤n^(h/(h+1)), and b≤2n^(h/(h+1)), the cost and all recognition bounds fit the displayed cutoff. This contradicts same-deck equality.

Uniformity for growing diameter follows from L^(h+1)n^(−1/(h+1))→0 uniformly if D≤c_B sqrt(log n) with, for example, c_B=1/(2 sqrt(log L)); the additive recognition term is O(B²D) and sublinear. Full-card fallback handles the small orders.

## Prior art and audit

[Krishnamoorthy–Parthasarathy (1981)](https://doi.org/10.1017/S1446788700017201) already use the central block or cutpoint of a block-cut tree in classical full-deck reconstruction; priority for that structural idea is not claimed. [Greenwell–Hemminger](https://doi.org/10.1007/BF01838185) and [Groenland–Johnston–Scott–Tan, §2.2 and §5.4](https://doi.org/10.1007/s11856-025-2858-3) supply the maximal-subgraph and center-anchor background. This result combines the smaller-deck signed saturation and size-adaptive tests to compare arbitrary mixtures of components. Focused primary-source searches for bounded blocks, component diameter and sublinear ordinary induced decks did not establish the same quantitative conclusion; priority remains unresolved.

Checked the direction from graph diameter to incidence bound, block-size recognition without connectedness, conditioning on full central blocks for the all-small test, cancellation of larger incidence diameters, number of oriented types versus number of paths, and the uniform cutoff arithmetic. No computations or formal checks. Not a general Kelly–Ulam resolution. No main PR pending independent review of a consolidated package.
