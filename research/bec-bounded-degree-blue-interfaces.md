# Bollobás–Eldridge–Catlin: bounded-degree interfaces beyond matchings

**Completed structural partial.** The moderate and constant-margin slot lifts work when blue interfaces are arbitrary bounded-degree bipartite graphs, not just matchings. In particular fix D,d. For sufficiently large s and L≥s+2, in a blue graph with L size-s clusters of arbitrary interiors, maximum quotient degree D, and at most d neighbors per blue vertex outside its own cluster, the following red graphs pack:
- arbitrary red graphs of maximum degree at most s−M(D,d), for a fixed constant M;
- red graphs of maximum degree at most s satisfying the local-neighborhood or component margin with this constant M;
- arbitrary bipartite red graphs, and the [square-root chromatic-number family](https://github.com/1337isnot1337/solved-conjectures/blob/d9d93e25cac5ba2cb484d1f7799dfd105f1ee61a/research/bec-square-root-red-chromatic-number.md), of maximum degree at most s.

These include exact equal-cap cases when L=s+2 and actual blue degree is at most s. No hypothesis on cycles or expansion of the quotient is made. This is not unrestricted BEC and does not extend the matching-specific hard-board argument for arbitrary red on quotients with small cuts.

## Interface lift

Fix a correspondence between independent red classes and blue clusters, all of order s. Keep only the graph of blue edges between distinct clusters, denoted I; its maximum degree is at most d. Its quotient degree is at most D. For each adjacent pair of clusters the red board uses the entire pair of red classes, regardless of which I-edges actually occur. We prove that the slot labels can avoid all red conflicts under either of the following conditions:

1. Board costs are at most Cs, the global red degree cap is s, and all row and column lists of red nonneighbors have size at least a sufficiently large fixed M=M(D,d,C).
2. Board costs are uniformly o(s²), and all row and column lists have size at least ηs for a fixed η>0.

Choose a fixed light fraction τ with (D+1)dτ<1/16, and in case 2 also dτ<η/4. A red vertex is heavy if it has more than τs red neighbors in any one adjacent class. Let B be a uniform bound on the number of heavy vertices per class. Summing the at most D incident board costs gives B≤DC/τ in case 1 and B=o(s) in case 2, rounding up when needed. Reserve all heavy vertices, one at a time, along with every I-neighbor slot of their eventual slot. Only nonheavy vertices will be used as fillers. At any stage a cluster contains at most P=(1+Dd)B old reserved slots: at most B of its own centers, and at most d neighbors for each of at most DB centers outside it but in a quotient neighbor.

### Choose the center slot by bounded distance, not by a bijection

For a given center's cluster choose a slot at distance at least three in I from every old reserved slot (distance between components is infinite). Only old slots in quotient clusters at distance at most two can matter, at most (1+D+D²)P such slots. Each forbids at most 1+d+d² center choices, the size bound of an I-ball of radius two. Their total is O_{D,d}(B)=o(s) in either case, hence some choice remains. All actual I-neighbor slots of the center then are new and have no I-adjacencies to earlier bookings. There are at most d such slots, possibly several in the same cluster. Distinct I-neighbors are distinct slots; internal blue edges are harmless by independence of the red class.

### Fill the neighbor slots

In case 1, the center may have more than s/2 red neighbors in at most one class, by the global cap. If there is such a class, fill **all** new neighbor slots in that class first. For each of those slots the center permits at least M labels. Old fixed and heavy labels and the at most d labels just used in that class exclude at most P+B+d choices. Choose M>P+B+d (constant). There is no I-edge among the slots of that class, so these first choices have no chord exclusions from one another. For each other neighbor slot the center forbids at most s/2 labels. Already filled neighbor slots can exclude at most dτs labels through I-edges because their labels are nonheavy; there are at most P+B+d old fixed, heavy, or newly used labels in its cluster. The exclusions leave slack. If no class has center degree greater than s/2, all leaves use the second calculation.

In case 2 all center lists have size at least ηs. Book the at most d neighbors in any order. The old fixed, heavy, and newly used labels cost at most P+B+d=o(s); adjacency to new filled neighbors costs at most dτs. Again there is slack. These checks cover every I-edge among newly booked slots, including quotient chords. At no time is a heavy vertex consumed as a filler before its center booking.

### Complete by an improving two-slot switch

Extend the fixed labels to bijections minimizing conflicts. If there is a conflict then it touches an unfixed slot x. Its occupant u is nonheavy. Every I-neighbor slot of x is also labeled nonheavy: a heavy center's I-neighbors were all fixed in its booking. For a possible swap with a slot y in x's own cluster, count separately:
- moving u to y is forbidden if y is an I-neighbor of a label red-adjacent to u. Each of the at most D neighboring classes supplies at most τs such labels. The slot of each such label has at most d I-neighbors, vetoing at most Ddτs choices in total;
- moving the occupant of y to x is forbidden if it is red-adjacent to a label at one of at most d I-neighbors of x. These labels are nonheavy and each has at most τs red neighbors in x's red class. Thus at most dτs more choices are vetoed.

Exclude the at most P fixed slots and x itself as well. The total is less than s by the choice of τ and the sublinear bound on P. Both swapped positions now have no interclass conflict and are inside the same independent red class, so the original conflict disappears and none is introduced. This proves the lift. No step needed a decomposition into matchings, injectivity of neighbor maps, or disjoint composition along cycles.

## Transfer of the palette theorems

The economical-board assignment in the [constant additive red slack result](https://github.com/1337isnot1337/solved-conjectures/blob/b64116670b27ee73a3d955c074f95e4e356b909a/research/bec-constant-additive-red-slack.md) uses only the quotient max degree and the red cost matrix. It makes no reference to individual blue contacts. The same applies to the proof of the uniform margin from local red neighborhoods and component sizes. Apply case 1 with C=8(D+1) and the present choice of M.

The [arbitrary bipartite red construction](https://github.com/1337isnot1337/solved-conjectures/blob/4e936b73e9f915ad78f6c0a9a431227cbcfec5ff/research/bec-arbitrary-bipartite-red-arbitrary-quotients.md) and [moving-color construction for the chromatic bound](https://github.com/1337isnot1337/solved-conjectures/blob/a7944996af05e6a611f10e0061a6adff35ccbfde/research/bec-small-chromatic-red-arbitrary-quotients.md#random-partitions-and-bounded-per-class-repairs) place independent classes and prepare, respectively, O(s log s) and O(s^(3/2)) boards with fixed margins using only adjacencies of the quotient. Replace their last matching-based lift by case 2. Their initial Sauer–Spencer reduction for L>3s holds with blue maximum degree at most s−1+d, regardless of the interface topology. This proves the advertised extensions.

## Audit and scope

Counting forbidden central slots uses distance two in I, not quotient distance alone; quotient distance is used only to bound how many clusters can contain relevant old slots. When a short list is involved it is the unique **class** with high red degree at the booked center, and all slots in it are filled before another class can constrain them. In the final switch the forward veto count has the extra factor d, since a particular red-neighbor slot may forbid several prospective slots. Both degree bounds D and d are fixed. No equivalence to the degree-product conjecture with arbitrary blue graphs is asserted. Compare [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8), Catlin, [Sauer–Spencer](https://doi.org/10.1016/0095-8956(78)90006-0) and [Kim–Liu v1](https://arxiv.org/abs/2612.10346). Written self-audit only; no independent review, formalization or priority claim.
