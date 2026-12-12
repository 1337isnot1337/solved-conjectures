# One exterior response passes every smaller closure of a cubic tree

Let a cubic tree have eight labelled ports and six internal vertices. There is one integral nonnegative boundary response that gives zero on the original tree and positive counts on **every viable cubic reclosure with fewer vertices**, including cyclic reclosures. This holds for all four shapes of the tree. The response is a sum of five zero-sum partition indicators. It is a formal exterior. Its realization by one graph is a separate question.

This distinguishes the information available from minimality at one tree from that used in the four-connector theorem, which couples two separate physical banks. [Two-bank restoration](TWO-BANKS-AND-FOUR-PARALLEL-CONNECTORS-RESTORE-A-FIVE-FLOW.md).

## The physical closures at a minimum

Use the usual cubic minimum reduction, with three-edge connectivity, cyclic edge connectivity at least six and girth at least eleven. Any of the four tree shapes embeds as an induced subtree by growing its branches. A repeated vertex or extra internal edge would create a cycle of length at most six. Similarly the eight exterior port owners are distinct. [Connectivity and girth inputs](A-TRANSVERSE-CURRENT-RESTORES-FIVE-FLOWS-AROUND-A-DOUBLED-CYCLE.md#why-the-smaller-closures-work-at-a-minimum).

The exterior obtained by deleting the six vertices is connected and bridgeless. Otherwise take a connected component with at most four ports, or the lighter side of an exterior bridge if the exterior is connected. Its native cut has width at most five. A cubic forest of order $`n`$ with $`c`$ components has boundary $`n+2c`$. The opposite shore contains the six tree vertices and cannot be a forest at this width. The chosen shore must therefore be a tree on at most three sites. At least two of its edges to the exterior of the shore must be ports, by three-edge connectivity. Their owners give a path of length at most two in the shore and another of length at most seven through the removed tree, violating the girth bound.

Consequently every forest reclosure with two or more ports on each component gives a smaller bridgeless graph when it has fewer than six sites. Each forest edge has a return path through the connected old exterior, and its old edges retain their cycles. A port pair can be joined directly by a wire. All such reclosures must be flowable at a minimum.

## A single response for all the reclosures

Take outward currents in $`\mathbb F_5^*`$. A boundary word $`w`$ conserves if its total is zero. On a trivalent tree $`T`$ the zero-allowed flow for a conserving word is unique. Each internal edge $`e`$ carries, up to sign, the sum of the words in one of its two leaf sets $`S_e`$. On conserving words put

```math
 A_T(w)=\sum_{e\text{ internal}}\mathbf 1_{\sum_{i\in S_e}w_i=0}.
```

Set $`A_T=0`$ elsewhere. Each summand is the indicator that both blocks of a partition conserve. Thus $`A_T`$ belongs to the nonnegative span of literal partition responses, and its zero set on conserving words is exactly the flowable boundary of $`T`$. Reversing the boundary convention leaves the function unchanged.

For any partition of the ports into at least two parts of size at least two, span each part by its minimal subtree in $`T`$. Every terminal edge occurs in exactly one subtree. Some internal edge belongs to either zero or at least two subtrees. Indeed, if each edge occurred once, each internal vertex would have all three incidences in a single subtree, since each subtree present there uses at least two. Connectivity would then assign the whole tree to one part.

Suppose a reclosure has one viable component for each part. Assume that for each nontrivial split of the terminals of a component, its partial current sum attains every nonzero residue. Choose the edge given by the preceding paragraph. If no subtree uses the edge, each part lies entirely on one side, so its contribution to the split sum vanishes. If $`k\ge2`$ subtrees use it, choose $`k`$ nonzero residues summing to zero and realize them on their respective components. Pairs $`1,-1`$ suffice for even $`k`$, and $`1,1,-2`$ handles the odd remainder. Every other component contributes zero. These independent physical component flows exhibit a word on which the original split sum vanishes and $`A_T`$ is positive.

Every terminal tree with internal degrees at least two has the asserted partial-sum property. Choose two terminals on opposite sides of the split and orient their path from one to the other. Suppress degree-two sites. Use currents alternating between one and two on the successive path edges. At each remaining internal path vertex distribute the required nonzero difference among the off-path branches with all currents nonzero. Any field element is the sum of any prescribed number of nonzero elements when that number is at least two. Continue out each branch, splitting the incoming nonzero current among its children. Adding one along the chosen path gives another nowhere-zero flow with a different partial sum. At least one of the two sums is nonzero, and scaling attains every nonzero residue. This proves the simultaneous witness theorem for **every disconnected forest on the same leaves, in every arity**.

## Why cyclic replacements also pass at eight ports

Call an open graph viable if some conserving boundary word has a nowhere-zero extension. In a connected port-bearing cubic component with $`p`$ ports and cycle rank $`r`$, its internal vertex count is $`p-2+2r`$, also valid for a wire. An eight-port replacement of order at most four therefore has at least two port-bearing components. Viability excludes one-port components. A detached closed component with a five-flow contributes a positive scalar.

A viable two-port component gives all opposite nonzero pairs by scaling. A component on at least three ports and at most four vertices is a tree or is unicyclic. In the latter case, its unique cycle has length at most four. Contract the cycle. Any conserving nonzero assignment on the remaining tree lifts around the cycle since its initial current must avoid at most four forbidden offsets in the five-element field. This also handles a parallel-edge cycle. A loop with a single incident branch would force that branch to carry zero and violates viability. All leaves of the contracted tree are terminals. It has the partial-sum property proved above. The same single $`A_T`$ consequently meets every viable smaller replacement.

[Exact verifier](verify_eight_port_tree_replacements.py) checks all 5,110 labelled smaller forests on each of the four shapes. Of these, 4,095 have two components, 910 have three and 105 have four. The original tree fills 729 projective words on each shape. Every forest has at least 37 projective words of positive $`A_T`$ among its flowable words. The cyclic extension follows from the component proof.

## Overlapping tests inside one tree

One response also enforces the common-exterior condition across overlapping tree tests as long as their union lies in a larger tree $`U`$. Place $`A_U`$ on the outer ports. For each tested connected subtree $`T`$, contract this same table with all the native branches between $`T`$ and the outer ports. This produces the effective table at $`T`$. The contraction is nonnegative and lies in the ordinary partition span. Indeed each literal partition is a graph of separate conservation vertices. Gluing its ports to native limbs gives a physical graph response; inclusion-exclusion on its internal zero currents expresses that response in the partition span.

Every original closure now has the identical value zero on $`U`$. Replacing a single tested $`T`$ by a disconnected terminal forest gives a disconnected terminal forest on the outer ports. Each limb left in $`U`$ attaches to $`T`$ only once and contains an outer terminal. Thus every component of the replacement still has at least two outer terminals, and the same $`A_U`$ makes the closure positive. This proves consistency of all individual reclosure tests, including overlapping tests, within every tree neighborhood. A proof using such tests needs an additional constraint relating physical exteriors or reaching beyond that neighborhood.
