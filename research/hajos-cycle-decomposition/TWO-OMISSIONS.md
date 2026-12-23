# Two disjoint omissions at a cut of size λ + 2

[Issue #501](https://github.com/1337isnot1337/solved-conjectures/issues/501) concerns the sharp Hajós cycle bound. This supplement uses the [weighted splice, hub test and maximal-block dichotomy](routed-even-cut.md) from [#2230](https://github.com/1337isnot1337/solved-conjectures/pull/2230). The earlier two-apex count can miss the budget by one when both shores have odd weight. Considering both shores produces two disjoint paths for the splice, without that parity restriction.

## Statement

Work with finite nonempty even loopless multigraphs. A pair of parallel edges can form a cycle. Write $w$ for the order plus the total number of excess edges in parallel classes, and $f(t)=\lfloor(t-1)/2\rfloor$. Suppose every graph of smaller weight than $G$ in this class has a cycle partition with cycle count bounded by $f$ applied to its weight. This is the [weighted formulation](https://doi.org/10.1016/S0012-365X(01)00290-4) used in the existing reduction.

**Theorem.** If $G$ has edge connectivity $\lambda\ge4$ and a cut of size $2k=\lambda+2$ with at least $2k-1$ distinct endpoints on **each** shore, then it has a cycle partition with at most $f(w(G))$ cycles.

Thus a minimum-weight counterexample cannot have this cut. A single repeated endpoint is allowed on each side at once. There is no restriction on the endpoints of edges internal to a shore.

## Proof

### What the splice needs

We may choose the orientation $X,Y$ of the two shores. Let $x,y$ be their induced weights, $g=w(G)-x-y\ge0$ and $a$ the number of cut edges minus the number of distinct endpoints on $X$. Here $a\le1$ and both weights are at least $2k-1\ge5$.

Attach one apex to the $X$ ends of the cut labels, retaining multiplicities. The resulting even graph has weight $x+1+a$ below $w(G)$. Partition it within the smaller-weight bound. Exactly $k$ cycles use the apex. Removing it from them gives edge-disjoint simple paths in $X$ pairing the cut labels. A two-edge cycle leaves a path consisting of a single vertex. The number $r$ of untouched cycles satisfies $r+k\le f(x+1+a)$.

Mark one or two pairs with distinct $Y$ ends within each pair. Require the marked paths in $X$ to be mutually vertex-disjoint. Route the other pairs edge-disjointly in $Y$, allowing zero length for coincident ends. Delete the routes and add an artificial edge per marked pair in $Y$. Each label toggles its endpoint degree once modulo two, so the residual graph is even. Its weight $z$ is at most $y+d$ for $d$ marked pairs, hence strictly smaller than $w(G)$.

In a bounded partition of that residual graph, expand each artificial edge by its cut edges and marked path. Simplicity holds even when one cycle contains both artificial edges because the inserted paths are disjoint and lie outside $Y$. Close each unmarked path using its cut edges and reserved route. This also works for two zero-length paths, which give a two-edge cycle. Tracking edge identities gives an exact partition. The count is

```math
r+f(z)+(k-d)
\le f(x+1+a)+f(y+d)-d
\le f(x+y+g),
```

where the last inequality follows from $a\le1\le d$ and $g\ge0$.

### Choosing the orientation

In either shore consider the maximal subsets of full-graph cut size $\lambda$. They are disjoint by cut submodularity. The [prescribed-omission lemma](routed-even-cut.md#next-to-minimum-cuts-a-prescribed-omission) routes all pairs except a selected one if the hub lies in no such block containing either selected label. An uncovered hub suffices. So does a hub in a block containing neither label.

If some shore is not partitioned into exactly two maximal blocks, make it $Y$. A single block cannot cover it since the shore has cut size $\lambda+2$. There is therefore either an uncovered vertex or a choice of at least three blocks. At most one pair can have coincident $Y$ ends. Select a pair with distinct ends, take a hub as above and apply the splice with $d=1$.

It remains to treat partitions $X=C\cup D$ and $Y=A\cup B$ into two maximal blocks each. In either shore, if $m$ edges run between its blocks, then $2\lambda=2k+2m$. Thus $m=k-2$ and each block has $k$ original cut labels.

If some pair lies wholly within $A$ or $B$, balance forces equal positive numbers of within-block pairs in both. At most one has coincident endpoints. Mark a noncoincident one and use a hub in the opposite block. Again $d=1$.

### When all pairs cross between A and B

Each of the $k$ pairs now needs an edge between $A$ and $B$ to be routed, so one omission cannot suffice.

Look at the $k$ boundary labels in $C$. For each whose path leaves $C$, charge the first edge between $C$ and $D$ seen from that end. Different paths cannot charge the same edge. If both ends of a path in $C$ are charged, the path leaves and returns, so simplicity gives two different edges. At most $k-2$ labels can be charged. There is therefore a whole path inside $C$. The same argument gives a whole path in $D$. Mark one in each. They are vertex-disjoint and both have distinct ends on $Y$.

Assign the remaining $k-2$ pairs bijectively to the $k-2$ actual edges between $A$ and $B$. In each of $A,B$, pair each retained label with the local end of its assigned edge. Pair the two unused labels with each other. This pairs every one of the $\lambda$ boundary labels of that block, even when several are located at the same vertex. Since each block is a global minimum-cut shore, the [global routing lemma](routed-even-cut.md#max-flow-certificate-and-global-minimum-cuts) realizes the entire pairing inside it. Discard the extra route in each block. Concatenating the retained routes across their assigned edges gives the required edge-disjoint paths in $Y$. The splice with $d=2$ completes the proof.

## A cut where the parity test misses by one

Use blocks $C,D,A,B$ of orders 15, 16, 15, 16. Number the vertices of each clique from zero. Delete the matching $(0,3),(1,4),(2,5)$ in each odd clique and $(6,8),(7,9),(10,11),(12,13),(14,15)$ in each even clique. Join vertices 6 and 7 of each block to both vertices 6 and 7 of its partner in the same shore. Join each block to each opposite-shore block by three edges, using vertices 0 through 5 once each. In the order $C,D$ and $A,B$, the edge with index $r$ between blocks $i,j$ joins local vertices $3j+r$ and $3i+r$, with both block indices starting at zero and $0\le r\le2$.

All degrees are even. A cut splitting an block of order $n$ costs at least $s(n-s-1)\ge13$ edges for smaller part size $s$. The seven quotient cuts up to complementation have sizes 10, 10, 10, 10, 12, 14 and 14. Each 10-cut has only eight distinct endpoints on each side. The 12-cut has all endpoints distinct on each side. The earlier [two-apex test](routed-even-cut.md#two-apex-repair-of-the-two-block-case) gives $f(33)+f(31)=31$ against $f(62)=30$.

The [checker](check_two_omissions.py) constructs a 15-cycle partition of the weight-32 apex graph with every pair crossing between $A$ and $B$. It reserves four routes, verifies a 14-cycle residual partition, and expands both artificial edges in a single cycle. The final 27 simple cycles cover the 454 edges exactly once. This demonstrates the failure of one omission for an admissible pairing. Other apex partitions may exist.

## Checks and scope

Run `python3 research/hajos-cycle-decomposition/check_two_omissions.py` with Python 3.10 or later. In addition to the three partitions, it checks 10,800 choices of pairing and omissions in the example, 5,439 feasible endpoint and excursion counts through $k=30$, and 46,208 floor inequalities.

[TwoOmissions.lean](TwoOmissions.lean) checks the block counts, the one-pair alternatives and the all-cross repair at the level of path traces. Every crossing occurrence in the traces is tagged by a distinct interblock edge, as supplied by edge-disjoint simple paths. `repair` selects two vertex-disjoint traces, assigns retained labels bijectively to links and constructs a fixed-point-free involution on all the boundary labels of each block. `splice_bound` proves the two smaller-weight comparisons and the cycle budget. The extraction of traces, cut uncrossing, graph routing and cycle replacement are written arguments.

The [prior-work discussion](routed-even-cut.md#prior-art-and-audit) covers the weighted formulation and the earlier routing method. A further bounded search for minimum counterexamples, near-minimum cuts and cycle decompositions found no matching two-shore argument in the issue or either repository branch. Priority remains unestablished. This does not settle the unrestricted Hajós conjecture.

To check the standalone module, run the following from the repository root with the pinned Lean and Mathlib dependencies available in `lean/`. Use a fresh directory for the compiled file.

```sh
cd lean
work=$(mktemp -d)
cp ../research/hajos-cycle-decomposition/TwoOmissions.lean "$work/"
lake env bash -ec 'cd "$1"; export LEAN_PATH="$PWD:$LEAN_PATH"; lean -j2 -DwarningAsError=true -o TwoOmissions.olean TwoOmissions.lean; leanchecker -v TwoOmissions' _ "$work"
```

The local check used Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The module passed with warnings treated as errors and kernel replay succeeded. The printed dependencies contain only standard axioms (`propext`, `Classical.choice` and `Quot.sound`). Independent mathematical review is pending.
