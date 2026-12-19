# Paths in a tree settle surplus one

For a graph $`G`$ put

```math
 d(G)=\max\{|X|-|N(X)|:X\text{ independent in }G\},
```

including the empty set. This is also the maximum of the same difference over all vertex sets, where $`N(X)`$ denotes the union of open neighborhoods. Indeed $`X\setminus N(X)`$ is independent with neighbors in $`N(X)\setminus X`$.

**Theorem.** If a word-representable graph of order $`n\ge4`$ has $`d(G)\le1`$, then

```math
 R(G)\le\lfloor n/2\rfloor.
```

This proves [Kitaev's inequality](README.md#primary-statements) in particular for every graph in its domain with a matching leaving at most one vertex uncovered. No prescribed orientation or common-neighbor hypothesis on the independent vertices is required.

## Reduction

For $`d(G)=0`$, Hall's theorem gives the partition of the [perfect fractional matching theorem](fractional.md). We may work in connected graphs by the [component reduction](blocks.md#reduction-to-connected-graphs), since each component has surplus at most that of the full graph. Components on at most three vertices use at most two copies.

For $`d(G)=1`$ choose a smallest independent set $`X`$ achieving the maximum and write

```math
 S=N(X),\qquad T=V\setminus(X\cup S),\qquad |X|=|S|+1 .
```

The graph on $`T`$ has a partition into edges and odd cycles. Otherwise Hall's theorem and the observation above would give an independent set of positive surplus in $`T`$ which could be added to $`X`$. Every nonempty $`Z\subseteq S`$ has **more** than $`|Z|`$ neighbors in $`X`$. Indeed deleting those neighbors from $`X`$ removes at least $`Z`$ from its neighborhood. Having at most $`|Z|`$ such neighbors would contradict maximal surplus or minimal size.

Here $`S`$ is nonempty by connectedness. If it has size one, put $`S=\{s\}`$. The two members of $`X`$ are leaves at $`s`$. We can find a tour of $`T\cup\{s\}`$ of cost at most $`\lfloor |T|/2\rfloor+1`$ when $`|T|`$ is even and at most $`\lfloor |T|/2\rfloor+2`$ otherwise. Indeed first combine all odd cycles into one tour costing at most half their total length by the [triple and pair rules](fractional.md#combining-odd-tours). Insert $`s`$ at cost at most one by averaging the two directed costs to each vertex and subtracting the positive average step cost. If there were no odd cycles, start with the loop at $`s`$ of cost one. Then add the edge pairs successively. An exchange costs at most one beyond the pair cost, and at most zero when the current cost is strictly above half the current length by the [exchange average](fractional.md#costs-and-exchanges). This maintains the stated bound, including at the initial loop. The bound is at most $`\lfloor n/2\rfloor`$. Use the tour word and pad to at least two copies if needed. To add a leaf, put one copy just before the first $`s`$ and one immediately after every $`s`$ except the last. This gives the desired alternation with $`s`$ while the first two leaf copies enclose only $`s`$. Do this successively for both leaves.

## A tree with one edge through each neighbor

Assume $`|S|\ge2`$. By the strict inequality above choose a matching of $`S`$ into $`X`$, leaving just one root in $`X`$. Starting at the root, whenever a reached letter $`x\in X`$ has a neighbor $`s\in S`$ matched to an unreached letter $`y\in X`$, add the tree edge $`xy`$ labeled $`s`$ and mark $`y`$ reached.

Every letter is reached. Otherwise the vertices of $`S`$ matched to the unreached set have neighbors only there in $`X`$, contradicting the strict inequality. This gives a tree on $`X`$ with a distinct label in $`S`$ on each edge, using every label. The tree edges are auxiliary. Each expands to the two graph edges through its label.

## The two outcomes

Choose the [usual cost matrix](tour.md#the-vectors) of a semi-transitive orientation. On the tree put integer potentials $`g`$, starting with zero at the root. For an edge from $`x`$ to $`y`$ with label $`s`$ impose

```math
 g(y)-g(x)=1-c(x,s)-c(s,y).
```

Reversal changes the sign because each graph edge has opposite costs summing to one. Consequently the expanded path from any $`x`$ to any different $`y`$, using $`k`$ tree edges, has $`2k+1`$ distinct vertices and cost $`k+g(x)-g(y)`$.

If for some ordered pair $`g(y)-g(x)\ge c(y,x)`$, close that path by the step from $`y`$ to $`x`$. This produces a good odd tour of cost at most $`k`$. Off the path, match every remaining tree vertex to the label of the first edge toward the path. This covers exactly the remaining members of $`X\cup S`$. Together with the partition on $`T`$ we can apply the [odd-tour argument](fractional.md#combining-odd-tours). Its initial input can be arbitrary disjoint good odd tours and graph edges in one permitted matrix. No graph edge is needed at the closing step. This proves the bound in the first case.

Otherwise for all distinct $`x,y`$ we have $`g(y)-g(x)\le c(y,x)-1`$. Applying this in both directions and using independence, so that $`c(x,y)+c(y,x)=2`$, forces equality throughout. Equivalently

```math
 c(x,y)=1+g(x)-g(y).
```

Thus $`X`$ satisfies the [simultaneous source condition](assignment.md#moving-the-origin-of-each-count) with labels $`-g(x)`$. Changing the origin gives mutual costs one on $`X`$, with cost zero from each member to its neighbors. These are exactly the hypotheses after the first shift of the [open-list proof](open.md#costs-and-a-normalization). That argument gives the desired bound. When $`T`$ is empty, use the [assignment lower bound](assignment.md#what-the-assignment-counts) from the displayed condition and the [one-copy improvement](half.md). This completes the proof.

The obstruction to this proof at larger surplus is precise. Growing from several unmatched vertices gives a forest. Comparing the two directions along a tree path can force simultaneous source potentials inside a component, leaving the comparisons between different trees uncontrolled.


## Checks and scope

The [direct check](check_tree.py) runs through the 120 orderings of a subdivided two-edge path and uses 140 fixed random samples per tree size from three through eight edges, with extra incidences and a semi-transitivity filter. On homelab under Python 3.12 with assertions, 677 inputs passed the filter. It checked 19,500 directed paths with their potential identities, the off-path covers in the good cases, and the resulting cost matrices or tour bounds. There were 516 tour cases and 161 source cases, including 21 where the potentials were nonconstant. This tests the reduction. The individual word constructions are checked with the two earlier theorems.

Written partial progress on [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026. See the [audit](AUDIT.md) and [perfect fractional matching search](fractional.md#checks-and-scope) for the original question and related results. No independent review or Lean verification.
