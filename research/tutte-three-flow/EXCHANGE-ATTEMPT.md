# Attempt to close the section-selection step

**Unsuccessful proof attempt, November 29, 2026.** No proof of the
unrestricted 3-flow conjecture was obtained. This records one rejected
intermediate assertion and the exact remaining exchange question. It is
not a new resolution or a novelty claim.

## The bipartite cubic factor shortcut is false

A bipartite cubic spanning subgraph of a 5-regular graph would suffice:
orient its edges from one part to the other, giving divergence three in
absolute value, and orient the complementary 2-factor cyclically.
However, such a spanning subgraph need not exist even under 5-edge
connectivity.

Let $G$ be the join of an independent triple $I$ and a five-cycle $C$.
This is a simple 5-regular graph on eight vertices. For a shore containing
$a$ vertices of $I$ and $b$ vertices of $C$, its cut size is

```math
5a+3b-2ab+|\delta_C(S\cap V(C))|.
```

For $a=1,2$, this is at least five directly, including $b=0,5$.
For $a=0$, a nonempty shore has either $b=5$ and cut size 15, or
$`1\le b\le4`$ and cut size at least $3b+2$. The case $a=3$
follows by complementation. Thus the edge connectivity is five.

Any bipartite cubic spanning subgraph forces a bisection into two
four-vertex parts. If $I$ splits as one vertex against two, the singleton
member of $I$ has only two possible neighbors in the opposite part.
If all of $I$ lies in one part, the fourth vertex of that part is a
cycle vertex with only its two cycle neighbors across. In either case
some vertex has cross-degree at most two, so a cubic factor is impossible.

This graph nevertheless has 3-flows. Put $I$ and any one cycle vertex
on one side. That induced graph is a tree, and the other side is a
four-vertex path. There are fourteen edges between these trees, so the
section formula gives fourteen orientations. Counting all bisections
gives ten sections of size fourteen and thirty of size four, for a
total of 260. Exact replay checked every cut and all seventy bisections,
and an independent tensor contraction gave the same total.

## What the weaker exchange approach still needs

For a pseudoforest bisection, let its deficiency be the number of tree
components on either side minus the maximum matching size of their
contact graph. A possible proof strategy would show that a positive
deficiency can always be reduced by a controlled sequence of vertex
exchanges, preserving pseudoforests. No such theorem was proved.

The difficulty is structural. Moving a leaf of one tree can attach it
repeatedly to a single opposing component, producing two or more cycles
there. Matching augmentation alone does not control this change in the
induced graphs. Edge connectivity does not immediately prevent repeated
attachments. Existence of a starting pseudoforest bisection would also
need a general justification in a proof using this route.

In the existing 26-vertex control, a single exchange can repair the
deficiency: swapping vertices 19 and 6 in the displayed bad bisection
gives a section of size 5,004 and cut size 53. This is a concrete repair
of that example, not a proof that the necessary repair exists generally.
