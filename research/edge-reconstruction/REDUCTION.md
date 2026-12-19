# Every second-layer edge forces the path obstruction

[ProofAtlas 407](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-edge-reconstruction-conjecture)
· [Issue 2444](https://github.com/1337isnot1337/solved-conjectures/issues/2444)
· [First layer](README.md) · [Mixed edges](MIXED.md)

**Theorem.** Suppose two nonisomorphic graphs with at least four edges
have the same edge deck. Strip isolates, write $d$ for minimum degree,
$L$ for the vertices of degree $d$, and $T$ for the remaining vertices
with exactly $d$ neighbors outside $L$. Recompute these sets in each
graph. If either graph has an edge inside $T$, **both** have an edge
inside $T$ whose endpoints each have just one neighbor in $L$.

Consequently the [twelve path orders](README.md#the-signed-equation-on-paths)
and [scalar compression theorem](RESOLVENT.md) apply whenever either
second layer contains an edge. In particular there is a common graph
obtained by erasing three path edges in each type, with at least two
distinct Laplacian eigenvalues of multiplicity at least three each.

## Reducing the number of low neighbors

Call a vertex in $L$ low and a vertex of $T$ with one low neighbor
single. Suppose neither graph has adjacent singles. By the
[first-layer result](README.md#an-edge-in-the-second-layer), our edge
has a single end $b$ with low neighbor $a$, and its other end $c$ has
$s\ge2$ low neighbors. By [deleting the shared attachment](MIXED.md#passing-a-shared-attachment-to-the-other-graph)
if necessary we may assume that $a$ misses $c$. This operation either
produces adjacent singles immediately or leaves an unshared edge.

When $s\ge3$, delete an edge $cx$ to a low vertex $x$. To obtain the
opposite isomorphism type we must add an edge at $x$, now of degree
$d-1$, with the other end of current degree $d+s-1$. This end cannot
be $c$ and its degree exceeds $d+1$, so it cannot be $b$. Thus $L$
is unchanged, $b$ remains single, and $c$ still belongs to $T$ with
one fewer low neighbor. The edge $bc$ remains unshared. Iteration
gives $s=2$.

## A sign contradiction on five vertices

The five vertices now induce exactly
```math
 ab,\quad bc,\quad cx,\quad cy,
```
where $x,y$ are the two low neighbors of $c$. This follows from
independence of $L$, singleness of $b$, and the absence of $ac$.
Each position has $d-1$ external neighbors, none low. We will
change only edges among these five vertices.

1. Delete $cx$. The opposite type must add $x$ to a vertex other
   than $c$ of current degree $d+1$. If that vertex is different
   from $b$, the low set is unchanged and $b,c$ are adjacent singles.
   Thus the new edge is $xb$.
2. Now $c$ is single with low neighbor $y$, and $b$ has low
   neighbors $a,x$. Delete $cb$. The
   [unshared-edge rule](MIXED.md#uniqueness) forces the opposite
   completion to use $yb$. Indeed $cy$ joins two current degree-$`d`$
   vertices so one must be promoted, and $b$ needs its lost
   nonlow neighbor back. This leaves $c$ low and $y$ single.
3. Delete $bx$. The first step's argument with $b$ now the end
   having two low neighbors forces the opposite type to add $yx$.
   Every other alternative produces adjacent singles $b,y$.

We have reached the edges $ab,by,yx,yc$. They form exactly the
initial configuration with the roles of $c$ and $y$ exchanged.
The exterior has stayed fixed. The three changes exchanged
isomorphism type an odd number of times.

In any such configuration we can therefore exchange the center
with either one of its two low neighbors, reversing type. In terms
of the five **positions**, the transpositions of the center with
the first leaf, then the second, then the first again interchange
the two leaf positions. This reverses type three times. Yet
interchanging the two leaf positions leaves the edge set identical,
even when their exterior neighbors differ. This contradiction proves
that one graph has adjacent singles. The path-order rule gives
adjacent singles in both, as required.

The remaining possibilities include a path with the required
spectral degeneracies, or two graphs with both second layers
independent. This is a necessary condition for a counterexample.
Written and self-checked on 14 December 2026, with no independent
review or Lean verification.
