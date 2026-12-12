# A multipartite graph that resists random transversals

This is the input to the [probability lemma](PIN-PROBABILITY.md) in the
[linear construction](LINEAR-TRANSVERSALS.md) and to the earlier
[iterated construction for Erdős #611](TWO-MEASURES.md).
A transversal meets all inclusion-maximal independent sets. A *pin* is a vertex
the avoiding set may not use. All logarithms are natural.

We adapt [21ybv's tree guards](https://github.com/21ybv/erdos-clique-transversals/blob/50f9ec5c3e6e93190800a8d1a999897003d31e40/proofs/611/A2_Q1_lower_tree_banks/GLOBAL_TREE_GUARDS.md).
The use of a list of slots at each tree node, the robust matching argument
and the repair by incomparable ancestors are from that construction. The
[opposite-sign double](https://github.com/21ybv/erdos-clique-transversals/blob/50f9ec5c3e6e93190800a8d1a999897003d31e40/proofs/611/A2_Q1_lower_tree_banks/SHARED_TREE_BANKS.md)
motivates the lift below. We need many independent parts, almost all vertices
in a single part, a minimum size near the full order, and an exponentially
small probability of hitting all maximal sets even when the pin probability
is fixed independently of the height.

## Input lemma

For all sufficiently large integers $b$ and all real $z\ge b^{100}$ there
are integers $m,h,g$ and a graph $F$ on $b+1$ independent parts. They satisfy

```math
\begin{gathered}
(1-b^{-10})z\le m\le z,\qquad 10\le h\le\log m,\qquad
16b^{-6}m\le g\le64b^{-6}m.
\\ \text{Part sizes are }bm,\ \underbrace{g,\ldots,g}_{b\text{ times}}.
\end{gathered}
```

Every maximal independent set has at least $(1-2/b)bm$ vertices.
For independent pins with probability $p=b^{-40}$, the probability of a
transversal is at most

```math
\exp\left(-\frac{m}{b^{30}(h+2)^{12}}\right).
\tag{1}
```

The parts in this statement have no internal edges. The large part thus
needs no internal edge assignments in any of the later permutations.

## The forest and its lists

Let $D=b^6$. Take the largest $h$ with $b^{10}(h+1)^6D^h\le z$ and put
$R=\lfloor z/D^h\rfloor$, $m=RD^h$. Then $h\ge10$ for large $b$ and

```math
b^{10}(h+1)^6\le R\le b^{16}(h+2)^6.
```

These choices give the claimed bounds on $m,h$. Use $R$ full $D$-ary
trees of height $h$, with $m$ leaves. Count levels from the leaves, so a node
of level $j$ has $D^j$ leaves below it, and $r_j=m/D^j$ nodes lie at that level.

At each level $1\le j\le h$, make a separate pool of slots. Use the parameters

```math
K_j=\left\lfloor\frac{r_j}{b(j+1)^2}\right\rfloor,\qquad
a_j=\frac{r_j}{b^3(j+1)^5},\qquad
w_j=\left\lceil\frac{D^{j-1}}{j^2}\right\rceil.
```

The pool has $K_j$ slots. Every node lists 16 different slots, and each
listed slot has $w_j$ distinct guard vertices at the node. There is one
vertex at each leaf. The total number of guards is
$g=16\sum_{j=1}^h r_j w_j$. Level one gives the lower bound on $g$.
For the upper bound use

```math
g\le 16m\left(D^{-1}\sum_{j=1}^h j^{-2}+
\sum_{j=1}^h D^{-j}\right)\le64m/D.
```

The lists can be fixed so that any at most $a_j$ nodes at level $j$ can be
matched to distinct slots even after retaining an arbitrary eight entries
or more at each node. Indeed $K_j\ge r_j/(2b(j+1)^2)\ge16$. Choose
independent uniform lists. A failure of Hall's condition requires some
$t\le a_j$ nodes each having at least eight entries in the same set of $t$
slots, enlarging the union of retained lists if necessary. There is no
problem enlarging since $a_j<K_j$. The probability for given $j,t$ is at most

```math
\binom{r_j}t\binom{K_j}t
\left[2^{16}(t/K_j)^8\right]^t
\le
\left[e^2 2^{16}\frac{r_j}{K_j}
\left(\frac{t}{K_j}\right)^6\right]^t .
```

Here any given eight positions land in those slots with probability at
most $(t/K_j)^8$, by sampling without replacement. The base on the right
is at most $C b^{-11}(j+1)^{-16}$ for an absolute $C$. Summing over
positive $j,t$ gives less than one for sufficiently large $b$.

## Conflicts and the lift

First make the following ordinary graph on the leaves and guards.

* Guards at a node form a clique. Join distinct nodes completely when
  one is an ancestor of the other, including leaves as descendants.
* Guards using the same slot at a level form a clique.

There are no other edges. Any independent collection of guards covers,
by the leaves below their nodes, at most

```math
\sum_{j=1}^h K_jD^j\le\frac mb\sum_{j\ge1}(j+1)^{-2}\le m/b
\tag{2}
```

leaves. A guard selected at a node is adjacent to every one of those
descendant leaves.

For $F$, replace each leaf and each guard by $b$ copies indexed by $1,\ldots,b$.
All leaf copies together form the large part. Guard copies of index $i$ form
the $i$-th small part. For an old guard-leaf edge, join copies with **equal**
indices. For an old edge between guards, join copies with **different**
indices. There are no other edges, including between copies of the same vertex.

Consider a maximal independent set in $F$. A missing copy of a leaf requires
a selected guard of its own index above it. If two different copies of one
leaf are missing, the two guards must be copies of the **same original guard**.
Indeed any two distinct original guards above that leaf conflict, and here
the two indices differ. The original guards selected in at least two indices
form an independent collection in the old graph, since on either end of an
old edge one could then choose distinct selected indices. By (2), at most $m/b$
leaves have more than one copy missing. At most $m+b(m/b)=2m$ copies in
total can be missing. This proves the claimed minimum. The same bound of $2m$ holds for the number
of leaf copies with a neighbor in any independent collection of guard copies,
since we may extend the collection to a maximal independent set.

A maximal independent set of the old graph lifts to a maximal independent
set in $F$ by taking all copies of each of its vertices. It is independent
by construction. Every omitted vertex had an old neighbor in the set, and
every copy of the omitted vertex has a neighboring copy of that neighbor
because $b\ge2$.

## Tail estimate

Under independent pinning in $F$, call an old vertex damaged if any of its
copies is pinned. The damage indicators are independent and each has
probability at most $bp=b^{-39}$. It suffices to avoid the damaged vertices
in the old graph.

Call a leaf unavailable if damaged. An internal node is unavailable if
fewer than eight listed slots have an undamaged guard there. Write $w_0=1$.
At level $j\ge1$ unavailability requires at least eight entire slots damaged
at that node. Its probability is at most $2^{16}b^{-39\cdot8w_j}\le b^{-39w_j}$.
The last bound works also at level zero. Within each level the events
are independent, since shared slot names use distinct physical vertices.

Suppose every root is available and at each level $0\le j<h$ there are at
most $a_{j+1}$ unavailable nodes. From every damaged leaf ascend to the
first available ancestor. Keep distinct resulting nodes with inclusion-maximal
subtrees. These nodes are incomparable. Each kept node has an unavailable
child, so the list property assigns distinct surviving slots within each
level. Choose one undamaged guard in each assigned slot and every leaf
outside the kept subtrees. These vertices are undamaged and independent.
They dominate the old graph. A kept node dominates its own remaining
guards and the whole subtree. Every other node outside those subtrees
has either a selected descendant guard or a selected leaf below it.
This gives the required avoiding set.

For $j<h$, put $a=a_{j+1}=r_j/(b^9(j+2)^5)$. By a union bound over
$\lceil a\rceil$ choices of nodes, the probability of exceeding $a$ is at most

```math
\left(e b^9(j+2)^5 b^{-39w_j}\right)^{\lceil a\rceil}
\le \exp(-a w_j)
\le \exp\left(-\frac{m}{b^{15}(h+2)^7}\right).
```

Here $w_j\ge\max(1,j)$ for sufficiently large $b$, uniformly in $j$,
and $w_j\ge D^{j-1}/(j+1)^2$ even at level zero. For roots the failure
probability is at most $R\exp(-w_h)$ with

```math
w_h\ge\frac{m}{R D h^2}\ge \frac{m}{b^{22}(h+2)^8}.
```

Summing the bounds gives (1), since
$m\ge b^{10}(h+1)^6 b^{6h}$ and $h\ge10$ absorb the prefactor $R+h$.
This argument uses a deterministic choice of lists throughout.
